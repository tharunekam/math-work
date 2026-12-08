import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
def t4 := AffineClosure.positive t3 l3
def l4 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5 := AffineClosure.positive t4 l4
def l5 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t151 := AffineClosure.negative t5 l5
def l151 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t152 := AffineClosure.positive t151 l151
def l152 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t153 := AffineClosure.positive t152 l152
def l153 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t154 := AffineClosure.positive t153 l153
def l154 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t155 := AffineClosure.positive t154 l154
def l155 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t156 := AffineClosure.positive t155 l155
def l156 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,1,1,-1,-1,-1]
def t157 := AffineClosure.positive t156 l156
def t158 := AffineClosure.negative t156 l156
def t159 := AffineClosure.negative t155 l155
def t160 := AffineClosure.negative t154 l154
def l160 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,-1,1]
def t161 := AffineClosure.positive t160 l160
def t162 := AffineClosure.negative t160 l160
def t163 := AffineClosure.negative t153 l153
def l163 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,1]
def t164 := AffineClosure.positive t163 l163
def l164 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t165 := AffineClosure.positive t164 l164
def t166 := AffineClosure.negative t164 l164
def l166 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t167 := AffineClosure.positive t166 l166
def t168 := AffineClosure.negative t166 l166
def l168 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t169 := AffineClosure.positive t168 l168
def l169 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t170 := AffineClosure.positive t169 l169
def l170 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t171 := AffineClosure.positive t170 l170
def t172 := AffineClosure.negative t170 l170
def l172 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t173 := AffineClosure.positive t172 l172
def t174 := AffineClosure.negative t172 l172
def l174 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t175 := AffineClosure.positive t174 l174
def t176 := AffineClosure.negative t174 l174
def l176 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t177 := AffineClosure.positive t176 l176
def t178 := AffineClosure.negative t176 l176
def l178 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t179 := AffineClosure.positive t178 l178
def t180 := AffineClosure.negative t178 l178
def t181 := AffineClosure.negative t169 l169
def l181 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t182 := AffineClosure.positive t181 l181
def t183 := AffineClosure.negative t181 l181
def t184 := AffineClosure.negative t168 l168
def l184 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t185 := AffineClosure.positive t184 l184
def l185 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t186 := AffineClosure.positive t185 l185
def t187 := AffineClosure.negative t185 l185
def t188 := AffineClosure.negative t184 l184
def t189 := AffineClosure.negative t163 l163
def l189 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t190 := AffineClosure.positive t189 l189
def l190 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t191 := AffineClosure.positive t190 l190
def t192 := AffineClosure.negative t190 l190
def t193 := AffineClosure.negative t189 l189
def l193 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,-1]
def t194 := AffineClosure.positive t193 l193
def l194 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,-1,-1,1]
def t195 := AffineClosure.positive t194 l194
def t196 := AffineClosure.negative t194 l194
def l196 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t197 := AffineClosure.positive t196 l196
def t198 := AffineClosure.negative t196 l196
def t199 := AffineClosure.negative t193 l193
def t200 := AffineClosure.negative t152 l152
def l200 : Linear 13 := ![-1,-1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t201 := AffineClosure.positive t200 l200
def l201 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t202 := AffineClosure.positive t201 l201
def t203 := AffineClosure.negative t201 l201
def l203 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t204 := AffineClosure.positive t203 l203
def l204 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t205 := AffineClosure.positive t204 l204
def l205 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t206 := AffineClosure.positive t205 l205
def t207 := AffineClosure.negative t205 l205
def l207 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t208 := AffineClosure.positive t207 l207
def l208 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t209 := AffineClosure.positive t208 l208
def t210 := AffineClosure.negative t208 l208
def l210 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t211 := AffineClosure.positive t210 l210
def t212 := AffineClosure.negative t210 l210
def t213 := AffineClosure.negative t207 l207
def l213 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t214 := AffineClosure.positive t213 l213
def t215 := AffineClosure.negative t213 l213
def l215 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t216 := AffineClosure.positive t215 l215
def t217 := AffineClosure.negative t215 l215
def t218 := AffineClosure.negative t204 l204
def l218 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t219 := AffineClosure.positive t218 l218
def l219 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t220 := AffineClosure.positive t219 l219
def t221 := AffineClosure.negative t219 l219
def t222 := AffineClosure.negative t218 l218
def l222 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t223 := AffineClosure.positive t222 l222
def l223 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t224 := AffineClosure.positive t223 l223
def t225 := AffineClosure.negative t223 l223
def t226 := AffineClosure.negative t222 l222
def l226 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,1]
def t227 := AffineClosure.positive t226 l226
def l227 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t228 := AffineClosure.positive t227 l227
def t229 := AffineClosure.negative t227 l227
def l229 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t230 := AffineClosure.positive t229 l229
def t231 := AffineClosure.negative t229 l229
def l231 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t232 := AffineClosure.positive t231 l231
def t233 := AffineClosure.negative t231 l231
def t234 := AffineClosure.negative t226 l226
def t235 := AffineClosure.negative t203 l203
def l235 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t236 := AffineClosure.positive t235 l235
def t237 := AffineClosure.negative t235 l235
def t238 := AffineClosure.negative t200 l200
def l238 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t239 := AffineClosure.positive t238 l238
def l239 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,-1,1,-1,1,1,-1]
def t240 := AffineClosure.positive t239 l239
def t241 := AffineClosure.negative t239 l239
def l241 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,-1,1,1]
def t242 := AffineClosure.positive t241 l241
def l242 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t243 := AffineClosure.positive t242 l242
def t244 := AffineClosure.negative t242 l242
def l244 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t245 := AffineClosure.positive t244 l244
def t246 := AffineClosure.negative t244 l244
def l246 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t247 := AffineClosure.positive t246 l246
def t248 := AffineClosure.negative t246 l246
def l248 : Linear 13 := ![-1,1,-1,-1,-1,1,1,1,-1,1,-1,-1,1]
def t249 := AffineClosure.positive t248 l248
def t250 := AffineClosure.negative t248 l248
def t251 := AffineClosure.negative t241 l241
def l251 : Linear 13 := ![-1,1,-1,1,-1,1,-1,1,-1,1,1,-1,1]
def t252 := AffineClosure.positive t251 l251
def t253 := AffineClosure.negative t251 l251
def l253 : Linear 13 := ![-1,-1,1,1,1,-1,-1,-1,1,1,-1,1,-1]
def t254 := AffineClosure.positive t253 l253
def t255 := AffineClosure.negative t253 l253
def l255 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t256 := AffineClosure.positive t255 l255
def t257 := AffineClosure.negative t255 l255
def t258 := AffineClosure.negative t238 l238
def l258 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t259 := AffineClosure.positive t258 l258
def t260 := AffineClosure.negative t258 l258
def l260 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t261 := AffineClosure.positive t260 l260
def t262 := AffineClosure.negative t260 l260
end W113Vega13.C04

namespace W113Vega13.C04.N157
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t157.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x69eaf,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x6daba,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,79023,0x100101211000,[.raw 2 0x37ddd7f 17 0x13102052f0a22021d0218021604150f0d]⟩,⟨2,18138,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52f0a22021d0218021604150f0d013102]⟩,⟨2,19790,0x1000010121100,[.raw 2 0x1ff775f 24 0x135020329012702261e21661d0a1b141a0a160a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t157.length) := [(5145,0,0),(11669,0,1),(12955,0,2),(11725,0,3),(11252,0,4),(11676,0,5),(14259,0,6),(11566,0,7),(12577,0,8),(11711,0,9),(11777,0,10),(12375,0,11),(12369,0,12),(7176,1,1),(13712,1,2),(11280,1,3),(10885,1,4),(11143,1,5),(12126,1,6),(11217,1,7),(11984,1,8),(11298,1,9),(10912,1,10),(11466,1,11),(11952,1,12),(6336,2,2),(11679,2,3),(11962,2,4),(11924,2,5),(10713,2,6),(11752,2,7),(11015,2,8),(11647,2,9),(11943,2,10),(11509,2,11),(11200,2,12),(5812,3,3),(12472,3,4),(12287,3,5),(12135,3,6),(12967,3,7),(12755,3,8),(11537,3,9),(12903,3,10),(11551,3,11),(12057,3,12),(0x8bc6a,3,47),(0x7f51f,3,55),(6360,4,4),(12617,4,5),(11849,4,6),(11857,4,7),(12399,4,8),(11439,4,9),(12553,4,10),(12769,4,11),(11412,4,12),(6170,5,5),(13052,5,6),(12068,5,7),(10702,5,8),(12926,5,9),(12849,5,10),(12188,5,11),(11640,5,12),(4797,6,6),(12598,6,7),(12140,6,8),(12386,6,9),(12472,6,10),(11820,6,11),(12123,6,12),(0x1bd7dc,6,53),(5522,7,7),(12552,7,8),(12160,7,9),(0xf04012,7,10),(13450,7,11),(12496,7,12),(6482,8,8),(12654,8,9),(10145,8,10),(12084,8,11),(13635,8,12),(6086,9,9),(13230,9,10),(11904,9,11),(12231,9,12),(0xaa012,9,36),(6318,10,10),(13396,10,11),(11227,10,12),(0x18e2d0,10,27),(0x3e11ad,10,35),(71014,10,37),(0x21fea,10,52),(0x462e9d,10,54),(0x3fc273,10,55),(5541,11,11),(11821,11,12),(0x19bd6,11,43),(6718,12,12),(0x3611c,13,40),(47996,13,43),(0x1dbf5,14,29),(40065,14,43),(0x6abf1,14,50),(36553,15,43),(53921,16,43),(0x1c192,21,53),(0x28c7f,22,53),(0x75ca5,23,53),(16014,24,43),(24845,25,25),(6037,25,43),(42374,25,47),(87742,25,51),(0x1b5f8,25,53),(0x35968,27,52),(85584,28,29),(0x2e1e6,28,49),(73771,29,31),(0x42bff,29,32),(0x1b1545,29,35),(12118,29,47),(22462,29,49),(23658,29,50),(67443,29,51),(0x29061,29,52),(84939,29,54),(37268,31,45),(0x32321,31,49),(52095,31,51),(0x1cb66,31,52),(2649,31,53),(0x1cb51,32,49),(0x2536e,32,52),(29553,35,43),(0x2148b6,35,50),(25349,35,51),(0x1fdc40,35,52),(0x1b0dd6,37,40),(1598,38,43),(556,39,45),(0x1fdb8,40,46),(0x2271a6,40,47),(0x40751,40,49),(0x27b76,40,51),(0x880cd,40,52),(0x91770,40,55),(1998,43,43),(9046,43,45),(79173,43,47),(22440,43,52),(0x1cea7,45,52),(33324,45,54),(44050,49,49),(0x278e5,49,50),(0xbf86b,49,51),(0x17efd0,50,53),(91603,50,55),(0x18f3c,51,55),(0x5e8f1,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(32,![25,2,-7,8,-20,24,-40,-28,3,-4,-7,28,-7]),(250,![34,21,-16,-13,6,-3,-40,37,10,2,15,-39,7]),(53153,![0,1,0,-1,2,-3,2,2,1,0,-1,-3,4]),(95,![24,11,-12,6,-15,-18,-8,-1,21,-3,-40,8,24]),(14922,![0,2,-2,0,0,-3,-1,3,4,1,-2,-4,4]),(1260,![4,22,-15,-4,3,-31,-13,27,40,13,-16,-36,38]),(93933,![1,1,0,0,1,0,0,0,-4,3,0,-1,1]),(370,![3,-3,0,-40,6,15,5,29,-12,-24,18,-14,4]),(38487,![1,2,-1,-2,-1,-1,3,4,1,0,-1,-4,3]),(1541,![10,16,-7,-15,-13,-6,27,40,6,4,-13,-38,27]),(257,![29,13,-12,22,11,-22,-12,-7,-24,25,-40,11,13]),(44207,![1,0,0,-3,4,-1,-1,1,-4,1,4,-1,1]),(42,![18,8,-5,-12,-40,22,0,-20,-13,29,19,2,7])]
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
theorem conclusion : AffineWireTree.Solves t157 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N157

namespace W113Vega13.C04.N158
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t158
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t158.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x61e8f,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x4f620,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,3556,0x2110010000111,[.raw 2 0x35f7fd5 10 0x12f020137012e012806]⟩,⟨2,55736,0x100101211000,[.raw 2 0x37ddd7f 17 0x13102052f0a22021d0218021604150f0d]⟩,⟨2,340,0x1110012000110,[.raw 2 0x15f7fd7 8 0x137020704012802]⟩,⟨2,87085,0x1110010200110,[.raw 2 0x15f7fd7 21 0x19361934192f192d012b0129192564234b11012802]⟩,⟨2,0x1f073,0x1000010121100,[.raw 2 0x1ff775f 24 0x135020329012702261e21661d0a1b141a0a160a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t158.length) := [(1295,0,0),(2375,0,1),(3271,0,2),(2104,0,3),(3635,0,4),(3782,0,5),(3366,0,6),(2242,0,7),(2181,0,8),(3892,0,9),(2618,0,10),(2920,0,11),(3839,0,12),(0x71d02,0,50),(0xc5dba,0,52),(0x56476,0,55),(1471,1,1),(3097,1,2),(2334,1,3),(3826,1,4),(2897,1,5),(3689,1,6),(2799,1,7),(2775,1,8),(3681,1,9),(2342,1,10),(2216,1,11),(4598,1,12),(1692,2,2),(3478,2,3),(2661,2,4),(3415,2,5),(2783,2,6),(3152,2,7),(3158,2,8),(2832,2,9),(3509,2,10),(3671,2,11),(2433,2,12),(1006,3,3),(3798,3,4),(3962,3,5),(3344,3,6),(1583,3,7),(1986,3,8),(3805,3,9),(2477,3,10),(3063,3,11),(3956,3,12),(0x3d8de,3,34),(0xc807a,3,47),(1687,4,4),(2319,4,5),(2837,4,6),(3846,4,7),(3933,4,8),(2649,4,9),(3525,4,10),(3099,4,11),(2817,4,12),(2139,5,5),(1836,5,6),(2639,5,7),(2983,5,8),(2660,5,9),(4372,5,10),(4748,5,11),(1123,5,12),(2144,6,6),(4650,6,7),(4061,6,8),(2978,6,9),(2550,6,10),(2044,6,11),(3929,6,12),(1521,7,7),(2544,7,8),(4151,7,9),(1528,7,10),(1482,7,11),(5275,7,12),(0x145760,7,22),(0x159c4d,7,29),(0x89fe83,7,50),(0x2d268c,7,55),(1271,8,8),(3830,8,9),(1984,8,10),(2106,8,11),(4804,8,12),(1425,9,9),(3564,9,10),(3020,9,11),(2710,9,12),(1594,10,10),(3788,10,11),(2913,10,12),(0xde764,10,27),(18496,10,31),(0x45d3d2,10,35),(0x16d345,10,53),(0x228e8b,10,54),(2412,11,11),(1659,11,12),(1968,12,12),(67767,13,40),(16632,13,43),(76583,14,43),(21469,15,43),(57242,16,43),(56859,18,40),(6045,18,43),(77875,21,53),(23570,22,24),(0x2691a,22,46),(0x36420,22,48),(0x1f8c9,22,53),(81341,23,25),(0x3ad4a,24,40),(38890,24,52),(94328,25,25),(30140,25,47),(0x93dbe,25,53),(51024,25,55),(0x374f0,27,29),(53499,27,50),(0x662ac,27,52),(0x91ac5,27,53),(59101,27,55),(0x32cdc,29,29),(21659,29,31),(0x244685,29,35),(0x1c50e,29,40),(0x20c22,29,49),(0x48adb,29,53),(0x1312c4,29,54),(9454,30,53),(795,31,31),(0x6df37,31,35),(0x5640f,31,49),(74271,31,53),(71358,32,35),(0x24bfd,34,53),(0x14cae4,34,55),(0x15b065,35,35),(1201,35,43),(10690,35,53),(0x2d77c5,35,54),(0xd5238,36,46),(0xef44a,37,40),(0x6c1ad,40,46),(0x21bc0a,40,47),(49562,43,45),(51321,43,46),(59295,43,47),(53723,43,52),(21928,43,55),(0x19d61,47,50),(0x5475c,47,55),(0x523b3,49,49),(0x1a7040,49,51),(99857,49,52),(0x41c19,49,54),(0x86f62,49,55),(0xa66e0,51,52),(0x40a3a,52,54),(0x140793,53,53),(0x1244d3,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1282,![6,-20,14,-1,-15,33,-17,-18,-19,-2,15,36,-40]),(445,![30,26,-8,39,-24,-21,-11,40,35,-25,24,9,-32]),(68367,![1,1,-1,0,-1,0,-2,-3,2,-1,-2,0,4]),(816,![5,7,-2,-11,-11,-28,38,40,12,6,-24,-33,24]),(3279,![2,1,-1,-3,4,-1,-3,1,-2,2,1,-2,1]),(392,![19,12,-12,-28,40,-10,-27,5,-16,23,6,-16,5]),(186,![18,2,5,3,-40,31,-15,6,-9,28,13,-21,11])]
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
theorem conclusion : AffineWireTree.Solves t158 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N158

namespace W113Vega13.C04.N159
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t159
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t159.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2210f1dd7769be94c7c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0xb755ab153216b53a2ac,0x2110010001110,[.raw 2 0x35f7f57 21 0x1340232361932192d012b012a141d14170a126411]⟩,⟨2,0x911d1014b3864af5d64,0x1110010001120,[.raw 2 0x15f7f5f 11 0x13402012b012919281907]⟩,⟨2,0x10d5f3f9eb7f457df3fa,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020131020904]⟩,⟨2,0xff8c4e828c0e326cc94,0x1001000111200,[.raw 2 0x1f7f57f 17 0x13302052f0a240220021f041b02190f0d]⟩,⟨2,0x1535f3c04e015832bf9e,0x1001010121100,[.raw 2 0x1f7775f 19 0x1300205360535053414240a23021f081d0f0f]⟩,⟨2,0x5622d68c8471229dc08,0x200101111000,[.raw 2 0x3fdd57f 8 0x13102012f020904]⟩,⟨2,0xccdfc0e3a833f73fd0c,0x100101211000,[.raw 2 0x37ddd7f 17 0x13102052f0a22021d0218021604150f0d]⟩,⟨2,0xe8387ac7832fd1ca66,0x1000010121100,[.raw 2 0x1ff775f 24 0x135020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x83e3a00d943457c7922,0x2110110001110,[.raw 2 0x35d7f57 19 0xa340a24011d011b0118011401120a0f013602]⟩,⟨2,0xec2b73b4f78cb92eb16,0x110101020011,[.raw 2 0x35ddff5 19 0x5360535053414240a23021f081d0f0f013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t159.length) := [(0x27675b1d8786cae102f32,3,47),(0x529194cf867f084d0d86,7,50),(0xb508d802c2c8d54cd55c,10,35),(0x1f65e7f253670daedd6,13,43),(0xfbfbc0e6ca7c348c094,14,46),(0x290c9844b5ea59e2b42,15,52),(0x7f249ffbf801cb6d2ea,18,45),(0x2d6b9d6053c69fbe5c58,18,49),(0x16a2585eb505b04b08a4,18,52),(0xae5a2b2841d37a118f0,19,52),(0x1378eb1ab2392d1c70be,19,54),(0x3485a6a491710bbb480c,22,29),(0x534226c21499371eb398,22,34),(0x2f5c8c0f4a8a21faa36c,22,35),(0x129a4ee6d0c99d8594e4,22,50),(0x33a38c0a020df4a0334c,22,53),(0x26d2e8d1514922851ea,23,46),(0x522165981e027d9dbfb6,23,54),(0xf28e8f6ca47a7743922,24,46),(0x2a59b44e175bae9b0832,24,51),(0x971a3a22b3f81a93538,25,25),(0x7445952dd2055e13b0c,25,29),(0xdb6e60791e75594fbe4,25,31),(0xcdd7dd91ddb3f45cc10,25,50),(0x5de82d3866fd9ed1052,26,50),(0x1479bd3a30d7bf4df06,27,39),(0x1ac9d325fb7d00dd5a30,27,50),(0x96ebaedd2e3c958a3c2,27,51),(0x94b909569029ba06366,27,54),(0x17b8d5ba58e813c9d4c,28,35),(0x8257e9c0e77ade220e0a,28,49),(0x2dcf95048dbd4ab59de4,29,29),(0x45e676ac6647379db8d4,29,34),(0x192b25448a114822ee30,29,35),(0x48f50d9fc1d670494a,29,39),(0x7484a2b0516944c10c,29,43),(0x5b3bb731ef1d74b50bca,29,49),(0x39cf3f41e698f0a79014,29,50),(0xf0f89a021f5bed3fd60,29,52),(0xd5311333a91d48e1ada,29,54),(0x16feafec33ac60b0283a,30,50),(0x1d9b1160548fc8bf8c,31,39),(0x18b9760fc8c17f44fc4e,31,40),(0x1162595ebcd934f8a2,31,43),(0x618f45035a5174ada7f6,31,50),(0x40d66f2c5f283b24bb96,31,52),(0x98c4c77769326e1009e,31,54),(0x85a84645fae53ed27c,32,43),(0x12587b52887e27be61a6,32,49),(0x30c635f97908fa50c948,33,52),(0x1a112b7523719ca6875c,34,34),(0x62a97735f3e77022bb36,34,50),(0x2ac28e2e4cdb3b161ea,34,51),(0x43eaa5d0602e76433fc4,34,52),(0xfc65bf9f37df6b067658,36,36),(0xcd2867956ff62c1da71a,36,54),(0x21bb7ea1ee1756afad8,39,45),(0x24e7a4a0248811d5f2,39,49),(0x4d33f14e048c78ecd0f,39,53),(0x54a92284b4f8719e5160,40,53),(0x5727c8a418af3f8e1,41,43),(0x808f006d113f280ae6,41,50),(0x2df6653f4f92e494f6d,41,52),(0x743e90704ca1ff9893,41,54),(0x5435d04f7052a7a7bd,42,43),(0x85f93eb931f74ebed,43,43),(0x25dbaac9ca405da4dca,43,45),(0x37079ab1436c3c286e2,43,47),(0xee1cf15b9f2a68e2beb,43,49),(0x6c4705e25775a2682da,43,54),(0x2b833e544907885d8f3f,45,46),(0x2247730a1e0a510ea4b,45,51),(0x35a1950b9d62abeb23b9,45,52),(0x43f4aa527771a7611df7,46,50),(0x322fca8d2b35b5b84861,46,54),(0x11b3457fff50372ed027,47,52),(0x52abd50ee318f9c80e5b,47,54),(0x4f5d11bd37aaa9d9001,49,51),(0x5618098677c6cbc205da,49,52),(0x2259f41837de27adf190,51,53),(0x75176cb221d6204ce5c3,53,53)]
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
theorem conclusion : AffineWireTree.Solves t159 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N159

namespace W113Vega13.C04.N161
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t161.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4e75b,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x3cf81,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x2b2ed,0x1001000111200,[.raw 2 0x1f7f57f 17 0x13302052f0a240220021f041b02190f0d]⟩,⟨2,0x1f406,0x1002010111100,[.raw 2 0x1ff755f 6 0x13002013502]⟩,⟨2,40204,0x1000210111100,[.raw 2 0x1ff755f 8 0x130022404013502]⟩,⟨2,29471,0x110111000211,[.raw 2 0x35d5ff5 17 0x52f0a240220021f041b02190f0d013302]⟩,⟨2,25450,0x200101111000,[.raw 2 0x3fdd57f 10 0x1310201350130012f06]⟩,⟨2,28892,0x100101211000,[.raw 2 0x37ddd7f 17 0x13102052f0a22021d0218021604150f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t161.length) := [(13732,0,0),(27274,0,1),(27540,0,2),(27909,0,3),(27214,0,4),(27608,0,5),(27236,0,6),(27332,0,7),(26932,0,8),(27110,0,9),(27938,0,10),(27497,0,11),(27003,0,12),(84312,0,47),(0x78e4a,0,49),(13651,1,1),(27220,1,2),(27069,1,3),(27460,1,4),(27229,1,5),(27244,1,6),(27248,1,7),(27553,1,8),(27614,1,9),(27100,1,10),(27369,1,11),(27403,1,12),(13852,2,2),(27911,2,3),(27007,2,4),(27325,2,5),(27619,2,6),(27345,2,7),(26875,2,8),(26991,2,9),(27691,2,10),(27482,2,11),(27220,2,12),(14266,3,3),(0x1ecca8,3,4),(27547,3,5),(27650,3,6),(27280,3,7),(26483,3,8),(26586,3,9),(27936,3,10),(27779,3,11),(27295,3,12),(0x110918,3,45),(0xcd80c,3,46),(0x169e67,3,47),(0x141f93,3,49),(13836,4,4),(27300,4,5),(26873,4,6),(27136,4,7),(27828,4,8),(27888,4,9),(26735,4,10),(27336,4,11),(27537,4,12),(0x2b6e76,4,52),(13752,5,5),(27047,5,6),(27163,5,7),(27226,5,8),(27425,5,9),(27412,5,10),(27681,5,11),(27323,5,12),(14211,6,6),(27840,6,7),(27202,6,8),(26606,6,9),(27263,6,10),(26886,6,11),(27835,6,12),(0x9741f,6,46),(13746,7,7),(27498,7,8),(27116,7,9),(26985,7,10),(27200,7,11),(27789,7,12),(0xa6442,7,22),(0x3a147,7,50),(0x31b80,7,53),(0x20f18c,7,54),(13957,8,8),(27794,8,9),(26953,8,10),(26944,8,11),(27422,8,12),(14001,9,9),(26995,9,10),(27308,9,11),(27201,9,12),(13595,10,10),(27993,10,11),(27670,10,12),(0x298269,10,46),(0xa1416,10,53),(13794,11,11),(26825,11,12),(13566,12,12),(53225,12,43),(22471,13,43),(21079,14,43),(25987,14,54),(16180,16,43),(47,17,43),(0x44a94,18,49),(6765,19,43),(0x8c970,23,25),(0x7bb58,23,54),(0x1af91,24,25),(0xa2128,24,54),(94096,25,31),(5326,25,43),(0x3696e,25,45),(0x3eb75,25,47),(15141,25,49),(0x42dd4,25,51),(0x50976,25,52),(0x49098,26,52),(0x65a80,27,35),(0x2a206,27,54),(0x1f28b,28,35),(73372,29,29),(0xa2a40,29,34),(0x232d98,29,35),(0x79f69,29,40),(0x3bb47,29,49),(0x3df1e,29,53),(0x1a007,31,31),(0xd620b,31,35),(0x3d09f,31,50),(0x4c372,31,54),(43669,32,34),(57590,32,35),(68979,33,49),(0x189405,34,35),(0x1664de,34,51),(0x265e5,34,52),(0x4ce7dc,35,35),(89869,35,43),(0xac311,35,49),(0x1f3221,35,50),(0x9f8f4,35,54),(57042,36,43),(0x2b87d,36,52),(44910,37,43),(0x776cb,40,45),(0xd58a5,40,46),(0x140922,40,47),(0x314b3,40,49),(0x2ea4e,40,51),(0x15a452,40,52),(69529,43,45),(36178,43,47),(0x1fa08,43,52),(0x857ec,45,53),(0x369f3,46,51),(0x1a94d7,47,54),(0x2e18f,49,49),(0x83fd1,49,51),(0x12e6c1,49,54),(0x115da7,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(707,![20,-8,5,-3,-19,-8,-4,-18,5,0,-40,22,34]),(8919,![3,1,-1,1,4,-2,-2,-1,0,-3,0,-1,1]),(37638,![1,0,0,1,1,1,-4,-2,-1,2,1,2,-2]),(58,![12,1,0,7,6,15,-40,-20,-8,16,10,23,-17]),(721,![17,-10,19,40,-24,4,16,1,-27,-27,21,12,-1])]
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
theorem conclusion : AffineWireTree.Solves t161 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N161

namespace W113Vega13.C04.N162
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t162
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t162.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3a583,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,95344,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,17861,0x1210010000111,[.raw 2 0x1df7fd5 10 0x12f0201350131013006]⟩,⟨2,0x5fc98,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020136020a04]⟩,⟨2,4338,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201360135013206]⟩,⟨2,17127,0x1211010000111,[.raw 2 0x1d77fd5 10 0x1350130012f06013102]⟩,⟨2,37647,0x1110200000110,[.raw 2 0x15fffd7 14 0x1350134012d0601360132012806]⟩,⟨2,56166,0x1011010200111,[.raw 2 0x1d77fd5 17 0x52f0a22021d0218021604150f0d013102]⟩,⟨2,2376,0x1010120101100,[.raw 2 0x1ddf75f 6 0x13202013602]⟩,⟨2,61729,0x100101211000,[.raw 2 0x37ddd7f 17 0x13102052f0a22021d0218021604150f0d]⟩,⟨2,76090,0x101201010011,[.raw 2 0x377ddf5 10 0x1360135012c06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t162.length) := [(6018,0,0),(12844,0,1),(13038,0,2),(11907,0,3),(11545,0,4),(12007,0,5),(11971,0,6),(11804,0,7),(12004,0,8),(11876,0,9),(11729,0,10),(12165,0,11),(12292,0,12),(0x40dc1,0,52),(5967,1,1),(11606,1,2),(11981,1,3),(13051,1,4),(11955,1,5),(11825,1,6),(12124,1,7),(11976,1,8),(12150,1,9),(12169,1,10),(11863,1,11),(11624,1,12),(5912,2,2),(12067,2,3),(12910,2,4),(11862,2,5),(12235,2,6),(11990,2,7),(11881,2,8),(11942,2,9),(11827,2,10),(11884,2,11),(12032,2,12),(6147,3,3),(12003,3,4),(12231,3,5),(12376,3,6),(12267,3,7),(12220,3,8),(12249,3,9),(12288,3,10),(12241,3,11),(12283,3,12),(5907,4,4),(12006,4,5),(11951,4,6),(12075,4,7),(12000,4,8),(12070,4,9),(12166,4,10),(11936,4,11),(11840,4,12),(6185,5,5),(12095,5,6),(12251,5,7),(12369,5,8),(12257,5,9),(12291,5,10),(12354,5,11),(12259,5,12),(6355,6,6),(12256,6,7),(12107,6,8),(12216,6,9),(12201,6,10),(12217,6,11),(12463,6,12),(6160,7,7),(12247,7,8),(12356,7,9),(12441,7,10),(12227,7,11),(12092,7,12),(0xdc940,7,50),(6177,8,8),(12247,8,9),(12293,8,10),(12336,8,11),(12260,8,12),(6187,9,9),(12389,9,10),(12200,9,11),(12132,9,12),(6293,10,10),(12184,10,11),(11969,10,12),(0x116751,10,22),(0x49c86f,10,34),(0xf04cf,10,54),(6194,11,11),(12442,11,12),(6377,12,12),(31974,14,40),(8920,14,43),(0x3157a,14,50),(0x5a242,14,52),(11517,16,43),(19361,17,43),(0x4b1de,18,35),(4822,18,43),(6194,18,51),(10051,22,25),(0x5a079,22,31),(37921,22,35),(0x6bb33,22,47),(0xc1046,22,51),(0x6b098,22,54),(0x105d7d,23,51),(7092,24,43),(0x2ba87,25,25),(0x2bf1a,25,31),(85405,25,35),(95199,25,52),(11745,26,35),(0x390b3,27,49),(0x3d886,29,31),(0x221bd,29,34),(8849,29,35),(0x123cb6,31,36),(751,31,43),(0x34586,31,45),(0xf0cf8,31,49),(0x1040bd,31,50),(0x5d877,31,53),(0x89040,32,49),(66919,34,35),(0x8e889,34,49),(0x111e7e,34,53),(0x2d9058,35,36),(0x245db,35,40),(9698,35,41),(0x12d91f,35,46),(0xb1902,35,49),(0x1398c3,35,53),(0x477b68,36,54),(0x74dd9,37,40),(1758,39,43),(0x1bbd42,40,46),(0xfa297,40,47),(0xbc815,40,52),(0x19564f,40,53),(0xf7cad,40,54),(15887,43,44),(21835,43,45),(0x1f16a,43,47),(46800,43,50),(0x213d8,43,51),(56636,43,53),(73055,44,47),(0x143ed6,45,50),(0x32c16,45,51),(0x135c20,47,49),(68293,47,50),(0x205463,47,51),(0x41ceca,49,51),(0x9d527,49,53),(0x1084aa,50,50),(0xc314f,50,51),(0x904d7,51,53),(0x5ec77,52,52),(0x3996a,52,53),(0x19f25e,52,54),(0x13a0c3,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23568,![3,-2,2,0,-2,-1,2,-2,-1,-2,-3,1,4]),(657,![30,-23,21,-1,-21,-7,19,-19,-6,-19,-35,11,40]),(607,![17,7,-13,-13,-7,17,-40,-10,15,-5,-9,13,0]),(38296,![0,2,-2,0,1,0,1,4,0,-1,-4,-2,2])]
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
theorem conclusion : AffineWireTree.Solves t162 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N162

namespace W113Vega13.C04.N165
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t165.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0xe860b84,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020131020904]⟩,⟨2,0xdb99fe9,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x6473400,0x1110010000211,[.raw 2 0x15f7ff5 11 0x12f02012b192801261907]⟩,⟨2,0x7f47397,0x1001000111200,[.raw 2 0x1f7f57f 30 0x1330232344b2f322d022b022919251420501f1e1b0a190a0d320701fa19]⟩,⟨2,0x4abd7f5,0x1000010201110,[.raw 2 0x1ff7f57 31 0x1360202de3402c52f0a2b012a0b290d26322332220a201e1d01f01c05bc17]⟩,⟨2,0xc739f06,0x1000010101120,[.raw 2 0x1ff775f 24 0x136020329012702261e21661d0a1b141a0a160a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t165.length) := [(0x5bd30,0,0),(0xb83cb,0,1),(0xb86f5,0,2),(0xb7f93,0,3),(0xb7cf3,0,4),(0xb81ae,0,5),(0xb7e4d,0,6),(0xb7ecb,0,7),(0xb7b02,0,8),(0xb7fa2,0,9),(0xb80cb,0,10),(0xb8270,0,11),(0xb7a86,0,12),(0x3f592333,0,54),(0x5c3e2,1,1),(0xb7eb0,1,2),(0xb7f92,1,3),(0xb83d0,1,4),(0xb7c0b,1,5),(0xb7f7c,1,6),(0xb7db2,1,7),(0xb7aff,1,8),(0xb7c9d,1,9),(0xb7bee,1,10),(0xb804d,1,11),(0xb7a81,1,12),(0x5be3f,2,2),(0xb7e6d,2,3),(0xb81c8,2,4),(0xb7d4f,2,5),(0xb7e34,2,6),(0xb7eef,2,7),(0xb82a8,2,8),(0xb7e40,2,9),(0xb7e5c,2,10),(0xb7b97,2,11),(0xb8240,2,12),(0x5c145,3,3),(0xb8284,3,4),(0xb7c2e,3,5),(0xb7f82,3,6),(0xb81fb,3,7),(0xb83c3,3,8),(0xb7f24,3,9),(0xb80dc,3,10),(0xb7db3,3,11),(0xb824a,3,12),(0x3e70421,3,45),(0x5bf06,4,4),(0xb7e63,4,5),(0xb8182,4,6),(0xb7f43,4,7),(0xb7f9a,4,8),(0xb7d5d,4,9),(0xb7e28,4,10),(0xb8347,4,11),(0xb7cd0,4,12),(0x5c090,5,5),(0xb80d9,5,6),(0xb7fe3,5,7),(0xb829a,5,8),(0xb8279,5,9),(0xb7edf,5,10),(0xb7bb0,5,11),(0xb8722,5,12),(0x5c049,6,6),(0xb80a2,6,7),(0xb7dc3,6,8),(0xb820b,6,9),(0xb8068,6,10),(0xb8041,6,11),(0xb7ff9,6,12),(0x5c038,7,7),(0xb8275,7,8),(0xb7e64,7,9),(0xb8038,7,10),(0xb818f,7,11),(0xb801f,7,12),(0x1c87168e,7,13),(0x423f5497,7,29),(0x143efd,7,39),(0x2787f3f93,7,50),(0x266f2a8,7,51),(0x82de366d,7,53),(0x5bf99,8,8),(0xb81f6,8,9),(0xb86c9,8,10),(0xb8382,8,11),(0xb7b04,8,12),(0x5bea2,9,9),(0xb7d8b,9,10),(0xb82d6,9,11),(0xb8141,9,12),(0x5bfb2,10,10),(0xb7e4b,10,11),(0xb84cb,10,12),(0x5bbc2,11,11),(0xb8904,11,12),(0x5bbc4,12,12),(0x988296,12,45),(0x1c75d6cc,12,47),(0xe3b310f,13,14),(0x34006be,13,23),(0x27a1fc8,13,24),(0x1767fc04,13,31),(0x3b04fb8,13,45),(0x219bb2b7,13,48),(0x2e65a11b,13,52),(0x1ddf7b0,14,29),(0x6639af,14,38),(0x15899fa3,14,45),(0x13db8b9,14,46),(0xbc99ca,14,47),(0x1c6f4ca,14,49),(0xb6f2e9e,14,50),(0xce1f05a,14,54),(0x7a251b2,18,47),(0xe653db6,21,54),(0x6a44c2f,22,45),(0xecd9eeb,23,47),(0x10e8d0b6,23,54),(0x24c5d407,24,54),(0x28fdb2e,25,47),(0x227d5794,25,54),(0xaedeee7,26,47),(0x96a3cec,26,54),(0x89efbd9,29,31),(0x26b9f47,29,43),(0x23ddd12,29,45),(0x34ac534c,29,48),(0x2c14150,29,52),(0xe4588d,31,38),(0x5f8278,31,39),(0x3dee4eb,31,45),(0xb158fa7,31,49),(0x17442755,31,50),(0x5e8d249a,31,54),(0x49a7560,32,50),(0x35e0aef,33,47),(0x15c8c110,35,46),(0xf9db3a7,35,50),(0x99db229,37,51),(0x5bc9bb,38,43),(0x57a64b0,38,51),(0xbb1dab,38,52),(0x2ebbcc,39,43),(0x243f968,39,52),(0x98d41b,42,49),(0x2d5beea,43,45),(0x61c5b02,43,47),(0x1b4c23e,43,49),(0x5c4912,43,50),(0xb4a3de,43,53),(0x2bfcb11c,45,46),(0xc745a99,45,47),(0x124e8fa7,45,53),(0xea557a8,45,54),(0x4abc80c3,46,51),(0x2f488373,46,52),(0x28ed5205,46,53),(0x564e21,47,51),(0x380bde52,47,54),(0x189909fe,48,50),(0x2b7584e9,49,49),(0x43e67b5f,49,50),(0x39dd1f09,49,51),(0x29608a66,49,52),(0x1bc2a875,50,52),(0xbfeec44b,51,54),(0x28fcaf77,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xe0912,![20,10,-18,-16,21,-23,1,-6,24,-20,-29,-30,40]),(0x2b98dd2,![1,1,-1,0,-1,-3,1,1,4,0,-4,0,2]),(56868,![14,-21,-5,-40,-35,35,9,-14,-10,22,-11,-8,26]),(0x1949b,![4,14,-8,-12,31,-16,-10,12,-16,33,8,-40,20]),(0xe6fd8,![22,0,-13,-11,-22,-10,13,-3,27,6,-17,-26,40]),(0x147c69,![5,40,-21,-12,27,-13,13,-5,-31,6,-26,-5,0])]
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
theorem conclusion : AffineWireTree.Solves t165 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N165

namespace W113Vega13.C04.N167
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t167.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x55288,0x201101111000,[.raw 2 0x3f5d57f 8 0x131020904012f02]⟩,⟨2,78990,0x1110010201110,[.raw 2 0x15f7f57 21 0x1931322f192e012b01273223320a32033211013402]⟩,⟨2,709,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907012f02]⟩,⟨2,0x3245c,0x100100121100,[.raw 2 0x37df75f 10 0x137020b040135020704]⟩,⟨2,87929,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,66777,0x1110010001112,[.raw 2 0x15f7f57 8 0x12f020304013402]⟩,⟨2,28533,0x100110121100,[.raw 2 0x37d775f 10 0x137020b020706013502]⟩,⟨2,12576,0x100111200,[.raw 2 0x3fdf57f 26 0x13702042a012703261e210a1f1e1a0a160a126a0e1e0d02d415]⟩,⟨2,37695,0x1001010121100,[.raw 2 0x1f7775f 21 0x130020537053505320a310a2f021f061d02190f11]⟩,⟨2,74197,0x1001110121000,[.raw 2 0x1f5777f 31 0x12e025f372d362d3505342d31322f022b642304210220121f140e160d691b]⟩,⟨2,50208,0x1000010121110,[.raw 2 0x1ff7757 29 0x193719321e310a30192f0f2e022b0a230a1902160e0d3c033219013602]⟩,⟨2,2493,0x1110001020011,[.raw 2 0x15fdff5 14 0x1350131012f0601370209020706]⟩,⟨2,5168,0x1111001020011,[.raw 2 0x157dff5 27 0x323519331931322f012b01270a1d0a1c0a12140d64150137020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t167.length) := [(11012,0,0),(22017,0,1),(22163,0,2),(22091,0,3),(22257,0,4),(21944,0,5),(21965,0,6),(21893,0,7),(22216,0,8),(22384,0,9),(22507,0,10),(22695,0,11),(21843,0,12),(10975,1,1),(22336,1,2),(22280,1,3),(22136,1,4),(22075,1,5),(21808,1,6),(21986,1,7),(22237,1,8),(22281,1,9),(22320,1,10),(22522,1,11),(21874,1,12),(11100,2,2),(22180,2,3),(21934,2,4),(22377,2,5),(22368,2,6),(22254,2,7),(22223,2,8),(21869,2,9),(21734,2,10),(21582,2,11),(22250,2,12),(11077,3,3),(22056,3,4),(22194,3,5),(22192,3,6),(22216,3,7),(22110,3,8),(22145,3,9),(0x8b3c4,3,10),(22044,3,11),(22230,3,12),(0x3fb4c9,3,35),(6770,3,39),(0x8d14ce,3,47),(0x57c68a,3,49),(0x5b014,3,50),(11237,4,4),(21851,4,5),(22210,4,6),(21920,4,7),(22305,4,8),(22033,4,9),(22226,4,10),(22346,4,11),(22106,4,12),(11205,5,5),(21949,5,6),(22229,5,7),(21920,5,8),(22594,5,9),(22429,5,10),(22275,5,11),(21901,5,12),(10845,6,6),(21998,6,7),(22081,6,8),(22485,6,9),(22560,6,10),(22920,6,11),(21964,6,12),(11175,7,7),(22057,7,8),(22317,7,9),(22214,7,10),(22430,7,11),(22276,7,12),(48736,7,39),(11074,8,8),(21992,8,9),(22133,8,10),(22243,8,11),(22223,8,12),(11131,9,9),(22045,9,10),(21457,9,11),(22075,9,12),(32577,9,39),(10953,10,10),(21382,10,11),(22218,10,12),(10460,11,11),(22768,11,12),(11265,12,12),(0x20530,13,22),(215,13,43),(0x44cda,13,50),(41206,14,43),(0x2809b,14,55),(16889,18,49),(0x332a1,18,55),(25048,22,29),(10057,22,39),(97599,22,46),(38999,22,49),(29351,22,50),(81924,22,53),(0x138551,22,55),(0x3cd9a,23,55),(0xe1ceb,24,55),(0x198b4,25,29),(5440,25,39),(0xc37c8,25,46),(0x1bd66,27,53),(45895,29,29),(0xb23a2,29,35),(8131,29,39),(0x44c5f,29,49),(0x5a4cd,29,50),(61780,31,34),(4320,31,43),(0x9a99e,31,46),(0x7947f,31,47),(45935,31,49),(0x957db,31,50),(61001,31,53),(0x47b7d,31,55),(3286,32,43),(0x11c38c,34,53),(0x34cd2f,34,55),(38631,35,39),(38943,35,43),(0x37d658,35,46),(12957,36,43),(22511,36,50),(10282,37,43),(9494,39,40),(74930,39,46),(64131,39,55),(8335,42,53),(4570,43,43),(87441,43,47),(0x3713d,43,49),(65101,43,50),(26480,43,53),(53845,43,54),(0x35034,46,50),(0x3c979,46,52),(0x1321f8,46,53),(0x1528bf,46,55),(0x2500a,47,47),(0xd75a9,47,50),(0x3216c,47,53),(0x13fddd,47,55),(0x18f0fb,49,50),(0x2f118a,49,54),(0x1f4839,49,55),(0x72688,50,50),(88094,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(67180,![4,1,-2,-2,-1,2,1,1,1,-4,-3,-3,2]),(64944,![1,4,-2,4,3,-4,-3,2,2,-3,1,1,0]),(1619,![7,2,-2,0,-15,36,-1,0,-19,37,18,-24,-40]),(739,![14,14,-16,-2,1,10,25,7,2,-16,-20,-40,11]),(1719,![25,16,-18,-7,28,-22,8,-40,15,-6,20,1,-28])]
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
theorem conclusion : AffineWireTree.Solves t167 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N167

namespace W113Vega13.C04.N171
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t171
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t171.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xa49cf4cbf416127645ff2,0x1001200111000,[.raw 2 0x1f7f57f 31 0x13a0219394b347d2f4b2d032b032932251e2001821f321b1419140d039019]⟩,⟨2,0x7e168722433803f5f2258,0x200101111000,[.raw 2 0x3fdd57f 8 0x13102012f020904]⟩,⟨2,0x7d35ccdb9a3f2a9f330be,0x100101211000,[.raw 2 0x37ddd7f 21 0x131021936192f012b012932220a18141614156411]⟩,⟨2,0xc7892412e432ab340e49c,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013702]⟩,⟨2,0x2ca4f6f2938fc19734f58,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x10dfefd52049a70a0505c,0x1001100211000,[.raw 2 0x1f5fd7f 21 0x13a0205340a2f14230220021f021e021b02190f11]⟩,⟨2,0x21ad483885d1b7e9c5196,0x1110010001211,[.raw 2 0x15f7f75 13 0x12f0203041934012b01261907]⟩,⟨2,0x234220b667e1afe2ec0a,0x1101110200,[.raw 2 0x3f5d5ff 13 0x1934012b01261907012f020304]⟩,⟨2,0x2f5b9344a515913baae6c,0x100110121100,[.raw 2 0x37d775f 8 0x139020b04013502]⟩,⟨2,0x31c656ab9e8c1334636de,0x1000010121110,[.raw 2 0x1ff7757 29 0xf3a19390a3319321e31192f022b0a230a1902160e0d3c033219013602]⟩,⟨2,0x8068db51da44d4b50112,0x110101020011,[.raw 2 0x35ddff5 21 0x5390a350a310a2f14240a23021f081d1911013002]⟩,⟨2,0x727e669e9a94411574a6,0x1011001020011,[.raw 2 0x1d7dff5 8 0x135020139020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t171.length) := [(0x227e7c4be6f14180200af0,3,13),(0x179102080062c82938eb20,3,26),(0x177815d564e4dc0d60916,3,41),(0xc4a42f9b73664d5762cc,13,13),(0x27a2468af9aaa87c65fea,13,47),(0x2b130237f4794a951454e,13,51),(0x3e0df40551630abc2b212,13,55),(0x642594643e5a69de4e198,15,49),(0x159bdfffc499e8013e701e,15,58),(0x3a18ed7843984f2e27c9c,16,53),(0x589a7084d76eb68439dc8,16,57),(0x1659a46a6299680d676516,18,58),(0x2673ae158ef0d1d3fc67a,19,58),(0x3a94b2dc20ccf30865bc,20,35),(0xdd91665cee53df2f2f2,20,43),(0x63e62a0432ecf24c7dfd8,20,50),(0xa882e69bea98026936b04,22,22),(0xeb9b80d2b50b842b4eb10,22,29),(0x285c7e351da95add6be3c4,22,36),(0x17c049acf66e741d2efc6a,22,47),(0x8ca715d19621311f2cf92,22,53),(0x2207a3b81acec975403f96,22,57),(0x8b270212ce25f06ad357a,22,58),(0xf0865c1d9e3958e7e6c4,23,25),(0x9423b6c1e9ac8bde4250,23,43),(0xbc8975d8fd7ceba5da69c,23,57),(0x4e27c8d45b1880af691c,24,43),(0x1860947b8fffe597b10f4,25,25),(0x40149c6def5681e8c1674,25,47),(0xb2534b46ba5cfc9cdabe,25,53),(0xd0ad121d53de19ffda8f6,26,47),(0x6f2031188b88d4c82fba4,26,49),(0x129a837495862ab974c882,26,58),(0x2f1e900b960cf9166aedc,27,35),(0x50c238416ca02b4b4406,27,43),(0xbdcc8f20468dcf1904488,27,49),(0xb93fe1d0c8ca7492b1314,28,34),(0xd83fdb97307bc41b99b8,28,50),(0x753f89811095e97a94b00,29,29),(0x7a6cdcab0c9ee51942fe,29,43),(0x7e12b579a099be35293f4,29,50),(0x7e5bb28ebf5686bde9c94,29,52),(0xce034ead4b0c973131f4a,30,57),(0x6d1cb7548b9b926a3ecb0,31,32),(0x3626631a013091316b60c,31,33),(0x609f8109d211477b967b8,31,36),(0x667f8b9c3187b11872d4a,31,45),(0x1c8d93e02b750e0432d392,31,47),(0x96c3b0120f54c1f36c13e,31,49),(0x170fdc3a741a9e543134c2,31,57),(0x3cdabf6208f79e08e22e,32,57),(0xdbe4e439952c3f6da56f2,32,58),(0x1333c55f811a7077ca53d4,33,47),(0x2793d606fd7cdefeebf6b4,33,49),(0x4ff776923ff5408eca734,33,57),(0x696139c40db926a23ec6c,33,58),(0xd65c8b2e299faa55f89c,35,39),(0x1603cd665fd4e42310cf5a,36,40),(0xe1a399d77e9c6c473208,36,43),(0xad36675ab1cbbd243b2,39,43),(0x956ddac6f4af5be30158,39,47),(0xe5cbef3ee8bbb648e51e,39,51),(0x6836b7a547131c9f78f,41,43),(0x396935e1321d606422808,41,49),(0x398fa25c3c11d7e189ec6,41,53),(0x4d9005c90c96e50a12d6a,41,57),(0xfc2580a8889a38ba535a,42,49),(0x9ff75c03637c4258cebf,42,57),(0x11069139ff1957fa9a6c,43,43),(0x1181585c8aaebf60116ed,43,45),(0xc47518ca6ebc3fc5d195,43,46),(0x9293c797205827d11986,43,50),(0x11f7a5c5b1970bb1e43b65,44,58),(0x1129e761365845e4152c69,46,51),(0x22adfe79572af3269482e6,50,52),(0xb29b76ba1108e44826acd,50,57),(0x3a973ffd512e983174bd7,51,55),(0x3ad0628b1d9112fb6470c,52,52),(0xef64a0effe0833dd509e5,53,55),(0xbec193d22fe9780252a65,57,57)]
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
theorem conclusion : AffineWireTree.Solves t171 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N171

namespace W113Vega13.C04.N173
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t173
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t173.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x127ecdf45adf3738f0f62a0,0x1001120111000,[.raw 2 0x1f5f57f 6 0x12e02013a02]⟩,⟨2,0x33f3b76b359b4986f293f70,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013702]⟩,⟨2,0x1fc09f8f2be1337d7b3320,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13802013a02]⟩,⟨2,0xb3a304c8b4677b907db6ac0,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d02013a0209020306]⟩,⟨2,0xa16707085f9a40b9b68850,0x1001100110200,[.raw 2 0x1f5f5ff 19 0x19361933192e192d012b012a320d013a020304]⟩,⟨2,0x63cd0635f17a1e3d287a920,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020131020904]⟩,⟨2,0xc409c939c73b82d890e91a0,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x420c11f7d89131a6072ce20,0x110121100,[.raw 2 0x3fd775f 24 0x13902553b5f35042b041c26120210020f020e4a0d01be13]⟩,⟨2,0x1d7856500bfd6d1c3af6e10,0x1001110121000,[.raw 2 0x1f5777f 25 0x12e02193a05390a350f330a310a2f052d0a230421061d1e15]⟩,⟨2,0x92233802b9de5bfeecb93f0,0x120100101100,[.raw 2 0x37df75f 8 0x13b020135020704]⟩,⟨2,0x61d8ef36ae175689146f170,0x1110010201110,[.raw 2 0x15f7f57 29 0x193b193219310530322f142e022b01276e231010160d6e037319013402]⟩,⟨2,0xf4a66292e714207e5a6600,0x1101110200,[.raw 2 0x3f5d5ff 13 0x1934012b01261907012f020304]⟩,⟨2,0x279d5c582b903ebdfdffb70,0x110101020011,[.raw 2 0x35ddff5 23 0x53a05390f350f310a2f14240a22021f081d1e13013002]⟩,⟨2,0x38e91d3aadaf6fbe6ced690,0x1001110211000,[.raw 2 0x1f57d7f 26 0x12e02019b3b693a3235022b0a23022128190215021314126e15]⟩,⟨2,0xfa2594d08cdf95a2abce10,0x110001020111,[.raw 2 0x35fdfd5 25 0x193a05390a350f330a310a2f052d0a230421061d1e15012e02]⟩,⟨2,0xfff6840c30531a84b2de10,0x1110001020011,[.raw 2 0x15fdff5 12 0x1350131012f060139020904]⟩,⟨2,0x8524f7ffe1b0e6296db4ee0,0x110100101200,[.raw 2 0x35df77f 27 0x13b02233a0f361e330f2d042b0221041f08182217080e1a0d5517]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t173.length) := [(0x2b367f437bca71e811827960,3,16),(0x2917480a717141b45f58b400,3,19),(0xc6725fa1e843bd1521118a0,3,33),(0x2fb96a5eeae45ebd5d56a90,3,41),(0x22a38313053887c7aed41c40,13,53),(0xdaedba531b6921a2563906,14,43),(0x13128f7c19b1bf22c8e60e0,14,55),(0x16c7b4c1e0ffc1e5a6a0ae0,15,43),(0x6231ec3b125f894469a8de,16,43),(0x2df00e94987fa96137c56f0,16,53),(0x166af7e8bc79408a290b9b0,18,49),(0x65751aae8d8f34009e3d020,18,51),(0x421954971a06a1ed55ea820,18,53),(0xdf733d6fcdacd585d627e0,19,43),(0x2601cd8d15e2dfe5c1c56a0,19,59),(0xbc0d5cacf7220fd67013e00,21,46),(0x1178f1df589ef3c14525f60,22,22),(0xc7e215a3c558f839fcd9a20,22,31),(0x7cc36fbf2726b092c707130,22,55),(0x138c19e60416f69a00517c0,23,25),(0x1f71bb8192cd674fc63a1d20,25,36),(0x7b1f466114819042bf6a7b0,25,50),(0x1d420245d2dde08cb3cee280,25,52),(0x15427fb3ad05b7645dde1a00,25,56),(0x2983c4cc8b6acdeb3fc0030,26,47),(0x7cdbff63d45fbddf5508f60,26,50),(0x3f26fcacb299df994865730,26,53),(0x3eb0029cd166291c2e61290,26,56),(0x4cd4107177814bdb62a5850,27,50),(0x60391bd2b899457d09c9680,27,59),(0x1771cf4dd838c12490d54d0,28,46),(0x200ac7154c48ecfcae3e46b0,28,59),(0xc6dd31d313fa9f608e9b960,29,29),(0x43f9d13bc735a8056d33650,29,49),(0x18d153ca8a6a0b305560ff80,29,57),(0x1c72aff67df2cdf20bb3b0c0,29,59),(0x171bb885a1ffc2851e1e460,30,31),(0x148ffc661a1dad0d916bb90,31,50),(0x10882151a329abe8f3a49c90,31,53),(0x13d33d84d843475b5363e600,31,58),(0x61f11c5fe2db15983864a0,31,59),(0x6f252e41b20b447b016a720,32,36),(0xc24538ad2c6c54aed80f20,32,43),(0xf1592f6b073d69fb0314540,32,46),(0x16fd37befc3937f72b8f4220,33,36),(0x7c5b63a1efb25989568a8a0,33,47),(0x12a84d7f6c78a85ccaaef740,33,49),(0x2cfa28e82483426dbc36140,33,59),(0x11df9f959656852e2364818,35,43),(0x17255ea2880153ea8b6050,38,46),(0x5a6a181e804bc05520478,39,39),(0x201853b493969f5d6119e60,39,40),(0x115bf6f9684366c341822d,39,43),(0x1b4fb7f4b3cffd2ac8a03f8,39,51),(0x457dc03decda3c74d25e40,39,53),(0x538b91d36bbe03c65969938,39,58),(0x8cde6fe5a3267c8f5fd480,39,59),(0x2f9be359da3a9c0fc4d8b0,41,43),(0xaadd7f8436eee79a39d9e0,41,50),(0x8b5fae9e7f2ea5c0b0b8b8,41,57),(0x501a57879669eaa105cf4,42,43),(0x1b5bcb6d3e63a218866d50,42,49),(0x4e15f848653c0df1bd3248,42,59),(0x1305b86a3eed3793173b50,43,43),(0x10b96ea25ec691453fd44c5,43,47),(0x2aea0e94dfb555c7a6ef1f8,43,51),(0x973aa97e47330d9f84c3fa0,44,44),(0xf792929ea6c7d455ad2ab0,45,49),(0x56f67bae05d16c3915c60f8,45,57),(0xec95d2db35afff48a7293a0,47,47),(0x1905dde74e06d7200e131fd0,47,51),(0x7abb39e62bab5c20e0bfe20,49,52),(0x27be634f63a4d138047d8490,49,56),(0x646084f4025761c51ebf8c68,50,57),(0x4244f3582e3feac3162fa58,51,51)]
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
theorem conclusion : AffineWireTree.Solves t173 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N173

namespace W113Vega13.C04.N175
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t175.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2cd0db1d55d656671351c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0xac5d7552d440a427c938,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020131020904]⟩,⟨2,0x868fc87bbb80b9de3b04,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02013a020904]⟩,⟨2,0xac57ef6b3cccff630d54,0x1110010201110,[.raw 2 0x15f7f57 29 0x193c193319321931322f012b01270196231e10140d6403019617013402]⟩,⟨2,0x19db51b9a3b8a8210695c,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c02013c013b0136022308]⟩,⟨2,0x48386b4f4c65806cb098,0x100100121100,[.raw 2 0x37df75f 16 0x13c013401330131012f0a0135020704]⟩,⟨2,0xdac51d6040d827c0a2c,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907012f02]⟩,⟨2,0x8267e1575d2c9c07549c,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013702]⟩,⟨2,0xceb6411f6d0360867408,0x100101211000,[.raw 2 0x37ddd7f 21 0x131021936192f012b012932220a18141614156411]⟩,⟨2,0x760c2876888ad6a463b0,0x100101121000,[.raw 2 0x37dd77f 28 0x13102643964365f355f2f0a2d042b0421021b2a182e16300d01d217]⟩,⟨2,0xa24458997fbe34c36b58,0x110210001110,[.raw 2 0x35f7f57 24 0x13c0232373235643419324b2d012b012a14171e1201c813]⟩,⟨2,0x6e015a5bc08390001fb4,0x1001010121100,[.raw 2 0x1f7775f 21 0x1300205390a350a310a2f14240a23021f081d1911]⟩,⟨2,0x28664a40648841cc5a00,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x117966433df5414a9c70,0x1110210000110,[.raw 2 0x15f7fd7 10 0x13c0137012d06012802]⟩,⟨2,0x37079c85557768f21ecc,0x110110001120,[.raw 2 0x35d7f5f 35 0x13c0201963803c235193401e131192d112b072a03902301b4191e1614136412079d19]⟩,⟨2,0xfd357cae433b5272ffcc,0x1001001110021,[.raw 2 0x1f7d5fd 35 0x1963803c235193401e131192d112b072a03902301b4191e1614136412079d19013c02]⟩,⟨2,0x1394dc86ea548dd31678c,0x110101020011,[.raw 2 0x35ddff5 21 0x5390a350a310a2f14240a23021f081d1911013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t175.length) := [(0x719e80eb80f2c5b062398,3,13),(0xcbdcecace08747b3d480,3,16),(0x16dad54026c52968f3f0,3,39),(0x2a5565fe5b9235648190,3,41),(0x7c3437f7e3c534f6ce40,13,22),(0x216eaa0644d1b236638,13,43),(0xfd7a72795036733257cc,13,50),(0x864255bdacb4bdc6d630,17,51),(0x78482bf3cd4190cb2763c,18,51),(0x2d6541d4867d6dffebb8,20,35),(0xf395848fa444d2647a90,20,57),(0x7bc4dd44973c65499e720,22,34),(0x427971af49c5d1015c508,22,35),(0x4098f459d2110e2a04428,22,53),(0x36568ac98f64892dea2c8,22,60),(0x14fde3296adf3de17610,24,43),(0xbe9d537ff88cce6240fc,25,46),(0x19d928995dd08ea9b2f78,25,50),(0x19c6dc78ab211eff022b8,25,53),(0xf350150b4fd3558d7160,25,57),(0x5fedffee4d0ba32a8ff4,26,49),(0x12cb1e9bb68624deefcea,26,50),(0xd1dd53db8511ea92966c,26,53),(0x5186e836c4d5e15718ab8,27,50),(0x2975e9752a512c30a318,28,29),(0x12b3e661558192af7ef78,28,34),(0x5489b36049d3c0b66ba68,28,49),(0x302cb2984fddf5f52fb0,28,50),(0x6e97b7e9d48d3724acafc,28,60),(0x36c91d96d292e206177a8,29,29),(0xaf7945cf27ad1126e6150,29,35),(0x16cd44da114c8aaf22fc,30,53),(0x557c496dcea9f0f2c7f8,31,46),(0x1326cbb25ae4ed42453f4,31,47),(0x2c9bef078786760bded20,31,53),(0x2391d2892c75c11e09280,31,55),(0x103911a119e2edc94f588,31,56),(0x357c29357b51ad31a0a1c,31,60),(0x3fae6ed64768a652f5d8,32,49),(0x1f20227ac8f416a42804c,32,51),(0x4354f0b649bb77c55524,32,60),(0x411ad456deb536b9f273c,33,47),(0x396b777bc68eaecf52880,33,49),(0x75414f8b7a48efd62f38,33,60),(0x9bf81e9e1dfdc9ccc7e4,35,41),(0x65369f6b06d02c387c4,38,43),(0x6e4952eba208afef24a,38,49),(0x301a63332ba93d761941,38,50),(0x90910963edb0fa7af74,39,43),(0x6f7df1a86e02c634ea4,39,51),(0x6d2d3f9559bcca2306a4,39,54),(0x699bf28d6a78327a612,39,57),(0x2b8d05cfb42bd0b818f0,39,58),(0x399d746864a7fc395f82,39,60),(0x48226184061a681d5fe6,41,49),(0x5dbb235b03a09fbaad3a,41,53),(0x20caa3f38f30eec817c6,42,51),(0x645bb5ff49637a87e28,42,53),(0x54bbbf698c9bc324ec2,43,43),(0x209882ec65e85557efe2,43,45),(0x3cff90a85f881bb20516,43,46),(0x15fa0a53048140ec176f4,43,47),(0xdbaa0bafeee51eb321a6,43,49),(0x316833560c64a7d7501a,43,51),(0x1fc1cf3be73cf6886614,43,55),(0x2e45686c6a8578930c50,43,60),(0x4a81ac36ecb40fc9d95de,46,57),(0xbbbb3ccc1585111420ae,47,47),(0xa2270966021a9c538b7a0,47,51),(0xb5ba31cdc6e4f72d1ad7,48,50),(0xbaf01367c628a1afd0668,50,57),(0x8e1eb5378dfb16c4c3fc0,53,57),(0x1edc8375b869396144cae,53,58),(0x16466905fd51c9a74764,56,59),(0x452678008d7f96e782e46,59,59)]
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
theorem conclusion : AffineWireTree.Solves t175 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N175

namespace W113Vega13.C04.N177
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t177.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xebdd744120aff3b2206ca,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02013a020904]⟩,⟨2,0x6bafd1ae13e45bc93350,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d02013a0209020306]⟩,⟨2,0x21a98a8ab43bf5d2bde,0x1001010121100,[.raw 2 0x1f7775f 21 0x13002053a05390a350f310a2f1424081d02161911]⟩,⟨2,0x1a8c1115a741189a94c4c,0x1001120111000,[.raw 2 0x1f5f57f 6 0x12e02013a02]⟩,⟨2,0x57a9337f3d026bda7980e,0x1000100120100,[.raw 2 0x1fdf7df 12 0x12d02013d013a012e020a08]⟩,⟨2,0xbd296f79d71dc4f3f3b1a,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013702]⟩,⟨2,0x128560cf9ae24739975408,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x4027bf92fd890059c43fc,0x1110010001112,[.raw 2 0x15f7f57 8 0x12f020304013402]⟩,⟨2,0xd6ad2028abde7040b7f4,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020131020904]⟩,⟨2,0x3379b951b86967817d38a,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13802013a02]⟩,⟨2,0x8773f976ff2231ba12d6c,0x100101211000,[.raw 2 0x37ddd7f 21 0x131021936192f012b012932220a18141614156411]⟩,⟨2,0x5868fe7f478915c47e9ac,0x1110010201110,[.raw 2 0x15f7f57 21 0x1931322f192e012b01273223320a32033211013402]⟩,⟨2,0xeb24450845b27f09bda,0x1101110002,[.raw 2 0x3f5d5ff 8 0x13402012f020304]⟩,⟨2,0x1d09a65ec4c644f6bc3b2,0x110101020011,[.raw 2 0x35ddff5 21 0x53a05390a350f310a2f1424081d02161911013002]⟩,⟨2,0x42a42bdb32bba9a4c2a68,0x100110121100,[.raw 2 0x37d775f 8 0x139020b04013502]⟩,⟨2,0x312bc8afb428a9ee5d6c,0x2010110101100,[.raw 2 0x3dd775f 10 0x13202013d0137012d06]⟩,⟨2,0x621ebf50da2c9c04b2f9c,0x1101210001,[.raw 2 0x3f5ddfd 21 0x134021931322f192e012b01273223320a32033211]⟩,⟨2,0x2bbe64ad60b1699757ab2,0x1000010121110,[.raw 2 0x1ff7757 29 0xa39053505330a320f310f2f0a2e012b0a230419040d1e031919013602]⟩,⟨2,0x2e46f96871a06fba7aae0,0x101001012011,[.raw 2 0x377ddf5 6 0x13d02013202]⟩,⟨2,0x141f2454596209759717d4,0x2101001010011,[.raw 2 0x377ddf5 10 0x13d0137012d06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t177.length) := [(0x3e1073eb7391d2a0cecf4,13,51),(0x1527364086d02d6762f18a,13,61),(0x129d9986b66e1861b6594,14,43),(0x23a9770e91dd21cb3da974,14,60),(0x3d3093c3e182afed1b4a92,15,49),(0x16cc9e42356639e23a824,15,61),(0x12ac3e47c5e705376f19e4,16,22),(0x107768fc1ad67a08460c7a,16,57),(0x67ed196e658d038408c8,16,61),(0x5365dbf6e67c40b20d250,17,49),(0x1b6247940998f5573f5a32,17,61),(0x1422142c73a8330a46814,18,43),(0x2de3bb340c56cc2c166e1a,18,49),(0x16cd6d19d66034409650b2,18,60),(0x2024e4dc76eaaf5798a1ac,18,61),(0xcc6196d041a08fb9bafc,20,22),(0x9106bed8ed60b56895cfe,20,57),(0xad5e87178345d0895aa64,22,22),(0xde2ee4ae5fe8555c10ca8,22,29),(0xdb7b28bf8e65596310,22,31),(0x71ce8ee5c4a5156b20554,22,50),(0xe6f28894d31cbb34bef24,23,25),(0xd04613cf2bdf92278e76,23,46),(0x5cee8789a05c79390763c,23,57),(0x82d12a5662a7b60a8c66e,23,59),(0x767648748a8f2b9ce461d8,24,50),(0x8492457df510a366f6826,24,60),(0x42d1c24a5c92ee7ec6aac,25,60),(0x7ae71f94c9b6d481950a,26,47),(0x332025eafbf37758d4e5e,26,50),(0x15a9a46b9ff1a6094fcf8,27,43),(0xe43e37a6d56a5480eb058,28,29),(0x21b654951353fa4eea8578,28,50),(0x90ac45bb7181b32ddb1d4,29,30),(0xc2538a66ae5640cee2c0,29,31),(0x30520f26f9974fc4f0c0,29,39),(0x276a3ff4dd96727e896c02,29,49),(0x125be514b40d3748d27ba4,29,50),(0x1b58938c369bb40bbc9588,29,52),(0x1fe58cf95c968c67b7fa8,31,31),(0x59e8c412f5ffd346493a8,31,34),(0x4efbf06f82caf24c3280c,31,57),(0xee2ca780849a6ba76e698,31,58),(0xbdb0519d64dcf9e966e40,32,46),(0x27567b0d5351b7530d1b4,33,34),(0x2e37d735a4e438ff81a612,33,47),(0x8a91de15c9b803a841936,33,49),(0x86b7e1b1a5bdb06c2f2fe,33,61),(0x1956b314aa69dc8c7169ca,34,53),(0x58f498903b8f5694e192,35,39),(0x528d0b77a4f48f6a1f7a,39,43),(0x38cd0496b1c8e9e601c61,39,58),(0x3007847292f2aee021d75,39,61),(0x2711705bbfb2a030c6277a,40,46),(0x20828bc524fcc0913ca7f,41,50),(0x45b1befa34269ff95e4,42,43),(0x167ef899062114920702c,42,49),(0x5619ed2823b466b51bac,42,58),(0xadf0e3c7bfdba290b21b,42,60),(0x636fb6c872308c0972125,43,45),(0x41de23d9d5badc480cab2,43,46),(0x3ff2f848e9c2b871ffb46,43,47),(0x56457491fdfedc8c28efd,43,49),(0x25ab7f936eb8003fed8b5,43,55),(0x4db349fa4333a5a6ac0aaa,46,53),(0x17de81f2400fbe34a14c74,47,47),(0x65e11fbb8d9704650862c6,47,51),(0x18ab5b12a33b57e589e48,51,51),(0x7533e31b6d8972c706c38,53,61),(0xcc1d18b3fa338aee09e63,55,58),(0x448006fd6bd4411dad5865,56,57),(0xd6eb18f6f22c020b69313,59,60)]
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
theorem conclusion : AffineWireTree.Solves t177 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N177

namespace W113Vega13.C04.N179
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t179.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x13bf186b4ce7a6a9fb808,0x1001100111200,[.raw 2 0x1f5f57f 11 0x1938012b01261907013a02]⟩,⟨2,0xb173054fec27b9987820,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02013a020904]⟩,⟨2,0xa270fe43cf144fecb890,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d02013a0209020306]⟩,⟨2,0xc242b9a1d7599df51ef8,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13802013a02]⟩,⟨2,0x2825d725b4e5fb9ca3070,0x100101211000,[.raw 2 0x37ddd7f 35 0x131027d3d01fa36193401963001962f0b2b052a0b2901fa22281a01dc166415079d19]⟩,⟨2,0x2b6fc378c0f0d5de56210,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x1b9603fe4011860d26f0,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020131020904]⟩,⟨2,0x10f80999fae3bbdf45d78,0x2110010000111,[.raw 2 0x35f7fd5 21 0x12f02193e193c193519321931192e012b01273211]⟩,⟨2,0x18a1dc4b4b24b79b2f108,0x100110121100,[.raw 2 0x37d775f 8 0x139020b04013502]⟩,⟨2,0x109067aed6f0747ae138,0x1001010121100,[.raw 2 0x1f7775f 21 0x13002053a05390a350f310a2f1424081d02161911]⟩,⟨2,0x370cde30558118e398ad8,0x101201010011,[.raw 2 0x377ddf5 11 0x193e012b01291907013202]⟩,⟨2,0x1877f405d9c082f20f48,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907012f02]⟩,⟨2,0x67893c9cc8d3bd839e50,0x101201011001,[.raw 2 0x377dd7d 11 0x13e021932012b01291907]⟩,⟨2,0x118495ba5f9024bbd880,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12d020137020304]⟩,⟨2,0x3418b54a583bba1e454f8,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013702]⟩,⟨2,0x125bd3760fb778ed4fe40,0x1010210100110,[.raw 2 0x1df77d7 11 0x1932012b01291907013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t179.length) := [(0x10dbcf19a1bcfd3111a00,3,39),(0x1e70a1eaf233e87c01468,3,41),(0xdad0ea68e5332fce8870,13,22),(0x229f498c9184d2344038,14,43),(0xaa9ad5fee84138cc4e90,16,49),(0x3f4ce779934f9e2288780,18,49),(0x1b7dc0eea9c0acadd04c8,18,62),(0x2687904994e0da3ebc0a,19,43),(0x249210c022bbc1db1042,20,43),(0xd76fc4690e1aace0a390,20,49),(0x9c70daa77512c742e1bd8,20,57),(0x918119dafbaf3787b150,21,59),(0x2312df1177af7d9302e00,22,22),(0xaada125c57ad2fa68880,22,25),(0x5f3dafccc37bb130da3b0,22,29),(0x17b10a1cb47d01fe91098,22,46),(0x32364f03e9c0996a39350,22,47),(0xbd9a2d5d296d3d79d068,22,62),(0x89ef6f2a14d2f326ffa0,23,57),(0x701a4d4e58a9589579840,24,49),(0x147c1d09bdb80e1b01508,24,59),(0x161511e8138b1d0cb7bf0,25,25),(0x14f0ef8f5e947d06c9b30,25,56),(0x18405f18e808c395b4f40,25,59),(0x3c27d27ddce82f2f3e30,25,61),(0xa601ef8d07fec7f4d60,26,43),(0x85cf7743216c780e2d40,26,47),(0x6411aa1ef1560546e3c20,26,56),(0x16bdbb84de4149eca3880,27,35),(0x57c17e390ef0145c8d258,28,62),(0x3ced8e667659bb7c75e50,29,29),(0xa7d61acf014ffa874390,29,35),(0x1127fda0ed9538e7c628,29,43),(0x7f09f29a470f5a3eee4f8,29,52),(0x14ae6ad18aa9edfbe958,30,61),(0x26b2dde689dbd27696950,31,35),(0x350b937a1e966d7226da8,31,57),(0x2f718b3862fd06d2bda40,31,58),(0x3c529231ba32f4e110cc8,32,46),(0x8eff25c85cab1e5ade858,33,47),(0x1049e2ca651fb0f07206c8,33,49),(0x722083776a916fd56f8,35,42),(0x3cd07578ba0af21814e4,38,61),(0x101c599778a41f7766cb,39,43),(0x46e12e618331065b7bac,39,50),(0x3b1352031904de7b36e0,39,53),(0x6f999bed2ab026aef158,39,58),(0x80cdb801c24ec703cb3c,39,60),(0xbc2ddac14ecd0a9f35740,40,46),(0x19f156ac12193b994ab,41,43),(0x8fe5f32edb3a812ede14,41,49),(0x309ddedef3455cbe6ec,41,57),(0x22e3789e20c01031af98,41,60),(0x3d687fac663217ad24c,42,43),(0x7fb92d78cf00e32a398c,42,49),(0x1ce4a8320729df85e738,42,58),(0x418dd307a0116ae89e80,42,60),(0x2674398d8b560583923,43,43),(0x95a0e4d3f33322a0a2ac,43,47),(0x322a11f8e4f187385bc0,43,55),(0x94614a17bc44b6abd853,43,56),(0x117425ed374fb6dedf1b0,43,62),(0xc7ac3ad43e62066e79714,46,53),(0xb5d1d7ba49b5bb29b178,46,60),(0x26f81c05e6ebf9693964,47,47),(0x2636d0bdd771d67d5d2e0,47,51),(0x30c7368461d21b004dd08,47,60),(0x7aed6bfa82daa3cace654,49,56),(0xbee6d0164f09ff063198,51,56),(0xef5b0eb6355a3ac330,51,62),(0x2e7c9b207efeab042a8e4,55,60),(0x19a2568f3ecac3537b234,56,56),(0x131db15e439ef123b2d54,57,57),(0x105ce1fc929240244e15cc,57,61),(0x383119ba6011aeeacab00,59,60),(0x76f1f7ec893679e468130,61,61)]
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
theorem conclusion : AffineWireTree.Solves t179 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N179

namespace W113Vega13.C04.N180
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t180
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t180.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xc6a9bccd00eb5e5c38daa,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x13012741c4867a957260a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02013a020904]⟩,⟨2,0x1a069ea466673f7495e04,0x1110010001112,[.raw 2 0x15f7f57 8 0x12f020304013402]⟩,⟨2,0x6fdf6e28498c8840d902e,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d02013a0209020306]⟩,⟨2,0x17e09571704b0de7e7fa4,0x1001100110200,[.raw 2 0x1f5f5ff 19 0x19361933192e192d012b012a320d013a020304]⟩,⟨2,0x5ef5e23388e6d7b7e8b20,0x1001010121100,[.raw 2 0x1f7775f 21 0x13002053a05390a350f310a2f1424081d02161911]⟩,⟨2,0x6f0cb985f4d6070db8e76,0x121101010001,[.raw 2 0x375ddfd 8 0x13602013e020304]⟩,⟨2,0x1100b1ee998ac2c5a469c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13802013a02]⟩,⟨2,0x6d192aacd7d479248b540,0x1020010101110,[.raw 2 0x1ff7757 8 0x13e020304013602]⟩,⟨2,0x42fb42c12cc4d90c33162,0x101101210001,[.raw 2 0x375ddfd 10 0x134020b04013e020304]⟩,⟨2,0x1c71de5a5c1e09a0a356c,0x1020010100110,[.raw 2 0x1ff77d7 8 0x13e020136020304]⟩,⟨2,0x590c0ee36973f91dbcd7c,0x100101211000,[.raw 2 0x37ddd7f 35 0x131027d3d01fa36193401963001962f0b2b052a0b2901fa22281a01dc166415079d19]⟩,⟨2,0xaced6fc87cd0b548ec9a,0x1101110002,[.raw 2 0x3f5d5ff 8 0x13402012f020304]⟩,⟨2,0x6b97d5316c13296c85b64,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013702]⟩,⟨2,0x3bdf65f99e320922bdb84,0x110110201110,[.raw 2 0x35d7f57 27 0x53e0a3a143905310a2f01272822021f081d021028032317013c02]⟩,⟨2,0x3a9433168aa79abbd818a,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12d020137020304]⟩,⟨2,0x1731a8b9596e04ccba75a,0x110121100,[.raw 2 0x3fd775f 25 0x13902323519331931322f012b01270a1d0a1c0a12140d6415]⟩,⟨2,0x765b9c1363bc2b9372,0x100110121100,[.raw 2 0x37d775f 8 0x139020b04013502]⟩,⟨2,0x2b344a845dd17e5ecfd20,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x13c02053e0a3a143905310a2f01272822021f081d021028032317]⟩,⟨2,0x3edfd1bc00a84d82b8bb2,0x110001020111,[.raw 2 0x35fdfd5 34 0x323c01aa3a413950356933503101822f022b32231e211420341d040d028e1b012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t180.length) := [(0x1085d38ef18cbb9845d56,3,41),(0x27d1e66cda34e53374d14,13,22),(0x178a62eb955f3281b24a6,13,56),(0x1c4b9e08d7a71a905f220,14,55),(0x556df1c8a9f1d32378766,15,49),(0xa96ffe41dbe80710e42c,15,50),(0x110103074e0071bf93270e,16,50),(0x7514593ca0018ee396e3c,16,51),(0x11643cb8d48af3f9c3af2,16,62),(0x3c15844d8eb1406644cd2,18,47),(0x451b7f4398acff7d3e108,18,51),(0x26607fe6de8bb83d2f3940,19,49),(0x16f07c1bd38d0f0cee84d0,20,57),(0x4271d71d35c03c65e4d3c,22,22),(0x6b7ab24d636ebd0a0314,22,28),(0x2689bf1e3c8a83d79fe70,22,29),(0x12da4f5aef40160241e36a,23,59),(0x2d024cf1725caf25db4a0,24,46),(0x1140f759cde7c07100764a,24,49),(0x21a15448436faf079a330,24,59),(0xa03aa258b285c6ca6bd9c,25,46),(0x7eb1a6e6544a50f1a8b6c,25,56),(0x33efa4d821d7cf74c1434,25,59),(0x9a87f6fb99ad7cda471f4,25,61),(0x165cb465d7c9a47c489852,26,47),(0x2f01c8fbec884350044f4,27,58),(0x17a7579cbfc0dab9e8700c,29,29),(0x40e08ac3cfb140af64880,29,35),(0x2db0caefcba23c44294,29,43),(0x290f63aa753716ac54140,29,49),(0x1bbee11bf1e77be9d65072,29,57),(0x161e660bc411fb30658ae,29,62),(0x25892199bbc032fdd9d3a,30,61),(0x48e3106a319fe7b4b3f9c,31,32),(0xe0eaa73a2bdf44ff2e386,31,62),(0xddee5e33221241c96d86a,32,46),(0x42b2f72764ebeaa1b0f04,32,47),(0x2686fb32b6364adcae3168,33,47),(0x2a93f18425b47791a38290,33,49),(0x1049274da1c96bb71c30c,33,62),(0x201d4c250e3afd25b5d0,36,43),(0x981e12ba921d9ce7b22,38,43),(0x20371737c0d61a4650a3,38,46),(0x3ca0e4a7232f029a76a4,38,61),(0x390210b0d81809e7db90,39,43),(0xa451f9aa49f6701e5cbc,39,53),(0x7d94e839aab5d3e383d,39,54),(0x383826bda614ca621db05,39,58),(0x2f2fb72e1ef7a06a2985,41,50),(0x94f4d421890feaf8b8b4,41,51),(0x291c4d8cfeb009e26c33,41,57),(0x29019f308cb4b86d7f191,41,62),(0x2111ebb6d85c46910dea3,42,51),(0x83955d2cf83e8d37a741,42,58),(0x88fbd55c9a0bb2988262,42,62),(0x90d99bbaceeaeac94fb,43,43),(0x34984880a070fecdf98d0,43,45),(0x1e73eaacd8b7a93296fec,43,46),(0x71642dc7cb18e6788764b,43,47),(0x4bbd6fd9b9648f21936e,43,49),(0x2d8b875f627859beaf162,43,53),(0x31f97a6745adf8b736aa,43,61),(0x35152308fc85314a865911,44,46),(0x2f3a351a72d8d52c75c23,44,47),(0x96d58b5e85d582fbf58d6,45,49),(0x95b9acecff956075dd046,46,53),(0x1c62dde6bd32e9dd1bb692,47,60),(0x1ded8c6324fbb8603b16c,49,56),(0x1e6001dba003d7379b5b78,56,62),(0x244b4630b85c810bb8bb8b,57,61),(0xe71bde2102af15cc455bf,59,59),(0x273949c1fe80caedab09ca,59,60)]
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
theorem conclusion : AffineWireTree.Solves t180 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N180

namespace W113Vega13.C04.N182
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t182
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t182.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x18bd88d708ed8becc381c,0x2000110101100,[.raw 2 0x3fd775f 30 0x13a023c39233523330a310a2f012b0a21041d0a1c0a130a0f220d019b19]⟩,⟨2,0x12b8b4417a2561f22736c,0x1000210101100,[.raw 2 0x1ff775f 24 0x13a020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x69566d20797bf6668dc94,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13a02482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117]⟩,⟨2,0x2a344865729d3d34bcc2c,0x1001010111200,[.raw 2 0x1f7757f 29 0x13002643a0196397d347d2f322d062b012a3220501f321d0a1c02c517]⟩,⟨2,0x3e22e678d216fad0d5bf0,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013702]⟩,⟨2,0x3af46878d3f96039b40c4,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x4a8f5d5187f62b18c0068,0x1000210100110,[.raw 2 0x1ff77d7 13 0x193a012b012919070136020304]⟩,⟨2,0x252a8782c41e5b04ec9c8,0x111001010211,[.raw 2 0x357ddf5 25 0xf360530012b0a2302210220041c021a040e040d1915013a02]⟩,⟨2,0xb56205bf8091f2b23a04,0x2111001010011,[.raw 2 0x357ddf5 30 0x3c39233523330a310a2f012b0a21041d0a1c0a130a0f220d019b19013a02]⟩,⟨2,0x748ae8acc151e2fc37a0,0x100101211000,[.raw 2 0x37ddd7f 21 0x131021936192f012b012932220a18141614156411]⟩,⟨2,0x35563426378e3dcdf30a0,0x200101111000,[.raw 2 0x3fdd57f 8 0x13102012f020904]⟩,⟨2,0x3d8944e121b558cacc74,0x111001210011,[.raw 2 0x357ddf5 31 0x482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117013a02]⟩,⟨2,0xe632bbe0d8f92b56b3d8,0x2011001010011,[.raw 2 0x3d7ddf5 8 0x13502013a020b04]⟩,⟨2,0x1f764678f60b067a3a7ec,0x1011210000111,[.raw 2 0x1d77fd5 19 0xa3a0535052f041d021b021802160a0f013102]⟩,⟨2,0x1444429b69f942c88c9c,0x1101210001,[.raw 2 0x3f5ddfd 21 0x134021931322f192e012b01273223320a32033211]⟩,⟨2,0x128f7ec95d4b4987ffcb8,0x110201000111,[.raw 2 0x35fdfd5 29 0x643a0196397d347d2f322d062b012a3220501f321d0a1c02c517012e02]⟩,⟨2,0x102248096aedb56cf8324,0x2001000111100,[.raw 2 0x3f7f55f 8 0x133020137022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t182.length) := [(0xe146d5b99fcd3da7b34c,3,41),(0xba5d33a39ae440d1f778,3,42),(0x1246098b914f5835f054,7,39),(0x5522f2303ac1d10009c78,13,13),(0x657582bf4c6f7b623aff0,13,14),(0x49ffb38b13856d495ff28,13,25),(0x1880df8371514d1366c14,13,43),(0x825b8695873a21e17878,14,25),(0x5beaa0a13f39fc8b2164,14,43),(0x10ed49da4b4c37fde98d8,15,22),(0xfb1215c5552d44bada38,16,31),(0x7ca3cc626a284f164bd6,16,43),(0x57d3522e283ad0ffb494,16,47),(0x328e7832ee86f598d4d90,17,49),(0xdd5b0b09eb1b49206820,18,35),(0x5ef285f204c2afff330c8,18,47),(0x12204b320ecc4e60e360,18,49),(0x39f1314fcdbf1eaec87c,18,51),(0x316ed3162f269bd0ffe6,19,43),(0xd64fa4130b55919565bc,19,49),(0x5ade29efcdf14ff38acc8,19,51),(0xe2d079d7650beb197010,21,31),(0x114f1e820005c05a46778,22,22),(0x27d020a5a75d3370f0b20,22,25),(0x107a4974245d6f65dff90,22,26),(0x58a79b43a485feffa2578,22,31),(0x34a14d50488424046b2ac,22,47),(0xb603c3bd215578bfa7a0,23,25),(0x2bce8f8aa7d1aa5564590,24,46),(0xcd0a8440f2dcf54f9c0c,24,49),(0x1278c002c159b06cd58c4,25,51),(0x2c5763ce6532ba7bd6aa0,25,53),(0x80f8e92a54443a535e70,25,57),(0x270a910e4e52128e97ec0,26,26),(0x608d77774b7fa6d3daea4,26,51),(0x1f222d4d8f3871cf1812c,26,57),(0x7d33c49a73be011011cd0,28,29),(0x2683065e7c0ecd0f27040,28,33),(0x2d75ec953aefcb0ef4000,29,29),(0x13d747bf3505c70b9de14,29,43),(0xdc178d52c7eb5cf199770,29,52),(0x2a7ebf3aedfce98cc8448,30,47),(0xce871eb821e8306595fc,30,50),(0x2dbdb61401270a64dd030,31,32),(0x11df6c8a3258f2967b1a0,31,33),(0x4003e8942ed1a8d147c8,31,41),(0xfadf8809ab9a4baf624,31,42),(0x7099b4dc9008b3cc39f8,31,43),(0x508164bf5830aedf4f8,31,47),(0x1686ad6ea1e84ecb8f3b0,31,53),(0x47f68f9628e4f312e8194,31,57),(0x20098c5e2d3db18a0450,32,33),(0x10c6a4f25124dee01b6a4,32,50),(0x129e23f3f1c247d826c7e8,33,35),(0x88579e1c1a7049cc9fc3c,33,47),(0x98bb9573e847a30dad258,33,49),(0x239e75f5d707d3e82bd54,35,38),(0x4d4bfb099f7fa2e889a9c,35,41),(0x1467c8c3e59bca249f60,35,42),(0x9c41edb86fa323240ba,39,43),(0x4e7379342eb7640562de,39,47),(0xcc561ba2aed46176556e,39,48),(0xef079ed751d9a3a9f15a,39,52),(0x1510f4ba57f337c6b7b6,39,53),(0xd5ab4296f73106bb8206,40,41),(0x2d35b89060e1c7396e9b2,41,58),(0x2b9636fed23cf20ff0a,42,43),(0x639ad456a437cc7d9908,42,47),(0x236d774ee4ff87e6902,42,49),(0x41c72c5c0a7280d17c46,42,53),(0xb987c7de1de3cd92053,43,43),(0x1dbed94f01cdd6c9f6ad,43,45),(0x500cf6cc190e744988b3,43,53),(0x68c14b8ccb856ca83675,43,57),(0x522d373da5df13fa87e10,43,58)]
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
theorem conclusion : AffineWireTree.Solves t182 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N182

namespace W113Vega13.C04.N183
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t183.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x79097287eab4249cb18,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013a020704]⟩,⟨2,0xa0168b6e731ee7a17e6,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013702]⟩,⟨2,0x8161915d67647efe9c2,0x1001010111200,[.raw 2 0x1f7757f 32 0x13002643932364b34323232314b2f322d062b012a0a203c1f0a1d0a1c01e11b]⟩,⟨2,0x27faf0b87bf149aaadc,0x1110010001112,[.raw 2 0x15f7f57 8 0x12f020304013402]⟩,⟨2,0x2ed257ff6278efacaf8,0x1000110120100,[.raw 2 0x1fd77df 10 0x12d020704013a020304]⟩,⟨2,0x2b9bc23a73853ddc7b8,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013a02]⟩,⟨2,0x1dacd5d32dbe09756d0,0x1001210111000,[.raw 2 0x1f7757f 32 0x12e02643932364b34323232314b2f322d062b012a0a203c1f0a1d0a1c01e11b]⟩,⟨2,0x76201df9d4f4d1a8a4a,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x2b0ec5c896d87ebee78,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020131020904]⟩,⟨2,0x1a5e1663ef670545e54,0x1110010201110,[.raw 2 0x15f7f57 21 0x1931322f192e012b01273223320a32033211013402]⟩,⟨2,0x4197740119fa2591532,0x110101020011,[.raw 2 0x35ddff5 8 0x13a022404013002]⟩,⟨2,0x145c8942d61bfaef5dc,0x110101000211,[.raw 2 0x35ddff5 32 0x643932364b34323232314b2f322d062b012a0a203c1f0a1d0a1c01e11b013002]⟩,⟨2,0x6914b1f0a7166e310d2,0x110201000111,[.raw 2 0x35fdfd5 32 0x643932364b34323232314b2f322d062b012a0a203c1f0a1d0a1c01e11b012e02]⟩,⟨2,0x2ff5ba8d6b71eb3c722,0x200101111000,[.raw 2 0x3fdd57f 8 0x13102012f020904]⟩,⟨2,0x78771ca52c9fcfe7282,0x100101211000,[.raw 2 0x37ddd7f 21 0x131021936192f012b012932220a18141614156411]⟩,⟨2,0x7d0e6f0778eaa200408,0x121001010011,[.raw 2 0x377ddf5 6 0x13a02013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t183.length) := [(0x2326cc9afb9f8ea14d90,3,13),(0x2343bdbffca70496b3c4,3,26),(0x4ce9364367c777a2660,13,35),(0x11ff07f8627cf5071f8,14,25),(0x9ba73670613e54f2304,15,49),(0x8df124b00ed5f11410c,16,31),(0x2fd451b0a4f2087808e8,16,35),(0xa5b8e349e01978c1324,17,49),(0x301adffadd637c10ca,18,43),(0x7178ea6a2b5ca331992,18,49),(0x538d4c56a76bb5110d4,22,29),(0x4ce35cafc71f9937e08,22,31),(0x487e88491ce0bcfa260,22,33),(0x24a0d63d0d0960806a20,22,34),(0x2b2ea2baae219cf1fff4,22,36),(0x1d73bbbcdf4e2521b86,22,47),(0x9a01afded6558154682,22,53),(0x1aeda0cce2e90c491940,22,58),(0xeba51ee8872718b3d8,23,35),(0x50bcc6021ac84fc6dc,24,43),(0x12c01767bec05fd2044e,24,50),(0x607a55268b77097f0a0,25,25),(0x1ef1328775dd997b7e4,25,47),(0x148e18b92c26c0a28cf8,25,57),(0x158db7a168ef044d394,27,43),(0x714a9e2c3d2e010243e,27,50),(0x17062517c12450c0bdb0,28,34),(0x8ee6db62a15fac22e50,29,29),(0x6a515522126e3438f80,29,34),(0xad82f5e2be876bfcb06,29,49),(0x150bb357b34aed39f000,29,58),(0x2e9f8c6f6762c72da18,31,34),(0xfbdbb0a787a78242f2,31,43),(0x2d035e32e19ecec675cc,31,47),(0x27e31e1c7f3350d18808,31,50),(0x5d5f4f4b9ab5261c822,31,53),(0xa40162587d6eb578792,31,57),(0x176b68fe99f67efc48c6,32,46),(0x93b0877fe7e6640a608,32,57),(0xb95e1e1ab1e74598038,33,34),(0x4ba3b588c7bac28b0462,33,49),(0x161be12d42d16ca99e2e,33,57),(0x19105a49b8070344aea,34,43),(0x1c58d5c48d1b4c7b7c72,34,50),(0xef0bd996bf05fcbb94,35,41),(0xbdc254b3701f4e828dc,35,56),(0x1f1e64e7fea2597d0f,39,43),(0x10bf1dcf4ece4554a9b,39,51),(0x21c6a7694177db19487,42,49),(0xf81d3c8fa8b5f8b0e8,42,50),(0x30c09df92f3669a7803,43,45),(0x1e7efd4011ec3d87c29,43,47),(0xf2080b48905a2f8251,43,49),(0x1c5988944532bf951e0,43,50),(0x287761ab9074e96b044,43,51),(0xcaea812dd668e3719d,43,54),(0x10ffd4454559fcb31e9,43,56),(0x2a9bc911211bc661fa0f,44,47),(0x27c215b4c5cc7c12a7b,45,51),(0x78e8e66ec2dbaa6de20a,46,48),(0x23635ef0140c8de3ad77,46,51),(0x203434fb687d96e412c6,46,52),(0x17a083a1592a1fcd0468,46,54),(0x2a5eea5288f8fadcc7f,46,58),(0x11d509bbaca8f1209e08,47,47),(0x7aab86336e29240f7472,47,51),(0x1e15a19b7db054bc571c,47,53),(0x13a67a35bc9f394a6cea,47,57),(0x43f04ee19d64f691ace1,48,57),(0x139d5863c8fea381eb6a,49,54),(0x1a6d02c2179509d9774d,50,50),(0x2e42c9a336becfecd6fd,50,52),(0x201ae3e3f9bb0614d1e8,51,51),(0x1c798c083f1f8caecf8,51,57),(0x2bf7f1c23b7c27c5ae2,52,56),(0x3d87dc1d9bbd3ae5de7,53,57)]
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
theorem conclusion : AffineWireTree.Solves t183 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N183

namespace W113Vega13.C04.N186
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t186
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t186.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x2a173e0a82f8d5acf2addc,0x200101111000,[.raw 2 0x3fdd57f 8 0x13102012f020904]⟩,⟨2,0x6bfa100ecbf8395581c04,0x100101211000,[.raw 2 0x37ddd7f 34 0x131021938643619346430642f642d042b012a08290196221e1b01aa163c1504bf1b]⟩,⟨2,0x32f2793bb770ecbb30ecce,0x120101010001,[.raw 2 0x37dddfd 17 0x13a0205380533053104160414020d0f0d]⟩,⟨2,0x3d108774885819fd1ba26,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020131020904]⟩,⟨2,0x1529c52dda1c224eb9972,0x1110010200110,[.raw 2 0x15f7fd7 36 0x3a93864350196336431048d2f642e01af2d09290b2703f42304a6225a10079d19012802]⟩,⟨2,0x52bdc0094ed17e60fc1ba,0x1110020000111,[.raw 2 0x15fffd5 10 0x12f020138012e012806]⟩,⟨2,0x887e916d45771ddee43e0,0x100101210001,[.raw 2 0x37dddfd 21 0x1340131012f0605380533053104160414020d0f0d]⟩,⟨2,0x492d5d6407c8c279fcb2fc,0x110201000110,[.raw 2 0x35fdfd7 13 0x193a012b01271907012e020004]⟩,⟨2,0x128ef6edce910d2d1269e6,0x1101210001,[.raw 2 0x3f5ddfd 19 0x13402053805330a31052f04160410020d0f0f]⟩,⟨2,0x2297c5a395ac0a13364f34,0x1110010000211,[.raw 2 0x15f7ff5 11 0x12f02012b192801261907]⟩,⟨2,0x34da40b694c48ddd00bf8e,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201380209020006]⟩,⟨2,0x18178bcb25a4592610139e,0x1021010101110,[.raw 2 0x1f77757 17 0x5380533053104160414020d0f0d013a02]⟩,⟨2,0xf71b9cef4128699e860d6,0x1001010111200,[.raw 2 0x1f7757f 23 0x1300203c23a122b072a06270a213c1f3c163c1203db11]⟩,⟨2,0xc3f7ee339f2c97bf0fe5a,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013702]⟩,⟨2,0x3f397e5962a7e3f584d9e,0x1001010121110,[.raw 2 0x1f77757 23 0x7d3301962e062b01270a20321e461a3c0d02ac11013a02]⟩,⟨2,0x2c867c9c81a062ebe777a,0x111011000211,[.raw 2 0x3575ff5 10 0x1380209020006012c02]⟩,⟨2,0x2824d0ae40cf1aa592d6dc,0x1001010120110,[.raw 2 0x1f777d7 13 0x1930012b01291907013a020304]⟩,⟨2,0x9bbdd53a7a6e1c4cb4ea,0x100101121000,[.raw 2 0x37dd77f 23 0x13102323a0535022b021b021a14181416020f140d3713]⟩,⟨2,0x35a882b092c255312d630,0x1001010110200,[.raw 2 0x1f775ff 32 0x13801340133012f012e0a02933a0b2b06270a213c1f3c163c1201fa0302ac11]⟩,⟨2,0x1ef3e4b068e9a2aed023c,0x1011010020111,[.raw 2 0x1d77fd5 23 0x323a0535022b021b021a14181416020f140d3713013102]⟩,⟨2,0x1020221bd6abdae6cc7a20,0x1201101010001,[.raw 2 0x1f5ddfd 10 0x1390201380222020306]⟩,⟨2,0x317ac45b766eb1fea42e62,0x110201010001,[.raw 2 0x35fddfd 25 0x13a0203a92e112b062a06273c1f0a1a32160a143c1203c213]⟩,⟨2,0x9afb5641b57963fd9d850,0x1100110121000,[.raw 2 0x17d777f 29 0x131012f012e060a3a0f380f360f3505340f30012b0a28022106161e15]⟩,⟨2,0xf602570d9b41a0c020d0,0x1111001020001,[.raw 2 0x157dffd 35 0x13a0137013306553a28380a322831732e052b0a2828220c1f0a1e161a04190c165f1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t186.length) := [(0x1beee46a4efd06609ca76e,3,38),(0x784b0f738cf8d50468dee,3,41),(0x15df9cd0d6a5dc86551a6c,13,18),(0x18f050e901d36dce5dbf48,13,25),(0xd87adb5c732a951c1f646,13,43),(0xac09129203551619368c6,13,53),(0x77396b70531296d1e0dc2e,13,57),(0x34fe02e99c42c8c1139db2,14,53),(0x7158a67602cde5b8ef651e,14,55),(0x13ed1d8a5965790e0e1174,16,26),(0x5611e9ede63bce1700eaa0,17,49),(0x520fa61182752de04de1c,18,38),(0x60b60f67f13cd63e4b8784,18,51),(0x1f07f7c476144656247e8,20,39),(0x15213daab1a06306b9853c,20,56),(0x39e23c321c73e79d832bc,22,24),(0x776924f81a52e875e67c6,22,39),(0xa1085e67fee28e038d58,22,56),(0x265430c2698dafdc386120,23,25),(0x1f9cefbcb9ffe55411ea2,23,41),(0x94f6378fff490db6a1f4,23,43),(0x17e6b460d5aaef067dfbc,23,45),(0x35849f63a396a7afa86198,24,25),(0x26cc69aaacbaca3dece9f8,25,46),(0x1d70b2603dbd4c71b7e68a,25,53),(0x395665d551bd4f3691de8,25,57),(0x7381aa0dd16408416353a4,26,34),(0xae732728271e88c8d68b0e,26,47),(0x214b1b08d581e78836de0c,26,51),(0x13ca434693bd5d863263a,27,39),(0x1bb2ca3630f4c8a8ba45cc,28,34),(0xd32e082213f0f9d206340,29,29),(0xb246a4d84348105a4710,29,32),(0x64bca749bdee6c320f4bc,29,39),(0x16933ef1a01477c0f270ee,29,49),(0x1173ea9048e1021f796b2,31,41),(0x22848403a033d05588e42e,31,45),(0x126f1f26e05240993bbf4a,31,56),(0x73fab86f7eab39c5b4cd22,33,47),(0xb0267708db13c80c2aef8a,33,49),(0x11ee1db23f7519b569b1b4,33,56),(0x19ac083ee6a7a35b70b716,34,38),(0x13e037dea2d36e0b37e03e,34,42),(0x2625d1b7f437733b11554e,36,38),(0xb36dbc4b7d08bc6ee27d,38,43),(0x30d005d46dc37a3e9ab0a9,38,46),(0xc6cb4f010ed9007bce54,38,49),(0x22c138523349e969d67,39,39),(0x18f4579950f3122d812a2,39,43),(0x15596464ce74d16c013f1b,39,46),(0x484278a3d7ef64f7d73f5,39,52),(0x993a54e6f1a4ef93b50a3,39,55),(0x13695c3b35bfd11893722f,39,56),(0xa4ab79ca227f8b7db41ab,40,41),(0xab482803ff232df2c91a,41,43),(0x6885b8592ee8e46f33d59,41,46),(0xefc1e5323d9eae21f6228,41,49),(0x7caa8a11ae91426ee832e,41,58),(0x34e48224b2a288038f129,42,50),(0xaa957c6e8f7a88d4c04d5,42,51),(0x1c0aab39096823726fbc08,42,56),(0x211eacea8f1745f9178d5,43,43),(0x10a349be55508cc96cf4ff,43,44),(0xe54b134bfdeb7341d4f2,43,45),(0x2b7403d11ce35e150f9d89,43,46),(0xe9733b4c4adb869aa420a,43,49),(0x212f8b8ca079c8545a8d5,43,57),(0xbb30155ae1415ab8b0bf3,43,58)]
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
theorem conclusion : AffineWireTree.Solves t186 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N186

namespace W113Vega13.C04.N187
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t187.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3fd7f88e4c73b92896e688,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x5cec396cfb1a31f5f0d80,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020131020904]⟩,⟨2,0x29152fbedc965f89f2d3c4,0x1110020000111,[.raw 2 0x15fffd5 10 0x12f020138012e012806]⟩,⟨2,0x11ad92566e4edbbf9bd232,0x1110010201110,[.raw 2 0x15f7f57 19 0x53805330a31052f04160410020d0f0f013402]⟩,⟨2,0x2c518f8747adde9c883bdc,0x110101010201,[.raw 2 0x35dddfd 12 0x1380136012c020008013a02]⟩,⟨2,0x1f19ee0e45ecb81d403c78,0x1002010101110,[.raw 2 0x1ff7757 6 0x13a02013602]⟩,⟨2,0x26b0f7ffb9b3aaec75c1d6,0x1001010201110,[.raw 2 0x1f77f57 10 0x13a0201360224022306]⟩,⟨2,0x30cdaf06f17eb572b5ebc6,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201380209020006]⟩,⟨2,0x2b9be012510be2e1dec242,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013702]⟩,⟨2,0x140f720b77c481bc3cefea,0x1200010101110,[.raw 2 0x1ff7757 10 0x13a0131012f06013602]⟩,⟨2,0x93c2d97e24145ff821554,0x110012000110,[.raw 2 0x35f7fd7 26 0x1380237353232052c022b372802211817021502142e1201af15]⟩,⟨2,0x6b2f121916c31382bb62c,0x110101211000,[.raw 2 0x35ddd7f 12 0x131020a04013a0134012f06]⟩,⟨2,0x21b9a4fd92040fd875d748,0x112101010001,[.raw 2 0x35dddfd 6 0x13602013a02]⟩,⟨2,0x6a86e1a548fe50783a89e,0x1101110200,[.raw 2 0x3f5d5ff 13 0x1934012b01261907012f020304]⟩,⟨2,0x5c2739b27fe08ced5105a,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907012f02]⟩,⟨2,0x19eab84457b2ff77bcb5b0,0x1001000111201,[.raw 2 0x1f7f57d 27 0x13302000401af38322e642d022903273c1f1e1d0a1b0a1801fa13]⟩,⟨2,0x1205d93a4f4dbbe457045a,0x111201010001,[.raw 2 0x357ddfd 8 0x13602013a022404]⟩,⟨2,0x1667a39f66882d6aa0febe,0x200101111000,[.raw 2 0x3fdd57f 8 0x13102012f020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t187.length) := [(0x29a9b7cab298e64f4494a,3,38),(0x5257a6ebd1dcb4af4b9fc,13,13),(0xc6c934f15829178482568,13,23),(0x3dd8c748bfb8ce42c0a29c,14,47),(0xf947138ef7f83cdf6b784,14,53),(0x2bdaa2c2950478c958a45c,15,36),(0x7c129a4bd70030eb2bc24,15,46),(0x1a0c3031966def31c5a5c4,17,47),(0x50ec4f08a753983d262b3a,18,47),(0x8390be6d7c3edcca7bd9a8,18,51),(0x29f5464b1edd20c1303764,20,34),(0x40f51ef2e1790fe195cfb6,20,46),(0x29d3c89ae513156e32f000,20,56),(0x431a5c20036762a3ab078,22,22),(0x1c148bf570e88005782004,22,24),(0x1f69b6230e7da30eb55a,22,39),(0x2be244b32cf72b440bc676,22,56),(0x125c8a882b91de467c8bbc,23,23),(0x1b80eb1b4fff3ab30c7a44,23,25),(0x85c55553f5401f1341f760,23,36),(0xb38993f25268e78d019b56,23,46),(0x2272a0cb56f6ec129e3a3e,23,49),(0xa5fe6aad2ee4341d2b6df0,23,53),(0x997cce2b6e431ba2196d22,23,56),(0x114433511034fdc2e1da3e8,24,36),(0x609ea66d6490c5c1f5855e,24,46),(0x11811f775417166a6f30b54,24,49),(0x4779bf9afaa782968b34c8,24,50),(0x91a44109267aef01575f3c,24,53),(0x5e62b278e554c893da8194,25,44),(0x19a066b49d56b5d43b4fea,25,46),(0x4b3c22300170db1282ddb6,25,53),(0x35dcbb05a37f75cc3a9642,25,57),(0x265dc54eeaff39b2d7c33c,26,46),(0x8df252b409b1b2922e9712,26,47),(0x11f1b7063b453d313abe20,27,29),(0x5e6d0d9df089ce1b1b3584,27,50),(0x5091f6270d2c39f8a4b1e8,28,34),(0x2864ae40cf74da42eddf6e,28,54),(0x202e2640e2c52579e66558,29,29),(0x4ab33b4807d610bf5952d4,29,52),(0x71a2dc5c643bb8f7cf7e14,29,54),(0x5d0b3d93713f49b030eda8,30,50),(0x5df216ee26a485f5621592,31,50),(0xa283cb5ca266712c2932fa,31,53),(0x2ba0d27ffc2c2bb1ccb658,31,56),(0x92b7147f4918ed4d06d4a0,33,36),(0xfc6e20dd5847a74611c726,33,47),(0x1ad9d85a147eb84f6af3b66,33,49),(0x28602f6d853bb3713a4110,33,56),(0x176273744646861dba4956,36,38),(0x1d787d29287b2a872508f,38,49),(0xdaf503f5f98be392ecc4,39,43),(0x7bde1c500f9f3dac60400,39,51),(0x293516f31ffbc7f9bad2f,39,52),(0x49cef0d2c28ec9fa198bf,39,54),(0xcbb4663a411038b54a3a2,39,56),(0xd768805aa175eb67df2de,41,49),(0xc38262a389adcb358dcf,41,56),(0x7af992790ab6d9ebcf94d,42,49),(0xdbbc4a3b3ca2c8c2304ca,42,56),(0x16bb5586c0a7db3e5ea2a,43,43),(0xcd119fa2f8feb5ff8c69e,43,44),(0x41c90ec76b798a9536441d,43,46),(0x16c94ba886f5be7ff4d083,43,47),(0xc9873d7b7b920e39c1c,43,51),(0xd41a0f4e518817e4b094c,43,53),(0x98927bfb09ea000d54d6e,43,55),(0x1da445f2d55844694a5175,43,56),(0x113c4cb21a9ebe475e2dcd,43,57),(0xa0af4b5519b546349c6cd,45,49),(0x39878003f3d00e299cd31d,49,57),(0x53bdcc00752470b18ba20b,53,57)]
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
theorem conclusion : AffineWireTree.Solves t187 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N187

namespace W113Vega13.C04.N188
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t188
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t188.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x8c425010440b8afd549f00,0x1110020000111,[.raw 2 0x15fffd5 10 0x12f020138012e012806]⟩,⟨2,0xa1eb8721d8d08ea2cc8bfa,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x1b64f4e2ce1df08b22da804,0x1110010000121,[.raw 2 0x15f7fdd 36 0x12f0201963901963502ac3102932e112b0293280c27781d0a1a32190a1701fa0304bf19]⟩,⟨2,0x12e2aa3d4ee5cb1674c1e0,0x110012001110,[.raw 2 0x35f7f57 26 0x13802030432373235643419324b2d012b012a14171e1201c813]⟩,⟨2,0x52dd7114efb15b91d9b874,0x1001120110001,[.raw 2 0x1f5f5fd 12 0x134012f012e060138020304]⟩,⟨2,0x1769a52bcde71995752ab54,0x1020010101110,[.raw 2 0x1ff7757 8 0x139020c04013602]⟩,⟨2,0xab02e7c51337be6e20f8f0,0x1011010200110,[.raw 2 0x1d77fd7 25 0x3239323719361933192e192d012b012a32110131012f012806]⟩,⟨2,0xd5ce45d60dc2281902a72a,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c020138012f0128020908]⟩,⟨2,0x4aa8e822d7e12e4ad91dba,0x1101210001,[.raw 2 0x3f5ddfd 19 0x13402053805330a31052f04160410020d0f0f]⟩,⟨2,0x133d8df45a17a065730d288,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013702]⟩,⟨2,0x3eb3368b2b7f8dc2b3f930,0x1000100110200,[.raw 2 0x1fdf5ff 14 0x12d020138012f0128020902030a]⟩,⟨2,0x9db92f3db9fde4377dbc7e,0x110021000110,[.raw 2 0x35fdfd7 10 0x13802012f012e012806]⟩,⟨2,0x145e0f2eeedbd55a6b736c,0x1020010100110,[.raw 2 0x1ff77d7 12 0x1390137012d060136020304]⟩,⟨2,0x1158731edb3f575356a44ae,0x121101010001,[.raw 2 0x375ddfd 8 0x136020139020c04]⟩,⟨2,0x78652ed8d372a759bddb76,0x1000100210100,[.raw 2 0x1fdfddf 12 0x12d02013901370128020b08]⟩,⟨2,0x1d603d1814fd5481b74f8b8,0x1001010121100,[.raw 2 0x1f7775f 23 0x130020539053505340a310a2f14240221061d020d1913]⟩,⟨2,0x41937ce73308873a9f48f0,0x102111100,[.raw 2 0x3fdf55f 10 0x138012c012806013702]⟩,⟨2,0x27d116b472640b42f2b434,0x1001010120100,[.raw 2 0x1f777df 31 0x13801340133012f012e0a053905350a310a2f0a240221061d02171e031413]⟩,⟨2,0x17865b70cc85ccf4686712,0x200101111000,[.raw 2 0x3fdd57f 8 0x13102012f020904]⟩,⟨2,0xc341d3c013d2a295bce33e,0x100101211000,[.raw 2 0x37ddd7f 34 0x131024b3901af36643401af3001af2f4b2d082b072a0b2901dc1628150a0f05d519]⟩,⟨2,0x5594163304f288a2a84b2,0x1000010121110,[.raw 2 0x1ff7757 32 0x643964313230552f232e642c062b061a0e191a1706102e0d460301c81b013602]⟩,⟨2,0x117fb948c68e9450dabcfb4,0x101101210001,[.raw 2 0x375ddfd 10 0x134020b040139020c04]⟩,⟨2,0x1100501b5965256a0ed8526,0x110001020111,[.raw 2 0x35fdfd5 31 0x19393738193619353c3437333231692f012b14280a231a210c0d731b012e02]⟩,⟨2,0x3ee2e9711205eb297c259c,0x1121101010001,[.raw 2 0x175ddfd 8 0x136020c04013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t188.length) := [(0x5284b61da4c5194317efc8,13,18),(0x1478841a6c55cae12e36de,13,43),(0x1a9a7db70d1d01afedde262,13,53),(0xc65fdad2032d4804b0c372,14,55),(0x1c3e91c4805b62b964c81a6,15,49),(0x2a83b7a2ab5e0824d3bf420,15,57),(0x4c54d52a9ced6ec3253cb04,16,44),(0xaf00328722e6a2c53d5b0a,16,53),(0x28313cb31347e4f5d1a6cfc,17,49),(0x8ee2350a45521a7b09974,18,18),(0xbc63fcc304aeec7e9bb640,18,25),(0x31c810b66ee9ed83b80e9c8,18,47),(0x3313a17b85dec3bc504289a,18,49),(0x29d8f79433da7c74602e78c,18,55),(0xa04e0b402a92c3ba006322,19,49),(0x172cc58c7b2f8987a65a5ee,20,56),(0x50dd74c4413e263ca74612c,20,57),(0xfb7883cc80a1820d160c6c,21,46),(0x902aab75984f3e66a7cf48,22,25),(0x289074e97600432eaf81c00,22,47),(0x1267afda0640db78de381e4,22,57),(0xfb58e434e5987754b7f0b8,23,25),(0x3f328f5fdf96182ae0ef7a,23,39),(0x7db0b43b786af4010a1210,23,45),(0x8ba24bc9bde70a964696e0e,23,46),(0x2ddd2e4437e54a2f7f53c62,23,53),(0x1a9c014958ba035cf5e2e,24,39),(0x1be799e2ab716277fd6ab48,25,47),(0x14de0cae9a94a9b62379fc6,25,53),(0x682c9dd55c3868b1b67f68,25,55),(0xfc026861be892c00dfc7ca,26,47),(0xbacd1f853da2ba7f457c38,27,56),(0xa7581767d590c7cdbc7986,27,57),(0x87e812aa82e7d9b7048642,28,57),(0x35879d36f162fcfba2f4274,29,29),(0x28de439d9403769998a1af4,29,57),(0x2c468f732efd74bbd84b064,31,50),(0x97cb44e301439cb1e61a22,31,53),(0xb82e981437d5d5815f2a2e,31,56),(0x1e393d96f7153dc3dec08ec,33,47),(0x79f84cfa8803564fb2b9a6c,33,49),(0x6fdf3412c48d2c6e5b068a,36,41),(0x32899e33f0c4358b94bf3e,36,43),(0x2f7d4d0bc8108e8a1c9ebc,38,46),(0x7d7d38ab1463bad20ece7,39,43),(0xfe15845258e94dcd1f56b,39,45),(0x743b715083741b29b4762c,39,47),(0x103a2e52ed647fac79d17f,39,51),(0x4024f7b8ec698c417783b7,39,52),(0x23d180c309c31b2aeb4ad8,39,54),(0x8a4f98fe620e66bc398ac3,39,56),(0x1e1fe6643136b5123a388,40,41),(0xcc92f8546d9bcf0b655d7,41,44),(0x115c14d705271c7dbf8410,41,57),(0x6a0c170418530c4456d0c2,42,49),(0x61e33be3cce2ad64454171,42,51),(0x13a05cb61ee0d038701aa6,42,52),(0x60fe7a3d489d49e1033a13,42,56),(0x46e21e741064f0f8a6b6ce,42,57),(0x1b629676b9e735f69c41,43,43),(0x124e2c8e982d842649deaba,43,44),(0x7de7329198495dd7233e90,43,45),(0x3582b616703b9d2f7b5d61,43,46),(0x387f65e7121833057df39a,43,47),(0x1e1f1936ed20f4668fd95a,43,53),(0x125af73ef05037d06a5f6da,43,55),(0x1f4a3824a08d296b291e44,43,56),(0xc44284486dc6b759decb6e0,45,46)]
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
theorem conclusion : AffineWireTree.Solves t188 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N188

namespace W113Vega13.C04.N191
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t191.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1a9c9a6a799a0d9b424,0x1000210101100,[.raw 2 0x1ff775f 24 0x137020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x5134de7c7b52182fa0,0x200101111000,[.raw 2 0x3fdd57f 19 0x13102053505330a2f052e041d0216040e0f0f]⟩,⟨2,0x308b1a08fdef1455ac,0x100101211000,[.raw 2 0x37ddd7f 17 0x13102052f0a22021d0218021604150f0d]⟩,⟨2,0x104d7263953e55b2028,0x100121100,[.raw 2 0x3fdf75f 27 0x13602012a0329012703261e210a1f1e1a0a160a1201880d02d415]⟩,⟨2,0x85f99af5015aaf2470,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13702482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x62cc6078ba17d21778,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x244d0ec7b8d7ebdaac,0x1101110200,[.raw 2 0x3f5d5ff 13 0x1934012b01261907012f020304]⟩,⟨2,0x19fcca12419c6aa4d4,0x101111200,[.raw 2 0x3fdd57f 21 0x136020604053505330a2f052e041d0216040e0f0f]⟩,⟨2,0x702e1c8183cf2f834,0x1101210001,[.raw 2 0x3f5ddfd 21 0x134021931322f192e012b01273223320a32033211]⟩,⟨2,0x58783e0de56ddcac20,0x1101110002,[.raw 2 0x3f5d5ff 8 0x13402012f020304]⟩,⟨2,0x34ac6f7d724addea48,0x111001010211,[.raw 2 0x357ddf5 21 0x1936012b0220021d0a1c021a0c0e0a0d1e11013702]⟩,⟨2,0x3ea4e23a2c38213d74,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013702]⟩,⟨2,0x47cbcf146347e3de00,0x1011210000111,[.raw 2 0x1d77fd5 17 0xa370536041d0216020e020d050d013102]⟩,⟨2,0xed03a5183e4064116c,0x200111100,[.raw 2 0x3fff55f 19 0x136020a37052f0525061d0219020e14030a0f]⟩,⟨2,0x239d4d6aa37c612388,0x100201111000,[.raw 2 0x37fd57f 17 0x131020a370536041d0216020e020d050d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t191.length) := [(0x4364e76966cbc896de,3,38),(0x2c46c9cd9ebcf5504,3,41),(0x118ae6fc071ec67c04,10,42),(0xce57a0c82c4db8cf28,13,13),(0x5fe29fc7f6fe430400,13,14),(0x128b9bd06417432be8,13,31),(0x13592c9cefa940ca30,13,39),(0x8b12b4d12fcf326e0,14,39),(0x981a4539941fd3af88,15,22),(0x1edfde25ba2771a7558,15,49),(0xbb8cc1d7add4cc8d50,16,22),(0x40d42014ea1d191580,16,31),(0x235daf1a7ab334bb60,17,31),(0x1261b4b55e03885966,17,43),(0x61163411fbde28ab58,18,18),(0x4d5ab33da2788abcc8,18,26),(0x1870fcda011a442f70,18,31),(0x39e60a5c131da562a,18,43),(0x3e45d68b787f1be710,20,25),(0x2d9a2cbb0a9b5c6408,20,28),(0x390308f1d9764daf18,21,27),(0x14e574a2859c0ecee0,21,29),(0x4fc86f945545e026d8,22,23),(0x191edba0b73f13eae8,22,24),(0x19e5e7a3518c8c4fd68,22,26),(0x19a06e1a3c5d65e308,22,30),(0x69a3900e44e59cc108,22,31),(0x3845d31b4d65f9bef0,22,33),(0x57b3ee7252976611a,22,38),(0xe762c30fe7254a52c,22,41),(0x8a997544256292ef68,23,25),(0x1122ddb87e6dad0308,24,25),(0xd3e32b70518c836bd0,25,29),(0x165c1f2c0d711389e,25,38),(0x2c117689530a6724c,25,41),(0xd9fd5667a3233d70,26,33),(0x1cd6fb54ae007b596ec,26,49),(0x1ad24bb150992b6dc0,27,50),(0xb4b796ad64c3b5a058,28,28),(0x35b8937d97834091758,28,29),(0x162034d9fcf56223c0,28,33),(0x2864bf7e7d5ab7aba4,28,43),(0x535fbbe54e345c4168,29,30),(0x22f9df564b3e371c8,29,32),(0xb3f8c1a9f683b038c,29,39),(0x44186de33a905e9c00,29,43),(0x2fee6bce25ef4a3ce8,30,33),(0x1a5cb2f374be0e9250,31,32),(0x43a7004a012eb903e8,31,33),(0x49a81a721688bae150,31,51),(0x11c1d2ff91eb5e2ef3c,33,49),(0x4cbed07589e723400c,33,53),(0x372e3ec6c9f7086408,35,38),(0x87e7d98f2e122065c,35,39),(0x2ba3b57ad4cf0f43b4,35,41),(0x236fd6060e80ffbb55,38,40),(0x35f9c08b1d3cd67b3d,38,49),(0x3063c26e822597dda,38,50),(0x109eb4d415fb673c40,38,54),(0x686a83389a6e5cb0f1,38,55),(0x11226b243c5a26c52,39,43),(0x1171cf5696a78df1bc,39,51),(0x1747b1dffe37bfd4fe,39,52),(0xf7d898dd27ddb1822,39,53),(0x1143d4aa2e2151c8a4,40,41),(0x4157eeacb0916364c6,41,49),(0x43641f8bd635321794,41,54),(0xc6acadc8ad6050e8,42,43),(0x1a29ac1ee32ec287e,42,49),(0x2601134f4670133c20,42,50),(0xb2c42e7f353ec44b2,42,54),(0x2403eca9816209cfd,43,43),(0x1af67ab26009ffeae,43,45),(0x447dd93e742060d06,43,52),(0xc6e5668b8f886764,43,54),(0x521000fd64d26aa3e6,43,55),(0x30dad09b281277400a,44,53)]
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
theorem conclusion : AffineWireTree.Solves t191 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N191

namespace W113Vega13.C04.N192
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t192.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x8cd3b96c23c025cf762,0x1020110101100,[.raw 2 0x1fd775f 6 0x13202013702]⟩,⟨2,0x172c30a5e51b94b8098,0x110121100,[.raw 2 0x3fd775f 10 0x1360207040137020c04]⟩,⟨2,0x71ec64566d78d067f82,0x1000110121100,[.raw 2 0x1fd775f 21 0x536053505320a2c021f02190218040d0f11013702]⟩,⟨2,0x1055a4f65aa1f376c53c,0x100121100,[.raw 2 0x3fdf75f 27 0x13602012a0329012703261e210a1f1e1a0a160a1201880d02d415]⟩,⟨2,0x176580b3fbc87d3dffc,0x1000110120100,[.raw 2 0x1fd77df 10 0x12d0207040137020304]⟩,⟨2,0x7363286231d00b9504c,0x200101111000,[.raw 2 0x3fdd57f 19 0x13102053505330a2f052e041d0216040e0f0f]⟩,⟨2,0x57667cd7b38ad5c4a6,0x200110101100,[.raw 2 0x3fd775f 8 0x135020137020c04]⟩,⟨2,0x51daa1165cecfe8411c,0x100101211000,[.raw 2 0x37ddd7f 17 0x13102052f0a22021d0218021604150f0d]⟩,⟨2,0xfb6be0ec0a9c2267eb4,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0xe1b824b43c2c1c051c,0x100211100,[.raw 2 0x3fdfd5f 19 0x136020a31052f0525021d02190416020e0a0f]⟩,⟨2,0x7f1efff07324e824aea,0x121001010011,[.raw 2 0x377ddf5 6 0x13702013202]⟩,⟨2,0x2ed4e2ed52ec0d478cc,0x1101110002,[.raw 2 0x3f5d5ff 8 0x13402012f020304]⟩,⟨2,0x4f600170154f78ce10a,0x1101210001,[.raw 2 0x3f5ddfd 23 0x13402193719321931322f192e012b0127322332033213]⟩,⟨2,0xf1448d0a750722dc98,0x101001210011,[.raw 2 0x377ddf5 23 0x1e371935012b2823061d021c0a19021308123213013202]⟩,⟨2,0x109ba8b88518e7958d4,0x110101020011,[.raw 2 0x35ddff5 8 0x137022404013002]⟩,⟨2,0x19ff81e19e068c4e2de,0x110001020111,[.raw 2 0x35fdfd5 12 0x1370136012f020608012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t192.length) := [(0x9eb8a3f7b6f9420b3e8,3,15),(0x3a5e50719278db3ed460,3,16),(0x3ddb691c114f0af4889c,3,26),(0x4c56d0086c2043ce040,3,33),(0x22589564f6a30be4e0c,3,41),(0x443d66d5fe3936ca4,13,25),(0x2344661f050c5d33620,14,14),(0x6978af232f65bf8198,14,39),(0x1b22efb572d27dab10c6,15,54),(0x1db80a03e23b551f580,16,22),(0x53f77e0f9c6d2059d46,16,49),(0x14eb66377f400094f6da,16,54),(0xdfebaeb24847b467b8,17,43),(0x54869be3123b7f12684,18,18),(0x35fa1774c557dba88e,18,43),(0xdc6afeed8e6ee67ba8,18,44),(0x1163801f9bb14f29b8e,18,47),(0x16dbb20c69f2bb9c0c70,18,49),(0x25da724b63e5c69a704,20,25),(0x12f17292bad5d899cc4,20,31),(0xa15c9c778d4614c769c,20,35),(0x103986953d90a7b0637a,20,49),(0x2e33e8ba35fb432e68e,20,54),(0xc428b6c20a40baa9f4,21,23),(0x14b93da699908bdce1e8,21,36),(0x15e02d74a5c7752673a0,21,46),(0xbd3908f210f59d6283c,21,50),(0x7979fd9d642adacd0e4,22,22),(0x526401b83c2fb06338,22,26),(0x1976a0adb47c8b24eb64,22,29),(0x7241a067f5b20158cb8,22,34),(0xde1f78aac6618ef3d40,22,46),(0x2393baed91f56157cea,22,47),(0x1408ac820ba86822b944,22,53),(0x12312ab03b8691fbfec,22,54),(0x96116d64d1fa2681e4,23,23),(0x891c609dbcdb438963c,23,25),(0x9b93b6700e8e9fe8eee,23,45),(0x4cd6d16217d9a5924bc,23,50),(0xd1a54f145497d5ddd8c,24,49),(0x1682645dec02c6060a8,25,27),(0x28b51d76638de9594c4,25,29),(0x23455cc3100c0393c22,25,46),(0xe127a6851a2947652ec,28,54),(0x130f04040ea2afcbc05c,29,29),(0x1d606fe734d55b3b990,29,31),(0xcd092d058be0da8fd4,29,39),(0xc115a5d82290961a8da,29,40),(0x2f3da210bf3aad2174c6,29,49),(0x1804f5854867d37d41bc,29,55),(0x4eddf93b6d6ef388c6c,31,32),(0x352777354aafbffaa38,31,33),(0x2b9bde608284c4a934,31,39),(0x545a6ff2cdfa4c7910,31,41),(0x19393ee3c607c18a4504,32,53),(0x7981ab81f8839612576,32,54),(0x4953b7b2acf89d8056c,35,41),(0x37a4cd31f23763b8b6,36,38),(0x2b754e48c8e12e9ed44,36,42),(0x69ed1cda5d191a562f,38,50),(0x57c4570dea7ad911,39,43),(0x28739460fa4bc5818de,41,49),(0x8e91778a2fcb7d760d,41,53),(0x7c90eec2ff1f427ab,41,54),(0x2f6e7e507b3c4366c6,42,43),(0x34dbb88672d609dc252,42,50),(0x2887200c0387c99483d,42,54),(0xf6e17a13ad21db2ed,43,43),(0x8777c8ea54a791688e,43,44),(0x138061a283b778dcaf0,43,45),(0x1b9d943f5a4743bc6f8,43,47),(0x1730b2513e11a6f6108,43,50),(0x14499a90a5de2bd1587,43,51),(0x14ede9bf85a3bcd4f30,43,53),(0xccc9947e1c17f438456,44,53),(0xce3c045766891e12d3,50,53)]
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
theorem conclusion : AffineWireTree.Solves t192 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N192

namespace W113Vega13.C04.N195
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t195
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t195.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x17d7ffadf4ee625400f0,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020131020904]⟩,⟨2,0x2572be3edf1f0604137c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x5f7988e3698b54e7dcc,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12d020136020304]⟩,⟨2,0x168f7626f0f79128972e,0x200100111100,[.raw 2 0x3fdf55f 23 0x53714350f330f310a2f052d0221061d021a1e13013602]⟩,⟨2,0x4018dd092c452766e978,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013602]⟩,⟨2,0xfcc4bcc088cc234e162,0x1001010200110,[.raw 2 0x1f77fd7 16 0x138020904013701360131012f01280a]⟩,⟨2,0x6655f10123de73b1494,0x1101110200,[.raw 2 0x3f5d5ff 13 0x1934012b01261907012f020304]⟩,⟨2,0x1b64ad55baac269aa1e,0x1110010201110,[.raw 2 0x15f7f57 35 0x4b38643732353233323101c82f012b062702de230a1d5010460d03f40303c21b013402]⟩,⟨2,0x2f198fb3417ff491bdf6,0x1000010101120,[.raw 2 0x1ff775f 26 0x1380203040329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x372d72a3099bebe0bf4,0x1000010200110,[.raw 2 0x1ff7fd7 27 0x13802012a0329012703261e210a1f01881c1e1a0a160a1202d415]⟩,⟨2,0x17e0895ca3a2d11d72b6,0x1000010100120,[.raw 2 0x1ff77df 29 0x13802322e032728210a1f561d141c141a0a160a12140d029803028917]⟩,⟨2,0x1614f95a2787526b15f0,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x2d255a666e485821134,0x1010110201100,[.raw 2 0x1dd7f5f 29 0x132020a3614350a330a310a2f012b0f2832230e1d06190412040d2819]⟩,⟨2,0x6fea87f9c512332c2ea,0x101001210011,[.raw 2 0x377ddf5 29 0xa3614350a330a310a2f012b0f2832230e1d06190412040d2819013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t195.length) := [(0x804a236254662c97750c,3,26),(0x17d3703b6993c05980e,3,38),(0x3a6ec44ffd42caa3512,3,41),(0x31487c1587f8145ff6c8,13,13),(0x74fb6109bc511dafec8,13,22),(0x1f2e8731b3b8b533647c,13,23),(0x1d3c877c4bb899c67fc8,13,31),(0x42c5a67c70749f12df8,13,39),(0x2246b161cfdbaf393a88,14,14),(0x5cad5745d8176dbd7d2,15,50),(0xc777a89634922e11422,15,55),(0x2361defcb8148ebfa5c,15,56),(0x12434bcc8a9d1da63bd4,16,23),(0x422402a7a10103b40c2,16,53),(0x160089880de02152120a,16,56),(0x28470d140f38a5628950,18,44),(0x32ffc38f630c716de474,18,47),(0x30d0907368be70c517ae,18,49),(0x1ecc5b6c00a6815822a,19,49),(0x1f710e998333e84c6846,19,53),(0x413e431b1c0361ac1a8,20,31),(0xea6a13d2e13ebf6e7a6,20,49),(0x44116a75e27e1986acfe,20,55),(0x837f9e064e651d12d7c,20,56),(0x9952e08ed6bb24017cc,22,23),(0x11d9fb60fb21cf0a9806,22,47),(0x7d5a36e7a3cded9458d6,22,48),(0x4fcd5b9a810f1a6ea006,22,53),(0x14f4a5b7a489e55c2f4,22,55),(0x37a24acb54656fe1a46a,22,56),(0x20d352b99c019da4d284,23,23),(0x573b55d438345fbacb0,23,33),(0x20110e0ff35bc99b36bc,23,36),(0x35e578ac92800a5fcb4,23,41),(0x57249078f83506952d02,23,44),(0x11b046ccd7d3bc5d9a84,23,50),(0x22c7f512f36962359f38,24,29),(0xb27d90c5cbee41f48210,24,36),(0x8cbec7dd6501dad3a36,24,44),(0x2a6645661dbe09bcf126,24,49),(0x25882dac1522c317578c,25,46),(0xc585ee6067a6c1b4752,26,50),(0x30527d82d64545ca07f4,26,56),(0x10126cddc7a93a82eb24,27,29),(0x146c47db554e6747ecd6,28,52),(0x124f40ffaa75a5e55274,29,29),(0x364d6bbb49e89844604,29,31),(0x54231d68c3b554fdae6,29,38),(0x453575e23d960a3aa3e,29,43),(0xed0e244fa5ef665008a,29,52),(0xc747aa450f179bea874,31,33),(0x88e54ed5b7846f6c4e2,31,39),(0x7ef8bafe22e3b39106dc,31,50),(0x64cd4d28458cac823eaa,32,53),(0x26591bef7b764521a14e,36,43),(0x6f9f87d2e72215a9f23,38,50),(0x19b3fe0336444e7b05b,38,54),(0x16ad7e5c4b6f13b189d,38,55),(0xd986516aa55d114d36b,38,56),(0x4ae4e6cf14b9ec42af9,39,48),(0x169affe56685ee947e3,39,49),(0x1abcbd73521938a58b87,39,51),(0xc53efa068e19d77effc,39,52),(0x338ac70072602f8bb32,39,53),(0xa302b0d5521376f8a9,41,53),(0x9e4d860b932180fd6d0,41,55),(0xaacbe3e7ce190ef293,42,51),(0xaa69c27bd7f207429c7,42,56),(0x57fdfd28761b20504a,43,43),(0xfcf1f17740b7a8f899b,43,44),(0x7e8a54e906deee0e121,43,46),(0x3a2daa1ad02fb6b0120,43,49),(0x3c2995dc7555e7ad7cf,43,53),(0x2504e843affba9c1c52d,43,54),(0x5825c5800fffcc0d3fa,43,56),(0x1616fc325e0bd8b75299,44,53),(0xab53e1b07d45022b038,50,55),(0x1ec49d193fc6b1d91ebb,53,55)]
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
theorem conclusion : AffineWireTree.Solves t195 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N195

namespace W113Vega13.C04.N197
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t197
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t197.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xc5536bcd10787afb220,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x698fcbadbc4cc9edcac,0x1110010001112,[.raw 2 0x15f7f57 8 0x12f020304013402]⟩,⟨2,0x15ac09c7ee0ea9cd4afe,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020131020904]⟩,⟨2,0x8981072bcb254ce93de,0x1110010001211,[.raw 2 0x15f7f75 13 0x12f0203041934012b01261907]⟩,⟨2,0x7d228098a239311b9ca,0x1101110200,[.raw 2 0x3f5d5ff 13 0x1934012b01261907012f020304]⟩,⟨2,0x140712f2c7aafea27c22,0x200101111000,[.raw 2 0x3fdd57f 19 0x13102053505330a2f052e041d0216040e0f0f]⟩,⟨2,0x70bcdc5e67ce7b761f0,0x1001010120001,[.raw 2 0x1f777fd 26 0x139024b3819374b326431192e082b022701262821320d01af15]⟩,⟨2,0x9b8277a55ef4d017390,0x1001010121001,[.raw 2 0x1f7777d 25 0x1390203040d2b0129072602ac240a213c203c1d3c0d02c511]⟩,⟨2,0x3b0df6d7e2871d7aea24,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013602]⟩,⟨2,0xec82ef37d3640f5a036,0x110101021110,[.raw 2 0x35ddf57 26 0x4b3819374b326431192e082b022701262821320d01af15013902]⟩,⟨2,0x1d5c2d9316b92a4358f8,0x1001010200110,[.raw 2 0x1f77fd7 19 0x1939012b01271907013701360131012f01280a]⟩,⟨2,0x781a9706379a66aaa7e,0x1001010201110,[.raw 2 0x1f77f57 21 0x1939012b0127320319090137013601340131012f0a]⟩,⟨2,0x160c42ce96c78b96d008,0x200100111100,[.raw 2 0x3fdf55f 29 0xf390537323523332331142f0f2c012b06210e1d041c040f5019013602]⟩,⟨2,0xe125ecc70250b702d12,0x1002010100110,[.raw 2 0x1ff77d7 11 0x1939012b01271907013802]⟩,⟨2,0x1eab7b721ab43921cbf8,0x1010110101200,[.raw 2 0x1dd777f 27 0x1320232392d383231042b0221021c021b021a0211140e020d3717]⟩,⟨2,0xddcf223a077c7bbb068,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x1d24b1683f9cd69bbf50,0x110101200110,[.raw 2 0x35ddfd7 27 0x32324b31192f032b022a012732230a201e1d0a1564150139020304]⟩,⟨2,0x10988df4bbec2119efa2,0x1000210100110,[.raw 2 0x1ff77d7 13 0x1939012b012732241909013802]⟩,⟨2,0x48e924c33906802f1c8,0x101001210011,[.raw 2 0x377ddf5 27 0xf390f360a350f31022b1423041d0a1c04190412040d2317013202]⟩,⟨2,0xf55f482c5341f029e9c,0x101001010211,[.raw 2 0x377ddf5 27 0x32392d383231042b0221021c021b021a0211140e020d3717013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t197.length) := [(0xb7b649586abb11a3b14,13,43),(0x6246825ff5cb9015fe50,13,54),(0x6caa9940d5ced9c242e,14,43),(0x3c81f0bb91408694166,14,47),(0xad953937e789a4717676,14,54),(0x2fcd3e4a9f005864c9b8,16,31),(0x2e3ec081ed8d35274fc,16,43),(0x39857aaf53cad6c54fa8,16,51),(0x4bd2542477e562ff7de0,17,49),(0x8d69f01f575c28c2f64,18,18),(0x3db1f4dca4aaabaf300,18,23),(0x19eacbbc083c1b3ee4a,18,43),(0x2eb3686fcc8d9f532da8,18,44),(0x382a1b7278e82194c894,18,47),(0x1c9382f46fbe56917944,18,53),(0x13df2775af4b941038c,20,43),(0x5c4d14b47c90a0d2800,20,55),(0x236e9e5f6c6854205838,22,24),(0x164a4f0332f27991f68,22,29),(0x40bfbc38c4639bb1e1e,22,38),(0x7b783a03cf99259f4894,22,53),(0xc7c88d40b7c76059400,23,25),(0x437fcf4ca9439d5d68a8,23,45),(0x1c4f5cae795742c0b2d0,23,49),(0xaaa1af0b058b87abe90,24,45),(0x32c98288dd6a44e16ac,24,51),(0x632ab349ba36bf12ab2a,24,57),(0x327c73f08cab01ddf94,25,25),(0x1c3224ed59b8884c02c,25,29),(0x33654e5f9d6326a6f898,25,46),(0x43c53642ad5ff2446bc4,25,54),(0x2dc1d01b0d4a57064fa8,26,49),(0x4178d5bf00edaa750cdc,28,29),(0xffbfcccf11f734d0540,29,30),(0x339624b1ad88a9a55f80,29,32),(0xa1c512aa25841caadf4,29,38),(0x7d70feb82af6a118d8d8,29,40),(0x21442381f20f6deef06,29,43),(0x5f11374415f2968a4a,31,39),(0x51883db952823d700c,31,45),(0x371a1d480f03553023fc,31,50),(0x65f1990b9484a67735c4,32,53),(0x63ea974c1fd3e53b26c,33,43),(0x23ebb046b9293826f658,33,47),(0x8d6fc37448525f6dd6,33,49),(0x47724ca9b011f52bf86,36,42),(0x1683beab3e7836996e,38,43),(0x214819d11474284478d4,38,49),(0x1d9cfee67cd9bf8081b1,38,50),(0x1acac1922cea37adc8cf,38,54),(0x2f0d04f4410e55cf939,39,40),(0x23b5125fcd023d0ed9d,39,43),(0x272ec506aaf3e10c340,39,49),(0x539f33d2ceea2c33273,39,51),(0x4319362f8c777eb29f0,39,52),(0x635f8df66dbfece8745,39,55),(0x3940fc29e13ef304e58,39,56),(0x5d742941b16c4c2bbb9,39,57),(0x8ba909e1790316e3c9,41,43),(0x495cdef1ebb47fbed8e,41,49),(0xf5dfb7df14726d834d,41,57),(0x867d0759bedd2d464c3,42,49),(0x20203caf382f8f4c2a7,42,50),(0xe22fc420d80f7844b4,42,53),(0x2abedafec2b4544185,42,57),(0x142dd5b47ab02f0059b7,43,45),(0x97c76ae3f09b45afcb,43,50),(0xd6b381e1d5f9b7b1b0,44,47),(0x235c12186974adb470a5,45,45),(0x871d5cfec04c9deb43b2,45,53),(0x8ce533fb00676c2dcfb,50,50),(0x1a2c5bbba6d59278b0b0,55,55)]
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
theorem conclusion : AffineWireTree.Solves t197 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N197

namespace W113Vega13.C04.N198
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t198
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t198.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,62948,0x200100111100,[.raw 2 0x3fdf55f 23 0x53714350f330f310a2f052d0221061d021a1e13013602]⟩,⟨2,0x23f59,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013602]⟩,⟨2,99762,0x1110010201110,[.raw 2 0x15f7f57 12 0x139012f012e022308013402]⟩,⟨2,19801,0x1110210001110,[.raw 2 0x15f7f57 10 0x139012f012e06013402]⟩,⟨2,0x219b6,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,80651,0x201101111000,[.raw 2 0x3f5d57f 8 0x131020904012f02]⟩,⟨2,0x2aaed,0x1010110201100,[.raw 2 0x1dd7f5f 29 0x132020a3614350a330a310a2f012b0f2832230e1d06190412040d2819]⟩,⟨2,93891,0x110201001110,[.raw 2 0x35fdf57 10 0x139020134012f012e06]⟩,⟨2,29592,0x1001010110201,[.raw 2 0x1f775fd 10 0x1340130012f06013902]⟩,⟨2,79053,0x110101001210,[.raw 2 0x35ddf77 10 0x1390201340130012f06]⟩,⟨2,28585,0x200101111000,[.raw 2 0x3fdd57f 19 0x13102053505330a2f052e041d0216040e0f0f]⟩,⟨2,45947,0x100101211000,[.raw 2 0x37ddd7f 17 0x13102052d0a22021b04160215020d0f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t198.length) := [(2690,0,0),(5517,0,1),(5526,0,2),(5499,0,3),(5391,0,4),(5518,0,5),(5632,0,6),(5415,0,7),(5450,0,8),(5735,0,9),(5461,0,10),(5640,0,11),(5488,0,12),(0x7dfd3,0,46),(2714,1,1),(5581,1,2),(5554,1,3),(5388,1,4),(5503,1,5),(5487,1,6),(5642,1,7),(5341,1,8),(5554,1,9),(5490,1,10),(5395,1,11),(5581,1,12),(2838,2,2),(5560,2,3),(5472,2,4),(5456,2,5),(5264,2,6),(5691,2,7),(5325,2,8),(5400,2,9),(5495,2,10),(5394,2,11),(5587,2,12),(0x2f276,3,3),(5459,3,4),(5523,3,5),(5527,3,6),(5448,3,7),(5602,3,8),(5491,3,9),(0x8867e4,3,10),(5491,3,11),(5462,3,12),(0x24721,3,13),(0x4c695,3,35),(0x57ad6c,3,47),(0x7b142,3,49),(0x2ad72f,3,51),(0x15565d,3,55),(2574,4,4),(5568,4,5),(5943,4,6),(5389,4,7),(5671,4,8),(5816,4,9),(5498,4,10),(5503,4,11),(5466,4,12),(2772,5,5),(5512,5,6),(5469,5,7),(5588,5,8),(5533,5,9),(5515,5,10),(5544,5,11),(5483,5,12),(2646,6,6),(5573,6,7),(5516,6,8),(5341,6,9),(5579,6,10),(5708,6,11),(5560,6,12),(2694,7,7),(5496,7,8),(5557,7,9),(5454,7,10),(5501,7,11),(5420,7,12),(2700,8,8),(5746,8,9),(5493,8,10),(5816,8,11),(5559,8,12),(2547,9,9),(5646,9,10),(5349,9,11),(5496,9,12),(2745,10,10),(5595,10,11),(5497,10,12),(2674,11,11),(5498,11,12),(2716,12,12),(0x20dfb,12,43),(9286,13,29),(0x14ad04,13,34),(9122,13,43),(0x40bb4,13,47),(0x35e60,13,50),(0x9c12a,13,54),(0x4813b,13,57),(11847,16,43),(0x57aec,18,49),(8661,19,43),(0x8cb65,22,53),(0x29559,22,55),(0x34217,25,46),(33555,25,51),(0x308e1,28,53),(0x209ab,29,31),(0x91f59,29,35),(33835,29,43),(0x42ca5,29,49),(0x54928,29,51),(0x6b9a3,29,53),(0x102dcd,29,55),(0x540bb,29,56),(94375,29,57),(0x66449,31,46),(10437,32,43),(0x1930ea,34,40),(0x7326a,34,48),(0x1ae715,34,51),(0xd9c39,34,52),(0x167461,34,53),(0x4d7f9,34,56),(0x7d04d,35,36),(0x1a762,35,43),(0x1018d8,35,46),(0xd76a2,35,47),(93947,35,50),(0x3e180,35,53),(0x8fe7c,35,57),(2203,39,43),(0x21492,40,46),(29819,40,49),(5704,43,45),(71484,43,47),(19355,43,49),(2519,43,51),(6694,43,57),(24786,45,53),(0x8c6a2,46,49),(0x14177b,46,51),(0x50caf,46,52),(0x43cb5,46,56),(0x132605,47,53),(0x77e8b,47,55),(0xd77ac,49,49),(0x9ac78,49,53),(0x68bf3,49,54),(0xaf634,50,53),(0x1f40a5,50,55),(0xa1990,51,53),(3495,51,54),(0xd526f,53,55),(0x182a4f,53,57),(0xd71ec,54,55),(0xf7f77,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(53138,![4,-1,1,0,-1,-1,-1,-3,1,0,-4,1,2]),(598,![37,-13,9,-1,-6,-10,-10,-26,11,3,-40,8,22]),(557,![20,8,-6,3,37,-2,-32,11,6,-40,9,-6,3]),(305,![14,-5,2,-9,-24,2,26,0,39,-24,11,-40,-4])]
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
theorem conclusion : AffineWireTree.Solves t198 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N198

namespace W113Vega13.C04.N199
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t199.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2c4dc,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12d020136020304]⟩,⟨2,0x2166b,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013602]⟩,⟨2,17790,0x1110010201110,[.raw 2 0x15f7f57 21 0x1931322f192e012b01273223320a32033211013402]⟩,⟨2,0x534de,0x1010210101100,[.raw 2 0x1df775f 31 0x1320228371435053405330f310a2d012b0621221d061a041806170212501b]⟩,⟨2,0x26503,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,55887,0x1110010001112,[.raw 2 0x15f7f57 8 0x12f020304013402]⟩,⟨2,11628,0x101201010011,[.raw 2 0x377ddf5 31 0x28371435053405330f310a2d012b0621221d061a041806170212501b013202]⟩,⟨2,72888,0x1001010200111,[.raw 2 0x1f77fd5 41 0x3c23701e135048d3401963303c22f4b2d152b0b2a02ac22141a78197818028e160aad1b0131020a04]⟩,⟨2,25383,0x100101211000,[.raw 2 0x37ddd7f 17 0x13102052f0a22021d0218021604150f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t199.length) := [(12219,0,0),(23188,0,1),(22947,0,2),(23132,0,3),(23153,0,4),(23365,0,5),(22252,0,6),(22801,0,7),(23485,0,8),(22797,0,9),(22963,0,10),(23858,0,11),(23556,0,12),(0x66c62,0,46),(0x20237b,0,49),(0x3ed151,0,55),(11336,1,1),(22721,1,2),(24006,1,3),(24007,1,4),(23265,1,5),(23348,1,6),(23237,1,7),(23429,1,8),(22925,1,9),(22637,1,10),(22994,1,11),(23742,1,12),(11581,2,2),(23930,2,3),(24183,2,4),(23137,2,5),(23016,2,6),(22932,2,7),(23061,2,8),(23421,2,9),(23544,2,10),(23424,2,11),(22727,2,12),(11429,3,3),(22865,3,4),(23088,3,5),(23083,3,6),(0xf2950,3,7),(23056,3,8),(23115,3,9),(23137,3,10),(23079,3,11),(23080,3,12),(0x27d642,3,13),(0x29635,3,29),(0x778ff,3,31),(0x3ad93,3,47),(0x1a5b7a,3,52),(0x1fd97e,3,53),(11236,4,4),(23026,4,5),(23432,4,6),(23224,4,7),(23089,4,8),(22885,4,9),(22706,4,10),(22963,4,11),(23414,4,12),(11662,5,5),(23308,5,6),(23348,5,7),(23315,5,8),(23259,5,9),(23223,5,10),(23250,5,11),(23419,5,12),(11993,6,6),(23847,6,7),(23194,6,8),(23920,6,9),(24094,6,10),(22797,6,11),(22753,6,12),(11870,7,7),(23362,7,8),(23544,7,9),(23504,7,10),(22853,7,11),(23319,7,12),(0x78f6bf,7,35),(11665,8,8),(23143,8,9),(23060,8,10),(23146,8,11),(23570,8,12),(11853,9,9),(23740,9,10),(23293,9,11),(22983,9,12),(11866,10,10),(23520,10,11),(22954,10,12),(0x35995,10,31),(11985,11,11),(22979,11,12),(11840,12,12),(0xd8557,12,53),(10167,15,43),(11369,16,43),(6540,17,43),(19133,18,43),(0x34a0a,18,49),(16319,19,43),(43701,22,25),(0x6b479,22,31),(7837,22,43),(0x65f9f,22,47),(0x1c1186,22,51),(52600,22,52),(0x363a0,22,53),(0x114966,23,50),(2004,24,43),(0xa45ef,25,36),(52880,25,40),(0x62459,25,50),(0x89daa,25,55),(0x2ebf6,28,49),(90324,29,29),(15038,29,31),(0x114e2b,29,35),(0xc3442,29,40),(0x14f844,29,53),(0x47d79,31,35),(12755,31,39),(0x79493,31,49),(7757,33,43),(0x1a4681,34,40),(0x141297,34,51),(0x24b85b,34,52),(0x11bbef,35,46),(0x309e24,35,55),(0x1a05e7,36,40),(84777,36,51),(21620,36,53),(0x5aa02,40,46),(1450,42,43),(22563,43,45),(754,43,47),(15063,43,50),(67473,43,53),(64375,45,55),(0x4a633,46,51),(0x472c5,46,52),(0x92764,47,49),(0x1d8e14,47,50),(0x1185a2,47,53),(0x209bea,48,50),(0xb0d24,49,49),(0x1c167a,49,50),(0x4f15e8,49,51),(0xb79fc,49,52),(0x22ad1a,49,53),(0xf7542,49,55),(0x75645,50,51),(0x335cce,50,53),(0x2f93e3,51,55),(0x8f596,52,55),(0x840ba,53,54),(0xea041,53,55),(11845,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(570,![40,5,-9,0,2,3,-38,-18,8,-23,-24,13,19]),(34143,![1,-3,2,0,-4,0,4,0,0,-1,-3,0,3]),(346,![10,-26,24,0,-40,-5,38,3,-3,-10,-32,5,26]),(51072,![1,-3,2,0,-1,0,-1,-2,-1,1,2,4,-3]),(131,![15,-25,24,0,-12,-5,-11,-22,-14,12,24,40,-30]),(0x1af5b,![1,2,-2,0,0,2,2,1,-4,-1,0,2,-1])]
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
theorem conclusion : AffineWireTree.Solves t199 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N199

namespace W113Vega13.C04.N202
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t202.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5d613c40a3137bb226,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x2fc1ca4107a993b338,0x200101111000,[.raw 2 0x3fdd57f 8 0x13102012f020904]⟩,⟨2,0x96455eae9c06c0ae0,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907012f02]⟩,⟨2,0xa7201d430e2263454,0x100101211000,[.raw 2 0x37ddd7f 17 0x13102052f0a22021d0218021604150f0d]⟩,⟨2,0x16bab04669a2169d0a,0x1000010101120,[.raw 2 0x1ff775f 24 0x135020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x20291a9d1ac26b4166,0x1000010201110,[.raw 2 0x1ff7f57 25 0x135020533232d05251e230a22021d1a1c0c1b0219080d4115]⟩,⟨2,0x7f1913a1ec973fe36,0x1110010200110,[.raw 2 0x15f7fd7 19 0x19351934192f012b012919253223320f012802]⟩,⟨2,0x37c51ac5b806405812,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020133020904]⟩,⟨2,0x163f10223c675ea1ac,0x1000100210100,[.raw 2 0x1fdfddf 12 0x12d02013302230209020308]⟩,⟨2,0x70d4c4fabc2209202,0x111101210001,[.raw 2 0x355ddfd 25 0x533232d05251e230a22021d1a1c0c1b0219080d4115013502]⟩,⟨2,0x2ec23998013364d7e,0x110100021100,[.raw 2 0x35dff5f 24 0x1340203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x59fb533bd5f8badee,0x110100011200,[.raw 2 0x35dfd7f 27 0x1340219300b2b062a01fa230a1f0a1964170a150a12320e02ac15]⟩,⟨2,0x84f1e1b937ef35e9c,0x1001020111100,[.raw 2 0x1f7f55f 6 0x13002013302]⟩,⟨2,0x165a2735615443513e,0x1000010101210,[.raw 2 0x1ff7777 19 0x135020a34052d0528021c021b0219040e0a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t202.length) := [(0xfaa7ab43d2a6fa8ab0,3,47),(0x14929d473a4029ae310,10,24),(0x10e5f5091773f68afb8,12,23),(0x223944c13e0a4c1464,12,43),(0x4421a6b5d0495b2378,13,23),(0x3a0be3003ef9d16dc8,13,25),(0x519d1561843545b96,13,43),(0x1c8ae4b25bdebaedb6,13,45),(0x55ef15a08c9a30b714,13,52),(0x45aad07821546b7c14,14,14),(0x31ea105c83dc6e916,14,39),(0x7f37c9bc8c5241acc,14,43),(0x99c03347c0b9b74c02,14,45),(0x2bfb2b229abe8079e2,16,52),(0x12c8abd5d380d815c0,18,18),(0xd440bfe9047ee9e8,18,43),(0x438032251a40dd1c0e,18,52),(0x378cebb021d598c9be,18,53),(0xfeef9d42a83a81fe0,19,53),(0x2804405cced77a7104,20,35),(0x775b5f78f74a3eabe2,20,51),(0xc195a9dff76bf5b312,21,51),(0x2371ac549e89204ac8,21,53),(0x21b57d28e437452e8,22,22),(0x437fae75ff5fb57214,22,34),(0x35c1f769671b97f18c,22,47),(0x89929ffc50f8aff54e,22,48),(0x37c5eae2dddc825930,22,51),(0x264f3195772abffa30,23,23),(0x1bf32ea1193f578ce4,23,47),(0x564ea7fcc2a860b12,23,50),(0xa1f4fd49392e81acbe,23,53),(0x182e8186ce944dd620,24,29),(0x2ae0c2e3a2712ba0dc,25,29),(0x25194e10aa76420e,25,41),(0x8a92f8aee720b05654,25,46),(0x6f30dd115862c4b672,26,52),(0x504c3b368daefb2d64,26,53),(0x2b6b8f22fc4a9a6bd8,27,29),(0x35d1b908bac9d4009c,27,51),(0x38cf5b210d5bedd45a,27,52),(0xb37cbdada76afcf5dc,28,35),(0x11ea6a52934470299e,28,51),(0x17ffaa36bf834e7fe2,28,52),(0x171ecf4ad56dd9920,29,43),(0x27afe7dbf1602b65dc,29,48),(0x1a43f5c321ee47fa32,29,49),(0x7286c494e05659c444,30,51),(0x3fc243d9cb1607372a,31,46),(0x4d2fcb932bd6f58092,31,52),(0x2cc2615f9639b43690,33,47),(0x20613263fa1043f2fc,33,52),(0x5d30e244e3ed1b8ce,35,39),(0x2079903d3ccf686fa,35,41),(0x76f01334bd7630a9b6,37,40),(0x30278f72f23a93e2d,38,51),(0x84c24622ec33173c,39,43),(0x54be1d549c7728a8f,39,45),(0x158a90eb5ba1543b43,39,48),(0xa427a745df46f9d1,39,49),(0x9ed7d9abdb53f41fc,39,52),(0x4cec8bf3e9daf1bb2,40,41),(0xd049e103255264b97,40,42),(0x1509b33cc1357fcd23d,40,46),(0x3ed123db01cda5ba94,40,47),(0x3f74fd79e9c009fda,41,49),(0x12b02e3b6efaa7d3e4,41,52),(0x44fd9a76e5db9384a,42,53),(0x10636143b8eab84c0d,43,46),(0x8a92dda10c42947e2,43,47),(0x288d59f1df00a50e7,43,49),(0x4324f63bd93a172e8,43,51),(0x1429dea4b9c38fc161,43,53),(0x143e5f6bb7de6c2a24,44,47),(0x9edc62a50e986b58c1,45,45),(0x6df541f824105e4044,45,49),(0x1aadc23cf78b7f3ea7a,45,53),(0x13cd352eb7c90b98c8a,48,50)]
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
theorem conclusion : AffineWireTree.Solves t202 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N202

namespace W113Vega13.C04.N206
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t206.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xd68b0d4548cba1e0,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x17cd6a6c29aa1060,0x100111200,[.raw 2 0x3fdf57f 27 0x13702012a0329012703261e210a1f1e1a0a160a1201880e02d415]⟩,⟨2,0xcdcb4d5f04fc6940,0x100121100,[.raw 2 0x3fdf75f 26 0x137020429012703261e210a1f1e1a0a160a120a0e7e0d02d415]⟩,⟨2,0xa66b2d19d8643940,0x100101211000,[.raw 2 0x37ddd7f 21 0x131021935192f012b012932220a18141614156411]⟩,⟨2,0x866977edd5479c0,0x200101111000,[.raw 2 0x3fdd57f 8 0x13102012f020904]⟩,⟨2,0x4e0ab8d27f6286e0,0x1000010121110,[.raw 2 0x1ff7757 31 0xf3819370f3319320f3119300a2f022b0a230a1902160e0d3c03321b013502]⟩,⟨2,0x566880bf0c46ea0,0x111101020001,[.raw 2 0x355dffd 31 0x135020f3819370f3319320f3119300a2f022b0a230a1902160e0d3c03321b]⟩,⟨2,0x3b9104d246303100,0x110100021100,[.raw 2 0x35dff5f 24 0x1340203290127022614210a1f1e1a66190a150a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t206.length) := [(0x378cf3635ac9d9500,3,13),(0x15f86607f4daa0aa0,3,15),(0x9fe7f68958303c60,3,19),(0x22e386150a1eb9d60,3,24),(0x20ac4ade3ccb756e0,3,26),(0x2c3bbcde09e439120,3,27),(0xd257c586cc06b9c0,3,31),(0x255662fbe60f71a0,3,38),(0x5825ba9ac969630,3,41),(0x17551f81508559780,9,29),(0xb87e8e1fa8320e50,13,46),(0x12330da2409ca7590,13,51),(0xf4fa0897020e4d40,13,55),(0xab90d1fc043cb22,14,39),(0xe5e7dbcc314f6120,14,50),(0xac3a85ca72f29db6,15,55),(0x9e749ee7d32dc4a,16,55),(0x6fc6e61abe515e0,17,43),(0xb4e1dd35d24451c0,17,56),(0x4d136358f79ffe2,18,39),(0x30e41c4c118d2f0,18,56),(0x6139753863c715e0,20,22),(0x1a328790026eff3a0,20,51),(0x345381dbd3beb9b0,21,46),(0x14ab1eb000d5441b0,21,51),(0x8d9221a5ee7b9000,22,22),(0x1de52814a4b1f2e0,22,29),(0x153e13f3664f70ca0,22,35),(0xa5d0998e6414c370,22,46),(0x73835ff6db9acf30,22,51),(0x91a830f81fa3bce0,22,52),(0x1204f956af169c460,22,55),(0x1c0d73e0abff2200,23,23),(0xf6549cbc2c6c590,23,43),(0x33f8164cbf8b2420,23,46),(0x12302f37669bb9410,23,56),(0x140ad847416d2890,24,43),(0x38372c101257fd560,24,50),(0x8ac1a35064f9fac0,25,25),(0x77650ecc3fd165e,25,39),(0x15d223b795fd54550,25,46),(0x171243b3ab8743f0,25,50),(0x7b90a51817d41df0,25,51),(0x43fb36a513e8a20,26,43),(0xe97686206b09db30,26,56),(0x3ca63586437797f0,27,50),(0x1442b07ee604d6040,28,55),(0x623b4376b8836840,29,34),(0x86402e87f4e69440,29,35),(0xf0760cda30f1f080,29,46),(0x428242b821164b90,29,48),(0x1082e6a3c4730cda0,29,52),(0xa64fc9f47e083ee0,29,54),(0x253cd61d7ab997c0,30,51),(0xe467e59849d1b1e0,30,55),(0x1fa230cce778e00,31,43),(0xdd2cf5180e16bc70,31,56),(0x978ee4f285f25fc0,32,51),(0x2d694dac891d52d0,32,55),(0x3c4ac9f72f440260,33,46),(0x1a84a6d4a606b2ef0,33,51),(0x7ff0b68936391a20,33,56),(0xc34a72df9644178,35,39),(0x6bad10b54b5184d20,35,52),(0x140a19c2999e480,38,43),(0x2985740fc88dba8,38,51),(0x166e789211bd8891,38,55),(0x11e0735798d3529,39,43),(0x145688a915de6e1,39,45),(0x9bdd813530fd7a9,39,47),(0x11da44b2682cc739,39,48),(0x34710547478aed99,39,49),(0x15162ed173dddc88,39,52),(0x1401d7e8d236132c,39,53),(0x1de0130e442a072,39,56),(0x13b06f04aa1c00188,40,56),(0x2fc0e34a7451778,43,43),(0x14ec30b0eef04c10,43,44),(0x346e405a74141c78,43,47),(0x5558168b26f49f0,43,48),(0xecd810b0a8ceb60,43,50),(0x3896e1037caaeac88,47,55),(0x7feaf7631e5b6330,49,49),(0x90981866ee98e1d0,49,52)]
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
end W113Vega13.C04.N206

namespace W113Vega13.C04.N209
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t209
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t209.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4f3b5331e47bfcb70e0,0x201101111000,[.raw 2 0x3f5d57f 10 0x1380136013106012f02]⟩,⟨2,0x4ab0958305682428bea0,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x13202143a0f3814361431012b1e23061d041c0a190612020e2817]⟩,⟨2,0x442c60a67cd0cf559a80,0x100121100,[.raw 2 0x3fdf75f 26 0x137020429012703261e210a1f1e1a0a160a120a0e7e0d02d415]⟩,⟨2,0xdb4bc83c58c639dc300,0x100100110200,[.raw 2 0x37df5ff 18 0x13a013801360131012d0a0138020c020306]⟩,⟨2,0x1bb24baca00e71ce00,0x1100102111000,[.raw 2 0x17df57f 8 0x131020c04013802]⟩,⟨2,0x4358eafc4a74db8f1b00,0x200101111000,[.raw 2 0x3fdd57f 19 0x13102053a0536052f021d02180216040e0f0f]⟩,⟨2,0x4e2f9b01c51b8200e60,0x1100100110200,[.raw 2 0x17df5ff 23 0x373a1e361e31192f552d01291411020e6e110138020304]⟩,⟨2,0xae6913d9fa152cfa0a0,0x1000100120100,[.raw 2 0x1fdf7df 34 0x12d0202933901e13801e13101fa2e0b2b322801260a1e641c01dc0d03f403048d17]⟩,⟨2,0x342575973488cec52a0,0x1000100110200,[.raw 2 0x1fdf5ff 27 0x12d0232392338053105300f280127021d04120811080d0a033717]⟩,⟨2,0x1488941ab61c080f6100,0x110010000112,[.raw 2 0x35f7fd7 8 0x13a020128020c04]⟩,⟨2,0x1aca61e4f25cc9cd00c0,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x52c326f6eb723c8aac0,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201380136013306]⟩,⟨2,0xf68fd2ef6e270284f40,0x210010000111,[.raw 2 0x3df7fd5 8 0x13a020136020604]⟩,⟨2,0x175fbde561fdfbdd3a40,0x110020000111,[.raw 2 0x35fffd5 8 0x13a02012e020604]⟩,⟨2,0x27c5d4101023bc67400,0x100101121000,[.raw 2 0x37dd77f 27 0x131020f3a0f3819341e2d012b0221061d08180a171216180d3c17]⟩,⟨2,0x95720d4817f8a4d2480,0x101001210011,[.raw 2 0x377ddf5 27 0x143a0f3814361431012b1e23061d041c0a190612020e2817013202]⟩,⟨2,0xfbb54876a25932134e0,0x1000010120110,[.raw 2 0x1ff77d7 33 0x283a14343c323c311430142f282e282d052b28232219020f180d7d1b0135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t209.length) := [(0x3174404c613a657802c0,3,41),(0x7b55c2639989bd5aa0,10,39),(0x723a9e5d70e8b9095e0,12,39),(0x226d240df6b2f1b578c0,13,13),(0x304d2867cfc06a2a640,13,39),(0x6dc94b6b06d0118aac20,13,46),(0x2d3bfe71fe7ae8266c0,14,39),(0x268386678c03e98528,14,43),(0x1537fd6901bc88450340,16,22),(0x3ab30ca9c143637a9020,16,57),(0x560c54a2cac4f8558b6,17,43),(0x800bc9f0586a0a28d80,17,49),(0xa9f9e299d5e342adcc0,18,18),(0x6ad3535eb0203003606,18,43),(0x45e9f681a1c5a1a7ac0,18,49),(0x8fef99c6742c90a9c8e0,18,54),(0xc86cd633f597efbde40,19,25),(0x7d95d609ca1183cecd20,19,49),(0xddfe85132844bfea140,20,22),(0x2f1dca4858a210cd3740,20,29),(0xda85bb192f2c6f66800,20,51),(0xf77556017be6a6446d80,20,55),(0x113754fe531bd8943940,21,51),(0x1311457e6d85ca017c00,22,22),(0xb2e86b4c559853f4580,22,23),(0x45bf4398e2b867733b40,22,31),(0xf84d8082be6c7dc3c700,22,46),(0x9ca6c82b2c4e2e75e60,22,51),(0x24abdd1bf96bc9eba580,23,25),(0x1425d72174be653b87e,23,43),(0x6b861a03feaf9c6ba300,24,35),(0x6318e1233d9aaa0dde2,24,43),(0x40a886317291aadf5120,24,49),(0x4ac110fb4c4c6f3b2c0,25,41),(0x42f11e2a15ffd1e2dde,25,43),(0x214bb01b76726c6a4220,25,46),(0x2181fff4c6daf0f58aa0,25,47),(0x40b3fabac97f29cd7c80,25,51),(0x4c98325cd6a2ff693a60,26,49),(0x2945ca6cca403db52a00,27,29),(0xf2f379e9c69a77c1e80,28,29),(0x1c8aa318b1690ac38520,28,54),(0x256c051fd1590e277240,28,55),(0x2e174bc5977f21d9d080,29,31),(0x16dba0bd78d8a70b600,29,39),(0x31614c0bf571f679ac0,29,41),(0x120f5ff8ba60784300,29,42),(0x35f97d867ce03332500,30,52),(0x390594261f87b5391020,30,55),(0x4a11f1dfbb8cb63044a0,32,46),(0x87573d30a5298701a020,32,51),(0xb4fcad84320ee91e8b20,32,55),(0xa34cb691ebf72175f20,33,46),(0x2aa74930d3a9bcb7a680,33,54),(0x6326957d208cd015ed60,33,57),(0x145cefa921f650efc050,38,50),(0xed48b7b332d2a428a0,38,51),(0x332d17b784c49df7010,38,52),(0x156cd4ffbdc0683430,39,39),(0x68bf36984761c4d3bd,39,43),(0x1f3e79a46b5fa44de00,39,51),(0xd3e032bdf267631290,39,52),(0xb05a7442fe249b44d10,39,56),(0x2baa64d0ec6d49c36f0,41,51),(0x1753615e1f4a4a361720,41,55),(0x2e8aae1fe8a0286d43,42,43),(0x3f41bb385898eb35f10,42,49),(0x8255ede6331b6af52d,43,43),(0x132b03575a77a97a30a,43,45),(0x19acc2278db6475306b6,43,47),(0x8c4af251d4329d55135,43,48),(0xa19cff5a40f9375fc8a,43,49),(0x1002bb36d09a49e66a00,44,58),(0x9796d9cf859177fb2be0,45,56),(0x495b6ed5ebd18f2ef0f0,50,56)]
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
theorem conclusion : AffineWireTree.Solves t209 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N209

namespace W113Vega13.C04.N211
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t211
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t211.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1077becde92becc8df05a,0x100101211000,[.raw 2 0x37ddd7f 40 0x1310202933802de3502933002932f02932d0e2b0e2a192904a6221e1a03f416018c151e0f0ed31b]⟩,⟨2,0x250c7343bdd8de9d9d508,0x110012000111,[.raw 2 0x35f7fd5 10 0x1380131012f06013a02]⟩,⟨2,0x250ecdd07616231795bb2,0x1110010001210,[.raw 2 0x15f7f77 25 0x13b02413719350a2d012a23280420041b041a0a19140e3c15]⟩,⟨2,0x12cc0888a0413db7f2580,0x200101111000,[.raw 2 0x3fdd57f 10 0x1310201380136012f06]⟩,⟨2,0x54a53ac16769a9a819f0,0x100102111000,[.raw 2 0x37df57f 8 0x131020138020c04]⟩,⟨2,0x14fe50da06a41cc14b3f4,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c0205390a3805330a310a300a22041d060d1411]⟩,⟨2,0x100cd8099f4c582ac08c,0x1100100111200,[.raw 2 0x17df57f 25 0xa3b14370a360a31142f0a2d012b0e1204110a0f4115013802]⟩,⟨2,0x1f9d2f6af6f11ebbc346,0x1100100110200,[.raw 2 0x17df5ff 10 0x12d020b040138020304]⟩,⟨2,0x317771bfc6d9b95e9730,0x1211010000111,[.raw 2 0x1d77fd5 10 0x1380136012f06013102]⟩,⟨2,0x36223ebd400d4fc3be974,0x200111100,[.raw 2 0x3fff55f 19 0x137020a33052e021d02140212040e0a0c0f0f]⟩,⟨2,0x4391a78d5f6b80e2096e,0x1001101110020,[.raw 2 0x1f5d5ff 11 0x193a012b01291907013902]⟩,⟨2,0xcb17aa2c2c0ee7f53238,0x1101110201,[.raw 2 0x3f5d5fd 25 0x413719350a2d012a23280420041b041a0a19140e3c15013b02]⟩,⟨2,0x6383fd2bad2ab49b1706,0x110101020100,[.raw 2 0x35ddfdf 29 0x13b013801350131012d0a0a390536052e052c021d061902160a030f11]⟩,⟨2,0x11017db80b9a2de1a841a,0x1000010121110,[.raw 2 0x1ff7757 29 0x1913b5f37192e192c012b0a210a200a1e141a44190a0f01c317013502]⟩,⟨2,0x5d99c248f1b28101f90a,0x111101020001,[.raw 2 0x355dffd 29 0x1350201913b5f37192e192c012b0a210a200a1e141a44190a0f01c317]⟩,⟨2,0x4d44ccb80ddd8ed43114,0x1110100021100,[.raw 2 0x15dff5f 27 0x134020c040a391438053714310530052e1422041d021b0e192315]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t211.length) := [(0xce836baa9c496f04c172,3,41),(0x99e74cc3dbe9207dc022,10,42),(0x30dbc3050916a93f2512,14,39),(0xbe7fe959de981f6e2ae,14,43),(0xeb253afb3ef0c987b1a4,15,22),(0xad819101733b04406612,15,51),(0x6313e8a6c54269ec144d8,15,55),(0xdd50dad32c0ffa122e84,18,18),(0x2f7735a101a6edce7b2a,18,43),(0x189842cf797ca8553d6e2,18,54),(0xbb2f3611898f6b6ed8c0,18,58),(0x1729d505157c788446696,19,54),(0x72428f180a712447af44,19,58),(0x17c3753c543ef83a62aa0,20,25),(0x59dffcc782ba3c43ef50,20,30),(0x87f83577f54212880c58,20,55),(0x30b8207653f1c23ece548,20,57),(0x58eccfc920873525c8f6,21,51),(0x435d7424add8aa21c6918,22,24),(0x63a3a89c3a2844980aec,22,28),(0x82a6da62edfae9ce2cd0,22,30),(0x2278bc220ba7d9755674,22,41),(0x1b032ee4b6e45f565f406,22,57),(0x2a0c272996dacbcb79d8,23,23),(0x16c232d2ec143041eea98,23,25),(0x132054aa30b12134a1ad6,23,45),(0xa4b527a2b756ae93d31c,24,25),(0x338c3def9f0af8a883da,24,43),(0x23a3e6b2522be85083ca4,24,58),(0x8690ea973913528c4eb0,25,29),(0x75af145f2ecb631a17ce,25,41),(0x166e78b60553933b856da,25,44),(0x54c8f0cdd6e353ee2ab4c,26,51),(0x2f16ed94c65bbd78389e4,26,59),(0x25e1cc80c8b96b71418f8,27,50),(0x1b1b6b8f858b93f793b5c,28,28),(0xd6ea84fe9da0d9ac6644,28,29),(0x1a80233917bac0258a378,28,54),(0x11c7fb6b2ed7e9154372,29,38),(0x59dd28c9f0bac710c5e2,29,41),(0x31df085c01d99755b8a,29,42),(0x69270c0d153f3701e886,30,50),(0x442093acb1de519ee1cba,30,55),(0x33afb0d7107161d5897a,31,50),(0x541069fa8e20b02c4ef62,31,51),(0x3ebdf4cfc7f529bffa868,32,54),(0x1b4df8777bb61bfa24998,33,51),(0x328069c38de77e244874,35,39),(0x52455558ea94b7b5f9ce,35,42),(0x10e42cc2a686d5987c7,38,39),(0x1321e9462e789f94e61f6,38,51),(0x55c5c78bf1c31d81b2b2,38,55),(0x5021cb2f8e645003c861,38,58),(0x39223649eb9618144644,38,59),(0x961f6526b0a547feba,39,39),(0x98f0833c67a0d6af2b,39,43),(0x76d9ccb797255f5baa0e,39,45),(0x484a31ce670434d7ce86,39,52),(0x429c82b7c0e3a649529b,39,53),(0x1babbe18c73153f7688d,39,54),(0xc6218434d6d4a2701cf2,41,51),(0x1259bebb4d683c8100425,41,55),(0x42d677938b068929045c,41,58),(0x8a116e298ce6ef1f202f,41,59),(0x67a2218ffd1ff622267,42,43),(0x312b55407b2ec6c2d4b0,42,51),(0x2fb855a8d25de5ee6965,42,55),(0x407a7835342605147fcc,42,56),(0x190ccda7259cb435421d,42,58),(0x3c3c65d4df856c89b2cb,42,59),(0x6832e4dc8d70f6a8b08,43,43),(0x2ad3f3efe54b9944cd5,43,45),(0x60202aa4f3cc54c2cf04,43,49),(0x633ef04077a6df1223ae,43,51),(0x257cb63d2e447422034a,43,54),(0x21b94a6745e6f1081dc6,43,59)]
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
theorem conclusion : AffineWireTree.Solves t211 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N211

namespace W113Vega13.C04.N212
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t212.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xc98b749b108f3726f70,0x100101211000,[.raw 2 0x37ddd7f 32 0x13102193b32384b354b304b2f322d042b032a0629642278161e150a0f03a91b]⟩,⟨2,0x52dc743a7c0d6a4094e,0x201101111000,[.raw 2 0x3f5d57f 10 0x1380136013106012f02]⟩,⟨2,0x45668cbb9111f0f399e,0x110210001110,[.raw 2 0x35f7f57 19 0x193919341933192e012b0127320d013b020c04]⟩,⟨2,0x21d2799803e5be409e,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c0205390a3805330a310a300a22041d060d1411]⟩,⟨2,0x3c7b41f9537c730c3204,0x100121100,[.raw 2 0x3fdf75f 27 0x13702012a0329012703261e210a1f1e1a0a160a1201880d02d415]⟩,⟨2,0x6047baa81aa1f891522,0x1110010201110,[.raw 2 0x15f7f57 29 0x4b39193632321931192c022b022701962314101e0d320c019617013b02]⟩,⟨2,0x36bfc0cfe42959d3b2cc,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x13202143b143914361431012b2823081d021c0a19080e0a0b2d17]⟩,⟨2,0x3a76a0706d3764b7e1a0,0x200101111000,[.raw 2 0x3fdd57f 10 0x1310201380136012f06]⟩,⟨2,0xd1fbb2c18359c9a245c,0x100100111200,[.raw 2 0x37df57f 10 0x137020b040138020c04]⟩,⟨2,0x52bd62e7148378361e0,0x1100100110200,[.raw 2 0x17df5ff 10 0x12d020b040138020304]⟩,⟨2,0x19677eb0a4434dbd754c,0x200111100,[.raw 2 0x3fff55f 19 0x137020a33052e021d02140212040e0a0c0f0f]⟩,⟨2,0x1e1cbf034d2bb981b8be,0x110012000111,[.raw 2 0x35f7fd5 10 0x1380131012f06013a02]⟩,⟨2,0xbb22f404b5efb4f6d52,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x122c9f697317bf9fee3a,0x1110010001112,[.raw 2 0x15f7f57 8 0x139020c04013b02]⟩,⟨2,0x4de35bf7fef88f9c1a6,0x1000100120100,[.raw 2 0x1fdf7df 34 0x12d0202933901e13801e13101fa2e0b2b322801260a1e641c01dc0d03f403048d17]⟩,⟨2,0x99404e6db0162574ad2,0x110010001211,[.raw 2 0x35f7f75 25 0x13902193b193a322d022b02260a1d0a170a150a110a0e6415]⟩,⟨2,0x11cdd4c1f6b532402bd6,0x1001101110020,[.raw 2 0x1f5d5ff 11 0x193a012b01291907013902]⟩,⟨2,0xaf675121ded1ca2ca88,0x1000010121110,[.raw 2 0x1ff7757 29 0x193919321e310a300f2e192c022b0a230a1902160e0d0a033219013502]⟩,⟨2,0x8efa41283857971a936,0x101001210011,[.raw 2 0x377ddf5 27 0x143b143914361431012b2823081d021c0a19080e0a0b2d17013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t212.length) := [(0x1fa74854b8a53ed18f9e,3,41),(0x2e429d5722829d760f28,13,13),(0x6d6e5f57d3ffbefe4,13,25),(0x317bdde026bfa71504c,13,39),(0x205b793954d49a27d20,13,43),(0x5c715ba0c9451910e9c8,13,46),(0x397f421594008f6047b0,13,54),(0x2f8889e5a589b77c7b4,14,39),(0x6970731c929c1716710,14,43),(0x1de35001e6452ea5588c,16,22),(0x44879ac0411620224c7a,16,57),(0x1ab4afb08559eb842e8,17,43),(0xa9c834d65aa2e7a325c,18,18),(0x6007b2808e96b4a59be,18,43),(0x795d8a98bf6b7910e2a,18,49),(0x76f3afc500fac9db8630,18,54),(0x1e5c3dbfd494173e25e,19,43),(0x8aee9135d993d31014b4,19,49),(0x1ac4cf04a00bfcc7b7b6,19,58),(0x16f6cac94534bb372144,20,22),(0x138ba3a503b4bf9e94cc,20,29),(0x9aa3cfa64a960a4390fa,20,55),(0xa299e8f60ef3dd4f258,20,57),(0x6b3e6f9467eca589147e,21,51),(0x55acd0fc9eb1cd460ae4,22,24),(0x531aca752010f76039e,22,31),(0x251c83fce601d7b88f9,22,41),(0x5ccb044ef1680f319b18,22,46),(0x15ecba85d05e5a3b8e1,22,51),(0x137585fb04995e6a4f4a,22,57),(0x7cb30aa166089bc8fb0,24,35),(0x85ee5c3ab029943022c,24,43),(0x7e0c96b0e0dc691720a2,24,49),(0xd6abc1c038b9dc861cc,25,25),(0x3dcb48255c183f2dcf6,25,41),(0x187c5df1c6128059e92,25,43),(0x358a09ed05dfabd88e06,25,46),(0x342462811c030bd3a8b8,25,47),(0x13d7a430a59d81162e96,25,54),(0xa7fce22f686f80f87d2,26,49),(0x14b71d0e9f035a902538,28,29),(0x271517874733b11203c,29,29),(0x124966f53bbd2254892c,29,31),(0xe7e4fcf86a618c04a90,29,33),(0xea00acbe41d2fd8b7a,29,39),(0x4dcd775e489461b3ac2,29,41),(0x3775b5ac4fabb2bb550,29,42),(0x6f1dddcf43233653df8c,32,46),(0xca8f7d2a92929f2470c2,32,55),(0xf4794e1b73fa4bf965a,33,46),(0x181ba27dba2cdaa97c06,33,54),(0x1e9c718f2ec3c9e618c,33,55),(0xb8aba436ffd7bf39f770,33,57),(0x9b5abc7da89cb2fdba6,35,39),(0x4adb70ea7200e36c34a,35,42),(0x8c083a5429b7335f703,38,50),(0x10532d74a161d12a8431,38,51),(0x7747ea813bbb50e6006,38,52),(0xa30fee91169ba422f95,38,58),(0x8d7e9496f37dfc998f,39,43),(0xca31e1ec407de123c7f,39,52),(0x3a21fb14fb7ffb4a3e8,39,56),(0x1cb94e66c71947dd867,41,46),(0x12b6485d4643d7ec5da4,41,51),(0x26fd70f8bb549e71cefb,41,55),(0xded36d3a2f397404ba5,41,58),(0x5dcfc944475d67009cd,42,58),(0x5e22b15de583dcb719,43,43),(0xbdef815ade6f82884d2,43,45),(0x23ec34f666d8e5f8781,43,47),(0xae2697e9d9561b1e009,43,49),(0xc1e5fb4338262e55172,43,51),(0x500077fe88baac2d7dc6,50,56)]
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
theorem conclusion : AffineWireTree.Solves t212 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N212

namespace W113Vega13.C04.N214
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t214
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t214.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xe7842e8b675818fc5d200,0x110012000111,[.raw 2 0x35f7fd5 12 0x1380131012f060139020304]⟩,⟨2,0x4401e9c4c6cb2f3a252f2,0x1110020000111,[.raw 2 0x15fffd5 10 0x12f0201380131012e06]⟩,⟨2,0xca6383bb4c3853dc6230,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12f020139020304]⟩,⟨2,0xb3f5ab23c7371587ea0a6,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x8bb698094187f20992bdc,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d020138020b020306]⟩,⟨2,0x543c1f65372aaea6e6408,0x100101211000,[.raw 2 0x37ddd7f 40 0x1310202933802de3502933002932f02932d0e2b0e2a192904a6221e1a03f416018c151e0f0ed31b]⟩,⟨2,0x6563a56e426fa92a4d78,0x1101111020,[.raw 2 0x3f5d57f 31 0x643a64397d31642e092b7d280427501d28190a140a0d03900302c519012f02]⟩,⟨2,0x125d93013ee1648c742600,0x100121100,[.raw 2 0x3fdf75f 26 0x137020429012703261e210a1f1e1a0a160a120a0e7e0d02d415]⟩,⟨2,0x941c4b97ffaae2635f86e,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1390201380131012f020308]⟩,⟨2,0x6e5586f6ffa81f09d090a,0x100100111200,[.raw 2 0x37df57f 10 0x137020b040138020c04]⟩,⟨2,0x67a8b09d827cf8c55c258,0x1011010200111,[.raw 2 0x1d77fd5 40 0x2933802de3502933002932f02932d0e2b0e2a192904a6221e1a03f416018c151e0f0ed31b013102]⟩,⟨2,0x17671ec6f38c800b82cafc,0x200111100,[.raw 2 0x3fff55f 19 0x137020a33052e021d02140212040e0a0c0f0f]⟩,⟨2,0x44d1635f0ec48adbeb53e,0x1102100111000,[.raw 2 0x17df57f 6 0x13602013802]⟩,⟨2,0x53ef876a7e4b3682fa3fe,0x1001101210001,[.raw 2 0x1f5ddfd 10 0x139020004013a020b04]⟩,⟨2,0x23019e634baaf5059049a,0x1100101210001,[.raw 2 0x17dddfd 16 0x1390131012f020008013a0138013606]⟩,⟨2,0xa5e2bdb4ad388043024,0x1011010200110,[.raw 2 0x1d77fd7 16 0x13a013901380136012f0a0131020004]⟩,⟨2,0xca3377b5b5acfac8eb54a,0x121101010001,[.raw 2 0x375ddfd 8 0x13502013a020c04]⟩,⟨2,0x4a66e90d26dbf7164c308,0x1101110020,[.raw 2 0x3f5d5ff 39 0x1c83a02de3901c83801af367d3301e1317d2e102b4b28012764226e1d3c1904a61b012f020304]⟩,⟨2,0x22120c59b67859b9fed7c,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13a0139012f060128020b04]⟩,⟨2,0x6be0e0577702684cb9ab6,0x10010201110,[.raw 2 0x3df7f57 30 0x13a027d3537312830372f372d052a061a1c19161348120611060f02b119]⟩,⟨2,0xc6b0ef49f17b65fb1d7fc,0x20010101110,[.raw 2 0x3ff7757 8 0x13a020135020c04]⟩,⟨2,0x2017b5488d844144e3b44,0x100101121000,[.raw 2 0x37dd77f 31 0x13102053a1e382d34192f232d012b0c1d041a04190a180c1714161a0d551b]⟩,⟨2,0x38635a434630a8f5d133c,0x111101020001,[.raw 2 0x355dffd 32 0x13502643a64313230552f232e642c062b061a0e191a1706102e0d460301c81b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t214.length) := [(0x252eb0c0683dcd695541e,3,38),(0x5689535d7c6eba376535c,13,13),(0x3d76c79ab17027ece3afc,13,18),(0x1037115f71055b8ac06c0,13,20),(0x28cdb855872710e7de3f0,13,23),(0x1b58c1be93990f92147be4,13,29),(0xcf5416728915bac44b62,13,46),(0x12a74e816991b232840d8c,14,14),(0x2baa3ab5e95595ccfc5f0,14,39),(0xb122a119ce25ccd48a2e,14,43),(0x55e8e65e6365fbe145fcc,15,46),(0xc655eed372f9d898937e4,15,58),(0x3098b3d1f0dd03a8f66d0,16,44),(0x1cd9f1e6b43c21a10af140,16,47),(0xa85803eff1b8ba3c7e79e,17,49),(0x22836f2f3d9f0c83a2a3a4,17,54),(0xad427b9013a6de15d3f0,18,18),(0xb63555b33347c50fb92,18,43),(0x9e46a8b005fe458514232,19,49),(0x10dbc2c2c05df5d3cee95c,20,25),(0x319839f1d3e3ba7b9cfb52,20,58),(0x78c4ab6a69aa99cd1c542,21,51),(0xbd7bfa06d256320c1198,22,24),(0x1d82784043c4626beaa028,22,58),(0xd507eb5a6d26abd155c24,23,25),(0xd54b591ea9e760de724c,23,39),(0x1b56f58bd524d209ecf68,25,41),(0x1910e2b36e77c90e48b02,25,46),(0xacda5524d67585960f03c,25,57),(0x3f50e22186079ab1e23de,26,47),(0x1bfdc73251d279566fb60,27,29),(0x3345042fbb3e51188636ca,27,58),(0xa595ce764db7ee72f7008,28,29),(0x9f038969f9a8602954dfa,28,52),(0x6bd05aa505cb517c758c,29,29),(0x304255624500bf894778,29,38),(0x15e640e37eb0907819a796,30,52),(0x15a1a23133fa288508977c,30,55),(0x667cafc53d6e7c540fcc4,31,31),(0xf2511205d892c59690ff6,31,51),(0x5890a5b078fc8474a00ac,32,55),(0x361868780a54122d0b9d1c,33,46),(0x960850077e1867d52085e,33,49),(0x36d064d3911159202271a2,33,51),(0x5d7789595ec518e2d8596,33,54),(0x981cd8414a3a0583c105d,38,51),(0x1f4f0c5efe498834c12e,38,54),(0x9748c5bf1a70c615228ff,38,55),(0x9030e4f06133d63c6e3,39,45),(0x29576a66d0748a44ad9d9,39,52),(0x21b70c842726e8d759089,39,55),(0x46c7ea9937409804b120a,39,57),(0x52898155f4c3ede3e0a96,41,46),(0x117849da053de1dc1a4c9,41,47),(0x687b37eaf3e9da6f4d791,41,51),(0x9f1976e621a68d2364f1c,41,55),(0x1389ed64b31daf7d5a43c,41,58),(0x16b2e99bc34d31160660,42,43),(0x16fce12d89da7dcd475eb,42,49),(0x12197541d2597bc672b23,42,55),(0x2218286091a9d2242e00a,42,56),(0x159ba95149f3b0549522f,42,58),(0x35a4a772d1337dca6679,43,43),(0x45372c8d9ed7b6265c993,43,45),(0xa22ec3d53780112734d,43,47),(0x388eb3ef5bb715aa5a725,43,49),(0x6165fee412dd14d8d6470,43,51),(0x47865972c325c348acccc,43,52),(0x3962d53063e450044342,43,54)]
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
theorem conclusion : AffineWireTree.Solves t214 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N214

namespace W113Vega13.C04.N216
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t216.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1220ffba4d2187b5fcc022,0x110100201100,[.raw 2 0x35dff5f 24 0x13b0203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x1e6589d6d37d8c50f8de2,0x100101211000,[.raw 2 0x37ddd7f 40 0x1310202933802de3502933002932f02932d0e2b0e2a192904a6221e1a03f416018c151e0f0ed31b]⟩,⟨2,0x27ece54ee24fd8f8c2d84,0x1100100110200,[.raw 2 0x17df5ff 10 0x12d020b040138020304]⟩,⟨2,0x30a7a5210d4232cea3b9e,0x1101110200,[.raw 2 0x3f5d5ff 23 0x193919381937193519311930012b012a3211012f020304]⟩,⟨2,0x5615e77b425e585df45ae,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x13902012f020304]⟩,⟨2,0x22fe752c2d8bd57cae06a,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1390201380131012f020308]⟩,⟨2,0x666d92e45b465295e21f6,0x110012000111,[.raw 2 0x35f7fd5 12 0x1380131012f060139020304]⟩,⟨2,0xe564630f630636705e3a4,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x60e50b26ea8d35aa251aa,0x100121100,[.raw 2 0x3fdf75f 27 0x13702012a0329012703261e210a1f1e1a0a160a1201880d02d415]⟩,⟨2,0x8ebc6a0a8e4a5797c9d24,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d020138020b020306]⟩,⟨2,0xa41f57bb2d0c26c9cc42,0x1110010001211,[.raw 2 0x15f7f75 23 0x12f020304193919381937193519311930012b012a3211]⟩,⟨2,0x479e39838bb6be663d810,0x1110210000110,[.raw 2 0x15f7fd7 19 0x193919341933322f192e012b0127320f012802]⟩,⟨2,0xa25e6a79d795a3c316300,0x200111100,[.raw 2 0x3fff55f 23 0x1370201963a643302290327141f1e161e141e0d01e111]⟩,⟨2,0x6fb448737e884c7c79388,0x110100101200,[.raw 2 0x35df77f 29 0x13b02053a05380a370a30052d012b0221021f02190817060e080d1e19]⟩,⟨2,0x1e5e9c0691458557f3ec6,0x1001201110000,[.raw 2 0x1f7d5ff 16 0x139020138013701360133012f02030c]⟩,⟨2,0x1f381f36bf61ad81512e6,0x1100101210000,[.raw 2 0x17dddff 14 0x1390131012f0601380222020306]⟩,⟨2,0x4192343ed7bf75be1a04c,0x1000010121110,[.raw 2 0x1ff7757 29 0x193719321e310a30192f0f2e022b0a230a1902160e0d3c033219013502]⟩,⟨2,0xc03d9b9d14f0d7424d2,0x111101020001,[.raw 2 0x355dffd 29 0x13502193719321e310a30192f0f2e022b0a230a1902160e0d3c033219]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t216.length) := [(0x115ddc6e3dec171b02f5d8,3,17),(0xf00193cff2266ef41adc0,3,33),(0x1ba80b9a450d2a0b0d82c,3,38),(0x6ae748dfea86a9882caa6,3,39),(0x3addbe1230f7066913b02,3,41),(0x1de949cf38e35815825b0,13,43),(0xdfd559592f7c52f102b36,13,58),(0x166f6fdbc5f322a1a340,14,43),(0x551c5803b16cab5aca300,15,22),(0x24a51dbfd114d76d184ee,15,43),(0x4903d0e580ba346d004f8,15,50),(0x8f95663bfc71f67b2b21c,15,52),(0xad7a0d9fa08437e1c216,16,43),(0xf725ca4075fff36ff34c,17,43),(0x15ab8eb061dc5bf892f6c,18,18),(0x27254f7985d926f4e0da,18,44),(0xea664aba3f64004603a9e,18,49),(0x11fd00c627b41f47268d66,18,54),(0x745c1ad06c0840a82af8,19,43),(0x438ee8bd36c95b7e348f8,20,25),(0x475a44a3689ad3a6744ee,20,48),(0xbb97d7e5994cafefadf8e,20,49),(0x29a1e6d7228aeb85487554,21,51),(0x116f4004476ad69fd0900c,22,26),(0x52eaeee0603c8431cc678,22,27),(0x50b716ac37a4099abbb1c,22,54),(0x1b2af8fde20b5b4733ee0c,23,25),(0x9c2464a06b4da94c5a34c,23,49),(0x72c22debe0a2040ca9ef2,23,51),(0x44147b5432ad2443cf8e,24,43),(0x1ae6d85684bd7b9d5c5c66,24,50),(0x2293235d9745a690dda00,25,43),(0x19c30a0b0e50a45794a600,25,46),(0x41f0d5ffdb023a892370e,25,50),(0x61299cc4ddbb96a26771e,25,51),(0x37db75b5e5a64e722ac1ec,25,57),(0x866631cde5af05c43016,26,43),(0x164d89bc033ac9333c34d8,26,50),(0x1620d508b39f55afe18cca,26,51),(0xd3570353cb4100a48f22c,28,29),(0x1f7f7402093747044f272,28,52),(0x1bc74e983b982bdb333e1c,28,59),(0x77d243ba26d184c356008,29,49),(0x12daf20afd14a95472c6e,30,46),(0x852c3cc6a508560a560dc,30,50),(0x712ba733f089a8cd7c016,30,51),(0x1d7c363b173789d2f23a72,30,52),(0x1628d38e46575dac13f68,31,50),(0x17d5a472c89a64d77f20da,31,51),(0x1677179992426f7e44ba32,31,55),(0x13b79e2ef54c132302490e,32,46),(0x13633234b2e6d58a503102,32,58),(0x195cf67c7be4b72f2623cc,33,46),(0xf5e4681b7e9f1e00fe070,33,51),(0x743c75b8c294455e4e1ae,33,55),(0x83ccaf33470e6114b790,38,50),(0x158b0be5e1f68a1c2bb09,38,51),(0x7a3ae75a8b0fd75f52df,38,52),(0x1f6ebbdcc57d62dda6a0a,38,57),(0x2343e5fc294a6f142afd6,38,59),(0x15dfbeea8a3892e9dce,39,39),(0x35636e57efd635dfbaf6,39,54),(0x5559db9e9e7bfef5ab8cd,39,56),(0x2022026aab2fb1549bb47,39,58),(0x11d4e64a30e90341abd7c,39,59),(0x43f7378458b7047cc45bd,41,46),(0x3adf49aed373cbd6ea8d4,41,51),(0x339c69985bef3d7ca107d,41,52),(0x383cd4bd3b1375b395d7f,41,55),(0x39740f0e7c5cdfb0d455,42,43),(0x2d4b3b5e38e8ad35d77b,42,52),(0x1a78bdf3396e17c5d7d98,42,59),(0x2a4895aa308f0da6bc0d,43,43),(0x42aff32008a168f0c5248,43,49)]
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
theorem conclusion : AffineWireTree.Solves t216 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N216

namespace W113Vega13.C04.N217
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t217.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x198ab66891f4ec093358da,0x100101211000,[.raw 2 0x37ddd7f 40 0x1310202933802de3502933002932f02932d0e2b0e2a192904a6221e1a03f416018c151e0f0ed31b]⟩,⟨2,0x5d0651de0d54569de4370,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13902030401380131012f06]⟩,⟨2,0x119bddac2790fa65f40ad4,0x200101111000,[.raw 2 0x3fdd57f 10 0x1310201380136012f06]⟩,⟨2,0x81bd48936ff251b7a4db8,0x1100100110200,[.raw 2 0x17df5ff 10 0x12d020b040138020304]⟩,⟨2,0x7db3cbfa6e6567c872be,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x1fa2f36b2d223354bf23de,0x100100121100,[.raw 2 0x37df75f 10 0x137020b04013b020a04]⟩,⟨2,0x214b13b736be5f674e55c8,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0xf716100a194cc3f89f566,0x200111100,[.raw 2 0x3fff55f 23 0x1370201963a643302290327141f1e161e141e0d01e111]⟩,⟨2,0x71720f6ff799eee70cf42,0x100111200,[.raw 2 0x3fdf57f 26 0x13702042a012703261e210a1f1e1a0a160a126a0e1e0d02d415]⟩,⟨2,0x109e534d6f7d45bae9886,0x1000100121100,[.raw 2 0x1fdf75f 16 0x12c02013b013801360134013302230c]⟩,⟨2,0x31f37c83dc0b6601ab616,0x110012000111,[.raw 2 0x35f7fd5 12 0x1380131012f060139020304]⟩,⟨2,0x3ff976b92a697b71cdea8,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d020138020b020306]⟩,⟨2,0xa83045994129bb616fb00,0x2110010001111,[.raw 2 0x35f7f55 8 0x12f020304013902]⟩,⟨2,0xf8a590a3fcd2bf887b26,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1390201380131012f020308]⟩,⟨2,0x10b190445bbc51a1bf3410,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x13902012f020304]⟩,⟨2,0x94b7ca59ff5837ce92b70,0x1101110200,[.raw 2 0x3f5d5ff 23 0x193919381937193519311930012b012a3211012f020304]⟩,⟨2,0xdefef5c5e30c93b3cc26a,0x110100121100,[.raw 2 0x35df75f 17 0x1434012b282208200a1c0a0f410d013b02]⟩,⟨2,0xde5b93b5bdcdcb9cf7d6,0x1110010200110,[.raw 2 0x15f7fd7 21 0x193919341933322f192e012b012764233211012802]⟩,⟨2,0x2b9f62972a79437f0dfb8,0x1001201110000,[.raw 2 0x1f7d5ff 16 0x139020138013701360133012f02030c]⟩,⟨2,0x3c3f2caf7715bffa62900,0x111101020001,[.raw 2 0x355dffd 29 0x13502193719321e310a30192f0f2e022b0a230a1902160e0d3c033219]⟩,⟨2,0x6120bb5346b464526cc4,0x1000010120110,[.raw 2 0x1ff77d7 27 0x323b193719341933192f192e192d012b0127642332150135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t217.length) := [(0x2361e2b8597bd775cdaa2c,3,41),(0x1847fe1d381b1d2efa6a08,13,29),(0x192f6f2210181c5df953e6,13,54),(0x353e8f3d248c64b86db38,14,43),(0x1bf9f2423f553da7cae61c,15,52),(0xd04647a1ce25d24ff119c,16,22),(0x26e073e4498a1a756d050c,16,46),(0x30302e8910780edeada2e,18,43),(0xb8da052d2d2374644f54e,18,49),(0xf976fef7aec88845648dc,18,54),(0x262acd63a871d29a7b9b08,20,25),(0x1c797dd57b31da255a03f8,20,35),(0x842a4853dcc50c825b6bfe,20,55),(0x9bb2b23fdbe67a953bede6,21,51),(0x1179ecfd9befb236bab168,21,55),(0x2839ccb69e6a5827c23270,22,22),(0x111edb0834f5a8656792b0,22,24),(0x64b755b48a16bbd8e802dc,22,34),(0x2a6dd023855c5fd5434e8,22,41),(0x61cb782ae9bbbe65c96b0e,23,49),(0x161cff1873ea4791e4c948,24,50),(0x44d0910f4ad16207e21590,25,46),(0x9c15827f8f64bfc36be8a8,25,57),(0xca9b4a6b6d45c3ba3ef6,26,43),(0x104a6819ad1bb3a395fcd0,26,50),(0xfaf1e8eccf6e8fb1b0c10,26,51),(0x916b98e86e7aab7b96ca6,26,52),(0x98302580ca9c03a48d20c,28,29),(0x2a81284f6b5adad471c396,28,52),(0x3a244949059fd89299de4,29,29),(0x87b32e8c54ffc9cd1db78,29,30),(0x762a22f3d3490bcbf3a8b8,29,35),(0x847f32c56ab14631f17e,29,39),(0x1d9a286bc79358e73dee6,29,41),(0xad3927a0a70fb5158f46e,29,56),(0x37bfc65dda69fcdf89d2b2,30,52),(0x23a90fab5ae2b606b3d72,31,43),(0x2f93ab318f376542e55d18,31,51),(0x1b4d79352ec792e8289a0,32,43),(0x57b72be61d2ba34e17a6f0,32,55),(0x4b97166557074f9ccf7774,33,46),(0x3c2538564e1add7ebb7bfa,33,51),(0x1ee7f3b2ebc5a32ba1ac02,33,52),(0x52766cc03506cd4912078a,33,54),(0x22ee24d8ae320b5df35dac,33,55),(0x10979ef65f5c6879e599a,35,43),(0x186f30c945c5fc7248845,38,51),(0x7146bc99a8c7603f5749,38,52),(0xf3d10c182d4090ee4d4f,38,57),(0x4e38e6a7cb0b9ed21b9c,39,39),(0x8af3855321e83a6baf56c,39,52),(0x34a426ad836f11533e22,39,53),(0x1e5df047d39404c731bd1,39,54),(0x9f1e4c4b9467e36cfb788,39,56),(0x1cd9fe175a158196fa1ca,39,57),(0x5a7dd799e4da9ca408fcb,39,58),(0xd0d6b10b9b00da0956d4,41,46),(0xf4638382de354b143c849,41,51),(0x17bf8a53e2e67613f77459,41,55),(0x77aebb2e91eb80615e497,41,59),(0x177c841734aece971300,42,43),(0x1c43442b1ba55c8bfdf80,42,50),(0x9cd420983535364041c6b,42,52),(0x2be7294697a79ebd872da,42,55),(0x94793f5c28b6b66c76d03,42,57),(0x4149f0e9ec3d30caf519,43,43),(0xbcf9136070078a839c60d,43,47),(0x1efc7577f0bf85838124c,43,48),(0xc7e27902210bd4e6dd44c,43,49),(0x42ddf9173f89ac65106ab,43,55),(0x6f5ac9e600b1548790049,47,47)]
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
theorem conclusion : AffineWireTree.Solves t217 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N217

namespace W113Vega13.C04.N220
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t220
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t220.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x393170d1c524ec72,0x200101111000,[.raw 2 0x3fdd57f 8 0x13102012f020904]⟩,⟨2,0x144ec5de916a2c8,0x100101211000,[.raw 2 0x37ddd7f 21 0x131021935192f012b012932220a18141614156411]⟩,⟨2,0x845f9738e7379ab0,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013702]⟩,⟨2,0xa5ee8d5931766cc,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12d020137020304]⟩,⟨2,0x5805c35f2064c79c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x3224ae9bb8052716,0x1110210000110,[.raw 2 0x15f7fd7 21 0x193719341933192f192e192d012b01273211012802]⟩,⟨2,0x150267fb6fcc376c,0x1110010200110,[.raw 2 0x15f7fd7 23 0x193719341933192f192e192d012b012764233213012802]⟩,⟨2,0xae97bd3f9e44a98,0x1001200111001,[.raw 2 0x1f7f57d 11 0x138021933012b01261907]⟩,⟨2,0x6fed4f202a430f52,0x110100201100,[.raw 2 0x35dff5f 24 0x1390203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x190ad746e5ddc51c,0x110100101200,[.raw 2 0x35df77f 19 0x139021934012b02210c1902180a170c0e1e0f]⟩,⟨2,0x1d7fe28c03ea6820,0x110211000110,[.raw 2 0x35f5fd7 11 0x1933012b01261907013802]⟩,⟨2,0x1a103f78308ae212,0x111101020001,[.raw 2 0x355dffd 29 0x13502193419321e310a30192f0f2e022b0a2314190216040d3c033219]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t220.length) := [(0x11848b8bf87955360,3,15),(0x8078fd0341e1fe5c,3,16),(0x247424cce0dadf828,3,26),(0x2ed446748feb8c1c,3,27),(0x166dabde01fd06c68,3,31),(0x183fcb14745a6e36,3,38),(0x31e70ee1e6e872dc,3,41),(0x24d90928edd013158,7,29),(0x2097a47fd958808,14,14),(0x38f631cbaa555b0,14,39),(0x9fb91e29ba03b82,14,43),(0xb527ee7f40149138,14,55),(0x44503f30611c5538,14,56),(0x8a26b1f874bbbf0,15,43),(0x7428ef9e3d784de,16,43),(0x139da841367af28b4,16,52),(0x24cf96452629928,18,18),(0xed49d21e3b742d0,18,44),(0x43c70f15ce103ec2,18,45),(0xa183b2563e7e8440,18,56),(0xc3c3a062c7fe284,19,43),(0x982e5abf7aaf04,19,49),(0xaea5085d9f07004,20,35),(0x2c68e56cb992aea0,20,51),(0x13cc1cf516c323a2,22,51),(0x1d1408e2283e436c,22,52),(0x2f5a8f67aa6c6e4,23,39),(0x451036b5bdec3d4,23,43),(0x6df69c55289cb624,23,45),(0x29f8cdf9b8d15770,23,56),(0x8825874e4fa064a,24,43),(0x25965dda82ee973dc,24,50),(0x50e7f8750ea9bf0,24,56),(0xd40145a38bd32bc,25,25),(0xb09e1e860ff49504,25,40),(0x9278c35129367b0,25,43),(0x19c1909bc17a890ce,25,46),(0x6164e7b94ffda1cc,25,50),(0x13b6ae3482d3ebe44,25,51),(0x6bd7bcc4fd82052e,26,50),(0x62edc75a0cd7b44a,27,52),(0x40085cf336428c94,27,56),(0x2bcf5fd1c73f789a,27,57),(0x126b2ff725a5eab4a,28,57),(0x3e3a56f14f194fa0,29,35),(0xa62f2369034adf98,29,40),(0x689421d2fdac8a84,29,46),(0x4ed0458dcba98234,29,48),(0x237ff7ee35c18572,29,49),(0x1392ef3b00bf0ad8a,29,52),(0x4cc999ff9eee99ba,29,57),(0x3f73e4eefa41d562,30,50),(0x66bfa8c7ba522aa,31,43),(0xb807297ee0999b0,31,50),(0x14be51cd77b983cc,31,52),(0x58ffd1b818586ec0,31,55),(0x66da0e2ca9b2cb02,32,46),(0x1352fa65f2d676eaa,32,51),(0x275a65e568a812b0,33,51),(0x15d9c1cd65d90a9c,35,39),(0xac529eeed368442,38,55),(0x6bc356ca531ba28,39,40),(0x13c5ad81e9960ef,39,43),(0x81732721b10f98,39,48),(0x12a7591fbe182667,39,49),(0xcd8481f495d8fc8,39,52),(0x11871c3df42b367,41,43),(0xeaa7f75c6672ea5,41,51),(0x6478822cf383eb,42,43),(0xbc14faee6f6efda,42,50),(0x6df970003d71d5,43,43),(0x11898a4d19ed59f5,43,47),(0x740cec95e0bd60ad,44,49),(0x288a80fa10a6cda7,45,45),(0x106c3172aab5a1ed4,45,49),(0xaaca2d19e35e6bf0,47,50),(0x13a139da9fb1b28df,49,56),(0x2a5172480a59ee7ca,50,51),(0xd560616ace7fd237,52,57),(0x8b55f9baa9874aad,57,57)]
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
theorem conclusion : AffineWireTree.Solves t220 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N220

namespace W113Vega13.C04.N221
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t221
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t221.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x23b2dbefc79c6f8a0,0x100101211000,[.raw 2 0x37ddd7f 21 0x131021935192f012b012932220a18141614156411]⟩,⟨2,0x31acc212ed91fcd00,0x200101111000,[.raw 2 0x3fdd57f 8 0x13102012f020904]⟩,⟨2,0x229d6ee892a202b10,0x1000100121100,[.raw 2 0x1fdf75f 14 0x12c02013901340133022302090a]⟩,⟨2,0x2682dc7037cc6c990,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013702]⟩,⟨2,0x5655b6eb10cbddf70,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x298400cc3327d05a0,0x1110010200110,[.raw 2 0x15f7fd7 23 0x193719341933192f192e192d012b012764233213012802]⟩,⟨2,0x50adb820a73ee260,0x1110210000110,[.raw 2 0x15f7fd7 21 0x193719341933192f192e192d012b01273211012802]⟩,⟨2,0x5b41f50050fd8e90,0x111101020001,[.raw 2 0x355dffd 29 0x135021e39193419323c310a30192f0f2e022b0a2308190e16040d3219]⟩,⟨2,0x4d41f26495afd40,0x110100101120,[.raw 2 0x35df75f 17 0x193819341933012b01273223190d013902]⟩,⟨2,0x2fba6457191a31f50,0x110100121100,[.raw 2 0x35df75f 17 0x1434012b282208200a1c0a0f410d013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t221.length) := [(0xa2d246a18e0f9d670,0,56),(0x1ca7f783874ff0f80,3,13),(0xebaafa212c9a8ff60,3,24),(0x1f9f6818e6b273b30,3,41),(0xa30fa667244c8f698,3,46),(0x39032199983c363dc0,3,47),(0x122a0094082210f400,3,54),(0x2afe542eef1d42a4,13,43),(0x364d7d61c1e36e890,13,52),(0xb0bf12fe55bc52b6,14,43),(0x66db7301bffdb3d70,14,55),(0x171a0ed61168561a0,14,56),(0x696157370017d292,15,43),(0x8b63e9a7e9ec9700,16,43),(0x33795bc73c015b970,16,49),(0xc77838d158bc39670,16,52),(0x31b03827d56d49ce,18,43),(0x28a77d88a89fbc250,18,56),(0x6d35b11cf2cdef26,20,43),(0x87ba55e462656b50,20,51),(0x4765b7df8f38df140,22,22),(0xdc3568813ecfb1440,22,35),(0xa0f6d8c77c982eae8,22,46),(0xd56aff31203a42f10,22,51),(0xda956d8cd365b4a70,22,52),(0x37e0c273ca113d98,23,43),(0x1c8f26cdd19d8d630,23,45),(0x1a70f4ca6e43af540,23,49),(0x3603043acd37f48e0,23,50),(0x53b3bc53053d693a,24,43),(0x6c4003653f7db7a08,24,49),(0x270d6e2c1a95fac5c0,24,50),(0xcec9981556a8e5d40,24,55),(0x6dbd28d9a25d40920,24,56),(0x58a357be2665a78f8,25,46),(0x97886dba2aa491570,25,51),(0x5d1d2c58c51610ea,26,43),(0x8d93b1b5c15384088,26,49),(0x4c2534272260c6e90,27,50),(0xb905ce78e6f31b838,27,52),(0x8eca0c39178fdedb0,28,52),(0xab536a2179cec26a0,29,34),(0xe8b29ede34b9f4040,29,35),(0x96a8646bb1aacbc80,29,46),(0xf6e8c2cdc488e65b0,29,48),(0x199abe330b76bfa870,29,51),(0x1955144a8d499b408,29,52),(0x312221ecaf17b91e0,30,49),(0xc05f4c12fdd96148,30,52),(0x5a8a79f9617025e,31,43),(0x1c218110205287370,31,49),(0x77090a789b2c43f10,31,50),(0x87ba55e462656b50,31,51),(0xa7cf19d75ad4f0770,31,55),(0x55a859b1328077cc0,31,56),(0x4213ec84ca3dc26e0,31,57),(0x9497c3d624ad9ec80,32,51),(0x40f03c8b3fca5b74,33,43),(0x3457a589407ea8088,33,49),(0x354a0c0e53d938808,34,52),(0x2559cb1abb3cb4ce20,35,46),(0x567dab1b51b5cc1180,35,50),(0x5fce9203c6c1124c,39,49),(0x3e5d96c992ecbbc8,39,52),(0xa87d018a832b2f70,39,53),(0xe9199b2714f6121d0,40,46),(0x14f42be4bd4e0f4b8,40,50),(0xb447dd380090f3690,40,51),(0x55a92f29fd66291b0,40,54),(0x67778572eb44c7310,40,56),(0xefa4c61e8caf34c,41,49),(0xb5e6ac593df85d9,42,43),(0x1acb1e8d13c24850,42,56),(0x30abbde4325f8083,43,47),(0x5b4d08f9a951fc5d0,45,45),(0x295138c85cfcc39d74,46,57),(0xb70bdd266c9725100,47,50),(0x1178cf17e5f900d6d8,47,57),(0x2c5fb55f8db3753078,50,51),(0x1cd53edb48f7c8ea0,51,57),(0x14aa09244c4514620c,52,52),(0x1c3604499053710b0,57,57)]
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
theorem conclusion : AffineWireTree.Solves t221 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N221

namespace W113Vega13.C04.N224
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t224.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x6389509348ff1e3455e72,0x1110010200110,[.raw 2 0x15f7fd7 25 0x14380a3705360a2f0f2d1e23142202140610020d2815012802]⟩,⟨2,0x480f32f74a6cb77285644,0x100101211000,[.raw 2 0x37ddd7f 28 0x13102323a32351930322d022b022a042901260a1a5016141501fa17]⟩,⟨2,0x20c335d6ee4edabfdf6de,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x8093db6e02bff24921884,0x110010000112,[.raw 2 0x35f7fd7 8 0x13a020128020c04]⟩,⟨2,0x16ec98ee982ded22b9ef0,0x210010000111,[.raw 2 0x3df7fd5 8 0x13a020136020604]⟩,⟨2,0x17fe945ebd5a1c4a1eae6,0x110020000111,[.raw 2 0x35fffd5 8 0x13a02012e020604]⟩,⟨2,0x2bb5dbef8159033c780d4,0x210010001111,[.raw 2 0x3df7f55 14 0x13902013801370136012d01280a]⟩,⟨2,0x827066c316f93f8a237f2,0x200101111000,[.raw 2 0x3fdd57f 19 0x13102053a0536052f021d02180216040e0f0f]⟩,⟨2,0xbc2936842723e60f52a4a,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x13202143a14381436012b0f281e23061d041c0a1908122815]⟩,⟨2,0x647604116d18880b26b2,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c0205390538021d021c02190218020d0a0f]⟩,⟨2,0x2c07ce38e23f0efec6ee4,0x200100111100,[.raw 2 0x3fdf55f 37 0x4a63a4b3601e13404d83101af2d112b022764230a20461c01aa183216781206d21b013702]⟩,⟨2,0x2aa08effedeaa98643712,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013702]⟩,⟨2,0x258cca99b12401e05d674,0x1000200110100,[.raw 2 0x1fff5df 23 0x12d021939193719351933192e012b1928012732033213]⟩,⟨2,0x1b0b195a33c8e4b72b548,0x110101021100,[.raw 2 0x35ddf5f 23 0x134020604053a05390536052e052d021d061902160f11]⟩,⟨2,0x48aaac073451480d33212,0x110101020100,[.raw 2 0x35ddfdf 25 0x1380135012c060a390536052e052c021d061902160a030f11]⟩,⟨2,0x2c177dc8676faddbcdd2c,0x1000010120110,[.raw 2 0x1ff77d7 31 0xa39143814340a2f142e142d0a2c012b142316190410020f37190135020304]⟩,⟨2,0x1e558c88dcd8d1bcc2c1e,0x101001210011,[.raw 2 0x377ddf5 25 0x143a14381436012b0f281e23061d041c0a1908122815013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t224.length) := [(0x7c467141976422b245074,3,16),(0xb50393ce2d3ee84068e5c,3,26),(0x3228dc197c5e6c38b46fc,3,41),(0x2329a02483663d050a7ed0,10,24),(0x54ebdc28c161fd04efbf4,13,13),(0x16d59ec13a08b08649348,13,43),(0x4ba8b770ee7a28d86eb0,13,54),(0x1cc9cdae58854ac25c6b54,13,55),(0x8a73b5e0c7b832d9e5aee,13,57),(0x1a2d68a9da22300b6865a,14,43),(0xc76e87a0724fe3fa760f8,14,55),(0x110a87d8c1d8978e20666a,15,52),(0x23767fff7929a168a5a44,16,35),(0xb81f970f4e2c68c184da,16,43),(0x556a819e4917c5e1d1956,16,52),(0x4b1a152439a931ddf3468,16,57),(0x5557726ff4759ffb3ff40,18,35),(0x5fc8372b6394fe31f9bc,18,43),(0x2319d9e22d84735265b344,18,54),(0x103a9771fa4e007f27eef0,18,55),(0x1cd9fee7b6b846eb217e0,19,43),(0x12621b9f8da3f02f6edfc2,19,49),(0x37ccc49f675290525a3e8,20,40),(0x12c7ce97dbe635aaea8160,20,50),(0x10ec1cfed400998ac03a08,20,52),(0x56b66b8822066fcaec88e,20,56),(0x3a383a435da705f24d688,20,58),(0x22fbe0ae063e9813800aa,21,46),(0x128898c7c1725996d14af6,21,50),(0x1f2d9b75d7609c17c4358,22,24),(0x6bea161f9d01a6add6,22,39),(0x36ebfb528ff3e44f6315c8,22,46),(0xd107ced312e09863fe12c,22,51),(0x1d100ff34064c32d4dfb14,22,58),(0x424610eabf7c63e378634,23,25),(0x1653840ac050991fa674,25,39),(0xe6affa5578615fadc8a0,25,43),(0x9d1eb9632ce80ecca5ad2,25,45),(0x292d6b07d62e9bf2578d28,25,46),(0x192f7b6cc8b41645665a18,25,51),(0xcb2b2917b9cac01c0788,26,43),(0x125652544ec83da7d0a862,26,49),(0xcac0b5599680cac78d894,27,29),(0x8f077426ee99f0073f550,27,50),(0x111bdaab0d3bec771f720,28,29),(0x109cabfab95f98222ddda,28,50),(0x69fbfdba4c85786dcdf98,28,51),(0xb3523e4f4a92a30e85170,29,40),(0x17d959138c63cdb9ff5544,29,50),(0xd3acbc10e10e126eb39bc,29,52),(0x822a9e0dd228174d0e7ba,30,52),(0x7d5a35f1dbeacac5006f8,31,35),(0xa843830890f5d594fe0f2,32,51),(0x6167f0bd5cbf81da73e2a,32,52),(0x3db07fbf92adb14af48ee,32,58),(0xc2dc136d985da925b9368,33,46),(0x78ac2b1797e14dc91994,33,49),(0xbcb725889c46b6b1dc2e,33,56),(0x135bc1a87ed6a1c7b9a1c6,33,58),(0x1b831730e93b5850b6ce8,35,42),(0x83c75141d20319b194a,38,43),(0xd8d36ce02fe458f10377,38,50),(0x1ec4e7eca561916a5fbee,38,56),(0x15a9cb1d2bf288e49c23d,39,40),(0x312590328e2ea399bed3,39,43),(0x2092c674ef37f0c292dce,39,52),(0x35837d42ebc94c6eed1,39,53),(0x5aa6148b256f156c1f2f,39,58),(0x23f36e49e9dba959a50,41,43),(0x2939760eae434387b18f7,41,49),(0x1482fa8a7c1d75c560fc2,43,54),(0x386b94e5a08b1724960de,43,58),(0x65bb71fdb75930c563a6e,44,58),(0x1f180f9ced0616941c3131,50,56),(0x2efc115191d7d14a84ba3,52,52)]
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
theorem conclusion : AffineWireTree.Solves t224 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N224

namespace W113Vega13.C04.N225
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t225
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t225.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x12a863c5,0x110210001110,[.raw 2 0x35f7f57 21 0x193919341933192e012b0127320d0137012d012806]⟩,⟨2,0x16be788,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c0205390538021d021c02190218020d0a0f]⟩,⟨2,0x19f35fe,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12c022d392d3814351930012b142828230c1c1c1b0a191c0e280901a019]⟩,⟨2,0x155a032a,0x100101211000,[.raw 2 0x37ddd7f 21 0x131021935192f012b012932220a18141614156411]⟩,⟨2,0x4d00fc9,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13a020138020004]⟩,⟨2,0x2ef89e2,0x200101111000,[.raw 2 0x3fdd57f 8 0x13102012f020904]⟩,⟨2,0x8cdabe1,0x110101020100,[.raw 2 0x35ddfdf 25 0x1380135012c060a390536052e052c021d061902160a030f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t225.length) := [(0x9ac62,0,0),(0x1358f1,0,1),(0x1357db,0,2),(0x1356ef,0,3),(0x135649,0,4),(0x135ce2,0,5),(0x1353c3,0,6),(0x13588c,0,7),(0x135bf8,0,8),(0x135abd,0,9),(0x135b2b,0,10),(0x135b0f,0,11),(0x135b06,0,12),(0xbb4c974b,0,52),(0x9ada6,1,1),(0x135c5d,1,2),(0x135925,1,3),(0x135912,1,4),(0x13551e,1,5),(0x135a90,1,6),(0x135748,1,7),(0x1356af,1,8),(0x13570a,1,9),(0x135666,1,10),(0x1358fe,1,11),(0x13598a,1,12),(0x9adfa,2,2),(0x135799,2,3),(0x1356bc,2,4),(0x135a02,2,5),(0x135664,2,6),(0x1357eb,2,7),(0x135983,2,8),(0x135888,2,9),(0x135901,2,10),(0x13582a,2,11),(0x13574e,2,12),(0x9ac7c,3,3),(0x135b18,3,4),(0x1356ee,3,5),(0x135a41,3,6),(0x135b16,3,7),(0x135793,3,8),(0x1358fa,3,9),(0x13592b,3,10),(0x135a2c,3,11),(0x135acb,3,12),(0x4faba105,3,34),(0x9af0c,4,4),(0x135509,4,5),(0x135d7e,4,6),(0x135c03,4,7),(0x135545,4,8),(0x13579c,4,9),(0x13577c,4,10),(0x1359a8,4,11),(0x1359c1,4,12),(0x9af96,5,5),(0x1356d7,5,6),(0x135683,5,7),(0x135c16,5,8),(0x135b2f,5,9),(0x135dc8,5,10),(0x135463,5,11),(0x135452,5,12),(0x9ad90,6,6),(0x135dc1,6,7),(0x1355b7,6,8),(0x1357ee,6,9),(0x1358e6,6,10),(0x135a5e,6,11),(0x135a79,6,12),(0x9ad8f,7,7),(0x1356d8,7,8),(0x135881,7,9),(0x1357fe,7,10),(0x13568f,7,11),(0x135691,7,12),(0x814e1a0,7,43),(0x9ae35,8,8),(0x135ac5,8,9),(0x135abf,8,10),(0x135829,8,11),(0x1358ae,8,12),(0x9ad28,9,9),(0x1359d4,9,10),(0x135716,9,11),(0x1356c1,9,12),(0x9adba,10,10),(0x13545e,10,11),(0x135320,10,12),(0x8c03a7a1,10,46),(0x9af81,11,11),(0x13605f,11,12),(0xfe8edd,11,43),(0xe5aff595,11,52),(0x9b0bf,12,12),(0x38bff679,12,49),(0x198694eb,13,51),(0x2155f2ad,14,52),(0xb0822c,16,43),(0x99df4f,18,29),(0x17d396c8,18,49),(0x32ce59e,20,45),(0x1ec5a65,22,22),(0x1237aa60,22,29),(0x20cfda86,22,50),(0x105b4e52,24,58),(0xdb208e,25,43),(0xa14fe69,25,46),(0x1403a0c0,25,52),(0x89debdb,25,54),(0x502344,26,51),(0xd2d8235,27,52),(0x5e51e20,28,51),(0x303baf8,29,29),(0xf8ce95,29,42),(0x397b1cda,29,45),(0x416fd1e,29,47),(0x57102e0,29,51),(0x83aee54,29,53),(0xf62177d,29,54),(0x35904932,29,57),(0xc46c6bb,30,51),(0x104037af,31,52),(0x2e20ed27,32,52),(0x6cc5f0a,33,51),(0x6066c25,33,52),(0x328fb67,34,43),(0x4b2a85f1,34,44),(0xab8cc78,34,58),(0xc95c497,35,52),(0x189c212,38,51),(0xa3d6b4,39,45),(0x37066fdd,40,45),(0x5110e72d,40,51),(0x134b5a07,40,57),(0x46c45,43,43),(0x4c651f,43,49),(0x236f112,43,52),(0x154a95e,43,54),(0x3b1c5be,43,56),(0x1a5c6b3,43,57),(0x273c2a5c,44,46),(0x25383ef,45,45),(0x62fb5bd3,45,50),(0x2d3e6e8,45,53),(0x7c52a21,45,56),(0x57aaa620,45,58),(0x34b13883,46,50),(0x1d116184,46,51),(0xf15ba708,46,57),(0x5dfa9cd0,46,58),(0xfba0b5e,47,52),(0x29d541c9,49,49),(0x8f61475,49,51),(0x11710af3,49,54),(0x2f85f86d,49,55),(0x119720c3,49,58),(0x493ebee2,50,57),(0x9fc57b3d,51,56),(0x25f6374d,51,57),(0xc773c39,51,58),(0x4a5e27cf,52,56),(0xde129cd1,53,58),(0x5ffe397e,54,57),(0xa2968fbb,54,58),(0xad34a3bc,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1b4bb66,![4,-4,3,0,-3,0,3,-3,0,-1,0,-1,0]),(0x49369,![8,6,-2,5,-5,-27,-5,-9,8,-3,-30,32,40]),(0xe0481,![21,-4,9,1,-6,-9,18,-31,-7,-24,-8,24,40]),(0x4ceff,![37,-18,15,-14,-40,32,-25,-32,31,12,15,-15,-12]),(0x586cc,![13,11,-13,29,4,11,6,-10,14,-11,-40,2,-24]),(0x9d279,![40,-22,17,2,-17,-4,16,-32,6,-5,-6,-13,-3]),(0x33707,![11,10,-6,-8,-1,1,-17,-21,-3,-2,-11,40,27])]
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
theorem conclusion : AffineWireTree.Solves t225 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N225

namespace W113Vega13.C04.N228
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t228
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t228.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x2e4d3a9823dfc946360ffe0,0x1110010000121,[.raw 2 0x15f7fdd 31 0x12f0201963b0196317d2e0b2b01962806273c1d0a1a3c1932160a1402ac17]⟩,⟨2,0x436467a7c186570c3956d4c,0x110201000110,[.raw 2 0x35fdfd7 15 0x193b012b012a1907012f012e012806]⟩,⟨2,0x3207e593fd7ec23696f6bd0,0x110101000211,[.raw 2 0x35ddff5 15 0x193b192f012b012a1928190b013002]⟩,⟨2,0x229a9dc5faee60fa21a3530,0x200101111000,[.raw 2 0x3fdd57f 8 0x13102012f020904]⟩,⟨2,0xaa0fefee247d95ec08f84c,0x1201100111000,[.raw 2 0x1f5f57f 10 0x136020138012f012806]⟩,⟨2,0x4a8bd0ae1dc528543dae78,0x1101111020,[.raw 2 0x3f5d57f 31 0x1963b0196317d2e0b2b01962806273c1d0a1a3c1932160a1402ac17012f02]⟩,⟨2,0x11851cee3c0967270664d36,0x1001120111000,[.raw 2 0x1f5f57f 10 0x12e020138012f012806]⟩,⟨2,0x89774486a1793d7d7a5d54,0x1001120111001,[.raw 2 0x1f5f57d 10 0x12f012e012806013802]⟩,⟨2,0x912e89ebd1cebf785cec44,0x1101211001,[.raw 2 0x3f5dd7d 33 0x1280202ac3a02ac3802ac3602c52f0d2b0729012707b62378100a0f3c0d07b617]⟩,⟨2,0xb6f6c9e0f7203fb0e30aa2,0x1001210111000,[.raw 2 0x1f7757f 15 0x12e02193b192f012b012a1928190b]⟩,⟨2,0x14d5de379a6a551836cab68,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c020138012f0128020908]⟩,⟨2,0x19b36e84c4792a0abfe8c82,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013702]⟩,⟨2,0x36d242d4cd45c0f01068fc,0x120101011000,[.raw 2 0x37ddd7f 36 0x13b0201963a02ac3501963001962f0c2b062a0b2902ac22321a0a1901f0166e15088119]⟩,⟨2,0x9dd710005c5a89dec68726,0x110101021000,[.raw 2 0x35ddf7f 31 0x13b0232384b351930192f642d012b022a04293223141b01821a0a1902ac19]⟩,⟨2,0x18826663ad2087f652d7142,0x1011010200111,[.raw 2 0x1d77fd5 36 0x1963a02ac3501963001962f0c2b062a0b2902ac22321a0a1901f0166e15088119013102]⟩,⟨2,0x51bab778df32675b0177242,0x110201011000,[.raw 2 0x35fdd7f 15 0x13b02192f192e012b012a1928190b]⟩,⟨2,0xc25b115291ae64606b6d6e,0x110102011000,[.raw 2 0x35dfd7f 25 0x13b0219380b2b062a01fa230a1a6e170a150a12320e02ac13]⟩,⟨2,0xe50c458ae940d5d7cca396,0x1001012100111,[.raw 2 0x1f777d5 25 0x19380b2b062a01fa230a1a6e170a150a12320e02ac13013b02]⟩,⟨2,0x158c9df057ef714de5cfd2,0x1020010100111,[.raw 2 0x1ff77d5 29 0x193b1e3a1e33372f1e2d012b19283c2302210c1918165a17013b020904]⟩,⟨2,0x2e14112354c00c9c3d15ba,0x110101020011,[.raw 2 0x35ddff5 23 0x53b05330531052f052d0221041d021902160f13013002]⟩,⟨2,0x37b102a2ac01a76aacc086,0x1001210100110,[.raw 2 0x1f777d7 15 0x192e012b012a1907013b012f012806]⟩,⟨2,0xd45318bee2978d5c4842da,0x1001010120110,[.raw 2 0x1f777d7 15 0x1930012b01291907013b012f012806]⟩,⟨2,0x2ba6093eb79641d696db2c,0x1001000111120,[.raw 2 0x1f7f55f 35 0x1c83b373901b436019130372c152b28230620161c32196c162412240d02fc1b013302]⟩,⟨2,0x52dc1d423ec86c73d53e8a,0x10011200111,[.raw 2 0x3df5fd5 27 0xf3b1e3a28380a33232f012b412828230221081908163217013602]⟩,⟨2,0x1cd235ab59f6c7873ebd94,0x1111011000021,[.raw 2 0x1575ffd 39 0x1370204a63b01af3301c83201c83101c82e01af2c352b082902f72805ee220a2101961a07b619]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t228.length) := [(0x275e76624931f7de43d618,13,13),(0x49e84ee0bc67a02b46ffe28,13,14),(0x3895fe0b9ffbcd3e6439d94,13,25),(0x37a87b0b8e439eb6bb854a,13,43),(0x19bc7f5aa3e2b9806ba2bbc,14,25),(0x875eda78a34c0a6dd468a4,15,43),(0x3530b9502a60e8c0de40768,16,22),(0x3b78b2adff3aa807c5cba98,16,26),(0x410ab0d92dfe6b6be7b1ce,17,43),(0x3524fafa6b673ed9c2cd97c,17,54),(0x68ba616f0b1d2775272c4e,18,41),(0xff119f45daaca70585c08,20,30),(0x839e669765c84ad0ce1aa6c,20,56),(0x261e5271dd8a6abd9f36f00,22,22),(0x36f68c8eff830a224cc3200,22,27),(0x4447f52d2c84b85926fed2,22,41),(0x253ab2ef57d5e2b96bb98c,23,43),(0x2914f264fb1395eacb49940,23,45),(0x839e669765c84ad0ce1aa6c,23,58),(0x14247bea2050c049e0a8648,24,24),(0x28b53ebaf4ac436d5907d50,24,25),(0x1271a63541f4c4bad85a418,24,26),(0x1c8154e5c212e57d864559c,25,25),(0x49f60baf258543c835816,25,39),(0x42d1e00cbd4a582bd5e8,25,41),(0x5fb91aace074d0b6e05698,25,43),(0xd3093c8f3d606ac7b99d53a,26,54),(0x2287f5ad89aa7559fbf310,28,28),(0x891463326346d41cfac94,28,29),(0x46e901d14d553739446a7c,28,54),(0x8ed168571382b1ef89248c,29,30),(0x12712832908f2eda0c76bc,29,42),(0xc1008957053a8eef78403c,30,52),(0xb2636d56abc44f181561c8,30,58),(0x45f11c9268e7b944f6ca00,31,41),(0x93552c68489a11f7addd60,32,54),(0x19070e565e262704e16f3f4,33,47),(0x57cf29dcd292f09efc81d5c,33,49),(0x3ecce7048d7c5b90b919a5e,33,51),(0x6515b836e88aec3efcf97e,33,54),(0x1baa308a77001e431a9c040,34,38),(0xed6e990c453e70d2a5297c,35,39),(0x8cabb36fd8bf3e68679ba8,35,42),(0xa73449b050faea43b0848,38,43),(0x36a2f897880f9bc474efd0,38,45),(0x201129efaab7e9925036c8f,38,46),(0xcaf75f24f1abeb1609e0c6,38,49),(0x15990d503a28712523adfc0,38,51),(0x140fea62ee918aa030c5359,38,54),(0x2d5efa32dbe506a61d6f79,38,58),(0xaadadfa2453a2b587fbd7,39,43),(0x62dc5fc985c733b7ecd59c,39,45),(0x8a7bce0ac4f7afd064d5db,39,47),(0xe4669381d364b483528caf,39,53),(0x503aead54988cda5db7186,39,56),(0x7834f1ba349e7de96e4090,39,59),(0x16c4823dbd33aa8323caf44,40,41),(0x12e07ec08ea3baa1e62de4,40,42),(0xb3e00ff9b6361f90b369e,41,43),(0xe2b161c7391b62cdee4f43,41,49),(0x18101216ca3609f03be6b87,42,56),(0xc3d94dd306b414034cc544,42,57),(0x5849796b4f3f016caafb1d,42,58),(0x47d03f687ac4df873a50f5,42,59),(0x13df58cd07e96f0a40b4dc,43,43),(0x4f127cbc66db3ce6bb3d93,43,49),(0x5b884ee9314b144d0369b7,43,59)]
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
theorem conclusion : AffineWireTree.Solves t228 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N228

namespace W113Vega13.C04.N230
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t230
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t230.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x49e7ea617d463f16235e6,0x110201000110,[.raw 2 0x35fdfd7 18 0x13c01380137012d01280a012f012e012806]⟩,⟨2,0x6502e945c6dc2a94d0ee6,0x110201000111,[.raw 2 0x35fdfd5 16 0x13c01380137012f012d02280c012e02]⟩,⟨2,0x7ea20502c67d6951e60ec,0x1000100111200,[.raw 2 0x1fdf57f 14 0x12c02013b01380137013401280a]⟩,⟨2,0x5d61d266c797c7d463c10,0x110012000110,[.raw 2 0x35f7fd7 8 0x138020128020c04]⟩,⟨2,0x3a25ab0325f43ab40b3e4,0x110012000111,[.raw 2 0x35f7fd5 12 0x138012f0128060139020304]⟩,⟨2,0xc26c93edd6ff699ba0aa,0x1110020000111,[.raw 2 0x15fffd5 10 0x12f020138012e012806]⟩,⟨2,0x1c7ffa6108d1d01ed567de,0x110200001110,[.raw 2 0x35fff57 28 0x13c02053a37350531052f322d022a141b2a1902183e17120f01d217]⟩,⟨2,0x3b71634517d7052e38ca8,0x110100001120,[.raw 2 0x35dff5f 24 0x13c0203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x12c8de8e565691c1e2c014,0x200100111100,[.raw 2 0x3fdf55f 10 0x13b0134013106013702]⟩,⟨2,0x12c2172d7f5397b551ebe8,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013702]⟩,⟨2,0x375c158ccb0a015796452,0x1001100111201,[.raw 2 0x1f5f57d 25 0xf3b19353234232d022b041b041a1417181618125515013802]⟩,⟨2,0xd79ce233b977563c9da96,0x1110010000121,[.raw 2 0x15f7fdd 27 0x12f02503c0a390a3805310530052e2d2801261c190216020d2d17]⟩,⟨2,0x1e23105ad3e28c9d8670ae,0x110100001210,[.raw 2 0x35dff77 29 0x13c02053b19380a351e301e2f192d2d280a230420061908170c0e3219]⟩,⟨2,0x4274b0dc7f4c1481ef0c4,0x200101111000,[.raw 2 0x3fdd57f 10 0x13102013b0137013406]⟩,⟨2,0x10c936da5d894b5179ed2,0x1001120111001,[.raw 2 0x1f5f57d 10 0x12f012e012806013802]⟩,⟨2,0x69277cee794062dc8aa08,0x1001010200111,[.raw 2 0x1f77fd5 8 0x13b020131020a04]⟩,⟨2,0x2a6206a106dfc9cb2882a,0x1001010111201,[.raw 2 0x1f7757d 18 0x130012f012806013c01380137012d01280a]⟩,⟨2,0xb25ef489d5e3be686069c,0x1011010200111,[.raw 2 0x1d77fd5 28 0x323b193a4b351930192f032b032932223c161e150a0f01fa17013102]⟩,⟨2,0x53b6b7b3b9e2558ca3b76,0x1101111020,[.raw 2 0x3f5d57f 27 0x503c0a390a3805310530052e2d2801261c190216020d2d17012f02]⟩,⟨2,0x5d6a3302ccaae9491ca78,0x110101210000,[.raw 2 0x35dddff 14 0x13901340133022308013b020304]⟩,⟨2,0x8fe9d8edaf351830b3002,0x1001010100211,[.raw 2 0x1f777f5 8 0x13b020134020604]⟩,⟨2,0x173ba9db826edc97e03f2,0x1000010121110,[.raw 2 0x1ff7757 27 0x53c0a3805340531052f052e0a2c021a061902160a030f17013502]⟩,⟨2,0x5b38657965c00e2dcf282,0x111101020001,[.raw 2 0x355dffd 27 0x13502053c0a3805340531052f052e0a2c021a061902160a030f17]⟩,⟨2,0x317ec16cd89f96a36452e,0x1001011110021,[.raw 2 0x1f755fd 24 0x3290127022614210a1f1e1a66190a150a12029813013c02]⟩,⟨2,0xd296a308f1639ecc5962,0x1001011110201,[.raw 2 0x1f755fd 29 0x53b19380a351e301e2f192d2d280a230420061908170c0e3219013c02]⟩,⟨2,0x776ba1745356a3bcd36dc,0x210100011100,[.raw 2 0x3ddfd5f 10 0x13402013b0137013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t230.length) := [(0x78f1a4e98528e259c5a5c,13,13),(0x2acf6e1057cc2bf70c307c,13,14),(0x19456d748ac5d4a768774,14,39),(0xa15f825b2ec35435ec978,15,22),(0xdef3255043ca57a323220,17,54),(0x9634128223f5200e3144c,18,18),(0xc1bafc3ac2fbea52e0984,20,56),(0x755bc7a49fe7d34e1b1ac,22,22),(0x4a5c322e8a169640fe78,22,24),(0xa4952d9d880ca6d16293c,22,26),(0x11093c2cf79dff3360a20c,22,27),(0x341e79f9894cfea18f98,22,34),(0x34d193448f9aacf63e0ac,22,38),(0x46e166d79d83bce62065e,23,38),(0xf2de829dd09833d95b0aa,23,58),(0x32a066ded90c610cff418,25,25),(0x3b316e6480ee680c9448,25,38),(0x44c5e856fb945c7f6254c,25,41),(0x3a833a3d410fb57746f2,25,43),(0x14f3842c2b23472dc75e18,26,34),(0x14af92aafd648c9204b852,26,54),(0x9f301f7c060ce4e38cae6,27,51),(0xeed9487694288a656426a,27,58),(0x5f8a1cfc3b436a8ef4dc4,28,28),(0xa414ac0d8b3ff06bafc78,29,56),(0xdef3255043ca57a323220,30,52),(0x3b20fa6a86e5690b95b86,30,58),(0x1a24145b1f99b378b932c2,31,58),(0x25fa37e92206c665afb8e8,32,60),(0x1ceded9c0d41205083114a,33,47),(0xd58a586f580afaac45ed4,33,49),(0x42498380b50d40e91e70e,33,52),(0x1b6dc5f854abdcb68edee4,33,56),(0x1028df142c238b2c7d84c,34,41),(0xc2e8e8f1005fd7d92d310,35,39),(0x128066a0bcd2c8a82a7a84,35,41),(0xad2a3f4238db7e4190dda,35,43),(0x4414852b7d1523aa61fe9,38,46),(0x178285f190bda1cac18263,38,49),(0x53cd4b7d7369afdcba80d,38,50),(0x33e9db86fa9d502a3052e,38,58),(0x4a2fb3b340a8595c7f7ea,38,60),(0x8ad2f347a6ec1202cd85,39,43),(0x2976c4cc52a8b3e77b9ea,39,45),(0x5b32db49e29d21626ee8b,39,47),(0x50acad92cf9a357b9c24,39,48),(0xc42f2d81f5bccc8c02ff9,39,53),(0x616983d50e9eef13d939f,39,56),(0x1c6f8a1c901ca4e3c4632,39,59),(0x685f8d0b3889c6a609ae9,40,41),(0x86490a77890c7ae1f23,41,43),(0x2477df00d009924c7c3d8,41,45),(0x130d2d68f765865909e78a,41,52),(0x1210a10a03a82c1a85e61,41,53),(0x4402f2a7c9bcf1dd3b12d,42,46),(0x1f06ab6ddc3977e7a30ad,42,51),(0x144eff584886fbb10679d,42,58),(0x2f81859b1664c338571a,42,60),(0x5c80fc7c69c8c22d630,43,43),(0x484bf806bcc0da08cfba0,43,45),(0x14a20e96997c782a4ed4f,43,47),(0x1e34f2eebfa833de6dc64,43,49),(0x742d50b6b1baf35439104,43,54),(0x7c09c9bbb12d573669399,43,56),(0x18ac48da2067a68757191,43,58)]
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
theorem conclusion : AffineWireTree.Solves t230 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N230

namespace W113Vega13.C04.N232
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t232.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x749aed54a09f7094ff0c76,0x1000210100100,[.raw 2 0x1ff77df 29 0x13d02322e032728210a1f561d141c141a0a160a12140d029803028917]⟩,⟨2,0x30add30ff2e2dc264c6870,0x1000210100110,[.raw 2 0x1ff77d7 28 0x4b3d053628330f2e142c032b1019081406130e100182150135020304]⟩,⟨2,0x2b77e65552c81118efdaf8,0x1000210101110,[.raw 2 0x1ff7757 35 0x2ac3d193602ac3301af2e01c82c132b0427501928161e12461007e80305a319013502]⟩,⟨2,0xb0c76fbecc0e77efcc3efc,0x1000110200100,[.raw 2 0x1fd7fdf 36 0x13d0206d231242b01270a210a200a1e02fc1c141a0a1902de160a120a1002f20d079d1b]⟩,⟨2,0x27aa92a02eb805fc1c7ad0,0x100101211000,[.raw 2 0x37ddd7f 28 0x13102323b193a4b351930192f032b032932223c161e150a0f01fa17]⟩,⟨2,0x83d68f336aa990e156fe66,0x200101111000,[.raw 2 0x3fdd57f 10 0x13102013b0137013406]⟩,⟨2,0x3cd4659eddd81945a4ec44,0x200100111100,[.raw 2 0x3fdf55f 10 0x13b0134013106013702]⟩,⟨2,0x8bfd551555b5f2c9dabcc0,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013702]⟩,⟨2,0xfcda2eacde1fd5ac5c200,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x139020138012f0128020308]⟩,⟨2,0x753e0cdbecf45ac85b1328,0x110100200110,[.raw 2 0x35dffd7 25 0x323d19343231192f012b012732231e1d14163213013c020304]⟩,⟨2,0x70e2f37a4068920c9d0234,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x11d5616f93ded6e96ca85a,0x110012000111,[.raw 2 0x35f7fd5 12 0x138012f0128060139020304]⟩,⟨2,0x11e31482d27492c777e20,0x1110020000111,[.raw 2 0x15fffd5 10 0x12f020138012e012806]⟩,⟨2,0xb836fa42d1120a8aeda40,0x1110010000211,[.raw 2 0x15f7ff5 11 0x12f02012b192801261907]⟩,⟨2,0x2cf3a03aef432077e749e0,0x102110100,[.raw 2 0x3fdf5df 12 0x138012d0128060137020304]⟩,⟨2,0x805b6033dc38ea0f65918,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0xfcda2eacde1fd5ac5c200,0x1000010121110,[.raw 2 0x1ff7757 29 0x1e381e341931192f192e1e2c012b021a18190a1602103c033c19013502]⟩,⟨2,0x95fe5a38681b519c036996,0x1001010100211,[.raw 2 0x1f777f5 8 0x13b020134020604]⟩,⟨2,0x2578466ff35ba3e0b8ac5a,0x1001120111001,[.raw 2 0x1f5f57d 10 0x12f012e012806013802]⟩,⟨2,0x873f7ff97b7d6e7df8140,0x110012000110,[.raw 2 0x35f7fd7 10 0x138020137012c012806]⟩,⟨2,0x2a28fdeffeb5acccf839f0,0x1001010201111,[.raw 2 0x1f77f55 14 0x13b020304013901340133022308]⟩,⟨2,0x2abe5349db09a51c6a4fba,0x1011010200111,[.raw 2 0x1d77fd5 28 0x323b193a4b351930192f032b032932223c161e150a0f01fa17013102]⟩,⟨2,0x373c25d884e22ba3f6d7c,0x1011210000111,[.raw 2 0x1d77fd5 25 0x193d14371934052f012b0c1d0c170a160214020e1e15013102]⟩,⟨2,0x261840f27c654a7349d372,0x210100011100,[.raw 2 0x3ddfd5f 10 0x13402013b0137013106]⟩,⟨2,0x15960c51919ac970f8aea2,0x110100021100,[.raw 2 0x35dff5f 24 0x1340203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x2a6704bd1bf14c2e02c170,0x111001010211,[.raw 2 0x357ddf5 25 0x53c05350534012b0220061c021a040e040d1413013d020304]⟩,⟨2,0x3d6059551cb2c455a03cac,0x111001210011,[.raw 2 0x357ddf5 33 0x482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117013d020304]⟩,⟨2,0x1f2dff71f8f9a5380a7d76,0x1101210011,[.raw 2 0x3f5ddf5 19 0x12b012919281907013d01370134022302030a]⟩,⟨2,0x5656a4397b922a7b02312,0x1101211011,[.raw 2 0x3f5dd75 35 0x3731022b0a280221021f161d021a041912171416041402124119013d01370134022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t232.length) := [(0x80e372eaff2bb9c5206ea0,13,13),(0x169601de043b85b3833e87c,13,14),(0x1db78baf3e9459f54b14,13,39),(0x250f2f659360b6dd895b42,13,43),(0x7ec8a10b8c8e2f6dd9f20,14,14),(0x308cac8d7b60b652c360dc,15,16),(0x87c9067bc4eef49711608,15,22),(0x3286da3fa272ebf2559792,15,49),(0x35bddc32d579d71550abfc,16,22),(0x1294a37eb6cb72120fc812,16,43),(0xe0a37f22ac83240bae2b1e,16,52),(0x531933126b0a5549b9e608,18,18),(0x169648975d6820a06b8e98,18,43),(0x2b3ee13d3c182a408daee,18,54),(0xc9906cf9c7aa3730748e8,19,43),(0xb2decd1c388dbbcaaed40,20,35),(0x4dad0a17082a6f3c0efac,21,31),(0x240eb555fb69da11bcd34,21,39),(0x10ebb31c90da9fa608bfa60,21,56),(0xaf99cee5be5e7a5d187d4a,21,61),(0x50a3d3202091ffd8e9bde0,22,22),(0x79db452264f830ab78535c,22,24),(0x26b561bb7a6638ca0918c0,22,26),(0x727e643a2a7591af31e6f4,22,27),(0x11be5df8e14cea5ce7e1ea,22,38),(0x4d3467eea7e9cf6b60992,22,42),(0xab77a37e6207ac84de24b8,23,25),(0x6deecc12e473426473cfb4,24,25),(0xdb1190c0e41159838dca,24,43),(0x7a60dd190363aca3404b0a,26,54),(0x1c5c2aa6089169db1b8c1c0,28,29),(0x8b40adc976654128e334,29,42),(0x1bad7e97d483570c1ab41e,29,43),(0x11d9229707ab21e65f72c7c,30,52),(0x118c7c803a748176be0bc2,31,43),(0x11de6ebe8063b73322e8a36,32,52),(0xf02b5dfa986aafb490656a,33,56),(0x434ee780211e1a76b30a,34,41),(0x32522b0358e1632e696e18,35,39),(0x44d03067f326af18a3b054,35,41),(0x92fd3f73e386f9fe6c673,38,44),(0x80dc45177bf93bd5f5e66f,38,49),(0x5fa064775afb3cd4b0c9b,38,50),(0x241c7a09e4797f93db4d6,38,51),(0x48451ccaf79bb3ede2072b,38,61),(0x31b44b81e2a9f417b4cc7,39,43),(0x244ffbe10468a2e75af7bf,39,53),(0x8569c9b38dba3ca9f3760,39,55),(0x166991372eb1ce0e3451a2,39,56),(0x8037f72b4d0284d9521f6,39,57),(0x2af91110f8890df20a3efe,40,41),(0x11272a7e2bd29a1884ad1e,40,42),(0x15207490924168b273f93c,41,49),(0x87be4b03cef3ae149913c,41,51),(0x18522e5b81c11e447b5a0e,41,52),(0x146c6f3f6bc97d7fe9f410,41,61),(0x1f992af4901dcd5279a6d5,42,52),(0x132c1817c4a44463d9e20,42,58),(0xdca5d254b043c6dd158be,42,61),(0x185e391d62499f7f3443b,43,43),(0x30f89f4b71a28c06a05536,43,61)]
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
theorem conclusion : AffineWireTree.Solves t232 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N232

namespace W113Vega13.C04.N233
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t233.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x12c399d291e7c67426420,0x1110010200110,[.raw 2 0x15f7fd7 32 0x2ac3a02ac3802ac3602c52f0d2b0729012607b6230182103c0d07b615012802]⟩,⟨2,0x3d0def2de6a1399ef27c0,0x100101211000,[.raw 2 0x37ddd7f 28 0x13102323b193a4b351930192f032b032932223c161e150a0f01fa17]⟩,⟨2,0x20278d4983b32c33c964e,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c02013b01380135020308]⟩,⟨2,0x19bb88b05a29c1dbc6eec,0x200100111100,[.raw 2 0x3fdf55f 10 0x13b0134013106013702]⟩,⟨2,0x1da592379e806409540ce,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013702]⟩,⟨2,0xf515f751739c697a5d46,0x110101011200,[.raw 2 0x35ddd7f 8 0x134020604013b02]⟩,⟨2,0x1bcb0e1f84dc5fd888768,0x1101211001,[.raw 2 0x3f5dd7d 32 0x1280202ac3a02ac3802ac3602c52f0d2b0729012607b6230182103c0d07b615]⟩,⟨2,0x12466dcd2e7d1cd65c1a2,0x1110020000111,[.raw 2 0x15fffd5 10 0x12f020138012e012806]⟩,⟨2,0x4cfdb516cce299f268086,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x253b6fc227f9cc852d5b8,0x110012000111,[.raw 2 0x35f7fd5 12 0x138012f0128060139020304]⟩,⟨2,0xe6d9011920c2b10e4c4,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12f020139020304]⟩,⟨2,0x56b2d5ff947399042e5c,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d02013b01380135040308]⟩,⟨2,0x1686b562b9f67fa02244,0x110101210000,[.raw 2 0x35dddff 14 0x13901340133022308013b020304]⟩,⟨2,0x14de27c098f39749e9640,0x110101211000,[.raw 2 0x35ddd7f 8 0x131020a04013b02]⟩,⟨2,0x1035a593545ec85c81d16,0x1000110120100,[.raw 2 0x1fd77df 27 0x53c053a053805340a330531052f0f2d021a021906181917013d02]⟩,⟨2,0xc9b090f49da3542ca3fe,0x1001010121100,[.raw 2 0x1f7775f 10 0x13002013d0133012d06]⟩,⟨2,0x2440eec89b5ccbc197bc0,0x1020110100100,[.raw 2 0x1fd77df 6 0x13a02013d02]⟩,⟨2,0x22916f26eb8448b400f9e,0x110101020011,[.raw 2 0x35ddff5 10 0x13d0133012d06013002]⟩,⟨2,0xec923da6151433f2ce88,0x110100021110,[.raw 2 0x35dff57 25 0xf3d233405330a2e052c012b0221041d041908102d15013c02]⟩,⟨2,0x1e6187d46e5f8ac7b6e26,0x121001011011,[.raw 2 0x377dd75 6 0x13d02013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t233.length) := [(0x192ff3de61f3e45341110,3,41),(0x389f17ab85709562b38c,13,43),(0x5cfc8a1f2778c894c012,13,47),(0x7ad9e2cfd0593cc196a8a,14,55),(0x7b3ab25535dfed018810,16,43),(0x4d4c47122e2da1d62ce04,16,52),(0x13db882e63282bae811e,17,43),(0x92d811b1bf268138df7a,17,45),(0x94a14c0a56205951a84,18,43),(0x6a91c213475780b927d8,18,45),(0x7be40417f07710e9072b4,18,54),(0x761e35965e4c83476aaec,19,49),(0x366fe4add53d78540e73c,20,51),(0x2c64cdf57c685c00c429e,21,46),(0x50b600f8a7db24398ff62,21,51),(0x11f56b0e9f1d6e4f93d64,22,22),(0x2ce8885df3b17356259a8,22,29),(0x1ffe60b0ca3266278cde58,22,34),(0x65ad86743914ae1ecbf2,22,43),(0xa953319d24ddba400a9c4,22,46),(0xb50398fe91d4c010bc426,22,51),(0x5a66707acecdf73bc2454,23,25),(0xfb2432594343cf2948,23,46),(0x15e06f940b77ae29ac8e2,23,49),(0xa18da54b4cac252bb9a00,23,58),(0x165b6bb48e5312e01b970,24,50),(0xa261d650eb0a07d2ad20,25,25),(0xab37b6f513d7a559eeec,25,43),(0x46b9c8180fa045c0f029e,25,46),(0x6e5c01a3b6ff6e467d82c,25,51),(0x9d43d7521c2e9453eadc,25,58),(0x256a5bcbf5ee328877532,26,47),(0x7fce36f10cbcfd45f4100,26,52),(0x16d7fd3c95f45326326f0,28,29),(0x6b20b92b2ba52eb86672e,28,51),(0x644dd02e7539f4ea7f2bc,29,29),(0x1a4d0776700155c7c88e8,29,56),(0x277ea48396e10930470e8,30,51),(0x12f4455008a2cc24106e12,30,52),(0x3eebc1b9695a5c68ca16a,30,58),(0xbb1b1b3c524e1280dc30,31,52),(0x50df448f0ff5c58cb7056,32,51),(0x6d606ca7742f7a2df9d80,32,54),(0x1ef2d20664e1a3d481ee0,33,47),(0x835d462a623a1f4106dee,33,49),(0x177d12a7705bd47f8c85c,33,51),(0x5cad4e4829c06e36632a2,33,56),(0x6f47055040a6e52bc9e6,35,39),(0xee02ac8ac41f36d05b50,35,42),(0x3fbf667d21bf134dcfd,38,43),(0x23b95b8c51058a9d4dce,38,49),(0x2251d153cf6201fc4e48,38,56),(0xf8fe238c36efb9776ca3,39,40),(0xb141e6c8aa601cc042a,39,43),(0x22632ff38446be52a15c,39,45),(0x15ae2e89dbf573548178,39,52),(0xb1ebff63042a165acfb3,39,56),(0x158f6c6a4b4e00b8dafc,39,58),(0xca41c89684f39e2346,41,43),(0x1bb15d891d56f09d82eaf,41,49),(0x41e07be245d5ce4b2665,41,50),(0x8bc8725b07220321c75,41,51),(0x22a37aa0b6036ad7e24,41,56),(0x13921e77e0c26230284d,42,43),(0xa7b997718858bc01e2a,42,52),(0x9fb3e1d35c0ef484d85d,42,56),(0x10b7c7e8b06cfb0b9e2cc,42,58),(0x626ae52491ad2d1690cf,43,45),(0x116300715a0286d28484b,43,47),(0xa004958dfb1942964000,43,54),(0x1157c65f58528af3a2429,45,45),(0x2deac06e9b7e6c585e71f,58,58)]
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
theorem conclusion : AffineWireTree.Solves t233 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N233

namespace W113Vega13.C04.N234
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t234
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t234.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x20eba81318e3acebfd7ff8,0x1110210000110,[.raw 2 0x15f7fd7 19 0x193919341933322f192e012b0127320f012802]⟩,⟨2,0x1b0652178b411cdb1e9c0c8,0x100101211000,[.raw 2 0x37ddd7f 21 0x131021935192f012b012932220a18141614156411]⟩,⟨2,0x13855eb8c1e9c4f02b0fc8,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c02053a0a38053505300a23061b0216020e0a001913]⟩,⟨2,0x3ec1b68ff00ce4afe427a8,0x1110010200110,[.raw 2 0x15f7fd7 25 0x14380a3705360a2f0f2d1e23142202140610020d2815012802]⟩,⟨2,0x13c83bbf006bb099eb53ef8,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c020a3a193814350a340a330a2e0a22021c041a06190416040d2319]⟩,⟨2,0x10d2ef6a3fc1b06f0772820,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013702]⟩,⟨2,0x721629a0326db9563492f0,0x200101111000,[.raw 2 0x3fdd57f 8 0x13102012f020904]⟩,⟨2,0x6b283ed33a6038dd94718,0x2110010001111,[.raw 2 0x35f7f55 8 0x12f020304013902]⟩,⟨2,0x1c367535a93a03e51e83e68,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x9b7044ebe087e78347bd68,0x110012000111,[.raw 2 0x35f7fd5 10 0x1380200040139020304]⟩,⟨2,0x9f8448812a7aa67ddc5378,0x1101211001,[.raw 2 0x3f5dd7d 25 0x1280214380a3705360a2f0f2d1e23142202140610020d2815]⟩,⟨2,0x79958ed8eebf6b80a9dd80,0x1001010121100,[.raw 2 0x1f7775f 12 0x13002013a0133012d020a08]⟩,⟨2,0x8838b102b96e5e501a0338,0x110101020100,[.raw 2 0x35ddfdf 29 0x1380135012c06043a023402330131022f042e022c0222021902160715]⟩,⟨2,0xaf59240779b87e6d387b18,0x1101001020011,[.raw 2 0x177dff5 27 0x13a0137012d060a38143405330a320a280a220619021802160f13]⟩,⟨2,0xc55c9045bac443285d3698,0x100101010021,[.raw 2 0x37dddfd 27 0x13a0133012d061939193819341931192e012b012728160a0d4b13]⟩,⟨2,0xf989bf2ed30813d0c8830,0x1011010101120,[.raw 2 0x1d7775f 27 0x1939193819341931192e012b012728160a0d4b13013a0133012d06]⟩,⟨2,0x56b2731c7782c0dcc582a0,0x2010110101100,[.raw 2 0x3dd775f 10 0x13202013a0137012d06]⟩,⟨2,0x4a10dcc1375e45ff38e248,0x1010110201100,[.raw 2 0x1dd7f5f 32 0x1320201af3a0196357d311930192f062b052a012901c82301c822321902ac17]⟩,⟨2,0x7a6b5b847a373b8906c138,0x110101020011,[.raw 2 0x35ddff5 12 0x13a0133012d020a08013002]⟩,⟨2,0x38b480947154c726ee100,0x110021000111,[.raw 2 0x35fdfd5 8 0x138020004012e02]⟩,⟨2,0x4f3b13286bc3a64c064fb8,0x110001020111,[.raw 2 0x35fdfd5 14 0x13a0138012d020a02000a012e02]⟩,⟨2,0x579cde40e1d188a67ca218,0x101201010011,[.raw 2 0x377ddf5 19 0x323a19351933192e192d012b012a320f013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t234.length) := [(0x178569446bb8b83201c5a08,13,58),(0xc05624effa701854a286b0,14,47),(0x343b3ad3a83c3e81244380,14,56),(0x115a7247400ee7258f8cab8,15,44),(0xf643f4ebe6a7e6778da010,15,47),(0x1956be5ea6808d1f45e7838,15,49),(0x4403158b1c60da94d904d0,16,22),(0x1d46047e5e77352f81ac2,16,43),(0x24c4404b2392aafba819478,16,58),(0x72aa6535d818931cf12e,17,43),(0x2ad8b47c5722b631a869f8,18,43),(0x2d8bb53b3ef24b3712a8a60,18,49),(0xfffc75e5471f2eb68f94d8,18,58),(0x68ab077ada5a02b8bf5e2,19,43),(0x435705654d8ee36619ccaf8,19,49),(0x2682844f4307cefb1de16a0,19,58),(0x2a736e5f6e85cfd49d1bcc8,20,51),(0xc19c0245f76ad1d0ac1110,21,51),(0x72fd871f12d2d904217e40,22,22),(0x39e95d848e37e1c40eeb80,22,29),(0x5aebaa21c2820d3fc90bd70,22,34),(0x887de010634a07e1b6d40,22,41),(0xa390266be82b328faee5c,22,43),(0x604ae3b2c630f53c7921f0,22,47),(0x8860b1db04f992df119270,23,25),(0x102b0b8c5c57650b09ad430,24,44),(0xbc7260f04b27d40d339a08,24,49),(0x42e4aa2c8c54001ccbfc578,24,50),(0x91416ca5db7e7a68633c20,25,25),(0x30db5a57b7ca13b5b8750,25,43),(0xcf46118b57ea383b0c900,25,46),(0x327d5e973f84db470806998,25,51),(0xf890b14a6f4ccc5038b518,26,47),(0x133513b8503fdd8ec4e87b8,27,56),(0x33a11ec1981d96cd8fc0900,28,34),(0x11f2c5ae072afd323265908,28,51),(0xacd7396992a50df67a1d50,28,52),(0xd6f09efa9728141834cd10,29,29),(0x19508ccd0acd41b2e22d808,30,51),(0x429aaabbfc7155d91810128,30,52),(0x53bfc3e2c5e6781cb99da8,31,52),(0x590ec18dd491550a39e78,32,46),(0x48e31bd2b50cb3a02a267c8,32,51),(0x381fbf487bafda390956a48,32,52),(0x165e13fb0a1d38ec2ffee8,33,46),(0x127247d579004c876a1e2b8,33,47),(0x115497adc4e8a18d0a21098,33,49),(0xd3ef2ed0f365abbf90b258,33,51),(0x38474db3ea9a300afcad10,33,58),(0x959050bd05acaff0b616c0,35,39),(0xec03edb171bd862498508,35,42),(0xe271c0adc5bf769bfe3da,35,43),(0x2d1779b5fedc03eb502d1c,38,45),(0x3480caf168b504708b0f34,39,40),(0x6d5f15c43f600f2fe5c0c,39,43),(0x3cc6f69282ddff3d3ec464,39,56),(0x4ad9a7a3e70b3ba0cb4844,40,41),(0x1ed58a5ff764748390fc54,41,51),(0x2387d09b840557d5d76d4,42,43),(0xc1b3c7b803954cb20f130,42,45),(0x52be50800358cd3faea818,42,50),(0x5e08d393ab3110ae4b2af8,42,52),(0x16625af69f42238cb7a484,42,56),(0x4f5e199d238e1019f1b44c,42,57),(0x209f4d156b444820085cf,43,43),(0x5902f308fd3c6d1392682a,43,45),(0xa6ef3ca551de58f53d6269,43,47),(0x2d49e4529a2ca5746695f2,43,54),(0x14428f9c959117958a0905c,47,47),(0xa21a48ae3c95eba6e55034,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t234 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N234

namespace W113Vega13.C04.N236
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t236
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t236.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x6988149d200a9fe5336,0x201101111000,[.raw 2 0x3f5d57f 8 0x131020904012f02]⟩,⟨2,0xada25886fcd0d7b157e,0x100101211000,[.raw 2 0x37ddd7f 28 0x13102323732351930322d022b022a042901260a1a5016141501fa17]⟩,⟨2,0xd73bbe57af5b10fd572,0x200101111000,[.raw 2 0x3fdd57f 8 0x13102012f020904]⟩,⟨2,0x29f203a71428ea3e4b6,0x1100100110200,[.raw 2 0x17df5ff 12 0x12d020b0401360209020306]⟩,⟨2,0x881a4af40c0050e6cec,0x210010000111,[.raw 2 0x3df7fd5 10 0x137020131020c020906]⟩,⟨2,0x14b74d4cd68304fea556,0x110020000111,[.raw 2 0x35fffd5 8 0x13702012e020604]⟩,⟨2,0xc16ebf2d2be0d1b1db4,0x110010000112,[.raw 2 0x35f7fd7 8 0x137020128020c04]⟩,⟨2,0x4ea87b9e244f9dfb564,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x9967e43e729db1dac4c,0x100100110200,[.raw 2 0x37df5ff 18 0x1370131012d0209080136020c0209020308]⟩,⟨2,0x2329c177ca0d9b2bfb8a,0x1010110201100,[.raw 2 0x1dd7f5f 31 0x132020196377d311930062b012701fa233c1d0a1c3c193c1201c809029317]⟩,⟨2,0xfcae0f3eb8fd2fe2494,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c023237193619311930192e012b192801270a1d0a1c1e0d4b17]⟩,⟨2,0xefcf03260fd1ac0fcd2,0x110101020011,[.raw 2 0x35ddff5 21 0x53605330a31052f0a2c061d0216020d0f11013002]⟩,⟨2,0x3c8b2737d93ec08e8f6,0x1000200110100,[.raw 2 0x1fff5df 10 0x12d0201330209020306]⟩,⟨2,0xf62820bd36cceac158,0x1101110200,[.raw 2 0x3f5d5ff 14 0x1360131012d040908012f020304]⟩,⟨2,0x24b515a9ae368e08c8a,0x100101121000,[.raw 2 0x37dd77f 31 0x131021e360f3519340f2f1e2d012b02210c1d061a1418041718161e0d5a1b]⟩,⟨2,0x70d0d3ab26b156b5538,0x1000010120110,[.raw 2 0x1ff77d7 33 0x283714343c323c311430142f282e282d052b28232219020f180d7d1b0135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t236.length) := [(0x4ac02bd9ed44e8455bc,3,26),(0x1fd663354d7b679de108,3,31),(0x2ddcd08588953ba35d4,3,41),(0x4c32ac1458f1842aae0,13,13),(0x60ec11e7dbf72cc0e54,13,14),(0x179c56a98654315b7bf0,13,18),(0xc8abcc00916dd5675f0,13,31),(0x6a9c904c3d89eef34a,13,43),(0x4930643d188b6ba1fc46,13,47),(0x29891ac12e886eafeca,14,39),(0x1d32708a42980a8080c,14,43),(0xd6c16485265980918c,15,43),(0xf54bfcb3bda80602bc6,15,52),(0x2c074033148c0c0db080,16,22),(0x765c2fc9a0f3c72407c,16,35),(0x2981d946afffaeddee0,16,43),(0x3adcd803ea9480efd24,16,49),(0xd0c1915118972d8ca1c,16,52),(0x3379a34929fe6969dfe,17,43),(0x84200008d78f22e76cc,18,18),(0x34d1f96d6fe6808a27b4,18,35),(0xb5a2502ca8100ba170,18,43),(0x1c5e015ebec094f1e30,19,43),(0x42167e698ee3b0213046,19,49),(0x1a7bdba71b11e2590d44,20,29),(0x4605c3852e23becd3e54,20,40),(0x443c7da6b932f748502,20,45),(0x228228b11d54d71ac51c,20,52),(0x2c97422bb29280a8a178,20,54),(0x169cc399093bd322c9fa,21,46),(0x1e8b7cdc4cf422bc0c8,22,22),(0x26d20cbdf4fae04dfdd0,22,34),(0x440bb00d2cb42e2e016e,22,46),(0x471a863929784ed8ec7e,22,51),(0x70e9cd02eb4f2a9eeba4,23,35),(0x126bcfe89d857ffe230,24,39),(0x9e290eb84631c6f1064,25,25),(0x4f4c62a5e4b2676defa,25,43),(0x43bf8416671966c1394e,25,46),(0x61b3b2d562012cc56f2,26,49),(0x190a0919efd941bddd0,27,29),(0x119efd4f91615e51f0d8,28,29),(0x5d687409a2b2105f84a,28,45),(0x689d3848bba12605c1c,28,46),(0x4952f96654ca4ee0f88,29,29),(0x11a56e6251ab5a42084,29,42),(0x3428df4f4f3af7539d70,29,51),(0x266bf3281542eea537c,29,55),(0x50ddba8a056862c6c6a2,30,52),(0x2d521da861f793bd8c24,31,35),(0x4dd0ddd7165187183400,31,49),(0xae46ed0ab80f56abfda,32,45),(0x3147a88012a28465a876,32,46),(0x372e6acd8a59a046d3a,32,50),(0x120b1083e4a151acbb8c,32,52),(0x3fab21e3dc35719e30e,35,42),(0x2f2e1193b29caf9ab2c,38,45),(0x3c904652513d78665be,38,46),(0x2982c0eeef984298bc2,38,54),(0x29f9c84b9634ff304a,39,39),(0x9359a2676f05968c76,39,40),(0x417f350e6ce378825bf,39,45),(0x575d4742b2550afb61c,39,54),(0x702135a09bb75635b81,41,46),(0xcef115da99649890cee,41,49),(0x2aa6f24764848b97232,41,52),(0xc4fb9c6b3865a42dd1a,41,54),(0x1bacc14263aaaf97917,42,49),(0x255901e205f906887,43,43),(0xccd0fab9f56b880456,43,47),(0x36fa1e8c53025e9ca97,43,49),(0x7a9a0077d39534c7a04,43,55),(0x2c079d07dcb1c7814c4a,44,55),(0x7ce4a4db9e9b561a0ff,45,45),(0x60b5555b33950cdaf6d3,50,54),(0x8a3e13e8f9ad6e20f659,54,54)]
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
theorem conclusion : AffineWireTree.Solves t236 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N236

namespace W113Vega13.C04.N237
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t237
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t237.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,31791,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13702012f02]⟩,⟨2,0x1e4a1,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020136020b04]⟩,⟨2,0x30c87,0x100101211000,[.raw 2 0x37ddd7f 40 0x1310202933604d83504a63002932f02932d182b182a232904a622141a05bc16018215140f12ae1b]⟩,⟨2,74587,0x200101111000,[.raw 2 0x3fdd57f 8 0x13102012f020904]⟩,⟨2,0x2d209,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c020136020b020906]⟩,⟨2,0x220e5,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x3be9f,0x110101020011,[.raw 2 0x35ddff5 21 0x53605330a31052f0a2c061d0216020d0f11013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t237.length) := [(1745,0,0),(3986,0,1),(2242,0,2),(3464,0,3),(2865,0,4),(3184,0,5),(1741,0,6),(1661,0,7),(2569,0,8),(1854,0,9),(2998,0,10),(2272,0,11),(2913,0,12),(1877,1,1),(1533,1,2),(3365,1,3),(3553,1,4),(3217,1,5),(1711,1,6),(1619,1,7),(2514,1,8),(1834,1,9),(3314,1,10),(2158,1,11),(2885,1,12),(1373,2,2),(1935,2,3),(2613,2,4),(2008,2,5),(3185,2,6),(3120,2,7),(2575,2,8),(3160,2,9),(2101,2,10),(2834,2,11),(2281,2,12),(1654,3,3),(2961,3,4),(3057,3,5),(2045,3,6),(2044,3,7),(2620,3,8),(2064,3,9),(3087,3,10),(2364,3,11),(2919,3,12),(0x2b906a,3,35),(0x4a6b2,3,45),(0xe1350,3,46),(1485,4,4),(2669,4,5),(2288,4,6),(2252,4,7),(2298,4,8),(1933,4,9),(2785,4,10),(2261,4,11),(2762,4,12),(1610,5,5),(2057,5,6),(2039,5,7),(2728,5,8),(2340,5,9),(3207,5,10),(2492,5,11),(2786,5,12),(1614,6,6),(3338,6,7),(2522,6,8),(2953,6,9),(2109,6,10),(2771,6,11),(2392,6,12),(1725,7,7),(2556,7,8),(3023,7,9),(2137,7,10),(2777,7,11),(2434,7,12),(0x8ba88,7,52),(1362,8,8),(2747,8,9),(2656,8,10),(2715,8,11),(2631,8,12),(0x33a328,8,49),(1598,9,9),(2198,9,10),(2888,9,11),(2307,9,12),(0x95c9e,9,45),(1598,10,10),(2360,10,11),(2847,10,12),(1396,11,11),(2477,11,12),(1384,12,12),(41621,12,43),(0x27679,13,18),(0x1895c,13,29),(0x4d264,13,40),(14690,13,43),(0x49389,13,51),(70044,13,52),(0x7782d,13,55),(3356,14,43),(38297,15,52),(0x20cdf,16,52),(60212,17,49),(0x21d46,17,52),(259,18,39),(0x31f17,18,46),(0x73ec0,18,49),(0x49358,18,54),(68940,19,49),(0x2ce90,19,52),(54034,20,51),(0x79c39,23,46),(84033,24,45),(0x23335,28,46),(0x24365,29,29),(0xe5aa9,29,35),(8195,29,43),(84998,29,47),(0x5b58c,29,49),(0x97fd5,29,50),(0x81889,29,51),(0x2e575,29,52),(18633,31,45),(12628,31,46),(0x6ae3d,31,52),(96220,32,51),(3511,33,52),(0x96e86,34,34),(0x11c8b0,34,46),(0x665c9,34,54),(0x35f7ad,35,44),(31270,35,46),(0x2cd912,35,51),(11874,36,43),(0x1ab839,36,46),(0x2b17d,36,49),(0x2373f4,36,52),(0x10446a,36,54),(1179,37,43),(0x20bcf,37,52),(17169,39,40),(636,39,43),(4967,39,45),(15220,39,49),(50832,39,51),(10803,39,55),(4488,43,45),(6991,43,49),(29985,43,51),(14154,43,55),(0x85a88,45,48),(0x296e3,45,49),(0x11ba2c,45,54),(0x122b6a,45,55),(0xb92e9,46,47),(0x8d9b1,46,49),(0x8d427,46,50),(0xbb7a7,46,54),(0x455e9,47,54),(0x9a31b,49,49),(34541,49,55),(0x25a8ba,51,54),(0xc50a4,51,55),(43297,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(31750,![2,4,-3,2,3,2,-2,-2,-1,-3,3,-2,1]),(28,![24,40,-29,22,34,21,-19,-18,-9,-32,32,-20,13]),(66638,![0,0,0,0,3,-3,1,1,-3,-3,-3,4,4]),(885,![40,35,-22,30,3,24,-31,-34,8,-14,15,-3,10]),(81,![23,2,-1,27,39,-40,16,23,-19,-38,-23,-19,18])]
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
theorem conclusion : AffineWireTree.Solves t237 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N237

namespace W113Vega13.C04.N240
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t240.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x33b40,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,25266,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020131020904]⟩,⟨2,0x5d1bc,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020133020904]⟩,⟨2,0x1a48d,0x1110010200110,[.raw 2 0x15f7fd7 31 0x5536323232310a30642f282e042b02270196230e1912102c0d01c319012802]⟩,⟨2,0x316cd,0x110100200100,[.raw 2 0x35dffdf 23 0x136021e35373101270a210a1a16190a170a160a0d5013]⟩,⟨2,64351,0x110100201100,[.raw 2 0x35dff5f 28 0x136013501310603290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,7130,0x201101111000,[.raw 2 0x3f5d57f 8 0x131020904012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t240.length) := [(5944,0,0),(12002,0,1),(12144,0,2),(12193,0,3),(12245,0,4),(11843,0,5),(11939,0,6),(12066,0,7),(11901,0,8),(11787,0,9),(12047,0,10),(12031,0,11),(12189,0,12),(0x147cdf,0,49),(0x1da8c8,0,53),(6061,1,1),(12688,1,2),(11255,1,3),(11417,1,4),(12131,1,5),(12173,1,6),(12088,1,7),(12015,1,8),(11859,1,9),(12101,1,10),(12153,1,11),(12547,1,12),(6217,2,2),(11237,2,3),(11130,2,4),(12056,2,5),(12177,2,6),(12324,2,7),(12317,2,8),(12194,2,9),(12211,2,10),(12057,2,11),(11617,2,12),(6226,3,3),(12433,3,4),(12257,3,5),(12192,3,6),(12163,3,7),(12202,3,8),(12227,3,9),(12196,3,10),(12200,3,11),(12226,3,12),(0xd2647,3,45),(0x10d081,3,47),(0x50b8f,3,48),(0x2e17ce,3,54),(5981,4,4),(12445,4,5),(12490,4,6),(12798,4,7),(12228,4,8),(12002,4,9),(12020,4,10),(11942,4,11),(12198,4,12),(5828,5,5),(11730,5,6),(11502,5,7),(12062,5,8),(12433,5,9),(12412,5,10),(12374,5,11),(11667,5,12),(5837,6,6),(11407,6,7),(11934,6,8),(12312,6,9),(12120,6,10),(12204,6,11),(11864,6,12),(79295,6,46),(5305,7,7),(11637,7,8),(12694,7,9),(12269,7,10),(12591,7,11),(11923,7,12),(0x2d4fe3,7,51),(5866,8,8),(11944,8,9),(11860,8,10),(12046,8,11),(12297,8,12),(5553,9,9),(11412,9,10),(11386,9,11),(12684,9,12),(5609,10,10),(11380,10,11),(12494,10,12),(0x23c942,10,46),(0xd37bf,10,51),(5677,11,11),(12208,11,12),(5270,12,12),(97611,12,24),(0x3b61b,12,40),(0x196a9,12,43),(26328,12,48),(25456,13,43),(4978,13,51),(0x951c7,13,54),(12879,14,43),(0xa41b6,14,54),(0x3ef98,15,49),(0x6a2a6,15,53),(31861,16,43),(0x3f7cd,17,49),(68962,17,53),(2023,18,43),(3034,19,43),(1873,22,43),(13823,23,52),(0x2d589,24,49),(0x35feb,24,52),(67427,26,53),(0xb2800,27,53),(1633,28,43),(68833,29,31),(447,29,43),(0x2fc89,29,47),(0xa56f8,29,48),(0x7e31c,29,49),(0xd1592,29,51),(0xd3d97,29,54),(19854,31,39),(0x3ebff,31,52),(0x9885a,31,54),(7265,32,39),(0x58dc3,32,51),(0x5aafa,32,53),(9100,32,54),(0x53d09,33,49),(95323,33,53),(17513,35,39),(0x81321,35,46),(0xd6826,35,51),(25290,39,40),(50168,39,48),(0xb029d,40,46),(70409,40,47),(0x11ab14,40,51),(0x10b232,40,52),(2015,42,43),(3684,42,49),(11081,43,47),(712,43,51),(0x41e54,44,44),(0x58860,44,46),(0x32bb1,44,49),(0x88ce1,45,46),(0x1cf45,45,49),(0x866b4,45,50),(0xcc5ca,45,52),(0x144535,47,50),(0x1b613,47,54),(0xcc0c7,48,50),(0x7590f,48,51),(0x79894,48,52),(0x1381da,48,54),(0xc2021,49,53),(0x19199a,49,54),(0x2b25c3,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(239,![3,3,-7,0,15,4,-8,33,21,-36,-33,-40,28]),(34375,![2,-1,1,0,0,1,-1,-2,0,-2,-3,0,4]),(899,![14,7,-7,0,16,-11,-18,-40,-2,36,5,15,-16]),(98195,![0,1,-1,0,0,-1,0,1,1,1,2,0,-4]),(2744,![2,14,-12,0,-3,-10,-1,10,14,13,17,4,-40]),(390,![19,13,-16,0,-31,34,23,40,4,-15,-38,-37,-10])]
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
theorem conclusion : AffineWireTree.Solves t240 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N240

namespace W113Vega13.C04.N243
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t243
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t243.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x5a6cd4d26ef405b4de,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020131020904]⟩,⟨2,0x744d7c9507df3525b6,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x8237069129284e8ac8,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020133020904]⟩,⟨2,0x68cfde5e5ae1ebd4e,0x1000010101120,[.raw 2 0x1ff775f 24 0x138020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x6641ab14f588ed0f94,0x1001020111100,[.raw 2 0x1f7f55f 6 0x13002013302]⟩,⟨2,0x972c4c57cafb842e46,0x1000010201110,[.raw 2 0x1ff7f57 25 0x138020533232d05251e230a22021d1a1c0c1b0219080d4115]⟩,⟨2,0x3d9a4c2983e9228e4,0x111101010021,[.raw 2 0x355ddfd 24 0x329012702261e21661d0a1b141a0a160a12029813013802]⟩,⟨2,0x3a3b3d92b80cfbe21c,0x200101111000,[.raw 2 0x3fdd57f 8 0x13102012f020904]⟩,⟨2,0x2cc51199bfd4f76df8,0x2101001010011,[.raw 2 0x377ddf5 8 0x137020904013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t243.length) := [(0x1c4945a9f33786a590,0,28),(0x68a8830729f5ad240,0,39),(0x9484c9a5fe10df26f8,7,22),(0x16ad6ea57e72879c338,10,24),(0x1c8d3f174ab295b45c,13,25),(0x5f949dc0d41161ab6,13,40),(0xdbde405864b88c874e,13,48),(0x7503a08352b4b84a4a,13,51),(0x124e6d9c1926277a64,13,54),(0x2bf00edafcdddcca58,14,14),(0x106434a9f8d3518a64,14,49),(0x5b1d4b1c5868d0e92c,14,52),(0x426e02d82f281f0792,14,55),(0xf0ec49571905aab76,15,50),(0x3a5d7930afe74152b6,15,53),(0x40af26b010a7118284,15,56),(0x1c38b7d8e2facb8154,18,40),(0x81da2ee26eea1f876,18,45),(0x6abefd8cc16430a0be,18,47),(0x5cf629ab850f40c254,18,55),(0x9b1089130b6142d70e,20,48),(0x62a37319e17517edc0,21,51),(0x236369954f6c35645c,22,45),(0x102c8e0f5480ac9e9b6,22,51),(0x12a72daab9f36d2b9ce,23,50),(0x148e0384225ce3611c,23,53),(0x14b764f9b69283531c8,23,55),(0x457a40f49b37f5998,23,56),(0x14a51dc309c74d4c0a,24,50),(0x5674bee3a4abd7e24,25,25),(0x918722247c7e8769b4,25,46),(0x27b0f786bbf099cb7e,25,53),(0x40a56448ae87e4cf32,25,56),(0xaceb1d94b02be99b22,26,50),(0x7d57a9efff13385596,26,53),(0xa9c155c92cbed1a414,26,56),(0x1750c023e565710a98,27,51),(0x1fcf92bdb1b6eabd98,28,28),(0x13116731444b35e9378,28,35),(0x22e0e88520fe6a6310,28,40),(0x46599771ccc83c9da6,28,48),(0x14710149b40af2c31e6,28,49),(0xef17847d90b93c30e0,29,48),(0xadf0f428425aa385ce,29,51),(0xf190d6bd94aed2dfc,31,39),(0x6e1e8a5321a8cd2cb8,31,50),(0x735ab27a490da590be,31,51),(0x18d4e24e8e872f9b74,31,55),(0x5adf97f60a7860d13c,32,47),(0x7cc907a592bfa02644,33,47),(0x185d075d0f923a03ec,33,53),(0x4ca3b0d05dd7dee5da,34,40),(0x1833c00a49cd00a618,35,38),(0xfad15ff9cd7e804653,37,40),(0x1944fcac4dd88d83c6,37,43),(0xf3ab8068bbb9b1e3,39,40),(0x16378a42f3b3d86c4,39,43),(0x22d17122c75a7b08fa,39,45),(0xd7d9bcfdda220676b,39,48),(0xbc09f79c9e799e5d,39,51),(0x2ebfd7e6865451b24,40,41),(0x2dc9ac64a598e731f28,40,46),(0x7a7bc56b239c0e506,43,46),(0x44ca6aa8ad3a918c0,43,51),(0x2557d8d6697febff54,43,55),(0x1dda25ef52bbe029da,43,56),(0x181bf790227384c5b8b,44,47),(0x2e30a0d2fcf6cf0f024,44,55),(0xb18ee1fccb2edacb59,44,56),(0xd048655d4349a1f253,45,46),(0x6ab7db015bae29ea7e,45,50),(0x1598278ec77b5aa3c9,45,56),(0x46886934abb2b86c1,47,49),(0x553e69a955fde51d6c,47,50),(0xd3543197772495e4ad,47,56),(0x3504c358920ac3d9f43,48,50),(0x2b6f88b4f4f512b8ff4,48,55),(0xc3db3921e914baffb6,50,50),(0xdbff21ec4d17348ade,51,51),(0x48c3dd74298cf1e8c,54,54),(0x1d567c8c7165429c05,54,56),(0x835cbab3282b37f914,55,55),(0xda2ed5ebfb443eefda,55,56)]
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
theorem conclusion : AffineWireTree.Solves t243 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N243

namespace W113Vega13.C04.N245
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t245.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x90cca27f2610a336635134,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x57587a1f4d5c3c3609bacc,0x1000100111200,[.raw 2 0x1fdf57f 15 0x12c02193919381934012b0126190b]⟩,⟨2,0xced8dd31ea4d3d44991f4,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020131020904]⟩,⟨2,0x2205d53c0085304410eea0,0x200101111000,[.raw 2 0x3fdd57f 8 0x13102012f020904]⟩,⟨2,0x584f704839c50595e60600,0x100101112000,[.raw 2 0x37dd5ff 6 0x13102013502]⟩,⟨2,0x3fec167d01c4f4cdbfe6c0,0x210010001111,[.raw 2 0x3df7f55 15 0x1390201370131012d01250409020b]⟩,⟨2,0x1d05a8f9dcbe395717a2f0,0x2010110101100,[.raw 2 0x3dd775f 8 0x132020137020904]⟩,⟨2,0x35bb9e25ff72c261a11d78,0x1001010121100,[.raw 2 0x1f7775f 21 0x130020539053705330532052c0220061d02190f11]⟩,⟨2,0x1b3e69edc6680281d142d8,0x110101211000,[.raw 2 0x35ddd7f 14 0x131020a0401390134012d020908]⟩,⟨2,0x2cf30e097b26e22b7f9f90,0x1011010201110,[.raw 2 0x1d77f57 25 0x1935192e012b01273223320a320d0139013801340131012d0a]⟩,⟨2,0x1a169f7318ee2f50d9520,0x111101020001,[.raw 2 0x355dffd 29 0x1380237391936373237310a302d2e372c052b46231219060f1a0d7d19]⟩,⟨2,0x408a868848ad9f980f41c,0x111101010002,[.raw 2 0x355ddff 10 0x1380201390134012c06]⟩,⟨2,0x2ba44970d125ce278625b0,0x111201010001,[.raw 2 0x357ddfd 38 0x1380202933901c83702c53402933306a03201c83105d52e352b0327141f01a0121410089a19]⟩,⟨2,0x3631eed8155e94fc204d54,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020133020904]⟩,⟨2,0x37389945145312ce9f3cb0,0x100100211100,[.raw 2 0x37dfd5f 14 0x1390131012d0209080134020a04]⟩,⟨2,0x9d74fc099ab5f86c41beb4,0x2101001010011,[.raw 2 0x377ddf5 8 0x137020904013202]⟩,⟨2,0x14115d2bf9f621391eefe4,0x101001010211,[.raw 2 0x377ddf5 25 0x19393c380a37143419312330032b02190612060e3215013202]⟩,⟨2,0x2c9d95d8f1f07a09cdf9d0,0x110001020111,[.raw 2 0x35fdfd5 29 0x193932381937053619320530022b1e2308200619020d0a062d19012e02]⟩,⟨2,0x2503231bfb0514cf305d40,0x1001020111100,[.raw 2 0x1f7f55f 6 0x13002013302]⟩,⟨2,0xf1263e93a063cc3b38874,0x1000010100112,[.raw 2 0x1ff77d7 14 0x1390134012d0601380135013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t245.length) := [(0x17f682e985ea8399dcf480,13,14),(0x2acba165ad94349fce5ca8,13,31),(0xe78b2071a10a6cfae70,13,43),(0x3f9673b2840daf7158b3b8,13,51),(0x3f56d4d88b88cc29acecdc,13,55),(0x1db935aabd89574f97fcd0,14,14),(0x22185fd491aace0a60ec70,14,25),(0x18c966919ca72d4f0c890c,14,55),(0x306dcd4512bcc3eba14d8c,15,44),(0x1ded7d7cef68234210701c,15,45),(0xaad4f62cf8360b115ed484,15,50),(0x3cf3bb1324cabebc56f630,15,55),(0x4aaa7389006fb0be978c24,15,57),(0x99700ed1e8eb7265d48938,16,35),(0x7db0bef38f804bfcf5d884,16,57),(0x1bef1648a2d4d40dcbcf42,17,49),(0x230d9ee17613e4564d74b40,17,55),(0x25b3096648a85b8f37f68,18,43),(0xdda374d0a3343228373ebe,18,49),(0x1152c6234772f3d3230770,19,55),(0x2174e4a58f9d32cfbf04d8,20,22),(0x181116970e3c16a650c276c,20,50),(0x2e6bfaad46f4b4dd88227c,21,46),(0x3d0c2ca7690056d184b0d0,21,51),(0xf448ccf052f167153adc0,22,22),(0x2d501153748f7b5d65aae0,22,24),(0x58740ed54c9ec5f49d980,22,43),(0xdaff7f67e8f1a23358990,22,45),(0x7150c785c6f28b16270370,22,46),(0x5635d2c3112be9043a3d28,22,50),(0x7dbe6d59fa3183bc2d9f50,23,46),(0x2934401bdef7ae73b847f8,24,24),(0x53d1d2b52e14c21473eaa8,24,44),(0x67054d7264c53dfb2e880,25,39),(0xe82413b100d9117c96008,25,52),(0x783334879c02465c276fc0,25,53),(0x3d3d8aa1c5a1d035c56ac0,25,54),(0x1460d40a40186ec735048,26,45),(0x54caf0cc6509caf96b2d98,26,55),(0x5b15cec96b74d393380068,28,29),(0x298f1d3301edcc86936bb0,29,29),(0x6137379c4de02b8a7bb74,29,42),(0xc6bb9eac0f2750f2f84714,33,49),(0x190552cbad1ce34db1d3ea8,33,57),(0x2f47e0d0af69f8f37924c,35,41),(0x1d583a520491430228334,35,42),(0x1a80585b9ae101daba58c3,37,43),(0x62cf54fe53c49787564c,38,38),(0x13cf07dab359b9cc2052a,38,39),(0x303d8f7762b40ead76a2e,38,46),(0xfe541b6ac3f8cdf98b28d,38,49),(0x1fe139393820503a188c,38,50),(0x1e605b13db419dd957c692,39,40),(0x53ed369b9a6b0d2db630c,39,43),(0x723178f5e7dcdf329910e,39,49),(0x1aa3b4b3cad61edb206d56,39,51),(0x221eff01a89648565395c,39,54),(0x3292a50a24850046314476,39,56),(0xc7766c56aa57d19604112,39,57),(0x4f8448c53b590d52e02416,40,41),(0x5bf5f81616ac714361c4,41,43),(0x16a4603d6286bc79ff50ba,41,50),(0x54a553ec05c352618d976,41,52),(0x13645112b14104328d5654,41,55),(0xda2066c6369b0cddd3d8,42,43),(0x65c25e03ccb03244f4ec,42,54),(0x171773400ecb6b94f35848,42,57),(0x1a21efb6051061f76eeca9,43,45),(0x17920ba676244f5b503b42,43,47),(0x3fdec5a50d7b259f9e3d2,43,50),(0x13a6defd29d0f347fccc15,43,55),(0x1f078014fb812b4f80bc42,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t245 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N245

namespace W113Vega13.C04.N247
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t247
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t247.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3a6ae,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x25cef,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13a02012802]⟩,⟨2,38086,0x1211010000111,[.raw 2 0x1d77fd5 8 0x12f020904013102]⟩,⟨2,24843,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13502013102]⟩,⟨2,16848,0x1011010200111,[.raw 2 0x1d77fd5 21 0x1938192f012b012932220a18141614156411013102]⟩,⟨2,39574,0x1110010200110,[.raw 2 0x15f7fd7 25 0x323a1933192f192d022b012901261925642332226415012802]⟩,⟨2,32131,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020133020904]⟩,⟨2,0x529e9,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c02013a0138013406]⟩,⟨2,36562,0x200101111000,[.raw 2 0x3fdd57f 8 0x13102012f020904]⟩,⟨2,11651,0x100101112000,[.raw 2 0x37dd5ff 6 0x13102013502]⟩,⟨2,67755,0x2101001010011,[.raw 2 0x377ddf5 8 0x137020904013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t247.length) := [(4447,0,0),(9142,0,1),(8957,0,2),(8920,0,3),(9194,0,4),(8559,0,5),(8866,0,6),(8749,0,7),(8815,0,8),(8820,0,9),(8482,0,10),(8835,0,11),(9115,0,12),(4417,1,1),(9975,1,2),(8816,1,3),(7314,1,4),(10143,1,5),(8640,1,6),(9153,1,7),(9469,1,8),(8464,1,9),(10036,1,10),(8893,1,11),(8421,1,12),(4270,2,2),(7667,2,3),(9177,2,4),(7728,2,5),(9495,2,6),(9120,2,7),(8688,2,8),(9759,2,9),(7977,2,10),(9328,2,11),(9758,2,12),(90857,2,58),(4485,3,3),(10000,3,4),(8389,3,5),(8872,3,6),(9113,3,7),(9007,3,8),(9472,3,9),(8490,3,10),(9127,3,11),(9361,3,12),(0x136151,3,56),(4040,4,4),(10634,4,5),(8761,4,6),(9035,4,7),(9414,4,8),(8297,4,9),(10438,4,10),(8836,4,11),(8168,4,12),(3658,5,5),(8681,5,6),(8958,5,7),(8660,5,8),(9799,5,9),(7549,5,10),(9035,5,11),(9560,5,12),(4805,6,6),(8283,6,7),(8110,6,8),(9217,6,9),(9012,6,10),(9355,6,11),(8608,6,12),(4106,7,7),(8658,7,8),(9573,7,9),(9447,7,10),(9556,7,11),(8046,7,12),(0x1079df,7,50),(4517,8,8),(9192,8,9),(8747,8,10),(9080,8,11),(8799,8,12),(0x1fa82,8,43),(3697,9,9),(9146,9,10),(7652,9,11),(8869,9,12),(0x2d4f4,9,35),(3718,10,10),(8333,10,11),(9753,10,12),(0x4dccf2,10,34),(0x2b27d6,10,51),(3835,11,11),(9445,11,12),(4046,12,12),(0xb1e6e,12,40),(71501,12,43),(94135,13,53),(9977,16,43),(0x28974,18,40),(17015,18,43),(0x4cddd,18,49),(0x8acfd,22,31),(0x10280e,22,48),(1585,24,43),(0x89b75,24,50),(0x66bf1,24,51),(55944,24,55),(36389,25,53),(95882,26,58),(11218,27,43),(88259,27,58),(0x3125a,29,31),(0x79d10,29,34),(0x15a578,29,35),(0x7ee87,29,48),(78617,29,56),(0x1fd04,31,49),(15862,31,58),(0x95fa6,32,49),(0x820c9,32,51),(0x2865d,33,58),(0xeec55,34,35),(0x36b15,35,35),(99953,35,46),(0x20f0ef,35,52),(0x12eb7c,35,53),(0x145c8a,35,58),(0x19292,36,43),(0xe2b62,37,40),(54798,37,43),(0xcb703,40,45),(0x2801cf,40,46),(41712,40,47),(0x234f2,40,58),(1173,42,43),(12722,43,45),(11811,43,47),(91388,43,58),(0x1be15,44,49),(67703,45,51),(0x1724a7,46,50),(22297,46,54),(0xedac1,46,55),(0x17a8b5,47,49),(0xf8ea2,47,50),(0xa7492,47,52),(0x3498d,48,52),(0x1b9ba4,48,57),(0x1a281f,48,58),(0x3c546,49,49),(0x438cd,50,51),(0x48ccf,50,52),(0x20591,51,51),(0x14a12f,51,54),(0x135f2a,51,56),(0x8fcdc,51,57),(0xb1853,52,55),(0xaef1a,53,55),(0x749d3,53,56),(0xa50db,53,57),(0x1e7d9,54,54),(0x4c93b,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(8072,![4,-1,0,0,-2,-1,-3,-4,3,-2,-3,2,4]),(414,![40,-8,4,-2,-23,-7,-26,-37,28,-20,-29,20,40]),(717,![2,2,0,-2,0,-4,-16,-32,-11,37,18,40,-23]),(1505,![4,-16,14,-8,-10,-10,40,-10,-23,1,-7,7,7]),(738,![6,-26,30,18,-37,40,-3,-4,7,-22,35,-4,-22])]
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
theorem conclusion : AffineWireTree.Solves t247 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N247

namespace W113Vega13.C04.N249
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t249
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t249.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x19b8e0a467b072fd5c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020131020904]⟩,⟨2,0x340f295fe37e96284,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12f020139020304]⟩,⟨2,0x1acf4f3f0e6e92f78,0x2110010001111,[.raw 2 0x35f7f55 8 0x12f020304013902]⟩,⟨2,0xda89b694137ae5dc,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13502013102]⟩,⟨2,0xbecef6dd4f1a0e80,0x1011010001211,[.raw 2 0x1d77f75 15 0x13502193a1931192f012b0126190b]⟩,⟨2,0x753848e9647328584,0x2000100111100,[.raw 2 0x3fdf55f 12 0x12c02013b0138012f020308]⟩,⟨2,0x8054ea0b44708594c,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020133020904]⟩,⟨2,0xa8b36369fd0d78968,0x1001020111100,[.raw 2 0x1f7f55f 6 0x13002013302]⟩,⟨2,0x7a8bec4aaab650ee4,0x100101210001,[.raw 2 0x37dddfd 21 0x13a0131012f061935192e012b01273223320a320d]⟩,⟨2,0x1c494834b69e999f8,0x100101110200,[.raw 2 0x37dd5ff 15 0x193a1931192f012b0126190b013502]⟩,⟨2,0x93d600bcf403e2aa8,0x2101001010011,[.raw 2 0x377ddf5 8 0x137020904013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t249.length) := [(0xecf62e0a3c0ce5b50,3,25),(0x7d859b147dd49d288,10,43),(0x1709c3801acfdf00e0,10,46),(0x8a1439111217c11544,10,48),(0x5188ea25540683e750,13,35),(0x446ca285b47188618,13,51),(0x4361ea823a6f96698,14,49),(0x5a93c215f3791d514,15,51),(0x6dbe114fd6130548,17,49),(0x2413bb1bb9522d748,18,47),(0x87e33fb46b94537a0,18,49),(0xb5721cddbb6ed45e8,18,55),(0xa332a216ad7b50c28,19,49),(0x4294b1fe619585308,20,35),(0x1614ebc0b29153a078,20,53),(0x12f5237fe04ee3f330,21,49),(0x47708407f021560c48,22,34),(0x2926f4e50926f5a10,22,50),(0x215576b4ebe77b3f0c,22,51),(0x2178e64aaed03408c4,23,50),(0xd1c656a4f49ecf888,24,50),(0x4deb7f923aff7dbc7c,24,55),(0xcd0d4aafd261002f4,25,46),(0x28049bdfac912cc1a4,25,53),(0x4f07e515d98914184c,28,49),(0x599b9b166e98eda3c,28,51),(0x215cd9e7750b833d70,29,34),(0x149404d0255d3a1b50,29,35),(0x1eb13bbf812c8f48a0,29,40),(0x19c243b73cf06c44,29,43),(0x2a6bc07c3278d8fd24,29,48),(0x2ce34a1605b69fc85c,29,51),(0xb5eb839a700dcb18c,29,53),(0x2332668bc79e037804,29,56),(0x8bc47aeaba4f8830,30,53),(0x6ab4f0ce3f45a88a0,31,47),(0x186b48a971c4fa6a12,31,51),(0xcce42f4033de6f558,31,53),(0x24267dcecfdf4242bc,31,55),(0x1507ba9e9d1c0f4d74,31,59),(0x10cc4fe154dae99c0,32,34),(0x12aa2d92c42ef75a5c,32,49),(0xe61196ce3376982f4,32,51),(0x217a95d1289db31eb0,33,34),(0xb3cc0e6fabd688510,33,53),(0x21b17ba368b525b614,34,45),(0x10a798a1dc96c780e8,34,58),(0x300f0f347480e1bde8,35,46),(0x422c5d591c642db4,35,59),(0xf6067a8a194afee,38,43),(0x1978a54aa34adc22a,38,51),(0x162bcd95b769aa134,38,53),(0x75ffb762a1018170,39,43),(0x1c68d2a6acc9b4202,39,58),(0x1b7b495d15e4ed157,41,51),(0x21b2bc85c0765d96a,43,45),(0x2f91051f9540c427e,43,46),(0x704531e20ce3f1d38,43,49),(0x203e809c2578b1d28,43,50),(0x6fb7c3074c9173bc,43,55),(0x1a84e17ba93e44bcc,43,56),(0x226cba84dcfa122a,43,57),(0x1ce30768ab1f99de2,43,59),(0x181ebbb3152529beec,45,46),(0x28d1d83c3d28820a2c,46,46),(0x3313128625cad2a28e,46,50),(0xc7f9d4e3454fb99e2,46,58),(0x19244ecdf6d2b30506,47,47),(0x379d8152546a72f54e,47,50),(0x1914adb3736ce8986a,47,51),(0x37770db0e83b9887b8,47,55),(0x52c4d9660904cfbda4,47,59),(0x74b45b3ed2b8bc67d8,48,50),(0x31d79e5018bb9c86b6,48,59),(0x13fcd478095045ee7e,50,50),(0x46949cb989b5ac575e,50,51),(0x620059289e38620b,51,51),(0x4a9e29a45ef6713bec,52,55),(0x64da86da6ad2126910,55,55),(0x18152b162d2c60c062,56,59),(0x7f9225252d7ec899e0,58,59)]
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
theorem conclusion : AffineWireTree.Solves t249 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N249

namespace W113Vega13.C04.N250
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t250
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t250.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xaab36e28c371c377be4,0x1110010001112,[.raw 2 0x15f7f57 8 0x12f020304013a02]⟩,⟨2,0x69cce70898d79105abe,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020131020904]⟩,⟨2,0x176888123aebbc34011e,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12f020139020304]⟩,⟨2,0x1e4b6680c432f79d4b14,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020133020904]⟩,⟨2,0x1486e0072d7d7662c5f2,0x100101112000,[.raw 2 0x37dd5ff 6 0x13102013502]⟩,⟨2,0x3892c6f010df04c3d90,0x200101111000,[.raw 2 0x3fdd57f 8 0x13102012f020904]⟩,⟨2,0x14e2c87686409e9c45aa,0x1001010121100,[.raw 2 0x1f7775f 33 0x130024b3b5537553355324b31032b0a2206210220461d2219020f01960a02841b]⟩,⟨2,0x7fc31d141369d2508c,0x100101110200,[.raw 2 0x37dd5ff 15 0x193a1931192f012b0126190b013502]⟩,⟨2,0xbdf1d9cdbfac883c89c,0x100101210001,[.raw 2 0x37dddfd 21 0x13a0131012f061935192e012b01273223320a320d]⟩,⟨2,0x3a51a6fddd2529daae6,0x2010110101100,[.raw 2 0x3dd775f 8 0x132020137020904]⟩,⟨2,0x14ed0d38cae0fb1149de,0x2101001010011,[.raw 2 0x377ddf5 8 0x137020904013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t250.length) := [(0x531e664a35e50474b94,3,43),(0x892eb1ff9721449a0982,3,47),(0x134b0595775201f8feb48,3,59),(0x8243bc98682739d1b6c,7,13),(0x40abb4d99ba6fc7f0558,10,34),(0x75115e6c23f5ff70230c,10,46),(0x52ee841100cd11203720,10,59),(0x3f02dc4581c0e3bac46,13,48),(0x29423da67a8af4bc692c,13,53),(0xe8f81bd09f3bb06a3c0,13,54),(0x210ff75bbac585b2564,14,14),(0x48f25450a75fb7ebf5c,14,31),(0x299c9130552c1fd9ef22,14,49),(0xea3130761e09c8008f4,15,49),(0xda7f1477e6f00601b1c,15,53),(0xbf63f1959e7d1f244e,18,43),(0x1d454335e9c6fd8faee2,18,49),(0x38d8f0c5d6d7cfccf1f0,18,55),(0x6675446b5141ac42b650,22,34),(0x38d2937c4dc9046ef204,22,35),(0x249bcab79c7fa70e0942,22,46),(0x279926d3b4f77849667a,22,50),(0xf3d3e5366e479f17820,23,50),(0xfef8b58064d0e4bab38,25,35),(0x3d8750767ba0edf69754,28,51),(0xad6479110e6ff57f304,29,29),(0x6d2aac3d78aad1be81d0,29,34),(0x294743f619741209a3a4,29,35),(0x485cfaf149b4e21f99f2,29,51),(0x3fc35ca9d4d1a180f4,31,39),(0x1cd13c95063efd69cec0,31,51),(0x1be728000bb9034e1a4,32,49),(0x83b54ecb7dfdb4d5722,32,51),(0x30557a6bd7f76d555390,33,49),(0x41f519f0dc6a1ff70b0,34,34),(0x3c0b6a3b5d62f8d72b34,34,35),(0x2882add4422c6f95230,34,43),(0x1b7242a43e1d666ab8e2,34,59),(0x35f708ba454ae9a8a2a0,35,36),(0xa0667679b2cb0195490,35,45),(0x41065454fdd85ea33552,35,46),(0x9b362977ea89981140ca,35,51),(0xa1804e34043c844be9fc,35,59),(0x2ad2a8eb9482e3b1553,37,43),(0x3c6d952196541bfad64,38,48),(0x6932e102d742cb5d1f,38,54),(0x99c4a9d341614bef14,39,43),(0x20ff8a47bd495f149d0,39,48),(0x25566e9364e78f9e652,39,54),(0x357a3acbea98dbf5987,39,58),(0x3de883e7eaf559b405c,39,59),(0x9ae0655677bedb58b6e8,40,46),(0xba21906b58f25b6de6,42,49),(0x4c29c4fa6338ba3cba0,43,46),(0xb10f21b9af0a7d6dce,43,47),(0x927f62d354fd096a533,43,50),(0x2050d11ac7e67287429,43,52),(0x578aee51d87e9e6a2ee,43,53),(0x2a4ecd2b93d8763ae1d,43,55),(0x9baf38ae15385ee62ab1,44,55),(0x16e414b8d926920c116a,45,53),(0x2b0a525b9efd17b63488,46,46),(0x136fedec2f77e31447e59,46,50),(0xd39d8b03c21a2fd4b50,46,53),(0x301e4ded8bc95af56656,46,54),(0x2b25b753f4da4410cf29,46,58),(0x1a1bb69b2d7b37e73a76,46,59),(0x480c10adf67fc10b1ca7,47,47),(0x2f7fb395b258efc78fc4,47,50),(0xbeb5cd1d9b54704569a,47,55),(0x40a197a9947fde217f71,48,51),(0x32f4a2a147b303ec3952,48,55),(0x22c882244a0cf98370c0,49,55),(0x619f2581b3efb6989e21,50,50),(0x9b58b9955670286422b,50,52),(0xb85817a9782457b2c0d,51,53),(0x915c0dfe78cd3f1f4d82,52,54),(0x8c528b31924b3228f4e1,53,59),(0x8d5d738568bb73f1e11,55,55),(0x308633abb5000da61497,55,59),(0x3c71907d8eb554aa6b31,57,58)]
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
theorem conclusion : AffineWireTree.Solves t250 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N250

namespace W113Vega13.C04.N252
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t252
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t252.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x11aec4cd47d743e3d78,0x1110010000211,[.raw 2 0x15f7ff5 11 0x12f02012b192801261907]⟩,⟨2,0x84ae39c31d576949f4e,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x128acdd2d60dd48f84a,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020131020904]⟩,⟨2,0x2d034d9a2b061f79be0,0x1011010200111,[.raw 2 0x1d77fd5 32 0x4b374b3001962f4b2d032a02290196223c1d141a0a195a16501503f419013102]⟩,⟨2,0x77d2e366c9b744df20,0x1110010000121,[.raw 2 0x15f7fdd 24 0x12f0201c83801c831132b19280426501d1e1c6e1702ac11]⟩,⟨2,0xd2b7cd548064fe52720,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020133020904]⟩,⟨2,0x1f9d140e5cb68e05980,0x1110010200110,[.raw 2 0x15f7fd7 27 0x323819374b3101962f192d042b0229022619256423019615012802]⟩,⟨2,0x7270160cca5ded6ddd8,0x1001020111100,[.raw 2 0x1f7f55f 6 0x13002013302]⟩,⟨2,0x2f95188868eefa2ece0,0x200101111000,[.raw 2 0x3fdd57f 8 0x13102012f020904]⟩,⟨2,0x131417ac06e420ca468,0x100101211000,[.raw 2 0x37ddd7f 32 0x131024b374b3001962f4b2d032a02290196223c1d141a0a195a16501503f419]⟩,⟨2,0x14a0fbdc945e5db6048,0x1101211001,[.raw 2 0x3f5dd7d 27 0x12802323819374b3101962f192d042b0229022619256423019615]⟩,⟨2,0xa7036e2095fa9730,0x100101211001,[.raw 2 0x37ddd7d 34 0x131012f01280602ac3802ac3702ac2d0d2b0729012602ac230a16780e3c0d04f115]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t252.length) := [(0x7014c5cad5cd4ddf740,4,29),(0x7cf184b7bceb8b2a5880,4,56),(0xfb07e4ad47e4f9d1220,7,56),(0x13b22ab8dac18f39b910,10,48),(0x4113d05056c2c5d6b1a,13,51),(0x5c2c85c32f47361698,14,43),(0x42bc6a37baa5cda8c90,14,50),(0xb3bd2ad9ecc65aafe0,15,35),(0x646e460805732367d60,15,49),(0xd2f3bda4ca7a771dd90,16,35),(0x31e7d8deec213e7e618,16,49),(0x91df1849eb315ad3a00,17,49),(0x17b9d3cdce2653599d8,18,40),(0x23956c2494b90a3e20,18,43),(0x67f0215727dd5af5c78,18,44),(0x121b1d215443f77dd98,18,45),(0x69cc8a7275a947caa78,18,47),(0x6408843702e90a49868,18,49),(0x284cb03cbee1a3f3110,19,49),(0x1a558d242c50e3cca70,21,49),(0xae690b9214237f3f90,22,31),(0x2346a7fc66f1dba37bf8,22,47),(0x1009d7dfb245363b2550,22,49),(0x1014f5f3a92014857046,23,47),(0x1475f56bea5c5aa28e38,23,52),(0x9c94aa431cbedd94c0,23,53),(0xb046c836549d66cd20,24,35),(0x4368df73eb67e24cce0,25,40),(0x3883692706a16c863e8,25,45),(0x1201c6434e4f8e711d0,26,53),(0x135cf9bc75c2bef7cb60,26,56),(0x32f8cfd6f80af2c888,28,43),(0xbb781a3c1d8e28da378,28,55),(0x300b47998bf21ecffa40,29,34),(0x114c5f40eefae8325170,29,35),(0x207298047e9d5382c00,29,40),(0x36818e30a7515ee150,29,43),(0x7d2f3650b22fbdb8f06,29,51),(0xb9bfab7ed5dc5a8a718,29,54),(0x7dc2e7c6bb7a575c9c8,29,55),(0x347880d7d3434b2f370,31,50),(0x4a0051866da4d0e3468,31,52),(0x3b295ba8601721d4f70,31,53),(0x3ecf0df72383ab02db8,32,47),(0x349cc0bdcf8aab8a836,32,51),(0x26083e8dd3ff2665448,32,55),(0xa6194e5af60758c2b00,33,34),(0x8d3d5b071527264e73e,33,47),(0xe7e5ffc5fcf431861f8,33,49),(0x1033802c5efa0fd08a1a,33,51),(0xe06e92ed8bdc1682840,33,54),(0x1ba5b36f9539f4c1c58,33,56),(0x3958379e5ea9c048a0,35,41),(0x51672f055a487ac3a78,35,46),(0x81d10b531869365ba4,37,43),(0x263bf72d78640c79c8,39,43),(0x4538ac557247936c44,39,45),(0x1636343fbbd0b32e8678,40,46),(0x231311ced454bb4e3dc4,40,56),(0x8a2e9a5e8e83a37d0,42,43),(0xe930865431f9061d8,42,49),(0x697d3f9ebc7205a688,43,45),(0x3c4f11d760c4586a66b,43,47),(0x18c28988e085497f598,43,50),(0x564a2d897a2ab894e8,43,55),(0x3935690e0e224ca11ba4,44,44),(0x22497e26e741ddef8dc5,44,47),(0x11dbe8ed1a7b758826a0,44,48),(0x988bb562c82dc16a268,45,48),(0x3630772037eae6c3f760,45,54),(0x373ceb6c645492ab821,47,54),(0x20887082f51ed40e0fcc,48,50),(0x1bf271cd715bb014560c,48,56),(0x219a01f0a073a11ae024,50,50),(0x13631b2e5c410abadc24,50,52),(0x4588820ae640af436cb,51,54),(0x58586d9922c7652d3c44,51,55),(0x16c9698f92beb6b07f58,54,54),(0xffe3a9858b4fd97f3ec,55,56)]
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
theorem conclusion : AffineWireTree.Solves t252 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N252

namespace W113Vega13.C04.N254
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t254
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t254.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2a5ef,0x100100120100,[.raw 2 0x37df7df 14 0x1390133012d0223080136020a04]⟩,⟨2,29161,0x100100110200,[.raw 2 0x37df5ff 14 0x1390133012d0223080135020604]⟩,⟨2,0x26695,0x1210010000111,[.raw 2 0x1df7fd5 31 0x12f027d393234019631192e3228042701266423141d141c0a190a0d029319]⟩,⟨2,0x29304,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x20f09,0x1010210101100,[.raw 2 0x1df775f 21 0x132021e391933012b021f0c1d0c1902130a123c11]⟩,⟨2,23371,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x13202143914341431142f012b2823081d0a1c0a190a0b2d15]⟩,⟨2,41477,0x1000100120100,[.raw 2 0x1fdf7df 14 0x12d020139013601330223020a0a]⟩,⟨2,14705,0x1000100110200,[.raw 2 0x1fdf5ff 23 0x12d02053905370536053505311423041f021d040e0f13]⟩,⟨2,85460,0x1000200111100,[.raw 2 0x1fff55f 33 0x12c0246391e370f3546340196330a2e01270f25161d0a1c0e1b0a16100d01d71b]⟩,⟨2,35009,0x100101010201,[.raw 2 0x37dddfd 17 0x138021935192e012b01273223320a320d]⟩,⟨2,13260,0x200101111000,[.raw 2 0x3fdd57f 29 0x131023c3905370f344b2f052d012a0a250a22061d1616080e100d7d19]⟩,⟨2,91580,0x110101211000,[.raw 2 0x35ddd7f 37 0x131020a040293390196387d3704a63402932f7d2d062b012a02ac223c190a18781605d519]⟩,⟨2,31465,0x101201010011,[.raw 2 0x377ddf5 21 0x1e391933012b021f0c1d0c1902130a123c11013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t254.length) := [(8721,0,0),(18441,0,1),(18637,0,2),(17859,0,3),(17476,0,4),(17652,0,5),(17886,0,6),(17765,0,7),(17694,0,8),(17789,0,9),(17746,0,10),(17764,0,11),(17721,0,12),(0xeea24,0,51),(8819,1,1),(18032,1,2),(17862,1,3),(17595,1,4),(17589,1,5),(18499,1,6),(17576,1,7),(17669,1,8),(18494,1,9),(17669,1,10),(17935,1,11),(17880,1,12),(8728,2,2),(17440,2,3),(18471,2,4),(17974,2,5),(17411,2,6),(17766,2,7),(17898,2,8),(17802,2,9),(17825,2,10),(17769,2,11),(17842,2,12),(9826,3,3),(17397,3,4),(17360,3,5),(18973,3,6),(17400,3,7),(17570,3,8),(19140,3,9),(18029,3,10),(18015,3,11),(17858,3,12),(0xdd5a4,3,29),(33233,3,39),(0x11ec14,3,46),(0x450aa,3,47),(8745,4,4),(17976,4,5),(17952,4,6),(18141,4,7),(17954,4,8),(17583,4,9),(17814,4,10),(17954,4,11),(17955,4,12),(9083,5,5),(17591,5,6),(18156,5,7),(18088,5,8),(17377,5,9),(17886,5,10),(17910,5,11),(17942,5,12),(9024,6,6),(17545,6,7),(17723,6,8),(18409,6,9),(18056,6,10),(17826,6,11),(17755,6,12),(9091,7,7),(18112,7,8),(17384,7,9),(17913,7,10),(17927,7,11),(17966,7,12),(0x9691a,7,45),(9018,8,8),(17549,8,9),(17916,8,10),(17928,8,11),(17952,8,12),(9337,9,9),(17913,9,10),(17807,9,11),(17696,9,12),(0x2f02ac,9,49),(8954,10,10),(17956,10,11),(17911,10,12),(0x6a5134,10,51),(72593,10,55),(0x330f4c,10,57),(8944,11,11),(17875,11,12),(8958,12,12),(1948,13,43),(3001,14,43),(12867,15,43),(12042,16,43),(0x20735,18,49),(10435,19,43),(0x4778b,25,51),(285,26,43),(4676,28,43),(0x47ecf,28,49),(0xc1139,29,35),(0x6e447,29,40),(2648,29,49),(44674,29,51),(59393,29,54),(0x4b03e,29,55),(0x4f887,29,57),(3014,30,43),(74666,31,49),(14829,32,51),(0x4c4b7,33,49),(53529,33,51),(0x142363,34,35),(0x12c222,34,40),(43230,34,43),(0x1ff9dd,34,54),(0x2780fc,35,50),(0x46c63,35,52),(7488,39,40),(976,39,43),(36874,39,55),(43098,39,56),(0xf155c,40,46),(0x25c4b,40,47),(0x58ba7,40,51),(2512,42,43),(44196,43,57),(0x5408c,44,49),(41143,44,52),(0x70a58,45,45),(0x3bb96,45,51),(0x115195,45,52),(0x5a30a,45,56),(0x61705,45,57),(0x62c92,46,50),(0x5c894,46,53),(0x2b5cb,46,54),(0x19f545,47,50),(0x1c00a,47,53),(0xc0270,47,54),(0x7fbbd,47,56),(0x1217d4,47,57),(0x11a416,48,50),(0x39ad4,49,50),(34582,49,53),(0x578c3,49,56),(0xb5adc,50,50),(0x6cf81,50,55),(0x599df,50,57),(0x84dfd,51,51),(0x509c7,51,55),(0xcb545,52,53),(0x63712,52,54),(0x21286,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(153,![14,40,-36,16,37,4,-39,-5,1,-8,10,-10,-6]),(59149,![4,0,0,1,-2,0,-2,-1,1,0,-4,2,2]),(1451,![8,-13,8,-15,-1,4,-24,-21,5,31,17,19,-40]),(592,![2,14,-4,40,-11,-16,21,-16,-11,29,1,-1,-4])]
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
theorem conclusion : AffineWireTree.Solves t254 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N254

namespace W113Vega13.C04.N256
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t256.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x88a61809bc5c9d8900f9c,0x1000210101100,[.raw 2 0x1ff775f 24 0x13a020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x2e3f2a20b3d812c55b98e,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13a02482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117]⟩,⟨2,0x1796aac0f72ce18d4dba,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020131020904]⟩,⟨2,0xbb51468669a58fc34d58,0x1110010000211,[.raw 2 0x15f7ff5 11 0x12f02012b192801261907]⟩,⟨2,0xb36631e9b58a8d42d56c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x160826c4f8ecc3f41d284,0x1000200110100,[.raw 2 0x1fff5df 12 0x12d02013501330131020908]⟩,⟨2,0xd4663bdc5c2b3dd8bf9a,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020133020904]⟩,⟨2,0x1ab06c909a46b09668836,0x1011010001211,[.raw 2 0x1d77f75 24 0x13502643819374b31192d042b0229022619256423019613]⟩,⟨2,0x5cf3fe993390a952246,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13502013102]⟩,⟨2,0x17f268c651ce000e98348,0x1011210000111,[.raw 2 0x1d77fd5 27 0xf3a05373c351933052f1e2d012a121d02190a18020e4117013102]⟩,⟨2,0x13a45ee8492943c69c9c0,0x1000100210100,[.raw 2 0x1fdfddf 14 0x12d02013501330131022302090a]⟩,⟨2,0x8404c616ef5039a0b2dc,0x111001010211,[.raw 2 0x357ddf5 27 0xa3805350a30012b0a230420061d061c0216040e060d1e17013a02]⟩,⟨2,0x133bb87f4ecf71c9d0dba,0x111001210011,[.raw 2 0x357ddf5 31 0x482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117013a02]⟩,⟨2,0x15209f9ab4341c5a566b6,0x1001020111100,[.raw 2 0x1f7f55f 6 0x13002013302]⟩,⟨2,0xf268fd87d0f5349546c,0x100201111000,[.raw 2 0x37fd57f 27 0x131020f3a05373c351933052f1e2d012a121d02190a18020e4117]⟩,⟨2,0x9025bb8fd64bce7a1542,0x100101110200,[.raw 2 0x37dd5ff 24 0x643819374b31192d042b0229022619256423019613013502]⟩,⟨2,0x12f88f6b3f616a8c7a984,0x100101211000,[.raw 2 0x37ddd7f 40 0x13102643801af3702933002de2f01af2d042b072a0c2902de22018c1d1e1902ca1601b4150ac61b]⟩,⟨2,0x11fb4c6516bbb25a97fe8,0x100101110020,[.raw 2 0x37dd5ff 11 0x1931012b01291907013502]⟩,⟨2,0x1b950e237c77cd78c19a,0x100101010201,[.raw 2 0x37dddfd 17 0x138021935192e012b01273223320a320d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t256.length) := [(0x4024e5f126a9d5b9bf0e,3,38),(0x3072cb95c9a34c443da20,13,14),(0x1bee8b4b35aa3fd5e058,13,43),(0x1ff8fb38b5fa10b65b824,13,54),(0x26d553d022b49c1b5af24,13,56),(0x11c2219f1f5b7df348dde,14,54),(0x2e6bb887cdf396289240,15,44),(0xf997bc2ce5ecbd8fc0a4,15,47),(0x213c733465232971ae74,15,53),(0xa85dae86058466f45206,15,58),(0xa366d8ba8dc84afb32c,16,22),(0x2bcc6ac30f87f8f2757f8,16,35),(0x1827c30c3c755a86f7336,16,56),(0xd73c9a3fd1b0e4d504d0,17,54),(0xdce638c5f76fc05773b4,18,18),(0x4a06b669219fa8b726c0,18,26),(0x411b50be87c5526d7602,18,43),(0xbe50f704fc40009452238,20,35),(0x330b053425514f2e6a7e6,20,55),(0xf997bc2ce5ecbd8fc0a4,21,47),(0xbabb7d21561c7f9e0ac8,22,22),(0x4a92cba43e9a995d441e8,22,26),(0x37e67e29b99db3d502e1c,22,31),(0x193717d4559bd55b9dd24,22,47),(0x1d361b9639b9043c9d48,23,43),(0x20325dfc0b6640e95fd0,26,26),(0x1e9fb7017961febe5b5cc,26,44),(0x29b57fb5fa7151cc505c0,26,49),(0x1f35eb431c768c40992ae,26,54),(0xc8564bb8e1d95ea4260e8,28,29),(0x803411318171bafdc72c,28,51),(0x48883226957cb0584e4f0,29,29),(0x230e2e742a4a0838cee7c,29,40),(0x158cc01d01e3647eaceee,29,43),(0x3a52b6eb24849de4b2c14,29,49),(0x55e7251d764c1e46b7650,29,51),(0x8efe30d6f4485e86bdd06,29,55),(0x151a1c370077a9d58e520,30,53),(0x6449391fbb1be4983084,30,55),(0xef2aabe80cb247a21df4,31,31),(0x21c415656acb7f466f3b8,31,32),(0x247dbb9a2a30df45a5b0,31,43),(0xa8d0e1b803bd4eac7290,31,57),(0x1866059e6c82a6b3f5a58,32,32),(0x172490e89900ab499e2b5c,33,35),(0x3538b35fe0e1894dd7e,33,43),(0x57b5f5d54d21b9772dd5c,33,47),(0xbf71e9a67cf753d1bc18c,33,49),(0xf395fe40b1a4fb46f8f0,33,56),(0x259fa38de639484900724,35,38),(0x31bfd3d1262250db9a96,35,39),(0x462b6755082b9cbab8c64,35,41),(0x4e64ba3bef88bb4e8c,38,43),(0x14f06c50048ebcdfec301,38,49),(0x93ecb69aa1a3e45a1189,38,54),(0x17b41b2f71429069782c1,38,58),(0x134f3dea556ca429c24d,39,43),(0x2cc47816384d96226b31,39,55),(0xa5698c29886968a919ff,39,56),(0xa4a2a499c2fd33f6ab89,40,41),(0x678863d2b46708eb619,41,43),(0x83a4cffc87db2a763a54,41,49),(0x26dbdc567ebbf703e0ff,41,56),(0xc40ec54ca0fbe08bad37,41,58),(0x1913da0da4f6fd210b71,42,49),(0xc2d780002c497860c15c,42,53),(0xf0b35f721692cd6a6b1,42,58),(0xb7d41d5a0b9c5e39166a,43,45),(0x1545f16a19aa1e8e5ed9,43,51),(0x5450f3244a5b0c10064e,43,56),(0x2fe6b1930ae92c758df54,45,45),(0xc60d078e55ce8671efb7f,51,55),(0x31b3b7541f545b13f3354,56,57)]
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
theorem conclusion : AffineWireTree.Solves t256 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N256

namespace W113Vega13.C04.N257
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t257
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t257.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x384783ce57a7f63814da70,0x1020110101100,[.raw 2 0x1fd775f 6 0x13202013a02]⟩,⟨2,0x225db7bc76726eb8cd00434,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x19501ab30481620864e31bc,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020131020904]⟩,⟨2,0x3c61199e394232de73410,0x1000110120100,[.raw 2 0x1fd77df 12 0x12d020704013a0135013106]⟩,⟨2,0x6e08db27a7e1d41b480150,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013a02]⟩,⟨2,0x2124f86abdfbd3c2bb4a2b8,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013a020704]⟩,⟨2,0x43f1e87e141f6257ba4bfc,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020133020904]⟩,⟨2,0x8325e98a19e2cd50037ba4,0x1001010121100,[.raw 2 0x1f7775f 10 0x13002013a0133012c06]⟩,⟨2,0x8da219a57179991f634c4,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x417a1b98896e6a5df85280,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907012f02]⟩,⟨2,0x277f2a240cc52d34e86a8e,0x100201111000,[.raw 2 0x37fd57f 12 0x1310201350133012d020908]⟩,⟨2,0x12f75624427625f7fc3e786,0x100101211000,[.raw 2 0x37ddd7f 26 0x131024b3a4b374b2f4b2d032a0229141a0a193c161415029315]⟩,⟨2,0x1e77ec832b19a0034c2d20,0x100101112000,[.raw 2 0x37dd5ff 6 0x13102013502]⟩,⟨2,0x6929e24263f053071cb48c,0x110100120100,[.raw 2 0x35df7df 14 0x13a01370131012f012d0a013602]⟩,⟨2,0x41f315e490c7829fd629b0,0x110101020011,[.raw 2 0x35ddff5 10 0x13a0133012c06013002]⟩,⟨2,0xe2c7f679133b5ce2da2e08,0x121001010011,[.raw 2 0x377ddf5 6 0x13a02013202]⟩,⟨2,0x69cf3761c688bc1cf36340,0x111001021011,[.raw 2 0x357df75 12 0x13a0135013106012d020704]⟩,⟨2,0x461ca1f3f638ea90644180,0x1001011021011,[.raw 2 0x1f75f75 14 0x13602013a01370131012f012d0a]⟩,⟨2,0x11ee1c34425c7fa74dd620,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x13a0134012c0601370131012f06]⟩,⟨2,0xe1718b8ce6abe9029ca60,0x100101010201,[.raw 2 0x37dddfd 17 0x138021935192e012b01273223320a320d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t257.length) := [(0x147fbf350be301045f16f4,13,51),(0xb570464dabe394ac9c11f4,13,52),(0x16a6927e31fc9473982e80,13,53),(0x9277aded9c52a67107d814,14,54),(0x1b45ad9661a8ca8d6d2f91c,15,49),(0x25817453d990179b51a5910,16,40),(0x245c63eb2165a8ebebb050,16,43),(0x1901ad47a60cfc8d2883170,16,53),(0x1e336f89844f6d0025036,17,43),(0x23f452cf6e6d7fa2c4c8a8,18,35),(0x1e4a5db1775bc449c58098,18,43),(0x2d1dde84c07471a54856544,19,49),(0x492dc16023590b520b4cb58,20,35),(0x19d3aae1edd3c82151e37da,20,49),(0x39cbc47a599ce3516cf510,20,55),(0x9b32c582996c5b8d01d60,22,22),(0x450886809e0e71faed78e0,22,29),(0x79603673835b3501d817720,22,34),(0x17f90ca130aef6e51f45710,22,51),(0xcdb0484259cd4fb43b53c4,24,57),(0x29d37b124a92faf01a94d64,25,46),(0x3722d1decb988a6917d2090,26,53),(0x6b321c35168badf46a70808,28,49),(0x50d6490b43798a700f82428,29,34),(0x60776ab0e69e422d7865cb0,29,40),(0x28719a399998727deebd3c,29,43),(0x172ce5fa7e47ce22ed952f4,29,51),(0x505372fac43ebe16e25e300,29,55),(0x5b81d63e3520ea8ff6c47a8,29,58),(0x3dbd5cd89b7ed06e2989a50,31,46),(0x3549fe8233c169a896e0e3c,31,47),(0x228ee88816e250ddda0f400,31,50),(0x1934b975f07c468ee2d1b18,31,57),(0x91ba62769205edd13f5d0,33,43),(0x200aafb02c1213af26c7f18,33,47),(0x4563b34157d595cff9256f0,33,49),(0xeb01e4f550f07e6ef4cb94,34,40),(0x1933707e2878e03186872c0,34,57),(0x4d0d8cb3aacebe5906562c,35,44),(0x388901397452fef931c17,38,43),(0xbf56ebf67ec153f16c96b,38,49),(0x8f6e3ac84020fcaeceefc,39,43),(0x369f40f0fbfc8b81941562,39,55),(0x725a8defd31cd04bd75068,39,56),(0x7f043517a9c3ed68d996042,40,46),(0x741e568d7010183847585,41,49),(0x5ed176299852e1debc3c9a,41,53),(0x1199a8bcc0f9e5f2f136b,42,43),(0x6d0b9b3f891613edf4431,42,49),(0x1d27888fa109be0afcf074,42,57),(0x352d27d4220f516f7e4edd,43,44),(0x5ce25ef8081263eec82d2,43,47),(0x2b37ca3ee25715b7a4c253,43,50),(0x1f817c0c1e4858825fd5bf,43,53),(0x39e0dd6376e05773ad8f68,43,56),(0xea9b78b4a659b73fb9a5866,44,47),(0x877059285f9b900985694ea,45,48),(0xbd5333ec602999a3f05bd54,45,52),(0x7267eec81a88ac9bb97b2a6,45,56),(0x1bfa703f50372ee781520b4,47,50),(0x604520a74eaef67bf936624,48,50),(0x18c0d37eeaf7cff88a604e4,50,50),(0xca951208a164d9547ca6c22,50,55),(0x474186c90bb5a1d1e5721bc,50,56),(0x22f2b5ebc05d0e29ab80b1c,51,51),(0x122247b6bf5b76aade0aab2,51,55),(0x3bbf4572d90c6ecf6a28690,51,57),(0x72a3fc1ca28099c7ac29de6,51,58),(0x6b97378a3357e3a0a3c1e72,52,54),(0x31b5f605195030eb4766440,52,57),(0x1591a841113aa158baaf6f0,54,54),(0x13f400ea214cc295dd070f8,55,57)]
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
theorem conclusion : AffineWireTree.Solves t257 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N257

namespace W113Vega13.C04.N259
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t259
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t259.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,69388,0x110010000112,[.raw 2 0x35f7fd7 8 0x136020128020c04]⟩,⟨2,88207,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,9288,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020131020904]⟩,⟨2,0x1ce59,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d02013602090206020308]⟩,⟨2,16231,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201360209020606]⟩,⟨2,0x2c4ae,0x1010110201100,[.raw 2 0x1dd7f5f 30 0x1320201963664347d317d30062b012701fa23641d0a1c14193c12029317]⟩,⟨2,17138,0x1000200110100,[.raw 2 0x1fff5df 10 0x12d0201330209020306]⟩,⟨2,0x2182a,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020133020904]⟩,⟨2,0x2b55a,0x1110010200110,[.raw 2 0x15f7fd7 19 0x1935322f192e012b01273223320a320f012802]⟩,⟨2,0x1e9ef,0x100101210000,[.raw 2 0x37dddff 25 0x13502012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,5848,0x100101211000,[.raw 2 0x37ddd7f 26 0x1310232361930322d022a02290126141d0a1a3c16141501c815]⟩,⟨2,53939,0x200101110000,[.raw 2 0x3fdd5ff 10 0x13502012f0209020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t259.length) := [(7021,0,0),(14782,0,1),(14943,0,2),(15019,0,3),(15369,0,4),(14601,0,5),(15541,0,6),(14913,0,7),(14701,0,8),(14968,0,9),(15903,0,10),(15668,0,11),(15712,0,12),(7344,1,1),(15153,1,2),(15237,1,3),(15263,1,4),(15011,1,5),(14509,1,6),(14995,1,7),(15143,1,8),(15084,1,9),(15257,1,10),(14896,1,11),(14928,1,12),(7507,2,2),(15134,2,3),(14895,2,4),(15071,2,5),(14957,2,6),(15415,2,7),(14918,2,8),(14819,2,9),(14766,2,10),(14696,2,11),(14931,2,12),(7456,3,3),(14869,3,4),(14969,3,5),(14981,3,6),(14917,3,7),(14948,3,8),(14977,3,9),(14918,3,10),(14980,3,11),(14991,3,12),(0x8d0b6,3,20),(27982,3,24),(0x1a7f8,3,27),(34492,3,38),(0xa3119,3,44),(7318,4,4),(15142,4,5),(15302,4,6),(15075,4,7),(14771,4,8),(14953,4,9),(14310,4,10),(15107,4,11),(15012,4,12),(7372,5,5),(15083,5,6),(14816,5,7),(14939,5,8),(15066,5,9),(15536,5,10),(15286,5,11),(15239,5,12),(7059,6,6),(14293,6,7),(15668,6,8),(15501,6,9),(15290,6,10),(15015,6,11),(14446,6,12),(7129,7,7),(15234,7,8),(15409,7,9),(15402,7,10),(15298,7,11),(14897,7,12),(7176,8,8),(14900,8,9),(14632,8,10),(15577,8,11),(15677,8,12),(7349,9,9),(14935,9,10),(14764,9,11),(15072,9,12),(6728,10,10),(14899,10,11),(14991,10,12),(45463,10,29),(0x19417,10,39),(0x47d246,10,46),(0x22a994,10,50),(0x11e053,10,51),(0x6707b6,10,54),(7028,11,11),(14273,11,12),(0x219002,11,49),(7140,12,12),(0x74b79,12,13),(0xc4823,12,35),(81253,12,43),(669,13,13),(14859,13,43),(57825,13,52),(40437,13,53),(0x1da32,14,35),(10207,14,43),(14004,15,43),(31454,16,43),(90565,16,49),(0x1cbe5,16,54),(3484,18,43),(73495,18,53),(3433,19,43),(4963,20,43),(96282,20,54),(0x2a255,22,46),(0x3b0c7,24,35),(4435,24,43),(0x5be1e,25,46),(4092,27,43),(80416,28,29),(56347,29,29),(70382,29,30),(43735,29,32),(8518,29,38),(11705,29,39),(0x4195a,29,40),(12629,29,43),(0x724cd,29,46),(0x36530,29,49),(0x30235,29,53),(0xc2f26,29,54),(0x11d6ef,34,48),(0x25c904,35,36),(0x7892e,35,45),(21335,35,47),(0x2376c,37,49),(39754,38,50),(18639,39,40),(12033,39,48),(35409,39,49),(74691,39,54),(52215,40,46),(0xb9fae,40,50),(0xe846a,40,51),(1846,42,43),(3146,43,47),(0xa8f0c,44,46),(0x557d7,45,49),(77691,45,53),(77981,46,49),(0x37ba5,46,50),(24140,46,51),(0x5d386,47,49),(0x7c226,48,51),(0x6abac,48,52),(0x74630,50,54),(0x315bf,51,54),(0x39836,53,53),(0xb0d0b,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(815,![15,-7,5,0,-15,6,-25,-28,-11,28,-29,40,12]),(0x20d74,![2,1,-1,0,4,0,-2,-1,-2,-3,-1,0,2]),(1200,![40,0,-8,0,-9,18,-14,7,17,-1,-28,-30,-28]),(471,![2,13,-12,0,-22,9,39,31,-30,-15,-40,6,23])]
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
theorem conclusion : AffineWireTree.Solves t259 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N259

namespace W113Vega13.C04.N261
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t261
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t261.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x6641d,0x1000210101100,[.raw 2 0x1ff775f 24 0x137020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x1ac3a,0x1000200110100,[.raw 2 0x1fff5df 10 0x12d0201330209020306]⟩,⟨2,43576,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020133020904]⟩,⟨2,923,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,62645,0x1110010200110,[.raw 2 0x15f7fd7 19 0x1935322f192e012b01273223320a320f012802]⟩,⟨2,6417,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13702482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,12678,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13602012f02]⟩,⟨2,0x1fafc,0x1211010000111,[.raw 2 0x1d77fd5 8 0x12f020904013102]⟩,⟨2,35690,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013502]⟩,⟨2,19954,0x100101210000,[.raw 2 0x37dddff 25 0x13502012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,81918,0x200101111000,[.raw 2 0x3fdd57f 8 0x13102012f020904]⟩,⟨2,57294,0x1001020111100,[.raw 2 0x1f7f55f 6 0x13002013302]⟩,⟨2,20646,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t261.length) := [(14250,0,0),(28038,0,1),(27693,0,2),(28078,0,3),(28385,0,4),(28236,0,5),(28072,0,6),(28298,0,7),(28211,0,8),(28300,0,9),(28014,0,10),(28486,0,11),(28472,0,12),(18768,0,39),(13900,1,1),(28761,1,2),(28888,1,3),(27967,1,4),(28152,1,5),(27804,1,6),(28250,1,7),(28087,1,8),(28044,1,9),(28076,1,10),(28118,1,11),(28160,1,12),(14893,2,2),(28597,2,3),(27616,2,4),(27795,2,5),(28000,2,6),(27871,2,7),(27755,2,8),(27727,2,9),(27861,2,10),(27763,2,11),(28091,2,12),(13931,3,3),(28094,3,4),(28065,3,5),(28107,3,6),(28033,3,7),(28093,3,8),(28056,3,9),(28068,3,10),(28054,3,11),(28006,3,12),(0x365b2,3,15),(0xc0d04,3,26),(0xc1f9d,3,31),(69019,3,33),(0x14e2d6,3,45),(0x189912,3,47),(0x22d2c3,3,48),(0x879c2,3,53),(14199,4,4),(28326,4,5),(28126,4,6),(28347,4,7),(28360,4,8),(28343,4,9),(28297,4,10),(28469,4,11),(28219,4,12),(14191,5,5),(28068,5,6),(28360,5,7),(28411,5,8),(28349,5,9),(28506,5,10),(28249,5,11),(27891,5,12),(14923,6,6),(27844,6,7),(28156,6,8),(28176,6,9),(28212,6,10),(27873,6,11),(29144,6,12),(14198,7,7),(28353,7,8),(28338,7,9),(28414,7,10),(28266,7,11),(27874,7,12),(14227,8,8),(28310,8,9),(28527,8,10),(28239,8,11),(27882,8,12),(14190,9,9),(28320,9,10),(28292,9,11),(28214,9,12),(14433,10,10),(27948,10,11),(27610,10,12),(0xcdf9c,10,31),(0x5def9,10,34),(14255,11,11),(28242,11,12),(36888,11,43),(14656,12,12),(0x4d851,12,47),(0x261827,13,35),(0x99b11,13,47),(0x5ce46,13,48),(0x18e53e,13,55),(0x3c26d,14,35),(10949,14,43),(0x1e327,14,47),(0x51f5a,14,55),(2912,15,43),(16866,16,43),(2278,18,43),(7223,19,43),(9287,22,22),(0xcffca,22,34),(0x279af,22,40),(79094,22,48),(0x33b7e,22,51),(53424,25,55),(0xb2132,28,34),(7232,28,43),(0x71651,28,49),(0x75ded,28,51),(98737,28,53),(0xa0d6a,29,35),(0x1cffd,29,40),(11286,30,43),(16976,31,31),(0x46c0d,31,35),(0x619e7,31,50),(0x20dd1,31,51),(0x44351,32,34),(0x291ea,32,35),(0x2e465,32,49),(16979,32,51),(38068,35,43),(0x1de40b,35,44),(0x33e4f,35,45),(0x1299bb,35,47),(0x18814a,35,49),(0x1ca707,35,50),(0x380217,35,55),(7775,39,40),(13043,39,48),(0xc75c4,40,52),(0x51ff7,40,54),(713,41,43),(467,42,43),(25506,43,51),(11418,43,53),(0xff8a8,44,44),(0x4c27d,45,55),(2887,46,48),(0x28bc4,47,52),(0xaa4f0,47,54),(0x10d849,47,55),(0x111bba,48,50),(0x115988,48,52),(0x1913b,48,54),(0x21a0c,48,55),(52959,49,55),(0xadb25,53,55),(0x3c36e8,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(593,![1,-4,7,0,-5,-11,40,-14,-11,-4,-15,-5,37]),(36713,![0,1,0,0,3,-1,-2,1,-1,1,1,-4,2]),(340,![24,4,-7,0,10,-8,-33,0,-11,1,-40,28,19])]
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
theorem conclusion : AffineWireTree.Solves t261 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N261

namespace W113Vega13.C04.N262
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t262.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,91515,0x1110010200110,[.raw 2 0x15f7fd7 21 0x193719351932322f192e012b012732233211012802]⟩,⟨2,11990,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12f020131020904]⟩,⟨2,18853,0x1210010001111,[.raw 2 0x1df7f55 10 0x12f0203040135020904]⟩,⟨2,0x2aa19,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,51208,0x2110010000111,[.raw 2 0x35f7fd5 6 0x12f02013602]⟩,⟨2,24456,0x1000100120100,[.raw 2 0x1fdf7df 12 0x12d02013701330130020308]⟩,⟨2,0x1f0be,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201370133013006]⟩,⟨2,73474,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020133020904]⟩,⟨2,32855,0x1000110120100,[.raw 2 0x1fd77df 12 0x1330130012d060137020304]⟩,⟨2,0x1a427,0x1000110121100,[.raw 2 0x1fd775f 10 0x1330130012c06013702]⟩,⟨2,57509,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13602012f02]⟩,⟨2,65766,0x1001010121100,[.raw 2 0x1f7775f 10 0x1300201370133012c06]⟩,⟨2,20,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013502]⟩,⟨2,2240,0x201101111000,[.raw 2 0x3f5d57f 8 0x131020904012f02]⟩,⟨2,20268,0x1020110101100,[.raw 2 0x1fd775f 6 0x13202013702]⟩,⟨2,11000,0x110101020011,[.raw 2 0x35ddff5 10 0x1370133012c06013002]⟩,⟨2,17744,0x100101210000,[.raw 2 0x37dddff 25 0x13502012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,21922,0x100101211000,[.raw 2 0x37ddd7f 17 0x13102052f0a22021d0218021604150f0d]⟩,⟨2,89837,0x121001010011,[.raw 2 0x377ddf5 6 0x13702013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t262.length) := [(12135,0,0),(23177,0,1),(20122,0,2),(22098,0,3),(22095,0,4),(21439,0,5),(23138,0,6),(21457,0,7),(22705,0,8),(21940,0,9),(21296,0,10),(21641,0,11),(21753,0,12),(11140,1,1),(20347,1,2),(22289,1,3),(22476,1,4),(21682,1,5),(23291,1,6),(21532,1,7),(22370,1,8),(22397,1,9),(21831,1,10),(22202,1,11),(21586,1,12),(11666,2,2),(22149,2,3),(22209,2,4),(22724,2,5),(21033,2,6),(22799,2,7),(21791,2,8),(22070,2,9),(22470,2,10),(22081,2,11),(22693,2,12),(10945,3,3),(21953,3,4),(21886,3,5),(21960,3,6),(21923,3,7),(21909,3,8),(21940,3,9),(21938,3,10),(21961,3,11),(21943,3,12),(0x52664,3,18),(0x56691,3,25),(0x30d43,3,26),(0xeb8e2,3,33),(0x13c67f,3,45),(0x2302cc,3,47),(0x3b120,3,53),(0xd7ece,3,55),(11364,4,4),(21212,4,5),(21765,4,6),(21420,4,7),(20622,4,8),(22677,4,9),(22255,4,10),(23072,4,11),(22026,4,12),(11340,5,5),(21514,5,6),(22648,5,7),(22806,5,8),(21345,5,9),(21923,5,10),(21133,5,11),(22194,5,12),(11746,6,6),(21269,6,7),(22178,6,8),(21745,6,9),(21622,6,10),(22098,6,11),(21080,6,12),(11507,7,7),(22596,7,8),(21521,7,9),(21759,7,10),(20780,7,11),(22732,7,12),(12123,8,8),(20614,8,9),(21105,8,10),(20012,8,11),(21993,8,12),(39060,8,43),(11467,9,9),(22570,9,10),(23115,9,11),(21849,9,12),(11413,10,10),(22963,10,11),(21605,10,12),(0x23356f,10,34),(34382,10,47),(0x1e656,10,53),(12198,11,11),(21266,11,12),(0x2ad62,11,43),(11606,12,12),(0x2feb5f,12,35),(1444,12,43),(13826,14,43),(2854,15,43),(1606,17,43),(16282,18,35),(21991,22,47),(0x4cb60,22,51),(0x26f6c,27,50),(0x5b52e,28,53),(0x2317c,29,35),(348,29,43),(0x46078,29,53),(0x57175,31,34),(11443,31,39),(63911,31,46),(0xd7750,31,50),(0x18741,31,52),(0x31e63,31,53),(12631,32,34),(2850,32,39),(0x18f19,32,53),(0x475e4,33,34),(0x14b9d8,34,35),(0x60ca3,34,40),(0x8bf43,34,55),(0x195b7,35,36),(77379,35,39),(83180,35,44),(0x1d672b,35,46),(0x31bb03,35,47),(19797,36,43),(445,38,43),(21356,39,40),(2218,39,43),(978,39,45),(0x6bbbf,40,46),(0x49da9,40,49),(0x8aee1,40,52),(53965,43,45),(25890,43,47),(21067,43,50),(94478,44,47),(0x9fde1,44,48),(0xd8182,45,52),(6633,47,47),(0x3e62d,47,50),(0x1be515,48,50),(0x12598c,48,52),(0x7c208,50,53),(0x2c442,51,51),(0xc8330,51,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(22256,![2,-2,2,0,-2,2,-1,-4,2,-2,1,1,0]),(446,![40,22,-23,0,-9,-2,10,1,32,-16,-28,-35,7]),(1049,![28,33,-29,0,17,-29,35,-39,-24,15,3,40,-30]),(30308,![0,0,0,0,0,1,-4,-2,2,1,3,2,-3]),(902,![2,1,-2,0,-5,12,-40,-22,19,10,30,22,-32]),(1581,![19,39,-30,0,-4,-11,17,13,-17,40,19,-22,-24]),(245,![2,-3,7,0,32,-19,-27,-4,-40,26,3,19,25])]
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
theorem conclusion : AffineWireTree.Solves t262 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N262

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve262 : AffineWireTree.Solves t262 goal := N262.conclusion
theorem solve261 : AffineWireTree.Solves t261 goal := N261.conclusion
theorem solve260 : AffineWireTree.Solves t260 goal := AffineWireTree.combine t260 l260 goal solve261 solve262
theorem solve259 : AffineWireTree.Solves t259 goal := N259.conclusion
theorem solve258 : AffineWireTree.Solves t258 goal := AffineWireTree.combine t258 l258 goal solve259 solve260
theorem solve257 : AffineWireTree.Solves t257 goal := N257.conclusion
theorem solve256 : AffineWireTree.Solves t256 goal := N256.conclusion
theorem solve255 : AffineWireTree.Solves t255 goal := AffineWireTree.combine t255 l255 goal solve256 solve257
theorem solve254 : AffineWireTree.Solves t254 goal := N254.conclusion
theorem solve253 : AffineWireTree.Solves t253 goal := AffineWireTree.combine t253 l253 goal solve254 solve255
theorem solve252 : AffineWireTree.Solves t252 goal := N252.conclusion
theorem solve251 : AffineWireTree.Solves t251 goal := AffineWireTree.combine t251 l251 goal solve252 solve253
theorem solve250 : AffineWireTree.Solves t250 goal := N250.conclusion
theorem solve249 : AffineWireTree.Solves t249 goal := N249.conclusion
theorem solve248 : AffineWireTree.Solves t248 goal := AffineWireTree.combine t248 l248 goal solve249 solve250
theorem solve247 : AffineWireTree.Solves t247 goal := N247.conclusion
theorem solve246 : AffineWireTree.Solves t246 goal := AffineWireTree.combine t246 l246 goal solve247 solve248
theorem solve245 : AffineWireTree.Solves t245 goal := N245.conclusion
theorem solve244 : AffineWireTree.Solves t244 goal := AffineWireTree.combine t244 l244 goal solve245 solve246
theorem solve243 : AffineWireTree.Solves t243 goal := N243.conclusion
theorem solve242 : AffineWireTree.Solves t242 goal := AffineWireTree.combine t242 l242 goal solve243 solve244
theorem solve241 : AffineWireTree.Solves t241 goal := AffineWireTree.combine t241 l241 goal solve242 solve251
theorem solve240 : AffineWireTree.Solves t240 goal := N240.conclusion
theorem solve239 : AffineWireTree.Solves t239 goal := AffineWireTree.combine t239 l239 goal solve240 solve241
theorem solve238 : AffineWireTree.Solves t238 goal := AffineWireTree.combine t238 l238 goal solve239 solve258
theorem solve237 : AffineWireTree.Solves t237 goal := N237.conclusion
theorem solve236 : AffineWireTree.Solves t236 goal := N236.conclusion
theorem solve235 : AffineWireTree.Solves t235 goal := AffineWireTree.combine t235 l235 goal solve236 solve237
theorem solve234 : AffineWireTree.Solves t234 goal := N234.conclusion
theorem solve233 : AffineWireTree.Solves t233 goal := N233.conclusion
theorem solve232 : AffineWireTree.Solves t232 goal := N232.conclusion
theorem solve231 : AffineWireTree.Solves t231 goal := AffineWireTree.combine t231 l231 goal solve232 solve233
theorem solve230 : AffineWireTree.Solves t230 goal := N230.conclusion
theorem solve229 : AffineWireTree.Solves t229 goal := AffineWireTree.combine t229 l229 goal solve230 solve231
theorem solve228 : AffineWireTree.Solves t228 goal := N228.conclusion
theorem solve227 : AffineWireTree.Solves t227 goal := AffineWireTree.combine t227 l227 goal solve228 solve229
theorem solve226 : AffineWireTree.Solves t226 goal := AffineWireTree.combine t226 l226 goal solve227 solve234
theorem solve225 : AffineWireTree.Solves t225 goal := N225.conclusion
theorem solve224 : AffineWireTree.Solves t224 goal := N224.conclusion
theorem solve223 : AffineWireTree.Solves t223 goal := AffineWireTree.combine t223 l223 goal solve224 solve225
theorem solve222 : AffineWireTree.Solves t222 goal := AffineWireTree.combine t222 l222 goal solve223 solve226
theorem solve221 : AffineWireTree.Solves t221 goal := N221.conclusion
theorem solve220 : AffineWireTree.Solves t220 goal := N220.conclusion
theorem solve219 : AffineWireTree.Solves t219 goal := AffineWireTree.combine t219 l219 goal solve220 solve221
theorem solve218 : AffineWireTree.Solves t218 goal := AffineWireTree.combine t218 l218 goal solve219 solve222
theorem solve217 : AffineWireTree.Solves t217 goal := N217.conclusion
theorem solve216 : AffineWireTree.Solves t216 goal := N216.conclusion
theorem solve215 : AffineWireTree.Solves t215 goal := AffineWireTree.combine t215 l215 goal solve216 solve217
theorem solve214 : AffineWireTree.Solves t214 goal := N214.conclusion
theorem solve213 : AffineWireTree.Solves t213 goal := AffineWireTree.combine t213 l213 goal solve214 solve215
theorem solve212 : AffineWireTree.Solves t212 goal := N212.conclusion
theorem solve211 : AffineWireTree.Solves t211 goal := N211.conclusion
theorem solve210 : AffineWireTree.Solves t210 goal := AffineWireTree.combine t210 l210 goal solve211 solve212
theorem solve209 : AffineWireTree.Solves t209 goal := N209.conclusion
theorem solve208 : AffineWireTree.Solves t208 goal := AffineWireTree.combine t208 l208 goal solve209 solve210
theorem solve207 : AffineWireTree.Solves t207 goal := AffineWireTree.combine t207 l207 goal solve208 solve213
theorem solve206 : AffineWireTree.Solves t206 goal := N206.conclusion
theorem solve205 : AffineWireTree.Solves t205 goal := AffineWireTree.combine t205 l205 goal solve206 solve207
theorem solve204 : AffineWireTree.Solves t204 goal := AffineWireTree.combine t204 l204 goal solve205 solve218
theorem solve203 : AffineWireTree.Solves t203 goal := AffineWireTree.combine t203 l203 goal solve204 solve235
theorem solve202 : AffineWireTree.Solves t202 goal := N202.conclusion
theorem solve201 : AffineWireTree.Solves t201 goal := AffineWireTree.combine t201 l201 goal solve202 solve203
theorem solve200 : AffineWireTree.Solves t200 goal := AffineWireTree.combine t200 l200 goal solve201 solve238
theorem solve199 : AffineWireTree.Solves t199 goal := N199.conclusion
theorem solve198 : AffineWireTree.Solves t198 goal := N198.conclusion
theorem solve197 : AffineWireTree.Solves t197 goal := N197.conclusion
theorem solve196 : AffineWireTree.Solves t196 goal := AffineWireTree.combine t196 l196 goal solve197 solve198
theorem solve195 : AffineWireTree.Solves t195 goal := N195.conclusion
theorem solve194 : AffineWireTree.Solves t194 goal := AffineWireTree.combine t194 l194 goal solve195 solve196
theorem solve193 : AffineWireTree.Solves t193 goal := AffineWireTree.combine t193 l193 goal solve194 solve199
theorem solve192 : AffineWireTree.Solves t192 goal := N192.conclusion
theorem solve191 : AffineWireTree.Solves t191 goal := N191.conclusion
theorem solve190 : AffineWireTree.Solves t190 goal := AffineWireTree.combine t190 l190 goal solve191 solve192
theorem solve189 : AffineWireTree.Solves t189 goal := AffineWireTree.combine t189 l189 goal solve190 solve193
theorem solve188 : AffineWireTree.Solves t188 goal := N188.conclusion
theorem solve187 : AffineWireTree.Solves t187 goal := N187.conclusion
theorem solve186 : AffineWireTree.Solves t186 goal := N186.conclusion
theorem solve185 : AffineWireTree.Solves t185 goal := AffineWireTree.combine t185 l185 goal solve186 solve187
theorem solve184 : AffineWireTree.Solves t184 goal := AffineWireTree.combine t184 l184 goal solve185 solve188
theorem solve183 : AffineWireTree.Solves t183 goal := N183.conclusion
theorem solve182 : AffineWireTree.Solves t182 goal := N182.conclusion
theorem solve181 : AffineWireTree.Solves t181 goal := AffineWireTree.combine t181 l181 goal solve182 solve183
theorem solve180 : AffineWireTree.Solves t180 goal := N180.conclusion
theorem solve179 : AffineWireTree.Solves t179 goal := N179.conclusion
theorem solve178 : AffineWireTree.Solves t178 goal := AffineWireTree.combine t178 l178 goal solve179 solve180
theorem solve177 : AffineWireTree.Solves t177 goal := N177.conclusion
theorem solve176 : AffineWireTree.Solves t176 goal := AffineWireTree.combine t176 l176 goal solve177 solve178
theorem solve175 : AffineWireTree.Solves t175 goal := N175.conclusion
theorem solve174 : AffineWireTree.Solves t174 goal := AffineWireTree.combine t174 l174 goal solve175 solve176
theorem solve173 : AffineWireTree.Solves t173 goal := N173.conclusion
theorem solve172 : AffineWireTree.Solves t172 goal := AffineWireTree.combine t172 l172 goal solve173 solve174
theorem solve171 : AffineWireTree.Solves t171 goal := N171.conclusion
theorem solve170 : AffineWireTree.Solves t170 goal := AffineWireTree.combine t170 l170 goal solve171 solve172
theorem solve169 : AffineWireTree.Solves t169 goal := AffineWireTree.combine t169 l169 goal solve170 solve181
theorem solve168 : AffineWireTree.Solves t168 goal := AffineWireTree.combine t168 l168 goal solve169 solve184
theorem solve167 : AffineWireTree.Solves t167 goal := N167.conclusion
theorem solve166 : AffineWireTree.Solves t166 goal := AffineWireTree.combine t166 l166 goal solve167 solve168
theorem solve165 : AffineWireTree.Solves t165 goal := N165.conclusion
theorem solve164 : AffineWireTree.Solves t164 goal := AffineWireTree.combine t164 l164 goal solve165 solve166
theorem solve163 : AffineWireTree.Solves t163 goal := AffineWireTree.combine t163 l163 goal solve164 solve189
theorem solve162 : AffineWireTree.Solves t162 goal := N162.conclusion
theorem solve161 : AffineWireTree.Solves t161 goal := N161.conclusion
theorem solve160 : AffineWireTree.Solves t160 goal := AffineWireTree.combine t160 l160 goal solve161 solve162
theorem solve159 : AffineWireTree.Solves t159 goal := N159.conclusion
theorem solve158 : AffineWireTree.Solves t158 goal := N158.conclusion
theorem solve157 : AffineWireTree.Solves t157 goal := N157.conclusion
theorem solve156 : AffineWireTree.Solves t156 goal := AffineWireTree.combine t156 l156 goal solve157 solve158
theorem solve155 : AffineWireTree.Solves t155 goal := AffineWireTree.combine t155 l155 goal solve156 solve159
theorem solve154 : AffineWireTree.Solves t154 goal := AffineWireTree.combine t154 l154 goal solve155 solve160
theorem solve153 : AffineWireTree.Solves t153 goal := AffineWireTree.combine t153 l153 goal solve154 solve163
theorem solve152 : AffineWireTree.Solves t152 goal := AffineWireTree.combine t152 l152 goal solve153 solve200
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
    have v4 : Valid t4 x := by
      refine push_valid 38 t3 ⟨l3, false⟩ x v3 ?_
      change 0 ≤ evalLinear l3 x
      rw [e3]
      exact hpos 7303 (by decide)
    have e4 : evalLinear l4 x = signedMass w 4796 := eval_mask w 4796 l4 (by decide +kernel)
    have v5 : Valid t5 x := by
      refine push_valid 38 t4 ⟨l4, false⟩ x v4 ?_
      change 0 ≤ evalLinear l4 x
      rw [e4]
      exact hpos 4796 (by decide)
    have e5 : evalLinear l5 x = signedMass w 5767 := eval_mask w 5767 l5 (by decide +kernel)
    have v151 : Valid t151 x := by
      refine push_valid 38 t5 ⟨negLinear l5, true⟩ x v5 ?_
      change 0 < evalLinear (negLinear l5) x
      rw [evalLinear_neg, e5]
      exact neg_pos.mpr (hneg 5767 (by decide))
    have e151 : evalLinear l151 x = signedMass w 5548 := eval_mask w 5548 l151 (by decide +kernel)
    have v152 : Valid t152 x := by
      refine push_valid 38 t151 ⟨l151, false⟩ x v151 ?_
      change 0 ≤ evalLinear l151 x
      rw [e151]
      exact hpos 5548 (by decide)
    exact solve152 x (fun j => hw.nonneg _) (weights_mass w hw) v152
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
