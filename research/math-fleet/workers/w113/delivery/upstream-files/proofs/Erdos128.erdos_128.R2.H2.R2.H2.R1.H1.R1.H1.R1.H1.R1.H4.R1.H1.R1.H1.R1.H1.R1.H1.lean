import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
def t2 := AffineClosure.positive t1 l1
def l2 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3 := AffineClosure.positive t2 l2
def l3 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,-1]
def t4 := AffineClosure.positive t3 l3
def l4 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t5 := AffineClosure.positive t4 l4
def l5 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t6 := AffineClosure.positive t5 l5
def l6 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t7 := AffineClosure.positive t6 l6
def l7 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8 := AffineClosure.positive t7 l7
def l8 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,1,1,1,-1]
def t9 := AffineClosure.positive t8 l8
def l9 : Linear 13 := ![-1,-1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t10 := AffineClosure.positive t9 l9
def l10 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t11 := AffineClosure.positive t10 l10
def l11 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12 := AffineClosure.positive t11 l11
def t13 := AffineClosure.negative t11 l11
def t14 := AffineClosure.negative t10 l10
def l14 : Linear 13 := ![-1,1,1,1,-1,1,-1,-1,1,1,-1,-1,1]
def t15 := AffineClosure.positive t14 l14
def l15 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t16 := AffineClosure.positive t15 l15
def t17 := AffineClosure.negative t15 l15
def l17 : Linear 13 := ![-1,-1,1,1,-1,1,1,1,1,-1,-1,-1,1]
def t18 := AffineClosure.positive t17 l17
def l18 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,-1,1,-1,1,1,-1]
def t19 := AffineClosure.positive t18 l18
def t20 := AffineClosure.negative t18 l18
def l20 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t21 := AffineClosure.positive t20 l20
def t22 := AffineClosure.negative t20 l20
def t23 := AffineClosure.negative t17 l17
def t24 := AffineClosure.negative t14 l14
def l24 : Linear 13 := ![-1,1,1,-1,-1,1,1,1,-1,1,-1,-1,1]
def t25 := AffineClosure.positive t24 l24
def l25 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t26 := AffineClosure.positive t25 l25
def l26 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t27 := AffineClosure.positive t26 l26
def l27 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,-1,1,-1,1,1,-1]
def t28 := AffineClosure.positive t27 l27
def t29 := AffineClosure.negative t27 l27
def t30 := AffineClosure.negative t26 l26
def t31 := AffineClosure.negative t25 l25
def l31 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t32 := AffineClosure.positive t31 l31
def t33 := AffineClosure.negative t31 l31
def l33 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t34 := AffineClosure.positive t33 l33
def t35 := AffineClosure.negative t33 l33
def t36 := AffineClosure.negative t24 l24
def t37 := AffineClosure.negative t9 l9
def l37 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t38 := AffineClosure.positive t37 l37
def l38 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t39 := AffineClosure.positive t38 l38
def t40 := AffineClosure.negative t38 l38
def t41 := AffineClosure.negative t37 l37
def l41 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t42 := AffineClosure.positive t41 l41
def t43 := AffineClosure.negative t41 l41
def t44 := AffineClosure.negative t8 l8
def l44 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t45 := AffineClosure.positive t44 l44
def l45 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t46 := AffineClosure.positive t45 l45
def t47 := AffineClosure.negative t45 l45
def t48 := AffineClosure.negative t44 l44
def l48 : Linear 13 := ![1,-1,1,-1,1,1,1,-1,-1,-1,-1,-1,1]
def t49 := AffineClosure.positive t48 l48
def l49 : Linear 13 := ![1,1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1]
def t50 := AffineClosure.positive t49 l49
def t51 := AffineClosure.negative t49 l49
def t52 := AffineClosure.negative t48 l48
def t53 := AffineClosure.negative t7 l7
def l53 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t54 := AffineClosure.positive t53 l53
def l54 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t55 := AffineClosure.positive t54 l54
def l55 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t56 := AffineClosure.positive t55 l55
def t57 := AffineClosure.negative t55 l55
def t58 := AffineClosure.negative t54 l54
def l58 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t59 := AffineClosure.positive t58 l58
def l59 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t60 := AffineClosure.positive t59 l59
def l60 : Linear 13 := ![-1,-1,1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t61 := AffineClosure.positive t60 l60
def t62 := AffineClosure.negative t60 l60
def t63 := AffineClosure.negative t59 l59
def l63 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t64 := AffineClosure.positive t63 l63
def l64 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t65 := AffineClosure.positive t64 l64
def t66 := AffineClosure.negative t64 l64
def l66 : Linear 13 := ![-1,-1,1,1,1,1,1,1,-1,1,-1,-1,1]
def t67 := AffineClosure.positive t66 l66
def t68 := AffineClosure.negative t66 l66
def t69 := AffineClosure.negative t63 l63
def l69 : Linear 13 := ![1,1,1,1,1,-1,-1,-1,-1,1,-1,-1,1]
def t70 := AffineClosure.positive t69 l69
def t71 := AffineClosure.negative t69 l69
def t72 := AffineClosure.negative t58 l58
def t73 := AffineClosure.negative t53 l53
def l73 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t74 := AffineClosure.positive t73 l73
def l74 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t75 := AffineClosure.positive t74 l74
def l75 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t76 := AffineClosure.positive t75 l75
def t77 := AffineClosure.negative t75 l75
def l77 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,-1,-1,-1,-1,1]
def t78 := AffineClosure.positive t77 l77
def t79 := AffineClosure.negative t77 l77
def l79 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t80 := AffineClosure.positive t79 l79
def t81 := AffineClosure.negative t79 l79
def l81 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t82 := AffineClosure.positive t81 l81
def t83 := AffineClosure.negative t81 l81
def t84 := AffineClosure.negative t74 l74
def l84 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t85 := AffineClosure.positive t84 l84
def l85 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t86 := AffineClosure.positive t85 l85
def l86 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t87 := AffineClosure.positive t86 l86
def t88 := AffineClosure.negative t86 l86
def l88 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t89 := AffineClosure.positive t88 l88
def t90 := AffineClosure.negative t88 l88
def t91 := AffineClosure.negative t85 l85
def t92 := AffineClosure.negative t84 l84
def l92 : Linear 13 := ![1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t93 := AffineClosure.positive t92 l92
def l93 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t94 := AffineClosure.positive t93 l93
def t95 := AffineClosure.negative t93 l93
def l95 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t96 := AffineClosure.positive t95 l95
def l96 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,1,1,1,-1]
def t97 := AffineClosure.positive t96 l96
def t98 := AffineClosure.negative t96 l96
def t99 := AffineClosure.negative t95 l95
def t100 := AffineClosure.negative t92 l92
def t101 := AffineClosure.negative t73 l73
def l101 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t102 := AffineClosure.positive t101 l101
def l102 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t103 := AffineClosure.positive t102 l102
def l103 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t104 := AffineClosure.positive t103 l103
def t105 := AffineClosure.negative t103 l103
def t106 := AffineClosure.negative t102 l102
def t107 := AffineClosure.negative t101 l101
def l107 : Linear 13 := ![-1,1,1,1,-1,1,-1,-1,1,-1,-1,-1,1]
def t108 := AffineClosure.positive t107 l107
def l108 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t109 := AffineClosure.positive t108 l108
def t110 := AffineClosure.negative t108 l108
def t111 := AffineClosure.negative t107 l107
end W113Vega13.C00

namespace W113Vega13.C00.N12
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x25a4e28c2d92f098,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0x16f07dee8bc2253c,0x110010000211,[.raw 2 0x35f7ff5 10 0x13202012c0209020606]⟩,⟨2,0x35577c0280d728ec,0x110120001110,[.raw 2 0x35dff57 8 0x136020131020604]⟩,⟨2,0x57f1341413d07d8,0x110121001110,[.raw 2 0x35ddf57 8 0x136020604013102]⟩,⟨2,0x365c57cb0ccfba4,0x110101201110,[.raw 2 0x35ddf57 10 0x1330224022306013102]⟩,⟨2,0xe27ac0d0fa23f7a,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013202090206020308]⟩,⟨2,0x8658033b676d3ba,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201320209020606]⟩,⟨2,0xfa2a15fb3307ff8,0x100100121100,[.raw 2 0x37df75f 21 0x12b0205350530041d02190218020d0a060a030a11]⟩,⟨2,0x7c42978496befb6,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020136020604]⟩,⟨2,0x89c2a1c9b6d7cd0,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201330224022306]⟩,⟨2,0xe6bec56e0cf0f56,0x1020010101100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,0x355ab4b902e0b3c,0x121101010011,[.raw 2 0x375ddf5 22 0x12a01290128012701261421461d141a01af11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12.length) := [(0x92dca6d8fc8efb48,1,13),(0x4a77f7290f0152c4,1,14),(0x13901f2caeff452c,1,17),(0x87cf7b6df05cb6c,3,14),(0xc7199ca4257da43c,3,18),(0x2d81df5edb2cd1c,3,22),(0x1362ec87467ad2f0,3,38),(0xc27437ad0668cd2,3,40),(0x12cfc841f356664a,3,42),(0x1b1e016697cb9a52,6,39),(0x858b30318f981a3c,13,35),(0x6931ecb4d86b07a,13,43),(0xa36765818ddda11a,13,44),(0x28b3457bf3480d4c,13,51),(0x618690976d5ce9a,14,44),(0x17d715f57e92357e,14,54),(0xbdf5464eb939e2,15,51),(0x6ebc1e0d78394f26,16,50),(0x50c811ef4f121bd2,18,48),(0x3c30847092103e22,18,54),(0x71f53e4cc279be4,20,24),(0x1343b038233efbd6,20,50),(0xb7f3b9ae5aee160,21,25),(0x124b4e8182dad13a,21,53),(0x30c9e4e56f18f8e2,22,50),(0x1772d26b7927a74,23,23),(0x117ecf87259cac3c,23,24),(0x17aaff8f8396094,23,31),(0x95b371e927010f9c,23,53),(0x9586dfa46277ddc,24,29),(0x18579dad73967296,24,46),(0x2604d4e9135b4194,25,25),(0x14b2a38e30d69df8,25,29),(0x4f1fff5d5672bec,25,32),(0x6bf92622fc900a,25,38),(0x17814a9d82546a8,25,39),(0x449115537b5dee7c,25,46),(0xbb6747f36863aa8,25,47),(0x101afde545f8b0a8,25,53),(0x2c0ca9e330d58e78,26,35),(0x84e90f3e514f92c,26,48),(0x27ce870c1177a854,26,51),(0x2b00ef2a13f8996a,26,53),(0x1919915a6fd0e520,27,29),(0xd9b18bc9b80a052,27,53),(0x2e8291d34713bf48,27,54),(0x12162ce8f69bb8e0,28,29),(0x4d6577960e42bf2,28,53),(0x28018f0981f272a2,28,54),(0x91c67ada1e598f0,29,30),(0x1db2b564902a3f80,29,31),(0x4ed2ba585d6d4ac,29,32),(0x1c1f0510fa6cdc0,29,38),(0x296b6176ed31012,29,40),(0x51f9142414fbc998,29,43),(0x15e6be579dd55f48,29,50),(0x7a78bb45dcaf25a,30,46),(0x840ff8f50f4baf0,30,47),(0x58ba5983902c3fa0,30,53),(0xaaa5d9717ec6b14,31,31),(0x3aa07ea5277f6fe,31,48),(0x2211dde11b99454a,33,43),(0x16fac0b96bae9844,33,50),(0x200c0d933125067c,35,35),(0x362783bfd11d34f,38,51),(0x1864ff9646c44f1f,39,43),(0xae8a579e36ccd75,39,47),(0x12ae465db830db45,39,51),(0x4561625fa861c31,39,53),(0x7742e3f9edfa746,41,51),(0x182a3d927f58610,42,48),(0x2795d386dca4a17,42,53),(0x1d789c6b940af7df,43,43),(0x2436be3cea765ae6d,43,44),(0x6a43a2b5aec9b02b,43,51),(0x35a7d0a809bef6c2,44,50),(0x4c0946a80464684a,45,48),(0x29d465273a1469fe,45,54),(0x7ebf4c26ea7f429d,46,46),(0x21c3f0845322e180,49,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C00.N12

namespace W113Vega13.C00.N13
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x16bae8c1db56951c,0x110110201110,[.raw 2 0x35d7f57 21 0x5320531052b041e021d021402100a030f11013602]⟩,⟨2,0x25e8dd1889bb3b30,0x110110200110,[.raw 2 0x35d7fd7 31 0x64323231192f192e322b012904273224141e141d0a190a147d190136020304]⟩,⟨2,0x1dbf01edb13f72a8,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013202090206020308]⟩,⟨2,0x109b1e6e4af7e450,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201320209020606]⟩,⟨2,0x42609c27309e570,0x110101201110,[.raw 2 0x35ddf57 10 0x1330224022306013102]⟩,⟨2,0x1dd931806c368ac0,0x110010000211,[.raw 2 0x35f7ff5 19 0x132021e360533052c01270a210c180a06230f]⟩,⟨2,0x828195fc5e32290,0x1020010101100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,0x12c4e6a54abccbc4,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0x85a5040adbfb42c,0x1001010111002,[.raw 2 0x1f7757f 14 0x131020304013601330132022408]⟩,⟨2,0xfb484f1aeb9ac74,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201330224022306]⟩,⟨2,0x8878b5b1d5b6768,0x110101000112,[.raw 2 0x35ddfd7 14 0x136013301320224080131020304]⟩,⟨2,0x17a330c1605540a8,0x110101001112,[.raw 2 0x35ddf57 14 0x13601330132022402030a013102]⟩,⟨2,0x41f811c3a85b2cc,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x1360205320531052b041e021d021402100a030f11]⟩,⟨2,0x52206dbcd87da8,0x1001001211001,[.raw 2 0x1f7dd7d 31 0x13602030464323231192f192e322b012904273224141e141d0a190a147d19]⟩,⟨2,0x747da60330431f4,0x121101010011,[.raw 2 0x375ddf5 22 0x12a01290128012701261421461d141a01af11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t13.length) := [(0x1ab025525b3bdc310,1,13),(0x309bebc1bd70325bc,1,43),(0x841239f5ea626ab4,1,51),(0x171820577c010b58,3,38),(0x43a9c076155b980,3,40),(0xb68eabb901bf5f8,3,52),(0x1573752adc5356b0,13,29),(0x8b6f19433c25060,13,39),(0xbb0f26613af63100,13,43),(0x8cf2dabfbfbecf10,13,44),(0xb676f5450f2513a0,13,48),(0x97d5af4271c6130,14,50),(0x29ebc53b57b5acbc,15,29),(0x50e663b38822b9c,16,29),(0x484bf846a3e0a328,16,43),(0xd39b8cd327429f18,16,50),(0x5f5f49a595c9a4a8,16,51),(0xd13abcaff6d8cd94,16,53),(0x3a4823fa2d296ea,17,39),(0x2647393cba05e360,18,52),(0x2378d48c39d68a18,19,50),(0x20a2890e375756c0,20,51),(0x4e95e01801e668c8,22,50),(0x69ae9816e9e7918,24,30),(0x2cc5c489c0e6a338,24,36),(0x34b797bce050b1b4,24,46),(0x51a40df73af8354c,24,51),(0xcbdc29d3a6609144,24,53),(0x4974608ff8b4d678,24,54),(0x36c77cd6f587a450,25,25),(0x80fc7152b448c4a,25,39),(0xd23fbf797c25bbc,25,47),(0xfa414f2b61ccb628,25,53),(0x1428d513223d1b4c,25,54),(0x116a9c2d798d31a0,26,29),(0x1150174aaf25012,26,39),(0xf15343462a0d93c,26,43),(0x15f8eb304007640c,26,50),(0x19bf2e3f721b97f8,27,29),(0x204ed446e493e4,27,39),(0x7dc5603200b3a30,29,29),(0x4f1b64536a748560,29,30),(0x10d11f2054f81400,29,33),(0x7e17532dee0b512,29,38),(0xe18b2c991bd0d0,29,41),(0x39ef0f2442b6b004,29,50),(0xdba3cb165ce416,30,39),(0x50868c125238dc00,30,47),(0x9f75cf5490a38a80,30,53),(0x17db5788481397d0,31,31),(0x2ac91d55934d5ec,31,39),(0x7da793ff48f3d738,31,53),(0x1b535e243eaf63c,32,39),(0x2b9ed5f7b586f7fc,33,43),(0x6d208b9162d11e8,33,47),(0xb9b9458294d6aa4,33,50),(0x112538642c7c32c,33,52),(0x15bdc84aeae37f8,36,38),(0xff8bd901f4a4f578,36,51),(0x15b6c31296549b91,39,43),(0x18dfe535381acd9f,39,51),(0xf10192b7199da2,40,53),(0x1dc93f6063e4950,41,53),(0x1cce5cc48b776fc3e,43,44),(0x543f758992a747e6,43,47),(0x672571bd34fb366,44,44),(0x539f5725d0b284a6,44,51),(0x654f873acbdd5b70,47,47),(0x31f5b7d95b7ae6f8,47,51),(0x7dbc53ab521770ba,48,51),(0xb7c7ac66d8ac970,48,52),(0x2cf92e43353b3e,49,54),(0x2121b021fc7efb92,50,50),(0xf529ab9ac3b5df1e,50,51),(0x103bb5259146f9f9e,52,53),(0x1421dd16b49079f04,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t13 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N13

namespace W113Vega13.C00.N16
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x211293f8de65948,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0xa64df9765bd3c8,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013202090206020308]⟩,⟨2,0x1702bb318505c30,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0x96f0dc9a4e2310,0x110101201110,[.raw 2 0x35ddf57 10 0x1330224022306013102]⟩,⟨2,0xf765c26b4137e0,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201330224022306]⟩,⟨2,0x7fde57bbdcddc0,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0x158bd1e13d51ad8,0x110010001211,[.raw 2 0x35f7f75 12 0x132020304012f0209020606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t16.length) := [(0x5674c5ebb048a58,1,44),(0xa8136e43f75928,1,47),(0x63879915a118fc0,3,17),(0x82564b67f552c98,3,31),(0xab8fd3eb78acb4,3,38),(0xfb257fe2ea1070,3,40),(0xd7bee82e7d2338,3,42),(0x1073585285cf1a08,6,29),(0x4af28040202440,6,30),(0x2a3575c3df9dacc,6,39),(0x36673910a55a7c,6,40),(0xcb210c49663fae0,13,35),(0x597c3a196fb28c0,13,44),(0x12d51c82f34e4b0,13,47),(0x28dcdf351b9e54,13,53),(0x18a61eabc091188,13,54),(0x1d1f61f31dcfe3c,16,51),(0x210c0bee3a373dc,18,48),(0x1c9217b3e455b78,18,50),(0x3c4edfb592f0368,20,35),(0x1a66042d299fa94,22,48),(0x275179c098505c8,22,49),(0x6afe307a3a4c88,22,55),(0x1e30ff2572fb622,23,55),(0x2dcd7b09ebf10c0,24,35),(0x582372d9f19768,24,54),(0x398d447f88bc50,25,28),(0x10ab1f42024d248,25,29),(0xe1c3aae6c4e130,25,31),(0xa9d260ec90ef600,25,35),(0x27235149a907d6c,25,47),(0x44698780bbe83c,25,48),(0x651bc2152a4948,25,54),(0x86c5ee13d06ec20,25,55),(0x121b6ff78d9c0,26,48),(0x10d69d7a7b5b778,28,46),(0x1e971009b97edb4,28,49),(0x708f407a945218,28,50),(0x4c14bffc263318,29,29),(0x303dc611d13d290,29,35),(0x682eb480af37de0,29,46),(0x6ca314174916998,29,49),(0x284d604206a73e6,29,50),(0x1bb5572d82e6b7c,29,51),(0x4fa74d9809c19a4,29,53),(0x19eb6afc6b1f900,30,35),(0x2f87d9ebabc7100,30,46),(0xcedd596a2e276c,30,48),(0xcd6ac4361b47b0,31,46),(0x124736aca25e20c,31,48),(0x2682e1c6bc7419a,31,50),(0x566ec5ee1450fe,31,55),(0x2ba52e0d8ca058,32,43),(0x126c021fc231e04,32,44),(0x79fe4129ab1bb0,32,46),(0x11ffe0c3c23e6fc,32,47),(0x10162c7d2d7b050,33,35),(0xe53be06e133b474,34,51),(0x64d1b0ac4a2f4e4,35,46),(0x5ef1c68d5bbbe8,38,55),(0x1963cc0a2a2ccc,39,43),(0x230c1edb6d68d2,39,45),(0x73cd717056993a,39,47),(0x158a279a0f9a94,39,48),(0x1e024e6b81fa2c,39,50),(0xa9166df5c8e7d6,39,51),(0x3f30ded333bdba,39,53),(0x565c724db20586,39,55),(0x3502b7090e848,40,45),(0xb77e09caf3e8,40,49),(0x1c7333dfa96b7b,40,50),(0x3fd46a4a96540,42,48),(0x400ce0908925cb,42,50),(0x120ed0043cc41392,43,44),(0x109f1362a97af34,46,46),(0x4c45c2b4c038c60,46,54),(0x6842bae62232960,46,55),(0x521db86dd832942,48,50),(0x7116fb23a6c1a,48,54),(0xbc16f79a47ecb74,48,55),(0x5193e6a7d543686,49,51),(0x156423379c15ac2d,49,55),(0x18d9f92f1c4bf55,50,54),(0x1bc36183b47f152,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t16 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N16

namespace W113Vega13.C00.N19
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t19.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x281fb42aa53a97c88,0x1000100110200,[.raw 2 0x1fdf5ff 14 0x12f02013301320131020602030a]⟩,⟨2,0x2076f232fabebd798,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020704]⟩,⟨2,0x1372b3aa581dd2416,0x110100200110,[.raw 2 0x35dffd7 12 0x13902010401310206020306]⟩,⟨2,0x39a2843b82e976e,0x110100201110,[.raw 2 0x35dff57 12 0x13902030201060131020604]⟩,⟨2,0x2f9f60ee27070361e,0x100100111200,[.raw 2 0x37df57f 12 0x12b02013301310130020608]⟩,⟨2,0x4c1b7da031b85627e,0x110101000112,[.raw 2 0x35ddfd7 16 0x13901350130020602030a0131020304]⟩,⟨2,0x613ad63e1a0fcae2,0x1000110120100,[.raw 2 0x1fd77df 10 0x12f0207040137020304]⟩,⟨2,0x53b5533d9b1f11ec8,0x1020110101100,[.raw 2 0x1fd775f 28 0x19393238193432314b304b2e0228032732240a14640301af17013702]⟩,⟨2,0x1901e62689cffad72,0x110100201100,[.raw 2 0x35dff5f 24 0x139020304012a01290128012701261421141a461901af11]⟩,⟨2,0x19013f2920f40faf4,0x110011001211,[.raw 2 0x35f5f75 14 0x132020602030601330131012f06]⟩,⟨2,0x27d4619011f1066d0,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201330224022306]⟩,⟨2,0x17583ebff04332914,0x1001010211001,[.raw 2 0x1f77d7d 12 0x13102030401390206020106]⟩,⟨2,0x1db9669c5cad24386,0x1001010110002,[.raw 2 0x1f775ff 14 0x13102013901350130020604030a]⟩,⟨2,0x4e341c535776cb2e,0x1010010000211,[.raw 2 0x1df7ff5 12 0x1300201330131012b020608]⟩,⟨2,0x3606b8e626e9f2666,0x110010001211,[.raw 2 0x35f7f75 14 0x13202030401330131012f020608]⟩,⟨2,0x69954661a5f57976,0x121001010011,[.raw 2 0x377ddf5 28 0x1370219393238193432314b304b2e0228032732240a14640301af17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t19.length) := [(0x130d3d8479ec2bb04,2,39),(0x727e476d27b317432,3,38),(0x3ece1381cd85f03f8,3,40),(0x7dfe758b72e9d08e8,13,35),(0x290d7ab98bd31e978,13,43),(0xf30b4dbb681164128,13,44),(0x3a6bf9593246c31ec,13,55),(0xc1939286be8a8a18,13,57),(0x20e135ea5cb1f54a,14,39),(0xaf5fe99eeff17b164,14,52),(0x256729915919d6cae,15,48),(0x139f2c7ff6938f3de0,16,35),(0x46a65e46ac07ba76c,16,44),(0x4207119bdcfb8880a,16,48),(0xc30d6edcd8d001160,16,51),(0x50c9bf7ea8e36277a,16,55),(0x1ce9382a0b9b062,17,39),(0x6f1c0679905340d1e,17,44),(0x883a3543e53b230da,18,50),(0xcdce95e4dffe2a08,18,52),(0x2ffed77225b25a550,20,46),(0x695639b2cf8cfc910,20,56),(0x16fd00319d526f2b8,21,36),(0x394b9c14928b1b9d8,21,50),(0x14626f2964bdc6d46,22,48),(0x19523a77afb7662cc,22,50),(0x3a9eb908567a49f14,23,25),(0x5575d1d0690132b36,23,56),(0x1f89dc732534860a4,24,25),(0x5e636d823baac6114,24,29),(0xfcfd08f549b2c7764,24,35),(0x3be615f700b340e8,24,39),(0x60593028939bee4a8,24,54),(0x15908c1bae989eb008,24,57),(0x86282f8102dc27f4,25,25),(0x6a9465cd4f5f22ca,25,49),(0x1bb9e1ecbc195a9dc,25,56),(0x5cb7471932966c59c,26,48),(0x5255a3fb2407c360a,26,54),(0x37ceff6c3b5090ef4,27,29),(0x131a66239cca444b2,27,57),(0x5783e2f08591b35e0,29,32),(0x1b95de34d7750a2e,29,38),(0x89b9800032e5684da,29,51),(0x7012f5892183c3f5e,29,57),(0x1815a4751d063b820,30,46),(0xe9d205980601ada,30,51),(0x53fd6a3307337ebc,30,57),(0x7023a3d125953db80,31,45),(0xc4f879564502d1e32,31,57),(0x675b42b9795b32a44,32,36),(0xa34dbcbc7d0d81750,32,47),(0x142e2f7401ca1dda6,32,48),(0xb5fc38d149f63e06,33,50),(0x1ec0d1bcbf48d2332,35,39),(0x9995e4a078a12110,35,41),(0xc920b1c62f15c598,38,54),(0xebe99d88699ef353,38,57),(0x39ba1137057e3f47,39,43),(0x12c7b1ad983eec170,39,47),(0x302a88b48f8baf66,39,49),(0x91e4f0059a09e83e,39,51),(0x22e7f0cb38dffa3f0,39,55),(0x2abd04749f6525372,39,56),(0x1fa8de398a6aa2b0,39,57),(0xfb81b19fbc6c9ba3,40,49),(0xd20dd01af2173d66,41,57),(0xa291f042daab2c27,42,48),(0x2db5d1d6efef6d59,42,50),(0x34d07145684b9c5210,43,44),(0xaaf33084da1852e77,43,48),(0x4260063162ff285dc,47,47),(0x11bedaac26cb08d146,50,54),(0x1351becccaf2c7eb94,51,53),(0x27724ad5490617c42,52,55),(0x162167f33b0894180a,53,55)]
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
end W113Vega13.C00.N19

namespace W113Vega13.C00.N21
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t21.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x644dee84b5eb41a2f56f4,0x110120001110,[.raw 2 0x35dff57 8 0x13a020131020604]⟩,⟨2,0x35301a74947ae555c402,0x1000100110200,[.raw 2 0x1fdf5ff 19 0x12f020139023301320131012d02230206020f]⟩,⟨2,0x3085b956a06e576446e20,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c02013301320131020608]⟩,⟨2,0x3b62d74ea8f189d411b90,0x100100121100,[.raw 2 0x37df75f 27 0x12b02373914374b301e2e012801270226161d14190215040d6e17]⟩,⟨2,0x2e1a28d377ebcc61c02a8,0x110010000211,[.raw 2 0x35f7ff5 12 0x1320201330131012c020608]⟩,⟨2,0x4531d85409e7a136b4d9a,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201330224022306]⟩,⟨2,0xa878bb8e45f8334c998e4,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13102013a020604]⟩,⟨2,0xe6f3c1ba6531cbdf710a4,0x1010010000211,[.raw 2 0x1df7ff5 12 0x1300201330131012b020608]⟩,⟨2,0x23fb59b897a83e79ead5c,0x110100120100,[.raw 2 0x35df7df 28 0x6432642f192e192b012801270326322364221420281d01af17013902]⟩,⟨2,0x1c67517abbaa070468004,0x1000110120100,[.raw 2 0x1fd77df 33 0x643a19394b387d32193101e12f032802260a20141d32191e1801fa190137020304]⟩,⟨2,0x457a6317707f1e5962c7c,0x1000110121100,[.raw 2 0x1fd775f 29 0xa3a0a390a3805310a2f052e052d052c052b04190218040f2319013702]⟩,⟨2,0x2887d0f07e46ce0744cd0,0x110101020110,[.raw 2 0x35ddfd7 14 0x13a0137012f0206080131020304]⟩,⟨2,0x1a2087e959ae45538a948,0x110101021110,[.raw 2 0x35ddf57 12 0x13a0137012c020608013102]⟩,⟨2,0x2cb35de923f551a05b770,0x111001020011,[.raw 2 0x357dff5 29 0x137020a3a0a390a3805310a2f052e052d052c052b04190218040f2319]⟩,⟨2,0x11e4efe3809d95677dd72,0x1011011020011,[.raw 2 0x1d75ff5 27 0x373914374b301e2e012801270226161d14190215040d6e17012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t21.length) := [(0x130e31c32293a84c71d70,3,38),(0x7fb3e7e5d847983f5494,3,41),(0xea02d4dd54a95559c976,9,39),(0x3f0ff74eb89258cda0ef8c,13,35),(0x143606294bcf7e4cad28d4,13,54),(0x70ab99a314887e5edbdf8,13,55),(0xb46d5a9cc6fbad8342812,14,44),(0x756bd2ead5014f1508da2,14,52),(0x3901fd5f1671c1fd76906,14,54),(0x21c419403ee6276302cdbe,14,58),(0xb27f04349a3a7921dba4,15,54),(0x5f7f291edd31a02e23290,16,50),(0x4f096beeb01496e64d0d6,16,55),(0x11f1dd84a8036250f289e2,17,47),(0x7e7260be430670cca3d36,18,48),(0x187ede87ad1a9f0bba1304,18,52),(0x5037a990e1e4402cd9d1a,18,55),(0x1e2c33c4d94c09ad8907be,18,57),(0x8f404a7289990c20caa5e,18,58),(0x1be927077d9906f6cbea02,19,55),(0x415a837d0acfceb9af74,22,48),(0x1671395e34ac856f13fca,22,58),(0x11b102f3f495e11e86d416,23,49),(0x57e57c9e46b814dd06ace,24,49),(0x171758649ecf7733bb796c,25,35),(0x1f1559135436946b8632e,25,39),(0x8eb4f900127b55dc1cdac,25,44),(0xf28a281618f9e632aaa,25,46),(0x12fef75a83de9e2f3e7176,25,48),(0x68225883c20d6f495ee90,26,44),(0x47ce6f86105fc8245c2fc,26,47),(0x415e4b364a8c536238cc2,26,48),(0x55ec848e9997b62f89b90,26,54),(0x3e36ba48f4c8304d9552,27,39),(0x671ceafe639ae2941f350,27,46),(0x125b96ce81ee544c47a5c,27,54),(0x6aca5f50503b999a7eb2c,28,29),(0x49952953b4eb4f331ee5a,28,46),(0xec730effbcebde85e1a02,28,58),(0x4a8df80c7ffaacc42ee64,29,32),(0x241e96fb81f59a377826c,29,43),(0x1d3f2730487cc7fb91834,29,50),(0x3d120cd98fe5970a055c2,30,46),(0x1d953ae1ca21447a8b8764,31,48),(0x512e92cb6aa66468b8a18,32,35),(0x406789271eb171c660fbc,33,35),(0x2399a4aab076234a3cec4,33,54),(0x1b06fcae73be62ec87b7e,35,38),(0x2fe6dd2a34aa6034a410a,35,39),(0x3dba42afe84a1a012511,38,49),(0x5dd852e36af19071a012,38,54),(0x7423e1a75cd4dc67213b3,39,43),(0x304bdc5ebe4591b3f1761,39,46),(0x641f6e134f296341352ce,39,51),(0x157ba15db5f8ea5c4fb5c,39,53),(0x53bc88710b544a4010240,39,56),(0x58a3c181bc33fe28ce8,40,45),(0x3d48f4a570d6516dd8c9,40,48),(0xa0ffc8afc11919319d29,40,50),(0x89c5a6019e7b3031c045,40,51),(0x187eab68e9987c5df94be,40,56),(0x4ca8505aa6388ab67818,40,57),(0x42e49f1e8e88bb06b587,41,48),(0x10b390aa5a7a1c353967d,41,51),(0x19ed95533c8ef38cf737e,42,48),(0x6b363129ad6e893f2c5c,42,58),(0x791d31e1ae6d24de2a4a45,43,44),(0xced1685df5f66d05e7d86,44,50),(0x164b59a28dea35aebdeb1f,45,58),(0x2119583ebe5916d403b276,46,46),(0x6976659565b8267f83e1b,46,49),(0x11748a3fab9e7634c608b0,47,53),(0x1598ce74577a02365d0b01,49,56),(0x3534bbf4da997627c06d0,49,57),(0x2925aa484da5d4915c5563,50,52),(0x1cfa91b628c61d97b2ea7d,50,54),(0xbe90a1e68359a37976b0c,52,53)]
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
theorem conclusion : AffineWireTree.Solves t21 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N21

namespace W113Vega13.C00.N22
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t22.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x252223497247f36ead0a0,0x1000110121100,[.raw 2 0x1fd775f 27 0x539053805340532052e052c052b0a2404190418020f1917013702]⟩,⟨2,0x17ba5e5077708ef082fe0,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201330224022306]⟩,⟨2,0x8143794868996a6de744,0x1000100110200,[.raw 2 0x1fdf5ff 19 0x12f020139023301320131012d02230206020f]⟩,⟨2,0x75a48f24cc769af07f84,0x110110201110,[.raw 2 0x35d7f57 21 0x5320531052b041e021d021402100a030f11013a02]⟩,⟨2,0x11ac055fa35ccaf781832,0x1001011021011,[.raw 2 0x1f75f75 28 0x139026432642f192e192b012801270326322364221420281d01af17]⟩,⟨2,0x641aa46daa03d4b57832,0x110110200110,[.raw 2 0x35d7fd7 31 0x64323231192f192e322b012904273224141e141d0a190a147d19013a020304]⟩,⟨2,0x1a0dac712bce19e47ec6a,0x110101001112,[.raw 2 0x35ddf57 14 0x13a01330132022402030a013102]⟩,⟨2,0xf9ae882577ad5b0306b6,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x13a0205320531052b041e021d021402100a030f11]⟩,⟨2,0x10170d06ba24feeca38f4,0x111001020011,[.raw 2 0x357dff5 27 0x137020539053805340532052e052c052b0a2404190418020f1917]⟩,⟨2,0xe13cf41330af7cc47868,0x110010000211,[.raw 2 0x35f7ff5 25 0x132025a3a053905380f33052f052c03271e21022022186415]⟩,⟨2,0x2156e6ddfbc8c4a05aee,0x110010001211,[.raw 2 0x35f7f75 32 0x132020304463a0f384633642f02260621041d0e1b14190c1804150411019119]⟩,⟨2,0x1c9198f52d292548802d2,0x1010010000211,[.raw 2 0x1df7ff5 12 0x1300201330131012b020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t22.length) := [(0xdf9a0feea2bed475d2f4,3,13),(0xe62399b444f9f3a1a880,3,38),(0xb54b0efdea33ea8a0a14,3,41),(0xa2f356088edaab3c806b0,13,35),(0x733dcd8c5070e338ad60,13,43),(0xeb2f88685f430a3a8bb8,13,50),(0x318df02f554fe3ac1a6a8,13,54),(0xdeddab347cc733ac1066,13,55),(0x1529129a347e028bcb072,13,57),(0x274bcccce101f017a7098,14,47),(0xb472a0d0b0c123177464,14,48),(0xb50a3f2a0faf5af4b144,14,50),(0x150b754f625fb4219607e,14,52),(0xd9c20be277be3c2dd76c,15,54),(0x658f0b30110a6e5dcdfb6,16,50),(0x2bb173fef352e23fefc74,16,52),(0xa6c406516cba335bcd3de,16,55),(0x5c3c04ed0ab88911527a,16,58),(0x46eee4d3268aa8178cce,17,43),(0x281e9767d8f67297ed37c,17,44),(0xd840ce07612cdbab8936,18,48),(0x3ed2abc614126ce72f1d6,18,52),(0xc63975e3e4e14387aa1a,19,48),(0x13f83a274ef2cbb15798c,19,50),(0xbedd7916a8e996b6a76,19,55),(0xf2b722bda5dfa4793b00,20,49),(0x2acecb40bdaabb0def052,20,50),(0x157ce37b2bdf7f5799ee4,22,52),(0x43f1e5d95e8bcbe9234ee,23,50),(0x97bca7ae6e35f143453c,24,35),(0x112d6ade1ff714d60f94,24,39),(0xc82ea50dd46b3ffe1fe,24,54),(0x4e3685965e3fdb1eafbe4,24,56),(0x63eef65dab077618d70e,24,58),(0x41823a191a012cdc6740,25,39),(0x50a34c625e1aebd5433dc,25,58),(0x25f783b59d5ff13730ca6,26,48),(0xc0a4bd17a7bbfb85c642,26,52),(0x3d82cd440fa0db3c7d4da,26,54),(0xbdacc62767f797d7ddaa,27,48),(0x2331ac30f22e765034d28,29,29),(0x1c3b4e21e6a62b2d7b690,29,32),(0x5e8cb87a119b2ef8ba47c,29,51),(0xd7d9802f95c9b1378d78,29,55),(0x717961b0cbbabe92f6412,29,58),(0x47900aad4065e9e6dfde,30,39),(0x14265d408a03a6e6959f0,30,58),(0x21de7a4e2980db7510040,31,48),(0xbbac345d600aef3e6788,31,52),(0x144bd89860d9ba369aeba,32,47),(0x89b3b0af78de5a91da94,33,50),(0x19de1154384f3345dc7a,33,52),(0x5a2944e196f2bfdd4dd2,35,41),(0xfc7255699785ca91aefe,35,47),(0x283385188e32dc2414e,36,38),(0x1c5a5205979cc72869bd,38,54),(0xf391e2f527264afb19,39,39),(0xfd28b5cdfa91a0f0844a,39,43),(0x7e8babdcd0f9eadab5ae,39,46),(0x63d216082700152b1b6a,39,47),(0x4c2372a5deb6d593123,39,50),(0xe49593c3b9c1062ac783,39,51),(0x1bfda17c09699aedbeb9,39,54),(0x397e7ac70437f8461e0e,39,56),(0x297042342700a5532cda,39,57),(0x1cce01a15b69e7e6f1f1,40,49),(0x2afa4d27a8d518c0ae74,41,54),(0x615e815ee96f6cacecce,41,58),(0xdecfff7d52801094f7,42,50),(0x195b7f9819c35dfd9e903e,43,44),(0xa41a28b02d9a71b338b5b,43,55),(0x767000c1e7dee95158e35,44,55),(0x578fdad11a6b518270b7e,45,46),(0xf45a2df4e132d99ee945,45,56),(0x57fc96c00a5a835f5ec7a,46,46),(0x302b34f04398a8184327f,46,56),(0x11eeb7dbd6e67c58fad72,48,50),(0x224ecfe4456df8c30cc35,48,53),(0x1e03ac3800f81e29191e,49,49),(0x118bb133f3b3acdb2f6c8,55,57)]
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
theorem conclusion : AffineWireTree.Solves t22 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N22

namespace W113Vega13.C00.N23
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t23.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x38bc0,0x110010000211,[.raw 2 0x35f7ff5 12 0x1320201330131012c020608]⟩,⟨2,48229,0x110011000211,[.raw 2 0x35f5ff5 12 0x13202060401330131012c06]⟩,⟨2,0x186ee,0x110101201110,[.raw 2 0x35ddf57 10 0x1330224022306013102]⟩,⟨2,56676,0x1000100120100,[.raw 2 0x1fdf7df 10 0x12f0201370207020306]⟩,⟨2,99485,0x1010010000211,[.raw 2 0x1df7ff5 12 0x1300201330131012b020608]⟩,⟨2,40016,0x1000110120100,[.raw 2 0x1fd77df 10 0x12f0207040137020304]⟩,⟨2,0x21921,0x1000110121100,[.raw 2 0x1fd775f 19 0xa34052e052c052b021f061902180f0f013702]⟩,⟨2,78491,0x1011011000211,[.raw 2 0x1d75ff5 12 0x13301310130020608012b02]⟩,⟨2,0x32921,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201330224022306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t23.length) := [(25122,0,0),(49905,0,1),(48497,0,2),(49381,0,3),(48941,0,4),(48579,0,5),(50120,0,6),(49809,0,7),(49542,0,8),(49153,0,9),(49846,0,10),(50098,0,11),(49453,0,12),(6398,0,39),(25436,1,1),(48804,1,2),(49347,1,3),(49146,1,4),(49610,1,5),(49119,1,6),(48954,1,7),(49989,1,8),(48852,1,9),(49391,1,10),(49745,1,11),(48358,1,12),(25177,2,2),(49368,2,3),(49818,2,4),(50119,2,5),(48595,2,6),(48984,2,7),(49186,2,8),(49728,2,9),(48899,2,10),(48713,2,11),(49496,2,12),(24707,3,3),(49410,3,4),(49406,3,5),(49403,3,6),(49413,3,7),(49418,3,8),(49398,3,9),(49418,3,10),(49403,3,11),(49397,3,12),(0x42e62,3,15),(0x951f1,3,22),(0x6e219,3,28),(0x24f1b,3,32),(0x5d801,3,37),(15390,3,38),(25201,3,41),(0x12816e,3,46),(0x1e084a,3,55),(0x38800,3,56),(24784,4,4),(49842,4,5),(49297,4,6),(49270,4,7),(49291,4,8),(49486,4,9),(49159,4,10),(48991,4,11),(49400,4,12),(25511,5,5),(49769,5,6),(48940,5,7),(49171,5,8),(48797,5,9),(48872,5,10),(48420,5,11),(48818,5,12),(25987,6,6),(50535,6,7),(48914,6,8),(48561,6,9),(49860,6,10),(48962,6,11),(49407,6,12),(0x95b636,6,36),(0x734d0,6,39),(0x550283,6,56),(25048,7,7),(49019,7,8),(49244,7,9),(49745,7,10),(49535,7,11),(49972,7,12),(0x3587bb,7,48),(24854,8,8),(49304,8,9),(49397,8,10),(49843,8,11),(49113,8,12),(24979,9,9),(49343,9,10),(49617,9,11),(49964,9,12),(24078,9,39),(24858,10,10),(49780,10,11),(49595,10,12),(25061,11,11),(49301,11,12),(25026,12,12),(92016,18,25),(22593,18,52),(0x40a89,18,56),(71481,23,48),(0x8d69e,24,35),(0x28055,24,47),(94143,24,48),(0x2dac2,25,28),(84788,25,32),(0x98391,25,35),(0x4d884,25,48),(0x1bfdc6,25,54),(16250,27,48),(0x3e267,28,48),(54562,28,56),(28924,29,55),(0xd1d37,29,56),(82911,30,44),(0x1e0c6,30,47),(1265,31,47),(0x5dabc,31,56),(0x85804,32,36),(0xf27ec,32,56),(0x3c93ed,35,36),(0x24c88,35,39),(0x16db36,35,50),(0x2175db,35,52),(0x39725b,35,56),(0xeafa9,36,45),(0x8cf20,36,46),(0x177a6b,36,50),(0x129dcf,36,51),(0xa0930,36,55),(79733,39,43),(4860,39,45),(0x1c94e,39,46),(0x20b9c,39,51),(44690,39,53),(1310,39,54),(3734,40,49),(53157,40,50),(6118,40,52),(0x7efab,43,44),(0x6fa75,43,46),(28608,43,48),(0x131697,44,46),(0x172ff8,44,51),(92702,44,52),(0x720a1,45,52),(0x233fc,46,48),(89421,46,52),(0xb5d57,46,53),(0x4ea5e,47,47),(0x1b3fb,47,51),(0x1f786c,48,50),(0xef4dc,48,55),(0x21e60,48,56),(0x9cbee,49,52),(0x1ad2c4,50,54),(0x32dc9c,52,54),(0x19510a,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(6693,![1,-2,-1,0,-2,1,-2,4,3,3,1,-4,-4]),(1150,![15,-17,-8,0,-16,10,-17,36,27,27,14,-35,-40]),(36,![4,40,-9,0,-3,23,6,-14,12,-23,-4,0,-31]),(1002,![34,6,-35,0,-14,-27,40,26,1,-10,20,19,5]),(2924,![8,16,-7,0,-9,-28,-40,-12,16,13,3,25,-2])]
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
theorem conclusion : AffineWireTree.Solves t23 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N23

namespace W113Vega13.C00.N28
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t28.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x16b18c35b018983c60,0x110101201110,[.raw 2 0x35ddf57 10 0x1330224022306013102]⟩,⟨2,0x1b0a4b063bb5c085ac,0x1000100120100,[.raw 2 0x1fdf7df 27 0x12f020a3828360f330a3101270a230e1d0c1a0419020d64033217]⟩,⟨2,0x24729e3526bddb0850,0x1000100110200,[.raw 2 0x1fdf5ff 19 0x12f020137013602330132013104030200020f]⟩,⟨2,0x7152fcf642b27f293c,0x1000100111200,[.raw 2 0x1fdf57f 17 0x12c02013701360233013201310200020d]⟩,⟨2,0x22fba07c023933bd34,0x1010010000112,[.raw 2 0x1df7fd7 14 0x13002013a01350131020604030a]⟩,⟨2,0xd2b8b1d388c24a8a9c,0x1010010000211,[.raw 2 0x1df7ff5 12 0x1300201330131012b020608]⟩,⟨2,0x485b527c562a422000,0x110101000112,[.raw 2 0x35ddfd7 8 0x139020131020304]⟩,⟨2,0x17d310fd46ee6fa6c0,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304013102]⟩,⟨2,0x4dde661855f3f48604,0x110120001110,[.raw 2 0x35dff57 8 0x138020131020604]⟩,⟨2,0x1ec2705b1dbbf79358,0x110101021100,[.raw 2 0x35ddf5f 12 0x1360133012c060131020104]⟩,⟨2,0x38dd6b3cf8a80f78,0x110101021110,[.raw 2 0x35ddf57 12 0x1360133012c020108013102]⟩,⟨2,0x16ea69a0ed11404bd8,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013902]⟩,⟨2,0x2f70aeab6de6370bec,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020138020604]⟩,⟨2,0x98299d159c130daaec,0x110100200100,[.raw 2 0x35dffdf 17 0x13a02012801270a210a1a181946033c0d]⟩,⟨2,0x29038a78232da5580,0x110100201100,[.raw 2 0x35dff5f 24 0x13a020304012a01290128012701261421141a461901af11]⟩,⟨2,0xee49f94dd9c90f44c,0x110100100200,[.raw 2 0x35df7ff 20 0x13a02013701360135013301310130012c040310]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t28.length) := [(0x24bd67d4f847666044,3,38),(0x4c9c909f7e795f9900,3,39),(0x38d167e9c037933200,3,42),(0x70e96de34d62a75bd8,6,39),(0x2afa742cccc811be0e8,13,43),(0xc6e5a3740c3ee28ce0,13,44),(0x1f9284affdcfc338,13,51),(0x6ff791f0cff6dec6b8,13,53),(0x1fe3484e548bc6a470,14,29),(0xcfb8e40dd3dc194d14,14,44),(0x1ecd38cb6dc7b1b6270,14,48),(0x9315eb54ce70289df8,16,50),(0x93937ce4e90f3bc9c4,16,51),(0x5e3bd413e63a609148,17,29),(0x6a52db645a6a05b04,17,39),(0x4a0dc9061ef3cd4388,17,56),(0x21bae6f7820acd094,18,39),(0xd1a40f052d638808b8,18,48),(0x4ba528b2f5a750c940,20,55),(0x21e913d976c869bfb8,21,29),(0x8838d28693d0ab685e,22,56),(0x2bec339e2e7ba9afe0,23,23),(0xbd9264fed8fd90530,23,31),(0x1308639dbbbb604cb0,23,36),(0xd63fd3fefc788e0d24,23,46),(0x91d5f8c3f5698b4dbc,23,54),(0x25d294597ad3a864a0,24,46),(0x7499a322f44bc5af6c,24,56),(0xbeb69155010502ee70,25,25),(0x5606a78d45d4fca188,25,46),(0x400179ab134d52c08,26,29),(0x183c63ee50a2f7517c,26,47),(0x592a7e79799e4b9900,26,48),(0x87a5a4a262da5f5e40,27,29),(0x7e624fffb095dc90bc,27,48),(0x735c400362d3d93066,27,56),(0x8e7420b83e14dd0030,27,58),(0x125e92cf0acaa48f452,28,56),(0xa9353a9f60ce7709b0,29,32),(0x30948c24bf3aa1434,29,38),(0x8e436b33385426b644,29,55),(0xd1eff282dc31005b14,29,58),(0xec16ad6eb0f81a07c,30,47),(0xe3a5d7c6114529f698,30,48),(0x6da75a93c868f5de74,30,58),(0xe2ef7a18e0f5f25bc0,31,36),(0x363fbfeca8b3e83518,31,48),(0x46f4311159167b0984,32,47),(0x2d58c94c12a74f9110,33,47),(0xf62cb9e31dcbccd37e,33,56),(0x50d11b73ad9387d38,38,48),(0x1c44beb9ad0c861aea,38,58),(0x6321e19b4d9f83539e,39,43),(0x1c1381b58cfa6be106,39,45),(0x4706d42541e3697190,39,49),(0x4cf8b65a1461959e1e,39,51),(0x104830ab0946759bac,39,53),(0x401a166750b149ef9c,39,54),(0x54ab498ae5b4e80d14,39,55),(0x118a7944007b5890f6,41,51),(0xbecf343d1f1b06a56,42,48),(0x8004faedb3f53dd94,42,56),(0x97f3468061bab804502,43,44),(0xe2a1c01d17cde2ff8,43,47),(0x1a15b497e0f56010ab,43,56),(0x35ad9b4c3709ea4d9e,44,50),(0x3fa0a789790c98a7f88,44,55),(0x5130a7d7511cd7b1d,45,56),(0x20c1a258cf178d415cc,46,46),(0x11c60d911c113cec74,47,50),(0x19aff141dca90d52b4,50,52),(0x1bffb01b6caf6aff196,50,58),(0xa2e4c4bb69b8172ad0,52,53),(0xfcda721cb960b0a1a,54,58),(0x13677c3f2a5730df54c,56,58),(0x101f35aa79cbcaf62ba,58,58)]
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
theorem conclusion : AffineWireTree.Solves t28 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N28

namespace W113Vega13.C00.N29
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t29.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x15714775,0x1010010000211,[.raw 2 0x1df7ff5 12 0x1300201330131012b020608]⟩,⟨2,0x2d26808,0x110101001112,[.raw 2 0x35ddf57 8 0x139020304013102]⟩,⟨2,0xd5ce5a8,0x110120001110,[.raw 2 0x35dff57 8 0x138020131020604]⟩,⟨2,0x4ffef60,0x100100121100,[.raw 2 0x37df75f 23 0x12b024b3a6430192e0128012703263223281d14197d13]⟩,⟨2,0x3195e3b,0x1000100111200,[.raw 2 0x1fdf57f 17 0x12c02013701360233013201310200020d]⟩,⟨2,0xe7bdae,0x110101021110,[.raw 2 0x35ddf57 12 0x1360133012c020108013102]⟩,⟨2,0x2d38aa2,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020138020604]⟩,⟨2,0x164513,0x1210010101100,[.raw 2 0x1df775f 8 0x134022304013502]⟩,⟨2,0xa0f59dc,0x110100120100,[.raw 2 0x35df7df 28 0x6432642f192e192b012801270326322364221420281d01af17013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t29.length) := [(0x5b2f9,0,0),(0xb5f08,0,1),(0xb64d0,0,2),(0xb6474,0,3),(0xb5c07,0,4),(0xb5fe5,0,5),(0xb5ec1,0,6),(0xb6291,0,7),(0xb6066,0,8),(0xb627d,0,9),(0xb6580,0,10),(0xb64d1,0,11),(0xb63d0,0,12),(0x5b774,1,1),(0xb6020,1,2),(0xb6458,1,3),(0xb6613,1,4),(0xb6305,1,5),(0xb643f,1,6),(0xb682d,1,7),(0xb5c7a,1,8),(0xb5e53,1,9),(0xb5d76,1,10),(0xb5e77,1,11),(0xb6232,1,12),(0x5b1d1,2,2),(0xb6324,2,3),(0xb5eb5,2,4),(0xb6059,2,5),(0xb60d7,2,6),(0xb61f5,2,7),(0xb60c8,2,8),(0xb617b,2,9),(0xb63a2,2,10),(0xb63a9,2,11),(0xb6342,2,12),(0x5b210,3,3),(0xb5f59,3,4),(0xb609d,3,5),(0xb60d1,3,6),(0xb64d5,3,7),(0xb5e61,3,8),(0xb60cc,3,9),(0xb631a,3,10),(0xb6227,3,11),(0xb6314,3,12),(0x27647b8b,3,36),(0x4e999e12,3,45),(0xc60d28bb,3,47),(0x48e65b6e,3,49),(0x8bd9aa7,3,52),(0x1b64e7a27,3,53),(0x46c06984,3,54),(0x5b534,4,4),(0xb6542,4,5),(0xb651e,4,6),(0xb5fd2,4,7),(0xb6529,4,8),(0xb6224,4,9),(0xb5c59,4,10),(0xb600a,4,11),(0xb6043,4,12),(0x5b1d6,5,5),(0xb629a,5,6),(0xb61ac,5,7),(0xb6341,5,8),(0xb6338,5,9),(0xb607f,5,10),(0xb60b2,5,11),(0xb60c7,5,12),(0x5b365,6,6),(0xb6200,6,7),(0xb6379,6,8),(0xb5f48,6,9),(0xb603f,6,10),(0xb5fa8,6,11),(0xb6137,6,12),(0x5b546,7,7),(0xb5c3b,7,8),(0xb60dc,7,9),(0xb64ed,7,10),(0xb5d78,7,11),(0xb60ed,7,12),(0x5b3db,8,8),(0xb63ab,8,9),(0xb609c,8,10),(0xb62ef,8,11),(0xb6138,8,12),(0x5b313,9,9),(0xb6369,9,10),(0xb627c,9,11),(0xb60cb,9,12),(0x5b41b,10,10),(0xb60f9,10,11),(0xb6154,10,12),(0x5b399,11,11),(0xb6489,11,12),(0x5b205,12,12),(0x122c7c2,14,56),(0x87902a9,17,47),(0x224e7721,17,56),(0x50848e6,18,47),(0x18605045,18,56),(0xfc39c06,24,35),(0x120f147,24,39),(0x17b9809a,28,46),(0x1aa17a48,29,43),(0xfa720d7,29,45),(0x1f5c3d4f,29,46),(0x31ff4ee,29,49),(0x3ccfa35e,29,50),(0xd8a2d45,29,51),(0x3e588042,29,53),(0x227f6ab,29,54),(0x29eb7197,29,55),(0x1a68f00,31,39),(0xa3f41cb4,34,48),(0x1957d1c7,34,51),(0x220f9810,34,54),(0xc28e38f,34,58),(0x53f8be86,35,43),(0xb6d95d85,35,51),(0x12b4c56a,35,53),(0xdaa8bf63,35,55),(0x3b1425b1,35,56),(0x28b259ea,35,58),(0xa6e1a6c,36,46),(0xc155cfd5,36,48),(0x4d0e99a,36,54),(0x2baf3ac,39,45),(0x473bb72,39,46),(0x3a29441,39,50),(0x5aaa1b9,39,51),(0x4225086,39,53),(0x4662b1,39,56),(0x20729d6,39,58),(0x1f8f860a,43,44),(0x12dd3e42,43,46),(0x29d6b3b5,43,47),(0x218c0879,43,48),(0x3deda211,43,52),(0x5689e94,43,54),(0x62d922ee,43,56),(0x61276fc,44,45),(0x25b4884b,44,49),(0x4edd4ba,44,52),(0x1d4620c8,44,53),(0x8c30c9e,44,54),(0x231c1cc8,45,46),(0x5fb733c3,45,48),(0x1fb5ce84,45,56),(0x332ef86a,46,46),(0x384e91e7,46,50),(0x52564b3,46,54),(0x3b56361,46,57),(0x22f8a7e8,47,50),(0x4423250c,47,51),(0x7d0acaf0,47,55),(0x44b9393f,48,50),(0x518edd11,48,53),(0x434a823f,49,56),(0x56141735,51,52),(0x3f412d04,51,56),(0x380bd5c1,52,53),(0x14ab587b,53,54),(0x3a3e62d7,54,56),(0x39d53fc5,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(39937,![25,-40,9,1,-25,-4,-32,-16,7,24,16,23,7]),(0x8dc785,![1,-4,-2,0,-2,0,4,2,3,-2,3,-4,-1]),(0x1e11d,![11,-2,10,5,-12,-17,22,-25,11,-40,-18,21,29]),(0xa570a,![13,0,16,8,-8,-13,-11,-28,-7,-10,-18,40,20]),(0x8ef2a,![8,-40,10,-4,-22,-9,8,-7,13,-1,27,0,-4]),(0x280018,![22,21,13,25,-36,-14,-11,40,-38,-11,23,-6,7])]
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
theorem conclusion : AffineWireTree.Solves t29 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N29

namespace W113Vega13.C00.N30
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t30.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x15ebcbe8a92b34510fbf6c,0x210010000111,[.raw 2 0x3df7fd5 25 0x132020a390a360a350533142c01270a23021d0812020d1e15]⟩,⟨2,0x14a122216db77355b9a910,0x210010001111,[.raw 2 0x3df7f55 25 0x1320203040a390a360a35142f01270a23041d0612020e1913]⟩,⟨2,0x270f9e9d2dcc33eeaa6106,0x1010020000111,[.raw 2 0x1dfffd5 31 0x130025f39053728363c352d2b02270220021f121e081c0e1b10170411731b]⟩,⟨2,0x4aed8ddde70b98214bae2e,0x2010010000111,[.raw 2 0x3df7fd5 25 0x130020a390a360a350533142c01270a23021d0812020d1e15]⟩,⟨2,0x1d29012d7fcd7632cc3854,0x2010010001111,[.raw 2 0x3df7f55 25 0x1300203040a390a360a35142f01270a23041d0612020e1913]⟩,⟨2,0x73847c64a4a254b21c486,0x110020000111,[.raw 2 0x35fffd5 27 0x1320228391936282c03270421061f101d0a190a1814171e065a17]⟩,⟨2,0x5d7e05913cc6d14e04ca0,0x1020010000111,[.raw 2 0x1ff7fd5 25 0x1300201e13902290b27022614215a205a1d6e1c141a03f413]⟩,⟨2,0x1569def3e0d015223233b0,0x1201101110000,[.raw 2 0x1f5d5ff 25 0xa390a360a35142f01270a23041d0612020e19130132020304]⟩,⟨2,0x8c495bc2e0fa323bc1632,0x100101111200,[.raw 2 0x37dd57f 12 0x12b02060401330131013006]⟩,⟨2,0x1bd00d9398865a0ed41d18,0x1001010121000,[.raw 2 0x1f7777f 30 0x13902643202932f072a032901fa214620281d461b1e1a2819460d05d517]⟩,⟨2,0x1307ad33c0cef3a413245a,0x110120001110,[.raw 2 0x35dff57 8 0x138020131020604]⟩,⟨2,0xf4c2392cb5e25c0f3d308,0x110121001110,[.raw 2 0x35ddf57 8 0x138020604013102]⟩,⟨2,0x44fa490c5fd30ea37b38,0x1001121110000,[.raw 2 0x1f5d5ff 29 0x1e390a3719362d2f0227041f0e1d041b061902180e173c170132020304]⟩,⟨2,0x6d26de536adbd8567dc72,0x1011010000211,[.raw 2 0x1d77ff5 12 0x1330131013006012b020604]⟩,⟨2,0xf46767f35e67559174220,0x1000100110200,[.raw 2 0x1fdf5ff 19 0x12f020137013602330132013104030200020f]⟩,⟨2,0x47cf180d480d58e6ef3b72,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020138020604]⟩,⟨2,0x181018d83b2a53738c36a2,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c0205393736053305320227161d141a02193c11]⟩,⟨2,0x26481a0678dca97f0f5e8,0x100100121100,[.raw 2 0x37df75f 23 0x12b02053905330a30052e021d02190217040d0a060f13]⟩,⟨2,0x1963f9bead3d3993938f86,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201330224022306]⟩,⟨2,0x1018460896843af8304f02,0x120101110001,[.raw 2 0x37dd5fd 31 0x23360a30192f012a6424502304200c1d161c021302125f1701390133013006]⟩,⟨2,0x597fea599ebfa55cdbbc8,0x1010010101120,[.raw 2 0x1df775f 14 0x13901330130022402230a013502]⟩,⟨2,0x223a12fdad06a8f39dfb9a,0x1210010101100,[.raw 2 0x1df775f 8 0x134022304013502]⟩,⟨2,0x16747d6c03d0750b1fa5c2,0x110101021100,[.raw 2 0x35ddf5f 27 0x1360133012c0605390538053105300a22021d021a041902131413]⟩,⟨2,0x690d8deacb4942fe55f1a,0x1000010121100,[.raw 2 0x1ff775f 33 0x139013701360132022c0203020d012a01290128012701261421461d141a01af11]⟩,⟨2,0x1fd06b6a61d0690bfe30f0,0x1001010121010,[.raw 2 0x1f77777 14 0x13902010401360133012f020008]⟩,⟨2,0xdd666edcb8025303ff226,0x110101020100,[.raw 2 0x35ddfdf 27 0x1360133012f060f39053505320a2402210219041602120a010f13]⟩,⟨2,0x20b9cc464b1764bc01404e,0x101101010021,[.raw 2 0x375ddfd 14 0x13502013901330130022402230a]⟩,⟨2,0x1719823ecd76463427b96,0x1001010020011,[.raw 2 0x1f77ff5 26 0x1390135013006012a012901280127012614214620141a01af11]⟩,⟨2,0x65a4b92c2a9374bc842e,0x1001011020011,[.raw 2 0x1f75ff5 27 0x139013501300206080534052e0a2b0a220420021d0216020d1411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t30.length) := [(0x8e9e9edc1953dc3a0ab00,0,39),(0x67f15fe74e6fff3bbffe2,3,41),(0x45c44668730efbb7734dec,13,18),(0x1f052c02cde9ce2d57fd04,13,43),(0x13d1cf7cade835929f10c,14,14),(0xc1897296790c139e7502c,14,33),(0x580cca83ead203b580f010,14,48),(0x14ac34899895733c1d273c,16,26),(0x199cfbf01bafa79bfe08ca,16,43),(0x2e1c705f7a8704ee057eea,16,50),(0x16521308bfbf67dfd536a4,17,17),(0x312a129ee045761adaf968,17,19),(0xb0be62892c6b6f81b78908,17,44),(0x76bcf839b73cd080aa4da,18,39),(0x919751324cb33fff4a06,18,52),(0x9a4cd810a094b08302ee8,19,19),(0x491c7c845806a9db98cf98,19,44),(0xde4897df165ebe4789de6a,19,53),(0x5cd659327619e66128c94,20,30),(0x41f62e8f2f56e9e8ab8bac,20,46),(0x4e15d48fd03c5d56e17624,21,29),(0x5296dfa1c5d59e06948,21,39),(0x1d5fa4e5136438ed112912,21,46),(0x3c97bd056e95058db537ae,21,57),(0xcbddb392cb916e01f0d68,22,25),(0x1218e61347e976544f5978,22,29),(0xe548a271f56baf73f4684,22,30),(0xbeb10b4bed21bd9781e58,22,39),(0x9c5bcaf9f45f7057eca274,22,54),(0x65dc198de58bdc5fdda7c,23,30),(0x1f9cacadf9315886ba2794,23,54),(0x405e81be47d462037e06c,23,57),(0x18594cccbfa8c62ae291e8,25,25),(0x2d62e2f895e519b773a5c,25,28),(0x14146d49a9824d0f7820fa,26,47),(0xb6a0dce0514741457046f6,26,48),(0x16920665095b5efd3b00e8c,26,57),(0x62a0cb543540a106b5ca6c,27,29),(0x22fe5e8c7fc766ed1fc98,27,39),(0x4d3d2f243b858125670f3a,27,46),(0xfbb07a63b568e2c77f8c0,28,29),(0x319058fbbb7eca5a413c80,28,46),(0x635b0711506b8f8808e29c,28,47),(0x5861686cad39cadd25b20,29,29),(0x84db3dfd5717cff7973926,30,47),(0x1633ecbcacecaa426f4ad4,31,39),(0x15c7f3306b79c06de3bc1c,31,40),(0xe43fd2dc96fbe088e65f26,33,50),(0x240ac181f672eaf81553c4,35,38),(0x1b022dd40762477495222c,35,41),(0x81bc404cb97ba96e5c9a0,36,42),(0x13dac0fe3c38a4d77e4232,38,47),(0x1c9d111c4d701ac73a507b,38,51),(0xd9fe6a07c915aa0a3f7f4,39,43),(0x4f5fa5c66e8e65ffe72e8,39,47),(0x22f09123b3229b10e30505,39,50),(0x6b80d75e3d0eff46a9476,39,53),(0x309780de0e922fc368d494,39,55),(0x21551d27d28b898e3f6c6e,40,57),(0x107224e75b9aea6d1b10c,41,43),(0x1c543beb4b6cb829221ca4,42,48),(0x22da132492d34f570ab8b,42,54),(0x3043d181795e153bf1eb47,42,57)]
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
theorem conclusion : AffineWireTree.Solves t30 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N30

namespace W113Vega13.C00.N32
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t32.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xdc01594fc291b90efd028,0x110101001112,[.raw 2 0x35ddf57 14 0x13801330132022402030a013102]⟩,⟨2,0x16dace92882669943e130,0x110101000112,[.raw 2 0x35ddfd7 14 0x138013301320224080131020304]⟩,⟨2,0xeb89653f6c32b6e1ea294,0x210010000111,[.raw 2 0x3df7fd5 25 0x1320232393238323519341931192c192b012804270a184b15]⟩,⟨2,0xaf06c223037ff5c8ea8d0,0x110010000211,[.raw 2 0x35f7ff5 25 0x1320201963819373233322c04270126322132180a1701c813]⟩,⟨2,0x1e234a5caa03b72769a7c,0x110110001112,[.raw 2 0x35d7f57 25 0x5390a350a320f2d0a24021f021a041402100a031e15013802]⟩,⟨2,0xea960e3ac1b567707bce6,0x110110200110,[.raw 2 0x35d7fd7 33 0x64321931192f192e192b0129042732243222141e141d0a190a187d1b0138020304]⟩,⟨2,0xe58336766ae33e765c5da,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020539193605330532053101270a1d081a021902181e15]⟩,⟨2,0xc625129cf3dbf9c85b2c,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c021e3805371e3628332832053101270a1b0a1a02174115]⟩,⟨2,0x848068a87775d98eac308,0x2000100111100,[.raw 2 0x3fdf55f 27 0x12c0205390a3805360a35053405320a310a300127021d14030f17]⟩,⟨2,0x4d18c11abdc233c6cb014,0x1020010000111,[.raw 2 0x1ff7fd5 25 0x130020a39053805360531052e052b0127041d041c04181415]⟩,⟨2,0x56830d0badce6841b49f2,0x1010010000211,[.raw 2 0x1df7ff5 31 0x130020f381e37193605352d33372b081c021b041a06180417021204114b1b]⟩,⟨2,0x228122a7c9de70d304f6,0x100100121100,[.raw 2 0x37df75f 33 0x12b027d394b384b36323301af3004270126321d28193c1814171414140d01e11b]⟩,⟨2,0xe792784ddf4a78a617302,0x2010010000111,[.raw 2 0x3df7fd5 25 0x1300232393238323519341931192c192b012804270a184b15]⟩,⟨2,0x19c887d0274b573e63c58,0x1001010211001,[.raw 2 0x1f77d7d 25 0x13102030405390f380a350f32052f0a2e01270a24021e0f13]⟩,⟨2,0x74327b6f59cae91fc748e,0x1001010120001,[.raw 2 0x1f777fd 29 0x131020191391e371e3619331e32552f05271c210a1f181d3018019617]⟩,⟨2,0x3065455a34e01764eb666,0x2001010110001,[.raw 2 0x3f775fd 25 0x131020f390a380a350a3405330a30052f0a2c0127021f1415]⟩,⟨2,0x11d65705c485788ad6f60,0x120001011011,[.raw 2 0x37fdd75 29 0x139021e380536053228311e300f2f1e2e192d04270e1d041b0a183c19]⟩,⟨2,0x100110e3b4c25d8203e2d6,0x110001021011,[.raw 2 0x35fdf75 29 0x1390201af3201fa2f072a03290a26461d1e1b1e1a461901f01805a315]⟩,⟨2,0x37a88a2122f62a1d1a25c,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b0205390a3805360a35053405320a310a300127021d14030f17]⟩,⟨2,0xc218238ba70a230a5250e,0x101101020011,[.raw 2 0x375dff5 35 0x1350201fa397d36643101fa307d2e7d2c0827072601fa230a1964180a160a1003901b]⟩,⟨2,0x80c64e8a1cdd522e136e2,0x1021110100100,[.raw 2 0x1f577df 29 0x1e380536053228311e300f2f1e2e192d04270e1d041b0a183c19013902]⟩,⟨2,0x9afd48563a0b805f18b8,0x201101010011,[.raw 2 0x3f5ddf5 8 0x135020134022304]⟩,⟨2,0xaa937332cdf0331d3e39e,0x210001011011,[.raw 2 0x3dfdd75 25 0x139020a380a3505340a320a31052f052d052b012702180f15]⟩,⟨2,0x5eed48da6abfa7074ea28,0x1001001211001,[.raw 2 0x1f7dd7d 33 0x13802030464321931192f192e192b0129042732243222141e141d0a190a187d1b]⟩,⟨2,0x1dff812a8c0b77c24a250,0x1101011020011,[.raw 2 0x1775ff5 14 0x13901370135013401310a012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t32.length) := [(0x3b2ddfe34ff6da49867b8,3,38),(0x3a654f233d320f013d0f4,3,40),(0x5ef85723f429ab70c6f8c,13,43),(0x2428b65fca4fecca63181e,13,50),(0x288552461c2bafa54579e,13,56),(0xd500b02564f8fe324986,13,57),(0x49293d2c9a2e4d8fedac8e,14,57),(0x26e3610060de7452fc173e,16,43),(0x2c2565e9f114d68a44b788,16,50),(0x1f725478211578dba1ed96,16,57),(0x34cc7ba3c763c33dd1dc,17,39),(0x219e4364410e2607c2a478,17,43),(0x60c86dc09e84c1444bf9d0,17,47),(0x109bf0d842577579e6d2ac,17,52),(0x6e730e4b0044a58ea14b0,18,29),(0x52a611d1e24023436c4c,18,39),(0x82ed5cd441ea48d96da8e,18,52),(0x2ed5aa9e7860111785bda,18,53),(0x292ad4f3c999e0b1bde2c,19,39),(0x96dba7d6a16b8dc856014,19,47),(0x1586572d36b0f249044960,19,53),(0x2d1b6e7dc810c8314c8c34,19,57),(0x6788343284d4c2006f3c0,20,45),(0xe4bd05cf6822c51a7f558,20,46),(0xa3c11a07badd6bfc10108,20,50),(0x16cbb375d11eefa44cc464,20,54),(0xa924596ad654088f1b612,21,49),(0x1469fbc826bb4e90dd354e,22,50),(0x287e24a1cf2aafbac31a6a,22,52),(0xe1af5f0cd5356b0b2372,23,39),(0x18d72db9a3856a738d13d6,23,49),(0x3202dece8e43c549876ef6,23,54),(0x43c6ddcc9cade7973fbc62,24,56),(0x7e92882522fb38eb57e58,25,25),(0x21a4adb9835450a30c62c,25,39),(0x411b523f7751e8a2a39c,25,42),(0x34532df4bd0194441c81bc,25,50),(0x347c8cfb3b7b9d07853a60,25,56),(0x5786a246e9351fcb87ed0,26,39),(0x19a28a41165e668a172d1a,26,49),(0xcfffc1e7d690d484f372a,26,50),(0x2b2a0eeb30fd4cd3e9280,27,39),(0x96c98baae9ac971cfa614,28,29),(0x16c79f955919407c7eb84,29,29),(0x1967be58f461f2077b2388,29,30),(0x20d07dd8a4643dfec71a0,29,31),(0xb5576266beebc18ee6318,29,33),(0xd316da2b4874eae4b9a6,30,39),(0x2f6becf4f57c380e440bbc,30,46),(0x5a7708667df29260d6f8,31,39),(0x9bfd5003d32208377f0d6,31,46),(0x46025a5a1a9153c2d3d6b4,31,47),(0x256721bfe3c5b2c89ba9b4,31,54),(0x288c92c71c3016f99476c,33,39),(0x316119c3f49cfdfd624466,33,50),(0x2656c88351854b97e65aa,36,40),(0x54696a5517d6ebc24814,38,39),(0x13427f51e6a5439e627a2,38,48),(0x490b448ce12a861c1df1,39,39),(0x68b62cad1f42226914d4,39,42),(0x5c65f63d2d12149b0822,40,45),(0x28304572734627068db07,40,46),(0xb6c24f074a175d68a1e2c,41,50),(0xbb78ddf66424bc52000cd,41,56),(0x1c60e0b5c641dff103f97,42,47),(0x46e8a7493c4f2fd85f362,42,48),(0x313746576443f009125b18,53,56)]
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
theorem conclusion : AffineWireTree.Solves t32 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N32

namespace W113Vega13.C00.N34
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t34.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x37ea6af877272b4701988ae,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x49280467d7e84fa8325718,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13a02012902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17]⟩,⟨2,0xa41264a6cc45ac64ee3aba,0x100100121100,[.raw 2 0x37df75f 34 0x12b0232384b361e330182301e2e192c0427321d2a191e180217180d01fa0301a01b]⟩,⟨2,0x6b8c90c1d4457a21249e7e,0x1000100110200,[.raw 2 0x1fdf5ff 27 0x12f021e3805371e364133233205311e2d01270a1a0c1950034117]⟩,⟨2,0x66d5d83c9a21e165365e80,0x1000200110100,[.raw 2 0x1fff5df 27 0x12f020f3a0538053605330a3205310f2d01270e1d081946031917]⟩,⟨2,0xab92a05cf5ef92980e8a02,0x110110200110,[.raw 2 0x35d7fd7 34 0x4b3a1939029332192f642e01962b072908271e1e281d2819141402c5190138020304]⟩,⟨2,0xcc50bbb8f79518fa49d61c,0x110101001112,[.raw 2 0x35ddf57 14 0x13801330132022402030a013102]⟩,⟨2,0x35a96ca9ecc6000fc6d808,0x110101020110,[.raw 2 0x35ddfd7 14 0x1360133012f0201080131020304]⟩,⟨2,0x8f1fd55d37ed9bee47d4c0,0x100200111100,[.raw 2 0x37ff55f 27 0x12b020f3a0538053605330531193001270e1d0219061714031917]⟩,⟨2,0x8d15fe1491f7e1da39ac78,0x110101020100,[.raw 2 0x35ddfdf 14 0x1360133012f0601310203020106]⟩,⟨2,0x30fd0d721066ad9ee3642e,0x110101021100,[.raw 2 0x35ddf5f 12 0x1360133012c060131020104]⟩,⟨2,0xd6a1e719375f705b23f240,0x110010001211,[.raw 2 0x35f7f75 36 0x13202030401f03801af3701a03302de2f072626212c1d201b261826170c150c11049c19]⟩,⟨2,0x1786d2515050e40f708626,0x111201010001,[.raw 2 0x357ddfd 34 0xf394b381e36193419330531052e2d2d052b0126341d061c041801911b013a020104]⟩,⟨2,0x2ac90a3b8ac3b9d0830d94,0x111001010211,[.raw 2 0x357ddf5 23 0xa3805360f330a32052f0220021d041a020d0f13013a02]⟩,⟨2,0x1407fe55d6c772ba23c95a,0x111021010011,[.raw 2 0x357ddf5 27 0x1e3605330a3201270a230e1d081a04190418020d14032817013a02]⟩,⟨2,0x12245cb56b05a2a6b0de28,0x111011021011,[.raw 2 0x3575f75 27 0x1e3605330a3201270a230e1d081a04190418020d64032817012f02]⟩,⟨2,0x43133e501a42394986696,0x1001010111002,[.raw 2 0x1f7757f 14 0x131020304013801330132022408]⟩,⟨2,0x574e9af19afd0b2f89e4c8,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13102013a01360133020108]⟩,⟨2,0x3d57a5faf89a1fcf839cf0,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201330224022306]⟩,⟨2,0x59ca938b36d161d5d6acae,0x1000010100112,[.raw 2 0x1ff77d7 29 0x13a013801320201080a38053605340533052d061d021c02181e031413]⟩,⟨2,0x4b996605c03a965d15d7ce,0x1020010001111,[.raw 2 0x1ff7f55 23 0x130020304053805360f31052e052b01270420081d1411]⟩,⟨2,0x13f31f066fd6fca6fac5f38,0x1010010001211,[.raw 2 0x1df7f75 25 0x13002030405391e381e37053605333c2b01260c1d0a1b3c13]⟩,⟨2,0x40308d6b8d3e52792b29a,0x1011011200011,[.raw 2 0x1d75ff5 30 0x643a7d3832367d300328072764231e1e5a1d32193216640301fa19012b02]⟩,⟨2,0xb216a1ddf601c6223a6a0,0x101101011012,[.raw 2 0x375dd77 38 0x13502030401fa3a4b3903a93803a93203903001af2e032a0d2804270196233c201e16058a19]⟩,⟨2,0x230751d97ab7799f03765e,0x1011211000011,[.raw 2 0x1d75ff5 27 0xf3a0538053605330531193001270e1d0219061714031917012b02]⟩,⟨2,0x9e5b1b38919cf161f9c08,0x1001001111002,[.raw 2 0x1f7d57f 25 0x138020304053a19353732192f192d01290a1f021d0a145013]⟩,⟨2,0x70c387d98a89b25eae0cb2,0x1001002110001,[.raw 2 0x1f7f5fd 12 0x13802013a01360133020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t34.length) := [(0x149827047fce968251cc458,3,38),(0x1a6e982ef9f4b12a8aa6d20,3,40),(0x130753dae64f940e0307b06,3,42),(0x15b93981658c270e88a3c8,13,18),(0x61eae5e32663c8f81fad68,13,35),(0x2da59e6df04daead99b2d8c,13,43),(0x16d3293b062b0c37b14de8,14,39),(0xf4dbec1b09e6ec22d2f28a,14,50),(0x18ef953f5c3f21206f8e638,15,48),(0x1417752dcb12ff14ad44b0c,16,43),(0x214bfc682a0fd7d56199e48,16,48),(0xeaca04c1b810fe62a44160,16,50),(0x1909cc921bf4eb29902e90,17,39),(0x12df08a266979c713b74386,17,43),(0x867be457fdc377ec0750918,17,44),(0x36c4c7c4649f9b4ebf8c412,17,50),(0x20eac2fc97c1f19cffd4e24,18,48),(0x4875e115033405d9b42aec,19,43),(0x6abd193fc3c7b9bf91d644,19,50),(0x2c30fe0c28e68a9fafcd550,20,50),(0x2ce568b07928824c28cf8c8,24,35),(0xaab866a2c24e9d333f950,24,39),(0x8cfff7addf711081a3e200,24,56),(0x80aac8f4cd068fa0457440,25,25),(0x28de7628580c37ef0bc724,26,48),(0x710296befc77fe83998d8c,27,29),(0x183300b769b498d7dec59c,27,39),(0x194ec7350c8a61b370f232,27,46),(0x23d80e83a97deda9a72b888,28,29),(0x3a171d95cb1fa66f60a9960,28,51),(0x34fd080f818acbee5678698,29,29),(0x32dc61442eac0141a99e20c,29,32),(0x1c348d86c7bdaea79d38abc,29,43),(0x315cafffa0c464c04c43044,29,57),(0x5e13d1bea1906c7db627be4,30,46),(0x1591f1b7d05d46f41a84d7c,30,48),(0xfb0f593f2808f005d881e,30,58),(0x146d28f26bcbc6751f7754,31,39),(0x13075f10e8cd8315460a3d8,31,48),(0xaacb1a92f2c23be81195f2,32,51),(0x23346ef890625136cdd3958,33,35),(0x234aed8ec60c8a9ec6d104,33,39),(0xd29145656ba59a7d3f4746,33,43),(0x440a8394afa0cf37fe8e82a,33,50),(0xb8fef675054f21c03bda80,35,38),(0x13fd2cef9d082d3f758e2e2,35,41),(0x558201f689432f8287ff1,38,39),(0x518f98eb5719abf3853b83,38,58),(0x114b8c02d75879804914c,39,39),(0x545c63a35697415b7207c6,39,43),(0x18b19f9a4138bc8bd8ddb0,39,47),(0x8b4e9e54adb3e8dbd3c276,39,53),(0xaf55defb7729ee264e65e3,39,55),(0x4a895df82206bb01bf3a6a,40,54),(0x1ce63c1ec874c4a4806539,40,55),(0xb915aa29cb2497f8324402,40,58),(0x1c23f327398d8ba23c628,41,51),(0x514a072f0d5533e407b7fe,41,55),(0x75c8d01ebce736bd2ddb18,41,56),(0x2ccf50c492a1afe8dcea19,41,58),(0x4835b00c4ad3c3373477fb,42,48),(0x5085fd9cfbbac680b96a90,42,50),(0x1aed459df2cf3f0a51667c2,46,46),(0x6d6980362223af6cb1a424a,46,57)]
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
theorem conclusion : AffineWireTree.Solves t34 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N34

namespace W113Vega13.C00.N35
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t35.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x2e4b5ea958e9f263f4e6,0x1002110101100,[.raw 2 0x1fd775f 8 0x139020304013a02]⟩,⟨2,0x6e1dcf1159b755b41f4,0x1001210100100,[.raw 2 0x1f777df 10 0x13902013a0224020306]⟩,⟨2,0xdd586c4162ed77b9a0e,0x1000110120100,[.raw 2 0x1fd77df 32 0x7d3664347d3203c22f042901273224281f281e5a19018c1804bf17013a020304]⟩,⟨2,0x2504232435960f830df6,0x110110200110,[.raw 2 0x35d7fd7 33 0x193901af3219314b2e642b0329072764240a1e141d1e190a1401c8190138020304]⟩,⟨2,0xdb83505ddd6d612148a,0x1000100110200,[.raw 2 0x1fdf5ff 27 0x12f021e3805371e364133233205311e2d01270a1a0c1950034117]⟩,⟨2,0xd174ba42b677e8fe984,0x1000100120100,[.raw 2 0x1fdf7df 23 0x12f02053a1936053201270a1d081a0219021846031e13]⟩,⟨2,0x638a4e5904d221dbdc0,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02053a1936053201270a1d081a021902180a031e13]⟩,⟨2,0x34991c97cd12440d6cea,0x110201010011,[.raw 2 0x35fddf5 10 0x13a0224040139020304]⟩,⟨2,0x1be8f6c30bd98388ecf4,0x110101001112,[.raw 2 0x35ddf57 14 0x13801330132022402030a013102]⟩,⟨2,0x3f13287f746ab43c4406,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201330224022306]⟩,⟨2,0x2bd415146c80632834ac,0x110010000211,[.raw 2 0x35f7ff5 25 0x1320201963819373233322c04270126322132180a1701c813]⟩,⟨2,0xdaed1cf3be9c4177c5c,0x110010001211,[.raw 2 0x35f7f75 36 0x13202030401f03801af3701a03302de2f072626212c1d201b261826170c150c11049c19]⟩,⟨2,0xcb165d73b0c164ecffc,0x1001010120001,[.raw 2 0x1f777fd 12 0x1310201360133012c020108]⟩,⟨2,0x3e132d876001ba417e,0x1001010121001,[.raw 2 0x1f7777d 14 0x13102030401360133012f020108]⟩,⟨2,0x1c37ad51a083072f8d2,0x112001010011,[.raw 2 0x35fddf5 8 0x13a020139020304]⟩,⟨2,0x8082975b3e9ef2f7a6a,0x112001011011,[.raw 2 0x35fdd75 8 0x13a020304013902]⟩,⟨2,0x27245d4f853ef0404aa,0x1210010101100,[.raw 2 0x1df775f 8 0x134022304013502]⟩,⟨2,0x1c6c18522a793422c458,0x1010010000211,[.raw 2 0x1df7ff5 31 0x130020f381e37193605352d33372b081c021b041a06180417021204114b1b]⟩,⟨2,0x14b77a8d315bfce27cc,0x1001010120011,[.raw 2 0x1f777f5 12 0x13102010401360133012c06]⟩,⟨2,0x1862b215a94b56ffa9e6,0x1001001211001,[.raw 2 0x1f7dd7d 33 0x138020304193901af3219314b2e642b0329072764240a1e141d1e190a1401c819]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t35.length) := [(0x164b13424fc335dbcb54,3,38),(0x492fea8b607fb7de96e,3,40),(0x2361bb9de3c4ea44ddb2,3,41),(0x2cb8a1d0e58088dbb78,13,39),(0x807c3049fe2599008154,13,43),(0x41b93c596acf6f185198,13,48),(0xfff8204f71ad181ea452,13,50),(0x1415e2588fd611a286582,13,56),(0x1f4c1f27c27debd2c7c8,16,34),(0x9e02493274af9be7b9c8,16,35),(0x3ca10b0528168ec2ec72,16,43),(0x670025e7c3ffa1da0aa,16,47),(0x580885090ba727bf8380,16,48),(0x18fe128b57d1a63fed80,16,50),(0xa99dca505b8e6e39b830,16,58),(0xc93aacdff1d4717fff44,17,44),(0x97550378eba9b841530,18,29),(0x682b594418b664b12808,18,52),(0xb3d63737f57fb388dbc4,19,50),(0x8c364dd8e9a0ee3b2c4,19,52),(0x9f259f2655fab54bd21a,19,58),(0x6388a2014cba00dece16,20,50),(0x3d8cf808135a71cffab8,20,54),(0x6245e4ed40dc58bb1dd2,22,52),(0x4e673d1a8aba6a94acc,24,39),(0x2173ae76589ba01efd5e,24,44),(0xab944dc7ceeb578ad8e4,24,56),(0x8531e318b2927d3d32c,25,35),(0xbf42a6a67091a050cf2,25,39),(0xcdbcfcfcf93fd5a15976,25,56),(0x7e67911be1e6aa570ca,26,39),(0xfcc6febf20b0cfc5094,26,43),(0xf5b5fb6027415fb1858,26,44),(0x4ded49e94cf831dd0812,26,48),(0x4e388a34adc5dac65f8c,29,29),(0x1267fbca4dff02c195dc,29,32),(0xa16ab39f82dbb6ca2eec,29,35),(0xe410e1eb7b0503aaec4,29,39),(0x137b96f344aeda70ad14,29,43),(0x3ec2f3f0935629e82fbc,30,46),(0xac8c527b166de5973e0,31,47),(0x402b7abb59aaa0eaea52,31,48),(0x15f3fdafc7523f32aebe,31,52),(0x3a4a34e263d65b21fe54,31,54),(0x33d42d9ce45c555880,32,36),(0x96d3cfab63133c0a6f2,33,39),(0xbcfdc729a71367cc768,33,43),(0x6eee2ce4a937e6e118e8,33,47),(0x13db7ef09637b532edf8,33,50),(0x2533e224386fea4bc2a,35,41),(0xd358d00ef1b85286ff,38,39),(0x29127ade5f605376468,39,39),(0x164e0413abc14609892a,39,43),(0x14fa125d764c940e4900,39,47),(0x1a5c86f8c9f24921268,39,55),(0x27ed06d492a7b582796,41,48),(0x83afd93e3cb64e51969,41,56),(0x3ce6cf81707b32caf48,42,48),(0xceab3555e81feaa50c1f,43,44),(0xdfab89111a756db57214,43,47),(0xc05d87b5d256937897d7,43,58),(0x92f5ca76cb7ca2af4628,44,53),(0x2aea2135652af9d37f8f,46,54),(0x14944d9df80a32d01763f,46,57),(0x76a7b7d90f4293059378,51,52),(0x6bfbe0491c7e7683e19d,51,54),(0x4d24d4d3219f7094f2f,52,53),(0xadb7b04f1f40fa5b5030,53,56),(0xac3ebd76b4ea92df32e2,54,56),(0xbeb2d07498db1a216223,54,57),(0x11ca038df599f1a5e62e7,57,57)]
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
theorem conclusion : AffineWireTree.Solves t35 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N35

namespace W113Vega13.C00.N36
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t36.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,36613,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c0209040132020604]⟩,⟨2,39969,0x110101201110,[.raw 2 0x35ddf57 10 0x1330224022306013102]⟩,⟨2,0x49072,0x110101021110,[.raw 2 0x35ddf57 12 0x1360133012c020108013102]⟩,⟨2,0x270fe,0x110010000211,[.raw 2 0x35f7ff5 10 0x13202012c0209020606]⟩,⟨2,0x28805,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c021e3605330a3201270a230e1d081a04190418020d14032817]⟩,⟨2,0x2ea1f,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,93272,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201330224022306]⟩,⟨2,14126,0x1001010120011,[.raw 2 0x1f777f5 12 0x13102010401360133012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t36.length) := [(3829,0,0),(7770,0,1),(7953,0,2),(7090,0,3),(6991,0,4),(7842,0,5),(7816,0,6),(7897,0,7),(7820,0,8),(7800,0,9),(7890,0,10),(7779,0,11),(7712,0,12),(3793,1,1),(7545,1,2),(7776,1,3),(7975,1,4),(7559,1,5),(0x9d70d0,1,6),(7511,1,7),(7569,1,8),(7548,1,9),(7574,1,10),(7599,1,11),(7576,1,12),(0x2fd36,1,18),(0x100c397,1,35),(0x2eae0d,1,47),(0x199a50,1,48),(0xbc0738,1,51),(3742,2,2),(7738,2,3),(8132,2,4),(7518,2,5),(7511,2,6),(7494,2,7),(7530,2,8),(7519,2,9),(7517,2,10),(7544,2,11),(7553,2,12),(0x167358,2,55),(3982,3,3),(7266,3,4),(7764,3,5),(7748,3,6),(7758,3,7),(7756,3,8),(0x89e9c9,3,9),(7750,3,10),(7781,3,11),(7809,3,12),(0x1d3302,3,13),(31053,3,24),(0x275df9,3,47),(0x4be676,3,50),(0x5bebc,3,52),(3168,4,4),(8016,4,5),(8005,4,6),(8106,4,7),(8007,4,8),(7984,4,9),(8093,4,10),(7968,4,11),(7883,4,12),(3776,5,5),(7554,5,6),(7524,5,7),(7559,5,8),(7562,5,9),(7528,5,10),(7563,5,11),(7583,5,12),(3797,6,6),(7527,6,7),(7572,6,8),(7538,6,9),(7560,6,10),(7575,6,11),(7568,6,12),(0x350393,6,48),(3744,7,7),(7545,7,8),(7526,7,9),(7497,7,10),(7568,7,11),(7563,7,12),(3770,8,8),(7568,8,9),(7543,8,10),(7576,8,11),(7598,8,12),(3800,9,9),(7515,9,10),(7578,9,11),(7605,9,12),(3763,10,10),(7537,10,11),(7558,10,12),(3790,11,11),(7599,11,12),(9971,11,39),(3809,12,12),(0x2cda7,13,44),(0x48fff,13,53),(446,14,39),(21500,17,39),(4686,18,39),(84566,18,50),(9644,19,39),(0x303f2,19,55),(1943,21,39),(81930,21,55),(0x32661,22,43),(0x3bc40,22,50),(0x34602,22,55),(67459,24,35),(0xda09d,24,36),(14438,25,31),(0x1a356b,25,36),(0x2bf1c,26,55),(48742,27,39),(0x2712d,28,55),(0xaed58,29,54),(7049,30,39),(35023,30,55),(0xec9db,31,55),(13510,32,39),(65575,33,39),(10541,33,47),(0x808c1,33,55),(0x1c1c5,35,39),(0x16f349,35,44),(0x1ead58,35,47),(0x21488a,35,48),(0xcfc39,35,50),(0x29103,35,51),(0x26ddae,35,53),(0x4fad1b,35,54),(0x106ef1,35,55),(0x13d1c6,36,46),(0x2556ec,36,48),(0x12e1c8,36,50),(0x38c541,36,54),(391,39,42),(8451,39,51),(0x148654,43,44),(0x21588,43,47),(0x1ce7cc,44,47),(0x1160ee,44,48),(0x9cfe2,44,51),(0x97ea2,44,55),(0x1e9fc1,46,51),(0x68ed6,46,54),(0x100fa5,47,50),(0x31103a,47,51),(0x18e869,47,53),(0x130d16,47,54),(0xb7fb8,48,48),(0x298195,48,50),(0x50760,48,51),(0x221acd,48,53),(0xcbbf3,50,51),(0xffaf8,50,53),(0xf1320,51,51),(0x223fa0,51,54),(0x1a70e3,53,53),(0xc828e,53,54),(0x9d79b,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(50256,![1,-1,0,0,-1,1,-1,3,4,1,0,-4,-4]),(10194,![2,-1,0,1,-2,-1,-4,1,0,4,-3,2,2])]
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
theorem conclusion : AffineWireTree.Solves t36 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N36

namespace W113Vega13.C00.N39
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t39.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x40686cbd92b86c2,0x110120001110,[.raw 2 0x35dff57 8 0x136020131020604]⟩,⟨2,0x865fccee060616,0x111011000211,[.raw 2 0x3575ff5 10 0x1320209020606012c02]⟩,⟨2,0x4ee25b4311ffa24,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201320209020606]⟩,⟨2,0x20a833faafda844,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0x4c0e77b52b52212,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0x3b26acf8e863aa2,0x1001010210001,[.raw 2 0x1f77dfd 32 0x131024b3423324630232b0627462404211c200c1d021c0e120210018203731b]⟩,⟨2,0x4be9c82467c9b38,0x1001010201110,[.raw 2 0x1f77f57 27 0x13502323432321930192f012a0428642432231e20141d0a127d17]⟩,⟨2,0x1ad5d5177de2b6c,0x110110001120,[.raw 2 0x35d7f5f 8 0x136020134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t39.length) := [(0x10c91fac6b09c138,3,14),(0x143b2258ac6e5804,3,15),(0xa6c9f532fea016c,3,25),(0x30358ddd8d05f9c,3,31),(0x35aa9df593765d2,3,38),(0x322bf61cef1f1c,3,40),(0x4765fed8d8049e0,3,43),(0x56e84bae71c8,6,35),(0xe648a1df368548,6,39),(0xf5e16f67a40ca0,6,40),(0x19f3382911dd7ce4,11,12),(0xa3d1e2c973fb30c,12,13),(0x1db93447aee918c,13,18),(0x68a947ece3ec9e4,13,29),(0x13e8c8e9a62c89f4,13,35),(0xa7a00e14ec184,13,39),(0x1e6f43ac2b795fec,13,44),(0x19a44fe6cd9c0d8,14,29),(0x136d94928064652c,14,35),(0x4084f419410d0a,14,39),(0xd47903c8893e5a,16,48),(0x4ac8f24a089ecc,16,50),(0x67973dfda9d29e0,16,53),(0xd626395e2e99e4,17,29),(0x3f346e1c9b81f26,17,44),(0x519dc9796adfd08,17,48),(0x410988f55158894,18,54),(0x1bf4ba82a246105a,23,48),(0x2d19bd452a27330,24,29),(0xa56ae599ca2b1c,24,39),(0x6a2ea20ac5ca1a,24,40),(0x7aa88b3c875c66c,24,52),(0xd6d9093b28f068c,25,35),(0x1eaa81a0e1c806,25,44),(0x7804aafcb4a086,25,48),(0x6d44ec127dcb54c,25,53),(0x1a25d30c6b1a13c,29,29),(0x1b968bd00003b6,29,38),(0xa32e2451ba33a2,29,39),(0x953321208b2f590,29,49),(0x17ff6256b22d9de4,29,50),(0xb515565081c1b4,30,48),(0x3847199af46e230,31,35),(0x6d3e02e10a6cfcc,31,48),(0x2117e6ed8c8f95a,35,38),(0x594d0aa6643ef7e,35,43),(0x370b656fd88fddc,35,48),(0x6e61f5685b3a35c,35,50),(0x311e4157deda0ae,36,38),(0x14013bba8175329e,36,46),(0x35f406be68d5deda,36,51),(0x17d72e69ffed4b,38,39),(0x79fce3822bdf9,38,52),(0x1a31023344e3ca,39,47),(0x27730f699a7b185,39,50),(0xfd8b541dd95828,39,51),(0x17e677b92526814,39,52),(0x273246a77debf54,40,45),(0x114f1e76b926206,40,46),(0x3eba2fe92771be,40,50),(0xfb98fb81644904,40,52),(0x67116403831f00,40,53),(0x1a5e0f938485df,42,48),(0x2896e200c03131fe,43,44),(0xe3d84d6405c84b,43,48),(0x2352dabcab0332a3,43,54),(0xd2743bcfd0ef5ec,44,44),(0x809d637ac751e5f,44,47),(0x232b919c83a1e190,44,50),(0x1f3e133d82b7e7d,44,53),(0xda47fc85cb8c0df,46,46),(0xdcc7eaa364ae64f,46,47),(0x18518fd68f597df6,46,52),(0x463e961662f16ba,47,48),(0x455476f8b2a3b1d,47,51),(0xa36c670d9d62fb7,47,53),(0x57952a20a8884796,48,50),(0x1cd703a833a0050f,48,53),(0x53c89b33a52f9be,49,52),(0xc1c1259d39f1d72,49,54),(0xe43c3d9b68754d8,50,54),(0x1d0c0feaa7955a68,51,54),(0x69e42cc7daddcd5,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t39 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N39

namespace W113Vega13.C00.N40
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t40.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,35899,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1300209020606012b02]⟩,⟨2,0x3fa68,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201320209020606]⟩,⟨2,0x43974,0x1001010201110,[.raw 2 0x1f77f57 33 0x1350201af364b3401c832192f012a0329062802de2450201e1d281c141002f719]⟩,⟨2,39621,0x110110001112,[.raw 2 0x35d7f57 23 0x53505320a2d0a24021f041d021a02100a031413013602]⟩,⟨2,0x2d0b5,0x110110201110,[.raw 2 0x35d7f57 25 0xa3505320a31052e052d052b081e061d06100a031e15013602]⟩,⟨2,86478,0x1001010210001,[.raw 2 0x1f77dfd 32 0x131024b3423324630232b0627462404211c200c1d021c0e120210018203731b]⟩,⟨2,37002,0x1001010110002,[.raw 2 0x1f775ff 14 0x13102013601330132022402030a]⟩,⟨2,21079,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,57857,0x110010000112,[.raw 2 0x35f7fd7 21 0x132020a36052c021f021d0217021402120a030f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t40.length) := [(8849,0,0),(17743,0,1),(15859,0,2),(16446,0,3),(17948,0,4),(16169,0,5),(15473,0,6),(16586,0,7),(16537,0,8),(16947,0,9),(17114,0,10),(16144,0,11),(16011,0,12),(7975,1,1),(16951,1,2),(16659,1,3),(16917,1,4),(16811,1,5),(17350,1,6),(16589,1,7),(16171,1,8),(16206,1,9),(15973,1,10),(16853,1,11),(16858,1,12),(8499,2,2),(16962,2,3),(17005,2,4),(16520,2,5),(16266,2,6),(16549,2,7),(17509,2,8),(16718,2,9),(17466,2,10),(16554,2,11),(16624,2,12),(8587,3,3),(16540,3,4),(16678,3,5),(16908,3,6),(0x366d40,3,7),(16868,3,8),(16711,3,9),(16968,3,10),(17004,3,11),(16716,3,12),(0x98a1f,3,13),(0x51220,3,25),(39965,3,29),(0x2fe43,3,30),(0x87168,3,36),(0x27040,3,38),(0x20d3e,3,39),(0x8f9f53,3,47),(0x22928f,3,48),(0x3f6864,3,50),(7803,4,4),(16826,4,5),(17560,4,6),(16496,4,7),(16261,4,8),(16043,4,9),(15736,4,10),(16938,4,11),(16909,4,12),(8551,5,5),(16564,5,6),(17270,5,7),(16429,5,8),(17423,5,9),(16854,5,10),(16762,5,11),(16875,5,12),(7793,6,6),(17048,6,7),(17364,6,8),(17647,6,9),(18017,6,10),(16447,6,11),(16439,6,12),(0x246b0d,6,48),(8695,7,7),(15997,7,8),(17339,7,9),(16470,7,10),(17026,7,11),(16999,7,12),(78520,7,29),(16745,7,39),(0x4e9d06,7,48),(8896,8,8),(15862,8,9),(16810,8,10),(16908,8,11),(16948,8,12),(8529,9,9),(15963,9,10),(17181,9,11),(17242,9,12),(38830,9,39),(8040,10,10),(17280,10,11),(17139,10,12),(8414,11,11),(16673,11,12),(0xfd0ed,11,46),(21340,11,48),(8387,12,12),(42350,12,48),(20065,13,16),(0x2bbb9,13,29),(0x47fef,13,34),(0x4b954,13,35),(27783,13,39),(0xceca9,13,44),(64258,13,46),(0x348bc,13,48),(54483,16,53),(0x1a33b,18,50),(1838,23,40),(0x344ca,24,29),(0x1ba9b,24,34),(0xf0c1c,24,35),(11849,24,39),(62429,25,48),(0x22414,25,54),(7566,29,38),(16335,29,39),(7604,29,40),(0x17fd17,29,50),(11891,31,40),(86926,34,53),(0x2331d,35,38),(71442,35,39),(0x41995,35,45),(0x31b9d,36,38),(0x125fb2,36,43),(0x1d5a86,36,46),(0x20559a,36,50),(0x23f6a4,36,51),(0x32d67c,36,53),(0x199919,36,54),(2042,38,39),(13168,38,44),(10615,39,43),(0x3b0f0,39,50),(73175,39,51),(28734,39,52),(11816,39,53),(88388,40,45),(16562,40,46),(23005,40,51),(5336,40,52),(72520,40,54),(86078,43,46),(0xb1f14,43,47),(0x785cc,43,48),(0x328632,43,50),(0x9ad2e,44,46),(0x856fb,44,50),(0x2e0f7,45,46),(0x4f330,46,47),(0x4f595b,48,50),(0xd42a2,48,53),(0xbc9c9,48,54),(0xaaa2f,50,52),(0x15445c,50,54),(0x5bc10,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(97551,![1,-2,0,0,-2,1,1,2,1,0,1,-4,-4]),(569,![27,-23,17,-1,-30,8,40,-6,-14,-23,-34,13,13]),(1842,![3,3,-19,-4,1,21,-1,30,-40,30,-13,4,5]),(8194,![13,7,-1,40,-3,-12,2,6,-12,-4,12,17,-16])]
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
theorem conclusion : AffineWireTree.Solves t40 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N40

namespace W113Vega13.C00.N42
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t42.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xa1f878c2662f5ae2da162,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013202090206020308]⟩,⟨2,0xb121f26d0291c6f83b0ac,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0x10829bde97827fbf32e5e0,0x100100211100,[.raw 2 0x37dfd5f 26 0x12b0202c53402c5300329102810271e211e191e161e1503db13]⟩,⟨2,0xc62037443e3d8140985e,0x1001210101100,[.raw 2 0x1f7775f 10 0x1360209040135020104]⟩,⟨2,0x12d2e0baec4680f18b0102,0x1000210101100,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩,⟨2,0xd0ff2213b23c7e9d3d174,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x1360264343232322b0129022701b42328202e1d141c28161413320d028919]⟩,⟨2,0x2b1c38976eadcfdfa2eda,0x110101200110,[.raw 2 0x35ddfd7 32 0x1af3501fa344b3264304b2f642b032a11271e211e201e1002c5170131020304]⟩,⟨2,0xc90f3ebc98db4ff0a0e8c,0x1001010100112,[.raw 2 0x1f777d7 16 0x13601340130020b02090a0135020304]⟩,⟨2,0x7a9f7095369281406c520,0x110201010001,[.raw 2 0x35fddfd 10 0x1350201360209020106]⟩,⟨2,0x46cd6b82ca2d9991dce2c,0x110101011002,[.raw 2 0x35ddd7f 16 0x135020304013601340130020b02090a]⟩,⟨2,0x1fdf5c8626454121a7206,0x1001010211001,[.raw 2 0x1f77d7d 32 0x13102030401af3501fa344b3264304b2f642b032a11271e211e201e1002c517]⟩,⟨2,0x2fa8829631bb73660052,0x110110200100,[.raw 2 0x35d7fdf 27 0x5360f3505340f320a31052e052b012702180f130134020c020306]⟩,⟨2,0x1500d96c512610587e8f2,0x1010010000112,[.raw 2 0x1df7fd7 16 0x13002013601350134020b020902030c]⟩,⟨2,0x7cf4eb9eb4b773ac56d50,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0x16cb9bd202476c13e66a9a,0x110010001211,[.raw 2 0x35f7f75 12 0x132020304012f0209020606]⟩,⟨2,0xa277a446e1323221417e6,0x1001010210011,[.raw 2 0x1f77df5 14 0x131020104013601350133022308]⟩,⟨2,0xb6328fc9c6346f4803f8,0x1011011200011,[.raw 2 0x1d75ff5 26 0x2c53402c5300329102810271e211e191e161e1503db13012b02]⟩,⟨2,0x2a68e0aa5d65d5aafb16,0x111001210011,[.raw 2 0x357ddf5 31 0x64343232322b0129022701b42328202e1d141c28161413320d028919013602]⟩,⟨2,0xc858e2d58d400676214c0,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013602]⟩,⟨2,0x83e5ed310186ed766f8a,0x1001001111012,[.raw 2 0x1f7d577 16 0x134020c020306013601350132020908]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t42.length) := [(0x826b06d9b82d4f71f8484,3,26),(0x25ca32ea51db3f8bfc6e58,3,31),(0x164b023f1b38ced6a4199c,3,40),(0xce24ceba2f46bd1b97b24,3,42),(0x130f373030110f381ce28,7,40),(0xc7d26ab564d6241482f54,13,14),(0x19e894b764ae2181ea10c4,13,17),(0x1ce09da4bf69366aac7598,13,18),(0x2d60f090c488ba388fd50,14,16),(0x185144636a3cc294c097c,14,22),(0x2b9cc33b61bf687e4424,14,35),(0x7e7dd78472a84b60a2ca,14,39),(0xebaec876fc8fab90f0b0c,14,48),(0x9d751551c9496bb867588,16,17),(0x128d0e3bbd6026528c3d02,16,43),(0xbda533fa4fa3d4d24c50,17,39),(0x59e4426f05e9f9599557c2,17,43),(0x7027529adc34bc0f41fe4,17,44),(0x1330b2de1bf411d9b3e,18,38),(0x3c83a471f7e74712ec68a,18,46),(0x7027529adc34bc0f41fe4,18,50),(0x1e7aa2aaa19f582b1cb0f6,20,50),(0x1e56888a1c59c1e2a9b482,20,52),(0x2da2cfb204ba32a2f18b6,21,39),(0xa72354346e09e12418aa8,22,25),(0x6efc781765234fe758e70,22,26),(0x19f7664ab2d9756e13844,22,50),(0x279a50255e40e8a801c0e,23,39),(0x3d93f78590e8320a00c2c0,23,52),(0xded622d8f48a2fa81538,24,39),(0x230ce352be16839774298,24,52),(0x2c3b861693e55852307a0,25,25),(0x4f37a317ab3fee8895ac6,25,44),(0x7d00a839397c80097a208,25,46),(0xb8c242aa2c031d62cc774,26,35),(0x15783124f5c5ee83bc41a,26,44),(0x15689270a04dffd30e5384,26,48),(0x5b3b287e1dab8074cd708,27,29),(0x1d049d38a3d7df4cfeda28,28,29),(0x1042095337f3b75495e5a8,29,29),(0x112c935eeb617a670829c,29,39),(0x22e389b0dd1b73897787f2,29,43),(0x1d484bd7ff64c2166d73ae,29,52),(0x2dddfed229d990a8045f4c,30,48),(0x4d53d080ad3b7d9e0842,31,40),(0x41f063a7d023ecf6e6f4,33,39),(0x2156139ef278333d1252d2,33,50),(0x2f5423d0c5b8b874fe060,35,38),(0x304d74b13ede01c1d75ae,35,42),(0x6f8ec1e0591b02a455f7,38,39),(0x43acdf3732637e22ebf5,38,40),(0x1cecad85e3b6476461715,38,44),(0x2d6437f23317efd869ea,38,47),(0xbfa50967b9c9d938e0162,38,52),(0x27983aeae4212342019c8,38,53),(0x10cb98a5e07ec46bbc1dd1,38,54),(0x19d6945cb3799102d9a98,39,46),(0x2ad2a408cc183f3fd8ae7,39,47),(0xa86a7d92bdb1dd0e8092f,39,51),(0x31814784b9a865ca262da,39,53),(0x3fb9faa7c2fba792ffd90,40,45),(0x3392e212cc7eee5e66447,40,46),(0x777da3fb398f09e9e0af6,40,48),(0x16c18bdae1102ca4196a8,40,50),(0xf2c1a810a5fefed8553e,40,53),(0xde712d53c5ede9bcf52f,40,54),(0x398aaa4491968c00607e5,41,52),(0x488ebc1260031fa5c1700,41,54),(0x42338c70dea88072a15d,42,46),(0x71af457460d3d153824fe,42,48),(0x5b7dd86f568fb645c307a,42,50),(0x74051a6b4b46571c6882c,42,52)]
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
theorem conclusion : AffineWireTree.Solves t42 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N42

namespace W113Vega13.C00.N43
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t43.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1f8f9,0x111011000211,[.raw 2 0x3575ff5 10 0x1320209020606012c02]⟩,⟨2,60347,0x110101201110,[.raw 2 0x35ddf57 29 0x3735373419300f2c282b05271e230c21061f0616061032035519013102]⟩,⟨2,0x1cc62,0x1000110120100,[.raw 2 0x1fd77df 10 0x12f0207040136020304]⟩,⟨2,0x1c2d5,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013602]⟩,⟨2,79560,0x110101200110,[.raw 2 0x35ddfd7 32 0x1af3501fa344b3264304b2f642b032a11271e211e201e1002c5170131020304]⟩,⟨2,0x1b741,0x111011020011,[.raw 2 0x3575ff5 8 0x136020704012c02]⟩,⟨2,63589,0x1021010100110,[.raw 2 0x1f777d7 23 0xa3605340a310f30052e052b012702180f110135020304]⟩,⟨2,73870,0x1021010101110,[.raw 2 0x1f77757 23 0xa3605340a310f30052e052b012702181e030f13013502]⟩,⟨2,28118,0x120101010001,[.raw 2 0x37dddfd 23 0x135020a3605340a310f30052e052b012702181e030f13]⟩,⟨2,70672,0x1001010210001,[.raw 2 0x1f77dfd 29 0x131023735373419300f2c282b05271e230c21061f0616061032035519]⟩,⟨2,0x24573,0x110010000211,[.raw 2 0x35f7ff5 10 0x13202012c0209020606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t43.length) := [(1064,0,0),(2094,0,1),(2233,0,2),(2507,0,3),(2279,0,4),(2174,0,5),(2292,0,6),(2463,0,7),(2428,0,8),(2154,0,9),(2424,0,10),(2303,0,11),(2868,0,12),(909,1,1),(2477,1,2),(2301,1,3),(2131,1,4),(2600,1,5),(2102,1,6),(3081,1,7),(2569,1,8),(2072,1,9),(2253,1,10),(1852,1,11),(2256,1,12),(0x3503e,1,35),(0xc3718,1,53),(1258,2,2),(2287,2,3),(2224,2,4),(2644,2,5),(2349,2,6),(2306,2,7),(2498,2,8),(2376,2,9),(2156,2,10),(2219,2,11),(1599,2,12),(1118,3,3),(2460,3,4),(2284,3,5),(2330,3,6),(2304,3,7),(2242,3,8),(2322,3,9),(2313,3,10),(2298,3,11),(2325,3,12),(91717,3,13),(51796,3,26),(0x495cfa,3,35),(0x15fd35,3,47),(34379,3,48),(0xb5fa6,3,49),(0x23c17c,3,50),(0x2c887c,3,54),(1192,4,4),(2548,4,5),(2322,4,6),(2380,4,7),(2666,4,8),(2238,4,9),(2231,4,10),(2126,4,11),(1627,4,12),(1212,5,5),(2267,5,6),(1687,5,7),(2342,5,8),(2300,5,9),(2097,5,10),(2664,5,11),(2146,5,12),(890,6,6),(2581,6,7),(1768,6,8),(2645,6,9),(2260,6,10),(2755,6,11),(3244,6,12),(0x3aa002,6,34),(774,7,7),(1740,7,8),(2551,7,9),(2542,7,10),(2947,7,11),(3525,7,12),(0x3abf31,7,48),(840,8,8),(2802,8,9),(1999,8,10),(3181,8,11),(2634,8,12),(902,9,9),(2481,9,10),(1800,9,11),(2362,9,12),(42373,9,48),(1272,10,10),(2504,10,11),(2964,10,12),(684,11,11),(1061,11,12),(0x4b03c,11,48),(953,12,12),(0x896c6,12,50),(11071,13,18),(0xb984b,13,52),(0x5a84d,14,34),(13678,14,39),(0x2249f,14,52),(0x35c31,16,45),(61972,17,48),(12557,18,25),(0x4549f,18,35),(0x7d935,18,50),(5195,21,39),(0x505a0,24,35),(14758,24,39),(0x2ad35,24,44),(0x985ad,24,48),(0x26c7d,25,35),(53812,25,39),(9032,25,44),(0x9cd80,25,45),(0x98f6c,25,47),(0xcc794,25,48),(0x3c1ec,25,52),(0x1bb46,25,53),(20479,26,39),(0x9a551,29,50),(24157,29,53),(0x7a08d,32,36),(6769,32,39),(0x5b2dcd,35,36),(0x34d8f,35,39),(0x10a694,35,43),(0x94e07,35,48),(0xb378b,35,49),(0x3044d2,35,50),(92370,35,52),(20413,36,38),(0x50b9ee,36,51),(0x3e5c1,36,53),(0x859ee,36,54),(931,38,39),(10176,38,48),(51273,39,47),(39713,39,48),(48827,39,50),(0x1a73d,39,51),(80998,39,54),(48667,40,50),(0x4bc8b,43,44),(0x1496b8,43,48),(0x1c180d,44,49),(0x146a6a,44,50),(0x1a236,48,49),(0x4cf6bc,48,50),(0x104805,49,52),(0x10a7b2,50,51),(0x5ca3f,50,52),(0x1c31e1,50,53),(0x2b7cd,50,54),(0x20cddc,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(308,![27,26,-23,0,-15,-11,7,13,-33,40,7,2,12]),(1284,![1,-25,-5,0,-8,15,-9,40,8,-1,-2,-24,-20]),(929,![2,30,17,0,-3,18,-17,3,-22,25,-40,-15,-2]),(1715,![40,21,-40,0,-24,-29,25,34,-33,33,25,-20,37]),(0x4cc4c,![1,-1,0,0,-1,2,-3,4,0,3,-3,-2,-2]),(486,![14,7,-18,0,-15,-5,40,14,25,-10,19,-39,-37])]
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
theorem conclusion : AffineWireTree.Solves t43 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N43

namespace W113Vega13.C00.N46
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t46.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x3df72dc,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201320209020606]⟩,⟨2,0x811f473,0x110010000211,[.raw 2 0x35f7ff5 10 0x13202012c0209020606]⟩,⟨2,0xe1c3e4b,0x110101001112,[.raw 2 0x35ddf57 8 0x134020104013102]⟩,⟨2,0x103a968e,0x1000110120100,[.raw 2 0x1fd77df 8 0x12f020704013502]⟩,⟨2,0x9044c9f,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0x84e4139,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020134020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t46.length) := [(0x22482,0,0),(0x44a1b,0,1),(0x44929,0,2),(0x448f4,0,3),(0x44991,0,4),(0x44a54,0,5),(0x44a8a,0,6),(0x449b1,0,7),(0x449b0,0,8),(0x44a4d,0,9),(0x4494b,0,10),(0x44988,0,11),(0x44a55,0,12),(0x224ac,1,1),(0x44902,1,2),(0x449cf,1,3),(0x4492a,1,4),(0x448fb,1,5),(0x449e9,1,6),(0x449ae,1,7),(0x4496b,1,8),(0x17a03846,1,9),(0x449d4,1,10),(0x44a1f,1,11),(0x44bac,1,12),(0x667f55c,1,14),(0x63b2150,1,32),(0xa50262de,1,35),(0x3a539a7,1,38),(0x43ec337c,1,47),(0xa91842d,1,52),(0x87b33614,1,53),(0x224c7,2,2),(0x448d9,2,3),(0x44a46,2,4),(0x44969,2,5),(0x44a61,2,6),(0x44964,2,7),(0x44d73,2,8),(0x449cc,2,9),(0x44a50,2,10),(0x44a3b,2,11),(0x4450c,2,12),(0xd39f84,2,39),(0x223e6,3,3),(0x44aef,3,4),(0x44999,3,5),(0x44a66,3,6),(0x44851,3,7),(0x44c71,3,8),(0x44abb,3,9),(0x44a19,3,10),(0x44ac0,3,11),(0x44625,3,12),(0xb2403ad9,3,35),(0x7159fb5d,3,52),(0x3e187e5c,3,53),(0x224fb,4,4),(0x449db,4,5),(0x4488f,4,6),(0x449f6,4,7),(0x4494f,4,8),(0x448d4,4,9),(0x449be,4,10),(0x449c5,4,11),(0x449a0,4,12),(0x224b6,5,5),(0x449ba,5,6),(0x44a5c,5,7),(0x44a58,5,8),(0x4497a,5,9),(0x44a0f,5,10),(0x44862,5,11),(0x448ba,5,12),(0x22484,6,6),(0x44aeb,6,7),(0x4468a,6,8),(0x448ab,6,9),(0x448c5,6,10),(0x44962,6,11),(0x44cef,6,12),(0x326d85b4,6,29),(0x1081f97c,6,39),(0x34f7dd76,6,44),(0x7af7d56b,6,51),(0x2255e,7,7),(0x44b34,7,8),(0x44b48,7,9),(0x449d8,7,10),(0x44755,7,11),(0x446e0,7,12),(0x2246a,8,8),(0x4486a,8,9),(0x449a3,8,10),(0x449e8,8,11),(0x445e4,8,12),(0x2245a,9,9),(0x44a2c,9,10),(0x4489b,9,11),(0x44b36,9,12),(0x3fdd7f2a,9,29),(0x105bee41,9,39),(0x5ca37f75,9,43),(0x5b11e025,9,44),(0x42293ac7,9,46),(0x10e7ad4bc,9,51),(0x22519,10,10),(0x44973,10,11),(0x44860,10,12),(0x2266f,11,11),(0x44a89,11,12),(0x229d3,12,12),(0x3c869a37,13,35),(0x502087e,13,47),(0x159e1951,13,52),(0x146f434,18,46),(0x13504cb6,18,48),(0x9874d01,18,50),(0x49b21f,19,50),(0x29c805b8,20,50),(0x4e6cf5,21,39),(0x3b8e53c,22,46),(0x114dd326,22,50),(0x45cf3778,24,35),(0xc725ca,24,39),(0x33ebc09a,24,47),(0x104e0db9,24,48),(0x9008bb4,25,29),(0xbecbe8e,25,46),(0xb7ad59c,25,47),(0x25e3e89e,25,48),(0x15ff1f2e,25,50),(0xec6774f,25,51),(0x28a38bc,26,39),(0xd00b8d,26,47),(0x1316fb6,27,39),(0x1db4972,27,48),(0x2975a5d,29,29),(0x66a860e7,29,35),(0xd6f98f7,29,47),(0x1850bc19,29,52),(0x1d5d2944,29,53),(0x687344,30,39),(0x1f003c41,30,47),(0x66c7985,30,52),(0x1f4d5c8a,31,50),(0x16428056,32,34),(0x17e1f3f,32,39),(0x1b4f6506,32,44),(0x19ef81d2,33,47),(0x92912fab,34,53),(0x4c5fdbb,35,36),(0x96ec732,35,39),(0x19d3e8add,35,51),(0xf94433,39,43),(0xc7eed6,39,46),(0x203ddcd,39,52),(0xeb6fa7c,43,47),(0x107f965f,43,48),(0x154e67b2,43,52),(0x8f33b9b,44,53),(0x2d530661,46,52),(0x4442882,47,47),(0x7fe99a37,47,50),(0x3b6f19a0,48,50),(0x107f10ed,50,50),(0x5a03a055,50,52),(0x17b0e2e8,51,52),(0x36454f5,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9ad5a,![6,-29,-9,-6,-11,-1,9,38,40,-17,10,-24,-31]),(0x63c7d,![8,-2,-21,-19,-9,7,15,22,-20,7,-4,-31,40]),(0xa6687,![5,13,-3,-7,-3,-7,11,-17,-22,-6,-18,25,40]),(0x641e1,![5,-18,8,-2,-9,4,4,33,27,-13,0,-17,-40]),(0x1da719,![1,-7,8,40,6,-20,3,-25,24,0,17,-11,0]),(0x67906,![16,-11,30,40,-17,0,-35,30,-40,-33,-4,-7,23])]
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
theorem conclusion : AffineWireTree.Solves t46 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N46

namespace W113Vega13.C00.N47
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t47.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x29c39a40d5bec4b4c,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020a3405330a310a30052e01270a23061d061914030f15]⟩,⟨2,0x14c23552715ed188e,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013202090206020308]⟩,⟨2,0x1191bbeeaed105afa,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0x65f563b9ba4a3a0c,0x1001101110200,[.raw 2 0x1f5d5ff 12 0x12f02090206060132020304]⟩,⟨2,0x339366200f22cadf4,0x110010001211,[.raw 2 0x35f7f75 12 0x132020304012f0209020606]⟩,⟨2,0x32ee219a9828379b8,0x1000210100100,[.raw 2 0x1ff77df 17 0x13502012801270a21181d0a1a46033c0d]⟩,⟨2,0x19f6f7ca85322cd64,0x1000210101100,[.raw 2 0x1ff775f 24 0x135020304012a01290128012701261421461d141a01af11]⟩,⟨2,0x10db127cc6600324,0x100101111200,[.raw 2 0x37dd57f 10 0x12b0206040130020904]⟩,⟨2,0x285100afec634d9bc,0x110101001112,[.raw 2 0x35ddf57 8 0x134020104013102]⟩,⟨2,0x1df1a4c1692d82ecc,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020134020104]⟩,⟨2,0x267661fc1a7e63e00,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t47.length) := [(0x856cf0071380f8214,1,17),(0x3ca1869f18487d64a,2,39),(0x8def0adc871a02728,3,22),(0xe6b5d86c2a087eab8,3,31),(0x4da9bc6853cfe711e,3,38),(0x3d20edd6c6e4a4fd8,3,42),(0x1d9c5eab6f1031bc6,6,39),(0x51fe3e09e29b171f4,7,52),(0x45ae01e7171f857a6,9,39),(0x1a17df3fac592859aa,9,51),(0x1832d84c746c558160,13,35),(0x48ed4c0f89b42d094,13,43),(0xa47922dd1f3410b82,13,47),(0x1bd4899b0105c33fa,14,44),(0x7e7c700b031890b0,15,35),(0x8917fd7364f9a5d0,16,35),(0x12b33e04c9aef3964,16,50),(0x22bdadd408a1e6d64,17,29),(0x4240b813b57f768,17,39),(0x41fa07fc42fb2250a,17,44),(0x13f621d735870eaf0,17,47),(0x1b5171532d62d2d46,18,50),(0x4b29687890d49e9b6,19,50),(0x4f9efc62235d322e4,20,35),(0x1461e87b3f9ab6f68,21,25),(0x28e338d82b0d5a1f4,21,29),(0x31a8f7eb430c09b8e,21,51),(0x1b05619425596100,22,25),(0x4eb4e07b78a159244,22,46),(0x5b049cc65eb0dad82,22,50),(0xaaff7a837f8c83518,24,35),(0x6eeed2f39cca8b0,24,39),(0x1f416b12b8a939518,25,25),(0x7ea60590cd256c18,25,28),(0x37ac2d9f1afcddfa0,25,29),(0xeba958a05fa1a4be,25,39),(0xb12f1f9b7454000e6,25,46),(0xdc18a2db83d0b753a,25,51),(0x167d142df6aadcad4,25,52),(0xd624ffe06a6bffab2,25,53),(0x2b313d918cf816458,26,29),(0x6f5a00d5c034fbde4,26,35),(0x6cd4e40b78891fd0a,26,48),(0x4c421878eb5f89e80,27,29),(0x3308d1b8b9338584,27,39),(0x2b796c61ce10bb0c,27,48),(0x56deea574b77416ce,28,46),(0x21183cb24b4314fa8,29,29),(0x402d06a9893508788,29,32),(0x606c9071436075ec8,29,46),(0x318801532d871943e,30,46),(0x2a2ca6501df1246a6,31,46),(0x5d5e4149ced758b32,31,48),(0xdd3193228d434bf6,31,50),(0x54475c6fdfe00fb4,31,52),(0x31a7dc8ecf753f17c,31,53),(0x551600dcbe230472,32,39),(0x2cd9a2d27231e67c,33,43),(0x51dd16e150b06ec8,35,41),(0x14d2adef9217bc3ad,38,53),(0x43cac1fbc7970dbd,39,43),(0x10625d2f7f9422c5,39,46),(0xead28a0aeae14e2e,39,47),(0x6fd83b24b03572b9,39,52),(0xd404efe13810bf1b,39,53),(0x5a4b6858f04b6719,40,53),(0x51ddc6fc89e44aae,42,48),(0x79f6a00030b75c19,42,50),(0xe837d8d0417c99732,43,43),(0xe1150007bb9c7803b,43,44),(0xf4ba36150453b921a,43,47),(0x2b10366f5c1359bb4,43,48),(0x88213494dcd3fc40e,46,46),(0xe87140c5fb712d0a5,46,53),(0x6caf8ef48329d39e,47,47),(0x189cab079df7b57b8b,48,53),(0xda79396533e90e938,50,52),(0x9c774c46142e73ce7,50,53),(0xaec1dc69535383411,51,52),(0x18636d7254abda1f,51,53),(0x5b293bce3774b3f8f,53,53)]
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
theorem conclusion : AffineWireTree.Solves t47 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N47

namespace W113Vega13.C00.N50
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t50.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xd6ef4d45844873e58,0x110010001211,[.raw 2 0x35f7f75 12 0x132020304012f0209020606]⟩,⟨2,0x190b7d10fc1908fddc,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013202090206020308]⟩,⟨2,0x223e2ff9a1549a6f44,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0xcaf4df542b9ff9ccc,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201360206020306]⟩,⟨2,0xb8b5b3a666f6cee48,0x1001010111002,[.raw 2 0x1f7757f 10 0x1310203040136020604]⟩,⟨2,0x3cb243c3f339cbfb6,0x110101000112,[.raw 2 0x35ddfd7 10 0x1360206040131020304]⟩,⟨2,0xb42238f584aee9376,0x110101001112,[.raw 2 0x35ddf57 10 0x1360206020306013102]⟩,⟨2,0xb3afbc5192a5257c,0x110100000112,[.raw 2 0x35dffd7 10 0x1360201310206020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t50.length) := [(0x20c43142f3aac71cc,3,18),(0x6b057c5a1d06fe34bc,3,22),(0xb1098b78ffb834d2e,3,38),(0x129b6f63357ece5732,3,39),(0x5b79e8999b976dd0a,3,40),(0x10ed71cede24ff1f90,3,41),(0x15eedabbc52aa9f94,3,42),(0x149cadebd9c552fbe0,6,17),(0x15216de7ab3464bfc0,9,39),(0xa95b04bdfab9736d8,13,18),(0x3a40e6a4d46fe28f98,13,35),(0x1050f235d5e448031c,13,43),(0x18c10d8cd883b1a790,13,53),(0x499eb144922672bd98,13,54),(0x536bff15c7f34e342,14,44),(0x801e061570f28a2d8,14,54),(0xecb8c81da4fba740,17,29),(0x36cfa884d804acef8,17,33),(0x38632273b008440b9e,17,44),(0x10deac900e4b259858,17,52),(0x7d50e3d055cb041ac,17,53),(0xbce37ff2575acb7b8,18,48),(0x12bfe1793f04436b18,18,50),(0x186f8e031eec7bc644,18,52),(0xe651ad9253f415db8,19,52),(0x120c984495e7dcc468,20,50),(0x330fb30eb5e7d6c08,22,35),(0x4bbb934b9649375710,22,50),(0xa739bb90ea6d10d08,22,51),(0x144f5133dba4faca40,23,46),(0x1055384f317e849f44,23,50),(0x188c84333ad8c5ab10,23,51),(0xd665b0b819d66e330,24,29),(0x1e6f765b5f9526818,24,39),(0x128482f130b5e6f5c8,25,29),(0xfa29f408cba58a40,25,38),(0x5aa9e0d0d54cba404,25,39),(0x1dde3e90d9f219040,25,40),(0x67fe20e2e1947d958,25,46),(0x61a06f3fcb38ea41ec,25,48),(0x18828ecaaa0b60a654,25,51),(0x14fa3ef09b9a541220,26,29),(0x136b830177eb6b3e8,26,39),(0x4142d03747f826860,26,48),(0x30ff6acdfb15128008,27,29),(0x7b433ce9492cd9d80,27,39),(0x2164e534f15185e534,27,46),(0x1b142ffe39dfd93cc8,27,48),(0x5c79ad70acd85e0e88,27,51),(0xf16f0874575bab28,28,29),(0x355c8630472333d0,28,39),(0x33d4e31e1553fd1a98,28,51),(0x1f919389e3cd9eddcc,28,52),(0x129d0cc85bcba6ca60,29,29),(0x433d299bad75158c0,29,30),(0x1db377c248acd1d0d0,29,32),(0x180d99f2ca6e55648,29,38),(0x57011bf1d5868588,29,39),(0x1f2d4e22dbf1a5e08,31,31),(0x291fbcb5439922b18,31,45),(0x223f7797b3dce93d28,31,48),(0x3fc3578dd8c8a8f04,32,39),(0x21a32d891aa68c9330,32,43),(0x18169367896708f7f4,32,47),(0x121b518b3ee9a9ebd8,32,52),(0x10063e748decbaf70,33,43),(0x13616e028eccdb43a0,33,44),(0x7b2c1fbab12fdf928,33,53),(0x63180dce2c43e5594,35,40),(0x7d4fa3a5a1b5e446d0,35,52),(0x4e8e8744a9ee5f22,38,39),(0x5a007ac6e593fa8ec,39,43),(0x273c325f94ff42ea8,39,50),(0x211f8cd2bff5035ca,39,53),(0x2889451e4990335d67,43,44),(0x4e29e00be5db8625d4,43,48),(0x40df6dd05de44d5503,44,52),(0x6bad6c09c381b5f120,46,46),(0x3d52099531c52757a2,46,49),(0x84476e0c986c0c6ceb,47,50),(0x218b618b0f6cfd64dd,47,52),(0x28d50cc5fbbc4b8e2a,50,54),(0xae852529a27b2c344a,52,52),(0xa0ad70c84ecce32144,52,53)]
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
theorem conclusion : AffineWireTree.Solves t50 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N50

namespace W113Vega13.C00.N51
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t51.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,44101,0x110020000111,[.raw 2 0x35fffd5 27 0x1320202de3664340b27042602de242821461d461801961705d513]⟩,⟨2,0x24d16,0x110020001111,[.raw 2 0x35fff55 34 0x13202030403c23602de3302de2f13270126321f01be1d5a1b0a193218321704d817]⟩,⟨2,0x22146,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c0209040132020604]⟩,⟨2,0x41f0e,0x1020010000111,[.raw 2 0x1ff7fd5 31 0x1300232361934322e322b02280527032664230a20461d281c019603029319]⟩,⟨2,49364,0x110010001211,[.raw 2 0x35f7f75 12 0x132020304012f0209020606]⟩,⟨2,94202,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,96588,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201320209020606]⟩,⟨2,5689,0x100101111200,[.raw 2 0x37dd57f 10 0x12b0206040130020904]⟩,⟨2,7070,0x110101021101,[.raw 2 0x35ddf5d 23 0x536053505300a2d02210220041d02110a030f13013402]⟩,⟨2,0x1a6ea,0x1001010120010,[.raw 2 0x1f777f7 23 0x134020536053505300a2d02210220041d02110a030f13]⟩,⟨2,34230,0x110121001101,[.raw 2 0x35ddf5d 8 0x12d020604013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t51.length) := [(2568,0,0),(5027,0,1),(5146,0,2),(4992,0,3),(5214,0,4),(5112,0,5),(5079,0,6),(5080,0,7),(4619,0,8),(5366,0,9),(5311,0,10),(4960,0,11),(5003,0,12),(0x165d2d,0,29),(0xddad3,0,51),(2719,1,1),(5137,1,2),(0x13fb45,1,3),(5326,1,4),(4822,1,5),(5174,1,6),(5259,1,7),(5791,1,8),(4685,1,9),(4564,1,10),(4885,1,11),(5190,1,12),(0x3b3ff,1,14),(0x344e3,1,39),(0xe2763,1,48),(0x2afa6e,1,54),(2502,2,2),(5138,2,3),(4959,2,4),(5131,2,5),(5047,2,6),(5145,2,7),(5415,2,8),(4843,2,9),(4961,2,10),(5180,2,11),(5222,2,12),(2566,3,3),(5035,3,4),(5097,3,5),(5059,3,6),(5103,3,7),(5121,3,8),(5099,3,9),(5119,3,10),(5136,3,11),(5095,3,12),(0xee0c4,3,16),(0x118ef0,3,17),(0x3f516,3,18),(0xf0949,3,26),(38371,3,30),(0x1df36,3,39),(0x2434b,3,42),(0x8493f,3,43),(2541,4,4),(5045,4,5),(5157,4,6),(5241,4,7),(5493,4,8),(4818,4,9),(4815,4,10),(5060,4,11),(5168,4,12),(2605,5,5),(5019,5,6),(4918,5,7),(4519,5,8),(5430,5,9),(5471,5,10),(5196,5,11),(4953,5,12),(2580,6,6),(5117,6,7),(5360,6,8),(4963,6,9),(4944,6,10),(5105,6,11),(5108,6,12),(2591,7,7),(5425,7,8),(4869,7,9),(4801,7,10),(5010,7,11),(5153,7,12),(3116,8,8),(4582,8,9),(4266,8,10),(4705,8,11),(5192,8,12),(2650,9,9),(5507,9,10),(5426,9,11),(5070,9,12),(0x13fd91,9,35),(46600,9,39),(0xd3618,9,48),(0x626a80,9,52),(2879,10,10),(5423,10,11),(4976,10,12),(2567,11,11),(4979,11,12),(2539,12,12),(0x426b8,14,35),(0x293aa,14,44),(0x232ad,17,44),(0x1d2a1,18,50),(43532,19,29),(0x6c2aa,19,48),(0x719f4,19,50),(0x4f254,22,29),(0x1e09e,22,32),(18057,22,39),(0x11b629,22,51),(0x4ce32,22,54),(0x40f2d,23,46),(0x4ca7e,24,46),(0xdd65d,25,29),(74706,25,39),(36769,25,44),(0x19c31d,25,51),(0x6bbde,25,54),(900,27,29),(69865,27,39),(65292,27,52),(78817,28,29),(0x1d875,29,29),(0x26a20,29,31),(7921,29,34),(5936,29,42),(0x1c6902,29,43),(0xce0e3,29,46),(0x504d0,29,50),(0x78151,31,46),(0xfdbbc,31,51),(0x20529,31,52),(0x181749,35,43),(0xa759b,35,45),(0x228ffb,35,50),(0x1ef87,39,43),(75452,39,46),(78124,39,50),(79007,39,53),(0xb99e9,43,43),(0xd0f82,43,46),(0x202164,43,51),(0xb4c8b,43,54),(0x1a3226,44,50),(0x36b715,44,52),(0x1ac5e2,44,53),(0x19649,45,46),(0x7d21c,46,46),(0xf38b0,46,54),(80952,47,53),(84521,48,48),(0x150d93,48,50),(0x69930,48,52),(0x4f564,50,52),(0x48176,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(46621,![0,1,1,0,1,-2,1,-3,-2,-1,-2,4,4]),(231,![35,-9,-40,0,-33,26,-7,-2,27,-31,-7,30,20]),(24739,![1,-2,-1,0,-1,2,-1,-1,-4,2,3,1,-1]),(566,![9,-23,-6,0,-12,17,-7,-12,-40,21,30,13,-5]),(0x28ef8,![2,4,2,0,-2,-3,-4,2,-1,-2,2,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t51 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N51

namespace W113Vega13.C00.N52
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t52.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4ca9d0de33de5bebd62,0x110020000111,[.raw 2 0x35fffd5 12 0x1320201350131012c040608]⟩,⟨2,0x1a8e69c7c73bab6e518,0x110021000111,[.raw 2 0x35fdfd5 14 0x13202060401350131012c020608]⟩,⟨2,0x68521d21c1594e22cce,0x110010001211,[.raw 2 0x35f7f75 12 0x132020304012f0209020606]⟩,⟨2,0x3deb6625272a68610c6,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0xb8638c427b93a8bc794,0x100101111200,[.raw 2 0x37dd57f 10 0x12b0206040130020904]⟩,⟨2,0x12ccece33e324afa5e46,0x1010020000111,[.raw 2 0x1dfffd5 12 0x1300201350131012b040608]⟩,⟨2,0xfe864a0aa0f6ac5f564,0x1000200110100,[.raw 2 0x1fff5df 25 0x12f020f35061f021d021c0219021702150212020e0a031915]⟩,⟨2,0x1f12c34c5ed9c8e01c2,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013202090206020308]⟩,⟨2,0xc5effceb874d7361b98,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x1310201350130012b040608]⟩,⟨2,0x270d09357ee5224c876,0x1001020111001,[.raw 2 0x1f7f57d 14 0x13102030401350132012f040608]⟩,⟨2,0x4e46a5f2212bbff0364,0x110120000110,[.raw 2 0x35dffd7 16 0x1350132012f02060801310206020306]⟩,⟨2,0x317f180a63f041ecea6,0x110121000110,[.raw 2 0x35ddfd7 14 0x1350132012f0406080131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t52.length) := [(0xb16d47c4649efc5979c,2,39),(0x1a3a3ea734420dc88dc8,3,26),(0x44545f4e4c1ada8cfa,3,38),(0x10411546f873cea734a,3,40),(0x4766d2fb6b5fcf99a68,3,41),(0x168ebd1a421f44c528e0,6,39),(0x1e929f6bb5cd2ca2466,9,39),(0x17dca49b42b949131e0,13,22),(0x4763eb860b4506a8980,13,25),(0x12d151ee027bf2993bb4,13,29),(0x32506d9d4c525cb00f3a,13,43),(0xc498acaf33fa1ba5ef8,13,44),(0xd073d5a3184a7f8bf98,14,18),(0x1536034895c96a9352b4,14,35),(0xf661cc2f2395d84908a,16,43),(0xcb752cb5d8867351d60,17,29),(0x7237e0c98df7ba20aa,17,39),(0x267689f982bd913b6702,17,44),(0x733a41e302b81a06110,18,29),(0x6e869b621609d1e9780,18,33),(0x96fc7d08acd3c419e52,18,50),(0x170bb2d75b111af18,19,29),(0x5ace88d65df8ff4cdb8,19,44),(0xb8a91fafdc8663d7e36,19,48),(0x1211214b2110db518050,19,52),(0x9b64e4950d970b493d4,20,35),(0xe6c8c5388fd34d4aed0,21,53),(0x1b001afbfea06be71c,22,38),(0xed5de2d0bfb5e361ee2,22,50),(0x270377af074040806280,22,52),(0x207f042c371a65963134,22,53),(0x3caa84f3eb69e785d30,23,23),(0x1108aaba9e72869dfc90,23,46),(0x2b2b66980336f40cd2c,23,53),(0x13f13cab8d504ff78fe,24,39),(0xfd00c3017e1d1dd126a,24,51),(0x285e016c093dd39cf32,24,53),(0x1043dc22084d8e09e8f0,25,25),(0xd66d6db389f8b6b9908,25,29),(0xdfd49eb7caf92807d80,25,32),(0x940ed5f6b337ea439e,25,38),(0xb52902228bec7f4dc2,25,39),(0x1f4cf7c9ee51ea039c8,25,40),(0xaa06078f50c7a951dc,25,44),(0xb6c49ce7acb2a4579a0,25,46),(0x13c64f6a9546f55fdc18,26,35),(0x9238ca73e57324cf158,26,44),(0x6e0c494ef46e8e700b8,26,48),(0x366f2f672749c373724,26,51),(0xbe343758b5773ea7218,27,29),(0x92f695bc77f90c56f4,27,39),(0x104e96d2a329b796cfd4,27,46),(0x5a511124a6b0a63cff8,27,51),(0x1b65b74d93be0ee137b0,27,53),(0x26c07ded248b1956654c,28,46),(0x1c1128422c9f6f964600,28,53),(0xdc59c932bd4e9d72994,29,30),(0x4bc7c664c3216492a7c,29,31),(0x12f4141b8918b25e86,29,38),(0x615b081c7ec5e58b22,29,42),(0x2cbd50124b03c4b352fe,29,43),(0xaa05f5974e39265d512,30,46),(0x6f9d53fc04c74059858,31,31),(0x22d312f54d6208312,31,40),(0x23dfe6fbc498f037328,32,53),(0x2fa3afca6ac385d83d48,33,35),(0x177474d375ed2f4af608,33,51),(0x7d79e3b2f4837738400,33,53),(0x2710ac416a024996ce6,35,38),(0x140e1d91eaa1849dee,39,39),(0x70f3beb8f2211d7a78a,39,43),(0x1c4b708486b374799a9,39,47),(0x418bf0182cb691895bd,39,50),(0x2b8b4d4e7da8b73194,39,52),(0x18424cdd5d73afcc41b,40,43),(0x3d9baac513540d483ec,42,48),(0x5541e5b544b82c8bc62a,43,44),(0x1d972d8a796c324f46e,43,48),(0x37e120e62bf2d14615f8,44,52),(0x1eb3dfcc220bc2beaff5,46,46)]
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
theorem conclusion : AffineWireTree.Solves t52 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N52

namespace W113Vega13.C00.N56
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t56.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5c8e06c4c3b968b41f4,0x2010010000111,[.raw 2 0x3df7fd5 8 0x130020132020b04]⟩,⟨2,0x262b7a6847ca15570e8,0x2110010000111,[.raw 2 0x35f7fd5 8 0x130020b04013202]⟩,⟨2,0x832d94815d37c15bdc,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0x2d9a2130bf2020386f8,0x110211000111,[.raw 2 0x35f5fd5 19 0x52f052d021f021e021d0219020e0a0f013502]⟩,⟨2,0x2fb12fd6c111d4a64a8,0x2110011000111,[.raw 2 0x35f5fd5 10 0x130020b020606013502]⟩,⟨2,0x3e9fabc33bcd2699f80,0x2001100111000,[.raw 2 0x3f5f57f 10 0x135020130020b020606]⟩,⟨2,0x228fe7277ee4da44918,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13502052f052d021f021e021d0219020e0a0f]⟩,⟨2,0x21d2907857757ac5168,0x1001201111000,[.raw 2 0x1f7d57f 23 0x132020a340a300f2d052b0a24021e061d02190a0b1413]⟩,⟨2,0x14afba475ba8b6fd004,0x110210000111,[.raw 2 0x35f7fd5 23 0xa340a300f2d052b0a24021e061d02190a0b1413013202]⟩,⟨2,0xd1da895a27c884bb580,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0x64745eaacf0c96e5098,0x1011010000211,[.raw 2 0x1d77ff5 10 0x130020904012b020604]⟩,⟨2,0x9f0bec419d8404381a4,0x110120001110,[.raw 2 0x35dff57 8 0x133020131020604]⟩,⟨2,0x49cb18297595b1f40e8,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020133020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t56.length) := [(0x3a44fc52e13f3046a3d8,3,18),(0x7bd4d0e6c17dd6bb9e0,3,40),(0x5067aa8332ee4ca3874,3,41),(0x29d6ffce55443490280,3,42),(0x4c2dac481ff071d7ac4,6,39),(0x399bc018396001693b4,6,40),(0x5ad0eaac7a0157a0420,13,26),(0x34c475d0ee458929d68,13,29),(0x504bf3189db0a449d28,13,31),(0x12b322ddd09a53e33148,13,35),(0x2de0c4839528954aa14c,13,43),(0x70477a3370ca273cbdc,13,52),(0xc18b57183fa15e1b660,14,29),(0x17ff4c5f9ebb93237db8,14,48),(0x13b95786fd1b1b1b8634,14,51),(0x14f028989f34792f395c,14,53),(0x852f8ac0a0fb18e8e4,15,51),(0x278d2ae9de8f3265658,16,29),(0xe2fd504b5846504eb4,16,48),(0x92f3259d3d866000574,21,52),(0x3f757494dde0d380e58,22,25),(0xdd50b9b3eec6923618,22,29),(0x635db7402e1ed7bc304,22,48),(0x23a7508dbcc9c9e2ea34,24,53),(0x23ac2b33cf49e801b28,25,25),(0x1e3a40c24d844952c08,25,27),(0x5ead188b299d8bf1048,25,28),(0x7276b8f20e38bbae88,25,38),(0x3e6067f69fc5675be04,25,46),(0x36a4895f4d0ab8fda4c,25,49),(0x2b588a7f3a0940bc1b08,26,35),(0x12966c54e03b3661c75c,26,48),(0x1b70c0d0f8400e675c50,26,51),(0x145e1761ae0a96bde4a0,27,35),(0x61192b1644a60bcf858,27,51),(0xc172000e8a61480fb4c,27,53),(0x622d8681f23dd0c7978,28,29),(0x1938e7f2100de4d40764,28,48),(0x413f03ddc360564aa8,29,39),(0x87e679cc34cdb93920,29,40),(0x112ca2f5c67b0d8f88c,29,41),(0x151f7ccb2894791cb6de,29,43),(0x4d5dd1b6a8ea6b5ae38,30,32),(0x6b9e32ac2ac98a52e88,30,46),(0xda7c42ebbbc03b791e8,30,48),(0xa649238c3311683de7c,30,52),(0x74b096a3795740f7448,31,32),(0x104b46333ac3f783726c,32,43),(0xe1a6a538e36bc685940,32,51),(0x248ea055eb234e2f458,32,52),(0x1d7ecf71b465c4640fa8,33,35),(0x6cbbafe5e7f623ee88,33,39),(0x8b68a861f83e44df70e,33,43),(0x166eaa3c2fb9cd91c1d0,33,51),(0x1e5f15a6c728fb6dae0,33,53),(0x44d18894f3ba931b038,35,38),(0x1ed30313db0679e6e37c,35,46),(0x579183f1a813694708,38,43),(0x19a51162d3fb9a51170,39,43),(0x1449ea9da813284bacc,39,48),(0x1bb24af9ba113da4ab8,39,52),(0xdfe5474e777c537826,40,46),(0x3313ca1d8123f904ae8,40,48),(0x3bade1a11989e8d4ce,41,46),(0x151dce0143fb663d30e,41,48),(0x88aeecc9767b276c8c,41,51),(0x508fa752205f53e9a,42,48),(0x1f53a8f9234c3fc0cd8,42,51),(0x18c3c18dd918c0a4bc20,43,46),(0x1c1cfd6f1ed450d29211,43,47),(0xb988ee21369a04e238e,43,50),(0x2ec0164db17ec086b742,43,51),(0x7a850344c5c7b225b2f5,43,53),(0x534c84809bd15f3150ee,45,51),(0xf8291c209e79a0f12e,45,53),(0x942701c59be8577c48a,46,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x382a0732046eda59630,![1,-3,-2,0,-3,2,0,3,2,3,4,-4,-3]),(0x65882c0e1977b98aa80,![1,1,-1,0,4,2,-2,0,1,-4,0,-4,-2])]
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
theorem conclusion : AffineWireTree.Solves t56 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N56

namespace W113Vega13.C00.N57
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t57.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x3d674,0x1010010000211,[.raw 2 0x1df7ff5 12 0x1300201350132012b020908]⟩,⟨2,0x28b4e,0x2010010000111,[.raw 2 0x3df7fd5 8 0x130020132020b04]⟩,⟨2,95432,0x100100111200,[.raw 2 0x37df57f 12 0x12b02013501320130020908]⟩,⟨2,0x32653,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020135020904]⟩,⟨2,0x36ac0,0x110120001110,[.raw 2 0x35dff57 10 0x1330201350132013106]⟩,⟨2,55971,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1310201350133013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t57.length) := [(9969,0,0),(20874,0,1),(20606,0,2),(20531,0,3),(20014,0,4),(20536,0,5),(20701,0,6),(20507,0,7),(20584,0,8),(20529,0,9),(20567,0,10),(20889,0,11),(20816,0,12),(9999,1,1),(20318,1,2),(20379,1,3),(20474,1,4),(20526,1,5),(20455,1,6),(20761,1,7),(20652,1,8),(20831,1,9),(20851,1,10),(20015,1,11),(19900,1,12),(10294,2,2),(20581,2,3),(20570,2,4),(20474,2,5),(20345,2,6),(20480,2,7),(20460,2,8),(20409,2,9),(20468,2,10),(20358,2,11),(20367,2,12),(0x61ccb,2,51),(0x86cb1,3,3),(20559,3,4),(20529,3,5),(20380,3,6),(20507,3,7),(20382,3,8),(20378,3,9),(20364,3,10),(20368,3,11),(20520,3,12),(0x18bf99,3,13),(0x19c86c,3,16),(21573,3,25),(0x22da23,3,35),(92682,3,39),(0x2eb36,3,40),(0x13ddeb,3,48),(0x2e640c,3,50),(18761,3,52),(9830,4,4),(20653,4,5),(20777,4,6),(20919,4,7),(20791,4,8),(20961,4,9),(20997,4,10),(20441,4,11),(20292,4,12),(10219,5,5),(20445,5,6),(20353,5,7),(20386,5,8),(20344,5,9),(20338,5,10),(20560,5,11),(20621,5,12),(10222,6,6),(20406,6,7),(20409,6,8),(20420,6,9),(20384,6,10),(20456,6,11),(20501,6,12),(10046,7,7),(20263,7,8),(20080,7,9),(20062,7,10),(20850,7,11),(20903,7,12),(10190,8,8),(20274,8,9),(20270,8,10),(20610,8,11),(20637,8,12),(10047,9,9),(20070,9,10),(20882,9,11),(20929,9,12),(10015,10,10),(20828,10,11),(20857,10,12),(9913,11,11),(19837,11,12),(0x42e39,11,52),(9940,12,12),(0x86443,12,52),(0x1b537,13,25),(0x28161,13,29),(0x40aae,13,36),(0xd7681,13,43),(0x74610,13,52),(4958,14,39),(0x1ad8a,14,51),(16166,16,29),(36436,17,51),(0x22116,22,29),(0x38ab0,22,48),(36963,22,51),(0xfd75c,24,35),(0xfc699,24,50),(0xa5788,25,35),(15192,25,40),(80223,25,44),(0x6349c,25,48),(0x572fc,25,50),(10647,26,48),(0x4813f,26,51),(0xc9ebe,27,51),(0x32be3,28,48),(17243,28,51),(0x383e0,29,30),(0x64341,29,35),(85611,29,37),(8759,29,39),(1049,29,40),(6966,29,41),(0x54a36,29,46),(0x1b133,29,48),(0x3a7e0,29,49),(0xf4613,31,35),(1533,31,40),(0x4edcf,31,48),(0x1e08cf,35,43),(0x3bd888,35,46),(0x2466cf,35,49),(0x2a4ec4,35,52),(0x45fbb4,35,53),(0xd4e4b,36,46),(0x57d91,36,49),(1246,39,39),(12554,39,45),(60426,39,52),(78891,39,53),(11475,40,46),(5394,40,49),(1039,40,52),(22609,40,53),(0xb6cf3,43,47),(0x1da22d,43,50),(0x2453bb,43,51),(0xb304e,44,52),(0x118259,45,51),(1180,46,46),(0x34ca2,46,47),(0x9fabf,46,48),(0x4a0e7,46,49),(0x1b127f,46,50),(0x167516,46,51),(0x18888a,47,51),(0x28ca04,48,49),(0x2c57bf,48,53),(34247,49,49),(0x9f504,49,50),(0x13c076,49,51),(0xefc3c,50,52),(0x401eef,50,53),(0x1ba973,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(693,![13,-33,-4,0,-22,10,3,31,13,32,30,-40,-40])]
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
theorem conclusion : AffineWireTree.Solves t57 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N57

namespace W113Vega13.C00.N61
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t61.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,96790,0x1020010000111,[.raw 2 0x1ff7fd5 14 0x13002013601340132022302090a]⟩,⟨2,0x277c1,0x2010010000111,[.raw 2 0x3df7fd5 8 0x130020132020b04]⟩,⟨2,1959,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,5963,0x100101111200,[.raw 2 0x37dd57f 10 0x12b0206040130020904]⟩,⟨2,3274,0x2001101111000,[.raw 2 0x3f5d57f 8 0x132020130020b04]⟩,⟨2,0x2ea50,0x110210000111,[.raw 2 0x35f7fd5 25 0xa3605310a30052d052b0a22041f021d021b02131915013202]⟩,⟨2,4641,0x121101111000,[.raw 2 0x375d57f 14 0x13601340132022302090a013002]⟩,⟨2,0x316d9,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,78611,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020133020604]⟩,⟨2,72084,0x110121000110,[.raw 2 0x35ddfd7 10 0x1360206040131020304]⟩,⟨2,62653,0x110121001110,[.raw 2 0x35ddf57 8 0x133020604013102]⟩,⟨2,97972,0x1021010100110,[.raw 2 0x1f777d7 14 0x13601320130022302090a013402]⟩,⟨2,20811,0x110210000110,[.raw 2 0x35f7fd7 8 0x136020132020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t61.length) := [(19349,0,0),(39278,0,1),(39376,0,2),(39393,0,3),(38659,0,4),(39214,0,5),(39318,0,6),(39278,0,7),(39395,0,8),(39202,0,9),(39380,0,10),(39382,0,11),(39233,0,12),(19564,1,1),(39127,1,2),(39123,1,3),(39309,1,4),(39150,1,5),(39146,1,6),(39144,1,7),(39139,1,8),(39178,1,9),(39136,1,10),(39118,1,11),(39139,1,12),(0x15efff,1,13),(63979,1,39),(19544,2,2),(39108,2,3),(39381,2,4),(39152,2,5),(39166,2,6),(39122,2,7),(39095,2,8),(39134,2,9),(39104,2,10),(39093,2,11),(39137,2,12),(19556,3,3),(39392,3,4),(39120,3,5),(39117,3,6),(39109,3,7),(39077,3,8),(39121,3,9),(39086,3,10),(39079,3,11),(39132,3,12),(0x59e32,3,15),(0x1f0a9,3,23),(0x6969c,3,28),(17095,3,41),(19289,4,4),(39258,4,5),(39261,4,6),(39329,4,7),(39381,4,8),(39269,4,9),(39393,4,10),(39375,4,11),(39272,4,12),(19601,5,5),(39137,5,6),(39162,5,7),(39122,5,8),(39225,5,9),(39109,5,10),(39146,5,11),(39206,5,12),(19690,6,6),(39136,6,7),(39106,6,8),(38900,6,9),(39110,6,10),(39114,6,11),(39219,6,12),(46252,6,29),(19564,7,7),(39129,7,8),(39200,7,9),(39116,7,10),(39133,7,11),(39155,7,12),(0x28cb54,7,48),(19540,8,8),(39116,8,9),(39092,8,10),(39086,8,11),(39147,8,12),(19744,9,9),(39148,9,10),(39118,9,11),(39173,9,12),(0x50604,9,25),(0x2fe771,9,50),(19553,10,10),(39104,10,11),(39123,10,12),(19537,11,11),(39136,11,12),(93735,11,29),(19585,12,12),(0x6b0e2,13,34),(0x4ecb7,13,43),(16328,14,29),(17204,14,39),(0x1df64,14,54),(0x3141c,17,48),(0x291b8,17,54),(8606,18,51),(15797,19,48),(0x63ab5,20,48),(51916,22,25),(7587,23,35),(72677,23,48),(19919,24,54),(0x197d4,25,29),(34227,25,35),(2866,25,39),(0x47122,25,45),(95612,25,46),(0x28ca5,25,49),(0x4739f,25,51),(49535,25,55),(0xfbdb9,26,35),(0x597f2,26,51),(0x48fd2,26,54),(0x1eba3,27,50),(0x30319,27,54),(59987,28,48),(0x2cd7a,29,31),(0xde4b6,29,35),(0x5e8e7,29,45),(0x39a14,29,52),(0x44817,29,54),(94924,30,48),(0x8460f,31,35),(14027,31,39),(0x52b0c,32,51),(89004,33,51),(0x8111c,33,54),(0xfd0d8,34,35),(0x1d2de2,34,48),(0xfcd9d,34,51),(0x92d37,35,43),(0x110ce8,35,46),(0x10b478,35,49),(0x1d6b85,35,51),(0x3e82df,35,55),(0x6f8a5,37,48),(2660,39,39),(7802,39,55),(0x24c01a,43,50),(0xfa3b1,43,51),(0x2238a,43,52),(0x5408b,43,53),(0x34015,45,50),(0x22eb60,45,51),(0x1c813,46,49),(0x6c4c3,47,51),(27917,48,53),(0x304a7,49,51),(0x20b42a,50,55),(0x7baa4,52,55),(0xda015,53,55),(0x26cefb,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(75350,![1,-3,-2,0,-2,2,1,4,1,0,4,-4,-4]),(1949,![1,-2,2,0,-2,-3,38,-4,2,-40,-3,2,4]),(43275,![3,3,-3,0,-1,-4,3,1,0,3,1,2,-1])]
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
theorem conclusion : AffineWireTree.Solves t61 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N61

namespace W113Vega13.C00.N62
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t62.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x119c12b57dc529783f60d8,0x110210000111,[.raw 2 0x35f7fd5 25 0xa3605310a30052d052b0a22041f021d021b02131915013202]⟩,⟨2,0x6b1827f992cd7a6ed8db8,0x2110010000111,[.raw 2 0x35f7fd5 29 0x2837053605313c30052f3c2b012a0220021d0219120e080d6419013202]⟩,⟨2,0x4a2332cef67a8ef6a25de,0x2010010000111,[.raw 2 0x3df7fd5 8 0x130020132020b04]⟩,⟨2,0xa185b9b19851b5b9e308a,0x1020010000111,[.raw 2 0x1ff7fd5 14 0x13002013601340132022302090a]⟩,⟨2,0x50434f545085e82b62c5c,0x100101111200,[.raw 2 0x37dd57f 10 0x12b0206040130020904]⟩,⟨2,0x6891334268659aafa2a58,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0x28b3f9ecdf7a12bb37f38,0x110121001110,[.raw 2 0x35ddf57 8 0x133020604013102]⟩,⟨2,0xb962e728c6478e32037a0,0x2000100110100,[.raw 2 0x3fdf5df 10 0x12f0201370209020606]⟩,⟨2,0x3b5fb66f5f1fab216b600,0x2101101111000,[.raw 2 0x375d57f 8 0x132020b04013002]⟩,⟨2,0x266300346f5e736699bc8,0x120101011001,[.raw 2 0x37ddd7d 14 0x13402013601320130022302090a]⟩,⟨2,0x42724732e9f2d90a26680,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020133020604]⟩,⟨2,0x2e3145df47be89c15302c,0x1001020111001,[.raw 2 0x1f7f57d 10 0x1310203040136020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t62.length) := [(0x353e224c8189eee81396a0,1,14),(0xd760ebfc1553f85078c558,2,50),(0xc3b514ac04bbbfd7958e4,3,40),(0x4127f7698eb108580f194,6,39),(0x2f185c53bdfff3e6e040f4,6,50),(0x473791452f981fc6b6208,13,31),(0x42b63e3b454b0330492f10,13,35),(0xc397c5f867302ca6e63f0,13,43),(0x484cdfd19ecf9b8439524,14,29),(0xad88d6b5d649b559d2d4c,15,43),(0x3fe7398481c6937cb3f78,16,43),(0x143238d3f691f3ff4431c,18,29),(0x1cf34de1fbdac314410bc,19,54),(0x1c4d581713650eff949e4,20,25),(0x4d455a0747dd17097cf90,20,43),(0xfba929f6885c61b7046dc,20,46),(0x2c182a3ff868f772db526c,21,54),(0x5bfcf701a549f92d6d684,22,25),(0x2cacff024f918a079c09a8,22,35),(0xc0782de447611b02e068,22,46),(0x89e71220a1f9eee1eee2a,22,48),(0x18fe8bd2326ac306ab0ba4,22,54),(0xbd5705295286742523234,23,25),(0x1139a937de523d3729e75a,23,48),(0x2e93857f140cdfc002aa8,24,25),(0x4839d69d8c7f79d70154c,24,46),(0x3ebab63a63b5cfa63ee94,25,26),(0x15c210ee754c22f9d86940,25,29),(0x6cf6eb8ecce02d6886a44,25,31),(0x22354aa41a28c1bce1da,25,40),(0xa0e6b82c624dd0adc4258,25,45),(0x35ca1464162a8349db5080,25,46),(0xfd83462f5ba9054fe1226,25,48),(0x3fd66e5636d63f8e76a9c,25,55),(0x16adf259a7d800ecd40e4,26,29),(0x4f1774f3bbe92e30bc6560,26,35),(0x11ab1391c55f2c28cb6dbe,26,51),(0xc643e382cae28e022ebb8,26,54),(0x2c1627900d3109baa3aa38,26,55),(0xba637f6ecbddd1a56f2e8,27,35),(0x6d60e4d944b36110a6018,27,48),(0x287ae3660fde4715c1bb0a,27,51),(0x8043e0d52954772f20654,28,29),(0x18c255963913fa8855f438,28,35),(0x857c610df3ef21a16694c,29,31),(0xdbb855c1a5001728c9a50,29,33),(0x17c6add1067186516b84e0,29,35),(0x17c2b834315296064758c,29,40),(0x1f50b2876f0a75747568,29,42),(0x2695486876c01b72b86dda,29,43),(0x1926ed01d783df6698ba64,29,49),(0x27d1f4a8ac53284ec4f1be,29,55),(0x56934270c8aa6b7d7dd40,30,46),(0x41367da1b38d64a6e9d4e0,31,35),(0x17e995413e9f7fc4de4af0,31,46),(0xb5a4bdcf26eeb592ffba0,31,49),(0x4e7467a190b3073a1243e,31,51),(0x19d26a96d0d1653016cf4,32,51),(0x1d406be47f03c0fa9c568,33,43),(0x3dd68a0f9b490032f681a4,33,54),(0x10c876da4b641bc0afd40c,33,55),(0xba9280b04c30d23ffe08,35,45),(0x259779964b192df6a1a81,39,48),(0x21047e77bd6441723656,39,54),(0x3b0a4f1fc7cd16dbaf8c6,40,48),(0x74dbdec77f5d1d0cf59e,42,48),(0x16943720029929e52ecbe,42,54),(0x6383ead02a495db41019ea,43,46),(0x6e9b221e882db1b34dcd2a,43,50),(0x201b3e17e8c2a03cdc714d,43,51),(0x6e7106188819898f92909c,43,55),(0x39dd1df8fe690461480ef4,45,51),(0x13f7c29d41f0a922264508,46,46),(0x23734bc4863fb56f9c4591,48,49),(0x94eadd36ab04949a200bd5,48,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x160ea3623466d4232f50,![8,11,-10,13,-2,-7,31,6,-10,-40,-23,32,3]),(0x1d78a88f8b948357f708,![11,-2,2,30,-30,-17,13,-6,-15,6,40,1,7]),(0x1c1b300fd8045cf7ccc70,![2,0,0,1,-3,-1,3,0,-3,-2,0,4,1]),(0x7a6e8f0293a0bdca67160,![2,-3,-4,0,0,1,-1,3,1,-2,2,-1,-2])]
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
theorem conclusion : AffineWireTree.Solves t62 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N62

namespace W113Vega13.C00.N65
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t65.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x34ac96d,0x2010010000111,[.raw 2 0x3df7fd5 8 0x130020132020b04]⟩,⟨2,0x903d6c6,0x1020010000111,[.raw 2 0x1ff7fd5 29 0x13002193732364b333232192b012801270326019623321d0a1c019617]⟩,⟨2,0x8407c66,0x2110010000111,[.raw 2 0x35f7fd5 8 0x130020b04013202]⟩,⟨2,0x424ea8f,0x110010002111,[.raw 2 0x35f7fd5 6 0x13802013202]⟩,⟨2,0x612b94d,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12f0201380209020606]⟩,⟨2,0xaa00e8b,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0x261fefa,0x110121001110,[.raw 2 0x35ddf57 8 0x133020604013102]⟩,⟨2,0x1bc68d1,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b02193832374b36019630012a01290128072732231e1d1e1c3c1901c819]⟩,⟨2,0x4920371,0x110120001110,[.raw 2 0x35dff57 8 0x133020131020604]⟩,⟨2,0x427e496,0x110110002110,[.raw 2 0x35d7fd7 6 0x13302013602]⟩,⟨2,0x55bab2e,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020133020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t65.length) := [(0x1ccf8,0,0),(0x39ecf,0,1),(0x39fc0,0,2),(0x39f3a,0,3),(0x398f0,0,4),(0x3a031,0,5),(0x3a063,0,6),(0x39fb6,0,7),(0x39fac,0,8),(0x3a05c,0,9),(0x3a0fa,0,10),(0x39f23,0,11),(0x39f07,0,12),(0x1ced5,1,1),(0x39f1b,1,2),(0x39d55,1,3),(0x39d59,1,4),(0x39f3e,1,5),(0x3a078,1,6),(0x39c5c,1,7),(0x39e0c,1,8),(0x39da3,1,9),(0x39f89,1,10),(0x39e32,1,11),(0x39e5d,1,12),(0x51234c03,1,13),(0x17275a6,1,39),(0x1edb5262,1,52),(0x1cf4b,2,2),(0x39e44,2,3),(0x3a179,2,4),(0x39d17,2,5),(0x39c8d,2,6),(0x39d42,2,7),(0x39e12,2,8),(0x39cea,2,9),(0x39be2,2,10),(0x39f80,2,11),(0x39f7d,2,12),(0x1220279de,2,35),(0x1cec5,3,3),(0x39e5f,3,4),(0x39ec2,3,5),(0x39eeb,3,6),(0x39e36,3,7),(0x39e2d,3,8),(0x39efe,3,9),(0x39f2e,3,10),(0x39dce,3,11),(0x39dc3,3,12),(0x1c91a,4,4),(0x3a364,4,5),(0x3a71d,4,6),(0x39cad,4,7),(0x39f72,4,8),(0x39f5c,4,9),(0x3a64a,4,10),(0x39e1d,4,11),(0x39daa,4,12),(0x1ce16,5,5),(0x39a52,5,6),(0x39fca,5,7),(0x39e38,5,8),(0x39e8b,5,9),(0x39b05,5,10),(0x39eb1,5,11),(0x39edc,5,12),(0x1cb63,6,6),(0x3a063,6,7),(0x39e3d,6,8),(0x39eaf,6,9),(0x397cb,6,10),(0x3a034,6,11),(0x3a066,6,12),(0x7ae9308,6,39),(0x48ab2405,6,53),(0x784883a9,6,55),(0x1d00f,7,7),(0x39e39,7,8),(0x39fb6,7,9),(0x3a154,7,10),(0x39b7c,7,11),(0x39b81,7,12),(0xb67d292,7,50),(0x1cf09,8,8),(0x39e14,8,9),(0x39e46,8,10),(0x39de9,8,11),(0x39dff,8,12),(0x1cf2e,9,9),(0x39f1c,9,10),(0x39c73,9,11),(0x39c9d,9,12),(0x91b5683,9,39),(0x4deed5cb,9,53),(0x1cc88,10,10),(0x39edd,10,11),(0x39ef1,10,12),(0x1cf7d,11,11),(0x39ecd,11,12),(0x1455ca73,11,50),(0x1cf76,12,12),(0xc98629,13,43),(0x204c9ef3,13,47),(0x7a6326c,13,54),(0xb8fab3e,13,55),(0x1825b39b,14,48),(0x2e630bd,17,51),(0x62a7fd9,18,51),(0xa4ad53,21,29),(0x3e3ac57f,21,51),(0x234984a,22,51),(0x1e955595,24,35),(0x91388ba,25,29),(0x5bb0aa62,25,35),(0xd45736,25,39),(0xcf095d1,25,46),(0xce5a8dc,25,48),(0xa50f37d,25,50),(0x1c8f1c76,25,54),(0x233fb5b2,25,55),(0x40480fa,26,35),(0x2cb661a,26,51),(0x81fcb56,27,29),(0x6c17cab,27,35),(0x295c5010,27,50),(0x9ce0cd3,27,51),(0x14cff1,28,29),(0xbcec8c,29,30),(0xd8c1aea,29,32),(0x44b5260,29,35),(0x14158b1,29,41),(0x6d39cd,29,42),(0x1044a5f9,29,43),(0x15709eaa,29,49),(0x49a69e49,29,56),(0x24acb0b0,30,48),(0x27c9263c,31,50),(0xb6764d4,31,51),(0x22b636f,32,47),(0x15ec999b,33,35),(0x377ae214,34,48),(0xa5eef955,35,43),(0x109bd7be,35,46),(0x2f8336f8,35,56),(0x27bcc,39,39),(0x279fee,39,54),(0x6f17e8c,39,56),(0x3277774,40,54),(0x4c29c6a,40,56),(0x18dd53e,42,48),(0xabfab16,43,48),(0x722fcaa,43,50),(0xb59030e2,43,51),(0x1c705d6c,45,51),(0xf56e632,46,47),(0x521a5f19,46,53),(0x48ed4322,46,55),(0x7e8af06,47,47),(0x7ea79d70,47,50),(0x2dd1d9f2,47,51),(0x90b619c,48,48),(0x5c4a36c3,48,49),(0x8174129a,48,56),(0x43315d34,49,50),(0x3143498d,52,56),(0x2008b84f,53,56),(0x3b20241,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1ad92,![7,-11,-1,8,-31,19,40,-5,-2,-13,32,-20,-20]),(0x115e14,![12,-14,-23,10,-3,6,0,40,2,19,18,-31,-31]),(0x18e22c,![13,11,-13,13,40,-18,-32,15,0,-6,-29,3,3])]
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
theorem conclusion : AffineWireTree.Solves t65 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N65

namespace W113Vega13.C00.N67
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t67.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x237978a2a0674,0x2110010000111,[.raw 2 0x35f7fd5 8 0x130020b04013202]⟩,⟨2,0x5269776d914d8,0x2010010000111,[.raw 2 0x3df7fd5 8 0x130020132020b04]⟩,⟨2,0xb184ef46efa30,0x100100121100,[.raw 2 0x37df75f 23 0x12b02053905370536053305320a30041d0219040d0f13]⟩,⟨2,0x941d241306908,0x110210001111,[.raw 2 0x35f7f55 21 0xa330530052d0a22041f021d021a02121411013802]⟩,⟨2,0x3917e11d8c24,0x110121001110,[.raw 2 0x35ddf57 8 0x133020604013102]⟩,⟨2,0xf94b73062918,0x120101011001,[.raw 2 0x37ddd7d 14 0x13402013801330130022302090a]⟩,⟨2,0xdfdd39ca2618,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b021937193619343230012a012803273223141d1e190a166417]⟩,⟨2,0x41f327f646264,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020133020604]⟩,⟨2,0x16a541379b300,0x2101101110000,[.raw 2 0x375d5ff 12 0x138020b0401360133013006]⟩,⟨2,0x323639917e0e4,0x110120001110,[.raw 2 0x35dff57 8 0x133020131020604]⟩,⟨2,0x1a2228a920d10,0x1020010100110,[.raw 2 0x1ff77d7 14 0x138013301300223080134020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t67.length) := [(0xa482d78b6d08,1,14),(0x4704412dfcc088,1,35),(0x12086a1c38e64,1,39),(0x233f03a56aa738,1,57),(0x620ec8971dbc,3,40),(0x2a8bc55ddb4b0,6,39),(0x49203b3950e8e8,9,56),(0x1bb842d7372164,11,29),(0x1d61c5bde9c5f8,11,48),(0x364743d7f76f0,13,25),(0x2c4845d54c8e4,13,29),(0xd5cfdefd5b220,13,43),(0x7de2774f86fc0,13,48),(0x2dd6c87ed56d1c,13,51),(0x23eb4024ce11c0,13,54),(0xeb6058d450a04,13,55),(0x1880e03295fdc,16,29),(0xbfecfbcc1b0f6,16,48),(0xb9f6c356cea5c,17,43),(0x1882a2bf1de50,21,51),(0x23aab5f2a800e,22,48),(0x82ec17209227e,22,51),(0x4614021542cb8,25,25),(0xbe2e5e756ed0,25,29),(0x801417c650bc8,25,35),(0xaadbe6e5c447a,25,48),(0xf0f9ffb1c39f0,25,49),(0x1f2b64c6b84848,25,51),(0xed8b935c11c4c,25,52),(0x24500d1119144,25,54),(0x188f3454481cc0,25,55),(0x30b23537644c0,26,29),(0x23d20f9bb80e98,26,35),(0x277a4974ab748,26,48),(0x1e07cc23aabd5a,26,51),(0x1884c56de8c680,27,35),(0x9be829898eada,28,51),(0xf6fad396d8f48,29,35),(0x2cf870949452,29,40),(0x151b43248d9e8,29,41),(0x112f4328afe3c,29,43),(0x6a4452c3cf8ae,29,45),(0x2d0324174093c,29,49),(0x4bb7d009cc222,29,51),(0x33b6c68fce708,31,35),(0x135a76bd161038,31,54),(0x46507e797b348,32,54),(0x2e8bdf77e28b8,33,35),(0xc7405ed1980de,33,51),(0xc1ead9b8a04a8,34,57),(0x14afc0220a2b24,35,46),(0x3def760af09b70,35,48),(0x241151336ab724,37,54),(0x1443dac1c69a,38,54),(0xe9ae3fa99de,39,39),(0x1bec7b5f59c30,39,43),(0x15adfd9156570,39,47),(0x79bd37071d6d,39,48),(0x16093b3856968,39,57),(0xa79839797e39,40,48),(0x821e6686fdd8,40,51),(0x353c8c3f0884e,41,48),(0x2d8b05844fde8,42,51),(0x1cfec031087d4a,43,44),(0x1906a54e060604,43,47),(0x61c95e946799e,43,53),(0x86bbe51561bc2c,45,51),(0x16399892e80a92,46,55),(0x1bd24c0565fe5c,48,49),(0x42f21732b7993,48,53),(0x2c9aa7df157c2,49,49),(0x1b8bee084640db,49,51),(0x830d675eddc628,49,54),(0x8940ed63ca1a,49,55),(0x1b62463512a9a,50,55),(0xfc34644a7d976,52,54),(0x10abd8342b2096,53,57),(0x13d2eae582123c,54,55),(0x30ea6875e0ec8e,55,55),(0x1fbaec524dd8c,56,56),(0x67b284ce91560,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C00.N67

namespace W113Vega13.C00.N68
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t68.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1541c727c4bf6f3ce78d4c,0x100100211100,[.raw 2 0x37dfd5f 30 0x12b0201af394b374b366434322e04280b2701821928166e15320d03f417]⟩,⟨2,0x1f834f45450586673a150,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0x2a7ac446fbfca9e8484780,0x2110010000111,[.raw 2 0x35f7fd5 8 0x130020b04013202]⟩,⟨2,0x14fe67a68df95cedfecebc,0x1000210110100,[.raw 2 0x1ff75df 16 0x12f020704013901360133020902060a]⟩,⟨2,0x22e76e6961dc75e37d7764,0x110210000111,[.raw 2 0x35f7fd5 25 0xf390f330a312330052d232b0129061f0e1b021a4615013202]⟩,⟨2,0x174e591efce4d7bc059ed6,0x1020010001111,[.raw 2 0x1ff7f55 33 0x13601330130064b394b383237322b0127092601fa23501d0a1c0a1b141901fa17]⟩,⟨2,0x2726353239a8ef6a4b468c,0x2010010000111,[.raw 2 0x3df7fd5 8 0x130020132020b04]⟩,⟨2,0x2aecdd25ec95e8bff452,0x2010010001111,[.raw 2 0x3df7f55 12 0x13601330130060138020b04]⟩,⟨2,0x277d2d82c0da25e88deffc,0x1001210110100,[.raw 2 0x1f775df 39 0x1af3302de3104bf2f022907271026461d01a01b5a1a461901a01807cf17013901360133020608]⟩,⟨2,0x68fb76ed0857690c866364,0x100200111100,[.raw 2 0x37ff55f 23 0x12b020539053705330a320530021d02190217040e0a13]⟩,⟨2,0x1aad8ebe3c4d202ffc42d2,0x110101000112,[.raw 2 0x35ddfd7 14 0x139020602020601360133013106]⟩,⟨2,0x2a4acd3152c354718f4266,0x110101001112,[.raw 2 0x35ddf57 14 0x13901360133020602020a013102]⟩,⟨2,0x25fc41a29df4e33764f42a,0x1001010110102,[.raw 2 0x1f775df 29 0x5360a310530052e0a2b021b02190218040e0f13013901360133020608]⟩,⟨2,0x10344ac6fc9f524e6a03be,0x1001201110000,[.raw 2 0x1f7d5ff 19 0x13802053905330f2d061f041d061a0410230f]⟩,⟨2,0xdba99873b295c7306eec0,0x10110201100,[.raw 2 0x3dd7f5f 29 0x1370250391936192b012764230a210a1a2019081320110a0e140d7d19]⟩,⟨2,0xb0684d88f5fa65c80c3ba,0x1011211000011,[.raw 2 0x1d75ff5 23 0x539053705330a320530021d02190217040e0a13012b02]⟩,⟨2,0x1087814464b6d5486d3198,0x1101001210011,[.raw 2 0x177ddf5 29 0x50391936192b012764230a210a1a2019081320110a0e140d7d19013702]⟩,⟨2,0xa8438244afbfd412b6c20,0x110101200110,[.raw 2 0x35ddfd7 35 0x19391430142f0a2e1e2b02273c230221021e0a1d061b04195a06371b01360133013106]⟩,⟨2,0xc6be2e05470191b7309e,0x120101011001,[.raw 2 0x37ddd7d 14 0x13402013801330130022302090a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t68.length) := [(0x9f023982ef84a8cbef7310,2,39),(0x52ba3b77dcf564155d2bc,3,40),(0x2be16331a49211d29879d6,6,39),(0xc9fba0d3fe83b7e1fedd4,13,13),(0x13c539159ccb23ea59ac20,13,15),(0x2a7ebf97bd9c1a995f2aa4,13,22),(0x40f87332cd7dde2e69139c,13,26),(0x26698ad9c19a49d74160c4,13,28),(0x22e190ca6b78e02b03d78,13,30),(0x1bdadcadd308a38597f880,13,31),(0x5aa41f4b3c7122c26c330,14,14),(0xbda0cfdf37cf1fd0599c0,14,31),(0x1441232d9004509353332,14,39),(0x4d8f541a14a4b8460aba92,14,51),(0xaf5626302c7a0f2d89a4c4,14,57),(0x8d0162d3bf4397f40c2a66,15,48),(0x51f32a10f7c6c5ebbd3144,17,43),(0x18e0336498d8b8f3dd3ad4,18,24),(0x4e1b57e298f755779602c,20,25),(0x94bd6ce78a9a873638f7a0,20,35),(0x5e3c2cbbf0769f68263f6c,21,25),(0x28e3684b7822dbb27edc16,21,55),(0x61570edf4c6ea1b346be8,22,26),(0x4855b584c8a455dec9009e,22,46),(0x429c7cf6b07923842460de,22,51),(0x2874184cffda5e44789870,22,55),(0x53184953ea83ef358f896e,23,54),(0xd60467be0f50832ec07f6,24,39),(0x2348745ad1ce887c62a7c,24,40),(0x5e669669633db923c8e6cc,24,47),(0x7b997daedc2bf84aa67c0,24,53),(0x5118cd8f39836f5b726f52,24,54),(0xac1d1dec7b95a89a953d0,24,56),(0x291d58cbe5c48af93c2564,24,57),(0x2f03644363dfa67bbce2bc,25,29),(0x838647b151810f7205ec,25,38),(0x2a40ab75944b3049d9bd4,25,40),(0x29914287b933105b072c6,25,41),(0x318e5f6a6e3e3e5bf0f3e6,25,46),(0xa9d174c4f8736e360a4f90,26,35),(0x896fb47dbad3a931c1897a,26,48),(0x60a56dee33ffa9c1f8a4c0,26,57),(0x5802a0f0bfe0adf988fc,27,39),(0xfd40b057f8aef89e87e08,27,55),(0x27be49088565b268ac83ec,27,57),(0x20328d3662d492f26a63c8,28,29),(0x215b6aea1316c7823669f2,28,55),(0x12a451c424cf25ece7b4a4,29,32),(0x6ae2b95339df675d69eb6,29,39),(0x2d34cae6e5f2af436cb26,29,40),(0x39b6250f07a43843f68b2,29,41),(0x5bd1ece42ca1e0e7ed426c,29,55),(0x1879a538cecb6147f01038,30,48),(0x878bf9eb1b29fe33ccf00,31,31),(0x2f79222e239966faadfb80,32,33),(0x5008ce060e95278920833a,32,57),(0x16c7f4a1a1014513432a64,33,33),(0x4beda2fccddd67be5d4e4,33,39),(0x1d6b8b3dba4b7786a71106,33,44),(0x5c052673d7362967eb552,33,48),(0x1e47320141b9692cfe72ce,33,52),(0xf6ccbccff3d486bbcfb948,33,57),(0xa1c50abbde81508cba139,38,48),(0x398fb663ce522a53d6dfe,38,49),(0x2fdad9373c2c35a7c7ec9,39,43),(0x1485229a8b88aab1ea882,39,51),(0x455709fe77af0c3174cfd,40,51),(0x2c8318d170e9c6019b521,40,55),(0x31c6dc6c33fbd82d3a9d2,41,48),(0x14054b4f1d072d4f6da6c9,42,48),(0xc181d407243d891b9d56,42,51),(0x22255c1af0793884acc3a55,55,55)]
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
theorem conclusion : AffineWireTree.Solves t68 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N68

namespace W113Vega13.C00.N70
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t70.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x547f8e95a6f9883252,0x2010010000111,[.raw 2 0x3df7fd5 24 0x1300264374b356432192b0128012703261e1e1e12029313]⟩,⟨2,0x887b9f9c14d9f61ca,0x2110010000111,[.raw 2 0x35f7fd5 8 0x130020b04013202]⟩,⟨2,0x28b4f54b7d989c3da6,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020133020604]⟩,⟨2,0xa8b2aebde8fa6aeea,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0x40c2273f54ec024964,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0xe6936a9f91f08cb70,0x2001101111000,[.raw 2 0x3f5d57f 8 0x132020130020b04]⟩,⟨2,0x1c57c83cba23a0a98c,0x110101021110,[.raw 2 0x35ddf57 23 0x53805370f33053205300620021d02190a060f13013102]⟩,⟨2,0x148316597be9c1a568,0x110121001110,[.raw 2 0x35ddf57 8 0x133020604013102]⟩,⟨2,0x1db423133584849d76,0x110110002110,[.raw 2 0x35d7fd7 6 0x13302013602]⟩,⟨2,0x13a3f887b8009b61d6,0x1101001020011,[.raw 2 0x177dff5 8 0x13702012e020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t70.length) := [(0x4595eb111bb77bfc46,6,39),(0x18aca017b919260eb8,13,25),(0x12098edb8ed4b4cf98,13,29),(0x261726e6eecd2345cc,13,31),(0x2a8603226e500d09be,13,43),(0x269a2aa9bf7abf4fd6,13,56),(0x9957d8497a0507450,14,29),(0x96af75293e0936dbb2,14,51),(0x3462ba4452eafc84e2,15,51),(0x20291514bc1c230d84,16,48),(0xa6332ff698b691a06,19,51),(0x25a0627afdf7b0b948,21,29),(0xe584f809d23b786b8,22,29),(0x214344bbe5c930c262,22,46),(0xababa199e9fc156f5c,22,48),(0x4b4eefaad2a9780a2c,22,51),(0x4a86eb6166184749f0,23,50),(0x63f442977422b77780,24,46),(0x1c1af0323233da753c,24,49),(0xfd8b4ce860e5b47c9c,25,35),(0x4cb891d1dd59a6fc8,25,49),(0x2669ac0800ade06108,25,50),(0x785f0a15d7cc2893e4,25,53),(0x2cec5188395851962,26,51),(0x22db176407e00441e,27,39),(0x22c1a88567fca1f56a,27,46),(0x74a92e446fde7ba26c,27,50),(0xbee3a7d3424758db6,28,48),(0x3fff048591e10e55c4,28,51),(0x5a769ff2a69770eb8,29,29),(0x269208bec4d4e95eec,29,30),(0x2ac81153971c370a14,29,33),(0x9b90665c2f08f3fe8c,29,35),(0x2142b830559b632c6,29,39),(0x225d639571ff57249a,29,48),(0x46e60ec88f5862d2a2,29,52),(0x1310672d32c901d2f0,29,55),(0xf1d752bb63a2544768,30,35),(0x61f6bee99a7ef60760,30,48),(0x43fa014f6b9d6a8320,31,35),(0x208745721076e0174,31,39),(0xc01f87a4beb0057d98,31,50),(0xfa0df43168ebaa7bc,31,52),(0x695682614062d7fb4,31,53),(0x53be8981fd36e9b35c,32,35),(0x4a1b835d42ba8d122c,32,43),(0x20125860810b7df1a0,32,47),(0x411cb207d2dfd7784,32,56),(0x3beaf325b53c745a3c,33,48),(0x7038ad347225a7abe4,33,51),(0x199ca0b965336866c4,34,38),(0x3974e4792366335956,34,52),(0x1a27aeadc9b45cc9162,35,46),(0x649ea845f9a05c0888,35,47),(0x191f51143cdd0245c40,35,51),(0x2562adcfe894ee3e0e6,35,56),(0xf9610600cfb4664a78,36,52),(0x9d1aac29bbf9cec0,39,39),(0x159d9d1db23a5bc11,39,46),(0x240ddcbf3717a08d1,39,48),(0x13c76a90e64825df7d,39,56),(0xd43c49abd02aadef7,40,54),(0x14b276ae458b2c72e,42,50),(0xa2194935429a60ea2,42,51),(0x772ae6a859fad96f4,43,46),(0xb9197ec3002a5156a,43,48),(0x2db91a982ac16d6f9fd,43,50),(0x33b4fd164d9bbae8202,43,51),(0x1d2e7c40b808d5d903c,43,55),(0x10feff26b9b72d9dfac,45,51),(0x72d9d0d779ed5ecdfe,45,52),(0xc14d0d4ae385f03843,45,54),(0x6001b8c354d6ec14c8,46,46),(0xa41e203b8dce919324,47,50),(0x9603425d1f77b0093a,47,55),(0xbd271befcec7853d2,49,49),(0x105146414dddf04eb79,49,51),(0x41e0541180a75cdc9e,49,52),(0x13d90e9d465839ed998,49,54),(0x7a80c5cdf9a68a5c17,52,56),(0xfe4ba846694040a186,53,56),(0xa7535aa4dfdccf6b0e,55,56)]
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
theorem conclusion : AffineWireTree.Solves t70 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N70

namespace W113Vega13.C00.N71
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t71.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x80f19a02b769545278,0x2110010000111,[.raw 2 0x35f7fd5 29 0xf3828370a350a334b30192d192b1e230a2206100a0e040d5a19013202]⟩,⟨2,0x96231f3dc847990768,0x2010010000111,[.raw 2 0x3df7fd5 24 0x1300264374b356432192b0128012703261e1e1e12029313]⟩,⟨2,0x2c5bc19ba097396b7c,0x1020010001111,[.raw 2 0x1ff7f55 32 0x1360133013006323819361931192f192e192b0227032664233c1d3209019617]⟩,⟨2,0x6bd6a5832b350ee248,0x1201001010011,[.raw 2 0x1f7ddf5 28 0x1370201af3864331931192e7d2d01af2b0227032632233c16039015]⟩,⟨2,0xc6281d533c251b1f46,0x2000100111100,[.raw 2 0x3fdf55f 16 0x12c020138013701360133013002090c]⟩,⟨2,0x3ed14aa824ba209c38,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0x8e86988857bc7820e4,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020133020604]⟩,⟨2,0x3db55d71c0215d8e2,0x121101110000,[.raw 2 0x375d5ff 32 0x323819361931192f192e192b0227032664233c1d320901961701360133013006]⟩,⟨2,0x18061de0f08feb9e68,0x101101111200,[.raw 2 0x375d57f 10 0x12b0209020606013002]⟩,⟨2,0x6d0fc36735f02a686,0x2101101111000,[.raw 2 0x375d57f 24 0x64374b356432192b0128012703261e1e1e12029313013002]⟩,⟨2,0xfc69ad17bc431f3424,0x110101021110,[.raw 2 0x35ddf57 12 0x1370133012e020608013102]⟩,⟨2,0xf261d741fac008e52,0x1201001110001,[.raw 2 0x1f7d5fd 19 0x13802370136012f012d02230209020f013302]⟩,⟨2,0x6f1c95e6c0783760a,0x1001001211001,[.raw 2 0x1f7dd7d 34 0x1360201af3807e83304a62f072a082908cc2304a622281e461d01961b461908cc17]⟩,⟨2,0x1aeb755f62a7e7d13e,0x1021001110001,[.raw 2 0x1f7d5fd 36 0x7d3803a93619354b3102ac304b2f7d2e0427062601fa23018c1d1e0e320903901b013302]⟩,⟨2,0x18bd4ee01513606a44,0x110110002110,[.raw 2 0x35d7fd7 6 0x13302013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t71.length) := [(0x3f4bc6ee724c15bb576,1,46),(0xe5ede412b8ff4101a8,2,39),(0x646a13692db81da642,6,39),(0xe84245dfea47fcce5c,6,53),(0x5f5537d81c61615ac,9,39),(0x46dce539e4491ef0b8,13,29),(0x37a5c999782e8bfbfc,13,31),(0x8ca7a5bac1992a77fa,13,43),(0xa82a62e88e894e0f04,14,29),(0x4261fca3e878a96f410,14,35),(0x51bf296b50484776d42,14,51),(0xda6853afd39261cb8,15,48),(0x3ecf88dafc6040814c,15,51),(0x454096da84a5c4be4c,18,55),(0xc6c3f2e49df2955af4,19,55),(0x1bffa08109844920198,22,46),(0xf28931aa63bfc3319e,22,48),(0x12f07f14392eba12832,22,51),(0x3923d68f6344346aac4,22,55),(0x14b2099567d1b72e378,23,54),(0x33983cb28cb300db6a,24,49),(0xe3c3fdfef4fcaf017c,24,50),(0x69c759ad14ffe6d47a,24,54),(0x6eda0e82746593612c,25,29),(0xaf793a52759272f7a,25,38),(0xcd390ae86a896e22f4,25,50),(0x9a59375f46745e219a,25,53),(0x18b98b6d9b63e6cbee8,25,56),(0x5d109e8caa694d4d7c,26,29),(0x2c101692a5fc388f6a,26,56),(0x8b049bc2f5086686dc,27,29),(0x2400751866f71dbbbca,27,50),(0x3d326d5ff602560358,27,56),(0x36c0d79313ba1910d6c,28,51),(0x148f79972d655f8d90,29,31),(0x294dfa9aa62675d9620,29,32),(0x3b87663585e235917c,29,46),(0x1db907986f8f01aed50,29,54),(0x12641cd8827bba9ef9c,30,35),(0x785e4290fa3e715042,30,46),(0x1687dee334cc438c790,30,51),(0x1087fac55e8e60ee3cc,31,46),(0xfd532f8940c739e0d8,31,53),(0x11bb269f2172e76cf62,31,56),(0xebc90f724880747c3c,32,35),(0x92e797c395d9ec9c90,32,43),(0x52b4b9e280901c2e92,32,51),(0x175cfd81aad7c31b59c,33,35),(0x3cf99a2686297ab30da,33,48),(0x5d8cddd0fa0cfee5e4,34,46),(0xca51d4016c9c2021fc8,35,35),(0x2ad826a77991db4a8a,35,39),(0xbdee90fd2f5e0405b0,36,46),(0x2e8af1ca0a964f68f0,38,43),(0x1ef3889032e93d173d,38,48),(0x325603d9bea30388d6,38,54),(0x382a52e5897acb9f9b,39,46),(0x29f26ea634ec727c67,39,48),(0x122daa985bfd2dee1a,39,55),(0x249bde59ff5e58c965,40,48),(0x3b1d8966d3b42ef897,40,54),(0x11cc9a68fe588c4a64,42,51),(0x96d353adfd418304c,42,55),(0x55bd4376c067e5afbb5,43,44),(0x4820b5c4a5e8fa767ac,43,50),(0x42ab90850838bd14ea4,43,51),(0x2678a1d9f7eaf0f0544,43,52),(0x233c051809353181baf,43,53),(0x9bbb7cc5ae90b2a02e,43,56),(0x1335ec6803b1da9be24,45,49),(0xb0ae811dcc7741aeaa,45,51),(0x1fa9ac2367ce8ea843c,45,52),(0x3a67292cbff1b687780,49,49),(0x39113e131e2c27722ab,49,52),(0x3197183721761b80eb,54,54),(0x5077123628c6ffc4e33,55,55)]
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
theorem conclusion : AffineWireTree.Solves t71 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N71

namespace W113Vega13.C00.N72
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t72.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x58ff00ddda4b94,0x2010010000111,[.raw 2 0x3df7fd5 8 0x130020132020b04]⟩,⟨2,0x2fcf30fd13b6cc,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0x31ad59c8249f68,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c020135020b020906]⟩,⟨2,0x8873abe008858,0x110121001110,[.raw 2 0x35ddf57 8 0x133020604013102]⟩,⟨2,0xda8f33c46628,0x110101200110,[.raw 2 0x35ddfd7 38 0x1af3519344b304b2f192c01af2b012a0e2701962402de23641d0a13141202931b0131020304]⟩,⟨2,0x3bdff829995fd8,0x100100121100,[.raw 2 0x37df75f 29 0x12b020f3505340f320a30052e041d04190418021602140e0d0a032819]⟩,⟨2,0x55d61b6899d310,0x110120001110,[.raw 2 0x35dff57 8 0x133020131020604]⟩,⟨2,0x74a00037d19d8,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020133020604]⟩,⟨2,0x474c0695c8cb0,0x101101111200,[.raw 2 0x375d57f 10 0x12b0209020606013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t72.length) := [(0x19fdefd05988820,1,13),(0x13006e2ab667ea0,3,15),(0x43b843460f0f20,3,16),(0x13ffea1c6c001f0,3,18),(0x3ff63f7bdce858,3,40),(0x526ce132be230,3,42),(0x1fc1f817d959ae0,3,47),(0x2842ac70f25b2a,9,39),(0x6243b5df385690,13,43),(0x522e583a4ecec0,13,47),(0x398449e1ae2cf0,14,35),(0x18e897d2cbcce,14,39),(0xd7c76485e2660,16,29),(0x6388658804f10,18,39),(0x882057f9a0dd0,20,29),(0x6768190c3c31e8,21,50),(0xa94c11d0d4f6c,21,51),(0x17fd294038c268,22,29),(0x380f6eadf9a110,22,34),(0x17c2102993c3e,22,39),(0x691f565757b4cc,22,48),(0x24723045f33cc8,22,51),(0x1e39417d572cc,23,29),(0x784a64f2d90750,24,35),(0x719165c2e43bf0,24,50),(0x138d48770b3cdf0,25,35),(0x3d4a93ad33994c,25,48),(0xbce6b8ab35e0f0,25,50),(0x1204c4c8ecc47d0,26,35),(0x261d24a36b9b48,26,50),(0x99a27ca5b07a6c,26,51),(0x40d0db7d650e40,27,35),(0xaa44961cd108c,27,48),(0x1ee198493186c0,27,50),(0x79ac6985a4cbac,27,51),(0x38e685ecc82a30,28,29),(0x3d50e9df9d1460,28,50),(0x3c97c583049f3a,28,51),(0x30050cf0f70594,29,30),(0x2d1fb488288b2c,29,34),(0x245e9c5cf70bc,29,39),(0x26f5bcd951ab2,29,40),(0xcf2ced02a89206,29,43),(0x4cf389f483f36,29,46),(0x4b9d1baa6d398c,29,47),(0x5f8b36c6868110,30,48),(0x15a36b56c40d9a,32,51),(0x5531d6e5b247e0,33,35),(0x7c2185afeb2dfa,33,51),(0x17e19cf21f3640,34,40),(0xd7a54137638f8,34,45),(0x2da45458cc10d88,34,46),(0x145c0d1a438add8,34,53),(0x67b492623b4a0,35,38),(0x12421aee4ace20,35,39),(0x2644d04dbee6860,35,53),(0x8d98770591dcd0,36,53),(0x1091e524b3a3fc,38,50),(0x16ee308b24f3cc,38,51),(0xcd5d0e0bf151,39,39),(0x4809398f4cd749,39,43),(0x6dcf48f35e73f,39,47),(0x3b41d2e0a7e74,39,48),(0x2252c17ee8812c,39,53),(0x3049c8642edf0,40,48),(0x5d733d71fed38,40,49),(0x2df8ae5312e76,40,51),(0x10d975b9e93540,40,53),(0x87b6e817fbe6c,41,48),(0x67e20b081b32a,42,48),(0xd0153c7848379,42,51),(0xbf480932164c78,43,43),(0x4b76d1f0da52fa8,43,44),(0x3541abcc58d3b2,45,51),(0x175d2ac44e07fb0,46,49),(0x2925d29c8b72044,46,53),(0x63ce18fce4d8a,48,49),(0x1ca6354ad5e46c,49,49),(0x1183cb6e3790000,50,53),(0x6ea109f9232004,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C00.N72

namespace W113Vega13.C00.N76
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t76.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xa4e190654f2a49954e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,0x40ba205e5e68a923c0,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13502012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x44c2ad22edb96012a,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0x1266d175dc584c6d6,0x1000010121100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,0x3da9237385ffad4154,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x13302012d020104]⟩,⟨2,0xbda8a059abfa59db0,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013302]⟩,⟨2,0x1c5f187a558c8f4536,0x2101101111000,[.raw 2 0x375d57f 8 0x132020b04013002]⟩,⟨2,0x1f1cf974ebdc66c7a,0x1000010111200,[.raw 2 0x1ff757f 17 0x1340205360a350a23021f061d020e050d]⟩,⟨2,0x658e6fb41fcce6790,0x1001000121100,[.raw 2 0x1f7f75f 19 0x13602053405310a24021f021e041d020d0a0f]⟩,⟨2,0x26e979350571c36e5c,0x1001000111200,[.raw 2 0x1f7f57f 17 0x136020531052f041f021e021d020e0a0d]⟩,⟨2,0x23bf1c1922a6230ccc,0x1001000211100,[.raw 2 0x1f7fd5f 15 0x136020f351423021f061d020d050b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t76.length) := [(0x47f182e227e3549684,1,22),(0xdbe5fe4f8e6b1a7e58,3,26),(0x2c1fd70c28a99f36ec0,3,33),(0x213500efc7e58a18dc,3,38),(0x12ec19bc51d15ea392,3,40),(0x60ca1a55cb9d34d60a,3,41),(0x95646833b8cda9d8c0,11,13),(0x1d61669b93afa2ca60,11,14),(0x25e265e1c3bf52f92,13,39),(0x15fbcd021423d043e2,13,45),(0x54aedb67e11f9a3eee,13,52),(0x58d2e965683fb9a8f8,14,35),(0x1758d79c3df8ce386,14,39),(0x2c6974b2b41fdcd47c,14,48),(0x306f7d63284c6d143e,15,53),(0x7eae715c99d8760166,16,48),(0x7bd412ac295aa4410,16,54),(0x33dc7deaf393b2a6,18,39),(0xb0d66104004c3d1f92,18,43),(0xb1ab928b05d22e3da,18,45),(0xcce1e230ea301d45c,18,48),(0xecbdbb9347d3e1c598,20,35),(0x4e94e0bb65d3193a30,20,43),(0x8ccd59665383e88c58,20,53),(0x4d9394c947693e9654,20,54),(0x23aabc017ba08e6230,22,29),(0xbd657878e1cbb0394,22,33),(0xb2cf269c41a581390,22,44),(0x3868183e1fe8aa4908,22,48),(0x33739cab51408c8af4,22,51),(0x813638b6e3d79eb512,22,54),(0x467ae0b2ad45c2f690,23,35),(0xf1facebb66ab32a8a0,24,35),(0xf9db7c95e8369cfe,24,39),(0xe2d7f116c7f07b130,25,29),(0x8f29e9857ab41f638,25,30),(0x7a0b99664531e901b4,26,35),(0x8df7b2aaf5c163ee,26,39),(0x47395eb4fa2b5df21e,26,48),(0x162ed4430caba33950,27,32),(0x102a6e2b9c6e29854,27,39),(0x2a714d1a160aa498b8,27,50),(0x62b2966163e87fb328,27,51),(0x6c012ebf6fe25b75c2,27,53),(0x46584623509556afc,28,29),(0x12a854f9b7b97077fac,29,29),(0x6b71e45321e7e3303c,29,30),(0xf4df7032d290c4eec,29,42),(0x3ccb692b043110f0,29,43),(0xe954acad38af2c3172,29,46),(0x382f6a59cbcf1ce230,29,51),(0xba7b17ba746bfc5fc,30,31),(0x118635ce1c3be33b16,30,54),(0x3b9adf84664a3bf19c,31,31),(0x563bd84b90c0bc6ba,31,39),(0x8da0203902cf884434,31,48),(0xd9a34f438c58563b6,32,54),(0x187b47d9b3a48f1ec48,33,35),(0xc7188c1b5e132834e6,33,43),(0x7d060d8c825379746a,33,53),(0x81a89461f9a94546d8,33,54),(0x1e7d868f2ad7f15f14,35,38),(0x5a86ef7a5eedf6a44a,35,41),(0x128bb6a805748c8aea,35,42),(0x47533149f970aab20,38,52),(0xb961fc6fa9568aca5,38,53),(0x2a4a0143115da600,39,39),(0x8706e6230d8ece9ea,39,43),(0x4bbd89c0627510e2a,39,45),(0x3d34af3cbc6e3976e,39,54),(0x86abedb12d2c7c7d8,40,48),(0x206d3206ad9b2838ea,41,53),(0x1f0fe1da870e977c2a,41,54),(0x12c18fc35b181ec63,42,43),(0xa1771285eac9eeb,42,48),(0x10e39c73e7b0a6c4c,42,53),(0x14f3fc22a46bbb306e,44,45),(0x55537be0059be94ef9,45,48)]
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
theorem conclusion : AffineWireTree.Solves t76 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N76

namespace W113Vega13.C00.N78
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t78.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x106be74ad7657ffdc0e,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b024b3664336430322e0328072764230a1f1e1d32191e163209320301e11b]⟩,⟨2,0x11296442dea78795404,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201360209020306]⟩,⟨2,0xc6581e7f478f9e2562,0x1001010121100,[.raw 2 0x1f7775f 29 0x1340209040a3714360a340a30052c052b0a23101d021202100a031e17]⟩,⟨2,0x4f3d1c5b29b7b0d0a4e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,0xb41cc8a5321bb35a92,0x110101200110,[.raw 2 0x35ddfd7 29 0xa3705360f350a300a2f0a2b01273223041f101d021b19170131020304]⟩,⟨2,0x743dd1a267170fabbe,0x1000010121100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,0xe073b62753bba7dd7a,0x2101101111000,[.raw 2 0x375d57f 8 0x132020b04013002]⟩,⟨2,0xbe429fc8b966ca074,0x2001101111000,[.raw 2 0x3f5d57f 8 0x132020130020b04]⟩,⟨2,0x12323a05fbd05234bd2,0x110101021110,[.raw 2 0x35ddf57 23 0x53719340530052b01270621021f0e1d0a031913013102]⟩,⟨2,0x136515494931fa9a8c0,0x2010010000111,[.raw 2 0x3df7fd5 8 0x130020132020b04]⟩,⟨2,0x19b75cbc03f9b3b9f6,0x2110010000111,[.raw 2 0x35f7fd5 8 0x130020b04013202]⟩,⟨2,0x4419d28412c5a9add0,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0x25b3c0386a874c9f14,0x110110000112,[.raw 2 0x35d7fd7 14 0x1360130012b0209080133020304]⟩,⟨2,0xd94d25d0c95e68730c,0x1001010210001,[.raw 2 0x1f77dfd 25 0x1310205370a3505300f2c052b01273223081f0e1d0a031915]⟩,⟨2,0x21c9f68c020b543fe6,0x110101020011,[.raw 2 0x35ddff5 29 0xa3714360a340a30052c052b0a23101d021202100a031e170134020904]⟩,⟨2,0x7a629c222b5ae16100,0x100200111100,[.raw 2 0x37ff55f 12 0x12b02013601320130020908]⟩,⟨2,0x9069455245a7c299d4,0x101101110002,[.raw 2 0x375d5ff 14 0x1360133012b0209080130020304]⟩,⟨2,0x8c28c8db0cd9a81382,0x101101111002,[.raw 2 0x375d57f 14 0x1360133012b020902030a013002]⟩,⟨2,0x569969a4db5e7527ee,0x1001020111100,[.raw 2 0x1f7f55f 8 0x134020904013602]⟩,⟨2,0x56fef68b2ce46d22fa,0x1001001111002,[.raw 2 0x1f7d57f 14 0x13302030401360130012b020908]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t78.length) := [(0xc7d79e9df60e1266c4,1,39),(0xb0c0b217113cea32b7c,3,15),(0x61e6101a6b1cac3d184,3,26),(0x4bd8b5c6f7dc9fd7a90,3,31),(0x5de60a1d53c873985bc,3,33),(0xd1fa60d148b6db454,3,40),(0x1908b94dd64e1cebc58,3,41),(0xe152ac9cde9a36f960,9,24),(0x584a828f93e2fd451e0,11,14),(0x7e06bc18703ca26380,13,43),(0x7447206f8247cdd38,14,14),(0xc6809b364016906a,14,39),(0x1dd53e56f54c7b2e1d6,14,52),(0x98bb075169846ebb752,16,43),(0x298d575c331d25fbc18,16,48),(0x789897a12795e4f7846,16,55),(0x2c614a6da64a53985a6,18,43),(0x98fa6e696588bc616a,18,55),(0x1237b570239def57916,19,43),(0xb68bd9a711d2e7d338,20,22),(0x14c676a7f3545e86bd44,20,35),(0x23ff1c98586d2e0d824,22,29),(0x2a8f55d7d253876ebba,22,46),(0x13df89ba9c14c2dd3c4,22,48),(0x454050c00d5153033fc,23,35),(0x19be709e60ad9e408ec,23,53),(0x1ca1810b7abbefc9fac,24,35),(0x25109fe61f805a1720,24,39),(0x1c646923a42444900e6,24,51),(0x89bb7855963fb02119e,24,53),(0x741581414c0d947334,25,28),(0x8fa5f85facf5ff99158,25,35),(0x2c50055f2902468e1d2,25,51),(0x36a8e094e5b9d21ddd2,25,53),(0x1d7ef5fa76c1fc950da,26,53),(0x4504a667c9f988f34e,27,39),(0x3acb315924dbf9af20,27,45),(0x23bebae5e772249d5f2,27,46),(0x41b7a451e6618bd5378,27,53),(0x66b0f7816a85e67a0f0,29,29),(0x51ae84d90c0e84df9b0,29,30),(0xc6630b301f8abcfa50,29,39),(0x6d4c115c7e0f9c02638,29,43),(0x93f77c68c4d07a86d0a,29,46),(0x3e8b7946bceddc99e6,29,47),(0xf3d2b903256b168677a,29,51),(0x152c251a934768b6a8,30,31),(0x67fe27a9900865e3adc,31,35),(0x6deb84bf758c1ce548,31,39),(0xc63c23e03a6809b3d0,31,45),(0x1e2b9399cead06d37ea,31,46),(0x1ccd1039a6c2dd345c4,33,43),(0x129f02cb6c11c0f6f8c,35,38),(0x172cd9befdb7f8f7fa,35,41),(0x208ec97f92e6a282,38,43),(0x6acc4bc143e362c639,38,53),(0x9c632e2652b3936c6,39,39),(0xa8c02a93dde945da5,39,43),(0x91c0d332ea88cc13d6,39,47),(0xb74e959fceb7ec439a,39,48),(0xc24131e92d5a1e904b,39,52),(0x6a2c4bd3bc13a0ad4f,39,55),(0x1065f627f5f4ed474a7,40,53),(0x5489c2c28bca4a73b,41,43),(0x831b804af822ad4a3d,41,53),(0x2b45f43a24f5013f25e,44,55),(0x37a0f27544040c4567,45,52),(0x2d58667d81b54dfd005,46,46),(0x422988e14a674b36e2,47,51),(0x333f2baaac07759b9c6,47,55),(0xc1d4056eff5b05f38d0,48,48),(0x2b8827c12943505d6b1,55,55)]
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
theorem conclusion : AffineWireTree.Solves t78 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N78

namespace W113Vega13.C00.N80
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t80.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3a301daa0aa499b2a0fa,0x1001010200110,[.raw 2 0x1f77fd7 29 0x138021e3605330530192e052b0128322308210220021d0a1214033719]⟩,⟨2,0x3b68973fc033aa95d88c,0x1001010201110,[.raw 2 0x1f77f57 31 0x1380203040196367d337d30192f7d2b04290128322332200a1d321c029317]⟩,⟨2,0x17fbe221a412371742e48,0x2010010000111,[.raw 2 0x3df7fd5 8 0x130020132020b04]⟩,⟨2,0x382996d4066deca74e758,0x1000210101100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,0x3a2b36fc6a4c440a8b18,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13502012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0xa5961ce81575c2a4d0e2,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201370206020306]⟩,⟨2,0x14a0128f1cc8852a1422c,0x1001010101210,[.raw 2 0x1f77777 23 0x13802030405340533052f052d0220021f041d020e0a11]⟩,⟨2,0x558d8a160c3c100be59c,0x100200111100,[.raw 2 0x37ff55f 12 0x12b02013701320130020608]⟩,⟨2,0x7fa3d41c57fe6aab4e90,0x110101010201,[.raw 2 0x35dddfd 23 0x5340533052f052d0220021f041d020e0a110138020304]⟩,⟨2,0x15ce34135ad25efddfe8,0x110110020110,[.raw 2 0x35d7fd7 32 0x23370f3601a03432300a2f322b0327041f041e401d0a1b040d55190133020304]⟩,⟨2,0xba78e082aa261aaf8404,0x1000010211100,[.raw 2 0x1ff7d5f 29 0x1340205370a361435143305300f2b01272823041f141d061602121e19]⟩,⟨2,0x2fbd8d50795d7357d91e,0x1101001210001,[.raw 2 0x177ddfd 14 0x133020b0401380136012e020308]⟩,⟨2,0x9dd0c0fd044f957eb5ce,0x1001001110002,[.raw 2 0x1f7d5ff 23 0x133020a370530052d052b0221041f021a02100a031913]⟩,⟨2,0x78621c0467f8302e1d4c,0x1001001111002,[.raw 2 0x1f7d57f 21 0x1330203041e3705363c303c2b01290a1f0c1b5a0f]⟩,⟨2,0x3c6371304a671d62dc42,0x1001001121001,[.raw 2 0x1f7d77d 32 0x13302030423370f3601a03432300a2f322b0327041f041e401d0a1b040d5519]⟩,⟨2,0x311b73e5bf4690a90fa6,0x1011211000011,[.raw 2 0x1d75ff5 12 0x13701320130020608012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t80.length) := [(0x21ae9f948ac0a02bceac,3,38),(0xe1f3b5a804694a296c74,3,40),(0x1098cdd15f7dc63668c50,3,41),(0xd23fe8eda7dc24b76948,3,42),(0x2d90725b4abd1de94d68,13,14),(0x2cd6063d5ee802d1f44,13,17),(0x99bfaa81c017958afc58,13,18),(0xd80bf0fc704619f2370c,13,43),(0x61e48089cdee51a36f0c,14,16),(0xa0d694876f28d2bc421c,14,31),(0x28c230cf3391ef0d6d02,14,39),(0x1715c4167c65a82cae2,14,52),(0x2d3db155b29f0230f4d76,15,48),(0x2112c202cf1dc3a632948,15,52),(0x34c7de720fdd988861c,16,18),(0x8eb080852e8c295e394e,16,44),(0x25a8bf102d3b9840db202,16,48),(0x2545fc9141c0f32befdc,17,18),(0x61205706db68ba3a9160,17,43),(0x9fb970990c3b49967618,18,18),(0x2bda6bac71520f194f61e,18,43),(0x46acbd5c2d3bfb0501fec,18,52),(0x212550927620bba0eaa30,19,43),(0x1189c136f4ab0be86bf5e,20,43),(0xab7d8149ed6d88a6040,20,55),(0x88d2b07454d6709b3b94,20,56),(0x35858c97b60c4b36e77c,21,35),(0x1d29c64e20784defc04a,21,54),(0xc4a6dffcaf12b452afe4,22,22),(0x4489d650cb35589bb2a4,22,25),(0x9076ed6d97d9ad1b8bdc,22,35),(0x4873ef04b35bfb43c4a6,24,39),(0x47905bfc9f6b6361d5d4,25,27),(0x162dcecea27caf941de,25,38),(0x14bd9ed2d398ec5e1030,26,39),(0x2ed8437f5974e2d14fa1e,26,52),(0x36b01a435129ed87be74c,28,29),(0xb0a41dc4b8987e6d3006,28,46),(0x1c60f2d48a6cfd6f82ebc,29,29),(0xa0fb77d86351421ba86c,29,30),(0x212251500f1abc7e5adb8,29,32),(0x13dedb2248f8383e57c0,29,39),(0xf661c4d20d0a2725c90,29,41),(0xceb9742a073f1a6f736,29,42),(0x51141ef28dec3e6f64e08,29,56),(0x1c531b95f6780458a4ba,30,48),(0x4d104768ec979d85bae,30,51),(0xb3b669c8cbb16a73204c,31,31),(0x143f6876fe83b122d694c,31,32),(0xe134921b1ae1145ddb0,31,39),(0x1571b6503400fa694686,31,40),(0x9bf1f249b7c8f9307674,32,32),(0x13b4c6e003fc33c856bba,32,48),(0x12a9586f289fbdf8ce4f8,33,52),(0x1918b4f34535d9279239c,35,38),(0xb2c7119bde128c625e54,35,40),(0x231e2fbf1709a5c558e6,35,42),(0xb3e7cb2b53fb19e21ba2,38,53),(0x57ae9742ef6ebbb702a1,38,54),(0x845bcb5004a161e99af0,39,43),(0x1ef668d1ce5e2c5d2ac,39,55),(0x6ff33161754a51e96ec3,39,56),(0x533180797126c9ec245,40,43),(0xc086117bc8fe79d8729,40,45),(0x3c35dfe187597a2b640,40,48),(0x1c91dc4ff43958d4f3ef,40,52),(0x5c37d36860fa3f45973b,40,53),(0x12e607f07827a0c5faf4,40,56),(0x71513f8c99892945b160,41,45),(0x91ea05e4343d1ecc78b,41,46),(0x8828c16c3b2a5dd848c4,41,51),(0x9e82cb3936da137aaa27,41,56),(0x2df94b7700ad1ae010b2,42,48),(0x464ab0415863c8b2140f,42,51),(0x137fa9bb359f226d7f62d,46,46)]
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
theorem conclusion : AffineWireTree.Solves t80 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N80

namespace W113Vega13.C00.N82
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t82.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x67023c227d758e0de,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201370206020306]⟩,⟨2,0x19bf4afef64ba9595c,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0x807e4dd9e0acd7dc6,0x110210000111,[.raw 2 0x35f7fd5 19 0x1e3705363c303c2b01290a1f0c1b5a0f013202]⟩,⟨2,0xdf1b6845c34300c8,0x100101111200,[.raw 2 0x37dd57f 10 0x12b0206040130020904]⟩,⟨2,0xc7a9b876e70c8f72a,0x2010010000111,[.raw 2 0x3df7fd5 8 0x130020132020b04]⟩,⟨2,0x79c1b829591a803f0,0x1010010001112,[.raw 2 0x1df7f57 14 0x13002030401370133012b020608]⟩,⟨2,0x1b06aa9d896dbbb236,0x1000210101100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,0x14aa31c53bb1c0444e,0x1000010121100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,0x208856e15c23fc214,0x1001020111100,[.raw 2 0x1f7f55f 8 0x134020904013602]⟩,⟨2,0x8eac2d07cd68b59a,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13502012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x74c14d3e622c7b8cc,0x101101110002,[.raw 2 0x375d5ff 14 0x1370133012b0206080130020304]⟩,⟨2,0x53ceeba65c937c002,0x110110200110,[.raw 2 0x35d7fd7 31 0x3c370536233414302d2f142b01274623161e0e1d021b040e50190133020304]⟩,⟨2,0x19a582b6a9cf1b410,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x133020539193705300a2e1e2b141e021a06160810040d4b15]⟩,⟨2,0x69b3616f53df87ff2,0x1001001211001,[.raw 2 0x1f7dd7d 31 0x1330203043c370536233414302d2f142b01274623161e0e1d021b040e5019]⟩,⟨2,0x4dd44dfc35112f848,0x1001001111002,[.raw 2 0x1f7d57f 21 0x1330203041e3705363c303c2b01290a1f0c1b5a0f]⟩,⟨2,0x30d27d7f827a75c4,0x1001001121001,[.raw 2 0x1f7d77d 26 0x1330203041937193601aa343230322b0327441d0e1b04105513]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t82.length) := [(0xb335ec69f6c7a29a6,2,39),(0x164b0a51bed299453c,3,18),(0x258021667e4128c8e0,3,26),(0x51d07d416e235d0648,3,33),(0x797b567dbda5fd9ea,3,38),(0x5f1ccae0c6d54df12,3,40),(0x3c0c35e462f8d1a02,3,41),(0x8d4c672ab7e746bda,3,42),(0x9698727bbc03c684a,9,39),(0x54d36005e3427311d6,13,43),(0x28d67c88a42330ecb2,14,48),(0xa70dbf39996d17c46,14,52),(0x153c79c59689f5f194,15,57),(0x2b3b883b266bc205a4,16,43),(0x2bbcae7bef74e6c6b8,16,48),(0x138d7b148f233b5d2a,16,57),(0x731fd1be42a4e542,17,48),(0x19a6657a00460e181c,18,43),(0x1f0e35c5653cc8073e,18,48),(0x177a226dd76ff6e3a8,18,51),(0x898cce6636f52e492,18,57),(0x5c7a3a71cfd83d1e6,19,51),(0x45f001c47988fe5ecc,20,35),(0x3eb1b2147d8b481c4,20,51),(0x13c80f3d13dafef658,21,53),(0xe5136f878602000b4,22,29),(0x1f324827481a575df0,22,48),(0x4d4425f00bfae4694,22,57),(0x1d147b1e53ad52e8a8,23,35),(0x15eeeb332251c0e3e2,23,53),(0x428097ac82f0959b90,24,35),(0x4331877f3ce8f2ba34,24,53),(0x7b6b63b81c6c5af808,25,35),(0x18b8740cc692111ba6,25,46),(0x2d2bb49b220fb7ff00,25,53),(0x13157c5533345d6536,25,55),(0xabbe49df1704c78ae,26,56),(0x14ea239c34190b01c4,26,57),(0x5d4f6ca5ef5fa08a1c,27,35),(0xb73afedc56f29bca,27,39),(0x6086aa3e102c0558a0,29,29),(0x920f32d55dbab63d40,29,35),(0x3b1ab2934d36904dc,29,39),(0x52c86bc6e56063b134,29,43),(0x10a4c790955b709f6a,29,46),(0x67fe6eaf485e03130a,29,51),(0x9746d60c2a58dade94,29,53),(0x218b85d388cf4d99b0,29,55),(0x167245cc0ebb07d474,31,46),(0xaddff960c669f35b2,31,56),(0x7561057f5534a83c,33,39),(0x56986565dfba42b5e,33,53),(0x13a06ab55c8ba07740,33,57),(0x33d0d3c80fcf878fa,35,38),(0xd91a021ca463065242,35,46),(0x600ce936a3baf9b79,38,53),(0x18ede1bb63de36ed,39,39),(0x244959be5152de908,39,43),(0x215b6f8b2f0b911b6,39,44),(0x18664f76107ab24c0,39,48),(0x9ffff213f3c92748,39,51),(0x19f25982f9ed8d174,40,48),(0xd7ebc7cf176aa168,40,51),(0x983fe7294865c1d4,40,57),(0x228e44f9a60677cea,42,48),(0x3488ef46f167eb81,42,51),(0x4e43729738d4d177e,42,53),(0x35bb616fd25c026c,42,57),(0xefeed7edb2a6679e6a,43,44),(0x1170c3f958ea129c01,43,56),(0xbacb6a1c1e2c27e5f,45,45),(0x5ca23c03884f62b9af,46,46),(0x48366b65331a4826fe,46,55),(0x435eb65ab16bc8a92c,50,51),(0x1cac8f9c532aa1b194,51,51),(0x4bb6103781fc75982,55,56)]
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
theorem conclusion : AffineWireTree.Solves t82 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N82

namespace W113Vega13.C00.N83
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t83
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t83.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x2d0b30b2dad11a4d5d,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0x31f44ce60d1541f3d6,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201370206020306]⟩,⟨2,0x6bd2fa68681ce7af6,0x2110010000111,[.raw 2 0x35f7fd5 8 0x130020b04013202]⟩,⟨2,0x4c3517b7bdd146c37a,0x2010010000111,[.raw 2 0x3df7fd5 8 0x130020132020b04]⟩,⟨2,0x14accf454ca53c5772,0x110210000111,[.raw 2 0x35f7fd5 19 0x1e3705363c303c2b01290a1f0c1b5a0f013202]⟩,⟨2,0x574a5680a355fba5ec,0x110101000112,[.raw 2 0x35ddfd7 10 0x1390201040131020304]⟩,⟨2,0x6a2994d2b124d249e,0x110101001112,[.raw 2 0x35ddf57 10 0x1390203020106013102]⟩,⟨2,0x2086283f70f7ce237e,0x1000010121100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,0x114c6fa004e117dc2c,0x1001010111200,[.raw 2 0x1f7757f 10 0x1340209040139020104]⟩,⟨2,0xf329c84b69692fcde,0x101101111200,[.raw 2 0x375d57f 10 0x12b0209020606013002]⟩,⟨2,0x2bb6f6121b5cdea3ac,0x2101101111000,[.raw 2 0x375d57f 8 0x132020b04013002]⟩,⟨2,0x9d64979028b714dde,0x110110200110,[.raw 2 0x35d7fd7 31 0x3c370536233414302d2f142b01274623161e0e1d021b040e50190133020304]⟩,⟨2,0xd7210482c1c75c3f9c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,0x5c8d643e4995ad34e4,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201390203020106]⟩,⟨2,0x2de92c762dd9428cc,0x1001010111002,[.raw 2 0x1f7757f 10 0x1310203040139020104]⟩,⟨2,0x251837dec675018d23,0x100200111100,[.raw 2 0x37ff55f 12 0x12b02013701320130020608]⟩,⟨2,0x2f6d4b756fe03add8,0x101101110002,[.raw 2 0x375d5ff 14 0x1370133012b0206080130020304]⟩,⟨2,0x39ccdd5e2ace67620,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013502]⟩,⟨2,0xee27934e0efdbf032,0x1001001110002,[.raw 2 0x1f7d5ff 23 0x133020a370530052d052b0221041f021a02100a031913]⟩,⟨2,0x406d731c6bd257370,0x1001001111002,[.raw 2 0x1f7d57f 21 0x1330203041e3705363c303c2b01290a1f0c1b5a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t83.length) := [(0x9d64979028b714dde,1,39),(0x37de1be2dd52c417058,3,13),(0x1bf821e5c7334225848,3,19),(0x17dfd8e222119761abc,3,26),(0x16afc84f90da64ac5dc,3,33),(0x160712c958aad63232,3,38),(0x2c710097882e27dfee,3,41),(0xa08e743b8dd51843bc,13,35),(0x14da093908e48d727e4,13,43),(0x122c1769d197c223880,13,51),(0x12fa223d12cd53aae2,14,39),(0x12fa199b4f8ee8e49c0,14,48),(0x4674f3cbf5d3c9509c,15,48),(0xdba88d5c6b420c6b9e,16,48),(0xa63dc9c3d8778e50f0,16,52),(0x2d01c5faf0d0cc30e8,17,29),(0xafd600a8b2ff66238,17,39),(0xc650048f41bf1e9609,17,43),(0x384819f707ffaa3276,17,44),(0x333b366a4f92416a54,17,51),(0x2fbb930fad795157a2,18,43),(0x823b52823665569680,18,52),(0x329cac9c727b4a75c1,19,43),(0x28a960f173075e76924,20,35),(0x11f4d68c4e0e7885be,21,55),(0x10d260159607bbe9cf8,22,46),(0x1d621035e8d64054b4,22,55),(0x1230e077eee5f0a467c,23,53),(0x231659cb2307227e540,24,35),(0x103b9a36536d9bbd0e,24,39),(0x24723ef5e2b9dfbecc,24,51),(0x22b16317d097c3663f8,25,35),(0x9dbeee7ed3476e09c,25,39),(0xb5e879618d66da7c,25,40),(0x100a4b81f4e836ad3e,25,46),(0xba9bb3f71c8621bc96,25,51),(0x5d7a357fb8f0f72db8,25,55),(0xb512e0fac49eb2000,26,29),(0x52fcfc90491afb1130,26,35),(0x4e64f0985413c3642f,26,43),(0x8b24cefa6a4e814f98,26,48),(0x8e8a4fb531cf2ab0c4,27,29),(0x77c33bf799b81ebf4,27,39),(0x187e08fe5de4ca3638,27,46),(0xef3119434ea3ad3ee,27,55),(0x8ee79b263242aecdf4,29,29),(0x739902f84295dd678,29,32),(0x1f76e1746c88f015a0,29,33),(0x15cec9978c422fefec,29,39),(0x11fbdd741ef92d0ae3e,29,43),(0x1bed992b88a7a337054,29,46),(0x20bf243a9e3b8f2c112,29,51),(0x5b4a5c319383a561e0,30,46),(0x2d5556eb51d86b63d8,30,55),(0xb51a25fc4fe8cf6d4,31,39),(0x4f3c0854d3552e47c4,31,56),(0x17356c80ae1274143c,31,57),(0x95dfd784622814126,33,39),(0xf20268953b7013b953,33,43),(0x1b295122888d1dce1e,35,38),(0x142357318bb747c3ec,35,40),(0x1bcadbdb0c7282c172,35,41),(0x2f3ea01b35d5a2fc86,38,53),(0xd8455000a036bb266,39,43),(0xeccca491e702d5631,39,47),(0xe1c17ad7824af2fd1,39,52),(0x42733ded59ccc362a,42,53),(0x19dbe5ff270667df7e,44,44),(0x5482fe67354a250861,46,46),(0x1a240e5ae136c760294,47,47),(0x1343c63e7b54e0378a,50,51),(0x8e427c411583ad33ac,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t83 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N83

namespace W113Vega13.C00.N87
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t87.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xaaf92a9e3ebe07fd87226e,0x1001200111000,[.raw 2 0x1f7f57f 17 0x138020531052f041f021e021d020e0a0d]⟩,⟨2,0x717fcb1f8ff7b8c3ee3628,0x1001100211000,[.raw 2 0x1f5fd7f 23 0x13802053305310530052b0a23021f041e021d020e0a13]⟩,⟨2,0xd860f1d374ac460c30d6fe,0x1020110101100,[.raw 2 0x1fd775f 30 0x32383234323319317d30642e4b2d0228082764240a1e0a1701e119013502]⟩,⟨2,0x12790321681accdd90cef0,0x1000100120100,[.raw 2 0x1fdf7df 10 0x12f0201350207020306]⟩,⟨2,0x199fd4aa738979af4b250e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020135020704]⟩,⟨2,0x51908d3647cdbd7a8032e6,0x1001000111200,[.raw 2 0x1f7f57f 17 0x136020531052f041f021e021d020e0a0d]⟩,⟨2,0xb7ff17cdf2d8080d57a3b4,0x1000010121100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,0x103ff427b3bca81eaf5422,0x100101111200,[.raw 2 0x37dd57f 10 0x12b0206040130020904]⟩,⟨2,0xe1c85927cc74dc03946780,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x13302012d020104]⟩,⟨2,0x4bc18ade281b68e3766668,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013302]⟩,⟨2,0x16ea51c6f61278524bd538,0x2010010000111,[.raw 2 0x3df7fd5 8 0x130020132020b04]⟩,⟨2,0x326da4f7c8d69dfed9941e,0x111011021011,[.raw 2 0x3575f75 10 0x1350207020306012f02]⟩,⟨2,0xb72769c86c61fa12701c,0x110111020011,[.raw 2 0x35d5ff5 19 0x534052d0a24021e041d0219020d0a0f013602]⟩,⟨2,0x1163f27f0cd9d8ffa49eee,0x121001010011,[.raw 2 0x377ddf5 30 0x1350232383234323319317d30642e4b2d0228082764240a1e0a1701e119]⟩,⟨2,0x206ce99750d6c47a61d90a,0x110101020011,[.raw 2 0x35ddff5 10 0x1350224040134020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t87.length) := [(0x6c0c7d5679569d20ef5f2ac,3,13),(0x58f9c82bfd9a9f32fdf0a38,3,16),(0x25483477996dff85da3c174,3,33),(0x635d9da428e8389ba8bc76,3,40),(0x1aca113af7e8e36c5eb3b40,11,13),(0x13d774ad52ddc5e3322440,13,14),(0x749a6c1b2443572725cdfe,13,53),(0x6adf0dceb646ab9581b3c,14,14),(0x172479df10150774cfebfa,14,48),(0x5acd3f94314dee000f966e,14,55),(0x5bc5483fc917711edf82c,16,18),(0x2b17722fc59353f0a8ff666,16,48),(0xe6112424b10b6b23b8e8aa,16,54),(0x55dd529567a78fb32335a8,16,55),(0x5247a2723a2e81542826d8,17,45),(0x203ddc21b01ce66da8452e8,18,43),(0x199428ba01e4f54d212535c,18,48),(0x3045558139c2abacbffe71c,19,35),(0x1a110251eaca381839626,19,39),(0x3c224ca749008a706bba66,19,43),(0x1d95ea6c6563a985778d3c8,19,56),(0x40672648a5e325dac7ced8,20,43),(0x168426c97d41a6443f96e6,21,45),(0x2024d5502eec8cd7249688,22,47),(0x9b3ef31a67bf51562559c,22,48),(0x4a9547d45c34bf01980f88,22,52),(0xffd24830cd589a094b46a4,23,35),(0x3f592bcbea65e96ee39ec2,23,43),(0x21fb13917738f19e9a4a0c8,24,35),(0x16372d7677e2b72c048420,24,49),(0x9a419b1b59f271494e423a,24,51),(0x9ba82805c0ad58414e574,25,28),(0x5e369004d7956b23415bc,25,39),(0xcc2f2df04c23d75f64ff44,26,35),(0xfe0d6f207b94728d91b3be,26,48),(0x552fc04867861e9cae3aae,26,51),(0x1eff7c6ca84b2d172e90534,26,52),(0xfc1b1ce81ddf7b71413ece,26,54),(0x290e571cc9dcb7cb5a8c44,27,49),(0xc0320c17d3e9d16c6b1914,28,48),(0x1db49227a1946d86cd1f422,28,56),(0xea48d1a77111725d8e1774,29,29),(0x1595ba9222e264bb9cb964,29,30),(0xb85cf62282cf478943e7e,29,39),(0x16285347e845108c541d374,30,31),(0x6436c78786eb62883ea502,30,46),(0x17b91bd23fd42c8aa70d30,31,31),(0x319a8381daeac4d1cef11c,31,32),(0x9a69b1ed1d532628b5a10,31,40),(0xd0e072fbb8a022a066605c,33,35),(0x121c6a6056558416ab27534,33,43),(0x1718798fd9e0ca0cdc1ff8,33,45),(0x1baf6f9985e5f95365108,34,39),(0x734fed61ab834b7a3339aa,35,38),(0x93731e1cee9f6cde056a7a,35,41),(0x46faf157d1e11bc8d1afde,35,42),(0x22db28a86e250c9d1bba0,38,45),(0x1735f13b6f882f2d96073,38,48),(0x219e2cc37d006e3b433cc2,38,52),(0x27f7ef9344d43143aae774,38,56),(0x1dab52cbfed4433c31ede,39,39),(0x358020f19a929cfbe374ba,39,43),(0x22289b90b74eeb1653bd7a,39,47),(0x6f653eee59f6a028b8c70,39,48),(0x2cec9c3dbf074b499285a3,39,49),(0x2ceb65f2fa5c66dbb70507,39,54),(0x59a114e1643667f0ea068,39,56),(0xfa5fc3f402bd5018f804e,40,48),(0xdee7496e5167fbde0361c,40,52),(0xae9ec799cf0e92923b7e3,41,43),(0x1e95c1f508867da827d5ec,41,56),(0x4947703fc78e131fccec,42,48),(0x2db1d5a0212d6ecc7b4b,42,49),(0x10739520205f0295a9228e,42,56),(0x37af1aa6d5e4a07d3343455,43,44),(0x23548714d67f9e33319c925,45,47),(0x657401b1329d2c4074775,46,46)]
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
theorem conclusion : AffineWireTree.Solves t87 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N87

namespace W113Vega13.C00.N89
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t89.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1588ed3df258e5055510,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020135020704]⟩,⟨2,0x16405c76679f9ef32630,0x1001010121100,[.raw 2 0x1f7775f 10 0x1340209040135022404]⟩,⟨2,0x512a94ed4f8e02f7070,0x100100121100,[.raw 2 0x37df75f 12 0x12b02013501320130020708]⟩,⟨2,0x132a243432ded13a71e0,0x1001000111002,[.raw 2 0x1f7f57f 28 0x1390202933802932f042a0b29282102841f01961b2819280f088113]⟩,⟨2,0xf157b0abd33a1d6d030,0x1000010121100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,0x421211d261f91541f20,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b0232391938193319313230192e012804270a1f0a1e141d14194b19]⟩,⟨2,0x13984a302ceab422e60,0x110111200110,[.raw 2 0x35d5fd7 37 0x3db38193502932f01e12e01e12b012a14291227012601e61e641b0a1a5a1908811b013902]⟩,⟨2,0x118a2ca4eafb6bdb9de0,0x1001000211001,[.raw 2 0x1f7fd7d 37 0x1390203db38193502932f01e12e01e12b012a14291227012601e61e641b0a1a5a1908811b]⟩,⟨2,0x2b1c6faae8912b2ac5e0,0x1200110101100,[.raw 2 0x1fd775f 6 0x13702013502]⟩,⟨2,0x107ed419e14f80f528e0,0x1001000121001,[.raw 2 0x1f7f77d 25 0x13902053841340f2f01270a24061f061e1a1d081b060d2815]⟩,⟨2,0xa3445489b94118713d0,0x2110010000111,[.raw 2 0x35f7fd5 8 0x130020b04013202]⟩,⟨2,0x3af7555bf39b5cb62a0,0x2010010000111,[.raw 2 0x3df7fd5 8 0x130020132020b04]⟩,⟨2,0x1383d1f901e310611fa0,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x13302012d020104]⟩,⟨2,0x2e14d47b76157041710,0x110101020011,[.raw 2 0x35ddff5 10 0x1350224040134020904]⟩,⟨2,0x142eb2a51eae08600850,0x110011001211,[.raw 2 0x35f5f75 27 0x13802030419397d36193101af2f032a0227321d141b2818029313]⟩,⟨2,0x66fbcadac8470e667d0,0x211001010011,[.raw 2 0x3d7ddf5 6 0x13502013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t89.length) := [(0x18ad14d312f1fb477540,3,33),(0x12b7c05d6a26989a5040,13,31),(0x144d036f49da51e3f8c0,13,33),(0x4a3679ed855a6c37b2,13,39),(0x29d844cd4e8fc64dd470,13,56),(0x376e80327577b70b0390,13,57),(0x3a181033e6341e685f0,14,48),(0x40703ec8a39ac48abaf0,14,55),(0xbf5b372b589cedb7600,15,52),(0x27b513d7396a98bb6120,15,57),(0x13d51deee4c680bd4a40,16,16),(0x35ad2c60ca327afa500,16,33),(0xb34fa5d4188735f7880,16,52),(0x41aaf23dfb3251f11c60,17,43),(0x3b107b18e41873727a0,17,54),(0x20a257154f3db22f4540,17,57),(0x2385ae5027d49abae80,18,48),(0x11fe7cc8673a82c70640,18,57),(0x1672f28fe36a98356af0,19,54),(0x185fa71a7df6a4a7e520,20,43),(0xf58989c54805f1699c0,22,36),(0x1f9945dd14fda98a510,22,47),(0x16b38b961fe76d3fc40,24,27),(0x2c7d8557ad4a84d30d80,24,30),(0x9ec4ffec8256d4ac0,24,42),(0x92d159dbb5491558ea0,24,46),(0xc54c5b26dbca80f96220,24,49),(0x1052ace2f2e3def99730,24,51),(0x8d5aedc9ea0c4f91ba0,25,25),(0x2a2bdd6c7f5bc280650,25,39),(0xe22b160fdce07f4f90,25,40),(0xb95765d762ebed2dc00,25,49),(0x7612d05cced8a840cd0,26,39),(0x41f9815f683b702c47c0,26,47),(0x474fc5fb3beb70caeaa0,26,48),(0x4accc791269683a7ed50,26,52),(0x1f413742946fe4c450a,27,39),(0x240ed49a64c2499771d0,27,47),(0x13e4f29e2eb23ad2f10,27,49),(0x546b4a467144ba56df40,29,29),(0x6cbbd0d850bac3b540,29,30),(0x2dd130ee75e4c9c80e0,29,32),(0x52ac0634105ef10426,29,39),(0x231e2248ad1a8eb7e60,29,42),(0x1b2ee19be674e258f160,29,43),(0x55530288059812d9f840,30,36),(0x1c906d4f6e7f32fda50,30,39),(0xbcb111263ebdf57a20,30,40),(0x3a181033e6341e685f0,30,48),(0x3a80299e8eb0ee481560,30,50),(0x71dacd71e1f8e31dd40,31,31),(0x3e3fa3b6b77f1bf6c0,31,40),(0x2d2379da0de31a2c0560,32,36),(0x1ce6cdba01ef93295b2,32,39),(0x1810375724ec9317ea70,33,44),(0x509bd7264cf02bca0830,33,52),(0x118ee48b8297b547a970,33,55),(0x36629b5fadecfd330a00,33,57),(0x54d224ff8998978ae30,35,41),(0xc58141f3b94e43329b,38,39),(0x2e4b6ed2621d7854300,38,43),(0x5f8affecb34d5944a8,38,47),(0x9ca469e558c31f98848,38,48),(0x53de5173e8b5060614,39,41),(0xb07cb6ef0d1b8802b0,39,43),(0xa0d318fec99382522cc,39,47),(0x45367a58e0c79f9a7f4,39,53),(0x18deb7aa45d7911f993,39,56),(0x213bec602fd3eec1d18,40,48),(0x97308f77f7d416cc798,40,52),(0x114aaa9b9bfa02278,40,57),(0xfa3389fb53e3a350ff8,41,57),(0x1ba5aa710cd5613758,42,45),(0x61be375584f6dd9ded0,42,48),(0xd5c017b9bd8acba2c8,42,49),(0x568702772ed3170b0408,43,47)]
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
theorem conclusion : AffineWireTree.Solves t89 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N89

namespace W113Vega13.C00.N90
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t90.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x13be7d1e27e95c3068,0x1001010121100,[.raw 2 0x1f7775f 10 0x1340209040135022404]⟩,⟨2,0x4d6a01d7d551c12a70,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020139020304]⟩,⟨2,0xfb285b70c185e27f2,0x1000110121100,[.raw 2 0x1fd775f 17 0x1e34192c01290a240a1f0c183c0d013502]⟩,⟨2,0x197bec1afe6d81dfaa,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013902]⟩,⟨2,0x188c9f80649150c732,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x133020139020304]⟩,⟨2,0x11f428e8643cac139c,0x110112001110,[.raw 2 0x35d7f57 8 0x139020304013302]⟩,⟨2,0x71e8dc9753b29ae5a,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1330201390222020306]⟩,⟨2,0x1e8fce6999e9167c36,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020138020904]⟩,⟨2,0x3f8f731a0dc902b218,0x110110200110,[.raw 2 0x35d7fd7 10 0x1390222040133020304]⟩,⟨2,0xecd6784b5c86912b6,0x110121000110,[.raw 2 0x35ddfd7 8 0x139020131020304]⟩,⟨2,0x487afa8e37b974b02a,0x1200110101100,[.raw 2 0x1fd775f 6 0x13702013502]⟩,⟨2,0xfabed8bb01b6cafca,0x110012000111,[.raw 2 0x35f7fd5 6 0x13802013202]⟩,⟨2,0x57fa700908e10f11c,0x1001100111200,[.raw 2 0x1f5f57f 19 0x536052c011d011b0118011401120a0f013802]⟩,⟨2,0x2c17aba80be1e3338c,0x2010010000111,[.raw 2 0x3df7fd5 8 0x130020132020b04]⟩,⟨2,0x4953999d9af2781c0,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0x2e652d545ead8239a,0x110101020011,[.raw 2 0x35ddff5 10 0x1350224040134020904]⟩,⟨2,0xad59b1eef01826542,0x110101021011,[.raw 2 0x35ddf75 14 0x135022402030601390136013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t90.length) := [(0xfdc1315414e205b4b4,3,13),(0x1f4a605f876628502,3,40),(0x5f7c577070699d59a4,13,34),(0x6133cf9e6be5dc199c,13,43),(0x96d85519ef56b0f490,13,48),(0x8e2f7cf6987360ba8e,13,54),(0x473001d839b8e85a38,13,55),(0x81f4acb1b6d26083f4,14,48),(0x4f33cc48e03067ce26,14,55),(0x25d9c1372d7ed5d9c,15,39),(0x4a4e4d1e7f7c2f496e,15,43),(0xf71c800445eea9048,16,35),(0xae3a395893ff8684,16,39),(0x14db26519ca5e8e78b4,16,43),(0x7863ccc0ae06381b7a,16,48),(0x2f6e2588445b6e15a,17,54),(0x14cad94a35b3796ddc,17,55),(0x1f9087a929ce6e8a60,18,29),(0xac2dec0039fb7dacc,19,29),(0x87a6e6bc3fbde10270,19,54),(0x40813ad5bbd0b24ea,20,39),(0x858f80a59fcc0b192a,20,45),(0xa1f04f28864102fc2,20,46),(0x47aa950ad29509d6bc,20,49),(0xa1e65eee0968f3973c,22,29),(0x4dbc30a7ab3882ea4,22,39),(0xa49ffedf28689fd3ba,22,48),(0x1e12c1f16c8c5289af6,22,52),(0x1062bfd7916f0257c44,24,35),(0x8ead60e236d4bcf00e,24,45),(0x600a7c9dae2abbfdfc,24,46),(0xc09a4df8d7141c2f7c,24,51),(0xa497d80c55296a08fc,24,54),(0xff3834f9280d1004,25,40),(0x3768868c855bb304f0,25,49),(0xe532edee82b659686a,25,52),(0x93065c65617e73e16,26,39),(0x2db3e383bce46f696,27,39),(0x11738bf6a160654a56,27,54),(0x653d2775e8e2f6e176,28,48),(0x96c42a92f7c0fc15a4,29,29),(0x30dd5b9a0313a334cc,29,34),(0x1ab93ee73d6b555fbfc,29,35),(0x53dbb63f5dbc63634,29,42),(0xacca325bf72fed4370,29,43),(0x4d6587201bd5494a44,29,53),(0x735ebd4a4198d70f74,29,54),(0xf24353ecf8ef50672,30,39),(0x3b8a5c2b6e14b66104,30,48),(0x9d1b637f66aa3d4116,31,45),(0x34a4ba2516896533be,31,54),(0x82a25d06e23318a954,32,36),(0x12635c42b373587ace,33,48),(0x5c6eafd3957329e044,33,54),(0xf9ce69ba3d6183c8a,33,55),(0x11a79cbfe8e0991900,34,39),(0x1b10b85259fcf8b03da,34,52),(0x290a89d930c8dce1c,36,40),(0x36088f424c155b10,39,39),(0x3496312f08d0be08,39,41),(0xae7f9cc96382efa2,39,42),(0xc08b04b6da4167507,39,53),(0x27d1b8be8266be1eb,39,56),(0x3fc7cd67a6dc751f1,40,50),(0xf3b18e89d41cc090,40,51),(0x10544f859a5463ceb9,41,48),(0x36a70ad62eb77b7b73,43,47),(0x97f5c725bb352e6466,43,54),(0x3e4f38eed4473068fa,46,46),(0x6dc64232954f640fc7,46,49),(0x115a73d3006554f37e8,48,53),(0x12c99e8d5a96732449d,50,51),(0x1b51c9b467c55e1f461,51,55),(0x12a43bdede6f4c24511,54,55),(0x897d4692e0eba5a12f,54,57)]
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
theorem conclusion : AffineWireTree.Solves t90 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N90

namespace W113Vega13.C00.N91
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t91
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t91.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x8507d7,0x2101101111000,[.raw 2 0x375d57f 8 0x132020b04013002]⟩,⟨2,0x895bbe1,0x1000110120100,[.raw 2 0x1fd77df 10 0x12f0207040135020304]⟩,⟨2,0xb61faf1,0x1000110121100,[.raw 2 0x1fd775f 17 0x1e34192c01290a240a1f0c183c0d013502]⟩,⟨2,0xf9d7f0d,0x1001010210001,[.raw 2 0x1f77dfd 34 0x131020293376430192c01fa2b012a132702ac2402de2332221e213c1f321202de19]⟩,⟨2,0x28161af,0x2010010000111,[.raw 2 0x3df7fd5 8 0x130020132020b04]⟩,⟨2,0x121017ed,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013302]⟩,⟨2,0x1479399,0x101101111200,[.raw 2 0x375d57f 10 0x12b0209020606013002]⟩,⟨2,0x932f94,0x1120110101100,[.raw 2 0x17d775f 26 0x19361934192f322d012a032801270a2028100a0e019615013702]⟩,⟨2,0x1144f81,0x110101020011,[.raw 2 0x35ddff5 10 0x1350224040134020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t91.length) := [(72564,0,0),(0x235ff,0,1),(0x234c1,0,2),(0x23525,0,3),(0x235b9,0,4),(0x234dc,0,5),(0x2356b,0,6),(0x233af,0,7),(0x234e0,0,8),(0x234cf,0,9),(0x23560,0,10),(0x236d7,0,11),(0x235f7,0,12),(72352,1,1),(0x23554,1,2),(0x2357a,1,3),(0x2356a,1,4),(0x23521,1,5),(0x23562,1,6),(0x234f6,1,7),(0x23525,1,8),(0x234be,1,9),(0x235a1,1,10),(0x23630,1,11),(0x235ce,1,12),(0x22965a5,1,39),(0x1e8aa69,1,40),(0xae015f13,1,54),(72444,2,2),(0x2359e,2,3),(0x2352e,2,4),(0x236d5,2,5),(0x23490,2,6),(0x2379e,2,7),(0x23537,2,8),(0x235da,2,9),(0x234c5,2,10),(0x23376,2,11),(0x23434,2,12),(72354,3,3),(0x2356c,3,4),(0x23570,3,5),(0x23544,3,6),(0x2355b,3,7),(0x23552,3,8),(0x23575,3,9),(0x23573,3,10),(0x23544,3,11),(0x23567,3,12),(0x4f55b009,3,13),(0x15c01455,3,14),(0x1d0e3589,3,24),(0x84f1e6a,3,38),(0x6474438,3,45),(0x38290c97,3,49),(0x10ed27c1b,3,52),(0x3b51788e,3,54),(0x74075743,3,55),(72420,4,4),(0x23552,4,5),(0x23582,4,6),(0x235ae,4,7),(0x23592,4,8),(0x235d8,4,9),(0x234e7,4,10),(0x234a0,4,11),(0x234b8,4,12),(71747,5,5),(0x2381f,5,6),(0x232c9,5,7),(0x237b3,5,8),(0x2343e,5,9),(0x2366e,5,10),(0x23710,5,11),(0x23669,5,12),(72173,6,6),(0x236cc,6,7),(0x2340d,6,8),(0x23620,6,9),(0x23509,6,10),(0x23479,6,11),(0x23508,6,12),(72598,7,7),(0x2379f,7,8),(0x23606,7,9),(0x234d3,7,10),(0x23228,7,11),(0x2336e,7,12),(0x98cc9288,7,48),(0x2a25d43,7,54),(72288,8,8),(0x23676,8,9),(0x234c0,8,10),(0x2333d,8,11),(0x23449,8,12),(72420,9,9),(0x23559,9,10),(0x23450,9,11),(0x234b0,9,12),(72418,10,10),(0x236bb,10,11),(0x23651,10,12),(72955,11,11),(0x2386a,11,12),(0xbb818ebb,11,34),(72634,12,12),(0x29ad69c4,13,43),(0x2b2cfb98,13,48),(0x14f2c5a,13,55),(0xb9570a0,14,36),(0x121ac6a5,15,43),(0x21d0920c,15,48),(0x26b74d7d,16,43),(0x4d0683b3,16,55),(0x13593ba,17,39),(0x11f02812,18,29),(0x135095fe,18,45),(0x176ad4f,19,39),(0x261533e9,20,45),(0x2dadd155,24,35),(0xd4a79f,24,39),(0x711dc501,24,43),(0x16286de0,24,45),(0x3a1065b3,24,48),(0x423d89b,25,39),(0x4e923ce,25,48),(0xd0bc2c,26,39),(0xea4c5fe,26,48),(0x1f3e8a92,27,48),(0x5aeab29,29,35),(0x5c5265,29,39),(0x849d60,29,40),(0x4b08ebff,29,43),(0x4c8adc2,29,45),(0x95ae4d6e,29,51),(0x2a9fd30,29,53),(0x3cbe4977,29,54),(0x71b61818,29,55),(0x8c3e0,30,39),(0x3a88c38,30,43),(0x105915c7,30,48),(0xe6c37a,31,40),(0x5055a9e3,31,43),(0x4e5c70b,31,45),(0x218be67f,31,48),(0x6d1530e,31,49),(0x18e255e,33,39),(0xde9a437,33,43),(0x41ae98b5,34,52),(0x90964f93,36,43),(0x1291eea1,36,52),(0x63614984,36,53),(0xe8e76c8,36,54),(0xc1173f91,36,55),(0x69494e,38,39),(0x4f01571,39,46),(0x25fa4c3,39,47),(0x75bf7,43,43),(0x3d6cf4a5,43,47),(0x45f90262,43,52),(0x16f57a08,45,45),(0x61b7a71b,45,50),(0xab9dce0,45,54),(0x2fe2ff99,47,48),(0xf08e0cb,48,52),(0xd5386f27,49,51),(0xc50ae79,49,54),(0x2c47f50d,49,55),(0x1c2f675fe,51,52),(0x39da8811,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x75d2d9e,![1,1,-1,0,-1,1,0,-3,-1,-1,1,4,2]),(0x19d1c7,![12,7,-14,0,-7,7,-3,-29,-14,-11,11,40,25]),(0xa69e1,![2,2,-13,0,-2,40,-21,16,-19,8,-5,-6,-2])]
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
theorem conclusion : AffineWireTree.Solves t91 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N91

namespace W113Vega13.C00.N94
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t94.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,3410,0x110010001112,[.raw 2 0x35f7f57 29 0x13802053705364b330a32322f052d012a081f141d1217081408127d19]⟩,⟨2,0x1c3f1,0x2010010000111,[.raw 2 0x3df7fd5 8 0x130020132020b04]⟩,⟨2,15454,0x110010002111,[.raw 2 0x35f7fd5 6 0x13802013202]⟩,⟨2,75861,0x2110010000111,[.raw 2 0x35f7fd5 8 0x130020b04013202]⟩,⟨2,670,0x1001010121100,[.raw 2 0x1f7775f 12 0x13402090401360135012c06]⟩,⟨2,0x186b9,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,90887,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020135020704]⟩,⟨2,0x1e8fc,0x110110201110,[.raw 2 0x35d7f57 19 0x5380531052b041e021d021402100f0f013302]⟩,⟨2,0x20cad,0x1000110121100,[.raw 2 0x1fd775f 17 0x5361e341e2c01290a1f0c183c0d013502]⟩,⟨2,30854,0x100100121100,[.raw 2 0x37df75f 12 0x12b02013501320130020708]⟩,⟨2,73749,0x111001020011,[.raw 2 0x357dff5 17 0x1350205361e341e2c01290a1f0c183c0d]⟩,⟨2,0x1f95d,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x1330205380531052b041e021d021402100f0f]⟩,⟨2,0x19849,0x110101020011,[.raw 2 0x35ddff5 12 0x1360135012c060134020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t94.length) := [(4535,0,0),(7488,0,1),(6555,0,2),(7413,0,3),(6228,0,4),(8288,0,5),(7854,0,6),(7292,0,7),(7753,0,8),(7885,0,9),(7834,0,10),(7385,0,11),(7188,0,12),(4221,1,1),(6859,1,2),(7557,1,3),(7732,1,4),(7354,1,5),(7054,1,6),(6742,1,7),(7665,1,8),(7333,1,9),(7206,1,10),(8439,1,11),(8574,1,12),(45480,1,40),(0x2935ea,1,53),(4259,2,2),(7528,2,3),(8347,2,4),(7016,2,5),(7589,2,6),(8107,2,7),(7223,2,8),(7370,2,9),(7395,2,10),(6958,2,11),(6989,2,12),(12135,2,39),(3774,3,3),(7366,3,4),(7531,3,5),(7503,3,6),(7563,3,7),(7492,3,8),(7526,3,9),(7565,3,10),(7514,3,11),(7573,3,12),(0x779d5,3,14),(0x310c20,3,51),(4293,4,4),(6446,4,5),(7216,4,6),(7530,4,7),(7471,4,8),(7019,4,9),(7372,4,10),(7965,4,11),(7748,4,12),(4870,5,5),(7066,5,6),(7525,5,7),(6472,5,8),(7763,5,9),(7298,5,10),(7521,5,11),(7547,5,12),(4073,6,6),(7866,6,7),(8017,6,8),(7765,6,9),(7912,6,10),(6791,6,11),(6820,6,12),(4046,7,7),(7440,7,8),(7653,7,9),(7612,7,10),(6719,7,11),(6736,7,12),(4166,8,8),(7624,8,9),(7825,8,10),(7386,8,11),(7474,8,12),(3870,9,9),(7691,9,10),(7176,9,11),(7227,9,12),(0xaa981,9,50),(0x206e9,9,54),(3831,10,10),(7073,10,11),(7144,10,12),(4289,11,11),(8677,11,12),(0xca0e7,11,51),(4352,12,12),(0x351d0,12,51),(362,13,39),(0x1add7,13,43),(88321,14,48),(40860,14,50),(0x34ba7,15,56),(0xebbe5,16,56),(0x2d2b5,22,56),(681,24,39),(0x21671,24,43),(0x31b05,24,46),(1546,25,40),(0x1dc5e,25,49),(0x3241e,25,51),(22859,26,39),(8373,27,39),(0x1bec3,27,48),(0x844a0,27,50),(0x1cf96,27,52),(43538,28,56),(0x425f0,29,29),(0x19d3d3,29,35),(60971,29,39),(0x1cafb,29,44),(69538,29,47),(0x8f5a0,29,48),(0xe7237,29,56),(22774,30,39),(19285,30,49),(0x70a72,31,52),(68504,32,50),(0x1f548,32,56),(62877,35,39),(0x26cdf0,35,48),(0x3eba1,35,49),(0x488d2,35,53),(0x3b0ed,35,54),(0x297890,36,53),(0x350d0,37,56),(2986,39,39),(48980,39,43),(0x19625,39,47),(56012,39,52),(56262,39,56),(11699,42,48),(0x13b3c1,43,44),(0x90f8d,43,47),(0x44003,43,52),(0x1335cb,43,53),(0x19887,44,53),(0x67e10,46,46),(0x4a622,46,49),(0x130236,46,54),(0x7fc64,47,47),(0x1f7c5,47,49),(0x7f03c,48,48),(90566,48,49),(0x31335,48,54),(99146,48,56),(0x74e06,50,51),(71513,51,51),(0x972f2,51,52),(0x4ed41,51,54),(0xed01b,52,52),(0x1214da,52,55),(0x91e7c,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(401,![6,-35,18,0,-11,-2,25,27,5,11,13,-40,-40]),(32837,![2,-3,4,0,-2,-1,-2,-1,2,1,-4,1,1]),(165,![40,1,-28,0,-36,40,1,-6,-6,11,3,-1,-1]),(301,![17,14,-20,0,-10,-40,21,-10,38,6,15,2,2])]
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
theorem conclusion : AffineWireTree.Solves t94 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N94

namespace W113Vega13.C00.N97
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t97.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,23600,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201360209020306]⟩,⟨2,80407,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020136020904]⟩,⟨2,979,0x1000110120100,[.raw 2 0x1fd77df 29 0x19636029334193102932f042901270a1d321b32180390130135020304]⟩,⟨2,0x238ce,0x1000110121100,[.raw 2 0x1fd775f 17 0x5361e341e2c01290a1f0c183c0d013502]⟩,⟨2,0x1e95d,0x110110201110,[.raw 2 0x35d7f57 12 0x13a01360134022208013302]⟩,⟨2,29812,0x110101001112,[.raw 2 0x35ddf57 16 0x13a013601330130012b02030c013102]⟩,⟨2,17488,0x2010010000111,[.raw 2 0x3df7fd5 8 0x130020132020b04]⟩,⟨2,47784,0x2110010000111,[.raw 2 0x35f7fd5 8 0x130020b04013202]⟩,⟨2,38221,0x1020010000111,[.raw 2 0x1ff7fd5 27 0x1300201af397d357d2e7d2b03280a270226461d5a1c141003db15]⟩,⟨2,25971,0x1010010000211,[.raw 2 0x1df7ff5 25 0x130020f3a0f390a331e2b0220021c081b021a021904112815]⟩,⟨2,776,0x1010010000112,[.raw 2 0x1df7fd7 14 0x1300201360133012b020902030a]⟩,⟨2,8119,0x111211001011,[.raw 2 0x3575f75 10 0x1360209020306012f02]⟩,⟨2,0x1ee96,0x1010020000111,[.raw 2 0x1dfffd5 12 0x1300201390136012b020908]⟩,⟨2,26542,0x2101101110000,[.raw 2 0x375d5ff 10 0x138020b040130020304]⟩,⟨2,0x297e8,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13102013a0136013406]⟩,⟨2,62612,0x111001020011,[.raw 2 0x357dff5 17 0x1350205361e341e2c01290a1f0c183c0d]⟩,⟨2,70224,0x110101020011,[.raw 2 0x35ddff5 12 0x1360135012c060134020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t97.length) := [(11069,0,0),(21960,0,1),(21992,0,2),(22050,0,3),(22111,0,4),(21928,0,5),(22037,0,6),(22024,0,7),(22283,0,8),(22055,0,9),(22259,0,10),(21948,0,11),(21794,0,12),(10973,1,1),(22178,1,2),(22103,1,3),(21941,1,4),(21944,1,5),(22157,1,6),(22166,1,7),(22405,1,8),(22149,1,9),(22289,1,10),(21830,1,11),(21772,1,12),(0x1244f7,1,51),(0x13f3db,1,53),(11073,2,2),(22119,2,3),(21939,2,4),(22078,2,5),(22053,2,6),(22096,2,7),(22191,2,8),(22137,2,9),(22199,2,10),(22204,2,11),(21944,2,12),(11055,3,3),(22026,3,4),(22091,3,5),(22096,3,6),(22073,3,7),(22092,3,8),(22109,3,9),(22068,3,10),(22079,3,11),(22092,3,12),(0xdfb24,3,13),(45521,3,14),(0x1ce75,3,30),(0xadd18,3,31),(67872,3,32),(0x54bba7,3,35),(0x2d4179,3,45),(3276,3,52),(0x47b65b,3,53),(11090,4,4),(22149,4,5),(22054,4,6),(22033,4,7),(21998,4,8),(21998,4,9),(21996,4,10),(21991,4,11),(22139,4,12),(11179,5,5),(22209,5,6),(22194,5,7),(21723,5,8),(21959,5,9),(21683,5,10),(22086,5,11),(22700,5,12),(10998,6,6),(22177,6,7),(21990,6,8),(22094,6,9),(22202,6,10),(22003,6,11),(21951,6,12),(10967,7,7),(21775,7,8),(21973,7,9),(21679,7,10),(22526,7,11),(22812,7,12),(11110,8,8),(22186,8,9),(22168,8,10),(22467,8,11),(21991,8,12),(11070,9,9),(22096,9,10),(22239,9,11),(22169,9,12),(10916,10,10),(22575,10,11),(22553,10,12),(10605,11,11),(21166,11,12),(0x144e70,11,48),(10581,12,12),(0x6647c,13,43),(0x46e32,13,48),(6789,14,39),(0x3cdf3,15,43),(9266,16,43),(0x1eac3,16,48),(0x2eb68,17,43),(73585,18,43),(45554,20,43),(30106,22,43),(0x3d190,24,35),(44002,24,45),(12820,25,40),(96552,25,48),(11329,26,39),(0x23d78,26,48),(8230,27,39),(56108,29,29),(0x2cefc0,29,35),(0x7233a,29,53),(27533,30,39),(27531,30,48),(32052,31,39),(82779,31,49),(1105,33,39),(0x8b003,34,53),(0x10f163,34,58),(0x2568d,35,39),(0x387b13,35,43),(0x3cccbb,35,48),(0x12a56d,35,49),(0x2079d9,35,52),(0x168948,35,54),(0x3b130,36,53),(54687,39,52),(61533,39,53),(42408,39,58),(1548,40,55),(78530,43,44),(0xde4e0,43,50),(0x8c8c8,45,46),(0x1a207,45,50),(0x96173,45,54),(74829,45,57),(17438,46,49),(0x837e1,46,54),(0x3722e,46,57),(0x5dd83,47,58),(0x78830,48,53),(70937,49,52),(0xd3cd8,49,57),(0xb3da3,49,58),(0xef38b,50,58),(38347,51,54),(0x1c8048,51,57),(0xbbb10,52,55),(84005,52,57),(0x148f59,53,54),(0x88d52,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(904,![8,12,1,0,0,-11,5,-22,-9,-4,-21,36,40]),(360,![4,40,-24,0,2,34,-29,-5,-35,5,28,37,-29]),(1322,![15,15,9,0,-10,-40,-3,-20,35,13,19,17,-26])]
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
theorem conclusion : AffineWireTree.Solves t97 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N97

namespace W113Vega13.C00.N98
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t98.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,2901,0x1000010121110,[.raw 2 0x1ff7757 12 0x13402010401380135012d06]⟩,⟨2,0x31a9e,0x1001010121100,[.raw 2 0x1f7775f 12 0x13402090401360135012c06]⟩,⟨2,29391,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020136020904]⟩,⟨2,44358,0x1000100120100,[.raw 2 0x1fdf7df 12 0x12f0201390135012d020108]⟩,⟨2,0x2f2e7,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020135020704]⟩,⟨2,20373,0x1001200111100,[.raw 2 0x1f7f55f 8 0x12c020904013602]⟩,⟨2,9834,0x110210000111,[.raw 2 0x35f7fd5 12 0x1360130012b020908013202]⟩,⟨2,24145,0x101101110002,[.raw 2 0x375d5ff 14 0x1360133012b0209080130020304]⟩,⟨2,28136,0x2101101110000,[.raw 2 0x375d5ff 10 0x138020b040130020304]⟩,⟨2,7530,0x101101111002,[.raw 2 0x375d57f 14 0x1360133012b020902030a013002]⟩,⟨2,10494,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013302]⟩,⟨2,65732,0x1010010000112,[.raw 2 0x1df7fd7 14 0x1300201360133012b020902030a]⟩,⟨2,33134,0x2010010000111,[.raw 2 0x3df7fd5 8 0x130020132020b04]⟩,⟨2,41670,0x2110010000111,[.raw 2 0x35f7fd5 8 0x130020b04013202]⟩,⟨2,81877,0x2010010001111,[.raw 2 0x3df7f55 10 0x1300203040138020b04]⟩,⟨2,34927,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x13302012d020104]⟩,⟨2,0x29376,0x110101020011,[.raw 2 0x35ddff5 12 0x1360135012c060134020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t98.length) := [(9239,0,0),(19387,0,1),(19741,0,2),(19661,0,3),(20152,0,4),(19088,0,5),(20623,0,6),(19516,0,7),(19820,0,8),(18928,0,9),(19478,0,10),(18675,0,11),(19773,0,12),(9859,1,1),(19356,1,2),(19555,1,3),(19669,1,4),(19563,1,5),(19626,1,6),(19495,1,7),(19603,1,8),(19271,1,9),(19597,1,10),(19384,1,11),(19582,1,12),(0x1f9d6,1,43),(0x785a5,1,45),(0x13cb90,1,48),(0x285387,1,51),(0x151172,1,53),(9904,2,2),(19516,2,3),(19447,2,4),(19463,2,5),(19410,2,6),(19639,2,7),(19445,2,8),(19835,2,9),(19351,2,10),(19586,2,11),(19604,2,12),(9752,3,3),(19591,3,4),(19474,3,5),(19519,3,6),(19556,3,7),(19504,3,8),(19567,3,9),(19514,3,10),(19489,3,11),(19560,3,12),(0xfa22b,3,13),(0x9bfc0,3,15),(0x116a4d,3,30),(0x62c9d1,3,35),(0x207e9,3,45),(0xcb9a6,3,48),(0x452a7a,3,53),(0x3eb39e,3,54),(9494,4,4),(20004,4,5),(18859,4,6),(19534,4,7),(19418,4,8),(19892,4,9),(19806,4,10),(20415,4,11),(19261,4,12),(9636,5,5),(20075,5,6),(19494,5,7),(19674,5,8),(19156,5,9),(19514,5,10),(18915,5,11),(19697,5,12),(9206,6,6),(19565,6,7),(19281,6,8),(20189,6,9),(19641,6,10),(20600,6,11),(19226,6,12),(9798,7,7),(19524,7,8),(19626,7,9),(19450,7,10),(19469,7,11),(19599,7,12),(0x16a057,7,58),(9752,8,8),(19638,8,9),(19584,8,10),(19767,8,11),(19447,8,12),(9736,9,9),(19294,9,10),(18863,9,11),(19839,9,12),(0x7c2fe,9,58),(9767,10,10),(19359,10,11),(19547,10,12),(9215,11,11),(19830,11,12),(0x15535e,11,58),(9767,12,12),(10624,13,39),(8066,14,43),(0x4be5c,16,43),(0xc41de,18,35),(0x1b152,20,45),(0x1bc48,21,43),(21860,25,39),(0x2dc74,25,43),(24495,26,39),(59083,26,43),(0x479ca,26,58),(64037,27,39),(0xc8565,27,58),(0x8256c,29,29),(0x365f1c,29,35),(36908,29,39),(70637,29,48),(0x70e91,29,54),(0x1201a0,29,58),(18704,30,39),(82022,30,43),(50054,30,51),(89740,31,43),(52658,31,44),(0x48991,31,46),(49031,31,50),(0x2a37d,31,58),(16739,32,39),(0x3ed20,34,54),(0x3c749,35,39),(0x2eaf12,35,43),(0x60223,35,45),(0x727f62,35,48),(0x1e7db0,35,51),(0x43cae8,35,58),(8841,39,48),(62321,39,52),(0x763e2,43,47),(0x5e25b,43,48),(0xa6430,43,52),(0x499b9,43,55),(31101,45,57),(0x6d419,45,58),(0x471f4,46,51),(0x189326,48,48),(0x7e459,48,54),(54308,49,58),(0xe74b5,51,52),(40867,51,56),(0x3e6ba,51,57),(0x100c00,53,54),(0x5b1e8,53,55),(57734,53,58),(0xf5849,55,57),(0x1d54c7,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1d28b,![0,1,0,0,0,-2,1,-2,-1,-1,-2,3,4]),(691,![6,-35,40,0,-3,-18,3,14,-9,37,-26,-4,8]),(65,![36,5,-4,0,-28,21,-40,1,-9,23,6,40,-11])]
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
theorem conclusion : AffineWireTree.Solves t98 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N98

namespace W113Vega13.C00.N99
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t99.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,54343,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020136020904]⟩,⟨2,0x2dcd4,0x1000110121100,[.raw 2 0x1fd775f 17 0x5361e341e2c01290a1f0c183c0d013502]⟩,⟨2,40399,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,81719,0x2010010000111,[.raw 2 0x3df7fd5 8 0x130020132020b04]⟩,⟨2,77672,0x2110010000111,[.raw 2 0x35f7fd5 8 0x130020b04013202]⟩,⟨2,28273,0x110110000112,[.raw 2 0x35d7fd7 10 0x1390207040133020304]⟩,⟨2,34635,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,1087,0x110101000112,[.raw 2 0x35ddfd7 10 0x1390206040131020304]⟩,⟨2,16511,0x110101001112,[.raw 2 0x35ddf57 10 0x1390206020306013102]⟩,⟨2,24927,0x110210000111,[.raw 2 0x35f7fd5 8 0x139020704013202]⟩,⟨2,4268,0x110210001111,[.raw 2 0x35f7f55 8 0x12d020104013802]⟩,⟨2,26848,0x111211000011,[.raw 2 0x3575ff5 8 0x136020904012c02]⟩,⟨2,0x3406c,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201390206020306]⟩,⟨2,56854,0x1001010111002,[.raw 2 0x1f7757f 10 0x1310203040139020604]⟩,⟨2,34856,0x111001020011,[.raw 2 0x357dff5 17 0x1350205361e341e2c01290a1f0c183c0d]⟩,⟨2,32657,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1300209020606012b02]⟩,⟨2,84247,0x110101020011,[.raw 2 0x35ddff5 12 0x1360135012c060134020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t99.length) := [(637,0,0),(1114,0,1),(1270,0,2),(1333,0,3),(1105,0,4),(1323,0,5),(1141,0,6),(1330,0,7),(1244,0,8),(1277,0,9),(1051,0,10),(1296,0,11),(1442,0,12),(637,1,1),(1248,1,2),(1257,1,3),(1215,1,4),(1276,1,5),(1269,1,6),(1342,1,7),(1267,1,8),(1185,1,9),(1463,1,10),(1140,1,11),(1036,1,12),(0x8b64f,1,51),(0x163772,1,53),(675,2,2),(1209,2,3),(1151,2,4),(1114,2,5),(1249,2,6),(1164,2,7),(1371,2,8),(1337,2,9),(1155,2,10),(1250,2,11),(1312,2,12),(19041,2,39),(41321,2,52),(585,3,3),(1302,3,4),(1213,3,5),(1223,3,6),(1209,3,7),(1187,3,8),(1244,3,9),(1211,3,10),(1226,3,11),(1209,3,12),(0xab786,3,13),(0x6806e,3,16),(84873,3,26),(0xce404,3,31),(0xe9218,3,33),(0x14afb4,3,43),(75117,3,48),(0x95cc1,3,52),(0x2e2a95,3,53),(763,4,4),(1278,4,5),(1226,4,6),(1215,4,7),(1201,4,8),(1062,4,9),(1396,4,10),(1021,4,11),(1103,4,12),(651,5,5),(1238,5,6),(1263,5,7),(1080,5,8),(1192,5,9),(1313,5,10),(1410,5,11),(1163,5,12),(645,6,6),(1269,6,7),(1295,6,8),(1256,6,9),(1350,6,10),(1159,6,11),(1171,6,12),(0x1c32c,6,39),(620,7,7),(1088,7,8),(1221,7,9),(1227,7,10),(1502,7,11),(1326,7,12),(669,8,8),(1323,8,9),(1076,8,10),(1295,8,11),(1530,8,12),(688,9,9),(1080,9,10),(1387,9,11),(1459,9,12),(0x27a4bb,9,50),(0x1926d0,9,54),(749,10,10),(1273,10,11),(1101,10,12),(580,11,11),(966,11,12),(561,12,12),(0xa0de9,13,35),(70620,13,57),(0x32965,14,48),(0xc2f39,16,35),(0x1b576,16,48),(8120,16,51),(0x259a6,16,53),(0x2b793,22,48),(0x5c514,22,49),(0x57378,24,43),(0x5c36f,24,52),(4232,25,40),(11428,26,39),(31217,27,39),(0xc7ccd,29,35),(0x10c727,29,51),(0x1b520a,29,57),(4989,31,39),(0x8efba,31,48),(0x5c5db,31,49),(92715,31,52),(2818,35,40),(0x81177,35,48),(0x2d9d9c,35,49),(0x700c0,35,50),(0x201f7,35,54),(25613,38,57),(36170,39,43),(29433,39,46),(8637,39,47),(6664,39,51),(83907,39,52),(41185,39,55),(59326,39,57),(3874,40,57),(63761,43,44),(0x30054,43,45),(0x4827a,43,48),(0xcc0c9,43,52),(0xc7291,43,57),(0x6dbf7,44,52),(0x4e2e8,45,48),(0x36dde,45,54),(73339,45,57),(0x5b145,46,52),(0x84b4c,46,54),(0x9c6f7,48,57),(0x807bf,49,55),(0xacdeb,50,53),(0x33e592,51,52),(5932,52,52),(0x2cf13a,52,57),(0x1b5b9,53,54),(0xdee67,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(969,![4,-19,2,0,-12,8,-10,23,21,12,10,-38,-40]),(4212,![2,-2,2,0,-2,-1,-1,0,2,3,-4,0,3]),(557,![25,-20,17,0,-22,-13,-8,-3,24,25,-40,0,27]),(140,![25,-11,-15,0,-22,30,-17,27,-27,2,-6,40,-14])]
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
theorem conclusion : AffineWireTree.Solves t99 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N99

namespace W113Vega13.C00.N100
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t100.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x2357818db7420328f6,0x110101021110,[.raw 2 0x35ddf57 12 0x13702030202020108013102]⟩,⟨2,0x73ed10b14e98e7dd6c,0x121101111000,[.raw 2 0x375d57f 36 0x1c83702ac357d3432327d2b02280d27141e01b41c1e193218321401960304f11b013002]⟩,⟨2,0x58b97f2a94c30a00d2,0x2101101111000,[.raw 2 0x375d57f 8 0x132020b04013002]⟩,⟨2,0x106877305cc0cfba920,0x100101111002,[.raw 2 0x37dd57f 14 0x1360133012b0203080130020904]⟩,⟨2,0x139068ab729c80b6ff2,0x110101021100,[.raw 2 0x35ddf5f 12 0x13702030202060131020104]⟩,⟨2,0xb3b31404c039cefcd8,0x1001010121100,[.raw 2 0x1f7775f 25 0x1340209040a37053605300a220421021d021902120a011413]⟩,⟨2,0x58670c620ee5b753b4,0x110210000111,[.raw 2 0x35f7fd5 12 0x1360130012b020908013202]⟩,⟨2,0x23dea0649bb857ffd4,0x1001010121110,[.raw 2 0x1f77757 31 0x134020902010619370a360f3305310a300a2d052b0421021d021c02122817]⟩,⟨2,0x50658fba64af6766b4,0x110121000011,[.raw 2 0x35ddff5 8 0x136020134020904]⟩,⟨2,0x1136f99206f5fcb7486,0x1000100120100,[.raw 2 0x1fdf7df 10 0x12f0201350207020306]⟩,⟨2,0x3317c48bc3badab6d48,0x110101020001,[.raw 2 0x35ddffd 31 0x19370a360f3305310a300a2d052b0421021d021c0212281701340209020106]⟩,⟨2,0x5db608b362cc14a33a,0x110110000112,[.raw 2 0x35d7fd7 14 0x1360130012b0209080133020304]⟩,⟨2,0x289e8be10e65785173c,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013302]⟩,⟨2,0x2b20fcc381fcd17cafe,0x1001010120001,[.raw 2 0x1f777fd 12 0x13102013702030202020108]⟩,⟨2,0x7e29ad4c26bfcb01ba,0x1010010000112,[.raw 2 0x1df7fd7 14 0x1300201360133012b020902030a]⟩,⟨2,0x105cf88185cba7e7272,0x1010010001112,[.raw 2 0x1df7f57 14 0x13002030401360133012b020908]⟩,⟨2,0x1ce16802259396022bc,0x2110010000111,[.raw 2 0x35f7fd5 8 0x130020b04013202]⟩,⟨2,0x15347ff541db22a6664,0x120101010000,[.raw 2 0x37dddff 22 0x13702012a01290128012701261421141a461601af11]⟩,⟨2,0x129a50baa3b0b54ed2e,0x1001020111100,[.raw 2 0x1f7f55f 8 0x134020904013602]⟩,⟨2,0x1096aa61c13918a59d6,0x1001200110100,[.raw 2 0x1f7f5df 10 0x12f0209040136020304]⟩,⟨2,0x2633e44ff3863562c36,0x1020110100100,[.raw 2 0x1fd77df 29 0xa370f360f3319311930142f142e0f2d0227021e02182d170135020304]⟩,⟨2,0x29c17232f5b3ce90d0,0x1001000110102,[.raw 2 0x1f7f5df 14 0x1330130012b0209080136020304]⟩,⟨2,0x16877ce31fc3dad0da2,0x1001001111002,[.raw 2 0x1f7d57f 14 0x13302030401360130012b020908]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t100.length) := [(0x971d86427b7de627558,3,13),(0x904167a2e17c391a2e8,3,33),(0x176646c1be594c03acc,3,40),(0xac331e745276791aa90,11,14),(0x6de32565d99ead66628,11,18),(0x6ac990acae503cff9e0,13,43),(0x1294957a009ccc19030,14,29),(0xe16de6f4b3a7f99855a,14,48),(0x41e6c1e0662cfd54c44,14,53),(0x5b3b8b139e3f31f9f58,16,43),(0x53b4d48ce3526c790f2,16,48),(0x5a1ba7a361721b618e6,16,51),(0x102db36773efca2bf6,17,39),(0x3a753b866b39d0d7afa,17,43),(0x84a47bcbfb2e7c066be,17,48),(0x39c27b8664e292c88a2,18,43),(0x75709e27537367540e,18,48),(0x1bd2bd0ef61c516cfde,18,53),(0x7a50ce9cd478973ba4,19,39),(0x76417e48ff2a4e09690,19,43),(0x8ac8c6d0e9e46ecb66,19,48),(0x59ec98b1d03e623085c,19,53),(0x1543365a00fd6438388,20,27),(0x60a8b4417082a8986e4,20,35),(0x1b1c869c52ae8d5122,20,39),(0x965aac0dfb41b5802d0,20,43),(0xb9edd540bfeb9a4f34,20,51),(0x46649b0853dcf58320,21,39),(0xdb2fa98052036ab8e8,22,22),(0x3ea6cb082ab499f1280,22,34),(0x7ee24a5172658509eca,22,45),(0xbad229fd87820851a38,22,54),(0x18aae93dd1916351b2,23,49),(0x417217f67286b2b99c,24,24),(0x671f5d3a0b55283644,24,39),(0x1feb86b82ba6ef75b28,24,51),(0x3524897b2ed52b5ec08,25,25),(0xbc384ad62c4554fa38,25,27),(0x240fc4a63cac6b9a522,25,49),(0x53edd6a9d4418e75f4,26,39),(0x3385f6bfe7c53c1acbc,26,43),(0x161e699aec3070d3e6,27,39),(0xa0a4b34dc6ef515ba2e,28,55),(0x2452a6b365afea2f0f0,29,29),(0x1322da30abbf845b86c,29,31),(0x20b593c8cbcef8352c6,29,51),(0x194b538965aab1eb6ec,29,53),(0x4ab46dd8a791cca1586,29,55),(0x2bc882e401caabb9e,30,39),(0x48b6f8f07dcb6df7c98,30,45),(0xa2a95baff4c65179388,31,55),(0x441e6be0619a5b130e,32,39),(0x3726880ccdff67dc56,32,48),(0x1cbd1074218427025a,32,55),(0x3b25c4c4df7d6433ec,33,39),(0xbab72bcf4c10ce06976,33,43),(0x7a707f48c7c60718270,33,48),(0x8be64250166c16811,39,42),(0x11097d29f8ff2fc3c1,39,46),(0x417b5b3a07e7a41ec4,39,47),(0x732a29fbab7f5e0b12,41,51),(0x14d994f4f2ce9d0999e,42,55),(0x4a1ffed05f90bac5f29,43,44),(0x1a0d804058ffcb8dedf,45,45),(0x7ae3474ffa62a7dbfc,46,46),(0x8b42c7b4ecfec5035ce,46,55),(0x4494e4d8f770ccd62e2,47,47),(0x889375e2bd63abf4ebb,49,49),(0xd0aa78ed105e3cba2e3,49,51)]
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
theorem conclusion : AffineWireTree.Solves t100 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N100

namespace W113Vega13.C00.N104
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t104.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x401a6007b8cc93fc,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020704]⟩,⟨2,0x6300567357aadbae,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0x362e26e91c38eeac,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b02193419333230192e0228032732230a1f0a1d1e190a166417]⟩,⟨2,0xd664e50f82648eb4,0x100200111100,[.raw 2 0x37ff55f 12 0x12b02013401320130020708]⟩,⟨2,0x42fcb55830412e2c,0x1000210110100,[.raw 2 0x1ff75df 10 0x12f0207040134020304]⟩,⟨2,0xa912a8b8659d9568,0x2101001010011,[.raw 2 0x377ddf5 20 0x1360264376430192e042801271e201e1401c80f]⟩,⟨2,0x1229a616b57033770,0x1001010110002,[.raw 2 0x1f775ff 14 0x1310201340130012b020602030a]⟩,⟨2,0x39c189f9b1c84ef4,0x1001010111002,[.raw 2 0x1f7757f 14 0x13102030401340130012b020608]⟩,⟨2,0x3719aa561317e15c,0x110101001112,[.raw 2 0x35ddf57 14 0x1340130012b020602030a013102]⟩,⟨2,0x6def77d7e10d64aa,0x110101000112,[.raw 2 0x35ddfd7 14 0x1340130012b0206080131020304]⟩,⟨2,0x8b656ccdb9af4c6a,0x2111001010011,[.raw 2 0x357ddf5 30 0x7d3619354b30322e02280227012632230a201e1d0a160a0d019619013702]⟩,⟨2,0x15e3a49b6d7a5d86,0x1000010110102,[.raw 2 0x1ff75df 14 0x1310130012b0206080134020304]⟩,⟨2,0x81fd1cd1931904f0,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0xf7b8bcf788f2101e,0x2000110101100,[.raw 2 0x3fd775f 30 0x137027d3619354b30322e02280227012632230a201e1d0a160a0d019619]⟩,⟨2,0xb60a82b4a40d2b76,0x2010010000111,[.raw 2 0x3df7fd5 21 0x13002193619353232322b0228022701260a137d11]⟩,⟨2,0x41243f5b988945a2,0x2110010000111,[.raw 2 0x35f7fd5 8 0x130020b04013202]⟩,⟨2,0xeccc6fc559a1ee4,0x1010010001112,[.raw 2 0x1df7f57 14 0x13002030401340131012b020608]⟩,⟨2,0x26056a77daa43c5a,0x110210000111,[.raw 2 0x35f7fd5 12 0x1340130012b020708013202]⟩,⟨2,0x4d029936978f35c,0x1001201111000,[.raw 2 0x1f7d57f 12 0x1320201340130012b020708]⟩,⟨2,0x20e50ba395f32c72,0x1001001111002,[.raw 2 0x1f7d57f 14 0x13302030401340130012b020708]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t104.length) := [(0xd8e3a0496e7459f4,2,39),(0x3ae7d9cc5cc177f74,3,26),(0xc3eb521d9025a792,3,40),(0x76e5d1924bded71a,3,42),(0x736ab706907c25d2,6,39),(0x1afb27cb409648ed8,9,30),(0x63cd949116fc4118,9,39),(0x99c19984408137a10,13,35),(0x238f76f856a02af94,13,45),(0x19e9f56af4740187a,13,51),(0x19b939ae06716c1a6,13,53),(0x54db6bf8e51c1e3c,14,31),(0x9532195445553d5c,15,43),(0x16503aac5100cfa6e,15,48),(0x32f8b180235296d2,16,53),(0xf386a89c00d14fce,17,43),(0x11b29cafb1c804404,18,43),(0xc4d65ed7950c3ebc,20,46),(0x44c8c6fb74eb8edc,22,25),(0x4caab09761d7ebdc,22,26),(0x2319b05158f9c7386,22,46),(0x119153a134c44aa5c,22,48),(0x2f1d0c63bfefcb280,24,35),(0x2b4ae2a0910761b16,24,51),(0x3b3afd60b4af66048,24,52),(0xac06c24ac80140cc,24,53),(0x54ce02eb5dc08753a,24,55),(0x11dcd34f1092ddca8,25,28),(0x47f190d3b5aa71428,25,35),(0x2386ae0774e9e3ac,25,39),(0x24a7b7278805bcd1c,25,49),(0x1bf69e6034275c82a,25,51),(0xf7374fae1cc4ec96,25,52),(0x2f19524270b2e8fb2,25,55),(0x116aa64aed27fe7c,26,39),(0xe33fe8f2b171f754,27,29),(0xca9c91564f6c324,27,31),(0x8f9d12ab0b12fe2,27,39),(0x17c4189d3a117feb8,27,52),(0x16637a72a6dbf7e20,28,46),(0x10859effd0ef92e10,29,32),(0x29bff55ef226bd6,29,39),(0x35ed32bef69c4dede,29,51),(0x9ac352639a2971c,31,31),(0x777c5aa9425b7130,31,45),(0x100ff357aa09ff794,31,52),(0x64e51bf68d7d7d98,31,53),(0x432ad1fcb9d14a2,32,50),(0x9012e6b88aa00fce,32,55),(0x159c442605d06bb6,33,52),(0x1dcd4c246b2803694,33,53),(0x35d623c69aa2386c,33,54),(0x24e3cfc86142d18,33,55),(0x81b6b99cb4e0c34,35,38),(0x1ac8e7530771b202,35,40),(0xb8c70f8a97a43ec,35,41),(0x1edddacef85b3f99,38,43),(0x12eba46c2dd769dc,38,48),(0x1a404b7c7ed66659,38,54),(0x17ee3efe03d6b654,39,48),(0x564d6802f8ff6e8,39,53),(0xfdaad6564a32ac6,40,46),(0x9c383360c7c9fa1,40,48),(0xd26cba9312d5eb8,42,46),(0x46b42615a78c6ea4,42,48),(0x6370eabc354cd3b6,43,44),(0x11cd6ebb5c7837ca2,43,47),(0x126ac832c5c481cac,53,53),(0x357f7560d99b89c79,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t104 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N104

namespace W113Vega13.C00.N105
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t105.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,48099,0x1000100120100,[.raw 2 0x1fdf7df 10 0x12f0201370207020306]⟩,⟨2,28721,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020704]⟩,⟨2,12394,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201340207020306]⟩,⟨2,0x29a42,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020704]⟩,⟨2,57838,0x110101001112,[.raw 2 0x35ddf57 14 0x1340130012b020602030a013102]⟩,⟨2,0x45638,0x1001010110002,[.raw 2 0x1f775ff 14 0x1310201340130012b020602030a]⟩,⟨2,5124,0x1001010111002,[.raw 2 0x1f7757f 14 0x13102030401340130012b020608]⟩,⟨2,0x24602,0x1101001020011,[.raw 2 0x177dff5 8 0x13602012e020704]⟩,⟨2,98496,0x111001020011,[.raw 2 0x357dff5 8 0x13702012c020704]⟩,⟨2,24321,0x111001021011,[.raw 2 0x357df75 10 0x137020304012f020704]⟩,⟨2,0x1d993,0x2110010000111,[.raw 2 0x35f7fd5 8 0x130020b04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t105.length) := [(9305,0,0),(19088,0,1),(18918,0,2),(18805,0,3),(18914,0,4),(18835,0,5),(18943,0,6),(18454,0,7),(18805,0,8),(18882,0,9),(18676,0,10),(18917,0,11),(18853,0,12),(9065,1,1),(18604,1,2),(18799,1,3),(18766,1,4),(18799,1,5),(18809,1,6),(19574,1,7),(19041,1,8),(18720,1,9),(18934,1,10),(18787,1,11),(18649,1,12),(0x1e54e5,1,51),(27449,1,54),(9367,2,2),(18810,2,3),(18768,2,4),(18812,2,5),(18847,2,6),(19174,2,7),(18890,2,8),(18864,2,9),(18894,2,10),(18767,2,11),(18769,2,12),(9443,3,3),(18791,3,4),(18843,3,5),(18765,3,6),(18858,3,7),(18825,3,8),(18798,3,9),(18868,3,10),(18821,3,11),(18867,3,12),(0x10472d,3,13),(0x4a733,3,26),(0x935ef,3,33),(0x19b3ad,3,45),(0x10dd53,3,48),(0x225cd9,3,49),(0x109fce,3,53),(0xd036a,3,54),(9475,4,4),(18803,4,5),(18859,4,6),(18758,4,7),(18839,4,8),(18704,4,9),(18770,4,10),(18897,4,11),(18731,4,12),(9425,5,5),(18748,5,6),(18891,5,7),(18794,5,8),(18801,5,9),(18855,5,10),(18792,5,11),(18818,5,12),(9382,6,6),(18837,6,7),(18814,6,8),(18793,6,9),(18815,6,10),(18780,6,11),(18808,6,12),(9075,7,7),(18599,7,8),(19000,7,9),(18712,7,10),(18801,7,11),(19079,7,12),(0x5889a5,7,52),(9375,8,8),(18893,8,9),(18795,8,10),(18798,8,11),(18924,8,12),(9414,9,9),(18878,9,10),(18803,9,11),(18757,9,12),(0x357f8,9,36),(0x2ce47d,9,48),(9508,10,10),(18855,10,11),(18859,10,12),(9428,11,11),(18890,11,12),(9421,12,12),(0x1a3691,13,35),(0x591f1,13,43),(0x1b382,13,48),(0x29d67,13,52),(32615,16,43),(51109,16,51),(0x186a7,20,45),(17101,22,39),(13884,24,39),(0x2b027,24,45),(0x2803a,24,47),(11217,24,48),(0xba9c5,24,50),(0x45c52,24,51),(0x7ff44,24,52),(33014,25,39),(391,25,40),(0x46328,25,45),(0xd9892,25,49),(0xaac46,29,35),(0x52ea0,29,52),(0x5e747,29,53),(18372,30,45),(3470,30,49),(28709,31,39),(10857,31,49),(0x5c6c6,34,43),(0x1b1b6,35,39),(0x1b948a,35,43),(94441,35,46),(0x35a244,35,49),(0x191103,35,50),(0xd0c76,35,55),(0xc0397,36,45),(0xbf0a2,36,51),(0x153477,36,54),(0x1cf945,36,55),(3023,38,48),(82915,39,43),(10581,39,45),(21345,39,46),(69407,39,48),(29045,40,43),(26835,40,46),(82897,40,48),(0x137e32,43,43),(0xa8052,43,45),(0x2e627b,43,48),(0xc8cef,43,49),(14586,44,49),(71201,44,53),(0x79fd6,44,54),(0x5b088,44,55),(0x9eb0b,45,46),(0x2f284,46,48),(0x37adb,46,49),(0x9bafc,46,51),(54178,46,54),(0x2683ed,48,48),(0x748f2,48,49),(0xf87a1,48,54),(0xb3df6,48,55),(0x303b2,50,54),(0x204c28,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(299,![10,2,40,0,-26,-14,6,8,24,35,-37,-34,-31]),(2062,![17,-40,-14,0,-3,-3,-2,39,13,-9,7,1,-12]),(202,![13,-2,-4,0,11,-6,-1,5,-3,-8,-40,4,24])]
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
theorem conclusion : AffineWireTree.Solves t105 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N105

namespace W113Vega13.C00.N106
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t106.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1209ebbe07b29f4,0x100100211100,[.raw 2 0x37dfd5f 33 0x12b026436323501e134323302933009280b2764234620141d01b419461603f419]⟩,⟨2,0x222f15ea2680814,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020704]⟩,⟨2,0xbe8103e126eec46,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0xe3524d5436370ba,0x1001010110002,[.raw 2 0x1f775ff 16 0x131020136013501340130012b02060c]⟩,⟨2,0x5d5fb28eeaab48a,0x1001010111002,[.raw 2 0x1f7757f 16 0x136013501310601340130012b020608]⟩,⟨2,0xd4cdd696d8530f0,0x110101001112,[.raw 2 0x35ddf57 16 0x136013501340130012b02060c013102]⟩,⟨2,0xa731bfbc3695160,0x1121001010011,[.raw 2 0x177ddf5 35 0x6eb3506b93002c52f0c280c27152608cc23142003cc1d14160a0e1e0d09b019013602]⟩,⟨2,0x381ce1ad27b94e6,0x1101001012011,[.raw 2 0x177ddf5 6 0x13502013602]⟩,⟨2,0x7400fadd61c665c,0x2101001011011,[.raw 2 0x377dd75 13 0x1350201360130012f01250209]⟩,⟨2,0x303d2b428591c8e,0x1101001011012,[.raw 2 0x177dd77 27 0x1350214360f340a3314310f30052f0a2b0220041f021e021b1917]⟩,⟨2,0x851a161ebf4f1da,0x100200111100,[.raw 2 0x37ff55f 12 0x12b02013401320130020708]⟩,⟨2,0x9be5403552f7852,0x10110201100,[.raw 2 0x3dd7f5f 27 0x1360223350a2f0a2b78230220041d021a041920130a0e060d7d17]⟩,⟨2,0x71fbb41fd70942,0x1000210110100,[.raw 2 0x1ff75df 12 0x12f02070401360135013406]⟩,⟨2,0x5b3af97899ef906,0x1000210111100,[.raw 2 0x1ff755f 8 0x12c020704013402]⟩,⟨2,0xba7cab7e98ba546,0x2110010000111,[.raw 2 0x35f7fd5 8 0x130020b04013202]⟩,⟨2,0x10a66a453ffaa0,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0xa2c362176366a6,0x1011011200011,[.raw 2 0x1d75ff5 33 0x6436323501e134323302933009280b2764234620141d01b419461603f419012b02]⟩,⟨2,0x282d94153a1ad7c,0x1011211000011,[.raw 2 0x1d75ff5 12 0x13401320130020708012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t106.length) := [(0x2257517caa12f9c,2,39),(0xb9a8ad9e7cbdd1e,3,38),(0x7591401a5825c9c,6,39),(0x10dfb876eed80c94,9,39),(0xdab9617bb7c9c6a,13,43),(0x9c12339afcffb80,13,45),(0x3ca5806fe190adf4,13,49),(0x8860d87ff47450a,13,51),(0x2f1e847eb7df4e7e,13,53),(0x13664ac62ac0ea40,14,29),(0x6ea9fd107cfcb78,14,31),(0x1f5adbca76d44838,14,48),(0x84841d24a580918,15,48),(0x1b9099405249c12c,15,53),(0x17534e2d4feeec1c,16,46),(0xa67c434b0e2e88c,16,48),(0x202224ca585c6d5c,17,48),(0xcc90bd403e337e,17,53),(0x26d818b658de1e0a,18,53),(0x139c5ffb86960b36,19,53),(0x2d7a138c4ea0e03e,20,48),(0x6d749505b81ecfa,21,43),(0x14af9e6605657f66,22,48),(0x7578fc4eff9ca5c,22,54),(0x3573472fc3e0168,23,53),(0x1625bc84f8cc450,24,32),(0x12f6686361aaf484,24,35),(0xbdc7819888b7ac,24,39),(0x478a84b5a8a1e500,24,44),(0x9109c36edcdec02,24,46),(0x4229b1f254065fa4,24,51),(0x74444c41f06a55b8,24,52),(0x1baa77f64556c768,24,53),(0x36958b83e85111c,24,54),(0x12f6686361aaf484,25,35),(0x44325cb8d3dafd8,25,39),(0x339b9605523cd0,25,40),(0x4052b9c4bef5107a,25,49),(0x49ef297dc294fa5a,25,51),(0x3112a7f81bf2d470,25,52),(0x202cbe2a501f5218,25,54),(0x1787d55255b5a9c,27,31),(0x16afb715759d944,27,39),(0x989cf59994b83c2,27,52),(0x6ef7bf854c2d1c,28,29),(0x17edd0f17a1c8454,29,32),(0x913cd96a34f04e,29,39),(0x11ba75dc9c69ff0,29,40),(0x4867a67a431e5e,29,42),(0x2325a81d563e581e,29,48),(0x4479f20fd3fa0fe4,29,51),(0x2f4176b16fcfa5be,29,52),(0x6ebcae98dbfd590,32,36),(0x51aadbe824a610,32,47),(0x37afefc610f8672e,33,52),(0x130a882478eeecd2,33,53),(0x1b398da57fd191fe,35,49),(0x5413588bd7f9033,38,43),(0x2d12d743411cd4a,38,54),(0x3d63cb1ebcc048,39,46),(0x28eb44e299aa8dc,39,48),(0xbe9372da8438f8,40,46),(0x4718822de0e15e2,40,48),(0x794a110955565fd,40,54),(0x1724df772862a42,41,43),(0x183d15f6ec4c0dd,42,48),(0x18491b8ac460795,45,48),(0x9b2e02259abbf90,46,47),(0x30edb2f8b2c87f9a,46,49),(0x490e97492dee402,49,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C00.N106

namespace W113Vega13.C00.N109
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t109.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5d1412df4e6c808fdef3e,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020704]⟩,⟨2,0x1c3a5886ad684611d1e14,0x1002010111100,[.raw 2 0x1ff755f 6 0x13702013402]⟩,⟨2,0xed5befba8db60289f21c,0x100100121100,[.raw 2 0x37df75f 23 0x12b020537053505320a30041d0219040d0a0614030f13]⟩,⟨2,0x571200f854bab70644a96,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0x3ad311227d20f7ce269f8,0x10110200100,[.raw 2 0x3dd7fdf 23 0x135020536052b0a23021d02190212020e020d14030a13]⟩,⟨2,0xac4cdac51408a10d1f4,0x10110201100,[.raw 2 0x3dd7f5f 23 0x1350203040536052b0a23021d02190212020e020d0a11]⟩,⟨2,0x2bfe489741f5cc1445818,0x110101000112,[.raw 2 0x35ddfd7 14 0x1340130012b0206080131020304]⟩,⟨2,0x1338f59329f65ce8b9b6,0x110101001112,[.raw 2 0x35ddf57 25 0x5360a3405330530052b02210220041f020e14031415013102]⟩,⟨2,0x2528486637189300c67e4,0x1001010110002,[.raw 2 0x1f775ff 25 0x1310205360a3405330530052b02210220041f020e14031415]⟩,⟨2,0x18705da11533a14fa873a,0x2110010000111,[.raw 2 0x35f7fd5 8 0x130020b04013202]⟩,⟨2,0x4531c227533490421c92,0x1020010001111,[.raw 2 0x1ff7f55 27 0x130020304323519331932322b0128022702266423321d0a0d7d15]⟩,⟨2,0x1a8aa7a1d284762bf2332,0x1010010001112,[.raw 2 0x1df7f57 14 0x13002030401340131012b020608]⟩,⟨2,0x11df02d713ea73d2d66a,0x1011211000011,[.raw 2 0x1d75ff5 12 0x13401320130020708012b02]⟩,⟨2,0x1b95668ff422af7a969dc,0x1001001210011,[.raw 2 0x1f7ddf5 34 0x53746365f33012746230c211c1d0a1a1c19020e0c0d0a0301a5190135020b020306]⟩,⟨2,0x3e8a5e3b39f54c755dd6,0x1101001210011,[.raw 2 0x177ddf5 23 0x536052b0a23021d02190212020e020d0a110135020304]⟩,⟨2,0x531d773434fa8cea3e90,0x1101001211011,[.raw 2 0x177dd75 23 0x536052b0a23021d02190212020e020d14030a13013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t109.length) := [(0x1627ebee8c1d43bf703bbc,3,26),(0x1600c1203518c1d3e1b8bc,3,30),(0x839b1be0f3d7f79c025a0,3,31),(0xea18fcdd0ad585c8d992,3,38),(0x27aadbb7e3cfbfa88e6d0,3,41),(0x2e85e60c4560635960e88,6,39),(0x2049b731cf10c70a9c5dc,13,13),(0xf409ad1d3719dbae8090,13,18),(0x1c60c8fa4545dc47f166,13,40),(0x16d2172fd86918b74b4dbc,13,43),(0x547c3ad65b64106f26f9a,13,51),(0x205407a0abe25ff5fdf48,14,14),(0x463b98b2da2332188b3ca,14,45),(0x4583112a9a795deb80532,14,54),(0x27e2c45b3c436d8c7d188,15,43),(0x63e5793f694dcec9e4042,16,48),(0x28eec5f68dc2efd94971c,17,43),(0x16f279018130a8ca541c,17,45),(0xf4125060c5781b561374c,17,54),(0x7e7b8029ee2122516d570,22,48),(0x19689cccbee7de2d6c4df8,24,35),(0x42a39e60735ae0fde879c,24,43),(0x10f651a3e2ace5098d02a,24,49),(0x406d9990ebfa1e2b7a5f0,24,51),(0x454dc04008c2260ad5eec,24,52),(0xd89ef6ff688594b3dbca,24,54),(0x3b436b54ff009d951e6b0,25,25),(0x13addd3ebdf38cadf445ac,25,35),(0x9d546ed967f24251a8a,25,39),(0x4ceb3aeb884e55899b54,25,40),(0x366cbce7edb6359a79fac,25,51),(0xd642a656573365086841c,25,52),(0x908eb4b3c91ec5d42652,25,54),(0x6f8bf09157ff3c126e3e8,26,54),(0x34f265e6e459822ac52a,27,39),(0xf216316934885eb86bf72,27,52),(0x1561fe9290c6df7b9b824,29,32),(0x2c6b0acb3fdb212b6b448,29,35),(0xae2d2eee413763783d4e,29,39),(0x43353663b278e840d16c,29,40),(0x6aa09c109001bb3cd5ee,29,41),(0x6fddf954e982339988bb0,29,43),(0x7230b14009fbd176b608a,29,46),(0x48ce72eb51d019374e7fe,29,53),(0x1a561b335888f2573406,31,39),(0x26bc820a0ba68e6945e48,31,51),(0x3b41f9049cbc7ec6dfd4a,31,52),(0x2926e892a6d4990937080,32,45),(0x4961252056ec03d7db48,32,52),(0x1512ae835e464904edb4,33,40),(0x23e93fcb0c8f5e8896c68,33,49),(0x68e8a1280619411667412,33,54),(0xe13934c51dcf34538a14,35,39),(0x1140a94e2f8095474dadc0,35,53),(0xdc9a46972d9a4b706e6a8,36,51),(0x309894b7ec3b1e76ccd9,38,43),(0xd8077231b71d7007152a,38,45),(0xb76cdb19547bac0f2d29,38,54),(0x12263a4a2590e7589a6fc,39,48),(0xeee399d1f819b19dc04f,39,53),(0x28331a09437f9bc979e8b,39,55),(0x551390fbacd37890fd4c,40,44),(0x986639487e65987cd628,40,46),(0x7ed12578c6d825907961,40,48),(0xa013713571ca1b79c64f,40,50),(0x13cd2b8210440ee1bf6da,40,55),(0x30a4ef19840edfe82e7,42,48),(0x2c1bf269d203011aac8c5,43,45),(0x6b3ffa13702b12f681620,45,55),(0x4dfa89066a67205498364,46,49),(0x93d3dc45574d9eb4332c6,46,53),(0x16a94a0f082b5e5f441466,47,54),(0x2f5f5361e8b62fbd9869b,49,55),(0xe1735560edc3de657b42,52,55),(0x12325aa063d3a1b21bcddd,53,53)]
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
theorem conclusion : AffineWireTree.Solves t109 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N109

namespace W113Vega13.C00.N110
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t110.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x16df9ee3857f45be6a,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b024b3719351933192e02280327281928160a15140d320601af17]⟩,⟨2,0x3492f8c2a023ef752c,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0x201256e807b09a3d5e,0x1000210111100,[.raw 2 0x1ff755f 8 0x12c020704013402]⟩,⟨2,0x889b5fd3c9b0c8452,0x1001200111100,[.raw 2 0x1f7f55f 10 0x12c0209040137020704]⟩,⟨2,0x1a771f93534546963c,0x1001210110100,[.raw 2 0x1f775df 36 0x1af3502932f01af2b0b2a0426461d281b281a461902c0181e0e6e0d0784190137020304]⟩,⟨2,0x1559ba6a2fef05cdc,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x287b04a8cd5df0f8ae,0x1001010110102,[.raw 2 0x1f775df 25 0x5330a310530052b0220021b021a0218020e0f130137020304]⟩,⟨2,0x207c1e5b62e33537dc,0x100200111100,[.raw 2 0x37ff55f 12 0x12b02013401320130020708]⟩,⟨2,0x19d3c9ca205e7b014c,0x10110200100,[.raw 2 0x3dd7fdf 23 0x135020536052b0a23021d02190212020e020d14030a13]⟩,⟨2,0x1717e1bb26ace3f62c,0x110101000112,[.raw 2 0x35ddfd7 25 0xa37053605330530052b02210220041b020e14130131020304]⟩,⟨2,0x2b94026b8171be78a8,0x110101001112,[.raw 2 0x35ddf57 25 0x5360a3405330530052b02210220041f020e14031415013102]⟩,⟨2,0x3bdca993027aa240a,0x110210000111,[.raw 2 0x35f7fd5 12 0x1340130012b020708013202]⟩,⟨2,0x6c31d9e5eb59df2ee,0x110211000011,[.raw 2 0x35f5ff5 10 0x137020704012c020904]⟩,⟨2,0x175ff9bb8cd4652632,0x1020010001111,[.raw 2 0x1ff7f55 38 0x1300203044b37019635193364324b31192f01962b032807270f2604a62301f01d0a1904bf1b]⟩,⟨2,0xaa157f5c748ef6d6c,0x1010010001112,[.raw 2 0x1df7f57 14 0x13002030401340131012b020608]⟩,⟨2,0x5eafd51d59e4846b8,0x2010010000111,[.raw 2 0x3df7fd5 8 0x130020132020b04]⟩,⟨2,0x26c7ec3d152752ba12,0x2110010000111,[.raw 2 0x35f7fd5 8 0x130020b04013202]⟩,⟨2,0x198766cbe39e945e8,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1300209020606012b02]⟩,⟨2,0x4d3c4c83cf7979fde,0x1011211000011,[.raw 2 0x1d75ff5 12 0x13401320130020708012b02]⟩,⟨2,0x171826fe4c75ea4dac,0x1101001210011,[.raw 2 0x177ddf5 23 0x536052b0a23021d02190212020e020d0a110135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t110.length) := [(0x50af03ba4f6ab51400,2,39),(0x7750d367594da2c520,3,30),(0x3b3247ad7e2b2d8f96,3,38),(0x2e01805724d2b5e782,3,40),(0xaea13da4e87227294,3,41),(0x3449ac8d04e13ccac4,6,39),(0x19adcfa81aac03e674,6,40),(0x2220ba7c85e0fcfa00,13,13),(0x21e70d4aad7dbf805c,13,26),(0x254cda1e46e66a7538,13,33),(0x336d6fe337afc698ac,13,35),(0x13cd6d1add6c15df846,13,43),(0x226f1a0288083f3264,13,46),(0x16758b763e2c3bdbf0,13,48),(0x939f3d3a0858848fa4,13,49),(0x9542809b1e92f6faa,14,39),(0x74ced75b4d119f4672,14,48),(0x403984704d439a659c,14,49),(0xfa70f92b6b23db5afa,14,55),(0x551fddb984d686a134,16,48),(0x117568412c83a2590ce,17,43),(0x700ccf5e554629fa22,18,48),(0xa90ec2cba7ee64e394,20,35),(0x9994a796c89308a70,22,24),(0x10829e89635811b87e,22,53),(0x457cb28390f970f01c,24,34),(0x3574fe4086488ed458,24,35),(0x11cbbf64905bf0a120,24,39),(0x8083d6526cf920cbe,24,40),(0x4662ad63856059868,24,49),(0xada354cf435b851de4,24,51),(0x8b4462d18b3ddb2262,24,54),(0x42097eab4ef4a55ede,24,55),(0x1e69168cec728efb64,25,29),(0x78d39010185dcb4dc0,25,35),(0x97c8269d6a48e6916,25,39),(0x27ca714181acdddea2,25,48),(0xc8484dac4f842a8c1a,25,49),(0x8a59f880cba9202dd0,25,50),(0xb1e60f41f0b9688a24,25,51),(0x2b56d682909caff70,25,53),(0xc791ae591b3f6d8e3e,25,55),(0x8981862ed98f140bd0,26,35),(0xb6755d1652ca8d989a,26,48),(0x3fa053aba216726ea0,28,29),(0xd378e848504234b38,29,29),(0x1ee06eaf78cb981f0,29,30),(0xcd20933443979f264,29,32),(0xa32acdf22f06d3d96,29,39),(0x3ea909a28934cadc8,29,40),(0x1b537318e0b69d314,29,41),(0xb14972ea007ed2d92c,30,35),(0x823e4d9dca4a3cba2a,32,49),(0xad07a8c7505992a724,32,55),(0x87e6af077b1242e52,33,49),(0xd303fd330d32d15c94,33,54),(0x964b063eaec90d8aba,33,55),(0x16b32010f958f1553,38,43),(0x1240e47272abe84208,38,48),(0x32d567678c9aa02cd,38,53),(0xb3dc146b88a82c12d,39,48),(0x113eeb2a66357cf4b,40,46),(0x844c26d2938f5a58b,40,48),(0x70e58bfdf1e1bed8a,42,48),(0x558237b37bcc7c6347,43,44),(0x44e80b85aa716b4a89,46,46),(0xccfe4d3011c0b375b6,46,53),(0xee04b993ef6021951d,53,53)]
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
theorem conclusion : AffineWireTree.Solves t110 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N110

namespace W113Vega13.C00.N111
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t111.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,27742,0x1000100120100,[.raw 2 0x1fdf7df 10 0x12f0201360203020106]⟩,⟨2,31671,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020136020104]⟩,⟨2,92220,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,50483,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201340207020306]⟩,⟨2,0x1dbec,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020704]⟩,⟨2,0x1ad3f,0x111011020011,[.raw 2 0x3575ff5 8 0x136020104012c02]⟩,⟨2,0x18876,0x10110200100,[.raw 2 0x3dd7fdf 12 0x135020133020b0203020108]⟩,⟨2,66810,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1350203040133020b020106]⟩,⟨2,4985,0x111211000011,[.raw 2 0x3575ff5 8 0x134020704012c02]⟩,⟨2,0x1f040,0x1001010110002,[.raw 2 0x1f775ff 14 0x1310201340130012b020602030a]⟩,⟨2,96987,0x1001010111002,[.raw 2 0x1f7757f 14 0x13102030401340130012b020608]⟩,⟨2,20928,0x1010010001112,[.raw 2 0x1df7f57 23 0x130020304053605350a3405330f2b021b041904121411]⟩,⟨2,29829,0x1020010000111,[.raw 2 0x1ff7fd5 37 0x1300202933602933202c52e02c52b09281a2703c22301c81d3c1c1419280d04a603079d19]⟩,⟨2,4671,0x1020010001111,[.raw 2 0x1ff7f55 36 0x1300203044b3601963519336432642f01962b06280a27092604a62301f01d0a1904bf19]⟩,⟨2,45637,0x2110010000111,[.raw 2 0x35f7fd5 8 0x130020b04013202]⟩,⟨2,65497,0x110101001112,[.raw 2 0x35ddf57 14 0x1340130012b020602030a013102]⟩,⟨2,3307,0x1101001211011,[.raw 2 0x177dd75 12 0x133020b0203020108013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t111.length) := [(1315,0,0),(2349,0,1),(2183,0,2),(2404,0,3),(2643,0,4),(2204,0,5),(2561,0,6),(2094,0,7),(1976,0,8),(2032,0,9),(2235,0,10),(2388,0,11),(2598,0,12),(1503,1,1),(2192,1,2),(2287,1,3),(2120,1,4),(2899,1,5),(2390,1,6),(2731,1,7),(1685,1,8),(0x4cbdd,1,9),(1596,1,10),(2287,1,11),(2657,1,12),(0x16918a,1,35),(0x119bbe,1,49),(0x1909fa,1,51),(0x182ab1,1,52),(1272,2,2),(2304,2,3),(2420,2,4),(2178,2,5),(2470,2,6),(1965,2,7),(2253,2,8),(1700,2,9),(2442,2,10),(2825,2,11),(2537,2,12),(0x21c70,2,39),(1144,3,3),(2421,3,4),(2280,3,5),(2314,3,6),(2310,3,7),(2315,3,8),(2314,3,9),(2329,3,10),(2307,3,11),(2291,3,12),(0x14a1c3,3,13),(0x831a7,3,20),(0xba38a,3,23),(0xe9cc8,3,24),(0x14abc1,3,30),(0x3f068,3,37),(7990,3,41),(1166,4,4),(2612,4,5),(1762,4,6),(2615,4,7),(2356,4,8),(2965,4,9),(1808,4,10),(1701,4,11),(2243,4,12),(1278,5,5),(2114,5,6),(2577,5,7),(1981,5,8),(2128,5,9),(2441,5,10),(2734,5,11),(1833,5,12),(1208,6,6),(2127,6,7),(2749,6,8),(3043,6,9),(2020,6,10),(2103,6,11),(2529,6,12),(0x9c749,6,34),(0x80a0b,6,49),(0x2dbd4b,6,52),(1407,7,7),(2246,7,8),(2265,7,9),(2643,7,10),(2272,7,11),(1668,7,12),(1243,8,8),(1479,8,9),(3239,8,10),(2602,8,11),(2188,8,12),(533,9,9),(3303,9,10),(3682,9,11),(1877,9,12),(0x254082,9,36),(1022,10,10),(859,10,11),(2603,10,12),(691,11,11),(3558,11,12),(1010,12,12),(0x15e47a,12,43),(0x703fc,13,35),(5163,13,53),(0x37db7,14,50),(10941,15,48),(0x254aa,16,48),(0x22cf7,20,48),(19704,23,48),(0xe63d5,24,35),(293,24,39),(23454,24,43),(0x66ab1,24,44),(0x11a218,24,52),(0x2252a,25,29),(35495,25,39),(0x8bc93,25,49),(2895,26,39),(0x279ea,27,48),(8608,29,29),(20672,29,31),(0xcb0dd,29,36),(0x20628,29,52),(0x493f0,29,53),(64392,30,48),(21099,31,48),(0x136fb1,34,54),(0x3c9b76,35,36),(0x150de6,35,49),(0x51684,36,46),(0x1b6d9,36,51),(16524,38,43),(31860,38,48),(6099,39,43),(8981,39,46),(44128,39,53),(12730,39,54),(3965,40,48),(18750,42,48),(0x64971,43,45),(1204,43,47),(0x5c23c,43,49),(0x1e3472,43,50),(0x9dbbd,45,48),(364,46,48),(0x4a18a,46,49),(87874,50,51),(0x130d9e,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(565,![16,14,20,0,-14,-3,-1,-19,11,14,-40,-2,14]),(3430,![9,32,7,0,-4,-21,-4,-21,12,-12,17,40,-33]),(852,![10,10,18,0,-4,-14,11,-39,1,-3,-27,20,40]),(619,![4,40,-8,0,4,21,-6,15,-29,21,-23,12,-3]),(1439,![13,-33,4,0,40,18,-27,4,-17,-13,-32,-28,17]),(407,![40,2,-39,0,21,-25,31,-6,-14,5,10,-11,-1]),(1431,![1,-10,-3,0,-18,10,-13,30,-4,22,18,-1,-40]),(214,![9,-1,17,0,-18,7,-18,-3,20,40,-38,-30,17]),(247,![10,39,-6,0,4,16,-6,7,-40,18,-26,34,2]),(23171,![4,1,-4,0,1,-3,3,-1,0,3,1,-2,0])]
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
theorem conclusion : AffineWireTree.Solves t111 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N111

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve111 : AffineWireTree.Solves t111 goal := N111.conclusion
theorem solve110 : AffineWireTree.Solves t110 goal := N110.conclusion
theorem solve109 : AffineWireTree.Solves t109 goal := N109.conclusion
theorem solve108 : AffineWireTree.Solves t108 goal := AffineWireTree.combine t108 l108 goal solve109 solve110
theorem solve107 : AffineWireTree.Solves t107 goal := AffineWireTree.combine t107 l107 goal solve108 solve111
theorem solve106 : AffineWireTree.Solves t106 goal := N106.conclusion
theorem solve105 : AffineWireTree.Solves t105 goal := N105.conclusion
theorem solve104 : AffineWireTree.Solves t104 goal := N104.conclusion
theorem solve103 : AffineWireTree.Solves t103 goal := AffineWireTree.combine t103 l103 goal solve104 solve105
theorem solve102 : AffineWireTree.Solves t102 goal := AffineWireTree.combine t102 l102 goal solve103 solve106
theorem solve101 : AffineWireTree.Solves t101 goal := AffineWireTree.combine t101 l101 goal solve102 solve107
theorem solve100 : AffineWireTree.Solves t100 goal := N100.conclusion
theorem solve99 : AffineWireTree.Solves t99 goal := N99.conclusion
theorem solve98 : AffineWireTree.Solves t98 goal := N98.conclusion
theorem solve97 : AffineWireTree.Solves t97 goal := N97.conclusion
theorem solve96 : AffineWireTree.Solves t96 goal := AffineWireTree.combine t96 l96 goal solve97 solve98
theorem solve95 : AffineWireTree.Solves t95 goal := AffineWireTree.combine t95 l95 goal solve96 solve99
theorem solve94 : AffineWireTree.Solves t94 goal := N94.conclusion
theorem solve93 : AffineWireTree.Solves t93 goal := AffineWireTree.combine t93 l93 goal solve94 solve95
theorem solve92 : AffineWireTree.Solves t92 goal := AffineWireTree.combine t92 l92 goal solve93 solve100
theorem solve91 : AffineWireTree.Solves t91 goal := N91.conclusion
theorem solve90 : AffineWireTree.Solves t90 goal := N90.conclusion
theorem solve89 : AffineWireTree.Solves t89 goal := N89.conclusion
theorem solve88 : AffineWireTree.Solves t88 goal := AffineWireTree.combine t88 l88 goal solve89 solve90
theorem solve87 : AffineWireTree.Solves t87 goal := N87.conclusion
theorem solve86 : AffineWireTree.Solves t86 goal := AffineWireTree.combine t86 l86 goal solve87 solve88
theorem solve85 : AffineWireTree.Solves t85 goal := AffineWireTree.combine t85 l85 goal solve86 solve91
theorem solve84 : AffineWireTree.Solves t84 goal := AffineWireTree.combine t84 l84 goal solve85 solve92
theorem solve83 : AffineWireTree.Solves t83 goal := N83.conclusion
theorem solve82 : AffineWireTree.Solves t82 goal := N82.conclusion
theorem solve81 : AffineWireTree.Solves t81 goal := AffineWireTree.combine t81 l81 goal solve82 solve83
theorem solve80 : AffineWireTree.Solves t80 goal := N80.conclusion
theorem solve79 : AffineWireTree.Solves t79 goal := AffineWireTree.combine t79 l79 goal solve80 solve81
theorem solve78 : AffineWireTree.Solves t78 goal := N78.conclusion
theorem solve77 : AffineWireTree.Solves t77 goal := AffineWireTree.combine t77 l77 goal solve78 solve79
theorem solve76 : AffineWireTree.Solves t76 goal := N76.conclusion
theorem solve75 : AffineWireTree.Solves t75 goal := AffineWireTree.combine t75 l75 goal solve76 solve77
theorem solve74 : AffineWireTree.Solves t74 goal := AffineWireTree.combine t74 l74 goal solve75 solve84
theorem solve73 : AffineWireTree.Solves t73 goal := AffineWireTree.combine t73 l73 goal solve74 solve101
theorem solve72 : AffineWireTree.Solves t72 goal := N72.conclusion
theorem solve71 : AffineWireTree.Solves t71 goal := N71.conclusion
theorem solve70 : AffineWireTree.Solves t70 goal := N70.conclusion
theorem solve69 : AffineWireTree.Solves t69 goal := AffineWireTree.combine t69 l69 goal solve70 solve71
theorem solve68 : AffineWireTree.Solves t68 goal := N68.conclusion
theorem solve67 : AffineWireTree.Solves t67 goal := N67.conclusion
theorem solve66 : AffineWireTree.Solves t66 goal := AffineWireTree.combine t66 l66 goal solve67 solve68
theorem solve65 : AffineWireTree.Solves t65 goal := N65.conclusion
theorem solve64 : AffineWireTree.Solves t64 goal := AffineWireTree.combine t64 l64 goal solve65 solve66
theorem solve63 : AffineWireTree.Solves t63 goal := AffineWireTree.combine t63 l63 goal solve64 solve69
theorem solve62 : AffineWireTree.Solves t62 goal := N62.conclusion
theorem solve61 : AffineWireTree.Solves t61 goal := N61.conclusion
theorem solve60 : AffineWireTree.Solves t60 goal := AffineWireTree.combine t60 l60 goal solve61 solve62
theorem solve59 : AffineWireTree.Solves t59 goal := AffineWireTree.combine t59 l59 goal solve60 solve63
theorem solve58 : AffineWireTree.Solves t58 goal := AffineWireTree.combine t58 l58 goal solve59 solve72
theorem solve57 : AffineWireTree.Solves t57 goal := N57.conclusion
theorem solve56 : AffineWireTree.Solves t56 goal := N56.conclusion
theorem solve55 : AffineWireTree.Solves t55 goal := AffineWireTree.combine t55 l55 goal solve56 solve57
theorem solve54 : AffineWireTree.Solves t54 goal := AffineWireTree.combine t54 l54 goal solve55 solve58
theorem solve53 : AffineWireTree.Solves t53 goal := AffineWireTree.combine t53 l53 goal solve54 solve73
theorem solve52 : AffineWireTree.Solves t52 goal := N52.conclusion
theorem solve51 : AffineWireTree.Solves t51 goal := N51.conclusion
theorem solve50 : AffineWireTree.Solves t50 goal := N50.conclusion
theorem solve49 : AffineWireTree.Solves t49 goal := AffineWireTree.combine t49 l49 goal solve50 solve51
theorem solve48 : AffineWireTree.Solves t48 goal := AffineWireTree.combine t48 l48 goal solve49 solve52
theorem solve47 : AffineWireTree.Solves t47 goal := N47.conclusion
theorem solve46 : AffineWireTree.Solves t46 goal := N46.conclusion
theorem solve45 : AffineWireTree.Solves t45 goal := AffineWireTree.combine t45 l45 goal solve46 solve47
theorem solve44 : AffineWireTree.Solves t44 goal := AffineWireTree.combine t44 l44 goal solve45 solve48
theorem solve43 : AffineWireTree.Solves t43 goal := N43.conclusion
theorem solve42 : AffineWireTree.Solves t42 goal := N42.conclusion
theorem solve41 : AffineWireTree.Solves t41 goal := AffineWireTree.combine t41 l41 goal solve42 solve43
theorem solve40 : AffineWireTree.Solves t40 goal := N40.conclusion
theorem solve39 : AffineWireTree.Solves t39 goal := N39.conclusion
theorem solve38 : AffineWireTree.Solves t38 goal := AffineWireTree.combine t38 l38 goal solve39 solve40
theorem solve37 : AffineWireTree.Solves t37 goal := AffineWireTree.combine t37 l37 goal solve38 solve41
theorem solve36 : AffineWireTree.Solves t36 goal := N36.conclusion
theorem solve35 : AffineWireTree.Solves t35 goal := N35.conclusion
theorem solve34 : AffineWireTree.Solves t34 goal := N34.conclusion
theorem solve33 : AffineWireTree.Solves t33 goal := AffineWireTree.combine t33 l33 goal solve34 solve35
theorem solve32 : AffineWireTree.Solves t32 goal := N32.conclusion
theorem solve31 : AffineWireTree.Solves t31 goal := AffineWireTree.combine t31 l31 goal solve32 solve33
theorem solve30 : AffineWireTree.Solves t30 goal := N30.conclusion
theorem solve29 : AffineWireTree.Solves t29 goal := N29.conclusion
theorem solve28 : AffineWireTree.Solves t28 goal := N28.conclusion
theorem solve27 : AffineWireTree.Solves t27 goal := AffineWireTree.combine t27 l27 goal solve28 solve29
theorem solve26 : AffineWireTree.Solves t26 goal := AffineWireTree.combine t26 l26 goal solve27 solve30
theorem solve25 : AffineWireTree.Solves t25 goal := AffineWireTree.combine t25 l25 goal solve26 solve31
theorem solve24 : AffineWireTree.Solves t24 goal := AffineWireTree.combine t24 l24 goal solve25 solve36
theorem solve23 : AffineWireTree.Solves t23 goal := N23.conclusion
theorem solve22 : AffineWireTree.Solves t22 goal := N22.conclusion
theorem solve21 : AffineWireTree.Solves t21 goal := N21.conclusion
theorem solve20 : AffineWireTree.Solves t20 goal := AffineWireTree.combine t20 l20 goal solve21 solve22
theorem solve19 : AffineWireTree.Solves t19 goal := N19.conclusion
theorem solve18 : AffineWireTree.Solves t18 goal := AffineWireTree.combine t18 l18 goal solve19 solve20
theorem solve17 : AffineWireTree.Solves t17 goal := AffineWireTree.combine t17 l17 goal solve18 solve23
theorem solve16 : AffineWireTree.Solves t16 goal := N16.conclusion
theorem solve15 : AffineWireTree.Solves t15 goal := AffineWireTree.combine t15 l15 goal solve16 solve17
theorem solve14 : AffineWireTree.Solves t14 goal := AffineWireTree.combine t14 l14 goal solve15 solve24
theorem solve13 : AffineWireTree.Solves t13 goal := N13.conclusion
theorem solve12 : AffineWireTree.Solves t12 goal := N12.conclusion
theorem solve11 : AffineWireTree.Solves t11 goal := AffineWireTree.combine t11 l11 goal solve12 solve13
theorem solve10 : AffineWireTree.Solves t10 goal := AffineWireTree.combine t10 l10 goal solve11 solve14
theorem solve9 : AffineWireTree.Solves t9 goal := AffineWireTree.combine t9 l9 goal solve10 solve37
theorem solve8 : AffineWireTree.Solves t8 goal := AffineWireTree.combine t8 l8 goal solve9 solve44
theorem solve7 : AffineWireTree.Solves t7 goal := AffineWireTree.combine t7 l7 goal solve8 solve53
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro w cut hpos h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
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
    have v2 : Valid t2 x := by
      refine push_valid 38 t1 ⟨l1, false⟩ x v1 ?_
      change 0 ≤ evalLinear l1 x
      rw [e1]
      exact hpos 4412 (by decide)
    have e2 : evalLinear l2 x = signedMass w 3469 := eval_mask w 3469 l2 (by decide +kernel)
    have v3 : Valid t3 x := by
      refine push_valid 38 t2 ⟨l2, false⟩ x v2 ?_
      change 0 ≤ evalLinear l2 x
      rw [e2]
      exact hpos 3469 (by decide)
    have e3 : evalLinear l3 x = signedMass w 1340 := eval_mask w 1340 l3 (by decide +kernel)
    have v4 : Valid t4 x := by
      refine push_valid 38 t3 ⟨l3, false⟩ x v3 ?_
      change 0 ≤ evalLinear l3 x
      rw [e3]
      exact hpos 1340 (by decide)
    have e4 : evalLinear l4 x = signedMass w 4404 := eval_mask w 4404 l4 (by decide +kernel)
    have v5 : Valid t5 x := by
      refine push_valid 38 t4 ⟨l4, false⟩ x v4 ?_
      change 0 ≤ evalLinear l4 x
      rw [e4]
      exact hpos 4404 (by decide)
    have e5 : evalLinear l5 x = signedMass w 5255 := eval_mask w 5255 l5 (by decide +kernel)
    have v6 : Valid t6 x := by
      refine push_valid 38 t5 ⟨l5, false⟩ x v5 ?_
      change 0 ≤ evalLinear l5 x
      rw [e5]
      exact hpos 5255 (by decide)
    have e6 : evalLinear l6 x = signedMass w 4785 := eval_mask w 4785 l6 (by decide +kernel)
    have v7 : Valid t7 x := by
      refine push_valid 38 t6 ⟨l6, false⟩ x v6 ?_
      change 0 ≤ evalLinear l6 x
      rw [e6]
      exact hpos 4785 (by decide)
    exact solve7 x (fun j => hw.nonneg _) (weights_mass w hw) v7
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
