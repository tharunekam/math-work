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
def t112 := AffineClosure.negative t6 l6
def l112 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t113 := AffineClosure.positive t112 l112
def l113 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t114 := AffineClosure.positive t113 l113
def l114 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t115 := AffineClosure.positive t114 l114
def l115 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t116 := AffineClosure.positive t115 l115
def t117 := AffineClosure.negative t115 l115
def l117 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,1,1,1,-1]
def t118 := AffineClosure.positive t117 l117
def t119 := AffineClosure.negative t117 l117
def t120 := AffineClosure.negative t114 l114
def l120 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t121 := AffineClosure.positive t120 l120
def l121 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t122 := AffineClosure.positive t121 l121
def t123 := AffineClosure.negative t121 l121
def t124 := AffineClosure.negative t120 l120
def l124 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1]
def t125 := AffineClosure.positive t124 l124
def l125 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t126 := AffineClosure.positive t125 l125
def t127 := AffineClosure.negative t125 l125
def l127 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t128 := AffineClosure.positive t127 l127
def t129 := AffineClosure.negative t127 l127
def l129 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t130 := AffineClosure.positive t129 l129
def t131 := AffineClosure.negative t129 l129
def t132 := AffineClosure.negative t124 l124
def l132 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t133 := AffineClosure.positive t132 l132
def t134 := AffineClosure.negative t132 l132
def l134 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t135 := AffineClosure.positive t134 l134
def l135 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t136 := AffineClosure.positive t135 l135
def l136 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t137 := AffineClosure.positive t136 l136
def l137 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t138 := AffineClosure.positive t137 l137
def t139 := AffineClosure.negative t137 l137
def t140 := AffineClosure.negative t136 l136
def t141 := AffineClosure.negative t135 l135
def l141 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t142 := AffineClosure.positive t141 l141
def t143 := AffineClosure.negative t141 l141
def t144 := AffineClosure.negative t134 l134
def l144 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t145 := AffineClosure.positive t144 l144
def t146 := AffineClosure.negative t144 l144
def t147 := AffineClosure.negative t113 l113
def l147 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t148 := AffineClosure.positive t147 l147
def l148 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t149 := AffineClosure.positive t148 l148
def t150 := AffineClosure.negative t148 l148
def l150 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t151 := AffineClosure.positive t150 l150
def l151 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t152 := AffineClosure.positive t151 l151
def t153 := AffineClosure.negative t151 l151
def l153 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t154 := AffineClosure.positive t153 l153
def l154 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t155 := AffineClosure.positive t154 l154
def t156 := AffineClosure.negative t154 l154
def t157 := AffineClosure.negative t153 l153
def t158 := AffineClosure.negative t150 l150
def t159 := AffineClosure.negative t147 l147
def l159 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t160 := AffineClosure.positive t159 l159
def t161 := AffineClosure.negative t159 l159
def t162 := AffineClosure.negative t112 l112
def l162 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t163 := AffineClosure.positive t162 l162
def l163 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t164 := AffineClosure.positive t163 l163
def l164 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,-1,1,-1,-1,1,1]
def t165 := AffineClosure.positive t164 l164
def l165 : Linear 13 := ![-1,-1,1,1,1,1,1,1,-1,-1,-1,-1,1]
def t166 := AffineClosure.positive t165 l165
def t167 := AffineClosure.negative t165 l165
def t168 := AffineClosure.negative t164 l164
def t169 := AffineClosure.negative t163 l163
def t170 := AffineClosure.negative t162 l162
def l170 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t171 := AffineClosure.positive t170 l170
def l171 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t172 := AffineClosure.positive t171 l171
def l172 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,-1,1,-1,1,-1,-1]
def t173 := AffineClosure.positive t172 l172
def t174 := AffineClosure.negative t172 l172
def l174 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t175 := AffineClosure.positive t174 l174
def t176 := AffineClosure.negative t174 l174
def l176 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t177 := AffineClosure.positive t176 l176
def t178 := AffineClosure.negative t176 l176
def t179 := AffineClosure.negative t171 l171
def t180 := AffineClosure.negative t170 l170
def l180 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t181 := AffineClosure.positive t180 l180
def l181 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t182 := AffineClosure.positive t181 l181
def t183 := AffineClosure.negative t181 l181
def t184 := AffineClosure.negative t180 l180
end W113Vega13.C00

namespace W113Vega13.C00.N116
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t116.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x70654,0x110101000210,[.raw 2 0x35ddff7 10 0x1330201320209020006]⟩,⟨2,0x36570,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,17281,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0x29267,0x100100121100,[.raw 2 0x37df75f 27 0x12b020a34053205310530081d041902180217020e020d0a030f17]⟩,⟨2,0x1f55d,0x1020010101100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,2872,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1300209020606012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t116.length) := [(6509,0,0),(13083,0,1),(13216,0,2),(13275,0,3),(13111,0,4),(13261,0,5),(13240,0,6),(12949,0,7),(13529,0,8),(13730,0,9),(13629,0,10),(13183,0,11),(13048,0,12),(0x132418,0,53),(6633,1,1),(13321,1,2),(13276,1,3),(12619,1,4),(13145,1,5),(13857,1,6),(13107,1,7),(13676,1,8),(13222,1,9),(13157,1,10),(13703,1,11),(13264,1,12),(6584,2,2),(13249,2,3),(13524,2,4),(13277,2,5),(13241,2,6),(13517,2,7),(13189,2,8),(12839,2,9),(13263,2,10),(12792,2,11),(13106,2,12),(0x2730a2,3,3),(13272,3,4),(13229,3,5),(13223,3,6),(13245,3,7),(13229,3,8),(13251,3,9),(13245,3,10),(0x5ebc74,3,11),(13228,3,12),(0x83f80,3,13),(0x13e9ae,3,29),(0x48d391,3,34),(0xbdc97,3,35),(0x1cfe16,3,48),(6123,4,4),(14284,4,5),(13301,4,6),(12801,4,7),(13446,4,8),(13377,4,9),(13005,4,10),(13348,4,11),(13763,4,12),(6486,5,5),(12733,5,6),(13812,5,7),(12949,5,8),(13038,5,9),(12775,5,10),(12850,5,11),(13508,5,12),(7076,6,6),(13325,6,7),(12926,6,8),(12899,6,9),(12474,6,10),(14416,6,11),(13500,6,12),(0x1d951,6,39),(52617,6,40),(0x673163,6,53),(6503,7,7),(13150,7,8),(13372,7,9),(13035,7,10),(13390,7,11),(13536,7,12),(0x16376a,7,29),(6404,8,8),(13427,8,9),(13646,8,10),(13405,8,11),(13011,8,12),(6626,9,9),(14054,9,10),(12681,9,11),(12710,9,12),(0xa77411,9,34),(55271,9,40),(0x18b80a,9,47),(0x5c1db2,9,53),(7063,10,10),(13132,10,11),(12929,10,12),(6810,11,11),(12790,11,12),(0x5e871,11,25),(0x53606,11,48),(6581,12,12),(0x15465f,12,45),(0x2f45c,13,25),(0x37a05,13,45),(22790,14,18),(0x4caf8,14,34),(0x30c15,14,53),(67317,18,18),(0x37ec5,18,24),(0x30ca7,18,25),(20098,18,31),(2579,18,39),(88568,18,45),(0xb4871,18,50),(0x4eb75,18,51),(9422,23,40),(34947,23,43),(0x768ac,23,52),(0x1cb8c,24,43),(0x4338d,25,29),(0x56543,25,34),(0x165e6a,25,35),(0x30b48,25,47),(0x40ba8,25,48),(0xb04d2,25,52),(0x19780,28,29),(32928,29,30),(17570,29,31),(0x1b74a5,29,35),(15692,29,40),(0xb1c2e,29,43),(0x522e8,29,45),(25005,29,53),(0x1aa8f,31,52),(0x4e4ea5,34,45),(0xfbea4,34,48),(0x50e7fc,34,50),(0x210a2,35,39),(0x38a3b5,35,44),(0x1aac4,35,48),(0x18d15e,35,52),(0x15c09a,35,53),(5278,39,47),(19832,39,50),(9101,40,45),(19874,40,49),(65178,40,51),(35665,43,47),(0x61682,43,48),(0x746a0,43,50),(0xe467c,43,51),(0x13cbde,43,52),(0x78fb8,45,47),(0x37342,45,48),(0xd62be,45,52),(0xa847b,45,53),(0x2c8cc,48,48),(0x38aa7,50,51),(0x3413da,50,53),(0x162861,51,51),(0x1a3a4,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(710,![10,10,22,0,12,-25,-36,-4,-24,31,-19,40,31]),(2234,![40,-6,-10,0,-16,1,-7,12,3,-20,-3,3,11]),(624,![10,-12,2,0,-1,1,-40,-5,7,22,32,-27,-9]),(0x2d1a8,![1,3,0,0,-1,2,0,-1,-4,-1,1,0,-1]),(268,![6,26,0,0,-7,23,-3,-13,-40,-9,15,2,-9]),(514,![8,14,-13,0,40,-25,-4,20,-10,-14,2,-12,-13]),(1617,![17,25,-14,0,-22,-40,22,-16,19,18,34,34,-29])]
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
theorem conclusion : AffineWireTree.Solves t116 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N116

namespace W113Vega13.C00.N118
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t118.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,47968,0x110102001110,[.raw 2 0x35dff57 8 0x131020135020704]⟩,⟨2,0x1e498,0x110102000110,[.raw 2 0x35dffd7 10 0x1330201350207020306]⟩,⟨2,0x3b2d2,0x110110201110,[.raw 2 0x35d7f57 19 0x53605321422021f041e021d0210140f013502]⟩,⟨2,0x22b91,0x1020010101100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,56272,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013502]⟩,⟨2,92520,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0x28356,0x100100121100,[.raw 2 0x37df75f 25 0x12b0205350a3405310530021f061d04190418040d0a030f15]⟩,⟨2,13120,0x110110200110,[.raw 2 0x35d7fd7 12 0x13302220207060135020304]⟩,⟨2,87193,0x1001012110001,[.raw 2 0x1f775fd 8 0x135020704013102]⟩,⟨2,29566,0x1001012111001,[.raw 2 0x1f7757d 10 0x1350207020306013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t118.length) := [(15224,0,0),(30279,0,1),(29713,0,2),(29496,0,3),(30238,0,4),(28692,0,5),(28515,0,6),(29392,0,7),(29021,0,8),(28742,0,9),(29325,0,10),(30182,0,11),(29769,0,12),(14718,1,1),(29789,1,2),(29386,1,3),(29163,1,4),(29296,1,5),(29254,1,6),(29384,1,7),(29762,1,8),(29487,1,9),(29180,1,10),(28937,1,11),(29033,1,12),(0x3697dc,1,50),(0x157f18,1,52),(14709,2,2),(29436,2,3),(29866,2,4),(29226,2,5),(29201,2,6),(29433,2,7),(29228,2,8),(29235,2,9),(29449,2,10),(29799,2,11),(29700,2,12),(14749,3,3),(29471,3,4),(29479,3,5),(29453,3,6),(29476,3,7),(29481,3,8),(29445,3,9),(29466,3,10),(0x268fbc,3,11),(29479,3,12),(0x16d6ed,3,13),(0x23eea,3,30),(43026,3,38),(3160,3,40),(0x2fe039,3,45),(0xe9aa1,3,51),(14400,4,4),(29414,4,5),(29390,4,6),(29437,4,7),(29974,4,8),(29603,4,9),(29207,4,10),(28634,4,11),(28838,4,12),(14884,5,5),(29847,5,6),(29527,5,7),(29395,5,8),(29649,5,9),(29666,5,10),(29597,5,11),(29600,5,12),(14982,6,6),(29528,6,7),(29405,6,8),(29727,6,9),(29684,6,10),(29559,6,11),(29615,6,12),(14739,7,7),(29495,7,8),(29508,7,9),(29500,7,10),(29433,7,11),(29443,7,12),(14531,8,8),(29284,8,9),(29664,8,10),(30148,8,11),(29934,8,12),(14774,9,9),(29669,9,10),(29784,9,11),(29717,9,12),(0x2bb7a,9,39),(0x2c5fbc,9,43),(14736,10,10),(29186,10,11),(29307,10,12),(14212,11,11),(28740,11,12),(0x98c23,11,25),(0x3cdf49,11,48),(0x10b215,11,49),(0x39769e,11,54),(14490,12,12),(0x114de7,12,43),(0x3d574,13,43),(40411,13,54),(0x243d3,14,34),(0x7d7bf,14,36),(0x2546f,16,52),(57806,16,54),(0x7581b,22,54),(0xc3b89,23,52),(46977,24,24),(26511,24,45),(33336,24,52),(0x5f10f,24,53),(61806,25,29),(0x1bd87,25,52),(0x35c0a,29,29),(0x186c1,29,30),(77485,29,31),(0x7d7d9,29,36),(0x75457,29,43),(0x401e1,29,45),(47065,29,46),(0x20f2c,29,50),(0x4433e,29,52),(0xb7fb7,29,54),(0x627f4,30,52),(0x3edad,30,54),(0x7c58f,32,54),(0x2968a,33,54),(0x5e046,34,35),(0x4ec0e,34,45),(0xc12eb,34,48),(0x2fd587,34,50),(0x214ea6,35,48),(0xb7b9f,35,51),(0x1e6a7,36,45),(0x1061ed,36,52),(0x37309c,36,53),(91297,39,43),(9323,39,45),(12433,39,49),(1960,39,50),(1303,39,52),(8195,40,45),(57,40,52),(9838,41,54),(0x1cb016,43,43),(0x79735,43,44),(0x8df7a,43,48),(0x1c5cc8,43,49),(0xbb3b7,43,51),(46384,43,52),(0xdfa05,43,53),(0x219c47,44,45),(0x8b524,45,45),(0x1f80f,46,52),(0x68b61,48,48),(0x1cb527,48,51),(0x1e8926,48,54),(0xa2c9e,49,50),(0xfad5d,49,51),(0x98f58,50,52),(0x36110,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x196b8,![0,2,-1,0,1,2,0,2,-2,-1,1,-1,-4]),(304,![23,-21,12,0,-32,6,6,-1,25,13,-10,-40,-27]),(335,![40,15,12,0,9,-20,-25,-3,-2,-15,-9,3,-3])]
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
theorem conclusion : AffineWireTree.Solves t118 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N118

namespace W113Vega13.C00.N119
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t119.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x21174,0x110110201110,[.raw 2 0x35d7f57 10 0x1310222020706013502]⟩,⟨2,0x39e05,0x110102001110,[.raw 2 0x35dff57 8 0x131020135020704]⟩,⟨2,0x1ce8e,0x110101020011,[.raw 2 0x35ddff5 17 0x5360532021f061d02100a0b0132020904]⟩,⟨2,0x23453,0x1001010121100,[.raw 2 0x1f7775f 17 0x13202090405360532021f061d02100a0b]⟩,⟨2,16400,0x100100121100,[.raw 2 0x37df75f 25 0x12b0205350a3405310530021f061d04190418040d0a030f15]⟩,⟨2,0x29ad7,0x110110200110,[.raw 2 0x35d7fd7 12 0x13302220207060135020304]⟩,⟨2,0x1b3d8,0x100100111200,[.raw 2 0x37df57f 25 0x12b020535053405310530021f021d02190218020e0a090a15]⟩,⟨2,42632,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,23198,0x101101111200,[.raw 2 0x375d57f 10 0x12b0209020606013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t119.length) := [(7968,0,0),(15943,0,1),(16470,0,2),(16175,0,3),(16297,0,4),(15950,0,5),(15877,0,6),(16495,0,7),(16270,0,8),(16551,0,9),(15650,0,10),(16515,0,11),(16434,0,12),(7848,1,1),(16352,1,2),(16173,1,3),(16306,1,4),(16166,1,5),(16094,1,6),(16143,1,7),(16409,1,8),(16588,1,9),(15941,1,10),(0xeb719,1,11),(15898,1,12),(0x18a51e,1,51),(0x3f8c18,1,52),(8139,2,2),(16125,2,3),(16004,2,4),(16410,2,5),(15974,2,6),(16009,2,7),(16040,2,8),(15837,2,9),(15841,2,10),(15733,2,11),(15994,2,12),(8085,3,3),(16153,3,4),(16137,3,5),(16082,3,6),(16131,3,7),(16049,3,8),(16102,3,9),(16060,3,10),(0x5d4ce0,3,11),(16154,3,12),(0xb6aab,3,13),(0x33e6f,3,35),(25750,3,40),(0x16ed40,3,43),(0x431dc9,3,45),(0x357ae6,3,51),(0x2d3f73,3,52),(0xaecb8,3,54),(7929,4,4),(16359,4,5),(16275,4,6),(15701,4,7),(16219,4,8),(15620,4,9),(16607,4,10),(15720,4,11),(15752,4,12),(8044,5,5),(15903,5,6),(16978,5,7),(15804,5,8),(16843,5,9),(15463,5,10),(16690,5,11),(16077,5,12),(8142,6,6),(16466,6,7),(16005,6,8),(16458,6,9),(16319,6,10),(16677,6,11),(16267,6,12),(8576,7,7),(15571,7,8),(16212,7,9),(15464,7,10),(16242,7,11),(15599,7,12),(0x396de,7,52),(8095,8,8),(15657,8,9),(16558,8,10),(16058,8,11),(16600,8,12),(7710,9,9),(16503,9,10),(15853,9,11),(15569,9,12),(0x5d259c,9,36),(0x54854,9,39),(0x487a13,9,45),(8531,10,10),(16194,10,11),(16023,10,12),(7912,11,11),(15763,11,12),(0x1ac85,11,20),(0xd994b,11,34),(0x86b930,11,36),(0xeb629,11,43),(0x2c55b0,11,48),(0x169149,11,49),(8515,12,12),(42026,13,29),(0x9b725,13,34),(0x3b9a7,13,45),(34553,14,29),(0x285cf,14,34),(32279,14,39),(3815,15,43),(0x50ac9,16,29),(0x18b61,16,49),(0xcf1f1,16,51),(0x5967a,22,43),(0x35f2b,24,43),(0xae0db,24,52),(0x25112,24,53),(0x67356,24,54),(0xad451,25,52),(0x7ebf5,28,43),(0x1a4e4,29,30),(21516,29,31),(0x4a3f6,29,37),(15684,29,38),(10876,29,42),(0x4f4bb,29,45),(0x33004,29,49),(0x54891,29,51),(31358,29,52),(5981,30,43),(0x2ea65,31,52),(0x33d3c,34,48),(0x4a592,34,51),(0x1b10a,35,39),(0x2cc0b,35,45),(0x454a71,35,48),(0x5a6801,36,52),(0xd294c,36,53),(39753,38,43),(42659,39,43),(42632,39,45),(15107,39,48),(0x1f741,39,50),(93455,39,52),(15909,39,53),(0xb86f1,43,43),(0x9e145,43,45),(0x2dc9f,43,52),(0x135de8,44,45),(0x2330cf,45,48),(0xdb9f3,45,49),(0x61540,45,50),(0x1e36d0,45,52),(0x46344,45,53),(0xaaa4c,48,51),(0x53feb,49,49),(0x3bad8,49,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(959,![1,23,1,0,0,20,-1,23,-30,2,3,6,-40]),(859,![3,24,33,0,15,-8,-40,-16,-3,-5,-15,-14,3]),(809,![7,-13,11,0,-8,11,-3,30,-3,11,-40,8,16]),(2618,![9,-40,-15,0,-18,10,27,-13,31,-1,-5,-24,4]),(428,![17,27,-16,0,-18,27,12,-12,-21,-40,29,-19,-31]),(1326,![18,-10,-30,0,-3,10,-16,28,-13,40,29,-10,0])]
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
theorem conclusion : AffineWireTree.Solves t119 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N119

namespace W113Vega13.C00.N122
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t122.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x22b7155582207ca6,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0x2d52dc1eccac39b4,0x110101000210,[.raw 2 0x35ddff7 10 0x1330201320209020006]⟩,⟨2,0xdc20283b2551498,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3501293c240a210c1d550b0132020904]⟩,⟨2,0x144dc6f1e65fe97e,0x1000110121100,[.raw 2 0x1fd775f 19 0x1e32192c01290a240a1f0c183c0d0135020904]⟩,⟨2,0x2646052066ceb06,0x1001110121100,[.raw 2 0x1f5775f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x2a32828d2512f98,0x111011020011,[.raw 2 0x3575ff5 10 0x1350209020706012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t122.length) := [(0x48b8ae7277146858,3,11),(0x53237bd7bb88abc8,3,13),(0x1b6f765e826ba3a0,3,16),(0x26bcd1a6eddb4e8c,3,18),(0x14590e79383f39a64,3,34),(0x1923e9d2e1d2bed7c,3,48),(0x884f6f0fc1a230f6,3,53),(0x292bcadc71ba212a,6,39),(0xfb83a1b37a78c374,6,54),(0x417bfe5f689a7238,9,18),(0x14dd64683feb5750,9,25),(0x1c4cb925454283aa8,9,34),(0xc1092bc730caff6,9,39),(0x1c9eb8e9573a02,9,47),(0x1eccd55ea5eb1248e,9,52),(0x20feff9f5ff66fbc0,9,54),(0x78724d3c24a89d44,11,18),(0x194bee35581ddfb4e,11,50),(0x229780e4aac3ef82,12,52),(0x93d603176d80a308,14,34),(0x33303c92c9ddb20a,14,48),(0x161b8a2d97a3b224,14,54),(0x6378ba8c6d7512b0,16,35),(0xe57c5f654511e92,18,48),(0x773006d72e8ff26,18,50),(0x1f74da8596328c70,18,53),(0x85d232a93d9f7a6,19,50),(0x883ce4308c402494,20,35),(0x26fcbb68e639bc0e,20,45),(0x27eba50e4284aae,22,53),(0x19f4ddd5d00b56c,23,40),(0xf36db78838e68b4,24,24),(0x304ac207af345618,24,43),(0x5835994a63f9a464,25,35),(0x99a0e2dfbcb7e6,25,38),(0x138b2f8d3b3d0248,25,43),(0x2b42da7a8dedde06,25,45),(0xcca2e8628cc44cc,25,46),(0x9edf3ec3a33faa6,25,47),(0x3cdda1c49fd92bc6,25,48),(0x33b098eca9e38b28,25,53),(0x1349a1abfb9270e8,26,53),(0x3012fa1bfa4b608,27,40),(0x11903a58814d63bc,27,47),(0xf861e8d400daa8,28,29),(0x2c3b7ea4ebfc7dd2,28,53),(0x58b52fa1c851e454,29,35),(0x2a781a24125e130,29,51),(0x1fbe15750eef150c,30,53),(0x1467ae8e0acf3e48,31,53),(0x2db6fd159f554d8,32,54),(0xb5d61459f3e638e8,34,35),(0x6077f05b762d031c,34,45),(0x8e478506b06c522,35,40),(0xb391b5c1faa008c2,35,44),(0xe58fc0708c02a2aa,35,48),(0x4a78a8de244645e2,35,53),(0x167b437544a0f2952,35,54),(0x34d89782c9ea6,39,45),(0xc33ce6c5f4e5244,39,50),(0xe5bc5ee1fe1847a,39,52),(0x2595175eecc7cd2,39,53),(0x4992ca4ce450591,40,45),(0x3cc911abff64821,40,46),(0x71b3b724f98b80d,40,51),(0x3a4af398389235d,40,52),(0x20d8e03fcd6e4db2,43,50),(0x4ff25f54c99b9744,44,45),(0x5209d22ea4c1f3bc,44,52),(0x4db68a8f273d2d69,45,47),(0x9d3381eb75963b98,45,48),(0xea88f1bf791110ef,45,54),(0x3ac7f2ce5cfe1a67,46,46),(0x25b7a16e2905c3f3,46,51),(0x1f2b1bf35a314693,46,54),(0x22b1bc5a768789f1,47,50),(0x435d54c1bc403765,48,48),(0x7f0bf92d7599cde9,48,50),(0xf0d8b933744649f4,48,52),(0x5043a23cc6a63603,49,54),(0x43e041524c989a46,50,50),(0xa54d2d722b00c69e,50,52),(0xaf5d28c3622c6c2,50,54),(0xd55ea5fc1ad6d283,51,51),(0xf253bf7bdee1166b,52,53),(0x44f9d52f0744e65d,53,53)]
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
theorem conclusion : AffineWireTree.Solves t122 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N122

namespace W113Vega13.C00.N123
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t123.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x201cd8262a40c8a0,0x110110201110,[.raw 2 0x35d7f57 10 0x1310222020706013602]⟩,⟨2,0x524f01358cdcbbe4,0x110102000110,[.raw 2 0x35dffd7 10 0x1330201360207020306]⟩,⟨2,0x1927d93fdb30c9d0,0x110102001110,[.raw 2 0x35dff57 8 0x131020136020704]⟩,⟨2,0x33debf467830b5d4,0x1000110121100,[.raw 2 0x1fd775f 19 0x1e32192c01290a240a1f0c183c0d0135020904]⟩,⟨2,0x18b63cbdc7238314,0x1001110121100,[.raw 2 0x1f5775f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x3b04ea46ea5e3b74,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0x76705d76b1e4fcc,0x1021110101100,[.raw 2 0x1f5775f 27 0x32361930192e322d0128032701260a1d14180a1614147d17013502]⟩,⟨2,0xb7c31bc9c546f48,0x110110200110,[.raw 2 0x35d7fd7 12 0x13302220207060136020304]⟩,⟨2,0x141045d778cf6e8,0x101101111200,[.raw 2 0x375d57f 10 0x12b0209020606013002]⟩,⟨2,0x38fd01bdd3a0774c,0x120001010011,[.raw 2 0x37fddf5 27 0x1350232361930192e322d0128032701260a1d14180a1614147d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t123.length) := [(0xe5c17d0a3407a478,3,13),(0x75b30fe2ef5e0528,3,16),(0x3bcb8fee38e774b8,3,18),(0xab5394a6016a028,3,39),(0x10a283a698097d04,3,40),(0x33c2506eb2959ae0,9,16),(0x13832c15f2be727c0,9,36),(0x25a957fd0acf76f4,9,40),(0x3c21021ab3fceaf18,9,52),(0x3a957830f5e05498,11,11),(0xb7547249bb20ed14,13,43),(0x9b47ad59f08739a0,13,53),(0x2bbc520445270898,14,16),(0x11b565c020d60ab8,14,39),(0x96c2f9fb19f002a4,14,43),(0xe7c6da26de192b78,14,48),(0x10cf0c1e68773ce8,14,52),(0x289806cb5e449058,15,45),(0x1898fb8feeaabe980,16,35),(0x737235f3a1634f9c,16,43),(0x7c07dbf3a5d222a8,16,49),(0x35fe6b94a38f0818,17,43),(0xccd70c40c2f9e8,18,48),(0x2e0d9e1b4ae86af4,18,50),(0x1b384692e85bd460,18,53),(0x1d3f901954b1204c0,20,35),(0xc82eacc444b53dd8,20,45),(0x633ef925b9410da0,20,51),(0x319b89147bc3270,23,39),(0x14fa0f51ebb4af7c,23,45),(0xe46e6d6e4d2e77c,24,39),(0x753c5fdfedb414d0,24,43),(0x31513dcc1c04e2e8,24,51),(0x7975010227b9dd4,24,54),(0x5566062189243468,25,35),(0xc2ee7d7a07188b4,25,39),(0x4342a738c910b94,25,40),(0xe2ea0af173f8b988,25,50),(0x52ea9068a287db0,25,53),(0x6c538d4e0fe60668,26,43),(0xb6ff0d46b50b41e4,26,48),(0x2e8aa80d3bff88a0,26,53),(0x44c0e83661fe4e78,27,34),(0x5a0b53444fb558,28,53),(0x8626814c0e72c170,29,35),(0x3e210765a3115c8,29,39),(0x19f75230606a5aec,29,43),(0x165b2e8a6180a6d4,30,46),(0x32ac1630dae0a94,31,39),(0xaaf97211644ca572,31,45),(0x110998a5a0fd57fc,31,48),(0xbe7d2e8510d598a0,31,53),(0x277833bd7080420,33,39),(0xe4a51fde16e96bc,35,40),(0x3c2cc9f3dfc9774,35,41),(0x24970973185ed2a1a,36,45),(0xa1d719b4d368cc28,36,50),(0x4cf88f00ebff50a30,36,54),(0x4be22bf8669765e,38,45),(0x5b7591d753fe1c2,39,48),(0x1601bb93d0cec098,39,49),(0x131fdb54d295358c,39,52),(0xb4db8ccd8df9aba,39,53),(0x123730d48c3a5c2,39,54),(0x5b85a5c43fbc22,40,45),(0x3eacb6c63546616,40,54),(0xa48fcce91bd03e9,41,45),(0xc0ab2bf5c2f12c82,43,43),(0x1c1cd85062a8d93f2,43,49),(0x11271debc37bd0612,43,51),(0xc557285323179498,43,52),(0x1a1d04659fd1495bd,44,45),(0x21beda551b37fc46,45,46),(0x99f56d17dab07e0,45,47),(0x1457b75bee7d18282,46,51),(0xa18258d3711f2716,47,51),(0x73a4cfb32b89d0c,48,48),(0x220ddf2a54d3796c4,48,52),(0x861c536c917a15f4,50,50),(0x1e2e7b98bc1ad79d8,52,53),(0x2050afc7c5facea9c,52,54),(0xb61eb28d870c60ba,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t123 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N123

namespace W113Vega13.C00.N126
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t126.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1356d681,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12f0201370209020606]⟩,⟨2,0x9132351,0x110101000210,[.raw 2 0x35ddff7 10 0x1330201320209020006]⟩,⟨2,0x9fea15d,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0x2988291,0x111011001211,[.raw 2 0x3575f75 10 0x1370209020606012f02]⟩,⟨2,0x9cd080a,0x10210101100,[.raw 2 0x3df775f 10 0x1360203040134020c04]⟩,⟨2,0x6867907,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13602030401340223020c06]⟩,⟨2,0x2462b2f,0x111101020011,[.raw 2 0x355dff5 22 0x12a01290128012701261421461d141a01af11013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t126.length) := [(0x4fd34,0,0),(0xa01c2,0,1),(0xa0310,0,2),(0xa02a4,0,3),(0x9f7ed,0,4),(0xa023c,0,5),(0x9f8f0,0,6),(0x9ff61,0,7),(0x9fb5a,0,8),(0xa07a0,0,9),(0xa051e,0,10),(0x9ffe9,0,11),(0x9fbe8,0,12),(0x5f3a5846,0,34),(0x4fad9,1,1),(0x9fb4c,1,2),(0xa00b8,1,3),(0xa048f,1,4),(0xa02e6,1,5),(0x9fbde,1,6),(0xa0023,1,7),(0xa0318,1,8),(0x9fb72,1,9),(0x9ff0a,1,10),(0x9fce7,1,11),(0x9fc2a,1,12),(0x4fd72,2,2),(0x9fc82,2,3),(0xa04cf,2,4),(0x9fcd1,2,5),(0xa0308,2,6),(0x9fee3,2,7),(0xa02db,2,8),(0x9f839,2,9),(0x9fc74,2,10),(0x9fe79,2,11),(0x9ff80,2,12),(0x4fc62,3,3),(0x9ffc4,3,4),(0x9fa5a,3,5),(0xa039a,3,6),(0x9ff0b,3,7),(0xa00d0,3,8),(0x9fb61,3,9),(0xa00a6,3,10),(0xa0017,3,11),(0x9fcfe,3,12),(0x1d13f7a2,3,13),(0xb11c295,3,14),(0x3e836f4,3,18),(0x1c6f360,3,43),(0x69103e62,3,45),(0x5c258f34,3,51),(0x6c429753,3,55),(0x4fd5d,4,4),(0x9fea5,4,5),(0x9fbe5,4,6),(0xa00b4,4,7),(0x9fc47,4,8),(0xa0817,4,9),(0xa001d,4,10),(0x9f94e,4,11),(0xa01e7,4,12),(0x4fea4,5,5),(0x9ff81,5,6),(0xa0092,5,7),(0x9fae9,5,8),(0xa019f,5,9),(0xa02f6,5,10),(0x9fe87,5,11),(0x9fc77,5,12),(0x4ff97,6,6),(0xa0043,6,7),(0xa025d,6,8),(0x9fe06,6,9),(0x9fe80,6,10),(0x9fe95,6,11),(0xa005c,6,12),(0x8c47bb8,6,25),(0xc0bd2ac7,6,34),(0x7bbb37b7,6,36),(0x951d66c,6,39),(0x4feb8,7,7),(0x9fd24,7,8),(0x9fd73,7,9),(0x9fa3b,7,10),(0xa00a2,7,11),(0xa01af,7,12),(0x4ff27,8,8),(0x9fcf6,8,9),(0x9fe64,8,10),(0xa01f3,8,11),(0xa0295,8,12),(0x4fca1,9,9),(0x9fd57,9,10),(0xa007a,9,11),(0x9fc58,9,12),(0x9c27427,9,25),(0xd63f081f,9,34),(0xfd3a6e85,9,36),(0x4fc14,10,10),(0xa0515,10,11),(0xa00dc,10,12),(0x500bd,11,11),(0x9f9ff,11,12),(0x4ff24,12,12),(0x9ad384,14,48),(0x311ea96,16,47),(0x1bfc51b7,18,48),(0xabbbf75,18,52),(0x1ba39433,18,55),(0x73e88fa,25,35),(0xc5ed2b7,25,45),(0x2ce1ee7,25,46),(0x1eac431,25,47),(0xa7e3d38,25,48),(0xa57a6a,25,51),(0x13b6c501,29,35),(0x922f743,29,43),(0x2ec26e62,29,44),(0x12f9ffa,29,47),(0x181ef783,29,48),(0x20ead52c,29,52),(0x1a5d5506,29,54),(0x2c4a4c63,34,45),(0xa983e6f,34,46),(0x1565488ef,34,50),(0xae78fd9d,34,52),(0x14358754c,35,36),(0xe92b214,35,39),(0x2ec883d,35,40),(0x8964bf9d,35,48),(0xd4b0c5bf,35,52),(0x1acb8153,35,55),(0x67762757,36,46),(0x2f9df98e,36,52),(0x483c2a4,39,45),(0x308040e,39,46),(0x1a244fc,39,50),(0xa9fc28,39,51),(0x25c5bb7,39,52),(0x84f681,40,43),(0xe57a61,40,44),(0x572400,40,46),(0xd3e43b,40,49),(0x9d63b9,40,51),(0x318a8a0,40,52),(0x13bacce,40,55),(0x2b9be978,44,50),(0x3b20154,44,52),(0xa1b9cee,44,55),(0x1f72cb5e,45,48),(0x35b527d2,47,50),(0x1bf45305,48,48),(0x254338f5,48,51),(0x2f3725b4,48,52),(0x182c1501,48,54),(0x73f68fe0,48,55),(0x41157f6a,49,52),(0x1c6e17b1,49,55),(0x86bc917,50,54),(0x3a8a03c9,51,52),(0x4901161,51,53),(0x699e6e56,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6c20f,![1,5,15,0,-40,7,-11,4,16,32,-11,2,4]),(0xe8ca5,![28,-40,-26,0,26,-6,-2,14,9,-31,22,-7,-10]),(0x7358c,![29,6,-14,0,-40,5,-2,3,-6,18,29,33,-31]),(0x921bd,![24,4,-18,0,28,38,-34,0,-40,31,-15,-15,-1]),(0xace80,![10,40,7,0,-17,-4,18,-21,-26,6,-39,28,40]),(0xc173d,![34,-25,-26,0,39,24,-5,-13,10,-21,-40,2,5]),(0x67a7b,![6,1,-12,-4,7,-4,27,40,-34,-21,3,-29,15]),(0xff371,![1,12,3,3,40,6,-1,-22,-34,-30,-29,15,23]),(0x271c0,![36,-13,-17,6,25,1,-40,-24,8,-1,28,1,-17]),(0x1a3f88,![35,31,-20,9,-12,1,4,12,-40,39,-1,0,8]),(0x4998e,![24,14,-17,-40,5,-30,32,1,8,-22,8,7,-11])]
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
theorem conclusion : AffineWireTree.Solves t126 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N126

namespace W113Vega13.C00.N128
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t128.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3c3aafdc0efc9666068,0x10210100100,[.raw 2 0x3df77df 10 0x136020134020c020306]⟩,⟨2,0x6d548279f1fd4432950,0x10210101100,[.raw 2 0x3df775f 10 0x1360203040134020c04]⟩,⟨2,0x25d962ff21d4de84158,0x2101101111000,[.raw 2 0x375d57f 10 0x137020b020306013002]⟩,⟨2,0x99e0def4861013db6a8,0x10110200100,[.raw 2 0x3dd7fdf 12 0x1360201340223020c020308]⟩,⟨2,0x3a3d035b5763f05d210,0x110110200100,[.raw 2 0x35d7fdf 16 0x136020b04013701340130022304030a]⟩,⟨2,0xd7b4668e00471097d0,0x110110201100,[.raw 2 0x35d7f5f 18 0x136020b020306013701340130022302030a]⟩,⟨2,0x224a8725f1130836a8,0x2001101110000,[.raw 2 0x3f5d5ff 10 0x137020130020b020306]⟩,⟨2,0x291ac89a2d4529ee650,0x2101101110000,[.raw 2 0x375d5ff 10 0x137020b040130020304]⟩,⟨2,0x2ff037c047746888cc0,0x121101110000,[.raw 2 0x375d5ff 33 0x1963701963601962b0129052806270d2604d82301f01d0a1c04f1150130020304]⟩,⟨2,0x1e2d71c6fcce7805178,0x101101110002,[.raw 2 0x375d5ff 14 0x1370134012d0223080130020304]⟩,⟨2,0x9eb654201004304d900,0x100100121100,[.raw 2 0x37df75f 25 0x12b020538053705360a30021d0219060d0a090a061e030f15]⟩,⟨2,0x565d34eb1778779d640,0x110101000210,[.raw 2 0x35ddff7 31 0x1330228380a320a300a2d01280a230a1a041904120c0e020d28090a032d1b]⟩,⟨2,0x1b828525f89ee5a2fb0,0x110101001210,[.raw 2 0x35ddf77 18 0x131020137013401320130012d022302090e]⟩,⟨2,0x8ba4c19da2adee4a00,0x2110010000111,[.raw 2 0x35f7fd5 10 0x130020b040137020304]⟩,⟨2,0x167003b8bac6d0b7360,0x2110010001111,[.raw 2 0x35f7f55 10 0x130020b020306013702]⟩,⟨2,0x16ca0b14385f4cd79b8,0x1010010001112,[.raw 2 0x1df7f57 14 0x13002030401370134012d022308]⟩,⟨2,0xb7395095889084bf08,0x1110010000211,[.raw 2 0x15f7ff5 12 0x130020b0401380209020606]⟩,⟨2,0xcb51415e28e45fdbf28,0x200111100,[.raw 2 0x3fff55f 32 0x1380202c53403903006290d2810273c1f1e1d1e181e143c121e0e1e0d04a619]⟩,⟨2,0xe63f4841639490fba8,0x1001210111001,[.raw 2 0x1f7757d 29 0x23381e353c34373004282822061a0a190818021402105a035a19013302]⟩,⟨2,0x29af75c41aff4862be0,0x1101201010011,[.raw 2 0x177ddf5 10 0x134020c040136020304]⟩,⟨2,0x2520f81cb3d6d27c990,0x101101010012,[.raw 2 0x375ddf7 14 0x1340201370130012d022302030a]⟩,⟨2,0x1750be81a7a3b108df0,0x101101011012,[.raw 2 0x375dd77 14 0x13402030401370130012d022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t128.length) := [(0xdc79d7df23be3f2e818,3,40),(0x216f5bfe18998c39430,3,41),(0x9a8a40fc8c57a0841a2,6,39),(0x424977b7f86c940690,9,40),(0x7cd8317dcb120f374b0,13,29),(0x1bc402cb45e1864aa82,13,39),(0x1d4e7c2ee6053cdc850,13,40),(0xd65a8d6b9ba4f7a9c60,13,45),(0x628eaa111f076cc6c20,14,16),(0x139bbd9d5a6a847c378,14,39),(0x912d403852c3b5458,14,40),(0x85d9e8e06122affa968,14,45),(0x3300c37ac21f58eddb8,14,48),(0xa6fbe29ea23529c0678,15,48),(0x28cd0a219eda1b9eec0,16,18),(0x7b1010328135cf762b0,16,43),(0x5ebf80d6ab28b117930,16,48),(0xb6d5e33b0fd80c80d78,16,49),(0x971c56addf2a85db758,16,50),(0x920edde5726a415bcc0,18,18),(0x8cac82efe31febd41d0,18,36),(0xef6d54c0f9375cb7e8,18,39),(0x2af1b975dccd05c0a80,18,43),(0x159d162b3a4daee174c0,18,47),(0x2a130bc4aa8c0e483f58,18,48),(0x2de25ca1f605ed71a28,18,51),(0x5573846547d30294c2d8,18,52),(0x15a646decf507e808818,19,56),(0x5634bd4d88b29023cd8,20,56),(0x646ff871dc63f6c268,21,52),(0xb08c7796f956b4c8398,22,52),(0x229e42dc5c66fe6d13b0,22,53),(0x2dfb754e70b1a42a310,23,29),(0xf42018e06ea9310f468,23,56),(0x630fb6c9d9b9160400,24,29),(0x3fa196fccf88cfc058e0,24,35),(0x83d7a03c2791544ce10,25,25),(0xc1bd38453ebf06e8a20,25,29),(0x37f0aaf268d49e88adf0,25,35),(0x4a33d227665b596116,25,39),(0x6be10d5787df56c5f20,29,29),(0xa3911cc6c17c7a85e0,29,38),(0x431f503cece1391508,29,39),(0x1d6c498c2fd49132fd08,29,48),(0xe400914bbbee89a2058,29,54),(0x6bf7ecce4fbc365b750,29,55),(0x12d4fa7673df403cacd0,31,35),(0x7fb1fb6addf1f8cf5c,32,39),(0x2151337c2f58eb7371d0,32,45),(0x2ed1529af1bc228c8e40,32,52),(0x12f229b582881dff9d10,32,56),(0x123630af7bef7e4b732,35,39),(0x309acafdbc4418d3ebe8,35,45),(0x14a84da4debb7bac50,38,40),(0x28dcd551e876c3760bc,38,56),(0x36af2bd47de195509,39,40),(0x1c0db552cd4e727b551,39,51),(0x1a2d866df5e4e479568,39,52),(0x16729574511934acdec,39,55),(0x6cf147895d053f06376,39,56),(0x1adc2c751e8c4ee5bb4,40,49),(0x2b156fbf8800df8a3e0,40,50),(0x4184997e652d2eaf5c0,40,54),(0x208dca5e60a323356e4,40,55),(0xa40691a19686c70128,41,56),(0x3bc2109bee47b271ee8,44,44),(0xa0a41740795481dd04,44,47),(0xda9393d9eed85dde2b4,51,51),(0x2642b9a1edc27f17cb38,54,54),(0xb52ee77c6469dd81738,55,55)]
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
theorem conclusion : AffineWireTree.Solves t128 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N128

namespace W113Vega13.C00.N130
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t130.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0xbbc7ba388c3e1ff3b490,0x1010010000112,[.raw 2 0x1df7fd7 14 0x1300201370134012d022302030a]⟩,⟨2,0x17c01778d8ddb782ab88,0x2110010000111,[.raw 2 0x35f7fd5 10 0x130020b040137020304]⟩,⟨2,0x2d001ebfd4d57ca3e0e0,0x1020010001111,[.raw 2 0x1ff7f55 33 0x13002030401963701963601962b0129052806270d2604d82301f01d0a1c04f115]⟩,⟨2,0x9dc44829418e334da292,0x2010010000111,[.raw 2 0x3df7fd5 10 0x130020137020b020306]⟩,⟨2,0x8f1e00894d24a2886b78,0x1010010200110,[.raw 2 0x1df7fd7 22 0x13901370130022302030a01370134012d022302030a]⟩,⟨2,0xa1de7927b9f8ed3a307e,0x110210000110,[.raw 2 0x35f7fd7 10 0x1390201370203020006]⟩,⟨2,0x6a5ef22c91ff311e8502,0x100100121100,[.raw 2 0x37df75f 25 0x12b020537053605320a30041d0219040d0a090a061e030f15]⟩,⟨2,0xb79e557023765632d1f6,0x110101001210,[.raw 2 0x35ddf77 18 0x131020137013401320130012d022302090e]⟩,⟨2,0x5994784988b0bb656b52,0x121101110000,[.raw 2 0x375d5ff 33 0x1963701963601962b0129052806270d2604d82301f01d0a1c04f1150130020304]⟩,⟨2,0x11761aaa153307d46ac6,0x2101101110000,[.raw 2 0x375d5ff 10 0x137020b040130020304]⟩,⟨2,0x1d83e1ac391a5388ba2,0x2101101111000,[.raw 2 0x375d57f 10 0x137020b020306013002]⟩,⟨2,0x21ea3c9356ebdf2ee764,0x1001201111000,[.raw 2 0x1f7d57f 31 0x137020304323905342830322d192b012a1e220a1f0e1d041a0a1904137319]⟩,⟨2,0x322d13bc6fd1aff8bda4,0x1001010110201,[.raw 2 0x1f775fd 18 0x137013401320130012d022302090e013102]⟩,⟨2,0x49eb18ae3dcb0f5d958,0x10210100100,[.raw 2 0x3df77df 12 0x1360201380134012c020308]⟩,⟨2,0x6b3472366b0107aba5b4,0x10120101100,[.raw 2 0x3ddf75f 12 0x13602030401380134013206]⟩,⟨2,0xc8a0b433f39e92845fca,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013802]⟩,⟨2,0x7b9a9f56121a55498a8c,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013802]⟩,⟨2,0x7780b3554503abe65ed4,0x1000200111100,[.raw 2 0x1fff55f 12 0x12c02013801360134020308]⟩,⟨2,0x2dab64885ef85bf64fb6,0x101101210001,[.raw 2 0x375ddfd 20 0x1370134012d022308013901370130022304030a]⟩,⟨2,0xa45ac39a457f16dfd34,0x1000020111100,[.raw 2 0x1fff55f 12 0x13202013801360134020308]⟩,⟨2,0x6abedbb48901ec00669c,0x1000010121100,[.raw 2 0x1ff775f 22 0x13202012a01290128012701261421461d141a01af11]⟩,⟨2,0xe7a4b6864931e90595c,0x1101021010011,[.raw 2 0x177ddf5 12 0x13801340132060136020304]⟩,⟨2,0x21e44d7f86503060897a,0x1101021011011,[.raw 2 0x177dd75 12 0x13801340132020308013602]⟩,⟨2,0x4e170562dab2910234fe,0x110110000120,[.raw 2 0x35d7fdf 14 0x13902013701340130022304030a]⟩,⟨2,0x1cc39178735ffde20e9a,0x110110200100,[.raw 2 0x35d7fdf 16 0x136020b04013701340130022304030a]⟩,⟨2,0x422f1fe9d391e5539722,0x110110001120,[.raw 2 0x35d7f5f 16 0x139020304013701340130022302030a]⟩,⟨2,0x19e3e69bf10bbec6aac4,0x1001001110021,[.raw 2 0x1f7d5fd 16 0x13701340130022302030a0139020304]⟩,⟨2,0x6b3b857913d9fb398662,0x101101011021,[.raw 2 0x375dd7d 16 0x134020304013901370130022302030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t130.length) := [(0x13a9ab228a36ccebb1bb6,3,38),(0x14df94118202d52b7fe36,3,40),(0xd25065086f108a9c21b0,9,39),(0x1163edc9101c24a9ee8c,9,40),(0x35b775ae9c63d3b0a1a,9,41),(0x21886fbbf6099d146dbc,13,25),(0x4d3a303934ae8de43ab8,13,29),(0xa971feaafa417d51dcc,14,25),(0x1208426ac6906cfbbcf9e,14,48),(0x110ff669e2fcc4914d736,14,56),(0xc277c85c4d23b4a2ff7e,16,45),(0x14ce461309f35023c29b4,16,48),(0x152b78a9437fd79d77c82,16,49),(0xa76d7fc4303e943047e,16,50),(0x1124a99554bdf8d7e5f2c,18,18),(0xff7a9e2c71f880a1ec78,18,43),(0x1c3b71397d425a1db12ea,18,47),(0x19e9cfc4154ec09746138,18,51),(0xc62c928c759dc50e7492,19,43),(0xb8fa971788b4a281821e,19,51),(0x8f1e1aa91162977236e4,20,54),(0x4c96be22070c36072078,22,22),(0x892d3eed84d934884418,22,24),(0x383bc1aa5a493f81ff08,22,29),(0xc5650128e85851251836,22,57),(0x26f6d396b99a7c9f88ac,23,35),(0x4ca231a09ff70db0e0e0,23,54),(0x1084fdcc97a6976065800,25,29),(0x15a0fef1bbda89334efa8,25,35),(0x59d81864f42252262a4,25,38),(0x2ec6fa33266b2d2b38c68,26,34),(0x2f4ed8d3a2456a2546838,26,35),(0x10b72b7d21498bae2b420,26,50),(0x976d69a9425332524628,27,35),(0x8a3e12ed8e50d313cbf0,27,55),(0x8bc57a480a23f49ced08,28,29),(0x2055a766dce8b3cf0f92a,28,54),(0xe70d69fce072a842bcf0,29,29),(0x19d7cfdebf7ec461a440,29,30),(0x3f1322278beb384fbb43c,29,35),(0x22f3f83a627e29537a5e,29,41),(0xfa480df048619fa7c012,29,54),(0x10457439ecf512b198c66,31,49),(0xc9047772df2602c8d2a4,32,52),(0x30443c2a7c0f10f5dd66e,33,57),(0xa82e64253c9044d71f9e,35,39),(0x3828a9aa042e6a0ea85a,35,41),(0x4c829039afb9115b50ff,39,48),(0xa413c034dc63343ea42a,39,50),(0x8bae52ab26d823e45af2,39,51),(0xa2f0d125d263f92877ad,39,52),(0x5269715db07aa61df667,39,54),(0x1332d294fbbf33ce78bd,40,45),(0x70b85c2391e0ac2baaa5,40,52),(0x1e973dc212fd58064c5d,40,54),(0xafb4368db175de4bb382,41,50),(0xfdf83ae813d4dfa940b,42,50),(0x67fc1b57a082dba887e,42,55),(0x4600e18d65f39d03dd0c2,43,44),(0xa25ce17d62b2dac00956,44,45),(0x11aff229b441b9bc8c098,47,53),(0x29140b0a02fbf61b5b5c4,53,55),(0x5d4ef233173e00d86d5d3,54,54),(0xaa424ae1782a17d397ee,55,55)]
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
theorem conclusion : AffineWireTree.Solves t130 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N130

namespace W113Vega13.C00.N131
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t131
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t131.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0xe05b6b8efef59f592692,0x10210101100,[.raw 2 0x3df775f 12 0x13602030401380134012c06]⟩,⟨2,0x8b5f37da2fff896a03a,0x10120101100,[.raw 2 0x3ddf75f 12 0x13602030401380134013206]⟩,⟨2,0x266dd8c0f4b9118a9b60,0x110110201100,[.raw 2 0x35d7f5f 21 0x136020b020306013901370134013002230201020d]⟩,⟨2,0x820706a1d05c697580f6,0x10110200100,[.raw 2 0x3dd7fdf 10 0x136020139020b020106]⟩,⟨2,0x569139215e482344be32,0x110110200100,[.raw 2 0x35d7fdf 10 0x136020b040139020104]⟩,⟨2,0x468ca060a7c6608fc256,0x110102000110,[.raw 2 0x35dffd7 8 0x133020139020704]⟩,⟨2,0x775ea4f9ff0298c5a396,0x110101000210,[.raw 2 0x35ddff7 21 0x133020a390536052d052b041a0218020e020d0f11]⟩,⟨2,0x19a3f74b1f837fb98896,0x100100121100,[.raw 2 0x37df75f 23 0x12b020539053605310530021d02190218040d0a030a13]⟩,⟨2,0x890045a7b8275bce0f7a,0x100100111200,[.raw 2 0x37df57f 25 0x12b020a3905360a310a30021b02190218020e020d0a090f15]⟩,⟨2,0x1669fa474e3a4786679e,0x121101110000,[.raw 2 0x375d5ff 33 0x1963701963601962b0129052806270d2604d82301f01d0a1c04f1150130020304]⟩,⟨2,0x3691dd50e162a8ec00b2,0x110110200110,[.raw 2 0x35d7fd7 10 0x1330222020706013902]⟩,⟨2,0xe29f389ca370063d8da,0x1010010000211,[.raw 2 0x1df7ff5 31 0x130027d3919367d34643232317d2b0327022632231420281b01c80901e119]⟩,⟨2,0x41334d083cec60eee9a6,0x1010010001112,[.raw 2 0x1df7f57 14 0x130020304013901360134020b08]⟩,⟨2,0xf472a4df02b9c054170e,0x2010010000111,[.raw 2 0x3df7fd5 10 0x130020137020b020306]⟩,⟨2,0x139f91ce1d155390e834,0x1000010121100,[.raw 2 0x1ff775f 22 0x13202012a01290128012701261421461d141a01af11]⟩,⟨2,0x3185e1b5ef9f2f3a16d4,0x1001110101200,[.raw 2 0x1f5777f 25 0x13502053905340a330f320530052d14230221061d020e0f15]⟩,⟨2,0x5f66ab7b8fb03fc5f9e2,0x110100200110,[.raw 2 0x35dffd7 10 0x1330222040139020704]⟩,⟨2,0x7597df08168ea18a698,0x1101021010011,[.raw 2 0x177ddf5 12 0x13801340132060136020304]⟩,⟨2,0xe708b396884a3dee4ae0,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013802]⟩,⟨2,0xcf46ddff619eb3150be2,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013802]⟩,⟨2,0x3138db75a9ab8cdedf4,0x1110010201110,[.raw 2 0x15f7f57 16 0x1380132013102220801390136013406]⟩,⟨2,0x168509b0582823a9f3b4,0x1101021011011,[.raw 2 0x177dd75 12 0x13801340132020308013602]⟩,⟨2,0xf9989982ead358249ee,0x1101201011011,[.raw 2 0x177dd75 12 0x1380134012c020308013602]⟩,⟨2,0x11a9d0c4846bb177d9da,0x111101020011,[.raw 2 0x355dff5 22 0x12a01290128012701261421461d141a01af11013202]⟩,⟨2,0x629a4902a6c82ec6ecde,0x1001012110001,[.raw 2 0x1f775fd 14 0x13901380136013401320a013102]⟩,⟨2,0x2c97a7df380cba6bc48,0x101201010011,[.raw 2 0x377ddf5 31 0x1340201af364b324b3101af3001fa2c0d2807271e1f1e161e14320303f417]⟩,⟨2,0x9a3d0c08568657d1c034,0x101101011012,[.raw 2 0x375dd77 21 0x1340203040139013801360130012f012d0223020f]⟩,⟨2,0x67cdf163b683c406809a,0x1101001010211,[.raw 2 0x177ddf5 20 0x1390134013301320130020b02090e0136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t131.length) := [(0x1a7d88c7765edb5f8fa,3,38),(0xb7d9580729e8af7ed9e0,3,40),(0x11945b6c7425ff9912f34,9,39),(0x15565e00a49eb0023c89c,13,45),(0x154105f8bdeae78704a1c,13,56),(0x20c1c62e83091f9c1bf84,14,48),(0x31c1c4574bfd1b53c6a54,16,43),(0x108278c785913cd1b6132,16,45),(0xb23c8588d7193a0df688,16,48),(0x20c18070833aff5c7a5d4,16,51),(0x667d337acdf172b19360,17,48),(0x5adb250777bd56b660be,18,44),(0x123dfb28fe350bd40aa64,18,47),(0x20c51c3a749211cf11282,18,48),(0x6c233c72e9c6179f72ba,18,51),(0x34552c6e9d91b38587f32,18,52),(0x1a6b028652a84fedd2ce4,19,43),(0xf7875b0f77757de16d84,19,52),(0x1abbf3c0cbb75a714784,20,53),(0x293ed5991f088bba7a35c,22,48),(0x858a5cbf11e30fde9e34,22,50),(0x5a5392ed7306006cb4780,24,34),(0x81dfe5efd9bec080feb8,24,57),(0x7b58847c7e287a10209e4,25,35),(0xd6f2a58992a103f3cca,27,39),(0x12a32441f8a9d5106ec64,29,29),(0xb8e6c02e3c6628b0150,29,38),(0x135f2a97c74c40921f10,29,40),(0x16c7e1312687e79ed8e4e,29,45),(0x336f047a16eae05c14b86,29,48),(0x11703d7a2af4a1332fde6,29,51),(0xa546ddeb634d9e2409b4,29,54),(0x49a8363ed194b4008cb0,31,34),(0x15c46c4ea881511bd360a,32,45),(0x13d5f42c986e9d965d936,32,52),(0x1dcbc72d593ed0db5142e,33,43),(0x8153f9e10cdf90ef19c4,35,39),(0x2b7d9e2e1a39521d23e46,35,52),(0xc2104a3e05b2d4ba9a202,36,57),(0x39e8d261cd2722c79788,39,45),(0x5d21e6e0ec16fb8d33c7,39,48),(0x6523c8ecb51dfdbd673a,39,49),(0x8d242e770d8fcf3a9d55,39,50),(0x2e5b61816170b83ff02e,39,51),(0xa50c3a1e2fc8d9f5bdfc,39,52),(0x14aabf2539018336db69,39,53),(0x33ab610529a5beb2b538,39,54),(0x5b655239cdb92bb233d4,39,57),(0x1b90856e92f03517ea8c,40,45),(0x800afb4c71a0a2a64a32,40,50),(0x1733cfe90bd900da0663,40,54),(0x16648e7414219b9f3591,40,57),(0x3f327c0d68faca75214,42,49),(0x2c3441c7adf439c61e76,44,44),(0x12d62d52604af8c3314f,44,47),(0xf9b797df9b4cb91cbcde,45,46),(0x2ff24cf7938734516606,45,47),(0x50258aa13fc2359b88d5,45,48),(0x149dd7b76b31dba63fddf,51,51),(0xdf118eba83e79d4b6138a,52,57),(0x68164ac2b18c9d9dd9fd,53,55),(0x8ff0270344e3ae2b5418f,53,57),(0x4b2a8cf211acc83923b36,54,54),(0x338e1ec2bc14bb1033d76,55,55)]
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
theorem conclusion : AffineWireTree.Solves t131 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N131

namespace W113Vega13.C00.N133
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t133.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4cd3988473f24ecc6ed48,0x110201000110,[.raw 2 0x35fdfd7 19 0x133020537052d021d02190218021702160a0f]⟩,⟨2,0x6b3543c24b1c3ca0677ce,0x110101000210,[.raw 2 0x35ddff7 10 0x1330201320209020006]⟩,⟨2,0x420018a739bf6842182c2,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0x2b6ecc78c8be0f6706d56,0x1001010121100,[.raw 2 0x1f7775f 19 0x132020904053705300220021f041d02190a0d]⟩,⟨2,0x472193b6e1c097be45d70,0x1000010121100,[.raw 2 0x1ff775f 22 0x13202012a01290128012701261421461d141a01af11]⟩,⟨2,0xeb92cfa223fc14d1df6a,0x1001210101100,[.raw 2 0x1f7775f 17 0x13502053705300220021f041d02190a0d]⟩,⟨2,0x275bd7d41187731388a7e,0x1001010111201,[.raw 2 0x1f7757d 10 0x1320209020006013302]⟩,⟨2,0x46b2fd7867e94c9e19a72,0x2101101111000,[.raw 2 0x375d57f 10 0x1370209020606013002]⟩,⟨2,0x9422064d75cfa8c42aaa,0x101101111200,[.raw 2 0x375d57f 10 0x12b0209020606013002]⟩,⟨2,0x5ae4656dd64c87ee0fc84,0x2010010000111,[.raw 2 0x3df7fd5 10 0x1300201370209020606]⟩,⟨2,0x4a7848e34701393d4972,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0x2070785e938444a9336f4,0x1000010111200,[.raw 2 0x1ff757f 10 0x1320201330209020006]⟩,⟨2,0x430f2a661efad8e7846f4,0x110201010011,[.raw 2 0x35fddf5 17 0x53705300220021f041d02190a0d013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t133.length) := [(0x2c8c2dc77c8ec24b650c4,3,13),(0x67af981348f5b2e25140,3,26),(0x64721720f8c80eeff2be8,3,31),(0x280cfb5f9a1e2218de3ca8,3,33),(0x26c8a55691d04fac2f67c,3,41),(0x1ab83d9e11caa90b0dfcc,3,42),(0x316efe660e9db6ba01b36,6,39),(0xff43c3244e4dbadfce7f0,7,14),(0x4c25d7a0ca14eeda41d4c,7,17),(0x9f2191bb935e3a0b95980,7,18),(0x2c1c344cfe693ee15c156a,7,54),(0x111e2dd249c86dc7567734,13,35),(0x12bbc7fba7f9b25900dd6,13,50),(0x87707a30715720d5605ac,13,53),(0xa17837fc62b90445e32d4,13,54),(0xc4ebd20dac8d7e3daba,14,39),(0x2d91b108ba885c4fe5918,14,53),(0xa5cdc27c010b8781d8172,14,55),(0x316dfea8cc7f29ac8d294,15,45),(0x221d69e7f92241bf1cf04,16,45),(0xcab4c643ff49bf88ad29e,17,55),(0x1cc3dbff9bc35c2ea4574,18,25),(0x6fa793b48a267032697b4,18,29),(0x433654e0cbbe9b23ad88,18,39),(0x3ac96cbbcd66ca1e6b5c80,20,35),(0x4d18bd6441ba3df962ff6,20,48),(0x1ffb3607c42a78768efe0,22,29),(0xadf8bd88bd2c07e349e78,22,45),(0x1536c4e13b520d66a08348,22,48),(0xdbf683f82e9d410135d9c,23,35),(0x93ba8a7a7361d79561630,23,55),(0xa8911e233e0770a2f6ea4,24,35),(0x20a3b9fdda43aa87339174,24,53),(0x385d183c997abcb6493ec,25,32),(0xd614666dcb032dbbd02c,25,35),(0x18cfd69c532b4c47455c6,25,40),(0x3906e93068db0990d95bc,25,49),(0x83c9358a379b5fc35e30a,25,51),(0x25b8628a0c50c2c7d339f0,26,35),(0x951027539f6c397c03ebc,26,50),(0x8bf70a6037d6263901da0,28,29),(0x91aff434a8d43532452aa,28,55),(0x152d9fd66bdebd5ca08fbc,29,35),(0x7ad4bc295f2cf64fecaa2,29,47),(0xb6dea45b060e0d67a332c,29,48),(0x45f8dfb7a78e021ca4ffe,29,53),(0x2cf40c11342a549f8d68,30,40),(0x19d122a3740a3d5fe9da6,30,46),(0x8d7fd3bb27b718612f7f2,30,49),(0x6387f929160d99841d200,30,51),(0x29085d7fa565585aeb2c8,31,35),(0x30b242bd28c4ebeec60c,31,48),(0x2b2ffe109871daacc0d28,31,49),(0x16f70db61a2277db100b92,33,55),(0x3e3c6309d857526821a8,34,40),(0xbf119929ca8aacc31fe92,34,46),(0x22da52ecd2185a3b3d336e,34,50),(0xc8270e0013015bfb8714a,34,54),(0x6e3d3c570ef2b8f81f3a,35,40),(0x143a346ad2e0e0cdc6b70,36,40),(0xd2bf75c8e9a2b884e7d2,38,45),(0xe628720b90624b959a1e,38,53),(0x28a7173f1d713c7e0c84,39,47),(0x83b2ca4abb0530eb1711,39,50),(0x1ac906fbcd79981edcdaf,39,51),(0x2c81965bb84b571967,40,40),(0x22c334c7f0783adeb9d66,40,45),(0x134e11b5ff5966c83304e,40,46),(0x8b58027982f55f9dad64,40,51),(0x21da9066372c674b70f31,40,53),(0x24a057e9a21b819fef0fb2,43,50),(0x2d69b74c19b4934b13eb0,45,45),(0x1229126275e0f069d1f3ca,45,50),(0x100cccf32f71e72119e7a,45,54),(0x730c1d7c18ac7b1d364cc,45,55),(0x3e4e454e6c7a9de942025,46,46),(0xb79f59051d7ed6d8cdaf9,46,48),(0x1716ae7e1ca35db3d8a551,50,55),(0xe1e62994984b5a47b953f,54,55)]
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
theorem conclusion : AffineWireTree.Solves t133 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N133

namespace W113Vega13.C00.N138
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t138.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1592c61cf47b74dbc576,0x110101000210,[.raw 2 0x35ddff7 25 0x133020a390a3705360a320a300a23041c021a081806121915]⟩,⟨2,0x1f8bf0588aa5a646738,0x110010000211,[.raw 2 0x35f7ff5 10 0x13902012c0209020606]⟩,⟨2,0xa57c94c25a11daab382,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0x225044d385d85208d0,0x100100111200,[.raw 2 0x37df57f 30 0x12b0201fa377d36029330322f0228052703261e1d1e171e151e11039017]⟩,⟨2,0x6f87c505519ca08e7e2,0x1101001021011,[.raw 2 0x177df75 25 0x13602323b23370f32192f282e0f2b02280a23021d0c193c15]⟩,⟨2,0x869a276f5c1aa682b16,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c020f390a380f3705360a342832012801270a23141d04192317]⟩,⟨2,0x15cb00adcad35a6d600,0x110001010211,[.raw 2 0x35fddf5 21 0xa3905370a360530052f0620021d02190f11013502]⟩,⟨2,0x385be30778b5730ef0e,0x10110120100,[.raw 2 0x3dd77df 25 0x323b23370f32192f282e0f2b02280a23021d0c193c15013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t138.length) := [(0xc3a0302f4cf5a61a638,3,13),(0xf79b4b294f10256c6b0,9,20),(0x4657e7fbb0370e06f8e8,9,34),(0x41826638a177bd51ba38,14,34),(0x404e86fbf075977ee8d4,16,35),(0x740e0e571d09cc569c0,16,50),(0x16c1627dfe59e7c64bfa,17,59),(0x4c7f1a17ec0a51a14ba,18,47),(0xf8e3544a203905ba340,18,48),(0x1d05cfb93b0c429a8aa,18,59),(0x1a7fad64647378895c0,20,35),(0x865ddebb6cbfd5701b8,21,29),(0x2f31c17a267b60aa958,22,34),(0x51e0b5f3e0cc4619c92,22,48),(0x7225376f1e670be2d6,23,39),(0x18a9330f4ffecc02816,23,40),(0x11fc16cdd6eb62d370fe,23,47),(0x10f2a8af529838983874,23,48),(0x20d8d88ebffdf7c405fc,24,34),(0x1764604a2778a2f00592,24,46),(0x17d423d80f008198478e,24,47),(0x7ebf257492c25130b14,24,48),(0xaad9af3e994ac0ac460,25,29),(0x474c4d24452856320bcc,25,35),(0x16edd64ee3c60ae832,25,38),(0xa328fcaed65da05590,25,39),(0x2c96b6adfe90f2533a,25,40),(0x24f4ac4f0210790fef7e,25,51),(0x91a03e08518a799edfe,25,54),(0x185c0481032ab41905ba,25,57),(0x31e7a2633bfa60b19f8,28,29),(0x6e42c798acad1233d74,28,34),(0x17a2e9c1a04fb5aba44a,28,46),(0xb21aecce566d84480d2,28,47),(0x2bec237fbb2745a96c2,28,59),(0x27a1fb97d4e18dd8644,29,31),(0x14ee5ea57b6886d5914,29,32),(0x2723e04a4b8b50c34a0,29,35),(0xeddf278fe286d9ce6e,29,40),(0x318da606a551472b292,29,45),(0x123d1177798f2eac1a3e,29,50),(0x1622455a8324b2d9cce,29,55),(0xa1d102ce881ae86032c,29,57),(0xdb1c9fab61564bc138,30,40),(0x228fbfa8bb11ada08a,31,40),(0x7a34c10d6ab387b4c15c,34,45),(0x90cca182498a07efe884,34,54),(0x3f6c5c1e8091a47016f6,34,57),(0x9d37b194035c6d19cd68,35,36),(0x4e0c8d823a387a60bd26,35,46),(0x2051942c007af5f8c8,36,38),(0x5ff3ec49a63d571a2f1a,36,57),(0x73f3c27ce0a8147221,38,46),(0x32790da5aec81464de0,39,43),(0x137bb90513852d72890,39,50),(0x162f71091b92545a101,39,53),(0x30cdec2f1941ca84b90,39,55),(0x1967447d6154458df4,40,40),(0x1f024b9c61dcb02ea43,40,43),(0x4725d3d7224d00eedc2,40,51),(0x144ab9d7e3bf98f58cb,40,52),(0x31337a8ad7449c2a27f,40,55),(0x37566842a3a1ed85e01,40,58),(0x183d0e05ff544f658c2,40,59),(0x272364c3cc6166f75934,43,59),(0x1bdff734a1e8faf9f306,44,47),(0x2cc22ad26de5caa7dae6,44,57),(0x60922de2e2add44586d,45,47),(0x2155babf613818eefe9c,45,48),(0x231a6016fd7b669422a1,45,59),(0x1a7dc525eea4a98bddae,46,53),(0x3a43b46d5e61f0f35c5,46,55),(0x44692dd6e051ccfdb537,46,57),(0x17644dfd6e1ffdab8e23,48,48),(0x12eead88e3f7f265ec07,48,53),(0x12ed6d09a716f8f0f032,48,55),(0x348f8644f258229998d1,48,57),(0x214ff4b136984d09fff,49,50),(0x8d390d7b7bb7eb95178f,49,51),(0x2827c1fdddf65a06458a,50,58),(0x3fcb29c8198a481aedf5,51,51),(0x182a3bcd6519aa2908c8,54,54),(0x3101419c997b322fe8d1,54,58),(0x6a28482e3794a15f59ad,55,59)]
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
theorem conclusion : AffineWireTree.Solves t138 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N138

namespace W113Vega13.C00.N139
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t139
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t139.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1b3f007aca7371e63a,0x1001210101100,[.raw 2 0x1f7775f 30 0x13502053b193814361e331e3214300128018c2432230620301d08197319]⟩,⟨2,0x142c341c1964179b12,0x110102000110,[.raw 2 0x35dffd7 26 0x13302643b4b381937193432320228012702261e191e1701c815]⟩,⟨2,0x1d3862e0a577bbf70,0x110101000210,[.raw 2 0x35ddff7 26 0x13302413b41391937192f192d02280126281a10180a11018c15]⟩,⟨2,0x106366c147c11e00e2,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c0232394b387d376434012801270326019623141b0a111e0e029317]⟩,⟨2,0x23bc1b82413080fa68,0x2010010000111,[.raw 2 0x3df7fd5 23 0x13002193b193619341932192f192b022803270a1d4b13]⟩,⟨2,0x114dc855038284c16c,0x1010010000211,[.raw 2 0x1df7ff5 31 0x13002233b50370f36323401822b02270226061e0c1c06190618121101a019]⟩,⟨2,0x1590d3e975dd1d8ccc,0x110210001110,[.raw 2 0x35f7f57 29 0x13a0201af3b4b3532337d2f322d032a022832243c1d28190a1701fa17]⟩,⟨2,0xb674185460f6daae,0x110112000110,[.raw 2 0x35d7fd7 29 0x323a32391937193401af333232042801270a1f1e191418019617013b02]⟩,⟨2,0xf4e814a50090346e8,0x110100200110,[.raw 2 0x35dffd7 28 0x133022204643b4b381937193432320228012702261e191e1701c815]⟩,⟨2,0x63217481e669218a2,0x1001012111001,[.raw 2 0x1f7757d 26 0x643b4b381937193432320228012702261e191e1701c815013302]⟩,⟨2,0x6e32b5124db1ca514,0x110110001210,[.raw 2 0x35d7f77 21 0x13a020f3b0a390a370f2f021c02190411020e1411]⟩,⟨2,0xe6adb6f8bb719d546,0x100100121100,[.raw 2 0x37df75f 35 0x12b024b3b4b3701c832643101c8300628042701821d3c191e180a14280d640302ac1b]⟩,⟨2,0x622cf647e806e77fa,0x110010201110,[.raw 2 0x35f7f57 31 0x13a02230401af3b4b3532337d2f322d032a022832243c1d28190a1701fa17]⟩,⟨2,0xd77be05cf55bf1734,0x110201010011,[.raw 2 0x35fddf5 30 0x53b193814361e331e3214300128018c2432230620301d08197319013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t139.length) := [(0xeee7af865b3421ab0,3,41),(0x19b3af2860ec527e9c,9,39),(0xa50eb4249f18efbfc,13,56),(0x1d6a21f2effcf8de4,14,39),(0x1cb6150eced919efb2,16,51),(0x16a71c59875454c018,16,56),(0x7ebe8cf0e565c79218,16,57),(0x2a2f15e0640ae397c6,16,59),(0x102e0766e16d5f178e,17,43),(0x716927b3aa4d66d2be,17,47),(0x8a4b99879a34509c2,18,47),(0x23ba4dd4437681a9c,18,50),(0x1e35f8ce03eafc4e60,18,51),(0x32f667b88fc45343bc,18,54),(0x2b03bb00bd35359eb8,20,34),(0x9c925ece1913345f2,20,46),(0x46b936c053033b7412,20,57),(0x17cb2a9c1500e92dc,21,48),(0x11857637e3f3960b9c,22,35),(0x21d4617d89535166,22,46),(0x286f23f228084a2e9a,22,48),(0x27bf873b6b797dd98,23,40),(0x4374a78405f4864dc6,23,50),(0xcf42b2d12aa45a7c,24,24),(0x3f1cff9f62b7810f0,24,53),(0x4c28b253bddd55834,25,39),(0x80a68a030aa22e7c,25,40),(0x62fa6134f4fd7acdfe,26,50),(0x12f8dd2e86fb21d542,28,58),(0x5743751de0deb9374,29,30),(0x2ee72c529a58bd2bf8,29,34),(0xd5e3776f8aed0dc4,29,41),(0x36fddd7dd35fc995e,29,42),(0x202a04bbd58628f74c,30,46),(0x20eee65a65924ef528,30,48),(0x2e8bcf42a7dee62be6,30,49),(0x2ec0d04d3dec23b1c6,30,59),(0xf3f152ecbc985a1c,31,40),(0x10bf73e02c047b0d6e,31,48),(0x3ae45bdbb80323620e,32,49),(0x27163cb993df69b44a,32,58),(0x889262aeb543d04858,33,35),(0x14399598828b74e9cc,33,48),(0xc72a1f46863ecebdc,33,49),(0x3e0df3df591c0b9408,33,58),(0x99be6733595028f4a,34,38),(0x6628e22e5cddd4010,35,39),(0x1430a7e06857faa44c,35,41),(0x541bfd4a804dea65c,36,40),(0xd8b26d0160c80262,38,53),(0xa2aa288e256d42ac2,38,58),(0x47d2f906cf73f7cc,39,39),(0x149ac9ca5eda3de691,39,50),(0x4b298d59ce25e6182,39,51),(0x7b31dad36bb578da3,39,52),(0x13b62e17c558b2ff48,39,53),(0x92383a1ea547c0bb5,39,54),(0x168f7985483eeee78,39,55),(0x8a2d657f5a93086b2,39,57),(0x2450c296dc847baf,39,59),(0x2780ea68b02c80e8a,40,48),(0x48aac3f9242b24e0a,40,51),(0x1c448356036b89ae1,40,52),(0x12bfc4a99fda7bbdde,40,53),(0x215b400b4dcce795a,40,55),(0xe8d37ce9a66881fb5,40,59),(0x30a71b7e2ab755309,41,46),(0x38dbceb7bc38061f,41,48),(0x5d21f6028b4d391fc,41,56),(0x7403484ab83ecb15,41,58),(0x2959c433a7d280198,42,46),(0x29ff4cf0d88937078,42,51),(0x9fa0a193cd8f38c7,42,59),(0xa621144eed8276ba7,43,44),(0x49a781dbbb52407e99,43,54),(0x4b93b5e823709f793f,54,54),(0x70c15f9c69dec4fff1,54,57)]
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
theorem conclusion : AffineWireTree.Solves t139 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N139

namespace W113Vega13.C00.N140
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t140
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t140.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x9b066168f1e153fb44,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c020f390a380f3705360a342832012801270a23141d04192317]⟩,⟨2,0x6b7dde81215f2a2118,0x1001210101100,[.raw 2 0x1f7775f 32 0x13502053a1938143619331e32053114300128018c2432230620301d0819731b]⟩,⟨2,0x85832bb8d3e3a97c08,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c02193a1939643864376434012704260196231e1b1e0e029315]⟩,⟨2,0xcac2edf5127ba44634,0x110110200110,[.raw 2 0x35d7fd7 33 0x64393233192e192b012901280327322464220a1e0a1d141914187d1b013a020304]⟩,⟨2,0x90243a842914b0f44,0x110110201110,[.raw 2 0x35d7f57 17 0x5380a22041e021d021802100f0d013a02]⟩,⟨2,0x15054165b331fb0d9c,0x110112001110,[.raw 2 0x35d7f57 8 0x131020704013a02]⟩,⟨2,0x2db180c193904f9008,0x210010000111,[.raw 2 0x3df7fd5 23 0x13902193a193619341932192c192b022803270a1d4b13]⟩,⟨2,0x301b42dc10cad7f2a4,0x110112000110,[.raw 2 0x35d7fd7 10 0x133020704013a020304]⟩,⟨2,0x2b947e05f3f50c7ec,0x111011020011,[.raw 2 0x3575ff5 27 0xf390a380f3705360a342832012801270a23141d04192317012c02]⟩,⟨2,0xa1aa10907ceb710048,0x1001012110001,[.raw 2 0x1f775fd 28 0x643a193919371935193419333232322d032802263c1901c817013102]⟩,⟨2,0x4e286a4b6ecd29e45c,0x1010010000211,[.raw 2 0x1df7ff5 33 0x130021e3a78373236323401c32b042702260a20121c08190a180a17101101d71b]⟩,⟨2,0xfc7343c4542e49d324,0x2010010000111,[.raw 2 0x3df7fd5 23 0x13002193a193619341932192c192b022803270a1d4b13]⟩,⟨2,0x5d98de00bf609d4384,0x110100201110,[.raw 2 0x35dff57 30 0x131022204643a193919371935193419333232322d032802263c1901c817]⟩,⟨2,0x14e1a96b7ee19125038,0x110201010011,[.raw 2 0x35fddf5 32 0x53a1938143619331e32053114300128018c2432230620301d0819731b013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t140.length) := [(0x60c40c0845074ad578,9,39),(0x67d159f865f308a360,13,36),(0x116c5c31b960a3b4c94,13,57),(0x56a8f2a7cda8f9a93d0,16,35),(0x1022f72af8585a52878,16,48),(0x2116432eac6353bd270,16,51),(0x163b30b3c4c7ffab1a0,16,54),(0x20bf8e9869b1ff549bc,16,56),(0x352c5e2c240696a4180,16,57),(0xa8e09be1a3b3f43d8,17,39),(0x79db22f235f8498ef8,17,47),(0x16ca50e873bd91a7f30,18,29),(0x38db9fb33af33a6a0d4,18,50),(0x1874041ea41b83179c0,18,51),(0x33a8533276774a14ac0,18,54),(0x94dabc386fdf66dd80,19,51),(0x2f97eaaab20e381ee60,20,57),(0xd0878ff5ef2334fbfc,21,48),(0xee1300b6de2c79ade,22,39),(0x875e187c83fbd1568,22,40),(0x9dab819181ab37afbc,22,51),(0x43ef3d97b8dd7ef14b0,23,35),(0x51a929ac2cad235c30,23,50),(0x3a45d4c884db937d42,24,39),(0x20eb97ea57563e84880,24,47),(0x406ffc39316cd5b50,24,50),(0xd35e941d070472614c,24,58),(0x1668e2e72fa5a3c4f4,25,40),(0x1b7430598d50e813aa8,26,50),(0x5669643f437cb1e914,28,49),(0x77103b483a44c43ea0,29,29),(0x19def16aeb39539048,29,31),(0x6cb8e21b214ba4b5520,29,34),(0x486db0bf801d7526eb0,29,36),(0x337ccea0f6e3010d62,29,39),(0x17d019c954f79a3d8,29,40),(0x2598574ce068276bba8,29,45),(0x5b25f5579220515290,29,57),(0x4cfb73e2c6e5240a68,30,48),(0x20388e3a449efc411f8,30,49),(0x24363f6c4c0abd844,31,40),(0x78866b96aadc9bcb4c,31,48),(0x17d68838312ed4a0d9c,32,56),(0x1b0f2fb1b27ea1e320,33,49),(0x9888c6c12c18a4601c,33,51),(0x83649542dedd56000,34,38),(0xb69094c73bf089808,34,40),(0xaab26a9fee5a76b730,35,41),(0x1dfa57057c68c46f54,36,38),(0x9365d2e99de1e36b30,36,40),(0x39ca41176b6d5241910,36,46),(0x6c7471a756f226c18cc,36,58),(0xc4cd20dbca300880c,38,43),(0x1f7870e5ca1d062cca,38,53),(0x3ade7c35159add2ec,39,39),(0x3d5ac513a032df66b2,39,43),(0x2e7707778158bf1e6a,39,47),(0x16fd9c3fed8920776a,39,53),(0x1178756974871d10b9,39,55),(0x1beef32cb6e6a824bb,39,57),(0x24dd071973b1ce5062,39,58),(0x211306fa81e08fd9fe,40,45),(0x442d61ff88c46b182,40,48),(0x5ca2dd140ce021790,40,52),(0xd1da08c5bf75126c4a,40,53),(0x1528768e25a8ece298,40,56),(0x7c37437492e085014,40,58),(0x226825e8ee0c4a2e4e,41,56),(0x2567a736d331071934,41,58),(0xd5b3a87edeeea3ac4,42,50),(0x17c3ac481da81ee9c38,43,43),(0x5aaf3f5d4488bcb388c,43,47),(0xbbc622cae945148234,43,54),(0x2ce7e3069c720a398d4,45,46),(0x73fb3de9731f31384,47,47),(0x33b609dd311f4c8a44,50,50),(0x6e12b2eb22c4f208f4a,50,53),(0x38ce34a0033c69c6546,54,57)]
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
theorem conclusion : AffineWireTree.Solves t140 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N140

namespace W113Vega13.C00.N142
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t142
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t142.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xeb74f037214d074dbac412,0x2000110101100,[.raw 2 0x3fd775f 35 0x13a0206eb3606b93002c52f0c280c27152608cc23142003cc1d14160a0e1e0d09b019]⟩,⟨2,0x12c32e647b73876ead8582c,0x1000100110200,[.raw 2 0x1fdf5ff 27 0x12f0201af387d373236193403270226141c0a190a17141101c815]⟩,⟨2,0x7f7940804dec78b0d1b2f4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020137020b04]⟩,⟨2,0x44acf20ecf15273242424ba,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x18dacf9215ddb843d4fc80a,0x100100121100,[.raw 2 0x37df75f 32 0x12b023c39143828372d3214313c300f2e01281a1d101906170814240d01871b]⟩,⟨2,0xb69013ab215ba4be77c9ba,0x100100211100,[.raw 2 0x37dfd5f 33 0x12b02643a19393237193332317d300628042701fa23461d3c191e160a1201e11b]⟩,⟨2,0x19e60c032414ba5bf610046,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13a02012902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17]⟩,⟨2,0x21aa8ca824cf21301e3db4e,0x110101000210,[.raw 2 0x35ddff7 25 0x1330205370a320530052d0a23021d021a021804120a090f15]⟩,⟨2,0x120a2b4d7ded98a84c021ba,0x1010010000112,[.raw 2 0x1df7fd7 12 0x1300201390134012d022308]⟩,⟨2,0x158d0b5f40a81bb8deac212,0x2010010000111,[.raw 2 0x3df7fd5 30 0x130024b397d3632344b2f642b06280727022632230a1d0a190a1202ac19]⟩,⟨2,0x11d85e6036236df0d9fce2e,0x100200111100,[.raw 2 0x37ff55f 29 0x12b027d3a323919383237193601c830032807276e1d1419281701e117]⟩,⟨2,0x158c2b30202c6557a8b97f4,0x110010001211,[.raw 2 0x35f7f75 29 0x1380201c83901e13703902f012a0426281d1e1b28191e15781104d815]⟩,⟨2,0x46b451d4af856524f5d194,0x110210000111,[.raw 2 0x35f7fd5 19 0xa3a14380a2f0525061d021b02190f0f013902]⟩,⟨2,0x1d5086d9c375bc284d3ac8,0x1100010121100,[.raw 2 0x17f775f 23 0x132020b04053a0a39053805370530052e081d02190f11]⟩,⟨2,0x498c3be54456492ebfa8c,0x1100100111200,[.raw 2 0x17df57f 25 0x6438643601c82f642b0128012703261e121e10029313013702]⟩,⟨2,0x88e3a1f89f22997ff38ffe,0x1110010000211,[.raw 2 0x15f7ff5 12 0x130020b0401390137012b06]⟩,⟨2,0xba56d88184b1cbb5921d3c,0x1001010111201,[.raw 2 0x1f7757d 25 0x5370a320530052d0a23021d021a021804120a090f15013302]⟩,⟨2,0x31eb1b990ca2f4917d72c2,0x1001201111000,[.raw 2 0x1f7d57f 19 0x139020a3a14380a2f0525061d021b02190f0f]⟩,⟨2,0xd678a5d2ef0b8ed9e1aaac,0x1011211000011,[.raw 2 0x1d75ff5 29 0x7d3a323919383237193601c830032807276e1d1419281701e117012b02]⟩,⟨2,0x99ba1b838d0aa8382d8cee,0x111001210011,[.raw 2 0x357ddf5 29 0x12902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17013a02]⟩,⟨2,0x14ef11c074f7c7ec6501016,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x212624bbbefa6a89a857ee,0x1001001110012,[.raw 2 0x1f7d5f7 12 0x13901340130022308012d02]⟩,⟨2,0x3ca478294df659ce9aac74,0x101001110012,[.raw 2 0x377d5f7 12 0x13402230401390130012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t142.length) := [(0xa9c61ec3686fbe91e749d6,3,40),(0xc08509ce702528ebae5cd2,3,42),(0x5f9f6667635fde2532373e6,13,54),(0x1dde039aa8385ab7fe3c8c6,14,56),(0x1d8fa2132d051a54624a244,15,56),(0x992464500d355cca9d345c,16,18),(0x1b99b236ac618967bcd0170,16,50),(0x907411415ceca067425ec,17,39),(0x42c94d5d9eb8dedeef4735e,17,43),(0x2ae9b27fb11e75f21b5bf38,17,54),(0x4fbfde8b08451be63ce6e6,18,39),(0x1a5582613dd3cc2508ad3be,19,54),(0xf6309e6b5b0b5a1f14fa58,20,28),(0x1d1181c8a86ca0122aa144,20,32),(0x21c5454b9e41fd9c763619c,20,35),(0x19c2fa27b9fd7abc0fd0eb6,20,43),(0x2567a36c6153d364d68ab64,20,55),(0xecb1e762d3800ae78c937e,21,56),(0x6da07cc36ae4830684d664,22,22),(0x27251e901f79e1ea41e1284,22,25),(0x2557075862dbe236668afe0,22,26),(0x417bf50be0f5ae0ec077f8,22,30),(0x15e80822885d0bdd4d672d4,22,50),(0x475347f5f4befb2b7f9cc7a,22,56),(0x6e46acc4a1513af4acd904,23,25),(0x299fecac88a9b475f25d460,23,28),(0x534c4ec0a6811eac14d074,24,24),(0x107535558e23dac1640a222,24,43),(0xa056303e6f789d959f8154,25,25),(0x1404539286298702df9105c,25,29),(0x334d4eb5989ad3e96c9a12,25,40),(0x2ccb4a539d195bb3554578,26,26),(0x1676cc5a1aa99db99a4f498,27,29),(0x7bd57b7657a92d81d31fb14,28,29),(0x14a87309b55599037d84ef0,28,46),(0x15e17885040675a52f2ac94,29,29),(0x24b5ac4e69a0e904ac31884,29,32),(0x42a20b2a17ca3e7e4717be,29,42),(0x1c43dc2265d17bd30a0e2ba,30,46),(0x3bb0369ea4c81147e02ea06,30,48),(0x604acab6a40f680d10e7968,30,49),(0x1f8d62aea425a60e2003d48,30,57),(0x11d9a69f951b700cd3f816,32,46),(0xe8cdd0518819ca17b019e8,32,49),(0x125cf3fc512231b25914b5e4,33,35),(0x5fc7be5e84e389e9a659ae4,33,56),(0x1cf775cda56118444ea3706,35,38),(0xc3bb062ceb77a095a0288c,35,39),(0x2d8f3ba8a0d218edb3e13d4,35,41),(0x406cf9b6f8580ec4a40ce6,35,42),(0x655edbbb0d066244e24dec,38,57),(0x1c962e2f76a7ac52a1e3084,38,58),(0x351f293fbf8de3b793ef4a,39,47),(0x5d917ce28a78b02eff460c,39,51),(0x73598355c82cdb81c98cc0,39,54),(0x198fbfdf218260cd7857575,39,55),(0x31f38192070f17c31f903,39,57),(0x4b96921a85fc249baa1a79,39,58),(0x7287a9b5d0b85e4f972a6c,40,48),(0x15c21aa0e8ef1bfa15ebbe,40,49),(0x9a99817b92398f0b0a2a16,40,50),(0x138f9035cd80dc6494c2998,40,56),(0x43afc5dd4b6f0e08fbb492,40,58),(0xc1a6ce97a106745b9702d9,41,55),(0x8d412fd450d66315c07138,41,57),(0xeb6d7238f8fc8f9e4aa49d,41,58),(0x25fef757bf0cd00609f1df,42,46),(0x67b8c6f5215906e7114faf,42,48),(0x9203a8aa7ae6b1ff2708f7,42,56)]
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
theorem conclusion : AffineWireTree.Solves t142 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N142

namespace W113Vega13.C00.N143
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t143.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xe050fc700b1e33c379e,0x110101000210,[.raw 2 0x35ddff7 23 0x13302053a053705320530052d0a23021a041804120f13]⟩,⟨2,0xc9e6fd49efde7138440,0x1000110121100,[.raw 2 0x1fd775f 17 0x1e32192c01290a240a1f0c183c0d013a02]⟩,⟨2,0x43c19ca60dcbcf36ae2,0x2110010000111,[.raw 2 0x35f7fd5 8 0x130020b04013902]⟩,⟨2,0xf6857b19a074cda444,0x110010001211,[.raw 2 0x35f7f75 29 0x1380201c83901e13703902f012a0426281d1e1b28191e15781104d815]⟩,⟨2,0x48aa66027b2d7e4e2,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013a020704]⟩,⟨2,0x1b5060e2af35b6408ae,0x1002110101100,[.raw 2 0x1fd775f 6 0x13502013a02]⟩,⟨2,0x17159d9cdabdb0d424c,0x1001010111201,[.raw 2 0x1f7757d 23 0x53a053705320530052d0a23021a041804120f13013302]⟩,⟨2,0x6f3bd7d36f7e42cced0,0x2010010000111,[.raw 2 0x3df7fd5 28 0x13002193a32394b361934322f4b2b0428052701260a190a1201c817]⟩,⟨2,0xf81cb5e47ea022b34c,0x111011000211,[.raw 2 0x3575ff5 8 0x137020b04012c02]⟩,⟨2,0x3806ba82eb23a4f48c4,0x111011020011,[.raw 2 0x3575ff5 8 0x13a020704012c02]⟩,⟨2,0x23f36cb308f3ef4e07a,0x110201010011,[.raw 2 0x35fddf5 8 0x13a022404013502]⟩,⟨2,0x3e715d28c53b3af08be,0x112001010011,[.raw 2 0x35fddf5 6 0x13a02013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t143.length) := [(0x190c518c4a737348d80,3,40),(0x204133debcc9616eba8,6,39),(0x287b40859d6281a975fa,11,54),(0x2c7cb221c60f92115d5c,13,35),(0x240eeaf1885e1e65d5c4,13,48),(0xf0d5072b6311952e10,13,51),(0x1fd07ab9b7aa63ba7680,14,34),(0x1ea7173bf6bb3cdcafbc,14,36),(0x6002a6645febc277c10,14,50),(0x3cd53f8525626247fc0,16,18),(0x7403ac86cc4e9d6a3840,16,35),(0x159cacab844a181dd2c4,16,45),(0x9226ff5cc191582cc48,18,29),(0x2228fa632fd5c9ce98bc,18,34),(0x59d5d4b27bc500ea6a,18,39),(0x896cd7f60200ca6312,18,40),(0x11d323e85718e85e0436,18,50),(0x11fb4a849fe0f7f5e6ce,20,56),(0x4e8351b6fb8b36fff2c,21,56),(0x2d633e14a5702164680,22,34),(0x89a4c8cf27eab33cd66,22,56),(0x3f47a5773eb0b8ba6a8,23,34),(0x88d2f8999c2086db86,23,39),(0xbe314a71f47b53a0888,24,34),(0x704fb287a4f35397d2,24,48),(0x25d006b17c8193d495ce,24,53),(0x157ee5fa89d2d9658308,25,35),(0x392b61b91a4f95cd52,25,39),(0xa0856baba35d1eb96,25,40),(0xcf2f07f55f6b1cd7fe,25,48),(0xa66bb2f93016879c676,25,56),(0x1fb6f1034e7c6b34bd44,25,57),(0x3988ecc9c7003424148,26,34),(0xd49d2d6b08a6a55d390,26,56),(0x1511f2f05676af195b0,27,34),(0x9d492a2ad6cd5a3842,27,48),(0x6ddc65e6aeeac165d0,28,29),(0xa1e65f22a7c3175564,29,29),(0x380402f20d87a533d04,29,34),(0x3721583f9e093c9a5f00,29,35),(0x7258aebe4cfc00fe00,29,40),(0xa0eeed066c2b4f77e6,30,49),(0x37a39031df416b70c96,30,56),(0x58faf0c9670ee35746,30,57),(0x2915f5076e9fa1d4926c,32,36),(0x1ef70a7da50ecb95ade,32,56),(0x138aa49e3fc9631c4d8,33,56),(0x4a55ac54f8e3f4696348,34,55),(0x32e08bc6c405e1edb0,35,40),(0x62dc48e808c577e78,35,41),(0x2f0616699ddba596d786,36,45),(0x3aac1d7f368626536b44,36,55),(0x4a20a7cd3642baff74,38,48),(0x1311244e5c237242b43,38,56),(0x824717d1dfad022e3,39,40),(0x18e13438c239918430c,39,47),(0x25c439338664a0c1f75,39,50),(0x59e22f44f675a6b74d1,39,51),(0x43f0b14255ab762ecd,39,52),(0x21e00038fb5193565de,39,54),(0x3c5e1b8a06901ef6325,39,55),(0x159893b59c11d89a74,39,57),(0x11907ead94fd8e95ec2,40,49),(0x10e7eb907bca382baa5,40,52),(0x4882739abcd8b6243e,40,54),(0x109128279205d01da75,40,55),(0x11eb1d086e037723522,40,56),(0x2ba4d701cb2b12f080,41,48),(0x11db16759f6133db18f,41,56),(0x254100e0690c086dc3,42,50),(0x1a9aeeb0bca94faa5e1,42,57),(0x306ad5504e0a522d8456,43,47),(0xbeb59678917ab9c0604,43,50),(0x1eb6f9d1ec161e0d95e1,43,54),(0x4abb793d43be71f9599,45,50),(0x16ec02da3a67793b6640,49,51),(0x245a2b3b342d27b27178,50,50),(0x2e144688fd45bd740227,50,53),(0x1e39e9792a93324a6f3c,51,54),(0x23f226887453454dc84a,54,54)]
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
theorem conclusion : AffineWireTree.Solves t143 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N143

namespace W113Vega13.C00.N145
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t145.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2cdedc6d9ecae9108e7ac,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020137020b04]⟩,⟨2,0x2272749f9ab0508708ae,0x1000100110200,[.raw 2 0x1fdf5ff 39 0x12f0207cf3703c2367d3404bf2d03902b0228172705bc23141e141d141a018c0d07b60308fe1b]⟩,⟨2,0xbb4be63a4c48ff59d8930,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x2994ef49bdd175140a0cc,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13902012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0xbd980c41ecc9d2429460,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b026439193832374b317d300628042701fa23461d3c191e160a1201e119]⟩,⟨2,0x278ed97b6e29c688a1558,0x1000010121100,[.raw 2 0x1ff775f 22 0x13202012a01290128012701261421461d141a01af11]⟩,⟨2,0x53d4245ebc0b68547aa74,0x100200111100,[.raw 2 0x37ff55f 29 0x12b027d3919383237193601c830032807276e1d14192817640301e117]⟩,⟨2,0x4a3f581afb0e645d82e8e,0x110101000210,[.raw 2 0x35ddff7 25 0x1330205370a320530052d0a23021d021a021804120a090f15]⟩,⟨2,0x12425dce2c57347486306,0x1001010110201,[.raw 2 0x1f775fd 18 0x138013401320130012d022302090e013102]⟩,⟨2,0x35353dc96ebd185a9adc,0x2101101110000,[.raw 2 0x375d5ff 10 0x138020b040130020304]⟩,⟨2,0x99de2473f4870e1d8b8,0x110210000111,[.raw 2 0x35f7fd5 19 0x13401330130012d02220207020d0138020304]⟩,⟨2,0x8eb3e1051a2fbf56f518,0x110210001111,[.raw 2 0x35f7f55 8 0x12d020104013802]⟩,⟨2,0xb404333b6c5f5e9ce9be,0x1010010000211,[.raw 2 0x1df7ff5 29 0x1300219387d373236193401c82b03270226141c0a190a17141101c817]⟩,⟨2,0x26171288072a4b4c50f6e,0x1010010000112,[.raw 2 0x1df7fd7 14 0x1300201380134012d022302030a]⟩,⟨2,0x31e0eb2289211b02a1a4e,0x2010010001111,[.raw 2 0x3df7f55 10 0x1300203040138020b04]⟩,⟨2,0xf89e9fc5adf5e95c1ce8,0x1110010000211,[.raw 2 0x15f7ff5 14 0x130020b0401380137012b020308]⟩,⟨2,0xddad260f8b49ded214ae,0x101201010011,[.raw 2 0x377ddf5 20 0x1340264396430192e042801271e201e1401c80f]⟩,⟨2,0x21a74ca912cf036cb2452,0x1101001011012,[.raw 2 0x177dd77 21 0x1360204390138013701320130022d0623021d0211]⟩,⟨2,0xfce064ff59c07adc21b2,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013902]⟩,⟨2,0x11ca2bec142ebf3e75ab0,0x111001210011,[.raw 2 0x357ddf5 27 0x12a02b62314200a1e481d0a1c141a0a160a13140d01cd15013902]⟩,⟨2,0x188df6ef63c155db60d0,0x1001011011201,[.raw 2 0x1f75d7d 16 0x138013701360132012d0a0133022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t145.length) := [(0x3e199b66a3c63df3b088e,3,38),(0x3bfdc289591d71377f630,3,40),(0x1df30eecde2d57d509002,3,42),(0x45f2e8a64a69bf42f8b2e,13,54),(0x1359418945a9bbdfa1d62,14,45),(0x17452dd4ed043402679c2,15,45),(0x6f9e22089c17176ab16d0,16,45),(0xbc201b8f93190b3c2d296,16,54),(0x47599b2ada2e65a0d3cf0,18,25),(0x6abd39c098bd55ccfaa,18,39),(0x60ac18434e5e5301f70bc,18,43),(0x14f9fd9c773c71d3a613e,18,54),(0x1c771ff5c917eb4106598,19,43),(0x1e40eddf8a374d56980f8,20,28),(0xfed06ad62598173c603c,20,32),(0xede227c3ea392aa83183c,20,35),(0x50ee0fe973cb623c89cd6,20,43),(0x27faea9748e56596100e4,20,46),(0x129017283b9f95755f04c,20,47),(0x30c5237f3cb5176c714cc,22,22),(0xbb0eed7393412be127e4,22,25),(0x355b3600c8874453aaed4,22,26),(0x89a040b2c1987a93b38,22,30),(0x1474c29548fdc8c93ecec,22,31),(0x1d09f0b5748a34d0619b0,22,45),(0x3e2b6838aa913585a7b74,22,50),(0x3fadbdcd2f3ec474fb49a,22,55),(0x87eeddbc3fdf9dc778d44,23,34),(0xaba58354f77bb945960,23,46),(0x1ed45e1b074d6b0f28d8,24,24),(0x2769191f6d8c84e052a3a,24,47),(0x1a22adc709ada600514b4,25,28),(0x22d0e5f4d1f6e37d80,25,29),(0x39009a1b9d241dfa7362,25,39),(0x5e8a40f23fd35898e51da,26,50),(0x13ad6f6c2953bd8818d5bc,28,29),(0xae0125738b149250ff8,28,30),(0x52ff4f91f7166f67a1dc,28,31),(0x77128713dff77167ea964,29,29),(0x1736a590fff7a90a3efd8,29,32),(0x48752750d1bb4ecd43c6,29,42),(0x9f8bef222590e4b56caba,29,56),(0x6a2603457ab4f09ac9e94,30,48),(0xa3b363fd70c118e41ac10,30,49),(0x24b7d373f21bb7550a710,31,32),(0x2ae47744f24b0448e278,31,40),(0x273412429bf8d191d0ff0,32,49),(0x292bbe7e81d22c482c1dd4,33,35),(0x3b6171806b5f7e1e6856a,35,38),(0xd1d5bef86325a5f9447a,35,39),(0x86e3cb78c3925f3d2dfc2,35,41),(0x434db4e63fe89bea45d0,38,50),(0x3a20c68e03923c0ae3f81,38,57),(0x13435dc68f1a74ce8700c,39,43),(0xa6bd146a9328228c059e,39,51),(0x106c5fb2d1114fb767c00,39,54),(0x2a07f4f02342906aece47,39,55),(0x11ac5339ff81361552005,39,56),(0x51bf88a8b67fbc6f3e09,39,57),(0x7af27466586f37899efe,40,45),(0x4a4188224f8c573a596c,40,49),(0x23d44d48422a54da2276c,40,50),(0xb4aae307e8328f0612c,40,57),(0x1c3df849fada78cba946f,41,55),(0x392558aa5c4e6d9938f64,41,57),(0x55e7ab08b822e4a3249b,42,45),(0xa8cabd257253ea64b827,42,48),(0x58a9bdd95939a83347ba,42,55),(0x4f2cb1943ef6cfcb2174,42,57),(0x13b154d76ac7f1adcf324,46,46),(0x428ee68c7bcec91b4198d,54,54)]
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
theorem conclusion : AffineWireTree.Solves t145 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N145

namespace W113Vega13.C00.N146
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t146
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t146.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4e993d6d309e9e23703b4,0x1000110121100,[.raw 2 0x1fd775f 17 0x1e32192c01290a240a1f0c183c0d013902]⟩,⟨2,0x4947ca49cc6c493bfc9b0,0x110101000210,[.raw 2 0x35ddff7 23 0x133020539053705320530052d0a23021a041804120f13]⟩,⟨2,0x6dde07f3163b0ad3ea94,0x1001010111201,[.raw 2 0x1f7757d 23 0x539053705320530052d0a23021a041804120f13013302]⟩,⟨2,0x2bd22bbf007d193a9b00,0x110101001210,[.raw 2 0x35ddf77 18 0x131020138013401320130012d022302090e]⟩,⟨2,0xc55fdb4280826a422c4,0x110210000111,[.raw 2 0x35f7fd5 19 0x13401330130012d02220207020d0138020304]⟩,⟨2,0x16e432e14e98ad57e3d82,0x2110010000111,[.raw 2 0x35f7fd5 10 0x130020b040138020304]⟩,⟨2,0x69c518c02aa8c78a2c2e,0x1010010001112,[.raw 2 0x1df7f57 14 0x13002030401380134012d022308]⟩,⟨2,0x150131d040738c0824800,0x2010010000111,[.raw 2 0x3df7fd5 21 0x1300223383236232b022802270620061806136411]⟩,⟨2,0x551661c4cf974e88c0d8,0x101101111200,[.raw 2 0x375d57f 29 0x19387d373236193401c82b03270226141c0a190a17141101c817013002]⟩,⟨2,0x30f1e80b23715a4eade,0x2101101111000,[.raw 2 0x375d57f 21 0x23383236232b022802270620061806136411013002]⟩,⟨2,0x2d6ab0e3c8ae3b9c60ec,0x110101020011,[.raw 2 0x35ddff5 10 0x1390224040132020904]⟩,⟨2,0x107d6331c6595d015942,0x1001010110201,[.raw 2 0x1f775fd 18 0x138013401320130012d022302090e013102]⟩,⟨2,0x130bbe7438619bb77ae8e,0x111011020011,[.raw 2 0x3575ff5 8 0x139020704012c02]⟩,⟨2,0x188edbd2ef4c29571e84,0x110201010011,[.raw 2 0x35fddf5 8 0x139022404013502]⟩,⟨2,0x945828eccdaf280969d6,0x111001020011,[.raw 2 0x357dff5 17 0x139021e32192c01290a240a1f0c183c0d]⟩,⟨2,0x762c72c8eaebe8c7a5fe,0x111001021011,[.raw 2 0x357df75 10 0x139020304012f020704]⟩,⟨2,0x34cfb7dbb7dc610a8a06,0x101101011012,[.raw 2 0x375dd77 14 0x13402030401380130012d022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t146.length) := [(0x1175f697009bcc804d05f0,3,13),(0x90cb18e8d2461bfcf8,3,27),(0x14aa5a24057bb2c9ab2b80,3,29),(0x26f208e6b51ad29baf4c4,3,30),(0x75941e3ee2164d2bf8110,3,31),(0xd049c8d2b4430b95ebcc8,3,55),(0x9faf33d3fd9675ea1822c,9,34),(0xb01427f0a807550551ae0,13,48),(0x512d2c2191cf3995d8724,14,34),(0xf0a77ff49b27f2999ae0,14,36),(0x1a1e828b9e017bcfd4d92,14,48),(0x33c1dc36efa7f732170e84,16,35),(0xbb03ef62bedf1a008b03c,16,45),(0x3a8934d07d81ee35e1460,16,54),(0xb521f5791ab4c4fc9e94,18,29),(0x17c3e952beda21a86de78,18,34),(0xa34d59e805749d5e62c,18,40),(0x1ca534439a2632954572e,20,45),(0x44f77869534f77da32a9c,22,34),(0x65a4700a86a30430cc21c,24,34),(0x27685808f7f06b53bf026,24,43),(0x6fc9ce4238af8fd000f04,24,45),(0x4c1fb850ddc3e0215b9d8,25,35),(0x87e54dca77888819c82,25,39),(0x25ef58be5d2d510021ea0,25,50),(0x13aea53f7e3cf04067a6a,26,48),(0x38069c1c4b109db4ff04c,28,36),(0xb03a4848650bc88a68990,29,34),(0x1d12db2a0a3b5e9a0b18b4,29,35),(0xb055d9372ee30edc01a4,30,48),(0x65733024287207ecdc3a,31,50),(0x18f054fa4c5d6812f114,32,48),(0x9ab4055e7f0e62629f60,33,48),(0x50ddf9427d49f5dc06aa,34,40),(0x13000d9288b13c7d373b50,34,53),(0x23d57b38eb42e2b1051b3e,34,54),(0x26cfed0bf3afd2728479e8,34,55),(0x290dc774e88f94d848035c,35,36),(0x14d320ca50324f98bbeb2,35,40),(0x2631ea7e31c0138403a508,35,50),(0x160df4e5dac989a1f87dc,36,38),(0x1a1898741c2189f8d3e7b8,36,45),(0x2920e07e56b59db0465ca0,36,51),(0x7336dd88217eaf5a24f54,36,53),(0x749c8c38e7baf4222e3f8,36,55),(0x58d647498d08cd5af1,39,39),(0x21db3bf4f27af1c83fd,39,40),(0x14bf6d363a06ebe10ccd5,39,50),(0x19d5926dd24bb0841b723,39,51),(0x69040a0e09df07ea0b9e,39,52),(0xd91dd25dca51c832b5ca,39,54),(0x16248d8fe847a4820a09c,39,55),(0x964d33b8a1d51b80ca57,39,56),(0x2162c1fdbf7409dfdcae,40,45),(0xfccbc458aaa04e12d57,40,49),(0x56b34ac8c2be6ede09dd,40,51),(0x6d0d3927ffd0045164f9,40,52),(0x3bab804a64724671f3d0,40,54),(0x657f099eb71133ce5f1de,43,43),(0xc31a75ac8d7b4fecd2fc9,43,47),(0xc070fcd2ca4eca36c4980,43,48),(0x276c278ece7aa07e5a0d5,43,50),(0xaf6d1046aa2c9ca5595ce,43,54),(0x1b9b044a5fb4158f09359,45,45),(0x363aceec7ddd6c2bcd9f,45,46),(0x27a3552a06660a050677d,47,54),(0x4b8c37378ceff55192eff,48,50),(0x7743ce6a06f07f3c999e8,50,50),(0x27fb9fa33172b24b86fb66,50,53),(0xa1d877426ac1bb74afce0,50,54),(0x65a15867d52acb951485c,51,51),(0x9ff1a52ab1c0aa569530b,51,54),(0xf375f61003bbc3eac1772,52,56),(0x10eb8f4cbf088426608570,53,53),(0xb477a16d19f05911abdab,54,54)]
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
theorem conclusion : AffineWireTree.Solves t146 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N146

namespace W113Vega13.C00.N149
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t149.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x2effd,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0x52599,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013302]⟩,⟨2,0x2d094,0x100100121100,[.raw 2 0x37df75f 27 0x12b020a35053205310530081d041902180217020e020d0a030f17]⟩,⟨2,8089,0x1000010121100,[.raw 2 0x1ff775f 22 0x13202012a01290128012701261421461d141a01af11]⟩,⟨2,0x1cc77,0x1001010112001,[.raw 2 0x1f775fd 6 0x13302013102]⟩,⟨2,0x27005,0x1020010101100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t149.length) := [(10419,0,0),(20648,0,1),(22197,0,2),(21736,0,3),(20399,0,4),(20976,0,5),(20884,0,6),(20558,0,7),(22133,0,8),(19976,0,9),(21015,0,10),(21681,0,11),(20941,0,12),(10210,1,1),(20473,1,2),(22210,1,3),(21567,1,4),(20425,1,5),(20976,1,6),(21569,1,7),(21744,1,8),(21322,1,9),(21528,1,10),(21852,1,11),(20628,1,12),(9814,2,2),(20227,2,3),(21145,2,4),(20930,2,5),(21035,2,6),(22037,2,7),(21012,2,8),(22996,2,9),(21219,2,10),(20443,2,11),(21724,2,12),(9787,3,3),(21588,3,4),(21573,3,5),(21803,3,6),(21457,3,7),(19472,3,8),(21749,3,9),(20551,3,10),(20091,3,11),(21716,3,12),(10764,4,4),(20983,4,5),(21284,4,6),(21054,4,7),(20784,4,8),(20735,4,9),(21298,4,10),(21460,4,11),(20489,4,12),(10415,5,5),(20658,5,6),(21246,5,7),(21650,5,8),(21661,5,9),(21482,5,10),(21340,5,11),(20932,5,12),(10799,6,6),(21222,6,7),(21623,6,8),(20070,6,9),(20695,6,10),(21881,6,11),(21229,6,12),(0xf61d8,6,29),(0x3a095,6,39),(0x11252e,6,47),(0x32bda6,6,52),(10220,7,7),(21043,7,8),(19667,7,9),(20795,7,10),(21383,7,11),(20844,7,12),(10122,8,8),(21127,8,9),(20267,8,10),(20163,8,11),(22151,8,12),(9981,9,9),(21699,9,10),(0x18815b,9,11),(19904,9,12),(0x72dfba,9,34),(72987,9,40),(0x322db9,9,52),(10682,10,10),(20440,10,11),(20833,10,12),(10293,11,11),(21717,11,12),(86606,11,24),(0x3cf87,11,25),(0x1f72c,11,31),(0x4f9609,11,49),(0x4e1d2,11,51),(10642,12,12),(0x1f642,13,25),(81737,13,49),(0x7c183,14,34),(399,14,47),(0x7c991,14,51),(0x45bf0,14,52),(23381,18,25),(74882,18,27),(0x8a86b,18,50),(82928,23,29),(0x55c36,23,53),(0x81ebf,24,43),(0x1ca8f,25,29),(0x50ba6,25,35),(32928,25,47),(0x215aa,25,48),(0xf7838,25,49),(0xe7dfa,25,53),(9595,27,39),(0x28032,27,47),(0x361c4,27,52),(35919,28,29),(0x21c46,29,29),(0x3d8f5,29,31),(0x9b23a,29,43),(0x1b6fa,29,46),(0x6fc2e,29,49),(0x5e718,29,50),(17727,29,51),(58913,31,47),(0xbf739,34,35),(0xad8a5,34,45),(0x33ddb3,34,50),(0x5d8f8,34,53),(0x88132,35,36),(0x80e46,35,47),(78181,35,48),(0x2bdf33,35,52),(0x4b2c6,35,53),(0x53923,36,49),(0x97304,36,50),(0x78400,37,51),(18228,39,45),(67401,39,47),(7711,39,48),(33233,39,50),(45726,40,45),(0x715d0,43,47),(0x1712f9,43,48),(0x12503c,43,49),(0xe2a84,43,50),(0xc96c7,43,53),(0xccf9a,45,47),(0x128a4b,45,48),(0x1b2594,45,51),(0xb8ae6,45,52),(0x43ef2,46,53),(0x10dc43,47,51),(0xd72cd,48,48),(0x35ae3,48,52),(0xdcb42,49,49),(0x19cd55,49,52),(0x37ea4e,49,53),(0x59ab3,50,52),(0xcc22c,51,51),(0xb8232,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(424,![3,-14,-40,-6,-16,39,25,15,21,-40,32,-39,-40]),(41369,![2,0,-1,0,-1,-1,4,1,2,-4,-4,2,3]),(275,![20,-3,-8,-1,-9,-12,36,13,22,-40,-35,20,35]),(226,![25,-27,24,-20,-40,11,-23,-13,26,12,1,-17,17]),(472,![5,-40,-37,26,6,-26,-7,30,33,37,15,19,0]),(758,![28,12,-34,-40,9,6,14,19,-29,36,-10,-25,22])]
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
theorem conclusion : AffineWireTree.Solves t149 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N149

namespace W113Vega13.C00.N152
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t152
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t152.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x50ec7b9a513e3156aacb6,0x210010001110,[.raw 2 0x3df7f57 32 0x137027d3601c82f022a03280526141d1e1c1e1b32193c130196121e0e048d19]⟩,⟨2,0x30041a1f790978686ee30,0x110010001210,[.raw 2 0x35f7f77 12 0x13702012f02090206020008]⟩,⟨2,0x22f562cbcf4c40e55fd2e,0x110101001120,[.raw 2 0x35ddf5f 21 0x13102053705360a33052f021d0419021402130f11]⟩,⟨2,0x8ac65d5b97cac43bda9c8,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0x5d52c991112f7d0b7210e,0x110101020110,[.raw 2 0x35ddfd7 30 0x19637643101e12f0227032632211e203c1d1e1b3c191e0d02ac17013302]⟩,⟨2,0x32ec480bc425fbafbbbe,0x100101111200,[.raw 2 0x37dd57f 10 0x12b0206040130020904]⟩,⟨2,0xa24515454edfdfbac6ba,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0xbc61bcf7f44d3e3d0e70,0x101101111200,[.raw 2 0x375d57f 10 0x12b0209020606013002]⟩,⟨2,0x568ed56e0d6858a75de0,0x1000010121100,[.raw 2 0x1ff775f 22 0x13202012a01290128012701261421461d141a01af11]⟩,⟨2,0x3e74e1c17be3f721376da,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201360209020606]⟩,⟨2,0x2435e9434e420d0032c20,0x110101020011,[.raw 2 0x35ddff5 21 0x53705300a240220041d021902120a0f0132020904]⟩,⟨2,0x3cb509bc98262ef88f398,0x1001010110021,[.raw 2 0x1f775fd 21 0x53705360a33052f021d0419021402130f11013102]⟩,⟨2,0x10ebcb43ec66e553090fa,0x1010010121100,[.raw 2 0x1df775f 30 0x2c53232317d3001fa2e05280327022664230a201e16500d03c217013502]⟩,⟨2,0x1036c12ce95fd536d1ed2,0x10100121100,[.raw 2 0x3ddf75f 21 0x12e020a370535052f021902170212020e020d0a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t152.length) := [(0x10b5806af6a855fc3cecc,3,42),(0x6a0a85d532ac9506a559c,6,39),(0x2f0f64c091bb1019d1022,9,39),(0x1d18a1036fb30ad7256f0,13,18),(0x51f7d8839bbe83ee67f8,13,26),(0x3e4c7e2655f434d75c938,13,43),(0x4e5998cd47790226649dc,14,18),(0x17cce18c71c68e2f6d9dc,14,19),(0x3f317a107c55c32d00b50,14,55),(0xd3f48bcc6d3b59485c6,15,44),(0x308bc399e313e7af5bc78,16,17),(0x6e8ea9e4063d2cc0d0064,17,19),(0xa7aadfa17c2b96f634c,17,39),(0x9bef8568507f8ba6dc016,17,44),(0x2f75df38a7e1a9ba4b6e0,17,55),(0x7e6713d8c000ec11888c,18,18),(0x639fdc8c444ab9e1946a6,19,48),(0x137d2f09ce641fb5d69a4,20,27),(0x5e793511628092fecca00,20,32),(0x888eade30dd1c8babd672,20,54),(0x4c1ddb0032ed19fdcfe0,21,24),(0x1297f17c646e8a51dfc98,21,29),(0x1a1d8a1b2a2e8e026c8,22,38),(0x28dc5ea59890d8358a6c,22,40),(0x1ed829137c6cb631ea0b6,22,43),(0x4c34d2d3fef8f01e089ca,22,54),(0x73ba5597fc82c716bcc,23,27),(0x121a2af186c7e5dbc29da,23,40),(0x1d587b2106fe689f18474,24,24),(0x26e5c7359e3de0034c82,24,39),(0x1bb7fb3415495dec30240,25,27),(0x127d59f89e45c9c97868,25,38),(0xc2453766ba4e3b7dfb06,25,41),(0x75e81d24adc86bd6a9440,26,35),(0x5db18171125428737f806,26,47),(0xa7f6970ab7c53c6e78268,26,48),(0x17077495e4bc98fd18946,27,39),(0x3dfc3052ca910407ca96,27,40),(0xd18151ea7974efe656f0a,27,46),(0xc3ce49ab1f63372d0460,27,48),(0x35c0c3fa3e7a88e0b5366,28,47),(0x319ce6090cf174f8870e0,29,29),(0x7ef1b8eb7c2a86a335db4,29,33),(0x14d8ab14a91945553e2be,29,42),(0x1a76ab1f22aab9e181362a,31,48),(0x244290c4b0d88455fcb38,32,33),(0x54a51e480cac101fbcf14,32,44),(0x3e4c7e2655f434d75c938,32,46),(0x3545f995a6fa6aaa64440,32,49),(0xdec818ae063d46eba350,33,33),(0x163ba0f5c531b7fb95758,33,47),(0x2d42333d2ef64a5a2da2e,33,54),(0xe56980df21585d6d03c8e,33,55),(0xe901eb911b312fd55384,34,38),(0x1249bfe5caf5b7cdeb310,35,39),(0x567afa58abe3c86b77cd0,35,41),(0xf676b43e06851d53643,38,43),(0x1496d3e9520918179bc47,38,46),(0x62477c086b400fe900a,38,47),(0xee030768f385bd99ea9c,38,53),(0xe3c8a4e4744eb46a62b7,38,55),(0xac16641dbbbb3de8b491,39,43),(0x32e450c40abb48c3b1aa,39,50),(0x90484283a01f036f17e0,39,55),(0x107f4ac061588c388385b,40,45),(0x10eacb800c85602daefea,40,49),(0x8fbeb561c56a28c6e608,40,53),(0x92aa64b3a312011b9a8e,40,55),(0xc40d74dbbc49bda113ba,41,46),(0xb01a14773a4664de144a,41,47),(0x503c2d1dc4d1821f3778,41,48),(0x18d1ca2983b1c8e98eaa1,41,49),(0x9ded0d3b96c13c9e2713,41,53),(0x100a9db4a0e195463f078,42,44),(0x2bdb4c65201a6c5f99232,42,48),(0x288a9331a90ff96a7541,42,51),(0x1bcb1872b2102a6c7aeca,42,55)]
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
theorem conclusion : AffineWireTree.Solves t152 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N152

namespace W113Vega13.C00.N155
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t155.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3ca9fd1db2a03c3b60fa9c,0x2110010001110,[.raw 2 0x35f7f57 6 0x13902013702]⟩,⟨2,0xfe4cf88aff207fbbe37784,0x110010000112,[.raw 2 0x35f7fd7 10 0x1360201370133013106]⟩,⟨2,0x142e2504a0b31a0347c7460,0x110210001110,[.raw 2 0x35f7f57 6 0x13402013702]⟩,⟨2,0x2257060ff11d75a12f54266,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0x7f7851b43eb467cac20e98,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013302]⟩,⟨2,0x7219f49b522a4bd5c80708,0x110101001120,[.raw 2 0x35ddf5f 19 0x13102053805360a33052f041d041902100f0f]⟩,⟨2,0x14bf450bb11477be45b40d6,0x110101020110,[.raw 2 0x35ddfd7 24 0x4b364b3264314b2f0227032614213c1d1e19019613013302]⟩,⟨2,0xa81ff5c197ee327e5d409c,0x1000010121100,[.raw 2 0x1ff775f 22 0x13202012a01290128012701261421461d141a01af11]⟩,⟨2,0x3b2aa049c5a306c902002,0x101101111200,[.raw 2 0x375d57f 10 0x12b0209020606013002]⟩,⟨2,0xea29d0c9579f3de25cbe42,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201360209020606]⟩,⟨2,0x88b6f48be9b0274c9b0208,0x1001010121001,[.raw 2 0x1f7777d 24 0x133024b364b3264314b2f0227032614213c1d1e19019613]⟩,⟨2,0x8b99fa45c818651c93ca02,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0x2cc2bb7ae1a32b67ab42d4,0x1010010121100,[.raw 2 0x1df775f 32 0x193901af321931323001962e03280127012632230a160a15280d01fa19013502]⟩,⟨2,0x1b37612dafa6de31be3844,0x111011000211,[.raw 2 0x3575ff5 10 0x1360209020606012c02]⟩,⟨2,0x115fb3c646f4febe3400718,0x1001010110021,[.raw 2 0x1f775fd 19 0x53805360a33052f041d041902100f0f013102]⟩,⟨2,0x1a95b6c8feeea58dce37cc,0x1001101111002,[.raw 2 0x1f5d57f 10 0x1370133013106013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t155.length) := [(0x1614ac2583053e5295bdba,3,39),(0x1f836cb0f991d0c435e3f7e,6,39),(0x18d23a538ef7eedf52b9ee0,9,39),(0x519c6a6b592ab14b0d9297c,13,35),(0x1f1b3230e1faf0902e2d19e,13,43),(0x3995608802d0b4824ae04,14,18),(0x23ada75b72ab86354d98594,14,34),(0xfaa9ac2d22b3ec327fd974,14,36),(0x1538eab782fae0632bb7552,14,57),(0x33c2169d61e7351161986a8,16,35),(0x7a4779c36e5b27ece4bb50,17,43),(0x3875431d886f659eb6884d0,17,47),(0x2e7df51a7a2142bc9fbeb22,17,57),(0x653ba8fb9e7e9f164f57a0,18,18),(0x2ed7231133f2828722b360a,18,57),(0x252eb0f8e619122deaa90fc,19,29),(0x1277fd5e4576e046b13de80,19,35),(0x1ca023924a4c539633f6600,19,47),(0x17ebfebff7652e6fe4ec80,20,29),(0x5ab0da4694bf10632dce844,20,54),(0xe4f30498f1080671440afc,21,29),(0xc57dc4ba5010008c32e236,21,51),(0x40abddff5464ed0b8cac64,22,25),(0x123b49fde0c79a7cff48770,22,43),(0x1441db1d0db32e226bab034,22,54),(0x2699a8589bb8aeda22808c,23,24),(0x7126000ec734547eea2c74,23,40),(0x89ed5366dd24a5c657aec,24,40),(0x2c472874ef1a8e99c0c6fcc,24,46),(0x5b4ae972a0d64dc39d05c8,25,25),(0x10f1bfc848346d144cff468,25,46),(0x2543f2b19e6bcf9bb97bbc4,26,47),(0x1fec1fb47dd75aa8a41b6d4,26,56),(0x1f840e55d30495ce7fe1c40,26,57),(0x19f97e21972f17a9be30cc,27,39),(0x18c0972204ecb462139308,27,40),(0x2eba815c8fb16adcdbf3fc2,27,48),(0x1c510ae220c8b6bed052fec,28,29),(0x16a5d6a2f633ddea41ed468,28,47),(0xcd65339052e9ace6efe856,28,57),(0x86ee167938c2c83fe9e5a0,29,29),(0x950a69fe77de9489986ae4,29,32),(0x1b6ebd57933c8fb31ab856c,29,33),(0x29d367290886de3735ea70,29,38),(0x6a2470d0e8efc1b13f084,29,41),(0xef3f895bcbee8b1b1f794,29,42),(0x391b580519d71104592bbe0,30,46),(0x2bbf467f351a6891b879254,30,49),(0x10c94fc4eaec7c8aea1ce0,30,50),(0x23d5ccab5f5962cafff0030,30,56),(0x445cf5d6ad6571b26f391c0,31,48),(0xf7ff0fff0a199042bc2116,32,46),(0x16d99732fe04cb27fc03e10,33,54),(0x4f31473259dbf76691e9bf0,33,57),(0x117b112255d3f1f9d145fdc,34,38),(0xd83ed257fc66e28aa3e456,35,41),(0xc6951815a050401f33b2e,36,38),(0x2335dc05aa70915409a99e,38,46),(0x4389ba419034e1b9a36e56,38,49),(0x174403cae9f3444a92d043,38,52),(0x626eb16cb810c78a167385,38,56),(0x30c53033bbe185785731a,39,45),(0x4e7e33a8df07c0c4e6676f,39,49),(0x41755c8645e30a15c3e2cc,39,50),(0x51a61582a724849560bf0b,39,53),(0x1158fec72c4378753f6d70,39,54),(0x5551131fe6debfd3f6ed2,39,56),(0x1da65ddf5fe130ba551eb4,40,49),(0x4ab51a9fad38f4399f0a51,41,48),(0x6a3440e72be8e4a8ac797b,41,49),(0x6259de6d1780281d6a78b0,41,50),(0x56dfae84b85cc17da753a6,41,56),(0x2a3db44aeccfc6b20b8d34,42,48),(0xffbf2dad7fc2f979fe4ca,42,57),(0x15e5e269df12c7bfc145e02,46,46),(0xbbb8a8e6cb978adfa6d87c,54,57)]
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
theorem conclusion : AffineWireTree.Solves t155 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N155

namespace W113Vega13.C00.N156
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t156
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t156.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x6c345f3bb3d60e761a,0x1110010000112,[.raw 2 0x15f7fd7 12 0x130020b0401390133013106]⟩,⟨2,0x50277c8b3dd6d2605c,0x1110010201110,[.raw 2 0x15f7f57 10 0x1340223020c06013902]⟩,⟨2,0x54920b39515e2b48c0,0x1010010000112,[.raw 2 0x1df7fd7 31 0x1300219390a38233519331e310f2d0a2b01283223021f021c04120411411b]⟩,⟨2,0x1bc1a8150642a9eb5a,0x1010010001112,[.raw 2 0x1df7f57 12 0x13301310130060139020b04]⟩,⟨2,0xf69351fe59d98dc7c4,0x1001010201110,[.raw 2 0x1f77f57 32 0x138022d39373614312330142f04285a246e231c20161d04190a13041201871b]⟩,⟨2,0x846452b18dc9be2cee,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0xbaf1f62becd183a8b4,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201360209020606]⟩,⟨2,0x942123da9b26dc184,0x111011000211,[.raw 2 0x3575ff5 10 0x1360209020606012c02]⟩,⟨2,0x362a1059efc854bbe,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1300209020606012b02]⟩,⟨2,0xd879c3fae9170e616,0x110101001120,[.raw 2 0x35ddf5f 19 0x13102053805360a33052f041d041902100f0f]⟩,⟨2,0x7b4000f91061d228d8,0x110210001110,[.raw 2 0x35f7f57 6 0x13402013702]⟩,⟨2,0x59f12cef2a01a5fc16,0x1110210001110,[.raw 2 0x15f7f57 8 0x134020c04013902]⟩,⟨2,0x5b84c0af5e04ac1fae,0x110101210001,[.raw 2 0x35dddfd 32 0x2d39373614312330142f04285a246e231c20161d04190a13041201871b013802]⟩,⟨2,0x49a01f6c9a62fdc236,0x1001010110021,[.raw 2 0x1f775fd 19 0x53805360a33052f041d041902100f0f013102]⟩,⟨2,0x9cec3478e834daf59a,0x1001210110001,[.raw 2 0x1f775fd 27 0x3239323819363235193419333230322f012904280a186417013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t156.length) := [(0x17e45753d2d92622348,3,40),(0x10ac426cd442e76abc,3,41),(0x339cb6a9642693a8e0,9,41),(0x13f20cb0e3d26eda10,13,13),(0x15ab3ae3c384091f678,13,18),(0x390e7b0ab77c1eb8c8,13,48),(0xd37ceb86f39d608ac0,13,49),(0x295d39efcae93e78120,13,56),(0x342e07a71696717560,14,16),(0x5a37075d7deb2407de,15,49),(0x5c3660f7824f0a4224,16,29),(0x10f5f7c2a46af3d2514,16,49),(0x43701f8ff2693f3f95a,16,50),(0x7dcb22075b405abd7a,16,54),(0x13baaddb76734995f3a,17,44),(0x413f8576e0c8879d78,17,47),(0x7b206abfede9e93750,18,18),(0x133d10adfd2c8c70a48,18,48),(0x748fbf85cadc50e86c,19,50),(0x487b6930c8dccd3ac2,19,54),(0xa2398e756c991f0118,20,50),(0x1a6b1f076e3129decdc,20,52),(0x2048d211c4694b19b34,22,54),(0x801a2c42b13be3673c,24,25),(0x14c280942601c819d80,24,51),(0x22007f36d42817d7406,24,56),(0xb3e8a3e7c890a60f0,25,39),(0x3a3d22232087d1ee80,25,46),(0x2c69034c287c1e16178,25,48),(0x37e29967ccabbe5670,25,57),(0x140b4924eff5023ddfa,26,47),(0x1160e8e9b67b7e7c2dc,26,48),(0x11432db171c8585892e,26,50),(0x2aa8653111cca07539a,27,48),(0x259cacc97c1e2dc468,29,29),(0xdb2a7ba93dfb05514,29,32),(0x165b73825ff1711a5c,29,38),(0x170b8d98c0e185c70e,29,39),(0x404c0be570a3773b66,29,41),(0x3c185d72f7b0f788508,29,43),(0x1584c5670658ad026d4,29,54),(0x81e09171aa5fcae26,30,48),(0x3acd6448829ae1c90,31,39),(0x11eddaaa06800858f6c,31,48),(0x16e04cd19bc81a458e2,31,49),(0x617623a2dd19f816fc,32,47),(0x12c78adcb228c730398,33,50),(0x12fb17a98fa735aa09c,33,54),(0xcbabefaf8c1f0ac9a,34,38),(0xa857deda2c946b3ed6,35,38),(0xaa533589464d018cea,36,38),(0x672af8f0663d5701b,38,40),(0x289e850e6599b40ab0,38,48),(0x30d12cd9239baceb55,38,49),(0x58bc395b0c3b1c007,38,52),(0x286d85edb0d36e841,39,39),(0x5fd37f52a9030a8be,39,52),(0x4130799773c7ff6915,39,54),(0x454a6db30b29711f85,39,56),(0x61f586baa533c5a195,39,57),(0x7436a60fd873d97f,40,40),(0x25277f8001989c1ef,40,45),(0x401111e4e8ccdb7732,40,48),(0xe783e7e230749c94d,40,50),(0x1efe28ea7721e9de5,40,51),(0x706ff1ee7a5ba904ca,40,54),(0xd64b3313acc79181a1,40,57),(0x293653753cdd97a940,41,48),(0x1bf459bdb3cc3cbe8a,41,50),(0x1d5d1cf83bfb6d3884,41,51),(0x49f6fe92618c30e66,41,54),(0x621b99f04170bab170,41,56),(0x37a3c0fee9671950,42,48),(0xf901321b372f3db9be,43,44),(0x11f38a87e109687ac1e,46,57),(0x24e0c1cfce48389357c,57,57)]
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
theorem conclusion : AffineWireTree.Solves t156 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N156

namespace W113Vega13.C00.N157
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t157.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x6c7512e44c5d8a2,0x110010000112,[.raw 2 0x35f7fd7 10 0x1360201370133013106]⟩,⟨2,0x843e9ea23418028,0x101101111200,[.raw 2 0x375d57f 10 0x12b0209020606013002]⟩,⟨2,0xe93c123cbc2d8e4,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0x714af39a82b71f2,0x110101000112,[.raw 2 0x35ddfd7 10 0x1370136013106013302]⟩,⟨2,0x1145d94748445678,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013302]⟩,⟨2,0xfcf54862f57c3ce,0x110210001110,[.raw 2 0x35f7f57 6 0x13402013702]⟩,⟨2,0x204d35166fdc803e,0x110101020001,[.raw 2 0x35ddffd 10 0x1380201320209020106]⟩,⟨2,0x151335f580ae896c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201360209020606]⟩,⟨2,0x6dd32fd3948cc70,0x1001010121110,[.raw 2 0x1f77757 10 0x1320209020106013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t157.length) := [(0x2d21992fd027a32,3,40),(0x6a3fc5b6b8ee48da,3,43),(0x954b123fd462e4c,6,39),(0x2f2edbae4acd8034,9,16),(0xda88d7fd0a375b48,9,34),(0x4750474cc6f6aa4e,9,43),(0x2f8569cbc1cb4570,13,18),(0xc9b88fdb8e284c,13,43),(0x1198dd3ae8f8e3d2,13,47),(0x5035c06c85b8df02,13,49),(0x27bc4257162428d4,13,53),(0x2a251f4e61230d84,13,54),(0x1d9cd423f73ca2a4,14,34),(0x4676dacb03489840,16,35),(0x5512e43afcf594c4,16,49),(0x3c656a455157d65c,16,54),(0x4ed16877ef98ce,17,39),(0x962048f2e94729e,17,43),(0x37345300634d93a2,17,44),(0x6c3a93b17d3c13b0,18,35),(0x18fa273105c0ec3c,18,48),(0x2b98a2680290f44,19,49),(0x24015259e8e936f8,19,50),(0x313080b7d56383f4,20,35),(0x9a7564e87b2aa3e,21,52),(0x2fa308ae37e09fdc,22,54),(0x2cd315100036cf2,22,56),(0xc6aa8df32dc900,23,39),(0x1043db8e0fbbf1b2,23,51),(0x364c1cbc3228557c,24,34),(0x438f5d63cc89076,24,39),(0x3f48ff3ce4acd55c,24,52),(0x32c8547f3f23a754,25,29),(0x21dce179b0f57e,25,38),(0x5df2598cb74ebda,25,39),(0x19dfb9527323eefc,25,46),(0x15539bb82116de96,25,48),(0xad6a791186b87f80,25,50),(0x32be13f6c9a52c1e,25,54),(0x16aaaad00e547438,26,35),(0x9627b6986f655fa,26,43),(0x2477951401c5312c,26,50),(0xddd7501dd7318f8,27,29),(0x2752cdfc75bc9f6,27,39),(0x17cc555616e1a71c,27,52),(0x10f9c366aa61aa9c,29,30),(0x255fdb228afca70,29,39),(0x45ef1fa8fab9d2,29,42),(0x2542df88d1571f06,29,43),(0x22c9e18e17dea3fa,29,53),(0x7aa616ea5092604,30,49),(0xc2f3c7faaa91cd4,30,51),(0xdb0cdd1c5b262b8,31,35),(0x234e7d4c8fbc1338,31,49),(0x162e058caa4eca6,32,39),(0x960431c11f019d0,32,49),(0x755f26d548f43ee,32,52),(0xa3a960986ae28c,33,39),(0x5b0e3ee886bb618,35,42),(0x41d452f5a56bb184,35,45),(0x219d80f22b93ea6,38,51),(0x17a8c0fc926af53,39,47),(0x6ccbbba1ea0c56e,39,49),(0x3a2b341b9707a61,39,56),(0x42e6d2e5e56188,40,40),(0x2ef2370fa0c1540,40,46),(0x5d8fc669d28b59d,40,48),(0x5efba444ae44d8,40,51),(0x229b533e737abb7,40,56),(0x310e9193dcd9927,41,49),(0x136896f0f97fb0,42,49),(0x78c540b3a06a1724,43,44),(0x1e9e6ec18a32a349,43,49),(0xe4b3ec85e43d31b,44,50),(0x74ea42c7be35093,46,52),(0x10fc32052d33f0e11,46,56),(0x1dfbb51e52fcb4,47,47),(0x26fc569499ef300b,48,48),(0x5e3dba4ac4e55898,48,54),(0x6701fc288f0ddee7,49,54),(0xb12e4053023853e,50,51),(0x13803677b61ba0d3f,50,52),(0x40bae1b8640e53a4,50,53)]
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
theorem conclusion : AffineWireTree.Solves t157 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N157

namespace W113Vega13.C00.N158
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t158
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t158.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1f0ad,0x2110010000111,[.raw 2 0x35f7fd5 8 0x130020b04013602]⟩,⟨2,38112,0x2010010000111,[.raw 2 0x3df7fd5 8 0x130020136020b04]⟩,⟨2,77191,0x1010010000112,[.raw 2 0x1df7fd7 12 0x1300201360135012d022308]⟩,⟨2,0x43ec5,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0x2ef1c,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013302]⟩,⟨2,47503,0x2101101111000,[.raw 2 0x375d57f 8 0x136020b04013002]⟩,⟨2,23962,0x1001010112001,[.raw 2 0x1f775fd 6 0x13302013102]⟩,⟨2,71143,0x110110001120,[.raw 2 0x35d7f5f 12 0x13402013601350130022308]⟩,⟨2,9892,0x101101010021,[.raw 2 0x375ddfd 12 0x13502013601340130022308]⟩,⟨2,0x20d98,0x1010010101120,[.raw 2 0x1df775f 12 0x13601340130022308013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t158.length) := [(12535,0,0),(23366,0,1),(23832,0,2),(24205,0,3),(24482,0,4),(23404,0,5),(23398,0,6),(24085,0,7),(25138,0,8),(23317,0,9),(24149,0,10),(24095,0,11),(23475,0,12),(12390,1,1),(24012,1,2),(24021,1,3),(24564,1,4),(24154,1,5),(24450,1,6),(24113,1,7),(22870,1,8),(24387,1,9),(24173,1,10),(24177,1,11),(23991,1,12),(12053,2,2),(23937,2,3),(23652,2,4),(24394,2,5),(24250,2,6),(24091,2,7),(23974,2,8),(24225,2,9),(24105,2,10),(23811,2,11),(24177,2,12),(0xae328,2,52),(12028,3,3),(24327,3,4),(23979,3,5),(23981,3,6),(24108,3,7),(24029,3,8),(23920,3,9),(24088,3,10),(23962,3,11),(23838,3,12),(47388,3,39),(13049,4,4),(23004,4,5),(23592,4,6),(24195,4,7),(23548,4,8),(23325,4,9),(24355,4,10),(24405,4,11),(22791,4,12),(12317,5,5),(24432,5,6),(23847,5,7),(23784,5,8),(24748,5,9),(23753,5,10),(24197,5,11),(25093,5,12),(12228,6,6),(23895,6,7),(23374,6,8),(24678,6,9),(23847,6,10),(24281,6,11),(24845,6,12),(0x44c295,6,52),(11950,7,7),(23919,7,8),(24166,7,9),(23880,7,10),(24412,7,11),(24352,7,12),(12853,8,8),(23555,8,9),(23905,8,10),(23921,8,11),(24101,8,12),(12279,9,9),(24066,9,10),(23774,9,11),(24424,9,12),(0x2f43d5,9,34),(0x38d91e,9,52),(11932,10,10),(24348,10,11),(24194,10,12),(11751,11,11),(23312,11,12),(0x333137,11,49),(0xeab0d,11,51),(0x10781b,11,53),(12105,12,12),(0x281ac,13,43),(13771,14,48),(50232,14,52),(0xac3e4,18,50),(71761,24,47),(51553,24,54),(0x10d178,25,35),(3705,25,40),(0x57d20,25,47),(78878,25,48),(69433,25,49),(0xdac44,25,54),(5499,27,40),(0x5393b,27,48),(4884,27,54),(0x1d4c34,29,35),(0x77c86,29,43),(0x8ef40,29,45),(0x4ba5a,29,49),(0x3082d,29,50),(0x3c0c7,29,51),(0x715ba,29,52),(0x138335,29,53),(0x4251e,31,35),(10776,31,39),(8346,31,40),(0x235ad1,34,45),(0xbb8b5,34,46),(0x9daac,34,48),(0x2f3085,34,50),(0x7e0d3,34,51),(0x6aaab,35,35),(0xba562,35,46),(0x3dff2a,35,48),(0x167217,35,49),(0x1f4f4f,35,51),(0x28d5be,35,52),(0x2c1566,36,49),(0x3bcf3,36,50),(16928,37,48),(13462,37,49),(45398,39,45),(77785,39,46),(19502,39,48),(18285,39,51),(0x1be14,39,53),(24631,40,45),(8914,40,46),(1266,40,50),(6856,40,51),(58452,40,53),(0x4c1bb,43,43),(0x33178,43,49),(0x13f9de,43,50),(0x2ddec,43,53),(0x10715d,45,48),(0x148743,45,51),(0x5c33f,45,52),(0x1ac7bf,45,54),(0x7afdd,46,46),(0x443e0,46,54),(0x26b8e,47,49),(0x31a19,47,51),(0xe70de,47,53),(0x3fe1d,48,48),(0x1d8692,48,52),(0x1646ab,48,53),(0xdfb37,49,52),(0x26a6e6,50,52),(0x51c27,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(776,![2,3,12,6,4,-23,-22,-23,-4,12,-21,40,40]),(445,![16,-29,3,-2,-34,7,-7,-3,40,-3,-4,-7,12]),(2643,![34,-12,-11,6,40,-32,-28,1,21,-28,4,6,-29])]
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
theorem conclusion : AffineWireTree.Solves t158 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N158

namespace W113Vega13.C00.N160
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t160.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x388987092ee2ee00a7bd2,0x1000210101100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,0x17271ac931c2465e5737c,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0x9db6746f4b0d8dd6a2f4,0x101101111200,[.raw 2 0x375d57f 10 0x12b0209020606013002]⟩,⟨2,0xa89d6cb794dbddd26442,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13502012902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17]⟩,⟨2,0x1cce8c3a6310e414d11a,0x110101000112,[.raw 2 0x35ddfd7 25 0xa350a340a310a30052b0a23021f061d021b0a0b0f15013302]⟩,⟨2,0xf2debe0f9c4386db580c,0x1000010121100,[.raw 2 0x1ff775f 22 0x13202012a01290128012701261421461d141a01af11]⟩,⟨2,0xae8b459c0ba204ff22b0,0x110101200110,[.raw 2 0x35ddfd7 19 0xa350531052f1423021e061d020e0a0f013302]⟩,⟨2,0x139a8746c46cb0cafbb62,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0x47f3e2dd99772fb1e0fe,0x1001010110201,[.raw 2 0x1f775fd 25 0xa3405330a320530052b0a22021d041b0218020e0f15013102]⟩,⟨2,0x69ada8f160e01d6536a4,0x1001012110001,[.raw 2 0x1f775fd 8 0x134020704013102]⟩,⟨2,0x587efeee4a35c35a3f0e,0x110201001110,[.raw 2 0x35fdf57 25 0x13102143519330f2f052d05250a220a1d041b0419020d1e15]⟩,⟨2,0x15dcaaa67041a47c61650,0x110101001210,[.raw 2 0x35ddf77 25 0x131020a3405330a320530052b0a22021d041b0218020e0f15]⟩,⟨2,0x773a72e422c0ee0e9356,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013502]⟩,⟨2,0x8928991d631334c78ae,0x111001010211,[.raw 2 0x357ddf5 29 0xa3414320f310530052d052b14230c1d021b021a040e14091419013502]⟩,⟨2,0x1596bce88860a9ad76c,0x111101200011,[.raw 2 0x355dff5 15 0xf351423081d020e0a03050b013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t160.length) := [(0x1694472ec0115dc97f9fe,3,40),(0x2e12ae84eb31c760eeb0c,11,14),(0x95809e59787cf34a8048,13,14),(0x34ee72c46fb6ecbf95808,13,43),(0xcc328fec0ad76ebe571e,13,45),(0x6e7dfab2462a92821bd4,14,16),(0x1130f4024bc6a7f145d4c,14,18),(0xae0106e17bc73bcd8b4,14,39),(0x173f0b24b2085e41707da,16,48),(0x8c55acacbcfef3b4bc9e,16,50),(0x2a1e46f467fb8bff024,18,18),(0x7bf04d97681e5b33620a,18,48),(0x1a9435a91b953d189c232,18,49),(0x4c4fcc9c904915ccef5ae,18,50),(0x2334cf38878ab9b2de70,19,48),(0xf9394f9dbd37d0697658,19,52),(0x53ffd6b69c775dc1c646c,20,35),(0x3fe509a99b31e7f035796,20,43),(0x35d7f116c49d7bc327f5e,20,52),(0x5e6382ea619f92ff0966,21,49),(0x195571d7a05ffdb350834,22,22),(0x1cfbef9e90d289e715e70,23,35),(0x694bb16303f4ddfd85a,23,43),(0x694bb16303f4ddfd85a,23,52),(0x3cc9e350e09f14e683940,24,34),(0x20d4d1aaa2bffcdccab0e,24,43),(0x29cf32f3c3ac2baf0ed0c,25,35),(0x28dd19849d97b8378da2,25,39),(0x2fef01d62ed70baf3261a,26,43),(0xa18732a26388a2052b34,26,45),(0x1778bb3079935b8bbc31c,26,48),(0x384dd45fb26410580533c,26,51),(0x1857e134eb27a14305208,27,29),(0x735b974888a8b25f4f06,27,39),(0xc4a2dd4167f44077f78,27,40),(0x2301911cf8e42b1d07a9c,27,46),(0x5fb0b4eefa911ccc089ac,28,29),(0x2350bcfd7b28ad4534962,28,49),(0xfec56de87d0280cf91b0,29,29),(0xb55b3f7a9f6d58b48400,29,32),(0x8ceca46db0653d1d2dfe,29,39),(0x6d976e690c7518ee265a6,29,52),(0x16c622b91fcafa4a95500,30,35),(0x816d57fbec55f76541a0,30,46),(0xb1baa1d6f542bc6bd058,30,50),(0xf56a2fdf9cb937869848,31,35),(0x135a5ef1ef2b9729f7a2,31,40),(0x6650544c40328fb28857a,31,48),(0x12e679843f842a5a4346,31,51),(0xffce0ab3ed771e494eb2,31,52),(0x1c30ed319fc4eb04bbf2,32,49),(0x61b862864f05eea72a7cc,33,35),(0x8587197822468803279b0,33,43),(0x2935c6fc16b51e1063ce2,33,49),(0x57bbef3eb7ca841637f6,33,51),(0x10a48dbd39cbe4f3be806,35,38),(0x1687f338b893df8d0bb7a,35,41),(0x12648b9b4f1175c6f62,38,39),(0x43ec99a3f52cf474af7f,38,43),(0x935f6f9ecc00b94b3dd1,38,51),(0xb53cfdaff2ae505fbc98,38,53),(0x1bad3356ba894b57340,39,39),(0x1694562e1f257c5836329,39,49),(0x15a7f045af555f42ff525,39,50),(0x5009a8bdb0dc171d2031,39,52),(0x365a4865d10717f4539d,40,50),(0x1ae2004f8807a888b2f9,40,51),(0x11fadc576c6dfe2330598,40,53),(0x1ad8a73162397cfbd536,41,43),(0x1684d57900953dd2c99c,41,45),(0x893979c7d563ffa4f8d4,41,49),(0x60d9eeeb4ad5ed5c875d,41,52),(0x4bf292c8d7565489ffc3,42,48),(0x3f5b5b1734460baad91b,42,49),(0x9dd5e86274a4948db037,42,51),(0x8d150a76a87b0e31a051,42,53),(0x193d1fe95f8d5950cec02,46,46)]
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
theorem conclusion : AffineWireTree.Solves t160 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N160

namespace W113Vega13.C00.N161
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t161.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x505e7,0x1000110121100,[.raw 2 0x1fd775f 17 0x1e32192c01290a240a1f0c183c0d013502]⟩,⟨2,72807,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013302]⟩,⟨2,0x236e2,0x110102001110,[.raw 2 0x35dff57 8 0x131020134020704]⟩,⟨2,85891,0x110110201110,[.raw 2 0x35d7f57 10 0x1310222020706013402]⟩,⟨2,0x2af3b,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,36704,0x101101111200,[.raw 2 0x375d57f 10 0x12b0209020606013002]⟩,⟨2,57894,0x1001010110201,[.raw 2 0x1f775fd 27 0x5350a340a330a320530052f052b0a22061b0218020e1417013102]⟩,⟨2,23165,0x1001012110001,[.raw 2 0x1f775fd 8 0x134020704013102]⟩,⟨2,53164,0x111001020011,[.raw 2 0x357dff5 17 0x135021e32192c01290a240a1f0c183c0d]⟩,⟨2,20130,0x111011020011,[.raw 2 0x3575ff5 8 0x135020704012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t161.length) := [(6062,0,0),(11744,0,1),(11491,0,2),(11716,0,3),(12281,0,4),(11909,0,5),(11742,0,6),(11794,0,7),(11499,0,8),(11648,0,9),(11814,0,10),(11882,0,11),(11584,0,12),(5758,1,1),(12247,1,2),(11990,1,3),(11493,1,4),(11501,1,5),(11808,1,6),(11712,1,7),(12517,1,8),(12062,1,9),(11660,1,10),(11462,1,11),(12038,1,12),(0xb65dc,1,52),(0x4a6f1,1,53),(5781,2,2),(11759,2,3),(11792,2,4),(12201,2,5),(11863,2,6),(11995,2,7),(11229,2,8),(11563,2,9),(12207,2,10),(12357,2,11),(11575,2,12),(5880,3,3),(11787,3,4),(11942,3,5),(11848,3,6),(11884,3,7),(11614,3,8),(11768,3,9),(11880,3,10),(11942,3,11),(11818,3,12),(0x1dd6c7,3,45),(0x4d8e9,3,48),(0x5a710e,3,53),(6073,4,4),(11616,4,5),(11677,4,6),(11683,4,7),(12018,4,8),(11829,4,9),(11629,4,10),(11443,4,11),(11741,4,12),(5666,5,5),(11875,5,6),(11568,5,7),(12392,5,8),(12105,5,9),(11415,5,10),(11645,5,11),(12440,5,12),(5918,6,6),(11914,6,7),(11913,6,8),(11875,6,9),(11836,6,10),(11704,6,11),(11820,6,12),(5830,7,7),(12052,7,8),(11990,7,9),(11624,7,10),(11878,7,11),(12248,7,12),(5328,8,8),(11343,8,9),(12259,8,10),(12805,8,11),(11620,8,12),(5841,9,9),(12048,9,10),(12268,9,11),(11768,9,12),(0x5f6f15,9,34),(0x525639,9,36),(0xdefa3,9,51),(5712,10,10),(11708,10,11),(12408,10,12),(5332,11,11),(11496,11,12),(0x37b2b,11,43),(0x93b61,11,49),(0xc6999,11,53),(5442,12,12),(0xec9a6,12,43),(0x34a7f,12,49),(0x365d5,14,48),(0x7e02d,14,51),(0x20162,15,43),(0x70798,15,49),(10581,16,43),(43833,16,49),(13994,20,24),(0x188f2,20,52),(0x3c2c4,22,43),(0x39b63,22,50),(27578,24,24),(0x366e6,24,45),(0x2e553,24,46),(0x27bcd,24,52),(14757,25,40),(0x26cb6,25,47),(0x7e8e7,25,48),(0x85209,25,50),(34636,26,39),(0x3dd16,26,43),(8596,26,48),(39207,27,39),(3757,27,44),(93330,27,47),(49006,29,29),(0x27f3a,29,34),(0x18c021,29,35),(0x8ad2f,29,49),(0x8d7d6,29,52),(3765,31,39),(0x75bcb,31,43),(0x273fd,31,47),(0xc8d4e,31,48),(0x18f97,31,50),(2521,32,49),(4822,33,43),(0x30fc7,34,47),(0x375ac7,34,53),(0x9bbdc9,35,36),(0x3a651,35,39),(0x1cf636,35,48),(0x30807c,35,51),(0x3ba52a,36,45),(0x1169fc,36,52),(1002,39,39),(73669,39,45),(20593,39,48),(74713,39,49),(0x2a343,39,50),(44201,39,52),(57734,43,45),(0xeb6c5,43,47),(0x2057bf,43,48),(0x26d046,43,50),(41995,44,45),(0x2c7fd,45,45),(0xa28d6,45,46),(0x1ebaf0,45,51),(0x1f4c20,48,48),(0x15a686,48,51),(0xb685c,48,53),(0x93144,49,49),(0x192a66,50,51),(0x12b4a6,50,52),(0xa7f36,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(914,![2,1,1,-1,4,-17,4,-14,-9,-3,-17,32,40]),(73044,![1,-2,2,1,-1,-2,0,-1,4,2,-2,-3,1]),(108,![9,-21,23,6,-10,-23,-2,-10,40,17,-18,-30,15])]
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
theorem conclusion : AffineWireTree.Solves t161 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N161

namespace W113Vega13.C00.N166
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t166
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t166.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x11c03d9b,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020132020704]⟩,⟨2,0x168794c5,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0x2930023,0x1000210110100,[.raw 2 0x1ff75df 21 0xf34052e052b022102190218040d0f0f0132020304]⟩,⟨2,0x1a08e76,0x1000210111100,[.raw 2 0x1ff755f 21 0x5360530052b142402190618020f0a031911013202]⟩,⟨2,0xa6534bc,0x1000210100100,[.raw 2 0x1ff77df 15 0x13402193101280c1d0a1a0a031e0b]⟩,⟨2,0x3a90ac1,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0x111298c,0x111201011011,[.raw 2 0x357dd75 15 0x193101280c1d0a1a0a031e0b013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t166.length) := [(0x5d6c2,0,0),(0xbad07,0,1),(0xbaca9,0,2),(0xbac27,0,3),(0xbaafc,0,4),(0xbabfd,0,5),(0xbac2a,0,6),(0xbacb0,0,7),(0xbab3b,0,8),(0xbadab,0,9),(0xbac0b,0,10),(0xbad02,0,11),(0xbad75,0,12),(0x5d63a,1,1),(0xbac46,1,2),(0xbacb1,1,3),(0xbac69,1,4),(0xbacbb,1,5),(0xbac4d,1,6),(0xbab7b,1,7),(0xbaceb,1,8),(0xbab8a,1,9),(0xbabea,1,10),(0xbaced,1,11),(0xbac2c,1,12),(0x5d5d8,2,2),(0xbac90,2,3),(0xbace3,2,4),(0xbae32,2,5),(0xbac73,2,6),(0xbaabc,2,7),(0xbadfe,2,8),(0xbab06,2,9),(0xbad9b,2,10),(0xbaa54,2,11),(0xbab6b,2,12),(0xa293b5a4,2,50),(0x5d627,3,3),(0xbac24,3,4),(0xbac56,3,5),(0xbac66,3,6),(0xbac4e,3,7),(0xbac7a,3,8),(0xbac6d,3,9),(0xbac9c,3,10),(0xbac7b,3,11),(0xbac56,3,12),(0x74054d6,3,15),(0x17208d3e,3,20),(0x9b06dcbb,3,26),(0x2aee93d4,3,28),(0x30ee425,3,30),(0x869de49f,3,32),(0x47896ed,3,33),(0x34d998f,3,41),(0x1e6663f,3,42),(0x25de5ff9,3,46),(0x1069d9aed,3,47),(0x5d224,4,4),(0xbacc0,4,5),(0xbaed0,4,6),(0xbb678,4,7),(0xbac32,4,8),(0xbb4af,4,9),(0xbae55,4,10),(0xbae4c,4,11),(0xba633,4,12),(0x71ac0fdd,4,51),(0x5d479,5,5),(0xbabb2,5,6),(0xbacc2,5,7),(0xbaa2a,5,8),(0xbabab,5,9),(0xba989,5,10),(0xbb08a,5,11),(0xbaf85,5,12),(0x5d64f,6,6),(0xba9b6,6,7),(0xbac0a,6,8),(0xbaa85,6,9),(0xbab29,6,10),(0xbacca,6,11),(0xbaeb3,6,12),(0x17233ea59,6,35),(0x31a7dca5,6,48),(0x1b71c07e,6,50),(0x5d347,7,7),(0xbad49,7,8),(0xba615,7,9),(0xbab24,7,10),(0xba989,7,11),(0xbae9b,7,12),(0x5d589,8,8),(0xbac69,8,9),(0xbaa72,8,10),(0xbaf6d,8,11),(0xbadc6,8,12),(0x5d2d4,9,9),(0xbaaae,9,10),(0xbaaf9,9,11),(0xbb084,9,12),(0x19e5402,9,35),(0x2989a5a0,9,48),(0x1fa21c30,9,49),(0x14f768e30,9,50),(0x73b328f2,9,52),(0x5d553,10,10),(0xbaee7,10,11),(0xbb091,10,12),(0x5d37b,11,11),(0xba954,11,12),(0x5d49a,12,12),(0x13330870,13,25),(0x148a6543,13,43),(0x1590fb1e,13,46),(0x2f034a1,14,48),(0x77bb19c,14,52),(0x566055,21,48),(0x8bada05,23,35),(0x990a3e15,24,35),(0x58a9594d,24,51),(0x235d7ef1,25,29),(0xe5620a2,25,34),(0x2b371083,25,35),(0x2c6ddf,25,39),(0x4a16f6,25,40),(0x12fb838b,25,44),(0xd441cdb,25,46),(0xe07c4d5,25,53),(0xe061adc,26,51),(0x12d856e,28,51),(0x4906cfea,29,43),(0x4851cb7,29,44),(0x75726ca4,29,46),(0x562d60b2,29,51),(0x161c3399,29,54),(0xa211787,33,51),(0x3ba1fcc2,34,43),(0x7d5ee8c5,35,44),(0xb1dc96db,35,46),(0x1b69f05a3,35,48),(0xb8e9e99e,35,54),(0x2da6ebd,39,43),(0xfc6612,39,46),(0x11e213b,39,54),(0x1c40a3b,40,43),(0xd73cc5,40,46),(0x1598fa,40,47),(0x6311d,40,49),(0x1213c113,45,48),(0x11f8795a,45,49),(0xe623276,45,52),(0xf65902b,46,48),(0x388ac858,46,51),(0x31ab89b1,46,53),(0x5c236cb3,47,51),(0x29ad8ae9,47,53),(0x443206b,48,48),(0x478e1eb,48,49),(0x9a8d9e16,48,50),(0xfa1332d5,48,51),(0x170991b5,48,53),(0x6a44a54,49,50),(0x41a63f2b,50,54),(0x109a4edb8,51,54),(0x1cae74f8,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa39d4,![21,4,-11,0,32,14,-30,10,16,-24,6,-20,-40]),(0xc8cf8e3,![1,2,0,0,-4,2,2,-1,1,1,0,0,-1]),(0x137e05,![9,18,1,0,-40,18,15,-6,9,9,0,-3,-14]),(0xce1bf,![12,-2,-15,0,-20,15,10,31,12,-5,-8,15,-40]),(0x482cb,![2,4,-16,0,24,32,0,-26,23,-13,13,-40,-23]),(0x73b38,![7,-8,-8,0,40,-7,-8,-26,-1,-37,-8,-4,23]),(0x7aaf9,![23,-6,7,0,-28,-16,-9,-8,-20,7,12,6,40]),(0x19dd81,![7,2,-8,0,-40,18,18,20,12,19,20,-12,-27]),(11665,![17,10,-6,0,23,9,-40,18,10,-8,-8,-2,-39])]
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
theorem conclusion : AffineWireTree.Solves t166 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N166

namespace W113Vega13.C00.N167
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t167.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x8ac3e24764f6d484,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201320207020306]⟩,⟨2,0x486232d0c1c0466ec,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0x25dd1a9244ebde51e,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b02323219313230192e03280227322328190a160a157d15]⟩,⟨2,0x54f74cf0fb3ed4c38,0x110101001120,[.raw 2 0x35ddf5f 21 0x1310205360530052b0a2206190218020d0a030f11]⟩,⟨2,0x3fc870661a8be2c,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1300209020606012b02]⟩,⟨2,0x12f287873579e138a,0x1000210111100,[.raw 2 0x1ff755f 21 0xa33052e052c052b021f02190218040d0f11013202]⟩,⟨2,0x16ae2cd33154e6b3c,0x1000210100100,[.raw 2 0x1ff77df 15 0x13402193101280c1d0a1a0a031e0b]⟩,⟨2,0xfa45da23e21406e2,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x1507db242fe5ebe20,0x1001010110021,[.raw 2 0x1f775fd 21 0x5360530052b0a2206190218020d0a030f11013102]⟩,⟨2,0x2e4d20bdb3b26b98,0x1001210110001,[.raw 2 0x1f775fd 23 0x5361434052f052d0128081d081a041902181e13013102]⟩,⟨2,0x31b47e085d2789198,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t167.length) := [(0x529da64c0153d84a,2,39),(0x9ebb9cbc5b647178c,3,15),(0x26f9b95bdf5fefc94,3,22),(0x19cd7304f614ef7680,3,33),(0x1407f4a294e4fa1e6,3,38),(0x4c5ba9aab34b6a4,3,40),(0x1191223fefa3d9e30,3,42),(0x40a34829ac8ca2d62,6,39),(0x33aad0132e5e64db8,6,40),(0x23a3053cf44f78ce8,6,41),(0x71562d2c75487a588,6,54),(0x9a669071781b20314,9,22),(0x2cf2ab7e68a496a04,9,27),(0x6f2bdedf0735a024,9,29),(0x1be4e2bd5f3db84d8,9,39),(0x2ba5e83ba0eb1ee48,13,13),(0x11c5a1a3da6a84ec,13,14),(0x9bc4c27297474460,13,17),(0x2bd4e86c96b0fc98,13,18),(0xacf77762a0d2aa7c,13,26),(0xaad2891d014fc81a8,13,35),(0x15bb08e8433a5c7a62,13,43),(0x5ac334a37545c5f2a,14,48),(0xa62af2a167431c8bc,14,51),(0x8d98797fff2048168,14,54),(0x567ff4b3f31181ab4,15,43),(0x40c1aa223781f5456,17,43),(0x1aa35fe0cf77f0b96,17,49),(0x138c1a3e9457512e6,18,48),(0x4f5d3ff0f38610700,20,35),(0x240a9081034f208cc,21,25),(0xd8813fe0f619e210,22,45),(0x4598b1da2c9ccb786,22,46),(0x16b97de49193c713a,22,48),(0x9477b2c96f5b20be,23,48),(0x5d051521c4961024,24,30),(0x567e3a08869ca4800,24,35),(0x8131821731942010,24,39),(0x7ebd6f1c42056396,24,40),(0x4b0fef24877b878ae,24,43),(0x181f30dea9abde558,24,45),(0x9349e0e63d9f1d3cc,24,53),(0x419201ab88758c4c8,24,54),(0x2aca1d656dfad3e48,25,29),(0x12cf681edcbad58aa4,25,35),(0x6628c7557ea18b76,25,38),(0x48d5befe55c9687b8,25,46),(0x167780126d4f05f50,25,47),(0x45f0c5a31f84a5e9a,25,48),(0x95aa72542871af726,25,52),(0xe209149dfee7c600,26,26),(0x25ae4cdedc37e62b8,26,48),(0x2f29b0d3c81e0393a,26,54),(0x3e59d2e18e1e14660,27,35),(0x57de1f22af6ececc6,27,49),(0x2cb4fd6ed670a8540,27,54),(0x33ae6b656bbe3ff5c,28,29),(0x460867e7663f465c6,28,46),(0x1aaa0012b62afcd20,29,29),(0x6c9ecb78351c0c6de,30,46),(0x6bc4fc9c2b5e38ec,31,45),(0x29670b8395b0b8aa0,32,51),(0x37201a23c98823d8e,32,52),(0xb8f6d461fc18eac2c,32,54),(0x58c396a99ced96ee2,33,51),(0x2949898435e4d284e,33,53),(0x1c6bbf06851d506d2,33,54),(0x671b9a0c5b36958c,38,43),(0x17cc912423a1d346,38,45),(0x9b7bfcb08c03fd08,39,45),(0x261b60bf91efb52b,40,45),(0x1079f8c14bb68b84e,40,48),(0x12eacc2066c925aed,42,48),(0xce065a84c59541b27,43,44),(0x5b92414f601a1d224,45,45),(0x81786d0e6a205267f,46,46),(0x9dfc8c92792ff0f4d,48,51),(0x8000f3ed5b08f735d,49,49),(0x887e87b60fade84f7,49,53),(0x1c7e2dd64f547cfaf,49,54)]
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
theorem conclusion : AffineWireTree.Solves t167 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N167

namespace W113Vega13.C00.N168
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t168.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x13f5b1b9b7d10688,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b02323219313230192e03280227322328190a160a157d15]⟩,⟨2,0x1be2530a300b975e,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0x23922988a35d0c72,0x1000100120100,[.raw 2 0x1fdf7df 8 0x12f020135020b04]⟩,⟨2,0x22af48c0c6d1ec7c,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020132020704]⟩,⟨2,0x5da5b4cbd95aa48,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x2b05796134da1c4c,0x1000210100100,[.raw 2 0x1ff77df 17 0x13402012801270a21181d0a1a46033c0d]⟩,⟨2,0x3f33905e14cd940,0x111211001011,[.raw 2 0x3575f75 10 0x1320207020306012f02]⟩,⟨2,0x19edb7c400d79136,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t168.length) := [(0x9563962c2f8c3a8,3,26),(0x360c612e3b4024e8,3,33),(0x3535d4d4c41af1c0,6,20),(0x36fac03d4944c9ec,9,17),(0x2255ff2d3b38e840,9,24),(0x47633d7fdd0b4b28,9,26),(0x4ec69e03cd2d986,9,39),(0x1dc60d567813d2a0,13,35),(0x1c0a6de0bcf97992,13,43),(0x2910a3f1bed81d4,15,25),(0x85ed48eb552374c,16,25),(0x77084a8abaeb869c,16,43),(0x38e236c237ddccf0,17,49),(0x23f5bf0b0df6153a,18,44),(0x198909cd24cecb36,18,48),(0x8eb9ad19b83f8fa0,20,35),(0x9a9c30d0c6b7ef4,20,52),(0x5831264aa1c6610,21,25),(0x6c9dce0365219a30,21,35),(0x2a69ab6647fbdabe,21,49),(0x526d03e6c63ec78e,21,50),(0xbc8c68fee424456,21,52),(0xbf1f7523071574c,22,25),(0x3476db4ab349c404,22,35),(0x11fcd48378b171da,22,47),(0x3701b0a26476ba48,22,48),(0x10ebda4086cff8a8,23,34),(0x8279985a67a1a6d4,23,35),(0xbd876b2f138686a0,24,35),(0x1d34bcca433988ae,24,51),(0x128ac8ff259c31ac,25,25),(0x20976767b966f62,25,40),(0xb3288b629cb0bc,25,41),(0x19f2d84dc36d7d60,25,44),(0x2a4a90c721bf1b1e,25,48),(0xc0797b88bda8f9c,26,35),(0xc728e3e5cc04750,26,44),(0x1dff7e2d4c635654,26,49),(0x33fcde91fb14773c,26,50),(0x8b6a9268d0053248,26,51),(0x94247284608b0532,27,50),(0xa37aaec679588768,27,51),(0x125188a94bb29ffd6,29,43),(0x124e9a053692a8ac,29,49),(0x351bcd0530797b6c,29,50),(0x18227c47322265796,29,53),(0x14bb22359408dd04,30,52),(0x49bb32d4ab1b1b4e,30,53),(0x1c6ce5e39251836e,31,48),(0x6580f77a37ba092,31,51),(0x15795f5ce669ffc2c,33,35),(0x3bdca41224eb580,33,49),(0x1159a606c1e5eae2,33,50),(0x8e6596ba54988890,33,51),(0x4f0aa4cd87b31836,34,45),(0x1b1dec44eaed31078,34,53),(0x99c6e40dda98436,35,38),(0x5d6af1535966d26,35,41),(0xafe7695f02f0ca5,38,51),(0x47d890d8f098187,38,52),(0x1133d72f67810cb,39,43),(0x309b93881d082eb,39,53),(0x36356a9e09c0a08,40,43),(0x2a28183a8f8f861,40,48),(0x7264eb772f3fb83,40,53),(0x6c21136042c8ff8,41,43),(0x21b4a628bf8aa70,41,52),(0x11413bb49249ab9,42,48),(0x44c23c5b491967b5,44,44),(0x1b7683bcefb66667,46,46),(0x10127a218ad20e0b8,46,50),(0x9b2a0c46938f533f,46,51),(0x1cf10fa1d33c3d3,46,52),(0x4772d40a31b3c1e3,47,47),(0x1d3a3a643689b224,47,49),(0xaa9d90a4382701db,47,50),(0x4fdb1fa0fed210ce,48,48),(0x14dd4276b2ef7a7e,49,50),(0x874954781e85bf09,50,50),(0x15290d47158641757,51,53),(0x7760db2287c5aaeb,52,52),(0x447fe91e6c0884c2,53,53)]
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
theorem conclusion : AffineWireTree.Solves t168 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N168

namespace W113Vega13.C00.N169
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t169
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t169.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x5474a,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020132020704]⟩,⟨2,0x5b483,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0x18b2f,0x1000100120100,[.raw 2 0x1fdf7df 8 0x12f020134020704]⟩,⟨2,3838,0x1000210111100,[.raw 2 0x1ff755f 21 0xa33052e052c052b021f02190218040d0f11013202]⟩,⟨2,0x1ac3f,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,49493,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,16050,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t169.length) := [(1010,0,0),(2054,0,1),(2127,0,2),(2110,0,3),(1905,0,4),(2066,0,5),(2028,0,6),(2056,0,7),(2089,0,8),(1944,0,9),(2021,0,10),(2123,0,11),(2007,0,12),(1250,1,1),(2269,1,2),(2118,1,3),(1001,1,4),(2141,1,5),(2560,1,6),(1738,1,7),(2092,1,8),(2172,1,9),(2101,1,10),(2079,1,11),(2147,1,12),(1174,2,2),(2055,2,3),(1959,2,4),(1759,2,5),(2161,2,6),(1581,2,7),(1818,2,8),(1798,2,9),(2027,2,10),(2065,2,11),(2441,2,12),(0x47b61,2,35),(995,3,3),(2097,3,4),(1995,3,5),(2028,3,6),(2015,3,7),(1955,3,8),(2027,3,9),(1970,3,10),(1992,3,11),(2017,3,12),(0x10f99b,3,15),(0x11d2ec,3,23),(0x145dc7,3,25),(0xe9d6c,3,26),(0x3bc51c,3,43),(0x1fc91c,3,44),(0x30db4,3,46),(0x25d6ec,3,48),(2014,4,4),(1579,4,5),(959,4,6),(1960,4,7),(1869,4,8),(1701,4,9),(2062,4,10),(2038,4,11),(2415,4,12),(0x648e67,4,51),(1185,5,5),(2284,5,6),(2438,5,7),(2251,5,8),(2288,5,9),(2082,5,10),(2042,5,11),(1600,5,12),(1323,6,6),(1906,6,7),(2115,6,8),(2258,6,9),(1977,6,10),(2015,6,11),(2061,6,12),(0x2eda4,6,29),(0x108ea0,6,34),(0xae27ec,6,35),(0x680ffb,6,50),(1277,7,7),(2366,7,8),(2529,7,9),(2175,7,10),(2011,7,11),(1496,7,12),(27628,7,46),(1092,8,8),(2236,8,9),(2051,8,10),(1975,8,11),(1601,8,12),(1068,9,9),(2093,9,10),(2039,9,11),(1566,9,12),(81360,9,48),(0x9e3e1,9,49),(0x12ec3d,9,50),(1000,10,10),(1968,10,11),(1858,10,12),(997,11,11),(2076,11,12),(1490,12,12),(0x3c033,13,25),(0x5b676,13,43),(0x75eb4,13,46),(0x1e6c1,13,52),(0x31107,16,52),(17345,18,48),(0x24984,18,49),(0x53cbc,20,52),(43877,21,52),(0x9bf05,23,35),(20372,23,49),(0x25b6cb,24,35),(0x1a48d5,24,50),(0x2e9850,24,51),(0xdd5ae,25,29),(0xa1178,25,34),(0x7ba2b,25,35),(4017,25,39),(11268,25,40),(0x578a0,25,44),(0x13f5c7,25,51),(0x227d9,28,49),(28497,29,31),(0x1da75c,29,43),(0x5062f,29,45),(0x1e8ab5,29,46),(56619,30,46),(0x2ff7b,30,52),(0x2bf317,32,51),(0x706c1,32,52),(0x6499a,33,51),(0xc1d11,34,43),(0x50d4b,34,46),(0x12ae24,35,35),(0x122a88,35,43),(0x213ffa,35,44),(0x3a5a0b,35,46),(0x1420ee,35,47),(0x7521a0,35,48),(1109,38,52),(45837,39,43),(904,39,46),(2975,39,48),(14194,40,43),(2311,40,46),(27511,40,52),(40616,41,52),(0x74b83,43,44),(0x7194d,43,48),(86269,44,48),(21002,45,48),(8639,45,49),(0xca960,45,50),(0xea1b5,46,50),(0x124170,47,51),(0x42c30,48,48),(0x42646,48,49),(0x42651c,48,50),(0x6443d1,48,51),(0x6ce98,49,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(40,![7,-17,-30,0,23,-3,-2,40,4,-38,11,10,-18]),(3876,![18,10,-6,0,-40,14,7,17,8,9,1,4,-23]),(1019,![7,14,24,0,-11,-15,8,-35,-17,-13,-9,1,40]),(88451,![0,1,1,0,-4,0,1,0,0,2,2,-1,0]),(973,![15,-13,9,0,-12,2,-8,-40,-3,23,-2,-4,32]),(3738,![3,-20,-2,0,40,-11,-24,1,-6,-9,0,1,8])]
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
theorem conclusion : AffineWireTree.Solves t169 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N169

namespace W113Vega13.C00.N173
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t173
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t173.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x99f661c3f1a42e0409a,0x1000110120100,[.raw 2 0x1fd77df 10 0x12f0207040133020304]⟩,⟨2,0x58aeb985435e1dc06ca,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013302]⟩,⟨2,0x4618e4c534bef346d4e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020704]⟩,⟨2,0x4ea6b0d18b36af2b8ca,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201340209020606]⟩,⟨2,0x21d2103ef5a8b5bedb6,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020132020704]⟩,⟨2,0x12efdeb33ec9196945b4,0x110101001210,[.raw 2 0x35ddf77 31 0x131020a36233519340f330a30052f01280a23041a0a191c180812020e2d1b]⟩,⟨2,0x10a85c05b1524c2489ec,0x20110101100,[.raw 2 0x3fd775f 12 0x13602070203060133020c04]⟩,⟨2,0xc88968673553615be80,0x1020110101100,[.raw 2 0x1fd775f 31 0x7d3602ac30192e01af2c0d2807270a1f3c1e3c180a1601c80303db17013302]⟩,⟨2,0xa9e7dad9f0c79a8cbb0,0x111211000011,[.raw 2 0x3575ff5 8 0x132020704012c02]⟩,⟨2,0x65012a8bec26a75284c,0x10100201100,[.raw 2 0x3ddff5f 30 0x1360203047d34322b032802271e1e1e1a46191e1314121e11320d01fa17]⟩,⟨2,0x1f109e18c058a76f7ad8,0x20100101100,[.raw 2 0x3fdf75f 24 0x136020304012a01290128012701261421141a460d01af11]⟩,⟨2,0x68a18f06e45585e844,0x111201000011,[.raw 2 0x357dff5 8 0x13202012c020704]⟩,⟨2,0x9fa2a191c3cf92e833c,0x111201001011,[.raw 2 0x357df75 10 0x132020304012f020704]⟩,⟨2,0x1374348483408f02eda4,0x10100200100,[.raw 2 0x3ddffdf 23 0x136021934192b0127121e121a14191c121c0d64035f13]⟩,⟨2,0x2a03720fb0104ce1bd7c,0x110100200100,[.raw 2 0x35dffdf 17 0x136020b04193101280a1a0c190a031e0b]⟩,⟨2,0x1930404a613bb24999ea,0x111001020011,[.raw 2 0x357dff5 8 0x13302012c020704]⟩,⟨2,0x3e41ad3bc8862d649620,0x120010000111,[.raw 2 0x37f7fd5 19 0x134020a360531021902180212040d1403050f]⟩,⟨2,0x16413ab5e73d8b78d910,0x120101001110,[.raw 2 0x37ddf57 25 0x131020a360f330f3001280a230a22021a02190618020d1915]⟩,⟨2,0x3e09a1aac41549d35c,0x1121001011011,[.raw 2 0x177dd75 12 0x133020c0203060136020704]⟩,⟨2,0x6a39e64bc0790ad7504,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0x1ffb562e7cf59642110e,0x1001010110201,[.raw 2 0x1f775fd 31 0xa36233519340f330a30052f01280a23041a0a191c180812020e2d1b013102]⟩,⟨2,0x6f45d4825bd733b9e52,0x110001000211,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x7c20b61c65db9d1920,0x110001001211,[.raw 2 0x35fdf75 31 0x13502030401af3401fa2f072a03290a26461d1e1b1e1a461901f01805a315]⟩,⟨2,0x8f39b697cdb0fbb3a42,0x121001011011,[.raw 2 0x377dd75 39 0x13302030404bf3601af3406a03004bf2f012a08291f2816270826461f5a1e461901a0180adf1b]⟩,⟨2,0x1b48866ce9b1ecce0fc,0x111011200011,[.raw 2 0x3575ff5 31 0x19364b3419331932192b0228032732230a1f0a1c281932093203641b012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t173.length) := [(0x1c9b18102bfd75f7336,3,39),(0x229a8012703d93fe366c,3,40),(0x20f9fbbd4a92bcc877b6,3,41),(0xe75e6ce2c2fc7980b96,3,42),(0x10bd05b75b95d09b0248,13,13),(0x1f3d4ccddb8ccc897898,13,14),(0x21d127aa841c65822a24,13,18),(0x35a27ab1fb1f39063be8,13,48),(0x2965ba836a5e129a3ac4,14,29),(0x2e734918b403d34d507e,15,47),(0x69d5909bc1b5d204032,15,52),(0x6571418043ae22ac510,16,16),(0x1e315b91f49369b15b38,16,18),(0x7d78f7ad932d64f1962,16,44),(0x101594c5a86689ac7800e,16,53),(0x19f350a67256349d1984,18,19),(0x3988a2be82b51839814,18,29),(0x1190b809231ff7b6844,19,25),(0x3ff51a422c375bcfade6,19,43),(0x67c488778ad3ebb5b348,20,52),(0x686978666261216bd13c,21,50),(0x20ed59f61756f9a0da00,21,52),(0x22fc146dd99f62fd844c,22,24),(0x2a6ed2a22db21a0c026c,22,36),(0xbfe30cef4f5d066dcc,22,39),(0x3adcddf628db059247a4,23,25),(0x6113e164928d09b6ac4,23,29),(0x17a1a879a9d2805aaf00,23,52),(0x6646b75ae5632156e68,24,24),(0x53d3766349bed3912a30,24,26),(0x19875d60589ea23a3660,24,28),(0x209e7776abac79131e,24,38),(0x79478eef9f8a3305dfc,24,39),(0x6794f5321ed40a7a810,24,40),(0x27349a16115b9d730ba,24,42),(0x26cd35d39b76bd915830,25,25),(0x1c23ff1b15ac7c76ac44,25,27),(0x63adf049dbb7afae16a,25,39),(0x14e03dabcf9e7e4cf22,25,42),(0x2ec6be35243e4b03052,25,50),(0x9733ed727c3fdfb12c6,27,54),(0x146418bad4b84684c384,28,29),(0x28c281ebcb9b602621fc,29,29),(0x423ec9c189356a73c988,30,54),(0x26e2d17524a6429ee0c,31,39),(0x2ebeda0066f564906d6,32,39),(0xce1f938b6a108c8836a,36,38),(0x87261df11b938ed8a96,36,42),(0x140d5b998232a9bfcd,38,39),(0x1289db0bcf871caefbd2,38,47),(0xdb1deca3397911628c,38,48),(0xa152e4d05f7810db6c3,38,49),(0x11cad4150d523dbd634,38,52),(0xdbb2ed7507e26e9002,38,54),(0x67ba42bbb556e48398,39,39),(0x3256d9e1dbdde00d46a,39,49),(0x10d9911c725d2b52f16,39,53),(0x232acacf8cffe320d2,39,54),(0x2680b2b05e2f425394,40,40),(0xc3ea93fbabf55a4f3c8,40,45),(0x3d7b1335f8e030131fe,40,48),(0x7539bdfabd4606e1d6d,40,49),(0x70d5ea904a59e5c0c5b,40,54),(0x22040168214030e3217,41,52),(0xa7b574dd7864f310bb4,41,54),(0x7afa2b715987d0bad1,42,43)]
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
theorem conclusion : AffineWireTree.Solves t173 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N173

namespace W113Vega13.C00.N175
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t175.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x79e149e9d0234866fd12,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1370201360132012f022308]⟩,⟨2,0x1c240782284c30744a28,0x1000100120100,[.raw 2 0x1fdf7df 10 0x12f0201370136013306]⟩,⟨2,0x552859405bbbd00f164,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020704]⟩,⟨2,0x2d55197edc8572f361a2,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0x1bccc31e7f94590ccd44,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013701360135020908]⟩,⟨2,0x319043ada77dda6e9832,0x20110101100,[.raw 2 0x3fd775f 8 0x137020133020c04]⟩,⟨2,0x97ecbd20327acfe8664,0x100100211100,[.raw 2 0x37dfd5f 33 0x12b0201af3501af32193101af3001af2e01290f280e2701dc1950160a1504bf17]⟩,⟨2,0xc26a953a6104360e90,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201370136013206]⟩,⟨2,0x2131a6b9a98168901992,0x111211000011,[.raw 2 0x3575ff5 8 0x132020704012c02]⟩,⟨2,0xce44a3881d4d75ee902,0x1020110101100,[.raw 2 0x1fd775f 29 0x3903703903003db2c13280d2703261e1f1e151e141e1007b615013302]⟩,⟨2,0x1aa7745c17b91c782b28,0x111001021011,[.raw 2 0x357df75 10 0x133020304012f020704]⟩,⟨2,0x251940c409e9b1440740,0x1000110120100,[.raw 2 0x1fd77df 10 0x12f0207040133020304]⟩,⟨2,0x1e8fa5c8ec0da65bdc7e,0x1000110121100,[.raw 2 0x1fd775f 10 0x1370136012f06013302]⟩,⟨2,0x227780dcf69cec7a83d0,0x121001010011,[.raw 2 0x377ddf5 29 0x1330203903703903003db2c13280d2703261e1f1e151e141e1007b615]⟩,⟨2,0x26b34a43d55c638f2ec2,0x1121001010011,[.raw 2 0x177ddf5 8 0x133020c04013702]⟩,⟨2,0x22422e911d8350fc15ba,0x110011001211,[.raw 2 0x35f5f75 12 0x1370136013506012f020904]⟩,⟨2,0x7c6e646ead05a88cea56,0x110010001211,[.raw 2 0x35f7f75 12 0x134020304012f0209020606]⟩,⟨2,0xcdc988b8aae56850aba,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0x3715881064474bfb1ae,0x1101001210011,[.raw 2 0x177ddf5 12 0x1360132012f022308013702]⟩,⟨2,0x15ee84bed022373f2d0e,0x110001001211,[.raw 2 0x35fdf75 31 0x13502030401af3401fa2f072a03290a26461d1e1b1e1a461901f01805a315]⟩,⟨2,0xc5f2099e6a73a51cc8,0x1101001010211,[.raw 2 0x177ddf5 12 0x1360135012f020908013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t175.length) := [(0x2cbc6d866606c4ed8b3c,1,18),(0x63073e8be73cbf47082,3,38),(0x45657f04475be964e456,3,39),(0x87e4fa8104201cbf78bc,3,40),(0x244475dd42ba7e8dba3a,3,41),(0x5f25aedda55cfc63c26,3,42),(0x3a100f5c4f77861784e8,9,39),(0x3c9bb93b22b13c3f3c8,13,40),(0x8a1a018339a53b444a6a,13,44),(0x211cfb784da9fe4a0d2e,14,48),(0x3300289f68b54449e6b8,16,47),(0x926f9b33e417647c2c08,16,48),(0x17b5f76eb93919f7a18d8,16,53),(0x450a3a16534ab717cbd2,17,44),(0x2a9a77a6c275d894428,18,25),(0x5c340dd3eae2b1916d10,18,52),(0x19a65828e4fbf24553788,19,43),(0x15ef3d64948462264a0e,21,50),(0x3f61e1e5d96323e462cc,22,24),(0x35ba4db3f8a0dd1b35d8,22,25),(0xb62c6671f4498998d8d4,22,36),(0x1d5b6794bb5854d8156c,22,43),(0xd249632875c03be0b7bc,22,50),(0x11f05c70f2079c3bc6322,22,52),(0x2f69e22e6489f172ec12,22,54),(0x7406bad11ece2cf503dc,23,51),(0x9fdb2c8091fcf3e111e4,23,52),(0xb2aa503b8f59a739ec9c,24,35),(0x1187e458a88f7fc1e6ea,24,39),(0x40a109c0dd8a3cb801aa,24,44),(0x736fd351e3f9060df98a,24,46),(0x52eedca440b4885713f0,25,25),(0xa256ae78f53d469c420,25,26),(0x36224ee9f76ff985adf8,25,27),(0x3a2b8e5a976daaebb74,25,29),(0x1019d1c525f21369b0de,25,39),(0x14990769360943e7a20,25,40),(0x101044d7a4adeb22ea72,25,42),(0x15c62ca3ecc72b8681e4,27,44),(0x1777d86ab95eff4a704c0,28,36),(0x1542a3c51b98461b2c80,28,49),(0x3d577899b9ef53714ce4,29,29),(0xeea948e8ae9e89895c6,29,49),(0x9c5f2a3e8a429fd48642,29,50),(0x43bddbda12a902fb01ec,30,55),(0x16d0dbad3931d8eeefb58,31,34),(0xec9e029b5ab8b0009c6c,31,35),(0x3db205e6fa156ff59938,31,50),(0x18c1bdc73c8775bb14100,31,53),(0x189abda107b4136863d0,33,50),(0x22f53efb1bd884476c5e,35,40),(0x3778df59ce6afb6b17a,35,41),(0x1988274d725f845dddd,38,44),(0x15c2c9b23e66c2bb129e,38,49),(0x6c0125a92a968b88b4,39,39),(0x323866f762638822c9de,39,44),(0x1b00e318a4665a9ca8ed,39,50),(0x21e93aeedbe8bdfd191e,39,53),(0x63c604c43352b3be420,39,55),(0x109cea09f58ceba22c40,40,48),(0x62f3a064a1922c4f491,40,49),(0xa43fc9103dc397b0a8,40,52),(0x89043d732d80187571b,40,55),(0x5718c5a44995e51ea0c,42,48),(0xb6f5ec7131a01df3ea9,42,49),(0x65f4ec90ba8a8862a1b,42,50),(0x144efb14ef38a8a35b4dc,43,47),(0x9d1d2e8890ff303b9665,45,48),(0x21c93aaf3d17cbe0582c,48,52),(0x1104a95e969bc3f65317e,50,50),(0x3532953fca7d883b79129,55,55)]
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
theorem conclusion : AffineWireTree.Solves t175 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N175

namespace W113Vega13.C00.N177
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t177.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x10d5e32c54246df3eeb5216,0x110101001210,[.raw 2 0x35ddf77 27 0x1310219381e353234192f0128081a0c192018021608150a124b17]⟩,⟨2,0xe1bad9df762ba33f11dac,0x111011021011,[.raw 2 0x3575f75 10 0x1330207020306012f02]⟩,⟨2,0x148e574bc378309132e37e,0x2111011000011,[.raw 2 0x3575ff5 23 0x193819371936193419323230022803270a196413012c02]⟩,⟨2,0x2597a3cb010a9690c38684,0x120101001110,[.raw 2 0x37ddf57 37 0x1310205a33805a33001fa2e08291b2801fa2306d22201aa1901c8181e164614320d099719]⟩,⟨2,0xed10a9930543e1ee6c012,0x111211000011,[.raw 2 0x3575ff5 8 0x132020704012c02]⟩,⟨2,0xc93359c7f34c291e469a6,0x111211001011,[.raw 2 0x3575f75 10 0x1320207020306012f02]⟩,⟨2,0x30e2b78266316a5565fea6,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020704]⟩,⟨2,0x89ab50cfe274d9d79d8df8,0x111001020011,[.raw 2 0x357dff5 8 0x13302012c020704]⟩,⟨2,0x7bf4e2f978ad3ba01e7f4,0x100100121100,[.raw 2 0x37df75f 29 0x12b022338373137300f2e0128081d1e19101804170614120d28035519]⟩,⟨2,0x11d65a15db7cc853abbca8,0x100100111200,[.raw 2 0x37df57f 25 0x12b020f3805321931143006190818041702160415060e2315]⟩,⟨2,0xa2778a0e6df7652bdedde,0x1001010110201,[.raw 2 0x1f775fd 27 0x19381e353234192f0128081a0c192018021608150a124b17013102]⟩,⟨2,0xe2c3494dec1ecea602d1a,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013302]⟩,⟨2,0x3eca602a9d2ba08060615c,0x1101001020011,[.raw 2 0x177dff5 8 0x13702012e020704]⟩,⟨2,0x62bba530458bfbd233494a,0x110010000112,[.raw 2 0x35f7fd7 21 0x134020538053205310a2c02190417021602120f11]⟩,⟨2,0x5b8dbf5ec827572593ac1a,0x110010000211,[.raw 2 0x35f7ff5 25 0x134020f3805321931142c0619081804170216041506112315]⟩,⟨2,0x4b87c79fb59491225f2430,0x1020110100110,[.raw 2 0x1fd77d7 28 0x19344b304b2f192e032902273224141e0a191e1401af150138020304]⟩,⟨2,0x3014b72a911797fddf4df0,0x1000110121110,[.raw 2 0x1fd7757 25 0x53605310530052e052b0a240419041802100a010f15013802]⟩,⟨2,0x3405cd4fc4de58ce7869ca,0x1010010000112,[.raw 2 0x1df7fd7 31 0x130022d3805354632052d5f2b01272823061f081a0c191c1708123c03731b]⟩,⟨2,0x64bf12d133f9a0389e146c,0x121001010001,[.raw 2 0x377ddfd 19 0x1380205310530052e02190217021404100f0f]⟩,⟨2,0x140e7bc6c1ca369fde2f1c,0x10110121100,[.raw 2 0x3dd775f 8 0x12e020704013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t177.length) := [(0x475ec959335d242fad5d8e,3,38),(0xb41650ef0adaecd2bf4e24,3,40),(0x1bfc317e2326a18ec155ca,3,41),(0x4e7f7cbafc0c23d7e1a13c,13,25),(0x2168f65f4f54f3f432c067c,13,35),(0x460e083191ff70131668de,13,55),(0x62bdd64b6aaebf66faaa24,15,43),(0x132b505c88e2b08c04a815a,15,52),(0x21b25be06e09317c7fb4000,16,35),(0x9b0f9756f58586b0b3df80,16,47),(0xcdd5d68b1b8228b7abeae,16,48),(0x450dccd824613ea3da5beb6,16,53),(0x228d8324fb94188d0afb594,16,55),(0x116d70b449210789f9de5b0,18,34),(0x441b1e1293d3d89403228,20,23),(0x11c231d33a6ebbec48e90f8,20,45),(0xa79236d46bb2922a738ec4,20,52),(0xad3e07662b013a3797306e,20,56),(0x628b752c78b226a0a1bfcc,21,25),(0x6d2372e263a8aaba8a460,21,52),(0x5b0fa365fb7af9f2925488,22,24),(0xe7e3175762e899178222c,22,25),(0x264d902e63eb258b5b50216,22,52),(0xc5e360fcec991752652efc,23,29),(0x230b792b59fdfaa233b7c78,23,34),(0x18225662671f56c2b49442,23,39),(0x96950798f10bc719e96de,23,40),(0xee5ba974c485e565ec628,23,50),(0x16ca1807a306cc8fb932860,23,52),(0x8ffc6cf924b5b89cfd0198,24,24),(0x1519d710be7d75234492138,24,34),(0x31abde51ae0b04300d1ce,24,40),(0x31547bff9f5d1521662310,24,45),(0xf201480e0d4eff19a8d4,24,50),(0xd2832909f24e217dd18414,25,29),(0x23f069274a52ffb222135e,25,39),(0x1a7f87ed1b43ed4e68fa9a8,26,34),(0xa89a60ba90f53dbc2a1a64,26,48),(0xe4ace610f75d11d934288,29,39),(0x1fb3869b2e7230ca034072,29,49),(0x255bbca15177741703642ea,29,53),(0x3526a9081563650febb4d76,29,56),(0xfee211084315f499fe790,30,30),(0x1ebd9ae9b2fb42b70a96c7c,30,36),(0x6077b557d5731f0b9eb24c,30,52),(0x8f730e2b4ce555f39709de,30,53),(0xff9144ff842cf6057f25ce,30,56),(0x47349d2122ac1933feefc0,31,52),(0x391ded3dd539b03718ebec,32,43),(0x133436aad97627ab0e21b52,33,52),(0xc4a4521cab39845be506e0,33,56),(0x2343e69a1fa590e981efb2,34,40),(0xcc071c90e5bc64de9761a,34,42),(0x297dccbe8e065912e623fa,35,41),(0x60dff5defc4647eb1392a6,36,38),(0x72e4e56d50450fe0d64b3a,36,40),(0x4579fe3cb12cfaa1a779c4,36,42),(0x46613420ce5b3b0756fb5,39,39),(0x4c462dcb4b111ac258c4d7,39,46),(0x2543ae9b3951699300502,39,47),(0x277e5ad9c3cd7c3c6f9dba,39,48),(0x156241f3108aa4c13a2ae3,39,49),(0x4377b1935d64e812a7a91,39,50),(0x1442e4f14cfd3183f760c1,39,56),(0x780d5780377610f04c38,40,40),(0xb7c6fd531cbde1618d012,40,45),(0x2039ce49dfeb36818f961c,40,46),(0xe2318381d7ad7d48fde2b,40,48),(0xffdc488fdb1098e327b79,41,48),(0xe84c25707f1bf8daf3ae6,42,46),(0x205973444b6d2a0ebe78033,43,47),(0xfab50b34765faace594cde,55,55)]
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
theorem conclusion : AffineWireTree.Solves t177 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N177

namespace W113Vega13.C00.N178
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t178.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x42526b9,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704012c02]⟩,⟨2,0x87e6533,0x111001020011,[.raw 2 0x357dff5 8 0x13302012c020704]⟩,⟨2,0x10cdfeb,0x1000100120100,[.raw 2 0x1fdf7df 10 0x12f0201330207020306]⟩,⟨2,0x25b7fa4,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020704]⟩,⟨2,0xe1322a,0x1000110120100,[.raw 2 0x1fd77df 10 0x12f0207040133020304]⟩,⟨2,0x5aafc0c,0x1101001020011,[.raw 2 0x177dff5 8 0x13702012e020704]⟩,⟨2,0x119727da,0x110010000211,[.raw 2 0x35f7ff5 10 0x13402012c0209020606]⟩,⟨2,0x10cb2ba7,0x1000110101120,[.raw 2 0x1fd775f 6 0x13802013302]⟩,⟨2,0x2a05cce,0x110001000211,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t178.length) := [(0x11725f,0,0),(0x22f2b3,0,1),(0x22f879,0,2),(0x22eee5,0,3),(0x22ed2f,0,4),(0x22e87e,0,5),(0x22f06e,0,6),(0x22ebf0,0,7),(0x22e8c2,0,8),(0x22f243,0,9),(0x22f351,0,10),(0x22ec23,0,11),(0x22f3d1,0,12),(0x117473,1,1),(0x22ed48,1,2),(0x22eefb,1,3),(0x22f04e,1,4),(0x22ee40,1,5),(0x22e8e7,1,6),(0x22f3fb,1,7),(0x22ee7c,1,8),(0x22ed80,1,9),(0x22f24c,1,10),(0x22ec28,1,11),(0x22f342,1,12),(0x11733b,2,2),(0x22ef1a,2,3),(0x22ed3e,2,4),(0x22f430,2,5),(0x22ec76,2,6),(0x22f563,2,7),(0x22f3fb,2,8),(0x22ed12,2,9),(0x22ec22,2,10),(0x22f024,2,11),(0x22eb9e,2,12),(0x11775e,3,3),(0x22eecf,3,4),(0x22eeeb,3,5),(0x22eedf,3,6),(0x22eee1,3,7),(0x22eec8,3,8),(0x22eee1,3,9),(0x22eeff,3,10),(0x22eef9,3,11),(0x22eed9,3,12),(0x116aa5d1,3,24),(0x2e9f380f,3,30),(0x7c99aa59,3,37),(0x63e1344,3,39),(0x410df6,3,42),(0x7196540e,3,45),(0x8a8ee6c1,3,47),(0x43f629df,3,48),(0xf1146177,3,52),(0xf86e266d,3,56),(0x117611,4,4),(0x22f644,4,5),(0x22f3c5,4,6),(0x22ea9f,4,7),(0x22f638,4,8),(0x22efa8,4,9),(0x22eb36,4,10),(0x22f3d8,4,11),(0x22e352,4,12),(0x1174c6,5,5),(0x22f180,5,6),(0x22ecd6,5,7),(0x22e91d,5,8),(0x22ef3b,5,9),(0x22ee30,5,10),(0x22e9f2,5,11),(0x22f564,5,12),(0x11778e,6,6),(0x22e94e,6,7),(0x22f1ab,6,8),(0x22ec5b,6,9),(0x22ee86,6,10),(0x22f244,6,11),(0x22ebc9,6,12),(0x11764e,7,7),(0x22ecba,7,8),(0x22ead1,7,9),(0x22eda5,7,10),(0x22f073,7,11),(0x22f507,7,12),(0x23cf731b,7,35),(0x11745a,8,8),(0x22ef57,8,9),(0x22ee8d,8,10),(0x22ea39,8,11),(0x22f5c2,8,12),(0x1174f2,9,9),(0x22ef40,9,10),(0x22f37a,9,11),(0x22f0be,9,12),(0x1177bc,10,10),(0x22f2d2,10,11),(0x22ede6,10,12),(0x11744e,11,11),(0x22f274,11,12),(0x11730f,12,12),(0x57df46a,13,48),(0x8fa372b,15,35),(0x213f0c4e,16,53),(0xde55a2,17,35),(0x174eb2a0,18,49),(0xc8ecf21,23,35),(0xe5fe03f,23,46),(0x337f52c,23,52),(0x252f1ebc,23,56),(0x32793d59,24,56),(0x918f0ff,25,34),(0x22d49a2,25,39),(0xa3dcbd,25,40),(0x1767f31,25,44),(0xc3684d0,25,47),(0x295bc975,25,48),(0x141c6414,25,50),(0xd28fde8,25,51),(0x22f09790,25,52),(0x2bf8f407,25,53),(0xaa942b6,25,55),(0xa949cce,29,48),(0x2680a88,31,35),(0x9730fb0,34,48),(0x84e490b,35,40),(0xa49364,35,41),(0x7f6003,35,42),(0x2c0ba3b1,35,45),(0x8416a5d8,35,47),(0xda9cc49b,35,54),(0xa9ae0ceb,35,56),(0x6273e744,36,45),(0x26bc715b,36,50),(0x130b6e5f,36,53),(0x519d8c8,39,46),(0x5b174a7,39,48),(0x14cee53,39,49),(0xc25f57,39,50),(0x4a5fbc8,39,53),(0x1cb08c1,40,46),(0x25518c8,40,48),(0x1c6758f,40,49),(0x966de0,40,52),(0x10acf40,40,53),(0xa221a1,40,56),(0x1d9248d0,43,47),(0x424a1823,43,48),(0x11babeb4,43,49),(0xd24b068,43,53),(0x256af03,43,56),(0x4fd9706b,44,52),(0x1f0d9c6e,46,52),(0x858535ef,46,53),(0x11f9e37b,46,56),(0x33b5ce7,48,51),(0x879dbed8,48,52),(0x140ed72f,49,50),(0x77b75d2,49,53),(0x5a03aebf,49,55),(0x678a5465,50,52),(0x41d6a895,50,56),(0x964e9658,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2bfb5,![40,-9,-38,0,-13,25,-10,9,25,-37,3,25,-1]),(0x3c9624,![40,8,-18,0,21,-29,9,4,-29,9,8,-6,-7]),(0x1f5f1,![22,8,-19,0,-39,35,-9,22,37,12,-7,1,-40]),(0x13a462,![40,22,-30,0,-18,-28,9,-7,-24,15,25,23,7]),(0x116805,![16,12,2,0,13,-18,-16,-38,-18,-25,-10,10,40]),(0xbdd10,![37,21,-29,0,-20,11,0,-8,11,-5,-15,40,-27]),(0x17275e,![0,40,-6,0,-7,-24,37,4,-24,24,1,-9,5]),(0x5ca72,![12,21,9,0,-40,-1,-37,37,-1,-5,4,-10,22]),(0x10e1ca,![40,-23,-35,0,27,-9,-1,26,-9,7,5,-17,10])]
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
theorem conclusion : AffineWireTree.Solves t178 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N178

namespace W113Vega13.C00.N179
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t179.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x96374b1,0x100100121100,[.raw 2 0x37df75f 12 0x12b02013501330130020608]⟩,⟨2,0x4b9cf65,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020704]⟩,⟨2,0x13072c2e,0x110020000111,[.raw 2 0x35fffd5 8 0x134020135020604]⟩,⟨2,0xf8d088f,0x110010000211,[.raw 2 0x35f7ff5 10 0x13402012c0209020606]⟩,⟨2,0xa9e95ae,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013302]⟩,⟨2,0x4abb7e,0x111001020011,[.raw 2 0x357dff5 8 0x13302012c020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t179.length) := [(0x24cc9,0,0),(0x498b5,0,1),(0x49883,0,2),(0x4999c,0,3),(0x499a7,0,4),(0x49786,0,5),(0x497d4,0,6),(0x496b3,0,7),(0x49792,0,8),(0x4988d,0,9),(0x4986a,0,10),(0x49a6d,0,11),(0x49a44,0,12),(0xdbf45234,0,53),(0x24c3c,1,1),(0x498d4,1,2),(0x49901,1,3),(0x4988e,1,4),(0x498e2,1,5),(0x49871,1,6),(0x4988e,1,7),(0x498bc,1,8),(0x49896,1,9),(0x49815,1,10),(0x49888,1,11),(0x498cd,1,12),(0x24ca1,2,2),(0x4987b,2,3),(0x49784,2,4),(0x4995e,2,5),(0x498c1,2,6),(0x49982,2,7),(0x4994c,2,8),(0x49890,2,9),(0x49801,2,10),(0x4979c,2,11),(0x497cf,2,12),(0x5ce8bed0,2,53),(0x24ca2,3,3),(0x49a17,3,4),(0x49709,3,5),(0x4977e,3,6),(0x4964b,3,7),(0x49715,3,8),(0x49845,3,9),(0x498bc,3,10),(0x49a97,3,11),(0x49aa6,3,12),(0x81a69b84,3,29),(0x29fb07e82,3,36),(0x132e7b5,3,39),(0x4ec6f20,3,40),(0x10fdbd50a,3,52),(0xf9d49bb6,3,53),(0x24e78,4,4),(0x494e2,4,5),(0x496ab,4,6),(0x49364,4,7),(0x4951c,4,8),(0x49806,4,9),(0x49a33,4,10),(0x49d1c,4,11),(0x49cc5,4,12),(0x24dc6,5,5),(0x49a5b,5,6),(0x49ce5,5,7),(0x49b78,5,8),(0x49920,5,9),(0x49784,5,10),(0x494f5,5,11),(0x494eb,5,12),(0x24ce3,6,6),(0x49b5f,6,7),(0x49a55,6,8),(0x498e9,6,9),(0x4982e,6,10),(0x49651,6,11),(0x4963e,6,12),(0xbe4ad2ea,6,49),(0x1fe1c458c,6,53),(0x24f93,7,7),(0x49ce5,7,8),(0x49956,7,9),(0x49779,7,10),(0x492f0,7,11),(0x492d9,7,12),(0xf35a8af0,7,48),(0x24dc5,8,8),(0x4990c,8,9),(0x49788,8,10),(0x49503,8,11),(0x494fd,8,12),(0x24c68,9,9),(0x4985d,9,10),(0x4983a,9,11),(0x4981b,9,12),(0x38f36db6,9,47),(0x101ab6487,9,49),(0x181acdaeb,9,53),(0x24ccb,10,10),(0x49951,10,11),(0x49966,10,12),(0x24ec4,11,11),(0x49da5,11,12),(0x28ed5efe,11,48),(0xd781e06f,11,50),(0x24ec6,12,12),(0xf0be719,13,35),(0x1279c69e,13,48),(0x13cdfff8,13,50),(0x4d194be0,14,35),(0x16ecf204,14,49),(0x98680c3,16,48),(0x801613f,17,47),(0x4442ad65,17,49),(0x24886fac,18,35),(0x1666479,18,50),(0x1c7e554d,18,52),(0x61d50de,19,48),(0x47faf1fc,22,35),(0x15edeb08,22,49),(0x24f588cf,23,35),(0x14c34b6,24,39),(0xe02aba,24,47),(0x61bf10ba,25,36),(0xffba38,25,39),(0x183f2f,25,45),(0x63af902,25,46),(0x3cd8f10,25,50),(0x20877107,26,35),(0x10ad8487,26,49),(0x20cc8413,26,53),(0x2a0fb9d,27,35),(0x74b6937,27,48),(0x18f5168,27,49),(0x258a735,28,49),(0xf2084e9,29,29),(0x29b3f877,29,35),(0x15801ac4,29,44),(0x1113a814,29,48),(0xb66ad18,29,50),(0xf9c6516,31,48),(0x159d619a,31,49),(0x8866f99,32,49),(0x5e4fd4df,33,35),(0xb847fe6,33,49),(0x253db11,35,38),(0x316c05f,35,39),(0x4da451,35,42),(0xb7ccbf13,35,51),(0xe3ed560e,36,46),(0x6515a7e5,36,50),(0x47b86cf7,36,51),(0x196e3dc,38,47),(0x461df73,39,44),(0x35a83ed,39,46),(0x3ded7,39,48),(0x389bf5c,39,52),(0x5118b4,40,44),(0x2736fc,40,46),(0x1019f9d,40,50),(0x95f016,41,48),(0x525a26a0,43,47),(0x707667e5,43,52),(0x825049a9,44,52),(0x243d01fe,44,53),(0x1fab1035,45,52),(0x4261ee7a,46,53),(0x35762b9c,50,50),(0x70d8bc1e,50,52),(0x518d2049,51,53),(0x24ed3ef9,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xb6bcb8,![3,-1,-4,1,3,-1,1,0,-1,-2,4,-1,-1]),(0x1343852,![2,1,0,2,2,-2,-2,-4,-2,0,-1,4,4]),(0xa9ff0,![22,7,1,20,20,-20,-18,-40,-20,-1,-9,38,38]),(0x5ffc8,![3,-5,-12,9,40,-31,-15,-40,-31,-6,20,32,32])]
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
theorem conclusion : AffineWireTree.Solves t179 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N179

namespace W113Vega13.C00.N182
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t182
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t182.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x29e78,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020704]⟩,⟨2,0x67ca6,0x110012000111,[.raw 2 0x35f7fd5 6 0x13602013402]⟩,⟨2,0x1a637,0x2110010000111,[.raw 2 0x35f7fd5 8 0x130020b04013402]⟩,⟨2,49886,0x110210000111,[.raw 2 0x35f7fd5 29 0x5360f350a320a300a2f0f2d052b0a22021d021b06190a0b1e19013402]⟩,⟨2,24290,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704012c02]⟩,⟨2,0x3177b,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013302]⟩,⟨2,18353,0x111001020011,[.raw 2 0x357dff5 8 0x13302012c020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t182.length) := [(1733,0,0),(3944,0,1),(3451,0,2),(4998,0,3),(3311,0,4),(2904,0,5),(4554,0,6),(4009,0,7),(2804,0,8),(4916,0,9),(4071,0,10),(3976,0,11),(4734,0,12),(0x5f6c96,0,35),(0x3f1f54,0,53),(1767,1,1),(3590,1,2),(3417,1,3),(3741,1,4),(3938,1,5),(3538,1,6),(3955,1,7),(4045,1,8),(3610,1,9),(3738,1,10),(3571,1,11),(3460,1,12),(2309,2,2),(3010,2,3),(3720,2,4),(4438,2,5),(2945,2,6),(3366,2,7),(4507,2,8),(2277,2,9),(3566,2,10),(3813,2,11),(2821,2,12),(0xb8f16,2,53),(1984,3,3),(4013,3,4),(4223,3,5),(3014,3,6),(4073,3,7),(4207,3,8),(3102,3,9),(3960,3,10),(3399,3,11),(2780,3,12),(0x1e12c6,3,25),(0x1b598a,3,34),(0x1273c8,3,36),(50914,3,39),(0x36339,3,40),(0x1cd9b6,3,47),(0x216af7,3,50),(88366,3,53),(1712,4,4),(3441,4,5),(4271,4,6),(3972,4,7),(3345,4,8),(4389,4,9),(3724,4,10),(3789,4,11),(4285,4,12),(0x26cf88,4,35),(1680,5,5),(4062,5,6),(3250,5,7),(3365,5,8),(3707,5,9),(3837,5,10),(4244,5,11),(4139,5,12),(1722,6,6),(3947,6,7),(4090,6,8),(3814,6,9),(3529,6,10),(3282,6,11),(3420,6,12),(25248,6,25),(0xb8e08,6,53),(1765,7,7),(3282,7,8),(4247,7,9),(3822,7,10),(3785,7,11),(4149,7,12),(0x280cfd,7,48),(1683,8,8),(3727,8,9),(3830,8,10),(4249,8,11),(4161,8,12),(2360,9,9),(3499,9,10),(2978,9,11),(3878,9,12),(0x28f531,9,47),(0x509cf2,9,53),(1949,10,10),(3741,10,11),(3437,10,12),(1814,11,11),(3030,11,12),(0x75d7d,11,48),(1632,12,12),(0x1d411,13,35),(0xc422e,13,50),(0x17fcf2,14,35),(0x18f5f,14,47),(24318,15,35),(0x40b26,15,48),(0x11d802,17,35),(0x6c665,18,50),(67820,20,35),(92147,23,25),(0x772c0,24,48),(0x253ea,25,25),(1273,25,39),(8256,25,40),(0x87f96,25,46),(0xb93d4,25,48),(0x32b08,25,50),(54852,25,51),(74222,25,54),(0x87bf0,26,35),(6541,26,39),(0xe1966,26,53),(0x6adae,28,35),(93528,29,35),(0x3bff2,29,50),(83811,33,35),(0x76a12,34,49),(0x12339e,34,50),(0xf7eff,34,51),(0x20a4c,35,41),(85098,35,47),(0x1ce2b0,36,43),(0x4e689,36,46),(0x103517,36,50),(0x1e1629,36,51),(0x82751,37,48),(73840,39,43),(26177,39,46),(63602,39,48),(60354,39,49),(11107,39,51),(31012,40,43),(25881,40,46),(47986,40,48),(17303,40,49),(31266,40,51),(0x17c9aa,43,47),(98289,43,48),(0x5461e,43,52),(0x68b39,45,48),(0x1e8dac,46,53),(0xdf283,47,48),(0x34f7f,47,49),(0x67304,47,51),(0x789fe,47,54),(0x1de497,48,54),(0x98108,50,50),(0xfbe7c,50,52),(0x41663,51,53),(0x3ce6b4,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(677,![40,-6,-28,33,7,-2,-12,9,-2,-3,15,-3,-12]),(12643,![0,2,1,2,2,-2,-1,-4,-2,0,0,2,3]),(1195,![4,22,5,24,21,-24,-8,-40,-24,0,-4,23,26]),(1941,![21,13,-9,13,27,-18,2,-40,-18,-12,16,11,5]),(741,![40,-10,-24,-20,20,20,-25,7,20,-19,-4,-16,-28]),(622,![16,2,-31,-8,8,-11,14,14,-11,40,-5,-15,19])]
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
theorem conclusion : AffineWireTree.Solves t182 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N182

namespace W113Vega13.C00.N183
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t183.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xf2f8165f97ce059cabe,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020133020704]⟩,⟨2,0x1fef91cdbb2c971ab1e6,0x110101001120,[.raw 2 0x35ddf5f 23 0x131020a36053505330530052d052b0a220819020e0f13]⟩,⟨2,0x990f930752adc90f0de,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,0xce64a2d2158ce7dd2de,0x2110010000111,[.raw 2 0x35f7fd5 8 0x130020b04013402]⟩,⟨2,0x89d0ae2817e2d795d14,0x2010010000111,[.raw 2 0x3df7fd5 8 0x130020134020b04]⟩,⟨2,0x1f362b10c16be5fa46c,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b02323219313230192e03280227322328190a160a157d15]⟩,⟨2,0x39b25d329ce0706c70a,0x100100121100,[.raw 2 0x37df75f 12 0x12b02013401330130020708]⟩,⟨2,0x359aa761c94d4ec3b2a,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0xf22efa2070f2414656a,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13602052f052d021f021e021d0219020e0a0f]⟩,⟨2,0xb45774dcbaa2dfed0d6,0x2001100111000,[.raw 2 0x3f5f57f 10 0x136020130020b020606]⟩,⟨2,0x3284b568bd2921abe50,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201320207020306]⟩,⟨2,0xeab4ce5981f95dfca94,0x100200111100,[.raw 2 0x37ff55f 12 0x12b02013401320130020708]⟩,⟨2,0x1e7b101a5b72abdbe5c4,0x1001010110021,[.raw 2 0x1f775fd 23 0xa36053505330530052d052b0a220819020e0f13013102]⟩,⟨2,0x2f9979e00b5fbdc7ff6,0x1001210110001,[.raw 2 0x1f775fd 23 0xf360a2f192d05250a22041d0c190218020e1913013102]⟩,⟨2,0x19c69a7994e021142a,0x110201001110,[.raw 2 0x35fdf57 23 0x131020f360a2f192d05250a22041d0c190218020e1913]⟩,⟨2,0x4cd65e71546cf6887c0,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013302]⟩,⟨2,0x4e9930c5bbd5ec8a7e4,0x1011211000011,[.raw 2 0x1d75ff5 12 0x13401320130020708012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t183.length) := [(0x6448cdd95ad2c208b42c,3,18),(0xb04f65ed307d9090eac,3,19),(0x1186942a9cbf21a495c4,6,39),(0x249a9167fceb14548d8c,11,14),(0x52b65b7c47dc1775370,13,13),(0x16259998cb7a14d830d4,13,14),(0x124de6480477c1650c2c,13,18),(0xd3196b7b2bacca382a4,13,26),(0x188111372de8b3494368,13,35),(0x1d0b0354843d58200596,13,43),(0x8dc98276af10d3d32a0,13,51),(0xccca548f7b37699ae10,14,14),(0x9ef7c650db1064ef4f4,15,48),(0x1983332f5485ad83e25e,17,54),(0x506ef9bdd5007746320,18,43),(0x9078b8dc2b343f4a884,18,49),(0x2ef671e3cb729e753814,20,35),(0x13d4b64b9a86f1a39c36,20,45),(0x139bb99346e0aa9ff178,21,25),(0x1a0cd5bb146eadb7dc74,21,53),(0xa9ae22058bf435a23fc,22,35),(0x2b29b8e433578771eebe,22,48),(0x265137d95150082a8f8c,22,51),(0x1f986c44ca3183ddd348,22,53),(0x17587891e034c6c08820,24,25),(0x44f0113b998a2bfda4,24,27),(0x1aa9c0ac19e9af8093e,24,39),(0xd81fb3764aef3e8772,24,40),(0x3964c0f7e5167149fea,24,42),(0x2d83e91b6634ce2fcc80,24,50),(0x148328da4f5de7caeee4,25,25),(0x6a272dc66e851bbc338,25,27),(0x69db4c1ec3f343dac,25,29),(0x1b40a00ef01614389c2,25,38),(0x620a01a0cb5ba7022b4,25,40),(0x16aa8905db552aebb70,25,41),(0x34df100ef139e7406e52,25,46),(0x86ae48b3af250d200590,26,35),(0x4c852e4030cd52e4bade,26,43),(0x7ad688d83bd8fc7f0800,26,48),(0x32ea624095b330f8348,26,51),(0x6d42b0231f20ec95ba00,26,54),(0x75139456f8c8cc276a8,27,30),(0x13c508d0397792c0608,27,39),(0x2a3849725da1ea79ab6e,27,46),(0x25731b7def7ee7c4dd8,28,29),(0x2064692291196bbafba,28,53),(0x189301835ca1e0946b4,29,40),(0x146491efdbece9f15d0e,29,46),(0x10f7a013860403479ea8,30,46),(0xcc161e1b4194ea10ffe,30,48),(0x43d856b9b7dc47c8536,31,40),(0x2ea5b16b869a7ac93056,31,49),(0x2fa9e47df3038181a7a0,31,53),(0x100386a13ef062de9b22,32,47),(0x2b4669e5727375945360,32,48),(0x1967af11311a68dc23ba,33,45),(0x15136f128b96c7125226,33,53),(0x4159bd4e7ee1c7aa6f76,33,54),(0x1d0124cb8bb5e34c6c46,35,38),(0xd6d38721ee2d8be82b0,35,41),(0x6c00566d1ce29085b8c,38,43),(0x96f4365eea758e68272,38,45),(0x25e24b858a084b26276,38,48),(0x22ea540328c00a8ef6,38,50),(0x4a5da9eb4b1604d09b5,38,53),(0x1919d71de9f0de931c33,38,54),(0x1afd88eb9d140956f80,39,48),(0x9a340ead326904d442,40,43),(0x4a0565a30f9cf3a6282,40,45),(0x5363a9148039f7820f2,40,46),(0x836cd36b5aa9a8d4153,40,48),(0x12a1528cd367e4d9eb0,40,51),(0xa299d83c3bffe0633b8,41,51),(0xb93b47440229ed8c615,46,46)]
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
theorem conclusion : AffineWireTree.Solves t183 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N183

namespace W113Vega13.C00.N184
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t184.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,88896,0x110110201110,[.raw 2 0x35d7f57 10 0x1310222020706013502]⟩,⟨2,21733,0x110112001110,[.raw 2 0x35d7f57 8 0x131020704013502]⟩,⟨2,78029,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020132020704]⟩,⟨2,29967,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201300209020606]⟩,⟨2,0x33a6d,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013302]⟩,⟨2,0x36ee3,0x110102001110,[.raw 2 0x35dff57 8 0x131020135020704]⟩,⟨2,7666,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704012c02]⟩,⟨2,46521,0x1001012110001,[.raw 2 0x1f775fd 8 0x135020704013102]⟩,⟨2,1524,0x111211001011,[.raw 2 0x3575f75 10 0x1320207020306012f02]⟩,⟨2,0x1e1d3,0x111001020011,[.raw 2 0x357dff5 8 0x13302012c020704]⟩,⟨2,79979,0x2010010000111,[.raw 2 0x3df7fd5 8 0x130020134020b04]⟩,⟨2,65464,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13002012b0209020606]⟩,⟨2,20314,0x2101101111000,[.raw 2 0x375d57f 8 0x134020b04013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t184.length) := [(4137,0,0),(8018,0,1),(8416,0,2),(9267,0,3),(8637,0,4),(8855,0,5),(8522,0,6),(9523,0,7),(8373,0,8),(8028,0,9),(8607,0,10),(8793,0,11),(8665,0,12),(4418,1,1),(8246,1,2),(7859,1,3),(8469,1,4),(9636,1,5),(9114,1,6),(8569,1,7),(7798,1,8),(9530,1,9),(7521,1,10),(7397,1,11),(9963,1,12),(4303,2,2),(8862,2,3),(8625,2,4),(8353,2,5),(8474,2,6),(9343,2,7),(8661,2,8),(7720,2,9),(9039,2,10),(9291,2,11),(8111,2,12),(0xaaa5c,3,3),(8443,3,4),(7230,3,5),(8183,3,6),(8665,3,7),(10414,3,8),(0x2aa1a0,3,9),(9284,3,10),(10160,3,11),(7087,3,12),(38449,3,24),(0x19fef,3,35),(0x2158b,3,38),(0x280989,3,43),(0x3d8a7e,3,45),(0x2c53e2,3,48),(0x23fcbd,3,49),(0x395caf,3,51),(0x170793,3,53),(4195,4,4),(8931,4,5),(8579,4,6),(8142,4,7),(8675,4,8),(9315,4,9),(7862,4,10),(7770,4,11),(9206,4,12),(4121,5,5),(8797,5,6),(7017,5,7),(8579,5,8),(9188,5,9),(8747,5,10),(8411,5,11),(8205,5,12),(4383,6,6),(7943,6,7),(8171,6,8),(9278,6,9),(8261,6,10),(7965,6,11),(8957,6,12),(19612,6,39),(3563,7,7),(10265,7,8),(8257,7,9),(9390,7,10),(9446,7,11),(7066,7,12),(82919,7,43),(0x20fefc,7,48),(4068,8,8),(7424,8,9),(9121,8,10),(9229,8,11),(8243,8,12),(4452,9,9),(8587,9,10),(8407,9,11),(8907,9,12),(0x16ca68,9,36),(3954,10,10),(8230,10,11),(9134,10,12),(4216,11,11),(8834,11,12),(0x8b3bf,11,49),(3958,12,12),(0xcf6e2,12,43),(0x4aac9,13,35),(0xadfb8,14,34),(9004,14,39),(0x2f5f2,14,48),(0x29180,15,43),(53802,15,48),(0x1640a3,16,35),(79783,16,43),(0x3366f,16,48),(0x6c71f,16,51),(19099,17,43),(0x21c5c,24,34),(0x44d05,24,35),(57720,24,39),(0xf9d0d,24,43),(0x52b51,24,45),(0x635a3,24,48),(0x52889,24,53),(0x4a84a,25,35),(6679,25,39),(12662,25,40),(0x59333,25,43),(50227,25,48),(0x1ceb3,26,48),(0xc9cfb,29,35),(82090,30,48),(46812,31,39),(1376,31,40),(52317,31,43),(0x1b4648,34,35),(0x10ac75,34,45),(0x72691,34,51),(6640,34,53),(0x12197c,35,36),(0x7abbb,35,48),(37883,36,38),(0x146d6b,36,43),(0x3a0d43,36,45),(0x1346e9,36,51),(0x2f5574,36,53),(4165,38,50),(22224,39,43),(86286,39,49),(788,39,51),(40602,39,53),(22944,40,49),(0x344884,43,49),(0x60d51,45,45),(0x45b76,45,46),(11806,45,52),(0xb94e4,46,50),(0x5b7a5,48,48),(0x2c20ae,48,49),(0x9a0e4,49,50),(0x11c115,49,51),(0x13a294,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(88357,![1,0,0,1,1,-2,0,-2,-1,-1,-2,4,4]),(249,![22,-15,29,9,-35,-9,-14,-32,40,36,-30,-33,18]),(319,![2,19,6,40,4,-5,-7,-18,-19,9,15,-6,-9]),(966,![14,21,1,-33,6,-27,-1,-40,21,-4,19,19,-32]),(6,![12,-38,17,40,-14,-23,-20,29,35,-34,16,30,-24])]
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
theorem conclusion : AffineWireTree.Solves t184 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N184

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve184 : AffineWireTree.Solves t184 goal := N184.conclusion
theorem solve183 : AffineWireTree.Solves t183 goal := N183.conclusion
theorem solve182 : AffineWireTree.Solves t182 goal := N182.conclusion
theorem solve181 : AffineWireTree.Solves t181 goal := AffineWireTree.combine t181 l181 goal solve182 solve183
theorem solve180 : AffineWireTree.Solves t180 goal := AffineWireTree.combine t180 l180 goal solve181 solve184
theorem solve179 : AffineWireTree.Solves t179 goal := N179.conclusion
theorem solve178 : AffineWireTree.Solves t178 goal := N178.conclusion
theorem solve177 : AffineWireTree.Solves t177 goal := N177.conclusion
theorem solve176 : AffineWireTree.Solves t176 goal := AffineWireTree.combine t176 l176 goal solve177 solve178
theorem solve175 : AffineWireTree.Solves t175 goal := N175.conclusion
theorem solve174 : AffineWireTree.Solves t174 goal := AffineWireTree.combine t174 l174 goal solve175 solve176
theorem solve173 : AffineWireTree.Solves t173 goal := N173.conclusion
theorem solve172 : AffineWireTree.Solves t172 goal := AffineWireTree.combine t172 l172 goal solve173 solve174
theorem solve171 : AffineWireTree.Solves t171 goal := AffineWireTree.combine t171 l171 goal solve172 solve179
theorem solve170 : AffineWireTree.Solves t170 goal := AffineWireTree.combine t170 l170 goal solve171 solve180
theorem solve169 : AffineWireTree.Solves t169 goal := N169.conclusion
theorem solve168 : AffineWireTree.Solves t168 goal := N168.conclusion
theorem solve167 : AffineWireTree.Solves t167 goal := N167.conclusion
theorem solve166 : AffineWireTree.Solves t166 goal := N166.conclusion
theorem solve165 : AffineWireTree.Solves t165 goal := AffineWireTree.combine t165 l165 goal solve166 solve167
theorem solve164 : AffineWireTree.Solves t164 goal := AffineWireTree.combine t164 l164 goal solve165 solve168
theorem solve163 : AffineWireTree.Solves t163 goal := AffineWireTree.combine t163 l163 goal solve164 solve169
theorem solve162 : AffineWireTree.Solves t162 goal := AffineWireTree.combine t162 l162 goal solve163 solve170
theorem solve161 : AffineWireTree.Solves t161 goal := N161.conclusion
theorem solve160 : AffineWireTree.Solves t160 goal := N160.conclusion
theorem solve159 : AffineWireTree.Solves t159 goal := AffineWireTree.combine t159 l159 goal solve160 solve161
theorem solve158 : AffineWireTree.Solves t158 goal := N158.conclusion
theorem solve157 : AffineWireTree.Solves t157 goal := N157.conclusion
theorem solve156 : AffineWireTree.Solves t156 goal := N156.conclusion
theorem solve155 : AffineWireTree.Solves t155 goal := N155.conclusion
theorem solve154 : AffineWireTree.Solves t154 goal := AffineWireTree.combine t154 l154 goal solve155 solve156
theorem solve153 : AffineWireTree.Solves t153 goal := AffineWireTree.combine t153 l153 goal solve154 solve157
theorem solve152 : AffineWireTree.Solves t152 goal := N152.conclusion
theorem solve151 : AffineWireTree.Solves t151 goal := AffineWireTree.combine t151 l151 goal solve152 solve153
theorem solve150 : AffineWireTree.Solves t150 goal := AffineWireTree.combine t150 l150 goal solve151 solve158
theorem solve149 : AffineWireTree.Solves t149 goal := N149.conclusion
theorem solve148 : AffineWireTree.Solves t148 goal := AffineWireTree.combine t148 l148 goal solve149 solve150
theorem solve147 : AffineWireTree.Solves t147 goal := AffineWireTree.combine t147 l147 goal solve148 solve159
theorem solve146 : AffineWireTree.Solves t146 goal := N146.conclusion
theorem solve145 : AffineWireTree.Solves t145 goal := N145.conclusion
theorem solve144 : AffineWireTree.Solves t144 goal := AffineWireTree.combine t144 l144 goal solve145 solve146
theorem solve143 : AffineWireTree.Solves t143 goal := N143.conclusion
theorem solve142 : AffineWireTree.Solves t142 goal := N142.conclusion
theorem solve141 : AffineWireTree.Solves t141 goal := AffineWireTree.combine t141 l141 goal solve142 solve143
theorem solve140 : AffineWireTree.Solves t140 goal := N140.conclusion
theorem solve139 : AffineWireTree.Solves t139 goal := N139.conclusion
theorem solve138 : AffineWireTree.Solves t138 goal := N138.conclusion
theorem solve137 : AffineWireTree.Solves t137 goal := AffineWireTree.combine t137 l137 goal solve138 solve139
theorem solve136 : AffineWireTree.Solves t136 goal := AffineWireTree.combine t136 l136 goal solve137 solve140
theorem solve135 : AffineWireTree.Solves t135 goal := AffineWireTree.combine t135 l135 goal solve136 solve141
theorem solve134 : AffineWireTree.Solves t134 goal := AffineWireTree.combine t134 l134 goal solve135 solve144
theorem solve133 : AffineWireTree.Solves t133 goal := N133.conclusion
theorem solve132 : AffineWireTree.Solves t132 goal := AffineWireTree.combine t132 l132 goal solve133 solve134
theorem solve131 : AffineWireTree.Solves t131 goal := N131.conclusion
theorem solve130 : AffineWireTree.Solves t130 goal := N130.conclusion
theorem solve129 : AffineWireTree.Solves t129 goal := AffineWireTree.combine t129 l129 goal solve130 solve131
theorem solve128 : AffineWireTree.Solves t128 goal := N128.conclusion
theorem solve127 : AffineWireTree.Solves t127 goal := AffineWireTree.combine t127 l127 goal solve128 solve129
theorem solve126 : AffineWireTree.Solves t126 goal := N126.conclusion
theorem solve125 : AffineWireTree.Solves t125 goal := AffineWireTree.combine t125 l125 goal solve126 solve127
theorem solve124 : AffineWireTree.Solves t124 goal := AffineWireTree.combine t124 l124 goal solve125 solve132
theorem solve123 : AffineWireTree.Solves t123 goal := N123.conclusion
theorem solve122 : AffineWireTree.Solves t122 goal := N122.conclusion
theorem solve121 : AffineWireTree.Solves t121 goal := AffineWireTree.combine t121 l121 goal solve122 solve123
theorem solve120 : AffineWireTree.Solves t120 goal := AffineWireTree.combine t120 l120 goal solve121 solve124
theorem solve119 : AffineWireTree.Solves t119 goal := N119.conclusion
theorem solve118 : AffineWireTree.Solves t118 goal := N118.conclusion
theorem solve117 : AffineWireTree.Solves t117 goal := AffineWireTree.combine t117 l117 goal solve118 solve119
theorem solve116 : AffineWireTree.Solves t116 goal := N116.conclusion
theorem solve115 : AffineWireTree.Solves t115 goal := AffineWireTree.combine t115 l115 goal solve116 solve117
theorem solve114 : AffineWireTree.Solves t114 goal := AffineWireTree.combine t114 l114 goal solve115 solve120
theorem solve113 : AffineWireTree.Solves t113 goal := AffineWireTree.combine t113 l113 goal solve114 solve147
theorem solve112 : AffineWireTree.Solves t112 goal := AffineWireTree.combine t112 l112 goal solve113 solve162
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
    have v112 : Valid t112 x := by
      refine push_valid 38 t6 ⟨negLinear l6, true⟩ x v6 ?_
      change 0 < evalLinear (negLinear l6) x
      rw [evalLinear_neg, e6]
      exact neg_pos.mpr (hneg 4785 (by decide))
    exact solve112 x (fun j => hw.nonneg _) (weights_mass w hw) v112
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := W113Vega13.PhysicalCase.solution
