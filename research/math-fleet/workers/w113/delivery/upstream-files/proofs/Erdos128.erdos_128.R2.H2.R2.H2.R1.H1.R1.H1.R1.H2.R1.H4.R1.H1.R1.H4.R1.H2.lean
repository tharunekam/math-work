import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
def t656 := AffineClosure.negative t2 l2
def l656 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t754 := AffineClosure.negative t656 l656
def l754 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t862 := AffineClosure.negative t754 l754
def l862 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t863 := AffineClosure.positive t862 l862
def l863 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t864 := AffineClosure.positive t863 l863
def l864 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t865 := AffineClosure.positive t864 l864
def l865 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,1,-1,1]
def t866 := AffineClosure.positive t865 l865
def l866 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,-1,1,-1]
def t867 := AffineClosure.positive t866 l866
def l867 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t868 := AffineClosure.positive t867 l867
def t869 := AffineClosure.negative t867 l867
def l869 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t870 := AffineClosure.positive t869 l869
def l870 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t871 := AffineClosure.positive t870 l870
def l871 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t872 := AffineClosure.positive t871 l871
def t873 := AffineClosure.negative t871 l871
def t874 := AffineClosure.negative t870 l870
def t875 := AffineClosure.negative t869 l869
def t876 := AffineClosure.negative t866 l866
def l876 : Linear 13 := ![-1,1,1,1,-1,1,-1,-1,-1,-1,-1,-1,1]
def t877 := AffineClosure.positive t876 l876
def t878 := AffineClosure.negative t876 l876
def t879 := AffineClosure.negative t865 l865
def l879 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t880 := AffineClosure.positive t879 l879
def l880 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,-1,-1,1]
def t881 := AffineClosure.positive t880 l880
def l881 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t882 := AffineClosure.positive t881 l881
def l882 : Linear 13 := ![-1,1,1,1,-1,1,-1,-1,-1,1,1,-1,-1]
def t883 := AffineClosure.positive t882 l882
def t884 := AffineClosure.negative t882 l882
def l884 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,1]
def t885 := AffineClosure.positive t884 l884
def l885 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t886 := AffineClosure.positive t885 l885
def t887 := AffineClosure.negative t885 l885
def t888 := AffineClosure.negative t884 l884
def t889 := AffineClosure.negative t881 l881
def t890 := AffineClosure.negative t880 l880
def l890 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t891 := AffineClosure.positive t890 l890
def t892 := AffineClosure.negative t890 l890
def t893 := AffineClosure.negative t879 l879
def l893 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,1,1,-1]
def t894 := AffineClosure.positive t893 l893
def l894 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t895 := AffineClosure.positive t894 l894
def l895 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t896 := AffineClosure.positive t895 l895
def l896 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t897 := AffineClosure.positive t896 l896
def t898 := AffineClosure.negative t896 l896
def l898 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t899 := AffineClosure.positive t898 l898
def t900 := AffineClosure.negative t898 l898
def t901 := AffineClosure.negative t895 l895
def l901 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t902 := AffineClosure.positive t901 l901
def t903 := AffineClosure.negative t901 l901
def t904 := AffineClosure.negative t894 l894
def t905 := AffineClosure.negative t893 l893
def t906 := AffineClosure.negative t864 l864
def l906 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t907 := AffineClosure.positive t906 l906
def t908 := AffineClosure.negative t906 l906
def l908 : Linear 13 := ![1,1,1,1,-1,-1,-1,-1,1,-1,1,1,1]
def t909 := AffineClosure.positive t908 l908
def t910 := AffineClosure.negative t908 l908
def l910 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t911 := AffineClosure.positive t910 l910
def t912 := AffineClosure.negative t910 l910
def l912 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,1,-1,1]
def t913 := AffineClosure.positive t912 l912
def l913 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t914 := AffineClosure.positive t913 l913
def t915 := AffineClosure.negative t913 l913
def l915 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t916 := AffineClosure.positive t915 l915
def t917 := AffineClosure.negative t915 l915
def t918 := AffineClosure.negative t912 l912
def l918 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,1,1,-1]
def t919 := AffineClosure.positive t918 l918
def t920 := AffineClosure.negative t918 l918
def t921 := AffineClosure.negative t863 l863
def l921 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t922 := AffineClosure.positive t921 l921
def l922 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t923 := AffineClosure.positive t922 l922
def t924 := AffineClosure.negative t922 l922
def t925 := AffineClosure.negative t921 l921
def l925 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,1,1]
def t926 := AffineClosure.positive t925 l925
def t927 := AffineClosure.negative t925 l925
def l927 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t928 := AffineClosure.positive t927 l927
def t929 := AffineClosure.negative t927 l927
def l929 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t930 := AffineClosure.positive t929 l929
def t931 := AffineClosure.negative t929 l929
def l931 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t932 := AffineClosure.positive t931 l931
def t933 := AffineClosure.negative t931 l931
end W113Vega13.C04

namespace W113Vega13.C04.N868
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t868
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t868.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x7ec2ac9,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013202]⟩,⟨2,0x5a478ab,0x110110201100,[.raw 2 0x35d7f5f 28 0x1300201963102932f0b2b06290a20321c3c190a160a13321003c215]⟩,⟨2,0xa0df4aa,0x110102000110,[.raw 2 0x35dffd7 17 0x1936012b0127190701310130012f020708]⟩,⟨2,0x61cd608,0x110102001110,[.raw 2 0x35dff57 17 0x193619311930012b0127190b012f020704]⟩,⟨2,0x6a04e48,0x110101020001,[.raw 2 0x35ddffd 27 0x136022d311430022b322328220a1e021c021a1e180210140d4b17]⟩,⟨2,0x33795d4,0x1000100110200,[.raw 2 0x1fdf5ff 14 0x12d0201310130012e020902070a]⟩,⟨2,0x5cdf2f,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013002]⟩,⟨2,0x17e42a3,0x1001100110200,[.raw 2 0x1f5f5ff 14 0x12d02090401310130012e020708]⟩,⟨2,0x733ceae,0x1001100111200,[.raw 2 0x1f5f57f 23 0x53519340f2e012b10180216081202113211012e020704]⟩,⟨2,0x5452fb,0x110110201110,[.raw 2 0x35d7f57 21 0x19315030012b021e0c1d021a0a190c103c11012f02]⟩,⟨2,0x31a938e,0x2110110001110,[.raw 2 0x35d7f57 6 0x13302012f02]⟩,⟨2,0x507847a,0x111011000211,[.raw 2 0x3575ff5 10 0x12e0209020706012c02]⟩,⟨2,0x2821c3c,0x1001010121110,[.raw 2 0x1f77757 27 0x2d311430022b322328220a1e021c021a1e180210140d4b17013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t868.length) := [(0x6525d,0,0),(0xca3c9,0,1),(0xca3ca,0,2),(0xca49c,0,3),(0xca555,0,4),(0xca4d6,0,5),(0xca51e,0,6),(0xca43d,0,7),(0xca522,0,8),(0xca5a4,0,9),(0xca494,0,10),(0xca5b7,0,11),(0xca4eb,0,12),(0x3230cb1d,0,48),(0x64ff7,1,1),(0xca0f0,1,2),(0xca4cf,1,3),(0xca896,1,4),(0xca8b9,1,5),(0xca16d,1,6),(0xca59c,1,7),(0xca7af,1,8),(0xca871,1,9),(0xca369,1,10),(0xca26e,1,11),(0xca618,1,12),(0x6510a,2,2),(0xca4b2,2,3),(0xca81d,2,4),(0xca829,2,5),(0xca12a,2,6),(0xca59e,2,7),(0xca710,2,8),(0xca79f,2,9),(0xca37d,2,10),(0xca286,2,11),(0xca5f9,2,12),(0x65254,3,3),(0xca47b,3,4),(0xca4cc,3,5),(0xca4ae,3,6),(0xca4cf,3,7),(0xca499,3,8),(0xca49d,3,9),(0xca4d2,3,10),(0xca4cd,3,11),(0xca48c,3,12),(0x28ff4e87,3,16),(0x303722c6,3,44),(0x197acdb2,3,45),(0x95cbc1c6,3,51),(0x65132,4,4),(0xca174,4,5),(0xca5e2,4,6),(0xca483,4,7),(0xca256,4,8),(0xca165,4,9),(0xca505,4,10),(0xca54d,4,11),(0xca44d,4,12),(0x650ba,5,5),(0xca73e,5,6),(0xca366,5,7),(0xca2e7,5,8),(0xca17a,5,9),(0xca52a,5,10),(0xca640,5,11),(0xca352,5,12),(0x6526c,6,6),(0xca4e4,6,7),(0xca5f8,6,8),(0xca7ad,6,9),(0xca542,6,10),(0xca4b0,6,11),(0xca48c,6,12),(0x6529e,7,7),(0xca458,7,8),(0xca354,7,9),(0xca485,7,10),(0xca442,7,11),(0xca4ee,7,12),(0x68adab,7,39),(0x65170,8,8),(0xca296,8,9),(0xca556,8,10),(0xca507,8,11),(0xca3c8,8,12),(0x650e8,9,9),(0xca58a,9,10),(0xca63f,9,11),(0xca322,9,12),(0x1c95d3d,9,54),(0x65284,10,10),(0xca59f,10,11),(0xca487,10,12),(0x652c9,11,11),(0xca450,11,12),(0x19d51fcd,11,22),(0x45b4ded,11,43),(0xb7586b4,11,44),(0x179ec67,11,49),(0x7e2c5a41,11,52),(0x65279,12,12),(0x145d52e,12,43),(0x267c95f,13,18),(0x505825b,13,22),(0xbd6660,13,39),(0x7e5069f,13,49),(0x96e4eb,14,43),(0x27c0f77,15,48),(0x60fc125,16,48),(0xce652b,18,35),(0xfebd8d,18,43),(0x1129a120,18,49),(0xcc0e83,18,50),(0x1a6aef4c,18,54),(0x111bd12,22,35),(0x1b63df,22,43),(0x422941b,22,48),(0x3bd8e6d,24,29),(0x5a399f8f,24,34),(0x391b5be,24,39),(0xfb71bd,24,43),(0x265fe4ae,24,48),(0x2a4d3779,24,49),(0xb3d402d,24,52),(0x2e4a4661,24,54),(0x6f0bbee,25,49),(0x2db7b9,26,43),(0x2dc1c82,26,49),(0x8af1474,29,45),(0x226f4955,29,46),(0x9e4e622,29,52),(0x10529936,31,46),(0x7f28ed2,31,48),(0xc4cc9d1,31,52),(0x1b00b504,33,48),(0x5e8a5b9,34,38),(0x4b39afa,34,43),(0x175e54468,35,36),(0x1c20ac8,35,39),(0x12c814d,35,43),(0x1e5e0ce1,35,49),(0x55c7fe9,35,51),(0x1f694f9,36,38),(0x50a5dd53,36,46),(0x5467bd57,36,48),(0x3cb310c,36,52),(0x16b97c8,38,51),(0x294f203,39,46),(0x1666b83,42,48),(0x28e2e7,43,43),(0x27743b7,43,47),(0x1203ad8,43,53),(0xdfc9976,46,50),(0xa65903f3,46,51),(0x132f051c,46,54),(0x15f6173b,50,52),(0xbc29dae,51,52),(0x14e408c2,51,54),(0x10582345,52,53),(0x1cfe9767,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x20d9385,![1,0,0,0,1,-1,-3,1,-1,-3,1,2,4]),(0x842b233,![2,0,-1,0,-2,4,0,1,-4,2,-1,2,0]),(0x25307,![4,40,34,0,-33,-31,25,-12,-20,-30,7,15,-13]),(0x101c9a,![31,7,-11,0,-28,22,-2,30,-32,3,31,-40,-11]),(0x26fdd9,![19,-1,-7,0,-25,-1,40,-31,-8,6,20,38,-28]),(0x58da1,![15,-11,12,0,32,-9,-34,-29,2,-13,-15,40,12]),(0x4fe06,![30,6,1,0,-9,34,-14,26,-40,-8,-26,4,-6])]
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
theorem conclusion : AffineWireTree.Solves t868 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N868

namespace W113Vega13.C04.N872
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t872
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t872.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2e21e,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,67799,0x2010110101100,[.raw 2 0x3dd775f 6 0x13802013202]⟩,⟨2,0x1bc3f,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013202]⟩,⟨2,0x31d9a,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13902012802]⟩,⟨2,162,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13902012b192801261907]⟩,⟨2,58060,0x110110102100,[.raw 2 0x35d77df 6 0x13002013102]⟩,⟨2,68521,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,255,0x110011000211,[.raw 2 0x35f5ff5 23 0x12e020704053519340f2e012b10180216081202113211]⟩,⟨2,92252,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013802]⟩,⟨2,61993,0x110110201110,[.raw 2 0x35d7f57 21 0x19315030012b021e0c1d021a0a190c103c11012f02]⟩,⟨2,0x1cbb5,0x1001010101210,[.raw 2 0x1f77777 8 0x136020135020a04]⟩,⟨2,26403,0x110101010201,[.raw 2 0x35dddfd 8 0x135020a04013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t872.length) := [(2542,0,0),(6414,0,1),(7185,0,2),(5989,0,3),(6214,0,4),(7973,0,5),(5704,0,6),(8206,0,7),(5536,0,8),(8116,0,9),(4727,0,10),(5210,0,11),(7428,0,12),(3456,1,1),(7063,1,2),(6091,1,3),(5222,1,4),(6767,1,5),(7060,1,6),(6054,1,7),(6674,1,8),(6158,1,9),(7001,1,10),(6630,1,11),(6246,1,12),(3414,2,2),(5932,2,3),(5418,2,4),(5721,2,5),(7588,2,6),(4948,2,7),(6727,2,8),(5240,2,9),(7856,2,10),(8513,2,11),(5586,2,12),(2867,3,3),(7298,3,4),(7331,3,5),(6144,3,6),(6868,3,7),(7331,3,8),(6970,3,9),(6076,3,10),(5667,3,11),(6340,3,12),(4768,4,4),(6573,4,5),(6427,4,6),(6916,4,7),(6755,4,8),(5482,4,9),(5565,4,10),(7314,4,11),(6848,4,12),(2636,5,5),(6912,5,6),(5997,5,7),(7396,5,8),(5861,5,9),(7980,5,10),(6593,5,11),(6063,5,12),(2682,6,6),(8023,6,7),(5739,6,8),(6849,6,9),(5853,6,10),(4446,6,11),(7647,6,12),(3271,7,7),(7509,7,8),(6298,7,9),(7883,7,10),(6818,7,11),(4982,7,12),(53246,7,43),(0x13d94c,7,46),(0x5e0bc,7,52),(0x403d8a,7,56),(2982,8,8),(7731,8,9),(5131,8,10),(5528,8,11),(7133,8,12),(3715,9,9),(8825,9,10),(5600,9,11),(6496,9,12),(22975,9,43),(2267,10,10),(5597,10,11),(6879,10,12),(2539,11,11),(8690,11,12),(97608,11,40),(0x118158,11,46),(2451,12,12),(19777,13,24),(63509,13,40),(0x6c92a,13,48),(0xb7c65,13,49),(5702,14,43),(0x2f70b,15,48),(0x54eb4,18,49),(0x23267,22,48),(21539,22,54),(0x2ce1a,23,48),(77279,23,49),(0x32967,24,34),(0x127ff2,24,35),(0x1438aa,24,36),(4838,24,43),(0x41764,24,49),(0x98ba7,24,51),(23557,24,57),(0x207a5,28,48),(21571,29,29),(25612,29,31),(0xe8f46,29,36),(2711,29,39),(0x5f221,29,48),(47920,29,49),(0x1fdb4,29,51),(56176,29,53),(0x119fb6,31,35),(0x8db23,31,46),(0x248f2,31,48),(8227,34,38),(21014,34,39),(0xa17b4,34,47),(0x1423b0,35,53),(0xb567d,36,40),(0x21c64d,36,46),(0x2fd013,36,48),(0x29fdc0,36,49),(0xcfbad,36,53),(17803,37,43),(0x2bce5,37,49),(2015,39,40),(1048,39,43),(10962,39,53),(0x67e87,40,51),(22101,43,51),(36892,43,52),(2438,43,56),(45747,43,57),(0x11edcd,46,50),(0x1805f0,46,51),(0xd67db,48,51),(0x1393f9,48,52),(0x605b6,48,55),(0xa6250,49,51),(0x6fa34,49,52),(0x199f5,49,53),(0x20acb,49,57),(24303,50,53),(0x46f66,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(798,![17,14,-15,-1,-40,17,12,19,6,24,11,-30,-18]),(1894,![1,7,2,-2,-21,-13,4,40,-11,27,28,-17,8]),(20824,![1,-1,1,0,2,-2,-2,0,1,-4,2,-3,3]),(721,![12,-13,8,2,19,-15,-16,2,7,-40,22,-33,31]),(30869,![1,-3,-1,1,0,2,4,2,-3,-2,-1,0,0]),(80,![26,9,-3,40,-7,-33,15,-14,-8,-8,21,29,-4]),(868,![0,17,40,-19,-24,-3,-5,-9,-33,-19,-8,7,7]),(754,![2,-4,-2,0,37,0,3,23,-2,-40,-8,-15,-2]),(10105,![3,0,-1,0,-3,4,1,0,-3,-2,0,-1,0]),(452,![32,0,-10,0,-27,40,9,2,-31,-17,3,-10,-4]),(202,![11,19,-12,-2,-14,-21,-8,33,7,5,40,-24,9]),(229,![37,-15,-40,-2,11,-14,28,-33,37,-18,34,28,-34])]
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
theorem conclusion : AffineWireTree.Solves t872 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N872

namespace W113Vega13.C04.N873
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t873
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t873.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,19806,0x2010110101100,[.raw 2 0x3dd775f 6 0x13802013202]⟩,⟨2,0x37a0b,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x3368b,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013202]⟩,⟨2,0x2bd41,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13702013902]⟩,⟨2,67838,0x1110012000111,[.raw 2 0x15f7fd5 31 0xa3819370a3505310f2f232e0a2d012714240219020e080d3c07371b013902]⟩,⟨2,81937,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013802]⟩,⟨2,0x235cf,0x110102001110,[.raw 2 0x35dff57 12 0x1390133012e06012f020704]⟩,⟨2,16250,0x110112001110,[.raw 2 0x35d7f57 12 0x1390133012e020708012f02]⟩,⟨2,32365,0x110101010201,[.raw 2 0x35dddfd 8 0x135020a04013602]⟩,⟨2,19013,0x1001010101210,[.raw 2 0x1f77777 8 0x136020135020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t873.length) := [(9455,0,0),(19095,0,1),(19362,0,2),(19105,0,3),(19351,0,4),(19232,0,5),(19025,0,6),(18971,0,7),(19100,0,8),(18989,0,9),(19000,0,10),(19186,0,11),(19252,0,12),(9561,1,1),(19129,1,2),(19094,1,3),(19400,1,4),(19053,1,5),(19166,1,6),(19076,1,7),(19117,1,8),(19126,1,9),(19149,1,10),(19349,1,11),(19257,1,12),(9427,2,2),(19243,2,3),(19061,2,4),(19060,2,5),(19328,2,6),(19359,2,7),(19185,2,8),(19362,2,9),(19286,2,10),(19170,2,11),(19166,2,12),(9377,3,3),(19042,3,4),(19456,3,5),(19040,3,6),(19092,3,7),(19134,3,8),(19181,3,9),(19049,3,10),(18897,3,11),(19061,3,12),(0x1e208b,3,48),(9150,4,4),(19407,4,5),(19297,4,6),(19584,4,7),(19264,4,8),(19580,4,9),(19283,4,10),(18509,4,11),(18893,4,12),(0xe3fb8,4,36),(9466,5,5),(19173,5,6),(19096,5,7),(19138,5,8),(19029,5,9),(19222,5,10),(19398,5,11),(19235,5,12),(9513,6,6),(19000,6,7),(19119,6,8),(19008,6,9),(19081,6,10),(19201,6,11),(19161,6,12),(9420,7,7),(19080,7,8),(18859,7,9),(18997,7,10),(19407,7,11),(19269,7,12),(0x4196b3,7,34),(0x5fb7f6,7,56),(9563,8,8),(19070,8,9),(19114,8,10),(19280,8,11),(19209,8,12),(9425,9,9),(19037,9,10),(19453,9,11),(19250,9,12),(0x60fab,9,29),(9532,10,10),(19270,10,11),(19184,10,12),(9352,11,11),(18938,11,12),(0x27dd93,11,57),(9514,12,12),(0x4510e,13,31),(6807,13,43),(39229,13,48),(58269,13,54),(0x43358,16,48),(50234,18,29),(0x72e79,18,46),(0x27e4d,18,49),(0x30ab2,18,55),(0x4fcb8,22,48),(0x1c0f8,22,54),(0x4fcf8,24,34),(0x31885,24,35),(92126,24,36),(39364,24,46),(0x1c5aba,24,51),(0x8012f,24,57),(83267,27,34),(21415,29,29),(88773,29,34),(7703,29,39),(0x8711d,29,46),(0x5fba0,29,48),(0x30063,29,52),(0x1b365,29,54),(0x51559,29,55),(23552,31,35),(0x651eb,31,46),(0x9525d,31,48),(0x10ba5b,34,34),(0x18f894,34,36),(0xd5a4d,34,37),(0x172a80,34,45),(0x17e06d,34,51),(0x175a2e,34,53),(0x2d6569,34,55),(26402,35,43),(4876,36,43),(0xb6fcd,36,46),(0x48a64,36,53),(0xfe97e,36,55),(23203,37,43),(25215,39,48),(13876,39,57),(0x38f25,40,52),(2365,43,45),(19571,43,46),(27736,43,48),(4423,43,51),(11604,43,52),(10809,43,56),(0x1cefa,45,53),(0xbe8e8,45,57),(0xa53a4,46,48),(0x423c00,46,51),(0x16e23e,46,53),(0x29dcb0,46,54),(0x9d7a5,48,48),(0xfe655,48,52),(0x1b1f60,48,57),(0x1f78ae,49,51),(0x951c4,49,52),(39757,50,53),(0x99b25,51,53),(80285,51,55),(0x374eb,52,53),(0x70798,52,57),(0x14596e,53,57),(0xb82ea,54,54),(0x43e2d,55,56),(0x68bc0,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(46593,![1,0,0,0,3,0,0,2,0,-3,3,-4,-1]),(1468,![13,10,-10,-8,-40,11,9,22,7,23,9,-28,-13]),(31439,![4,0,-2,-1,1,4,0,2,-1,-2,-4,3,-2]),(351,![18,0,-22,40,1,-25,15,12,5,5,15,17,4])]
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
theorem conclusion : AffineWireTree.Solves t873 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N873

namespace W113Vega13.C04.N874
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t874
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t874.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4589d659a0f7b68adf748c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x276d62be32b622fcd3f41a,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020138020a020706]⟩,⟨2,0x23b399cdc3d91cedc50e3c,0x1010110101120,[.raw 2 0x1dd775f 10 0x1360224020a06013802]⟩,⟨2,0xc1b9763e64a09ac9b99c6,0x1001010101120,[.raw 2 0x1f7775f 10 0x1360201380224020a06]⟩,⟨2,0x19a6b4e5631b588d5ca71a,0x101001020011,[.raw 2 0x377dff5 10 0x13802012c020a020706]⟩,⟨2,0x19fcef2525d6133b24267c,0x101001010021,[.raw 2 0x377ddfd 10 0x1380201360224020a06]⟩,⟨2,0x1e83fe3bafb737778956d8,0x2110110001110,[.raw 2 0x35d7f57 6 0x13302012f02]⟩,⟨2,0x7bdb26e5e252af0254af2,0x1210110101100,[.raw 2 0x1dd775f 13 0x1370130012c01250209013802]⟩,⟨2,0x24421f4998d7f812234f7a,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013202]⟩,⟨2,0x3fdb2892b3035868de312a,0x110110201110,[.raw 2 0x35d7f57 21 0x19315030012b021e0c1d021a0a190c103c11012f02]⟩,⟨2,0x1d1fca599d4054db610bfc,0x110101010021,[.raw 2 0x35dddfd 10 0x1380224020a06013602]⟩,⟨2,0x1532f32e74e71aa79f15f0,0x1001100111200,[.raw 2 0x1f5f57f 23 0x53519340f2e012b10180216081202113211012e020704]⟩,⟨2,0x1b9b76c3aced150ef11162,0x201001010011,[.raw 2 0x3f7ddf5 13 0x1380201370130012c01250209]⟩,⟨2,0x1c92d94572c4c62fa6edd4,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013002]⟩,⟨2,0x58ff773cf8ba03ac6b956c,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x12ab89cade417be58c559e,0x110011000211,[.raw 2 0x35f5ff5 23 0x12e020704053519340f2e012b10180216081202113211]⟩,⟨2,0x3251f07bc02518d0f26c00,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x12f0219315030012b021e0c1d021a0a190c103c11]⟩,⟨2,0xb09adc80894c445ea64c0,0x111011000211,[.raw 2 0x3575ff5 10 0x12e0209020706012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t874.length) := [(0x9969934396308164a57ae,3,38),(0x55a5c0d75613ca5e684518,13,46),(0x18749bf289dddd4f40e767c,13,49),(0x33a3d6215af5fec7b5dad4,14,35),(0x1252e825933816ff3f436,14,43),(0x8e99a1b63ac83e46b2333a,14,49),(0xbd493ef160ca9ff59f18,15,38),(0x1e5c7927c3546b5778d7dc,15,52),(0xc2c9eb2b7b74d4a9fa3c84,15,55),(0xcc0a2ee450efbd62a0ac2c,16,48),(0x429b86f68ae5dfa84a214,16,51),(0xc1e07dbc1fd653d4e7e9ba,16,52),(0xae83b9ec9cefa9a73d1678,16,55),(0x5b99e91d8c8248bd0b0a0c,16,56),(0x5285ec00b8e4d7ac547bbc,17,56),(0x426bf0cfc69f5f668f724,18,35),(0x1fcdc020f96cea2cd7f1e,18,43),(0x3101bcef6b83b4af8865ee,18,44),(0x12028284f369c701b00c5f2,18,46),(0x630eef5b1e576266f0ea9c,18,48),(0x7b0818bd9bbc6cff4cf036,18,49),(0x303d804bdc3875009beb96,18,52),(0x8b37717b5f551567819cc4,18,56),(0xac75a0a12bf3dfc894d0,20,39),(0xaa051c2ea73d6c3cc9568,22,22),(0x3c5f1826f2dc25af1fe7f2,22,54),(0x3699b04016c5b51bb503c0,23,35),(0x393f0f79c2474c4400c2a6,23,46),(0xff8e344c0fbfc8ad79807a,23,47),(0x7d7fa07274190fde0e4620,23,48),(0xef04efce65f9768636eaa2,24,48),(0x12f6d9808bb09a6c8a16720,24,52),(0x42dcd77079810a49bc8abc,27,52),(0xbdd6803f6cb6b6bd5a9d12,28,49),(0x565e1324ce8b50eee77d88,29,29),(0x7771a8aa29724f5cf91d2e,29,52),(0xc3a64fc92f7d17bbbcec8,31,31),(0x7f3db3efd610be81966252,31,40),(0x18cac903a2e2a862cddd6ae,31,46),(0x3a19006408ea0894d195ce,31,52),(0x9f76ef0c5199ec991d528,32,51),(0x1b55bd026a315c775979646,33,48),(0x9eafb1d0706d2ab9c689e,34,39),(0x147a279095242f5d2926b0,36,38),(0x74c926b1aed1a140cfb,38,38),(0x26c1326e47ce2053ce2c7,38,44),(0xc90739dac0f0d0504ea31,38,48),(0x25adac8d0f09f2171523,39,41),(0x126f889e7add1e0f55e93,39,43),(0x13bdbac370a73da16fc20a,39,48),(0xbe19a698e62ec10794972,39,52),(0x310810a66743625dab6a8,39,54),(0x5d503baa671b2281e0551,41,46),(0x33322e91c49a8dd6a5656b,41,48),(0x1e3920d4d766dc13f14d,41,52),(0x1245a00c2b27234b5ff3,42,43),(0x1c38b861a2dec396ed392f,42,46),(0x495e9de0506162ee628a8,42,49),(0x924cc9f8e5fb2fde6c408,42,54),(0x424ffb3641b707d70f9a1,43,45),(0x61a7eb4ce5ff56963e1cf,43,55),(0xb1dd4a123ceaef3c0d5c2,43,56),(0x2522d601ccb8cbe4da7df0c,44,44),(0xe1a35375e039b0bc4e586,44,55),(0x952566bd88465b1a84ca6f,45,45),(0x96abd9aac2ff7c39d1638b,45,55),(0x3e5e46eb69ece3f437f4864,45,56),(0xeaf972e253b8509d93eed0,46,51),(0x94f0f8ef5d61be31197955,46,53),(0xdf0d4b09de5312a0cfc512,51,52),(0x26693d4eff074d5340c1dec,51,56),(0x1f429a7facf57aa77d01613,52,53),(0x3f478576c6c5df61ffceea,54,54),(0x27bd527121c46e6e70c522,55,55)]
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
theorem conclusion : AffineWireTree.Solves t874 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N874

namespace W113Vega13.C04.N875
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t875
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t875.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x42f49,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x23940,0x110102000110,[.raw 2 0x35dffd7 16 0x1370133012e0601310130012f020708]⟩,⟨2,78787,0x110102001110,[.raw 2 0x35dff57 16 0x137013301310130012e0a012f020704]⟩,⟨2,56247,0x1110012001111,[.raw 2 0x15f7f55 16 0x13301310130012f012e02070c013702]⟩,⟨2,66867,0x1110012000111,[.raw 2 0x15f7fd5 16 0x133012f012e02070801370131013006]⟩,⟨2,66681,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013202]⟩,⟨2,0x215c1,0x110110102100,[.raw 2 0x35d77df 6 0x13002013102]⟩,⟨2,15384,0x1001102110000,[.raw 2 0x1f5f5ff 19 0x1370131012d0125020901310130012e020708]⟩,⟨2,76523,0x1110010201110,[.raw 2 0x15f7f57 10 0x1330223040137020004]⟩,⟨2,74432,0x110101010201,[.raw 2 0x35dddfd 8 0x135020a04013602]⟩,⟨2,8461,0x111011000211,[.raw 2 0x3575ff5 10 0x12e0209020706012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t875.length) := [(1827,0,0),(3552,0,1),(2572,0,2),(3040,0,3),(2591,0,4),(2902,0,5),(3217,0,6),(3352,0,7),(3962,0,8),(3793,0,9),(3068,0,10),(3235,0,11),(1915,0,12),(0x4b098,0,49),(0x8c681,0,55),(1476,1,1),(3068,1,2),(2986,1,3),(3671,1,4),(2848,1,5),(3021,1,6),(2458,1,7),(3290,1,8),(2649,1,9),(2618,1,10),(3179,1,11),(2625,1,12),(1872,2,2),(2950,2,3),(3622,2,4),(2915,2,5),(2771,2,6),(2954,2,7),(1774,2,8),(2058,2,9),(3130,2,10),(2678,2,11),(4341,2,12),(1552,3,3),(2970,3,4),(3153,3,5),(3175,3,6),(3178,3,7),(3105,3,8),(3213,3,9),(3134,3,10),(3080,3,11),(3115,3,12),(0x1a919d,3,36),(995,4,4),(3161,4,5),(2821,4,6),(4167,4,7),(1839,4,8),(3619,4,9),(3733,4,10),(2478,4,11),(3890,4,12),(1485,5,5),(2996,5,6),(3058,5,7),(3320,5,8),(3630,5,9),(2989,5,10),(3577,5,11),(3084,5,12),(1468,6,6),(3351,6,7),(3340,6,8),(3886,6,9),(3064,6,10),(3617,6,11),(2849,6,12),(574,7,7),(4931,7,8),(2546,7,9),(1820,7,10),(3727,7,11),(1535,7,12),(0x1aee95,7,34),(0x1adf26,7,36),(0x12d235,7,52),(1523,8,8),(4509,8,9),(4096,8,10),(2856,8,11),(2798,8,12),(838,9,9),(2965,9,10),(2286,9,11),(2089,9,12),(0x6627d,9,52),(1119,10,10),(3765,10,11),(2257,10,12),(873,11,11),(3190,11,12),(0x1020e6,11,46),(0x1c46e8,11,52),(1838,12,12),(39895,13,22),(0x132872,13,36),(92477,13,44),(65794,13,46),(0x21bbc,13,48),(0x8c917,13,49),(0x6c433,13,51),(0x18e6f,13,52),(0x186e1,15,34),(0x196f1,15,48),(0x8320e,15,49),(542,18,29),(0x30380,18,46),(0x444f3,18,48),(0x7be21,18,49),(0x2666b,19,46),(29915,23,46),(0x3d3fe,23,48),(0x150773,24,36),(0x32ccc,24,46),(0x18516f,24,51),(0x4df7a,27,46),(0x2a6a8,29,44),(0x274a4,29,46),(73986,29,51),(0x30144,29,52),(41925,29,54),(0x8dd03,31,46),(0x5c4d9,31,48),(41618,32,48),(0x43ab6,33,48),(0x15c0b5,34,35),(17744,34,38),(4405,34,43),(0xc8e07,34,44),(0x8d3de,34,45),(79552,34,50),(0x18403c,34,51),(0xe0239,34,53),(0x254fa8,35,36),(88672,35,43),(0x9c22a,36,49),(0x5296b,36,53),(0xaf7be,36,55),(0x3eef9,37,48),(1116,39,43),(8119,43,45),(1188,43,50),(18665,43,51),(35015,43,52),(3791,43,54),(0x58300,46,50),(0x4c5283,46,51),(0xa721a,46,53),(0x2358d4,48,51),(0x224f45,48,52),(0x218ba,49,49),(0x19ff0d,49,51),(0x14a14a,49,52),(0xa62b7,52,53),(0x6c9ec,52,55),(0x51e9f,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1962,![5,-12,8,0,19,5,5,-40,25,-20,-26,0,-25]),(64377,![2,0,-1,0,1,0,0,2,1,-4,1,-4,1]),(617,![18,4,-9,-4,-40,7,12,34,-10,37,19,-22,-16]),(435,![2,-40,-35,-6,23,16,10,-6,29,15,6,-6,-13]),(82555,![1,0,-1,0,2,0,-1,2,-1,-4,1,0,3]),(1314,![6,15,12,0,-35,14,-16,31,-40,23,9,-13,21]),(516,![7,2,-12,0,-3,15,16,12,-3,-39,16,-40,6]),(352,![36,2,-35,0,-16,3,14,19,30,27,7,-1,-40]),(212,![32,2,-4,0,-20,14,-19,40,-40,10,5,18,30])]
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
theorem conclusion : AffineWireTree.Solves t875 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N875

namespace W113Vega13.C04.N877
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t877
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t877.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2d574ac85b5f584,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x159d223d9365a32,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0xc205b124a6b536,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013202]⟩,⟨2,0x68baa6767607ee,0x110110201100,[.raw 2 0x35d7f5f 26 0x1300219364b31642f042b042914200a1c1e191416141301fa15]⟩,⟨2,0x42918f99239534,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813012e02]⟩,⟨2,0x5703befd9f9906,0x110110102100,[.raw 2 0x35d77df 6 0x13002013102]⟩,⟨2,0x366b7a1e03b756,0x1000010201110,[.raw 2 0x1ff7f57 23 0x1360207041930192f192d012b01291e1c0a1b0a0d4b11]⟩,⟨2,0x18f8b8b4719eb80,0x1000010101120,[.raw 2 0x1ff775f 26 0x1360207040329012702261e21661d0a1b141a0a160a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t877.length) := [(0xb54e19b33083e,3,42),(0x2d1a8c563d33d80,7,21),(0x2ffb24c051d2bc,7,25),(0x57d291f9c95d00,7,41),(0x28339d29967e85c,9,14),(0x5c8d0dfe3e25ad8,11,24),(0xc1d641e3141c78,13,14),(0x910b814c1f50cc,13,15),(0x72937c4553cbdc,13,22),(0x2ab25b7abf6316c,13,24),(0xaf4a071b566b68,13,31),(0x420c64a1206984,13,33),(0xb752606eec796,13,38),(0x32bc9256225e64c,13,46),(0x1596ea9f069227a,13,52),(0x11f9183545a0dc8,14,29),(0xeebf2f26917c52,14,46),(0x4fa9d52c61d190,14,49),(0x17c3c1b36c8072a,14,50),(0x17c3c1b36c8072a,14,53),(0x11ec3d9c437b130,15,15),(0x418be8014d0011e,15,48),(0x37a781c600f533a,15,49),(0xdfdce025fb7f1c,15,54),(0x373a69fa27fe72,17,54),(0x17cbe950804480,18,29),(0x2b4f62ef323452c,18,46),(0x7a233734de7d22,18,49),(0xc1cc7919fed2ee,18,50),(0xc7a8dd753f7988,22,46),(0x18398f233fda5dc,22,48),(0xaaee8c3584d4,23,25),(0x4fbfad05020ab68,23,35),(0x215c75f62068740,23,46),(0x106ed7eaf8575a,23,53),(0x1bba727e11494f8,23,54),(0x3819106e54250f4,24,24),(0x3edaf1015931c1c,24,29),(0x71d2507a18e9242,24,48),(0x420582040ce7d7c,24,53),(0x101f8e0be5fa2a4,24,54),(0x1e0af074f3de30,25,31),(0x1bddd4e580c6e24,25,36),(0x1732a1a49054e82,25,53),(0x210e213d0839388,26,36),(0xe9e887569fa21c,26,48),(0x5b9131fc8ef1cda,26,54),(0xb19adcc4a548f8,28,31),(0x11558b4d474ad4,28,36),(0x1c1ba6ec5fca042,28,51),(0x1375d6ca4da5248,29,29),(0x149df9cf620188,29,31),(0x3925aad10d098c0,29,45),(0x75dfd9e5c5d054,29,50),(0x15a702eaf37a95c,29,51),(0xa20f2754e55d0c,31,31),(0x120098450d98330,31,35),(0x3ffe8fa88490484,31,46),(0x2677088b2c248c6,31,53),(0x210e213d0839388,32,36),(0x5bce08cf8d85cc,33,36),(0xf27c377855b01,38,48),(0x8cfc122e471ca4,38,54),(0x13f749588658f4,39,46),(0x2efec8aff0c5cb,39,48),(0x3041f2514b8990,41,49),(0x5617e078d3e806,42,46),(0x61e34c5de11a0a,42,48),(0x23a4df7eeac252,42,54),(0x3281306029f155,43,45),(0x11a2854b3c38b6,43,48),(0x40059dbff1ab1a,43,51),(0x362b5d90ddf1d3,43,54),(0x373073c71c8e134,49,51),(0x131580a042c38d5,50,51),(0x1e47f2ec0fd0f53,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t877 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N877

namespace W113Vega13.C04.N878
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t878
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t878.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2271d,0x1000100110200,[.raw 2 0x1fdf5ff 14 0x12d0201310130012e020902070a]⟩,⟨2,0x2f34b,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,7682,0x110110201100,[.raw 2 0x35d7f5f 27 0x130027d35193102932f062b012932210a203c190a163c1303c215]⟩,⟨2,0x1cbba,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013202]⟩,⟨2,48984,0x120110101100,[.raw 2 0x37d775f 14 0x13002013601350131012e012d0a]⟩,⟨2,0x3950b,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,76347,0x110110102100,[.raw 2 0x35d77df 6 0x13002013102]⟩,⟨2,56880,0x2110110001110,[.raw 2 0x35d7f57 6 0x13302012f02]⟩,⟨2,1302,0x111011001211,[.raw 2 0x3575f75 14 0x1310130012e020902070a012d02]⟩,⟨2,7300,0x1021001010011,[.raw 2 0x1f7ddf5 14 0x13601350131012e012d0a013002]⟩,⟨2,0x1bfb4,0x1110010200110,[.raw 2 0x15f7fd7 14 0x135012e012d020b02070a012802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t878.length) := [(1282,0,0),(4045,0,1),(3857,0,2),(3919,0,3),(4991,0,4),(3765,0,5),(2974,0,6),(2786,0,7),(4325,0,8),(4034,0,9),(4516,0,10),(4486,0,11),(5024,0,12),(0x3ff57,0,46),(1793,1,1),(4308,1,2),(4212,1,3),(4344,1,4),(4184,1,5),(4089,1,6),(3575,1,7),(3930,1,8),(3441,1,9),(3423,1,10),(3689,1,11),(3895,1,12),(2102,2,2),(4110,2,3),(4067,2,4),(3971,2,5),(3781,2,6),(3389,2,7),(4005,2,8),(3831,2,9),(3755,2,10),(3787,2,11),(3703,2,12),(1938,3,3),(3933,3,4),(3939,3,5),(3929,3,6),(3973,3,7),(3975,3,8),(3953,3,9),(3987,3,10),(3943,3,11),(3937,3,12),(66281,3,37),(0x17e3a9,3,45),(1075,4,4),(3598,4,5),(4927,4,6),(6334,4,7),(2693,4,8),(4817,4,9),(4389,4,10),(3935,4,11),(3770,4,12),(1401,5,5),(4097,5,6),(4462,5,7),(3880,5,8),(4952,5,9),(4941,5,10),(4867,5,11),(4256,5,12),(1422,6,6),(2676,6,7),(4397,6,8),(3994,6,9),(4172,6,10),(4658,6,11),(4830,6,12),(730,7,7),(5898,7,8),(3142,7,9),(3654,7,10),(3946,7,11),(4288,7,12),(0x34c1fe,7,44),(0x37b40,7,46),(0x7f7537,7,53),(1023,8,8),(4414,8,9),(4565,8,10),(4545,8,11),(5114,8,12),(0x2193f5,8,48),(1373,9,9),(3386,9,10),(3420,9,11),(4088,9,12),(0x14b96a,9,53),(1541,10,10),(3470,10,11),(3418,10,12),(1323,11,11),(2900,11,12),(0x1a9028,11,24),(0x66d6d2,11,46),(0x43ec2,11,49),(39807,11,51),(0x1d63b6,11,53),(1092,12,12),(0x18706,12,43),(0x1073cb,12,48),(0x1b72b7,12,49),(0x46132,13,36),(0x26800,13,44),(0x293bc,13,45),(95037,14,46),(3572,15,43),(0x10bac1,16,48),(0xc7d54,16,49),(86528,18,29),(2050,18,43),(0x58723,18,49),(3070,19,43),(0x1cc3d,19,48),(14228,20,43),(0x36420,20,48),(11563,22,49),(80,22,50),(0x246a4,23,46),(56145,24,29),(73034,24,34),(7299,24,35),(0x4e346,24,36),(8120,24,43),(52865,24,46),(0xb1775,24,48),(0x5216c,24,49),(0x8d3e5,24,53),(4238,25,43),(0x56946,27,46),(0x38fc9,29,36),(934,29,39),(0xad0cb,29,51),(8081,30,48),(0x13731e,31,46),(13752,34,38),(391,34,43),(0x74aa9c,35,36),(0xa3cef,35,45),(22750,35,49),(0x4070e,35,51),(0xbe415,36,54),(1309,37,43),(1688,38,53),(567,41,43),(62060,43,45),(11498,43,47),(2425,43,52),(0x12085b,46,50),(0x3752df,46,53),(0x122657,49,53),(0x2ce4b,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(433,![18,-6,1,0,-24,18,37,26,-4,-2,-13,-40,-35]),(20,![14,5,5,0,-22,2,-3,5,-7,40,-19,36,-11]),(299,![17,-14,9,0,-15,24,6,-18,-40,-24,1,12,19]),(674,![36,12,-9,0,-40,25,18,11,-4,19,-13,-5,-40]),(4267,![2,-1,0,0,1,2,0,1,-1,-4,-2,-2,1]),(11,![17,-6,1,0,9,18,1,11,-6,-40,-19,-16,8]),(1654,![2,3,-8,0,19,-2,-3,-23,40,-6,-5,-14,-26]),(1348,![25,1,8,0,-28,-17,22,40,-13,12,6,-3,-14]),(784,![26,-24,24,0,26,-30,35,-19,40,-29,-31,15,-35]),(30698,![0,0,0,0,3,-1,-1,2,1,-4,0,-2,2]),(807,![3,1,2,0,-27,13,11,-21,-5,40,-3,20,-22]),(32819,![3,-1,0,0,-2,0,4,2,-1,-2,1,-4,-3]),(259,![4,-19,15,0,-6,17,7,-14,-40,-19,-2,13,23]),(344,![3,-21,6,0,26,34,-4,-40,25,-14,-36,-22,-23])]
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
theorem conclusion : AffineWireTree.Solves t878 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N878

namespace W113Vega13.C04.N883
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t883
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t883.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x38ff5ddb7a9642048,0x2010110101100,[.raw 2 0x3dd775f 6 0x13702013202]⟩,⟨2,0x10e3738aee503bd7e,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013202]⟩,⟨2,0x36d9c1222701b89f6,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c020a3805370f34052e041c041b0418020e060d1913]⟩,⟨2,0x1918a634736395afe,0x1000100110200,[.raw 2 0x1fdf5ff 25 0x12d020a38053705350f340531041f061c0418020e040d1415]⟩,⟨2,0x2cefc5aa378e6efde,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013702]⟩,⟨2,0x30406a01b38965c36,0x110110200110,[.raw 2 0x35d7fd7 15 0x1930012b0129190701310130012f06]⟩,⟨2,0xad4b6ab032f249f8,0x10110101120,[.raw 2 0x3dd775f 10 0x1380224020706013202]⟩,⟨2,0x37d9def15eb9380c,0x1001100111200,[.raw 2 0x1f5f57f 19 0x5380a2c021d04180212020e0f0d0134020a04]⟩,⟨2,0xbb01279e7df6bf4,0x1001110101200,[.raw 2 0x1f5777f 8 0x13602012e020404]⟩,⟨2,0xd6a7db6def1cbc5e,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x1963102932f0b2b06290a20321c3c190a160a13321003c215013002]⟩,⟨2,0xb4215ee962373226,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013002]⟩,⟨2,0x10c8db0d81ebd7e,0x1001001011021,[.raw 2 0x1f7dd7d 11 0x131021930012b01291907]⟩,⟨2,0xb1680a513fc51480,0x1111010001210,[.raw 2 0x1577f77 12 0x135020134012d0128020a08]⟩,⟨2,0x2c920db6ccf7cf6c,0x101001010211,[.raw 2 0x377ddf5 21 0x5380a340a320a2e021d021c06180a040f11013702]⟩,⟨2,0x1fa6173cf88a9b118,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x6ae1510074f17fc8,0x110001001211,[.raw 2 0x35fdf75 25 0x1310130012e061930192f192d012b01290a1b1e180a0d4b11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t883.length) := [(0x258f2a17ee26404c,3,38),(0x112f7ef7e1a489bc4,14,49),(0x2184878c59f356480,15,44),(0x41c522d746475d6d6,15,48),(0x1fd6deb6588c32a08,16,34),(0x15f24aa7c23c738c2,16,44),(0x966181aace577d24,16,48),(0x1fd6deb6588c32a08,17,34),(0x42eb233b1da25388,17,48),(0x1115e9297c5262200,18,18),(0x2d015b5671b6a8aa4,18,29),(0x54b8924c6937ef9e8,18,34),(0x6894d6f9798648bac,18,44),(0x7c0c6d7707c7c80,18,46),(0x11cf9e211f2142321e,18,52),(0x5e29149bfce2de10e,18,56),(0x5c116322b90a5f8,19,52),(0x35b9e5bb35eb1cfd2,21,49),(0x860cff59536725cc,22,22),(0x156a7a0fe27cbaf1e,22,46),(0x1d9a4a3a2bbcb3726,22,49),(0x4165804519d620010,22,52),(0xd6a1726de15b40bba,22,55),(0x7e4314babcf11e4,23,28),(0x6d0e38116262336ec,23,47),(0x2adf3644af02f417e,23,56),(0xb3bab6f3eec60260,24,32),(0x7ce0f166b3a43f864,24,55),(0x9093752f4fff99fc6,25,52),(0x1ecaec4d00acbb25e,27,55),(0x3a70ae2471666039c,27,56),(0x8de9ec2b582f96cb4,28,36),(0x10e3b5a707aab01c8,28,49),(0xbf82e05cf597e76,28,52),(0x2ad112f6c8c7156d6,28,54),(0x39d77ccb2bef68970,29,29),(0x350527f828efc298,29,39),(0x3e54e31463e5f4dd4,29,40),(0x1a9970816980fbfc4,29,45),(0xd67cd6e79e2214212,29,46),(0x456247d3a18e70ace,29,54),(0x11e2109b5b643ca17c,29,55),(0x5409ed5c3f80e21dc,29,56),(0xdfa57dcb3cbc6aac,31,31),(0x7aa263c2e99794420,31,46),(0x18396d12afe7d945a,31,48),(0x19d2bfc7bbc9bfe52,31,55),(0xa0d31159184092f4,32,34),(0x1207c2b0e8e206254,32,36),(0x44cd5bc0dfdab758c,32,44),(0x1e0bca84c2a309b8,32,54),(0x760b5922e25b0b776,33,48),(0x1bd95d1909f4531b0,34,43),(0x3e18ee5aa3c16204,38,49),(0x1476daa83173a9a84,39,52),(0xb47cbf83757f9b40,39,56),(0x882b5c42dba34dbe4,40,40),(0x1407c6e7294af4526,41,48),(0x60784f4c7849018c,41,52),(0x90095f7dccab916a,41,56),(0x38294306abe8b906,42,48),(0xa6e4bd8014b3c04,42,52),(0xcd9af35c5f26974,42,56),(0x2d0f49c3e8eb08de,43,45),(0xe2b171d67e6d03c,43,46),(0x783af4b989cdf6f,43,50),(0x13ea283b3b7e9502c,44,44),(0x8feb2fabef1563cd,44,50),(0x2fc5e7e2cbea32d81,45,45),(0x574d13cf0b48559d5,46,51),(0x1c0beb933afc579c38,46,52),(0x1d0677b0c80151850,46,54),(0x1e2c8d0f70d9e67fd1,50,50),(0x910a001660a40c43e,51,56),(0xdac7a476b7018bd6e,52,56),(0x1312e6a0657577c757,54,56)]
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
theorem conclusion : AffineWireTree.Solves t883 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N883

namespace W113Vega13.C04.N886
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t886
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t886.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2ff5525f08a5d521588,0x1020110101100,[.raw 2 0x1fd775f 6 0x13702013a02]⟩,⟨2,0x45bcd439d117a7a538,0x1000110120100,[.raw 2 0x1fd77df 10 0x12d020704013a020304]⟩,⟨2,0x156fed6838193b9fb18,0x1020110100100,[.raw 2 0x1fd77df 8 0x13902013a020304]⟩,⟨2,0x1ae35768c389a1ed1ac,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013a020704]⟩,⟨2,0x10deeb39692831754c4,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0xaf94a36dc6616404bc,0x1000100120100,[.raw 2 0x1fdf7df 10 0x12d02013a0207020306]⟩,⟨2,0x15c089ee5eefcc42324,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013702]⟩,⟨2,0x2067558d4bf992bb878,0x121001010011,[.raw 2 0x377ddf5 6 0x13a02013702]⟩,⟨2,0x1015b6c4faa2f75f760,0x2110110001110,[.raw 2 0x35d7f57 6 0x13302012f02]⟩,⟨2,0x203a1290765a916307c,0x110110200110,[.raw 2 0x35d7fd7 13 0x1930012b01291907012f020304]⟩,⟨2,0x288a7bfb96e195bf2f0,0x111001020011,[.raw 2 0x357dff5 8 0x13a02012c020704]⟩,⟨2,0xa6c2b0fad37a43e000,0x110011000211,[.raw 2 0x35f5ff5 27 0x12e02070419361935192f372c012b0c1d0a1c0c18021602115515]⟩,⟨2,0xe09b71b808f9dacd30,0x2111010001110,[.raw 2 0x3577f57 8 0x13502012f022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t886.length) := [(0x969cb7eb5bd50205168,3,13),(0x16564c00508283d830,3,38),(0x304028b2d591eed1f50,3,56),(0x2cc9d98c6a1cda2cf34,13,49),(0x690bf4be369f67b8834,14,49),(0x1c06d4e386fb9e5377c,15,48),(0x2a6fc54d842746c44d4,15,52),(0x29e1ce8096f4b7355a0,16,34),(0x4404f4c4aae05d7cfd4,16,46),(0x54210b356999d254020,17,52),(0x25382e2195f89db5440,18,34),(0x6cb71a501f4793b00,18,43),(0x9e8d8b4a6e05fea840c,18,44),(0x2fd88b485ce415fdc0,18,49),(0x198474b33b53b5f1748,18,52),(0x475463c0cc76bb41fb4,19,46),(0xa544bb19dd670883d0,22,22),(0x6ebdbd73ad4da685198,22,35),(0x6faf7c01928c9338f0,22,40),(0x79824da47d340f32f10,22,52),(0x5eccc227a85d6ae3dd4,22,55),(0x7b457fd0ad8548402b8,23,35),(0x25f365fab439fe00378,23,49),(0x94d77b83c63d048da40,24,47),(0x347c506cf1e464b24a0,25,35),(0x49c33943c91dc04ac78,25,52),(0xad2ce8c9ee6491ecb0,25,54),(0x64baea73b3024283ac,26,52),(0x26bc7e276a516e48500,28,49),(0x26b821ecdbc0da329a8,29,29),(0x7e5d194bae8daa1f884,29,40),(0x7ef628e18b7735d260,29,43),(0x935d78275af3419cac,30,46),(0x25af8af7e2dea042130,30,54),(0x813384d56b36ee3fa8a,31,46),(0x4e3236881cf29c3954,31,47),(0x1775d13adc61e303420,32,52),(0x3c47342f178ae5127f0,33,46),(0xe9669b27d1e02890720,33,48),(0x12343dbb2d95a7a6f550,34,34),(0x18c5a31a16feda63e00,34,39),(0x4cc8a6b605eceb127c,34,43),(0x9ad94985919353632c,35,39),(0x6613c4d9409664ebc,35,41),(0x181e0f128147c94d20a8,35,56),(0x1118d3b1502cbba99d68,35,57),(0xca709b88a84165e79e2,36,46),(0xac4f70b4fcfc585369c,36,53),(0x1479cdac8824c317ea58,36,54),(0x89dc80cf162c42b6e,37,43),(0x52a25d8ceeb38441e8,38,49),(0x1d2acba2a704760be,38,52),(0x4690722e691c96b58,39,39),(0x626b57c78bd2198af2,39,46),(0xeb39228efd2b13becc8,40,40),(0x1a1c91287f0fa8d78260,40,54),(0x685c1e78475065049b8,40,58),(0xecb1f16f7aac0387e5,41,46),(0x53b3d544ccc81117ba,41,48),(0x25a10954755f811c78,42,48),(0x84c593bd601fc2f4f6,43,46),(0xdec2947a6d4f00ec3c,43,47),(0x744362b20a16573fd6,43,53),(0x1314c4c0bf6ec5a9934,43,54),(0x17700765408b105c6988,44,44),(0x7b6b467c0e4db32c1c9,44,46),(0xa082627bcbf39bdf3a2,44,47),(0xdfd63e4fe696367f2c2,44,52),(0x96fd54210fb161e7f28,44,53),(0x9281625aa359ba6efea,45,48),(0xb96d495b680c0206f6c,47,52),(0x18981de3fd42214a50ac,47,55),(0xbc479071264dbc51ce4,47,56),(0xfe08d6bbc72ac240e90,48,51),(0x8ad01283ea23b6b993c,48,56),(0x27883bda0bf9643b20c,48,57),(0x6144087c636391ae5ba,49,52),(0xd5f75906f681aa5da48,54,55),(0x7a7035f8b40b4963bba,54,57)]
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
theorem conclusion : AffineWireTree.Solves t886 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N886

namespace W113Vega13.C04.N887
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t887
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t887.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xbb58fe5a7d1fe9e54ab08,0x1000210101100,[.raw 2 0x1ff775f 24 0x13a020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x14aff1142669f1d9e3ba,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13a02482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117]⟩,⟨2,0x1fa984049954002ea3ca6,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d020135012e0128020708]⟩,⟨2,0xf4ec8e890231ef62b1f6,0x111001010211,[.raw 2 0x357ddf5 21 0x322e012b01260a1d0a1c0a1a0a180a0d3211013a02]⟩,⟨2,0x1e15dac85619f588a680a,0x111001210011,[.raw 2 0x357ddf5 31 0x482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117013a02]⟩,⟨2,0x4d056504ae2680e46fe,0x111011001211,[.raw 2 0x3575f75 12 0x135012e0128020708012d02]⟩,⟨2,0x10ed0013f975cd5b7269c,0x1001201010011,[.raw 2 0x1f7ddf5 33 0x2933a7d397d3804f1317d2d092b0a2a042902841d0a193218281705ee19013002]⟩,⟨2,0x14ad7027cc64f8e39d582,0x110110200110,[.raw 2 0x35d7fd7 13 0x1930012b01291907012f020304]⟩,⟨2,0x591622169aefd8661b0a,0x101201011011,[.raw 2 0x377dd75 21 0xa3a053405310a23081d02180a0b14030a11013902]⟩,⟨2,0x83fba2c15f21bc657266,0x110011001211,[.raw 2 0x35f5f75 33 0x12e02070203067d360196357d3002932f02ac2d062b012a6e1d0a1c461803c215]⟩,⟨2,0x187e2930fc49b15c86d96,0x1111010001210,[.raw 2 0x1577f77 17 0x1350201390134012e012d02280204020d]⟩,⟨2,0xb2e31029d42a4c7e8572,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x275f7cc2fbd70085e2206,0x110001001211,[.raw 2 0x35fdf75 23 0x12e0203041930192f192d012b01290a1b1e180a0d4b11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t887.length) := [(0x26f6fdcbc3f3f7b56d140,3,38),(0x26f0a00add74124fb818,7,39),(0x5f97dc2a1c63b0558c90,9,39),(0x6505fe14edcf5799073e2,13,47),(0x141ff36074136b10edb90,13,52),(0x909e53d53c3c5a0746064,14,35),(0x13320da8ff1b2410a44f8,14,49),(0xab19fee513f549e1aa87e,15,44),(0x2fea4a881831992a6c3e6,15,48),(0x10f369d54609f585fe7be,15,53),(0x25617af8ef5acdfaa1006,16,52),(0x2837d54a4ad9da6b6c7c,18,26),(0xef3cac9f95785977399c,18,28),(0x97abf1f98470f4d7334,18,33),(0x1fdaf68e23c7fc5044a2c,18,34),(0x1005703709534e3eff1e,18,43),(0x32a7940818f7d2f6d5a5c,18,49),(0x207ccd575c0178cf21d42,18,50),(0x1981ee7892a17c39c5d14,19,46),(0xc1d803980192c60e0534,21,49),(0x1fadb8a089dd423b2c8fc,21,52),(0x1240c0bd35e1f61de16a8,22,22),(0x6c388dfa6fed845bf6d0,22,25),(0x22c95927e52ddc22b9d24,22,31),(0x21adcda3370792de331e,22,39),(0x2e70f68fd8d91ddea8cea,22,52),(0x173276a5d82014a2acb60,24,24),(0x7c4f59a3a9c26b3f0ef8,24,43),(0x1a67fc301fa42160c7ab2,25,47),(0x2cbdfc8cc82c5acfe884,26,26),(0xd9b19d71ad07108d97df0,26,35),(0x3d644ee4e48aa77aab278,26,44),(0x26f3272eae0a8131c7be8,26,49),(0x26c3659345087c57f48cc,28,28),(0xdc03e0763eab54258a47c,28,29),(0x1b359afed9f155736b8cc,28,33),(0xd74d8e9f683e7091752a,28,40),(0x2b50d3ee28d807f3e634,28,43),(0x5460a6a634b8167bcd3a4,29,29),(0x4709f4134e34a11e60b4,29,39),(0x2f17e5db1841425131cbe,29,40),(0x1f9739fc33c5c3217ec,29,42),(0x1eff57561f7e02636a3aa,29,43),(0x2eeba37205a7543d86196,29,45),(0x339c79582758ae77e3b2e,29,54),(0x3c6ab307e1ad95c65b4f8,31,46),(0x17c9f046a53b7034496e,31,48),(0x1b60c5cb5b36edd74011e,32,40),(0x25d7de4667b4be53418de,32,52),(0x1b59c42dbbafdb5f69e7d8,33,35),(0x1075d64f4543b9a2b95a1a,33,46),(0x1c3501a61cfd5abd69f52,33,48),(0x4da47af0ae8d0911b18ba,33,52),(0x161379de068fbf2851276,34,43),(0x14e885d29348fbb747092,35,38),(0xa37b284d9b0937f1a3fe,35,39),(0x17c58614fa0bc73377aec,35,41),(0x1db710093bf0ce01e5062,35,42),(0xb0674e82e087427929c9,37,43),(0xec303f5354b3396eb6,38,43),(0x59d60e1bde608466efb9,38,48),(0xdb1ef0fb2245fba607d,38,52),(0xa9902d60b8fd7bf821a0,38,58),(0x2c8bc7940a49341eb6c,39,43),(0x4293a34b293d67cc9236,39,46),(0x243afeb73fc85e1579e1,39,52),(0x6affd46a1a1d9272bc30,39,57),(0xa2a67488dd7cdfc5d3e,40,41),(0xf4faec9da63e80ffc5a0,41,46),(0xd1a08d2af1cfaef7c17e,41,47),(0x1c5622b5b91c1d55e46d7,41,48),(0x8754b35074507e4befb,41,58),(0x59fdce0fef05fb5de0e,42,43),(0xbf4b8b9dc00780e6c577,42,48),(0x1364c355dd82e1bdd341a,42,49),(0x460e898fbf0737e7868,43,47),(0xa6e4a166ac9a3ad0473c,43,50),(0xc252971bbb8b744dcff,43,53),(0x4dfb565315089611d36a,43,54)]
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
theorem conclusion : AffineWireTree.Solves t887 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N887

namespace W113Vega13.C04.N888
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t888
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t888.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5174ed48a09c64f05c9c654,0x2010110101100,[.raw 2 0x3dd775f 6 0x13702013202]⟩,⟨2,0x2fca105abf450967272d946,0x1010210101100,[.raw 2 0x1df775f 23 0x1370241392d362834192d01292824281d061806137813]⟩,⟨2,0x3d5acd87e3f6aef0f22dcb2,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013702]⟩,⟨2,0xea4d1a20acbbd6778ad32da,0x101201010011,[.raw 2 0x377ddf5 23 0x41392d362834192d01292824281d061806137813013702]⟩,⟨2,0xbe24fd688ed43d563709fac,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x2d3dad7a31f17c853642f48,0x1000110120100,[.raw 2 0x1fd77df 10 0x12d0207040139020a04]⟩,⟨2,0x45ec6e267189b49b816a2a,0x110110201100,[.raw 2 0x35d7f5f 28 0x1300201963102932f0b2b06290a20321c3c190a160a13321003c215]⟩,⟨2,0x3f7458299774e310246c9f4,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013202]⟩,⟨2,0x3bd10169e4dfa166a7e745a,0x1000100120100,[.raw 2 0x1fdf7df 10 0x12d020139020a020706]⟩,⟨2,0x184daa05b330bc1dfa1417c,0x2110110001110,[.raw 2 0x35d7f57 6 0x13302012f02]⟩,⟨2,0x91696163379b3558297861a,0x110110201110,[.raw 2 0x35d7f57 21 0x19315030012b021e0c1d021a0a190c103c11012f02]⟩,⟨2,0x119788b2e4be047dc0d56c8,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x1963102932f0b2b06290a20321c3c190a160a13321003c215013002]⟩,⟨2,0x1b3c7029b67d4cae6a3ee1a,0x1111010001210,[.raw 2 0x1577f77 12 0x13502012e012d0128020708]⟩,⟨2,0x4fe10bbf2f8f6f474f20614,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t888.length) := [(0x92ae0b15336faa6b687e964,13,46),(0x1553c79d998863d60b936b62,13,49),(0xe09ee74eefe5ce4ef32ce6,14,46),(0x3f2827639938f12759e2ffa,14,49),(0x12676aab5304c55031f6914e,15,44),(0xbbc5328755f23c8cee1d354,15,48),(0x17c1c4ed8a6c40aab9b9434,15,56),(0x1804540f50ed5b1ef693a200,15,57),(0x14b417722c7068ed82d61c04,16,34),(0x67c6070fd87c9f691c8c79e,16,48),(0x1123f8336d959dc29fae6772,18,45),(0x62d99a61ad7b131598341bc,18,46),(0x1d7993d764b1d77f17ded6be,18,57),(0x2a762cc0fadcfe16f4d6c7c4,19,46),(0x9bb8bc7675d22412246110,19,47),(0x256b6869ba0a1f0b5aaaa126,19,57),(0xa85d30ac098f3f3fe56b82,20,48),(0x9953de084bf85e5af0bf740,21,57),(0x1489e9ae7886b1539116f14,22,22),(0x2f2613f840285da7efab72,22,39),(0x26aea86239d1727d809b478,22,40),(0xfe46082b36386236989e738,22,52),(0x2999530574dde4dce69f29b2,23,47),(0xe3a17c18125bfcd08e61a24,23,48),(0xd055713f0b355ed9d07cf36,24,47),(0x1032e17c8d5ea41d0679ae88,25,35),(0x79f7bcf2a0b2374445a264a,25,52),(0xe4392d0919be96e0c57ae90,25,54),(0x190f15b005f5f8e8628b8f8,26,47),(0x331296c28399191b192fa86,27,47),(0x415b2d5155e4fae405c3692,28,49),(0x1570c4e16c85f333b38fa914,28,54),(0xb2db2f0b50fe7c2e3a77a7c,29,29),(0x9ba09ecf967959507c8562,29,39),(0x19dfc223a39b1e67590b6902,29,40),(0x10e44f179f9c9a15c31d19a,29,43),(0x1217f50ebc901a4376ca0d16,29,54),(0x3c895f5f3fdc1f7e257511c,30,54),(0x1c41ff2d9f985dc0eccd0f3c,31,46),(0xd16395c23a2cc91453c31c,32,53),(0xe22c120ec2120e121908c4,32,56),(0xd4a0ab1850681d64f3091de,33,46),(0x294f75b4f8a8a315ddc3d3b0,33,48),(0x5dca7a7efd6ee961f45aef6,33,57),(0x24405bf0d9d6dbf3d89e8cc,34,39),(0xf591814eb085fd80d8660,34,41),(0x1d22730eea692667d1e920e,34,42),(0x3e4470886d2e5369902798e,34,43),(0xd034ed88d0a1496590ddc2,35,39),(0x2794cc6754b1cf17e28b8c,35,41),(0x56d41a64fc4c338131964bfe,35,56),(0x12a1176a0bc5ac288947,38,38),(0x3799bf326faf7b4c299399,38,45),(0x93ee728201c1fa16e144a7,38,49),(0x6dcccd6b40b3a1c595374d3,38,55),(0xcf4d3d149ac96aa6a55a7,39,39),(0x10ea8181a94be40b64d12d,39,43),(0x2294952b427112c6149313,39,46),(0x2c702c810b1657501680844,39,52),(0x1ac6b8342c5703f6912dc8b9,40,40),(0x14ef80ffbb59b70153b0a7a2,40,54),(0x330775a3a1e95e7a023565b,41,48),(0x32e6a111cca7ba5cfd2ca6,41,52),(0x279dd8d035ffb536ecbb0e,41,54),(0x213d1981b937538326e8382,43,46),(0x3eb988bd43d54c315632d09,43,47),(0x1c2ff5da37dc91a1804eaa,43,52),(0x5c6565e26e84e58e3af0dbf,43,54),(0x148c42fba0f4f7ea8024946,43,57),(0x9da562375b48dee39cbe877,44,48),(0x18a955b063a26fc6434d87e3,44,56),(0x26bf51c16a80fb6b92fbcdb7,45,45),(0x5f7b685ca6397a364a9ec6c,45,56),(0x156aef1e8ab4553a750991fc,46,56),(0xfb66986cc05c7ed3d5a8bcc,47,52),(0x8815dfba038dc8eba3445a9,47,56),(0x10e43b95c9c234ad6e746b5a,49,53),(0x996b4fb67cb7897398500d,53,56)]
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
theorem conclusion : AffineWireTree.Solves t888 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N888

namespace W113Vega13.C04.N889
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t889
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t889.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2854c,0x1210110101100,[.raw 2 0x1dd775f 10 0x1330130012f06013702]⟩,⟨2,36564,0x101001020011,[.raw 2 0x377dff5 10 0x13702012c020a020706]⟩,⟨2,0x23290,0x102001010011,[.raw 2 0x37fddf5 8 0x137020136020a04]⟩,⟨2,0x29553,0x111001020011,[.raw 2 0x357dff5 10 0x137020a04012c020704]⟩,⟨2,43715,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020137020a020706]⟩,⟨2,0x30d68,0x2110110001110,[.raw 2 0x35d7f57 6 0x13302012f02]⟩,⟨2,72598,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,73326,0x100100120100,[.raw 2 0x37df7df 14 0x1370130012d060131020a020706]⟩,⟨2,40037,0x1001100111200,[.raw 2 0x1f5f57f 27 0x19361935192f372c012b0c1d0a1c0c180216021155150134020a04]⟩,⟨2,12241,0x1012110101100,[.raw 2 0x1dd775f 8 0x136020a04013702]⟩,⟨2,42967,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x12f0219315030012b021e0c1d021a0a190c103c11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t889.length) := [(1468,0,0),(3190,0,1),(2898,0,2),(2924,0,3),(3056,0,4),(2926,0,5),(2831,0,6),(2618,0,7),(3181,0,8),(3219,0,9),(2778,0,10),(3189,0,11),(2697,0,12),(23525,0,39),(0x147cf7,0,44),(0x22c4a2,0,49),(1368,1,1),(3016,1,2),(3052,1,3),(3285,1,4),(2926,1,5),(2638,1,6),(3324,1,7),(2471,1,8),(2466,1,9),(2960,1,10),(3428,1,11),(3681,1,12),(0x2cb0e8,1,46),(1444,2,2),(3037,2,3),(2571,2,4),(3232,2,5),(3544,2,6),(3234,2,7),(3137,2,8),(3220,2,9),(3286,2,10),(2350,2,11),(2755,2,12),(1493,3,3),(2920,3,4),(2997,3,5),(2999,3,6),(3014,3,7),(2960,3,8),(2985,3,9),(2986,3,10),(2943,3,11),(2985,3,12),(0xecbc7,3,13),(1520,4,4),(3240,4,5),(2885,4,6),(3219,4,7),(2628,4,8),(2636,4,9),(2944,4,10),(3395,4,11),(3308,4,12),(1358,5,5),(2575,5,6),(2738,5,7),(2928,5,8),(2872,5,9),(2746,5,10),(3424,5,11),(3130,5,12),(1650,6,6),(2190,6,7),(3994,6,8),(3996,6,9),(2973,6,10),(2171,6,11),(1892,6,12),(1045,7,7),(3269,7,8),(3204,7,9),(2232,7,10),(3718,7,11),(2667,7,12),(45737,7,22),(0x1a735f,7,47),(0x4390b,7,54),(1723,8,8),(3527,8,9),(3652,8,10),(1683,8,11),(2515,8,12),(0xac273,8,48),(1767,9,9),(3650,9,10),(1673,9,11),(2428,9,12),(1375,10,10),(2685,10,11),(2199,10,12),(0x4634b,10,22),(0x170db5,10,54),(2139,11,11),(4343,11,12),(1716,12,12),(0x1a67a,13,46),(0x6caf0,14,48),(0x32f7d,14,49),(0x4c3da,15,48),(0x76b84,16,46),(0x230e9,17,48),(0x27ed9,18,36),(1098,18,39),(1092,18,43),(0x7bc8f,18,44),(85752,18,48),(0x4a82b,18,49),(0x22b77,19,48),(51073,22,22),(20959,22,23),(5007,22,31),(95040,22,37),(0x283ef,23,47),(0x9ca92,23,48),(62073,23,49),(65123,25,46),(39815,25,54),(94127,27,48),(0x46193,28,46),(0x3002c,29,29),(1601,29,39),(73154,29,40),(8242,29,43),(0x87826,29,46),(0x50738,29,48),(0x89f0e,29,49),(9393,30,46),(0x35747,31,34),(0x59e7f,31,48),(0x2ea52,33,46),(0x8b921,33,48),(95879,34,37),(0x347df,35,46),(0x4597b,35,53),(0x110aad,35,54),(35152,36,45),(0x2fca00,36,46),(0x11184c,36,53),(0x231898,36,54),(0x180020,36,55),(1250,37,48),(26058,38,44),(41771,38,49),(17712,39,53),(1630,39,55),(0xc767d,40,54),(89860,43,47),(33829,43,53),(86484,43,54),(0x8b7b7,44,52),(0x40bdd,45,45),(0xd9de4,45,48),(0x11bf58,46,52),(0x84837,46,55),(0x90df0,47,47),(0xea511,47,49),(0x19a801,47,52),(0x73cb2,47,54),(0x4d3f3,49,52),(0x36bea,51,53),(0xbb245,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(656,![15,-40,30,2,24,-31,-7,-1,-2,-5,6,1,18]),(669,![0,14,-12,0,12,7,-28,7,-27,-28,-15,40,29]),(1384,![14,-8,-12,-1,-9,12,26,40,-19,-17,27,-20,22])]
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
theorem conclusion : AffineWireTree.Solves t889 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N889

namespace W113Vega13.C04.N891
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t891
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t891.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x231d0e88e32cf1c3c6f7e,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13702012802]⟩,⟨2,0x98463739ddc777f7a4ba,0x1000110121100,[.raw 2 0x1fd775f 25 0x53705360530052d052c021f0219041802170f130136020904]⟩,⟨2,0x131b6cffd3465f5578942,0x111001020011,[.raw 2 0x357dff5 25 0x136020904053705360530052d052c021f0219041802170f13]⟩,⟨2,0x1a3e4d1ef98a52cfa46ae,0x1110010001210,[.raw 2 0x15f7f77 29 0x1370219361934372f372d012b37280c200a1c221b021a14180a166e19]⟩,⟨2,0x27143ee065af9516d9b5a,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x513446114288579f09ee,0x2110110001110,[.raw 2 0x35d7f57 6 0x13302012f02]⟩,⟨2,0x16a8af0ac5099be15018,0x1110010020110,[.raw 2 0x15f7fd7 21 0x143714361430142d012b0818020f120d2d11012802]⟩,⟨2,0x102ab11edef2a42505154,0x110001020011,[.raw 2 0x35fdff5 24 0x13602012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x10da621aaefb157ca0ac,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c020134020a020906]⟩,⟨2,0xabce71633e4b12fa5c36,0x1001110121100,[.raw 2 0x1f5775f 24 0x12a0229032614210a1f1e1a66180a140a12029813013602]⟩,⟨2,0x21cdc72f6400aeb722,0x110110102100,[.raw 2 0x35d77df 6 0x13002013102]⟩,⟨2,0x43bd6383f43c274caf3c,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x12f0205371422021f041e021d02180f0d]⟩,⟨2,0x343ad1863cb7e53fb312,0x1001001010211,[.raw 2 0x1f7ddf5 27 0x53628314b2f142d032b0e21081f081d1818180e060d7317013002]⟩,⟨2,0xb7a703ece0a8473636a0,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013002]⟩,⟨2,0x860e2382c33d5d184ea6,0x110100120100,[.raw 2 0x35df7df 29 0x4b3619357d30322f192e4b2d012b012632221e1d14187d170131020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t891.length) := [(0x38f92f483c2f40c86126,7,39),(0xfe869df7a0b49122d1a,13,39),(0x119ec09d4a51659c6bbb0,13,54),(0x3af39ba4f87cf555d34bc,14,40),(0x19488552ca509b410c9c8,14,49),(0x233968bcf3a9b616bc8d6,14,54),(0x18475aa6379061cb04e5c,15,34),(0x19704e30df7c91438407e,15,40),(0x1a66e05f82060e7180e12,15,48),(0x355bb199b1ae20916e88c,17,34),(0xf7fe801996481c367f28,18,18),(0x1927b9d60f55cb61ec9d4,18,34),(0x180d463f482df9ab3066,18,43),(0x77a07fa505883f620408,18,44),(0x13ef7a6caee51fc92d020,18,45),(0x186de0bade2fea5b39330,18,49),(0x800972fa8ec58af9dc44,19,29),(0x9beded50d89429a2cc50,19,46),(0xc1428c264ba0ee939fe0,20,25),(0x6dae3f612b0de73ddc18,20,27),(0x33ab3cd9e75341554e72,20,37),(0x31a3896281c237ffa3ec6,20,48),(0xf7432418e889bed60d46,20,52),(0xaa483fc231fc371a1684,21,25),(0x2cfd23ea78b31cf0fdb94,21,52),(0x8ad6da99cb361c8bddfc,22,22),(0x7867dd733cd3bca390a0,22,31),(0x309140f2fd69fd9b904,22,39),(0x3378c5fe22c82eaee986,22,41),(0x19f9f9589613725ef8d56,23,52),(0x23eb26788ee2a37ad1870,24,24),(0x3fa522f85dc696c7fd8e,24,45),(0x115291c4bb4e803d5b1a,25,39),(0x2448fa53ba2b6c013e806,26,46),(0x20c93f3924dd2d01cd978,27,36),(0x530c2025865b453bf9a4,28,28),(0x15f8c780725ae5c172d4c,28,29),(0x7471c424988a5e331e946,28,46),(0x2dfc298e3ffdca77f2a38,28,48),(0x1b26ac7c96a8d4f8bda66,28,54),(0xb3ce498bdf2097ac8908,28,55),(0x1229f3e5b44330eadfac,29,29),(0x27c918c32c0744bc63794,29,34),(0x27ea93107982dd824a76,29,39),(0xc79e8a753003dd6466c,29,41),(0x7fa948d5b92be7257d72,29,43),(0x13b7a04a521c2e78eb3a0,29,54),(0x33152f38f199348c99790,30,46),(0x270eac802bbec263e322,30,48),(0x20b90e68e4bfd1b78de4,31,31),(0x503093b53d7aa82f968bc,31,46),(0x14a438e0b505b49afdecc,31,54),(0x28e532c8d29b0060f07a8,32,48),(0x111fae6c7b2f3185855c8,33,34),(0x5a3fe920e2a6911f1b70,33,46),(0x5a21d0c1419f467cd32,33,54),(0x8020f561960ab34b7322,34,43),(0xf90bcc74623228b4912,37,39),(0x5f38e704c27a5326f179,37,43),(0x511adce96cbf0820ea43,38,40),(0xf21561139d44998a28a,38,48),(0x62587484388f7d8c9e9,39,52),(0x10ade4ccb68c1f443f7d,39,55),(0x2c2f70b7b5f507023a1aa,40,45),(0x36acf7d95c3ad04f31f9,41,46),(0x6eef241eed898e3d738a,41,54),(0x461c384138b5bc05096,42,43),(0xb0ffa6f10c1febb00896,43,45),(0x1ee6e59190bcd7cf25d7,43,46),(0xd753a32848ed7203ef54,43,47),(0x7db5b5978c9d808dd81e,43,48),(0x46d0ef1ef44d3ee24992,43,52),(0x6ca5d60306d1417959eb,43,53),(0x19b74f4d03867db28f5d5,43,55),(0x9fc6e3e3d3d9c87b8b93c,44,52),(0x2078cae8238364e889e0a,46,49),(0x39e4e8813ae6758afd850,47,49)]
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
theorem conclusion : AffineWireTree.Solves t891 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N891

namespace W113Vega13.C04.N892
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t892
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t892.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,79489,0x1110210001110,[.raw 2 0x15f7f57 6 0x13302013702]⟩,⟨2,22881,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x4bc8b,0x111001020011,[.raw 2 0x357dff5 10 0x136020904012c020704]⟩,⟨2,26204,0x111011000211,[.raw 2 0x3575ff5 10 0x134020a020906012c02]⟩,⟨2,0x20d66,0x2110110001110,[.raw 2 0x35d7f57 6 0x13302012f02]⟩,⟨2,0x26ccd,0x1110010201110,[.raw 2 0x15f7f57 8 0x133022304013702]⟩,⟨2,0x2f9d0,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c0209040134020a04]⟩,⟨2,8907,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x12f0219315030012b021e0c1d021a0a190c103c11]⟩,⟨2,63656,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t892.length) := [(1344,0,0),(3109,0,1),(3675,0,2),(2956,0,3),(2926,0,4),(2932,0,5),(3210,0,6),(3399,0,7),(3116,0,8),(3526,0,9),(2808,0,10),(2838,0,11),(3090,0,12),(60973,0,43),(0x21a86b,0,48),(0x33064f,0,49),(1159,1,1),(3230,1,2),(3435,1,3),(3737,1,4),(3255,1,5),(3381,1,6),(2618,1,7),(2745,1,8),(3069,1,9),(3025,1,10),(3435,1,11),(2687,1,12),(1146,2,2),(3087,2,3),(3151,2,4),(3565,2,5),(3099,2,6),(2726,2,7),(3295,2,8),(2699,2,9),(3733,2,10),(3455,2,11),(2949,2,12),(1382,3,3),(2720,3,4),(3386,3,5),(3146,3,6),(2941,3,7),(3478,3,8),(3448,3,9),(3206,3,10),(3026,3,11),(2870,3,12),(62733,3,38),(1280,4,4),(3092,4,5),(2924,4,6),(3327,4,7),(3518,4,8),(3446,4,9),(2980,4,10),(3096,4,11),(3280,4,12),(1369,5,5),(2914,5,6),(3559,5,7),(2910,5,8),(3050,5,9),(2808,5,10),(2988,5,11),(3612,5,12),(1536,6,6),(3881,6,7),(3094,6,8),(2900,6,9),(3394,6,10),(2574,6,11),(3612,6,12),(1376,7,7),(3025,7,8),(3095,7,9),(3867,7,10),(2745,7,11),(2313,7,12),(0xfce04,7,46),(1440,8,8),(3076,8,9),(2820,8,10),(3374,8,11),(3248,8,12),(1275,9,9),(3320,9,10),(3496,9,11),(3406,9,12),(1549,10,10),(2260,10,11),(3338,10,12),(0xb1a50,10,52),(1833,11,11),(3236,11,12),(1091,12,12),(0xc7eff,12,48),(0x516a2,12,52),(30064,13,22),(0x1ccd6,13,49),(0x97888,14,48),(0xdc0f8,14,49),(0x2f269,15,48),(0x53b47,16,46),(0x4b760,16,53),(7488,18,43),(0x9ef42,18,44),(58296,18,49),(0x2f240,20,46),(0x203ba,22,22),(0x81a4d,22,37),(0x63ec4,22,52),(0x42fe8,22,54),(44855,24,45),(0x78464,24,47),(6464,24,48),(63053,25,46),(2361,29,39),(13764,29,43),(0x66e82,29,46),(25357,29,49),(0x2792c,29,54),(70950,31,46),(0xa75da,31,48),(73582,31,54),(0x26f36,33,48),(72675,34,37),(27133,34,39),(0xc33af,34,45),(0x9da18,34,46),(0x282c94,34,53),(0x35830d,34,54),(0x1826ee,36,46),(0x1f9605,36,52),(0x1937eb,36,53),(21172,37,39),(0x117198,37,54),(22624,38,49),(23835,39,46),(10374,39,51),(37497,39,52),(45793,39,53),(48342,39,54),(14800,43,45),(78058,43,47),(87298,43,53),(33950,44,47),(0x18951e,44,48),(0x34624,44,52),(0x32a33,44,53),(91077,45,49),(0x38e7e,45,52),(0x1086b6,46,52),(0x1fc45d,46,54),(0x3ff9f,47,47),(0x129529,47,49),(0x1d1e7c,47,52),(0x2f241,48,49),(0x64ddd,48,50),(0xacb73,48,52),(0x94757,49,53),(0x1465f4,49,54),(0x20ab7c,51,54),(0x53b1f,52,54),(0x108cfd,53,54),(0x4adaf,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(343,![4,-9,-2,-1,-6,1,25,29,-10,-5,31,-40,-2]),(215,![26,40,-40,-8,-20,5,-23,14,22,-25,24,9,27]),(3371,![2,-2,0,4,4,-2,0,1,-3,-4,0,2,3]),(628,![18,-24,-3,40,36,-22,-5,13,-29,-38,0,17,29]),(23327,![4,0,1,3,0,-3,0,-1,4,0,-1,-2,-2]),(2071,![24,-25,-38,-4,20,26,22,-40,3,-9,29,18,-37])]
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
theorem conclusion : AffineWireTree.Solves t892 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N892

namespace W113Vega13.C04.N897
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t897
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t897.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2f4c5,0x1000100111200,[.raw 2 0x1fdf57f 19 0x12c02193932361934012b012732233207320f]⟩,⟨2,0x45c69,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013002]⟩,⟨2,0x1dda5,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013202]⟩,⟨2,0x3171f,0x1110010001112,[.raw 2 0x15f7f57 8 0x138020135020904]⟩,⟨2,63090,0x1110010201110,[.raw 2 0x15f7f57 10 0x1330223040135020904]⟩,⟨2,60079,0x1110210001110,[.raw 2 0x15f7f57 8 0x133020135020904]⟩,⟨2,17360,0x1011010001211,[.raw 2 0x1d77f75 15 0x13902193519321930012b0126190b]⟩,⟨2,5275,0x111011000211,[.raw 2 0x3575ff5 19 0x193932361934012b012732233207320f012c02]⟩,⟨2,49859,0x1011010001112,[.raw 2 0x1d77f57 10 0x1390201350132013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t897.length) := [(1469,0,0),(3089,0,1),(3524,0,2),(4814,0,3),(4373,0,4),(3682,0,5),(4878,0,6),(4551,0,7),(3257,0,8),(3476,0,9),(3757,0,10),(2552,0,11),(4206,0,12),(1043,1,1),(4516,1,2),(5200,1,3),(4335,1,4),(4172,1,5),(3797,1,6),(4683,1,7),(2999,1,8),(1996,1,9),(3496,1,10),(3675,1,11),(4160,1,12),(1750,2,2),(2364,2,3),(3152,2,4),(3912,2,5),(3152,2,6),(3321,2,7),(3771,2,8),(4548,2,9),(3362,2,10),(4246,2,11),(3850,2,12),(731,3,3),(3040,3,4),(3124,3,5),(2912,3,6),(2453,3,7),(5045,3,8),(5600,3,9),(4748,3,10),(4514,3,11),(2930,3,12),(30296,3,38),(0x3634f,3,46),(0x5027e8,3,48),(0x1b3628,3,56),(1493,4,4),(3856,4,5),(3329,4,6),(3183,4,7),(4393,4,8),(4488,4,9),(3731,4,10),(3847,4,11),(3294,4,12),(1216,5,5),(4146,5,6),(3083,5,7),(3993,5,8),(4184,5,9),(4224,5,10),(3850,5,11),(3228,5,12),(884,6,6),(3075,6,7),(3987,6,8),(3656,6,9),(3805,6,10),(5218,6,11),(3730,6,12),(1245,7,7),(4262,7,8),(4881,7,9),(3657,7,10),(4463,7,11),(3345,7,12),(0x2ad76,7,20),(0xf9a5c,7,45),(0x6c21c,7,46),(0x118f21,7,47),(0x2f5fad,7,48),(0x1faa70,7,53),(1549,8,8),(2991,8,9),(3415,8,10),(3063,8,11),(4333,8,12),(663,9,9),(4056,9,10),(3394,9,11),(3706,9,12),(3857,9,51),(1126,10,10),(3121,10,11),(4654,10,12),(0xaa218,10,24),(27125,10,43),(0x97c161,10,48),(0x2eec0,10,52),(0x7c644,10,53),(1068,11,11),(3832,11,12),(0x40701,11,49),(1244,12,12),(0x2b44b,12,57),(0x4889b,13,53),(0x98365,13,57),(0x44593,14,49),(0x3a5d7,16,57),(90937,20,24),(0x707fa,20,35),(0xbba2b,20,52),(0x2ef1c,20,57),(54588,22,57),(55392,23,57),(0x4758e,24,45),(0x229fb,24,46),(0x4773a,24,49),(0x3d050,24,51),(67218,24,57),(0x4970d,25,57),(94872,26,57),(30704,29,39),(68194,29,45),(0x6a19c,29,46),(0x283e3,29,47),(0x1a948,29,55),(0x22efe,32,48),(0x1a309,34,39),(0x23d25a,34,45),(0xc16cc,34,46),(0x3f54d,34,47),(0x1ec207,34,53),(0xec922,34,54),(23027,34,55),(28808,35,39),(0x93323,35,51),(14367,37,43),(203,38,43),(18668,38,49),(2845,39,43),(51431,39,49),(14980,39,52),(19438,39,57),(15749,43,45),(9752,43,51),(49916,43,55),(84851,43,56),(0x697f8,44,48),(0x134fd6,45,49),(0x13a9ce,46,52),(0x128ece,47,49),(0xb2142,47,52),(0x1da0f,48,48),(0x27fbbc,48,52),(0x2a5b2,48,53),(94856,48,55),(0x185b38,49,54),(0x18b5c4,49,56),(0x791d5,49,57),(97515,53,53),(0x4da4d,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(125,![34,-8,3,-2,-11,-7,-40,-29,11,4,-31,40,9]),(650,![10,13,-10,-26,6,-37,6,-17,24,20,40,10,-20]),(424,![31,33,-7,-35,-39,-1,2,-30,32,35,6,5,-40]),(250,![25,-21,-3,0,5,9,-30,9,13,-35,40,20,-22]),(673,![12,27,-27,-40,-14,11,-31,-16,8,33,-3,22,9]),(1547,![10,-10,12,14,16,-12,-24,-23,-19,-15,3,40,10]),(991,![23,-11,-23,8,15,-13,-1,-3,25,2,40,-2,-13])]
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
theorem conclusion : AffineWireTree.Solves t897 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N897

namespace W113Vega13.C04.N899
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t899
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t899.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1fda1f3bf84cfc3aa7708,0x111001020011,[.raw 2 0x357dff5 10 0x13a020a04012c020704]⟩,⟨2,0x18da83e57ba590f56d94e,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0xc1e71fdace989c9d8954,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c02013a020a020706]⟩,⟨2,0x66517f49b015da7eeb4c,0x101001020011,[.raw 2 0x377dff5 10 0x13a02012c020a020706]⟩,⟨2,0x151f52e6d27967e41f4b8,0x1110010001112,[.raw 2 0x15f7f57 8 0x138020135020904]⟩,⟨2,0x146b33b385763771fab44,0x1210010001111,[.raw 2 0x1df7f55 8 0x138020139020904]⟩,⟨2,0x9af6345494acf1ce1402,0x100100120100,[.raw 2 0x37df7df 14 0x13a0130012d060131020a020706]⟩,⟨2,0x710a82e7fc8b27d6765e,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013202]⟩,⟨2,0x873ed33a2196edf5464,0x2110110001110,[.raw 2 0x35d7f57 6 0x13302012f02]⟩,⟨2,0x5c77182e0e8bc8a4c03c,0x110110102100,[.raw 2 0x35d77df 6 0x13002013102]⟩,⟨2,0x7e62bf8f326d8160be80,0x1110010201110,[.raw 2 0x15f7f57 10 0x1330223040135020904]⟩,⟨2,0x1f646ad254e3887f668c2,0x201001010011,[.raw 2 0x3f7ddf5 13 0x13a0201380130012c01250209]⟩,⟨2,0xb30741c62755fa333116,0x1101110002,[.raw 2 0x3f5d5ff 8 0x135020904013802]⟩,⟨2,0xe3b870f43761ec06ae5a,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x12f023730012b021e0c1d021a0a190c1032033c11]⟩,⟨2,0xf5504f76282a5f4a66e6,0x100101210000,[.raw 2 0x37dddff 25 0x13902012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x18e36767fdbc42aea30e,0x100101211000,[.raw 2 0x37ddd7f 19 0x139020304052d0a22021b04160215020d0f0d]⟩,⟨2,0x12fe9761c5fc93d64fab0,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x204eb05e833fbf73049c,0x110100120100,[.raw 2 0x35df7df 14 0x13a0130012d020a080131020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t899.length) := [(0x1cd5f33cf98bbbeff3f5e,3,38),(0xf6252923e5c9c88beb8e,7,39),(0xb461dc51dd461ca39ee8,13,31),(0xda7acf6ceacdd1c23fa,13,39),(0x3e352f98bc144a99c31a,13,55),(0x1232c7e568152956b164,14,31),(0x211a44babc8b0a2c8bc,14,43),(0x61ab876577c61068fcb88,14,49),(0x461a59f7312c9ad0806e,14,52),(0x3d5ad996f9afa266bc876,15,55),(0x6ba9fc58782e25e0c46a,15,56),(0x3144d18535db055cd77f0,16,48),(0x18e4499b2b4ff70dede2,18,43),(0x26556fe6a1acdb32536aa,18,44),(0x3616b361e76d729d21162,18,49),(0x5a870bd56c3f735d546a2,18,57),(0x1561593ac7a8cd5a95590,20,22),(0x6855933d3c58cad5c828,20,25),(0x1730e30cdcaa718011fc,20,39),(0x14a8fc0081504ca010752,20,52),(0x26e145c2723d1581e6374,20,58),(0x93c44d01ebcb22e15354,22,23),(0x649485de8e355fd7249c,22,27),(0x2430439c71946e483b0d8,22,29),(0xb7748eee48743a1656c,22,31),(0x383d20e093fe8b45a062,22,41),(0x543d4d97d69046d829c,22,42),(0x49a113a8023e9a4935a0,22,53),(0x1b825bc8ef798ae03483c,24,24),(0x6343facb1778b8c098,24,38),(0x1b74d0a87792a3ffe4b4a,24,45),(0x9f84dc386d2bd74f85e,26,53),(0x25d321d0ff405a52e65a,26,55),(0x47bbf6b168e1919da6fc0,27,53),(0x6c59bfeddac32063e930,28,29),(0xd1deeb90d053c85aa7c,28,53),(0x409c9684bccf985f3490,28,57),(0x2d31923b5cfe9bd0f3fcc,29,29),(0x4b38f159895212e0461c,29,39),(0x2bfa0b86b35808aa5c140,29,57),(0x2518dec20360835686e9a,29,58),(0x2b5ccfe3683380ac106d6,30,54),(0x5c263a3ea86969ba790,31,39),(0x357f26a79adff7238e22,31,56),(0x39454d6daa61d075d335c,32,48),(0x1e2166be934cd23052db8,32,55),(0xcf7f8b20c34d7edb8d2a,33,56),(0x3159b6a8a7de0f5a3ab4,34,43),(0x15708d30c09a73a73746,37,43),(0xe8d1485b14e82eb7244,38,48),(0x28de530b4180a7bb9e7c,38,51),(0x1ecfad07394c19e9728a,38,53),(0x2994277a88b97a0dca20,38,57),(0x12d588db236909dae4,39,39),(0xd4314fabe585a23aadf,39,43),(0x6183e13ee4ebf589bcb1,39,46),(0x2096df65e72ce45b4c09,39,48),(0x383c4f29929b55abc389,39,52),(0x9189df8c56ecd7eb482e,41,53),(0xde22d9b0fa806adb9ea,42,49),(0xf44f7fd6f032e8e8705,42,52),(0x90e346399684a37f41f,42,53),(0xc665798b1a76811595f3,43,45),(0xda115ec99669980f24c,43,46),(0x3f6583fd5aa6f921cea8,43,47),(0xe355b2090ae2c934aa2f,43,48),(0x149ec8aa9d17b04d8f2e,43,54),(0x62b5908672a70fd72fe1,43,56),(0xe7f42fb8b34acf1f4117,43,58),(0x753a3e5bc36310d29ba7,45,58),(0x8ebe21f019750b6716c87,52,55),(0x644ac7afe5a5d4439109,55,56),(0x524bbc407ac0907720895,55,58),(0x8f4133fc27e328c40d8a6,56,56)]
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
theorem conclusion : AffineWireTree.Solves t899 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N899

namespace W113Vega13.C04.N900
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t900
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t900.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1346b2ce4277727891eeaa,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x2012f920138edc2c630a0,0x2010110101100,[.raw 2 0x3dd775f 6 0x13a02013202]⟩,⟨2,0x1cf1fb65fe9e88202be8c2,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013a02]⟩,⟨2,0xe911401f3a55bde93cc3a,0x111101010002,[.raw 2 0x355ddff 12 0x13602013a01340131022208]⟩,⟨2,0x71126f68100445900a24a,0x1110010001112,[.raw 2 0x15f7f57 8 0x138020135020904]⟩,⟨2,0x368aa07f74271fc5c162c,0x110112100100,[.raw 2 0x35d77df 19 0x19351930192e012b012619253207320f013102]⟩,⟨2,0x8bb138e37e772f5707208,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013202]⟩,⟨2,0x9b665766186566fd69bf8,0x110110201100,[.raw 2 0x35d7f5f 28 0x1300201963102932f0b2b06290a20321c3c190a160a13321003c215]⟩,⟨2,0x194b227211a8a8953129a,0x1110010201110,[.raw 2 0x15f7f57 10 0x1330223040135020904]⟩,⟨2,0x14d5b6a1cfb86e7a886e1e,0x1210010001111,[.raw 2 0x1df7f55 8 0x138020139020904]⟩,⟨2,0x161b9c23ea7b46acfd9e0,0x101001010211,[.raw 2 0x377ddf5 35 0x323802de360293340196327d31162b022602de23501c6e18140d01960b03f419013a02]⟩,⟨2,0x7b1417d28a88f3b41c810,0x1000010101112,[.raw 2 0x1ff7757 12 0x13a01340131022208013602]⟩,⟨2,0x3985ad7d3bc4bd25b1360,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x176a20be055fb7d9125a6,0x110102100100,[.raw 2 0x35df7df 23 0x193a193919361930192f192e012b012732110131020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t900.length) := [(0x12e8e8b6d763c451201a0c,3,38),(0x69ac2f1a172f123d46aec,13,18),(0xa803b02462ac1af5dd578,13,24),(0xeb4059b07054f2e0400a,13,44),(0x1be24d4c297c86c7e61bae,13,49),(0x49b22de2d8fc3ac67c352a,13,52),(0x10ccb221d3f1011fbd9c,13,53),(0x48e8eb404f1c9afb2ce390,13,58),(0x11968e2603e6bccb59f50,14,43),(0x463cc2efb1c85b1111fbae,14,49),(0x3283ebc1bc88bf9d9c684,15,44),(0x341c0e5f47a1bab7b4212a,15,56),(0x196df37fffc64abf07f574,16,46),(0x2744dc5f45b16617e940,17,43),(0x265717029ba23d6360078c,17,49),(0x39a70647469e84fcc2a83c,17,57),(0x23d3c93b4a23a582f03e8,18,43),(0x2c65e8366c76f835ee019e,18,49),(0x1d816b8c28fdacf952ad9c,18,56),(0x3d383dc5c4a22f05c7e214,18,57),(0x1134616f41f290a1504eee,19,52),(0x4265c3dadfdb8ae7140a4,20,22),(0x3fff53546f2fdbc939190,20,24),(0xafbf5c22afea66417311a,20,53),(0x33711448df79255cbefd30,20,58),(0x13074435d2925269af9268,21,48),(0xdb67d04010c632576282c,21,52),(0x1483b8ac13813f3cb07f2c,22,23),(0xad850f5a53456d2c39908,22,24),(0x8f63ce9b3ee9bd49d30cc,22,25),(0x327c43d3fcb48247617a6,22,39),(0x1d6e4c835f6507208450f2,22,52),(0xddd6fe4dfe710f82af840,24,25),(0x12d38a83c537d0308d8744,24,32),(0xefcad7975921f22ca122,24,38),(0xf3a53b5b49f5db369b6a,24,43),(0x13741e90b21aa33d41b476,24,45),(0x31a1a56aafb9e74b9fe4ba,24,58),(0x4d995007babadb8750f5c,25,52),(0x5df647b65da1e3c98461c,26,45),(0xb60e759f23a301302cd18,26,46),(0xf8f6ea9fa956ef53ff52e,26,53),(0x6e9c02fbb70f8dfcd3e0,29,29),(0x43ba2330bee41eba66fd0,29,39),(0x6ade677acb70b2f30b14,29,43),(0xd2591774f93c0a4cc2cf6,29,45),(0x1a7efef58d503c46a0a012,29,53),(0x4c0b790887da7936225bd8,29,54),(0xbc414234e8cf1d4887dec,29,55),(0x13c8208692a20266661c76,29,58),(0x39bcf1f088c23f65df9c56,32,48),(0x2dc02db7b10ff23a9e3804,32,52),(0xef32477edb6fd8173a318,33,57),(0x12e2a5cc76122a5b5f4e,34,42),(0x263e684a0081219da6a16a,34,45),(0x26dd4f49710f865f8234a,35,39),(0x3c9ec9e137a652821f138,35,42),(0x1ac884e05a510ee911544,38,49),(0x551d693f97cf6fb4e635,39,43),(0x7b4cf2b835950db17880,39,48),(0x5347edc1106f088ec400d,39,52),(0x3486dfbda97dbfac983af,39,54),(0x26654db634767e289b6b9,41,46),(0x17a2383d07a7546deb3df,41,49),(0x1cfe2c8b12ac82215290b,41,52),(0x41f59cb166293823467b0,41,53),(0x11432a44c72780c59dc77,41,54),(0xcad43c9e788c9de1d99,42,43),(0x3632d2ffc62acdfb818df,42,48),(0xcf65d31305f2f45596a,43,43),(0x192f10ff5fc809c9a6713,43,45),(0x21663c9634c659d69e56d,43,50),(0x131224caf7acfd2ade522,43,51),(0x3c85497440f5de3cc16869,46,52),(0xc16c8a321d4ee9d7dab0c,48,55),(0x749430efec8e1931dcc0f,48,58),(0x3a76adc93c3477677da13c,56,56),(0x562d487599fa6f88f7fcb,56,57)]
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
theorem conclusion : AffineWireTree.Solves t900 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N900

namespace W113Vega13.C04.N902
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t902
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t902.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x31df2d38561e8bf80ffcc0,0x111001020011,[.raw 2 0x357dff5 10 0x139020a04012c020704]⟩,⟨2,0x170e56bc42d6a63cac8b2,0x111001021011,[.raw 2 0x357df75 14 0x13901310130020a08012d020704]⟩,⟨2,0x294a0af1b578cbd307ca28,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c0219391938193619341930012b01260a1f14160a0e0a0d4b17]⟩,⟨2,0x1a03ecb9463509be62830e,0x1210110101100,[.raw 2 0x1dd775f 8 0x130020c04013902]⟩,⟨2,0x13a7e599b1c56599de16,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013202]⟩,⟨2,0x1045d2c1605f533c3e5876,0x110110201100,[.raw 2 0x35d7f5f 28 0x1300201963102932f0b2b06290a20321c3c190a160a13321003c215]⟩,⟨2,0x3c3e669cbb020229b5606,0x101001021011,[.raw 2 0x377df75 14 0x1390131013006012d020a020706]⟩,⟨2,0x246f51fd661c9d7958fdaa,0x201001010011,[.raw 2 0x3f7ddf5 8 0x139020130020c04]⟩,⟨2,0x30da89343e01fd00c3c7a0,0x110102000110,[.raw 2 0x35dffd7 16 0x1380133012e0601310130012f020708]⟩,⟨2,0x3ec517cfab91b1373137e,0x1000100110200,[.raw 2 0x1fdf5ff 29 0x12d0219391938193619344b316430012b01260a1f14160a0e0a0d4b19]⟩,⟨2,0xb0b5ad697baf2402b80d2,0x110110102100,[.raw 2 0x35d77df 6 0x13002013102]⟩,⟨2,0x13942d00fcc77223eff86a,0x1110012001111,[.raw 2 0x15f7f55 35 0x7d3719357d347d3301c83164304b2e012704260196230a1f321601960701fa1b013802]⟩,⟨2,0x164ab52636042cd8f09c10,0x100100120100,[.raw 2 0x37df7df 14 0x1390130012d060131020a020706]⟩,⟨2,0xf4679f7ac02dcddf97592,0x1110010200111,[.raw 2 0x15f7fd5 46 0x2de3707b6344b3202de2f04d82e01af2d072a0d290dd622039a16029810028e0f01b40d0eec1b01380131013006]⟩,⟨2,0xa7564a3f8390fb5114616,0x1102110000,[.raw 2 0x3f5f5ff 35 0x138027d3719357d347d3301c83164304b2e012704260196230a1f321601960701fa1b]⟩,⟨2,0x1cb6e0a1e95b1566039876,0x1102111000,[.raw 2 0x3f5f57f 14 0x1380131013006012e020c020706]⟩,⟨2,0x82dad6d25e3cd4487c24a,0x1101211000,[.raw 2 0x3f5dd7f 46 0x138013101300602de3707b6344b3202de2f04d82e01af2d072a0d290dd622039a16029810028e0f01b40d0eec1b]⟩,⟨2,0xa15cc7aff9be90f49bcb8,0x1001102110000,[.raw 2 0x1f5f5ff 19 0x1380131012d0125020901310130012e020708]⟩,⟨2,0x4bdeca9470dcbb39a606,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x1963102932f0b2b06290a20321c3c190a160a13321003c215013002]⟩,⟨2,0x1484ea6ff9283baace598c,0x1110010201110,[.raw 2 0x15f7f57 23 0x13302230405390a3805360f35021b0218041602121911]⟩,⟨2,0x36073316de09c88842cc4,0x1110110001120,[.raw 2 0x15d7f5f 29 0x133021e391e381e3519311430012b3c23021e0c1d021a0a190c165a19]⟩,⟨2,0xe02412f07aebe30570ce0,0x110001001211,[.raw 2 0x35fdf75 40 0x1310130012e06193801e1367d3401c8304b2f01fa2d0c2b052a0c293222039a183215640d079d1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t902.length) := [(0x15cfc4a2086349f5740a80,9,43),(0xd04ae1f07569738c27ebc,13,20),(0x16fef6a02b9a6230623f4,13,29),(0x1738d1023ee8c42b4debc,13,39),(0x7bdd4219634f5e99096bf4,13,49),(0x3d6480a4bb9bf47bea2de,13,51),(0x1ca8b0505e592240fc678e,13,55),(0xaa734ce3ac1fd486a6ea8,14,31),(0x59f08dffb1dd79af9bc38,14,43),(0x391458fbab835f7afaef10,14,51),(0xf1d0be9be3a131e160ad0,15,44),(0x3f52bd24b337da8fe8ae9a,15,48),(0x5a9b0af9ef93b6c33c752e,15,55),(0x261b3b51a13b743d51cd6,18,43),(0xcc7ae50e8f6f8835528aee,18,44),(0x26115b0914a87215854a32,18,46),(0x7945d8f99192de6246aae,18,53),(0x33674c580a528e87eb4aa4,18,57),(0x28cf94032a53f3ab283ac8,19,34),(0x59c99a615533b3c15c180,20,22),(0x261b0951d022f9fa404fc4,20,35),(0x1a0f526745aa93e4af00dc,20,48),(0x416ecc773fa2a29e21ae64,20,52),(0xdc89f85b7606bf4bb27b8,22,24),(0x54b28c883d71cc87fb8dc,22,25),(0x6255a81d5c8cd56a7a228,22,26),(0x27e46514b1b34cbc3e938,22,27),(0x201fbb629e255d1dacc880,22,31),(0x440067d498f506ab97a98,22,39),(0x8ddc32806cda878b77fb6,22,41),(0x55b6b8f186cc978bf7803c,23,53),(0x58e6b2e5958451d4c0b4,24,38),(0x3a5a90399d7902f29afb2c,24,45),(0x1bca984b5b880e588fd54,24,46),(0x129ebef91ee194887f20b6,24,47),(0x89fed56fd7d2895416aac,28,28),(0x1c24c826a67d21352a7980,28,29),(0x6aa6ab48f0c2d41f73792,28,53),(0x1336c426d83267be5f5810,29,29),(0x6fba5094c27ebdab97a2,29,39),(0xf538e42ba3b905ff556a72,29,46),(0xacbf8c9e3e8fe57052678,29,57),(0x89fab1d0f43c43a8022d2,30,54),(0x1acb119deff6aec85ddc6e,31,55),(0x3888674e915c75fb9ffaf8,32,48),(0x9dbb0ebb801b53d4663a0a,32,51),(0x7832599d155ac946369bc6,33,48),(0xb802a26de652180453ab4,34,43),(0xf2e94c6161698ee76b,38,45),(0x13ef1f103de6707eb2f99,38,51),(0x3d38e014d98381756adec,38,53),(0x35024389f12c91e61ec45,39,46),(0x770a48e588b4a340283ea,39,49),(0x88d68c1e59b0013d201f0,39,52),(0x572c4369e11eb4d32a29d,39,56),(0x12c8b6d80087967a9f42c,39,57),(0x1c7b0919bd834bb40ccb5,41,53),(0x68780a62df38d0a65ffc8,41,55),(0x3c4f7ae3a478b84b915a9,42,46),(0x47b61c9b90fd0e8cd9795,42,48),(0x423b17c4a7e3c6476ee77,42,52),(0x9e02b016171f6344218a,42,53),(0x1f1cb5249757d8b5345f2,42,56),(0x13e790aeeafe5ca389464d,43,45),(0xfab0e7e4f04b84950eb8b,43,46),(0xa9ed83aea8f3ce16aaa41,43,48),(0x4ec8c248807e600b680a1,43,51),(0xa45e57ce31e255e83bad0,43,57),(0x13d3161e212631adb46a531,52,55),(0x1802ee301cd5972d60e118b,56,56)]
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
theorem conclusion : AffineWireTree.Solves t902 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N902

namespace W113Vega13.C04.N903
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t903
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t903.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x10ef27e4d94f3b6b96082,0x2010110101100,[.raw 2 0x3dd775f 6 0x13902013202]⟩,⟨2,0x71f072abed23d7a979912,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c021938193632341930192e012b01260a1f1416140d64096417]⟩,⟨2,0xc2b5e35adb61b2e1e728,0x1000100110200,[.raw 2 0x1fdf5ff 30 0x12d021938193632347d31019630192e012b01260a1b1416140d32096419]⟩,⟨2,0x32c241fdbf7c49783a92c,0x110102000110,[.raw 2 0x35dffd7 16 0x1380133012e0601310130012f020708]⟩,⟨2,0x640c45dfb0e7373d6eaa,0x110102001110,[.raw 2 0x35dff57 16 0x138013301310130012e0a012f020704]⟩,⟨2,0xa4017523c1a377b3c500,0x1000210101110,[.raw 2 0x1ff7757 16 0x139013801340133013102220c013602]⟩,⟨2,0x3cd42bcbfdafe8abd1f86,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013202]⟩,⟨2,0x30a21ff0e770c9497be16,0x110110102100,[.raw 2 0x35d77df 6 0x13002013102]⟩,⟨2,0x56da51f660b0c68a8ed50,0x101201010011,[.raw 2 0x377ddf5 21 0x5380a34053305310a22061d021802120f11013902]⟩,⟨2,0x3b045e35d7be43ec377ca,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013902]⟩,⟨2,0x2052712939eede6fd0842,0x1110010200111,[.raw 2 0x15f7fd5 46 0x2de3707b6344b3202de2f04d82e01af2d072a0d290dd622039a16029810028e0f01b40d0eec1b01380131013006]⟩,⟨2,0x3cfd24c49694941a7f56e,0x1110012000111,[.raw 2 0x15f7fd5 29 0x53905370a340531052e02150210020f020e020d141501380131013006]⟩,⟨2,0xd40598120b782a590358,0x1110012001111,[.raw 2 0x15f7f55 33 0x7839733401b4314630732e0226141f141616121610160f020e2e0d01e61b013802]⟩,⟨2,0x81bbf0601d4cc5c067b0,0x1110210001111,[.raw 2 0x15f7f55 8 0x133020004013802]⟩,⟨2,0x21838cecb2791a2ee9ce6,0x1110010201110,[.raw 2 0x15f7f57 23 0x1330223040a3805360a350534021d0218041602121411]⟩,⟨2,0x14b1c2483dcab1479075e,0x111201010001,[.raw 2 0x357ddfd 16 0x136020139013801340133013102220c]⟩,⟨2,0xb7e48a4ef26e79c022ce,0x1102110000,[.raw 2 0x3f5f5ff 33 0x138027839733401b4314630732e0226141f141616121610160f020e2e0d01e61b]⟩,⟨2,0x19bf6ec61d837f66bda36,0x1102111000,[.raw 2 0x3f5f57f 29 0x1380131013006053905370a340531052e02150210020f020e020d1415]⟩,⟨2,0x1a30c42ee71c8da747542,0x111101010002,[.raw 2 0x355ddff 12 0x13602013901340131022208]⟩,⟨2,0xc4fb0a1fa83cd2589096,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x1963102932f0b2b06290a20321c3c190a160a13321003c215013002]⟩,⟨2,0xf5a43c1ea39707e4b738,0x1001002011011,[.raw 2 0x1f7fd75 38 0x1310208813906eb3803c2350997340bc33009972e092b062a38294d265a1e3c1b3c1517d11b]⟩,⟨2,0x11d2e2c71920b4dd0dd52,0x110001001211,[.raw 2 0x35fdf75 40 0x1310130012e06193801e1367d3401c8304b2f01fa2d0c2b052a0c293222039a183215640d079d1b]⟩,⟨2,0x12f084cbe6c298d548306,0x1000010101112,[.raw 2 0x1ff7757 12 0x13901340131022208013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t903.length) := [(0x9d27a5e5531ad9c91602,3,38),(0x61092ebc3a2f7085b432,3,39),(0x1d0e28f43ee6244e2cf008,7,22),(0xa013c66564c9b730755a4,13,22),(0x3744118b68d8c19a65014,13,24),(0x7596f56473f6decc0acb8,13,49),(0x1273143643171f0b58f6c,13,51),(0x114ffced7dd72bb62d9c0e,13,52),(0xc6aa020ed2eefdee7d6e2,13,55),(0xa517f066055aeb1f43502,13,57),(0xcbf8bc055e3e5ab32dac,14,43),(0x811260dfe276a85710c20,15,34),(0xd37cb6b0270b08b651a42,15,44),(0xb7a787e90fe20fec5e592,15,55),(0x36293590a7f5ee571e678,16,52),(0xbd3096926fe0738404a38,17,49),(0x5fede2f092bfb57a20b1c,18,29),(0x181a4f187d14ac10a32e0,18,32),(0x2bae151c7e6de4b73ae268,18,34),(0x7c555a3ceb3b1bf2d10cc,18,35),(0x21b7f78532acc485530c,18,43),(0xe95e6b10578b86c6d739a,18,46),(0x153235e57cf88c77e5a98a,18,49),(0x5951b45b9903a2ad5a56c,18,52),(0x267e5d1c7b2455ed5e60e,18,53),(0x24d840f682cc1de93467c,19,34),(0x9b8d5971b066d49e37fea,19,52),(0x5e292252b9550f07b66ec,20,22),(0x2ed15d23778c1eb92a452,20,56),(0x7e01210b13877035c1fc,20,57),(0x65251f537bf5206526270,21,52),(0x157edca9a1f69754c7454,22,31),(0x9a27adb11a457936729fe,22,52),(0x7c0c483b668d32ae956ec,22,56),(0xd64a05d0af705af67efa,22,57),(0x468f415c05189fa3f05e8,24,32),(0x70648f6541224940f8492,24,45),(0x9a5ed0d8e3d94b930d86,24,53),(0x5c2ba243e4fb282e2860,24,55),(0x62bee80f013df26d9770e,24,57),(0x4b13cd0b7b9e3ce794618,25,57),(0x5f90cd61914d19a382c66,27,46),(0xbab8ff21806d08271188,28,48),(0xcf70f59d1413c8e0776b0,29,46),(0x11763948e1a443ac2bfc3a,29,54),(0x127278203b6efd68dc0190,32,48),(0x7a6336efbc5b77d4185fc,32,51),(0xb938a93e2d75c81cf3582,32,52),(0x2021ffefe45261dc2323e,33,52),(0x40a832bc7c2dbd2ba3c0e,34,43),(0x93b4a32bf1ec6f37d2ee,38,49),(0x808b921a4cfbcfe78558,38,51),(0xeaf26d7ac59b9ae8aca,39,43),(0x782aaa7961f355e67d7e,39,46),(0x1465f9b8a0f9aef75e32,39,48),(0x5f1720d53336e7791f4f,39,52),(0xa99e1dafb745bf369a76,39,54),(0xa3fd1c9d10b7e4550fde,41,48),(0xb4980a080e701a92f7c6,41,49),(0xb362c455550613c52cfb,41,52),(0x7280002536cf4d34fe9c,42,48),(0x755f1a317f2b5e9a334a,43,45),(0x152b918ac552a88c658a1,43,46),(0x18167122850e3d6058168,43,50),(0x154e376457f1bb023e061,43,51),(0x1654529a12f75e0cfe0620,46,51),(0x14dc995c08866b7e27abc8,50,50),(0x5a29651b1c7ec69d0b38f,52,55),(0x32f800ee2eb6ed5a87509f,56,56)]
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
theorem conclusion : AffineWireTree.Solves t903 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N903

namespace W113Vega13.C04.N904
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t904
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t904.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,36871,0x1000100111200,[.raw 2 0x1fdf57f 26 0x12c023737233637344b2e0326081c261b081a16161e0d01cd15]⟩,⟨2,0x2c282,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c020a370536053505300221080d0f0d]⟩,⟨2,61519,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013202]⟩,⟨2,0x1c2c9,0x112101010001,[.raw 2 0x35dddfd 10 0x1360201370133012f06]⟩,⟨2,0x200fd,0x111011000211,[.raw 2 0x3575ff5 26 0x3737233637344b2e0326081c261b081a16161e0d01cd15012c02]⟩,⟨2,22237,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c0209040134020a04]⟩,⟨2,44798,0x1110010201110,[.raw 2 0x15f7f57 29 0x1330223042337283641350531192f012a0f28081d0a18021402126e17]⟩,⟨2,58243,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013002]⟩,⟨2,45604,0x1011010201110,[.raw 2 0x1d77f57 16 0x1370133012f020a0801350132013006]⟩,⟨2,45018,0x1101001010021,[.raw 2 0x177ddfd 12 0x13202013701350133020a08]⟩,⟨2,22483,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x1963102932f0b2b06290a20321c3c190a160a13321003c215013002]⟩,⟨2,19478,0x1001001010211,[.raw 2 0x1f7ddf5 25 0x5360a310f2f052d012b042104180217060e020d1e15013002]⟩,⟨2,0x1fccf,0x1110210001110,[.raw 2 0x15f7f57 27 0x133022337283641350531192f012a0f28081d0a18021402126e17]⟩,⟨2,85901,0x2110110001110,[.raw 2 0x35d7f57 6 0x13302012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t904.length) := [(5460,0,0),(12063,0,1),(11804,0,2),(10904,0,3),(10935,0,4),(11117,0,5),(10850,0,6),(11034,0,7),(10750,0,8),(10680,0,9),(11057,0,10),(11378,0,11),(11325,0,12),(5182,1,1),(11195,1,2),(11009,1,3),(11822,1,4),(11114,1,5),(11229,1,6),(11091,1,7),(10745,1,8),(11365,1,9),(11002,1,10),(10515,1,11),(10764,1,12),(5013,2,2),(11037,2,3),(12115,2,4),(10601,2,5),(10998,2,6),(10970,2,7),(11846,2,8),(11162,2,9),(11101,2,10),(11546,2,11),(10717,2,12),(5678,3,3),(10974,3,4),(11320,3,5),(11287,3,6),(11272,3,7),(11333,3,8),(11308,3,9),(11282,3,10),(11277,3,11),(11309,3,12),(0x6a227,3,32),(20147,3,38),(0x19d5a,3,52),(0x7b4c6,3,53),(0x26ac0a,3,54),(5330,4,4),(11022,4,5),(11235,4,6),(11357,4,7),(10789,4,8),(10813,4,9),(11326,4,10),(10629,4,11),(11248,4,12),(5559,5,5),(11479,5,6),(11623,5,7),(11567,5,8),(11011,5,9),(11818,5,10),(11261,5,11),(11592,5,12),(5393,6,6),(10760,6,7),(11210,6,8),(11262,6,9),(10733,6,10),(11984,6,11),(11207,6,12),(5368,7,7),(10934,7,8),(11148,7,9),(10785,7,10),(12016,7,11),(11407,7,12),(0x13a874,7,22),(5426,8,8),(11830,8,9),(10607,8,10),(11004,8,11),(10945,8,12),(5727,9,9),(11017,9,10),(11186,9,11),(10895,9,12),(5412,10,10),(11951,10,11),(11594,10,12),(0x62ece,10,22),(0x58248,10,37),(0x1cde93,10,51),(0x13b839,10,52),(4890,11,11),(11573,11,12),(0x4f0fd,11,45),(0x14ebdf,11,46),(5812,12,12),(9277,13,39),(0x4bbdb,13,49),(0x3e798,13,51),(0x3fedb,13,53),(0xb1fd5,14,49),(0x1f0fa,14,55),(0x1d5a6,15,49),(0x21d66,15,51),(0x2fdee,16,46),(0x60f1c,18,44),(0x54008,18,46),(0x421d9,18,49),(0x3028e,18,54),(88859,18,55),(18143,19,46),(49132,20,52),(15635,22,22),(83928,22,52),(0x383ca,22,55),(0x5d12a,23,48),(0x27403,23,49),(21975,23,55),(0x1c044,26,49),(0x322e9,28,46),(0x2d972,28,48),(60416,29,46),(0x2fc38,29,48),(0x58f9b,29,54),(0x3caf2,31,48),(0x3738a,32,48),(0x273ca,32,51),(0x38637,33,46),(24883,34,38),(95497,34,52),(0x186d6,35,49),(0x103138,35,51),(7230,36,38),(0x13d91c,36,46),(0xcad67,36,48),(0x2fddef,36,55),(0xa81b6,37,54),(37097,38,53),(815,39,43),(3853,39,52),(10495,39,54),(49402,39,55),(8902,41,46),(54263,42,46),(0x9c7bb,44,44),(0x6038f,44,52),(0x56dff,45,45),(0xb5047,45,51),(0x53543,47,49),(0xe1374,47,53),(0x1c2281,47,55),(8814,49,52),(0x6525b,51,51),(0x1a99f,52,53),(0x13c2b4,53,54),(0x1d0b1,53,55),(0x29064,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(920,![7,-12,10,0,-13,-7,23,23,2,2,22,-40,2]),(730,![22,-12,-18,0,14,20,-6,14,-30,-35,25,12,40]),(958,![1,21,-39,0,5,-24,7,13,40,-8,23,13,-1]),(171,![23,-40,-22,0,11,5,15,7,-14,40,14,26,-32])]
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
theorem conclusion : AffineWireTree.Solves t904 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N904

namespace W113Vega13.C04.N905
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t905
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t905.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x307ab,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c020134020a020906]⟩,⟨2,0x1fd57,0x111011000211,[.raw 2 0x3575ff5 10 0x134020a020906012c02]⟩,⟨2,90301,0x111101010021,[.raw 2 0x355ddfd 24 0x329012702261e21661d0a1b141a0a160a12029813013602]⟩,⟨2,0x1c01b,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013202]⟩,⟨2,0x2e202,0x1001010101120,[.raw 2 0x1f7775f 25 0x13602090405360a35053305310530052e061d020f020d0f13]⟩,⟨2,0x213cc,0x1110010201110,[.raw 2 0x15f7f57 10 0x1330223040135020904]⟩,⟨2,46467,0x101101210001,[.raw 2 0x375ddfd 21 0x53605340a300a2f061d021802120a0f0136020a04]⟩,⟨2,94485,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t905.length) := [(3332,0,0),(7477,0,1),(8260,0,2),(8044,0,3),(8559,0,4),(8313,0,5),(8141,0,6),(7026,0,7),(8055,0,8),(8215,0,9),(7033,0,10),(9133,0,11),(8580,0,12),(0x3767d,0,54),(3663,1,1),(7780,1,2),(8026,1,3),(8786,1,4),(8225,1,5),(7904,1,6),(7873,1,7),(8519,1,8),(8336,1,9),(7788,1,10),(8260,1,11),(8343,1,12),(3869,2,2),(8062,2,3),(8343,2,4),(8092,2,5),(7764,2,6),(8573,2,7),(8395,2,8),(8266,2,9),(8456,2,10),(7543,2,11),(8115,2,12),(4027,3,3),(8044,3,4),(8058,3,5),(8034,3,6),(8054,3,7),(8033,3,8),(8068,3,9),(8053,3,10),(8034,3,11),(8058,3,12),(0xcf793,3,15),(24391,3,38),(0x21e102,3,47),(0x158692,3,49),(3904,4,4),(7516,4,5),(7954,4,6),(8047,4,7),(7862,4,8),(7292,4,9),(8182,4,10),(8014,4,11),(7777,4,12),(4056,5,5),(8315,5,6),(8224,5,7),(7809,5,8),(8135,5,9),(8279,5,10),(7908,5,11),(7798,5,12),(3985,6,6),(8451,6,7),(8033,6,8),(8572,6,9),(8328,6,10),(7602,6,11),(8181,6,12),(3325,7,7),(7724,7,8),(7835,7,9),(6865,7,10),(9405,7,11),(8140,7,12),(3898,8,8),(7577,8,9),(7791,8,10),(8296,8,11),(7988,8,12),(4028,9,9),(7976,9,10),(8258,9,11),(7673,9,12),(0x1823bd,9,54),(3489,10,10),(9200,10,11),(8291,10,12),(0x41e76,10,24),(21862,10,38),(0x19a31f,10,51),(0x56c86,10,52),(3316,11,11),(7943,11,12),(0x13ae0d,11,49),(3836,12,12),(0x29f6f,13,22),(62181,13,23),(36321,13,24),(0x281e2,13,44),(35650,13,45),(0x86a8f,13,46),(0x2d707,13,49),(0x7cdf6,13,51),(0x6f608,13,53),(96310,14,29),(0x4ba31,14,48),(0x931b0,14,49),(0x6a4e7,15,48),(0x540ba,18,46),(0x23379,18,48),(45522,18,54),(211,22,38),(0xa0cdd,22,48),(0x6fbdc,22,52),(0x5c6d6,22,54),(90556,23,48),(0x2965c,24,29),(74952,24,48),(0x1f509,24,49),(0xa8960,24,53),(0xb5a2c,24,54),(69696,29,31),(44192,29,45),(90434,29,46),(0x3ff8c,29,51),(0x43b8a,32,36),(0x24025,32,48),(0x760af,32,51),(40466,34,38),(0x23b17,34,46),(0x4dfb7,34,54),(0xc2ea1,35,45),(0x193442,35,47),(0x11837f,35,51),(13527,36,38),(52747,36,43),(3099,37,38),(20244,37,43),(57721,37,46),(0xa9574,37,52),(3635,38,47),(8579,38,48),(14777,38,53),(13857,39,52),(5362,43,47),(12226,43,53),(0xa75c1,44,54),(0xce913,46,46),(0x9305a,46,51),(0x898d5,46,52),(0x9abd8,46,53),(0x139035,46,54),(0x9a1e0,47,49),(0x7a414,48,49),(0x87b06,48,52),(0x280dbc,48,54),(23696,49,51),(11978,49,52),(0x199915,49,54),(0x49168,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(7674,![0,0,0,0,3,-2,0,1,1,-4,1,-1,1]),(614,![36,38,10,0,-29,-16,13,-16,-9,-40,-4,13,-38]),(2078,![12,-5,-11,0,-40,24,25,19,-16,39,19,-18,-12]),(2709,![29,-30,-14,0,13,2,31,-27,20,-8,-1,14,-40]),(137,![8,38,29,0,-40,-16,23,-18,-30,-30,-8,22,-18]),(653,![36,10,-12,0,-14,-4,-3,40,2,6,37,-39,-11]),(3507,![2,1,1,0,-3,1,-2,-1,0,4,-3,1,-4])]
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
theorem conclusion : AffineWireTree.Solves t905 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N905

namespace W113Vega13.C04.N907
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t907
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t907.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1ae5b90,0x1000100111200,[.raw 2 0x1fdf57f 36 0x12c02048d33048d30162b0127012601d21f141c141b141a01dc0e01dc0d07b60908cc19]⟩,⟨2,0xd03af8c,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c0237333730022b021f021e161d021a02182e0d5a0764036e17]⟩,⟨2,0xb3b3eb,0x111011020011,[.raw 2 0x3575ff5 27 0x37333730022b021f021e161d021a02182e0d5a0764036e17012c02]⟩,⟨2,0x13360143,0x1110010001112,[.raw 2 0x15f7f57 19 0x134020a330a24011d011b0118011401120a0f]⟩,⟨2,0x42e0dc,0x110110201110,[.raw 2 0x35d7f57 21 0x3730012b021e0c1d021a0a190c1032033c11012f02]⟩,⟨2,0x75023ca,0x1110110201110,[.raw 2 0x15d7f57 27 0x12a0329012703261e210a1f1e1a0a160a1201881002d415013302]⟩,⟨2,0xa2c94e,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x12f023730012b021e0c1d021a0a190c1032033c11]⟩,⟨2,0x3f2c14e,0x1101110002,[.raw 2 0x3f5d5ff 19 0xa330a24011d011b0118011401120a0f013402]⟩,⟨2,0xcd67a75,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t907.length) := [(0x42a65,0,0),(0x852bf,0,1),(0x8548c,0,2),(0x85150,0,3),(0x85535,0,4),(0x859a1,0,5),(0x857ac,0,6),(0x857a0,0,7),(0x85a9a,0,8),(0x85503,0,9),(0x85702,0,10),(0x85668,0,11),(0x852e3,0,12),(0x42b3e,1,1),(0x858d5,1,2),(0x858b9,1,3),(0x8548a,1,4),(0x8565f,1,5),(0x85657,1,6),(0x85760,1,7),(0x855d6,1,8),(0x856bc,1,9),(0x8555b,1,10),(0x854f3,1,11),(0x85874,1,12),(0x42dac,2,2),(0x85b6c,2,3),(0x8556f,2,4),(0x854e9,2,5),(0x853c1,2,6),(0x854a1,2,7),(0x85238,2,8),(0x8561a,2,9),(0x852e7,2,10),(0x854e8,2,11),(0x85b6b,2,12),(0x428fe,3,3),(0x85199,3,4),(0x85903,3,5),(0x85525,3,6),(0x85399,3,7),(0x859d9,3,8),(0x8543d,3,9),(0x1e05b977,3,10),(0x85526,3,11),(0x853bb,3,12),(0x2e5dbcb,3,38),(0x6555e1ae,3,45),(0xc6d0e492,3,48),(0xa130f191,3,52),(0x42ac8,4,4),(0x858e2,4,5),(0x8566f,4,6),(0x8555d,4,7),(0x85a90,4,8),(0x85493,4,9),(0x85656,4,10),(0x8570f,4,11),(0x85310,4,12),(0x429df,5,5),(0x85626,5,6),(0x85678,5,7),(0x852c8,5,8),(0x85677,5,9),(0x85609,5,10),(0x855fb,5,11),(0x8586d,5,12),(0x42b40,6,6),(0x8575b,6,7),(0x85691,6,8),(0x857ef,6,9),(0x858a6,6,10),(0x856f6,6,11),(0x85447,6,12),(0x428db,7,7),(0x855ee,7,8),(0x85906,7,9),(0x1399176c2,7,10),(0x85aea,7,11),(0x852c8,7,12),(0x36284049,7,20),(0x6e6100,7,46),(0x429a1,8,8),(0x85812,8,9),(0x85844,8,10),(0x85872,8,11),(0x8575c,8,12),(0x42a9e,9,9),(0x85716,9,10),(0x853a5,9,11),(0x8549a,9,12),(0x1dc10060,9,16),(0x42cbd,10,10),(0x864d48a4,10,11),(0x85258,10,12),(0x5200fb41,10,24),(0x1066c2f0,10,31),(0x44d8d486,10,48),(0x6ae63e9b,10,52),(0x42964,11,11),(0x85591,11,12),(0x2998778d,11,46),(0x42b4d,12,12),(0x6d88064,13,20),(0x1b946e5d,13,36),(0x187c6e8c,13,46),(0x453e27b,13,49),(0x3decf31,13,51),(0x123ecb6d,14,34),(0x4492ef7,14,36),(0x4c45ed50,14,49),(0xbe795d8,16,29),(0x1f0c0ef0,16,51),(0x6f7bca,18,34),(0x1b2ad477,20,35),(0xf0aa330,20,36),(0xc15ac5,20,43),(0xd3e3cc5,20,50),(0x9f9a91,24,39),(0xad38fec,24,45),(0x1c3c953,24,51),(0x2ea28eb,27,34),(0x20aac46,27,45),(0x3f66bdb,29,34),(0xca77c1,29,39),(0x17690a5,29,45),(0x12d8acd8,29,46),(0x1573fb24,29,51),(0x8c85c9c,31,45),(0xc3a4367,32,48),(0x3a5b8d6f,34,37),(0x1a191923,34,45),(0x4b71148,34,46),(0x7ad2c95,34,51),(0x6568702,35,48),(0x2a5200a,35,52),(0xb67a35,36,39),(0x185b6ac,36,43),(0xacc5abc3,36,48),(0x2100fdb4,36,51),(0x515c14a,37,43),(0x35a895f5,37,51),(0x32510de,38,48),(0x14e0cf,39,43),(0x181e35d,39,48),(0x2d1e6bb,39,52),(0x509cba4,43,45),(0x2ae663d,43,46),(0x29a8dc1,43,48),(0x7f56662,43,52),(0x39875172,45,49),(0x4dfbbf9,45,50),(0xfe4b0fc,45,51),(0x86afc632,46,48),(0x9ca53c1,48,49),(0x59742f0d,48,52),(0x101c82f6,49,51),(0xa468239,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(88809,![5,2,-7,-18,-8,-4,19,40,9,-22,7,-38,-7]),(63263,![4,-23,-6,9,10,5,-2,40,-12,-3,-2,-24,24]),(0x156a45,![5,-10,-10,-40,-17,24,8,40,3,-3,-1,-34,0]),(0x3acbb2,![0,8,-27,-19,1,-6,20,-12,26,13,26,15,-40]),(0x84623,![25,-30,-12,-35,40,27,-40,-31,23,-27,-23,17,3]),(89800,![40,-12,-28,17,11,1,-11,22,-29,16,19,13,0]),(0x26cc5,![8,21,-29,-40,5,2,-21,-26,25,18,2,30,23]),(0x4c884,![20,-6,-18,-12,7,8,-20,40,11,-8,16,-19,-2]),(0xae63c,![40,8,-23,39,31,-34,-2,-3,-37,13,12,13,20]),(0xfba49,![6,11,-4,-40,-7,16,-12,-17,12,2,-2,7,-11]),(0xd143d8,![1,0,0,-1,-1,2,0,2,-1,0,-1,-4,0]),(0xd47e2,![30,-18,-40,-13,16,-4,10,32,7,-1,30,2,-17])]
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
theorem conclusion : AffineWireTree.Solves t907 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N907

namespace W113Vega13.C04.N909
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t909
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t909.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3154b,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c0237333730022b021f021e161d021a02182e0d5a0764036e17]⟩,⟨2,86125,0x1000100111200,[.raw 2 0x1fdf57f 36 0x12c02048d33048d30162b01270126141f141c01d21b141a01dc0e01dc0d07b60308cc19]⟩,⟨2,77964,0x1110012001111,[.raw 2 0x15f7f55 12 0x12e020c0207020308013402]⟩,⟨2,45860,0x1110210001111,[.raw 2 0x15f7f55 8 0x135020704013402]⟩,⟨2,62847,0x1001102110000,[.raw 2 0x1f5f5ff 17 0x1340131012d01250209012e0207020306]⟩,⟨2,72513,0x1001102111000,[.raw 2 0x1f5f57f 17 0x1340131012c01250203020b012e020704]⟩,⟨2,27198,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13402012e020c0207020308]⟩,⟨2,27518,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013202]⟩,⟨2,0x35852,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013002]⟩,⟨2,57869,0x110110201100,[.raw 2 0x35d7f5f 28 0x1300201963102932f0b2b06290a20321c3c190a160a13321003c215]⟩,⟨2,7483,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x1963102932f0b2b06290a20321c3c190a160a13321003c215013002]⟩,⟨2,14094,0x1110010200111,[.raw 2 0x15f7fd5 14 0x12e0222020c0207080134020304]⟩,⟨2,78213,0x1110010201111,[.raw 2 0x15f7f55 10 0x1350223020706013402]⟩,⟨2,21038,0x1110110201110,[.raw 2 0x15d7f57 27 0x12a0329012703261e210a1f1e1a0a160a1201881002d415013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t909.length) := [(7688,0,0),(16337,0,1),(16208,0,2),(15297,0,3),(15199,0,4),(15574,0,5),(15051,0,6),(15273,0,7),(15228,0,8),(15302,0,9),(15340,0,10),(15294,0,11),(15488,0,12),(7363,1,1),(15012,1,2),(15334,1,3),(16601,1,4),(15511,1,5),(15185,1,6),(15377,1,7),(15190,1,8),(15442,1,9),(15497,1,10),(15535,1,11),(15588,1,12),(7388,2,2),(15376,2,3),(16173,2,4),(15312,2,5),(15578,2,6),(15495,2,7),(15531,2,8),(15833,2,9),(15690,2,10),(15609,2,11),(15246,2,12),(7839,3,3),(15296,3,4),(15640,3,5),(15632,3,6),(15683,3,7),(15660,3,8),(15622,3,9),(15661,3,10),(15682,3,11),(15684,3,12),(0x29eaf,3,28),(0x1a099,3,38),(7426,4,4),(15359,4,5),(15400,4,6),(15320,4,7),(15462,4,8),(15503,4,9),(15367,4,10),(15260,4,11),(15162,4,12),(8045,5,5),(14835,5,6),(15660,5,7),(15438,5,8),(15834,5,9),(15736,5,10),(15690,5,11),(16070,5,12),(8292,6,6),(15584,6,7),(15792,6,8),(15306,6,9),(15571,6,10),(15672,6,11),(15076,6,12),(7829,7,7),(15604,7,8),(15498,7,9),(0x158c45,7,10),(15588,7,11),(15693,7,12),(0x26723c,7,22),(0x3b121e,7,36),(7775,8,8),(15433,8,9),(15578,8,10),(15681,8,11),(15696,8,12),(7485,9,9),(15036,9,10),(15177,9,11),(15838,9,12),(7526,10,10),(0x9f126,10,11),(15622,10,12),(12732,10,23),(0x381ef,10,24),(15967,10,34),(43484,10,50),(7601,11,11),(15541,11,12),(7936,12,12),(0x87883,12,24),(0x1827a1,12,34),(7330,13,22),(60394,13,34),(16903,13,49),(55713,13,51),(0x22a98,13,53),(94746,14,49),(0x55036,15,49),(31278,15,51),(93427,16,24),(0x6e5c4,16,51),(26140,18,29),(0x1ae66,18,49),(30662,22,35),(58872,22,36),(21326,22,37),(2186,22,39),(0x2476f,22,46),(0x23ce0,22,49),(32401,23,34),(0x22ef6,23,49),(0x5f54e,24,35),(4171,24,39),(0xd2932,24,44),(0x6cb30,24,46),(0x2140d,24,49),(7655,29,29),(66057,29,31),(0xc672b,29,36),(5821,29,39),(0x79082,29,48),(53805,29,51),(86323,29,52),(0x2dc3a,30,48),(0x6fe80,31,36),(0x7e6ba,32,48),(40518,32,51),(0xfb7f5,34,36),(0xfc708,34,37),(0x1464e9,34,47),(0x2af818,34,53),(0x17ae68,35,53),(0x33dced,36,48),(31456,37,43),(0xb11a6,37,49),(6049,38,49),(3122,39,43),(13327,39,51),(19571,43,51),(18496,43,52),(57931,43,53),(44990,44,44),(0x335e2,44,53),(42557,45,45),(0x14e2e3,46,53),(0x52c33,47,49),(0x136628,48,48),(18341,48,52),(0x1588ec,49,53),(0x2746e,50,51),(0x3c65f,50,53),(0x2421d5,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(24795,![4,0,-2,0,3,-2,-1,4,2,-3,2,-3,-2]),(194,![2,40,-18,0,-40,11,3,7,32,23,-10,-23,-29]),(1210,![8,-9,-26,0,2,-9,2,5,4,40,37,30,-1]),(1272,![12,7,-5,0,1,30,-40,0,-8,9,-1,-4,23])]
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
theorem conclusion : AffineWireTree.Solves t909 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N909

namespace W113Vega13.C04.N911
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t911
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t911.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1a4d065af8b3f2d17e642a,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c021935143314314130012b0a1f121d021c0a1a260e5f15]⟩,⟨2,0x489ffab11a8907babb9c6c,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020a3505310f30052e021f061d041a080d1911]⟩,⟨2,0x94161a4d09084756eca0c,0x1001102111000,[.raw 2 0x1f5f57f 17 0x13402310130012c0125020b012e020704]⟩,⟨2,0x11bfdd802393341ccca354,0x1110111200,[.raw 2 0x3f5757f 27 0x1935143314314130012b0a1f121d021c0a1a26185f15012e020c04]⟩,⟨2,0x2bf44e7e75a6b284aec794,0x1102110000,[.raw 2 0x3f5f5ff 14 0x1340201310130012e020c02070a]⟩,⟨2,0xd2a1a7d11ff613175695e,0x1102111000,[.raw 2 0x3f5f57f 14 0x1340131013006012e020c020706]⟩,⟨2,0x3a3518c3d3de9ec6b5582,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x1963102932f0b2b06290a20321c3c190a160a13321003c215013002]⟩,⟨2,0x3544ce96dd0326733bac64,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013002]⟩,⟨2,0xcd56065feac3a23fbecc,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013202]⟩,⟨2,0xb4649758efa8129d693ec,0x110110201100,[.raw 2 0x35d7f5f 28 0x1300201963102932f0b2b06290a20321c3c190a160a13321003c215]⟩,⟨2,0x29acb79942057407c943e,0x1001100211001,[.raw 2 0x1f5fd7d 23 0x136023235322e012b01293223141e0a100a0f0a0e6413]⟩,⟨2,0x12af93d3026e808c51e658,0x1001001021011,[.raw 2 0x1f7df75 37 0x1310201fa3502933309c93005d52d0b2b0129641f01c81d0a1b641a01820f02a20d088119]⟩,⟨2,0x51426cde8888170e87888,0x101001210001,[.raw 2 0x377ddfd 23 0x133020b0405350531052e1424021604140210020f0f11]⟩,⟨2,0x1e8ca0c0fa766ccdb0821a,0x1110010201111,[.raw 2 0x15f7f55 16 0x1310130012e0222020c02070c013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t911.length) := [(0x1eeddc23bb01d86fe6a1e8,3,38),(0x532ab440a67715aa4dee,3,39),(0x483dd1e083bc3d56bfb24,9,39),(0x26c6f0a558a1721f8640d4,13,13),(0x19b18422e38231a01e11b8,13,22),(0x4ff1be7e79dabfd129d6a,13,39),(0x119cc64f61df60df647ba8,13,49),(0x9a74eefc1db0d6b175458,14,14),(0xeec234c76106ccb625a4c,14,22),(0x10aaf7eea4e52a57b61e0,14,43),(0xba924c6c69cf7179d788c,16,22),(0x644351b98fa7c5c96a1c,16,29),(0x143ebf9f9637405b5006fc,17,49),(0xa0cfc03ceed5fe7600c06,17,54),(0x9661a8660f25239090134,18,29),(0x77be9ae8657c92358d4e70,18,46),(0xff2e3b3217bd0cd8ba95a,18,49),(0xa284d9bd11102e1d0f110,20,22),(0x289da76f59929e6b806c04,20,31),(0x41587f43a83b7ae3e55db4,20,53),(0x1d1284839150bbd2396c8,22,24),(0x1964c2058aaa87348a5aa8,22,36),(0xded03fb1130be686cad6,22,39),(0x172a0220759152a9825c6,22,43),(0x3e72378e9fdbc03c21cc0,23,51),(0x3b1e628f06bf59f8fb4dd0,23,53),(0x30448aaec947431774a5b8,24,35),(0xa91fd0e61811403476067e,24,44),(0x64f5be181d050291059fb0,24,46),(0x3fc1fed678dd52b59e10c6,24,51),(0x11b254a755555fc996a2ba,25,54),(0xda8ba217f5573ed8b8617a,26,54),(0x4923c08033c4fa8b6d1074,27,46),(0x26c2ee117a6979166567b8,27,53),(0xad83ed38bf0a0d55dec3c,28,29),(0x996be3828dcc9de3bc57f4,28,36),(0x11e5cb2103614ef7f21000,29,31),(0x6d483324aac91687c0b74,29,32),(0x8269bfaee352a7d9831b2c,29,35),(0x739ab3af54bffa773ef718,29,36),(0x17f49513898ebfab55aea,29,39),(0xe5c8453236bdea1a7502,29,49),(0x258898582435502969958,29,53),(0x75811c393e67c1cafb8262,30,48),(0x21ae8375dded44892b04,31,31),(0x15c4540dcd4b9f23c1cfc8c,31,36),(0x5ccb12189e8653641dc3cc,31,53),(0x8553e80103bafae2f1aaa0,32,48),(0x223b5b77ffd771b43bffa,32,52),(0x770088572b9556e7761334,32,54),(0x15aec51dfd8768cb0590,34,39),(0x49ecba27fb461272ad7a8,34,42),(0x26ba8e016181ce4a647852,36,43),(0xc771abcd8fb5693782db9,38,44),(0x2947f67d37373fb49c0d,38,48),(0x20aff693c6cb5e18b3fe3,38,51),(0x64730a2fc19b2602b8434,38,53),(0x2738429cc6f3033185dbd,38,54),(0x1b729990eb0788e597ab0,39,43),(0x2c73cd00d270aae421a1c,39,48),(0x72d1b25d255d94f63afcc,39,50),(0x43408df62db3f8261a745,39,51),(0xad2040550bbccfa2cdd64,39,53),(0xf5b5b4f29fed741698c63,39,54),(0x54f79f1e8a1e513822619,41,48),(0x248976e84b5e53c03834a,41,51),(0x79077d0ba8afdb6e845cf,41,53),(0x1a20e81d2c7912681a764b,41,54),(0x19b01d4d48987dd1048f,43,43),(0x32ec3fd4364b330cfd3e7,43,45),(0x625bc8676f95b1dfb7aeb,43,46),(0x11b409fe59e033344ddb8f,43,47),(0x4ae4570d41086ac87da6d,43,54),(0x20952f6db7e2feb0d826b9,45,45),(0x215645bbaf0fc28b86d3c5,45,51),(0x13ea06c5a5325dd4ec1c37,49,49),(0x84434e632f42120c5b67bb,51,52),(0x1028ac6c6053c63c83531ca,52,53)]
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
theorem conclusion : AffineWireTree.Solves t911 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N911

namespace W113Vega13.C04.N914
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t914
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t914.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xcccd0df07890c6aaf0655fd2,0x201101011001,[.raw 2 0x3f5dd7d 10 0x1380201360222020c06]⟩,⟨2,0x227a796c3d941a738c9e7532,0x1001102110000,[.raw 2 0x1f5f5ff 19 0x1340131012d01250209013601310130020008]⟩,⟨2,0x577591ad12d92faf79d91ca,0x1001102111000,[.raw 2 0x1f5f57f 17 0x13402310130012c0125020b0136020004]⟩,⟨2,0x86adeadc85a53c51549efada,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c021938373619331930012b0c1c161b0c1a0a16160e0a0d018717]⟩,⟨2,0x7a711038947c3db4fb502e26,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c0205360535053305310f30021f061d041a080d1913]⟩,⟨2,0x4092de89aa1293fb30ea4b1c,0x1102110000,[.raw 2 0x3f5f5ff 14 0x13402013601310130020c02000a]⟩,⟨2,0x896889a7cd46af5a2a5fc7e,0x1101210000,[.raw 2 0x3f5ddff 16 0x134020136013101300222020c02000c]⟩,⟨2,0x5f57fafd8149eaad4104c3c,0x101001021011,[.raw 2 0x377df75 27 0x138013601310222080a37053605330530142d041f0216040d0f11]⟩,⟨2,0x68b696f15a82b349e6cb990,0x1110111200,[.raw 2 0x3f5757f 29 0xa380a370f350a331930012b061f061d021c061a12183717012e020c04]⟩,⟨2,0x7315aef317ccdfc24fedc32,0x1001110110200,[.raw 2 0x1f575ff 35 0x193501e13302ac2d092b0a2a092932226e1b039a185a0f6e0d089a1701310130012e06]⟩,⟨2,0x1eb812be2fc9c58f0702dda,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813012e02]⟩,⟨2,0x2431671b31eaa7408c9bef2,0x1001112111000,[.raw 2 0x1f5757f 33 0x2de3503903102290727102602de24141e461d5a1801e617018c1007cf17012e02]⟩,⟨2,0x45bc3e119e784c7bebe68496,0x111001021011,[.raw 2 0x357df75 16 0x138013601310222020a0a012d020704]⟩,⟨2,0x4dd10c0deea284d6a2b05cf8,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x1963102932f0b2b06290a20321c3c190a160a13321003c215013002]⟩,⟨2,0x3a1eba7fe7c65ef59a990c48,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013202]⟩,⟨2,0x62f45888203a4c4cc4f80bf2,0x110110201100,[.raw 2 0x35d7f5f 28 0x1300201963102932f0b2b06290a20321c3c190a160a13321003c215]⟩,⟨2,0x1514e62028932da4dbd5cb24,0x110100120100,[.raw 2 0x35df7df 16 0x1380136012d0222020a0a0131020704]⟩,⟨2,0xbbf5a773224b66cd3e0475c,0x100110120100,[.raw 2 0x37d77df 16 0x1380136012d022202070a0131020a04]⟩,⟨2,0xb82d4e367ca3e1c992238c,0x1001210001,[.raw 2 0x3f7ddfd 27 0x13302012a0329012703261e210a1f1e1a0a160a1201881002d415]⟩,⟨2,0x22ed66bd1d70239b92ca2a66,0x101001210001,[.raw 2 0x377ddfd 27 0x133020b0405370a360531052c2824022002190616061404102315]⟩,⟨2,0xcd119e4d4c6f324d4d4913a,0x110112001110,[.raw 2 0x35d7f57 39 0x1af3801af3704d836019634029331192c012b0627322002a21f321d641801aa1008811b012f02]⟩,⟨2,0x264331825b3d041369e9e45a,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1360222020c06012802]⟩,⟨2,0x15c86b0030025e4889f33bd4,0x1002110001,[.raw 2 0x3f7f5fd 28 0x133021938193732364b314b2d032702263c1f1e10140d640c01af17]⟩,⟨2,0x23a3a0e90d535e3ff68a6178,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x19e1992f7a213d9f1ba9e0a,0x1100101010200,[.raw 2 0x17dddff 31 0x1380136012d020c081935143314314130012b0a1f121d021c0a1a26165f15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t914.length) := [(0x57bf033e1e14602b83f54a30,13,22),(0x551658f163d144af72ac872,13,39),(0x13847b9aa4d318e8bfbaef14a,13,49),(0x5457be0abc9038489c8f2800,14,14),(0x136a569b9e9f45e1354d0c42,14,50),(0x5ae14d4d4553e56948280c38,15,15),(0x2ff3deb0bd333c5fbd2f04c,15,16),(0x77e89c11df558eb0ffe6812e,15,44),(0xa0735fa5e173f1befaadf81c,16,16),(0x1ecfc43e8e18321cbd45a878,16,31),(0x1590a8a5b6bb1285bb1b95996,17,45),(0x4dab4f23bc69913db6a8446a,18,45),(0x21fb03221ed3ecded721a200,18,47),(0x89990d6a3f8d8e8876d97782,19,49),(0xa8f9e9f01fc046b9c0abfe3c,19,51),(0xddaaef6f1ae83a0acf0cae0,20,22),(0x74a64559723bc1a05f775e24,20,53),(0x7b729da009d0791e07214630,22,24),(0x2c29e2a7c457e39c448bde48,22,25),(0x2d6ce93f8de5326ffd7cc4c,22,39),(0x30f26ca84c56f1e0d809494,22,41),(0xe8ac5477f6ca3de364aea9e,22,43),(0x1f59c5b59a425c6c9b02acd0,23,29),(0x3b302f0a24731035ca35c4,23,43),(0xe9fe480f8cec670f865134fa,23,51),(0xf0c054938c17288aa2ac3acc,23,53),(0xd347d3e25ea692d3dab5690,24,32),(0x133e0165f48244445d51a152,24,39),(0x45304c151a27523fac77f50,24,46),(0x23bcb8fc004c368775c5583ba,24,51),(0x1a66ac85fc450b04b54c95974,26,45),(0x32a34f43e39d2b29e57dcf52,26,49),(0x25b1e05da437db921d4d1b8e,27,53),(0x5662b02040082cfc98803b60,28,29),(0xe7ae6b143c330c8db130acc,29,29),(0x369ee94f2911edb0bed7bcc,29,30),(0x3ac5b669e403a2e1d12584ac,29,32),(0xc17dddf1c4faa83ac6565c2,29,39),(0x29bd9057db3c0091ede2e792,30,55),(0x22b9d9c5168616ee174f612,31,41),(0x1338772e9f81fc7902a4954,31,43),(0x9f3b9e9c70cc16ba68de74d4,31,45),(0x648eda025e2afc4d4d6438,31,54),(0x11e7fbe2e46a5009f7a28a1e,32,44),(0x1cb04850d38382aa5605d68e,32,48),(0x33019d263f3d204f1437fd14,32,56),(0x5bc7d887199cc29e031ff94e,36,38),(0x967e34b9b622cd472b223686,36,41),(0xce422ff4db23a2b5eaab5848,36,43),(0x904f60020529b8132980623,38,48),(0xbd89172c684537efe624946,38,56),(0x202726a80816c20cde0457a,39,43),(0xb16204ff5a587f38b76f74a,39,53),(0x355d9b2687928cad490f2a2,39,56),(0x1447e59b100e1b1346c3ea5a,41,49),(0x20cfbd5c7b4b0102bdb149b4,41,51),(0xd19cf5f6ea04daaa20a2c48,41,53),(0x95301f49526d5cca95f333,42,43),(0x3f8bafc1c083f1f1812ecc4c,42,46),(0x2b05f5610f18d7537538b004,42,51),(0xf44ba224e14b780dec8cee6,42,53),(0x2279508bab2342ef23f304bc,43,49),(0x282d93f71e1a86644884eac6,43,51),(0x124880411ec449e9e7e68d7b,43,52),(0x241a5c889ea9ac35429e7912,43,56),(0x15e00beb48977066c71fe1e03,50,50),(0x1bda328974e6375f9648c5f8,52,53)]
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
theorem conclusion : AffineWireTree.Solves t914 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N914

namespace W113Vega13.C04.N916
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t916
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t916.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2314004f36f463fdc,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c021935143314314130012b0a1f121d021c0a1a260e5f15]⟩,⟨2,0x267fedb0cf2dc247c,0x2010110101100,[.raw 2 0x3dd775f 6 0x13902013202]⟩,⟨2,0x133cba82d25a424a8,0x1001102110000,[.raw 2 0x1f5f5ff 19 0x1340131012d0125020901310130012e020708]⟩,⟨2,0x19b743e1ad09464f6,0x1001102111000,[.raw 2 0x1f5f57f 17 0x13402310130012c0125020b012e020704]⟩,⟨2,0x1b6c6b6db3d0fa714,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013202]⟩,⟨2,0x7b1e91ba83a1ce0a,0x110012001111,[.raw 2 0x35f7f55 19 0x1310130012e02070801340131012d01250209]⟩,⟨2,0x641d9e8e24ec6b204,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013902]⟩,⟨2,0x1742b74e1042b4b9e,0x1001102110001,[.raw 2 0x1f5f5fd 29 0x5390531192f0f2d0a2c012a05280a1d0a1702123c1501360131013006]⟩,⟨2,0x4e82f5a379d42a3da,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c020904012e020704]⟩,⟨2,0x14e7b018384f829bc,0x1010010201110,[.raw 2 0x1df7f57 27 0x13801310130060f330a320f300a24021d021b0218021302121413]⟩,⟨2,0x2d04a9064aaf3a1d4,0x1110010201110,[.raw 2 0x15f7f57 27 0x1380132013102300805340f331424021d021b0218021602121411]⟩,⟨2,0x20c45dd435ac248ae,0x110112000110,[.raw 2 0x35d7fd7 29 0x1af36322d022903276424281f1e1d0a1b1e1801fa1301310130012f06]⟩,⟨2,0xb543688436a5c912,0x111011000211,[.raw 2 0x3575ff5 25 0x1935143314314130012b0a1f121d021c0a1a260e5f15012c02]⟩,⟨2,0xd82d836253f75d78,0x111001000211,[.raw 2 0x357dff5 10 0x12e020904012c020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t916.length) := [(0x9ef4b9b25710bde04,3,29),(0x9e781346a31f98ac,3,38),(0xd8a43b20c8222f2ec,3,57),(0x1552751b86fcc22c4,7,14),(0x120d217b4db174b124,7,57),(0xcc1354abfd1f1c6ae,9,53),(0x353f718e7c67fdcde,9,54),(0x1ab1c54e77b355856,13,57),(0x1e56cacd20ee13800,14,34),(0x89a959e61afd3bb10,14,49),(0x3cebe75cf5dfe4ad0,15,24),(0x1aeeda4c18ac1fa352,15,48),(0x1471bf8cc7f72decae,15,49),(0x890e0f6495acb92ec,15,50),(0x1e45938a0ffd57b834,16,34),(0x12c1f64ea448f4fbb8,16,46),(0xba419f73fa48445be,16,49),(0x20e47c74d7a96ef64,18,29),(0x6c73a85fdb281b648,18,34),(0xabb670b6abf8a58c,18,43),(0xbadcc3161ddb3f86c,18,48),(0x11264bd89419a2717e,18,49),(0xff17ff4cc24c66c20,18,50),(0x13f4475b5da14f5520,18,51),(0x3d7a69d999c051167,18,53),(0x2b8f1bb64625ac06,20,43),(0x423dbbbfa4ff9bb7d,20,53),(0x1fda8447dd9b3d754,20,54),(0x163490d83b998fa10,23,34),(0x6534c57af42ffd784,23,48),(0x2b292f43be2b7d766,24,28),(0x10738598ccaf5b0112,24,34),(0x287f60adadd844b06,24,36),(0xcebd0a89f3796d3c5,24,44),(0x159bb9df7ac4580,24,46),(0x485a2e1a819d1ac7,24,47),(0x8eccff04c0346e213,24,49),(0xf946d7ea965654a34,24,51),(0xd60f0a8b901cd5d90,24,56),(0xe5c3095199536a19e,24,57),(0x5d7a194f4e4ee6b8,27,43),(0x228aed37d0461c8ac,27,51),(0x53e6c703a262e9269,27,53),(0xe14ca00ce5430236,27,54),(0x23ac5b4f3b20b6320,28,36),(0x179a0e5e1069a8e2a,28,50),(0x43288e1efcac399a,29,38),(0xeed31ea66e01ac80e,29,44),(0x10231a9ba17301efc0,29,48),(0x200078629b0d7aec9,29,53),(0x2bbdfe2344345c8ae,29,57),(0x2e206bd6a504c6c54,31,31),(0x3c354215b443d418c,31,46),(0xebe1699741137cff6,31,48),(0x1bc6bfc604be0dc98,31,57),(0xe3c36c40e655063c,33,36),(0x1a415ace56e0ff5094,34,37),(0x5626e7a8f7aeb04696,34,57),(0x13622b15ed5b0e16dc,36,44),(0x694cee3a9905176ba,36,48),(0xaa76ed51bca20d290,36,51),(0x6a1736f639cbaa9f,38,48),(0x3ca4043976e0bf68,41,48),(0x12778dc19ee98a21c,43,50),(0x2910df3f98425586ff,45,48),(0x16f945e37c63975e1e,46,50),(0x18451b0b74431804bc,49,55),(0x13421ad77ed6024ebd,49,57),(0xc8cdc229e11ab47d9,50,50),(0x1dd2849a10ffaff84c,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2d423430bee4c5194,![4,-2,-2,0,0,0,2,-2,3,-1,2,-2,-4]),(0x37ad4bf71f3493c94,![2,2,2,-1,-3,-1,-1,2,-2,3,4,-3,-2]),(0x1c509f3d1f0731884,![0,2,0,0,-3,2,2,0,0,0,-4,0,-3]),(0x2cc860634b96dd794,![1,0,0,3,0,0,0,0,-1,0,0,4,0])]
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
theorem conclusion : AffineWireTree.Solves t916 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N916

namespace W113Vega13.C04.N917
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t917
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t917.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xf3eefb91234490,0x1000100111200,[.raw 2 0x1fdf57f 19 0x12c020539053505300221021b0216040e0f0f]⟩,⟨2,0x1d4b45b6bbfd8c,0x1000110121100,[.raw 2 0x1fd775f 12 0x12c02070401390137012e06]⟩,⟨2,0x4778df5cbaf4d4,0x1001102110000,[.raw 2 0x1f5f5ff 19 0x1340131012d0125020901310130012e020708]⟩,⟨2,0x61791bebe86f2a,0x101001010021,[.raw 2 0x377ddfd 27 0x13902143805370531052c05280a240221041f0217061406102817]⟩,⟨2,0x529b034c8e1988,0x101101010021,[.raw 2 0x375ddfd 23 0xa390a24011d011b0118011401120a0f01380131013006]⟩,⟨2,0x775488fcf821b8,0x101101210001,[.raw 2 0x375ddfd 33 0x28393c333730192d0129061f061d0c1b061808131612020f731901380131013006]⟩,⟨2,0x57692876bb3894,0x1102111000,[.raw 2 0x3f5f57f 14 0x1340131013006012e020c020706]⟩,⟨2,0x1d4fdf6e4a29c,0x110012000111,[.raw 2 0x35f7fd5 17 0x12e020704013402310130012c0125020b]⟩,⟨2,0x2646b0f347c63e,0x110012001111,[.raw 2 0x35f7f55 19 0x1310130012e02070801340131012d01250209]⟩,⟨2,0x101da5678e1bc86,0x111001020011,[.raw 2 0x357dff5 12 0x1390137012e06012c020704]⟩,⟨2,0x98587b59c3194a,0x1010110101120,[.raw 2 0x1dd775f 27 0x143805370531052c05280a240221041f0217061406102817013902]⟩,⟨2,0x6475dbc3f6252a,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c020904012e020704]⟩,⟨2,0x3167336071d982,0x1210110101100,[.raw 2 0x1dd775f 8 0x130020c04013902]⟩,⟨2,0x57e6eed8629352,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013202]⟩,⟨2,0x2a8a70e858631c,0x110110200110,[.raw 2 0x35d7fd7 15 0x1930012b0129190701310130012f06]⟩,⟨2,0x1d13d20b0ed7c6,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1380132013006012802]⟩,⟨2,0xc015099196be9a,0x110112000110,[.raw 2 0x35d7fd7 29 0x1af36322d022903276424281f1e1d0a1b1e1801fa1301310130012f06]⟩,⟨2,0x9e4c8da2234b5e,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x1c34fbe35ef966,0x1010010200110,[.raw 2 0x1df7fd7 28 0x13802463919354630012b2d28141f1e1c0a1a0a180a13301201d717]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t917.length) := [(0xa6034283525f6,3,38),(0x225131f9131e90,12,43),(0x49673181c3b134,13,22),(0x18140b66e94a9e8,13,49),(0x119d8d321eb350,14,31),(0xc486749f56951e,14,46),(0xfc6b6f5be7ca10,14,54),(0x4847b29c75a570,15,24),(0x24520adc17ef97e,15,48),(0x12ebe3193a1a880,15,49),(0x2d96a9ae98909ca,15,50),(0x5973878ea1dd68,16,16),(0x927664ec822c1c,16,18),(0x1b9094a2ff6c6c,16,22),(0xf301e3f0954880,16,44),(0x41b6f1a369aa48c,16,46),(0xd83620e8fc43c0,16,48),(0x2455f741eb16e88,17,36),(0x58d9693329f048,18,18),(0xde91b7095cb404,18,35),(0x784924bb4fb7fc,18,36),(0x3334a8969b210f6,18,44),(0x2310a799d4d2106,18,46),(0x1638248269c09b4,18,49),(0x2d75df87a1800ec,18,51),(0x10d73de2a5c9b50,18,53),(0xc3139b8b3707f0,20,22),(0x14970ce3504028,20,39),(0xd21a03a5ff7b0,20,43),(0x2cbf954ab678a14,20,48),(0x22a3856d2cddaf6,20,51),(0x1374e146b0e7a4e,20,53),(0x10ec5b7c72f24d0,21,57),(0x6d02c52952080,22,22),(0x11086ece74d140,22,37),(0x1bee39c5e7b168e,22,49),(0x29efa33de1e4db4,23,48),(0x3bf8eafa8beb24,24,24),(0xd840957f2be18,24,43),(0x304fc3b45ee0654,24,44),(0x1d3b562595d1290,24,48),(0xeb63008d72f8d0,24,54),(0x21119f9ceb757a6,27,46),(0x1cb0e3221d09822,27,51),(0x31f6517582f078c,28,36),(0x6524aa052f52e0,28,49),(0xf6dc6ec2505538,29,29),(0xae5ef7a686ced4,29,32),(0x672f040ed7efe,29,43),(0x1190101ef832e6a,29,44),(0xe8b941759cfc62,29,46),(0x3027a3ea8cac298,29,49),(0x5f28b2c4f093cc,31,31),(0x18140b66e94a9e8,31,46),(0x16e518a53cdb920,32,36),(0x428427c8d58c2c6,33,48),(0x1093140e51f2d2,36,38),(0x155186d93450cd0,36,46),(0x1063f2f3d8c797,38,49),(0x15684453407929,39,49),(0x5301a141a92fb,39,57),(0x3764b535b7833c,41,48),(0x4a783d6bbf101,42,57),(0xc5cc96a1d1eb6,43,50),(0x4c31a2ac95a6222,44,57),(0x13eb6eba3fc2f8a,45,57),(0x1aef0b587cabb7d,46,50),(0x3091c2e994286a6,49,49),(0x2c006d5bc349481,50,50)]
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
theorem conclusion : AffineWireTree.Solves t917 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N917

namespace W113Vega13.C04.N919
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t919
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t919.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x322f40dec69b9d9ad0,0x111101021001,[.raw 2 0x355df7d 14 0x1380201360131012d022202070a]⟩,⟨2,0x26d21b3c9bbd2e3a0c,0x111102011001,[.raw 2 0x355fd7d 31 0x1380228372d362d3519310a2f232d01273c240419081710160e10280c4b1b]⟩,⟨2,0x5bc1c25c10519ae258,0x111001021011,[.raw 2 0x357df75 14 0x13801360131022208012d020704]⟩,⟨2,0x286da7d5e03467319e,0x1001102110000,[.raw 2 0x1f5f5ff 30 0x1340131012d012502090537053605330a310a30041f0216020f020d0f13]⟩,⟨2,0x2beec7b3ab88a9d0c0,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12c02193819371e3619351930012b0c1c161b0c1a0a16160e0a0d018719]⟩,⟨2,0x78dd723d25f627e15c,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c0205370f35053114300221021f081d041a02160c0d2315]⟩,⟨2,0xe53ac7a6ba3735716,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1360222020c06012802]⟩,⟨2,0x3cb02c877b19b9cec4,0x1110010201110,[.raw 2 0x15f7f57 39 0x136013101300222020c0a05380a370f3446330530012a0f285024101d0e18041706160212691b]⟩,⟨2,0x1a0d763598f0f134a0,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013002]⟩,⟨2,0x8dc00d386da3ccdb1c,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013202]⟩,⟨2,0x2f1bebfe0fcc634672,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x1963102932f0b2b06290a20321c3c190a160a13321003c215013002]⟩,⟨2,0xc24e850318ab857ca,0x110012000111,[.raw 2 0x35f7fd5 30 0x537053605330530052d041f0216040d0f11013402310130012c0125020b]⟩,⟨2,0x834406ca02910557e,0x1110012000111,[.raw 2 0x15f7fd5 29 0x5370536052f0a24021f0216020f020e020d0a0c0f1501340131013006]⟩,⟨2,0x2df009810d6deecc30,0x101001210001,[.raw 2 0x377ddfd 31 0x133020b040a3605350a31052c3c240220021908160a140610020f0a0a3219]⟩,⟨2,0x2edabd722bcd08c92e,0x1110001000211,[.raw 2 0x15fdff5 29 0x12e020c04053819350f330f313c30012b0528081f101d0a1a22185a17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t919.length) := [(0x3f03d1d46bda2ff0b0,10,29),(0x1680f7c7e6ad4dc0b4c,12,13),(0x23f4c0e91d0417712a,12,43),(0x10b3d6e17e313d5850c,13,36),(0x7fcbe9075354796efc,13,56),(0x342b8aeaf03e0b3c50,14,14),(0x55c0f8dec931183858,14,22),(0xf51a8cb7566aca5d0e,14,49),(0x17fdf7c75e35e2cea7c,15,48),(0x85fd883857261b2f80,15,49),(0x13f61c46a0d1464c34,16,16),(0x1528a32faa4a36fe66,16,49),(0xf680233b1f59c817ae,18,44),(0x168bda189b8c1d57524,18,45),(0x2cc78566fec704779c,18,49),(0x67474891a0694efc54,19,55),(0x32905c61744b5799d8,20,20),(0xb55b05d3e9bd19460,20,43),(0x3a50a3d21d9d3ae24,20,52),(0x8abeb6b4bbdfe3667e,20,53),(0xa88b8ce92006aaed0,20,54),(0xb261ceb6e42f7720b0,21,36),(0x61c54a2f26574007e0,22,23),(0x687dd36d4fbe7f58e8,22,24),(0xcb424df3b96f1fec8,22,36),(0x4964848b6cdd311d54,22,37),(0x5d205689a4c4f102a,22,39),(0x3bc005d4772d477c6,22,41),(0x2c1960b91a7c6a690,22,42),(0x7a44b408f259c90654,22,45),(0x1581f0fbe36dbd0acc,22,53),(0xb68bfde86f95967430,23,45),(0x7feb040eec5e97e082,23,51),(0x1401808589f4ae246e2,23,53),(0xd82c85ccb34a380a4,24,24),(0x60809422520cade8e,24,39),(0x218760444c5630d2c,24,43),(0x6782fd8f22378d78c4,24,44),(0x21d74f2ab4edb89ded6,24,45),(0xf6df8fb0d5c656ed76,24,53),(0x7a65b98b16168dca56,24,54),(0xe809964c5de5650a00,25,34),(0x6aaab8b9ffc1e3d214,25,55),(0x33df9566050f502364,26,55),(0x1e2141e3d764174df78,27,36),(0x291f2e581f37586e1e,27,45),(0x183a7c4efca25278578,27,51),(0x50199eacdd14a5586,27,52),(0xe9865f3b80a9f5da18,28,36),(0xca05233226e4616c5c,29,36),(0x200e42c41d2c645306,29,37),(0x109cb74a10938ad5c0,29,39),(0x46d351589726a9951c,29,46),(0x2513715e006f65bf5e,29,47),(0xfe3f4ec4f8849be618,29,49),(0x5bc2524fb07167a4a8,29,52),(0x806c1fa7fad76d2b4,30,36),(0xc12ebaf5f0823b9106,30,48),(0x96fd21cf64823f6f94,31,48),(0x22118a4d050ae0307a,31,56),(0x2c5ad99cd62d9d1eac,36,38),(0x7e0d04d4a5aa06a04,36,39),(0x1868c0a45337fd5118,36,41),(0x21642f98174967c25a,36,43),(0x849da61a0495c5220,37,43),(0x24942ca93440257b7f,37,51),(0x2590677dbf45ca0d691,37,53),(0x2c854dfd48a735a9e8,38,55),(0x13f2884f96b7651e91,41,55),(0x1a23d59016e4e2870b,42,55),(0x247e5e3578acb6dec8,43,55),(0x26c8aa1b007abaa9e9,45,49),(0x27224bfee847cd5e8a3,45,55),(0x1483b5d218fe62bd710,49,50),(0x139f65405064781f083,51,55),(0x1093365ce32fd153f5,56,56)]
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
theorem conclusion : AffineWireTree.Solves t919 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N919

namespace W113Vega13.C04.N920
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t920
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t920.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x3ad0dbabd7d9fc96096,0x101101010021,[.raw 2 0x375ddfd 27 0x538053705310530061d021802170a0b0a11013801310130020a08]⟩,⟨2,0x8a670cb8a5fefbd05a,0x1001102110000,[.raw 2 0x1f5f5ff 30 0x1340131012d012502090537053605330a310a30041f0216020f020d0f13]⟩,⟨2,0x4c7b72aebe247153510,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c0205370f35053114300221021f081d041a02160c0d2315]⟩,⟨2,0x243a24127fb4f4444fe,0x101101210001,[.raw 2 0x375ddfd 27 0x1937053305300129021d081c0a1802121e11013801310130020a08]⟩,⟨2,0x3318e645ba174b683dc,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c02143714351430012b081f061d0a1c021b08180816100e0a0d4119]⟩,⟨2,0x109e03604b0170c930a,0x1102111000,[.raw 2 0x3f5f57f 25 0x13401310130060538052f052e041f020f020e020d0a0c0f11]⟩,⟨2,0x1effde8feefcb6f3262,0x1110010200110,[.raw 2 0x15f7fd7 10 0x138020b020a06012802]⟩,⟨2,0x121901472faff6cf316,0x1001010101120,[.raw 2 0x1f7775f 31 0x13801310130020908053605330a310530052e1e240a22061d020f020d1415]⟩,⟨2,0x135bb958aeb7cff01ca,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013202]⟩,⟨2,0x3b31af330ee10d13c8,0x110110201100,[.raw 2 0x35d7f5f 28 0x1300201963102932f0b2b06290a20321c3c190a160a13321003c215]⟩,⟨2,0x149062970277ffb3020,0x100110120100,[.raw 2 0x37d77df 25 0xa37053505300a240a22021d0418020f020d0a130131020a04]⟩,⟨2,0xf7d1d304733140bd7a,0x110110102100,[.raw 2 0x35d77df 6 0x13002013102]⟩,⟨2,0x1b7bbda7f5939837ee2,0x111001000211,[.raw 2 0x357dff5 21 0x12e0209040538053305310a24021f0418040f0f0f]⟩,⟨2,0x1f0e64e792c16f9e966,0x1110111200,[.raw 2 0x3f5757f 27 0x1935143314314130012b0a1f121d021c0a1a26185f15012e020c04]⟩,⟨2,0x167e8b870c906c02e44,0x110012000111,[.raw 2 0x35f7fd5 30 0x537053605330530052d041f0216040d0f11013402310130012c0125020b]⟩,⟨2,0x7b662c2a2cec6a2272,0x110012001111,[.raw 2 0x35f7f55 30 0x537053605330a310a30041f0216020f020d0f1301340131012d01250209]⟩,⟨2,0x4393058925d858be8,0x1110012000111,[.raw 2 0x15f7fd5 25 0x538052f052e041f020f020e020d0a0c0f1101340131013006]⟩,⟨2,0x1a4094f7e68d80f7fe,0x100110201110,[.raw 2 0x37d7f57 23 0xf3805370f311930061d021802170a0b0a11012f020a04]⟩,⟨2,0xe60dc8567d9f698e46,0x110112000110,[.raw 2 0x35d7fd7 29 0x1af36322d022903276424281f1e1d0a1b1e1801fa1301310130012f06]⟩,⟨2,0x9737fdefb75af386d4,0x110112001110,[.raw 2 0x35d7f57 32 0x1fa36643401fa3101963001270426322401821f321d3218501003db17012f02]⟩,⟨2,0x64b459d4cc92db161c,0x110010200110,[.raw 2 0x35f7fd7 23 0x1360222040531052f052d021f021c0217021402120f11]⟩,⟨2,0xcaec81fe4a3b6002f8,0x110010201110,[.raw 2 0x35f7f57 27 0x136013101300222080f2f052d0a24021d021b0217021402121411]⟩,⟨2,0x2f2969df194edeb3136,0x1000010101120,[.raw 2 0x1ff775f 28 0x13801310130060329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x873723c94e3416a944,0x1010010200110,[.raw 2 0x1df7fd7 30 0x138020a0414372d3514315530012b14280a1f1a1d0a1c121a3612019b17]⟩,⟨2,0xe37510c24906cfb978,0x1010010100120,[.raw 2 0x1df77df 23 0x138020a04053805370f310f30061d021802170a0b0a11]⟩,⟨2,0x22dc62759b036386cb2,0x1001210011,[.raw 2 0x3f7ddf5 23 0x28331431012b2822081e081d021c0a1941110130020c04]⟩,⟨2,0x8d90718d616ea289b4,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x1963102932f0b2b06290a20321c3c190a160a13321003c215013002]⟩,⟨2,0x3952d8a6286dce55a4,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013002]⟩,⟨2,0x28aace9d4f4eb982fa,0x1011001021011,[.raw 2 0x1d7df75 25 0x131020a040a37053505300a240a22021d0418020f020d0a13]⟩,⟨2,0x26d209183fe844d53fa,0x1110001000211,[.raw 2 0x15fdff5 27 0x12e020c041935143314314130012b0a1f121d021c0a1a26185f15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t920.length) := [(0x37683232cc166fe6144,0,13),(0x15b6df29c7d836af5b8,10,27),(0xf170ea3152990aca2a,12,43),(0x1a7ed219ac84d3f4d38,13,13),(0x2f9d9683aa55b1cd08,13,36),(0x2f545f2abbe01cac466,13,49),(0x38f2f555559cf3b840,14,22),(0x4766b65996572cb9064,14,49),(0x1d231e2169c8789ff9a,14,56),(0x7e482afa094f4d03fc,15,24),(0xa78cd60f5604683b920,15,48),(0xcfa30cf57d9851b890c,16,44),(0xcc1784fd0ef561bc874,18,44),(0x930ef27bc53e65b5ab2,18,46),(0xb0b5faac27e343ccbb2,18,49),(0x187c15553de2ce090ea,18,51),(0x1e0b5e3a44d10e694c0,20,20),(0x694694764a66eb1534,20,22),(0xe64fcdad7ea71c69b6a,20,53),(0x9aa89356e4abc8f79aa,20,54),(0x3d18d18f26747592880,22,22),(0x57f18d32207a1560e,22,38),(0x415e03a44b336882dc,22,39),(0x251a447534c0672f0ee,22,54),(0x4555b276a170576f554,22,56),(0x17aa8f8aa7704f75178,23,29),(0xe338a75cb27c0ee7a1a,23,51),(0x56369583424b2c596e6,23,53),(0x317237b431572bcb5dc,24,32),(0x9243cb1834f04338c08,24,34),(0x3c2d827075302a3846,24,43),(0xf37bb9b34d9a796a12e,24,44),(0x22e9d02bd6fbe83ad2c,24,45),(0x3f1a60f0e8156f1a65e,24,51),(0x753f1ce459f9f8ea36,24,53),(0x481db411596362fe34,26,36),(0x9400d39b4ed02f1ade,27,51),(0x6303cd7ad9afeeb7224,29,29),(0x3282a7d1ce37d08b9fc,29,31),(0x21f469927fdddb53d4,29,33),(0x728a421161de61e12c,29,38),(0xda7b09db3460c6e5a88,29,45),(0x3012f9e23909fe5de34,29,53),(0x2ce8cc682c560994400,31,31),(0xa05654878d27bd129e,31,48),(0xc7bd3a7f501cecaf99a,32,55),(0x4b21b1e8b74f741d6f0,33,36),(0xfba8979cf14cac118,34,38),(0x146a9db67e2715d0678,36,38),(0x5a877af3c922d508ea,36,41),(0xd5634478ba78e0dea8,36,43),(0xb855c33d40486df4493,37,51),(0x106f450b486d98f7c0b,38,48),(0x1fa81e33cdd5fab7e,38,49),(0x11cc73f10ac6caac60,38,55),(0xcecb19f37ea30d277,39,49),(0x81bd01773d4df2e4c7,41,55),(0x19e01072e13ae5b726d,42,55),(0xb21734e8c55138d0c1,43,55),(0x224bbcdae5ac858e879,45,50),(0x235ac723efb21e5d119,49,49)]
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
theorem conclusion : AffineWireTree.Solves t920 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N920

namespace W113Vega13.C04.N923
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t923
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t923.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x7c74b8c120c07932760,0x1120010001110,[.raw 2 0x17f7f57 27 0x1340223321e2f052d0221121d061c0219021802170615020f3217]⟩,⟨2,0x2bf3427bda65953359fc,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0xd7d00b64d76fe89cade,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0xb1fb777bed34ac430ac,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e020704012c020904]⟩,⟨2,0x7775a7d33deb0c359362,0x20110101100,[.raw 2 0x3fd775f 30 0x13202643419314b2f192e322d012b012714203c1d1e161e123c0d01e119]⟩,⟨2,0x42b831d7f61bcdd22ce,0x10110201100,[.raw 2 0x3dd7f5f 28 0x13202192e102b012706d2230a20141a01be1301aa1201b40d078413]⟩,⟨2,0x20c633f19851a2df7e18,0x110110201110,[.raw 2 0x35d7f57 17 0x5341422021f041e021d02180f0d012f02]⟩,⟨2,0x6bf0453fa0a1a120ea1c,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x17a9209770472ddf9e6a,0x1110010001210,[.raw 2 0x15f7f77 27 0x1340205300a2f0f2e0a2d0f280220021d061b021a021906181917]⟩,⟨2,0x1f2cec39aa25642347e0,0x1100100110200,[.raw 2 0x17df5ff 16 0x12d020b0401320131012e020902070a]⟩,⟨2,0xe9aed73562df28ab620,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d02012e02090207020308]⟩,⟨2,0x241d91a1b3928728ac5c,0x1010010200110,[.raw 2 0x1df7fd7 17 0x19341932192f012b0129190b0128020b04]⟩,⟨2,0x13d186ef0cc2f49cd492,0x1101001012011,[.raw 2 0x177ddf5 8 0x131020b04013202]⟩,⟨2,0x5bc6958a54b7ca83478,0x121101010011,[.raw 2 0x375ddf5 28 0x329012702261e21661d0a1b141a0a160a1202981301340132012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t923.length) := [(0x2e184c957e896ef032c,0,41),(0x226e6a268f16cdbdd078,4,32),(0x1a1ee2589a2c16aa16ddc,7,22),(0x17ee7b96b44f8dc296e94,7,32),(0x87385f5ce0602cf9676,7,38),(0x1d7fbe29633e9deb9eca,7,41),(0x217fa1c1ee6bbc034fc4,11,32),(0x378ecdf60384d1162d88,13,13),(0x41b12a7350ce128ec30,13,49),(0x434575464ab8a72547d6,13,52),(0x512489faf7ed1c0bf134,14,29),(0x4f90fb31332b9d6f139c,14,49),(0x7de5674de5ad2477561c,15,34),(0x36b48f425c855a5b132,15,43),(0x12b35142d5639d5658a8,17,29),(0x8b50cd8cd347fe5ab40,17,43),(0x37380335f0b78b113fb0,18,18),(0x3cea41e3294a7ffc53ac,18,29),(0x6994a7f6a41ee48d8d0,20,24),(0x1750c76a16e24d38225c,20,49),(0x3f615fb524fa7871ec9a,20,50),(0x7a686a1556b114484936,20,52),(0x1a973da9e6bdda55c3ec,22,27),(0x77e89c20c63f9e9547c,22,31),(0x328fd0fafeff69c57ba,22,43),(0x2ebbe8b0d6b0bef97062,23,49),(0x33ea112f676a4ff8954c,24,24),(0x81c3d72cd8e4c5b07d0,24,28),(0x664a28eb648d432a0068,24,29),(0x31a6a66a686e55e9fd94,24,32),(0xfdd01e8513e02deb1a48,24,34),(0xf1051aab702565d522,24,43),(0x673f6da5cf6f7ee2672,24,49),(0x1256bd3022dfcb1a9f054,24,52),(0xe3402323058beb891ac,25,25),(0x4b483b2855a624c71ac,25,26),(0x207efb97bbbd2df1e144,25,46),(0x2215b6dc3d61565a7e6c,25,47),(0xf6754f9862e55ff8f92,25,51),(0x6f0b7a5a50c2d1f9a68,26,34),(0x1533903bb8f38dadc78c,26,50),(0x2bc10df5fef7ab8cc1c4,26,52),(0x4730b92f84ef08fa15f4,27,34),(0x59589335e001290929c,27,35),(0x26473fffc9500b375ba,27,39),(0x995b0ce7b21acb03e716,27,52),(0x12431d3d7c93b732233ee,28,48),(0x585f088c82b9c011e0ec,29,29),(0x5a6fc3ad53968c622fa8,29,33),(0x2992d1d81f5fd1b3bda,29,43),(0x39785f659ea72dc428b0,31,34),(0x18746d92b705c7d10a6d0,31,35),(0x1809057a87561a95478,31,39),(0x1ab81596c70681ee3c2,31,41),(0x1b056534452046a7694d0,31,46),(0x2b5af2ec43f487474ca6,31,47),(0x5eb1151a95d65463d292,31,49),(0x362866ff0adabf54b866,32,48),(0x73d3e8502c018c98c9f4,33,36),(0x1b7ca8fd38acd0ddbfd2,33,45),(0xd6bcc02472da669ecede,33,52),(0x313865a491c21087abc2,34,43),(0xb9b66d64fd6e4c624f,38,43),(0xdce45a1c6aeedebce1,38,52),(0x507443b4b0e7b9906,39,46),(0x3cb89b6119dbdf7f18b,39,50),(0x58d5fb7b73cf0e6152,39,51),(0x55269cc9b0436283d14,40,41),(0xa7ea2660eeaa7e52b80,40,42),(0x18bb91630c2833f7fe5,41,43),(0x1df2dbf1bd098f10a59d,41,50),(0x96de0b254cfddf098c,42,43),(0x38dbdce62fd876bc844,42,46),(0x434abf783950ef57c30,42,49),(0xeb3b5d736ab16588a,43,43),(0x2e5be4d9c690a7adbd7,43,45),(0x388b8b2fe1ba311c33a,43,51),(0xdb5315ff6b0e0b53124,43,52)]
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
theorem conclusion : AffineWireTree.Solves t923 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N923

namespace W113Vega13.C04.N924
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t924
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t924.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4ef69,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x47db2,0x10110201100,[.raw 2 0x3dd7f5f 28 0x13202192e102b012706d2230a20141a01be1301aa1201b40d078413]⟩,⟨2,45594,0x10110100120,[.raw 2 0x3dd77df 13 0x1932012b012919070131020b04]⟩,⟨2,82356,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,27387,0x1101001010211,[.raw 2 0x177ddf5 27 0x5f2e052d042b0221021b041a241828120411020e2a0d6e17013202]⟩,⟨2,39725,0x1101001210011,[.raw 2 0x177ddf5 28 0x192e102b012706d2230a20141a01be1301aa1201b40d078413013202]⟩,⟨2,33793,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813012e02]⟩,⟨2,0x2572e,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e020704012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t924.length) := [(1645,0,0),(4590,0,1),(4831,0,2),(3879,0,3),(3771,0,4),(5745,0,5),(4379,0,6),(3857,0,7),(4107,0,8),(5203,0,9),(2440,0,10),(4200,0,11),(3560,0,12),(1664,1,1),(3627,1,2),(4364,1,3),(4981,1,4),(4633,1,5),(4331,1,6),(4869,1,7),(3883,1,8),(4251,1,9),(3604,1,10),(4008,1,11),(4496,1,12),(1933,2,2),(4321,2,3),(5066,2,4),(3783,2,5),(3887,2,6),(4190,2,7),(4316,2,8),(3942,2,9),(4311,2,10),(4033,2,11),(4521,2,12),(2066,3,3),(4162,3,4),(4070,3,5),(4233,3,6),(3809,3,7),(4477,3,8),(4212,3,9),(4350,3,10),(4302,3,11),(4134,3,12),(0x3c73d,3,16),(0x1d0fbe,3,37),(0x28753c,3,48),(2136,4,4),(2120,4,5),(3706,4,6),(3626,4,7),(4292,4,8),(3028,4,9),(5771,4,10),(4188,4,11),(4685,4,12),(2114,5,5),(6013,5,6),(6156,5,7),(3195,5,8),(4115,5,9),(4995,5,10),(4280,5,11),(3548,5,12),(2056,6,6),(4142,6,7),(4083,6,8),(5355,6,9),(3273,6,10),(4281,6,11),(3546,6,12),(1535,7,7),(4452,7,8),(5628,7,9),(3061,7,10),(4330,7,11),(2949,7,12),(0x108222,7,18),(0x520747,7,34),(0x157c02,7,36),(93791,7,39),(0x9cd1e,7,45),(0x15f7ca,7,46),(0xb6355,7,49),(0x259615,7,51),(2143,8,8),(3772,8,9),(5099,8,10),(4277,8,11),(4935,8,12),(2005,9,9),(4629,9,10),(4288,9,11),(3965,9,12),(1447,10,10),(4318,10,11),(4792,10,12),(2143,11,11),(4304,11,12),(79255,11,17),(0x1dc87,11,18),(0x126767,11,19),(0x11a445,11,28),(0x51db1,11,34),(0x2e4d07,11,35),(0x1e2429,11,44),(0x1c7981,11,47),(2123,12,12),(84202,13,24),(0x24298,13,49),(0xa1914,13,50),(0x2a082,13,51),(97859,15,48),(0xc5fe7,15,49),(0x6f47f,15,50),(0x236e2,16,24),(0x469c9,16,48),(0x1bbfe,18,29),(26344,18,43),(10222,20,49),(0x459a8,23,49),(0x34836,24,29),(0x9de00,24,34),(0xf98f4,24,35),(21679,24,39),(10108,24,43),(17474,24,45),(0xc5661,24,50),(2857,25,49),(780,26,39),(0x98044,26,49),(52775,28,49),(767,29,29),(0x2358a,29,31),(0x37f8b,29,34),(0xa5278,29,36),(19514,29,39),(56026,29,49),(0x9a022,29,50),(0x5efb7,30,49),(5095,31,43),(0x5dca8,31,46),(0x5264a,32,34),(0x198c8,33,49),(0x1e1b49,34,36),(31539,34,38),(0x1dd88,34,43),(0x136fab,34,52),(0x7becf6,35,36),(0x5062d,35,51),(0x2476e6,36,40),(37634,36,43),(0x1e7540,36,46),(0x183f52,36,50),(34928,36,52),(56819,38,50),(10181,39,40),(2490,39,43),(89530,39,46),(47509,43,51),(0x823d9,46,51),(0x13d3ab,48,51),(0x185078,50,50),(0x5617e,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(175,![31,1,-6,-3,-27,-36,38,40,-18,-25,35,0,0]),(0x27be9,![0,1,-1,0,0,-1,1,-3,3,0,2,0,-4]),(229,![33,2,-1,-5,-40,23,23,19,-13,26,-11,0,-23]),(92,![5,-17,-8,18,0,-1,-1,40,-11,-8,5,0,27]),(969,![19,16,-15,-5,-40,35,35,37,-34,13,-7,0,-23]),(888,![40,16,-10,1,-9,-13,-13,-8,7,-11,33,0,-14]),(0x2b752,![2,1,0,0,-4,1,1,1,-3,2,2,0,-1]),(1520,![21,13,2,0,-40,6,6,7,-26,23,21,0,-13])]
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
theorem conclusion : AffineWireTree.Solves t924 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N924

namespace W113Vega13.C04.N926
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t926
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t926.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3128b,0x10110201100,[.raw 2 0x3dd7f5f 28 0x13202192e102b012706d2230a20141a01be1301aa1201b40d078413]⟩,⟨2,0x2ebed,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,58975,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c020706013302]⟩,⟨2,0x3cebd,0x10110102100,[.raw 2 0x3dd77df 10 0x1320201340131012e06]⟩,⟨2,1975,0x1110010200111,[.raw 2 0x15f7fd5 12 0x12e0222020c020708013302]⟩,⟨2,8,0x110110201110,[.raw 2 0x35d7f57 30 0x193419322330022b64220a1f181e0e1d041a0e100a0d3203019119012f02]⟩,⟨2,0x1e878,0x1001102111000,[.raw 2 0x1f5f57f 15 0x1330131012c01250209012e020704]⟩,⟨2,0x25377,0x110012000111,[.raw 2 0x35f7fd5 15 0x12e02070401330131012c01250209]⟩,⟨2,19199,0x111011000211,[.raw 2 0x3575ff5 10 0x12e0209020706012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t926.length) := [(9412,0,0),(18977,0,1),(19003,0,2),(19124,0,3),(18657,0,4),(19310,0,5),(19148,0,6),(18839,0,7),(19292,0,8),(19294,0,9),(18775,0,10),(18929,0,11),(18778,0,12),(0x427d4,0,13),(0x37297f,0,35),(9419,1,1),(19079,1,2),(19022,1,3),(18909,1,4),(19032,1,5),(19042,1,6),(19189,1,7),(18971,1,8),(19332,1,9),(18994,1,10),(19064,1,11),(19110,1,12),(9299,2,2),(18975,2,3),(19433,2,4),(18962,2,5),(19076,2,6),(18703,2,7),(19410,2,8),(18836,2,9),(19019,2,10),(19113,2,11),(18869,2,12),(9514,3,3),(19142,3,4),(18976,3,5),(19010,3,6),(19098,3,7),(18950,3,8),(18880,3,9),(19142,3,10),(19062,3,11),(19110,3,12),(0x437773,3,36),(0xe8dc1,3,44),(9819,4,4),(18245,4,5),(18191,4,6),(18587,4,7),(18839,4,8),(19408,4,9),(20197,4,10),(18949,4,11),(19413,4,12),(0x1af0d,4,36),(9753,5,5),(19541,5,6),(19272,5,7),(18925,5,8),(19331,5,9),(18308,5,10),(19031,5,11),(18788,5,12),(9756,6,6),(19306,6,7),(18964,6,8),(19313,6,9),(18312,6,10),(19029,6,11),(18800,6,12),(9185,7,7),(19501,7,8),(19346,7,9),(18843,7,10),(19041,7,11),(18457,7,12),(0x27ba7,7,31),(9220,8,8),(19117,8,9),(19079,8,10),(19027,8,11),(19366,8,12),(8914,9,9),(18358,9,10),(19030,9,11),(18920,9,12),(10053,10,10),(19046,10,11),(19430,10,12),(9519,11,11),(19016,11,12),(0x4bf40,11,18),(92147,11,39),(0x4d0529,11,45),(9447,12,12),(0x42ed8,12,48),(52297,12,51),(23979,13,24),(0x3d658,13,31),(8108,13,43),(0x4801d,13,50),(82826,14,46),(6917,14,48),(0x4ccf8,14,52),(0x9caa4,15,49),(0x5dddd,16,24),(22690,16,52),(3893,17,43),(0x4618a,17,52),(0x2a1d0,18,29),(0xf632f,18,34),(11147,18,46),(0x5347a,18,49),(0x4ad2c,18,51),(9339,21,43),(15196,22,52),(61860,23,34),(0x80aa1,23,49),(5191,23,50),(0x25e34,24,29),(2035,24,39),(234,24,43),(0x76eb9,24,46),(0x89691,24,50),(9503,25,43),(21388,26,43),(70529,26,49),(0x3af2d,26,52),(82,27,43),(7241,28,43),(0x1b3c6,28,49),(0x1a9c0,28,52),(33225,29,29),(0x3d35f,29,31),(2947,29,39),(8466,29,43),(80062,29,44),(14186,29,46),(0x481b9,29,48),(0x1da87,30,49),(0x14ca02,31,34),(0x133bf1,31,46),(0xecf13,31,48),(0x5c976,31,49),(3289,32,43),(4334,32,49),(0x1b713,33,49),(0x2ac9e,33,52),(0x37300d,34,36),(19956,34,39),(0x2830c,34,51),(46411,35,43),(0x44fc00,35,52),(92051,36,36),(0x26bfac,36,44),(0xf1159,36,51),(48056,38,50),(95473,39,46),(32817,39,48),(81224,39,49),(12719,43,45),(0x104816,45,46),(0xadb2d,45,51),(0x234eb,49,49),(0xd0e1b,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1402,![10,2,-4,-3,-36,27,27,12,1,9,-40,0,-14]),(648,![7,8,-9,-4,21,5,5,9,5,-40,-14,0,0]),(2545,![16,-10,19,-5,-2,-4,-4,40,-34,-1,0,0,26])]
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
theorem conclusion : AffineWireTree.Solves t926 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N926

namespace W113Vega13.C04.N928
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t928.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2f86c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,54720,0x1100100111200,[.raw 2 0x17df57f 12 0x12c020b0401340209020706]⟩,⟨2,0x301a5,0x10110201100,[.raw 2 0x3dd7f5f 28 0x13202192e102b012706d2230a20141a01be1301aa1201b40d078413]⟩,⟨2,0x2b1aa,0x110110201100,[.raw 2 0x35d7f5f 28 0x1300201963102932f0b2b06290a20321c3c190a160a13321003c215]⟩,⟨2,0x2a195,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e020704012c020904]⟩,⟨2,26266,0x111011000211,[.raw 2 0x3575ff5 10 0x12e0209020706012c02]⟩,⟨2,2715,0x1101100111200,[.raw 2 0x175f57f 13 0x1935012b012619070134020704]⟩,⟨2,92920,0x1101110111002,[.raw 2 0x175757f 8 0x135020704013402]⟩,⟨2,6274,0x1001102111000,[.raw 2 0x1f5f57f 15 0x1330131012c01250209012e020704]⟩,⟨2,37087,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x1963102932f0b2b06290a20321c3c190a160a13321003c215013002]⟩,⟨2,39332,0x1101001210011,[.raw 2 0x177ddf5 28 0x192e102b012706d2230a20141a01be1301aa1201b40d078413013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t928.length) := [(16494,0,0),(32642,0,1),(32402,0,2),(32823,0,3),(33105,0,4),(32631,0,5),(32767,0,6),(32855,0,7),(32678,0,8),(33109,0,9),(33368,0,10),(32881,0,11),(32940,0,12),(16184,1,1),(32645,1,2),(33005,1,3),(32892,1,4),(32932,1,5),(32877,1,6),(33090,1,7),(32803,1,8),(33034,1,9),(33126,1,10),(32973,1,11),(33061,1,12),(16536,2,2),(32968,2,3),(32666,2,4),(33013,2,5),(32863,2,6),(32947,2,7),(32948,2,8),(32756,2,9),(32619,2,10),(32888,2,11),(32908,2,12),(16359,3,3),(32787,3,4),(32793,3,5),(32730,3,6),(32715,3,7),(32825,3,8),(32642,3,9),(32621,3,10),(32754,3,11),(32774,3,12),(0xf4631,3,16),(0x3c037,3,36),(0x12655d,3,48),(0x25f562,3,53),(16176,4,4),(33260,4,5),(33313,4,6),(32777,4,7),(33101,4,8),(32797,4,9),(31856,4,10),(32765,4,11),(32476,4,12),(0x8a7ae,4,36),(87554,4,53),(16134,5,5),(32273,5,6),(32680,5,7),(32523,5,8),(32832,5,9),(33670,5,10),(32759,5,11),(32986,5,12),(16251,6,6),(32584,6,7),(32645,6,8),(32745,6,9),(33451,6,10),(32812,6,11),(33000,6,12),(16419,7,7),(32513,7,8),(32913,7,9),(33130,7,10),(32703,7,11),(0x52de93,7,12),(54730,7,18),(47614,7,39),(0x38650,7,45),(0x3e3e64,7,52),(0x36e11,7,53),(16471,8,8),(32568,8,9),(32867,8,10),(32770,8,11),(32892,8,12),(16421,9,9),(32906,9,10),(32729,9,11),(32748,9,12),(15799,10,10),(32793,10,11),(32303,10,12),(16405,11,11),(32744,11,12),(0x62ca6,11,16),(0x30d84,11,18),(0x3cac4,11,32),(0x57146a,11,36),(16302,12,12),(0x371379,12,50),(0x3ff42,13,49),(0x16890c,13,50),(0x70169,13,53),(0x20f9b,14,49),(0x8a332,15,48),(0xcd9ca,15,49),(0x3b943,16,24),(0x2caae,16,49),(2052,17,49),(0x7c36c,19,49),(0x23112,23,49),(5192,24,24),(0x26fe16,24,34),(0x3b88b,24,36),(11642,24,48),(0x617dc,24,49),(0x1a3bc,24,50),(0x89aeb,24,51),(0xb766e,25,49),(29457,29,29),(0x84255,29,36),(13129,29,39),(6645,29,43),(24431,29,44),(0x7d999,29,48),(52412,29,50),(0x2e240,29,52),(0x7f01a,29,53),(0x5a357,31,34),(0x55fba,31,49),(6901,31,51),(0x68aec,31,52),(44543,33,49),(0xa2ba62,34,36),(41744,34,39),(31020,34,43),(0x2a1f9,34,45),(0x52b57,35,53),(0x373b73,36,46),(0x3fa9b4,36,51),(563,38,43),(20489,38,48),(4440,38,50),(1674,39,43),(57690,39,46),(11712,39,51),(11976,39,52),(302,43,45),(16236,43,46),(14032,43,47),(18442,43,51),(21437,43,52),(36743,43,53),(0x16b24d,46,53),(0xeced3,48,53),(0x230d1d,50,50),(0x9dc15,51,51),(0xca4b2,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(14,![18,8,-8,-4,-34,32,23,14,1,8,-40,0,-18]),(61788,![0,1,-1,0,2,0,0,1,1,-4,-1,0,0]),(97687,![1,1,0,4,-2,-3,3,0,1,-1,3,0,-4]),(1696,![32,18,-15,-11,-40,37,12,34,-28,30,-10,0,-23]),(735,![23,-3,-16,-21,19,23,-5,10,4,-40,-26,0,20])]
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
theorem conclusion : AffineWireTree.Solves t928 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N928

namespace W113Vega13.C04.N930
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t930
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t930.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3b612,0x10110201100,[.raw 2 0x3dd7f5f 28 0x13202192e102b012706d2230a20141a01be1301aa1201b40d078413]⟩,⟨2,0x25258,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c02013601350128020b08]⟩,⟨2,84343,0x1100100111200,[.raw 2 0x17df57f 12 0x12c020b0401360135012806]⟩,⟨2,16320,0x10011000211,[.raw 2 0x3df5ff5 12 0x135020004012c020b020906]⟩,⟨2,0x27c5e,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e020704012c020904]⟩,⟨2,78193,0x1010010200110,[.raw 2 0x1df7fd7 12 0x1350222020c060128020b04]⟩,⟨2,20734,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1350222020c020b08012802]⟩,⟨2,18487,0x1101100111200,[.raw 2 0x175f57f 12 0x12c020b0209060135020004]⟩,⟨2,53625,0x1101001210011,[.raw 2 0x177ddf5 28 0x192e102b012706d2230a20141a01be1301aa1201b40d078413013202]⟩,⟨2,53959,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x1963102932f0b2b06290a20321c3c190a160a13321003c215013002]⟩,⟨2,34334,0x110112001110,[.raw 2 0x35d7f57 34 0x1fa356433019631323001270426322401821f321d3218501003f40b03db19012f02]⟩,⟨2,5153,0x1001102110001,[.raw 2 0x1f5f5fd 30 0x19344b2f5a2d022a241d2e1706150a141a1201e613013501310130020b08]⟩,⟨2,76573,0x1001102111001,[.raw 2 0x1f5f57d 25 0xa340f310f2d0221061c0c17021506140c123c130135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t930.length) := [(2044,0,0),(3640,0,1),(3534,0,2),(3459,0,3),(3377,0,4),(3858,0,5),(4010,0,6),(3734,0,7),(3737,0,8),(3892,0,9),(3206,0,10),(3699,0,11),(3388,0,12),(0x1f26a,0,16),(7641,0,39),(0x174a8e,0,49),(1895,1,1),(3988,1,2),(3719,1,3),(3393,1,4),(3580,1,5),(3518,1,6),(3704,1,7),(3565,1,8),(3904,1,9),(3650,1,10),(3565,1,11),(3504,1,12),(1886,2,2),(3711,2,3),(3486,2,4),(3848,2,5),(3486,2,6),(3869,2,7),(3322,2,8),(3248,2,9),(3668,2,10),(3561,2,11),(3795,2,12),(1908,3,3),(3599,3,4),(3549,3,5),(3527,3,6),(3578,3,7),(3597,3,8),(3833,3,9),(3921,3,10),(3664,3,11),(0x986c48,3,12),(0x2b6bf,3,44),(0x28559a,3,48),(2225,4,4),(3098,4,5),(3513,4,6),(3353,4,7),(3869,4,8),(3439,4,9),(4229,4,10),(3710,4,11),(3897,4,12),(1904,5,5),(3942,5,6),(3648,5,7),(3834,5,8),(4298,5,9),(3180,5,10),(3687,5,11),(3251,5,12),(1973,6,6),(3757,6,7),(3736,6,8),(3723,6,9),(3180,6,10),(3671,6,11),(3512,6,12),(1801,7,7),(3771,7,8),(4073,7,9),(3462,7,10),(3623,7,11),(3406,7,12),(0x15ef4a,7,18),(76414,7,31),(0x6487f3,7,34),(0x159b05,7,49),(0xc1eb7,7,52),(0xcc31b,7,53),(1840,8,8),(3273,8,9),(3505,8,10),(3678,8,11),(3835,8,12),(1536,9,9),(3442,9,10),(3685,9,11),(3917,9,12),(2264,10,10),(3649,10,11),(4048,10,12),(1849,11,11),(3687,11,12),(0x1d190c,11,18),(0x149096,11,31),(0x1c2af,11,43),(0x1d75f8,11,44),(0x1d5df1,11,54),(1862,12,12),(0x390918,12,34),(74925,13,24),(0xe2dd8,14,34),(33282,15,24),(0x6e5cb,15,50),(0x4782e,16,24),(0x855c4,16,34),(0x6948d,16,49),(11312,17,49),(0x43a6a,18,29),(0x6ace8,18,34),(6202,18,43),(96545,18,48),(0x31411,19,49),(0x2285b,21,49),(30430,23,34),(0x7d9e1,23,49),(0x1c236,23,53),(42284,24,29),(0x6ae12,24,34),(0x2cb7a,24,36),(0x76d6b,24,44),(4395,24,52),(12424,24,53),(0x9bb2f,29,36),(10149,29,39),(16980,29,43),(0x6db83,29,48),(0x8257a,29,50),(0x18fee,29,54),(44241,30,49),(0x29ed2,31,49),(0x9bbd1,31,53),(0x24591,31,54),(0x1bd49,33,49),(0x3f3ff1,34,36),(28537,34,39),(0x1bd26,34,43),(0x853cb,34,54),(0xb196f,35,36),(0x51152d,36,46),(0x445b9,36,47),(0xcfc5b,36,51),(0x11141a,36,53),(20079,37,43),(30388,39,52),(39255,39,53),(39671,43,49),(13256,43,51),(0x475f4,45,49),(0xc0cf0,46,49),(0x715f3,46,54),(0x17800c,50,50),(0x1ffa8c,53,54),(0x38cbf,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(237,![24,10,2,-4,-40,28,18,14,-1,18,-40,0,-23]),(472,![5,7,-18,-3,8,19,3,13,-8,-40,-10,0,15]),(37274,![4,0,-1,0,-1,-1,-1,3,0,0,3,0,1]),(1370,![40,-2,-8,-1,-11,-15,-9,28,-2,4,27,0,9]),(1640,![22,-7,11,-14,-40,20,20,0,-16,23,-19,0,-7]),(687,![14,-7,-19,-22,16,17,17,9,10,-40,-32,0,7])]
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
theorem conclusion : AffineWireTree.Solves t930 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N930

namespace W113Vega13.C04.N932
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t932
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t932.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xe91ae8bc6e322e9731a,0x1100100111200,[.raw 2 0x17df57f 12 0x12c020b0401340209020706]⟩,⟨2,0x11caa7743f756f100a4d4,0x1101100111200,[.raw 2 0x175f57f 12 0x12c020b0209060134020704]⟩,⟨2,0x1aff7c44aa1a3462bf564,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x1215db333347035fa46c4,0x10110201100,[.raw 2 0x3dd7f5f 28 0x13202192e102b012706d2230a20141a01be1301aa1201b40d078413]⟩,⟨2,0x39d62c206a0b552e1194,0x110110201100,[.raw 2 0x35d7f5f 25 0x1300205361431192f012b01290a2304200419061606133c15]⟩,⟨2,0xa7bdc22b10c1aba294ca,0x1001102111000,[.raw 2 0x1f5f57f 15 0x1330131012c01250209012e020704]⟩,⟨2,0x7be9d5b190dc887fa99e,0x1110012000111,[.raw 2 0x15f7fd5 12 0x137012f012e020708013302]⟩,⟨2,0x5199c3a420dd4bd75f40,0x1010012000111,[.raw 2 0x1df7fd5 14 0x1370134012f0207080133020b04]⟩,⟨2,0x12b97e5bc3f59c94be4c0,0x10110102100,[.raw 2 0x3dd77df 8 0x132020131020b04]⟩,⟨2,0x4039f65439b23ec820b4,0x110002000111,[.raw 2 0x35fffd5 25 0x12e0201af366431042907270426281e6e186e17460d04a613]⟩,⟨2,0x8dfa55783d9a9af175ac,0x10110100120,[.raw 2 0x3dd77df 13 0x1932012b012919070131020b04]⟩,⟨2,0xa8947f62329f2332e24,0x1011010200111,[.raw 2 0x1d77fd5 19 0x52d0a22021b04160215020d0f0d0136020b04]⟩,⟨2,0x7663aeacf07b43852f34,0x10011000210,[.raw 2 0x3df5ff7 21 0x13502052e052c021d041802160212140b0a000a11]⟩,⟨2,0x20ef0ddc9a5d04c2830,0x110012001110,[.raw 2 0x35f7f57 30 0x13501310130020b0819344b2f5a2d022a241d2e1706150a141a1201e613]⟩,⟨2,0xff541abead333255ad6c,0x110011000210,[.raw 2 0x35f5ff7 21 0x135020b04052e052c021d0418021602120a000a0f]⟩,⟨2,0x59f9e61e74426e19cfd0,0x1001102110001,[.raw 2 0x1f5f5fd 30 0x19344b2f5a2d022a241d2e1706150a141a1201e613013501310130020b08]⟩,⟨2,0x80af955eecb75f7e3506,0x110112000110,[.raw 2 0x35d7fd7 34 0x1963701963601e1354b2d022b05290226141f5a1b03c20b03a91501310130012f06]⟩,⟨2,0x30f55cbc6acdd7854694,0x1110010200110,[.raw 2 0x15f7fd7 14 0x1370135012f0222020b0a012802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t932.length) := [(0x8682922d0923dc99f29c,7,25),(0x49a0205732b6820f40e8,9,39),(0x20bd037420b69ce7de084,10,24),(0x4eb7736449576769c77a0,11,19),(0x1d3f8c503568d594dd4,11,42),(0xc5fc9e2853cd894fce76,11,43),(0x2d57dcdff18ae111a2afc,13,49),(0x50ecd9cf0af4913537b98,13,55),(0xb76cbb78cefe2739a434,15,15),(0x1cb35b4260f4bd9e0e870,15,24),(0x3d95935bef84f443aed58,15,34),(0xea95868115569b9ae3a6,15,44),(0x319593618abb3758c1750,15,49),(0xa9920517a344be11ac7a,15,50),(0x11d0ce072b29238b53ede,15,55),(0x1ca43c9f1df1acb1d0e08,16,24),(0x35300f8cbd79b7a0328ee,16,54),(0x45008e2249155109b6b8,17,29),(0xad2328cdd979caf74a6,18,43),(0x1f2353b83efb1ced51e86,18,54),(0x161dcd3b530ea08737cba,19,49),(0x112bb3e8bed725278ea2e,19,54),(0x1138d0b861a5c5e1be02f4,23,34),(0x14bb2677b20d0915399fe,23,49),(0x2ced89d1a73ffb3ccdca0,23,52),(0x34723cc05ac44414cbc12,23,53),(0x962317d2bc4e06be4f74,24,29),(0x511684c68485297973564,24,34),(0x106f8be0f39de0e8c0b7e,24,44),(0x41b3978bb621f6d8c9c9c,24,49),(0x4f376ff63f74dd4c42f0c,26,34),(0x531d87b98ba1d452f8632,26,55),(0x1974f3a496aea4fb0c524,27,34),(0x194d30736da0498fa5b86,27,52),(0x20389447b1e5be5710a7c,29,29),(0x15545a497aaaae3473e,29,38),(0x11052caa597d2f797154,29,43),(0x564f4f6e3a1e43a1ab356,29,44),(0x9c467a1a3c8c035be5274,29,48),(0x8d7d8eba813b6bd30870,29,51),(0x1123be183afea3fe751c,31,31),(0x16942b15129eb4a92d682,31,46),(0x16f44eb3e65585d3ebdaa,31,52),(0x1343290d9428f819908e8,31,54),(0x6ce886ca84c6df6659078,33,34),(0x19c7580be9e56f0867724,33,49),(0x2cfb7c717b56466cf1f14,33,54),(0x1b75848ef3ac02641da7e,33,55),(0xf8c47f259b8e19f91be,34,38),(0x4e9806f4947d7e152ff8,34,41),(0x93c978525d813b896af6,34,42),(0xf1a8389f57f1e66ed172,34,43),(0xe1fe7e3290eb4af5efd,38,49),(0x2bafba4cf5981c19ae2,39,43),(0x1c61df7b9209ca7db911,39,51),(0x590fbd4824cb62db36b4,41,49),(0x92b0ce9960fd535dbf8,41,52),(0x1160b47d5dddd192901d,41,53),(0x1c7c456f02ea6f44ea3b,42,46),(0x31b64fac11fe5102a081,42,53),(0x3112ca5cbcac9f5e0bb,43,43),(0x1dc3677cca73028a2a64,43,45),(0x656f989fbc038caa86ed,43,47),(0x99c43eaba4f44645ab,43,49),(0x114d746224eb07314ca9,43,54),(0xe8e302cfaca0deef2c6a9,46,55),(0x15d07be84785ea61992d58,48,55),(0x6998b90826f0c9f08c31c,49,49),(0x5b2939d0faa24e41a6322,49,55),(0x2580aa6e7104fa5d26ea8,50,50),(0xc6519184a6ddc520f361d,52,55),(0x6266798c7fbe33c223124,53,53),(0x2d435cd521c140fa7f4a2,53,55),(0x4693bb185181ecc9ba5bd,54,54)]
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
theorem conclusion : AffineWireTree.Solves t932 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N932

namespace W113Vega13.C04.N933
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t933
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t933.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xedcc0b9b8cb55cb4,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c022d3705333230022b121f021c021b021a160e140d50096417]⟩,⟨2,0x75b58a7ce64bda84,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c020904012e020704]⟩,⟨2,0x4d319bc5b40fd194,0x1101100111200,[.raw 2 0x175f57f 12 0x12c020b0209060134020704]⟩,⟨2,0xdeb731cedc300368,0x10110201100,[.raw 2 0x3dd7f5f 28 0x13202192e102b012706d2230a20141a01be1301aa1201b40d078413]⟩,⟨2,0xbe4a01480716770,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c020706013302]⟩,⟨2,0x55f65ece5b90566c,0x1101210001,[.raw 2 0x3f5ddfd 33 0x4b371932012b012a3224141d0a180a170a1264130135013101300222020c020b0c]⟩,⟨2,0x55291908c7decfbc,0x1101001210011,[.raw 2 0x177ddf5 28 0x192e102b012706d2230a20141a01be1301aa1201b40d078413013202]⟩,⟨2,0x76473e046a5dee8,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e020704012c020904]⟩,⟨2,0xa67a689d99d508c,0x110112000110,[.raw 2 0x35d7fd7 35 0x1e135022b02290327022602ac24141f1e1d1e1b1e1803c20b02de1701310130012f06]⟩,⟨2,0x246d9580b734a530,0x110112001110,[.raw 2 0x35d7f57 35 0x64360196357d316430032b0427042601821f321d321832101e0d02ac0b03c21b012f02]⟩,⟨2,0x573e870eea371c0,0x1010110201110,[.raw 2 0x1dd7f57 29 0x19350a320a31192c01291424062106170a160a14141055170137020b04]⟩,⟨2,0x671eb0133ab09f54,0x1001102111001,[.raw 2 0x1f5f57d 27 0xa3405310f2f0a2c0421021d021c0c1708140c123c150135020b04]⟩,⟨2,0x71dce57cb28e9c08,0x1010010201110,[.raw 2 0x1df7f57 31 0x135013101300222020c0a0f3705300a24021d021b021802130212140b1413]⟩,⟨2,0x676663e13afdf5a0,0x1110010201110,[.raw 2 0x15f7f57 33 0x135013101300222020c020b0c4b371932012b012a3224141d0a180a170a126413]⟩,⟨2,0x4a51af1464d8950,0x11011000211,[.raw 2 0x3d75ff5 21 0x5370535021f021d02180216020e0a0f012c020b04]⟩,⟨2,0x568388084e6abc84,0x111011000211,[.raw 2 0x3575ff5 27 0x2d3705333230022b121f021c021b021a160e140d50096417012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t933.length) := [(0xc7f1964eb11e81bf0,7,12),(0x1d09f4453c5b9da88,7,14),(0x2395aa982dd597a50,7,18),(0x3991adbe9213eacb8,11,18),(0x826056c89c73eaa8,11,19),(0x107df558d296b6680,11,32),(0x1183af7b187d9c630,11,33),(0x4bf19d1e91f8f74a8,11,45),(0x35c992b3f66d56564,11,54),(0x124bee10e086a13d08,12,34),(0x25d13686f90f65d15c,12,48),(0x1141603e679581130,13,16),(0x2773637529bdab40,13,24),(0x40de31e0175f0ae18,13,34),(0x61d933ff8eb75550,13,49),(0x2283892a7cb0dbcdc,13,50),(0x9490cf8de20ec210,14,27),(0x1d8a0ea78a54cf788,14,49),(0x48e5c5820385f1c8,15,16),(0x9d4c917c36699de8,15,24),(0x35c4e1efa2170e9b8,15,36),(0x287d7aaaf857c54fc,15,48),(0x81dc2af907827ab28,15,49),(0x2c032e29bc859df08,16,34),(0x3a3650d3e99fe0b0,16,43),(0x15ddc53ca71efe35c,16,48),(0x1acf6ae3e364c8c,16,49),(0x61af4f0356097ea0,16,54),(0x638761d32659fda8,16,55),(0xafde98c4387d798,18,29),(0x1418477c172281c30,18,34),(0x19e830c38898e2a1,18,43),(0x1f815cfc52e9ee7b0,18,49),(0x10ace832c9f7231d8,18,54),(0x266c860e24f525c88,18,55),(0x601537129aea77d,20,43),(0x3498124a62682f320,20,49),(0x1406b741b4dee51f4,20,53),(0x147ae7b5bef5593b8,20,55),(0x204c99ec5aad70058,23,49),(0xab9db6cc8a220360,24,29),(0xa987869bfe05f30f0,24,34),(0xd6cdd5caf1763928,24,35),(0x1d1810109e6e8420,24,38),(0x672dc5a09652dd9,24,43),(0x12c686230e5ba1680,24,45),(0x251fd5ddf5df062c,24,49),(0xe534de46de78f9ec,24,53),(0x1c151efb580dbdadc,24,54),(0x134aac209c82de26c,24,55),(0x1b9383be14857e1,27,43),(0x9d0623549212f5b8,27,55),(0x5cf47cf5d7c5ee0,29,29),(0xe8518e4c19c3739,29,43),(0x52c8e2c3492491954,29,48),(0x22174a0d3b48fdffc,29,54),(0x438aa5f30da14edc,31,49),(0x1d4c05be990771728,33,36),(0x3e6a401d6e8098cc,33,49),(0x10e9dc92383aa830,34,34),(0xa6631243506afd10,34,37),(0x24770087dc865db2,36,43),(0x685c0b6d166923a84,36,54),(0x6b8d6c378c7228564,36,55),(0x353e6c3e80223c8,38,50),(0xc486124a25ba2a8,42,49),(0xc2c986fad69408e20,48,48),(0x42aa6a5dc52e20cf8,48,50),(0x9e8e715dcf66926d0,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4247ac8f6ffad658,![1,2,0,-4,-1,-4,3,0,0,0,2,0,-2]),(0x9af9dfcc61a91990,![2,0,1,-1,-3,2,2,1,-1,1,-4,0,-2]),(0x5a3498612be3810,![3,-1,0,0,2,-1,0,0,2,-4,-1,0,0])]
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
theorem conclusion : AffineWireTree.Solves t933 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N933

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve933 : AffineWireTree.Solves t933 goal := N933.conclusion
theorem solve932 : AffineWireTree.Solves t932 goal := N932.conclusion
theorem solve931 : AffineWireTree.Solves t931 goal := AffineWireTree.combine t931 l931 goal solve932 solve933
theorem solve930 : AffineWireTree.Solves t930 goal := N930.conclusion
theorem solve929 : AffineWireTree.Solves t929 goal := AffineWireTree.combine t929 l929 goal solve930 solve931
theorem solve928 : AffineWireTree.Solves t928 goal := N928.conclusion
theorem solve927 : AffineWireTree.Solves t927 goal := AffineWireTree.combine t927 l927 goal solve928 solve929
theorem solve926 : AffineWireTree.Solves t926 goal := N926.conclusion
theorem solve925 : AffineWireTree.Solves t925 goal := AffineWireTree.combine t925 l925 goal solve926 solve927
theorem solve924 : AffineWireTree.Solves t924 goal := N924.conclusion
theorem solve923 : AffineWireTree.Solves t923 goal := N923.conclusion
theorem solve922 : AffineWireTree.Solves t922 goal := AffineWireTree.combine t922 l922 goal solve923 solve924
theorem solve921 : AffineWireTree.Solves t921 goal := AffineWireTree.combine t921 l921 goal solve922 solve925
theorem solve920 : AffineWireTree.Solves t920 goal := N920.conclusion
theorem solve919 : AffineWireTree.Solves t919 goal := N919.conclusion
theorem solve918 : AffineWireTree.Solves t918 goal := AffineWireTree.combine t918 l918 goal solve919 solve920
theorem solve917 : AffineWireTree.Solves t917 goal := N917.conclusion
theorem solve916 : AffineWireTree.Solves t916 goal := N916.conclusion
theorem solve915 : AffineWireTree.Solves t915 goal := AffineWireTree.combine t915 l915 goal solve916 solve917
theorem solve914 : AffineWireTree.Solves t914 goal := N914.conclusion
theorem solve913 : AffineWireTree.Solves t913 goal := AffineWireTree.combine t913 l913 goal solve914 solve915
theorem solve912 : AffineWireTree.Solves t912 goal := AffineWireTree.combine t912 l912 goal solve913 solve918
theorem solve911 : AffineWireTree.Solves t911 goal := N911.conclusion
theorem solve910 : AffineWireTree.Solves t910 goal := AffineWireTree.combine t910 l910 goal solve911 solve912
theorem solve909 : AffineWireTree.Solves t909 goal := N909.conclusion
theorem solve908 : AffineWireTree.Solves t908 goal := AffineWireTree.combine t908 l908 goal solve909 solve910
theorem solve907 : AffineWireTree.Solves t907 goal := N907.conclusion
theorem solve906 : AffineWireTree.Solves t906 goal := AffineWireTree.combine t906 l906 goal solve907 solve908
theorem solve905 : AffineWireTree.Solves t905 goal := N905.conclusion
theorem solve904 : AffineWireTree.Solves t904 goal := N904.conclusion
theorem solve903 : AffineWireTree.Solves t903 goal := N903.conclusion
theorem solve902 : AffineWireTree.Solves t902 goal := N902.conclusion
theorem solve901 : AffineWireTree.Solves t901 goal := AffineWireTree.combine t901 l901 goal solve902 solve903
theorem solve900 : AffineWireTree.Solves t900 goal := N900.conclusion
theorem solve899 : AffineWireTree.Solves t899 goal := N899.conclusion
theorem solve898 : AffineWireTree.Solves t898 goal := AffineWireTree.combine t898 l898 goal solve899 solve900
theorem solve897 : AffineWireTree.Solves t897 goal := N897.conclusion
theorem solve896 : AffineWireTree.Solves t896 goal := AffineWireTree.combine t896 l896 goal solve897 solve898
theorem solve895 : AffineWireTree.Solves t895 goal := AffineWireTree.combine t895 l895 goal solve896 solve901
theorem solve894 : AffineWireTree.Solves t894 goal := AffineWireTree.combine t894 l894 goal solve895 solve904
theorem solve893 : AffineWireTree.Solves t893 goal := AffineWireTree.combine t893 l893 goal solve894 solve905
theorem solve892 : AffineWireTree.Solves t892 goal := N892.conclusion
theorem solve891 : AffineWireTree.Solves t891 goal := N891.conclusion
theorem solve890 : AffineWireTree.Solves t890 goal := AffineWireTree.combine t890 l890 goal solve891 solve892
theorem solve889 : AffineWireTree.Solves t889 goal := N889.conclusion
theorem solve888 : AffineWireTree.Solves t888 goal := N888.conclusion
theorem solve887 : AffineWireTree.Solves t887 goal := N887.conclusion
theorem solve886 : AffineWireTree.Solves t886 goal := N886.conclusion
theorem solve885 : AffineWireTree.Solves t885 goal := AffineWireTree.combine t885 l885 goal solve886 solve887
theorem solve884 : AffineWireTree.Solves t884 goal := AffineWireTree.combine t884 l884 goal solve885 solve888
theorem solve883 : AffineWireTree.Solves t883 goal := N883.conclusion
theorem solve882 : AffineWireTree.Solves t882 goal := AffineWireTree.combine t882 l882 goal solve883 solve884
theorem solve881 : AffineWireTree.Solves t881 goal := AffineWireTree.combine t881 l881 goal solve882 solve889
theorem solve880 : AffineWireTree.Solves t880 goal := AffineWireTree.combine t880 l880 goal solve881 solve890
theorem solve879 : AffineWireTree.Solves t879 goal := AffineWireTree.combine t879 l879 goal solve880 solve893
theorem solve878 : AffineWireTree.Solves t878 goal := N878.conclusion
theorem solve877 : AffineWireTree.Solves t877 goal := N877.conclusion
theorem solve876 : AffineWireTree.Solves t876 goal := AffineWireTree.combine t876 l876 goal solve877 solve878
theorem solve875 : AffineWireTree.Solves t875 goal := N875.conclusion
theorem solve874 : AffineWireTree.Solves t874 goal := N874.conclusion
theorem solve873 : AffineWireTree.Solves t873 goal := N873.conclusion
theorem solve872 : AffineWireTree.Solves t872 goal := N872.conclusion
theorem solve871 : AffineWireTree.Solves t871 goal := AffineWireTree.combine t871 l871 goal solve872 solve873
theorem solve870 : AffineWireTree.Solves t870 goal := AffineWireTree.combine t870 l870 goal solve871 solve874
theorem solve869 : AffineWireTree.Solves t869 goal := AffineWireTree.combine t869 l869 goal solve870 solve875
theorem solve868 : AffineWireTree.Solves t868 goal := N868.conclusion
theorem solve867 : AffineWireTree.Solves t867 goal := AffineWireTree.combine t867 l867 goal solve868 solve869
theorem solve866 : AffineWireTree.Solves t866 goal := AffineWireTree.combine t866 l866 goal solve867 solve876
theorem solve865 : AffineWireTree.Solves t865 goal := AffineWireTree.combine t865 l865 goal solve866 solve879
theorem solve864 : AffineWireTree.Solves t864 goal := AffineWireTree.combine t864 l864 goal solve865 solve906
theorem solve863 : AffineWireTree.Solves t863 goal := AffineWireTree.combine t863 l863 goal solve864 solve921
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
    have v656 : Valid t656 x := by
      refine push_valid 38 t2 ⟨negLinear l2, true⟩ x v2 ?_
      change 0 < evalLinear (negLinear l2) x
      rw [evalLinear_neg, e2]
      exact neg_pos.mpr (hneg 5048 (by decide))
    have e656 : evalLinear l656 x = signedMass w 3470 := eval_mask w 3470 l656 (by decide +kernel)
    have v754 : Valid t754 x := by
      refine push_valid 38 t656 ⟨negLinear l656, true⟩ x v656 ?_
      change 0 < evalLinear (negLinear l656) x
      rw [evalLinear_neg, e656]
      exact neg_pos.mpr (hneg 3470 (by decide))
    have e754 : evalLinear l754 x = signedMass w 4691 := eval_mask w 4691 l754 (by decide +kernel)
    have v862 : Valid t862 x := by
      refine push_valid 38 t754 ⟨negLinear l754, true⟩ x v754 ?_
      change 0 < evalLinear (negLinear l754) x
      rw [evalLinear_neg, e754]
      exact neg_pos.mpr (hneg 4691 (by decide))
    have e862 : evalLinear l862 x = signedMass w 4699 := eval_mask w 4699 l862 (by decide +kernel)
    have v863 : Valid t863 x := by
      refine push_valid 38 t862 ⟨l862, false⟩ x v862 ?_
      change 0 ≤ evalLinear l862 x
      rw [e862]
      exact hpos 4699 (by decide)
    exact solve863 x (fun j => hw.nonneg _) (weights_mass w hw) v863
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2 := W113Vega13.PhysicalCase.solution
