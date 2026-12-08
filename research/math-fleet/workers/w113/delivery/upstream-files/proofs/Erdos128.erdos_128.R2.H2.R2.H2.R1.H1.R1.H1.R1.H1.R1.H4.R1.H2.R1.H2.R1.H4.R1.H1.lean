import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
def t5302 := AffineClosure.negative t4450 l4450
def l5302 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t5500 := AffineClosure.negative t5302 l5302
def l5500 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t5501 := AffineClosure.positive t5500 l5500
def l5501 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5502 := AffineClosure.positive t5501 l5501
def l5502 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5503 := AffineClosure.positive t5502 l5502
def l5503 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5504 := AffineClosure.positive t5503 l5503
def l5504 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t5505 := AffineClosure.positive t5504 l5504
def t5506 := AffineClosure.negative t5504 l5504
def l5506 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t5507 := AffineClosure.positive t5506 l5506
def t5508 := AffineClosure.negative t5506 l5506
def t5509 := AffineClosure.negative t5503 l5503
def l5509 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5510 := AffineClosure.positive t5509 l5509
def l5510 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5511 := AffineClosure.positive t5510 l5510
def l5511 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t5512 := AffineClosure.positive t5511 l5511
def l5512 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t5513 := AffineClosure.positive t5512 l5512
def l5513 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t5514 := AffineClosure.positive t5513 l5513
def l5514 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t5515 := AffineClosure.positive t5514 l5514
def t5516 := AffineClosure.negative t5514 l5514
def t5517 := AffineClosure.negative t5513 l5513
def l5517 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t5518 := AffineClosure.positive t5517 l5517
def t5519 := AffineClosure.negative t5517 l5517
def t5520 := AffineClosure.negative t5512 l5512
def t5521 := AffineClosure.negative t5511 l5511
def t5522 := AffineClosure.negative t5510 l5510
def t5523 := AffineClosure.negative t5509 l5509
def l5523 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t5524 := AffineClosure.positive t5523 l5523
def l5524 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t5525 := AffineClosure.positive t5524 l5524
def t5526 := AffineClosure.negative t5524 l5524
def t5527 := AffineClosure.negative t5523 l5523
def l5527 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t5528 := AffineClosure.positive t5527 l5527
def t5529 := AffineClosure.negative t5527 l5527
def t5530 := AffineClosure.negative t5502 l5502
def l5530 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,-1,1,-1]
def t5531 := AffineClosure.positive t5530 l5530
def l5531 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,-1,1,1]
def t5532 := AffineClosure.positive t5531 l5531
def l5532 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t5533 := AffineClosure.positive t5532 l5532
def l5533 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t5534 := AffineClosure.positive t5533 l5533
def l5534 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t5535 := AffineClosure.positive t5534 l5534
def l5535 : Linear 13 := ![-1,1,-1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t5536 := AffineClosure.positive t5535 l5535
def t5537 := AffineClosure.negative t5535 l5535
def l5537 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5538 := AffineClosure.positive t5537 l5537
def t5539 := AffineClosure.negative t5537 l5537
def t5540 := AffineClosure.negative t5534 l5534
def l5540 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5541 := AffineClosure.positive t5540 l5540
def t5542 := AffineClosure.negative t5540 l5540
def t5543 := AffineClosure.negative t5533 l5533
def l5543 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5544 := AffineClosure.positive t5543 l5543
def t5545 := AffineClosure.negative t5543 l5543
def t5546 := AffineClosure.negative t5532 l5532
def l5546 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5547 := AffineClosure.positive t5546 l5546
def t5548 := AffineClosure.negative t5546 l5546
def l5548 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t5549 := AffineClosure.positive t5548 l5548
def l5549 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,1,1,1,-1]
def t5550 := AffineClosure.positive t5549 l5549
def t5551 := AffineClosure.negative t5549 l5549
def t5552 := AffineClosure.negative t5548 l5548
def l5552 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t5553 := AffineClosure.positive t5552 l5552
def l5553 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5554 := AffineClosure.positive t5553 l5553
def t5555 := AffineClosure.negative t5553 l5553
def t5556 := AffineClosure.negative t5552 l5552
def l5556 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t5557 := AffineClosure.positive t5556 l5556
def l5557 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t5558 := AffineClosure.positive t5557 l5557
def t5559 := AffineClosure.negative t5557 l5557
def t5560 := AffineClosure.negative t5556 l5556
def l5560 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5561 := AffineClosure.positive t5560 l5560
def l5561 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5562 := AffineClosure.positive t5561 l5561
def t5563 := AffineClosure.negative t5561 l5561
def t5564 := AffineClosure.negative t5560 l5560
def l5564 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5565 := AffineClosure.positive t5564 l5564
def t5566 := AffineClosure.negative t5564 l5564
def t5567 := AffineClosure.negative t5531 l5531
def l5567 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5568 := AffineClosure.positive t5567 l5567
def t5569 := AffineClosure.negative t5567 l5567
def l5569 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t5570 := AffineClosure.positive t5569 l5569
def l5570 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t5571 := AffineClosure.positive t5570 l5570
def t5572 := AffineClosure.negative t5570 l5570
def t5573 := AffineClosure.negative t5569 l5569
def l5573 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t5574 := AffineClosure.positive t5573 l5573
def t5575 := AffineClosure.negative t5573 l5573
def t5576 := AffineClosure.negative t5530 l5530
def l5576 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5577 := AffineClosure.positive t5576 l5576
def l5577 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,-1]
def t5578 := AffineClosure.positive t5577 l5577
def l5578 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t5579 := AffineClosure.positive t5578 l5578
def t5580 := AffineClosure.negative t5578 l5578
def t5581 := AffineClosure.negative t5577 l5577
def l5581 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t5582 := AffineClosure.positive t5581 l5581
def l5582 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t5583 := AffineClosure.positive t5582 l5582
def t5584 := AffineClosure.negative t5582 l5582
def t5585 := AffineClosure.negative t5581 l5581
def l5585 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t5586 := AffineClosure.positive t5585 l5585
def l5586 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t5587 := AffineClosure.positive t5586 l5586
def l5587 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5588 := AffineClosure.positive t5587 l5587
def t5589 := AffineClosure.negative t5587 l5587
def t5590 := AffineClosure.negative t5586 l5586
def t5591 := AffineClosure.negative t5585 l5585
def t5592 := AffineClosure.negative t5576 l5576
def l5592 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,1,-1,1]
def t5593 := AffineClosure.positive t5592 l5592
def l5593 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5594 := AffineClosure.positive t5593 l5593
def l5594 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t5595 := AffineClosure.positive t5594 l5594
def l5595 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t5596 := AffineClosure.positive t5595 l5595
def t5597 := AffineClosure.negative t5595 l5595
def l5597 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t5598 := AffineClosure.positive t5597 l5597
def t5599 := AffineClosure.negative t5597 l5597
def l5599 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t5600 := AffineClosure.positive t5599 l5599
def t5601 := AffineClosure.negative t5599 l5599
def t5602 := AffineClosure.negative t5594 l5594
def l5602 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t5603 := AffineClosure.positive t5602 l5602
def t5604 := AffineClosure.negative t5602 l5602
def l5604 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t5605 := AffineClosure.positive t5604 l5604
def l5605 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5606 := AffineClosure.positive t5605 l5605
def t5607 := AffineClosure.negative t5605 l5605
def t5608 := AffineClosure.negative t5604 l5604
def l5608 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5609 := AffineClosure.positive t5608 l5608
def l5609 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5610 := AffineClosure.positive t5609 l5609
def t5611 := AffineClosure.negative t5609 l5609
def l5611 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5612 := AffineClosure.positive t5611 l5611
def t5613 := AffineClosure.negative t5611 l5611
def t5614 := AffineClosure.negative t5608 l5608
def l5614 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t5615 := AffineClosure.positive t5614 l5614
def t5616 := AffineClosure.negative t5614 l5614
def t5617 := AffineClosure.negative t5593 l5593
def l5617 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,1,-1,1]
def t5618 := AffineClosure.positive t5617 l5617
def l5618 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t5619 := AffineClosure.positive t5618 l5618
def t5620 := AffineClosure.negative t5618 l5618
def t5621 := AffineClosure.negative t5617 l5617
def l5621 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5622 := AffineClosure.positive t5621 l5621
def t5623 := AffineClosure.negative t5621 l5621
def t5624 := AffineClosure.negative t5592 l5592
def l5624 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t5625 := AffineClosure.positive t5624 l5624
def t5626 := AffineClosure.negative t5624 l5624
def l5626 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t5627 := AffineClosure.positive t5626 l5626
def t5628 := AffineClosure.negative t5626 l5626
end W113Vega13.C00

namespace W113Vega13.C00.N5505
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5505
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5505.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x48da7,0x110102011100,[.raw 2 0x35dfd5f 8 0x13402012e020004]⟩,⟨2,0x292c2,0x110101011200,[.raw 2 0x35ddd7f 10 0x134020130020c020006]⟩,⟨2,87120,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,21603,0x1001010100210,[.raw 2 0x1f777f7 10 0x130020c040134020004]⟩,⟨2,68148,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,66358,0x110100001120,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,0x2bd82,0x110020000111,[.raw 2 0x35fffd5 22 0x133027d351934192e0128042632190a183217019611]⟩,⟨2,74456,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,35680,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5505.length) := [(59983,0,0),(0x1d4b3,0,1),(0x1d4a8,0,2),(0x1d4a0,0,3),(0x1d4c0,0,4),(0x1d4c3,0,5),(0x1d4c1,0,6),(0x1d4b0,0,7),(0x1d4ae,0,8),(0x1d4b3,0,9),(0x1d49d,0,10),(0x1d4b2,0,11),(0x25e98b,0,12),(0xa3311,0,24),(0x665a3,0,32),(0x164c08,0,34),(0x1adfb7,0,35),(49699,0,40),(0x21ebe,0,48),(0x1884a5,0,51),(0x176141,0,53),(59694,1,1),(0x1d7f5,1,2),(0x1d2b1,1,3),(0x1d202,1,4),(0x1d62b,1,5),(0x1d619,1,6),(0x1d444,1,7),(0x1d53c,1,8),(0x1d497,1,9),(0x1d5f3,1,10),(0x1d58c,1,11),(0x1d31f,1,12),(59630,2,2),(0x1d904,2,3),(0x1d89a,2,4),(0x1d14b,2,5),(0x1d49d,2,6),(0x1d239,2,7),(0x1d4d6,2,8),(0x1d56d,2,9),(0x1d49f,2,10),(0x1d4d4,2,11),(0x1d7f7,2,12),(0x683b92,2,53),(59645,3,3),(0x1d04a,3,4),(0x1d699,3,5),(0x1d483,3,6),(0x1d40f,3,7),(0x1d569,3,8),(0x1d75e,3,9),(0x1d541,3,10),(0x1d522,3,11),(0x1d6d9,3,12),(0x40e5f,3,24),(0x1ee569,3,29),(0x1afaf5,3,43),(59398,4,4),(0x1d81d,4,5),(0x1d4af,4,6),(0x1d4f0,4,7),(0x1d558,4,8),(0x1d5fe,4,9),(0x1d4f7,4,10),(0x1d555,4,11),(0x1d3af,4,12),(0x961ae,4,18),(0xb8b83,4,43),(59881,5,5),(0x1d557,5,6),(0x1d402,5,7),(0x1d456,5,8),(0x1d393,5,9),(0x1d407,5,10),(0x1d4d0,5,11),(0x1d42e,5,12),(59541,6,6),(0x1d790,6,7),(0x1d326,6,8),(0x1d395,6,9),(0x1d2ce,6,10),(0x1d43d,6,11),(0x1d417,6,12),(59365,7,7),(0x1d9df,7,8),(0x1d944,7,9),(0x1d5df,7,10),(0x1d46d,7,11),(0x1d6b8,7,12),(59693,8,8),(0x1d12e,8,9),(0x1d45d,8,10),(0x1d335,8,11),(0x1d1ae,8,12),(59563,9,9),(0x1d4ea,9,10),(0x1d3ec,9,11),(0x1d485,9,12),(59903,10,10),(0x1d400,10,11),(0x1d57f,10,12),(0x263bf,10,18),(0x41bf9,10,23),(73064,10,42),(0x1046bf,10,46),(0x23a1aa,10,47),(0x34430,10,48),(81268,10,53),(60088,11,11),(0x1d528,11,12),(0x2c7cda,12,12),(0xa8f44,12,23),(0x1d3110,12,36),(0x7be28,12,47),(0x303419,12,51),(0x4662c,15,53),(18939,18,29),(4580,18,36),(83704,18,51),(45198,21,21),(2452,21,40),(5735,22,24),(36615,22,40),(0x1ec1e,22,48),(92736,22,51),(0xffef2,22,53),(0x41dd9,23,24),(0x1881d,23,36),(0x2aa7d,23,49),(0x6a040,23,51),(0x8bc6e,24,35),(0x2f9d3,24,46),(0x63252,24,47),(73194,24,50),(0x7d2ad,24,53),(89625,25,29),(0xe0a71,25,36),(783,25,40),(7436,25,43),(4005,26,40),(0x5ce74,28,36),(0xe9ebb,29,36),(88463,29,43),(0x3bdd5,29,46),(0xe09fb,29,47),(0xb29f7,32,36),(0x34f20,32,53),(30425,33,40),(0x5c118,33,53),(0x228253,34,36),(8359,35,40),(11468,36,40),(0x5c173,36,46),(0xe036f,36,53),(3129,40,48),(6202,40,51),(26950,40,52),(0x4fb40,43,53),(0x34b8f,46,51),(0x1af83,46,52),(0x2eba4,47,49),(0x1a8867,47,51),(0x1110d3,49,53),(0x181357,51,53),(0xe8086,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(988,![0,27,-30,36,40,-24,-11,16,-20,-24,-8,-7,0]),(1022,![0,5,4,-5,12,27,3,-39,-34,-19,-23,40,1]),(648,![0,23,-5,-12,-7,7,-40,0,7,17,-23,-3,9]),(1151,![0,8,-27,5,15,-10,18,-40,28,25,4,2,15]),(521,![0,4,-19,-18,5,10,4,0,14,-9,-6,-4,-40])]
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
theorem conclusion : AffineWireTree.Solves t5505 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5505

namespace W113Vega13.C00.N5507
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5507
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5507.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xd12dbac7a5da62,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4db67b08eec54,0x1000120101100,[.raw 2 0x1fdf75f 21 0x1360205340532193001280821021d02190a0d1e11]⟩,⟨2,0x102f5576689c996,0x1000210101100,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩,⟨2,0x5c3adfbc5ad2b6,0x110101011201,[.raw 2 0x35ddd7d 10 0x1340200040130020c04]⟩,⟨2,0x385ad25031a8e4,0x110020001111,[.raw 2 0x35fff55 19 0x132020a360a3505340a2e061d0218020f0f0f]⟩,⟨2,0x1106a23d62ec0e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xb6b9a03bba474,0x110101011200,[.raw 2 0x35ddd7f 10 0x134020130020c020006]⟩,⟨2,0x4f3c281878ff28,0x110102011100,[.raw 2 0x35dfd5f 8 0x13402012e020004]⟩,⟨2,0x452ccb78c6cd54,0x1001010100210,[.raw 2 0x1f777f7 10 0x130020c040134020004]⟩,⟨2,0x30db969e0efc32,0x110020000111,[.raw 2 0x35fffd5 25 0x133020a340f2e282d02280a24021d12191618021714034115]⟩,⟨2,0x1e58c1a34a7866,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x8b983809609a2,0x1011011200011,[.raw 2 0x1d75ff5 10 0x12e020a020006012b02]⟩,⟨2,0x31c263575797ca,0x110102001110,[.raw 2 0x35dff57 6 0x12d02013502]⟩,⟨2,0xb05df9173120de,0x1001010100211,[.raw 2 0x1f777f5 10 0x130020c020006013402]⟩,⟨2,0x270f3d999232b2,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013602]⟩,⟨2,0x170bf600dd8416,0x111001210011,[.raw 2 0x357ddf5 31 0x5330a305a2302210a20021e141d061c021a0219081608130a0d4b1b013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5507.length) := [(0x2a76f511348986,0,40),(0x51d97cd1df9bd8,0,46),(0x105277930ef262c,1,18),(0x3f41f49b81766f0,3,13),(0x5abcca2548f88,3,15),(0x5bf9926fed0a498,3,24),(0xf2b7e2b3bdf18c,3,26),(0x6de56cbd88e014,3,29),(0x2b8a4ad167a6624,12,14),(0x263b2b741f3de30,12,17),(0x2b4f6cadb6eccc,12,26),(0x1553121033d1aa2,12,47),(0x1a6eadaf4a48c08,12,50),(0x644179408371f6,13,47),(0xc68301c2daa86e,14,45),(0x41eb62a8b2f7e0,14,48),(0x17330d6f52fa03c,15,54),(0xd9c10566f7115e,16,52),(0x119ffe23b8c11c,17,51),(0x8b23d287c3a858,18,22),(0xd2c26f508bbe20,18,29),(0x160e875d6d361c,18,33),(0xacea3ef9b3e974,18,34),(0x384871120f826a,18,45),(0x12852c1d6ccaab0,18,48),(0xb27b132b790b28,18,49),(0x4a29ecdcbd0aa,18,51),(0x97686d338a2a50,20,54),(0x8cc391ecfea442,21,54),(0x1cb60aa2d230f8,22,22),(0x119bac44209cb4,22,28),(0x14f1f5b5468e324,22,29),(0x41c669252c7518,22,34),(0x1667a63fbc0254,22,39),(0x167dd65795783a,22,45),(0x1247099ee1cba60,22,48),(0x1d2a697a69e95ae,22,51),(0x13233115f0d70f6,22,54),(0x228c8efc3ae5d0,23,29),(0x17dabbe2217b06e,24,46),(0x5ce9b75d1ea270,24,47),(0x3f19aa0f001560,24,50),(0x7b568ce06dadc,26,40),(0x565defc5eb3e3a,26,50),(0x6763e36d0544,28,29),(0x5dfb74cd3201c0,28,32),(0x2837a3c5b1d910,28,35),(0x20efd277c9dc04,28,48),(0x867f83ea311af4,29,29),(0x6f1a5b80bf7b88,29,33),(0x4da31a72fd6c4a,29,45),(0x1313db9b2669a6e,29,47),(0x1d3f075e6b93b7a,29,48),(0x1b55c8c250d4da4,29,52),(0x122b94f03ec538,32,32),(0x17d26d057090c5a,32,52),(0x9b48246b4d8b8,33,40),(0x397977181d98fb2,34,52),(0x205eb13251156e,35,40),(0x3960117eacc776a,35,52),(0x9009d53ce3fad4a,36,52),(0x2d04caa4b5cb4c0,36,53),(0x2b71def040314e,38,54),(0xee097db4e3e1d,39,48),(0x2bb4599ae858db,40,53),(0x73f6bb80ed4b5,42,48),(0x1b197d9c09e82,42,54),(0x31f3d0d1e38a281,43,43),(0xb388733303a1d2,43,50),(0x49cab7b0332e1da,45,52),(0xf711c9e36d3c0e,46,51),(0x62a726569360ebd,46,52),(0x2dc50913c71d1e2,47,51),(0x1e8bf0427c3a90e,48,48),(0x61e8d1ff522a0d0,49,50),(0x2b48354fbac7fb7,50,50)]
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
theorem conclusion : AffineWireTree.Solves t5507 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5507

namespace W113Vega13.C00.N5508
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5508
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5508.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2a13e,0x1001010100120,[.raw 2 0x1f777df 12 0x130020c0401360224020306]⟩,⟨2,67141,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x20270,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,75118,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,11045,0x110101010021,[.raw 2 0x35dddfd 12 0x1360224040130020c020306]⟩,⟨2,0x1bb3e,0x1001010101120,[.raw 2 0x1f7775f 12 0x130020c0203060136022404]⟩,⟨2,0x27393,0x110101011021,[.raw 2 0x35ddd7d 12 0x13602240203060130020c04]⟩,⟨2,0x1df3f,0x110020000111,[.raw 2 0x35fffd5 25 0x133020a340f2e282d02280a24021d12191618021714034115]⟩,⟨2,7420,0x110101011200,[.raw 2 0x35ddd7f 10 0x134020130020c020006]⟩,⟨2,58011,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,80405,0x110102001110,[.raw 2 0x35dff57 6 0x12d02013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5508.length) := [(14284,0,0),(28689,0,1),(28363,0,2),(28554,0,3),(28838,0,4),(28217,0,5),(28611,0,6),(28729,0,7),(28525,0,8),(28413,0,9),(0x238d6f,0,10),(28454,0,11),(28524,0,12),(0x43985,0,32),(0x1d724a,0,34),(30665,0,40),(0x2a17f7,0,46),(14424,1,1),(28285,1,2),(28702,1,3),(29114,1,4),(28035,1,5),(28577,1,6),(28864,1,7),(28515,1,8),(28404,1,9),(28463,1,10),(28258,1,11),(28543,1,12),(14459,2,2),(28315,2,3),(27795,2,4),(29140,2,5),(28610,2,6),(28032,2,7),(28677,2,8),(28749,2,9),(28696,2,10),(28841,2,11),(28498,2,12),(0x40850f,2,36),(14407,3,3),(29058,3,4),(28165,3,5),(28425,3,6),(28941,3,7),(28463,3,8),(28393,3,9),(0x4e802d,3,10),(28244,3,11),(28572,3,12),(0x32112,3,49),(0x7b143,3,52),(15132,4,4),(27217,4,5),(28447,4,6),(29396,4,7),(28389,4,8),(27964,4,9),(28125,4,10),(27864,4,11),(28455,4,12),(0x1a9283,4,36),(14790,5,5),(28548,5,6),(27862,5,7),(28636,5,8),(28930,5,9),(28774,5,10),(29047,5,11),(28614,5,12),(14255,6,6),(28509,6,7),(28502,6,8),(28541,6,9),(28562,6,10),(28563,6,11),(28508,6,12),(14539,7,7),(28361,7,8),(28285,7,9),(28393,7,10),(28176,7,11),(28557,7,12),(14256,8,8),(28515,8,9),(28560,8,10),(28631,8,11),(28554,8,12),(14350,9,9),(28625,9,10),(28746,9,11),(28509,9,12),(14293,10,10),(28703,10,11),(28551,10,12),(0x23528b,10,47),(0x3c638,10,50),(14398,11,11),(28519,11,12),(14692,12,12),(5560,12,15),(0x590ab,12,21),(0x77e06,12,22),(26143,12,23),(0x1f457,12,24),(0x840db,12,28),(0x2f0c0,12,49),(0x1eb348,12,52),(24223,13,29),(0x62f30,14,46),(0x232d8,14,51),(81807,17,51),(89384,18,49),(0x7da38,18,51),(0x3b420,18,52),(0x3f3f8,21,36),(56155,21,51),(2282,22,39),(0x3077e,22,43),(92767,22,45),(24179,22,46),(0x1aafb,22,48),(16994,22,49),(0x260e5,22,51),(0x439e4,24,34),(0x15fe1c,24,35),(0xd7f79,24,36),(45965,24,40),(5362,24,42),(0xc477a,24,45),(0x4902f,24,46),(2423,25,40),(1622,26,40),(52316,29,29),(0x2b690,29,36),(12447,29,40),(0x52d00,29,47),(0x6d4b4,29,49),(0x2898c,29,52),(42852,29,53),(0x1b5d5,31,51),(1848,32,36),(157,32,51),(30900,33,36),(19468,33,40),(0x399af,34,52),(57574,36,49),(0x255d6b,36,52),(0x3ca24,36,53),(0x7ee5b,36,54),(426,42,51),(0x3b7b9,43,43),(0x513bd,45,45),(0x2aa94,45,48),(0x2c4af,45,50),(0x9a517,45,51),(0xcbd03,45,52),(0x3342d,46,52),(14494,47,54),(0x147699,49,50),(0x132406,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(132,![9,15,-20,14,40,-31,-1,23,-5,-12,-7,-17,0]),(35621,![0,0,1,2,-1,0,-4,1,0,2,-1,0,0]),(3637,![0,1,0,-1,0,1,-1,-1,4,-3,-1,-1,40]),(45947,![2,1,-2,1,3,-4,-1,1,1,1,-1,0,0]),(2677,![24,7,-23,13,25,-40,-7,15,10,10,-10,2,0]),(1684,![4,5,13,18,6,5,-11,-19,-14,-14,-40,29,1]),(0x1e80c,![1,-2,0,4,-1,1,-2,1,0,0,2,0,0])]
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
theorem conclusion : AffineWireTree.Solves t5508 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5508

namespace W113Vega13.C00.N5515
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5515
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5515.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x94803586f595571a6e0,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b02053a053905360f340533052e0f2d0128060e060d2815]⟩,⟨2,0xdb28b3c84f3fe0ee8a0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x754a96c503728de9d80,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x38ee9c2d9cf08352a1a0,0x1001010100210,[.raw 2 0x1f777f7 8 0x130020c04013502]⟩,⟨2,0x21b6d92f1a6518ef100,0x1001010111021,[.raw 2 0x1f7757d 10 0x1340204020306013902]⟩,⟨2,0x3982db74e424e4bdc0,0x1010100120,[.raw 2 0x3f777df 12 0x1300201360224020a020308]⟩,⟨2,0x661b1e769f7f3bf83c0,0x110101000120,[.raw 2 0x35ddfdf 10 0x1390201340204020306]⟩,⟨2,0xc0d2f20dfeb190aa620,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020134020404]⟩,⟨2,0x2045b3def874802e9a60,0x110102000110,[.raw 2 0x35dffd7 8 0x139020137020004]⟩,⟨2,0x5483667afa66b9d6a00,0x100101011201,[.raw 2 0x37ddd7d 10 0x138020130020c020a06]⟩,⟨2,0x12d0302bafc1becdc300,0x110101011201,[.raw 2 0x35ddd7d 8 0x135020130020c04]⟩,⟨2,0xc28b00fdd6efb978240,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13402012a012901280127012614214620141a01af11]⟩,⟨2,0x35821520aa6f0f738aa0,0x1211011000011,[.raw 2 0x1d75ff5 25 0x53a053905360f340533052e0f2d0128060e060d2815012b02]⟩,⟨2,0x60e6b87f751b1c29c80,0x10110101120,[.raw 2 0x3dd775f 12 0x1300224020a020308013602]⟩,⟨2,0x23c0adbe5549fbdb8220,0x110020000111,[.raw 2 0x35fffd5 26 0x13302029337192e01fa2d0929012832240a1d6e18641704a613]⟩,⟨2,0x16b7e6a56b72b29e68e0,0x1101001010021,[.raw 2 0x177ddfd 12 0x1360201300224020a020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5515.length) := [(0x405557e4d70252259100,3,56),(0xaaa3f3a4f5522b927fc0,10,31),(0x221ff290e7f2fc950c08,10,40),(0x21b1d7833368294e3cbe0,10,56),(0x262665fcb41fa2e8de40,12,24),(0x265ef6fc52858e9e2440,13,29),(0x4cfe389196699c5580,13,49),(0x361f84e58146ea336cc0,13,51),(0xa7fc5bd1afcfe089800,13,54),(0x72c23b2ba15867c5100,13,55),(0x77616a1d0fcfb285d5d0,13,58),(0x1469b2c14a958df7cd80,14,29),(0x7f0c056b2aa0681951c0,14,36),(0x3a271b9765316e263ae0,15,49),(0x878465a640a2b45780,15,51),(0x198649a5113b679765c0,16,51),(0x1d3e4869ca9ae354fc30,16,58),(0x4743a62caf9ecbee0a80,20,58),(0x1bef5a26fd463106e28,21,40),(0x2feffbf8434dcec9eb40,21,52),(0x3a8d3200296bf0d9d120,22,51),(0x2349e23d910adbd7e340,23,29),(0x1ea12fd564326a4ad54,23,40),(0x2c6ee3a7f009f117e6e0,23,55),(0x64f21b4729e3c46e240,24,24),(0x108bfef3f543d318368,24,40),(0x4d52be1970efcf617a40,24,46),(0x5f8fd75fe35f4242fa80,24,52),(0x4ddc8ab979a6f2fd8b40,24,57),(0x8b9e68c3156b054babf0,24,58),(0x11d49cc77f5e3d8dfd00,25,29),(0x3402ca47155a8044e5c,25,40),(0x36b80e1a32b01da656a0,26,51),(0x19ad21be519ef2435e20,28,52),(0x145ce27d1691a12b54c0,29,31),(0x469e4415ed7b4f8202,29,40),(0x31bfbfa34c2bb63918e0,29,46),(0x2d5d5ca3ca6b9a2acc80,29,49),(0x660f7761c6263d31ec00,29,55),(0x21653c75c00bcff02840,29,56),(0x386d9331f569b47ba6f0,29,58),(0xc45688f64cbdbf6fa90,30,58),(0x1e77e46883d5449e68e,31,40),(0x4e13d03bc6c296a0590,31,58),(0x2eb90e5b04401b8c4640,32,32),(0x1ee4900e86059167ad6,32,40),(0x6205b9cc956f609580,36,38),(0x169f9548a05c6a65afcc,36,40),(0x57fd600e9fb00e7ff220,36,49),(0x211d9d716428ae0f59f00,36,53),(0x1baa11eaa0dd074628e0,36,54),(0xdd21fef6d310c613980,38,52),(0x91ec1a7a1b7c26a9148,39,58),(0x216beadbbb4fc1b1bc,40,40),(0x159bf3838e43687397f1,40,48),(0x768dbf07ffc26e742ec,40,51),(0xc986ad9314a7cf78d0d,40,57),(0x3a03298fb89c4b7a3eb0,43,43),(0x570f25305332163ba9f0,45,53),(0x508e256d9944196f8890,45,56),(0x1acfe1264270382c41ee8,46,58),(0x1ecbdfaa75768d7b31b0,47,55),(0x5f40bf0c2b234e85ced0,48,48),(0x1297bfb03997b9278680,48,52),(0x2c691561208f3168d6880,48,57),(0x1b1d33ca4a9f954a550,48,58),(0x3470f29a128f59659eb0,50,50),(0x6ba7da6bd8af94867dd0,50,51),(0x3c21e2bc66b6e86702c0,50,53),(0x3c4412fcfc693a425880,50,56),(0xd1267881aec1d4bacd40,51,54),(0x225ed5a341e6c6b2ffa0,52,56),(0x7d04b8e4164980033dc0,54,54),(0x90370ec0ce241d3715d0,55,55),(0x13cdb5384921e9d330d80,57,57),(0xb2eb0f4a4afd5491f48,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5515 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5515

namespace W113Vega13.C00.N5516
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5516
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5516.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,85780,0x110101011201,[.raw 2 0x35ddd7d 8 0x135020130020c04]⟩,⟨2,0x30ac5,0x1001010200110,[.raw 2 0x1f77fd7 14 0x130020c04013a020a0203020008]⟩,⟨2,79781,0x1001010201110,[.raw 2 0x1f77f57 14 0x130020c020306013a020a020006]⟩,⟨2,65175,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x1c4d2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x18d0a,0x110102000110,[.raw 2 0x35dffd7 8 0x139020137020004]⟩,⟨2,0x1f32e,0x110101000120,[.raw 2 0x35ddfdf 10 0x1390201340204020306]⟩,⟨2,24356,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,25302,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,35976,0x210010000111,[.raw 2 0x3df7fd5 12 0x13302013a020c0209020308]⟩,⟨2,8666,0x1100101011021,[.raw 2 0x17ddd7d 12 0x13602240203060130020a04]⟩,⟨2,53086,0x1110101011021,[.raw 2 0x15ddd7d 12 0x1360224020a020308013002]⟩,⟨2,77159,0x1101001010021,[.raw 2 0x177ddfd 12 0x1360201300224020a020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5516.length) := [(11430,0,0),(24274,0,1),(23332,0,2),(23952,0,3),(23493,0,4),(23297,0,5),(24120,0,6),(24502,0,7),(23607,0,8),(24198,0,9),(23796,0,10),(23800,0,11),(24461,0,12),(11857,1,1),(24900,1,2),(23442,1,3),(23299,1,4),(24473,1,5),(23220,1,6),(23232,1,7),(23679,1,8),(23070,1,9),(23382,1,10),(23220,1,11),(22673,1,12),(0x5a1de,1,51),(12451,2,2),(23224,2,3),(23403,2,4),(23329,2,5),(23518,2,6),(23530,2,7),(23675,2,8),(23622,2,9),(23674,2,10),(23224,2,11),(23603,2,12),(11328,3,3),(23958,3,4),(24236,3,5),(23798,3,6),(23258,3,7),(24015,3,8),(23961,3,9),(24804,3,10),(23706,3,11),(24131,3,12),(0x2563f,3,14),(0x296d58,3,35),(20090,3,38),(0x3cad8b,3,49),(0x10a92d,3,55),(11531,4,4),(23470,4,5),(24717,4,6),(24683,4,7),(24180,4,8),(23713,4,9),(23925,4,10),(23545,4,11),(23568,4,12),(10948,5,5),(24469,5,6),(24847,5,7),(24628,5,8),(24877,5,9),(23899,5,10),(23523,5,11),(24216,5,12),(11703,6,6),(23018,6,7),(23086,6,8),(23261,6,9),(23674,6,10),(24450,6,11),(24043,6,12),(11269,7,7),(23315,7,8),(23454,7,9),(24052,7,10),(24330,7,11),(23879,7,12),(11523,8,8),(23654,8,9),(23465,8,10),(24210,8,11),(24112,8,12),(11789,9,9),(23516,9,10),(23861,9,11),(23319,9,12),(0x24fa30,9,36),(11502,10,10),(24124,10,11),(23585,10,12),(0x2dba1,10,40),(19241,10,45),(0x44374,10,47),(0xc87a3,10,48),(0x3a3cd,10,52),(0x3d42e4,10,56),(0x363fe2,10,57),(11798,11,11),(23767,11,12),(11471,12,12),(0x17bcc0,12,24),(0x118804,12,29),(0x18ad1,13,55),(0xa5f33,14,36),(0x40fb6,14,50),(4104,16,24),(0x1d5f9,16,51),(0x2ffd8,18,51),(90765,20,48),(0x530d5,22,36),(0x3e1ac,24,34),(25,24,39),(15875,24,40),(0x8267c,24,45),(0x42f41,24,46),(46691,24,49),(0x70bd2,24,50),(65940,24,55),(0x7ac24,24,58),(0x30bf4,26,49),(0x44169,26,51),(8497,29,40),(0x9070b,29,47),(83912,29,49),(26789,29,54),(0xa27d7,29,55),(0x5e623,31,51),(26991,32,40),(0x310b0,33,49),(0xbbf38,34,48),(0xce1bf,35,36),(0x26a04,35,50),(40684,36,38),(39213,36,40),(0x14f3a4,36,49),(0x18873,36,55),(0x129e48,36,56),(374,40,40),(23665,40,48),(63264,40,53),(21126,40,55),(0x692b6,43,57),(0x57765,45,48),(0x1da0c,45,51),(0x477cc,48,49),(0x615fb,48,57),(40391,49,50),(0xae7da,49,52),(0x66934,49,54),(0x399b9,50,54),(0x56d94,50,55),(0x36185,51,52),(0x6a910,51,54),(0x1b31f1,52,55),(0x6c202,54,55),(0x2ebd8,55,55),(0x200be3,56,58),(0xf0bed,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(434,![26,-40,-3,2,-27,7,23,17,31,-11,5,-18,-40]),(847,![21,-19,4,-8,16,40,-22,-32,-16,-19,-2,11,-10]),(1215,![40,0,-3,21,31,-39,-8,-16,18,13,-7,13,-9]),(23499,![0,2,3,2,-2,0,1,-4,2,-2,1,-1,1]),(625,![5,18,3,2,-21,16,-40,-3,15,37,-6,-19,-12]),(1292,![8,0,-14,-40,7,-3,5,-14,15,13,37,-6,13])]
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
theorem conclusion : AffineWireTree.Solves t5516 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5516

namespace W113Vega13.C00.N5518
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5518
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5518.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1b885,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,52814,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,84382,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x25951,0x1001010200110,[.raw 2 0x1f77fd7 14 0x130020c04013a02240223020a08]⟩,⟨2,84970,0x110101011201,[.raw 2 0x35ddd7d 8 0x135020130020c04]⟩,⟨2,39968,0x1010101120,[.raw 2 0x3f7775f 14 0x1390130012d0601360224020a06]⟩,⟨2,49635,0x1002010100110,[.raw 2 0x1ff77d7 10 0x130020c04013a020a04]⟩,⟨2,5521,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,23934,0x110121000110,[.raw 2 0x35ddfd7 12 0x1310130012c022408013902]⟩,⟨2,57653,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020134020404]⟩,⟨2,21462,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13901310130022408012c02]⟩,⟨2,91501,0x1001010112001,[.raw 2 0x1f775fd 6 0x13902012d02]⟩,⟨2,32954,0x112101011001,[.raw 2 0x35ddd7d 10 0x13a020a040130020c04]⟩,⟨2,17758,0x1110101010021,[.raw 2 0x15dddfd 14 0x1360224020a0601390130012d06]⟩,⟨2,2714,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,5088,0x1001010110021,[.raw 2 0x1f775fd 8 0x134020404012d02]⟩,⟨2,39260,0x1101001010021,[.raw 2 0x177ddfd 14 0x1360201390130012d0224020a0a]⟩,⟨2,45640,0x110020000111,[.raw 2 0x35fffd5 26 0x13302029337192e01fa2d0929012832240a1d6e18641704a613]⟩,⟨2,78037,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013901310130022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5518.length) := [(10409,0,0),(19897,0,1),(20907,0,2),(20746,0,3),(20192,0,4),(21533,0,5),(20761,0,6),(20719,0,7),(20486,0,8),(20491,0,9),(20635,0,10),(20611,0,11),(20128,0,12),(0xdb537,0,51),(11027,1,1),(20808,1,2),(20963,1,3),(21603,1,4),(19622,1,5),(19708,1,6),(20190,1,7),(20761,1,8),(20666,1,9),(20654,1,10),(20840,1,11),(21723,1,12),(0x11bbc5,1,49),(10562,2,2),(20081,2,3),(20827,2,4),(21013,2,5),(21007,2,6),(19610,2,7),(20315,2,8),(20178,2,9),(20420,2,10),(20814,2,11),(20709,2,12),(11233,3,3),(20920,3,4),(20474,3,5),(18936,3,6),(20847,3,7),(20558,3,8),(20941,3,9),(20556,3,10),(21131,3,11),(20434,3,12),(0x37610d,3,49),(10657,4,4),(20020,4,5),(19798,4,6),(20297,4,7),(20594,4,8),(20713,4,9),(20507,4,10),(20837,4,11),(21408,4,12),(11115,5,5),(21065,5,6),(19781,5,7),(20012,5,8),(20169,5,9),(20329,5,10),(20896,5,11),(19752,5,12),(11356,6,6),(21307,6,7),(20947,6,8),(20516,6,9),(20907,6,10),(19926,6,11),(20182,6,12),(11156,7,7),(21416,7,8),(21389,7,9),(21206,7,10),(20392,7,11),(20351,7,12),(10485,8,8),(20980,8,9),(20875,8,10),(20432,8,11),(20733,8,12),(10533,9,9),(20898,9,10),(20571,9,11),(20804,9,12),(10399,10,10),(20455,10,11),(20599,10,12),(0x767ff,10,14),(0x19373,10,22),(0x25be8b,10,36),(48575,10,40),(0x7f71f,10,45),(0x3e77f,10,58),(10387,11,11),(20673,11,12),(10847,12,12),(98581,12,48),(0x35bb8,22,36),(0x26940,24,32),(0x2881d,24,34),(0x2b413,24,36),(51675,24,43),(0x9da9c,24,45),(7929,24,49),(0xfcce0,24,52),(0x58bb4,24,57),(13801,29,29),(0x8ef46,29,36),(47249,29,45),(0x25e42,29,46),(0x1d153,29,54),(0x4722b,29,55),(0x93b13,29,58),(9726,31,45),(86774,32,32),(0x412b9,32,36),(7014,32,40),(70824,32,56),(5777,33,40),(0x63b2e,33,52),(44298,36,42),(0x75671,36,45),(0x176764,36,48),(0x2b35a4,36,49),(0x41450,36,51),(0xb21c3,36,53),(0x111b45,36,58),(8895,38,45),(27903,40,48),(70925,40,53),(0x3b7b7,43,43),(0x2db76,43,49),(0x27025,43,56),(0xe4b2c,45,45),(0x33675,45,46),(0x17d1c8,45,48),(0x1812f8,45,51),(0x6e9c5,45,55),(27746,46,49),(0x612c5,46,58),(0x2cbd7,47,49),(0x52acc,47,51),(0xcd22d,48,52),(0x3ed6b,49,52),(0x738ab,49,54),(0x3149c,49,56),(91617,49,58),(61164,50,51),(0x3e789,51,51),(0xc6ca7,51,52),(0xb5f49,51,54),(0x43955,51,56),(0xa5dc7,51,58),(0x13e0f8,52,55),(0xd4a15,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(460,![15,-34,6,-25,-25,27,40,5,-1,-7,2,-8,-24]),(788,![9,0,18,5,4,31,-18,-40,-21,-16,-14,11,-2]),(1131,![13,-18,-18,40,-10,11,-21,16,0,7,2,8,-25]),(1107,![40,10,-30,-4,11,-21,18,-22,-3,6,-4,16,-9])]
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
theorem conclusion : AffineWireTree.Solves t5518 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5518

namespace W113Vega13.C00.N5519
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5519
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5519.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x27e00,0x110020000111,[.raw 2 0x35fffd5 26 0x13302029337192e01fa2d0929012832240a1d6e18641704a613]⟩,⟨2,0x1dfb4,0x110101011201,[.raw 2 0x35ddd7d 8 0x135020130020c04]⟩,⟨2,29059,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1bfbc,0x1010010101120,[.raw 2 0x1df775f 33 0x13a0139012d060f380a360f34142f0f2d0a2b0a240221141d04190a1804134119]⟩,⟨2,93096,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,38994,0x1010100120,[.raw 2 0x3f777df 14 0x1300201390136012d0224020a0a]⟩,⟨2,34883,0x1010101120,[.raw 2 0x3f7775f 14 0x1390130012d0601360224020a06]⟩,⟨2,43089,0x1000120111100,[.raw 2 0x1fdf55f 25 0xa3a05390538053705320531052b1e24021908181e15012c02]⟩,⟨2,38192,0x1001020111001,[.raw 2 0x1f7f57d 12 0x1390201310130012c022408]⟩,⟨2,52,0x1001020111100,[.raw 2 0x1f7f55f 12 0x1390131013006012c022404]⟩,⟨2,36140,0x101101211001,[.raw 2 0x375dd7d 29 0xa300f2f0f2b0521011e0d1c011b021a061701130a1201113c19013a02]⟩,⟨2,0x27871,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,73310,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,50528,0x1101001010021,[.raw 2 0x177ddfd 14 0x1360201390130012d0224020a0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5519.length) := [(11018,0,0),(22065,0,1),(22225,0,2),(21685,0,3),(22262,0,4),(22322,0,5),(22313,0,6),(22090,0,7),(22364,0,8),(21874,0,9),(21939,0,10),(21911,0,11),(21937,0,12),(10899,1,1),(22160,1,2),(22060,1,3),(22009,1,4),(21677,1,5),(22360,1,6),(22903,1,7),(22647,1,8),(22593,1,9),(22576,1,10),(21590,1,11),(22228,1,12),(11104,2,2),(22634,2,3),(21858,2,4),(22013,2,5),(21723,2,6),(22111,2,7),(21797,2,8),(22560,2,9),(22251,2,10),(22455,2,11),(22474,2,12),(10485,3,3),(22304,3,4),(22161,3,5),(22577,3,6),(22141,3,7),(23037,3,8),(21886,3,9),(21621,3,10),(21501,3,11),(21902,3,12),(0x17f12c,3,36),(0x23400f,3,49),(11099,4,4),(21499,4,5),(22508,4,6),(22847,4,7),(22395,4,8),(22434,4,9),(22760,4,10),(21746,4,11),(22106,4,12),(11421,5,5),(22126,5,6),(22294,5,7),(22198,5,8),(22001,5,9),(22210,5,10),(22292,5,11),(21489,5,12),(11101,6,6),(22032,6,7),(21640,6,8),(21790,6,9),(22284,6,10),(22260,6,11),(22001,6,12),(0x108da1,6,45),(10659,7,7),(21488,7,8),(21311,7,9),(21542,7,10),(22228,7,11),(22075,7,12),(10483,8,8),(21955,8,9),(22112,8,10),(22912,8,11),(22479,8,12),(11009,9,9),(21542,9,10),(22452,9,11),(22632,9,12),(0x1ffa87,9,58),(10741,10,10),(21960,10,11),(22137,10,12),(45591,10,24),(0x4c9576,10,36),(0x1541c7,10,55),(11064,11,11),(22119,11,12),(11355,12,12),(0xbeb97,12,51),(69207,14,45),(0x1c6eb,14,51),(0x389ec,18,58),(9077,22,24),(4810,22,40),(0x6c49b,22,43),(0x30291,22,48),(35193,22,51),(0x21fe3,22,55),(0x3924b,22,58),(27585,24,24),(29519,24,36),(4684,24,40),(18913,24,43),(0x2ba09,24,58),(41794,26,51),(0x1f25c,27,45),(0x286ac,29,36),(2675,29,40),(0x67591,29,44),(66666,29,45),(0x7ab3b,29,47),(0x337d5,29,49),(0xa53f2,29,53),(24488,32,32),(72442,32,36),(0x1e411,32,45),(0x539ec,33,49),(0x20be1,35,51),(46106,36,48),(0x718e1,36,49),(0x27ec1,36,53),(0x114920,36,55),(12660,38,45),(2618,38,58),(48807,40,48),(41835,40,53),(0x1dd2c,40,56),(84042,40,58),(0xa858f,43,43),(0x36056,43,49),(0x47f9e,43,51),(0xba997,43,56),(0x80388,43,58),(0xaa77c,45,45),(1174,45,47),(0x1b283d,45,48),(0x203b2,45,49),(0x3827a,45,51),(0x199049,45,56),(0x29ae9c,45,58),(94741,46,51),(0x9a2b5,48,52),(0x16ddb4,49,52),(0x87ad8,49,54),(32628,49,56),(0x8ae67,50,51),(0xcb36c,51,52),(0x67b4f,51,54),(0x134181,51,56),(0x169303,51,58),(0x30eb8,53,55),(0x542f0,54,56),(0x3f956,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(63173,![1,2,-1,2,2,1,-2,-3,-4,-2,-1,2,1]),(22,![6,24,-8,23,16,7,-16,-29,-40,-17,-11,21,8]),(110,![3,22,-20,9,40,-26,25,21,-7,-22,15,-38,-10]),(595,![9,-14,-14,3,-10,40,9,5,-5,-26,-1,-1,-40]),(2203,![16,-12,-19,40,-19,-9,-7,24,-15,23,36,12,2])]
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
theorem conclusion : AffineWireTree.Solves t5519 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5519

namespace W113Vega13.C00.N5520
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5520
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5520.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,65509,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340131012b06012c02]⟩,⟨2,0x20a71,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020134020404]⟩,⟨2,0x30a7a,0x110101011201,[.raw 2 0x35ddd7d 10 0x1350201340131013006]⟩,⟨2,0x24270,0x1010101120,[.raw 2 0x3f7775f 12 0x13002030401360224020a06]⟩,⟨2,74214,0x110101011120,[.raw 2 0x35ddd5f 27 0xa380a370a310a300f2d0a2b0a240c21021d0218040d2317013402]⟩,⟨2,10117,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013402]⟩,⟨2,6142,0x1011010200011,[.raw 2 0x1d77ff5 10 0x134020a04012b020604]⟩,⟨2,0x20fbf,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1340131012c06012b02]⟩,⟨2,0x211c2,0x210010000111,[.raw 2 0x3df7fd5 32 0x133023238643732364b31322e192d7d2b01280427281d14185a120a1002de1b]⟩,⟨2,92182,0x110020000111,[.raw 2 0x35fffd5 26 0x13302029337192e01fa2d0929012832240a1d6e18641704a613]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5520.length) := [(2776,0,0),(5902,0,1),(6248,0,2),(6602,0,3),(6281,0,4),(5121,0,5),(5136,0,6),(6118,0,7),(6197,0,8),(5801,0,9),(6035,0,10),(5895,0,11),(6484,0,12),(0x30722b,0,56),(2965,1,1),(6022,1,2),(5932,1,3),(5953,1,4),(5747,1,5),(5800,1,6),(5900,1,7),(5783,1,8),(5773,1,9),(5873,1,10),(5833,1,11),(5934,1,12),(0x1e4f94,1,51),(2741,2,2),(4890,2,3),(5325,2,4),(6746,2,5),(6662,2,6),(5455,2,7),(5289,2,8),(5899,2,9),(5516,2,10),(5800,2,11),(5021,2,12),(2324,3,3),(5622,3,4),(7028,3,5),(6690,3,6),(5209,3,7),(4924,3,8),(5778,3,9),(4996,3,10),(6090,3,11),(5001,3,12),(0xd370f,3,24),(0x47d97,3,48),(0xb49ad,3,49),(0xd9dac,3,51),(0x1715b3,3,53),(3059,4,4),(6174,4,5),(5810,4,6),(5584,4,7),(5347,4,8),(5756,4,9),(5341,4,10),(6101,4,11),(5734,4,12),(2332,5,5),(5009,5,6),(6439,5,7),(6770,5,8),(5844,5,9),(6615,5,10),(5627,5,11),(6741,5,12),(2622,6,6),(6385,6,7),(6641,6,8),(6003,6,9),(6572,6,10),(5559,6,11),(6457,6,12),(2718,7,7),(5509,7,8),(5892,7,9),(5506,7,10),(5959,7,11),(5326,7,12),(2704,8,8),(5958,8,9),(5492,8,10),(5868,8,11),(5131,8,12),(2918,9,9),(5901,9,10),(5774,9,11),(5844,9,12),(2758,10,10),(5869,10,11),(5162,10,12),(0x40132,10,45),(0x1b5aa6,10,47),(2969,11,11),(6039,11,12),(2561,12,12),(0x21770,12,49),(0x9d93b,12,51),(0x19162,13,51),(0x36164,14,51),(0x2a239,14,56),(44689,18,56),(8871,21,40),(11787,22,24),(0x2bf25,22,32),(17995,22,40),(0x3ee6f,22,45),(0x1cfc0,22,47),(0x3c519,22,49),(0x4b6ed,22,51),(0x27458,23,49),(13546,23,51),(17062,24,24),(0xb1640,24,45),(25163,24,46),(0x18dae,24,47),(0x22a28,24,50),(80702,24,52),(63752,24,54),(0xb1f4c,24,56),(0x1daeb,25,29),(40379,27,29),(85063,29,29),(37239,29,31),(18980,29,32),(0xa5eaa,29,36),(5204,29,40),(0x86f89,29,46),(0x65a03,29,47),(0x7cdb6,29,49),(51928,29,51),(0xdc144,29,53),(0x2c95b,29,55),(0x6ec81,31,51),(0x25d09,32,36),(0x4be07,32,43),(79387,32,45),(12713,33,40),(12897,36,38),(0x24f42e,36,48),(0x2c6f02,36,49),(0x34b007,36,53),(0x9d0dd,36,55),(20139,40,48),(6719,40,49),(19368,40,53),(21650,42,56),(0x5b8a0,43,45),(0x8039f,43,48),(0x18ee45,43,53),(0xdfbc1,45,45),(0x1b65b6,45,56),(0xb7297,47,53),(0x4eba0,48,56),(0x4f553,49,52),(0x4cde2,49,53),(52060,51,52),(17265,51,54),(0x5c366,52,56),(0x5be0c,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(36004,![0,1,1,2,1,1,-3,-4,-3,2,0,3,0]),(34488,![1,-1,-2,1,-2,4,1,0,-1,-1,1,0,-4]),(108,![13,-18,5,-36,15,14,28,-12,-22,-40,-33,19,14]),(1368,![23,-24,-25,0,18,-1,10,40,-3,-9,20,-24,-5]),(720,![22,7,-17,13,40,-8,-25,-9,-23,-15,-27,19,15]),(97261,![0,1,-1,4,0,2,-1,-1,0,-1,1,-1,-4]),(316,![23,3,-30,-40,-13,40,31,-21,-28,1,-24,6,-33]),(1920,![11,-12,0,4,15,-26,40,-31,18,-22,25,29,-5])]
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
theorem conclusion : AffineWireTree.Solves t5520 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5520

namespace W113Vega13.C00.N5521
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5521
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5521.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,24743,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020134020a020606]⟩,⟨2,85370,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340131012c06]⟩,⟨2,53519,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040134020604]⟩,⟨2,0x22632,0x110101011201,[.raw 2 0x35ddd7d 10 0x1350201340131013006]⟩,⟨2,0x41144,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020134020404]⟩,⟨2,0x27ede,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340131012b06012c02]⟩,⟨2,0x2b245,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1340131012c06012b02]⟩,⟨2,49522,0x1001010100210,[.raw 2 0x1f777f7 10 0x1340131013006013502]⟩,⟨2,13400,0x1010100120,[.raw 2 0x3f777df 12 0x1300201360224020a020308]⟩,⟨2,25773,0x1101001010021,[.raw 2 0x177ddfd 12 0x1360201300224020a020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5521.length) := [(4366,0,0),(7240,0,1),(6288,0,2),(6428,0,3),(7223,0,4),(7008,0,5),(7243,0,6),(6553,0,7),(6034,0,8),(5204,0,9),(7122,0,10),(7125,0,11),(6751,0,12),(3503,1,1),(6590,1,2),(6798,1,3),(7061,1,4),(6504,1,5),(6943,1,6),(6901,1,7),(6546,1,8),(6502,1,9),(7031,1,10),(7199,1,11),(6857,1,12),(3903,2,2),(7427,2,3),(5629,2,4),(7309,2,5),(5680,2,6),(6847,2,7),(7463,2,8),(7258,2,9),(6705,2,10),(6712,2,11),(6733,2,12),(4448,3,3),(6668,3,4),(6194,3,5),(6302,3,6),(6988,3,7),(7100,3,8),(7217,3,9),(0x3a3a04,3,10),(7576,3,11),(6100,3,12),(0x439cc,3,15),(0x26f55,3,24),(0x58424,3,32),(10292,3,38),(0x115c68,3,43),(0x3c415e,3,45),(0x20d550,3,48),(0x3e54e0,3,49),(0x12d473,3,51),(0xa4058,3,55),(4660,4,4),(6594,4,5),(7832,4,6),(6294,4,7),(5805,4,8),(6446,4,9),(6418,4,10),(7352,4,11),(6860,4,12),(4486,5,5),(6318,5,6),(5520,5,7),(7044,5,8),(6385,5,9),(6234,5,10),(6072,5,11),(6780,5,12),(4440,6,6),(6859,6,7),(6568,6,8),(6648,6,9),(6922,6,10),(6808,6,11),(6589,6,12),(0x7ec1d,6,29),(0x239108,6,55),(4136,7,7),(7107,7,8),(7480,7,9),(7880,7,10),(6927,7,11),(7186,7,12),(3798,8,8),(7614,8,9),(6832,8,10),(6426,8,11),(6795,8,12),(4220,9,9),(6885,9,10),(6612,9,11),(7028,9,12),(0x8ff62,9,36),(3933,10,10),(6537,10,11),(7350,10,12),(0x44bca,10,18),(0x2d271,10,23),(0x42cbf,10,32),(6616,10,40),(0x97875,10,46),(0xea340,10,47),(3785,11,11),(6685,11,12),(3751,12,12),(4002,18,24),(2561,22,40),(0x49d2d,22,52),(0x66b4a,22,55),(0xb4bb7,24,35),(28602,24,40),(0x196f7,24,43),(0xdb5ab,24,45),(0x20d74,24,49),(0x9a673,24,52),(31784,24,54),(43338,24,55),(11537,25,29),(7818,25,40),(30448,29,32),(0x21ca1,29,33),(0x85934,29,36),(0x1f39c,29,45),(0x919c8,29,47),(0x1f137,29,50),(40451,29,51),(0x323fb,32,32),(0xf1a79,32,36),(4043,32,40),(0x236e4,32,52),(0x56c52,32,55),(40397,33,40),(5557,36,38),(0x2794c,36,43),(0xc0f76,36,48),(0x114416,36,49),(0x61199,36,51),(0x13c87a,36,55),(11557,40,51),(39112,40,53),(27178,43,49),(0x66bcc,45,48),(0x429a7,45,49),(0x61f89,45,55),(49491,47,49),(0x2d5af,48,52),(0x1cd942,48,55),(0x1bca42,49,52),(37923,49,54),(0x1d10b1,49,55),(0x4b28d,50,50),(59453,50,51),(0x8d008,50,55),(0xb1f7c,51,52),(28893,52,53),(0x86ebb,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1353,![14,6,-5,1,40,15,-18,-17,-23,-20,-7,6,1]),(8,![19,-8,2,-17,-13,40,25,-14,9,-20,6,-34,-20]),(97849,![1,0,-2,-2,-1,3,-2,4,-3,4,-4,-3,0]),(0x387e7,![1,0,0,0,1,3,0,-4,0,-2,-3,0,-1]),(146,![11,-2,1,-1,6,33,2,-40,-4,-18,-31,3,-10]),(82008,![0,0,2,0,3,-2,-3,-1,-1,0,-2,2,4]),(984,![28,10,-33,-17,32,-21,40,2,-21,-21,8,10,1]),(498,![17,2,1,-40,-18,18,-14,2,-3,-14,19,-14,22]),(3668,![4,1,1,3,-3,-1,-2,1,-1,-3,1,2,-1]),(559,![40,9,12,32,-26,-14,-20,9,-7,-32,6,20,-13])]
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
theorem conclusion : AffineWireTree.Solves t5521 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5521

namespace W113Vega13.C00.N5522
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5522
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5522.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2e81e,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201340131012c06]⟩,⟨2,98966,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020134020a020606]⟩,⟨2,0x34e0d,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020134020404]⟩,⟨2,97997,0x110101011201,[.raw 2 0x35ddd7d 10 0x1350201340131013006]⟩,⟨2,97504,0x10120101100,[.raw 2 0x3ddf75f 25 0x136020f341931192f0a2b0a24021d041a04190218080d2315]⟩,⟨2,26282,0x10110201100,[.raw 2 0x3dd7f5f 23 0x1360214340f31052f052b14230221041d021902110f13]⟩,⟨2,0x1cf0f,0x110020000111,[.raw 2 0x35fffd5 33 0x1330205360a31052f5a2e0f2d01283c2416200e1d2c182017140d01820301aa1b]⟩,⟨2,77166,0x1010100210,[.raw 2 0x3f777f7 10 0x1300201350134013106]⟩,⟨2,11511,0x1001010100210,[.raw 2 0x1f777f7 10 0x1340131013006013502]⟩,⟨2,33461,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1340131012c06012b02]⟩,⟨2,13051,0x1101021010011,[.raw 2 0x177ddf5 25 0xf341931192f0a2b0a24021d041a04190218080d2315013602]⟩,⟨2,10942,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13402012a012901280127012614214620141a01af11]⟩,⟨2,7495,0x1011011200011,[.raw 2 0x1d75ff5 10 0x134020a020606012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5522.length) := [(2667,0,0),(3988,0,1),(3555,0,2),(4148,0,3),(4682,0,4),(5468,0,5),(6066,0,6),(4715,0,7),(5056,0,8),(3267,0,9),(5432,0,10),(3628,0,11),(4169,0,12),(2183,1,1),(4571,1,2),(4096,1,3),(3908,1,4),(4106,1,5),(4752,1,6),(5335,1,7),(5748,1,8),(5393,1,9),(5656,1,10),(4014,1,11),(4447,1,12),(2498,2,2),(4031,2,3),(3551,2,4),(3847,2,5),(4267,2,6),(5387,2,7),(6162,2,8),(6111,2,9),(5635,2,10),(3982,2,11),(4821,2,12),(2329,3,3),(4445,3,4),(3762,3,5),(5158,3,6),(5970,3,7),(5142,3,8),(5367,3,9),(6122,3,10),(3787,3,11),(4080,3,12),(0x33fb5,3,24),(0x6e7df,3,29),(0x805b0,3,48),(50277,3,49),(0x98258,3,51),(0xcbba3,3,52),(2332,4,4),(4384,4,5),(5814,4,6),(5733,4,7),(4917,4,8),(4386,4,9),(6103,4,10),(3564,4,11),(3835,4,12),(3079,5,5),(5986,5,6),(4060,5,7),(5449,5,8),(2836,5,9),(5000,5,10),(3635,5,11),(4538,5,12),(2592,6,6),(3531,6,7),(3171,6,8),(2700,6,9),(3334,6,10),(5406,6,11),(4649,6,12),(0x14fe8e,6,29),(2214,7,7),(2862,7,8),(5323,7,9),(3283,7,10),(6168,7,11),(4928,7,12),(1819,8,8),(4350,8,9),(2335,8,10),(6597,8,11),(5596,8,12),(3573,9,9),(4402,9,10),(5854,9,11),(4855,9,12),(95386,9,45),(0x5380f,9,52),(1042,10,10),(6890,10,11),(5401,10,12),(0xa56f1,10,24),(1405,11,11),(4292,11,12),(2205,12,12),(0x1f1287,12,49),(0x1442f0,12,50),(0x10a1d4,12,53),(53220,14,54),(45686,18,43),(0x18a08,18,49),(0x3ee6b,18,54),(0x39d05,22,36),(1484,22,40),(0x66f2e,22,45),(0x1dabd,22,50),(41933,22,51),(0x28a43,22,52),(39152,22,54),(0xe84b0,24,35),(5565,24,40),(0x9fbc2,24,45),(0x58898,24,49),(0x4e82f,24,52),(0x85f57,24,54),(25731,25,29),(28270,26,29),(10383,26,40),(0x1ed2e,29,33),(0x1d6b7,29,35),(93149,29,36),(0x1c9f8,29,43),(57105,29,45),(0x24298,29,47),(0x1d32d,29,49),(0x324dd,29,50),(24160,33,40),(0x66f32,33,49),(88165,33,51),(0x15f8cb,34,53),(0xe642a,35,36),(0x98ef2,35,51),(0x700b1,36,48),(0x133ee7,36,49),(34211,40,53),(0x9ee88,43,43),(0x8fe2e,43,45),(0x7c191,43,48),(0xaf006,43,53),(0xda5d7,45,45),(0x3913c,45,48),(0xa61bf,45,49),(0x3cfbd,45,51),(0xd2adb,45,53),(0x133ec8,45,54),(0x68a28,46,53),(0xed774,47,49),(0x70863,47,51),(0x201ff8,48,52),(0x75f80,49,50),(0x159ebe,49,52),(0x9ba59,50,51),(0x30d1f,51,53),(0xc46fe,52,53),(0xc1b76,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(26224,![1,1,-2,0,4,0,1,1,-2,-3,0,-2,0]),(525,![12,-6,-1,-30,-23,38,15,-25,28,-40,1,-10,0]),(661,![11,12,21,10,7,15,-21,-25,-28,-19,-35,40,0]),(1064,![28,-13,-30,7,25,20,33,-2,-21,-40,1,-11,-11]),(28781,![0,2,1,2,-2,2,0,-4,3,-2,-2,0,-2]),(513,![10,18,10,29,32,-4,-18,-15,-39,10,-40,26,19]),(17031,![3,4,0,0,-1,-4,1,-1,-1,0,3,2,0]),(84,![31,40,-5,-4,-14,-36,10,-9,-9,-5,29,17,-4])]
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
theorem conclusion : AffineWireTree.Solves t5522 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5522

namespace W113Vega13.C00.N5525
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5525
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5525.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x471cb,0x110101000120,[.raw 2 0x35ddfdf 10 0x1370201340204020306]⟩,⟨2,590,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020134020404]⟩,⟨2,0x26d27,0x110101011120,[.raw 2 0x35ddd5f 17 0x535052d042102200218020d0a0d013402]⟩,⟨2,5330,0x1011010200011,[.raw 2 0x1d77ff5 10 0x134020a04012b020604]⟩,⟨2,25848,0x1001010100021,[.raw 2 0x1f777fd 17 0x134020535052d042102200218020d0a0d]⟩,⟨2,98537,0x1011010200010,[.raw 2 0x1d77ff7 12 0x135020a04012b0206020006]⟩,⟨2,0x1c34e,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013402]⟩,⟨2,13713,0x110020000111,[.raw 2 0x35fffd5 17 0x133020535052d022002180417020d0a0d]⟩,⟨2,0x46d6e,0x1210010000111,[.raw 2 0x1df7fd5 23 0x13401330131060535052f0420021d021802120a030a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5525.length) := [(16900,0,0),(34357,0,1),(34455,0,2),(34747,0,3),(34330,0,4),(34922,0,5),(34578,0,6),(34828,0,7),(34706,0,8),(34589,0,9),(35421,0,10),(34080,0,11),(33804,0,12),(0x2740c,0,13),(85019,0,40),(0x1f0af0,0,53),(17215,1,1),(34597,1,2),(34723,1,3),(34424,1,4),(34492,1,5),(34647,1,6),(34772,1,7),(34926,1,8),(34487,1,9),(34744,1,10),(34249,1,11),(34394,1,12),(17368,2,2),(34659,2,3),(34462,2,4),(34475,2,5),(34543,2,6),(34638,2,7),(34762,2,8),(34430,2,9),(34596,2,10),(34369,2,11),(34472,2,12),(17261,3,3),(34525,3,4),(34272,3,5),(34547,3,6),(34603,3,7),(34690,3,8),(34552,3,9),(34332,3,10),(34481,3,11),(34737,3,12),(0x128914,3,29),(0x906680,3,35),(17381,4,4),(35070,4,5),(34440,4,6),(34195,4,7),(33957,4,8),(34558,4,9),(34735,4,10),(34976,4,11),(34305,4,12),(17512,5,5),(34370,5,6),(33757,5,7),(33475,5,8),(34515,5,9),(34067,5,10),(35654,5,11),(34875,5,12),(17301,6,6),(34700,6,7),(34800,6,8),(34563,6,9),(34577,6,10),(34336,6,11),(34554,6,12),(17562,7,7),(35429,7,8),(34601,7,9),(34371,7,10),(33868,7,11),(34842,7,12),(17968,8,8),(34586,8,9),(34525,8,10),(33372,8,11),(34699,8,12),(17314,9,9),(34582,9,10),(34549,9,11),(34579,9,12),(0x18306c,9,43),(16771,10,10),(34943,10,11),(35455,10,12),(0x758d8,10,18),(51365,10,40),(0x1b7457,10,45),(0x130f84,10,47),(0x2b9f8c,10,55),(17677,11,11),(34074,11,12),(16896,12,12),(0xd379a,12,49),(0x1852d0,12,51),(0x3b0d59,12,53),(0xaff00,13,49),(0x3170f,13,51),(0x6c661,14,36),(29845,15,51),(30776,18,29),(15450,20,49),(0x630c9,20,51),(0x2d4ef,21,51),(0x54be4,21,53),(0x3767e,22,24),(0x19388,22,45),(0x4a73b,22,49),(0x8b6c9,22,50),(0x68024,22,54),(0x567c9,22,55),(0x33e75,23,49),(37328,24,24),(0x3cf73,24,28),(0x2f7ba,24,43),(0x1fb27,24,45),(0x10f43a,24,49),(0x984ff,24,51),(0x3a0d8,24,53),(0x69b4a,24,55),(70912,25,29),(0x7a689,25,51),(0x884e5,25,53),(0x1f880,26,51),(0x4d0e6,26,53),(80272,28,29),(0x2c0fc,29,32),(60585,29,33),(0x96a84,29,35),(4154,29,40),(0x68cc1,29,45),(0x71f24,29,47),(0x28c92,29,49),(0x9fdb2,29,54),(0xe3be7,31,49),(0x7a1ea,31,51),(3664,32,40),(11519,33,40),(0x7067b,33,49),(58767,33,53),(0x1b01b,35,40),(0x8a38a,35,50),(0x1ff67,36,40),(59222,36,47),(0xa427d,36,49),(0x18c2af,36,54),(0x8333a,36,55),(84314,40,54),(41033,40,55),(0x2077c,43,43),(0x77ae4,43,45),(0x13254e,43,55),(0x1065b5,49,52),(0xaadb4,49,53),(0x1bcea,49,54),(0xb3748,51,51),(0x218491,53,54),(0x41f2b,53,55),(0x1803b8,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(89958,![0,2,-2,1,4,-1,1,2,-2,-3,0,-2,0]),(57051,![1,-1,-1,-4,-2,3,3,-1,1,-4,1,-1,1]),(1040,![4,9,5,5,-17,-30,7,26,40,1,0,-34,4]),(31186,![4,1,0,-1,1,-2,0,-1,0,0,-4,2,4]),(737,![36,8,2,-9,8,-21,1,-8,-1,0,-40,17,36])]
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
theorem conclusion : AffineWireTree.Solves t5525 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5525

namespace W113Vega13.C00.N5526
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5526.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,950,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1360134013106012b02]⟩,⟨2,71879,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013702]⟩,⟨2,0x21b5f,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013502]⟩,⟨2,0x195be,0x110101211101,[.raw 2 0x35ddd5d 17 0x192b01280a2102200a150a001e0d013502]⟩,⟨2,0x19c01,0x1011010200011,[.raw 2 0x1d77ff5 10 0x134020a04012b020604]⟩,⟨2,81182,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201360134013106]⟩,⟨2,53318,0x1011010200010,[.raw 2 0x1d77ff7 12 0x135020a04012b0206020006]⟩,⟨2,0x1ad8c,0x110101020110,[.raw 2 0x35ddfd7 23 0x53505330f310a300a2402210220041d02190f13013702]⟩,⟨2,41958,0x110101001120,[.raw 2 0x35ddf5f 27 0x12d020a370a3505340a330a310a241422061d041a081902182317]⟩,⟨2,4456,0x111021000110,[.raw 2 0x357dfd7 31 0x23362d3523322d313230232f0f2d02260e200e1d0a0e060d6e190137022404]⟩,⟨2,34440,0x210010000111,[.raw 2 0x3df7fd5 17 0x133020535052d022002180412020d0a0d]⟩,⟨2,57632,0x110020000111,[.raw 2 0x35fffd5 17 0x133020535052d022002180417020d0a0d]⟩,⟨2,0x300c1,0x1210010000111,[.raw 2 0x1df7fd5 23 0x13401330131060535052f0420021d021802120a030a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5526.length) := [(12122,0,0),(24195,0,1),(24184,0,2),(24190,0,3),(24220,0,4),(24227,0,5),(24178,0,6),(24226,0,7),(24164,0,8),(24236,0,9),(24211,0,10),(24196,0,11),(24238,0,12),(28497,0,29),(32488,0,40),(0xcffb7,0,53),(0x54543d,0,55),(12171,1,1),(24301,1,2),(24159,1,3),(24181,1,4),(24122,1,5),(24265,1,6),(24135,1,7),(24217,1,8),(24141,1,9),(24277,1,10),(24259,1,11),(24149,1,12),(12140,2,2),(24228,2,3),(24213,2,4),(24118,2,5),(24207,2,6),(24116,2,7),(24302,2,8),(24117,2,9),(24242,2,10),(24296,2,11),(24136,2,12),(0x43426,2,29),(0x178338,2,45),(0x3339b5,2,53),(12126,3,3),(24229,3,4),(24192,3,5),(24167,3,6),(24210,3,7),(24244,3,8),(24217,3,9),(24213,3,10),(24242,3,11),(24200,3,12),(12107,4,4),(24228,4,5),(24197,4,6),(24235,4,7),(24200,4,8),(24229,4,9),(24167,4,10),(24193,4,11),(24227,4,12),(12117,5,5),(24204,5,6),(24244,5,7),(24207,5,8),(24242,5,9),(24218,5,10),(24237,5,11),(24218,5,12),(12121,6,6),(24207,6,7),(24227,6,8),(24203,6,9),(24211,6,10),(24218,6,11),(24213,6,12),(0x124cb0,6,29),(12116,7,7),(24210,7,8),(24249,7,9),(24210,7,10),(24218,7,11),(24250,7,12),(12106,8,8),(24195,8,9),(24214,8,10),(24192,8,11),(24206,8,12),(12124,9,9),(24196,9,10),(24212,9,11),(24245,9,12),(16879,10,10),(24201,10,11),(24208,10,12),(0x71bfc,10,24),(0x512cf,10,28),(0x29980e,10,36),(70124,10,40),(0x1e3314,10,54),(12096,11,11),(24218,11,12),(12123,12,12),(0x2e02de,12,49),(0x4ffaa,12,52),(0x465feb,12,53),(0x36337,13,51),(0x1f568,14,49),(0xb0fc7,14,51),(89440,15,51),(0x597eb,17,49),(0x33da5,18,29),(0x5bdce,20,51),(26559,21,29),(0x37487,21,45),(0x1b722,21,51),(33215,22,24),(50053,22,29),(7592,22,40),(0xfda57,22,45),(0x5bee8,22,51),(0x2bd38,22,54),(0x33d14,23,51),(0x20811,24,24),(81875,24,43),(0x737f7,24,45),(0x84a68,24,49),(66717,25,36),(0x331fc,26,51),(94849,29,31),(0x575a4,29,33),(0x5a713,29,35),(0x76fec,29,45),(73630,29,47),(66906,29,48),(0x3c144,29,54),(0xa3342,31,49),(41008,31,51),(0x87a4f,32,45),(0xad43f,33,36),(29115,33,40),(0x2d130,33,45),(0x104547,33,49),(0xde794,33,51),(0x100349,33,53),(84210,35,36),(0x64dfd,36,36),(81920,36,40),(0xadf9b,36,46),(0x1c1149,36,49),(0x2386fd,36,51),(0x26588,36,52),(0x12839a,36,53),(0x2b1d14,36,54),(39985,40,54),(9980,40,55),(0x53353,43,43),(0xd95dd,45,48),(0xba45d,45,49),(0x7c306,47,49),(54077,47,53),(0x27123f,49,52),(0x288b46,52,53),(0x26f5e6,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(58373,![1,3,-3,3,2,-1,1,0,-2,-4,0,-2,1]),(0x1fb2d,![2,-1,-1,-2,-2,1,4,1,1,-2,1,-1,2]),(16307,![3,2,3,2,-1,-4,2,0,-1,3,-3,-1,3])]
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
theorem conclusion : AffineWireTree.Solves t5526 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5526

namespace W113Vega13.C00.N5528
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5528.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x3e3fa58963ebae01fe6f68,0x210010000111,[.raw 2 0x3df7fd5 31 0x1330201e1367d2e04270126321d281c28170a12018211280d01fa0304bf17]⟩,⟨2,0x40c65dc7335ef31d3277a,0x1011011000211,[.raw 2 0x1d75ff5 8 0x137020604012b02]⟩,⟨2,0x49481006d8cf6f6648a122,0x110101001120,[.raw 2 0x35ddf5f 17 0x12d0205360533021d0419021802160a0d]⟩,⟨2,0x43d476523b5450c37be254,0x2011010000111,[.raw 2 0x3d77fd5 8 0x137020136020604]⟩,⟨2,0x424361d532c6ef5728ee5a,0x110020000111,[.raw 2 0x35fffd5 17 0x133020535052d022002180417020d0a0d]⟩,⟨2,0x25fb05365ed37ffc941a,0x110101211101,[.raw 2 0x35ddd5d 17 0x192b01280a2102200a150a001e0d013502]⟩,⟨2,0x7fe2f84755e7ad50317580,0x1001010200010,[.raw 2 0x1f77ff7 17 0x13502192b01280a2102200a150a001e0d]⟩,⟨2,0xa99b502aa5fe7631897fe,0x2001010100010,[.raw 2 0x3f777f7 8 0x135020131020004]⟩,⟨2,0x3db9364fce281655ca542,0x1210010000110,[.raw 2 0x1df7fd7 31 0x13501330131060a300f2f0f2b0421021f0e1c021a06170213081202113c17]⟩,⟨2,0x1d43575c08497107d67c42,0x1011010000121,[.raw 2 0x1d77fdd 25 0x137020f3619350a2f052e0c210820021e021d021a04171915]⟩,⟨2,0x3245c53c8f23999bba8b8,0x110121011101,[.raw 2 0x35ddd5d 19 0xa330531052c02210220021804170a0f013502]⟩,⟨2,0x385734004efebca313c7ea,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013402]⟩,⟨2,0x15b519d720ef91990a2840,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b020a37193405330f310a2f052e142d01280a23021d040e060d2d19]⟩,⟨2,0x27a65963c90e1a65e1d098,0x1001010101021,[.raw 2 0x1f7777d 25 0x134020304053505330f310a300a2402210220041d02190f13]⟩,⟨2,0x3e1112fe97e269f0a628d8,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340131012b06012c02]⟩,⟨2,0x25bf1f73c477c643b2aa9e,0x1001010110021,[.raw 2 0x1f775fd 17 0x5360533021d0419021802160a0d012d02]⟩,⟨2,0xb13201cb8ab6798cb4bf2,0x110101010120,[.raw 2 0x35ddddf 25 0x53505330f310a300a2402210220041d02190f130134020304]⟩,⟨2,0xbc75609cecb2968fb533e,0x1211011000011,[.raw 2 0x1d75ff5 29 0xa37193405330f310a2f052e142d01280a23021d040e060d2d19012b02]⟩,⟨2,0x13835a0465703183a1387e,0x1201011000011,[.raw 2 0x1f75ff5 21 0x1340131012f06053605330420021d021802160a0d]⟩,⟨2,0xd5058d2424070045f805a,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,0xa1c62f480bc8bcb22008,0x1010100111120,[.raw 2 0x1ddf55f 17 0xa3705360a35042104200217050d012f02]⟩,⟨2,0xe9ae19e8bbbbb1e2de37c,0x101011000021,[.raw 2 0x3775ffd 17 0x12f020a3705360a35042104200217050d]⟩,⟨2,0xd5058d2424070045f805a,0x1101010000021,[.raw 2 0x1777ffd 19 0x1370136012f0605370a35042104200217050b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5528.length) := [(0x24942031eae348783ab4fe,0,40),(0x5a72724d6430396d2e23a,3,39),(0x1cb59492d6717d92c53194,13,13),(0x4a43b77f07b1b5e5981e58,13,33),(0xf2ce5b73890764d040f0a,14,49),(0x56cfb9698b4fdc0efd4724,15,51),(0x2c513e2cda9b224ada21c0,16,33),(0x31cbe9f9ed83158dc1c6a,17,53),(0x126e96cea5cf003c3a79104,17,54),(0xd21634d7920c8b2fff048,18,18),(0x3c4f0a8d4541d7da5e7502,18,47),(0xdbdff4484497f5d42bb7a,18,49),(0x9225cf1069d32af1d4166,19,47),(0x9bf991c24d6e4d7288175a,19,49),(0x344fef49027f9e02d854e4,20,23),(0xb260eacf2c77fd45cedec,20,24),(0x1eaf4cd064934bbd3010ec,20,33),(0x20b371050f719c77b63e40,21,24),(0x1354757dad226c5d02d0de,21,53),(0x104adde59b7b33fc72d430,22,24),(0x6e5414cf15cd71171903a,22,40),(0x101a5f99764345e2a0439e,22,50),(0x3a07fd0f2efb703b37b47c,22,54),(0x2bd1ed82ca1be0fa952700,23,29),(0xde7f3d25836557607ff56,23,40),(0x3e132ea8fa641afa3885dc,24,25),(0x1bfc0137fe5e9cf9638a00,24,28),(0xce6ea15542dad29af0118,24,29),(0x4e9a528e698aec2ed32f24,24,30),(0x37679275871800d8ae28a0,24,33),(0x55da6cec2641e93a81732,24,39),(0x40475485b72029e7d733a0,25,25),(0x1d714feb17bd4975e705b0,25,29),(0x32da27012f032e818aac0,25,40),(0x921bfbfa2d389d7af94c,25,41),(0x8186874d9a7cb3438871de,25,53),(0x310985d66849755441778,26,29),(0xd4f194129af3861948e2,26,40),(0x1360ce2ec9cc7356f24245a,26,53),(0x1012e8c8158a3f695f4afa8,26,54),(0xe96eefa2fe91e40ea106ee,26,55),(0x199246855ecd6b0d607c66,28,53),(0x238ec45a3c65cda5ec5b68,29,29),(0x1ca037f01c354124e86cdc,29,31),(0xe7767b84f9ef2266fc794,29,33),(0xf0ba551050da168f3f21fe,29,47),(0x23ce474793717670915278,31,31),(0xbc0d55aa72832ecc498206,31,55),(0x4eef308550a2c88ad97ae4,32,32),(0x1285f0b03414e20668193a,32,40),(0x97d1db1e556ed839ba376,32,42),(0x459520a9aa88df83b4c14,33,39),(0x7b220d2d5ad0d8ac5c790,33,40),(0xffc2826a18cb1456728a,33,55),(0x1407d42fba54a88a6df676,36,38),(0xa728b3cea2b6e7d5b18dc,36,41),(0x69d59fad403c98fc2c13e,38,48),(0x11f755efe3ede2bf38e5fb,38,55),(0x1750cba54662d35a3237f5,39,45),(0xb202bc1bde6cf4a567d3c,39,47),(0x204578bca5486433b4d7e4,39,55),(0xcb9160470e2590e70dffb,40,51),(0x57ff7aae566a192723222,40,55),(0x2ffd95e67ee39a0d78466,41,48),(0x73a574c04b19d9eba72d8,41,51),(0x126b259153aae7a30b542e,41,55),(0x4862dee717cf37f7ef17d,42,49),(0x14e5d21cbd6994dfcead5e,42,53),(0x104202061060831a1d4dc58,50,50)]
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
theorem conclusion : AffineWireTree.Solves t5528 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5528

namespace W113Vega13.C00.N5529
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5529
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5529.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x27d03935590ec0c8,0x110101011120,[.raw 2 0x35ddd5f 17 0x535052d042102200218020d0a0d013402]⟩,⟨2,0x249423be27513dca,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013502]⟩,⟨2,0x4a4dd60639a0b82,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13401310130060137020a020006]⟩,⟨2,0x13bfaf8b9ad3fe8a,0x1011010200110,[.raw 2 0x1d77fd7 23 0xa35053305310220021d0218021602150a110137020004]⟩,⟨2,0x1244c7fdf5ba594c,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5360533021d0218021604150a0d013702]⟩,⟨2,0x7c13567ca8b64b2,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340131012b06012c02]⟩,⟨2,0x170180eb21ab0b16,0x1211010000111,[.raw 2 0x1d77fd5 17 0x5360533021d02180216040e0a0d013702]⟩,⟨2,0x11fa2f091f3e4540,0x110101001120,[.raw 2 0x35ddf5f 17 0x12d0205360533021d0419021802160a0d]⟩,⟨2,0x1d42b857559f9b1e,0x110020000111,[.raw 2 0x35fffd5 17 0x133020535052d022002180417020d0a0d]⟩,⟨2,0xa38f9a154b2e08e,0x1001121111000,[.raw 2 0x1f5d57f 17 0x535052d022002180417020d0a0d013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5529.length) := [(0x2b1ac0970154ae40,0,40),(0x110d61a6857083510,0,53),(0x8315cd9888f4fefc,0,54),(0x3237dff23556da198,2,53),(0x29e4e162d526ed9f6,2,54),(0x1a0a048eba2cde718,3,24),(0xcb210e6608b12998,3,29),(0x45bb638748c41a38,9,24),(0x1675bff8d72a76ac,10,14),(0x1065b68441329d20,10,23),(0x8e340077e63af734,12,14),(0x71c6967fb7726c0,14,21),(0x2ca422b8b5dd8a0,14,24),(0x1c45db7ed85697ea,14,29),(0x2de6315cace7beec,14,36),(0x1a1f44f78ba0ae64,14,49),(0x6fdf44413320044c,14,51),(0xe15f47f3833dff4a,14,53),(0xb44f77cd9b7d28,17,24),(0x2bb1844dcb27b094,17,51),(0x3ec5429a486098ce,19,49),(0x328fd0a3be973dea,20,49),(0x177ad7e712104d0,21,29),(0x446661d8e6c705b2,21,51),(0x4e7523c3cefbd8de,21,53),(0x1842c380baf108dc,22,22),(0x10e00215ec66f50e,22,29),(0xcb8e3caf56789a8,22,31),(0x2312744c3f5d8e84,22,36),(0xd963a32686576,22,40),(0x794adcda5b333764,22,45),(0x7ccf34872b5cf200,22,51),(0x293607cb814c978c,23,25),(0x2836cf3008223ab4,23,29),(0x63eb8885d8849942,23,49),(0x333253d0167788d8,23,51),(0x9013c0547ad9d1c,24,26),(0x1a4b6d9b7b5a8b0c,24,33),(0x49756dfc73185e8,24,38),(0x6d99bdee1d3e50dc,24,45),(0x4139b1aca549038,24,47),(0x10692d3ee6ede146,24,48),(0x561fa2edf86eb6cc,24,49),(0x59ba4d7476af4fc8,24,50),(0xe8d7aa543d5e8c0,25,29),(0x15d61286c840f5ea,26,29),(0x2b962a9fdcda4e14,28,36),(0x370b516bf8788492,28,45),(0x2c88fa7a8e446af2,28,51),(0x1154ee955e2c2444,29,31),(0x321cca2df9ab3bf0,29,33),(0x3b92732548c0a1f,29,38),(0x734c09223b1ae34f,29,45),(0x58f2f86efeeb7ed9,29,47),(0x11081d6f25da6775,29,48),(0xbb05570cb176d8f8,31,49),(0x4dcf864282a4b27c,32,36),(0x30f6b43d6e208da,32,40),(0x606cda4303aa5f8,32,43),(0x66f0b9c8fd1febfe,32,45),(0x190be6f3d580d016,32,47),(0x4a250098a541b330,33,36),(0x11a0efffea93472,33,40),(0x166618e28a55846,33,47),(0xe2fe446018133726,33,49),(0xd59f9f7335224fd0,33,51),(0x47bfd93bd32ed32c,33,53),(0x314908c1037350b26,36,48),(0x18568e6413ec97ac0,36,49),(0xc1b81515ccbcfa04,36,50),(0x31eeb4c85a15f64,38,51),(0x6b1651432dad8d6,39,51),(0x283322dd87a4be5,42,48),(0x303da6004b101ad,45,50),(0x5de78aff5c51926d,47,51),(0x6f35f0b944d4001,47,54),(0xfd6d7890d9623a6,49,52),(0x4170ccbf1e47bfd8,49,54),(0xe4866f800a0fbcec,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x18e59289b6d84bb0,![0,1,0,1,2,0,-3,-3,-4,0,-3,4,1]),(0x294946a63bee1c,![28,-1,-32,-16,38,-16,2,-10,34,-17,-9,8,-40])]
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
theorem conclusion : AffineWireTree.Solves t5529 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5529

namespace W113Vega13.C00.N5536
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5536.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2bfe75bf417f614180,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020c04012c02]⟩,⟨2,0x439a9ade7a98a49668,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b021e3905350a340f2f0128081d021704140412180e0a0d5517]⟩,⟨2,0x4d9a9770dd9644da58,0x1001010100120,[.raw 2 0x1f777df 23 0x130020c040a39053805310a2f052b0421041d02170f11]⟩,⟨2,0x171904fb8a091ca7e8,0x1001010200110,[.raw 2 0x1f77fd7 41 0x130020c0404d83903c23805ee3403c23202ac2b0129362801822102e8206e1d02b61c02ac190fb719]⟩,⟨2,0x6abfce0e99993e144,0x1001010200111,[.raw 2 0x1f77fd5 40 0x1380130012f020c0801fa390f345f330f316e2f7d2b02290a281e241a2101bc20441d0c1904c41b]⟩,⟨2,0x432771913790347bb0,0x111021000011,[.raw 2 0x357dff5 8 0x12c020137020c04]⟩,⟨2,0x67b397bab25dfd05e,0x110010001121,[.raw 2 0x35f7f5d 29 0x132020f3814360f350a330f310a301e2e0a240220101d101906182d19]⟩,⟨2,0x1c9d3a0b290e2d2ee6,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x31a462407d0ca4eb78,0x110101011021,[.raw 2 0x35ddd7d 23 0xa39053805310a2f052b0421041d02170f110130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5536.length) := [(0x1662048b98dd2e4ea,2,40),(0x2f2faf79fae5b1ba3a,2,53),(0x2bcce523e47f96a36,3,40),(0x2c333582fa8b32409c,13,26),(0x3e4d998d4a548a3ae8,13,33),(0x5fd8e006019851b7ca,13,47),(0x2b8b6beedf7a738596,13,49),(0x1ed1c7a55fb0ad167e,13,51),(0x2618cbaeab4055eeb0,14,14),(0xafd7081f39e88adc,14,40),(0x324fae3b85d2302208,14,47),(0x12f0aa0aa2c0d4ca216,14,52),(0xf7b52883f6a85369cc,14,57),(0x7f3625ec74725a787e,15,56),(0x12209cbc930ce24674,16,49),(0x156c561de3f87de0b6,18,47),(0x2b4ec481b83dc54cf6,18,49),(0xd1d4c3647210cfc1e,18,50),(0x1b6a235fdcf70d26a4,20,49),(0x10675de3c23fe5d6c4,20,55),(0x2c344731295c3b0d50,21,21),(0x1ec2a0e6a6dcf07698,21,32),(0x4ba815973506c25872,21,48),(0x3b8a79409c71308c7e,21,55),(0x4635190703ac5ff6e,22,40),(0x1e2e1b77b9266f94f6,22,50),(0x65c62c5656e75ecda8,23,24),(0x4fb808ecf40b5aceec,23,29),(0xac79c0e2885a75660,23,33),(0xe3febeaf5739e2540,23,49),(0x612e1ddfc32d0baa4a,23,50),(0x37f7dab41e90454b80,24,29),(0x234c41ec06180176c0,24,33),(0xf5043f938036ca728,24,51),(0x8f27ec5bc5293f0eec,24,52),(0x425919e9d9ddd750cc,24,54),(0x2b67145a6fb0b39702,24,55),(0x11bbf517bd49efe3d52,24,57),(0x5ee7e7ae3ee54b90c,25,26),(0xd54941b243987f6fe,25,43),(0x8539e0ab1629829ac6,25,56),(0x2f39258921f092ed42,26,52),(0xbcbb257b678a4c602,26,53),(0x370886a6df414b45a,26,56),(0x32a3a2369a2d1b2ba2,28,47),(0x4d38955073c1b8e1ba,29,47),(0x1a2c926f133568b04c,29,49),(0x5b806106e0670a0d08,29,52),(0x1827136567dce74fe,29,54),(0x25d84e7bcfe443e302,29,55),(0x809abf4796d8bc1ed4,29,57),(0x2dc9acb414f44594c4,31,50),(0x126f962357fc13478e,31,56),(0x6dd72a88f41ca9ff0,32,32),(0x5136b809f7f3fd2ba,32,40),(0x4c293fe38f54ceeec,32,48),(0xb8b9408268328f369c,32,52),(0x70556d01eb9d07c8cc,33,36),(0x6884c4b43e040e562,33,50),(0x107b03dccf032047d2a,33,54),(0x1a07d66eda37aafbfe,33,57),(0x3345a34ecd44e5d7c,35,40),(0x14b8d128122e100b060,35,53),(0xa412bb214716c252c,38,51),(0x1e538852692243911,39,49),(0x60993d4456432ef3a,40,48),(0x11d688b1a355ff794f,40,49),(0x79c92d083451f969,40,51),(0x7500762b2698fc372d,46,48),(0x84cf1bae9acb011c0e,48,48),(0xf1fea9e6836bf4a4,48,52),(0x265c8eac73256afac38,48,53),(0xc06890e5a20aec4c34,48,55),(0xbdd89c2942d6e23c43,48,57),(0xa65771ed094828276b,49,54),(0x6dec83dd1a6ea0ebfc,49,57),(0xa5ebecf44ba56f734,50,56),(0xd861d357296f0335d3,50,57),(0x40fcd208c8e989dd7d,52,56),(0x108d8c235338421e77e,53,56),(0x760eddd6d4d96f5125,55,55),(0xae45b0e5876987d6d5,55,56)]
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
theorem conclusion : AffineWireTree.Solves t5536 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5536

namespace W113Vega13.C00.N5538
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5538
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5538.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xaca1a9a44ea452b583044fa,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2ae1fa7023427df74b2ca86,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020138012e012c06]⟩,⟨2,0x80e0f196f40d2929fde4a5c,0x110100211100,[.raw 2 0x35dfd5f 12 0x12b020a040138012f012e06]⟩,⟨2,0x3b727bf1c1eb9367ef6049c,0x110101011200,[.raw 2 0x35ddd7f 12 0x13a0201380130012f020c08]⟩,⟨2,0x5aa569592984e534f2b1d78,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020c04012c02]⟩,⟨2,0xeffa2bb0f2cb82c93deb14,0x1200100111100,[.raw 2 0x1fdf55f 21 0x53805360f3505310f2b04190218040d1911012c02]⟩,⟨2,0x5f6a9c219d96478da1269bc,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x320c2dc9d60e7d68ace1eae,0x110010001121,[.raw 2 0x35f7f5d 29 0x132020f3814360f350a330f310a301e2e0a240220101d101906182d19]⟩,⟨2,0x1d8e72e0096d8f57b8060a8,0x1010200110,[.raw 2 0x3f77fd7 31 0x1300223380a361e35053405311e2d0328142432230821041d1019080d461b]⟩,⟨2,0x1f8254ac6ea0f05d3827820,0x110101011201,[.raw 2 0x35ddd7d 12 0x13a0138012f060130020c04]⟩,⟨2,0x566b8ce3f902ba0700fcb8,0x1001010100210,[.raw 2 0x1f777f7 12 0x130020c04013a0138012f06]⟩,⟨2,0x7e5928c83f4d49253b3c682,0x110100001120,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0x1befff9c2b0616812b0ab9a,0x210100001110,[.raw 2 0x3ddff57 27 0x136020a3905370a35052f0a2b012814230a19020f060e040d2317]⟩,⟨2,0x1731604cd9389fbfb0c25a8,0x111021000011,[.raw 2 0x357dff5 8 0x12c020137020c04]⟩,⟨2,0xfbbedc576061458b91a6dc,0x1001011200011,[.raw 2 0x1f75ff5 12 0x138012f012e06012b020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5538.length) := [(0x6072a178bd97b6104cf3ae8,13,13),(0x804eb70a6a7558274a329e4,13,18),(0x95f9246edcf0b8f217647b4,13,25),(0x49338f73a267c140f8774c,13,40),(0x1e1b037da898e7b7bbdec0a,13,50),(0x588150726b758bf7e9a37e2,13,51),(0x448d3de6111ed1da5797954,14,14),(0x3fc84c96cbc222f4fac1ae4,14,22),(0x9a001fd30690a45beee906c,14,23),(0x425c20af765e722d85f7e2,14,40),(0x36eace3fe52ff256d1a53e8,14,47),(0x2614193f82c6eb32a264fe,14,52),(0x3e8cd5c490969fd8a44ab10,14,54),(0xa285ac033999ff445350e50,15,51),(0x1580018f01cd03d541b2d496,15,54),(0x16b28d727db1fc0e7a91960,15,56),(0x4ec87556fac0f9984cd7a28,16,50),(0x520ebbc850842ac8e846b28,16,56),(0x2852348512bd71a80f25332,17,53),(0x2a81af925ed8fb53f80ecf0,18,29),(0x25bfa5d9c7fc56c38c2e2b4,18,43),(0x7b5aef082d45f52e25f111a,18,56),(0x25332b4a53a28b41ffeade0,21,21),(0x16d6775d2cdfa98f0969c4,21,40),(0x163c79d1ea859d191239f96e,21,48),(0xea1364dee7f27c20788b91c,21,52),(0x1584c06fd65fc8ab326346a,21,58),(0x43e3639bc35a507780013d8,22,24),(0x18cd64857173e0c314f29dc,22,40),(0x68c17194b58744e9ee10a2e,22,48),(0x5c4d2c3622dcbb42c99722a,22,50),(0x9379a449a1b66cc218d6f52,22,53),(0x3648aacc53fe057e532be20,22,55),(0xcdb4b383001fd736bc6ba0,23,40),(0x1d0a067ddc16868b2d2ae9b4,23,48),(0xda0b2f9b162bdec94fae382,23,55),(0x676ba328980e1053059e608,23,56),(0xcd54d24122ad4d0f4a98d8,24,24),(0x643f5527debc926d6cb999c,24,36),(0x900e3a4fa084b25ce80436,24,40),(0x5fce2af188017e35cdce36,25,43),(0x236dc7b6b29edf621426e0f6,25,55),(0x96011657ea6482d50aa65ac,26,53),(0x27031e5732f3706aa4704f28,26,54),(0xf9f734ed65543943179752,26,56),(0x2f61dd1bf5f62901e514b2ee,27,54),(0xc90c319b51c0af96990d4,28,32),(0xe4e3be8ee36a9570136bbc,28,53),(0xf74dfaa941fe4a17e48168,28,56),(0x5da55b87d596e850772db4,29,40),(0x11b468093e993882436f5c54,29,43),(0x5320aba4dbdcd4f05a04bae,29,50),(0xc88f353c8659698bde5055a,30,56),(0x1da2128d19c8a9d9cb6a122,31,56),(0x50e8a6807e66df23e3a4a16,31,57),(0xe15a2e3dd49994139a9722c,31,58),(0x382e51a51725c003aba0b78,32,51),(0x95412dc43740301006aee2,33,40),(0x2a561222185a13b578254e6,33,50),(0x2d8555ae2ec88e832cd6196,33,54),(0x2b138c4a6bba01e007846f6,33,56),(0xcdc06bdfbe2b27547a3142,38,51),(0x185228d697474eca9389333,38,53),(0x244db191b5ade69cb99ba23,38,54),(0x1d73d85969369dbea1cf6d8,39,48),(0x36111d8394de91f296fd4ff,39,58),(0x187116f126077952db14bc0,40,55),(0xfba2051daeb82d9493399e,40,56),(0x1cdbcb403cb21c94726f8f4,40,57),(0x44e87991beda63b20e5245e,40,58),(0x15ae3be18e28cd46aa3fad8,41,55),(0x32d5a51cba3d4f5515e931,42,53),(0x13ade391ad7b57f9968d8aa,42,56),(0x461bd083f40524418f412e91,43,43),(0x274a4ff495373ee70df687f8,46,57),(0x161c5ccb92dfbad93dbf9ff2,50,50),(0xf8e32e369439b23a7e1ff57,52,57)]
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
theorem conclusion : AffineWireTree.Solves t5538 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5538

namespace W113Vega13.C00.N5539
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5539
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5539.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1a25c3962942459169e0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xdda57da4ea56b1036a0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020c04012c02]⟩,⟨2,0xb5216507cf14bb4ea20,0x110101011120,[.raw 2 0x35ddd5f 17 0x536052e042102200218020d0a0d013a02]⟩,⟨2,0xc399271815ac40771e0,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0xf7548d6d4e497c73e60,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013a020404]⟩,⟨2,0x7f682341f3331241e40,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13a02012a012901280127012614214620141a01af11]⟩,⟨2,0x1fc1358b83ba48d3f40,0x1001011200011,[.raw 2 0x1f75ff5 12 0x138012f012e06012b020a04]⟩,⟨2,0x42a2c68f871858274a0,0x111021000011,[.raw 2 0x357dff5 8 0x12c020137020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5539.length) := [(0x72df7686e3381cbd240,4,25),(0x3e13e7372d34c626b900,10,23),(0x316ce3bc7a22ca44e8,10,40),(0x15697cbe24fb778ef300,13,25),(0x2013cfd785642e2e84a0,13,49),(0x2056a416e606dfee2160,13,50),(0x6c18d459a42d9ce7cc0,14,14),(0xa3602e354aedf121240,14,22),(0xb069afc822dc012e620,14,50),(0x106cb4825bf2e8308b40,14,52),(0x4369e340d4db69f1af50,14,54),(0x6547016e56702745600,14,57),(0x1cd78e99ec3a09fdcea0,15,51),(0xeef111739a8a7aff28,15,56),(0xf387015a6388e5695c0,16,56),(0x13ecc92c6dd78df9ea70,17,54),(0x2518ed7ed7425e219040,20,55),(0xcad1f8d03f48d03d440,21,21),(0x2321b1d52e6472e0848,21,40),(0x192418b23cdb049fd5c0,21,48),(0x204ca6e4a2dd11d6540,21,52),(0x5e7909784b90b8e040,22,40),(0x7d82a00a393dfae3820,22,50),(0x1a4c07e3e428f63cd20,22,53),(0x301841a2895f60d37c30,22,54),(0x1b128da2531d2e091e0,22,57),(0x500617897081fe78720,23,55),(0x1f0cf904775327f69e90,23,57),(0x2fb62b7b61b00a5dc20,24,33),(0x1309aa5d0d37199f7d20,24,50),(0x1acd69f588322dea4e6,24,56),(0xb40a3f497faa5c3700,25,43),(0x8a8a4c4a6c6b020e8a0,26,43),(0xef70b4ac4826a679c80,26,54),(0xd64d9d6e402924a9f70,26,56),(0x4142bd1bbca31a76bc0,29,32),(0x163c5a17700c990f180,29,33),(0x17217b01f73e9e2996c0,29,35),(0x11d4790c003e661ab020,29,43),(0xf819c0441dc7fcc7e40,29,51),(0xdfbe7f8f0165d8e0,29,55),(0x207dc49ec1278022906,30,56),(0x2322c3ed596af5808bc0,31,54),(0xc65252bc94e94f6b440,31,55),(0x62292c0087e1e867ca0,31,57),(0x2778bb13ab3e62a09f00,32,36),(0x111cfbaf06e1222bef8,32,40),(0x3001755ae99a25f7620,32,48),(0xa9c415c865078430fb0,32,54),(0x20935a48d0cf640f3600,32,55),(0x940e796d29a11c3c620,32,58),(0x3357c90c9da9eb4566c0,33,36),(0x100c36ffd343e804838,33,40),(0x1e6453bae650505de90,33,53),(0x6f9bd04f5b5d1f819a90,33,54),(0xc6bb25aed7512cf38d0,33,58),(0xa7db894d27eb98c9d820,35,43),(0x658ea0aa117ac3d83e0,38,51),(0x9d449da6e87f04f0130,38,54),(0x18d297e2e97ccbf621,39,56),(0x1f6a952efa537f6f428,39,57),(0x146dd0132d8c8a4a9a8,40,48),(0x7c4a597ddfadf132cf0,40,49),(0x7673c00b2544015a300,40,50),(0x2c6328a2e0a3714d4cc,40,51),(0x7a586c53a28bd57e3c,40,55),(0x32e9d8fc29d98a52748,40,57),(0x722717029a5f0863f0,41,49),(0x10c6b0d1e7e69ce6490,41,55),(0x10a6de4902af74f749f0,43,43),(0x20b393f8177c13ee65cc,43,56),(0xc384d6227e7e029d414,47,56),(0x7bd188dcc7a098724210,48,53),(0x2f57d84535c308931d40,49,53),(0x2131c0f99453abf4c2c0,49,58),(0x2cb0c79a9d1e5776c30,50,50),(0x659acc78b8a4d887c370,50,58),(0xabd4a688f47403a70a0,52,57),(0x345a46324b0ba9b45918,53,56),(0x40abb1a51d5f7b75478,53,57),(0x1e9e6399b6dcfd0e12f8,54,57),(0xee7934b5cf44f69efe0,55,55),(0x7441e324122b6f01855,55,56),(0xec4289654def4e4da40,57,58)]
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
theorem conclusion : AffineWireTree.Solves t5539 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5539

namespace W113Vega13.C00.N5541
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5541
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5541.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2f8af,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2cf8c,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,38241,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x2cccc,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020c04012c02]⟩,⟨2,0x251d4,0x110102011101,[.raw 2 0x35dfd5d 6 0x13902012e02]⟩,⟨2,0x24193,0x110101011201,[.raw 2 0x35ddd7d 8 0x139020130020c04]⟩,⟨2,17302,0x1001010100210,[.raw 2 0x1f777f7 8 0x130020c04013902]⟩,⟨2,15754,0x110100001120,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,66385,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5541.length) := [(55699,0,0),(0x1af54,0,1),(0x1af34,0,2),(0x1aec0,0,3),(0x1b031,0,4),(0x1accc,0,5),(0x1b317,0,6),(0x1ae67,0,7),(0x1adf3,0,8),(0x1ae7c,0,9),(0x1b1f0,0,10),(0x1b1af,0,11),(0x1aef9,0,12),(11786,0,35),(0x294b97,0,43),(55219,1,1),(0x1afa2,1,2),(0x1af1a,1,3),(0x1aee7,1,4),(0x1af7a,1,5),(0x1afd7,1,6),(0x1af63,1,7),(0x1af59,1,8),(0x1af6c,1,9),(0x1af81,1,10),(0x1af3d,1,11),(0x1af31,1,12),(55191,2,2),(0x1af7a,2,3),(0x1af77,2,4),(0x1af77,2,5),(0x1aef3,2,6),(0x1af37,2,7),(0x1af30,2,8),(0x1af36,2,9),(0x1af67,2,10),(0x1afad,2,11),(0x1af59,2,12),(55229,3,3),(0x1af43,3,4),(0x1afcf,3,5),(0x1aefb,3,6),(0x1afa9,3,7),(0x1af9c,3,8),(0x1afb8,3,9),(0x1af22,3,10),(0x1af0b,3,11),(0x1af7d,3,12),(55149,4,4),(0x1aedc,4,5),(0x1b0b8,4,6),(0x1af6e,4,7),(0x1af63,4,8),(0x1af85,4,9),(0x1b00a,4,10),(0x1afbc,4,11),(0x1af1a,4,12),(0x3835e,4,23),(0x618fe,4,36),(0x29a0d,4,40),(0x4802d5,4,51),(0x2f35b,4,52),(0x1b0d6f,4,53),(0x2b2914,4,56),(55453,5,5),(0x1acb5,5,6),(0x1b026,5,7),(0x1b070,5,8),(0x1b00e,5,9),(0x1ad5e,5,10),(0x1ad81,5,11),(0x1afb0,5,12),(55602,6,6),(0x1ae22,6,7),(0x1adfe,6,8),(0x1ae1d,6,9),(0x1b1c6,6,10),(0x1b1fe,6,11),(0x1af08,6,12),(55252,7,7),(0x1afe6,7,8),(0x1af92,7,9),(0x1ae81,7,10),(0x1aeb0,7,11),(0x1af92,7,12),(55263,8,8),(0x1afeb,8,9),(0x1ae5d,8,10),(0x1ae91,8,11),(0x1afca,8,12),(55235,9,9),(0x1ae8d,9,10),(0x1aec6,9,11),(0x1af8e,9,12),(55471,10,10),(0x1b163,10,11),(0x1af1d,10,12),(0xa6979,10,22),(0x6c48b,10,23),(0xc825b,10,48),(0x461ef,10,51),(0x8a454,10,52),(0x1b92e5,10,53),(0x1dff8,10,55),(55437,11,11),(0x1af02,11,12),(55221,12,12),(0x28a77,13,57),(59529,14,54),(0xa4936,15,54),(0x3db19,15,57),(25408,17,54),(19002,20,54),(83839,21,55),(0x22f4e,22,24),(0x1fe82,22,48),(0x1cee0,22,54),(0xb4916,23,49),(0x356c9,24,35),(35732,24,40),(0x29bc7,24,46),(0x26950,24,50),(0x1df2a,24,51),(0x63e45,24,53),(0x5e4e3,24,54),(0x4573c,24,55),(0x711dd,24,56),(0x3e241,25,36),(0x100fe0,25,55),(0x8470f,26,54),(0x6f8ca,27,54),(0x6bde1,29,36),(0x4a9ad,29,50),(0x82ce4,29,51),(5832,29,53),(0x4b15b,29,55),(0x29aad,29,56),(20674,31,54),(39784,32,36),(0xbb7c8,32,54),(0x1ad88,32,55),(0x40e70,33,54),(0xfd277,34,51),(0x1a309,34,52),(0x1d27be,34,55),(0x24269,35,40),(0xdd758,35,52),(0x6986a,35,53),(0x994d4,35,57),(0x745fd,36,43),(0x9734c,36,49),(0x14d45f,36,51),(0x10eff5,36,55),(79904,38,54),(1405,40,43),(8208,40,48),(18932,40,49),(46367,40,57),(0xab42c,43,51),(0x3e3e5,43,52),(0xb15fd,43,57),(0x7e8e1,48,51),(0x1fa091,48,53),(0x162279,49,53),(0x51618,50,50),(0x760ba,50,57),(0x1e3f1,51,55),(0x1ab1f,53,57),(0x69149,54,54),(0x9401a,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2779,![7,21,-23,9,40,-2,-31,-11,-12,-15,-12,16,10]),(46394,![1,-1,0,-1,0,4,0,-3,0,-1,1,0,-2]),(556,![40,-1,-3,-5,8,-28,39,-11,-15,-11,30,28,-4])]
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
theorem conclusion : AffineWireTree.Solves t5541 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5541

namespace W113Vega13.C00.N5542
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5542
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5542.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3649a127c70e7bcd26f4aad2c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x28b30b1247c8727f51d2b3082,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,0x3fcaf57c560a92d876b07347e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020c04012c02]⟩,⟨2,0x15c27c217e7bfc76ad11606d2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2fa042be9ddce609937337d2e,0x110101011120,[.raw 2 0x35ddd5f 19 0x536052e042102200218020d0a0d0139020004]⟩,⟨2,0xbec707e0ac6528d2d7f05d8c,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013902]⟩,⟨2,0x9dd9d34bcd40217f2260301e,0x110101211101,[.raw 2 0x35ddd5d 17 0x192b01280a2102200a150a001e0d013902]⟩,⟨2,0x2396f3ed4721f02be432578ae,0x110101000121,[.raw 2 0x35ddfdd 14 0x134020a04013901330132020408]⟩,⟨2,0x9891efe765dd2804fc15ca64,0x110101010121,[.raw 2 0x35ddddd 14 0x134020a02040601390133013206]⟩,⟨2,0x2d7087167d66522e3873ffefe,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0201390204020006]⟩,⟨2,0x2a48ee5a9705a4785735562,0x1001010110021,[.raw 2 0x1f775fd 10 0x1390204020006012d02]⟩,⟨2,0x40ccf90d47fa1fd4a72d0128,0x100101211100,[.raw 2 0x37ddd5f 31 0x5380537053505340532052b022108200419021704111e170139020a020006]⟩,⟨2,0x1be4436868ef2cb589dc052a0,0x1001010200010,[.raw 2 0x1f77ff7 17 0x13902192b01280a2102200a150a001e0d]⟩,⟨2,0x330c1cc0d40dc243071e2ff82,0x1001010200011,[.raw 2 0x1f77ff5 24 0x139020004012a012901280127012614214620141a01af11]⟩,⟨2,0x5c09453737ce6fd8149c3a52,0x1001010100020,[.raw 2 0x1f777ff 20 0x13902012a01290128012701265a21141a01af0f]⟩,⟨2,0x1eb6a6d990a6354d24e918f10,0x1001010101020,[.raw 2 0x1f7777f 14 0x13901330132060134020a020406]⟩,⟨2,0x3a01255aa8ccd5c71b96a547a,0x111021000011,[.raw 2 0x357dff5 8 0x12c020137020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5542.length) := [(0xe3ee0cff8d1e10e90ceefba,0,40),(0x2d2e6302e5390806beef00c0e,2,40),(0x99a33fe7dae0d80b6f2e8c90,4,23),(0x11e3827d84d06f52f86de703c,10,23),(0x3ec91b09f7c3ad757d0642a6c,13,23),(0x9541365a1a87a1841f8410f7c,13,47),(0x160b58041f6e49303019010e0,13,49),(0x9c2839174825b35ecf3732d2,13,51),(0x17018ef3716ceb230fda194d0,14,14),(0x164b5997fce75114272408018,14,22),(0x3a92bee0da951502c9283bb92,14,50),(0x6fb84a0c2ff068c45482039a6,14,53),(0x17b71222205def771e4376ba26,14,54),(0x2041d8627e98f05d6a0043df4,16,24),(0x1bb18cbda67ce650e556c78e6,18,49),(0x16be7d24b1e740b617af9718a,18,50),(0x145d0c923b31cf5116cea588,21,21),(0xdcbc0361a799afe044eab800,22,22),(0x381dff3665e8acc15ab68ae04,22,24),(0xd54efdc4c8f4414c87dc50,22,31),(0x410e780d64b388a610e2e5c2c,22,47),(0x3b6d25df0b599c88bede1dcc0,22,50),(0x3136201f61d5ca5c999d0c2e2,22,52),(0x6b2eb4ba06f38be3c75dab210,22,53),(0x610cf060f05baa2b9658d2d0,22,57),(0x3d6508eaf727bdcb6b74962f8,23,29),(0x43c54bffaa6384447c4968c,24,28),(0x238aac0788126e4410acf1b20,24,32),(0x1ffd2ea979620cffcf5355a34,24,33),(0x80f8883e7772d9d6028ce02a4,24,36),(0x24bac5162640b0783caca60,24,40),(0x71203a1f491add44f8be1cafc,24,43),(0x8e3f32d79d405457248aea528,24,51),(0x5ff60dfff3d149ae4ce63e8f6,24,53),(0x168fd0007a93c65950924ce1fe,24,54),(0x42171b2b471959ff0c18c57a6,24,55),(0x20798d011526a7e5f451af6b8,25,51),(0x485f69a0ffe4cf5071b7c3a4,26,40),(0x2b1ec4b221dbc9aafbd038c08,26,51),(0x42efba4247aed8d908df3ad0,28,40),(0xda4f3e5b28ca796f4237b45a,28,53),(0x247705d6c195ab6a6e9292a50,28,55),(0x23e23ae90757ad4a902e156c8,28,56),(0x7167ecd7a7ea2b27d6ff957c,29,31),(0x3f3ecb273f87b960e78af55a0,29,49),(0x89922859992db2cca478d6e10,29,52),(0x2380bfa61a6e5bee888938bc8,29,55),(0x3f1966dab7feed1364140374a,29,56),(0xbeb63bf59906598c22b1e5268,32,36),(0x17ba89e735174deff612d7254,32,40),(0x3043c104fb03c3241ba3a01de,32,51),(0xaecdefb278dc3847ad8a544b2,32,52),(0x1cb90bee682e5861dd1aff2ac2,32,54),(0x4daa2bf6805f67ed4239e99a6,32,57),(0xa0a9d777c5bc90aa19cb183a,33,40),(0x512bd17fb7e3d6b8b20134c90,33,49),(0x1ece1808310a38641faca0630,33,53),(0x20bb9bbdda9a5de29ed0b60954,33,54),(0x9280ff23a1002d07f68426cc8,33,57),(0x78de5e35ab3c98239a56517a,38,51),(0x1fb08e6922fbfe9cb00cc0d9,39,50),(0x1129180ea776526b152f4bac3,40,49),(0xf2d42bb91ebd759c34315dec,40,50),(0x163074d4abb7b5937fc47df62,41,49),(0x85756cd7c889ea69203afb22,42,48),(0x43f8d8d3ad272ee2e4c76551a,48,53),(0x2fe3fd386501695697fe510cb,49,49),(0x633cd68e949732b6c82fb9d4a,50,53),(0x6a5c6aa91efe8f9265f305b13,50,54),(0x741f7c915ba0122911c594b2e,55,55),(0x60a7332a1dca9594bf23c3ae6,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xddc0537b90301b8ac5bb7f8,![2,18,-18,10,40,0,-17,-13,-28,-17,-13,13,7]),(0x8143c359195efca26b3ca8c,![24,6,-4,14,5,-40,-1,25,15,-8,5,6,1]),(0x6d52c944a51cd7023b7552c,![20,-10,10,-23,15,-5,21,-17,18,-2,-40,10,-9])]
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
theorem conclusion : AffineWireTree.Solves t5542 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5542

namespace W113Vega13.C00.N5544
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5544.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,36953,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b020a370530052e052c14240a2302190417021602151e0a1917]⟩,⟨2,0x40052,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,7861,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b02193705320f2f0a2e01281424021f0216041402100a0e0c0d5019]⟩,⟨2,82689,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2cb14,0x110102011101,[.raw 2 0x35dfd5d 6 0x13802012e02]⟩,⟨2,78051,0x110101011201,[.raw 2 0x35ddd7d 8 0x138020130020c04]⟩,⟨2,7348,0x2110111100,[.raw 2 0x3fd755f 17 0x53205300220021d041802170a0d013702]⟩,⟨2,0x1d633,0x1211011000011,[.raw 2 0x1d75ff5 29 0x193705320f2f0a2e01281424021f0216041402100a0e0c0d5019012b02]⟩,⟨2,0x1a832,0x110100001120,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,84648,0x1112001000011,[.raw 2 0x15fdff5 17 0x13702053205300220021d041802170a0d]⟩,⟨2,28198,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5544.length) := [(11953,0,0),(23995,0,1),(23997,0,2),(23899,0,3),(23904,0,4),(23700,0,5),(24042,0,6),(24098,0,7),(24031,0,8),(24058,0,9),(23791,0,10),(23957,0,11),(23931,0,12),(0x193285,0,48),(0x371632,0,49),(0x349e0,0,50),(56960,0,56),(11785,1,1),(24292,1,2),(23814,1,3),(23385,1,4),(24413,1,5),(24215,1,6),(23713,1,7),(23992,1,8),(24045,1,9),(24298,1,10),(23796,1,11),(23810,1,12),(11774,2,2),(24060,2,3),(24500,2,4),(23872,2,5),(23661,2,6),(23794,2,7),(23755,2,8),(23703,2,9),(23823,2,10),(24185,2,11),(24031,2,12),(11918,3,3),(23742,3,4),(23860,3,5),(24087,3,6),(24010,3,7),(24014,3,8),(24182,3,9),(23859,3,10),(23957,3,11),(23961,3,12),(0xd0d92,3,29),(0xb34f7,3,36),(0xe7fdf,3,56),(11555,4,4),(24176,4,5),(24372,4,6),(23966,4,7),(24161,4,8),(24345,4,9),(24152,4,10),(23736,4,11),(23837,4,12),(0x1d896b,4,36),(0x1e7d1,4,40),(0x4358e0,4,47),(0x154fff,4,51),(0xae0be,4,53),(11275,5,5),(24160,5,6),(24914,5,7),(24286,5,8),(24228,5,9),(23286,5,10),(23970,5,11),(24075,5,12),(11787,6,6),(23624,6,7),(23715,6,8),(23696,6,9),(23851,6,10),(24141,6,11),(24001,6,12),(11477,7,7),(23642,7,8),(23866,7,9),(24022,7,10),(24248,7,11),(23915,7,12),(11867,8,8),(23831,8,9),(23984,8,10),(24076,8,11),(23997,8,12),(11788,9,9),(24195,9,10),(23917,9,11),(23983,9,12),(11625,10,10),(24308,10,11),(24021,10,12),(0x61dd2,10,23),(0x2a341,10,40),(0x1cfa81,10,52),(0x255309,10,54),(11832,11,11),(23907,11,12),(11958,12,12),(0x72d9e,14,54),(0x76511,15,54),(0x33727,22,48),(0x478db,22,54),(0x346f7,23,48),(66030,24,24),(0x2c929,24,25),(11914,24,40),(38200,24,43),(0x448fa,24,46),(0x2c9c1,24,47),(0x54dc5,24,49),(0xa94e8,24,50),(0x6a24a,24,51),(88799,24,53),(0xa9a5e,24,54),(0x9557f,25,36),(0x2bcec,27,54),(0x99a8a,29,36),(0x8772d,29,47),(0x2f59c,29,49),(0x3275b,29,51),(55910,31,54),(0x2f848,32,36),(7016,32,51),(69070,32,52),(0x898cb,32,54),(0xc58e3,33,54),(0x699c4,35,36),(0x242bae,35,56),(0xba843,36,43),(0x1568fc,36,48),(0x5eb32,36,51),(74221,38,54),(32111,40,48),(36192,40,49),(37373,40,50),(46425,40,56),(0x745f8,43,43),(0x71e7a,43,51),(0x81e72,43,56),(0x64965,47,56),(0x79119,48,48),(30294,48,51),(0x2d56d,48,53),(0x5c51d,48,54),(0xd095b,48,55),(0x3655e,49,51),(0x611e1,49,53),(0x402c9,49,55),(0x6c929,50,50),(0x422e0,50,52),(0x1f6d9,50,54),(0x876ad,50,55),(0x5c736,50,56),(0x283ef,52,56),(0x920ec,54,54),(71095,55,55),(0x217af,55,56),(98007,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2004,![5,23,-29,11,40,4,-27,-17,-16,-18,-12,17,6]),(704,![7,-15,3,2,-9,40,-5,-27,-9,-6,19,-1,-3]),(0x20276,![2,0,0,1,-2,-1,-3,1,1,0,0,0,4]),(395,![7,2,-4,16,17,3,1,33,4,-30,40,-27,1])]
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
theorem conclusion : AffineWireTree.Solves t5544 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5544

namespace W113Vega13.C00.N5545
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5545
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5545.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1bd9b3e2632076e4786,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020f380a370a240a23041f021c041904170615280a2315]⟩,⟨2,0x8dc4664d33740707a6c,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110138020004]⟩,⟨2,0x7f722896aec464363ea,0x110101010121,[.raw 2 0x35ddddd 14 0x134020a02040601380133013206]⟩,⟨2,0x73085cf3396c63bae52,0x110101011120,[.raw 2 0x35ddd5f 19 0x538052d042102200218020d0a0d0138020004]⟩,⟨2,0x11b4a5482c468d4c574,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013802]⟩,⟨2,0x2795f09c83a038070,0x110101211101,[.raw 2 0x35ddd5d 17 0x192b01280a2102200a150a001e0d013802]⟩,⟨2,0x46a3baf91a2367de0ae,0x1001010111020,[.raw 2 0x1f7757f 14 0x138013301320204080134020a04]⟩,⟨2,0x11c9885ecd4941fcfd4,0x1001010200011,[.raw 2 0x1f77ff5 24 0x138020004012a012901280127012614214620141a01af11]⟩,⟨2,0x4e4c5bc205653a7a38,0x1001010110021,[.raw 2 0x1f775fd 10 0x1380204020006012d02]⟩,⟨2,0x7ffb1e0c8d2f11cae9a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x24c1a476a350bb659ca,0x1001011200011,[.raw 2 0x1f75ff5 23 0xa38053705340a23021f0219041702151411012b020a04]⟩,⟨2,0x3253eff81f59890565e,0x1011011200011,[.raw 2 0x1d75ff5 25 0xf380a370a240a23041f021c041904170615280a2315012b02]⟩,⟨2,0x333d4ca3ad944007766,0x2110111100,[.raw 2 0x3fd755f 17 0x53205300220021d041802170a0d013702]⟩,⟨2,0x23fb5a92de631bd158a,0x200110111100,[.raw 2 0x3fd755f 30 0x50321930692f7d2b01286e242020081f0a1d1e193418280f01e619013702]⟩,⟨2,0x7ffb1e0c8d2f11cae9a,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0201380204020006]⟩,⟨2,0xa417a048823effba0a8,0x1211011000011,[.raw 2 0x1d75ff5 35 0x2c538048d37642f04291128042701aa1f28172816281001d20e01fa0d0d8b19012b02]⟩,⟨2,0x39100f71b474538c91e,0x1112001000011,[.raw 2 0x15fdff5 17 0x13702053205300220021d041802170a0d]⟩,⟨2,0x33ea4a2d84f30c68b4,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5545.length) := [(0x27ef819ee860138aa3c,0,15),(0x5da311b2d9106c9be068,0,53),(0x68df1821af8e99fe34c8,2,36),(0x4af71161fd1c4857830e,2,53),(0x5d5cde1373ceb0e11f1a,2,54),(0x3c94c0a43d050fa7562,3,40),(0x4d26466e9cb3839e61a4,4,23),(0x1fb4ddb2f5ffa715b178,10,23),(0x4eed2c0227d9ce7b827c,10,47),(0xfeb3444fa70c7e2db86,10,50),(0x3507171db5e9bc8d4358,10,53),(0x364344804c5adb1ea0c,13,23),(0x44dba50c2a7b707dc5c,13,50),(0x999733b275cf8c64044,14,50),(0x2381f8a672d464a222a,14,52),(0x18c033d9ad9444c365d8,14,54),(0x180ea363a60280492428,14,55),(0x5968681705b59172d08,18,24),(0x1f37312bc99ad908da4,20,50),(0x42207922584a602b452,21,53),(0x6a6b5b8e0a04f1f46e,21,55),(0x2a42006bdceebc3f778,22,22),(0x9fc306c065d1c68f6d8,22,50),(0x13bca8a79fb7a105d2,22,54),(0x100d6352ac657b2f3f54,22,56),(0x2db6299037d7bbabbd8,23,24),(0x76c5fb9c8bad1a76470,23,29),(0x21f191072f827d333a0,23,32),(0x650492c9adab88c0ff6,23,49),(0x3d791eb96ac251fe47c,24,26),(0x1d958f07eba37bcfc50,24,33),(0x15c49058988aac0c3aa4,24,47),(0xcca6a6dd46e4260e580,24,49),(0x12663bb34b927f637bf2,24,50),(0x2727ea0f32fdfabdd0a8,24,53),(0x1fa2c1a39ea4da996548,24,54),(0xae9867a059885156a80,25,29),(0x1ab1c0fb676039ac3e4,26,49),(0xcfc514a407c5d533f10,29,32),(0x876689a00719c2c3670,29,33),(0xeed8a310b6f67ff78c0,29,36),(0xaf9fa15d6dce2ff2d0,29,43),(0x372f604daa5f76fb1636,29,47),(0x34f08487cac3e0e404b2,29,49),(0x1dda4f0f58842ecd1fc,29,51),(0x1569b265273a4af2ebfc,31,50),(0xb321cd4b9bbbb55b6bc,32,32),(0x365b77bd824a68376954,32,36),(0x15cd6a52d33f9fa77ca,32,40),(0xbdda33b69afeb30105c,32,51),(0x2f14b707391658f5e49e,32,54),(0x521b5cef94359cf41e4,33,36),(0x229ac6f804189295e7e,33,40),(0x3d9fe2e8855212437294,33,54),(0xa240f22125c628b2844,33,56),(0x31b25f8abd0bd3b34d30,36,49),(0x2dd8bfa89635094ca03e,36,55),(0x872d3e4f99d4402ef8,38,47),(0x7af847a40c9f1350ce,40,47),(0x3b58efb294d9bea9093,40,48),(0x477693959f9fee6a760,40,49),(0x2f14cffc2acc43e15a6,40,50),(0xd5a03f996a08cf68bdc,43,49),(0x22d9a4e63031507184bc,48,48),(0x1be545354e55bfa8ea79,48,52),(0x358e5afa8acc7997921e,48,54),(0x17d6bec0c7f568f4f847,49,50),(0xe1db0dae3033d51e34f,49,53),(0x366c828790466e164175,49,54),(0x4c05e8dcd2810eeebbc2,49,56),(0x22fe089ffba98a163bfb,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9cb96eb2a35828c240c,![0,1,-1,2,4,1,-2,-3,-4,-3,-4,3,1]),(0x9159553028ede92d8,![9,24,27,-7,4,-29,-13,-40,20,-4,18,8,-6])]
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
theorem conclusion : AffineWireTree.Solves t5545 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5545

namespace W113Vega13.C00.N5547
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5547
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5547.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,20290,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,0x1ab92,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x27caf,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2a234,0x1001010101120,[.raw 2 0x1f7775f 16 0x13301320130020c0801370224020a06]⟩,⟨2,0x1ea68,0x1001010100120,[.raw 2 0x1f777df 16 0x130020c040137013301320224020a0a]⟩,⟨2,0x1e38f,0x110101011021,[.raw 2 0x35ddd7d 16 0x137013301320224020a0a0130020c04]⟩,⟨2,15198,0x110101010021,[.raw 2 0x35dddfd 16 0x1370224020a06013301320130020c08]⟩,⟨2,0x1a9cf,0x1200100111100,[.raw 2 0x1fdf55f 8 0x135020404012c02]⟩,⟨2,74022,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,8850,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,78252,0x110102001110,[.raw 2 0x35dff57 6 0x12d02013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5547.length) := [(12802,0,0),(25355,0,1),(25243,0,2),(24794,0,3),(24727,0,4),(25805,0,5),(25357,0,6),(26001,0,7),(24683,0,8),(25563,0,9),(25309,0,10),(24852,0,11),(25506,0,12),(0x2a995f,0,36),(0xfec9a,0,46),(0x97ff7,0,53),(12579,1,1),(25265,1,2),(25088,1,3),(25125,1,4),(25437,1,5),(25463,1,6),(25508,1,7),(25290,1,8),(25397,1,9),(25476,1,10),(25174,1,11),(25285,1,12),(12274,2,2),(25602,2,3),(26605,2,4),(24121,2,5),(24802,2,6),(25117,2,7),(26063,2,8),(25483,2,9),(25062,2,10),(25981,2,11),(24800,2,12),(0x38f834,2,36),(0x186c5a,2,53),(12586,3,3),(24997,3,4),(24919,3,5),(25558,3,6),(25504,3,7),(25993,3,8),(25374,3,9),(0x208d65,3,10),(25237,3,11),(25345,3,12),(74688,3,32),(0x246c5c,3,49),(0x7626b,3,50),(11730,4,4),(26600,4,5),(26127,4,6),(25287,4,7),(24832,4,8),(24853,4,9),(26232,4,10),(24584,4,11),(26058,4,12),(11746,5,5),(24747,5,6),(26499,5,7),(26238,5,8),(26401,5,9),(25052,5,10),(25560,5,11),(24348,5,12),(12388,6,6),(25068,6,7),(25400,6,8),(25322,6,9),(24784,6,10),(25749,6,11),(25105,6,12),(12389,7,7),(23829,7,8),(24919,7,9),(24257,7,10),(25163,7,11),(25541,7,12),(12380,8,8),(24229,8,9),(25241,8,10),(25571,8,11),(25984,8,12),(12463,9,9),(24837,9,10),(25093,9,11),(25672,9,12),(12294,10,10),(25930,10,11),(25180,10,12),(0xeeba7,10,23),(0x67bdc,10,24),(0xb8db8,10,36),(12517,11,11),(25560,11,12),(12374,12,12),(0x156f43,12,49),(0x1867a8,12,54),(57067,13,52),(0x2162c,15,50),(2693,16,50),(13632,17,50),(0x1f39a,18,50),(87717,22,24),(0x4e966,22,48),(0x24a78,22,49),(0x4d391,22,50),(0x2db45,22,53),(0x449b6,22,54),(23044,23,50),(35561,24,29),(0x1a53f6,24,35),(0x20b3d3,24,36),(50402,24,40),(0x1bb6f,24,45),(0xa0cc8,24,46),(0x92373,24,50),(0x9fe21,24,51),(0x971ba,24,53),(0x6a319,24,55),(35261,28,32),(4738,29,40),(0x1b90e,29,47),(0x7369a,29,49),(80515,29,54),(0x41a9d,31,50),(25997,32,32),(0x61876,32,36),(1371,32,40),(6577,32,43),(0x1d5b1,32,48),(59376,32,51),(0x5e2ae,32,53),(0x36acc,33,36),(14370,33,40),(0x31c10,35,53),(0x24b0f9,36,49),(0xd6ae9,36,54),(0x1ae315,36,55),(12079,39,50),(2481,40,54),(30308,40,55),(0x19137,45,48),(0x52969,46,49),(0x1e1ec,46,54),(0x8a915,47,49),(0x94395,47,55),(0x21768,48,48),(0x4d758,48,51),(0xaac4f,48,52),(0xd2461,49,50),(0x31eb4,49,53),(0x7728d,49,55),(0x2c1e5,50,53),(0x1b0a8,51,54),(0x307d8,53,53),(0x25cca,53,54),(0x5be79,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(816,![7,-4,26,7,-28,40,20,-20,-19,-18,0,-15,5]),(29178,![1,2,2,-4,-3,-3,1,0,1,1,1,0,4]),(1017,![2,8,-2,21,9,29,-15,-40,-38,-26,-30,14,15]),(1583,![16,2,-24,11,40,-28,-15,-3,13,8,-21,14,-22]),(72212,![0,2,-1,1,-1,-2,-1,0,-1,2,0,0,4]),(560,![39,6,-22,-24,-6,22,-4,40,-40,24,-25,-23,-5])]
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
theorem conclusion : AffineWireTree.Solves t5547 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5547

namespace W113Vega13.C00.N5550
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5550
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5550.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,57148,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,37783,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,47193,0x1010120101100,[.raw 2 0x1ddf75f 8 0x13702012f020404]⟩,⟨2,0x34135,0x1010210101100,[.raw 2 0x1df775f 17 0x137020535052f0221041d021902180a0d]⟩,⟨2,0x37643,0x110100211100,[.raw 2 0x35dfd5f 12 0x12b020a040138012e012c06]⟩,⟨2,62741,0x210010001111,[.raw 2 0x3df7f55 19 0x1320205360a35052e0220041d0218020d0a0f]⟩,⟨2,76398,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,68707,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,3047,0x1011011200011,[.raw 2 0x1d75ff5 12 0x138012e012c020a08012b02]⟩,⟨2,0x327cf,0x110102001110,[.raw 2 0x35dff57 6 0x12d02013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5550.length) := [(6837,0,0),(12865,0,1),(12587,0,2),(11831,0,3),(12729,0,4),(11929,0,5),(12430,0,6),(11478,0,7),(12993,0,8),(13176,0,9),(12645,0,10),(11923,0,11),(11187,0,12),(5991,1,1),(12366,1,2),(12670,1,3),(12464,1,4),(11852,1,5),(12039,1,6),(12917,1,7),(12620,1,8),(13387,1,9),(12450,1,10),(12114,1,11),(12518,1,12),(6239,2,2),(12364,2,3),(12403,2,4),(12226,2,5),(12342,2,6),(12435,2,7),(12472,2,8),(12638,2,9),(12385,2,10),(12237,2,11),(12410,2,12),(6133,3,3),(12263,3,4),(12890,3,5),(12624,3,6),(12131,3,7),(12070,3,8),(11454,3,9),(12283,3,10),(12673,3,11),(12490,3,12),(0x45eef1,3,49),(0x15b22f,3,56),(0x27da37,3,57),(6263,4,4),(12256,4,5),(12355,4,6),(12134,4,7),(12551,4,8),(12623,4,9),(12436,4,10),(12292,4,11),(12023,4,12),(0x3605c,4,29),(6157,5,5),(12108,5,6),(13252,5,7),(12170,5,8),(12580,5,9),(12277,5,10),(12511,5,11),(13063,5,12),(6112,6,6),(12895,6,7),(12385,6,8),(12840,6,9),(12385,6,10),(12281,6,11),(12726,6,12),(5901,7,7),(11964,7,8),(10789,7,9),(12296,7,10),(12816,7,11),(12501,7,12),(6342,8,8),(12793,8,9),(12486,8,10),(12124,8,11),(11759,8,12),(6058,9,9),(12553,9,10),(12187,9,11),(10930,9,12),(6223,10,10),(12270,10,11),(12169,10,12),(0x167416,10,24),(54910,10,33),(0xb3eb1,10,47),(0x1d1365,10,52),(6304,11,11),(12859,11,12),(6586,12,12),(0xebe8a,12,48),(0x1ac71,14,51),(0x55781,15,50),(81536,16,48),(0x1996c,17,48),(69798,18,48),(0x22ea1,20,48),(0x88dea,20,50),(0x27b57,21,50),(0x313c6,22,50),(0x38415,22,52),(0x118a1b,24,35),(54897,24,48),(0x9d8a7,24,55),(47127,24,56),(46556,24,57),(0x307a5,27,50),(0x311b9,29,32),(0x24b45,29,33),(0x746f9,29,43),(0x6aed2,29,49),(9454,29,50),(82843,29,51),(0x4fef3,29,56),(0xea49a,29,57),(0x26e3b,31,48),(29341,31,50),(0x4b564,32,45),(0x8c289,32,50),(0x22da5,32,53),(14181,33,35),(0x2f5fa,33,50),(0x56f9b,33,53),(0x12d0cd,34,56),(0xa38d0,35,36),(0x101f76,35,43),(67785,35,45),(0x3f664,35,52),(0x127d10,36,54),(0x2c3f82,36,56),(0x67cb5,36,57),(11234,39,48),(29599,40,56),(0x25980,43,43),(0x9138b,43,51),(0x237fa,43,56),(0x87e18,45,48),(0x861e0,45,49),(0x14e6db,45,54),(0x28181,45,57),(0xf5be6,46,56),(0x477dd,46,57),(0x4671e,47,53),(0x14d88a,47,56),(0x604ed,47,57),(0x18ffa2,48,51),(0x141460,48,52),(0xe3637,48,53),(0x2097a8,49,53),(0x177888,49,55),(0x67b2f,50,50),(9288,50,57),(0x14cd55,51,54),(0x5ba9d,51,56),(0x1a1d64,53,56),(0xe0979,53,57),(0x21088,54,55),(0x1242ed,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(73291,![0,2,2,0,2,-2,-1,-3,-3,2,-4,4,2]),(49403,![1,2,4,-2,-2,-3,3,0,0,0,1,-3,4]),(135,![8,16,35,-17,-20,-27,30,1,3,-4,5,-26,40]),(638,![7,-27,-5,20,1,-21,-18,38,3,40,0,-7,20]),(622,![40,10,5,-15,11,-16,-2,-22,20,32,7,-16,-35])]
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
theorem conclusion : AffineWireTree.Solves t5550 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5550

namespace W113Vega13.C00.N5551
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5551
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5551.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x20c7b,0x1010210101100,[.raw 2 0x1df775f 27 0x137020f390a350a340a33232f0821181d021a0a18021304114617]⟩,⟨2,0x49534,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,59412,0x1200100111100,[.raw 2 0x1fdf55f 25 0xa3914350f310f2b0a22021d021a02180211020d2815012c02]⟩,⟨2,42266,0x1010120111100,[.raw 2 0x1ddf55f 19 0x5390a37022102200418020d0a0a0f0f012f02]⟩,⟨2,41081,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,82345,0x210010001111,[.raw 2 0x3df7f55 29 0x1320205390f3623350533053105300a2e052b0126101d0419020d2819]⟩,⟨2,29661,0x101201010011,[.raw 2 0x377ddf5 27 0xf390a350a340a33232f0821181d021a0a18021304114617013702]⟩,⟨2,0x38423,0x110101001120,[.raw 2 0x35ddf5f 19 0x12d020a390530021d021802160212020d0f0f]⟩,⟨2,48312,0x1001010110021,[.raw 2 0x1f775fd 19 0xa390530021d021802160212020d0f0f012d02]⟩,⟨2,31882,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5551.length) := [(2115,0,0),(3795,0,1),(3979,0,2),(3600,0,3),(2902,0,4),(2934,0,5),(4118,0,6),(3403,0,7),(3908,0,8),(4317,0,9),(3067,0,10),(3386,0,11),(3847,0,12),(2267,1,1),(3681,1,2),(3690,1,3),(3702,1,4),(2976,1,5),(3449,1,6),(2335,1,7),(2678,1,8),(4225,1,9),(2508,1,10),(4401,1,11),(4393,1,12),(2036,2,2),(3608,2,3),(3009,2,4),(3082,2,5),(4003,2,6),(3450,2,7),(4000,2,8),(3949,2,9),(3326,2,10),(3317,2,11),(3734,2,12),(2087,3,3),(3403,3,4),(3530,3,5),(3654,3,6),(2890,3,7),(3416,3,8),(4121,3,9),(2829,3,10),(4084,3,11),(3158,3,12),(23718,3,40),(0x13cee5,3,53),(0x22bd7,3,55),(2239,4,4),(4045,4,5),(2749,4,6),(3350,4,7),(2633,4,8),(2969,4,9),(3692,4,10),(4033,4,11),(3716,4,12),(2156,5,5),(3156,5,6),(4066,5,7),(3520,5,8),(2819,5,9),(4219,5,10),(3478,5,11),(2922,5,12),(2098,6,6),(3769,6,7),(4306,6,8),(4117,6,9),(3389,6,10),(3110,6,11),(3385,6,12),(2701,7,7),(4762,7,8),(2437,7,9),(5284,7,10),(2165,7,11),(2966,7,12),(2517,8,8),(3439,8,9),(4357,8,10),(2374,8,11),(2882,8,12),(2481,9,9),(2202,9,10),(4137,9,11),(3841,9,12),(2625,10,10),(2359,10,11),(3086,10,12),(0x174122,10,52),(2398,11,11),(3791,11,12),(2414,12,12),(0x243a8,14,45),(0x41ff2,14,51),(0x24d58,20,50),(0x64e72,22,24),(92116,22,29),(0x56af6,22,49),(92860,22,50),(0x2a8a3,22,52),(17731,24,28),(0x1923d,24,32),(54958,24,35),(0x6da24,24,51),(0x7c232,24,55),(0x74ad1,27,50),(0x44c0d,28,48),(0x40c29,28,50),(0x46203,29,29),(0x6bd19,29,32),(91738,29,33),(0xc5e54,29,47),(0xc769d,29,48),(0xe7376,29,49),(0x5e345,29,50),(0xdebee,29,51),(0x1af06,29,54),(0x156daf,29,56),(0x10e847,32,36),(15292,32,40),(0x25022,32,43),(0x46356,32,48),(0x9be41,32,50),(0x15f9d7,32,51),(0x33845,32,53),(0x3ce2f,32,55),(0x48251,32,56),(0x26eb1,32,57),(75961,33,50),(0x3ed84,33,53),(0xb7350,33,55),(0x58e5c,35,43),(0x2855f2,35,48),(0x277612,35,56),(0x22d5c8,36,48),(0x40607,36,56),(9407,40,45),(2556,40,48),(14404,40,56),(6884,41,48),(8357,42,48),(30726,44,48),(0x7d603,45,50),(0x31696,46,48),(0x37d50,46,56),(0x150d38,47,49),(0xc527d,47,53),(0x139eb2,47,56),(0x91245,48,48),(0xbc826,48,52),(0x1db8ae,48,53),(0x22d4d9,49,53),(0x132131,49,55),(0x44761,49,57),(0x2a682,50,50),(0x2ad5b,50,55),(0x84670,51,52),(0x4deb6,51,53),(0x19c3d,52,53),(0x247a78,53,56),(0x77509,54,55),(0x43d70,54,57),(56199,55,55),(0x52926,55,56),(0x113275,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(83,![18,-18,16,-1,-30,-8,26,25,40,8,12,-29,-13]),(2199,![0,9,-8,0,39,10,-5,-2,-40,-3,1,6,5]),(156,![18,25,12,14,-12,-22,10,-36,-11,36,-40,20,15]),(212,![9,14,10,-27,-1,-19,-2,10,-3,-7,10,-17,40])]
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
theorem conclusion : AffineWireTree.Solves t5551 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5551

namespace W113Vega13.C00.N5554
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5554
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5554.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x7af4366413ee,0x10210101100,[.raw 2 0x3df775f 25 0x139020a350a340a33052f0a24081d041a0218060d140c1915]⟩,⟨2,0xc5d0b8b66fba,0x10120101100,[.raw 2 0x3ddf75f 17 0x139020535052f022102190218040d0a0d]⟩,⟨2,0xfa50cdea1142,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa16fce6fbea,0x1200100111100,[.raw 2 0x1fdf55f 8 0x135020404012c02]⟩,⟨2,0xc0aacd3f0354,0x1010210101100,[.raw 2 0x1df775f 17 0x137020535052f0221041d021902180a0d]⟩,⟨2,0x833c214c31c2,0x1001010100210,[.raw 2 0x1f777f7 8 0x130020c04013a02]⟩,⟨2,0xc9342cffcf06,0x110101011201,[.raw 2 0x35ddd7d 8 0x13a020130020c04]⟩,⟨2,0x39172efee80,0x210010001111,[.raw 2 0x3df7f55 19 0x1320205360a35052e0220041d0218020d0a0f]⟩,⟨2,0xda3110bc48ea,0x110102011101,[.raw 2 0x35dfd5d 6 0x13a02012e02]⟩,⟨2,0x55811b6bee62,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x264dd5c4e08,0x101201010011,[.raw 2 0x377ddf5 17 0x535052f0221041d021902180a0d013702]⟩,⟨2,0x6d589ed9d5a6,0x110102001110,[.raw 2 0x35dff57 6 0x12d02013602]⟩,⟨2,0x83bd9a06d76a,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5554.length) := [(0x2a1c84e2c80d4,3,15),(0x6abd0a6411148,3,29),(0x51599454c115e,4,51),(0xac06f1af3e40,10,24),(0xedd28e531afca,10,47),(0xaa7c1988a0528,10,51),(0x9787a806276e6,10,52),(0x1301b333da624,12,24),(0x124a3d6a09b60,12,49),(0x13e78cd162a58,13,50),(0xc2c6fca24dd4,13,51),(0xd9417a13feb2,14,45),(0x1efbeba04154,14,50),(0x1957110e7c6c,14,53),(0x19d92f64a87d8,15,50),(0xcc172a1128c2,20,48),(0x7c4818a212c8,20,49),(0xf94a653126e0,21,57),(0x161a80dea03b4,22,24),(0xba87ed0936d8,22,29),(0xa49192dde118,22,48),(0x1eb1a55bf42ec,22,49),(0x276ce25710ee6,22,50),(0x4518db1ff6308,22,53),(0x25c29e3d72e34,22,56),(0x44a24f39e208,23,32),(0x4cc7665bdb42c,23,35),(0xdc019bf8510,23,57),(0x193076c12dc18,24,45),(0xe92a66a327ba,24,46),(0x1d15b1be922e6,24,51),(0xa4df308a1b0,24,53),(0x3e5db32d1c8c8,24,55),(0x2a26b6731fa98,24,56),(0x19d90eaf4c42c,25,43),(0xe92a66a327ba,25,54),(0x587b4e06988a,25,57),(0x2b182702608ee,26,50),(0x3147b6a988bc,26,53),(0x1e284ddcea2c0,29,45),(0x3837c260f4f0,29,47),(0x3afb2fec6e27e,29,48),(0x1878e2531273e,29,51),(0xfc640c5950ca,29,52),(0x434a7dfec404,29,53),(0x2c761de66d6b8,29,58),(0xad1887e6ef90,31,49),(0xba9f099058c2,31,57),(0x24936c78f0b94,32,36),(0x5d8d29156058,32,47),(0x2a11eb6998bf8,32,50),(0x16dd6db125bbc,32,52),(0x1708b8f77416,32,58),(0x1efa60a41c30e,33,50),(0xd96eada1809c,33,57),(0x9599dc394020,35,47),(0x6e5fddf4f0a64,35,52),(0x55b3a7a9faf5,40,49),(0xe79df655646,40,58),(0xaad655f91ff4c,43,43),(0xbeb6438c9dda6,43,51),(0x204c1f7cfda2c,43,54),(0x4d1eddd5792c4,45,48),(0xa4d91523ea586,45,49),(0x808b548be150,45,57),(0x2aeefcef6e8b,46,48),(0x25ba4be56ab74,47,48),(0x2844c24e8e76,48,50),(0x9d9fd52a9f1ae,48,53),(0xc3784c0a338,48,55),(0x16e0e9e2647c1,48,56),(0x1d70115896cc,49,49),(0x97e32fdce682,49,50),(0x65592043ad297,49,53),(0xfbd1b4196c07,50,50),(0x4d17c0ac392b6,52,53),(0x466eee537ef3,53,58),(0x50898887817ba,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5554 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5554

namespace W113Vega13.C00.N5555
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5555
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5555.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x427277d353de9f6,0x110101011120,[.raw 2 0x35ddd5f 21 0x233a0538053101261c2102200218280f013a020004]⟩,⟨2,0x6395e353b3cc1da,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af11013a020004]⟩,⟨2,0x24190a14d6b91d6,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013a02]⟩,⟨2,0x59e5ab1fe72d5e,0x110101211101,[.raw 2 0x35ddd5d 17 0x12a01280a2118200a1a46003c0d013a02]⟩,⟨2,0xae6868e27bec56c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x6fa45819407ebce,0x1200100111100,[.raw 2 0x1fdf55f 8 0x135020404012c02]⟩,⟨2,0x85fdcfed615c7fe,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d02013a0204020006]⟩,⟨2,0xbc8b6866a94ab58,0x110101000121,[.raw 2 0x35ddfdd 14 0x134020a04013a01330132020408]⟩,⟨2,0xecb9c281391a80,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,0x40e09d64ddb55a8,0x1010210101100,[.raw 2 0x1df775f 25 0x137020a3a0a340a2f052b06210a1d021906180412020d2315]⟩,⟨2,0x3fe2e923a353886,0x1001010200011,[.raw 2 0x1f77ff5 24 0x13a020004012a012901280127012614214620141a01af11]⟩,⟨2,0x55ec6043852a51a,0x1001010101020,[.raw 2 0x1f7777f 14 0x13a01330132060134020a020406]⟩,⟨2,0x571659256b34380,0x1210010001111,[.raw 2 0x1df7f55 21 0x132020c04053a05360535052f0420041d02180a0f]⟩,⟨2,0x30e8b7aa2e5075e,0x101201010011,[.raw 2 0x377ddf5 25 0xa3a0a340a2f052b06210a1d021906180412020d2315013702]⟩,⟨2,0x580d82ae96d22b2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x433978414069066,0x1011011200011,[.raw 2 0x1d75ff5 10 0x12e020a020006012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5555.length) := [(0xa87c3b08264cf3e,3,38),(0x40ff28ac49c944ca,10,47),(0x2a8a75f2e1cfdd6c,10,52),(0x558269636da49cc,13,24),(0x1c1b02ba74efe4f4,13,50),(0x26e9b70d2c356b4,14,14),(0x13d512f4b2878f78,14,24),(0x1d426d03ffb46760,14,29),(0x1852f3048b41cba,14,47),(0x13eb211023ef37da,14,49),(0x16224791ce23fbe2,14,50),(0x4fff8d562adf3e2,14,51),(0x2512ee4ac52e3f52,14,52),(0x2b3a9b981edf90a0,14,58),(0x1bf04e649c78e640,16,49),(0x5fabdc7f348354,20,24),(0x8fb97863d292656,20,49),(0x4d1c45e0cdd458c,22,22),(0x68de895594483f4,22,24),(0xeb41b4e8fa3cf4e,22,47),(0x1a6f978cdf836c,22,50),(0x122aec382a796bda,22,53),(0xe66f1f776f4e924,22,58),(0x85b43f1153de08c,24,29),(0x14b1ed9fe550da,24,38),(0x1d804d18a77c740,24,49),(0x185082a5550c1b2,24,50),(0x1a7664c2cf40faa6,24,53),(0x6d358e2d50d09cc,24,56),(0xaa904d9f9c02354,24,58),(0xba7f9d6e3ca4e3e,25,54),(0x1f2a13c047f518ce,26,50),(0x4fd355fcf17fcb8,27,29),(0x26234c29c117662,27,49),(0x2f0f2f828f592822,27,57),(0x4341b2d40e5666c,29,29),(0xdc82ebe0b17ced8,29,32),(0x1d8b8622668f2e08,29,33),(0x5421703498e830,29,38),(0x37137b7664e10866,29,47),(0x167e00e9fff92c1a,29,48),(0x2a4e10f7e5ede1f6,29,51),(0xd57bb92f301f6fc,29,52),(0x160225de63263aac,29,54),(0x17658e45e3b0f408,29,57),(0x15566b57c8c18b70,31,49),(0xc20f4b70e5e33c8,31,50),(0x3b6ed16369cc0f4,31,57),(0x81223639c12a1e6,32,43),(0x59e4fb52152b09c,32,51),(0x1b2b1f0fbaec6ba,32,53),(0x1867a466c3cf14aa,32,57),(0x81a0bd56d3c6a2,32,58),(0x186d8954ee6fd68,33,40),(0x47290ee5ff876e00,33,58),(0x26e109926bef7ea,34,51),(0x131d68752080f6,38,51),(0x9825f504bbc30,39,49),(0x761490b07dbbb9,39,50),(0xc4fae546fbfcc5,39,57),(0x1215c65d5945778,40,48),(0x3bb46bbc5759f91,40,49),(0x1da63a8464dee18,40,50),(0x3b81c7b7def21c8,40,54),(0xf3766071994247,42,49),(0x51d9656ea2c72224,43,43),(0x3d060a858ba1f0cd,43,51),(0x2ca42da31ccaf9,45,57),(0x4802b9d552c88db4,48,53),(0x1098385917abcca4,48,57),(0x6300adedd533a7d7,48,58),(0xe6b04a693d2142,49,53),(0xf53b4bc8c5c5f3e,50,50),(0x300a711585161caa,52,53),(0x9f55b9303747b290,54,58),(0x1c74664369238081,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5555 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5555

namespace W113Vega13.C00.N5558
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5558
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5558.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x185c92d0ae74d65d24,0x110102000110,[.raw 2 0x35dffd7 8 0x13b020136020304]⟩,⟨2,0x86a43b3a216a0982c,0x110101000210,[.raw 2 0x35ddff7 10 0x13b02013a0136012b06]⟩,⟨2,0x31fc4d3b13ec0470e0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xe1e4d9b2e682eeaa,0x2010110101100,[.raw 2 0x3dd775f 6 0x13702013902]⟩,⟨2,0xcf6e9fcccdcc5cfd6,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,0x16711ef45fd22380a0,0x1010210101100,[.raw 2 0x1df775f 27 0x137020539053405330f2f052b0a2402210a1d021a041802132317]⟩,⟨2,0x22eade03b01d1fc34a,0x1001010111201,[.raw 2 0x1f7757d 10 0x13a0136012b06013b02]⟩,⟨2,0x13e5841ed58c76b004,0x1011011200011,[.raw 2 0x1d75ff5 10 0x12e020a020006012b02]⟩,⟨2,0x916cdb3209a2ff866,0x1010200110,[.raw 2 0x3f77fd7 29 0x130020535053301281924232307210120031d0116280c050a0a001e19]⟩,⟨2,0x36b072d538b2cd24c,0x1010100210,[.raw 2 0x3f777f7 8 0x130020131020004]⟩,⟨2,0x929cc3fe3b4486f8e,0x1010100120,[.raw 2 0x3f777df 12 0x1300201390224020a020308]⟩,⟨2,0xe4758ba55984e6302,0x2101001010011,[.raw 2 0x377ddf5 6 0x13902013702]⟩,⟨2,0x319f539dfc04431ee,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x58887cda33282900,0x1010101120,[.raw 2 0x3f7775f 12 0x13002030401390224020a06]⟩,⟨2,0x3fa4cf4959cc5b9fc,0x210010001111,[.raw 2 0x3df7f55 19 0x1320205360a35052e0220041d0218020d0a0f]⟩,⟨2,0x45031d44c72c07366,0x10110101120,[.raw 2 0x3dd775f 12 0x1300224020a020308013902]⟩,⟨2,0xb328cc385e843e8cc,0x110120001110,[.raw 2 0x35dff57 12 0x13a0138012b022408013602]⟩,⟨2,0x4646a34d95beae1be,0x1011010001211,[.raw 2 0x1d77f75 10 0x13a02013b0136012b06]⟩,⟨2,0x14128df3fa456d3c10,0x110012000111,[.raw 2 0x35f7fd5 10 0x13b0136013206013302]⟩,⟨2,0x31e242829d36e49e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0xe5cd7fa21f6655590,0x110010001121,[.raw 2 0x35f7f5d 14 0x132020139013301300224020a0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5558.length) := [(0x77fef38d7645b7f300,0,29),(0x2025d157725ece90c,4,40),(0x5b3c6ad2b20bc37c0,10,33),(0x13f64ac0881bb82c58,13,51),(0x6eb13b524f056a6ce,13,53),(0x836f114518c5de0a36,13,58),(0x54488fdb4b19e95e00,14,36),(0x1af18c9443dc5a481a,14,48),(0xd7d1cb90939970d9a,14,50),(0x5af5ba27b9778f4fe,14,53),(0x44424f10c66eaeab44,15,50),(0x142fb511e103e3e9c,20,58),(0x3d4148ec9bc002003e,21,48),(0x1d86b42b8661621162,21,50),(0x37d71e2d082f674ec0,22,24),(0xe9fa86de8fce7ef9c,22,49),(0x1ba0fe7f439bed5dc8,22,54),(0x79405b67b2fbb4d04,23,58),(0x1e5b27ddab7a26d228,24,29),(0xafc99258f6cbe280fc,24,34),(0x2cb031630ace31038,24,40),(0x35f19f18e5f1c4e60c,24,53),(0x20b7ea8e41c37f8842,24,55),(0x2244ee96bb1189da4c,25,35),(0x3bf86b44711aa8a312,25,51),(0xd1a4b85135779a722,25,54),(0x1c0a2f2f66acd47d84,26,35),(0x880a47820fa334c70,28,29),(0xe87ddb4073fcca750,29,29),(0xf92d713d9d31bf36,29,40),(0x2519f7fbe5fdf42f34,29,43),(0x285afdb665baf7ff38,29,52),(0x5f62c74cca47c08d6a,29,54),(0x894efacf6bfb4d7b1e,31,58),(0x5b1468a22c72acb840,32,34),(0xbcd770177c1dcf6344,32,36),(0xc7bd6cd7b52881266,32,46),(0x278c25873a6f99488c,32,50),(0x756fce9f25410e1ee2,32,51),(0x6eeecc700b74e9e37c,32,56),(0x9dd307c816fe20abec,33,35),(0xc9f7f0018ea5d1d02,33,53),(0x36f0174504a1288b96,33,55),(0x4f40303676b0c668e0,33,56),(0xf2d2ce335b42f2d996,34,43),(0x26a208ff28512aef32,34,54),(0x248d6f59d07efab97c,35,43),(0xe1cededbba900364,36,40),(0x18a65462e98f8ceb2fa,36,54),(0x36302420d2e43f90f,40,54),(0x99d3cf9cd71de1a3b,41,58),(0xd2205967209a181,42,50),(0x656fed0b5447824b,42,52),(0x96f2a16903c1a7041e,43,43),(0x122c6fad6f81a4e894,43,53),(0xcea0f4291aa21cabc0,46,48),(0x1bcc9b6fea980b9ba1,46,49),(0x10a00d0d93a991614b,47,57),(0x24a8ea550310b1c8dd,48,48),(0xc4e7cf537455fdf4e6,48,53),(0x36961093049847daee,49,51),(0xf825fa417de0b2763c,49,53),(0x29294e7c0ffffe368a,49,56),(0x6387fbab65b1df2a92,50,59),(0x519866e1a92247f8b7,52,53),(0xb4c0526d86b49f89d9,52,55),(0x423d5fe12609c5e0fa,52,59),(0x51ee0e4d1a3ade4feb,53,57),(0x848ce84a4a0884456d,55,55),(0x85fed7c17ec680265f,57,57),(0xde1fcb7bc9bbf2e304,59,59)]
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
theorem conclusion : AffineWireTree.Solves t5558 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5558

namespace W113Vega13.C00.N5559
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5559
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5559.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x4979dbfc02b25f89b0bfe,0x1001010111200,[.raw 2 0x1f7757f 12 0x13b01310130060134020a04]⟩,⟨2,0x37f440c135d3d3a15f3ee,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13b01310130022408012c02]⟩,⟨2,0x83b14effe6d37e7864ba0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x75102d83a94db74329f8c,0x1010210101100,[.raw 2 0x1df775f 27 0x137020539053405330f2f052b0a2402210a1d021a041802132317]⟩,⟨2,0x6331d7a4642d11cff67e,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013b02]⟩,⟨2,0x325444bc07cc58352748c,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x47d679b09597b70e13c7a,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,0x1c739052d3cabc86742cc,0x1201001010011,[.raw 2 0x1f7ddf5 33 0x1390202ac3805ee37193403c23202ac3005d52b0b2a18283c20321f3c1d099717]⟩,⟨2,0x34fe888bcc137fd32a9d6,0x1011011200011,[.raw 2 0x1d75ff5 10 0x12e020a020006012b02]⟩,⟨2,0x1ce520a5cba9190ea9640,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x56a7d6585108e2ba3e21e,0x2101001010011,[.raw 2 0x377ddf5 6 0x13902013702]⟩,⟨2,0x5b3d5d7c37f4e6f6b1152,0x1002010111001,[.raw 2 0x1ff757d 27 0x13b02053a0538053705350534053305310a300220061d020e0f17]⟩,⟨2,0x39c211140b57ba8f42928,0x1001010112001,[.raw 2 0x1f775fd 6 0x13b02012d02]⟩,⟨2,0x1a60f1934c172e6ae06e2,0x1001010111002,[.raw 2 0x1f7757f 8 0x13b020134020a04]⟩,⟨2,0x906d19a37012b56c30b16,0x110101001120,[.raw 2 0x35ddf5f 14 0x12d02013b013901300224020a0a]⟩,⟨2,0x5a3de92017700ea4b008e,0x210010001111,[.raw 2 0x3df7f55 19 0x1320205360a35052e0220041d0218020d0a0f]⟩,⟨2,0x1412940d78fada191ca04,0x1010200110,[.raw 2 0x3f77fd7 29 0x130020535053301281924232307210120031d0116280c050a0a001e19]⟩,⟨2,0x4810af464616f0de959c2,0x2010100110,[.raw 2 0x3ff77d7 27 0x13002053b143a053905350534053314310128081d021c02122817]⟩,⟨2,0x197e32820e25f9516cddc,0x110102001110,[.raw 2 0x35dff57 6 0x12d02013602]⟩,⟨2,0xbdf608d4949f82ae7384,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5559.length) := [(0xa280ed409836c18d1f258,13,22),(0x1a37e650ca02ff267bd128,13,53),(0x28e1aa6ffe4865a1ff74,13,58),(0x1082e59ec8a56503634,13,59),(0x18f623fe488487b36a680,14,29),(0x66a4eb32553fae4ea708e,14,46),(0x2da58e5ee4043d36e31cc,15,53),(0x99fe38ab3b72c870e93dc,15,59),(0x62333a3621ca8ae9bbd80,16,32),(0x8e722d686c7f9ec42289a,16,49),(0x1a1229ec268b52644739c,17,48),(0x73e86f9e195d49da44c00,19,48),(0x1f3682852d5df153f7bc,19,52),(0x3474b92a3694bb4177480,20,49),(0x7a656fb3c2256b650150c,21,36),(0x2f02048392aac197191fa,21,48),(0x957e9e2bbe300653bc2c0,21,55),(0x110389d518b510619cb740,22,24),(0xfb7d78e935939633eafe2,22,48),(0x11eaa176da4469e0511dd2,22,49),(0x2d7aceb749aa6345f82e4,22,52),(0x597a78e6102237dc2d342,22,54),(0x7a683fb1ce622df9dc5c,24,28),(0x89e66fc426b1c1c037848,24,29),(0xf5df560fca0d50d610844,24,35),(0xd5dc92a081227129db49c,24,51),(0x26c4cbcf846cce32f39382,24,53),(0x54cad1a4f3b90a62f3728,24,55),(0x1347fc4e65db53c1ebf7ac,25,35),(0xc8aee9922cc1478fef002,25,51),(0x2fe43aab4e2f23b89d3fc,25,59),(0x14567fff6a8cbcdb60a6c,26,35),(0x3afce15632abfafd14c8a,27,55),(0x4983bb5a4eab281ede904,28,36),(0x87d87e01103962fcd591c,29,29),(0xbdd125736129273c4e6ec,29,32),(0x62b94e449d71f734dbc44,29,33),(0x66b148b4b900b0a76566,29,38),(0x67ec766612e8487462a8c,29,49),(0x1beaf3f29de57625fe30ec,29,54),(0xaed5c61cfd103b2b4e4d6,31,45),(0x152982b3952f5ec1693da0,31,55),(0xf7f57d07c2b0cf22ce4aa,31,58),(0xa34a732db8be88a448084,32,36),(0x1e942247b61efef699ac32,32,43),(0xae3c5b86b44a7d5557758,32,46),(0x113e33c78adfb08cf30ff6,32,51),(0x1c813d5dc0be9ce38f88a,32,53),(0xf1916c5225ceff5f3ce8,33,40),(0x178414a369c36623978178,33,53),(0x14f5dc508a1931b403f546,33,56),(0x35e8b3c96df95d4c803e8,36,38),(0x1d1029900df168aa66e1,38,53),(0x333c2ea2e97ef0146a6,38,55),(0x32974805a5d289202f984,38,56),(0x332fc1193766d2a73bcfb,38,59),(0xc360b1cd01008130a68a,40,54),(0x10af017a851684881fc32,40,59),(0xba28c11a8f64d78817f7,41,52),(0x2bce3950af4a6060004e0,41,58),(0x2a9dba3192d4bb78220a,41,59),(0x137be1211c5ebe731f2d2,42,48),(0x28da60febe67068166945,42,52),(0x5a31353f00cd4aad68ec8,43,43),(0x3a16087b18ef50c1674dfd,43,53),(0xa79a0b772c80c938bb57b,46,52),(0x14802c5d41387bcfc00471,48,48),(0xf13ab3129662eec275bf6,49,53),(0x22a1f0e55eca659e30be76,50,50),(0x49f45c95bbf9112b927fd,55,55),(0x12d0c720a09a984a2eec74,55,58),(0x2cb4066b985936c9620a0e,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5559 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5559

namespace W113Vega13.C00.N5562
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5562
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5562.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1973919c1283e74c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1e1d3879cf608a86,0x110101011201,[.raw 2 0x35ddd7d 8 0x13c020130020c04]⟩,⟨2,0x8002b52a2de42b2,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,0x8963402d79e4b86,0x2010110101100,[.raw 2 0x3dd775f 6 0x13702013902]⟩,⟨2,0x1abb5b770f6c9d98,0x1010210101100,[.raw 2 0x1df775f 27 0x137020539053405330f2f052b0a2402210a1d021a041802132317]⟩,⟨2,0xdb5e9c931dbc67e,0x1001010200110,[.raw 2 0x1f77fd7 16 0x130020c04013a01330132020a02000a]⟩,⟨2,0x22026e3c6af9142,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x13f644c38284524,0x1201001010011,[.raw 2 0x1f7ddf5 29 0x13902053a05381937053514320f300f2b01280420021d041b02102d19]⟩,⟨2,0xe6912c2c209bc48,0x2101001010011,[.raw 2 0x377ddf5 6 0x13902013702]⟩,⟨2,0x851810c9cc312bc,0x110102011101,[.raw 2 0x35dfd5d 6 0x13c02012e02]⟩,⟨2,0x3e158cd5fe13c0a,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13b02012c02]⟩,⟨2,0xa95927048e38658,0x1011010200111,[.raw 2 0x1d77fd5 16 0x130020c020a020008013a0133013206]⟩,⟨2,0x5a7b7486537ee3c,0x210010001111,[.raw 2 0x3df7f55 25 0x13202323b323a32391935192e012a0129012802260a1d7d15]⟩,⟨2,0x26116eca15c48d2,0x101201010011,[.raw 2 0x377ddf5 27 0x539053405330f2f052b0a2402210a1d021a041802132317013702]⟩,⟨2,0x17c87ff8fc289d90,0x110102001110,[.raw 2 0x35dff57 6 0x12d02013602]⟩,⟨2,0x3658da51365f622,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5562.length) := [(0x52dea35cbca488f8,3,24),(0xb3597e06467ece08,3,29),(0x31d953cffe5ea60,3,38),(0x7832c55c284bcff4,10,23),(0xda647cb1b116d360,10,47),(0x1e3c335e7531360,10,51),(0x85ca817f03221dd0,10,52),(0x6ef3ddcbf24be70,13,24),(0x17fafeef5098a980,13,47),(0x4273bd99908d4c2e,13,51),(0x8d6c7ccaea79dd68,14,36),(0x180f0b5b059de6a2,14,45),(0x55060130f460712,14,51),(0xa8c3207a9f0d054,15,24),(0x3a3eb24d103ab4ce,15,50),(0xfc45e92f9741094,16,49),(0x3665aba6e5dbb036,20,48),(0x8947ff289801522,20,49),(0xdf0ff7eb48fc1cc,22,24),(0x14a7f02601cf9580,23,35),(0x42b3c0d8916c1c88,23,58),(0xd193e2a26b59994,24,25),(0x13ea9bf3e14a47a4,24,34),(0x10f8e3170518f188,24,35),(0x168e175c7d5ac842,24,46),(0x57518583615fddfa,24,51),(0x1fef7e9193b028b0,24,55),(0x29e6f6ecebcced9c,25,54),(0xcb7ba3b4783a6e8,25,58),(0x952bc2a012a5f362,26,50),(0x397ef11c7b8c6400,26,53),(0xfa18b2aab2d90da,26,58),(0x7e4886f06619db2,29,45),(0x26920b6899b52aa,29,47),(0x7d99eb1e7e82a574,29,48),(0x211ed6b5b1799b22,29,51),(0x7c874653fa67d73c,29,60),(0x2357ee32b328fc5e,31,49),(0x247d38f5cdfa77f4,32,36),(0xed7fed97fc2554a,32,50),(0x4b34e46d35574656,33,53),(0x5ded16d94bd86d7e,33,60),(0x558dad5b7a0e89b6,35,47),(0xdb5c48abf4a94162,35,52),(0x4ce587d51622cd4c,36,48),(0xd341ff526f1bc8e,38,50),(0x164820d6b7dece4,39,49),(0x3ecf416346caa82,40,49),(0x1ba42767081fa4e,40,59),(0x7dc1eaa55cc2b24,40,60),(0xcff65dcbb0a512e3,43,51),(0x105171d4ea3acd4fc,43,58),(0xd7520081efdc85a7,45,48),(0x5dabe8259a1ef7d8,45,49),(0xc08a2e157b14bf4,45,59),(0x252a9c7180053df3,46,49),(0x4cd790e31fca472c,46,59),(0x1d6b7eb1b06b2ac9,47,48),(0x3311daf8964642c3,47,57),(0xf11fd7595085be6,48,51),(0x1c5aeda53b376d93,48,52),(0xec514b70ebdc8076,48,53),(0x8f4d5847b10918d3,49,53),(0x13d8e44d697bf52f,49,55),(0x50a37678b52b9943,51,59),(0x326c8aa6fbe24cf5,51,60),(0x477384fc62be7,52,58),(0x399a5443ae6c3e8b,53,53),(0x379e647f263934b7,53,59),(0x78fa0ca6d7912438,54,58),(0x379af1ca4f0631ef,55,55),(0x39462a0c82ee58e9,55,59),(0x5b3a9d89cea286a,56,59),(0x8eca59e26b7b883c,57,57),(0x1baf0ac9f745ad17,57,58),(0x149d9295881938b0,58,60)]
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
theorem conclusion : AffineWireTree.Solves t5562 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5562

namespace W113Vega13.C00.N5563
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5563
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5563.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x59d1bb8f927722c3d9c,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af11013c020004]⟩,⟨2,0x67833f70c7532797aca,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013c02]⟩,⟨2,0x3e0b74daf8816c48086,0x110101211101,[.raw 2 0x35ddd5d 17 0x192b01280a2102200a150a001e0d013c02]⟩,⟨2,0xb501f41797d6e6bee28,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,0x1640260425c797229e84,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x20d8ac2ac95890cbca16,0x110101000121,[.raw 2 0x35ddfdd 14 0x134020a04013c01330132020408]⟩,⟨2,0x162ca7b4bb6fd3539ff8,0x1001010200110,[.raw 2 0x1f77fd7 16 0x13c020204013a01330132020a02000a]⟩,⟨2,0x2d47ec3739845efa94c,0x1001020111101,[.raw 2 0x1f7f55d 12 0x13b01360132060138022404]⟩,⟨2,0x2c60841c32962d2d9ee,0x1011010200110,[.raw 2 0x1d77fd7 16 0x13c020a020206013a01330132020008]⟩,⟨2,0x62e5f139311adaee220,0x1010210101100,[.raw 2 0x1df775f 25 0x13702053c053905340a2f052b0421081d0418021702131e15]⟩,⟨2,0x52524156079a485e37e,0x1011010200111,[.raw 2 0x1d77fd5 16 0x13c020a0202020008013a0133013206]⟩,⟨2,0x1bfec7464c602fa44874,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d02013c0204020006]⟩,⟨2,0x36c2a025099ff37c808,0x1001010110021,[.raw 2 0x1f775fd 10 0x13c0204020006012d02]⟩,⟨2,0x1d625a85e4bd6c6c55e0,0x1001010200011,[.raw 2 0x1f77ff5 24 0x13c020004012a012901280127012614214620141a01af11]⟩,⟨2,0x9e2edcecc1c5871f10c,0x1001010100020,[.raw 2 0x1f777ff 20 0x13c02012a01290128012701265a21141a01af0f]⟩,⟨2,0x2a5008732256b2a84e08,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13b02012c02]⟩,⟨2,0xc1586e188e5a6c989d4,0x1001200111100,[.raw 2 0x1f7f55f 8 0x13b02012c022404]⟩,⟨2,0xc23df600ce29a39fb0e,0x101201010011,[.raw 2 0x377ddf5 25 0x53c053905340a2f052b0421081d0418021702131e15013702]⟩,⟨2,0xd7dada0d8991d82cd04,0x2101001010011,[.raw 2 0x377ddf5 6 0x13902013702]⟩,⟨2,0x63b087ac8a3ef318f82,0x210010001111,[.raw 2 0x3df7f55 32 0x13202323c643b01963a01963932353233042a022902280726141d0a1302f719]⟩,⟨2,0x13c46ba692c6d213dd48,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x45d22eea899ce0eff32,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5563.length) := [(0xb7d780157d58eec995c,4,40),(0x5498295a073f766a99ba,13,50),(0x41cb473a9a99e7bc5b24,13,54),(0x1665421903be01df62f0,14,33),(0x22aec544da3461519424,14,36),(0x140edccf3e3bd2e51968,14,50),(0x377b70a304f7a582928c,14,55),(0x741fbdc62f35205a3c36,14,60),(0x17a856233108d30ff9a6,15,50),(0x1768a6e23ef5d7b98d12,16,49),(0x25204dc9db21f273e136,16,50),(0x1a99f76d10e2a10247f4,16,59),(0x10856721aed2c232bf4c,18,59),(0x1e817adb8d9985abf1a6,20,49),(0x25d1408881e6ed40e2c,21,29),(0x43807a5acb79d683414,21,50),(0x3f78d74464bec3d811b0,21,60),(0x2002b794c88cb3755dc,22,22),(0xd3de0319ab9e7780170,22,24),(0x68f7d89dee04b8e6334,22,50),(0x198b4bc436e2cada281e,22,57),(0x185bd5b1712b8cdf5c36,22,59),(0x2cdc6ec223819fe5a2dc,23,29),(0xc71594425d86b6e5184,23,48),(0x1131bff35ed4975396c8,24,32),(0x2e2cd881a96b643fc588,24,33),(0x4e58abff742388084568,24,51),(0x5a9a73810e2248995572,24,53),(0x3d4f00acb7ddefa5cd96,24,55),(0xaf49b83e46a7e9363c2,24,60),(0x2c87c51fe0885eee1118,26,50),(0xf6cd445e6741231d730,26,54),(0x306a6bee632547aef028,26,57),(0x6fad3dbe1c7c95f2a26e,26,60),(0x8b623ef017153ce3e90,27,29),(0x2a1f373b4e7958a2be04,27,55),(0x9fa1aa40f3c1d1759dc,29,29),(0xc5b2d0c12d1d39f43c8,29,32),(0x23c035f79905cb644f62,29,52),(0x28007a2c9c8245f0c278,29,54),(0x8e4d4fa0a8296245b578,29,56),(0xb8c8acd057291430,31,48),(0x4c6f7fb49f88f1ff6cc,31,49),(0x469f59e4293fe792caa,32,40),(0x44d263c8f971e8acb6d2,32,53),(0x4910e050e33ccc240b40,32,58),(0x31f5958e428cf717ae6,33,38),(0x2f77e8730137eb549008,33,53),(0x1cb368e03ccbc2bcc7d8,33,55),(0x28dcfd6f6cbe7cc2d160,36,48),(0xc10a4013736c3359222,38,60),(0x6dc2c41ffa22052bd38,39,49),(0x34bb9b672389a545e08,40,48),(0xca03af73ad2b810cf3e,40,49),(0x9244ce68a8c3e77cf06,40,50),(0x16b6fe9de4ed42ad4bc4,40,54),(0x5a1e941eea60137b57,40,59),(0x1f92cbb17e0f77d9d14,41,50),(0x39cc48c5104e5dc6aeb,42,52),(0x1b59a64b675e510aff8,42,59),(0x763cf825fd3a03d3d40,45,56),(0x6bf4f18e59773500d8bd,47,60),(0xeb8643e379a56243f65,48,53),(0x6b0f4107acf10de2592d,48,55),(0x49b936fa08b1c5c22505,48,58),(0x9ba3682b6033e46fba6c,48,60),(0x173150479ca9ac4a899f,52,52),(0x1af2ccf6dcfbc6687a34,52,53),(0x101130849546ea74f28f8,54,60),(0x10cd5b511c22a5f0cca51,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5563 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5563

namespace W113Vega13.C00.N5565
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5565
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5565.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x3636cb00f4987dbb8ac,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b02193b14390538052f0128021d021608140a0e1e0c3c15]⟩,⟨2,0x91dd7eb32b11413e3a0,0x110102011100,[.raw 2 0x35dfd5f 23 0x13c02053b0536053505340a2e021d0219021704161413]⟩,⟨2,0x8716232f9bf9503841c,0x110101011200,[.raw 2 0x35ddd7f 10 0x13c020130020c020006]⟩,⟨2,0x209cb0267e76c4eda12,0x110101011201,[.raw 2 0x35ddd7d 10 0x13c0200040130020c04]⟩,⟨2,0x6caea47b07b69f9ca76,0x1001010200110,[.raw 2 0x1f77fd7 16 0x130020c04013c013b0133022202000a]⟩,⟨2,0x5d1d427fdc461ffae38,0x2010110101100,[.raw 2 0x3dd775f 6 0x13702013902]⟩,⟨2,0xcdfb31bab00241b20e,0x101001010211,[.raw 2 0x377ddf5 12 0x13c01390130020008013702]⟩,⟨2,0xc779decfb49ab2bdc90,0x101201010011,[.raw 2 0x377ddf5 27 0x539053405330f2f052b0a2402210a1d021a041802132317013702]⟩,⟨2,0x7a824917d88a953a,0x2101001010011,[.raw 2 0x377ddf5 6 0x13902013702]⟩,⟨2,0x16486856a229339ce1a,0x1011010200110,[.raw 2 0x1d77fd7 16 0x130020c020a06013b0133012b020008]⟩,⟨2,0x56162b2a7bdb58945aa,0x1010101120,[.raw 2 0x3f7775f 14 0x133013201300601390224020a06]⟩,⟨2,0x1268992cccce27dfca8,0x10110101120,[.raw 2 0x3dd775f 14 0x133013201300224020a0a013902]⟩,⟨2,0x768f21e02b256073a24,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x293f8715f465301be,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x21467b2ffa2523e18b6,0x1011010200111,[.raw 2 0x1d77fd5 16 0x130020c020a020008013b0133012b06]⟩,⟨2,0x94f8049c94a2a2406a,0x1001010100210,[.raw 2 0x1f777f7 10 0x130020c04013c020004]⟩,⟨2,0x162587abe02c25e31a6,0x1001010100211,[.raw 2 0x1f777f5 10 0x130020c020006013c02]⟩,⟨2,0x3401bdc4061988ce4da,0x1001012100011,[.raw 2 0x1f777f5 23 0x53b0536053505340a2e021d0219021704161413013c02]⟩,⟨2,0x27310de5600ab715a9e,0x110102001110,[.raw 2 0x35dff57 6 0x12d02013602]⟩,⟨2,0x3a04983aceb47c247a2,0x110012000111,[.raw 2 0x35f7fd5 8 0x13b020204013302]⟩,⟨2,0x1243beec119eed0920e,0x1100101010021,[.raw 2 0x17dddfd 14 0x139022404013301320130020a08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5565.length) := [(0x2b933ea996fe17d319a,3,40),(0x17a71a6d619d0fe08518,4,23),(0x5ef54f18001959bc526,13,24),(0x175c05d3d1963a9d9c4,13,59),(0x369ba73eca64d78e78c,14,22),(0x4ab90d87387658f4019c,14,36),(0xb8d6bd414a6f9f23842,14,45),(0xe6f7f69002dcf0c608,14,46),(0x1a7f6c58951b9592960,14,55),(0xca941a82a969ba94d08,14,59),(0x563e383b286e103c204,15,24),(0x6fddaf8af15c281e232,15,50),(0xabe27174230701d6822,15,53),(0x61793c0124ae3fac46e,16,24),(0x91e85ad9914a274c476,16,53),(0x2a1be438be5788e0cda,16,57),(0x6f90115d1c032eb50e,20,24),(0xddce895d3994d3d7e8,20,60),(0x11f5f62a822ac8a6ae4e,21,53),(0x793e44346c7a5100bf8,22,22),(0xc37f8a7be9bf72c6cee,22,24),(0x109bf356599ba16a3a00,22,29),(0x83b67f888498bf8fed4,22,53),(0xa51c8a0b5b28a0c83c2,22,56),(0x553027a9142014a9884,23,29),(0x36cdc8f1ca75fc393d88,23,34),(0x1361a47f3a115c80d4d8,23,58),(0x60884a08c18a93be806,24,25),(0x6265c390b45ee876962,24,32),(0x8e87518c8e0eb99712a,24,33),(0x284c4935ed03879ba12a,24,51),(0xa586aaf308ec91a87b8,25,59),(0xa22fd3905e337b732e,26,40),(0x33dde53b4c3fa28d3fb4,26,47),(0x130bae9e109cdb898444,26,50),(0x1730fa5fc76024b62aa4,26,53),(0x12331cedd9b3e63b7478,26,57),(0xa1091869bb66a947d2c,26,59),(0x844f4ec5ab310fbb0a,27,29),(0x1738a6cbde39b11bcd4,28,29),(0x5a47921777f0de283a4,29,29),(0x37fa787525d3d0166a8,29,31),(0x3b0975d2044b77744cb9,29,47),(0x15caf538ea6ada4022a,29,48),(0x14155759df2915c02c0c,29,51),(0x30e99ef26a877dc25b3,29,52),(0x31042b79e655ecd2a52,30,60),(0x11cd5781f3509e9eb9a8,31,50),(0x99d7f9f772e631fb9da,32,52),(0x13bcd7b2d41d840334f2,32,53),(0x2adbf5bdbef52ea1f30,33,47),(0x436c6a76bf0ca82d60e,33,50),(0xeff75ba81298914434,33,57),(0x2d99c79d7e5ba749e10e,33,60),(0x131a0acf7650c46550,36,38),(0x11c1b28ff941d58391e,36,40),(0x1404f12d4ddaccbcd26,38,51),(0x5d20e4fc3f6cf33034c,38,59),(0x1cda97e2c630de35363,39,48),(0x16efe08245e82a9b128,39,60),(0x76056da61b4df27caa,40,50),(0x34ef46994dfa6dde5ee,40,54),(0x4c0b923b27c6589dc5f,40,60),(0x192d2c59faca854283f,41,52),(0x738acc89bdb3228b04,42,48),(0xe679a8b15f34a7eea6,42,59),(0x23f81576d8d5cec566db,43,43),(0xa4db9c7cfc58d70b4d9,53,53),(0x42e5bc240907afdecc9,54,59),(0x532454d863231a59512e,57,57),(0x4e16dadb3e2a576895e,58,58)]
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
theorem conclusion : AffineWireTree.Solves t5565 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5565

namespace W113Vega13.C00.N5566
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5566
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5566.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x25edb2520eefea,0x110101011120,[.raw 2 0x35ddd5f 8 0x12d020404013c02]⟩,⟨2,0x4eb047e2afb7b2,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b02143c053b05390a380f2d0128021f021d02160a0e060d1e0c3c19]⟩,⟨2,0x9562fa1623b1d4,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013c02]⟩,⟨2,0xfdf8a8964af2c,0x1001010200110,[.raw 2 0x1f77fd7 16 0x130020c04013b0133012b020a02000a]⟩,⟨2,0x2074e5861bf554,0x1011010200110,[.raw 2 0x1d77fd7 16 0x130020c020a06013b0133012b020008]⟩,⟨2,0x1cdd24b21f13bc,0x1010210101100,[.raw 2 0x1df775f 29 0x137020f3c053a0f390a340a33282f0a2b0a240e21181d101806135f19]⟩,⟨2,0xa2ab2255182b12,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013c020404]⟩,⟨2,0x403a0765fcf948,0x1001010100021,[.raw 2 0x1f777fd 8 0x13c02012d020404]⟩,⟨2,0x678763ee7d72c4,0x101201010011,[.raw 2 0x377ddf5 29 0xf3c053a0f390a340a33282f0a2b0a240e21181d101806135f19013702]⟩,⟨2,0x603685a698eca,0x1011010200011,[.raw 2 0x1d77ff5 23 0x13c020a0405340531052f052e0a2b0620021a02171411]⟩,⟨2,0x94daf07850fd46,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013b02]⟩,⟨2,0x12d1820e46b46c,0x1011010200111,[.raw 2 0x1d77fd5 14 0x13c020a020206013b0133012b06]⟩,⟨2,0x2462f06480f62,0x1001010110021,[.raw 2 0x1f775fd 8 0x13c020404012d02]⟩,⟨2,0x794ef91d8b2fd8,0x1211011000011,[.raw 2 0x1d75ff5 29 0x143c053b05390a380f2d0128021f021d02160a0e060d1e0c3c19012b02]⟩,⟨2,0x92157c27c2082,0x110012000111,[.raw 2 0x35f7fd5 8 0x13b020204013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5566.length) := [(0xe9ba3f98257692,0,43),(0x2439594679f1786,2,53),(0x2e2b20ace2dbb2e,10,47),(0x5c5fb31f02c48,13,24),(0x5bc2b4ea4a7dfc,14,36),(0xcd24ced551e78a,14,55),(0x2209f05ba197fcc,14,59),(0x4d0bdd90b26bfc,14,60),(0x37db71df2dd23c,15,24),(0xac6db5edf65a82,15,51),(0x449737b71f02a,16,49),(0x6318b648fea4d2,16,50),(0x1a588c28abcc4b6,20,49),(0x4d8db978fdf4c8,20,50),(0xbef66950860074,21,29),(0x7d064f25387be,22,52),(0x46784f13a386dc,22,53),(0xc0624922d6ad6,22,59),(0x1f4774f6f0fc10,23,29),(0x3196b6014ad8f8,23,50),(0x20082968c014ac,24,25),(0x65fee823c3eaa4,24,29),(0x60092cc77f01d4,24,33),(0xc6cf92c14186fc,24,36),(0xd7681e68fe70c,24,40),(0xa5df7dacbe06ae,24,51),(0x113f0929d61f226,24,57),(0x123bd7e9c8c0dbe,24,60),(0xbdb2d2984e8c4e,26,50),(0xb29dcc6b88a6b6,26,53),(0x9414977bdbee9c,28,36),(0x1511b00e8f1e5e,28,58),(0xb25ef4a4abbde6,28,59),(0x17a2e49822c904,29,32),(0x1cb7e2b6b84bfcc,29,33),(0x29ae3ba40a9c1f0,29,47),(0xeea47276bdc348,29,48),(0x2e05d569b6ee3f8,29,51),(0x76fc6a95991dbc,29,54),(0xa15f20a227a556,31,49),(0x13ce6a4924cfbe8,32,36),(0xb4823bdaddc68,32,40),(0x57ca9812303afa,32,43),(0xb4c659e0f82f4,32,53),(0x18487131d6eb51c,32,58),(0x66cd17641b3a4,33,40),(0x191111e5d581f50,33,50),(0x240200025e013a2,33,53),(0x572718d257c312,33,55),(0x54e7336617432,36,49),(0x79d33614ecd5d,39,49),(0x2a6cdedf7788b6,40,49),(0x16b5ef451fe160,40,50),(0x12303e2a32b3a8,41,50),(0x5689fb72150975,43,43),(0x25c1f78c1c80840,45,48),(0x5e5cd2b510a881,47,55),(0x7220c8ff0f9659,48,52),(0x9236e27ce200e5,48,53),(0x236d993929a63b0,48,55),(0x54bc808c291cf24,48,60),(0x1723c67dcb4290b,49,55),(0x7cd64a8bea708f,49,58),(0x22a416cc53892ae,49,59),(0xeb3ad9b273cf46,51,54),(0x17fa035393cdb12,51,55),(0x1a0f99ade63d4d0,51,58),(0xa8aea5e2fb3d3c,51,59),(0x235b3ae322a3d7c,52,53),(0x23b81ffd177ead0,52,55),(0xe778f04e27417,53,54),(0x5aca4183063607,54,57),(0xe61d5989b0f770,54,58),(0x5fa66e0146b8f9f,54,60),(0x5beaf83845f34a,56,59),(0x50eca9781429135,57,57),(0x3d3ef7ae4be2c3,57,60)]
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
theorem conclusion : AffineWireTree.Solves t5566 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5566

namespace W113Vega13.C00.N5568
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5568
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5568.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xe094a8a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xbc38961,0x1001010100120,[.raw 2 0x1f777df 16 0x130020c040136013301320224020a0a]⟩,⟨2,0x44f5a64,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x2cae898,0x101001010021,[.raw 2 0x377ddfd 16 0x136020133013201300224020c020a0c]⟩,⟨2,0x2da02b1,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x633933b,0x110101011021,[.raw 2 0x35ddd7d 16 0x136013301320224020a0a0130020c04]⟩,⟨2,0x304b871,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x40477bf,0x110101010021,[.raw 2 0x35dddfd 16 0x1360224020a06013301320130020c08]⟩,⟨2,0x502aa37,0x1001010101120,[.raw 2 0x1f7775f 16 0x13301320130020c0801360224020a06]⟩,⟨2,0x53aa9be,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x5f9905,0x110010001121,[.raw 2 0x35f7f5d 16 0x132020136013301300224020c020a0c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5568.length) := [(0x972ae,0,0),(0x12e46c,0,1),(0x12e6cf,0,2),(0x12e4c5,0,3),(0x12e39e,0,4),(0x12e796,0,5),(0x12e663,0,6),(0x12e4f1,0,7),(0x12e4bf,0,8),(0x12e3fa,0,9),(0x12e5e7,0,10),(0x12e574,0,11),(0x89e9b7ae,0,12),(0x1331757d9,0,36),(0x244e1fec,0,46),(0x225c1f9a,0,47),(0x97170,1,1),(0x12e5ff,1,2),(0x12e5ef,1,3),(0x12e424,1,4),(0x12e7b6,1,5),(0x12e601,1,6),(0x12e3cf,1,7),(0x12e654,1,8),(0x12e5ad,1,9),(0x12e4a7,1,10),(0x12e682,1,11),(0x12e24a,1,12),(0x97178,2,2),(0x12e66e,2,3),(0x12ea03,2,4),(0x12e458,2,5),(0x12e28f,2,6),(0x12e47e,2,7),(0x12e496,2,8),(0x12e535,2,9),(0x12e348,2,10),(0x12e5f1,2,11),(0x12e411,2,12),(0x97214,3,3),(0x12e315,3,4),(0x12e5ac,3,5),(0x12e67b,3,6),(0x12e6a0,3,7),(0x12e4ef,3,8),(0x12e566,3,9),(0x12e708,3,10),(0x12e437,3,11),(0x12e753,3,12),(0xa8179eab,3,49),(0x96e65,4,4),(0x12e94b,4,5),(0x12e9f4,4,6),(0x12e7c1,4,7),(0x12e461,4,8),(0x12e4c2,4,9),(0x12e96d,4,10),(0x12e2fa,4,11),(0x12e8cc,4,12),(0x971b7,5,5),(0x12e45e,5,6),(0x12e6ec,5,7),(0x12e2c1,5,8),(0x12e2b4,5,9),(0x12e48b,5,10),(0x12e424,5,11),(0x12e91d,5,12),(0x970a3,6,6),(0x12e28b,6,7),(0x12e591,6,8),(0x12e5dc,6,9),(0x12e2ac,6,10),(0x12e7b3,6,11),(0x12e3d2,6,12),(0x97079,7,7),(0x12e6bb,7,8),(0x12e5dc,7,9),(0x12e25a,7,10),(0x12e8bd,7,11),(0x12e0eb,7,12),(0x97354,8,8),(0x12e7b7,8,9),(0x12e684,8,10),(0x12e49d,8,11),(0x12e5ca,8,12),(0x9737a,9,9),(0x12e663,9,10),(0x12e592,9,11),(0x12e563,9,12),(0x97122,10,10),(0x12e7b7,10,11),(0x12e1d3,10,12),(0x4414fe0,10,46),(0x7a697d5,10,47),(0x4fb5525a,10,51),(0x97158,11,11),(0x12e7b4,11,12),(0x96eb4,12,12),(0x582c5a,12,40),(0x4b697bb4,12,49),(0x467ef054,12,50),(0x31093b6c,12,52),(0x2e9bee65,12,53),(0x19416f8,14,22),(0x2775e959,14,36),(0x554ec24,14,51),(0x254352c,15,51),(0x7e139b7,15,52),(0xb38f5f4,16,50),(0x1c96aba,18,50),(0x78747a6,21,50),(0x7d4aa,22,38),(0x119844e,22,40),(0x1f8ea962,22,48),(0xa3af6c4,22,50),(0x12b50d16,23,34),(0x11756067,24,34),(0x710daf9c,24,35),(0x7a9f5315,24,36),(0x319b962,24,40),(0x1bf0156a,24,45),(0x1ba20ce3,24,46),(0x7c7da62,24,51),(0x2f8659d,24,52),(0x1a3fbb1,25,52),(0x44093b43,29,36),(0x54b683,29,40),(0xf26d8b3,29,47),(0x15559229,29,49),(0xafda928,29,53),(0xa063b93,31,50),(0x4ec58d2d,32,36),(0x9e9cc4,33,40),(0x12896f06,33,50),(0x473df058,34,49),(0x13d0faf9,35,52),(0x8044af4,36,49),(0xe21108f,36,50),(0xbeac399,36,52),(0x4268a39,36,53),(0x149f8546,36,54),(0x79dfad,38,51),(0x467173,40,45),(0x23cab06,40,49),(0xc796a5,40,50),(0x29cf85c,40,53),(0x23c790b,40,54),(0x469cb73,43,43),(0x4de20b7,43,51),(0xce3c5d1,45,49),(0x9ce1144,46,49),(0x1540212c,46,52),(0x242ad046,47,49),(0x19c4718c,47,53),(0x10aea21c,48,51),(0x3a97ba64,48,52),(0xa6c411c,49,51),(0x3469839b,49,52),(0x72e9240,50,52),(0x18148c7b,52,53),(0x1059176c,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x23ec3,![8,22,-24,1,40,-27,-39,-10,0,0,-10,15,19]),(0xe0fd1,![16,-13,5,4,10,40,-10,-15,-26,-26,-20,9,3]),(0x934e2,![19,6,9,-9,-4,-4,10,6,-9,-9,16,-12,40]),(0x1ce5ed,![12,14,-18,10,34,-40,-1,16,3,3,-8,-10,0]),(0xf6bbc0,![1,-2,-1,1,3,2,-2,-3,0,0,-3,2,-4]),(0xc85cb,![7,-17,-13,15,28,19,-22,-31,1,1,-32,23,-40]),(0x12ed83,![9,3,-20,2,18,-40,-19,3,21,19,-8,17,6]),(0x1187ad,![7,-1,8,-1,-10,-2,-2,4,-8,-3,-8,5,40]),(0x3c933,![20,9,-34,-13,-2,9,-6,40,-31,33,16,-34,3])]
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
theorem conclusion : AffineWireTree.Solves t5568 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5568

namespace W113Vega13.C00.N5571
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5571
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5571.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x60500fabba66f1ad4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3990a435144f7efb6,0x100100121100,[.raw 2 0x37df75f 8 0x12b020135020c04]⟩,⟨2,0x12f47555ba74e18270,0x1001010100210,[.raw 2 0x1f777f7 12 0x130020c0401380133013206]⟩,⟨2,0x34b05d6c69b61a988,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x973460b0fc80427cc,0x1010210101100,[.raw 2 0x1df775f 25 0x136020a340a330f2f0a2b0a240c1d041a0218020d0a0c2315]⟩,⟨2,0x12e7123b11ff9edf2,0x1011011020011,[.raw 2 0x1d75ff5 8 0x135020c04012b02]⟩,⟨2,0x123970508409f0844,0x101021010011,[.raw 2 0x377ddf5 19 0x5350f2f0a2b022102190218040d140f013602]⟩,⟨2,0x38a2a83e874dad1a4,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x2473e15798aae329a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x4910771351bcc616e,0x110101011201,[.raw 2 0x35ddd7d 12 0x13801330132060130020c04]⟩,⟨2,0x23cf412d0483a4fb4,0x1011011200011,[.raw 2 0x1d75ff5 10 0x12e020a020006012b02]⟩,⟨2,0xa8bdf07ccc8dc9ed2,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x3f9c02ce806b0954e,0x110012000111,[.raw 2 0x35f7fd5 10 0x1380132012e06013302]⟩,⟨2,0x387e2ef410865754,0x1110101011200,[.raw 2 0x15ddd7f 8 0x131020130020004]⟩,⟨2,0xe6f3a08d8688339a,0x110101010201,[.raw 2 0x35dddfd 10 0x138020137012e012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5571.length) := [(0x6019b67c09424eed30,10,52),(0x1d0602039a3591a918,12,24),(0x213a3bb5b5e5f96a54,12,47),(0x3280a508be92771f4,13,33),(0x7925f52f47370dc68,13,36),(0x583b254b668c8e5d4,13,52),(0x1678ffc9aadc289602,13,55),(0x2bb99d685dfb00340,14,52),(0x920afe35c943e4808,15,50),(0x510495cc72752843e,16,49),(0x7072c451574eb92a,16,52),(0x30e9a1b2e5dc6c9356,16,55),(0x454139a6874c9648,17,49),(0x21a892642d5de4cb4,19,49),(0xf114c997c782bcbe,21,52),(0x381beaab89c034340,22,24),(0xe70e251b19963d244,22,47),(0x5d8a14c91cef1b3d8,22,50),(0xf36ee51c619e0848,23,35),(0x864a2d19cb29f058,23,54),(0x9999c49ad8537e170,24,29),(0x2d56959d744371aed0,24,34),(0x1fba3d27bb17de69ba,24,46),(0x11350a063be80300d2,24,54),(0x4206867d85223d484,24,55),(0x4588494ccbda74360,25,49),(0x198eb46ad0b2bf4b0a,25,50),(0x3d851255d693db3a0,29,29),(0xb89ef6c2d005497fa,29,45),(0x2922bd77a10a9daab8,29,47),(0x651c72ffd875e402e,29,48),(0x4eafd4bed8f8ef570,29,51),(0x4eacb4c15dff902bc,29,52),(0xbf66e96ebad62502a,29,53),(0x20e435d440e62da10,32,49),(0xc363c61ecbad78dd6,32,51),(0x3a2ecac81b99aeb36,32,52),(0x6b8e521769a15850c,32,56),(0x430b36a3e97cf4070c,33,36),(0x240a5f8b4e51482da4,33,50),(0x8764b132f649b4f40,35,40),(0x3bb10a76700d8f2740,35,52),(0x7b4785bf733a374212,35,56),(0x4b7dae1896c2606,36,38),(0x83875c18a584a37f2,36,40),(0xba12a37beac333baa4,36,56),(0x1deb1db63f370c3e6,38,51),(0x65f1e4af8f96b632,39,48),(0xa0dccb85013337a,39,55),(0x85c980298abd6fdd,40,51),(0x2ad9ed7dfeecc0133,40,53),(0xe23fb3d8ecc80c00,40,55),(0x5b4066452e96120a,42,52),(0x15ff9cb29faa61ca39,43,43),(0x2f06d59dd9cda4f989,45,48),(0x23a4ccfa5678c4ba0e,45,49),(0xe5aa94cba9bb9c800,46,49),(0xa86ad8a02952e64e9,46,52),(0xf0778164d640c6e9d,46,55),(0x1069bf3e98f5478b81,46,56),(0x2ed428b148c10a8b2e,47,48),(0x3004471ffaa603ba7e,47,54),(0x332e62f6e839455254,47,55),(0x1bca0ca99b0f0c0dfa,48,48),(0x94d5405e46491160a,48,52),(0x33e6e00379025e0a41,48,54),(0x2e493df5d2a1219cf,49,49),(0x145afce95cd4f64a6,49,52),(0xa9c1fe24282e13b8e,50,53),(0x280cc5bb9bea334d57,50,54),(0x3d66de46f0516ad6bd,50,56),(0x128f2a8f455b24693f,51,56),(0x39a9796d70ab9add24,53,53),(0x44f7243fa15015d41b,53,54),(0x196ea9c1698892254a,53,55),(0x44a0dbe03c825d321a,54,54),(0x114f80d715cd38d9ed,54,56)]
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
theorem conclusion : AffineWireTree.Solves t5571 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5571

namespace W113Vega13.C00.N5572
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5572
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5572.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,34624,0x1011011200011,[.raw 2 0x1d75ff5 10 0x12e020a020006012b02]⟩,⟨2,10685,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x37277,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,16118,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x271a5,0x1010210101100,[.raw 2 0x1df775f 25 0x1360205380a34052f052b0221081d021904180212020d1915]⟩,⟨2,0x1f2b5,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x26706,0x110101000121,[.raw 2 0x35ddfdd 10 0x134020a040138020404]⟩,⟨2,10005,0x101021010011,[.raw 2 0x377ddf5 19 0x5350f2f0a2b022102190218040d140f013602]⟩,⟨2,3951,0x101201010011,[.raw 2 0x377ddf5 25 0x5380a34052f052b0221081d021904180212020d1915013602]⟩,⟨2,41403,0x1010100210,[.raw 2 0x3f777f7 8 0x130020131020004]⟩,⟨2,13485,0x1001010111020,[.raw 2 0x1f7757f 10 0x1380204040134020a04]⟩,⟨2,71365,0x1001010101020,[.raw 2 0x1f7777f 10 0x138020134020a020406]⟩,⟨2,0x1f0c6,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5572.length) := [(5751,0,0),(11878,0,1),(12693,0,2),(11709,0,3),(12003,0,4),(11238,0,5),(11485,0,6),(11880,0,7),(12683,0,8),(12952,0,9),(12929,0,10),(12877,0,11),(11565,0,12),(0xcacd1,0,56),(6043,1,1),(12408,1,2),(11994,1,3),(12000,1,4),(11951,1,5),(11864,1,6),(11968,1,7),(12208,1,8),(12358,1,9),(12116,1,10),(12380,1,11),(11993,1,12),(6367,2,2),(12843,2,3),(12463,2,4),(12760,2,5),(11407,2,6),(11146,2,7),(11397,2,8),(12015,2,9),(11094,2,10),(12563,2,11),(11909,2,12),(0xc8e01,2,54),(0x14cd96,2,56),(6243,3,3),(11970,3,4),(12287,3,5),(11546,3,6),(11340,3,7),(12086,3,8),(12883,3,9),(11501,3,10),(12624,3,11),(11809,3,12),(0x18b6f8,3,35),(6172,4,4),(11583,4,5),(11532,4,6),(11838,4,7),(12290,4,8),(12467,4,9),(12633,4,10),(12776,4,11),(11783,4,12),(6161,5,5),(11905,5,6),(11583,5,7),(12233,5,8),(13098,5,9),(11210,5,10),(12319,5,11),(12098,5,12),(6551,6,6),(13088,6,7),(12636,6,8),(12137,6,9),(12494,6,10),(11330,6,11),(12533,6,12),(6721,7,7),(12638,7,8),(11616,7,9),(13253,7,10),(11280,7,11),(12527,7,12),(6000,8,8),(11369,8,9),(12499,8,10),(11566,8,11),(12243,8,12),(5778,9,9),(11034,9,10),(11853,9,11),(12245,9,12),(7185,10,10),(11760,10,11),(11772,10,12),(0x217c0d,10,24),(0x196d43,10,50),(0xf684f,10,52),(0x48e3e6,10,53),(6366,11,11),(11807,11,12),(6361,12,12),(0x2e404,12,24),(0x2fe2cf,12,55),(0x18bc9,13,55),(0x32a46,14,52),(0x27c69,15,55),(0x4d8f7,22,50),(0x520c4,24,35),(0x23e18,24,48),(43893,24,54),(0x45a5b,24,56),(52259,28,32),(12323,29,29),(0x2a45c,29,32),(20487,29,45),(0x1a433,29,47),(0x2b34e,29,48),(0x1b50f,29,49),(0x2602b,29,50),(0xde015,29,52),(0x211b6,29,53),(0x4483f,29,55),(60694,32,43),(37725,32,45),(12601,32,50),(81458,32,51),(97927,32,52),(2962,32,56),(0xc9532,35,36),(0x16733c,35,43),(0x157e81,35,50),(0x200a51,35,56),(58881,36,40),(0x1d09c2,36,50),(0xed9ce,36,55),(5455,38,52),(3996,40,48),(47190,40,51),(18113,40,53),(0x534c1,43,43),(81721,43,51),(0xd1352,43,52),(0x6eda3,43,54),(0x9890b,43,56),(0x7535b,45,49),(4528,47,48),(45098,47,51),(0x266dd3,47,55),(0x53181,48,48),(0xf85c4,48,51),(0x108b39,48,52),(0x3c493,48,53),(0xb78b3,48,54),(0x4a726,48,55),(0x46af0,49,52),(0xa5700,49,54),(0x7edc3,49,55),(0xc3063,49,56),(0x6c575,50,53),(0x2bb15,50,54),(0x1398e5,52,54),(0x77290,52,56),(28810,53,54),(0xdd686,53,56),(0xc84d6,54,54),(0x95b8b,54,55),(0xa3a71,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(420,![40,11,-19,17,18,24,9,2,-23,-38,-12,-16,6]),(506,![5,-6,-3,22,-17,17,14,-8,10,12,13,-19,-40]),(266,![1,3,28,22,4,18,-25,-37,-15,17,-40,20,-6]),(587,![25,3,8,1,25,-20,-28,-10,-1,-10,40,25,-25])]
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
theorem conclusion : AffineWireTree.Solves t5572 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5572

namespace W113Vega13.C00.N5574
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5574
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5574.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2c577,0x110101011201,[.raw 2 0x35ddd7d 12 0x13801330132060130020c04]⟩,⟨2,0x23348,0x1001010200110,[.raw 2 0x1f77fd7 16 0x130020c04013701330132020a02000a]⟩,⟨2,0x2bb0f,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,39783,0x1010120101100,[.raw 2 0x1ddf75f 21 0x13602053705350f2f052b0221021a0218040d1411]⟩,⟨2,0x26dfa,0x1010210101100,[.raw 2 0x1df775f 25 0x136020a340a330f2f0a2b0a240c1d041a0218020d0a0c2315]⟩,⟨2,41289,0x1011010200111,[.raw 2 0x1d77fd5 27 0x538053605300a22021d02190416020e0a0c0f1301370133013206]⟩,⟨2,42234,0x110020001111,[.raw 2 0x35fff55 21 0x132020538053705360a2e021d04180217020d0f11]⟩,⟨2,6729,0x1110101011200,[.raw 2 0x15ddd7f 8 0x131020130020004]⟩,⟨2,75783,0x1001010100210,[.raw 2 0x1f777f7 12 0x130020c0401380133013206]⟩,⟨2,0x18874,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,29707,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5574.length) := [(10590,0,0),(21655,0,1),(21350,0,2),(21740,0,3),(21493,0,4),(21243,0,5),(21174,0,6),(21908,0,7),(21529,0,8),(21931,0,9),(21543,0,10),(21233,0,11),(21639,0,12),(0x2dc2b,0,49),(10280,1,1),(21265,1,2),(21899,1,3),(21572,1,4),(21918,1,5),(21249,1,6),(21815,1,7),(21464,1,8),(21852,1,9),(22300,1,10),(20992,1,11),(21080,1,12),(0x472c8,1,24),(10729,2,2),(21674,2,3),(21517,2,4),(21686,2,5),(21289,2,6),(21634,2,7),(21456,2,8),(21558,2,9),(21455,2,10),(21385,2,11),(21512,2,12),(10252,3,3),(21149,3,4),(20984,3,5),(22349,3,6),(20426,3,7),(21809,3,8),(21007,3,9),(21701,3,10),(22159,3,11),(21330,3,12),(10662,4,4),(21065,4,5),(21862,4,6),(21171,4,7),(21765,4,8),(21559,4,9),(22036,4,10),(21530,4,11),(21363,4,12),(10705,5,5),(21472,5,6),(20804,5,7),(21623,5,8),(21505,5,9),(21088,5,10),(22114,5,11),(21264,5,12),(10470,6,6),(22623,6,7),(21321,6,8),(21941,6,9),(21561,6,10),(20653,6,11),(21858,6,12),(10183,7,7),(21938,7,8),(21048,7,9),(22221,7,10),(22009,7,11),(21236,7,12),(10607,8,8),(21244,8,9),(21042,8,10),(21257,8,11),(21812,8,12),(10318,9,9),(20818,9,10),(21929,9,11),(21714,9,12),(10080,10,10),(21384,10,11),(22688,10,12),(0x6b208,10,24),(0x1d407,10,51),(0x2ec05e,10,52),(10567,11,11),(21222,11,12),(0x29dbc6,12,12),(0xbc3f3,12,24),(0x295cb1,12,45),(0x3021b,12,48),(0xf419a,12,49),(0xcaf80,12,52),(58041,14,36),(11203,14,54),(0x87ee5,15,50),(95534,15,51),(27436,20,50),(0x607d5,22,36),(0x64884,22,47),(0x18bc3,23,50),(0xc0b93,24,34),(0xce4fc,24,35),(0x7da5f,24,36),(0x1cdcd,24,45),(0x740ee,24,46),(0x875ce,24,51),(0x1b5bf,24,54),(2268,26,29),(17946,28,50),(0x71ba1,29,50),(0xe94cd,29,51),(0x4d91f,29,53),(0x25598,29,56),(0x46ef6,32,50),(72,33,40),(82030,33,47),(0x4f060,33,50),(0x8aad4,34,52),(37504,35,40),(0x762ff,35,49),(0x32750,35,52),(0x20d53,36,47),(0x1e8522,36,48),(0xa7b0e,36,50),(0x238f94,36,56),(20537,38,54),(29949,40,49),(40670,40,51),(19055,40,53),(30,40,54),(25542,40,56),(49383,41,50),(0x3ae58,43,43),(0x7cbe7,43,51),(49132,44,54),(0x1bcbbe,45,48),(54029,45,49),(0x5309f,47,53),(84142,47,54),(0x2a2f9,49,49),(0x189f32,49,50),(0x20f9c7,49,51),(0x131ed4,49,52),(0xb5934,49,53),(0xa9bcf,49,54),(0x13c65d,50,51),(0x155b4d,50,56),(0x6ae17,51,53),(0xe4b5e,51,54),(0x2b9efb,51,55),(0xd3383,51,56),(0xa89d2,52,55),(0xb3eb5,53,54),(0x845a2,53,56),(0xacc7e,54,54),(0x1b0e37,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1137,![40,-33,-5,2,17,31,16,-1,-19,-38,1,-4,-6]),(19688,![0,2,0,0,1,-1,0,1,-1,-2,-4,1,2]),(580,![1,23,2,-2,8,-5,2,6,-11,-19,-40,8,25]),(648,![12,6,-6,3,20,-40,33,25,7,-7,32,-29,29]),(1038,![11,14,6,-36,-13,-16,31,-40,12,-16,10,25,-8])]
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
theorem conclusion : AffineWireTree.Solves t5574 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5574

namespace W113Vega13.C00.N5575
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5575
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5575.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x44128,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1e5bb,0x1001010200110,[.raw 2 0x1f77fd7 16 0x130020c04013701330132020a02000a]⟩,⟨2,76673,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,7894,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1a9a1,0x110101010121,[.raw 2 0x35ddddd 10 0x134020a020406013802]⟩,⟨2,0x1d3aa,0x1011010200111,[.raw 2 0x1d77fd5 16 0x130020c020a02000801370133013206]⟩,⟨2,3318,0x101201010011,[.raw 2 0x377ddf5 25 0x53805370a34052f0221081d021a04180212020d1915013602]⟩,⟨2,0x240aa,0x110101000121,[.raw 2 0x35ddfdd 10 0x134020a040138020404]⟩,⟨2,0x1c819,0x1010210101100,[.raw 2 0x1df775f 25 0x13602053805370a34052f0221081d021a04180212020d1915]⟩,⟨2,15873,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5575.length) := [(279,0,0),(2131,0,1),(2158,0,2),(1818,0,3),(2172,0,4),(2017,0,5),(1756,0,6),(1669,0,7),(1533,0,8),(1683,0,9),(1726,0,10),(1496,0,11),(700,0,12),(0x4f29f,0,29),(0x8e419,0,50),(0x1d74f,0,54),(0x14191c,0,55),(0x1ee527,0,56),(905,1,1),(1865,1,2),(1369,1,3),(1594,1,4),(1520,1,5),(1601,1,6),(1732,1,7),(2039,1,8),(1987,1,9),(1947,1,10),(1763,1,11),(2395,1,12),(1015,2,2),(1126,2,3),(1526,2,4),(1408,2,5),(1553,2,6),(1727,2,7),(2098,2,8),(2006,2,9),(2035,2,10),(1738,2,11),(2532,2,12),(0xd5b22,2,54),(0x227bd9,2,56),(1315,3,3),(2007,3,4),(2124,3,5),(2181,3,6),(1809,3,7),(1452,3,8),(1496,3,9),(1435,3,10),(1990,3,11),(1110,3,12),(833,4,4),(1795,4,5),(1860,4,6),(1827,4,7),(1699,4,8),(1724,4,9),(1656,4,10),(1873,4,11),(1928,4,12),(0x82aa0,4,50),(938,5,5),(1950,5,6),(1817,5,7),(1674,5,8),(1660,5,9),(1644,5,10),(1909,5,11),(1660,5,12),(979,6,6),(1796,6,7),(1581,6,8),(1649,6,9),(1586,6,10),(1856,6,11),(1477,6,12),(878,7,7),(1765,7,8),(1727,7,9),(1758,7,10),(1777,7,11),(1643,7,12),(883,8,8),(1832,8,9),(1831,8,10),(1600,8,11),(1830,8,12),(909,9,9),(1811,9,10),(1654,9,11),(1834,9,12),(0x5ea6b,9,53),(943,10,10),(1650,10,11),(1987,10,12),(0x1a3f61,10,24),(0x2ee8ec,10,50),(0x6d638,10,52),(0x131214,10,53),(877,11,11),(1404,11,12),(618,12,12),(0x242e1c,12,49),(0x29702f,12,50),(0x1895cb,12,51),(0x26af3,12,52),(0x137b8e,12,53),(0x18b18,13,24),(70282,13,51),(64803,14,24),(84529,14,29),(0x8bf37,14,36),(0x1ae15,14,49),(0x8bf98,14,50),(0x22a22,14,52),(0x19db0,14,53),(25059,14,54),(0xad768,14,56),(0x2a45a,15,52),(0x1955b,16,24),(0x8f910,22,36),(0x38dc3,22,56),(0x50581,24,35),(0x8b4df,24,36),(16700,24,40),(37429,24,44),(54612,24,46),(37462,24,49),(69438,24,52),(0x214b1,24,55),(0x6f262,24,56),(12236,26,56),(0x27146,29,32),(8956,29,40),(0x5cb86,29,49),(33872,29,50),(0xd1208,29,52),(0xa2982,29,53),(0x47809,32,43),(0xa6a0d,32,54),(0xe14fe,34,50),(0x36e73,34,52),(80203,35,51),(0x156d87,36,48),(0x19d511,36,49),(0xd675b,36,50),(83146,37,49),(18169,38,52),(41344,40,53),(8125,42,49),(0xa5e4e,43,43),(0xaa9a3,43,51),(0x26711,43,52),(0x1a488f,47,49),(61089,48,50),(0xe70db,48,52),(0x8645a,48,56),(0x11a86f,49,54),(51868,49,55),(0x1d110,50,50),(0x93f35,50,53),(0x74c8c,51,55),(0x132156,52,54),(0xb3728,53,54),(0x99c52,53,56),(0x32f19,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(46567,![1,3,1,0,4,0,0,-1,-4,-3,-3,0,3]),(1492,![6,-19,-30,40,10,16,19,2,-14,-11,-15,11,-26]),(78743,![2,-3,0,-3,2,2,-1,2,1,-4,2,-1,-1]),(1708,![40,-14,-15,3,-12,-6,2,4,6,3,0,9,34])]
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
theorem conclusion : AffineWireTree.Solves t5575 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5575

namespace W113Vega13.C00.N5579
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5579
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5579.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x7a55c05,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb3ce411,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x721350c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x90337e3,0x110012000111,[.raw 2 0x35f7fd5 12 0x1370135012f020008013302]⟩,⟨2,0x97a163c,0x110101011201,[.raw 2 0x35ddd7d 10 0x1350200040130020c04]⟩,⟨2,0x9ea5d05,0x1001010100210,[.raw 2 0x1f777f7 10 0x130020c040135020004]⟩,⟨2,0x3239ded,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x20c0bcd,0x1011011200011,[.raw 2 0x1d75ff5 29 0x14370a360533192e052d01280a230221061d04150a0c32002819012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5579.length) := [(0xcb39b,0,0),(0x196483,0,1),(0x1962e5,0,2),(0x19673b,0,3),(0x196740,0,4),(0x196156,0,5),(0x19677f,0,6),(0x19672c,0,7),(0x196102,0,8),(0x1960e6,0,9),(0x196722,0,10),(0x19650f,0,11),(0x19662e,0,12),(0x36311484,0,29),(0x161f2ebff,0,36),(0x1429252,0,40),(0x18e193412,0,50),(0x653464fb,0,52),(0xcb1ae,1,1),(0x1962d6,1,2),(0x1964d4,1,3),(0x19653b,1,4),(0x1967b5,1,5),(0x1961c2,1,6),(0x196387,1,7),(0x196856,1,8),(0x19686a,1,9),(0x19604b,1,10),(0x1963f4,1,11),(0x19650d,1,12),(0xcb058,2,2),(0x196380,2,3),(0x19672b,2,4),(0x1966fd,2,5),(0x196148,2,6),(0x196758,2,7),(0x19696c,2,8),(0x196986,2,9),(0x196203,2,10),(0x195eae,2,11),(0x196466,2,12),(0xeb50d7b,2,36),(0xcb346,3,3),(0x196613,3,4),(0x196285,3,5),(0x1966f6,3,6),(0x1965e4,3,7),(0x1961f2,3,8),(0x1961ec,3,9),(0x1964e7,3,10),(0x196594,3,11),(0x1965c8,3,12),(0x381555fd,3,43),(0xcb0b7,4,4),(0x1964be,4,5),(0x19670d,4,6),(0x19618a,4,7),(0x19630d,4,8),(0x19630b,4,9),(0x19655c,4,10),(0x196879,4,11),(0x19657e,4,12),(0xcb234,5,5),(0x19618f,5,6),(0x196429,5,7),(0x19643f,5,8),(0x19645b,5,9),(0x1965d0,5,10),(0x196547,5,11),(0x196301,5,12),(0xcb4c4,6,6),(0x196905,6,7),(0x1962c5,6,8),(0x1962a5,6,9),(0x196871,6,10),(0x196170,6,11),(0x19664b,6,12),(0xc69623c,6,29),(0xcb141,7,7),(0x1962af,7,8),(0x196291,7,9),(0x196556,7,10),(0x19686b,7,11),(0x19651c,7,12),(0xcb148,8,8),(0x196292,8,9),(0x196535,8,10),(0x1968c0,8,11),(0x1962a7,8,12),(0xcb14a,9,9),(0x196525,9,10),(0x1968c0,9,11),(0x19628d,9,12),(0xcafd9,10,10),(0x1965e9,10,11),(0x1964cc,10,12),(0xcae52,11,11),(0x196621,11,12),(0xd2f00dcc,12,12),(0x280ae35e,12,46),(0x4da99a41,12,50),(0x11a5c7bf8,12,51),(0xa730c69,12,52),(0x224d321c,13,54),(0x18d723cf,14,36),(0x1bf4ade8,14,55),(0xc8ca334,18,53),(0x14151422,18,55),(0x4ff2374,22,43),(0x65deb92,22,53),(0x297b98cc,24,34),(0x160ab7a,24,40),(0x1f4eb0cc,24,45),(0x750e644,24,47),(0x1b7cd52a,24,50),(0x1a15c81c,24,54),(0x1971eb8a,24,55),(0x2794aa6,25,29),(0x5105a119,25,36),(0x6e1b3b,25,40),(0xd7a0d89,29,33),(0x63f197d,29,35),(0x2593be14,29,36),(0x7c17d0,29,40),(0x1795f23f,29,46),(0x2cf91d78,29,47),(0x2bf8f061,29,49),(0x2881b1ec,29,50),(0x1569388b,29,51),(0x2c09c51d,32,36),(0xc973277,33,36),(0x21dbff8,33,40),(0x59fdd73,33,50),(0x2083f5c8,35,53),(0xf3cd09e,36,43),(0x97cc17d,36,47),(0x349d02d7,36,48),(0x81c148c8,36,50),(0xeb2c1fb5,36,53),(0x91445f5a,36,55),(0x46a6fb,40,48),(0x14463c0,40,51),(0x78a62,40,55),(0x332d269b,43,45),(0x52c2f25,43,46),(0x5049986f,43,51),(0x7ccfb49,43,54),(0x1aa9aa95,43,55),(0x7339fe7,45,49),(0x2b317866,45,53),(0x8211f173,45,54),(0x4bfb1cac,45,55),(0x34e9b2dc,46,49),(0x378c8235,46,54),(0x1bd5203f,47,53),(0x710e0f8c,47,54),(0x74066c1,47,55),(0x3e00573d,49,50),(0x16a04e9,49,55),(0xf057f25,50,54),(0x444a2c19,50,55),(0xa7bd7a4,52,54),(0x428d07a4,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x74378,![2,-7,18,-6,-40,23,6,-26,22,22,7,-1,-1]),(0x580f7d7,![1,-2,-1,2,3,3,-1,-2,-1,-1,4,-2,-1]),(0x36d4f,![15,-3,-18,28,40,-2,-2,-1,-18,-18,4,-9,0]),(0x17e1bf,![7,-24,0,-1,-12,-7,40,13,-6,-6,18,-10,0]),(0x2c8b6e,![7,2,24,10,-7,-7,9,-20,-19,-19,-3,40,0]),(0x2af3d,![13,-20,-14,0,2,12,12,-3,8,8,-40,10,0]),(0x21aea9f,![3,-4,0,0,-1,4,2,-1,-1,-1,2,-1,-4]),(0xd078f0,![4,-1,-3,4,3,-3,3,2,-4,-4,0,1,2]),(0x4c146,![40,-9,-28,37,35,-33,29,23,-36,-36,-1,11,21]),(0x340c9,![9,-17,-33,13,22,7,-15,13,29,29,-2,-40,9])]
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
theorem conclusion : AffineWireTree.Solves t5579 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5579

namespace W113Vega13.C00.N5580
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5580
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5580.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x46225,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1bf0d,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,26023,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x28c93,0x1001010200110,[.raw 2 0x1f77fd7 14 0x130020c04013702240223020a08]⟩,⟨2,0x1a3f1,0x1002010100110,[.raw 2 0x1ff77d7 10 0x130020c040137020a04]⟩,⟨2,0x1998f,0x110101011201,[.raw 2 0x35ddd7d 10 0x1350200040130020c04]⟩,⟨2,52986,0x112101011001,[.raw 2 0x35ddd7d 10 0x137020a040130020c04]⟩,⟨2,19202,0x1112101011001,[.raw 2 0x15ddd7d 10 0x137020c020a06013002]⟩,⟨2,41387,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,79277,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5580.length) := [(7374,0,0),(14120,0,1),(16582,0,2),(15400,0,3),(14267,0,4),(16848,0,5),(14614,0,6),(14569,0,7),(15509,0,8),(15510,0,9),(15133,0,10),(14362,0,11),(15272,0,12),(94719,0,40),(0x2d8e2b,0,52),(0x190df7,0,55),(8360,1,1),(13680,1,2),(15632,1,3),(17039,1,4),(13674,1,5),(14322,1,6),(15577,1,7),(15054,1,8),(15061,1,9),(14333,1,10),(15804,1,11),(15508,1,12),(6903,2,2),(14704,2,3),(15779,2,4),(15783,2,5),(16885,2,6),(14677,2,7),(15105,2,8),(15094,2,9),(16905,2,10),(15058,2,11),(14985,2,12),(0x2107b2,2,36),(7640,3,3),(15607,3,4),(14531,3,5),(15279,3,6),(15493,3,7),(14868,3,8),(14853,3,9),(14735,3,10),(15576,3,11),(15159,3,12),(7529,4,4),(13740,4,5),(14012,4,6),(15900,4,7),(14860,4,8),(14871,4,9),(13608,4,10),(15737,4,11),(15263,4,12),(0x6c9088,4,36),(0x1e38f,4,50),(7984,5,5),(16903,5,6),(14836,5,7),(15043,5,8),(15054,5,9),(16979,5,10),(14800,5,11),(14764,5,12),(7187,6,6),(14618,6,7),(15539,6,8),(15558,6,9),(14675,6,10),(14360,6,11),(15163,6,12),(7648,7,7),(15220,7,8),(15259,7,9),(14760,7,10),(15265,7,11),(15428,7,12),(7609,8,8),(15205,8,9),(15555,8,10),(15211,8,11),(15026,8,12),(7624,9,9),(15518,9,10),(15178,9,11),(15073,9,12),(7171,10,10),(14487,10,11),(14863,10,12),(7641,11,11),(15374,11,12),(0xb03ce1,12,12),(0x50224,12,13),(0xd3d4b,12,29),(0x139079,12,46),(0x161ab7,12,48),(0x36c2de,12,50),(0x35d4ef,12,54),(0x2bc37,13,36),(0x31246,13,47),(0x34154,13,50),(0x6ef6f,13,55),(27469,14,45),(0x4adab,14,51),(0x8a547,15,36),(0x1aec7,15,51),(0x44601,17,36),(0x8a309,18,43),(0x3ba3e,18,53),(0x2e456,22,43),(0x33ead,22,53),(0x373a1,24,34),(0x297a0,24,35),(9712,24,40),(0x70fce,24,45),(0xd5eb5,24,46),(0x6c671,24,50),(0x65b9a,24,51),(0x2b9ca,24,52),(2551,25,40),(0x1cf31,25,50),(65340,25,52),(0x3db18,26,36),(0xb0e94,27,36),(0xec993,28,36),(0x1afb8,29,36),(1564,29,40),(1066,29,46),(0xd6b26,29,47),(0x32926,29,49),(0x1d4a4,29,50),(0x8aa6b,29,51),(0x48746,29,52),(0x54c2a,29,54),(0x11b603,34,43),(0x1dd1f4,34,53),(0x18a0d9,34,54),(0x3f40d,35,43),(27982,36,50),(0x1359a4,36,54),(0x350f4,36,55),(0x55248,37,54),(81327,40,53),(1214,40,55),(92636,43,51),(0x1a698,43,52),(0x49e9a,44,54),(0x181645,45,53),(0x6117f,45,54),(0x3e281,46,49),(0x66af8,47,49),(0x7a0b4,47,53),(0x11b667,47,54),(0x50245,48,50),(0xb3c8f,48,54),(0xa50fe,49,50),(0x11ba5f,50,54),(0x4642d,51,52),(0xb3e75,52,52),(53852,52,54),(0x123010,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(340,![20,-40,22,-18,-36,39,21,-15,10,10,30,-18,-8]),(1608,![11,1,4,-13,-6,16,-4,4,-2,-2,-40,3,-9]),(602,![33,-40,25,11,-14,40,22,-12,-16,-16,5,-10,-2]),(676,![30,-5,-40,-10,21,-20,36,4,-8,-8,29,11,-4]),(873,![18,24,29,-10,-40,-29,13,15,-11,-11,0,11,-10])]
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
theorem conclusion : AffineWireTree.Solves t5580 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5580

namespace W113Vega13.C00.N5583
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5583
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5583.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2c35c,0x110012000111,[.raw 2 0x35f7fd5 12 0x1380135012f020008013302]⟩,⟨2,0x2a497,0x110101011201,[.raw 2 0x35ddd7d 10 0x1350200040130020c04]⟩,⟨2,0x398ea,0x210101000110,[.raw 2 0x3dddfd7 14 0x137020134012f012b020c02000a]⟩,⟨2,15445,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x1911c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1e04c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,89061,0x1010200110,[.raw 2 0x3f77fd7 14 0x13002013601330132020a02000a]⟩,⟨2,77904,0x11010200111,[.raw 2 0x3d77fd5 14 0x130020a02000601360133013206]⟩,⟨2,1904,0x1010010200110,[.raw 2 0x1df7fd7 29 0x138020a300f2f0f2b0521011e0d1c011b021a061701130a1201113c19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5583.length) := [(9383,0,0),(18864,0,1),(18855,0,2),(18879,0,3),(18835,0,4),(18744,0,5),(18750,0,6),(18602,0,7),(18676,0,8),(18859,0,9),(18714,0,10),(18918,0,11),(18908,0,12),(0x1a15f4,0,29),(0xd703a1,0,36),(0x26e00,0,40),(0x94c49,0,50),(0xbb9dd,0,52),(0x28ebda,0,54),(9197,1,1),(18603,1,2),(18473,1,3),(18547,1,4),(18938,1,5),(18964,1,6),(19266,1,7),(19205,1,8),(18584,1,9),(19100,1,10),(18418,1,11),(18390,1,12),(9273,2,2),(18624,2,3),(18823,2,4),(18827,2,5),(18957,2,6),(19137,2,7),(18931,2,8),(18544,2,9),(18857,2,10),(18542,2,11),(18566,2,12),(0x6e9cba,2,50),(9174,3,3),(18617,3,4),(18955,3,5),(18991,3,6),(19543,3,7),(19186,3,8),(18407,3,9),(19137,3,10),(18200,3,11),(18192,3,12),(19459,3,48),(0x223025,3,52),(9254,4,4),(18921,4,5),(18810,4,6),(18964,4,7),(19069,4,8),(18864,4,9),(19051,4,10),(18613,4,11),(18565,4,12),(0x490b4,4,50),(9362,5,5),(18708,5,6),(18548,5,7),(18620,5,8),(18869,5,9),(18640,5,10),(18975,5,11),(18963,5,12),(9326,6,6),(18360,6,7),(18608,6,8),(19033,6,9),(18672,6,10),(19098,6,11),(19066,6,12),(8731,7,7),(18135,7,8),(19590,7,9),(18262,7,10),(19813,7,11),(19803,7,12),(9170,8,8),(19035,8,9),(18403,8,10),(19285,8,11),(19316,8,12),(9094,9,9),(18966,9,10),(18188,9,11),(18235,9,12),(9203,10,10),(19192,10,11),(19242,10,12),(8990,11,11),(17997,11,12),(0x7fc22,12,12),(0x2b2d5,12,24),(0x17f429,12,43),(80551,12,49),(0x1352e7,12,55),(0x33e37,13,36),(26746,14,22),(0x4adfd,14,36),(0x5892d,14,52),(97639,18,43),(77322,18,52),(1542,20,43),(0x197c2,21,50),(0x1b80f,22,29),(0x1b949,22,43),(0x271e4,22,52),(8980,22,54),(78087,22,55),(65005,22,56),(36432,23,29),(0x5064d,23,52),(7551,24,24),(0xa47f1,24,34),(0x47c24,24,47),(0x27a4c,24,48),(23951,24,50),(0x5aba2,24,52),(40925,24,54),(0x9a871,24,55),(0x32154,24,56),(13738,25,29),(0x2a1f3,25,50),(60726,26,29),(11575,26,40),(0x19cac,26,50),(25855,27,50),(0x1b4ea,29,33),(0x66f7d,29,35),(0xd9432,29,47),(0x35e63,29,48),(0x18881,29,50),(92615,29,51),(0x81ae5,29,52),(0xbe203,29,53),(0x3726f,33,52),(0xc4485,34,43),(0x80db6,34,48),(0x10d5c5,34,53),(0x193212,34,56),(0x11947e,36,47),(0x288bef,36,48),(0x24912b,36,52),(0x52c722,36,53),(2071,40,48),(70280,40,53),(7517,40,56),(0x59986,43,43),(0x52bb8,43,48),(0x196923,43,51),(0x2c02a,45,48),(0x90a07,45,52),(0x2e1a7,47,50),(0x26244,47,52),(0x4ad03,47,53),(0xf38f3,48,50),(0x128ba3,50,50),(0xb3d52,50,53),(0xfda0d,53,54),(0x11c865,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(668,![0,20,-18,5,40,-11,10,12,-21,-36,-25,-5,1]),(697,![5,-17,-10,-23,-8,8,12,40,21,-22,17,-31,-31]),(54705,![1,-1,0,0,1,4,1,-3,-2,-2,1,0,-2])]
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
theorem conclusion : AffineWireTree.Solves t5583 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5583

namespace W113Vega13.C00.N5584
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5584.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xdf86b98d5f1c92,0x110101011201,[.raw 2 0x35ddd7d 10 0x1350200040130020c04]⟩,⟨2,0x1e04e7aac1f2884,0x110201000110,[.raw 2 0x35fdfd7 16 0x137020138013401300224020c02000c]⟩,⟨2,0x34b0e58c72c80a,0x110201000111,[.raw 2 0x35fdfd5 16 0x1370200040138013401300224020c0a]⟩,⟨2,0x8f178a28dc66c8,0x1001010200110,[.raw 2 0x1f77fd7 14 0x130020c04013802240223020a08]⟩,⟨2,0x205350bb7e6a564,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8f6c5c26330b62,0x210101000110,[.raw 2 0x3dddfd7 14 0x137020134012f012b020c02000a]⟩,⟨2,0x68cc86a5eb683a,0x1001210111001,[.raw 2 0x1f7757d 16 0x138013401300224020c02000c013702]⟩,⟨2,0x3df1b0a035b9ba,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1232d227711232,0x1210010001111,[.raw 2 0x1df7f55 14 0x132020c04013801360130020a08]⟩,⟨2,0xcd1e40fd2c483c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x5b74f53052c5ae,0x1001010200111,[.raw 2 0x1f77fd5 18 0x130020c020006013801370134022402230a]⟩,⟨2,0x18ac3b73133d7c8,0x112101011001,[.raw 2 0x35ddd7d 10 0x138020a040130020c04]⟩,⟨2,0x15db5bfd0e3f56,0x1002010100110,[.raw 2 0x1ff77d7 10 0x130020c040138020a04]⟩,⟨2,0x443ac1747354e4,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5584.length) := [(0x21565d82b571978,0,40),(0x3e209191c6dd818,3,13),(0x1233c4f612f4e1c,3,24),(0x84e22e4df2c54c4,6,29),(0x4700b3fa9bbe12c,12,13),(0x27fe38118faa510,12,14),(0xecac89f2aaf8852,12,49),(0x31fae868acbc58c,13,47),(0xd61ca52f2907da,13,50),(0x13d1f3d13ab577c,13,56),(0x11493fc86f8ec44,14,22),(0x940a7dd7194868,14,29),(0xe0e56aef833774,14,34),(0x7099adc5748d44,14,56),(0x4a95faff28764,18,24),(0x24a3f851b943b2c,18,43),(0x101577a34af1506,18,55),(0x2e953ecbdcdcbfe,20,50),(0x228876f7a58c71c,21,34),(0x3799af338a9b698,21,36),(0x4b875f7dd963b8,22,24),(0x2edbd82bfba75b2,22,43),(0x1973a9d813e0700,22,52),(0x12930f7f5469860,23,52),(0x5150f92c6b8b0,24,34),(0x1ab05062a462f44,24,45),(0x32c3040aa92fa0,24,46),(0xbbf1bb8c3f0d22,24,47),(0xddc2076268e4f8,24,52),(0x2cc1f005782826a,24,56),(0x230240bb654348c,25,36),(0x83410570424e80,25,54),(0x1328b59ac30748c,26,52),(0x2c9c5f72d6e7b8c,26,54),(0x26a742f7dc5ab38,29,33),(0x1855c4efee9b7c,29,40),(0xe5da01dda21652,29,45),(0x99771d8b6e1dd8,29,47),(0x15867bb729b9206,29,49),(0x10a7470b27a8918,29,56),(0x6c1b5da2589f8,31,50),(0x468579dd6d07a40,32,34),(0x1af5f06c0dc9958,32,36),(0xb3f20fe035681fc,33,50),(0x12d32c1e9c3efa4,33,52),(0x5e5d4972a43f900,33,54),(0x148021a2f4d61ddc,34,53),(0x17d8223a2bbc4b8,36,38),(0x41dee188f5c050,36,40),(0x8207684ac193410,36,53),(0x20bb1666948db8,38,52),(0x32d5691efe7ae1,38,56),(0x6ef2b477bb18fd,39,52),(0x3c45c0cc58bae2,39,55),(0x40bcac04dd680,40,40),(0x29274c860a6553,40,52),(0xecf7879c98750c,40,53),(0x1f264c4346f464,40,56),(0x53efb415c11577e,43,43),(0x1a2d363f190ac1e,43,51),(0x901b5ceefefe65,45,50),(0x9559e3adcce76ab,45,53),(0x4b0b47a320b4ef4,45,55),(0x170c8dc3e7b5b83,46,48),(0x8fc42f175a65ad2,46,53),(0x2030c979cdcfce,47,47),(0x6af993e1da9fe2,48,48),(0x709b819da61ae56,49,50),(0x7d04dae75f8f45,49,52),(0x16eb166fdfa4dfa,49,56),(0xe97e921191b27d,50,51),(0xde0d8b60f919ba,50,56),(0x6879cd73591beaa,51,52),(0x779a4e22c2a7df6,51,53),(0x64cef4a5bd68ac5,51,54),(0x82b725ae4fd9758,51,55),(0x7c0839a7e9aa67d,52,56),(0x26a60ae09a12550,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t5584 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5584

namespace W113Vega13.C00.N5588
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5588
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5588.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x740d182753b788,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1b8c8080f620eb4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1a448c5e0331c70,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201380133012c020008]⟩,⟨2,0x149e02374781a64,0x110101011201,[.raw 2 0x35ddd7d 12 0x135020004013a0138012f06]⟩,⟨2,0x22055c44eabf31c,0x110012000111,[.raw 2 0x35f7fd5 12 0x1380135012f020008013302]⟩,⟨2,0x8b6fc23c19db9a,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x12e6059afb39216,0x1001010121001,[.raw 2 0x1f7777d 25 0x137020a390f380f36193519300a240c21081d0418060d3215]⟩,⟨2,0x29122fe996665a,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013702]⟩,⟨2,0x1d0871b41086506,0x210010001111,[.raw 2 0x3df7f55 31 0x13202643a02933632346430192f0128022702263c1d0a183212280e02f719]⟩,⟨2,0x184d7a25bc328cc,0x110121000110,[.raw 2 0x35ddfd7 28 0x19395a380f36323519304b2f02264624201f1a1d1018018c17013702]⟩,⟨2,0x1944d9bf229de98,0x1001010112001,[.raw 2 0x1f775fd 6 0x13702012d02]⟩,⟨2,0x1fa015edd59f916,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13a02012c02]⟩,⟨2,0x13d92cef2a9c1b8,0x1001010100210,[.raw 2 0x1f777f7 12 0x13a0138012f060135020004]⟩,⟨2,0x22fa393a092a32,0x1001120111000,[.raw 2 0x1f5f57f 18 0x13a0134012f02240801380135012f020008]⟩,⟨2,0x243eb41c51bea3c,0x1010200110,[.raw 2 0x3f77fd7 12 0x1300201360134012d040008]⟩,⟨2,0x1fc4a7f66463172,0x101101010021,[.raw 2 0x375ddfd 23 0xa3a05360f2f0a240221061d021a140f01380133013206]⟩,⟨2,0x6a5028de45b77c,0x1010010101120,[.raw 2 0x1df775f 23 0x13801330132060a3a05360f2f0a240221061d021a140f]⟩,⟨2,0x250885cbbe5d1c,0x101101211001,[.raw 2 0x375dd7d 29 0xa300f2f0f2b0521011e0d1c011b021a061701130a1201113c19013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5588.length) := [(0x22bc30e90b6efc4,0,29),(0x37e09a0cd4f3e60,0,40),(0xd72e34a539eb014,0,52),(0x4f7ea7da20e261a,13,50),(0xddb723c58edca8,14,29),(0x8cfa9a40066a8c,18,43),(0x46202d6bbc7446c,18,53),(0x35a6b3c86ff7e00,18,54),(0x160fe882ba175c,18,57),(0x4ba8b46743aea58,20,48),(0x34263394cd724,21,40),(0x2390a3c682b53a8,22,24),(0x49b7fba837d486e,22,48),(0x506139e7b907cc4,22,52),(0x46cc05644504ecc,22,53),(0x40938f69197ca2,22,54),(0x14b2498fd6364c2,22,57),(0xb286988e3a6b824,23,36),(0x20f6027e42e3858,24,29),(0x3ebf504292b6fe4,24,36),(0x281a588f55abc46,24,45),(0x4082f8b76e73a0,24,47),(0x53906924c0027ba,24,50),(0x23cebb0f2644fcc,25,29),(0x4b8565d597a214,25,36),(0x1f82b9d344de256,26,50),(0x48da348a267c760,26,57),(0xa0338e76101a46c,27,36),(0x968ceb97e1b166,27,47),(0xfdf9bd0c7f41c8,27,56),(0x15a89edff9e6b1e,28,53),(0x11fecc6cbc9786e,28,54),(0x27c3fa9e6fd563a,28,56),(0x3e1952314b81934,29,29),(0x360e1e8f61910a2,29,47),(0x774eb4fe3b3c898,29,53),(0x39bf50de5b87356,29,54),(0x6129e0ba49eb8f6,29,55),(0x6a4216c8bc0e9a,31,47),(0x314bcc553e1d204,31,56),(0x2bed86da3ff154,32,36),(0x303f15c3bfba510,32,56),(0xb1c79c3ebd1f60,33,36),(0x348282037814b2c,33,50),(0x20cf0166f12b716,33,54),(0x14dd331ccb2354b2,34,53),(0x1139ec90d5d0376e,35,57),(0x13ed8e426a971440,36,48),(0x3ba9f4f4ded63064,36,53),(0x36fcbc0d175b2c,40,48),(0x1d8651dc8502943,40,53),(0xd8bc6f313e6b27,40,56),(0x446d109d474a6c,42,56),(0xc58daf38c124255,43,43),(0x981fc39190b4b84,43,58),(0x116d92c25fbab700,45,48),(0x25ba6c29ccc4d88e,45,53),(0xc61742ddc735b45,45,54),(0xa401b8ef447f5d9,45,57),(0xa3f0b197012100f,46,53),(0x86afe9d798f5c27,47,52),(0x21a15de8535a251,47,53),(0x349a2e2ccf0bc8b,47,56),(0x4ef91ed471bd26b,48,48),(0xc45ebad03012569,49,50),(0x82cb2b5e66ca123,50,50),(0xeaecbac6ad2ce91,50,56),(0x1da7be96979c0679,51,52),(0x3bb8c2e4162d495,52,55),(0x8c0a26526bf97bb,52,58),(0x12435b284d9b0ff2,54,58),(0xcda4dcc5803bec1,57,57),(0xb3603a2b48f4698,57,58),(0xa82da861550af7,58,58)]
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
theorem conclusion : AffineWireTree.Solves t5588 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5588

namespace W113Vega13.C00.N5589
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5589
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5589.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x2631ad590abfd8d3279618,0x110101011201,[.raw 2 0x35ddd7d 10 0x1350200040130020c04]⟩,⟨2,0x3f1b8a0bcf0edf19f0b196,0x1001010101120,[.raw 2 0x1f7775f 25 0x13301320130020c08053a0538053705360a240421061d140f]⟩,⟨2,0x1f981c3b6f81110e322246,0x110101011021,[.raw 2 0x35ddd7d 23 0x53a053819370536142d0a240421061d14110130020c04]⟩,⟨2,0x36ae4522c995b5b8e47018,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013702]⟩,⟨2,0x2772a289a8351556084b02,0x110121000110,[.raw 2 0x35ddfd7 29 0x323a2839053805362335233001290e1f021e041d021b14185519013702]⟩,⟨2,0x26544a0f6ed5b91c1c6806,0x110101020011,[.raw 2 0x35ddff5 23 0x53a0538053705360a240421061d140f01370131013006]⟩,⟨2,0x1d6d03caae2d31b6fea9c2,0x110101010021,[.raw 2 0x35dddfd 25 0x53a0538053705360a240421061d140f013301320130020c08]⟩,⟨2,0x16363ee0e3bd98c7ee9c5c,0x210010001111,[.raw 2 0x3df7f55 8 0x132020136020904]⟩,⟨2,0x6c7040039c2b5a849ef50e,0x1001010121100,[.raw 2 0x1f7775f 23 0x1370131013006053a0538053705360a240421061d140f]⟩,⟨2,0x2aab5b2d2f3015f2d246bc,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b02053a193905341e2f0128021d0a16020e080d140c3c15]⟩,⟨2,0x42c895fa1a21aca90510e0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x13c364eddf9fbcfbfa0422,0x100100211100,[.raw 2 0x37dfd5f 26 0x12b027d3a19387d33012a032901280a1d0a193216281501fa15]⟩,⟨2,0x2e608d2802fb02568f382,0x1110101000211,[.raw 2 0x15ddff5 12 0x13902000401370135013006]⟩,⟨2,0x1a86edf9f5b4614f15fc0a,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x21faeb9412c23c0b0d261e,0x110012000111,[.raw 2 0x35f7fd5 8 0x13a020204013302]⟩,⟨2,0x21017b3d34d64733049588,0x1010200111,[.raw 2 0x3f77fd5 27 0x130020004053a0a380a360f3405310a2d0a240221021c06121915]⟩,⟨2,0x8d92d7a3a1e75c4e5865e,0x11010200110,[.raw 2 0x3d77fd7 14 0x130020a04013601330132020008]⟩,⟨2,0xb6393fc309dd70f725d4a,0x11010200111,[.raw 2 0x3d77fd5 14 0x130020a02000601360133013206]⟩,⟨2,0x20c49404ec4907c86366da,0x1011010200111,[.raw 2 0x1d77fd5 25 0x5380a22021d021802160215020e0a000f11013a0133012b06]⟩,⟨2,0x11602a103035265b61e62,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020a380f3705360530052f0a24061d041a0a0c1413]⟩,⟨2,0x12048b60043760984f66,0x110101021100,[.raw 2 0x35ddf5f 23 0x135020a380f3705360530052f0a24061d041a0a0c1413]⟩,⟨2,0x145cad21c187636a1f71dc,0x100101211001,[.raw 2 0x37ddd7d 31 0x13a0133012b0200080a3914380a340f30041d021c041804160212040e2315]⟩,⟨2,0x4ad6197ae61d540f788fe,0x110010200110,[.raw 2 0x35f7fd7 12 0x138012c012b060133020004]⟩,⟨2,0xbe2e2261d7ce31db008ce,0x1001102111001,[.raw 2 0x1f5f57d 12 0x13302000401380135012f06]⟩,⟨2,0x20619b2d8d61080b5d821a,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013701310130022408]⟩,⟨2,0x17dd773cd1e9efb8b5bf0a,0x101101211001,[.raw 2 0x375dd7d 29 0xa300f2f0f2b0521011e0d1c011b021a061701130a1201113c19013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5589.length) := [(0x210732756f80c68c3c0344,0,40),(0x1d3d6b1df9756bf403205c,13,18),(0x704b44ce848fb2bc2b9268,13,55),(0x945ec8c5637316c69d3f5c,13,57),(0xcef7e6a0b95c5f9e8a7d4,14,18),(0x6725bd88f5a6b71d53f9c8,14,47),(0x2838adf44e7df4ca910f30,14,50),(0x1fce9df83aa261b060813c,14,57),(0x400f4f3ac46609df9945e8,16,22),(0x48b2e45110e6bb2837e1b2,16,50),(0x1377c3b82d653e98333f644,16,53),(0x6aae20966eb5fae9cf305e,17,43),(0x8786877c112d476518fea,17,50),(0x91d3da902f80b2dab3dc98,17,54),(0x60bc231d2ef832129f5858,18,43),(0x53ad3a2f362fb8f83b9d14,18,52),(0xc72bfae693f39c5eb5a8d6,18,54),(0x3d2b009f3721639a885c9e,19,57),(0x21da4fc22ec5f12b7cac94,20,56),(0xeb95039e730e99f91cb1a,22,40),(0x44188b95d917e45008ad2,22,42),(0xa06d3f0fac6cc19c65e91e,22,54),(0xd5a50914f7490f95e3a818,22,56),(0x11c65abdc163dc536f6ae0,23,29),(0xb9fe837cc4985089d716e,23,48),(0x4f8ec8e9acc58e85c7fd50,23,52),(0x19f2a331ce38f456810d34,24,24),(0xec869d5c0bdf22e1e8104,24,40),(0xc27ebcdbab16d1de7ae044,24,48),(0x97642fe1635970bb27eb9c,24,56),(0x2747aec6042ae703e0b15c,24,58),(0x6622537373f9bd7cae62c,25,29),(0x1b82733052e87470582d104,26,50),(0x3aee01dc7b6c9c58e6cd44,27,36),(0x322061b7ab313d23e10e,27,40),(0x10447242545ceede171bbcc,27,58),(0x915a5f86b35912309eb134,29,29),(0x21d9b1d1f941392d32fd0,29,40),(0x7a05238a10bf797c6c666c,29,51),(0x11d015511b7b9104a56e5ae,29,58),(0xc86378d4eea0754c0f350,30,53),(0xa75a9ec9e2045689bf5e38,31,53),(0x9a0f526950dd82b3538da0,32,36),(0x8c01474c5af97d17dabd8,32,45),(0x8507dfe7e56de0079a4cd4,33,54),(0x560b770bd92dd08c1734ee,33,56),(0x9776c8a703b624684ecf72,33,57),(0xa81ad34eb10a4da807c98e,33,58),(0x52bbf1c1d715b31475dd40,36,38),(0x33ef5b35990cd9dc5a1da,36,42),(0x2e9cabba895972b7aafcb,38,45),(0x98bc507352e64f907d640,38,47),(0xcb351a4475bc5f792a534,38,51),(0x210d58451eb255748c5788,39,48),(0x128566b6dc16dea6e1c6c0,39,53),(0x134e1809528b8271fc379a,39,57),(0x2cbcff326606c1c96f95,40,40),(0x12dc61d8bdc501b32c214c,40,47),(0x2635d99044255c09a5cf,40,48),(0x28b9a7b1e1ae2265602a45,40,53),(0x585d01e15cb2f27601b6f,41,51),(0x374d95b867a4392e3a2,41,53),(0xa690fca63bf225466a648,42,48),(0x97b5dca565e74c9fb8e26,42,56),(0x52ec72dac2a36531ca12b2,43,43),(0x28d603e0022f6ae3759d21,50,50)]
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
theorem conclusion : AffineWireTree.Solves t5589 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5589

namespace W113Vega13.C00.N5590
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5590
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5590.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xd53a92,0x110101211001,[.raw 2 0x35ddd7d 16 0x1390136012d020a02000a0130020c04]⟩,⟨2,0x5934af3,0x110101011201,[.raw 2 0x35ddd7d 10 0x1350200040130020c04]⟩,⟨2,0x7f54f7b,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x49f2279,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2965072,0x210010001111,[.raw 2 0x3df7f55 8 0x132020136020904]⟩,⟨2,0x49b45b4,0x110012000111,[.raw 2 0x35f7fd5 12 0x1380135012f020008013302]⟩,⟨2,0xda69d75,0x1001010200110,[.raw 2 0x1f77fd7 16 0x130020c0401390136012d020a02000a]⟩,⟨2,0x13d49dd,0x1010200110,[.raw 2 0x3f77fd7 14 0x13002013601330132020a02000a]⟩,⟨2,0x7198b2,0x1011010200111,[.raw 2 0x1d77fd5 25 0x5380a22021d021802160215020e0a000f1101390136012d06]⟩,⟨2,0x6c5e5c2,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13701310130022408012c02]⟩,⟨2,0x93b4e3,0x110101020110,[.raw 2 0x35ddfd7 23 0x538053605350a310f300a240421041d020d1413013702]⟩,⟨2,0x42bad44,0x110121000110,[.raw 2 0x35ddfd7 27 0x5f38143632354b2f192d01263c24101f121d0a1b12187817013702]⟩,⟨2,0x4567694,0x101101211001,[.raw 2 0x375dd7d 29 0xa300f2f0f2b0521011e0d1c011b021a061701130a1201113c19013802]⟩,⟨2,0x23afde0,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013701310130022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5590.length) := [(0x38b5f,0,0),(0x71b2e,0,1),(0x7183a,0,2),(0x718a6,0,3),(0x718e7,0,4),(0x71672,0,5),(0x717cc,0,6),(0x7176a,0,7),(0x718d6,0,8),(0x718e3,0,9),(0x71514,0,10),(0x71a76,0,11),(0x7195d,0,12),(0xc85e325,0,29),(0x818a894,0,40),(0x2d87e423,0,50),(0x17ecdd92,0,53),(0xae632033,0,54),(0x104aed12,0,56),(0x389dc,1,1),(0x719a9,1,2),(0x716e7,1,3),(0x7158b,1,4),(0x71adf,1,5),(0x71c38,1,6),(0x71811,1,7),(0x7175e,1,8),(0x71731,1,9),(0x71b94,1,10),(0x71818,1,11),(0x71694,1,12),(0x38ac9,2,2),(0x71a80,2,3),(0x71a5c,2,4),(0x71493,2,5),(0x718f5,2,6),(0x71b52,2,7),(0x7183c,2,8),(0x71816,2,9),(0x719d5,2,10),(0x716f8,2,11),(0x7190a,2,12),(0xe0a5d798,2,36),(0x38b8f,3,3),(0x71738,3,4),(0x71b8b,3,5),(0x716eb,3,6),(0x71746,3,7),(0x71832,3,8),(0x7183a,3,9),(0x718f7,3,10),(0x71704,3,11),(0x7172c,3,12),(0x38aec,4,4),(0x71ba7,4,5),(0x718a9,4,6),(0x71836,4,7),(0x717f7,4,8),(0x71841,4,9),(0x71959,4,10),(0x71758,4,11),(0x71713,4,12),(0x38a29,5,5),(0x7162f,5,6),(0x71d13,5,7),(0x718bf,5,8),(0x718d7,5,9),(0x718f9,5,10),(0x7153c,5,11),(0x719bb,5,12),(0x38c60,6,6),(0x7147d,6,7),(0x718d7,6,8),(0x718fa,6,9),(0x71446,6,10),(0x71d10,6,11),(0x7193a,6,12),(0x2b1f8604,6,29),(0x38a62,7,7),(0x71894,7,8),(0x71892,7,9),(0x716f7,7,10),(0x71890,7,11),(0x717e4,7,12),(0x38c05,8,8),(0x71807,8,9),(0x7194d,8,10),(0x71817,8,11),(0x7184d,8,12),(0x38c0a,9,9),(0x71934,9,10),(0x71808,9,11),(0x71853,9,12),(0x38a56,10,10),(0x718e2,10,11),(0x71916,10,12),(0x38d2e,11,11),(0x7184d,11,12),(0x148ea5174,12,12),(0x1bc9c8ca,12,25),(0xfc749bd,12,29),(0x107f3cc9,12,46),(0x74af6686,12,48),(0x4cb8c503,12,51),(0x627b9566,12,55),(0xc22608f,14,36),(0x16f217f1,14,45),(0x1fe0d908,14,50),(0x1178624f,15,36),(0x22cf0ced,18,53),(0x70b073,18,56),(0x2270469d,21,36),(0x11d3e8d,22,24),(0x1cad52,22,40),(0xa81ed78,22,43),(0x75bd1c4,22,52),(0x3c5b8ce,22,53),(0x61b1355,24,29),(0x83fdd19,24,34),(0x10709d27,24,36),(0x2cc8fdcc,24,45),(0x195f8cf,24,46),(0x25585714,24,50),(0x1f14604e,24,51),(0xf0666bc,24,54),(0x3dd0c0cc,24,56),(0x1c2529b2,24,57),(0x53281ac,26,36),(0x1d89f639,29,36),(0x543f93d,29,45),(0xa849d6b,29,47),(0xbbdeda1,29,48),(0xb0a762c,29,49),(0x2e4008d,29,50),(0x19a97997,29,51),(0x226916,33,40),(0x1e0ef1d9,33,50),(0x1dac07b1,34,36),(0x5fdcb6a9,36,43),(0x11b60474,36,48),(0xe20385e6,36,53),(0x290307f6,36,56),(0x24b18e1f,36,57),(0x63eb23,40,51),(0x51f4a46,40,53),(0x126dd37,40,57),(0x50dc04,42,45),(0x1ca8a504,43,43),(0x3d899582,43,51),(0x784d56d,43,56),(0x2960b758,45,53),(0x25507e1c,45,54),(0x643ddf35,45,56),(0x287ef41b,47,53),(0x144e004b,48,50),(0x111ba720,49,54),(0x3d06f28,49,56),(0x4693798,50,50),(0x6dc9edb,50,56),(0x861998,50,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa69e9,![23,-40,18,-21,-31,29,27,-4,-4,-4,20,-5,-18]),(0x1f4db,![4,-12,-28,18,-2,-29,31,40,-5,-5,19,-10,5]),(0x4c79c7a,![0,2,0,-1,-4,0,0,3,2,2,-3,-2,-2]),(0x303c469,![4,-3,-4,-3,4,3,-3,3,0,0,-4,-3,2]),(0x53621,![21,-40,4,-2,0,40,8,-26,-20,-20,36,7,0]),(0x5b3e4,![26,-2,-32,-2,24,-33,15,26,-3,-3,40,-27,0]),(0x4e1d6,![16,3,-3,-15,-12,-23,40,-14,-2,-2,-9,33,0])]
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
theorem conclusion : AffineWireTree.Solves t5590 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5590

namespace W113Vega13.C00.N5591
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5591
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5591.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,63044,0x110101011201,[.raw 2 0x35ddd7d 10 0x1350200040130020c04]⟩,⟨2,0x24714,0x1001010200110,[.raw 2 0x1f77fd7 14 0x130020c04013802240223020a08]⟩,⟨2,29262,0x1001020111001,[.raw 2 0x1f7f57d 30 0x1370205362d350f344b300a2f232d1e2c012601e624021d140e0a0d6e19]⟩,⟨2,96284,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x2dfd4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,54041,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,56743,0x1112101011001,[.raw 2 0x15ddd7d 10 0x138020c020a06013002]⟩,⟨2,0x1b6b3,0x112101011001,[.raw 2 0x35ddd7d 10 0x138020a040130020c04]⟩,⟨2,60061,0x1002010100110,[.raw 2 0x1ff77d7 10 0x130020c040138020a04]⟩,⟨2,61213,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13701310130022408012c02]⟩,⟨2,13822,0x102101011001,[.raw 2 0x37ddd7d 10 0x138020130020c020a06]⟩,⟨2,57427,0x110121000110,[.raw 2 0x35ddfd7 30 0x5362d350f344b300a2f232d1e2c012601e624021d140e0a0d6e19013702]⟩,⟨2,22835,0x1210010001111,[.raw 2 0x1df7f55 14 0x132020c04013801360130020a08]⟩,⟨2,35321,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5591.length) := [(8658,0,0),(19899,0,1),(19448,0,2),(19287,0,3),(19060,0,4),(18910,0,5),(18717,0,6),(18057,0,7),(19103,0,8),(19091,0,9),(18495,0,10),(19585,0,11),(0x17743b,0,12),(0x7689b,0,54),(8689,1,1),(19307,1,2),(19360,1,3),(18523,1,4),(20069,1,5),(18948,1,6),(19220,1,7),(19273,1,8),(19277,1,9),(18968,1,10),(18610,1,11),(18522,1,12),(9272,2,2),(18890,2,3),(19338,2,4),(18398,2,5),(18945,2,6),(19605,2,7),(18785,2,8),(18757,2,9),(18651,2,10),(19015,2,11),(19280,2,12),(8828,3,3),(18634,3,4),(18902,3,5),(19890,3,6),(18805,3,7),(18899,3,8),(18905,3,9),(20120,3,10),(18722,3,11),(19072,3,12),(0x1742c3,3,24),(9275,4,4),(19614,4,5),(19387,4,6),(18565,4,7),(19160,4,8),(19166,4,9),(19659,4,10),(18767,4,11),(18711,4,12),(8936,5,5),(18851,5,6),(19467,5,7),(18665,5,8),(18671,5,9),(18757,5,10),(19219,5,11),(19526,5,12),(9190,6,6),(19158,6,7),(19005,6,8),(19013,6,9),(18300,6,10),(19216,6,11),(19054,6,12),(9053,7,7),(19179,7,8),(19171,7,9),(19202,7,10),(19176,7,11),(18757,7,12),(9436,8,8),(18907,8,9),(19011,8,10),(18988,8,11),(19156,8,12),(9449,9,9),(19023,9,10),(19038,9,11),(19150,9,12),(9378,10,10),(19140,10,11),(19264,10,12),(0x172947,10,56),(9389,11,11),(18876,11,12),(0x131b4a,12,12),(0x58111,12,29),(0x131a10,12,49),(0x10b0ef,12,50),(0xbc584,13,36),(81224,13,47),(0x59243,14,45),(90272,14,47),(6642,14,52),(0xd4e73,15,36),(0x3cd9e,15,56),(0x423c5,17,36),(2736,18,43),(0x1ff76,18,53),(0x561f5,20,36),(0x25e51,22,36),(9595,22,40),(0x871bf,22,50),(0x901b2,22,52),(0x4eff2,22,54),(0x35a81,24,45),(0x5df77,24,46),(0x2d1c4,24,51),(83251,26,36),(3112,27,36),(0x95618,28,36),(0x6dd0b,29,36),(11351,29,40),(0x609c4,29,45),(0x676dc,29,46),(77884,29,49),(0x1b750,29,50),(0x27bfe,29,52),(0x58013,29,55),(0xdff3d,29,56),(0x59ac2,30,36),(0x6f194,32,36),(52587,33,54),(0x113546,34,43),(0x379555,34,53),(0x2bf15,34,56),(0x129f8f,36,48),(0x160b8a,36,53),(0x1f869,40,53),(10850,40,56),(53957,43,43),(0x39ebb,43,54),(0x7f819,43,55),(0x4c589,45,50),(0x23a875,45,53),(0x7145d,46,53),(0x4e02d,47,52),(0xa7433,47,53),(0xc7bea,49,50),(0x300c3,49,54),(0x2e070,50,50),(0x2e220,50,52),(0x54dbe,50,55),(0x1bd1a6,50,56),(0x69e11,51,54),(0x22313,52,52),(0x9793a,52,55),(0xd7b25,52,56),(0xff8ef,53,54),(0x57df1,53,56),(0x1b2171,54,55),(0xa2c6f,54,56),(0x6333f,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1130,![26,-40,14,-15,-25,35,17,-6,8,8,22,-15,-17]),(1541,![40,-3,-21,-10,9,-18,5,31,-8,-8,4,-9,9]),(40097,![1,1,1,-2,-1,0,0,0,0,0,-4,1,-1]),(1368,![12,6,15,-16,-15,-1,4,2,-2,-2,-40,10,-10]),(71,![7,-28,0,40,9,10,-24,13,4,4,-23,0,-4])]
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
theorem conclusion : AffineWireTree.Solves t5591 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5591

namespace W113Vega13.C00.N5596
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5596
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5596.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4e3da4a9e716c8f2fc,0x110201000110,[.raw 2 0x35fdfd7 23 0x139020535053405320a24021d0418021702120a000f13]⟩,⟨2,0x239970887229648d14,0x110101000120,[.raw 2 0x35ddfdf 25 0x139020a3505340f330f32052b0a24021d041a0219020d1415]⟩,⟨2,0x1b7fd753a370075458,0x110020001111,[.raw 2 0x35fff55 31 0x13202053923380a340533052f372e052b01282824061d04191418020d411b]⟩,⟨2,0xf744c71734a61dcc8,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x5ed37dd6d1613aa20,0x110012000111,[.raw 2 0x35f7fd5 10 0x1380132012e06013302]⟩,⟨2,0x50de60275f1ab2dca0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8557895bed6232a48,0x110101011201,[.raw 2 0x35ddd7d 8 0x137020130020c04]⟩,⟨2,0x949bf111fb29ce150,0x1001210111001,[.raw 2 0x1f7757d 23 0x535053405320a24021d0418021702120a000f13013902]⟩,⟨2,0x19d8a98e2cfbf23c0,0x1001010111021,[.raw 2 0x1f7757d 25 0xa3505340f330f32052b0a24021d041a0219020d1415013902]⟩,⟨2,0x10581a6c82e3d012a0,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x26ded41c17e49130b8,0x1001010100210,[.raw 2 0x1f777f7 8 0x130020c04013702]⟩,⟨2,0xccc06cde1e223f488,0x101101011021,[.raw 2 0x375dd7d 27 0x5350f330a320a2f052b0421041d02180a0c0f1301390136013506]⟩,⟨2,0xa3a8b0cae5052a458,0x101101210001,[.raw 2 0x375ddfd 43 0x3c23801fa35048d307d2f01af2b022a0d28019624642001961d3219141702841207b61b01360135012d06]⟩,⟨2,0x92cdc87bd0b082b70,0x1011011200011,[.raw 2 0x1d75ff5 10 0x135020a020606012b02]⟩,⟨2,0x2b2c72e669ba7e6d0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x595041921543c0180,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x47803d9051e4915a0,0x1010010201110,[.raw 2 0x1df7f57 43 0x1360135012d0603c23801fa35048d307d2f01af2b022a0d28019624642001961d3219141702841207b61b]⟩,⟨2,0x1395df2d66874b1d0,0x1010010201111,[.raw 2 0x1df7f55 24 0x1360135012d02000801390138013501340133012f012b0e]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5596.length) := [(0x16028e1894ac69b44b0,3,13),(0xaa3f22382e6b323290,12,14),(0x21b4e9972627d2a3f0,13,29),(0x6e4923b49cd28ba6b0,13,49),(0x48295ff69a0758c050,13,50),(0x3d39e36d4d972068d0,14,24),(0x36f9624c144ff31830,14,29),(0x10f4667df9c15d69148,14,50),(0x128dd26d990e5970360,14,53),(0x6084f0efb59dde8f0,15,50),(0xe24a3b84cfaf5958,16,56),(0x134bd6b898fd300bb8,17,49),(0x60314797a481ae7e0,18,43),(0x287185af8847d30b28,18,49),(0x1e02ac9326da0618f8,19,49),(0x114cb8c23d1e3421d0,20,52),(0x2943fd06ac603a52c8,20,56),(0x8d457418682e96a30c,20,57),(0x3a3ef51a339163a90,21,36),(0x3ebc766e5d43d8f9e8,21,53),(0x39d7f972c38f207008,21,57),(0x3dfc808f3a94f531b0,22,24),(0xce56d2a82f3c055a58,22,43),(0x7f83020b25849bfa28,22,52),(0x2a1ca730f0e88b64cc,22,57),(0x20f3af64d9d7f5d7d0,23,36),(0x323b3071dc8897f78,23,40),(0x3a8be08cdae25b4a0,23,50),(0x3ff5a81f01e9b8e948,23,52),(0x599bdbe8539a48cb8,23,53),(0x20ed280e3f8749e160,24,24),(0x69d6f72a15d683b20,24,40),(0xa623518a843d0f020,24,53),(0x79ca43ecf1778574a0,24,57),(0x2c430134b62ea4ab80,25,29),(0x591204644f747bdb20,25,52),(0x5be71a1e16c57d418,26,50),(0xe48cd8d58e64c1c88,26,52),(0x1e7d76289ca3bcaf28,28,54),(0x16c619bf8089626848,28,56),(0x3f09e2d9aa322cd3f0,29,35),(0x7168d68b0f347fc0b8,29,47),(0x3996ad8fc1ea27b1b8,29,49),(0xae8ecc4fc4eaa9e30,29,54),(0x41162a2a17fcf291e8,29,56),(0x154df20be814fc9d08,30,52),(0x1e6222d5b1c5733648,31,50),(0x51d351efa552343790,33,50),(0x58aacb488b89b82460,33,54),(0x122de0d4dd396285a16,33,57),(0x592c4f14c656dc11c0,34,56),(0xaeccda1eb48200360,36,40),(0x138c5359bc9c16d07a8,36,47),(0xad1629cc42475a83c0,36,54),(0x1cf07320503085879c8,36,56),(0x1330927e5c7628ec0,38,53),(0xdc279f420f7df00d2,38,57),(0x39cb329d1ebb5cec8,39,52),(0x107d8a7dbd424a6bb,39,57),(0xa3124485980ec6bbc,40,48),(0x97348cfedcd966130,40,51),(0x7831616096b6c8df8,40,54),(0x2676c861c462d8d248,40,55),(0x1e40f3cf508ca5c40,40,56),(0x1c47fdda6c3d4f53a7c,43,43),(0x274c0ad91317a833c0,43,56),(0x6535aaa20343a5a7d9,45,57),(0xd5a2024a1da77c6594,47,51),(0x3251c4e1432cba20b8,48,52),(0x6790c9ffa17e1d7090,49,49),(0x2e6847b60060f428fc,49,50),(0x496b845e4dfcca50a8,51,57),(0x16058d9397c1801eddc,53,55),(0xd03bd3c199f755fc98,53,56)]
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
theorem conclusion : AffineWireTree.Solves t5596 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5596

namespace W113Vega13.C00.N5598
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5598
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5598.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,45059,0x110020001111,[.raw 2 0x35fff55 31 0x132022338053605340533052f3c2e052b01282824081d02191418020d411b]⟩,⟨2,72839,0x210010001111,[.raw 2 0x3df7f55 18 0x13202013a0138013501340133012f012b0e]⟩,⟨2,99256,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x2d782,0x110101000112,[.raw 2 0x35ddfd7 10 0x1380135012d06013902]⟩,⟨2,26463,0x110101011201,[.raw 2 0x35ddd7d 10 0x1370201350131013006]⟩,⟨2,0x2f2da,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350131012c06]⟩,⟨2,66513,0x1001010111002,[.raw 2 0x1f7757f 10 0x1390201380135012d06]⟩,⟨2,68681,0x1001010111200,[.raw 2 0x1f7757f 14 0x139013101300601380135012d06]⟩,⟨2,93713,0x1001010100210,[.raw 2 0x1f777f7 10 0x1350131013006013702]⟩,⟨2,91023,0x1010010201110,[.raw 2 0x1df7f57 43 0x1360135012d0603c23801fa35048d307d2f01af2b022a0d28019624642001961d3219141702841207b61b]⟩,⟨2,25931,0x101101210001,[.raw 2 0x375ddfd 43 0x3c23801fa35048d307d2f01af2b022a0d28019624642001961d3219141702841207b61b01360135012d06]⟩,⟨2,8767,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1350131012c06012b02]⟩,⟨2,22271,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013901310130022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5598.length) := [(5886,0,0),(10052,0,1),(10395,0,2),(9131,0,3),(10403,0,4),(11032,0,5),(10426,0,6),(10556,0,7),(11096,0,8),(11369,0,9),(9426,0,10),(10986,0,11),(12531,0,12),(0x342a00,0,50),(5489,1,1),(10449,1,2),(10445,1,3),(11163,1,4),(9924,1,5),(11016,1,6),(11062,1,7),(11362,1,8),(10797,1,9),(10544,1,10),(9950,1,11),(10309,1,12),(5871,2,2),(10702,2,3),(10484,2,4),(10425,2,5),(10464,2,6),(9582,2,7),(10187,2,8),(11681,2,9),(11148,2,10),(11824,2,11),(9984,2,12),(6497,3,3),(10472,3,4),(9891,3,5),(12216,3,6),(10038,3,7),(10655,3,8),(10411,3,9),(11878,3,10),(11640,3,11),(9400,3,12),(0x28050,3,56),(5432,4,4),(10197,4,5),(10514,4,6),(11710,4,7),(11046,4,8),(10418,4,9),(10694,4,10),(9544,4,11),(10373,4,12),(6213,5,5),(10515,5,6),(11223,5,7),(11366,5,8),(9600,5,9),(10359,5,10),(9383,5,11),(10855,5,12),(5463,6,6),(10915,6,7),(9948,6,8),(9833,6,9),(11506,6,10),(10898,6,11),(9958,6,12),(5006,7,7),(11167,7,8),(9823,7,9),(9797,7,10),(10007,7,11),(11636,7,12),(5061,8,8),(9477,8,9),(10645,8,10),(9728,8,11),(10674,8,12),(6340,9,9),(10690,9,10),(12633,9,11),(11036,9,12),(5800,10,10),(11290,10,11),(9358,10,12),(6651,11,11),(10564,11,12),(6276,12,12),(85039,12,29),(0x1e078,12,50),(74540,14,29),(32478,14,36),(11750,14,52),(0x4d458,14,58),(0x20f75,18,43),(56015,18,56),(0x106649,22,36),(177,22,40),(0x6455e,22,43),(0xb6dc2,22,47),(0x8f914,22,48),(0xef79b,22,52),(0x2058f,22,53),(0x84399,22,56),(0xe1a62,22,58),(9922,23,52),(0x2caeb,24,32),(76951,24,45),(0x3281d,24,48),(0x2ec89,24,50),(0x90de7,24,52),(0x972c4,24,53),(0xe75f1,24,58),(66471,28,56),(0xa318f,29,47),(0x1ae42,29,50),(0x40412,29,53),(0x66583,29,54),(0x625ad,29,56),(0x62300,29,58),(0x10fdd1,33,52),(0x838d1,33,58),(0x87ffc,35,49),(0x241cb,35,57),(0x373240,36,45),(0xf0709,36,47),(0x325e6,36,48),(0x7c7a0,36,54),(0x3f753b,36,56),(6846,40,45),(1702,40,49),(61412,40,51),(33260,40,54),(8744,40,56),(0x7bf95,43,43),(0x3c7af,43,45),(0x3b171,43,48),(0xf390a,43,56),(0x129469,45,48),(0x11bcc1,45,54),(0x112af7,45,56),(0x59d8e,45,58),(0xa5860,47,49),(0xdb14c,47,50),(0x7fd50,49,50),(0x615f8,49,53),(0x44e24,49,58),(0x1119c5,50,51),(0x187064,50,58),(0x41e0a,51,52),(0x1eec3,51,56),(0x5bdb6,52,54),(0x4920a,52,57),(0x5aeeb,53,54),(0xa3413,53,56),(0x231af,53,57),(0x2a6f9,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1048,![4,23,-11,5,27,17,-12,-40,-28,-20,-3,14,10]),(401,![11,-31,3,11,-27,40,9,-8,0,-18,5,12,3]),(388,![14,1,-40,35,-2,-26,28,18,-1,-13,-11,18,35]),(57,![31,-11,13,-24,-12,-10,-17,-7,-12,40,-16,33,29]),(540,![22,3,-22,-39,9,26,-15,21,16,-22,-29,-40,30]),(301,![34,-27,-17,4,33,-2,5,-1,1,9,-11,0,-40]),(3850,![28,15,7,18,-15,0,-35,40,-39,-12,17,-5,-13])]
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
theorem conclusion : AffineWireTree.Solves t5598 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5598

namespace W113Vega13.C00.N5600
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5600.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x20f3796c0d0b2fbdae4,0x1011011200011,[.raw 2 0x1d75ff5 31 0xa3b053a193805362d350533282e0f2d01280a23082104153c0a371b012b02]⟩,⟨2,0x4f022886c1415fd5190,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xcd366fc746b42888ebc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xf0a230ccc8de2ce294,0x100100111200,[.raw 2 0x37df57f 10 0x12b02013b0138012e06]⟩,⟨2,0xadbd2701a9aa99ea53e,0x1001010100210,[.raw 2 0x1f777f7 8 0x130020c04013702]⟩,⟨2,0x18e7f6203a4cb2f757a,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x4f77caef43a3dd108cc,0x110012000111,[.raw 2 0x35f7fd5 10 0x1380132012e06013302]⟩,⟨2,0x2b40570498508e14100,0x110010001112,[.raw 2 0x35f7f57 10 0x1320201380135013306]⟩,⟨2,0x49e561063adaea1610,0x110101011201,[.raw 2 0x35ddd7d 8 0x137020130020c04]⟩,⟨2,0x1eabe06ff30e5d7ce4c,0x110020001111,[.raw 2 0x35fff55 27 0x13202053a233805360533412e052b01282824081d1418040d4117]⟩,⟨2,0x5f39a5da9c7d9508884,0x1011010001211,[.raw 2 0x1d77f75 10 0x13b020138012e012b06]⟩,⟨2,0x63278bba86cd71f6c98,0x1001010111002,[.raw 2 0x1f7757f 10 0x1390201380135012d06]⟩,⟨2,0x25ecb06b8fd9e721236,0x1001010111200,[.raw 2 0x1f7757f 14 0x139013101300601380135012d06]⟩,⟨2,0xa6ad06994d2df491c8,0x1010010201110,[.raw 2 0x1df7f57 43 0x1360135012d0603c23801fa35048d307d2f01af2b022a0d28019624642001961d3219141702841207b61b]⟩,⟨2,0x3d3598a201a17c5a744,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013901310130022408]⟩,⟨2,0x412ac3840fbd12dbcc,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020a3619350a2b0a24061d041a04190218040d2313]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5600.length) := [(0x14a448057e0064fdc1c0,10,58),(0x1b92a028c96a5630b776,12,43),(0x62f091c9b2df8b1d570,13,29),(0x885e33ea36fc3d64094,13,49),(0xc9b320dd109aff62680,13,59),(0x80fa592704788805022,14,45),(0x644b0ecbcbecdcde30e,14,47),(0x17cc32da5182cb7ef5c8,14,59),(0x3f7d8556fc767eab178,15,59),(0x2d461a183fcd069357c,16,49),(0x8b6d8fe8cfd3793c062,16,59),(0xf6ddcc504b4a62ba74a,18,49),(0x2b0a5c1fc85ea721597e,18,53),(0x105b80ccf02733e55bba,19,49),(0x2f1ab2bee6927a40ea8,20,24),(0x5e5c705850b4a2ed05a,20,48),(0x1bbe49bc420c3b6df678,21,36),(0x19d6ffd2e5e36ab713fc,22,36),(0x153230626221cdd736c6,22,54),(0xc2c65256b996a88a57c,23,52),(0x38f428bc4259b3e06ec,24,29),(0xc7ce1c1ca0eecaad1c8,24,36),(0x14d199350e809041ad88,24,45),(0x8d952ec1da57ea3b9e,24,46),(0x70efa3d68b379885288,24,48),(0x112805590a90dde57e54,24,52),(0x48631f2c6208371750dc,24,53),(0x41786f68c7e37a9dc28,25,29),(0x265a6f23aaeb49b229e,25,45),(0xf26d9657f2acd6ab08,26,36),(0xba68ffb51b96f2587d2,26,45),(0xb2b961e753774b6cfb8,26,52),(0x1b2e365ec597f032d7ba,26,53),(0x2f89e975f56a087f8cdc,27,36),(0x94407274a53adbc6ed6,27,59),(0x601a0639081d1e18fec,29,29),(0x2445e4c241c612b9674,29,36),(0xa1ef4ea174fa5234a7e,29,47),(0x9a1b4cfdc4d4a1a344,29,51),(0x250cdb9517e9f8410d38,29,53),(0x897ecaedcb546edc038,31,56),(0x5b0763e3e5dfa363124,31,59),(0xdf6009e8ea82811510a,32,58),(0x63fed3cdb77089965770,33,36),(0x208178e9d33e4b0a9842,33,52),(0x1a9b8a9898011576fa70,34,54),(0x54e9da01975485dbbce,36,40),(0x20d924a383ca9609fc30,36,54),(0x1c4b9505547ca109730,38,45),(0x52fa2040bcb785a19,38,48),(0x1b5439a1321dea400b3,38,51),(0x1ac1b5ec458de365933,39,56),(0x35bc161374d106ae4e,40,46),(0x1494eae091bab0f48e4,40,48),(0xd567dd44d0c5c0f1e3,40,53),(0x19745d33773928e6568,40,54),(0x9ff07558f8b616ff61,40,56),(0x209ac654a878288cc4d,40,58),(0x1e54e02b76fc7fe325d,42,48),(0x22449e0345c4b02b7e,42,56),(0x2c8b28ada198da702261,43,43),(0x27e57f38d046e866bf1a,43,49),(0x4054797d1f4d884331b,43,51),(0x9a76b3e9024e81bab50,43,52),(0xe1ec1774884d7367202,45,47),(0x1cfb6200dcf39f7da4c,45,58),(0x45a76727a2c0a4ae4b5,46,58),(0xf667c38ea8e4ffc283d,47,47),(0x27b35159a55c44f57be,47,51),(0x456608ef0ae1492d59d7,47,59),(0x163df805ef04f6523de3,48,48),(0x66caee3ea3d32cc5fd8,48,56),(0x446e4b860ecb66bcb0,50,54),(0x92e9d1e106ff469d392,51,51),(0x115c3dad407dde399d34,51,52),(0x1afd087c92d211e3fd1f,53,56)]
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
theorem conclusion : AffineWireTree.Solves t5600 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5600

namespace W113Vega13.C00.N5601
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5601
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5601.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1675a127aae520c3a00,0x110020001111,[.raw 2 0x35fff55 32 0x13202193b7d38193601fa2e04280126019624281d0a195a180a170a0d02ac19]⟩,⟨2,0x4e2178b99d36524ba4,0x210010001111,[.raw 2 0x3df7f55 10 0x13202013b020c020906]⟩,⟨2,0x17c8bcdafbad6b153a0,0x1010200110,[.raw 2 0x3f77fd7 14 0x13002013b020c020a020302000a]⟩,⟨2,0x24c520ebe1f7c777240,0x1001010200110,[.raw 2 0x1f77fd7 14 0x130020c04013b020a0203020008]⟩,⟨2,0x56669b58a8b1db3a84,0x110012000111,[.raw 2 0x35f7fd5 10 0x1380132012e06013302]⟩,⟨2,0x18a82c7030370fdfb68,0x110101011201,[.raw 2 0x35ddd7d 8 0x137020130020c04]⟩,⟨2,0x326a2766a28af840324,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x17a22d58f27897e6c64,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x62cbd42868f35e0a10,0x1110010001211,[.raw 2 0x15f7f75 12 0x132020c0401380133013006]⟩,⟨2,0xc00831d74d72566468,0x110101000112,[.raw 2 0x35ddfd7 10 0x1380135012d06013902]⟩,⟨2,0x12f226f5dfe9b040a2c,0x110101000211,[.raw 2 0x35ddff5 14 0x1380135012d0601390131013006]⟩,⟨2,0x3ac6411731392a258,0x1010111200,[.raw 2 0x3f7757f 16 0x13a013101300601380135012d020c08]⟩,⟨2,0x238971fc5f6d6dcfa04,0x1001010111002,[.raw 2 0x1f7757f 10 0x1390201380135012d06]⟩,⟨2,0xb48635ba447b965928,0x1011010200111,[.raw 2 0x1d77fd5 29 0x2d382d362d351930012a0a1d1c1608140813080e0a0c7317013b020304]⟩,⟨2,0xa08c6c6818dc14e140,0x120111100,[.raw 2 0x3fdf55f 14 0x13a01310130022408012c020c04]⟩,⟨2,0x11cc1a9bd1ac9d1a6c,0x110121000110,[.raw 2 0x35ddfd7 12 0x1310130012c022408013902]⟩,⟨2,0x87bf31d24a33017908,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,0x24547284f5946be4c4,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d020a3b0a3619350a24061d081a0218040d2311]⟩,⟨2,0xf8d22cca2e8374bc30,0x101101210001,[.raw 2 0x375ddfd 32 0x4b3b5f3a4b383730032a161d081c081b10132c12081101f51701360135012d06]⟩,⟨2,0x13b57eb148234f1d854,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013901310130022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5601.length) := [(0x302aaac57348563fb0,13,29),(0x367c0623289b9856da0,13,45),(0x454b6bb013d51b86f14,13,49),(0x57a4c0943888a4d42cc,13,50),(0x1d4bd6a7870868e388,14,40),(0x11cc6adc128824bad54,14,45),(0x3afb6f96a9f11fcb394,14,53),(0x1192b0e40f99701caf0,15,45),(0x72019c5d4d43dcefecc,17,53),(0x9012bce4602203dbec4,18,49),(0x12dd0d71c28eb00335c,18,52),(0xf76c275dc6eeba0010,20,24),(0x272504cf8c480e90918,20,36),(0x2a71198402e17a6bbc4,20,48),(0x6414ee8b68e2a0e964,20,50),(0x43e9df09eb02607b908,20,54),(0x9141c3b0e8987e270a0,21,36),(0xb4686e2361a375a57c,21,56),(0xa32de116be76407d08,22,36),(0x4196bad72dd8919a54,22,50),(0x5f2d30a57bb56904158,22,52),(0x5d3714f1ffe5b80b610,22,59),(0x1d2512072bd762c4d40,23,52),(0x1aed0286d52c94afbc0,24,29),(0xbfc3f58a8b5349dcba0,24,36),(0xa473557f0b939736b50,24,45),(0x594483880c2d1181594,24,46),(0x39296f703cf9b8e264,24,48),(0x6e0aed654a2fee1172c,24,52),(0x669c22b37e70780257c,24,53),(0x3532c5f8663fd69c3a8,25,29),(0x7af4a70ea1af8186cc,25,43),(0x12b08b7f558083b634c,25,49),(0xbafb82e2f9f122e4be,25,50),(0xa4493d6eba16cba308,26,43),(0x1c654969dbcd7ecfc4,26,50),(0x4373025a922f965d640,26,52),(0x6efdca0a196df330b18,26,53),(0xb0f18999ad6436c40,27,36),(0x765085bbd2606b1b548,27,45),(0xfe432c96ffdcc75d44,28,49),(0x1491028248bd05b0c50,29,29),(0x16b9fd3cd8206d73670,29,46),(0x42705162956bb62eb6c,29,47),(0xd2ce9c45ddf7827e78,29,48),(0x43bcb028f4f0fa1798,29,49),(0xc43b85c1cd930524c4,32,56),(0x30bb7ac837bf6923e6c,33,49),(0xd7591d88ba651f6f20,36,38),(0x53c608d6b9c3068d9ec,36,48),(0x146e80d6cdb3ce0c2dd8,36,56),(0x128999bf9788a1d4794,38,45),(0x335353f100af7897f2,38,51),(0x8ad685abc08894ec06,38,53),(0xc9cea1d8b20172685,39,50),(0x2fa4e5beb1f83e260,40,40),(0x23a2b29ed9b7998af0,40,49),(0x13c0564dde6be2092fe,40,56),(0x188579e23bd880d868c,40,58),(0x6c59ae032699ab8cb4,42,56),(0x15aadf5487734cf11e3c,43,43),(0xca8ee7d94531c6b38be,43,54),(0xd0707d747bc78044a6,45,54),(0x1182104adeb39bd3c63,46,50),(0x3fc6ae4b2d2bc4afaec,47,47),(0x10e971ef764afbcaf4a,47,53),(0x3a8760b06f1525f9944,49,52),(0xbac1a93acdc234f6962,51,52),(0x1a893ee02db93bda3ef2,51,59),(0x24576837432f60d08fc,56,56),(0x542d32e20eaf1f53084,56,59),(0x95fee8f9defa0a65c7e,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5601 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5601

namespace W113Vega13.C00.N5603
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5603
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5603.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x6e1442a44cb8c4,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x179bd05d709528,0x110201000111,[.raw 2 0x35fdfd5 21 0x13902000405380a34052f1424021d06180212140f]⟩,⟨2,0x1b325ab06b5f04,0x1001210111000,[.raw 2 0x1f7757f 21 0x5380a34052f1424021d06180212140f0139020004]⟩,⟨2,0xffce310c0751a4,0x110201000110,[.raw 2 0x35fdfd7 23 0x139020535053405320a24021d0418021702120a000f13]⟩,⟨2,0xd177c37d4d890e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x43ad7bd0b661de,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020135020a020606]⟩,⟨2,0x763d72caf13f0,0x110012000111,[.raw 2 0x35f7fd5 12 0x1390136012f020008013302]⟩,⟨2,0x148c44f6e7d6fa,0x1001010111021,[.raw 2 0x1f7757d 21 0x5380a350534052b0421021a0217020d0f11013902]⟩,⟨2,0x22181e8296d1a,0x1001010100021,[.raw 2 0x1f777fd 17 0x1350205390538042102200218020d0a0d]⟩,⟨2,0x3d351435e6fe56,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x417cb821bd4760,0x1001010100210,[.raw 2 0x1f777f7 8 0x130020c04013702]⟩,⟨2,0x30681403fd1b90,0x101101011021,[.raw 2 0x375dd7d 21 0x538052f0421021d021802120a0d01390136013506]⟩,⟨2,0x22597215633e04,0x1010010200110,[.raw 2 0x1df7fd7 33 0x13901360135060a300f2f0f2b0521011e0d1c011b021a061701130a1201113c19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5603.length) := [(0x864911d47ea7ec,9,24),(0x1093091fcf469d8,12,14),(0x5e219d7bfe15d4,13,29),(0x115d3ae273688f4,13,49),(0x48eac997804e24,13,50),(0x28ddf67ee43d9e,13,56),(0x15b1b85c832e38,14,22),(0x93858363b6771c,14,24),(0x7623a982fce9e4,14,29),(0x2cf27ddb2f5394c,14,50),(0x1c5bf53c627f9e8,14,53),(0x56e932f081ed32,14,56),(0x1ac23fe5cf9c00,15,55),(0x14f62f1a743468,17,29),(0x3a7a01a6c6b36a,17,43),(0x86c4a7dd3be55e,17,49),(0xe0a3d9d78b607e,17,57),(0x3a21a302ac1eb6,18,43),(0x290db70149c084,18,49),(0x1763434bd091990,20,57),(0x64bc311b29d75a,21,52),(0xecac8fdd792d52,21,57),(0xc0d9d65f839738,22,24),(0x1a29f0b5ad58862,22,43),(0x2eae54eeaabb4c,22,48),(0x36912e64bf9eba,22,52),(0x13ce5277f1e90f0,22,53),(0x9fa6f61ffa5026,22,54),(0x2ecd726f4ff0f0,22,57),(0x464bba61f0930,23,40),(0x6b8b9ab110a17e,23,52),(0x432e6286133aa4,24,24),(0x2239e74f150952,24,40),(0x842df6f5be21ae,24,43),(0x11ed68f152e0c6c,24,57),(0xe090c695ca9a90,25,36),(0x3c63374052087a,25,50),(0xc512cb54e1f1fc,25,52),(0x6bccac4b2d04ee,26,49),(0x114289df02fad98,28,54),(0x4f91f7d624421c,29,33),(0xeb187f396f6690,29,35),(0xd1a7d5d65070be,29,47),(0x796d701e0e2b92,29,49),(0x111a90d1406086,29,51),(0x347adc297d4998,29,52),(0x3d28125f44a256,29,56),(0x29aad81b72a6d8,32,51),(0x2ba70d0d9ef0ce,32,57),(0x25ef5eda355270,33,49),(0x2aaec4b49512dee,33,50),(0x7731d21135e120,33,52),(0x27413079116a77a,33,57),(0xc90e3e3e848f6,36,40),(0x4f60d18dde2e07a,36,47),(0x4c200f82d18e4b6,36,54),(0x3f404577d0a89be,36,55),(0x3e5b26313369e,39,57),(0x97025969c63a2,40,48),(0x152c365ae4803c,40,51),(0x785346e2806d9,40,54),(0x6c33556426960d,40,55),(0x43f6928ad0f972c,43,43),(0x5a7892db5abaa4,43,51),(0x216a439347e4ef9,45,54),(0x9085c2ec93c63,47,49),(0x34b078861f8286d,47,51),(0x39c9902f08210f5,47,56),(0x12bb0e858a2e63f,48,52),(0x1f8e1f912ffbf53,49,49),(0x2f6ff4f03e8cc0e,49,56),(0x1536c1d1742e92,50,53),(0xc044e82db2fffa,51,52),(0x6655f698e0944e,52,52),(0x353d29220d7b23,52,54),(0x760f139c06559c,52,55),(0x5df208471ad102e,53,55),(0x365b1f09217754e,54,56),(0x95a8f384d5bc4d,55,56)]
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
theorem conclusion : AffineWireTree.Solves t5603 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5603

namespace W113Vega13.C00.N5606
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5606
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5606.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x218f4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,92469,0x110101011201,[.raw 2 0x35ddd7d 13 0x13702013b013a0130012e0209]⟩,⟨2,28207,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,79430,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13b02012c02]⟩,⟨2,22527,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,81511,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13a02013302]⟩,⟨2,94422,0x1210010000111,[.raw 2 0x1df7fd5 25 0x13a022d381e33322f322b01261220121d0a1c081708117815]⟩,⟨2,43680,0x1001010112001,[.raw 2 0x1f775fd 6 0x13902012d02]⟩,⟨2,47595,0x1001020111001,[.raw 2 0x1f7f57d 12 0x1390201310130012c022408]⟩,⟨2,57327,0x1010010101120,[.raw 2 0x1df775f 25 0x1360135012d060a3b0f2f052b0a240221061d02190a0c1411]⟩,⟨2,91975,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,0x2702b,0x1001010100210,[.raw 2 0x1f777f7 13 0x13b013a0130012e0209013702]⟩,⟨2,17223,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,46387,0x101101010021,[.raw 2 0x375ddfd 25 0xa3b0f2f052b0a240221061d02190a0c141101360135012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5606.length) := [(13295,0,0),(26536,0,1),(27336,0,2),(24954,0,3),(27466,0,4),(25371,0,5),(29332,0,6),(26728,0,7),(28245,0,8),(28265,0,9),(26806,0,10),(28121,0,11),(27063,0,12),(0x162524,0,49),(0x15889c,0,52),(13559,1,1),(27768,1,2),(27660,1,3),(26264,1,4),(27779,1,5),(25698,1,6),(28794,1,7),(27377,1,8),(27337,1,9),(27374,1,10),(25775,1,11),(27585,1,12),(13465,2,2),(28042,2,3),(27280,2,4),(27521,2,5),(26440,2,6),(27070,2,7),(26672,2,8),(26606,2,9),(27261,2,10),(26945,2,11),(27149,2,12),(13655,3,3),(25676,3,4),(27085,3,5),(26096,3,6),(29052,3,7),(27598,3,8),(27650,3,9),(26773,3,10),(26051,3,11),(28155,3,12),(13602,4,4),(26117,4,5),(29046,4,6),(26734,4,7),(27910,4,8),(27870,4,9),(27665,4,10),(27931,4,11),(26119,4,12),(13118,5,5),(27353,5,6),(28281,5,7),(27632,5,8),(27674,5,9),(27346,5,10),(26770,5,11),(27180,5,12),(13753,6,6),(26204,6,7),(27337,6,8),(27297,6,9),(26826,6,10),(27425,6,11),(27495,6,12),(12939,7,7),(25630,7,8),(25680,7,9),(26427,7,10),(27961,7,11),(27457,7,12),(13161,8,8),(26343,8,9),(26929,8,10),(28039,8,11),(26911,8,12),(13206,9,9),(26919,9,10),(28015,9,11),(26965,9,12),(12768,10,10),(27647,10,11),(28696,10,12),(21357,10,24),(0x11b65f,10,47),(0x25efca,10,48),(0xdb459,10,50),(13190,11,11),(27078,11,12),(12690,12,12),(0x2c1787,12,49),(0x2655f,14,45),(62256,14,58),(0x35d2e,17,36),(21018,17,58),(25416,18,29),(63447,21,36),(0x2ab4d,22,36),(29520,22,52),(37352,22,54),(66522,22,58),(0x2138e,23,36),(6468,24,36),(0xcbd96,24,53),(0x2c71c,26,58),(0x2cb97,27,36),(89458,29,29),(11805,29,40),(0x4d89a,29,47),(41950,29,50),(0x19d9c,29,53),(0x56fab,29,55),(0x2b849,31,36),(0xb08c1,32,36),(0x5ce6e,32,59),(0x38015,33,36),(6616,33,40),(0x87a57,33,49),(0x930a4,35,49),(0x676ef,35,58),(0x1832ef,36,45),(0x3046c,36,48),(0x2548d4,36,55),(0x2cbe4,36,59),(15729,38,45),(2323,38,59),(22812,40,48),(99939,40,54),(18074,40,55),(99206,43,43),(0x86f12,43,55),(0xa4468,43,59),(39773,44,45),(0x51e2b,45,45),(0x5dbb3,45,47),(0x1e53a4,45,48),(0xa2eac,45,49),(0x59ed9,45,52),(0x1488da,45,54),(0x20606,45,58),(0x360ea,46,59),(0x86b9b,48,52),(0x65e80,48,58),(0x148bcf,48,59),(0xcac73,49,53),(0x13071e,49,59),(2958,50,50),(0x49486,50,58),(0xcb543,52,55),(0x6577c,52,59),(46385,54,58),(65512,54,59),(0x40730,55,56),(0x77666,56,58),(0xfba89,56,59),(0x616db,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(611,![28,15,-13,29,17,26,-13,-40,-31,-31,-10,19,0]),(802,![3,-33,31,-11,-38,40,4,-9,0,0,-9,18,-4]),(27,![29,-14,-6,16,-3,11,-6,17,0,0,40,-20,-35]),(816,![24,-28,-5,-10,26,21,-36,18,6,6,-20,-27,40]),(50,![38,-32,-14,-39,35,-18,40,-28,13,13,1,22,-10])]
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
theorem conclusion : AffineWireTree.Solves t5606 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5606

namespace W113Vega13.C00.N5607
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5607
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5607.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xd3a26ae32fcb699cb03,0x1001010200110,[.raw 2 0x1f77fd7 23 0x130020c04053b053605350a2402210220041c02120f11]⟩,⟨2,0x5d140a545ce6e14d690,0x1001010100120,[.raw 2 0x1f777df 21 0x130020c04053b053805340a240621021d02120f0f]⟩,⟨2,0x5c27f9d8ba6069fac00,0x110101011021,[.raw 2 0x35ddd7d 21 0x53b053805340a240621021d02120f0f0130020c04]⟩,⟨2,0x11173485c27cd49b824b,0x1001010200111,[.raw 2 0x1f77fd5 21 0x135020204053b053805340a240620021d02120f0f]⟩,⟨2,0x40abc699fa6230aa302,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xb222275cda20321b1ea,0x110101011201,[.raw 2 0x35ddd7d 8 0x137020130020c04]⟩,⟨2,0x645c36d0146d94f86a4,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b021e3b05351e3301290a160c150a0a3c0f]⟩,⟨2,0x182c6a1aae80f04cd08e,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b02053b05381435142d0128021d0c0e080d0a0c3713]⟩,⟨2,0x450cd2bb0d7d1be84ae,0x110101211001,[.raw 2 0x35ddd7d 23 0x53b053605350a2402210220041c02120f110130020c04]⟩,⟨2,0xb2f94d10893051beece,0x1001120111000,[.raw 2 0x1f5f57f 36 0x193b193901963823341933232b052801d22404212a1d041974180e0d02e81b013b020204]⟩,⟨2,0x82ffee074167ab2d07,0x1011010200110,[.raw 2 0x1d77fd7 16 0x130020c020a06013b0133012b020008]⟩,⟨2,0x3fd68209238604a18b3,0x1011010200111,[.raw 2 0x1d77fd5 21 0x53a0a22021d0218021604150f0d013b0133012b06]⟩,⟨2,0x70e72fde213e4eaa73a,0x110012000111,[.raw 2 0x35f7fd5 8 0x13b020204013302]⟩,⟨2,0x591e34252c6d0959bc6,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13a02013302]⟩,⟨2,0x23d883081a404d55990,0x1001010101020,[.raw 2 0x1f7777f 19 0x13802053a0a2402210220041d021914020f0f]⟩,⟨2,0x37719ddb5b3de2dbba,0x1210010000111,[.raw 2 0x1df7fd5 25 0x13a022d381e33322f322b01261220121d0a1c081708117815]⟩,⟨2,0xd55b4d2bf089f14cdd0,0x110101001120,[.raw 2 0x35ddf5f 29 0x12d02143a0a390a3814362d35142b0a24161d081a14190618040f5f19]⟩,⟨2,0xdcdd973c7b5f867f9fa,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,0xba6d14cc246dca6cd0,0x1211010000111,[.raw 2 0x1d77fd5 12 0x13a020904013b0133012b06]⟩,⟨2,0x113aeed87941c2f9c4b6,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013901310130022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5607.length) := [(0x4e976cabe6b1909000c,10,42),(0x9642e0d9fd4b59a9d26,13,29),(0x63694541003d5f1899e,13,49),(0x518480c61bdc8b050dc,14,29),(0xb27c282b06d28ec6c70,14,53),(0x3454cf968c1c8c0e92f4,14,56),(0x3927a113a5597ee8ffde,14,58),(0x2d02435c4f95a995b6c4,14,59),(0x838201e9ae837ffee82,16,49),(0x4124295f1863ebee7d2,17,29),(0xe9df045b3d146bf2dc4,17,51),(0x1ceda1c2665619af05ca,17,53),(0x14a305eb654d6144482,18,48),(0x5b3784294550b10f816,18,52),(0x18cf2795580e78479f86,18,58),(0x2746db2c14a59cfd9a64,19,49),(0x5eaabbd6560709bda04,20,50),(0xc8d3ae55bfb63ac1f4c,20,54),(0x4b27e21ca090aa13b74c,21,36),(0x6439e5441b4b2691f60,21,53),(0x1010a97711ed09c8ba8,22,24),(0xaaa948538fa542a0e30,22,34),(0x317349389ed930540744,22,36),(0x9096462cfcea9d50e46,22,43),(0x81f4fa2117e57139714,22,48),(0xf023432a007e15d4bc4,22,54),(0x9933cc986194230d2aa,22,58),(0x1a5c40f4b71037a94484,23,29),(0xb0ace9b098eabacbd70,24,29),(0xf8d1c4b3c0acb098d04,24,33),(0xb13b32df36fbea489e0c,24,36),(0x4afeb6a9bf362a75de0,24,43),(0x18d0b8a9e796aef798c4,24,50),(0x2cafa530f599e0838b4c,24,52),(0x52e52fbc31b15828d1d8,24,56),(0x7fb9d226e47181bb8f0,24,58),(0xcea74aa5bc63fcdd510,25,29),(0x1a43c8a49ee883d0f68,26,29),(0x22bd93ad0b63a8c5dd9c,26,56),(0x250f85c217204fb97fd2,26,58),(0x253fd7122d71641dd548,27,36),(0x1f01b4cb2fd2abbdf210,27,45),(0x77aca4e94ae876a97ce,29,31),(0x1cd6a52c1aa7326911bc,29,33),(0x30af4ab87efe47b69c73,29,47),(0xfc132ac45adf5278dad,29,49),(0x31b197980afd1ef7bd0c,29,56),(0x16bd8499463c591b562a,31,54),(0x905ef079b72704a0546,31,59),(0x859cafb0f4b646130f8,32,32),(0x158a3a60c5b88d9e7d0c,32,36),(0x3860e3e8b48179b5eea,32,53),(0x1a9bbeedbd47928febb2,33,49),(0xbd0f32049e0c9196408,33,56),(0x5ecdac7d3cc33328f8f0,33,58),(0x3707f7edb24d0182fc6,36,38),(0x1b3f26c8aad2902bd4b2,36,54),(0x46938bce89a6ed076398,36,55),(0x135c0cfd0f4c90a7651,38,45),(0x32a940e42fdf2262b60,39,49),(0x1f19fd30c75922ea2c,40,40),(0xdb49dc2f6cfae4458d,40,52),(0xccf2e41138505178f39,40,55),(0x63a45f92fa577f6db61,42,48),(0x675dd3e24e0716346fe8,43,43),(0xbf2277bb4e1eb0f113,43,52),(0x9075b5988e83fa0c74e6,45,45),(0x10b4139b2d97a9bd68c5,47,49),(0x19e4dc823d5c4fdebf39,48,51),(0x1b4267688e962237f19e,50,50),(0x27bda2b76615e91da836,50,56),(0x11676844be0d9343cca7,50,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t5607 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5607

namespace W113Vega13.C00.N5610
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5610
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5610.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x532583617d72ad67324b2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1b3f8404b50e233601446,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x13f2a405019ab4ed2be7e,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201370135012e020a08]⟩,⟨2,0xc54235584cd9501aa962,0x1001020111000,[.raw 2 0x1f7f57f 17 0x13b02053214240220041b0219020e0f0d]⟩,⟨2,0x29955f2840cde4bfc7288,0x1001010112000,[.raw 2 0x1f775ff 10 0x13b0201370135012d06]⟩,⟨2,0x1938756845c21d0ecdaf2,0x1001010200110,[.raw 2 0x1f77fd7 29 0x130020c04053c053a0a370532052d012832243c230421041d041c2d17]⟩,⟨2,0x46b8d76c2b1316ed33f6,0x1001010110021,[.raw 2 0x1f775fd 23 0xa3619350a2b0a24061d041a04190218040d2313012d02]⟩,⟨2,0x83c2b331f9e6f4c20e42,0x1001010112001,[.raw 2 0x1f775fd 6 0x13902012d02]⟩,⟨2,0x2e6877495739c21de6c0e,0x1001010211000,[.raw 2 0x1f77d7f 23 0x13b0205370f35052d052b0a240420021d0215020e0a13]⟩,⟨2,0x2fb618eb368b1a421cb12,0x120111100,[.raw 2 0x3fdf55f 14 0x13b01370130022408012c020c04]⟩,⟨2,0x38d574e84a8f9f2d57f0,0x1101112000,[.raw 2 0x3f5d5ff 8 0x13a020132020c04]⟩,⟨2,0x1719b6a0f6e0ffd107f40,0x110101211001,[.raw 2 0x35ddd7d 29 0x53c053a0a370532052d012832243c230421041d041c2d170130020c04]⟩,⟨2,0xf5ab2e22ca956a9e5b1c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x103c547aef5ae47794a86,0x110101011201,[.raw 2 0x35ddd7d 8 0x137020130020c04]⟩,⟨2,0x4e62eec71c04aef661d0,0x2010100110,[.raw 2 0x3ff77d7 10 0x13002013c0131012c06]⟩,⟨2,0x13c7356bd786a034aa182,0x1010200110,[.raw 2 0x3f77fd7 31 0x130024b3c19371931322d012a092801fa240390233221141d02de0c029317]⟩,⟨2,0x335f198bf26e0cf96e52,0x11010200110,[.raw 2 0x3d77fd7 16 0x130020a04013c0131012f022402230a]⟩,⟨2,0x3f6ea7ce821bb3ce0dbe4,0x1001010100021,[.raw 2 0x1f777fd 21 0x13502053b05310530052e052d0621021d020f0f11]⟩,⟨2,0x5e2ec2350d2ce28e2da8,0x1011010200011,[.raw 2 0x1d77ff5 12 0x135020a040137012e012b06]⟩,⟨2,0x16e13ec275698629fdb74,0x1002100111001,[.raw 2 0x1fdf57d 10 0x13c0201310130012c06]⟩,⟨2,0x71750f9e70511e9b144a,0x1001200111001,[.raw 2 0x1f7f57d 12 0x13c0201310130012c022408]⟩,⟨2,0x104968e1a91020e7db5a,0x1001100112001,[.raw 2 0x1f5f5fd 10 0x13c020136012f012d06]⟩,⟨2,0x1331793540db3177945c2,0x101101010021,[.raw 2 0x375ddfd 29 0xa3c0a310a300f2f052b0a240221061d02190a0c141501360135012d06]⟩,⟨2,0x80cf4f018d80027326ba,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0224020206]⟩,⟨2,0x11c81bf114fe11eb90578,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xf6c4aae64bacb164243a,0x110121000111,[.raw 2 0x35ddfd5 17 0x53214240220041b0219020e0f0d013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5610.length) := [(0x435af55e00eb45637c20,10,38),(0xd9ec7e8f16fa81b133158,13,45),(0x2c069ebf3ff5920ff1d4e,13,47),(0x2a662b6e9ef15ae48ff6c,13,49),(0x3ea82be6e3e7f7e603522,13,50),(0x1ac60554f838c048bc592,13,56),(0x6e32226c03b39b3a693f0,14,14),(0xbd611ba04a4fe69db70a,14,40),(0x255f480c9c3c98b467792,15,45),(0x9cba0a0f5e11ece0c735a,15,60),(0x511ba6f1641322cbca0a2,16,49),(0x2d9dff357b54dd0720544,16,50),(0x4d2a5b4b69e771761bba0,18,49),(0x37b69559c80ff691e9b28,19,43),(0x4e496e27662e0dbda97fe,19,49),(0x11a109ff6bd86f916be4e,22,54),(0x43e9bb233a193c0f2b5c,23,29),(0x22ce4a814d7239cae7cf4,24,29),(0x2fd449a0c505724461d18,24,32),(0x487216cf6265fe69ad234,24,45),(0x7e6a095d0a550cdee4a36,24,56),(0xb095e60aae094d883df8,24,58),(0x2a4624ac479538c339660,25,29),(0x9aea6933f346ed7b26b22,25,60),(0x5e937904ac841a4589b20,26,36),(0x25512018751b431a91b58,26,45),(0x84fe5b09f4105950691d6,26,53),(0x4fdecc695f197bbdfe8ba,26,56),(0x3cc422abfe2ed4dcaa7be,26,60),(0xb487627d8cf229ec18018,27,36),(0x225fac8bb6de151294cd4,27,53),(0x9eb2270ce0c23fe9dd3f0,28,36),(0x391b765e6dd2951ce6bc0,29,29),(0x521c2a199c2d19106fa28,29,47),(0x11a0946e449f1612b1ee8,29,58),(0x33a954abde67cc590f03e,29,59),(0x903f7960bdc2c040034f0,31,36),(0x731b6ed087b63e3dd0ade,31,45),(0x103e5f863c4a8a6ab7732,31,50),(0x2df2ad7b399b201f52f78,32,32),(0x24717d456dac6aa0116c,32,40),(0x31c6fa5325a336947088,32,42),(0x69d0a318448e1eb5fc548,33,36),(0x58adce69d58ec0eb8503a,33,49),(0x3acbec6cef0947bd5f66,33,56),(0x158a3de9be675cee8c8f6,36,38),(0x1a1e2ce32ffbbad077bba,36,39),(0x1db1bdc0aac75587dd62a,36,42),(0x1cd7c22c34849701afeb8,38,53),(0x12559f0a84026ec9ba02a,38,58),(0xa81d5af68356029c2cbc,38,60),(0x1be70183cefdf5fe9d08c,39,48),(0xe73e236e91393769abb3,39,49),(0x9511e2391f0d5f2ec946,39,54),(0x2b395b004794443ee2c,40,40),(0x457b5abf1a202531c655,40,44),(0x14e74483456b50d6047e,40,47),(0x462629f1aca157f95475,40,48),(0x769a0d30720aa30b5f72,40,54),(0x1834a45a36bea7a6d1ad6,40,55),(0x5675b660c42551bdd93b,41,58),(0x14b27ff8a753d5a533b8e,41,59),(0xbb4f21fa3c268a5fd089,41,60),(0x13c07c601d43196f6687f,42,48),(0x3a859168b3200d339317,42,58),(0xb3b4c78e59f9e15e40b35,43,43)]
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
theorem conclusion : AffineWireTree.Solves t5610 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5610

namespace W113Vega13.C00.N5612
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5612
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5612.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3a1ab,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,40398,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,25567,0x110100211100,[.raw 2 0x35dfd5f 12 0x12b020a0401370135012e06]⟩,⟨2,0x2281b,0x1001020111000,[.raw 2 0x1f7f57f 27 0x13b02373c37373732032a01dc240821081f341b1e19080f028415]⟩,⟨2,0x1b690,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,26534,0x110101011201,[.raw 2 0x35ddd7d 10 0x13702013d013c013506]⟩,⟨2,0x19467,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13302013c0137013506]⟩,⟨2,0x1b976,0x1001010100210,[.raw 2 0x1f777f7 10 0x13d013c013506013702]⟩,⟨2,62130,0x110101002111,[.raw 2 0x35ddfd5 10 0x1370135012d06013b02]⟩,⟨2,59602,0x101101010021,[.raw 2 0x375ddfd 25 0xa3d0f2f052b0a240221061d02190a0c141101360135012d06]⟩,⟨2,77622,0x1010010101120,[.raw 2 0x1df775f 25 0x1360135012d060a3d0f2f052b0a240221061d02190a0c1411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5612.length) := [(20452,0,0),(41345,0,1),(41630,0,2),(41372,0,3),(40956,0,4),(41137,0,5),(40649,0,6),(41160,0,7),(41059,0,8),(41028,0,9),(41286,0,10),(41106,0,11),(40908,0,12),(0x3703a,0,49),(20470,1,1),(40649,1,2),(40593,1,3),(41359,1,4),(41414,1,5),(41432,1,6),(41105,1,7),(41118,1,8),(41297,1,9),(40849,1,10),(40973,1,11),(41011,1,12),(20027,2,2),(40562,2,3),(41514,2,4),(41225,2,5),(42077,2,6),(41090,2,7),(41183,2,8),(41370,2,9),(40808,2,10),(41148,2,11),(41492,2,12),(20162,3,3),(41590,3,4),(41793,3,5),(41201,3,6),(40958,3,7),(41390,3,8),(41387,3,9),(40734,3,10),(40882,3,11),(40444,3,12),(20467,4,4),(40873,4,5),(40921,4,6),(41154,4,7),(41076,4,8),(41009,4,9),(41326,4,10),(41230,4,11),(41308,4,12),(20184,5,5),(41556,5,6),(41149,5,7),(40987,5,8),(40900,5,9),(41429,5,10),(41531,5,11),(42029,5,12),(19974,6,6),(41173,6,7),(41116,6,8),(41047,6,9),(41243,6,10),(40827,6,11),(40197,6,12),(20537,7,7),(41179,7,8),(41132,7,9),(41074,7,10),(41112,7,11),(41012,7,12),(20574,8,8),(41089,8,9),(41249,8,10),(41239,8,11),(41277,8,12),(20509,9,9),(41240,9,10),(41180,9,11),(41212,9,12),(20475,10,10),(41030,10,11),(40856,10,12),(0x65ccf,10,47),(20477,11,11),(40614,11,12),(19886,12,12),(0x18e44f,12,49),(0x146e6b,12,50),(0x16afc9,12,55),(0x3a429e,12,59),(0x2db545,12,61),(0x3a09c,14,45),(0x979d3,18,36),(48259,18,49),(0x3c65c,18,59),(0x55fc9,22,36),(0x1abe6,22,48),(25370,23,36),(0x41aaf,24,45),(0x9fa00,24,53),(2917,25,40),(0x18974,29,29),(0x4bbb5,29,47),(0x74693,29,49),(12026,29,50),(79277,29,56),(0x4e30c,29,57),(0x1e3b8,29,58),(0x27d44,29,59),(0x30ce7,30,36),(0x4d4e2,31,36),(0xf8fa8,32,36),(58351,32,43),(0x3d0f7,32,59),(0xabc06,32,61),(0x9fb98,33,36),(10377,33,40),(0x3b626,33,50),(0x69af5,34,55),(0x1694c0,34,61),(0xd34b8,35,50),(0x1ba295,35,61),(34159,36,40),(0x7e467,36,43),(0x541f3,36,49),(0x117522,36,56),(0x79846,36,57),(0x79866,36,58),(90853,37,55),(6773,40,43),(44980,40,48),(55173,40,54),(50885,40,55),(23874,42,61),(78499,43,43),(12570,43,50),(0x235f1,43,55),(0x62257,43,58),(0x27f61,43,61),(0xb9e3b,45,48),(0x3eaab,45,54),(0xfac8d,45,55),(0x4e837,45,60),(0x51e56,46,61),(0x2ec7b,48,61),(0x35827,49,53),(0x55876,49,56),(42321,49,57),(0xcc778,50,53),(0x11d795,50,54),(0x30bfd,50,60),(17013,52,58),(0x1e90c,54,56),(0x14ea7b,54,58),(0x548da,55,56),(76725,56,61),(0x5a7d1,58,59),(0xdcdb8,59,59),(0xa9590,59,61),(0x9258d,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(78105,![3,1,-1,3,1,3,-1,-4,-3,-3,0,2,0]),(96296,![1,2,-1,-1,4,-3,-3,0,0,0,0,0,1]),(797,![7,3,-11,19,-5,-28,29,2,-4,-4,8,16,40]),(799,![19,-24,-40,-31,20,13,30,-6,9,9,-16,-2,-3])]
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
theorem conclusion : AffineWireTree.Solves t5612 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5612

namespace W113Vega13.C00.N5613
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5613
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5613.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3fb4d054c9ad82a797e,0x110101011021,[.raw 2 0x35ddd7d 21 0x53d053805340a240621021d02120f0f0130020c04]⟩,⟨2,0x4f63e75705f2e2f01ee,0x1001010100120,[.raw 2 0x1f777df 21 0x130020c04053d053805340a240621021d02120f0f]⟩,⟨2,0x62e9bbba55d2bb4c3d0,0x1001020111000,[.raw 2 0x1f7f57f 29 0x13b02373d373c3737032a01dc240821081f341b161a0819080f028417]⟩,⟨2,0x44fe09dc585ec642d6c,0x1001010200110,[.raw 2 0x1f77fd7 23 0x130020c04053d053605350a2402210220041c02120f11]⟩,⟨2,0x6cf0afdab597f00fed2,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b02053d05381435142d0128021d0c0e080d0a0c3713]⟩,⟨2,0x201ca35cdbd1f83f58a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x371371138ee5ba227c8,0x110101211000,[.raw 2 0x35ddd7f 21 0x53d053805340a240620021d02120f0f0135020204]⟩,⟨2,0x129bc2cfe9aad562580,0x1010200110,[.raw 2 0x3f77fd7 21 0x13002053d05360a240220021d021604120a0c0a11]⟩,⟨2,0x2e817a1b86ceb38f722,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b021e3d05351e3301290a160c150a0a3c0f]⟩,⟨2,0x103634edf3fc32bdaf4,0x1102111000,[.raw 2 0x3f5f57f 12 0x13a02013c01370135020c08]⟩,⟨2,0x6728ef44b4c47637ce,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13302013c0137013506]⟩,⟨2,0x35eb868f8d493d42dae,0x110101002111,[.raw 2 0x35ddfd5 10 0x1370135012d06013b02]⟩,⟨2,0x63ea2fc6f971cc6cd6,0x11010200111,[.raw 2 0x3d77fd5 18 0x13701350130020a08013d0133012b020c08]⟩,⟨2,0x13c2280bcc050c0999c,0x1011010200110,[.raw 2 0x1d77fd7 18 0x130020c020a06013d013701350133012b0a]⟩,⟨2,0x1f4d18de6e804bcae70,0x1011010200111,[.raw 2 0x1d77fd5 14 0x135020a020206013d0133012b06]⟩,⟨2,0xa4a936a4e42ec73ea2,0x1101112000,[.raw 2 0x3f5d5ff 8 0x13a020132020c04]⟩,⟨2,0xfa5971124370f01b4a,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020a3619350a2b0a24061d041a04190218040d2313]⟩,⟨2,0x6ebe8578803195b3e08,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0224020206]⟩,⟨2,0x168e08416c44dff75f6,0x110012000111,[.raw 2 0x35f7fd5 10 0x13c0137013506013302]⟩,⟨2,0x3051a3d4e7d2eb6a0ee,0x110121000111,[.raw 2 0x35ddfd5 29 0x373d373c3737032a01dc240821081f341b161a0819080f028417013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5613.length) := [(0x140413323884e5557364,12,26),(0x542b01133738ce75728,13,29),(0x4b1131db65adf815f84,13,45),(0xe1687731b1470451744,13,49),(0x9a92bae9de6d6c41160,13,50),(0x2f949a94881ca56c78c,14,29),(0xf08d83335e0a7780236,14,45),(0x84ec87d6450fad634c6,14,47),(0x11e8784acf98052bcada,14,53),(0xfa1e2cdb2dc1e0fdfc,14,56),(0x7b71e26bdfde9edda70,14,61),(0x2b04e5f7b69aaea0cc8,15,45),(0xfd04b2edbd97938a44,16,45),(0x66e9c2270e9d3c87254,16,49),(0xcfc7cb77ac47956b80a,16,55),(0x1a7fc68c3c4d7748920,17,43),(0x4e303b2a444549fbfd4,17,53),(0x3cfff5abd07775a00be,18,49),(0x4ecbf9dadf94b07ff30,18,59),(0x954e1a8dff8569eb44,18,60),(0xa2bf97941da8df1ed32,19,49),(0x6287c221c747cd866be,20,45),(0x4d1d2298ae9343187ae,21,53),(0x30cf2a75f18c5c09d22c,22,36),(0x6c62affd10e3017849e,22,48),(0x11145903b34678b643da,22,54),(0x31fe7aa8148e2ffc5ce,22,61),(0x9496776ff0359f67234,23,29),(0x1ad40a4ba8d4c4ef3e3c,24,36),(0xe5c9d5474b9cdcad5a2,24,52),(0x49b9e6163a87dd4f0de,24,54),(0x13e66313df2bb90711da,24,56),(0x888da0886e7f4d60746,24,61),(0x206cd516ed575cc10dc,25,29),(0x19e54bd0268a37dc4f4,26,29),(0x39c9947034e9c3ef68e,26,43),(0x1bc4c3eb71323d4377ca,26,53),(0x3a6e6f58305213ecbe8,26,56),(0x18f1d6d02a70b5d22fb0,27,36),(0x8132b5e16c3e3f11154,27,45),(0x2629cda58d106f40b9e,27,61),(0x4772f529ffc06265774,29,33),(0xde1bf4acbf30d707bc6,29,47),(0xea34a77fef7639bfe6,29,51),(0x12ade0a2122291aa2a22,29,56),(0x568d119158201282e9a,29,58),(0x7f8fde8df4cb6dc4c76,29,59),(0xf55974110250960c04,31,36),(0xbb718b95fbe2945b7e,31,49),(0x244ab5a883c97aa278,32,36),(0x4a33a281fbc7181d04,32,42),(0x44513992cbcc5d0d622,32,53),(0xb51281761abae389a80,32,58),(0x371204c981fe64cd126,33,45),(0x10748a136722176ff79e,33,49),(0xd48cb03d899ae21ca6a,33,50),(0x2b36a326a8d7a6c824c,36,38),(0xe3c247b98b96803ff3,38,53),(0x5c8f2cda3130245028,39,49),(0x5508c069ed70d6a1b,40,40),(0x321a5279eccdc98c707,40,55),(0x1461c1da9d9119fe6e,40,58),(0xaf17ffd0b9769b9a84,40,61),(0xcc7387b31b70b5bf8,42,42),(0x4c3679e77d390543ae,42,45),(0xc000080bee2052c654,42,48),(0xb9b7375d35ab76585a,42,58),(0x22432be28c9b6ef665c1,43,43),(0x8abc96d9b9baa28cec8,45,60),(0xa1c3eae01da560c3a51,50,50),(0x15485c2e52a5dd94f9bd,50,56),(0x1de812d6180673913a40,59,59)]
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
theorem conclusion : AffineWireTree.Solves t5613 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5613

namespace W113Vega13.C00.N5615
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5615
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5615.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x18faa7703e9c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3d772598cca,0x1001010100210,[.raw 2 0x1f777f7 8 0x130020c04013702]⟩,⟨2,0x23f69550d90,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13302013b0136012f06]⟩,⟨2,0xc992a94d9a6,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x28bf70be5e,0x1110010002111,[.raw 2 0x15f7fd5 8 0x132020c04013a02]⟩,⟨2,0x6618a48e884,0x1001010111200,[.raw 2 0x1f7757f 10 0x1390131013006013b02]⟩,⟨2,0x1446ad66f96,0x1001210111000,[.raw 2 0x1f7757f 32 0x193a19390196381e341e2b052801e6240221241d02196c18160d02e319013b02]⟩,⟨2,0x524c0959f0a,0x110101011102,[.raw 2 0x35ddd5f 6 0x13702013502]⟩,⟨2,0x29e49c84d62,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13901310130022408012c02]⟩,⟨2,0xf6a60c49e00,0x1010120101100,[.raw 2 0x1ddf75f 21 0x13c0205360f2f052b0221021d02190218020d0f11]⟩,⟨2,0x113ec56ada80,0x1001010100012,[.raw 2 0x1f777f7 6 0x13502013702]⟩,⟨2,0x2066ed4a762,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013901310130022408]⟩,⟨2,0x14e81fddec0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x8c9ae4472a4,0x110201000111,[.raw 2 0x35fdfd5 32 0x13b02193a19390196381e341e2b052801e6240221241d02196c18160d02e319]⟩,⟨2,0x1c6c6adae46,0x110121000110,[.raw 2 0x35ddfd7 27 0xf3c053b05360f311430142f052d1e240220041d040d1917013902]⟩,⟨2,0x134d52689ca,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020a3619350a2b0a24061d041a04190218040d2313]⟩,⟨2,0x1f172ae1562,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5615.length) := [(0x4d635836fd18,0,50),(0x1389e4459260,9,14),(0xe2fd46ade18,13,49),(0x3e5aa87aaee,13,50),(0x41606f0ee3c,14,14),(0x18e496833ff0,14,24),(0xfce0d4fafe0,14,29),(0x25bb17578f8a,14,45),(0x13bd4e958700,14,53),(0x29a68f8e50ee,14,56),(0x3e16def1206,18,47),(0x17566c5728c4,18,48),(0x3ce2e1a61430,18,49),(0x587a6b71c80,22,29),(0x2587c49c227a,22,43),(0x2f2489030494,22,47),(0xcac95bb43d0,22,53),(0x19f483ca9e96,22,60),(0x20c5654659f6,24,34),(0xec49f6c6a98,24,35),(0x3740f1ecf95,24,43),(0x1d5818aede49,24,45),(0x4bdbec9b8fd9,24,52),(0x3d3e66ef501,24,56),(0x3c374b818774,24,60),(0x114cdba1fd0e,25,56),(0x182467c68c7c,29,33),(0x51f0e00a726,29,48),(0x5090d893d00,29,49),(0x24fe92e4692e,29,50),(0x7b57de61d08,29,54),(0x40a78e9d5c8,29,55),(0xf6f099ea98a,29,57),(0x2fa6841074e4,29,58),(0x6e51f0bf32,33,40),(0x21f7f3c887c0,33,49),(0x191eabb33868,33,50),(0x2bb42c4a51f8,33,56),(0x17ca14600a40,33,60),(0x65d95aebce38,35,57),(0x579bec54cf10,36,50),(0x7055e91df812,36,55),(0x7f25d78f06ac,36,58),(0xb0e0406ab9,40,55),(0xc59f872589,40,57),(0x7d133fd05834,43,43),(0x44be0ce92a55,43,48),(0x9a7061e216f9,43,51),(0x92afb644989d,43,53),(0x39d8a8081e1a,43,58),(0x55f12431f176,43,59),(0x1f013f7b9e27,43,60),(0x678855f2fdb0,45,48),(0x38450208442a,45,49),(0x6776340d824,47,49),(0xeca09683e22,47,55),(0x5d7b2c2c20db,47,58),(0x1f8a42f71c50,48,59),(0xfe752b1d228,49,49),(0x98b8a7534cda,49,50),(0x139b21fcb66d,49,56),(0x5735ca19dcdf,50,50),(0x5f2355e95250,50,53),(0x409acbbe66ca,50,54),(0x48b38cf0e799,50,59),(0x3e9d8763160a,52,58),(0x21c8ca67592b,53,53),(0x5063cc0a22a3,54,56),(0x1ffbb3318ec1,55,56),(0x197cf4e4942e,56,57),(0xb165538be6f,56,58),(0xb66fa5d2ea9e,58,60),(0xeffc658d976,59,59),(0xc8cbbcce1f98,59,60),(0x2b05e568ee10,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t5615 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5615

namespace W113Vega13.C00.N5616
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5616
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5616.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x4c1d02805543861e62f10,0x1001010111002,[.raw 2 0x1f7757f 6 0x13902013b02]⟩,⟨2,0x1d8fb06d3bc33462408c0,0x1001010111020,[.raw 2 0x1f7757f 21 0xf380536052b0221021d02190218020d0f11013b02]⟩,⟨2,0x41277fb30403bfcfdade,0x1001010111200,[.raw 2 0x1f7757f 10 0x1390131013006013b02]⟩,⟨2,0x1acdf8c6c8e405e71e0374,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x13744cb648a23625931ba8,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013b0139012e020a08]⟩,⟨2,0x24bf45b0a816b9d2a9270,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x115de9dccd1c3195390356,0x1001010100120,[.raw 2 0x1f777df 16 0x130020c04013c013801370224020a0a]⟩,⟨2,0x559bc3373ac0ae4c5a122,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13302013b0136012f06]⟩,⟨2,0x106549fb789bd8bac7b1e2,0x1102111000,[.raw 2 0x3f5f57f 12 0x13a02013b0136012f020c08]⟩,⟨2,0x611627bcea6554e339f92,0x1001120111000,[.raw 2 0x1f5f57f 33 0x193c7d3828340f2b052801be2406211c1d06195e18060d02a217013b0136012f06]⟩,⟨2,0x532775060cca0e0e20e16,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,0x793a00f30a1895df857d4,0x1110010002111,[.raw 2 0x15f7fd5 8 0x132020c04013a02]⟩,⟨2,0x18590e5190ceac8d08dfe4,0x1001010101120,[.raw 2 0x1f7775f 12 0x138020204013c0224020a06]⟩,⟨2,0x180db1871164e5ad89960,0x110101011021,[.raw 2 0x35ddd7d 16 0x13c013801370224020a0a0130020c04]⟩,⟨2,0x111f9408cd0906aa0b154,0x110101011201,[.raw 2 0x35ddd7d 8 0x137020130020c04]⟩,⟨2,0x3b0a695d258cde5f5cf3e,0x110012000111,[.raw 2 0x35f7fd5 10 0x13b0136012f06013302]⟩,⟨2,0x6afb6df04689596426b2c,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13901310130022408012c02]⟩,⟨2,0xceb3814faa9d63dedf9f2,0x111001020011,[.raw 2 0x357dff5 14 0x13c020a04013901310130022408]⟩,⟨2,0x6ab62be096482c4e39fd6,0x1101001020011,[.raw 2 0x177dff5 14 0x13c020c04013701340130022408]⟩,⟨2,0x59edef1949424920a2928,0x110101011102,[.raw 2 0x35ddd5f 6 0x13702013502]⟩,⟨2,0x141f257005eb755f66a38,0x110101010021,[.raw 2 0x35dddfd 12 0x13c0224020a060138020204]⟩,⟨2,0xda6a56a61c8cc3c04abcc,0x110201000111,[.raw 2 0x35fdfd5 29 0x13b02193c7d3828340f2b052801be2406211c1d06195e18060d02a217]⟩,⟨2,0xfcc4d2585a5273ab6aa0,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013902]⟩,⟨2,0x4a10f51aa02a763a5d3dc,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020a3c0a3619350a24061d041a04190218040f2313]⟩,⟨2,0x265a5bccd3cdedb0de66e,0x110101000211,[.raw 2 0x35ddff5 10 0x13b0201390131013006]⟩,⟨2,0x4aa20c401cd2d0d723034,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013901310130022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5616.length) := [(0xb0bfc5cfc718bb8403ba8,13,29),(0x9a55837450dd0fc85116,13,49),(0x12119c5e3c536316be56be,13,50),(0xfc5d7fa24c20e188920c,14,40),(0x8d59a2415fe29918cd0d2,14,50),(0xb71ef9294b115163586d8,15,49),(0x4567a8a426041429ac27c,16,49),(0x28dfb11aee9d33efaf2bf6,16,55),(0x11ef208220f143d059a05a,17,53),(0x1c201a1194e37e31476848,17,56),(0x21604af4a89ffd962458cc,18,43),(0x31e4da09d68648103ef300,18,54),(0x3445fcf16e4abb9e75d3ae,19,49),(0xd27c54eba467c0c10e646,20,54),(0x8a0f821c34c437296748,20,58),(0x2f03dc3b86e426ddb0ced0,22,32),(0x10f3cf0772debcc1e12710,22,36),(0xd375a388387d9bb43b120,22,48),(0x31b748e79a49bd327fa5d4,22,53),(0x1451f701d60a2f54b093f8,22,54),(0x166672453ff8f302c6eb04,23,36),(0x181113aeaeae11e1cd48,23,40),(0x2a6e8379b35f66d89ab6d0,24,32),(0x518c132eaf6b5523468e14,24,36),(0x357c56576892b5acb56e4,24,40),(0x21fe39513829e0ad52ca8e,24,46),(0x23c98251b46b66dbab2318,24,53),(0x21d44ea5fef1222549b87c,24,54),(0x1d8fb8e199c91b7f772ec4,24,56),(0x15b9f6ca6aee2faf164004,25,29),(0x3b5acc606e40674d5ee75c,26,36),(0x5dd4554a8bcbfe438d0ee4,26,53),(0x3d6e5497a4d74eb6d50a7a,26,56),(0x543950b45d76eb5e0ab2d8,27,36),(0x25ede2cfdf23f2cf277064,28,36),(0x48561419e2082688f20228,28,53),(0x9a1853fe54ec38dd6b4c0,29,29),(0xa5738eede73d1515181c,29,40),(0x2a8c04baf055ec362fa6,29,46),(0x20b3284cbe7e49ed04e09a,29,60),(0x90dcdda8c45b21a3cfa,31,40),(0xb150fdfb549925a7445fa,31,49),(0x16da7d16a3fd115ef43798,31,50),(0x16e90b5a5416ef52f96304,32,43),(0x21858f305a126b4d2b3424,32,48),(0x12837e6c170577465c5f08,32,56),(0x4ea70b691c4473a456f832,32,58),(0x8a7769d6c1c82b94729e,33,40),(0x46d90c47cadcedac20161e,33,49),(0x24dabea5beefab96dc7f68,33,50),(0x458954541d2642bca88b8,36,40),(0x3f4509cf4e94d0aa70714e,36,55),(0x2fb1cbbe610cc5342c92a,38,53),(0xebbe8f9d3bb7d3e37062,39,54),(0xff2ae323f13d828728ef,39,58),(0x6225a71c73041bb2c55ef,40,54),(0x4e192daef56dd0d9caac5,40,55),(0x935c3e791d87e80f5e328,40,58),(0x3b4ab797f5b6d9ba539f1,40,60),(0x214ba2d2c704175941460,41,49),(0x56ed9acf0e68fdae7cfe8,42,48),(0x45bcaff62ae466f763293,42,59),(0xc8c8cdd215e1b2950da99b,43,43),(0x1732f06f10d7eb4efe8bc2,46,58),(0x259748c45f1f42764dee6d,49,50),(0x133200a5653206f1a2a457,50,50)]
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
theorem conclusion : AffineWireTree.Solves t5616 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5616

namespace W113Vega13.C00.N5619
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5619
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5619.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1fd3a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,39340,0x110101011120,[.raw 2 0x35ddd5f 17 0x537052d042102200218020d0a0d013502]⟩,⟨2,76258,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩,⟨2,11767,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013702]⟩,⟨2,56421,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,93743,0x1001020111100,[.raw 2 0x1f7f55f 12 0x1390133013206012c022404]⟩,⟨2,0x236fa,0x1001010110200,[.raw 2 0x1f775ff 8 0x13902012d020004]⟩,⟨2,49793,0x110020001111,[.raw 2 0x35fff55 12 0x1320201390133012c022408]⟩,⟨2,8392,0x1001010100020,[.raw 2 0x1f777ff 20 0x13702012a01290128012701265a21141a01af0f]⟩,⟨2,85630,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,3120,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13302013202]⟩,⟨2,68346,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13901330132022408012c02]⟩,⟨2,45862,0x1011011200011,[.raw 2 0x1d75ff5 10 0x135020a020606012b02]⟩,⟨2,49606,0x110201001110,[.raw 2 0x35fdf57 14 0x12d0201390138012f022402000a]⟩,⟨2,63978,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,38045,0x1010200110,[.raw 2 0x3f77fd7 27 0x130020538052d01281e24282306210220021d0212320c14002317]⟩,⟨2,34193,0x1010200111,[.raw 2 0x3f77fd5 29 0x130020004053819371931052d01281e24282306210220021d02122317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5619.length) := [(22507,0,0),(44995,0,1),(44874,0,2),(44956,0,3),(44814,0,4),(44658,0,5),(44917,0,6),(45128,0,7),(44866,0,8),(45183,0,9),(45075,0,10),(45022,0,11),(0x121c40,0,12),(0x912069,0,36),(74370,0,40),(0xeb71b,0,43),(0x304c54,0,50),(0x76f61,0,53),(0xa1c67,0,55),(26190,0,57),(21834,1,1),(45343,1,2),(44741,1,3),(43743,1,4),(45405,1,5),(45652,1,6),(46153,1,7),(45724,1,8),(45207,1,9),(45766,1,10),(44369,1,11),(44241,1,12),(22322,2,2),(44906,2,3),(45980,2,4),(45196,2,5),(44877,2,6),(44592,2,7),(44549,2,8),(44080,2,9),(44591,2,10),(44650,2,11),(44348,2,12),(0x2339cc,2,36),(38549,2,50),(22482,3,3),(44863,3,4),(44824,3,5),(45006,3,6),(45166,3,7),(45122,3,8),(45050,3,9),(45109,3,10),(44959,3,11),(44950,3,12),(21618,4,4),(45833,4,5),(45432,4,6),(45246,4,7),(46191,4,8),(45440,4,9),(45335,4,10),(44723,4,11),(44460,4,12),(0x1ecfdb,4,56),(23093,5,5),(44960,5,6),(43610,5,7),(44838,5,8),(43716,5,9),(44189,5,10),(44599,5,11),(43854,5,12),(22300,6,6),(44061,6,7),(44621,6,8),(44791,6,9),(44402,6,10),(45189,6,11),(45205,6,12),(22250,7,7),(44099,7,8),(45648,7,9),(44579,7,10),(45926,7,11),(46662,7,12),(22198,8,8),(44335,8,9),(44376,8,10),(45108,8,11),(44953,8,12),(22712,9,9),(45245,9,10),(45284,9,11),(45822,9,12),(22316,10,10),(45475,10,11),(45935,10,12),(22353,11,11),(44966,11,12),(22753,12,12),(0x8facd,12,50),(58537,13,56),(21611,14,22),(52246,14,45),(0x1d8d2,14,50),(0x1f846,14,51),(92854,14,55),(0x36c22,18,57),(0x268b2,21,36),(46273,21,55),(11714,22,42),(40968,22,43),(0x2d054,22,50),(0x4162f,22,55),(0x3ce0d,23,56),(11664,24,32),(0x34230,24,36),(7544,24,40),(0x2e9fa,24,50),(0xc2101,24,55),(89830,24,56),(653,29,40),(0x652c7,29,47),(0x35f47,29,51),(0x37aea,29,53),(47155,29,55),(26212,31,56),(0x3aa62,32,45),(0x4940c,32,56),(12989,33,40),(0x87519,33,55),(0x37429,33,56),(0x299838,36,45),(0x1346a9,36,48),(0xa569b,36,51),(0x46623,36,54),(0x5f13d,36,56),(24270,40,51),(3408,40,56),(39177,42,45),(0xecc05,43,43),(0x461a3,43,49),(0x45451,43,51),(0x646d6,43,54),(0x2d9f2,43,56),(0x2aacd,45,48),(0x10471e,45,50),(0x3a350,45,57),(0x640eb,47,54),(0x23556,47,56),(0x5375b,49,49),(0x270ef,50,50),(37431,50,53),(0x7a40f,51,57),(0x1524e0,53,57),(73849,54,55),(0x7aeea,54,56),(0x295ed,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(14915,![0,4,-1,1,4,-2,-2,-3,-3,-1,-2,2,2]),(560,![0,40,-15,5,40,-15,-20,-33,-28,-12,-24,15,19]),(290,![2,-10,-34,-2,40,-10,15,30,-12,-22,14,-19,-25]),(810,![8,-1,-16,4,-8,-40,-6,30,-8,29,15,13,35]),(3048,![3,-1,4,0,2,-2,0,0,3,-4,1,-1,4])]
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
theorem conclusion : AffineWireTree.Solves t5619 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5619

namespace W113Vega13.C00.N5620
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5620
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5620.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x208d1,0x200100111100,[.raw 2 0x3fdf55f 20 0x12b024b3919373235032802273c0e320d02930f]⟩,⟨2,0x2a8c2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,88140,0x1001010100120,[.raw 2 0x1f777df 27 0x130020c04143905370a340a2b0a240a21021d02190217040d2315]⟩,⟨2,0x26626,0x110101011120,[.raw 2 0x35ddd5f 17 0x537052d042102200218020d0a0d013502]⟩,⟨2,37843,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013702]⟩,⟨2,42067,0x1001010200110,[.raw 2 0x1f77fd7 27 0x130020c040a3905361435052b012806210c20021d021914002315]⟩,⟨2,67369,0x1001010110120,[.raw 2 0x1f775df 29 0xa370a360a310f300a2b0a24061d041a04190218040e0a0c1919013902]⟩,⟨2,63919,0x110101011021,[.raw 2 0x35ddd7d 27 0x143905370a340a2b0a240a21021d02190217040d23150130020c04]⟩,⟨2,58259,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,41428,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,75927,0x1211011000011,[.raw 2 0x1d75ff5 20 0x4b3919373235032802273c0e320d02930f012b02]⟩,⟨2,60221,0x1011011200011,[.raw 2 0x1d75ff5 24 0x643919373234192e0329022814190a165015029313012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5620.length) := [(2392,0,0),(4817,0,1),(4785,0,2),(4755,0,3),(4713,0,4),(4794,0,5),(4760,0,6),(4747,0,7),(4749,0,8),(4732,0,9),(4766,0,10),(4770,0,11),(4772,0,12),(0x41b9b,0,18),(0x10b544,0,36),(13679,0,40),(0x15e600,0,43),(0x5b3a5,0,47),(0x37539,0,50),(83210,0,53),(0x287ea0,0,54),(0x30aaec,0,55),(2456,1,1),(4876,1,2),(4825,1,3),(4687,1,4),(4638,1,5),(4770,1,6),(4814,1,7),(4731,1,8),(4666,1,9),(4833,1,10),(4818,1,11),(4798,1,12),(2390,2,2),(5021,2,3),(4705,2,4),(4293,2,5),(4770,2,6),(5334,2,7),(4765,2,8),(4786,2,9),(5033,2,10),(4684,2,11),(4844,2,12),(0x5c5945,2,36),(0x3734db,2,57),(2314,3,3),(4666,3,4),(4948,3,5),(4717,3,6),(4529,3,7),(4682,3,8),(4775,3,9),(4592,3,10),(4851,3,11),(4839,3,12),(2464,4,4),(4990,4,5),(4791,4,6),(4509,4,7),(4830,4,8),(4817,4,9),(4658,4,10),(4751,4,11),(4649,4,12),(2277,5,5),(4908,5,6),(5123,5,7),(4923,5,8),(4848,5,9),(5033,5,10),(4624,5,11),(4593,5,12),(2378,6,6),(4646,6,7),(4779,6,8),(4754,6,9),(4699,6,10),(4754,6,11),(4742,6,12),(2131,7,7),(4600,7,8),(4729,7,9),(4411,7,10),(5046,7,11),(5030,7,12),(2393,8,8),(4804,8,9),(4684,8,10),(4764,8,11),(4728,8,12),(2393,9,9),(4763,9,10),(4787,9,11),(4795,9,12),(2278,10,10),(4869,10,11),(4845,10,12),(2341,11,11),(4790,11,12),(2435,12,12),(0x12b9ea,12,54),(0x1b1f1,13,24),(67541,14,14),(0x32b58,14,22),(43386,14,33),(14724,14,50),(38434,16,24),(0x35b8a,18,24),(0x6b87f,21,36),(0x26a36,23,29),(0x3443b,24,29),(37534,24,32),(74511,24,33),(49339,24,37),(23125,24,38),(4933,24,39),(43766,24,43),(22367,24,49),(0xa6b57,24,50),(0x78c06,24,57),(39479,25,56),(0x18d1c,29,29),(47276,29,33),(0x136961,29,47),(0x69ea2,29,49),(0x64267,29,54),(0x12c6f6,29,57),(0x74082,32,36),(76783,32,56),(92829,32,57),(0x4e2e6,33,36),(24784,33,40),(0x1b96c,33,43),(0x5c2c8,33,49),(0x47429,33,56),(0x39de6,36,36),(0x18f628,36,48),(0x53aad,36,54),(0x117b42,36,56),(0x31dc4,36,57),(7350,40,51),(0x8c908,43,43),(0xac745,43,49),(0x81f09,43,51),(0xeaf2e,43,54),(0x1a67a,43,56),(59051,45,48),(0x4fdf5,47,49),(0xb45d3,47,54),(0x131029,48,48),(0x84783,48,50),(0xd1c83,48,56),(0x245b5,48,57),(13940,49,49),(0x2e0fe,49,51),(0x4f572,49,54),(0x163905,49,55),(0x1666c9,49,57),(0x36e73,50,50),(0x22d899,50,57),(0x882f9,51,55),(0x7d614,51,56),(0xe1722,54,56),(0x20982,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x19440,![0,3,-2,0,4,-2,-2,0,-2,-1,-3,1,2]),(1978,![0,3,26,-18,-9,26,-5,-40,-7,-2,-22,14,6]),(12700,![0,2,4,1,-4,-2,-1,3,-2,0,0,1,3]),(547,![0,20,40,6,-36,-23,-14,29,-19,-4,1,7,29])]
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
theorem conclusion : AffineWireTree.Solves t5620 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5620

namespace W113Vega13.C00.N5622
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5622
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5622.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1e96e,0x1001010121000,[.raw 2 0x1f7777f 23 0x1390205380536052b0a240221061d02150a0c0a020f13]⟩,⟨2,24933,0x1001010121001,[.raw 2 0x1f7777d 29 0x1390200040a380f370a3619310f30052b1424042102200c1d02151e17]⟩,⟨2,90778,0x110101020111,[.raw 2 0x35ddfd5 23 0x5380536052b0a240221061d02150a0c0a020f13013902]⟩,⟨2,56355,0x110101011120,[.raw 2 0x35ddd5f 17 0x537052d042102200218020d0a0d013502]⟩,⟨2,30653,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩,⟨2,48804,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020135020a020606]⟩,⟨2,0x1d431,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1db91,0x1010010101120,[.raw 2 0x1df775f 21 0x1360135012d06053805370221041d021802120a0d]⟩,⟨2,0x1941e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,47273,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020138020a04]⟩,⟨2,62693,0x1001010100020,[.raw 2 0x1f777ff 20 0x13702012a01290128012701265a21141a01af0f]⟩,⟨2,0x194ed,0x111021000111,[.raw 2 0x357dfd5 21 0x538053405300221021c021b040e0f0f0139022404]⟩,⟨2,64499,0x101101010021,[.raw 2 0x375ddfd 21 0x53805370221041d021802120a0d01360135012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5622.length) := [(1438,0,0),(3129,0,1),(3601,0,2),(3693,0,3),(4397,0,4),(3896,0,5),(3028,0,6),(3765,0,7),(3380,0,8),(4041,0,9),(3450,0,10),(3230,0,11),(4429,0,12),(0x114951,0,29),(7163,0,32),(0x39afc,0,35),(69386,0,40),(0x1aa154,0,49),(0x1f49fe,0,50),(0x2fa727,0,55),(1980,1,1),(3200,1,2),(3346,1,3),(4631,1,4),(3745,1,5),(3256,1,6),(2737,1,7),(2766,1,8),(4094,1,9),(3274,1,10),(3822,1,11),(4923,1,12),(1941,2,2),(4025,2,3),(3432,2,4),(3994,2,5),(3321,2,6),(4200,2,7),(3792,2,8),(3245,2,9),(3530,2,10),(3339,2,11),(3248,2,12),(0x1baf5,2,29),(0x2ddf13,2,55),(2107,3,3),(3354,3,4),(4133,3,5),(3163,3,6),(4113,3,7),(3796,3,8),(2961,3,9),(3482,3,10),(3387,3,11),(3083,3,12),(1593,4,4),(3281,4,5),(4279,4,6),(2730,4,7),(3469,4,8),(3357,4,9),(3714,4,10),(4367,4,11),(3346,4,12),(2004,5,5),(3312,5,6),(3750,5,7),(3675,5,8),(2874,5,9),(3483,5,10),(3646,5,11),(3056,5,12),(1842,6,6),(3689,6,7),(3534,6,8),(4628,6,9),(3751,6,10),(3354,6,11),(4497,6,12),(2547,7,7),(4663,7,8),(3241,7,9),(3953,7,10),(3015,7,11),(2358,7,12),(2090,8,8),(3878,8,9),(3847,8,10),(3040,8,11),(3348,8,12),(0x2e389,8,49),(2060,9,9),(4000,9,10),(4052,9,11),(3548,9,12),(0xb95ff,9,36),(1880,10,10),(3417,10,11),(3719,10,12),(0x39042,10,24),(0x1e4a6e,10,45),(85536,10,51),(1863,11,11),(4561,11,12),(1784,12,12),(0x11c33e,12,49),(0x1b9950,12,50),(0x215a9e,12,56),(0x527d8,14,45),(13603,17,36),(0x2cdae,18,49),(0x62c15,18,54),(20122,21,50),(0x1cb3d,22,32),(0xcd909,22,36),(0x57b1f,22,50),(0x3809c,22,54),(0x2e883,22,55),(0x19e15,22,56),(21084,24,29),(5809,24,40),(0x5fa73,24,49),(0x51146,24,55),(47423,27,49),(0x29044,29,29),(0x2c642,29,36),(37144,29,45),(0x81860,29,49),(0x76612,29,56),(0x24168,32,36),(63999,32,43),(0x37a6c,32,45),(0x2e408,33,36),(6849,33,40),(35530,33,43),(0x419f7,33,49),(0x39fad,33,50),(77819,33,55),(0x13e87c,36,43),(0x9e469,36,45),(0x4efc9,36,48),(0x54a7a,36,49),(0xbaa37,36,51),(68791,36,57),(65170,40,51),(36590,40,54),(33839,40,56),(0x77064,43,43),(0x1ffdd,43,45),(0x76bf4,43,49),(0x4ba70,43,56),(0x7f65c,45,48),(0x108f83,45,49),(0xc5a8f,45,54),(18560,45,55),(0x764a6,45,56),(0x6998a,49,53),(98767,50,51),(64748,50,53),(0x1a126,50,54),(0x68cda,50,56),(0xc97b5,51,55),(0x47793,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(361,![2,29,-5,2,17,10,-14,-40,-31,-12,-16,18,22]),(41181,![0,1,-4,3,1,-1,0,1,-1,-2,1,-1,-1]),(216,![38,33,-6,-13,-33,-22,40,-21,11,-11,10,27,-31]),(94137,![0,1,4,0,-2,3,0,-4,0,1,-1,1,0]),(14307,![1,1,-1,2,1,-1,-1,-1,-3,-1,-4,4,2]),(730,![12,29,-25,-36,4,-34,40,-36,-5,30,11,24,18])]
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
theorem conclusion : AffineWireTree.Solves t5622 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5622

namespace W113Vega13.C00.N5623
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5623
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5623.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x360a8,0x110201000111,[.raw 2 0x35fdfd5 23 0x1390205370a3405330532052f1424021d061802121413]⟩,⟨2,0x297a2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,15470,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013702]⟩,⟨2,59844,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩,⟨2,9539,0x110021000111,[.raw 2 0x35fdfd5 30 0x13901380136012c020905370a3405330532052f1424021d061802121413]⟩,⟨2,0x1a9c7,0x1001210111000,[.raw 2 0x1f7757f 23 0x5370a3405330532052f1424021d061802121413013902]⟩,⟨2,0x1cb0b,0x1010010101120,[.raw 2 0x1df775f 21 0x1360135012d06053805370221041d021802120a0d]⟩,⟨2,91363,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013302]⟩,⟨2,65441,0x1001102111000,[.raw 2 0x1f5f57f 13 0x13302013901380136012c0209]⟩,⟨2,27162,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,20120,0x1001010100020,[.raw 2 0x1f777ff 20 0x13702012a01290128012701265a21141a01af0f]⟩,⟨2,11809,0x1010010200111,[.raw 2 0x1df7fd5 30 0x13901360135062d347333732f732b01270a20081e121d121c081101cd15]⟩,⟨2,27094,0x1010010200110,[.raw 2 0x1df7fd7 33 0x13901370136060a300f2f0f2b0521011e0d1c011b021a061701130a1201113c19]⟩,⟨2,1764,0x1001010111020,[.raw 2 0x1f7757f 23 0xf3705340a330a32052b042102190218020d0f13013902]⟩,⟨2,25255,0x101101011021,[.raw 2 0x375dd7d 25 0x53705330532052f0421021d021802120a1101390137013606]⟩,⟨2,12766,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,14618,0x111021000011,[.raw 2 0x357dff5 23 0x12c02053805370a360531052b1e24021a061802171e13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5623.length) := [(12299,0,0),(24723,0,1),(24650,0,2),(24522,0,3),(24618,0,4),(24586,0,5),(24579,0,6),(24603,0,7),(24610,0,8),(24640,0,9),(24687,0,10),(24551,0,11),(24569,0,12),(65434,0,29),(20825,0,40),(0xa74b5,0,43),(0x871c2,0,50),(0x20b1c,0,55),(12098,1,1),(24543,1,2),(24979,1,3),(24513,1,4),(24653,1,5),(24730,1,6),(24860,1,7),(24523,1,8),(24543,1,9),(24204,1,10),(24940,1,11),(24864,1,12),(12333,2,2),(24769,2,3),(24589,2,4),(24483,2,5),(24640,2,6),(24730,2,7),(24561,2,8),(24569,2,9),(24432,2,10),(24746,2,11),(24734,2,12),(0x5a9f20,2,55),(12172,3,3),(24716,3,4),(24568,3,5),(24482,3,6),(24405,3,7),(24704,3,8),(24622,3,9),(24928,3,10),(24360,3,11),(24361,3,12),(12291,4,4),(24662,4,5),(24648,4,6),(24657,4,7),(24594,4,8),(24634,4,9),(24472,4,10),(24664,4,11),(24679,4,12),(12252,5,5),(24606,5,6),(24677,5,7),(24592,5,8),(24784,5,9),(24636,5,10),(24606,5,11),(24715,5,12),(12300,6,6),(24529,6,7),(24666,6,8),(24640,6,9),(24778,6,10),(24534,6,11),(24523,6,12),(12223,7,7),(24659,7,8),(24583,7,9),(24855,7,10),(24437,7,11),(24412,7,12),(12299,8,8),(24628,8,9),(24478,8,10),(24700,8,11),(24729,8,12),(12281,9,9),(24618,9,10),(24590,9,11),(24585,9,12),(0x3fb7b,9,49),(12070,10,10),(24958,10,11),(24991,10,12),(12184,11,11),(24365,11,12),(12163,12,12),(0x2cce57,12,50),(45680,13,49),(0x3a58c,13,50),(68773,14,24),(0x1eee8,14,29),(28448,14,49),(10046,14,50),(93878,14,55),(0x458f9,17,49),(83565,20,49),(0x740cd,22,43),(0x2841e,22,48),(0x41df2,22,50),(0x647e7,22,54),(86495,22,55),(61549,22,56),(0x339ac,22,57),(60229,24,32),(6082,24,40),(0x6a03a,24,43),(0x7008d,24,49),(0x5aecb,24,52),(0x73ec6,24,55),(0x3ea1e,26,49),(83335,29,29),(0x6f59f,29,47),(0x491cc,29,49),(0x62e68,29,54),(7149,29,56),(0x37a31,31,50),(0x48a8e,32,36),(0x864c8,32,43),(0x33482,32,45),(5306,32,51),(6338,33,40),(13249,33,50),(0x8d99f,33,57),(0xc0c52,36,56),(93094,40,51),(69885,40,54),(16147,40,56),(0x2f12e,43,43),(30563,43,48),(0x41be2,43,56),(0x4db6a,43,57),(0x1eb28,45,49),(0x1763cd,45,54),(0x7bb33,45,57),(0x64c3a,46,50),(0xe6c92,47,49),(27781,48,57),(0x58353,49,49),(0x81db1,49,51),(47314,49,55),(21568,50,50),(0x4977e,50,54),(0x1c647,50,57),(0xec698,51,54),(0x20bd81,51,55),(0x8eca4,51,57),(0x4d788,52,54),(0x7e698,52,56),(0xad129,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(81160,![2,3,-1,0,3,1,-1,-4,-3,-3,-2,1,3]),(16230,![1,1,-4,2,1,-1,2,2,1,-4,1,-3,-1]),(12,![5,-18,7,1,-10,40,2,-9,2,-20,-1,-5,-15]),(244,![7,-38,-18,30,-9,2,13,22,-10,2,-40,29,30])]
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
theorem conclusion : AffineWireTree.Solves t5623 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5623

namespace W113Vega13.C00.N5625
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5625
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5625.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,51930,0x110101011120,[.raw 2 0x35ddd5f 21 0x5370534052e052d052b06210218020d0f11013502]⟩,⟨2,0x383a4,0x110201000110,[.raw 2 0x35fdfd7 23 0x137020535053405320a24021d0418021702120a000f13]⟩,⟨2,81813,0x110201000111,[.raw 2 0x35fdfd5 27 0x1370200040a36053514340a330532052f052b1e240818020d1e15]⟩,⟨2,75486,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,46323,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020135020a020606]⟩,⟨2,0x376fd,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350131012c06]⟩,⟨2,88260,0x1001010100021,[.raw 2 0x1f777fd 21 0x1350205370534052e052d052b06210218020d0f11]⟩,⟨2,15075,0x1001210111001,[.raw 2 0x1f7757d 23 0x535053405320a24021d0418021702120a000f13013702]⟩,⟨2,55120,0x1001010111021,[.raw 2 0x1f7757d 25 0xf350a340a330532052f052b0a240421041a020d1415013702]⟩,⟨2,20093,0x1001210111000,[.raw 2 0x1f7757f 27 0xa36053514340a330532052f052b1e240818020d1e150137020004]⟩,⟨2,1089,0x110010001121,[.raw 2 0x35f7f5d 27 0x13202233719350a3419330a310a2b0a24061d041a081902182317]⟩,⟨2,77313,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1350131012c06012b02]⟩,⟨2,26280,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13302013202]⟩,⟨2,1546,0x1010200110,[.raw 2 0x3f77fd7 16 0x130020136013401310224022302000c]⟩,⟨2,2295,0x1001101110020,[.raw 2 0x1f5d5ff 27 0x233719350a3419330a310a2b0a24061d041a081902182317013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5625.length) := [(12368,0,0),(23680,0,1),(23921,0,2),(24029,0,3),(24069,0,4),(24153,0,5),(23976,0,6),(24054,0,7),(24319,0,8),(24066,0,9),(24219,0,10),(24135,0,11),(24170,0,12),(227,0,22),(12494,1,1),(23721,1,2),(24221,1,3),(24782,1,4),(24129,1,5),(24349,1,6),(23650,1,7),(23488,1,8),(23506,1,9),(23903,1,10),(23982,1,11),(23934,1,12),(12270,2,2),(24108,2,3),(23890,2,4),(24312,2,5),(23633,2,6),(23979,2,7),(24308,2,8),(24289,2,9),(23980,2,10),(24102,2,11),(0x324a0b,2,12),(0x1ae4ea,2,52),(0x2001d8,2,53),(0x2bcd02,2,54),(12113,3,3),(24230,3,4),(23922,3,5),(24155,3,6),(24187,3,7),(23831,3,8),(24018,3,9),(23726,3,10),(24058,3,11),(24297,3,12),(0xee4a4,3,55),(12359,4,4),(24120,4,5),(24129,4,6),(23667,4,7),(23454,4,8),(23608,4,9),(23805,4,10),(24000,4,11),(24175,4,12),(0x1a5d1,4,22),(12020,5,5),(23921,5,6),(23925,5,7),(23903,5,8),(24150,5,9),(24138,5,10),(24106,5,11),(24309,5,12),(12208,6,6),(24232,6,7),(23970,6,8),(23884,6,9),(24030,6,10),(24025,6,11),(24016,6,12),(0x1a3816,6,52),(12261,7,7),(24413,7,8),(24238,7,9),(24057,7,10),(24091,7,11),(23940,7,12),(0x83f6e,7,52),(12246,8,8),(24504,8,9),(24349,8,10),(24121,8,11),(24213,8,12),(12169,9,9),(24201,9,10),(24147,9,11),(23824,9,12),(12344,10,10),(24037,10,11),(24055,10,12),(12042,11,11),(24077,11,12),(3925,11,49),(11859,12,12),(0x13adf8,12,48),(0x8ac28,12,50),(0x21976,13,49),(0x2dbe2,13,50),(36487,13,51),(0x4329f,13,52),(0x6bd57,13,54),(52872,14,24),(0x1045ef,14,36),(0x575ca,14,50),(0x8c151,14,52),(0x87eb4,14,54),(39470,15,50),(0x4b1c8,16,49),(59243,21,53),(0x27f3d,22,24),(73248,22,43),(0x4a405,22,48),(0x38344,22,50),(6034,23,40),(0x3ceaa,23,52),(0x3f947,23,55),(5895,24,24),(38588,24,40),(0x5b130,24,43),(72814,24,55),(0x74ae9,25,52),(0x7e1d2,25,54),(26100,26,49),(0x366f2,26,50),(0x1ed70,28,49),(10600,28,52),(81871,29,47),(0x54722,29,49),(0x3df65,29,50),(0x236a1,29,51),(0x41fe6,32,36),(0x6461d,32,43),(0x39459,32,52),(0x61373,32,53),(0x38f4a,32,54),(18398,33,40),(10628,33,49),(0x813ee,33,55),(51178,34,50),(0x3e2b7,35,49),(0x5f030,35,52),(0x7f887,36,47),(14471,38,52),(0x43759,43,43),(0x7933f,43,48),(0x4ef19,43,52),(0xcedc1,45,49),(0x42f77,47,52),(0x65105,47,54),(0x1a869,48,53),(34234,48,54),(0x1c8f99,48,55),(0x3e1b3,49,50),(0x45373,50,50),(0x4305d,50,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(844,![11,-40,14,-8,-32,0,-10,16,30,23,13,4,-2]),(256,![16,-1,27,-15,14,25,-37,-40,-7,2,12,3,5]),(499,![40,2,-36,-13,6,-2,13,-4,9,-14,39,-6,10]),(2768,![6,11,15,-19,-3,-22,4,9,-16,17,-1,0,40]),(778,![40,-21,-2,27,16,0,-5,7,0,-7,-39,6,15])]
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
theorem conclusion : AffineWireTree.Solves t5625 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5625

namespace W113Vega13.C00.N5627
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5627
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5627.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,78298,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020135020a020606]⟩,⟨2,25184,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013702]⟩,⟨2,39221,0x112101000110,[.raw 2 0x35ddfd7 12 0x13601310130020a08013702]⟩,⟨2,1082,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380137012c06]⟩,⟨2,0x1d6c2,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380137012b06012c02]⟩,⟨2,66956,0x1001020111001,[.raw 2 0x1f7f57d 12 0x1370201310130012c022408]⟩,⟨2,0x2980d,0x1001010112001,[.raw 2 0x1f775fd 6 0x13702012d02]⟩,⟨2,0x208c3,0x110101011120,[.raw 2 0x35ddd5f 27 0xa340a310a30192d0a2b0a240821021d04190218040d2317013502]⟩,⟨2,349,0x1112101011001,[.raw 2 0x15ddd7d 12 0x13701360131020a08013002]⟩,⟨2,84069,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1380137012c06012b02]⟩,⟨2,35327,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x19c1e,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013701310130022408]⟩,⟨2,0x1c517,0x1010200110,[.raw 2 0x3f77fd7 16 0x1300201370136013102240223020a0c]⟩,⟨2,1930,0x100121000111,[.raw 2 0x37ddfd5 10 0x12f0224020206013402]⟩,⟨2,22265,0x100101200111,[.raw 2 0x37ddfd5 21 0x13801360130012b02240223020604000211013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5627.length) := [(3516,0,0),(5956,0,1),(5945,0,2),(4904,0,3),(5299,0,4),(4459,0,5),(5286,0,6),(5828,0,7),(5570,0,8),(5646,0,9),(5708,0,10),(5186,0,11),(7841,0,12),(2652,1,1),(5573,1,2),(5904,1,3),(5027,1,4),(5029,1,5),(5756,1,6),(6072,1,7),(5074,1,8),(6044,1,9),(5714,1,10),(5672,1,11),(5301,1,12),(3186,2,2),(6377,2,3),(5958,2,4),(5253,2,5),(4579,2,6),(5329,2,7),(4667,2,8),(5976,2,9),(4947,2,10),(5945,2,11),(5448,2,12),(2186,3,3),(4331,3,4),(6376,3,5),(5524,3,6),(5846,3,7),(5678,3,8),(4803,3,9),(5630,3,10),(4462,3,11),(6945,3,12),(0x6cbbd,3,43),(2323,4,4),(6225,4,5),(5983,4,6),(5569,4,7),(6325,4,8),(5126,4,9),(5607,4,10),(4809,4,11),(6564,4,12),(3089,5,5),(5383,5,6),(4854,5,7),(5458,5,8),(5347,5,9),(5229,5,10),(6231,5,11),(3361,5,12),(2967,6,6),(5234,6,7),(5551,6,8),(5447,6,9),(5440,6,10),(5572,6,11),(5227,6,12),(0x123269,6,52),(0x5ffcd,6,56),(2950,7,7),(5103,7,8),(5576,7,9),(5880,7,10),(5588,7,11),(5613,7,12),(3084,8,8),(5638,8,9),(5337,8,10),(5947,8,11),(4314,8,12),(2513,9,9),(5895,9,10),(5081,9,11),(6961,9,12),(2751,10,10),(5312,10,11),(5281,10,12),(0x212af4,10,47),(0x3b4c4,10,50),(2354,11,11),(6481,11,12),(3261,12,12),(0xae223,12,48),(0x1ac5c,13,45),(0x49e81,13,54),(0x48410,14,54),(0x46507,21,52),(0x2be76,21,56),(74886,22,24),(0xc8c80,22,36),(50447,22,43),(0x2e8fe,22,47),(0x30ec7,22,48),(58134,24,32),(27801,24,35),(41362,24,43),(0x19fc2,24,50),(0x2407c,25,52),(0x9d65b,25,54),(0x530d2,29,36),(5622,29,40),(0x330f0,29,45),(81366,29,50),(0x53257,29,51),(0x338cb,32,36),(0x18875,32,45),(0x7fd62,32,49),(32553,32,50),(27828,32,52),(0x333ab,32,54),(0x68561,32,56),(0x4b517,33,52),(1846,34,49),(0x2a015c,36,45),(0x21c511,36,48),(0x395cde,36,49),(0xa80c3,36,50),(0x19d6a9,36,52),(0x252df2,36,54),(18443,40,50),(0x505cc,43,43),(19138,43,45),(0xad8f5,43,49),(55034,43,51),(0x6ae0e,45,47),(0x20f2c4,45,48),(0x232052,45,49),(0x9c81d,47,54),(0x4d3c0,48,50),(0x1f850a,48,52),(0x1f1726,48,53),(0x25476d,48,54),(0x67ca9,48,56),(0x26854b,49,52),(0x2d5128,49,53),(0x278db7,49,54),(0xf3499,49,56),(0x7be60,50,54),(0x76976,50,56),(0x86f6e,51,52),(0x18802f,52,55),(0x169189,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(19229,![1,-4,1,-1,-4,1,2,3,2,1,1,0,-1]),(98,![13,-40,13,-9,-36,6,15,25,21,14,13,-4,-6]),(946,![21,-26,-40,-6,32,-1,14,-20,29,15,-22,8,-12]),(400,![38,-25,5,-21,-17,-15,-8,27,40,17,27,-8,10]),(342,![11,-10,40,-2,5,12,-22,-16,-4,3,-24,-1,28]),(232,![26,6,-25,9,27,-35,21,-12,-21,25,-2,5,40]),(39756,![2,-3,-1,4,3,-1,-1,-1,4,-1,-3,2,-3]),(45551,![1,-2,-3,0,-3,-1,2,3,4,1,3,-1,-1]),(2350,![38,10,6,3,-3,-32,-6,14,-12,11,3,0,40]),(655,![22,-15,-31,38,37,-26,3,-9,-12,29,-12,29,-40]),(2411,![15,-16,-19,-18,9,22,-1,-4,15,23,-40,-23,15])]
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
theorem conclusion : AffineWireTree.Solves t5627 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5627

namespace W113Vega13.C00.N5628
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5628
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5628.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,33515,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020135020a020606]⟩,⟨2,0x385cf,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350131012c06]⟩,⟨2,77724,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350131012b06012c02]⟩,⟨2,0x2f48f,0x1001010200110,[.raw 2 0x1f77fd7 20 0x135013101300601380136013102240223020a0c]⟩,⟨2,0x27210,0x1001010112001,[.raw 2 0x1f775fd 6 0x13702012d02]⟩,⟨2,0x1906c,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013701310130022408]⟩,⟨2,2477,0x1011010200110,[.raw 2 0x1d77fd7 20 0x13501310130020a08013801360131022402230a]⟩,⟨2,23357,0x110101011120,[.raw 2 0x35ddd5f 27 0xa340a310a30192d0a2b0a240821021d04190218040d2317013502]⟩,⟨2,0x1b342,0x112101011001,[.raw 2 0x35ddd7d 16 0x13801360131020a0801350131013006]⟩,⟨2,64179,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5628.length) := [(22023,0,0),(43566,0,1),(44021,0,2),(43558,0,3),(43122,0,4),(43221,0,5),(43582,0,6),(43718,0,7),(43182,0,8),(43147,0,9),(43811,0,10),(43856,0,11),(43284,0,12),(0xa9b5b,0,52),(22172,1,1),(43785,1,2),(43410,1,3),(43546,1,4),(43205,1,5),(43290,1,6),(43458,1,7),(43116,1,8),(43071,1,9),(43299,1,10),(43706,1,11),(44004,1,12),(22188,2,2),(43289,2,3),(42828,2,4),(43254,2,5),(43641,2,6),(43733,2,7),(43124,2,8),(43167,2,9),(43566,2,10),(43637,2,11),(43886,2,12),(0xce9ce,2,52),(21892,3,3),(43761,3,4),(43495,3,5),(43412,3,6),(43494,3,7),(43439,3,8),(43430,3,9),(43655,3,10),(43682,3,11),(42973,3,12),(22094,4,4),(43650,4,5),(43292,4,6),(43291,4,7),(43629,4,8),(43646,4,9),(43413,4,10),(43498,4,11),(43191,4,12),(21878,5,5),(43587,5,6),(43429,5,7),(43844,5,8),(43829,5,9),(43444,5,10),(43275,5,11),(43476,5,12),(21827,6,6),(43572,6,7),(43613,6,8),(43644,6,9),(43547,6,10),(43420,6,11),(43634,6,12),(21811,7,7),(43428,7,8),(43469,7,9),(43617,7,10),(43560,7,11),(43443,7,12),(21973,8,8),(43948,8,9),(43413,8,10),(43159,8,11),(43622,8,12),(21996,9,9),(43386,9,10),(43158,9,11),(43637,9,12),(21869,10,10),(43701,10,11),(43125,10,12),(0x29b19b,10,36),(30466,10,40),(0x917b2,10,50),(0x54068e,10,56),(21924,11,11),(43184,11,12),(22311,12,12),(0xcebd7,12,29),(0x46333,12,45),(0xe9807,12,51),(0x2bca2,13,45),(0x2f07b,13,54),(0xa8a9d,18,49),(0x3ad8e,20,49),(0xebc20,22,36),(555,22,43),(0x26407,22,47),(22774,22,50),(58939,24,29),(0x6c472,24,35),(0xe254c,24,36),(71954,24,43),(45283,24,50),(0xfed91,24,53),(0x7f2d9,24,55),(0x4ca84,27,36),(21194,27,54),(0x50b89,28,49),(63937,29,36),(8682,29,40),(93095,29,45),(0x294a8,29,46),(34869,29,47),(0x41dd0,29,49),(0x2efc0,29,51),(0x551a1,29,54),(0x258c5,31,54),(31375,32,32),(0x1fc095,32,36),(74609,32,43),(0x4873f,32,52),(0x89406,32,54),(0x2cc08,33,49),(0x36b2c,33,52),(0x8347c,33,53),(0x38070,33,54),(107,36,38),(0xcdb1c,36,43),(0x226915,36,45),(0xa79cd,36,48),(0x2a4509,36,49),(0x330d9,36,50),(0x22f11a,36,54),(5187,38,56),(45119,40,49),(40015,40,56),(0x466db,43,45),(0x1bede,43,49),(0x572a5,43,51),(12814,43,54),(0x18f4dd,43,56),(0x2f16e,45,46),(0x3088b6,45,48),(0x2d4235,45,49),(0x148ae8,45,52),(0x9e4a7,47,54),(0x1169de,48,51),(21767,48,54),(34792,49,49),(0x138e70,49,50),(0x2d0dc,49,52),(6935,49,54),(0x6356c,50,50),(0x97788,50,54),(0x72edf,51,52),(0x7ef46,52,56),(0x30792,53,53),(0x1df138,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(967,![16,-40,17,-5,-31,9,19,13,13,13,14,-8,-7]),(0x34171,![1,1,-3,0,0,-4,1,3,1,1,1,0,1]),(945,![14,-9,-9,19,10,-5,-6,3,-10,-10,14,16,-40]),(347,![28,26,40,-6,-26,-21,0,9,-27,-27,6,17,11])]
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
theorem conclusion : AffineWireTree.Solves t5628 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5628

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve5628 : AffineWireTree.Solves t5628 goal := N5628.conclusion
theorem solve5627 : AffineWireTree.Solves t5627 goal := N5627.conclusion
theorem solve5626 : AffineWireTree.Solves t5626 goal := AffineWireTree.combine t5626 l5626 goal solve5627 solve5628
theorem solve5625 : AffineWireTree.Solves t5625 goal := N5625.conclusion
theorem solve5624 : AffineWireTree.Solves t5624 goal := AffineWireTree.combine t5624 l5624 goal solve5625 solve5626
theorem solve5623 : AffineWireTree.Solves t5623 goal := N5623.conclusion
theorem solve5622 : AffineWireTree.Solves t5622 goal := N5622.conclusion
theorem solve5621 : AffineWireTree.Solves t5621 goal := AffineWireTree.combine t5621 l5621 goal solve5622 solve5623
theorem solve5620 : AffineWireTree.Solves t5620 goal := N5620.conclusion
theorem solve5619 : AffineWireTree.Solves t5619 goal := N5619.conclusion
theorem solve5618 : AffineWireTree.Solves t5618 goal := AffineWireTree.combine t5618 l5618 goal solve5619 solve5620
theorem solve5617 : AffineWireTree.Solves t5617 goal := AffineWireTree.combine t5617 l5617 goal solve5618 solve5621
theorem solve5616 : AffineWireTree.Solves t5616 goal := N5616.conclusion
theorem solve5615 : AffineWireTree.Solves t5615 goal := N5615.conclusion
theorem solve5614 : AffineWireTree.Solves t5614 goal := AffineWireTree.combine t5614 l5614 goal solve5615 solve5616
theorem solve5613 : AffineWireTree.Solves t5613 goal := N5613.conclusion
theorem solve5612 : AffineWireTree.Solves t5612 goal := N5612.conclusion
theorem solve5611 : AffineWireTree.Solves t5611 goal := AffineWireTree.combine t5611 l5611 goal solve5612 solve5613
theorem solve5610 : AffineWireTree.Solves t5610 goal := N5610.conclusion
theorem solve5609 : AffineWireTree.Solves t5609 goal := AffineWireTree.combine t5609 l5609 goal solve5610 solve5611
theorem solve5608 : AffineWireTree.Solves t5608 goal := AffineWireTree.combine t5608 l5608 goal solve5609 solve5614
theorem solve5607 : AffineWireTree.Solves t5607 goal := N5607.conclusion
theorem solve5606 : AffineWireTree.Solves t5606 goal := N5606.conclusion
theorem solve5605 : AffineWireTree.Solves t5605 goal := AffineWireTree.combine t5605 l5605 goal solve5606 solve5607
theorem solve5604 : AffineWireTree.Solves t5604 goal := AffineWireTree.combine t5604 l5604 goal solve5605 solve5608
theorem solve5603 : AffineWireTree.Solves t5603 goal := N5603.conclusion
theorem solve5602 : AffineWireTree.Solves t5602 goal := AffineWireTree.combine t5602 l5602 goal solve5603 solve5604
theorem solve5601 : AffineWireTree.Solves t5601 goal := N5601.conclusion
theorem solve5600 : AffineWireTree.Solves t5600 goal := N5600.conclusion
theorem solve5599 : AffineWireTree.Solves t5599 goal := AffineWireTree.combine t5599 l5599 goal solve5600 solve5601
theorem solve5598 : AffineWireTree.Solves t5598 goal := N5598.conclusion
theorem solve5597 : AffineWireTree.Solves t5597 goal := AffineWireTree.combine t5597 l5597 goal solve5598 solve5599
theorem solve5596 : AffineWireTree.Solves t5596 goal := N5596.conclusion
theorem solve5595 : AffineWireTree.Solves t5595 goal := AffineWireTree.combine t5595 l5595 goal solve5596 solve5597
theorem solve5594 : AffineWireTree.Solves t5594 goal := AffineWireTree.combine t5594 l5594 goal solve5595 solve5602
theorem solve5593 : AffineWireTree.Solves t5593 goal := AffineWireTree.combine t5593 l5593 goal solve5594 solve5617
theorem solve5592 : AffineWireTree.Solves t5592 goal := AffineWireTree.combine t5592 l5592 goal solve5593 solve5624
theorem solve5591 : AffineWireTree.Solves t5591 goal := N5591.conclusion
theorem solve5590 : AffineWireTree.Solves t5590 goal := N5590.conclusion
theorem solve5589 : AffineWireTree.Solves t5589 goal := N5589.conclusion
theorem solve5588 : AffineWireTree.Solves t5588 goal := N5588.conclusion
theorem solve5587 : AffineWireTree.Solves t5587 goal := AffineWireTree.combine t5587 l5587 goal solve5588 solve5589
theorem solve5586 : AffineWireTree.Solves t5586 goal := AffineWireTree.combine t5586 l5586 goal solve5587 solve5590
theorem solve5585 : AffineWireTree.Solves t5585 goal := AffineWireTree.combine t5585 l5585 goal solve5586 solve5591
theorem solve5584 : AffineWireTree.Solves t5584 goal := N5584.conclusion
theorem solve5583 : AffineWireTree.Solves t5583 goal := N5583.conclusion
theorem solve5582 : AffineWireTree.Solves t5582 goal := AffineWireTree.combine t5582 l5582 goal solve5583 solve5584
theorem solve5581 : AffineWireTree.Solves t5581 goal := AffineWireTree.combine t5581 l5581 goal solve5582 solve5585
theorem solve5580 : AffineWireTree.Solves t5580 goal := N5580.conclusion
theorem solve5579 : AffineWireTree.Solves t5579 goal := N5579.conclusion
theorem solve5578 : AffineWireTree.Solves t5578 goal := AffineWireTree.combine t5578 l5578 goal solve5579 solve5580
theorem solve5577 : AffineWireTree.Solves t5577 goal := AffineWireTree.combine t5577 l5577 goal solve5578 solve5581
theorem solve5576 : AffineWireTree.Solves t5576 goal := AffineWireTree.combine t5576 l5576 goal solve5577 solve5592
theorem solve5575 : AffineWireTree.Solves t5575 goal := N5575.conclusion
theorem solve5574 : AffineWireTree.Solves t5574 goal := N5574.conclusion
theorem solve5573 : AffineWireTree.Solves t5573 goal := AffineWireTree.combine t5573 l5573 goal solve5574 solve5575
theorem solve5572 : AffineWireTree.Solves t5572 goal := N5572.conclusion
theorem solve5571 : AffineWireTree.Solves t5571 goal := N5571.conclusion
theorem solve5570 : AffineWireTree.Solves t5570 goal := AffineWireTree.combine t5570 l5570 goal solve5571 solve5572
theorem solve5569 : AffineWireTree.Solves t5569 goal := AffineWireTree.combine t5569 l5569 goal solve5570 solve5573
theorem solve5568 : AffineWireTree.Solves t5568 goal := N5568.conclusion
theorem solve5567 : AffineWireTree.Solves t5567 goal := AffineWireTree.combine t5567 l5567 goal solve5568 solve5569
theorem solve5566 : AffineWireTree.Solves t5566 goal := N5566.conclusion
theorem solve5565 : AffineWireTree.Solves t5565 goal := N5565.conclusion
theorem solve5564 : AffineWireTree.Solves t5564 goal := AffineWireTree.combine t5564 l5564 goal solve5565 solve5566
theorem solve5563 : AffineWireTree.Solves t5563 goal := N5563.conclusion
theorem solve5562 : AffineWireTree.Solves t5562 goal := N5562.conclusion
theorem solve5561 : AffineWireTree.Solves t5561 goal := AffineWireTree.combine t5561 l5561 goal solve5562 solve5563
theorem solve5560 : AffineWireTree.Solves t5560 goal := AffineWireTree.combine t5560 l5560 goal solve5561 solve5564
theorem solve5559 : AffineWireTree.Solves t5559 goal := N5559.conclusion
theorem solve5558 : AffineWireTree.Solves t5558 goal := N5558.conclusion
theorem solve5557 : AffineWireTree.Solves t5557 goal := AffineWireTree.combine t5557 l5557 goal solve5558 solve5559
theorem solve5556 : AffineWireTree.Solves t5556 goal := AffineWireTree.combine t5556 l5556 goal solve5557 solve5560
theorem solve5555 : AffineWireTree.Solves t5555 goal := N5555.conclusion
theorem solve5554 : AffineWireTree.Solves t5554 goal := N5554.conclusion
theorem solve5553 : AffineWireTree.Solves t5553 goal := AffineWireTree.combine t5553 l5553 goal solve5554 solve5555
theorem solve5552 : AffineWireTree.Solves t5552 goal := AffineWireTree.combine t5552 l5552 goal solve5553 solve5556
theorem solve5551 : AffineWireTree.Solves t5551 goal := N5551.conclusion
theorem solve5550 : AffineWireTree.Solves t5550 goal := N5550.conclusion
theorem solve5549 : AffineWireTree.Solves t5549 goal := AffineWireTree.combine t5549 l5549 goal solve5550 solve5551
theorem solve5548 : AffineWireTree.Solves t5548 goal := AffineWireTree.combine t5548 l5548 goal solve5549 solve5552
theorem solve5547 : AffineWireTree.Solves t5547 goal := N5547.conclusion
theorem solve5546 : AffineWireTree.Solves t5546 goal := AffineWireTree.combine t5546 l5546 goal solve5547 solve5548
theorem solve5545 : AffineWireTree.Solves t5545 goal := N5545.conclusion
theorem solve5544 : AffineWireTree.Solves t5544 goal := N5544.conclusion
theorem solve5543 : AffineWireTree.Solves t5543 goal := AffineWireTree.combine t5543 l5543 goal solve5544 solve5545
theorem solve5542 : AffineWireTree.Solves t5542 goal := N5542.conclusion
theorem solve5541 : AffineWireTree.Solves t5541 goal := N5541.conclusion
theorem solve5540 : AffineWireTree.Solves t5540 goal := AffineWireTree.combine t5540 l5540 goal solve5541 solve5542
theorem solve5539 : AffineWireTree.Solves t5539 goal := N5539.conclusion
theorem solve5538 : AffineWireTree.Solves t5538 goal := N5538.conclusion
theorem solve5537 : AffineWireTree.Solves t5537 goal := AffineWireTree.combine t5537 l5537 goal solve5538 solve5539
theorem solve5536 : AffineWireTree.Solves t5536 goal := N5536.conclusion
theorem solve5535 : AffineWireTree.Solves t5535 goal := AffineWireTree.combine t5535 l5535 goal solve5536 solve5537
theorem solve5534 : AffineWireTree.Solves t5534 goal := AffineWireTree.combine t5534 l5534 goal solve5535 solve5540
theorem solve5533 : AffineWireTree.Solves t5533 goal := AffineWireTree.combine t5533 l5533 goal solve5534 solve5543
theorem solve5532 : AffineWireTree.Solves t5532 goal := AffineWireTree.combine t5532 l5532 goal solve5533 solve5546
theorem solve5531 : AffineWireTree.Solves t5531 goal := AffineWireTree.combine t5531 l5531 goal solve5532 solve5567
theorem solve5530 : AffineWireTree.Solves t5530 goal := AffineWireTree.combine t5530 l5530 goal solve5531 solve5576
theorem solve5529 : AffineWireTree.Solves t5529 goal := N5529.conclusion
theorem solve5528 : AffineWireTree.Solves t5528 goal := N5528.conclusion
theorem solve5527 : AffineWireTree.Solves t5527 goal := AffineWireTree.combine t5527 l5527 goal solve5528 solve5529
theorem solve5526 : AffineWireTree.Solves t5526 goal := N5526.conclusion
theorem solve5525 : AffineWireTree.Solves t5525 goal := N5525.conclusion
theorem solve5524 : AffineWireTree.Solves t5524 goal := AffineWireTree.combine t5524 l5524 goal solve5525 solve5526
theorem solve5523 : AffineWireTree.Solves t5523 goal := AffineWireTree.combine t5523 l5523 goal solve5524 solve5527
theorem solve5522 : AffineWireTree.Solves t5522 goal := N5522.conclusion
theorem solve5521 : AffineWireTree.Solves t5521 goal := N5521.conclusion
theorem solve5520 : AffineWireTree.Solves t5520 goal := N5520.conclusion
theorem solve5519 : AffineWireTree.Solves t5519 goal := N5519.conclusion
theorem solve5518 : AffineWireTree.Solves t5518 goal := N5518.conclusion
theorem solve5517 : AffineWireTree.Solves t5517 goal := AffineWireTree.combine t5517 l5517 goal solve5518 solve5519
theorem solve5516 : AffineWireTree.Solves t5516 goal := N5516.conclusion
theorem solve5515 : AffineWireTree.Solves t5515 goal := N5515.conclusion
theorem solve5514 : AffineWireTree.Solves t5514 goal := AffineWireTree.combine t5514 l5514 goal solve5515 solve5516
theorem solve5513 : AffineWireTree.Solves t5513 goal := AffineWireTree.combine t5513 l5513 goal solve5514 solve5517
theorem solve5512 : AffineWireTree.Solves t5512 goal := AffineWireTree.combine t5512 l5512 goal solve5513 solve5520
theorem solve5511 : AffineWireTree.Solves t5511 goal := AffineWireTree.combine t5511 l5511 goal solve5512 solve5521
theorem solve5510 : AffineWireTree.Solves t5510 goal := AffineWireTree.combine t5510 l5510 goal solve5511 solve5522
theorem solve5509 : AffineWireTree.Solves t5509 goal := AffineWireTree.combine t5509 l5509 goal solve5510 solve5523
theorem solve5508 : AffineWireTree.Solves t5508 goal := N5508.conclusion
theorem solve5507 : AffineWireTree.Solves t5507 goal := N5507.conclusion
theorem solve5506 : AffineWireTree.Solves t5506 goal := AffineWireTree.combine t5506 l5506 goal solve5507 solve5508
theorem solve5505 : AffineWireTree.Solves t5505 goal := N5505.conclusion
theorem solve5504 : AffineWireTree.Solves t5504 goal := AffineWireTree.combine t5504 l5504 goal solve5505 solve5506
theorem solve5503 : AffineWireTree.Solves t5503 goal := AffineWireTree.combine t5503 l5503 goal solve5504 solve5509
theorem solve5502 : AffineWireTree.Solves t5502 goal := AffineWireTree.combine t5502 l5502 goal solve5503 solve5530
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
    have v5302 : Valid t5302 x := by
      refine push_valid 38 t4450 ⟨negLinear l4450, true⟩ x v4450 ?_
      change 0 < evalLinear (negLinear l4450) x
      rw [evalLinear_neg, e4450]
      exact neg_pos.mpr (hneg 5436 (by decide))
    have e5302 : evalLinear l5302 x = signedMass w 7513 := eval_mask w 7513 l5302 (by decide +kernel)
    have v5500 : Valid t5500 x := by
      refine push_valid 38 t5302 ⟨negLinear l5302, true⟩ x v5302 ?_
      change 0 < evalLinear (negLinear l5302) x
      rw [evalLinear_neg, e5302]
      exact neg_pos.mpr (hneg 7513 (by decide))
    have e5500 : evalLinear l5500 x = signedMass w 7516 := eval_mask w 7516 l5500 (by decide +kernel)
    have v5501 : Valid t5501 x := by
      refine push_valid 38 t5500 ⟨l5500, false⟩ x v5500 ?_
      change 0 ≤ evalLinear l5500 x
      rw [e5500]
      exact hpos 7516 (by decide)
    have e5501 : evalLinear l5501 x = signedMass w 3215 := eval_mask w 3215 l5501 (by decide +kernel)
    have v5502 : Valid t5502 x := by
      refine push_valid 38 t5501 ⟨l5501, false⟩ x v5501 ?_
      change 0 ≤ evalLinear l5501 x
      rw [e5501]
      exact hpos 3215 (by decide)
    exact solve5502 x (fun j => hw.nonneg _) (weights_mass w hw) v5502
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
