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
def t5629 := AffineClosure.negative t5501 l5501
def l5629 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t5630 := AffineClosure.positive t5629 l5629
def l5630 : Linear 13 := ![-1,1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t5631 := AffineClosure.positive t5630 l5630
def l5631 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5632 := AffineClosure.positive t5631 l5631
def t5633 := AffineClosure.negative t5631 l5631
def l5633 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5634 := AffineClosure.positive t5633 l5633
def l5634 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t5635 := AffineClosure.positive t5634 l5634
def l5635 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,1,-1,1]
def t5636 := AffineClosure.positive t5635 l5635
def t5637 := AffineClosure.negative t5635 l5635
def t5638 := AffineClosure.negative t5634 l5634
def t5639 := AffineClosure.negative t5633 l5633
def t5640 := AffineClosure.negative t5630 l5630
def l5640 : Linear 13 := ![-1,-1,1,1,-1,-1,1,1,1,-1,1,1,-1]
def t5641 := AffineClosure.positive t5640 l5640
def l5641 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5642 := AffineClosure.positive t5641 l5641
def l5642 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t5643 := AffineClosure.positive t5642 l5642
def t5644 := AffineClosure.negative t5642 l5642
def t5645 := AffineClosure.negative t5641 l5641
def l5645 : Linear 13 := ![1,1,1,-1,1,-1,-1,1,-1,1,1,-1,1]
def t5646 := AffineClosure.positive t5645 l5645
def l5646 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t5647 := AffineClosure.positive t5646 l5646
def l5647 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1]
def t5648 := AffineClosure.positive t5647 l5647
def t5649 := AffineClosure.negative t5647 l5647
def l5649 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t5650 := AffineClosure.positive t5649 l5649
def l5650 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t5651 := AffineClosure.positive t5650 l5650
def t5652 := AffineClosure.negative t5650 l5650
def t5653 := AffineClosure.negative t5649 l5649
def t5654 := AffineClosure.negative t5646 l5646
def l5654 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t5655 := AffineClosure.positive t5654 l5654
def t5656 := AffineClosure.negative t5654 l5654
def t5657 := AffineClosure.negative t5645 l5645
def t5658 := AffineClosure.negative t5640 l5640
def l5658 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t5659 := AffineClosure.positive t5658 l5658
def t5660 := AffineClosure.negative t5658 l5658
def t5661 := AffineClosure.negative t5629 l5629
def l5661 : Linear 13 := ![1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,-1]
def t5662 := AffineClosure.positive t5661 l5661
def l5662 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t5663 := AffineClosure.positive t5662 l5662
def l5663 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5664 := AffineClosure.positive t5663 l5663
def l5664 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5665 := AffineClosure.positive t5664 l5664
def t5666 := AffineClosure.negative t5664 l5664
def t5667 := AffineClosure.negative t5663 l5663
def t5668 := AffineClosure.negative t5662 l5662
def l5668 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t5669 := AffineClosure.positive t5668 l5668
def t5670 := AffineClosure.negative t5668 l5668
def l5670 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5671 := AffineClosure.positive t5670 l5670
def l5671 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,1,-1]
def t5672 := AffineClosure.positive t5671 l5671
def l5672 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t5673 := AffineClosure.positive t5672 l5672
def t5674 := AffineClosure.negative t5672 l5672
def t5675 := AffineClosure.negative t5671 l5671
def t5676 := AffineClosure.negative t5670 l5670
def t5677 := AffineClosure.negative t5661 l5661
def l5677 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t5678 := AffineClosure.positive t5677 l5677
def l5678 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5679 := AffineClosure.positive t5678 l5678
def l5679 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5680 := AffineClosure.positive t5679 l5679
def l5680 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t5681 := AffineClosure.positive t5680 l5680
def t5682 := AffineClosure.negative t5680 l5680
def l5682 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5683 := AffineClosure.positive t5682 l5682
def t5684 := AffineClosure.negative t5682 l5682
def l5684 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t5685 := AffineClosure.positive t5684 l5684
def l5685 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t5686 := AffineClosure.positive t5685 l5685
def t5687 := AffineClosure.negative t5685 l5685
def t5688 := AffineClosure.negative t5684 l5684
def t5689 := AffineClosure.negative t5679 l5679
def l5689 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t5690 := AffineClosure.positive t5689 l5689
def l5690 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t5691 := AffineClosure.positive t5690 l5690
def t5692 := AffineClosure.negative t5690 l5690
def t5693 := AffineClosure.negative t5689 l5689
def t5694 := AffineClosure.negative t5678 l5678
def l5694 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5695 := AffineClosure.positive t5694 l5694
def t5696 := AffineClosure.negative t5694 l5694
def l5696 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,-1]
def t5697 := AffineClosure.positive t5696 l5696
def t5698 := AffineClosure.negative t5696 l5696
def t5699 := AffineClosure.negative t5677 l5677
end W113Vega13.C00

namespace W113Vega13.C00.N5632
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5632
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5632.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4abb7350b4743b74,0x110101011201,[.raw 2 0x35ddd7d 10 0x1350200040130020c04]⟩,⟨2,0xcf3e71e980fbb68c,0x110101010021,[.raw 2 0x35dddfd 12 0x1340200040130020c020306]⟩,⟨2,0x11c2b894ab92bf3b4,0x1001010101120,[.raw 2 0x1f7775f 12 0x130020c0203060134020004]⟩,⟨2,0x311d18cc0f19f410,0x1001010100120,[.raw 2 0x1f777df 12 0x130020c0401340203020006]⟩,⟨2,0xe99c7c13636868f8,0x2110010001111,[.raw 2 0x35f7f55 8 0x133020304013202]⟩,⟨2,0x10768ba61c98bed84,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7164bbc5038461c4,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020132020304]⟩,⟨2,0x83239f5871db5d98,0x1210010000111,[.raw 2 0x1df7fd5 35 0x13302193401963219307d2f192e01af2b01280127032632231e1d1e1c03c20302ac1b]⟩,⟨2,0xb777c4329e943b18,0x110101011200,[.raw 2 0x35ddd7f 10 0x135020130020c020006]⟩,⟨2,0x7605988df08119c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x964069a540fda90,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x17276c49d3c9bc88,0x110102011100,[.raw 2 0x35dfd5f 8 0x13502012e020004]⟩,⟨2,0x2a9d2d31a61ab64c,0x2001101111000,[.raw 2 0x3f5d57f 8 0x132020304013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5632.length) := [(0x1716461a3be6d8518,0,40),(0x8649ea2abe01fb8c,0,46),(0x1b6bf7bb4b1e772e84,0,52),(0xf1007ea7edff7318,3,13),(0xe6d4b7de9dd7178,3,40),(0x88bcc677522c6c2f8,3,49),(0x5687d26a4e42128a8,10,36),(0x41729c59b37ab9294,10,47),(0xa6231f20148a37a8,13,36),(0x27e0d04c1723b54,13,47),(0x1a3cb72cab91d844c,13,51),(0x8c791b55661b8eec,16,51),(0x102c5e9e18a7675a4,18,43),(0x177c252f3873c54fc,18,51),(0x939cab33b647930,21,24),(0x599c45ff15674a8f0,21,36),(0xb5cc88fc16651c8,22,24),(0x4f85e8fe045492c,22,39),(0x5cf714a6262e5a38,22,40),(0x2d49d020774b332f0,22,43),(0x6d5c08edafdd1a91c,22,45),(0x61c50086bfd664958,22,48),(0x3574f4bcc3a84b45c,22,51),(0x1b780aaa0fd50f38,23,23),(0x7be87bd699a19cb0,23,25),(0xf2bf6fea6afdbf20,23,36),(0x85cd1829b26735d8,24,25),(0x703e2acfe608f9fc8,24,36),(0x1dd00155f48c8778,24,40),(0xe95881fd688a06cc,24,46),(0x33d1fadded4c7e320,24,52),(0x362d9c2ea8be545c,27,50),(0x21425b547c801d3c,28,48),(0x41e8c87bb264d890,29,29),(0x1123c83390249fc8,29,40),(0x1b6dcb675f99c2ec0,29,47),(0x63089efe70e4ac18,29,50),(0x231b9020cf3629424,29,51),(0x3198b7ceb3410b988,29,52),(0x387e44caa2cc0458,31,36),(0x2932c07709866d4,31,40),(0x140ad84f0e627ffc4,31,51),(0x4310c5ae6e60037f0,31,53),(0x11b4be19947c5a9c,32,43),(0x3ba04c168591044c,32,45),(0xd3e2fbf029a87e34,32,48),(0x773e530e3b1b4804,32,53),(0x1a51aa027d8ca9e30,33,50),(0x1f0ca3871f23baf02,33,51),(0x39c36d48450dc1dcc,35,43),(0x1190652c6f837dfd18,36,52),(0x784c5aa17fd553b4,36,53),(0x1882a65ecbbc1ae2,38,45),(0x57b7151127cb5c4,39,45),(0x23723455c82fca41,39,51),(0x1af54b8ea95d6aec,40,45),(0x22635b5265691b6,40,47),(0x31013d93f06256f6,40,48),(0x801863a7c06c4cce,40,53),(0x20e38c0ea02f5098,42,48),(0x6982e9f2c656da288,43,43),(0x4a036383d7b0e5c42,43,45),(0xd72b804ce763e432,43,50),(0x256ffeaee55077ccc,43,53),(0x5c63853f4b5ca81e8,45,48),(0x8592d5130388a22d8,45,50),(0x54584847ce48ad621,45,51),(0x1e89541e327deb46e,45,53),(0x57baf6eae85a2123c,46,53),(0x31db7938f59aa9930,47,50),(0x8fdedd4e880333952,47,52),(0x9b61ab081a7322a4,47,53),(0x5925d0dac59ed384,48,48),(0x12a56131b1c2d22c6,48,50),(0x76e73ee00200605c,49,49),(0x45ba6fc9337f9371a,50,50),(0x3d847c6914a703fbc,51,51),(0xd92789ae0f60f82ca,52,53),(0x109d2fe12ed685386,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5632 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5632

namespace W113Vega13.C00.N5636
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5636
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5636.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1d9186822e6b714137ab003d47c1d8,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0x1df62ca26a21f7d41a6989f9f87da4,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,0x358006b7b6a9aa7a950ebac49bb8e,0x1001010100120,[.raw 2 0x1f777df 17 0x13601330130012e020901370224020306]⟩,⟨2,0x3d69a9be21dbd3e79c1dfa07b2eca4,0x1001010101120,[.raw 2 0x1f7775f 17 0x13601330130012e0403020b0137022404]⟩,⟨2,0x45f999eabaed6943f5c66378556810,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350131012c06]⟩,⟨2,0x2ac176e1fec46c59b50e632cabf540,0x1001010110021,[.raw 2 0x1f775fd 8 0x135020404012d02]⟩,⟨2,0x2d4a4713d1420306f5461002122ee,0x110101011120,[.raw 2 0x35ddd5f 21 0x1e3405310530192d01260c210a1a0a033c11013502]⟩,⟨2,0x10de1b19576245a7840ede64f28cf2,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩,⟨2,0x347ef78deb29d466e2cd8822508758,0x110101011021,[.raw 2 0x35ddd7d 17 0x1370224020306013601330130012e0209]⟩,⟨2,0xd3e8b8c2d94d4f4d0d0523a53e504,0x110101011020,[.raw 2 0x35ddd7f 10 0x1340203040135020204]⟩,⟨2,0x1e62fbe0f038aaf5dd2aaa431bacac,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020132020304]⟩,⟨2,0x16f919ce7640f1d0aaed0eef71c3d2,0x1210010000111,[.raw 2 0x1df7fd5 23 0x133020f380537142f052e052d0f2b0420041702111913]⟩,⟨2,0x1777fb50e15cbb0236a1a338c56d26,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1350131012c06012b02]⟩,⟨2,0x227d5aa689fd3692c3fff7c07349a,0x2001101111000,[.raw 2 0x3f5d57f 8 0x132020304013302]⟩,⟨2,0x5e39d7c0ff6e8fda53982e3616ff0,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x132020133020304]⟩,⟨2,0x1040d357430d3b78b7f00a0f07eac0,0x1011011200011,[.raw 2 0x1d75ff5 10 0x135020a020606012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5636.length) := [(0x141bddb5bc01f28659d3f341dbab80,0,15),(0xfc294e7da23096b9e0c57f5afe1024,0,25),(0x127ed8accd36758fc3377a5638bdec,0,40),(0x47b20f9782dbae5b2cc7ebe6f4ac7aa,0,52),(0x1861c6f53b921add954f17040edb880,2,53),(0x551d76a3460e2ca4ad0aa5cc90ad40,3,22),(0x16e0f4da48ae0f68a8f1db1201dba6,3,54),(0x99f312897374e555fbe330762545fe,6,56),(0x12b134e9e4ed0f7c47c66dec47b37a,10,40),(0x223d7859c0a23b63ddd7cf86609b4c,13,47),(0xc24aa445c434a9a0bdcccce568e648,14,36),(0xa7be704507fc890fc5172219858b78,14,51),(0x33d559bb28d6897b5089606a29856c,14,52),(0x9906914a235d6d8d582f896f27b60,16,49),(0x24797b2f209dd7200286a4a6c81e1a,17,51),(0x3c64e7b02fe7807987e53260a3df18,18,24),(0x20472bf8d0081dea136905c6b647e8,18,49),(0x4ec072739fe9a99fd5687e9dcfe398,21,48),(0x179e4a38f2c6ad01d6344a6a88062,22,40),(0x3eaf8cc6ea71fb435e5d790fb7b364,22,45),(0x87ee9a5d459299c0ef2da548ac048,22,46),(0x3e12fb6963ffa387a53643cb8296f8,22,48),(0xdbb3551b6a5cfb53c6e2217efce590,22,51),(0xf0ded2f4c024e51a7a6312ec365ebc,24,35),(0x1354452eacb751d50b7c02fa266dd24,24,36),(0xa7246ed885e9dbc22e4612158859c,24,40),(0x8fa68be255bed67cf83052e5c0db14,24,45),(0x3e06d3c6e04fa5f4c0128268feb00c,24,46),(0x2297f39cddf56dfa937552f449d1c2,24,50),(0x44c4bf13831060149cb8b9414f37e,24,51),(0xc20171c7640a347f6a862abdd33694,24,53),(0x3d98f9bb45838040d1e99bf3b66c8,25,40),(0x39e3b0515f9a26dfb80a42d2a1c6c8,25,55),(0x11ea8cdd87914ecf434fc038333992,26,50),(0x588758dee5a670c73ea7708d0c12e,26,51),(0x134eed180879f08f4afc265c65e96e,26,56),(0x1e8b241822c3f5b239d14dcb63612,28,51),(0x2f94fe61ec71801247b79c48e841d2,29,47),(0x285a7d71fc88f771cf6a131aa7dccc,29,49),(0xcbcea528abe4df311d92c32ea2940e,31,49),(0x6790872fda4454deacb6be4737c598,32,36),(0xd70a0065091bf3250bb9467a5737e4,32,43),(0x67371db5887f6fd9051212f16e0216,32,48),(0x2803b9ebac0da798d6cef9a76461d2,32,51),(0x77837ccde58a3cccdceee98295d6c4,32,53),(0x35292752c7e4e5326d6233766aca96,32,56),(0x9634ed6738e3e15e6f13cb4c353664,33,36),(0x8527a3838ea06971141bd13311a8a,33,40),(0x160204c42c4270ac3bd859e14dd08,33,43),(0x27f1b3dd55cb55efa0c0ecb6862f34,33,51),(0x7814aaf911ac071bd9834ba0644010,33,56),(0x99d88eda6f301b5fdd849654740a98,36,49),(0xa6bc86af47164ea2ff1e3df2f742a8,36,55),(0x4e2af91ab73b73fdf97ce21cca0d3,38,51),(0x2ae197b16a04aa275feb333f54b43,40,48),(0xd46bc0b23807c39ceb23dc0b6041f,40,55),(0x53e64deda5d875c13954e4c1269f26,43,49),(0xbbd183407e09c344ef8adcc2ad92f6,45,48),(0x45b5ef16045e8da196a58d937196c1,45,49),(0x19db8e3b708b59dd428a16cdc010870,47,51),(0x13abc9f9eaceec80e4098d574c9461f,47,55),(0x14758ac230e016145fbff347231f87b,47,56),(0x149419c258d9b041464e3b81d10a638,48,50),(0x7276d0c1c621cb631c2aec3dfd2386,48,53),(0x20eb3e9a276234cc08633e9badc8a02,49,56),(0x1103c8e6dff1d3005e5dd7f23989e53,50,55),(0x274da497cd2b751233b40aec548a0c,52,55),(0x25723367669bfb68f9984ef6c67341,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x31e44275bf309a9aaf5437e811c92c,![1,0,1,-2,2,1,1,-2,-3,0,-4,0,4]),(0x11f89ed30c72007abf55bf15bf3de4,![1,0,2,4,1,1,-3,-3,-4,1,-2,3,-1]),(0xb3ecb1392f7f9389246b2e4587e74,![1,1,3,2,0,-4,1,0,3,0,-3,0,0]),(0x3a96f64404db9e91cd177cbe781ce8,![0,2,-2,-1,4,-2,-2,0,0,-1,-1,0,1]),(0x2019d77bce7e2623d4953edd3ef4,![1,-15,20,7,-40,20,16,-4,-4,5,10,0,-7]),(0x9a97e449342314afcdecc540a80c,![7,-4,-29,-40,-4,10,29,6,-13,18,9,-16,28]),(0x1a8263d975b4fd4f841229cfbaab4,![6,-11,-1,15,2,32,-40,18,-14,9,-8,-22,21])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5636 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5636

namespace W113Vega13.C00.N5637
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5637
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5637.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1c5aa,0x110101011021,[.raw 2 0x35ddd7d 17 0x1370224020306013601330130012e0209]⟩,⟨2,0x37037,0x1001010101120,[.raw 2 0x1f7775f 17 0x13601330130012e0403020b0137022404]⟩,⟨2,8853,0x110101010021,[.raw 2 0x35dddfd 17 0x137022404013601330130012e0403020b]⟩,⟨2,95359,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350131012c06]⟩,⟨2,51375,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350131012b06012c02]⟩,⟨2,64648,0x110012000111,[.raw 2 0x35f7fd5 10 0x138020a040132020304]⟩,⟨2,1516,0x110101011120,[.raw 2 0x35ddd5f 21 0x1e3405310530192d01260c210a1a0a033c11013502]⟩,⟨2,29503,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩,⟨2,83598,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020132020304]⟩,⟨2,30451,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,0x1e997,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,59418,0x1001100111200,[.raw 2 0x1f5f57f 8 0x136020138020a04]⟩,⟨2,0x19063,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1350131012c06012b02]⟩,⟨2,5974,0x1011011200011,[.raw 2 0x1d75ff5 10 0x135020a020606012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5637.length) := [(13936,0,0),(27622,0,1),(27969,0,2),(28168,0,3),(27737,0,4),(28288,0,5),(27569,0,6),(27653,0,7),(27403,0,8),(27561,0,9),(27638,0,10),(27920,0,11),(28016,0,12),(43994,0,40),(0x52586,0,48),(0x1c2b6,0,50),(0x30262e,0,52),(0x118910,0,53),(14217,1,1),(27577,1,2),(27770,1,3),(27131,1,4),(27528,1,5),(28115,1,6),(27809,1,7),(27429,1,8),(28957,1,9),(28352,1,10),(27306,1,11),(27844,1,12),(14077,2,2),(28430,2,3),(28363,2,4),(27531,2,5),(27533,2,6),(27488,2,7),(28223,2,8),(26786,2,9),(27377,2,10),(28490,2,11),(27629,2,12),(15087,3,3),(27605,3,4),(27671,3,5),(27862,3,6),(26990,3,7),(27423,3,8),(26508,3,9),(27636,3,10),(29367,3,11),(26425,3,12),(19825,3,24),(0x68445,3,49),(0x14a045,3,51),(0x23cdf0,3,54),(13669,4,4),(28184,4,5),(27622,4,6),(27268,4,7),(28570,4,8),(27416,4,9),(27684,4,10),(28291,4,11),(27899,4,12),(14652,5,5),(27696,5,6),(27821,5,7),(25888,5,8),(27233,5,9),(26222,5,10),(28183,5,11),(28126,5,12),(13874,6,6),(28070,6,7),(27650,6,8),(28568,6,9),(28502,6,10),(27019,6,11),(28143,6,12),(0x21dcd,6,51),(14571,7,7),(28180,7,8),(28038,7,9),(28561,7,10),(26891,7,11),(26923,7,12),(15515,8,8),(26864,8,9),(28916,8,10),(27735,8,11),(27035,8,12),(14901,9,9),(27953,9,10),(26901,9,11),(28023,9,12),(14391,10,10),(27679,10,11),(26202,10,12),(0x2463e0,10,36),(85363,10,40),(55194,10,46),(0x3f5c6d,10,47),(86740,10,50),(0x234d1,10,53),(0x102c8f,10,56),(14213,11,11),(28568,11,12),(14172,12,12),(60264,14,50),(78366,14,51),(0x3d877,22,32),(0x5e136,22,35),(0xf05a4,22,36),(11914,22,40),(0x503e3,22,48),(0xc4838,22,51),(0x2e156,22,53),(0x876f4,24,35),(0x28338,24,36),(17768,24,40),(0x35dce,24,45),(86,24,50),(0x20b3d,24,52),(0xa2859,24,53),(0x2c94b,24,55),(4710,25,40),(0x3e49d,29,52),(31180,29,55),(0x26bc9,29,56),(92611,32,32),(0x83cc6,32,36),(0x24ea7,32,43),(0x2d8f3,32,45),(0x4c946,32,48),(0x18fc1,32,51),(18243,33,40),(0x1a1886,35,54),(0x1baade,36,48),(0x39ece5,36,49),(42997,36,55),(0xec32e,36,56),(20544,40,49),(12677,40,55),(3407,40,56),(0x25536,43,49),(0x6334b,44,51),(0xb9648,45,48),(0x97f74,45,49),(0x85aae,48,50),(0x119296,48,51),(0x130af6,49,51),(0x4285f,49,52),(0x73f82,49,53),(36423,49,54),(0x3c809,50,50),(0x108daa,50,55),(0x24801,50,56),(0x188267,51,55),(0x92c23,51,56),(0x58ece,52,55),(0x11f837,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(877,![2,13,-14,9,40,-17,-6,12,-11,-9,-6,-10,8]),(870,![12,-12,10,25,5,36,-11,-24,-40,-21,-35,26,17]),(497,![5,-17,-5,-3,-2,27,-3,40,-5,-22,3,-14,-22]),(63694,![1,1,-1,-3,0,-2,3,0,-1,-1,-3,3,-4]),(1133,![9,11,-11,-26,1,-18,26,-2,-6,-11,-32,30,-40]),(2456,![0,13,-22,-32,-11,18,11,8,-40,39,-11,-20,18]),(1483,![1,19,-4,40,-16,-6,9,3,-25,11,18,0,-25])]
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
theorem conclusion : AffineWireTree.Solves t5637 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5637

namespace W113Vega13.C00.N5638
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5638
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5638.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x400b8d4ae9386,0x1001010101120,[.raw 2 0x1f7775f 17 0x13601330130012e0403020b0134020004]⟩,⟨2,0x2ae56b764e10a,0x1001210101100,[.raw 2 0x1f7775f 12 0x1370136012c060134020004]⟩,⟨2,0x362710f78b0ba,0x1001010100120,[.raw 2 0x1f777df 17 0x13601330130012e020901340203020006]⟩,⟨2,0x9ab4ea97acc24,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350131012c06]⟩,⟨2,0xa2d0b8afcb34,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020404012c02]⟩,⟨2,0x1654e4359ad22,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩,⟨2,0xef81ddd08272,0x110101011120,[.raw 2 0x35ddd5f 21 0x1e3405310530192d01260c210a1a0a033c11013502]⟩,⟨2,0x27e14858ba08c,0x110101010021,[.raw 2 0x35dddfd 17 0x134020004013601330130012e0403020b]⟩,⟨2,0x1dd3a60c84716,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,0x167f5841e9fce,0x110201010011,[.raw 2 0x35fddf5 12 0x13402000401370136012c06]⟩,⟨2,0x33d19a5fe3f8,0x110201010010,[.raw 2 0x35fddf7 23 0x134020f370536052f021d021c02180216020e14000f13]⟩,⟨2,0x46706fffb906e,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x3e655bf0f8686,0x111021000011,[.raw 2 0x357dff5 8 0x12c020137020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5638.length) := [(0x7dd0818d56b8c,0,15),(0x288525c01c71c,0,19),(0xc799688e17cc0,0,25),(0xe90744b10c904,0,51),(0x143e75d649f900,2,18),(0xbf4c50e99354e,2,53),(0x38c8f999cd0e62,2,55),(0x95b1002fabf74,3,13),(0x34af9c301aabd4,3,26),(0xae9d2a6f8954,3,38),(0x1bcd5e096f7c0,3,40),(0x732600350b8,4,40),(0x2286475ca640c,13,13),(0x16b1df0f3cdd8,13,23),(0x3544366f944c0,13,47),(0x2910b2c5f004e,13,49),(0x17b8fda9fd210,14,14),(0x37684ea8aaf1c,14,22),(0x3c482ff7a2c,14,35),(0x50016d6b621ea,14,45),(0x29d639f3052bc,14,46),(0x201f9fb663322,14,51),(0xbe07abb2b0bb6,14,55),(0xe1670256b2c0,18,24),(0x12a90ef527d6c,21,28),(0x134d5718af44,21,47),(0xdc0b00bf2c0e,21,54),(0x12615693933fc,22,22),(0x37bd517b9e8c4,22,35),(0x111d36d351b02,22,46),(0x2cbe82ff652b2,22,47),(0x2032a864fd5e8,22,50),(0x1ee6849d673de8,22,55),(0x47a1b192f5814,23,29),(0x129532d9cef1a,24,40),(0x1d833cba78842,24,50),(0x18d36a30f61432,24,52),(0x223e1d46a593c6,24,53),(0x1e575f2c1a9aa4,24,55),(0x487f3a549ded0,25,54),(0x1f6e171036d8,26,35),(0x38bcada61829c,26,43),(0x8ed3a44f3881e,26,55),(0x195b58035d03c,28,32),(0x3e57c042acb0a,28,48),(0x4ca0334f32394,29,33),(0x32528b66f21bc,32,32),(0xa773d11ec136,32,40),(0x112368aa6b14c,32,43),(0xe6a1d75b7b33e,32,48),(0x7907a2e7f412c,32,54),(0x236bb349fd13ae,32,55),(0x243e073bbd94,33,40),(0x1e3558b6ea53a,33,49),(0x9590ff34ed3f0,33,51),(0x762295a1a1b1a,33,52),(0x11ba5e2cb4fc52,33,55),(0x22b550bd6e79c8,35,35),(0x15fa611e504e86,35,54),(0x3f9510f4107c,39,48),(0x75bade306a6a,39,49),(0x9ea815ce36cb,40,47),(0x20eaca72ba3ae,40,49),(0x40cea0788a9b,42,48),(0x99dc6bd25e371,44,44),(0x60fe36c440119,45,48),(0x2290e68c56fb37,45,49),(0xbdf03e4b70714,46,47),(0x45aca5da862f5,47,51),(0x22c53e8afbf44,47,52),(0x9ae41ae2e917a,47,55),(0x5c581be4a40e2,48,50),(0x3d844fedba28f,48,54),(0x55270bbb9ea9b,48,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t5638 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5638

namespace W113Vega13.C00.N5639
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5639
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5639.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2462a254dd09b22063ee,0x1001010101120,[.raw 2 0x1f7775f 14 0x135013101300203080134020004]⟩,⟨2,0xb6b02065e65bb1f7716,0x110101011021,[.raw 2 0x35ddd7d 14 0x134020302000601350131013006]⟩,⟨2,0x112ecd7fb73aa0d4fe4,0x1001010200110,[.raw 2 0x1f77fd7 20 0x135013101300601360132012b020a020302000c]⟩,⟨2,0xc537ca722c448cc81a4,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350131012c06]⟩,⟨2,0x58d244ea53c8817363a,0x110012000111,[.raw 2 0x35f7fd5 10 0x1360202040132020304]⟩,⟨2,0x590bbdcd32a915ffc,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩,⟨2,0xb587433d45d2dd8d796,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0xa18403c6fe5dcd5a4fc,0x110101010020,[.raw 2 0x35dddff 10 0x1340201350203020206]⟩,⟨2,0x39070ab5bbacf6c438a,0x110101011020,[.raw 2 0x35ddd7f 10 0x1340203040135020204]⟩,⟨2,0x217483e6216733792ae,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350131012b06012c02]⟩,⟨2,0x3d33d059b6175e4dd00,0x1210010000111,[.raw 2 0x1df7fd5 35 0x13302323401963232307d2f01962b0228012702263223141d1e1c0a1103c20302ac1b]⟩,⟨2,0x5ff8003c7c55587c4e8,0x1011010201110,[.raw 2 0x1d77f57 20 0x13501310130020a02030a01360132012b020008]⟩,⟨2,0x12b3f87084a2ce25bdac,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1350131012c06012b02]⟩,⟨2,0xa6d1fc1f0ed4616426,0x110101211001,[.raw 2 0x35ddd7d 20 0x1360132012b020a020302000c01350131013006]⟩,⟨2,0xe02bc48a5910a641cae,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x62d9264d1a9552858a4,0x110021000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x2d712f72f2bfbd78ec,0x100101211001,[.raw 2 0x37ddd7d 20 0x1360132012b020302000a013501310130020a08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5639.length) := [(0x3078e213333038a95f8,0,15),(0x2f7ee12ae498c54dd094,0,32),(0x4d86348f171e573914c,0,46),(0x2567a09d6b8a9add4e1e,0,50),(0x2c9c3be68344350bcce0,2,50),(0x478b9a0fdf45e833c4,3,40),(0x8e9a7991a6bd4f6bdbee,3,51),(0xe9a410308ddb8bbd8a8,10,31),(0x759f985c856296f51ac,13,29),(0x101378f56a9d006d628,13,40),(0x1d58b65f36b152ce0408,14,36),(0x509d4b11cbdc806a31be,14,50),(0x49b137b13df9db85b442,14,51),(0x1ed2bdc08c129c95cc16,14,52),(0x8f9d05016292fe7b9eaa,14,53),(0x7583085871b464b077ee,14,54),(0x12bed19b8e8cc9947dec,18,24),(0x1201247d6f8126c28c44,18,35),(0xa5b8c0d4ab72373d9f2,20,49),(0x83c6c0a1f853b426a18,22,22),(0x3999480e36f2804c4da4,22,24),(0x5e375630329199e7b20,22,36),(0x24646037e443df78858,22,39),(0x6ec13608de2a4e47d7c,22,43),(0x1d33acfaf6b4af88448,22,45),(0x1e65646919f614e809ca,22,48),(0x1e498b6e5c28569c3c72,22,53),(0x7d048c9cc0711c1583fa,22,54),(0x479c21b14fb86f45fc4,24,25),(0x55183b2045d77851980,24,33),(0x6105e487b6c5fc0ed5e8,24,35),(0x3ca8fff5b393d0c33bf4,24,36),(0x1fd21279a75e4927094,24,40),(0x277b4cc4d83692ee28c,24,49),(0x589285050d4a756ffda0,24,50),(0x63c2ea48c1bf46d2ed0a,24,51),(0x5a97868cf322602e705e,24,52),(0x3507d99b11d2a424a812,24,54),(0xf97d2618ffe654eb4e,26,40),(0x4e1b7d61a626ba2296e,26,50),(0x4e1b7d61a626ba2296e,26,51),(0x8379b61be1eadb962e,27,54),(0x6ef6cea45cc317e14e6,28,43),(0xc3eb904eb640354afd0,29,29),(0x34c2bd76f008d0b884,29,43),(0xe14eabb93a5babfd882,29,47),(0x267c2071e71c68922462,29,49),(0x64a809da53ea410b81c6,29,50),(0x56928d7e52143d225a4,29,52),(0x671e0edf6b6231fb9e0c,29,54),(0x1c8dbf19da31d9f6a3bc,31,32),(0x28578bfe3f4c59635a1c,31,49),(0x427655a5a8e3fd28f8a0,32,36),(0x23213f4158acb0939c96,32,45),(0xb9b423ed76d689b9fea,32,48),(0x6ef6cea45cc317e14e6,32,50),(0x2079a699eaa96739aa64,33,50),(0x84ecedb6c7a39f7473a6,33,51),(0x7e193d9cd0932d98c328,36,48),(0x619e470731cc46ec206,36,49),(0x1b42d2e2a5a1c24cf5f,40,54),(0x36ace14d0685b39fe83,44,54),(0x771586c680a66ff3cc1,45,49),(0x114e307162b69c3b39b6,47,51),(0x114e307162b69c3b39b6,49,51),(0x413e4592d69e0ea4f503,49,53),(0xd2b6a805b2eb05fca32,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1a07e354f39dcb9a2a20,![1,1,-1,0,1,-4,-1,2,4,0,0,-1,-2]),(0x7408df72191f0142588,![0,3,-2,1,4,-2,0,-1,-2,0,-3,0,3]),(0xad8799eb2dd32e0da40,![3,-1,0,1,1,4,-1,-2,-1,-2,-1,-1,0]),(0x2f9278a20cb432f0e4a,![1,-2,-4,-1,3,0,0,-1,4,1,0,0,-3]),(0x50cc6fc4cd0c92a722,![8,-13,3,40,4,-13,7,-4,13,-10,23,7,16])]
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
theorem conclusion : AffineWireTree.Solves t5639 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5639

namespace W113Vega13.C00.N5643
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5643
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5643.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x131f089c2dd2b6497a54,0x1010210101100,[.raw 2 0x1df775f 23 0x137020a04053705320a2f052b0221061d021a0a0c0f11]⟩,⟨2,0x3c3bf11273d6801592a62,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x1ddaf56eec7da0c9ce794,0x1001010100210,[.raw 2 0x1f777f7 10 0x130020c040136020004]⟩,⟨2,0x96fb5415446d11fa58e8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x726624f27b76abdea34,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x3aa4a724bbba7547a432,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1486d94b14e85c587fff0,0x110101011200,[.raw 2 0x35ddd7f 25 0x1360205370a340a3305320a300221021d0219021602131415]⟩,⟨2,0x7aa745e4ec601e0db878,0x110102011100,[.raw 2 0x35dfd5f 8 0x13602012e020004]⟩,⟨2,0x2256c22c548dae2b1a874,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13702322c012902842328203e1d141a141614130a0d01cd13]⟩,⟨2,0x5f8a121ace18743f1de6,0x2110010001111,[.raw 2 0x35f7f55 8 0x133020304013202]⟩,⟨2,0xbe467e90e49780347f54,0x1010101210,[.raw 2 0x3f77777 14 0x130020304013601330132020008]⟩,⟨2,0x912b72195496f54ce40,0x101201010011,[.raw 2 0x377ddf5 23 0x53705320a2f052b0221061d021a0a0c0f110137020a04]⟩,⟨2,0x8a9138fc0e8fe0ee2292,0x111001210011,[.raw 2 0x357ddf5 25 0x322c012902842328203e1d141a141614130a0d01cd13013702]⟩,⟨2,0x14079a6fbe2894947f50,0x1101110200,[.raw 2 0x3f5d5ff 14 0x136013201300200080133020304]⟩,⟨2,0x21f33270e2489616f467a,0x1001012100011,[.raw 2 0x1f777f5 8 0x12e020004013602]⟩,⟨2,0xa8a9cd989ce4ddbeb938,0x1110010001211,[.raw 2 0x15f7f75 14 0x133020304013601320130020008]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5643.length) := [(0x44106733d261cf0d05910,3,24),(0x7f76c16de263bc50ce9dc,3,26),(0x26285aba61b19733965d2,3,38),(0x306df25e7975cc491178,13,13),(0x1ae48a55f9f4148f90440,13,25),(0x21da10a415aee2ddf377a,13,46),(0xc6e4a3aed8e90574eaee,13,47),(0x134ac424d23fddc403ca0,13,51),(0x63bf26e9b74cd91ea0d0,14,35),(0x1f8876afba02dc924cbe0,14,45),(0x1037d670c8467968d870,14,51),(0x15881f431e77ca0a55284,16,51),(0x3d58a8b116b1c525a842e,16,52),(0x418f8a04b06cb86773b8,17,29),(0x59704ff96aa78f9f2824,17,43),(0xd44c86c233cb0d680620,18,24),(0xf5e5131163a41c1b88d8,18,26),(0x93bf1adfe41da714c930,18,49),(0x15e88cc32e623bfe34fbc,18,51),(0xc7161093e992138cbd22,19,43),(0xb8ac6b96c7a709a1b3a2,19,54),(0x115a08f80b914f92df864,20,22),(0x4d62ec2daf37709a2fb0,20,45),(0x35454b18d29beadebca0,21,47),(0x2ff584f94587d321909ec,21,55),(0x2b5dc567284606b91c,22,24),(0xbf63357b299ca7341c,22,29),(0xade889ec937918b4f3c,22,31),(0x592575f6fc55044a5f2,22,39),(0x382f0d02f254f5e25b8,22,40),(0x383e76d7afa120868e60e,22,47),(0x1eb979ba053646af3bb54,22,51),(0x336f556eccd8bf60fa254,22,52),(0x1eb547ca034ce6cd282,23,55),(0x26df5a0b956c86f947052,24,46),(0x60e5291dd60b717221e9c,24,48),(0x11a35d2f2cf5fa0df54e,24,50),(0x13c34d6ab4c39f49defe,25,40),(0x235c289067dccf8e5dea,25,47),(0xc17d1eba859bf0af8f5a,25,51),(0xe1e8b9b138aed5e38580,26,43),(0xa814abdcc50511310120,26,47),(0x1c34af74f58c1e034fe9e,26,51),(0x6f46d08506949ce5baa8,26,52),(0x353c6d7c6955431045e80,27,35),(0x54f856e85631044154f70,28,29),(0xff495ec380bcadaa1ca6,28,54),(0x170619e4bf065efd5f860,29,29),(0x1eb16aaf9ecbda5f98f6,29,39),(0x1e7c536be5e5f7d25754,29,43),(0x722d8109a8a8dbef44c5e,29,45),(0x6682e40f6a2d552b6e6f0,29,48),(0x7df9df98fcaadf27654c,31,51),(0x95b2e085d216bc0174e,31,52),(0x3abddbcba7688b7c5a78c,31,54),(0x8cfe8e8ea89ccae1f6b4,32,32),(0x868495009cf872cca30,33,40),(0x69a44468726f9505122,33,45),(0x179e24d2ee068d9463196,33,49),(0xaa0c542d8f0be8919a72,33,51),(0xeff845a4e127164944ee,33,54),(0x17ceb9e4a4cd5a6b11898,35,38),(0x16b1b2e87327249bcab6c,35,40),(0xa9a7ff212077cf72a48c,35,42),(0x8b5cdb118fefa1c96ad,38,48),(0x6ebff86585292cc4626c,38,55),(0x5a6a5cb05f96e3600873,39,48),(0x492d4fa908c6b6f04b92,39,50),(0x4545bc571881c45fb6b0,39,51),(0xc7e3fe838d039fb0beeb,40,55),(0xbdc7a1224b0d6f2e93ff,41,52),(0x216e7ef9cfc953d90bee,42,48),(0xfbb112b6371d6b04e1c,42,52),(0xfd4280918d4692bf89d,43,43),(0x308f015d24bcaeb3d2eae,48,50),(0x4749c7bedbc1b8388bc27,50,50)]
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
theorem conclusion : AffineWireTree.Solves t5643 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5643

namespace W113Vega13.C00.N5644
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5644
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5644.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x585a0ebfed8508e7c7da,0x1001010100120,[.raw 2 0x1f777df 12 0x130020c0401370224020306]⟩,⟨2,0xa3bceb30f81eec3f9eae,0x1001010101120,[.raw 2 0x1f7775f 12 0x130020c0203060137022404]⟩,⟨2,0x8624e5b1ebf43f4de274,0x110101010021,[.raw 2 0x35dddfd 12 0x1370224040130020c020306]⟩,⟨2,0x40498f090921a5b14546,0x1001010100210,[.raw 2 0x1f777f7 10 0x130020c040136020004]⟩,⟨2,0x19d729017c860424a7ec,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0xefa6d2b98b2c89a4c0b8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1b5be7226b92c3fc4e00,0x110101011021,[.raw 2 0x35ddd7d 12 0x13702240203060130020c04]⟩,⟨2,0x240bcea11911b2ab9778,0x2110010001111,[.raw 2 0x35f7f55 8 0x133020304013202]⟩,⟨2,0x137decb8dd6feb1f9870,0x1000110101120,[.raw 2 0x1fd775f 12 0x1300224020c020308013702]⟩,⟨2,0x32fd7b512d6a4ca1ef54,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020132020304]⟩,⟨2,0x2697d05165b45428d872,0x1210010000111,[.raw 2 0x1df7fd5 34 0x13302323732367d321930642f4b2e01c82b03280227141d1e1c0a1802de0302ac1b]⟩,⟨2,0x14d844bb13c8bc32aa80,0x110010201111,[.raw 2 0x35f7f55 23 0x13601330130012c022402230222040302000213013202]⟩,⟨2,0x40ef7552dd21000c90ba,0x111001010021,[.raw 2 0x357ddfd 12 0x1370201300224020c020308]⟩,⟨2,0x31fb45259162ce705516,0x110102011100,[.raw 2 0x35dfd5f 8 0x13602012e020004]⟩,⟨2,0xca64be32e11e053e45a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xc0fd35b6aa4aa0c264a,0x1011011200011,[.raw 2 0x1d75ff5 10 0x12e020a020006012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5644.length) := [(0x2aedc5712817d062aa138,3,26),(0x463327f58d506bd872548,3,49),(0x745913a2bae9af0d6bf8,13,13),(0x28ffb0e2c79f1254185c,13,29),(0x227c40c8b655335326e46,13,47),(0x989ae2d523a2c58baa98,16,51),(0x14553a1cc9d2df3c8fb1a,16,52),(0x1bf79156bcaff7545f7e,17,46),(0x42ebc1a5c905ce9437e0,18,24),(0x6d00b7f0998dbf14c07e,18,49),(0x90b3d06048b2b6d8c76,19,50),(0x2b2550ca42349ddaf20,22,39),(0xe7bde280703997a8b56,22,40),(0xef9853f6ff0d147a136,22,45),(0x134b174fad4468508dfda,22,46),(0x7e8bfcfc0ae61ef16d74,22,48),(0xeb8cb4eca473de062df2,22,51),(0x7f910232ea85b79c0dc0,22,52),(0x23f33938ea3d77478e58e,22,53),(0x191b4cd7c66f1d2b5ca4,23,50),(0x11c41720f816e80f9488,24,29),(0x2527048f1180ba4f9df50,24,35),(0x177fa4e334878e40b38b8,24,36),(0x1ac705db8071bf0a4ad2,24,40),(0x8f896d96303d1b5d7faa,24,46),(0x934728abc638759e7ac8,24,47),(0x113050b7357ad1b18422,24,55),(0x1afcf36470e39662f27c,25,25),(0x2bfbe6c8bf9c16aeaeb94,25,36),(0x9386d191a7922fa83c98,25,50),(0x148b15ed2b9e181f5570,25,54),(0x1f2fc9394ee725a6b1140,27,36),(0x3037d6539880fec77dfc,28,48),(0x8d12001c0b43c6c6854,29,29),(0x8b5b4a81edf790c7634c,29,36),(0xa3f75224838be88d4e2,29,40),(0x3b9a3c0b5288ea959fce,29,46),(0xd81973212b6f7659060,32,32),(0x275e28e4383d36d41bf7c,32,35),(0x1d39a45a61416da552f2,32,45),(0x37d7606506d591cb4d2c,32,48),(0x51d5862f0f32e9b0790a,32,52),(0x8ef0760ee909c6a964ac,32,53),(0x4d1803563eed298cf2cd8,33,36),(0xe7b2aac1fc828ebd8e0,33,40),(0xe1bd3f49e33b52f7d84,33,46),(0x173949408a85b5c1ba7f0,33,51),(0x1288a99a82d80ca5d3180,34,48),(0x35fb6f493d44a0473e0d2,35,43),(0xb4368dec347aa44b46862,35,52),(0x28414b61a0af0e07f3c2,35,53),(0xda1a6a5c9d6bff3c9068,36,38),(0xd98d9ac645dcad7792,36,41),(0x285ceff7255c64a6146,36,42),(0x415da8c082edc70201d,38,45),(0x10294752a72f2606deaf,39,45),(0xcd391a07ee472ff52bd,39,48),(0x6931e46966e8ece67ed,39,51),(0x419c7a00a2ff9c13891,40,48),(0x2eba1456b134e27d61f,40,52),(0x1e78fd876aefbcc42281,40,54),(0x7760daa263e110a581b,42,50),(0x9d73ac57f4c87cba86a,42,51),(0x1d9c752894995816211a3,43,43),(0x4315eb936ebcd40921bac,45,48),(0x320829b9e9361ada6f4fa,45,49),(0x14d410dc7c39224046b2,46,48),(0xa95c91b9b2c851069b1d,46,50),(0x3d12c3f91d62726e5cfd6,46,52),(0x1c44ca7202ef4c0f6e655,46,54),(0x5a54dc3b947acaa1eee2,47,50),(0x41c8e304079e18e468e9f,47,54),(0x79a6b0e9c638f2dc65c5,48,48),(0x2da9541652eebe048cb41,48,50),(0x19425884e71ef6dc893fc,49,49),(0xc561716d07ea3ce33800,51,51)]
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
theorem conclusion : AffineWireTree.Solves t5644 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5644

namespace W113Vega13.C00.N5648
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5648
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5648.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x23c4c3565288082ad4,0x10120101100,[.raw 2 0x3ddf75f 21 0x1390203040a2f052b022102190218040d140c0f0f]⟩,⟨2,0x35bf5b06375b1cc86,0x10210100100,[.raw 2 0x3df77df 23 0x13902053605320a2f052b0421041d0218280c1e030f13]⟩,⟨2,0xd6b8e1fac70ee4ea0,0x10210101100,[.raw 2 0x3df775f 23 0x139020304053605320a2f052b0421041d0218280c0f11]⟩,⟨2,0x1d1953af55cdded03c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x11370408c5c20131d2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x38ee73fe4fb6b1d5a,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020136020a020606]⟩,⟨2,0x3ca360f56139635ff0,0x1010100210,[.raw 2 0x3f777f7 8 0x130020131020004]⟩,⟨2,0x16348a8716b8b91a4e,0x110101000210,[.raw 2 0x35ddff7 8 0x138020134020404]⟩,⟨2,0x1b6d72548702c07a66,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020136020404]⟩,⟨2,0x621f6422fcbc7198,0x1011011200011,[.raw 2 0x1d75ff5 10 0x136020a020606012b02]⟩,⟨2,0x1093196e03f36e26b4,0x1001010111201,[.raw 2 0x1f7757d 8 0x134020404013802]⟩,⟨2,0xe73c9c69a27590352,0x1210010000111,[.raw 2 0x1df7fd5 32 0x133027d321930642f322e192d01af2b022803263223281d141c039003029319]⟩,⟨2,0x158a1eac3705fc9cd4,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020132020304]⟩,⟨2,0x6f12b981eb855110,0x110210001111,[.raw 2 0x35f7f55 21 0x53905360a33052b041f041d02181e030f11013202]⟩,⟨2,0x769cf51782c185546,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040136020604]⟩,⟨2,0x1002af511f10bcd7f6,0x110101010120,[.raw 2 0x35ddddf 10 0x1380204040136020304]⟩,⟨2,0x236adbd37a566511a,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013602]⟩,⟨2,0xe0a1b36b2779dad28,0x1101201011011,[.raw 2 0x177dd75 23 0x53605320a2f052b0421041d0218280c1e030f13013902]⟩,⟨2,0x2701181b80209ff80,0x1001010101021,[.raw 2 0x1f7777d 10 0x1360203040138020404]⟩,⟨2,0x1aa0402b050c6dd776,0x1001010101201,[.raw 2 0x1f7777d 8 0x134020138020404]⟩,⟨2,0xd0cc0e4959ac3674,0x101201010011,[.raw 2 0x377ddf5 25 0x53605320a2f052b0421041d02180a0c0f110139020c020306]⟩,⟨2,0x8fc5d3f582d5c8cba,0x1101021010011,[.raw 2 0x177ddf5 21 0xa2f052b022102190218040d140c0f0f0139020304]⟩,⟨2,0x1b82ae976227d3c888,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5648.length) := [(0x102f17e3dda6026b510,3,13),(0x51b1be80d31a2dcd8,3,38),(0x125674f617b4b0a8ba,3,40),(0x383ff03573dd001d08,12,33),(0x3545dc393d48a55f64,13,13),(0x1af0bc5ee6ab02c52,14,47),(0x35713116c3989c19f0,14,54),(0x4f8be477a75bd63b22,16,49),(0x5862d7470b75a83c0c,16,52),(0x1f36068ba51b38b66e,16,55),(0x1f2c71282d01591e70,18,43),(0x16bf15f5377d4d0d24,18,50),(0x30b8eb0ffb937bb510,20,57),(0x6a05f78714e754ead0,22,24),(0x6f1be22bd3dcb9ec06,22,47),(0xfe8d07ad254355fc4,22,53),(0x2af7a9764f0697448,23,29),(0x25b02c428749dc72fa,23,50),(0xde077d89e287cbf5c,24,28),(0x94afcd8dbfd701f18,24,35),(0x1678521c5f7f0fc0ae,24,56),(0x948fe9d3e4a63dc8a,24,57),(0xce2a16a4135ca4398,25,29),(0x1a8e976cb87312ef3e,25,43),(0x1274df0b7225eeae9a,25,49),(0x130ff54e922a4f5f0,26,29),(0xc17cefa31389e629e,26,49),(0x156d56fe71781bdb1a,26,51),(0x260831d2e01c2bb1b2,28,47),(0xbf5c9fef0d7929b48,29,29),(0x4f666520b3e87619ca,29,47),(0x45f962be1ac95b529a,29,48),(0x52e0fd6c3cb691024a,29,52),(0xb9b176524e8fb43e0,29,55),(0x3e4741b630e70797e4,29,57),(0x16c51ea9729ad397c0,31,45),(0x3ece7d858acc6c9fa,31,57),(0x66c59f7c6cc0f6eb84,32,36),(0x660c3b8096295c1d3e,32,43),(0xbfd899edf4b9b2694,33,40),(0x785eef0a51cd00d120,33,45),(0x63773f86149caeb202,33,51),(0x520fe3937c687a4c58,33,54),(0x9f27be5f2cea0e0dc0,35,43),(0x15d08a7f2c55fe5ff80,36,49),(0xa12827859ea71599f,38,47),(0x4fb1684d99fd4021a,39,48),(0x34539b1e7f68910e3,40,47),(0x54a9c983368db60d0,40,52),(0x3285e802d2c576c15,40,55),(0xe00630cd1c6c29cee,40,57),(0xa5e1aae532db659165,43,43),(0x294607b96c23b13ca2,43,50),(0xfefe102493f3e844,43,52),(0x174b182b5c9e096525d,45,45),(0x35fec08efdccffb3b7,45,55),(0xa419cc1432adb38c5,45,57),(0x5cab84ebd239615abf,46,48),(0x5ae00a73d96035aeb0,47,48),(0x4499811eae3d9dfd96,47,50),(0x64f39aa98bd2b71ea2,47,54),(0x26cd74b2ab314a2935,48,48),(0xc751f49a422519916d,49,54),(0x8d0ec855c29975400c,50,50),(0x75af924d6325d2eef1,51,51),(0x24163111f50018e3e1,51,52),(0x1c4e56544649cb6bf06,52,54),(0x107499adb510f4271e2,53,57),(0x49be04962b2d4a85d0,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5648 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5648

namespace W113Vega13.C00.N5651
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5651
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5651.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x3caad3bf6179ab8785240a,0x1001020101100,[.raw 2 0x1f7f75f 10 0x13b02012c0224020406]⟩,⟨2,0x377579aedb74440268f5ea,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b02053a053905380f360533052e0f2d052c0128060e060d2d17]⟩,⟨2,0xdcab32542d38e54634a8a,0x1000120101100,[.raw 2 0x1fdf75f 10 0x13b022404012c020404]⟩,⟨2,0x3c46800b0e646d03751bba,0x1000210101100,[.raw 2 0x1ff775f 24 0x13b022404012a01290128012701261421461d141a01af11]⟩,⟨2,0x17b8c3b63d652007129b98,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13b02240432300129028423142114202a1d141c141614131e0d01cd15]⟩,⟨2,0xbe3a824404b02107bd3de,0x1001010101021,[.raw 2 0x1f7777d 10 0x1360203040138020404]⟩,⟨2,0x292d5e9eed735ddde0acdc,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13602012a012901280127012614214620141a01af11]⟩,⟨2,0x23c5fb45ceb5f1618c7556,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020136020404]⟩,⟨2,0x101083412c150e2ec5b18,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1330132012b06012c020304]⟩,⟨2,0x8f8ec266af53ea04648b4,0x112101010011,[.raw 2 0x35dddf5 22 0x12a01290128012701261421461d141a01af11013b02]⟩,⟨2,0xe99919096d3030a2baae8,0x110101000211,[.raw 2 0x35ddff5 10 0x138020004013b020404]⟩,⟨2,0x929718eea53d04a2894c6,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0224020406012c02]⟩,⟨2,0x7ffef05f9946430dd0990,0x110101010120,[.raw 2 0x35ddddf 10 0x1380204040136020304]⟩,⟨2,0x30f6ce3fb5970c05c9e508,0x2001010100011,[.raw 2 0x3f777f5 6 0x13602013102]⟩,⟨2,0xfb51396b97de2f85d6b10,0x100200111100,[.raw 2 0x37ff55f 14 0x12b02013a0132012c022402030a]⟩,⟨2,0x7266522c6af17a5343860,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020132020304]⟩,⟨2,0xf2e28257fbcc7a415d60e,0x111001210011,[.raw 2 0x357ddf5 29 0x32300129028423142114202a1d141c141614131e0d01cd15013b022404]⟩,⟨2,0x43b3fe0807b34cc2be24a,0x110210000111,[.raw 2 0x35f7fd5 14 0x13a012c012b0224080132020304]⟩,⟨2,0x22d6d07ec992a0427f7e2,0x112010000111,[.raw 2 0x35f7fd5 12 0x13a012c012b060132020304]⟩,⟨2,0xa18fce4bf79815c8c1fc,0x100210000111,[.raw 2 0x37f7fd5 16 0x13a012f012b0224080132020a020306]⟩,⟨2,0x440232957bf2c528ab986,0x1001011200010,[.raw 2 0x1f75ff7 10 0x12e02012b020a020006]⟩,⟨2,0x7ff5aaa7b47dc166b104a,0x101021000011,[.raw 2 0x377dff5 12 0x12f02013b0224020a020408]⟩,⟨2,0x45bb513cb4f4153dcc4e,0x1110010000211,[.raw 2 0x15f7ff5 19 0x133020a3b0532053004210220021d02170a0f]⟩,⟨2,0x109d22a15c11f077ca462,0x1110101011021,[.raw 2 0x15ddd7d 10 0x1390224020a06013002]⟩,⟨2,0x1e4d82796f4a033a367dc,0x1100101011021,[.raw 2 0x17ddd7d 10 0x1390224040130020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5651.length) := [(0x97bc3df6b0fb1247e606c,3,38),(0x2d9dd3c52b00ab5f7316cc,13,13),(0xced36ed502993ed9a7b58,13,22),(0x9e291ae0bc82f4a6b8a54,13,25),(0x10a71a7f80f6edb1c66160,13,31),(0x4a4e6a912e28b5105cc8,13,40),(0x5a79605af35d6c88fb594e,13,57),(0xba4af91a7978f087d49bc,14,16),(0x17e6934c14452bc5482060,14,31),(0x48c76ea26a663b1471bb46,14,51),(0x1b27eaa8160edbf7cdd390,15,15),(0xd20ece2afc7de3be033c,15,40),(0x7cdd11f78ee83f2f83c18,16,22),(0x9fd26f28b201179458200,16,26),(0x37bf606b7bb0edb0667398,16,33),(0x75e8eeb575180afe4d3e8,17,18),(0xde8019462baa436d5c22,17,57),(0x1d933d30e663aea8eac1c,18,24),(0x1609a7162116e24645a244,18,33),(0xa0a5208bb8d28dd3b8ef0,18,49),(0x670981fd38f28df318384,20,21),(0x29b233beb31e2e3f6056,20,40),(0x1d68e3faf9d974f940ab4,22,22),(0x15d38ffa55f5b13c6b894,22,25),(0x217cda5dddb8f1a5ca298,22,26),(0x46cabae813c6126725ce4,22,31),(0x5984dfaf4c8d4787a63a,23,39),(0x4779eda29acc5cbebe40,24,28),(0x92acfd9413ea9ff8426f4,24,32),(0xf45a81f99f0e7114cb66,24,39),(0xf3c29d9cd1982b9f6be,25,40),(0x3aa4cab274a661822ea26,25,41),(0x45dae5e2a4a204c425474,26,26),(0x2fe5ec800463a7937e66e6,26,51),(0x5f6725d62c3c9fd4f51a14,29,29),(0x4fcbbddd176eccf63f6f9c,29,32),(0x21b44bd9c1dab6d654f1a,29,41),(0x5f96012d47ed3a8d8f652,29,42),(0x227e9465385dca841ad7e8,31,33),(0x1b6f3d21af75f756a3dda,31,40),(0xec6dcf4172d79e63f9b04,32,38),(0x127688038aa588c8a0c18,32,40),(0x6eec04bbefcb914c98c5e,32,41),(0x3f34b9ea58c58a0c0b9f2,33,39),(0x57a5f0ef0070af4f4f9b4,33,40),(0x25153ae312718d7219a89e,36,38),(0x1c94f6ec5fec293c6ad06,36,42),(0x697e86b49bb37616bf41,38,43),(0x10b03de20a006f1389342,38,45),(0x21f63119c3753c1381129,38,46),(0x1b1138a03bb7225eef8107,38,54),(0xef591448c43c3e0c584d,38,57),(0x112a5a7ac5dce3dc1b5d8c,38,59),(0x2eb4f8edfde1191a87d07,39,49),(0x47f44fa427387b75d4e15,39,53),(0x20a18a7a4978c04a39e16,39,58),(0x7fca3dbd6dbb7f28f91bc,39,59),(0x22e25eee08e9128c6fe3,40,40),(0x233fcd07c0b88f10c67f,40,53),(0x7091930f0cb8bf188d220,40,55),(0x318c66849ec5b88e38abe,41,46),(0x37ebe79ff07cdacd2330a,41,47),(0x1027e680f62339930854f,41,50),(0x21994c86b27e79cca9fd44,41,59),(0x209d2afc289803fa5a110,42,45),(0x4d9b900c7491f47a8716d,42,58)]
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
theorem conclusion : AffineWireTree.Solves t5651 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5651

namespace W113Vega13.C00.N5652
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5652
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5652.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x856364ac211a96c5a5cf08,0x1001010100120,[.raw 2 0x1f777df 10 0x130020c04013b020304]⟩,⟨2,0x3dcfe9b7de1bcc93ef2c80,0x1001010101120,[.raw 2 0x1f7775f 10 0x130020c020306013b02]⟩,⟨2,0x1e1973e0dd91836692ac9a,0x1001210101100,[.raw 2 0x1f7775f 16 0x13a013601350132012b02030c013b02]⟩,⟨2,0x90301873f27edd1870cb92,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b02053a053905380f360533052e0f2d052c0128060e060d2d17]⟩,⟨2,0x2b786a0e02e5f0e4978c66,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020136020a020606]⟩,⟨2,0x403497eed2f49e61e501ec,0x1001210100100,[.raw 2 0x1f777df 16 0x13a013601350132012b0a013b020304]⟩,⟨2,0x2f11387945bff6f2e3e596,0x1001011200011,[.raw 2 0x1f75ff5 10 0x136020604012b020a04]⟩,⟨2,0xbc18859e1108c1eb92bd4,0x110101011021,[.raw 2 0x35ddd7d 10 0x13b0203040130020c04]⟩,⟨2,0x48ae9cad45b56edb075f68,0x110101010021,[.raw 2 0x35dddfd 10 0x13b020130020c020306]⟩,⟨2,0x48392856351866f1fd2244,0x110201010011,[.raw 2 0x35fddf5 16 0x13b02013a013601350132012b02030c]⟩,⟨2,0x1768de97dcd7caa0dc1778,0x110201011011,[.raw 2 0x35fdd75 16 0x13b020304013a013601350132012b0a]⟩,⟨2,0x233d763c60f3fa2fdfc884,0x110101000120,[.raw 2 0x35ddfdf 10 0x1380201360204020306]⟩,⟨2,0x8d70cf022d92d7ae0da410,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020136020404]⟩,⟨2,0x367670768061650efa23e4,0x110101000210,[.raw 2 0x35ddff7 8 0x138020134020404]⟩,⟨2,0x1d392f00b7f8e567c515e2,0x1001010110021,[.raw 2 0x1f775fd 8 0x136020404012d02]⟩,⟨2,0x3a77210fa6f87d89aa43de,0x1001010111201,[.raw 2 0x1f7757d 8 0x134020404013802]⟩,⟨2,0x4fa1c5d9204d08b1e95644,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013a020604]⟩,⟨2,0x4e835a7de09c0475f21a02,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x905e99523c1da0d7cbb6d0,0x1211011000011,[.raw 2 0x1d75ff5 27 0x53a053905380f360533052e0f2d052c0128060e060d2d17012b02]⟩,⟨2,0x120f3c5b70d076ac9166ea,0x1201011000011,[.raw 2 0x1f75ff5 10 0x12f020c04012b020a04]⟩,⟨2,0x1d135b8410d714d3985352,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020132020304]⟩,⟨2,0xdc3cd78ab76dabd4ea1e8,0x110101210100,[.raw 2 0x35ddddf 32 0x323b3c3a5f33643232300a2f322b02280a246420101b121901c3190136020304]⟩,⟨2,0x6712e7c30123eb43894db0,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13602012a012901280127012614214620141a01af11]⟩,⟨2,0x1717a9d5cf9b4ed032735e,0x112011000011,[.raw 2 0x35f5ff5 12 0x12c02013a0132012b020308]⟩,⟨2,0x6d6ebf8519ec9770c407a,0x201011000011,[.raw 2 0x3f75ff5 8 0x12f020131022204]⟩,⟨2,0x3156db73558cc94ed615de,0x1110010000121,[.raw 2 0x15f7fdd 12 0x13302013b01320130040308]⟩,⟨2,0x922cc0a3d8419c7b6fba8,0x1101001011021,[.raw 2 0x177dd7d 10 0x1390201300224020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5652.length) := [(0x1fe7703a931763d3af18ae,3,38),(0x358232fc9e029085c17ca6,3,40),(0x29978ae3e4b1ebf0fabfc,13,13),(0x86e0e231e5f07d3e79564,13,24),(0x780a71a0d8a9c4301d9adc,13,29),(0x3acf469edc3e93c734aea8,13,47),(0x55b46770aecf8956247904,13,57),(0xc90c373c3a96acf5d2ce38,13,58),(0x113ba67c982e62f6fa7d28c,14,36),(0xa0d189195ef5249e7c1772,14,58),(0xe174c368c26e8bc936abf6,15,43),(0xa6ebf974fa8c67874fc050,15,52),(0x252fca3e3198f0431e2764,16,32),(0xb033f9799d5a41c0a52d86,16,49),(0x9956861fc87dda5a2e9a6c,16,52),(0x587c29821995965d60ede8,18,49),(0x2dc0d761fbbccfd3e7bd18,20,52),(0x3cd337821a8bdc28398e8c,21,46),(0x1deabc92662f9dffa3f99a6,21,54),(0x946c29a1400100fc7b417a,22,46),(0x2ea4a54245d95fbea51926,22,48),(0x78d869d63f1fcb2150b9e,23,40),(0x2638d46d82b6635a86aec4,23,50),(0x208bdeeb2504310b6b7e6e8,24,35),(0x67dba1e599e421412cb3e,24,38),(0xc5481f67f8269d89c207a,24,40),(0xd79cf6ea77be1391ccc244,24,49),(0x4a20cd41f5e33ebdb8bb00,25,29),(0x76b98ea79b2d964a49a2fe,25,54),(0x105321de8214a82adfddbce,26,51),(0x2d993dbdf22dc6322bcfe26,26,54),(0x201bb2e371ef75ba9915b24,29,36),(0xcc079af6a8b2e6f7faa0e,29,40),(0x16895922d21dd81e53cb304,29,47),(0xea0ca20adec22aad9901ac,29,53),(0x2680a3c80aa4062c2d96c,29,59),(0x145a0237724e77624a55672,31,45),(0x5cb9695c143796eec4746,31,49),(0x265df73198a9125039a7384,31,58),(0x1021849bba4f953c384de58,32,32),(0x6b333e352bf93e98fe6a2,32,40),(0x45959acf42b2a9984a868a,32,48),(0x19ada9fecdd4ed4283f6e94,33,36),(0x7c9daf753c2bcd1664642,33,40),(0x424d71e7e88a56bd4efb2c,33,51),(0x1b4bf192aca3747ec8095a,36,38),(0x22d4cfa7703cdd43f1946,38,46),(0x680403e22deeb4380a52c,38,50),(0x7c8646d70c66698328ec06,38,54),(0xc98b1665786cf2109e99f,39,45),(0x115ae71013f570c04184bf,39,48),(0x9eb54437f2b3a946a8e92,39,49),(0xbd3bee6fdc41799932923,39,50),(0x3ca35e2fb15f4b48f5b16e,39,53),(0x285dbdb0b62cbdb3e1f210,39,58),(0x130be2b1075354f1828abd,40,47),(0x8ff21fc901e215b7033bf,40,48),(0x94e0611784706532dec9f,40,52),(0x37d117cc3489ab5ddded58,40,53),(0x506d25154df76a5a231acf,40,55),(0x1d19bfa99c0babcf11fdf6,42,50),(0x1bb39b89ed1f0f82dfca4,42,58),(0x13ccdd3c772d78294e16f7e,50,50),(0x16f1a8d697c88d787ac6ba2,51,51),(0x21f612daf243a4329665afb,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5652 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5652

namespace W113Vega13.C00.N5653
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5653
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5653.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4bb27,0x1001010200110,[.raw 2 0x1f77fd7 12 0x130020c04013a020a020006]⟩,⟨2,32749,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,55062,0x110101000210,[.raw 2 0x35ddff7 8 0x138020134020404]⟩,⟨2,0x2d00d,0x110101000120,[.raw 2 0x35ddfdf 10 0x1380201360204020306]⟩,⟨2,0x27ec6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,30306,0x1010100120,[.raw 2 0x3f777df 10 0x1300201390224020a06]⟩,⟨2,29646,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,1987,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020132020304]⟩,⟨2,0x213ee,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,29298,0x1110101011021,[.raw 2 0x15ddd7d 10 0x1390224020a06013002]⟩,⟨2,26865,0x1101001011021,[.raw 2 0x177dd7d 10 0x1390201300224020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5653.length) := [(2552,0,0),(2311,0,1),(3987,0,2),(3517,0,3),(3268,0,4),(4488,0,5),(3402,0,6),(3650,0,7),(4042,0,8),(3646,0,9),(4011,0,10),(3870,0,11),(2851,0,12),(2679,1,1),(4098,1,2),(3522,1,3),(4587,1,4),(3469,1,5),(3623,1,6),(3447,1,7),(3263,1,8),(3323,1,9),(3336,1,10),(3833,1,11),(4902,1,12),(2479,2,2),(3228,2,3),(3291,2,4),(4158,2,5),(3117,2,6),(2743,2,7),(3628,2,8),(3121,2,9),(2881,2,10),(3865,2,11),(3942,2,12),(1898,3,3),(4527,3,4),(3874,3,5),(3831,3,6),(4155,3,7),(3644,3,8),(3759,3,9),(4259,3,10),(3881,3,11),(3922,3,12),(0x34d6a,3,24),(0xee732,3,46),(0x1c04e6,3,47),(0x11d139,3,48),(0x22deb3,3,49),(0x11a07a,3,50),(0x2b213e,3,51),(0x4a502,3,52),(0x202c73,3,55),(0xbe018,3,57),(1635,4,4),(2827,4,5),(4606,4,6),(4324,4,7),(4019,4,8),(4600,4,9),(3746,4,10),(3424,4,11),(3915,4,12),(0x3da0a,4,29),(1901,5,5),(3782,5,6),(3449,5,7),(4084,5,8),(3917,5,9),(3372,5,10),(3702,5,11),(3418,5,12),(1964,6,6),(4260,6,7),(3654,6,8),(3844,6,9),(4344,6,10),(3880,6,11),(3919,6,12),(2497,7,7),(3751,7,8),(4378,7,9),(4919,7,10),(3612,7,11),(3267,7,12),(1885,8,8),(3639,8,9),(3941,8,10),(3926,8,11),(3724,8,12),(1923,9,9),(4550,9,10),(3840,9,11),(3649,9,12),(2357,10,10),(3536,10,11),(3040,10,12),(0x2bd64,10,24),(0x3d5db,10,32),(0x68336,10,33),(0x3bdc5f,10,36),(0xe4e1e,10,43),(0x2aaea,10,49),(0x1cea9c,10,50),(0x2fe4e2,10,52),(0x1c1aaa,10,53),(0x5adce,10,58),(1878,11,11),(3803,11,12),(2418,12,12),(0x46c33,12,55),(0x21f84,13,24),(0x2d256,13,29),(0x578af,15,52),(21578,22,24),(0x462af,24,35),(42651,24,44),(87499,24,46),(57004,24,48),(55467,24,52),(0x1dab1,24,54),(77592,24,57),(0x45718,25,51),(13876,29,29),(43660,29,36),(0xd2c0a,29,53),(196,29,58),(0x1b516,32,36),(0x337e8,32,43),(19355,33,40),(18877,36,38),(0x27db43,36,43),(0x1b4f23,36,48),(0x34502e,36,49),(0x3db5d,36,50),(0x9b2bb,36,51),(0x38a4de,36,52),(0x4ef2a,36,53),(0x17c648,36,56),(514,40,40),(2362,40,49),(2895,40,50),(3405,40,52),(5329,40,53),(0x142667,45,48),(0x8128b,45,51),(0xa3d45,45,55),(13666,46,51),(0xd9043,47,54),(0x8e8e7,48,51),(57424,48,53),(0x8a5ea,48,54),(14963,49,51),(0x1546b6,50,54),(0x61232,51,51),(0x7cf62,51,53),(0x108753,51,55),(0x44ea0,52,54),(0x127355,52,58),(0x9298d,53,53),(0x1159f3,53,54),(0x258244,54,55),(0x3ce42,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1251,![40,-39,9,-6,-20,17,-10,-2,7,-1,6,0,-31]),(1213,![5,17,6,17,-40,-22,16,2,12,20,-14,-12,-9]),(2488,![0,1,3,-1,-1,1,-1,-4,0,-2,-4,1,2]),(1118,![3,10,31,-12,-14,11,-15,-40,1,-20,-36,7,19]),(183,![40,1,-22,17,28,-30,1,-20,-2,13,-18,31,2]),(0x42fae,![1,0,1,3,-1,1,-2,1,-4,1,0,0,2])]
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
theorem conclusion : AffineWireTree.Solves t5653 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5653

namespace W113Vega13.C00.N5655
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5655
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5655.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x411ad5794de83f88a21ae,0x1001020101100,[.raw 2 0x1f7f75f 19 0x139020538053014240220021f021d040d0a0f]⟩,⟨2,0x8af7c95606c9913aee8c,0x1001010101200,[.raw 2 0x1f7777f 29 0x13902053714330f320530052b0a240c210620041d041b04190a002819]⟩,⟨2,0x149492128b7f7325b7836,0x1000120101100,[.raw 2 0x1fdf75f 19 0x139022404053805300220021f021d040d0a0d]⟩,⟨2,0x378298b25890636a7d8e6,0x1000210101100,[.raw 2 0x1ff775f 24 0x139022404012a01290128012701261421461d141a01af11]⟩,⟨2,0x3112efedcd6e76e5620d4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x20e0e1b961b67f88cf2b2,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13902240432300129028423142114202a1d141c141614131e0d01cd15]⟩,⟨2,0x3b891d929590471a05fea,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13602012a012901280127012614214620141a01af11]⟩,⟨2,0x15da66e42df603bcf52fc,0x110201001110,[.raw 2 0x35fdf57 32 0x12d0241381437053528342d333c323230052f0f2b022801a0241c1d0618691b]⟩,⟨2,0x23c46f10f87176cb5a488,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020136020404]⟩,⟨2,0x112fcc7db165818adf978,0x112101010011,[.raw 2 0x35dddf5 22 0x12a01290128012701261421461d141a01af11013902]⟩,⟨2,0x318ce1dd6989a96a96e86,0x2001010100011,[.raw 2 0x3f777f5 6 0x13602013102]⟩,⟨2,0x1fd28007abdde17bf450,0x110121000110,[.raw 2 0x35ddfd7 29 0x7d3541333c317d30412e0229018c24162102201c1d020d01be17013802]⟩,⟨2,0xc35f16d6c2031e9fa026,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13801310130022408012c02]⟩,⟨2,0x2e1e5bd566f0da03846e,0x1001011200011,[.raw 2 0x1f75ff5 10 0x136020604012b020a04]⟩,⟨2,0x88bdb2c4090c6ee225ca,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1330201380132012d06]⟩,⟨2,0x327d49816736004ee6f8,0x112101000110,[.raw 2 0x35ddfd7 25 0x28390a330a3219311e30282d012a02201c1d021b4615013802]⟩,⟨2,0x5156f55b5eae25e06d5e,0x110210000111,[.raw 2 0x35f7fd5 27 0x5380a3505340f330a30052b1e24081d0216141301380132012d06]⟩,⟨2,0x6e2f293e7a1f5f095c9c,0x111001010211,[.raw 2 0x357ddf5 25 0xa39053705330532052f0a2304210220041d0a130139022404]⟩,⟨2,0xf60e556014164b0dad6,0x1001201110000,[.raw 2 0x1f7d5ff 27 0x1320205390f3805350a3305300a2d052b1424021f061d02160f17]⟩,⟨2,0xceb2f28a235a10a1e0a,0x1002101111000,[.raw 2 0x1fdd57f 33 0x1380132012d060f390a380a35053419330f30052c052b022102200e1d02161e19]⟩,⟨2,0x6edde4f0b1ab0d6ec4a4,0x101021000011,[.raw 2 0x377dff5 14 0x12f020138013101300224020a0a]⟩,⟨2,0xe260a3f51bb82dd7c70,0x201011000011,[.raw 2 0x3f75ff5 8 0x12f020131022204]⟩,⟨2,0x361494ce22129c52232a,0x1110010000211,[.raw 2 0x15f7ff5 19 0x133020a390532053004210220021d02170a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5655.length) := [(0x863deab0515304751e82,3,38),(0x355018cefd2904523a6d0,13,13),(0x1a376805ad6fbcaa46148,13,14),(0x14b730974a25b41166c74,13,18),(0x4aa9bb70e7fcef24c83c,13,22),(0x2a2d432fde4b32012723c,13,25),(0x1a70e8c3de32f6db6610,13,31),(0x841c5964581a9b9ea52c,14,14),(0x21fdfa30e19cc432d6f00,14,16),(0x6335aa173ec4b0926a7c,14,22),(0x114c2a82f0bac7639febc,14,31),(0xb2493086d3e19ff4ccb8,14,33),(0x19e77f99aae647b2df2fa,14,51),(0x1043fc1129c462c58a29c,15,15),(0x69785c2043b46572b1d4,15,16),(0xaa93ae7bbf47d27b3350,15,18),(0x5b30cfdadc4437eaf810,15,26),(0xadbffb6327e956668d28,15,32),(0xb479a73cc172d5f20d70,15,33),(0xd000a8f43ae311bf994,16,22),(0x747dd7a8c260bc65ef94,16,31),(0x46c183107201ce84550ac,16,33),(0x893397a8cf54c7f5a530,17,18),(0x35c6678c917e89862e6c,18,19),(0x85be1b7ba22726048d08,18,33),(0x4ce47aae0646f774462e,18,49),(0x1ec1caac0282c961b5ac,20,21),(0x11ed8051d909a21c7d330,21,24),(0x9c9f8ea5361213f33f60,22,24),(0x839cb0c44f70f5d00fc0,22,31),(0x1d6d5947d3b470ae25684,22,51),(0xea49d3772cb644029bac,24,28),(0xd6720aaf50857bd12e88,24,32),(0x1de32dc31991f2c4af70,25,41),(0xcc255df1d8959483bc80,26,26),(0x5d2a82a03448278013320,26,51),(0xc78569f1e8831e40d1c4,28,29),(0x365731332189837f2f6,28,41),(0x5b3bff621e14481113db0,29,29),(0x410e46da38b7e310269cc,29,32),(0x5ce3b599f76bfea365ae,29,42),(0x146de6197f69dae980820,31,33),(0x265a5696162be9d371dc,31,40),(0x469ead444d3592029324,31,51),(0xf5ad35bffd1029f32b82,32,38),(0x8aec47c5d1e3e8955604,32,41),(0x3ffa63c9c2d34e08533e,33,40),(0x777b64ac86df6d6fc156,35,38),(0x188a2eee34732386aed6,35,41),(0x25242d25845cb19b40afa,36,38),(0x89ab9ca39de80d215b84,36,42),(0x32e841c8f91432fd21fd,38,43),(0x557279359a659c93630a,38,45),(0x52778b25b470606ec12,38,46),(0x177a1a3da0280ee40e773,38,54),(0x1724037f9a25541d4f21f,38,57),(0x4a5d7e400e0e422a026e,39,45),(0x162ba19b82173f98efb1,39,51),(0x44a2c3881e4cba8dd814,39,55),(0x404b579a7becb598190,40,40),(0x14086a9df0ac1832f99f,40,49),(0x8b4fa8942ac05733b30,40,53),(0x8f3af8a81dfcbe4a32f3,40,55),(0x277a620b18f4e5c6e8d,41,47),(0x3a1ba06e623fc0cfe367,41,48),(0x7c4e8e68a785ed1b364,41,50),(0x215e1f215038158605c1a,41,57),(0x10f4f6450a69b1f4ba71,42,45),(0x44834333096f6c58e5df,42,54)]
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
theorem conclusion : AffineWireTree.Solves t5655 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5655

namespace W113Vega13.C00.N5656
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5656
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5656.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x3a5b3a8e00532c4551fcc,0x1001010101120,[.raw 2 0x1f7775f 12 0x1380130012d020c08013902]⟩,⟨2,0x3f293ceb76b72164c7530,0x1001010100120,[.raw 2 0x1f777df 12 0x130020c0401390138012d06]⟩,⟨2,0x20dca2ab453bc3fe48c04,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x75be70ccd4d67943b6894,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x28e612efd7ef80178cb98,0x1001010121100,[.raw 2 0x1f7775f 10 0x1380131013006013902]⟩,⟨2,0x195987525ec99a2c13c28,0x110101011021,[.raw 2 0x35ddd7d 12 0x1390138012d060130020c04]⟩,⟨2,0x61b658a499d5ed9dca0d4,0x110101010021,[.raw 2 0x35dddfd 12 0x1390201380130012d020c08]⟩,⟨2,0x10805b4171a57e3712922,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013802]⟩,⟨2,0x581bae783b0297cb36868,0x110101001120,[.raw 2 0x35ddf5f 17 0x12d020139013801370136012e012b020d]⟩,⟨2,0xc230f0e928d543cb0340,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13602012a012901280127012614214620141a01af11]⟩,⟨2,0x383604609d4f3f53ed7e,0x110201001110,[.raw 2 0x35fdf57 32 0x12d0241381437053528342d333c323230052f0f2b022801a0241c1d0618691b]⟩,⟨2,0xd19f6d507d3d88f5e3c2,0x110101200110,[.raw 2 0x35ddfd7 29 0x4b396e36373337324b3001822d032a522008150813081001e117013802]⟩,⟨2,0x51b11daa8864ff0c85a2,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13801310130022408012c02]⟩,⟨2,0xa22d110f94abbf22dedc,0x1001010112001,[.raw 2 0x1f775fd 6 0x13802012d02]⟩,⟨2,0x92355608b9acfbb4e690,0x1001010121001,[.raw 2 0x1f7777d 10 0x1380201390131013006]⟩,⟨2,0x2b92aae9af4d7e3c4d8f0,0x1001210110001,[.raw 2 0x1f775fd 32 0x41381437053528342d333c323230052f0f2b022801a0241c1d0618691b012d02]⟩,⟨2,0x13b85c39ae0709ae0ef46,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1330201380132012d06]⟩,⟨2,0x145c444328d4333bb0794,0x1001011200011,[.raw 2 0x1f75ff5 10 0x136020604012b020a04]⟩,⟨2,0x10a841abe5fbbfaf90a0a,0x1201011000011,[.raw 2 0x1f75ff5 10 0x12f020c04012b020a04]⟩,⟨2,0x323b3e58930a25b834498,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x3e802eb142ec71ad9d70,0x101021000011,[.raw 2 0x377dff5 14 0x12f020138013101300224020a0a]⟩,⟨2,0x7763a92471f974e8f6d8,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013801310130022408]⟩,⟨2,0x244574adfe07b5dce0c4e,0x1110010000121,[.raw 2 0x15f7fdd 14 0x133020139023801320130022d0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5656.length) := [(0x1309becd3bc5aad5c0d83c,10,31),(0x52f91781bfe360e1faaa8,13,29),(0x97e2f219f95cc469e808e,13,47),(0x5e94705beea1a4879ea68,13,49),(0x139e796abfc41026832a2,14,47),(0x47caf30334beafeec4708,14,54),(0x2dc1a15d984caf3fc731e,15,52),(0x33928e4c5506d1596774c,16,49),(0x651698f5c7f5d6c861fdc,16,52),(0x1f289b097c7b13d2e7c10,17,35),(0xc940bafcb5166bcbd4d4,17,50),(0x6dd98143ebe502941eea,18,43),(0x19788b20a895abb0202ce,18,49),(0xa5ad8cf368d8f1fbececa,18,56),(0x589efd7edfc821d26bc28,20,32),(0xcc8a1ff4cc04f693e1d4,20,51),(0x81dc9cd6dc7d0ff40576e,20,53),(0x7d45da7bbace70634aa9e,21,48),(0x4e83f1e4bed72c014f12a,22,46),(0x4ec2afa0135e40b43dc26,22,48),(0x46b8783af6f90451ce214,22,51),(0x24de5540e9fce7f45bac,22,54),(0x37efe38304ea0317ef7da,23,50),(0xb8b200d92fafcc76924c,24,32),(0x697b8afdf0bea809cfdc,24,40),(0x324b09f080da622060d42,24,51),(0x733211a97e58281147426,25,50),(0x158e7defe3a8e173de330,26,35),(0x10593f5ff23d45f6aa43f2,26,51),(0x1ac872b8dc9b2261b515a8,26,54),(0xf1ad897d886d1da7263c,28,48),(0x48002cafedcdffaa57244,29,29),(0x25b18f77c9777ef151f204,29,36),(0xa7fea20438372dd499ce,29,40),(0x65aceb29da19a01e3510e,29,46),(0xa8adcec85bc51528a37fe,29,47),(0x5c5d4996250d1f9971488,31,53),(0x44d5822075cc2bc85fc9c,32,32),(0x7198a5eccc2ff2f6eaf8,32,40),(0x1dca6bc8f976948f19a9dc,32,43),(0x56f21df7551f1ccb64bf8,32,48),(0x5ff13ad1912dd41caef1c,32,50),(0x7f911ab26bd892fa19b4,32,52),(0xcde59b092492d5d744a0e,32,54),(0x172997fa698e5e9dd334,33,40),(0x121b59b5c4db9c8c12f948,33,49),(0xc404394eacfaafe30d4e,35,52),(0x114bf22a3d9ade9bd94ec,36,38),(0x103fa6a9c4338d5a695e9,38,45),(0xae58e3e71d0bb0c81bac,38,50),(0x450c16d77dc62a2d1f650,38,54),(0x14c0ed186b916f11aaad9,39,45),(0x1241bc9d2bafd21a72d1,39,48),(0x543840b48b25b13bb63e,40,48),(0x457229b01fcc0a039323,40,49),(0x168dceecece3f211e9f0f,40,52),(0x23d05064658d324c369ba,40,53),(0x2d825ce73875e98633d5d,40,55),(0xc0dfd601a9cf7a1170a8,40,56),(0xa30081580c7c6d2058eb,41,49),(0x12bd87628c68d9cb4d5a4,41,50),(0x44bff8d3c775e7c07501,42,48),(0x9d0eab3020c018be4eb3,42,50),(0x10636569d7fc3dacd8eb8,42,51),(0x1faa2847df6cf0687e2af,43,43),(0x13f636dc087c7b8806c4e9,46,52),(0x54bd405c630894dac87c9,49,49),(0x2982c8e156221d1a51cf6,51,51),(0x24934ab51334c50feefba,51,55)]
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
theorem conclusion : AffineWireTree.Solves t5656 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5656

namespace W113Vega13.C00.N5657
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5657
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5657.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,45475,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b0205370a3605350531021d0216020e040d0f11]⟩,⟨2,57692,0x210100111100,[.raw 2 0x3ddf55f 12 0x12b020a0401360131012f06]⟩,⟨2,44405,0x110101011120,[.raw 2 0x35ddd5f 8 0x12d020404013602]⟩,⟨2,0x3a41f,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020136020404]⟩,⟨2,0x621de,0x1001010200110,[.raw 2 0x1f77fd7 16 0x13601310130060137020a0204020008]⟩,⟨2,0x2b06e,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360131012b06012c02]⟩,⟨2,35681,0x1211011000011,[.raw 2 0x1d75ff5 21 0x5370a3605350531021d0216020e040d0f11012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5657.length) := [(5440,0,0),(9474,0,1),(10250,0,2),(10150,0,3),(10453,0,4),(10323,0,5),(9975,0,6),(10623,0,7),(10001,0,8),(9938,0,9),(10121,0,10),(10401,0,11),(9617,0,12),(5011,1,1),(9344,1,2),(10370,1,3),(10307,1,4),(10147,1,5),(10775,1,6),(10409,1,7),(10521,1,8),(10466,1,9),(10461,1,10),(10293,1,11),(10679,1,12),(4673,2,2),(10293,2,3),(10637,2,4),(10430,2,5),(10504,2,6),(10512,2,7),(10359,2,8),(10304,2,9),(10460,2,10),(10505,2,11),(10416,2,12),(0x10aac3,3,3),(9919,3,4),(9909,3,5),(10198,3,6),(10527,3,7),(10255,3,8),(10246,3,9),(10142,3,10),(10155,3,11),(9951,3,12),(0x1c919f,3,24),(0x274707,3,29),(0x32e8ce,3,48),(0x5fe84d,3,49),(0x183a44,3,52),(0xbfe01,3,53),(5314,4,4),(10653,4,5),(9865,4,6),(9464,4,7),(9806,4,8),(9829,4,9),(10124,4,10),(10181,4,11),(10358,4,12),(0xe141d,4,24),(0x580ea,4,29),(0x29695d,4,50),(0x2109a5,4,51),(0xdfbfb,4,55),(5236,5,5),(10033,5,6),(9998,5,7),(9813,5,8),(9848,5,9),(10145,5,10),(10280,5,11),(10174,5,12),(5058,6,6),(9923,6,7),(10258,6,8),(10265,6,9),(10094,6,10),(9974,6,11),(10265,6,12),(4930,7,7),(10515,7,8),(10530,7,9),(10095,7,10),(9978,7,11),(10098,7,12),(5128,8,8),(10306,8,9),(10138,8,10),(10108,8,11),(9975,8,12),(5147,9,9),(10127,9,10),(10087,9,11),(9988,9,12),(5050,10,10),(10090,10,11),(10131,10,12),(0x60646,10,29),(0x10d2f4,10,32),(0x902ca,10,33),(0xab26d,10,36),(0xcff67,10,43),(0xdad4e,10,49),(0xb26ee,10,50),(0x470710,10,52),(0x189a02,10,53),(5060,11,11),(10100,11,12),(5156,12,12),(39626,12,48),(65351,13,13),(94499,13,29),(19645,13,53),(87289,14,24),(99656,14,51),(17869,15,29),(0x2c454,17,51),(0x2cb70,21,51),(61825,22,24),(0x1f218,24,30),(0x21040,24,33),(0xb3d4a,24,35),(0x51063,24,43),(0x23226,24,44),(0x51a76,24,45),(27221,24,46),(80075,24,48),(0x3c5e7,24,51),(0x21f4c,25,51),(0x93a2e,26,51),(0x238a0,29,29),(0xf2e91,29,36),(0x2901c,29,48),(0xeb885,29,53),(0x21b8d,29,55),(0x1175df,32,36),(0x5231c,32,55),(0x21d35,33,51),(0x8e5dc,33,55),(0x1284ee,34,49),(0x2b4ea1,36,48),(0x4669f6,36,49),(0xb4e08,36,50),(0x15a6a9,36,51),(0x4c4591,36,52),(0x1ddf92,36,53),(950,40,40),(2482,40,49),(6127,40,50),(39993,40,52),(12013,40,53),(0x866b9,43,50),(0x6fc5f,43,52),(0x54c76,43,55),(0x9e650,45,48),(0x1c64b5,45,51),(0x33fc6,48,51),(0x1af497,48,54),(0x51b85,48,55),(0x8fa9f,49,51),(90560,49,52),(0x15a7d0,49,54),(0xc5a76,49,55),(0xfc619,50,50),(0x166198,52,55),(0x2a2f6,53,53),(0x5ff0e,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1584,![40,-38,3,-6,28,24,-15,-7,-14,-17,0,12,-11]),(794,![22,9,13,12,-19,7,-15,-40,11,12,-1,-9,13]),(902,![4,-3,-1,2,-4,-2,0,4,3,2,0,0,-3]),(321,![36,-27,-10,25,-40,-23,-3,38,25,23,-1,1,-30]),(702,![14,21,-18,-40,-4,16,-13,10,38,-23,-18,-25,-10])]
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
theorem conclusion : AffineWireTree.Solves t5657 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5657

namespace W113Vega13.C00.N5659
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5659
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5659.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x196c5f0e03d6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x64da4425dd8e,0x1001010100120,[.raw 2 0x1f777df 12 0x130020c0401360224020a06]⟩,⟨2,0x2ddc5f538260,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2d882445a916,0x110101011021,[.raw 2 0x35ddd7d 12 0x1360224020a060130020c04]⟩,⟨2,0x1eeac27a7e9e,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020132020304]⟩,⟨2,0x338d3c17c250,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020704]⟩,⟨2,0x20820e875a4,0x1201011000011,[.raw 2 0x1f75ff5 10 0x12f020c04012b020a04]⟩,⟨2,0x2bd1658525d4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5659.length) := [(0x1fb28e5b9df4c,3,24),(0x15fe8a89e2c70,3,29),(0x12e5ebf454b22,3,49),(0x4e273cd74b1c,3,54),(0x1b6a56c5ea64,10,20),(0x593dd8f059dc,10,24),(0x174a479acce00,10,31),(0x2917446b34cc,10,40),(0x122cce91c1252,10,44),(0x599105ff20a4,10,47),(0x296bfcaccbd8e,10,48),(0x34f0f5fe2050,13,13),(0x8f3cc28801d8,13,36),(0xb83a377b654,13,47),(0x10d20d9311f98,14,36),(0x11ed53a8de9e,16,51),(0xac9ab46ac60,21,36),(0x30dcdc23e396,21,50),(0x7769903b7132,21,51),(0x3b2ff12f50c,22,24),(0x97ee426568,24,35),(0x20745752533d4,24,36),(0x20263363e90,24,40),(0xbd7c66ed00da,24,44),(0x40346e2e7d08,24,45),(0x3108c688629c,24,46),(0x7d603355388e,24,53),(0x2857a6a8e7d0,25,36),(0x2b61fc50cc86,25,50),(0x43e1a4be4500,26,51),(0x68622c0d4994,27,36),(0x89b3a2300a40,29,36),(0x4f0f87519182,29,44),(0x4289d03243de,29,46),(0x91f49493d3aa,29,47),(0x2534d4ec2a6c,32,32),(0x1f76ba7f5634,32,34),(0x172670aea1d4,32,35),(0x22c7eceb4e79c,32,36),(0x4e60ff094cec,32,43),(0xdee769f75d7a,32,48),(0x8431f4825dc,32,50),(0xd792a68e9aca,32,51),(0x4cd702816e9e,32,52),(0x63e8d2b0b3d6,32,53),(0x50898acb1bc,33,40),(0xb2404e1d0632,34,52),(0x1897776a7c484,35,48),(0x36dbd9d96354a,35,50),(0x15c485c9a0fea,35,52),(0x14730bedb35c6,35,53),(0x1f6c4a799b06,36,48),(0xa1b64a224514,36,49),(0xecba71be67c0,36,50),(0x6a5ad3552cfe,36,51),(0x60ef697b352,39,52),(0xfbbf7a9aea8,40,48),(0x2414b095903c,40,49),(0x108fe93859c3,40,52),(0xa8396882b55,43,43),(0x2a2d93358afa,43,45),(0x9b58952a8b5c,43,51),(0xbe2b9893db2c,43,52),(0x44fba54946c6,43,53),(0x9d2401751c8d,44,44),(0xf0823b15bdab,45,45),(0xf678cbd5d609,45,48),(0x2273e645b25e0,45,49),(0x8588a20104d1,45,51),(0x14b8ace824baa,46,48),(0x15475b0c6395c,46,51),(0x1a20697ae42cd,46,52),(0x1140aa5d925f,48,48),(0x19970cf33f7ea,48,50),(0x18a893f1c0efe,48,51),(0x11efc6a3b6191,48,52),(0x9d38f7c86379,49,51),(0x1acd9317ccab4,49,53),(0x1730df9da797b,50,50),(0x7e7c9fae3176,50,52),(0xd51b847eee13,51,51),(0x1dfc25042d71a,51,52),(0x19012152ccc67,51,53),(0x8679f9de27f,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t5659 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5659

namespace W113Vega13.C00.N5660
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5660
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5660.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,74635,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x295d8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,22031,0x1210010000111,[.raw 2 0x1df7fd5 34 0x13302193564321930642f322e192d01962b022803260a201e1d141c02de0301fa1b]⟩,⟨2,86311,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020132020304]⟩,⟨2,34388,0x2110010001111,[.raw 2 0x35f7f55 8 0x133020304013202]⟩,⟨2,94876,0x1010210101100,[.raw 2 0x1df775f 21 0x13602030405350a2f0a240221041d021802110f0f]⟩,⟨2,0x1b106,0x1001010110021,[.raw 2 0x1f775fd 8 0x135020704012d02]⟩,⟨2,75561,0x2101001010011,[.raw 2 0x377ddf5 12 0x1350131012f060136020304]⟩,⟨2,0x2f031,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020704]⟩,⟨2,37511,0x110101011120,[.raw 2 0x35ddd5f 14 0x12d02040401360135012f020308]⟩,⟨2,69519,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,32323,0x1011011200011,[.raw 2 0x1d75ff5 10 0x12e020a020006012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5660.length) := [(17416,0,0),(35239,0,1),(36526,0,2),(37228,0,3),(36390,0,4),(36663,0,5),(35370,0,6),(35583,0,7),(36632,0,8),(35289,0,9),(35750,0,10),(35733,0,11),(35282,0,12),(0x5cef8,0,48),(17967,1,1),(36839,1,2),(37455,1,3),(36365,1,4),(36364,1,5),(34861,1,6),(35350,1,7),(36133,1,8),(35248,1,9),(35873,1,10),(35932,1,11),(35427,1,12),(18040,2,2),(35960,2,3),(35924,2,4),(35631,2,5),(35404,2,6),(35618,2,7),(34933,2,8),(35626,2,9),(35919,2,10),(36425,2,11),(36231,2,12),(17837,3,3),(35976,3,4),(35059,3,5),(35396,3,6),(35704,3,7),(34411,3,8),(35836,3,9),(36343,3,10),(36603,3,11),(36325,3,12),(0x3ca54,3,29),(0xc1de5,3,45),(0x3f3178,3,49),(0x2dd59b,3,52),(0x4d05a9,3,54),(18005,4,4),(35458,4,5),(35652,4,6),(35943,4,7),(35587,4,8),(36151,4,9),(36355,4,10),(35955,4,11),(35874,4,12),(0x79940,4,53),(0x209b48,4,54),(17552,5,5),(36227,5,6),(36105,5,7),(35819,5,8),(36680,5,9),(36174,5,10),(35712,5,11),(36206,5,12),(18370,6,6),(36191,6,7),(36804,6,8),(36211,6,9),(35598,6,10),(35509,6,11),(35852,6,12),(18164,7,7),(36190,7,8),(36101,7,9),(36050,7,10),(35600,7,11),(35745,7,12),(17447,8,8),(35840,8,9),(35504,8,10),(36475,8,11),(36635,8,12),(17688,9,9),(35485,9,10),(35990,9,11),(35806,9,12),(18044,10,10),(36129,10,11),(35673,10,12),(0x86c09,10,24),(0x1015db,10,36),(0x2b58c5,10,47),(0x108825,10,51),(56136,10,54),(17847,11,11),(35571,11,12),(17824,12,12),(0x25bf1,12,48),(70860,13,47),(98253,13,52),(0x4bacd,16,52),(74931,21,48),(0x27aa9,22,48),(49858,24,32),(0xb4f1d,24,35),(0x4a22e,24,45),(0x1a34f,24,49),(0x276c3,24,50),(0x6f694,24,52),(25158,24,53),(0xe61bd,25,53),(0x3b671,29,33),(81743,29,47),(0x77e47,29,48),(0x47798,29,52),(0x3262e,32,43),(0x314eb,32,47),(0xa89d0,32,53),(0x3ed71,32,54),(82869,33,40),(0x158bcd,33,45),(0x30b35,33,51),(0x20c61,33,53),(0x33d3b,33,54),(0x4ea7d,35,54),(0x2d3a32,36,48),(0x5a9ae,36,49),(0x957d4,36,52),(0x937c4,43,43),(0x750eb,43,45),(0x1c6b3,43,49),(0x2c36c,43,50),(0x33d5a,43,52),(0xd9e3e,43,53),(0x98c9c,44,48),(43111,45,45),(0x182421,45,48),(0xb701e,45,49),(0x212fb,45,51),(519,45,52),(0x201fa,46,49),(0x62c61,47,48),(0x123952,47,49),(0x5f714,47,52),(40407,47,53),(0x48a66,48,51),(0xd351d,48,52),(0x5568e,48,53),(0x70d9a,49,51),(0x1b0bf2,49,53),(0x10671d,49,54),(0x999d6,51,51),(0x74356,51,52),(0x87994,51,53),(14569,51,54),(0x9d554,52,53),(0x44859,53,54),(0x11b00f,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1116,![1,11,19,-7,-28,-3,8,-38,19,-11,-40,6,19]),(13111,![1,1,1,1,-2,-3,0,0,4,4,2,-3,-1]),(503,![12,8,14,5,-16,-35,-5,-3,37,40,23,-26,-7]),(1102,![13,38,30,38,14,-11,-40,-20,-23,-16,12,13,-6]),(196,![40,31,-18,-38,-11,-25,11,6,-36,12,6,14,21])]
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
theorem conclusion : AffineWireTree.Solves t5660 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5660

namespace W113Vega13.C00.N5665
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5665
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5665.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x181f3166d575114504,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1e21ea17dc27c76c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x137020204012c02]⟩,⟨2,0x21b5c2319154bc598,0x1001200111000,[.raw 2 0x1f7f57f 27 0x137020f340f30012a5a2404210620121f021d041b080e0a0d5517]⟩,⟨2,0x4e8feb4ab62fc1190,0x1002100111000,[.raw 2 0x1fdf57f 28 0x1370219341930192f462c012614211220121b081a0a16260e01be17]⟩,⟨2,0x4ecaa5365d86dd410,0x1001010110201,[.raw 2 0x1f775fd 8 0x134020c04012d02]⟩,⟨2,0x17ee471007157c24c,0x110101011021,[.raw 2 0x35ddd7d 14 0x1360224020a0203080130020c04]⟩,⟨2,0x30c0e7e90bee7be9e,0x1001010100120,[.raw 2 0x1f777df 14 0x130020c0401360224020a020308]⟩,⟨2,0x1b5a893e59dd0556e,0x1001010101120,[.raw 2 0x1f7775f 14 0x130020c02030601360224020a06]⟩,⟨2,0x30894bf3ac187bf46,0x1001010200110,[.raw 2 0x1f77fd7 16 0x130020c04013502240223020a02030a]⟩,⟨2,0x1e8d577f71d61b6c4,0x101001010021,[.raw 2 0x377ddfd 27 0x13602053705310a30052e052d28240616020f020d0a0a0a031417]⟩,⟨2,0x146797fa68a58349e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xd5a1f332f8a17a00,0x1001011200011,[.raw 2 0x1f75ff5 10 0x12e020004012b020a04]⟩,⟨2,0x166d3572147c4c17e,0x1011011200011,[.raw 2 0x1d75ff5 10 0x12e020a020006012b02]⟩,⟨2,0x21cc5dca9672bc6b6,0x110101210001,[.raw 2 0x35dddfd 16 0x13502240223020a080130020c020306]⟩,⟨2,0x7acdc7849555b9c96,0x110201001110,[.raw 2 0x35fdf57 14 0x12d0201370134012c0224020c0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5665.length) := [(0x3f938e0dd7a992afd2,0,52),(0x1d62c6caf817ac5e74,3,13),(0x1b39570b169d63b5a4,3,16),(0x69d301efb5338b02c4,3,34),(0x45a95831212f85962,3,40),(0x6a89a06a319d006e0,10,31),(0x1a45fa92a370279e2,10,40),(0x1eede87f77045c99b0,10,44),(0x361ed5a6e5b7e46650,10,51),(0x2f45c3f5ba830adba8,12,22),(0xa7a3e6c862f25c1cc,13,13),(0x1050b7a806ecbb31fa,13,44),(0x15fe189ca5371851a,13,47),(0x801d4558d6bab0974,13,53),(0x43f3925b869021d5e,13,54),(0x3e8c2ee7cfcbd9d6a,13,55),(0x148b21ddd19c84ae4c,14,49),(0x619caf1c4b453918,15,22),(0xc5d9a4fab056038fe,15,45),(0x11f4c227f9dc6c54a0,15,55),(0x112973fa16f2bd5f4,17,55),(0x7d411c335873e11e8,19,36),(0x7738b4c10c999713c,21,48),(0x9f5338cc20e8c158,22,22),(0x54f69de6c8a0161e4,22,24),(0x61939f02c2e30dd4e,22,49),(0x4bea6a8b68987fa12,22,52),(0x250e6914dac39c247c,24,34),(0x18433fe25e01350836,24,47),(0xa921f3e52593069c,25,36),(0x2c19095e5192b920e,25,52),(0x4ceecb6f2bb288578,25,54),(0x14b2e627ac41e60a88,25,55),(0x9fb24803df7c150c8,26,35),(0x3498140eaebb1b9bcc,26,36),(0x1912ee21066cc53962,26,55),(0x5c87ab67f173c5eca,27,36),(0xa808f07645662c61e,28,36),(0x6a59242e33e3f7b7a,29,51),(0x46ee33e301fc86142,30,36),(0x302f813f2b0ca890,32,32),(0x2e84a885b973ef4af8,32,35),(0x46a135ade5977a3bc0,32,36),(0x3c50bcbe801b30e3c,32,45),(0x79a02537dea9c91f4,32,48),(0x233b2d7481580dfe74,32,55),(0x1a94f74d3cef2c075c,33,35),(0x14a6102a56cbbf2c8e,33,36),(0x1f2b015fdb819a3c,33,40),(0x3b1055512860a89b6e,34,49),(0x3ede5438dc59bff3b2,34,52),(0x23214cf3f508d60e5c,35,43),(0x8d87e17f238f4a5b4a,35,48),(0x558a9e64be5a037a68,35,49),(0x4f57f25d913f83ae92,35,52),(0x7e115bd3bcfca7803,36,38),(0x334ab0f71b61feda3,36,41),(0x117c436ed74859cf4,36,42),(0x262eacac0d2db5762,38,55),(0x2cd5f0a259e95fc16,40,49),(0x81e1bc7028bdfead,40,51),(0x547f10797bd9e049f,40,52),(0x109ee843ead6d3f67,40,55),(0x17ca227c20ed06c3,41,55),(0x13392d9d2122bcad4,42,48),(0xebfa9ded3459e8e9,42,49),(0xf62399abfabc6592,42,52),(0xb314ddf4e684d5254,43,43),(0x220a434284a15e7383,45,48),(0x6cf04a44220bc594,46,50),(0x246cbaea4f6bae4412,47,49),(0xdc2702a2e0f7349a0,47,52),(0x17f76d876fbe83cbf6,48,48),(0x10557bf78a9aa4cfbf,50,51),(0x2703bbed5cb1f67ed,54,54),(0x1c2c8fbd2ab5434d2c,54,55),(0x165a62d05791fcbd86,55,55)]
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
theorem conclusion : AffineWireTree.Solves t5665 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5665

namespace W113Vega13.C00.N5666
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5666
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5666.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x506da,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x38136,0x1001010100120,[.raw 2 0x1f777df 14 0x130020c0401360224020a020308]⟩,⟨2,11837,0x1001010101120,[.raw 2 0x1f7775f 14 0x130020c02030601360224020a06]⟩,⟨2,0x1cd81,0x110101010021,[.raw 2 0x35dddfd 14 0x1360224020a060130020c020306]⟩,⟨2,63302,0x110101011021,[.raw 2 0x35ddd7d 14 0x1360224020a0203080130020c04]⟩,⟨2,58832,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,8749,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020137020c04]⟩,⟨2,44776,0x101001010021,[.raw 2 0x377ddfd 14 0x1360201300224020c020a02030a]⟩,⟨2,21003,0x1001102111000,[.raw 2 0x1f5f57f 8 0x132020304013702]⟩,⟨2,3048,0x112101010001,[.raw 2 0x35dddfd 12 0x135020a040130020c020306]⟩,⟨2,5357,0x1011011200011,[.raw 2 0x1d75ff5 10 0x12e020a020006012b02]⟩,⟨2,57184,0x110012001111,[.raw 2 0x35f7f55 8 0x137020304013202]⟩,⟨2,1910,0x110101001210,[.raw 2 0x35ddf77 8 0x12d020134020c04]⟩,⟨2,35914,0x110101211001,[.raw 2 0x35ddd7d 16 0x13502240223020a02030a0130020c04]⟩,⟨2,1899,0x110012000111,[.raw 2 0x35f7fd5 8 0x137020132020304]⟩,⟨2,8924,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1370222020c06013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5666.length) := [(6926,0,0),(13130,0,1),(13990,0,2),(13495,0,3),(13697,0,4),(14509,0,5),(13249,0,6),(13984,0,7),(13654,0,8),(13672,0,9),(14629,0,10),(13553,0,11),(14071,0,12),(7307,1,1),(14482,1,2),(14549,1,3),(13179,1,4),(12789,1,5),(14803,1,6),(13032,1,7),(13618,1,8),(13568,1,9),(13725,1,10),(14831,1,11),(11615,1,12),(7161,2,2),(14769,2,3),(14060,2,4),(13223,2,5),(14018,2,6),(13318,2,7),(12962,2,8),(12929,2,9),(14067,2,10),(14776,2,11),(13515,2,12),(6405,3,3),(13623,3,4),(13066,3,5),(14351,3,6),(13359,3,7),(12963,3,8),(12980,3,9),(0x6e6010,3,10),(14763,3,11),(13948,3,12),(0x40dd1,3,43),(0x6da2c,3,48),(6846,4,4),(14376,4,5),(13241,4,6),(14136,4,7),(13672,4,8),(13717,4,9),(14475,4,10),(13432,4,11),(14997,4,12),(51186,4,40),(7099,5,5),(13409,5,6),(13939,5,7),(13960,5,8),(13953,5,9),(14856,5,10),(13421,5,11),(14463,5,12),(6881,6,6),(13998,6,7),(13806,6,8),(13775,6,9),(12309,6,10),(13775,6,11),(13537,6,12),(6734,7,7),(14136,7,8),(14107,7,9),(14151,7,10),(13770,7,11),(12993,7,12),(7320,8,8),(14605,8,9),(12935,8,10),(12794,8,11),(13954,8,12),(7299,9,9),(12946,9,10),(12790,9,11),(13932,9,12),(6151,10,10),(13861,10,11),(15228,10,12),(470,10,40),(0x1b8bd7,10,47),(0x12259a,10,53),(7257,11,11),(14285,11,12),(6883,12,12),(0x4f7ee,12,24),(0x5e2e7,12,48),(0x4ceb9,13,36),(0x5e2d5,13,53),(0x27dca,13,54),(0x18ffd,15,22),(0x450c9,15,36),(2856,22,38),(0x33620,22,46),(0x2a492,22,47),(96175,22,48),(0x44182,22,49),(0x5225a,22,55),(0x16beea,24,35),(20308,24,40),(0x6bb25,24,45),(10216,24,54),(0x206a3,26,36),(0x827e8,29,36),(0x2258a,29,49),(30541,31,35),(0x5e27b,32,36),(0xb77be,33,36),(17792,33,40),(76513,33,47),(0x1335af,34,51),(0x3f6e1,35,47),(0x5dddc,35,48),(0xaa0f6,35,52),(0x1060aa,35,53),(67626,36,38),(7243,36,41),(41651,36,42),(0x144955,36,43),(0x203bf2,36,48),(0x3c9f14,36,49),(0x207b9c,36,52),(17051,40,48),(56158,40,49),(602,40,50),(864,40,51),(7616,40,52),(0x5d889,43,51),(0xa072d,45,49),(0x26845,45,52),(0x70331,45,55),(0x27dff,46,49),(0x5cada,46,53),(0x6e953,47,48),(0xddfbb,47,49),(0x8b0c7,47,52),(0x12e796,49,54),(60997,50,51),(0x22bc8,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(605,![3,-7,18,40,1,-26,9,-17,-4,-4,38,33,-37]),(520,![16,25,-40,4,19,-29,14,4,7,7,22,-15,24]),(288,![11,25,20,17,-9,1,-18,17,-22,-22,-13,0,40]),(1198,![29,0,-15,11,27,1,-2,-9,-6,-6,-40,10,-16]),(198,![3,22,11,-40,-4,-22,15,-3,-9,-9,-6,16,-9]),(18518,![2,1,-2,0,2,-4,-2,1,1,1,1,2,0]),(465,![1,10,-3,-9,-33,-19,28,26,3,3,40,-17,33]),(726,![19,-27,15,21,18,27,-30,2,-22,-22,33,7,40]),(801,![2,-35,-37,-21,10,28,-14,11,32,32,-7,-40,13]),(449,![35,4,1,-40,-2,12,-1,10,-15,-15,12,-4,-28]),(0x693bf,![2,1,-3,0,1,-4,1,2,1,1,0,1,0]),(69099,![1,1,3,2,-4,-2,-2,3,-1,-1,3,1,4]),(70,![3,-21,-12,-16,19,7,1,-1,0,0,9,-1,40]),(477,![8,-3,10,-18,1,-8,23,-13,-11,-11,40,11,-15])]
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
theorem conclusion : AffineWireTree.Solves t5666 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5666

namespace W113Vega13.C00.N5667
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5667
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5667.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x48515,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,12442,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,17144,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x355e4,0x1001010200110,[.raw 2 0x1f77fd7 16 0x130020c04013502240223020a02030a]⟩,⟨2,14453,0x1001010110201,[.raw 2 0x1f775fd 8 0x134020c04012d02]⟩,⟨2,7702,0x110101211001,[.raw 2 0x35ddd7d 16 0x13502240223020a02030a0130020c04]⟩,⟨2,24916,0x1010120101100,[.raw 2 0x1ddf75f 8 0x13602012f020404]⟩,⟨2,84947,0x1010210101100,[.raw 2 0x1df775f 23 0x136020a35052f052e052d052b0a24061d041a0a0c1413]⟩,⟨2,222,0x1110101011201,[.raw 2 0x15ddd7d 8 0x131020004013002]⟩,⟨2,42182,0x101201010011,[.raw 2 0x377ddf5 23 0xa35052f052e052d052b0a24061d041a0a0c1413013602]⟩,⟨2,0x34dae,0x110101001210,[.raw 2 0x35ddf77 8 0x12d020134020c04]⟩,⟨2,22290,0x101021010011,[.raw 2 0x377ddf5 8 0x12f020404013602]⟩,⟨2,42398,0x112101010001,[.raw 2 0x35dddfd 12 0x135020a040130020c020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5667.length) := [(2706,0,0),(4383,0,1),(5602,0,2),(5723,0,3),(5241,0,4),(5331,0,5),(4470,0,6),(5733,0,7),(5029,0,8),(5240,0,9),(4882,0,10),(5995,0,11),(4730,0,12),(0x1cb12,0,53),(3325,1,1),(4633,1,2),(4622,1,3),(6166,1,4),(5530,1,5),(5557,1,6),(4250,1,7),(5008,1,8),(5371,1,9),(5295,1,10),(3866,1,11),(6295,1,12),(3703,2,2),(5177,2,3),(3981,2,4),(6611,2,5),(4322,2,6),(4127,2,7),(6071,2,8),(5040,2,9),(3436,2,10),(4987,2,11),(2999,2,12),(2573,3,3),(5202,3,4),(5124,3,5),(4847,3,6),(5652,3,7),(5879,3,8),(4618,3,9),(4849,3,10),(5850,3,11),(0x241660,3,12),(0x6a380,3,13),(0x39c756,3,34),(0x4c7b72,3,35),(0xd0a74,3,48),(0x469c4f,3,53),(0x4be89e,3,54),(2848,4,4),(3280,4,5),(6083,4,6),(6304,4,7),(4853,4,8),(4784,4,9),(6803,4,10),(5900,4,11),(7146,4,12),(2174,5,5),(7351,5,6),(4802,5,7),(5036,5,8),(3903,5,9),(6275,5,10),(6734,5,11),(4556,5,12),(2319,6,6),(4423,6,7),(5179,6,8),(6426,6,9),(3766,6,10),(2877,6,11),(5222,6,12),(3154,7,7),(5080,7,8),(5563,7,9),(5507,7,10),(5720,7,11),(5922,7,12),(1984,8,8),(6227,8,9),(5987,8,10),(5406,8,11),(5032,8,12),(1944,9,9),(6412,9,10),(6073,9,11),(4955,9,12),(1911,10,10),(3335,10,11),(5768,10,12),(0x1d5b39,10,53),(2375,11,11),(4759,11,12),(3660,12,12),(0x7ea1b,12,24),(0x99422,12,47),(0x1740e4,12,48),(0x149285,12,49),(0x87fc5,12,52),(0x30ff6,13,47),(31303,13,51),(0x95a6b,14,36),(0x3d094,22,49),(0x4d4da,24,35),(8967,24,40),(38338,24,47),(54384,26,47),(0x1bb4a,29,47),(0x31bb5,29,49),(0x2269b,29,51),(82721,29,53),(99058,32,36),(0x7ace3,33,47),(57462,33,53),(0x4310e,33,54),(0x6ad8c,34,36),(0x14d829,34,49),(0x3bf05c,34,52),(0x7f45ad,35,36),(0x113308,35,43),(0x135b2e,35,49),(78626,35,51),(0x12dfae,35,53),(0xcb5ac,36,43),(0x5b280,36,45),(0x2213c3,36,48),(0x35ab8c,36,49),(0x68e88,36,50),(0x4d873d,36,53),(0x49712c,36,54),(65196,40,49),(11623,40,51),(26515,40,52),(21913,40,53),(0x20afc,43,46),(15015,43,50),(0x78b1a,43,51),(0x36ef2,43,54),(0x2432c,45,46),(0x157308,45,49),(33175,45,50),(0xe9607,45,52),(0xae948,46,48),(0x6c3b1,47,48),(0xca79a,47,49),(88483,51,53),(0x1a1f2,52,54),(0x7cda6,53,53),(0x1924e,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(10,![15,4,40,-7,-28,11,9,-31,-3,-10,-31,13,9]),(11,![16,11,-1,22,7,-21,-40,11,6,21,-28,9,25]),(33,![40,-31,18,15,-17,-14,0,16,-6,3,31,9,-7]),(17630,![0,2,0,-3,-2,-4,1,2,4,-2,2,0,4]),(958,![12,-27,-35,2,16,-12,7,37,-1,11,40,-10,4]),(1449,![23,14,5,5,22,-16,-19,7,-12,-9,-9,10,40]),(207,![38,-34,40,21,-27,-22,-35,19,17,7,1,23,-31]),(611,![9,-19,-19,2,19,40,-40,6,9,21,-38,-33,-4]),(21763,![1,4,0,-3,-4,-1,-1,4,0,1,-1,-3,0]),(79,![5,-6,1,-18,7,1,-4,-4,40,-35,7,-8,4]),(401,![5,-15,40,-7,-33,29,24,-24,-4,-10,-4,-4,-37]),(342,![27,-40,-6,19,0,18,-24,22,-4,-1,-23,23,-5]),(869,![2,3,10,15,-40,-22,5,33,-14,13,23,6,2]),(187,![14,2,-8,-15,-10,-18,8,12,40,-31,-2,10,-8])]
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
theorem conclusion : AffineWireTree.Solves t5667 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5667

namespace W113Vega13.C00.N5669
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5669
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5669.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x45ec7,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,68326,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201350132012c020008]⟩,⟨2,0x20272,0x1000210101100,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩,⟨2,91938,0x1010010201110,[.raw 2 0x1df7f57 33 0x135027d3464327d2f642b042a0128019624642314203c1d141c3c12320002f71b]⟩,⟨2,26180,0x1010010101120,[.raw 2 0x1df775f 21 0x13502053605320a2f052b0221061d021a0a0c0f11]⟩,⟨2,0x1c9f5,0x1010100210,[.raw 2 0x3f777f7 8 0x130020131020004]⟩,⟨2,38384,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136020404012c02]⟩,⟨2,36005,0x1001010110201,[.raw 2 0x1f775fd 8 0x134020c04012d02]⟩,⟨2,34100,0x111021010011,[.raw 2 0x357ddf5 21 0x53505340533052c052b021f021d060d0f11013602]⟩,⟨2,36670,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013602]⟩,⟨2,0x207bf,0x110101001210,[.raw 2 0x35ddf77 8 0x12d020134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5669.length) := [(9610,0,0),(19437,0,1),(19916,0,2),(19049,0,3),(19737,0,4),(19465,0,5),(20546,0,6),(19875,0,7),(19247,0,8),(19944,0,9),(19778,0,10),(19052,0,11),(20598,0,12),(0x2c4b6,0,29),(0x5848e,0,33),(0x50230,0,43),(0x164387,0,49),(9832,1,1),(19921,1,2),(19500,1,3),(19710,1,4),(19435,1,5),(20039,1,6),(19789,1,7),(19446,1,8),(19770,1,9),(19829,1,10),(19427,1,11),(20114,1,12),(10024,2,2),(19727,2,3),(19409,2,4),(19665,2,5),(19510,2,6),(19314,2,7),(20036,2,8),(19479,2,9),(19712,2,10),(19740,2,11),(19123,2,12),(9760,3,3),(19721,3,4),(19354,3,5),(20041,3,6),(20164,3,7),(19112,3,8),(20229,3,9),(0x5558e1,3,10),(19353,3,11),(0xb3ba9,3,12),(0x48c16,3,13),(0x76835,3,14),(0x54834,3,24),(18360,3,29),(0x1afd2,3,40),(0x8eb6f,3,50),(9952,4,4),(19708,4,5),(19543,4,6),(19732,4,7),(19458,4,8),(19535,4,9),(19415,4,10),(19783,4,11),(19901,4,12),(9893,5,5),(20075,5,6),(19744,5,7),(19541,5,8),(19621,5,9),(19903,5,10),(19297,5,11),(19917,5,12),(9380,6,6),(18993,6,7),(20385,6,8),(18934,6,9),(19118,6,10),(20316,6,11),(18550,6,12),(9834,7,7),(19809,7,8),(19616,7,9),(19493,7,10),(20171,7,11),(19219,7,12),(9750,8,8),(19965,8,9),(20063,8,10),(19069,8,11),(20008,8,12),(9913,9,9),(19338,9,10),(20304,9,11),(19135,9,12),(9976,10,10),(19806,10,11),(18596,10,12),(0x7012c,10,33),(0x62bd1,10,43),(73689,10,48),(9621,11,11),(20652,11,12),(9612,12,12),(0x91eed,12,49),(0x114915,12,52),(0x5cdc6,14,45),(72426,15,54),(0x34800,18,52),(0x69f60,18,54),(11072,22,26),(0x386f3,22,48),(0x4ceda,22,52),(0x28ea9,22,53),(0x586a6,22,54),(0x1d95e,23,54),(1119,26,40),(8138,26,54),(85003,28,33),(0x3dd31,29,35),(0x1ae29,29,47),(0x73dc3,29,51),(0x8b061,29,52),(0x5e9d3,30,54),(31546,32,43),(92318,32,48),(0x1f470,32,51),(0x56f10,32,54),(0x9662a,33,35),(6439,33,40),(1096,33,50),(0x1f97d8,34,49),(0x719fa,34,51),(0x275b37,34,52),(0x12b246,35,43),(0xba6ff,35,49),(0x11f8b2,35,51),(0x9097e,35,52),(0x1c815,35,54),(0x240ca3,36,49),(5144,40,48),(30135,40,49),(8926,40,51),(40134,40,52),(0x516dd,43,43),(0x3e1ef,43,49),(0x4950c,43,50),(0x45839,43,51),(11515,43,54),(45256,44,48),(0xaa44d,45,45),(0x36d8a,45,47),(0x42195,45,49),(0x67066,45,52),(0x2f49a,47,47),(0x11fb53,47,49),(0x14c18e,47,52),(0x22ea7,48,51),(0x2cc2b,49,53),(0x49f61,50,51),(60077,51,54),(0x24cb1,52,53),(0x18d8c7,52,54),(0x397f3,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(26829,![2,1,4,0,-3,-3,1,-2,2,4,-4,1,1]),(150,![15,11,38,-5,-32,-25,10,-18,19,40,-37,11,10]),(894,![4,2,-25,20,23,-10,-13,14,-22,11,-32,22,40]),(109,![29,2,0,-27,14,18,25,-28,5,-40,-25,-13,25]),(607,![29,14,-10,23,-2,12,-40,-18,22,-21,-19,29,-39])]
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
theorem conclusion : AffineWireTree.Solves t5669 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5669

namespace W113Vega13.C00.N5673
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5673
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5673.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x52170,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,40887,0x1001010121100,[.raw 2 0x1f7775f 12 0x13901350134060136022404]⟩,⟨2,0x2670f,0x1001010100120,[.raw 2 0x1f777df 12 0x130020c0401360224020306]⟩,⟨2,0x237b8,0x1001010101120,[.raw 2 0x1f7775f 12 0x130020c0203060136022404]⟩,⟨2,62281,0x110101011021,[.raw 2 0x35ddd7d 12 0x13602240203060130020c04]⟩,⟨2,22079,0x110101011201,[.raw 2 0x35ddd7d 8 0x137020130020c04]⟩,⟨2,21901,0x111001020011,[.raw 2 0x357dff5 12 0x13602013901350134022408]⟩,⟨2,13329,0x1110101011200,[.raw 2 0x15ddd7f 8 0x131020130020004]⟩,⟨2,41933,0x110101010021,[.raw 2 0x35dddfd 12 0x1360224040130020c020306]⟩,⟨2,13171,0x112010001111,[.raw 2 0x35f7f55 8 0x138020004013202]⟩,⟨2,88264,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1320201370135012f06]⟩,⟨2,54234,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013901350134022408]⟩,⟨2,2891,0x110101001210,[.raw 2 0x35ddf77 8 0x12d020134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5673.length) := [(4089,0,0),(9540,0,1),(8799,0,2),(8646,0,3),(9047,0,4),(7124,0,5),(9613,0,6),(8233,0,7),(8753,0,8),(8785,0,9),(10087,0,10),(8229,0,11),(8018,0,12),(16024,0,13),(0x20a1e9,0,49),(0xe4c85,0,53),(5183,1,1),(7867,1,2),(7144,1,3),(8769,1,4),(7476,1,5),(9187,1,6),(8869,1,7),(8393,1,8),(8445,1,9),(10481,1,10),(7657,1,11),(8920,1,12),(5213,2,2),(8311,2,3),(7996,2,4),(9982,2,5),(8302,2,6),(8050,2,7),(7794,2,8),(7765,2,9),(7168,2,10),(9750,2,11),(10333,2,12),(0x49ca9b,2,36),(4350,3,3),(10099,3,4),(10439,3,5),(8137,3,6),(7249,3,7),(8940,3,8),(8909,3,9),(7483,3,10),(8669,3,11),(8378,3,12),(0x164b6b,3,52),(0xd6922,3,57),(4660,4,4),(6396,4,5),(9580,4,6),(8874,4,7),(9001,4,8),(8984,4,9),(10508,4,10),(9024,4,11),(8085,4,12),(5080,5,5),(7481,5,6),(10098,5,7),(9036,5,8),(9029,5,9),(6213,5,10),(9541,5,11),(8081,5,12),(5103,6,6),(8236,6,7),(7923,6,8),(7915,6,9),(9298,6,10),(8706,6,11),(9577,6,12),(4047,7,7),(9088,7,8),(9089,7,9),(8270,7,10),(7408,7,11),(7839,7,12),(4524,8,8),(9019,8,9),(8581,8,10),(8429,8,11),(8211,8,12),(4507,9,9),(8571,9,10),(8401,9,11),(8218,9,12),(4606,10,10),(8266,10,11),(9131,10,12),(0x1f45f2,10,36),(0x1f1f10,10,47),(4585,11,11),(9061,11,12),(4548,12,12),(0x2bcb2,13,47),(0x58435,13,57),(2132,22,40),(0x3b7c7,22,43),(27580,22,46),(0x2ca66,22,48),(0x1ca89,22,50),(0x6a507,22,52),(0xb7f11,22,53),(0x2d719,22,57),(0x186ae3,24,35),(0x187130,24,36),(40621,24,40),(0x32200,24,46),(0x21c3a,24,47),(63589,24,50),(69830,24,51),(44491,24,57),(905,25,40),(0x2dc27,26,36),(1475,26,40),(69634,26,57),(0x9f582,29,36),(11140,29,40),(0x2be3f,29,47),(0x43c78,29,57),(93780,31,53),(0xdf185,33,36),(19961,33,40),(32490,33,47),(0x1da5a,33,57),(0xd3d9f,34,50),(73682,34,51),(0x1244a0,34,52),(0x60eb9,35,52),(64509,35,55),(69629,36,38),(0x5ee66,36,43),(98007,36,49),(0xc59ed,36,52),(0x270a3,36,53),(0x3e164,36,54),(0x80a88,36,56),(15642,40,50),(8020,40,51),(24617,40,53),(11501,42,53),(0x91ed0,43,43),(0x38e60,43,50),(0xc2895,43,51),(0x11d16c,43,53),(0x5b3ff,45,52),(0xca4ba,45,53),(0xa6b19,47,52),(0xcda59,47,55),(90541,47,56),(0x4ff9a,48,50),(0x5f41f,50,50),(0xe8de3,53,57),(0x51c27,56,57),(96635,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(357,![2,20,-25,11,40,-23,-14,14,-6,-6,1,-10,-2]),(1025,![17,21,-22,0,29,-40,-17,1,7,7,40,-4,-2]),(14,![3,11,40,-15,-10,-24,29,-21,-21,-21,23,16,31]),(174,![10,-40,-1,34,30,4,5,-18,-3,-3,5,23,7]),(504,![19,27,-35,-10,30,-40,34,0,-3,-3,30,-19,-6]),(841,![20,-12,-25,-35,38,40,-11,-29,-2,-2,-22,-14,10]),(39154,![4,-2,-3,3,1,-1,-2,3,-1,-1,0,3,3]),(20,![40,-22,-25,29,7,-6,-17,29,-6,-6,0,27,27]),(1864,![2,21,-9,-7,-6,-13,-5,14,6,6,-40,-1,-2])]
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
theorem conclusion : AffineWireTree.Solves t5673 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5673

namespace W113Vega13.C00.N5674
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5674
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5674.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x26aec,0x1001010101120,[.raw 2 0x1f7775f 12 0x130020c0203060136022404]⟩,⟨2,0x24216,0x1001010100120,[.raw 2 0x1f777df 12 0x130020c0401360224020306]⟩,⟨2,0x4f2d9,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,25261,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,68822,0x110101010021,[.raw 2 0x35dddfd 12 0x1360224040130020c020306]⟩,⟨2,78409,0x110101011021,[.raw 2 0x35ddd7d 12 0x13602240203060130020c04]⟩,⟨2,86966,0x110012000111,[.raw 2 0x35f7fd5 12 0x1390131012f060133020c04]⟩,⟨2,41209,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,44161,0x1001102111000,[.raw 2 0x1f5f57f 12 0x133020c0401390131012f06]⟩,⟨2,11555,0x110101001210,[.raw 2 0x35ddf77 8 0x12d020134020c04]⟩,⟨2,12870,0x101101210001,[.raw 2 0x375ddfd 41 0x5d539089a34079d3209e22f089a2b222a152803902402d42004f61d321732130696121cdb1b013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5674.length) := [(3294,0,0),(5441,0,1),(5082,0,2),(4612,0,3),(4178,0,4),(3715,0,5),(4724,0,6),(5719,0,7),(3970,0,8),(3931,0,9),(4599,0,10),(5355,0,11),(0x12840f,0,12),(0x23889,0,13),(0x5fd2a,0,15),(10862,0,40),(0xf0a71,0,50),(0x259b4a,0,53),(2706,1,1),(4640,1,2),(4996,1,3),(4505,1,4),(3503,1,5),(4839,1,6),(5174,1,7),(4464,1,8),(4488,1,9),(4682,1,10),(5264,1,11),(4904,1,12),(2951,2,2),(5420,2,3),(3573,2,4),(5136,2,5),(4503,2,6),(5260,2,7),(3592,2,8),(3643,2,9),(4920,2,10),(5264,2,11),(4606,2,12),(2879,3,3),(4043,3,4),(4396,3,5),(4511,3,6),(5046,3,7),(4202,3,8),(4255,3,9),(4676,3,10),(5252,3,11),(4736,3,12),(39464,3,40),(2809,4,4),(4635,4,5),(4838,4,6),(4155,4,7),(5616,4,8),(5649,4,9),(4521,4,10),(4187,4,11),(4787,4,12),(3348,5,5),(4542,5,6),(4076,5,7),(4611,5,8),(4558,5,9),(4861,5,10),(4029,5,11),(4502,5,12),(2335,6,6),(4655,6,7),(4877,6,8),(4859,6,9),(4621,6,10),(4593,6,11),(4569,6,12),(2692,7,7),(4085,7,8),(4016,7,9),(4736,7,10),(5234,7,11),(4640,7,12),(2838,8,8),(5706,8,9),(4632,8,10),(4178,8,11),(4883,8,12),(2812,9,9),(4630,9,10),(4188,9,11),(4812,9,12),(2419,10,10),(4610,10,11),(4512,10,12),(2624,11,11),(4692,11,12),(2212,12,12),(0x1b5ce,12,24),(0x51fd2,12,45),(0x1a80d,12,47),(0xad221,12,50),(0x8e3a3,12,51),(0xafe89,12,52),(86418,12,55),(34488,17,36),(0x6ae12,20,36),(0x1b86c,22,43),(74940,22,46),(58913,22,47),(0x2e1a8,22,48),(0x40c80,22,49),(0x1ce1d,22,53),(0xa776e,24,34),(0x1b0ecd,24,35),(0xa793a,24,36),(36171,24,40),(0x38729,24,45),(27847,24,46),(0x63e55,24,47),(0x673f2,24,53),(50440,24,57),(6408,26,40),(0x2bd61,29,36),(12088,29,40),(0x573d8,29,47),(0x67905,29,49),(43931,29,52),(88544,32,36),(0xefbab,33,36),(17496,33,40),(0x2e739,33,47),(0x1c99e,34,43),(0x3342f,34,50),(76609,34,51),(6950,34,52),(6052,36,41),(0x1063da,36,43),(0x13867e,36,48),(0x4ad4f6,36,49),(0x231884,36,52),(82553,36,54),(0x5997d,36,56),(1844,40,51),(3693,42,48),(0x50f2d,43,45),(0x9e6a5,43,50),(0xce08e,43,51),(0x4d44b,43,53),(0x259ca,43,57),(0x1fa53,45,48),(0x690a8,45,52),(0xca261,45,53),(0xd299c,47,49),(0x6b3c8,47,52),(0x6a275,47,57),(0x198bc,49,56),(95652,50,50),(0x2d854,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(55346,![1,1,-3,0,4,-4,-2,1,1,1,0,2,1]),(217,![40,0,-3,-37,1,11,-3,11,-7,-7,-6,-7,-19]),(62499,![1,2,-4,0,3,-4,1,1,1,1,1,-2,-1]),(0x1b6c8,![2,1,2,-1,-2,-4,0,3,-1,-1,3,3,0]),(83905,![3,0,-3,1,4,-2,0,-1,0,0,-1,1,0]),(0x1e5ac,![0,2,-3,-4,-2,-4,3,3,2,2,1,-1,0]),(393,![40,26,25,25,-26,-34,-2,30,-28,-28,-2,30,2]),(33258,![2,-1,-2,2,-1,3,-2,4,0,0,-2,-4,4]),(2122,![25,7,1,-30,-2,14,-15,7,-2,-2,-13,-10,-40]),(1261,![8,18,-34,-10,24,-40,8,-2,23,23,-6,0,7]),(43790,![0,4,3,0,-2,-3,0,0,-2,-2,-3,4,1]),(215,![10,9,3,-9,-19,-18,5,22,-3,-3,40,-5,-12])]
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
theorem conclusion : AffineWireTree.Solves t5674 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5674

namespace W113Vega13.C00.N5675
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5675
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5675.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,40103,0x1001010100120,[.raw 2 0x1f777df 12 0x130020c0401360224020306]⟩,⟨2,0x2a68e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x23abe,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2d695,0x1001010101120,[.raw 2 0x1f7775f 12 0x130020c0203060136022404]⟩,⟨2,47561,0x111001010021,[.raw 2 0x357ddfd 12 0x1360201300224020c020308]⟩,⟨2,11227,0x1011010200110,[.raw 2 0x1d77fd7 16 0x130020c020a060138012c012b020308]⟩,⟨2,22921,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,57061,0x110101010021,[.raw 2 0x35dddfd 12 0x1360224040130020c020306]⟩,⟨2,86996,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,57922,0x110101011021,[.raw 2 0x35ddd7d 12 0x13602240203060130020c04]⟩,⟨2,40300,0x110012001111,[.raw 2 0x35f7f55 10 0x1370135012f06013202]⟩,⟨2,63068,0x110101001210,[.raw 2 0x35ddf77 8 0x12d020134020c04]⟩,⟨2,52888,0x101101210001,[.raw 2 0x375ddfd 41 0x2de3804bf3401963301c83003f42f03f42b172a0929082801aa2002b61d1e1c02f2120f851b013502]⟩,⟨2,9398,0x111012000110,[.raw 2 0x3577fd7 12 0x1310130012c060138020304]⟩,⟨2,4731,0x101101010021,[.raw 2 0x375ddfd 21 0x5380a2f052d052b061d021a02180a0c0f11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5675.length) := [(2683,0,0),(4911,0,1),(5161,0,2),(5393,0,3),(3910,0,4),(4658,0,5),(4368,0,6),(6182,0,7),(4189,0,8),(4902,0,9),(4668,0,10),(4967,0,11),(4919,0,12),(0xd10e6,0,47),(0x2dd3f1,0,53),(2010,1,1),(4800,1,2),(4890,1,3),(4521,1,4),(5403,1,5),(4691,1,6),(5023,1,7),(4342,1,8),(5675,1,9),(4735,1,10),(4636,1,11),(4814,1,12),(2378,2,2),(5020,2,3),(5029,2,4),(4185,2,5),(4710,2,6),(5409,2,7),(5207,2,8),(4263,2,9),(4959,2,10),(4802,2,11),(5326,2,12),(2122,3,3),(4431,3,4),(4303,3,5),(5620,3,6),(4681,3,7),(6135,3,8),(3527,3,9),(5527,3,10),(4280,3,11),(0x2c4b1a,3,12),(77043,3,40),(0xc9516,3,43),(0x4fb3e,3,49),(2023,4,4),(5216,4,5),(5653,4,6),(3932,4,7),(5784,4,8),(4790,4,9),(5252,4,10),(4579,4,11),(3879,4,12),(2226,5,5),(4147,5,6),(5538,5,7),(4846,5,8),(5004,5,9),(4706,5,10),(4651,5,11),(4233,5,12),(2335,6,6),(4735,6,7),(4956,6,8),(4557,6,9),(4964,6,10),(5591,6,11),(4880,6,12),(2406,7,7),(3272,7,8),(4842,7,9),(3992,7,10),(4535,7,11),(5831,7,12),(2030,8,8),(4862,8,9),(4484,8,10),(6020,8,11),(5261,8,12),(2368,9,9),(4543,9,10),(4079,9,11),(4409,9,12),(2316,10,10),(5481,10,11),(5193,10,12),(0x220ccb,10,36),(0x2c826,10,43),(0x40fe8,10,45),(83833,10,47),(2107,11,11),(4954,11,12),(2267,12,12),(0x9b50f,12,47),(0xc4dd2,12,53),(0x1af7ae,12,56),(0x2dfe9,13,47),(0x23ede,14,36),(7185,14,47),(0x18aa4,15,45),(0x19bea,18,49),(0x2a5af,18,52),(69636,18,53),(9974,18,56),(66098,22,24),(3840,22,38),(0x1bd21,22,43),(47601,22,47),(0x44316,22,48),(0x6a83f,22,49),(54782,22,52),(0x2bf43,22,53),(0xc8e77,24,34),(0x9145b,24,35),(33135,24,40),(0x38370,24,45),(0xb3fcf,24,47),(0x2145f,24,48),(0x58cd7,24,53),(0x87621,24,56),(40923,29,29),(0x2ee3e,29,36),(0xc14b4,29,47),(0x88d2a,29,49),(0x420d3,29,52),(0x819f4,29,56),(19757,33,40),(0x1aeb82,34,56),(0x8accd,36,44),(0x2c71eb,36,45),(0x5d3cf,36,48),(0x33b0ac,36,49),(0x2afbaf,36,52),(0x5c246,36,54),(15400,40,45),(6720,40,48),(8413,40,49),(7714,40,52),(6409,40,56),(3084,42,48),(0xeeeb4,43,43),(0x25eb5,43,51),(0xc03f7,43,53),(36243,43,55),(0x100b33,43,56),(0x1702b0,45,48),(0x23d94,45,52),(0x11e778,47,55),(0x2863f,47,56),(0x5e300,50,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(183,![2,19,-20,4,40,-24,-22,14,-4,-10,-7,9,9]),(374,![3,9,13,17,6,17,1,-39,-40,-3,-26,16,24]),(401,![40,4,26,19,-32,-17,0,40,-9,-25,0,5,30]),(0x1db25,![0,1,-4,-1,4,-4,-2,2,2,2,2,0,0]),(583,![40,10,18,-11,9,-25,-12,7,-19,-18,-4,38,20]),(0x18707,![3,-1,0,1,0,1,-1,0,0,-1,3,0,-4]),(216,![18,20,-4,-40,-12,0,17,-7,27,-30,7,-31,9]),(136,![24,-34,-9,-13,40,22,7,-39,-15,19,0,-16,33]),(1692,![22,13,-18,-31,-18,24,-27,40,-35,33,-22,-24,-8])]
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
theorem conclusion : AffineWireTree.Solves t5675 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5675

namespace W113Vega13.C00.N5676
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5676
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5676.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x21a3d,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,94681,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x25d8b,0x1001010101120,[.raw 2 0x1f7775f 12 0x130020c0203060136022404]⟩,⟨2,90992,0x1001010121100,[.raw 2 0x1f7775f 14 0x137013401310203080136022404]⟩,⟨2,64692,0x1001010100120,[.raw 2 0x1f777df 12 0x130020c0401360224020306]⟩,⟨2,80278,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201350132012c020008]⟩,⟨2,23088,0x110101011021,[.raw 2 0x35ddd7d 12 0x13602240203060130020c04]⟩,⟨2,2230,0x110101011120,[.raw 2 0x35ddd5f 19 0x537052d042102200218020d0a0d0137020004]⟩,⟨2,23460,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013702]⟩,⟨2,0x21998,0x111021000011,[.raw 2 0x357dff5 14 0x12c02013701340131022402030a]⟩,⟨2,0x1e925,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0201370204020006]⟩,⟨2,19666,0x110010201111,[.raw 2 0x35f7f55 12 0x135012c012b020008013202]⟩,⟨2,45261,0x1001101210000,[.raw 2 0x1f5ddff 12 0x132020135012c012b020008]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5676.length) := [(1175,0,0),(2242,0,1),(2253,0,2),(2357,0,3),(2300,0,4),(2283,0,5),(2386,0,6),(2378,0,7),(2397,0,8),(2302,0,9),(0x1868bc,0,10),(2380,0,11),(2275,0,12),(0x1c779,0,22),(0x7cedc,0,29),(0xf6a9f,0,36),(0x127fcc,0,43),(0x5fef9c,0,49),(0x4f8146,0,52),(0xd759b,0,53),(885,1,1),(2625,1,2),(2309,1,3),(1701,1,4),(2833,1,5),(2505,1,6),(2434,1,7),(2562,1,8),(2614,1,9),(2110,1,10),(2325,1,11),(2409,1,12),(972,2,2),(2306,2,3),(2934,2,4),(1990,2,5),(1892,2,6),(2537,2,7),(2078,2,8),(2192,2,9),(2379,2,10),(2124,2,11),(2488,2,12),(1115,3,3),(2217,3,4),(2281,3,5),(2430,3,6),(2389,3,7),(2367,3,8),(2386,3,9),(2335,3,10),(2366,3,11),(2240,3,12),(0x7ae6f,3,14),(0x123a8a,3,22),(0x84490,3,24),(89659,3,40),(0xa8090,3,43),(0x1a9df7,3,49),(0x122827,3,55),(582,4,4),(2914,4,5),(2956,4,6),(2249,4,7),(2750,4,8),(2670,4,9),(2069,4,10),(2522,4,11),(2124,4,12),(24173,4,40),(845,5,5),(2018,5,6),(2555,5,7),(2186,5,8),(2030,5,9),(2487,5,10),(2218,5,11),(2242,5,12),(1063,6,6),(2297,6,7),(2139,6,8),(2163,6,9),(2489,6,10),(2294,6,11),(2390,6,12),(955,7,7),(2203,7,8),(2305,7,9),(2308,7,10),(2309,7,11),(2395,7,12),(1056,8,8),(2173,8,9),(2423,8,10),(2293,8,11),(2379,8,12),(1068,9,9),(2389,9,10),(2257,9,11),(2289,9,12),(1173,10,10),(2421,10,11),(2299,10,12),(11908,10,47),(0x2a177b,10,49),(0x55969,10,50),(1185,11,11),(2298,11,12),(1094,12,12),(44599,12,49),(0xf4657,12,55),(0x4c198,17,36),(54581,18,36),(44610,18,55),(84615,20,36),(84722,22,31),(0x1293d3,22,36),(37545,22,43),(0x1d44c,22,47),(0x6aa29,22,52),(0x4d43d,22,53),(0x8de38,22,55),(0x1a465,23,55),(0x3e39e,24,32),(0xaa9bf,24,36),(10891,24,40),(28506,24,45),(10300,24,51),(0x1f410,24,53),(40793,24,55),(13066,25,49),(0x285f2,26,55),(0x2b8dd,28,36),(32414,29,29),(0xa6dbe,29,36),(0x87fd6,29,47),(90877,29,54),(78604,31,45),(15890,33,40),(197,36,42),(0x1ef60,36,43),(0x68794,36,45),(0x109b65,36,49),(2000,40,49),(15476,40,51),(34592,40,52),(751,40,53),(18750,40,54),(11497,40,55),(28879,42,53),(0x9599e,43,43),(0x8aa1b,43,45),(0x609ea,43,52),(0xeb1c8,43,53),(0x2aaf0,45,52),(31565,46,49),(0x23a7a,49,50),(69851,49,53),(0xc1be1,49,54),(0x17ca43,49,55),(0x35610,50,50),(0x66df3,50,52),(0xe0ead,50,55),(0x23c6f1,52,55),(0xa1650,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1357,![1,21,-24,3,40,-24,-19,4,-13,-12,9,-5,4]),(99471,![0,1,-2,-2,1,1,2,-2,1,1,2,-4,-3]),(1371,![7,0,4,13,11,28,-8,-40,-17,1,-1,0,19])]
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
theorem conclusion : AffineWireTree.Solves t5676 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5676

namespace W113Vega13.C00.N5681
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5681
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5681.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x18b1e01c16a924087155040,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x110ab399990e428b02e515c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4fe342696b9be659982c2e,0x110101011201,[.raw 2 0x35ddd7d 8 0x136020130020c04]⟩,⟨2,0x1614998b99c545b1992410a,0x110101011200,[.raw 2 0x35ddd7f 10 0x137020130020c020006]⟩,⟨2,0xb0780ea2ad8c714bed131a,0x110102011100,[.raw 2 0x35dfd5f 8 0x13702012e020004]⟩,⟨2,0x82ebfc02f143833667d354,0x1001010200110,[.raw 2 0x1f77fd7 33 0x130020c040a380f3605340a33052c02286e2478231021021d101c140a1e00731b]⟩,⟨2,0x85375b818636f741d58c4,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,0xa1c63a40a7efe1f966d414,0x1011011200111,[.raw 2 0x1d75fd5 22 0x12a01290128012701261421141a461501af11013802]⟩,⟨2,0x232245697ccd32da8b3b0c,0x1010110120,[.raw 2 0x3f775df 10 0x1300204040134020004]⟩,⟨2,0xf735f201c4d84cbf9e19a,0x210101011101,[.raw 2 0x3dddd5d 12 0x1360201380130012c040c08]⟩,⟨2,0x2ebc61017beecd08c35e28,0x1110101001020,[.raw 2 0x15ddf7f 10 0x1340201300204020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5681.length) := [(0x7f2c5154d33080d6a5ad00,0,15),(0x4a3c9e84b2d36a1ec88cc04,0,16),(0x2ec288717c0c8dc7e5c60f8,0,26),(0x16d84a70ccdb749ab9f3bae,2,52),(0x6658484b55b78ad1f54e00,3,29),(0x2f529ed95e224c7c69ecc,4,40),(0xabb8fff6973b353cbf4e8cc,4,51),(0x15f39cb280d67d301bd5ccd0,4,52),(0x4ecbb037a63fbb9001e0760,10,31),(0x1e2308ddd4a286f8c5c29a0,10,33),(0xb59855dd93ab264130967b4,10,47),(0x131554c15a67666a6cd974d8,10,51),(0x29f2ec7b75d43f868890e8,12,26),(0x1a0d6f8fe44a75d3f708f0,13,24),(0x1ad5bcf6eece8d8ea75b8e0,14,22),(0xc2d5bedef2c6af7742fa10,14,33),(0x64cab79e40c2a89d67b0,15,22),(0xcb3811cd55fcf63c136aec,15,56),(0xce03afb8c5051146c1bcd0,16,24),(0x95a96a68d2f50d04f3ed0,17,36),(0x8d4361bef63f3ef2833878,18,24),(0x93a8bceef0a88a39255628,19,24),(0x27a2b8358c9d37f2a6c5af0,21,36),(0x13d7cd306cccbdd100387dc,21,56),(0x15b22c463f4a70597854f00,22,22),(0x1aa6257b4e8d8f826689dc0,22,24),(0x1ff2f966e82be4ba4772e58,22,34),(0x237adae196b91a9e32feb60,22,36),(0x80f3e372f1e20bdcc4dfd8,22,43),(0x31d6b28c9787da34e3026d0,22,53),(0xdb60eec9ab4e833e1d3930,23,29),(0x4045bb4a66ec6cd1c6ca18,24,25),(0x59361ac6f458922fac9490,24,26),(0xc6fc9c0d1462fd14ab15b8,24,30),(0xd7c6cc95f466aa099ed800,24,35),(0x6e5e1c88c0f1d82d10ef0,24,39),(0xdf03868b5fcdc133967744,24,47),(0x2d96b77e391f3fe7615944,24,52),(0x262b1d4684bfeefc72ee3c0,24,56),(0x6d3f025474fc804bbe1050,25,29),(0xd27aeb085dcb9bace67938,26,29),(0x25a91eb0f933ee5110fac38,26,36),(0x5e797cdc0fa0ee6891cca78,26,56),(0xf140448a18d2248af5c446,27,55),(0x1d885aa96fc867986481830,28,36),(0xa91d0c575e5ab002088e7e,28,55),(0x7affe3ce9ec6b91099caa8,29,31),(0x16e0800dc9b8ecc6bfca38,29,40),(0x30a76807a114f4d5f2fc0c,29,46),(0x4407c6346fc34dab36f730c,29,47),(0x1997911298b61a15241db18,29,52),(0x8a738f6476be20ddccb0e4,29,56),(0xfa546f902584b8300da3f4,31,48),(0xcee8fe0adffb4e62a25682,31,54),(0x4684facd949cb1ce8ceb920,32,36),(0x13b22d4081d11948cf026ea,32,54),(0x36ac88ae8516aab271e4398,32,56),(0x2079be9438bc571657c1bf0,33,53),(0x5e2acf769cf352e70443c4,33,56),(0x2f79baf5c31e708abe1b2fc,34,52),(0x2227979984b0305a1e2460,36,39),(0x6cf2f2ae374b1700d37134,36,42),(0x4418874c984ef3164c3698,40,48),(0x546e27c55d5b1d195d7cd7,40,54),(0x2cf7e943ee33a1e9e1e719,40,55),(0x1d857543e8f3ae9c74d08c,42,55),(0x2cdfc0d126f9ac80bbc160e,43,56),(0x314d9a62f5263d1be729220,45,53),(0x358e7fc36ede8eb692b000,47,54),(0x10fada5c6e1e5aff062ed22,47,55),(0x105f562addd7f533227626e,48,51),(0x909837028807c7f9a3e987,48,52),(0x6aa068c186e09df06b2a418,48,53),(0x50a77adce2fb6ba40563801,49,52),(0x378f81979cfc4ddd1a47f54,50,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x51ea5d73f2b3b550e0ad58,![0,1,0,-1,1,0,-1,0,2,2,1,-2,-4]),(0xf1e2bd63f01eb652158750,![0,2,-1,3,0,-4,-2,4,0,0,-1,3,0]),(0x41564610ecb0968eb9a40,![15,-7,-23,-2,40,-9,18,13,-4,-4,-4,-14,3]),(0x1503bc00232a1bbf6fa48,![31,0,0,40,2,11,-15,-13,-4,-4,26,-11,14])]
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
theorem conclusion : AffineWireTree.Solves t5681 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5681

namespace W113Vega13.C00.N5683
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5683.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1b5af,0x110101010021,[.raw 2 0x35dddfd 14 0x1390224020a060130020c020306]⟩,⟨2,0x3e606,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,34746,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,80227,0x110101011021,[.raw 2 0x35ddd7d 14 0x1390224020a0203080130020c04]⟩,⟨2,0x1c46d,0x110101011200,[.raw 2 0x35ddd7f 10 0x137020130020c020006]⟩,⟨2,95671,0x1001010100120,[.raw 2 0x1f777df 14 0x130020c0401390224020a020308]⟩,⟨2,43403,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1e683,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,23992,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13802012b02]⟩,⟨2,0x1bd84,0x1001010101120,[.raw 2 0x1f7775f 14 0x130020c02030601390224020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5683.length) := [(5812,0,0),(11716,0,1),(11878,0,2),(11685,0,3),(11781,0,4),(11699,0,5),(11806,0,6),(0x4f336d,0,7),(11686,0,8),(11685,0,9),(11782,0,10),(11812,0,11),(11440,0,12),(0x800ea,0,15),(0x52047,0,24),(0x377f4,0,25),(0x21c5c,0,35),(0x1c49ca,0,48),(0x2a24ac,0,56),(5807,1,1),(12500,1,2),(11397,1,3),(10738,1,4),(12369,1,5),(12062,1,6),(11285,1,7),(11393,1,8),(11688,1,9),(11276,1,10),(11978,1,11),(12166,1,12),(5484,2,2),(11662,2,3),(12479,2,4),(10589,2,5),(11021,2,6),(12664,2,7),(12136,2,8),(11988,2,9),(11554,2,10),(11392,2,11),(11999,2,12),(5852,3,3),(11606,3,4),(12069,3,5),(12124,3,6),(11472,3,7),(11809,3,8),(11775,3,9),(12137,3,10),(11509,3,11),(11145,3,12),(0xfde4e,3,43),(82017,3,55),(5071,4,4),(13581,4,5),(12772,4,6),(10654,4,7),(11412,4,8),(11696,4,9),(11886,4,10),(11580,4,11),(11811,4,12),(0x7e20c,4,36),(70517,4,40),(0xf8ee6,4,52),(4899,5,5),(10974,5,6),(12813,5,7),(12184,5,8),(11828,5,9),(11959,5,10),(11839,5,11),(11044,5,12),(5553,6,6),(12266,6,7),(11905,6,8),(11710,6,9),(11872,6,10),(11634,6,11),(11781,6,12),(5436,7,7),(11289,7,8),(11537,7,9),(11635,7,10),(11953,7,11),(11839,7,12),(5710,8,8),(11487,8,9),(11587,8,10),(12148,8,11),(11964,8,12),(5782,9,9),(11616,9,10),(11985,9,11),(11864,9,12),(5948,10,10),(11934,10,11),(11766,10,12),(0x558d1b,10,36),(0x2a3401,10,47),(0x10bb4f,10,51),(0x1333cf,10,54),(5442,11,11),(11706,11,12),(5389,12,12),(47968,13,52),(58972,14,51),(0x387ab,15,36),(0x33800,15,52),(52888,18,24),(43700,22,22),(23020,22,24),(10430,22,40),(0x5e7db,22,43),(0x383cf,22,47),(0x451f5,22,52),(37567,23,29),(55083,23,43),(0x1e30b3,24,35),(0x6403d,24,36),(17242,24,40),(98660,24,47),(0x69029,24,48),(0x30d05,24,50),(0x4c8ba,24,52),(79,26,40),(87062,26,52),(98730,28,55),(0xae9c7,29,36),(0x64f6b,29,47),(0x2cd44,29,55),(5442,33,40),(78060,34,55),(0x681ea,35,43),(0x58358,35,52),(0x3fd41d,36,43),(0x17b2c8,36,49),(0x11104d,36,50),(0x85cae,36,54),(0x1abaeb,36,55),(0x19c456,36,57),(5188,40,43),(25659,40,51),(10695,40,55),(55945,40,57),(0x4ce6e,43,55),(0x464b5,44,55),(0x6b1b9,47,48),(0xa1679,47,53),(0x35fe8,48,52),(0x831b1,48,53),(72599,49,51),(77632,49,52),(0x37d1e,50,50),(0x3a2a5,50,57),(0xd5f48,51,53),(55556,51,55),(0x5924d,52,55),(0xb1077,52,56),(0x32cae,55,55),(0xd8fb6,55,57),(0xc3922,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(32,![0,23,-21,6,40,-40,-27,24,8,-1,0,-1,-1]),(657,![2,-6,13,16,3,-5,-10,-2,-21,-13,-27,40,39]),(43699,![0,0,1,3,-4,-1,-1,4,0,1,1,1,-2]),(32,![4,3,-11,-33,38,6,14,-40,1,-10,-11,-14,20]),(3219,![2,3,-27,-1,18,-40,2,32,19,19,-2,-1,-16]),(0x3235b,![1,0,-2,2,4,0,0,-3,0,0,-4,1,0]),(111,![5,-34,-27,22,12,26,24,-11,2,2,40,-15,-33]),(1060,![14,-1,-24,10,-9,17,-10,14,9,9,-1,-27,40])]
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
theorem conclusion : AffineWireTree.Solves t5683 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5683

namespace W113Vega13.C00.N5686
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5686
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5686.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x12dad8541c5a9c6d77bc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa74386bf6a0f8754aa6,0x110101011200,[.raw 2 0x35ddd7f 10 0x137020130020c020006]⟩,⟨2,0x6851ecefe9bd8444c8c,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020a39053405320a2c0a23021d0419021602150a001415]⟩,⟨2,0x88eedc5e3f1a8ffc846,0x110102011100,[.raw 2 0x35dfd5f 8 0x13702012e020004]⟩,⟨2,0x646ba5ebe0ff9e72952,0x1010210101100,[.raw 2 0x1df775f 21 0x13902053b05320a2f052b0221061d021a0a0c0f11]⟩,⟨2,0x4e57b6924fab72507d0,0x110101011201,[.raw 2 0x35ddd7d 8 0x136020130020c04]⟩,⟨2,0x107a2202afb056b7215e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x56681707da503d3c70a,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13b02012c020404]⟩,⟨2,0x911bd774cc052df29ca,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013b02]⟩,⟨2,0x22b3999cbc4461d89f2,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13802012b02]⟩,⟨2,0xc074e1127c01729a8a,0x1010200110,[.raw 2 0x3f77fd7 33 0x130022834283207285a2401aa235a22362110200215021202840c01960001d719]⟩,⟨2,0x70293788027dab8306,0x1011011200011,[.raw 2 0x1d75ff5 25 0xa39053405320a2c0a23021d0419021602150a001415012b02]⟩,⟨2,0x5615d566ed3c7669e32,0x1001010100210,[.raw 2 0x1f777f7 8 0x130020c04013602]⟩,⟨2,0x68db6769226b6186564,0x1001012100011,[.raw 2 0x1f777f5 8 0x12e020004013702]⟩,⟨2,0xed4509c99e1b66321a,0x111021000011,[.raw 2 0x357dff5 6 0x12c02013a02]⟩,⟨2,0x8c5764763ccdc0a1484,0x1010200111,[.raw 2 0x3f77fd5 27 0x13002000419340532143101280a2414232322072005190f043215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5686.length) := [(0x271fe1ae75c49c070e6,0,42),(0x72e72924acb5775c68,3,13),(0x470bf7a357cd81ae9e50,3,15),(0x4c7412b5a5bb5cff15cc,3,26),(0x409e425b51ab5cfd28,13,40),(0x22ed147e58e1c62dcd98,13,47),(0x4f2029db4e55e41eeae,13,52),(0x367206e3810db9a3c30,14,14),(0x51e96a1dc1e234254ae,14,47),(0x155fa37592b179be410a,14,52),(0x120c0f7f01a5960613c,15,43),(0x18c8a96360c9de8d493c,15,47),(0x24bb711d2e26349880ea,15,59),(0x17c65db6433e1411751a,16,43),(0x8194744dbd490953bf0,17,43),(0xc04d780e498f9d5c174,18,29),(0x4e72734f538b78e8140,18,48),(0x616ee2f25721a7f5512,18,55),(0x1a5ed6cb0ba23b02ff0,20,22),(0x98303bbb077e23bded0,20,47),(0x2a398f9da50a53f779a,20,51),(0x117bf6629652e377da,20,59),(0x360dbb941d47f67d9da,21,47),(0x2e92bfaa6a231733f5e8,21,59),(0x9823ec48e2eea4da9dc,22,22),(0x43835c2f7e26aa3790,22,24),(0x1611834a1bc89e4b8098,22,27),(0x11891b6d0c17276f16f4,22,29),(0x19086671fcba0402e87e,22,52),(0x833da41ffe5d02104ea,22,59),(0x64d33b5f702a11f366c,24,26),(0x135eca61d8cf33c6db8e,24,43),(0x174d5324a7c748cf2306,24,47),(0x2a93a8931a8bc04c97ca,24,52),(0x425ce81f031fd8a3830,24,59),(0x1762a55559bec5d2984,25,40),(0x48b7c1aae76c8a58644,26,26),(0x9b062361ccf8674d82,26,40),(0x1b3374c850a2226b7704,26,43),(0xcc99c0222c7da16bff0,26,47),(0xd81d9a88af721bd8576,26,52),(0xb2a3708e493ae985ed8,28,29),(0x11dffd041b53f0f8baa4,29,33),(0x590a2c27eefd83ce08c,29,45),(0x2b30482e3f9f853fd370,29,47),(0x2f0113298cfeca8b5d68,29,51),(0x1cecf5bc8720df33ce6,30,43),(0x69a3d44fecc4af0f1ee,30,55),(0x86000fea422ca2e182a,30,59),(0x7a8fd130d80f40fb6ce,31,54),(0x9497be607ac6ed704e8,31,55),(0x10e40cb88831d04b78c0,32,51),(0x1eabc457dec453cb7faa,32,54),(0x6e5dfc4dbe5ddc30c00,32,55),(0x327737b546b651e4064,33,33),(0x5e5717472c318b7475a,33,43),(0x24a52f2b398ce7d608ea,33,47),(0x1f3109d1123971bcd60,35,38),(0x4e9d1d246e50fa24790,35,40),(0x2dd42551cb9d1b8fced,38,59),(0x1a95f22c2831ff93cd8,40,49),(0xbfdda3e8224834f889,40,54),(0x3d32a4856238bcf8381,40,55),(0x23edca30424963a7553,40,58),(0x297ad9fa0da199e89e1,40,59),(0x17cb2c9e684aea4020e,41,51),(0x17fee4312d29cd663e9,41,59),(0x168eb1fbc532739c4f6,42,43),(0x1a0b245493deabdc391,42,48),(0x1d396c9601b625674937,43,43),(0x3c64716d20ac8eeb96c0,48,51),(0xc41e204650dcae44320,49,52),(0x169b1b0a83bd67a2fde4,50,51),(0x49ddf9f9b3863e03f6cc,52,55),(0x401f78a26f00c11f6b24,53,53)]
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
theorem conclusion : AffineWireTree.Solves t5686 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5686

namespace W113Vega13.C00.N5687
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5687
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5687.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x6a23c4f51e569e350,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x24820b6bb29d9de98,0x110101011201,[.raw 2 0x35ddd7d 8 0x136020130020c04]⟩,⟨2,0x13b36b8f5e94dbf6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2391e75d9f3f01218,0x110101010021,[.raw 2 0x35dddfd 12 0x13b0224040130020c020306]⟩,⟨2,0x64e2c08dbef5b51fe,0x110102011100,[.raw 2 0x35dfd5f 8 0x13702012e020004]⟩,⟨2,0x63339098edb226ef8,0x110101011200,[.raw 2 0x35ddd7f 10 0x137020130020c020006]⟩,⟨2,0xbf46d99185716f0be,0x1001010101120,[.raw 2 0x1f7775f 12 0x130020c020306013b022404]⟩,⟨2,0x1ae637acc6a6bc336,0x1010120101100,[.raw 2 0x1ddf75f 8 0x13902012f020404]⟩,⟨2,0x18ffabf284b4f6ea4,0x1000110121100,[.raw 2 0x1fd775f 6 0x13a02013b02]⟩,⟨2,0x2655cb8ccd505d1ee,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13802012b02]⟩,⟨2,0x4c4f251a25e8d0016,0x111001020011,[.raw 2 0x357dff5 6 0x13b02013a02]⟩,⟨2,0x230e2b455a17783ce,0x111021000011,[.raw 2 0x357dff5 6 0x12c02013a02]⟩,⟨2,0x30994f0801fe18696,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5687.length) := [(0x3757b8b32cf6cf579c,0,13),(0x16eff08b45f4b2bd0,0,14),(0x35ac15c33cc5803b0,0,29),(0x60505754e31d75d3e,0,42),(0x4307ac215496d644,3,15),(0x45eb6f02885b90628,13,24),(0x10d0bf6d8c3ab7373c,13,36),(0x5c4b305a7f558cd8c,13,47),(0xec3b747584e4793bc,13,52),(0x85b4d00ba0018f70c,14,52),(0x1ec7a21b79e505dae0,15,47),(0x4a990e11ee89678d8,15,52),(0x2956237f256c020e0,17,43),(0x38d66ac288c73b902,17,52),(0x4de4d5bcb7a8b2e08,18,22),(0x10e3dcd7db8f3fae94,18,35),(0xa5f95852cd9fa5eee,18,48),(0x1509ca81cf6e3d18d4,18,57),(0x9694fdd861951702c,20,47),(0x116313ed2e88fa7b4e,21,47),(0x1658bc811910ef0d0,21,57),(0x29df1ce25b6ac3764,22,22),(0x30238e0422570b57d4,22,57),(0x40f37d452d1e6aa70,24,26),(0x6e71289557ac766f0,24,35),(0x36209872fc3c4a50ac,24,36),(0xf2931c82c64495d6,24,40),(0x3064788dfe966f650,24,47),(0x10bff48cd9b379caa,24,52),(0x56d48b1cf9aba8d0e,24,58),(0xbaa0f0fd56fa3ce8,25,40),(0x223566c1d51cd69ae0,26,43),(0x76ac9c4d50ac12da4,26,47),(0x14f2f58f5d5bd3d39a,26,52),(0x2c2d436eefde95c60,29,29),(0x1d2149ad428672c704,29,36),(0x14f999ae66cca4ff54,29,47),(0xee4c20f26d816a7f6,29,50),(0xc0571f0c83c7a17c8,29,52),(0x42ec483237409a512,32,47),(0x314893e9f158f382,33,40),(0x15421616ce77d3260,33,52),(0xc64df3261d06fa338,34,51),(0xfe7ce7adeb6407f2e,35,43),(0x41a92946560c3c4c6,35,51),(0x396d12495db6339eea,35,55),(0x32ec514d7034a0ee2c,35,57),(0x6a36c796ebbe138e,36,40),(0x3d5cc11165f64bf280,36,49),(0x3121d27dbae8ebc6ca,36,54),(0x3108f6fe4a07a8b6f2,36,55),(0x26c155d13bdd5c67,38,47),(0x19597ec123ffdfd1f,38,52),(0xd7e2a786f6177665,40,50),(0x25f629eddd684fbe,40,51),(0x2dbe4e4e637365338,40,55),(0x1aaef7d50a1db3b83,40,58),(0xddc9ddd30bc7ef42b,43,43),(0x130cea8b74f1197c6e,43,49),(0xe51492e176a83b271,43,52),(0x2934eb28273bd7435c,43,57),(0x26fc945fa108d648f2,43,58),(0xc6562711334a657c,47,48),(0x6e652715b6fab316b,47,49),(0x106064fc43e68bc45e,47,59),(0x1192f59e1fe198023b,48,48),(0xfb81a36cb57a3778b,48,50),(0xad96748bab9868357,48,51),(0x2617965b4ca5beeb25,48,57),(0x1648d8c20092819d90,50,50),(0xa06e8a3a1610c3d71,50,53),(0x142a095dbaf6bc1be,51,53),(0x10da13e2cf39e035f,51,59),(0x5f5c3b9641ba44bea,52,54),(0x25a73e76fd095ad03d,53,53),(0x586a9ddb3ea223deb3,53,57),(0x5301e5d5adcc6c531,54,54),(0x257b917231042e29fb,54,55),(0x1eb5c7352d13be57ab,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5687 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5687

namespace W113Vega13.C00.N5688
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5688
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5688.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x28127d6effc2186d7c57ea,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b020a3a0a391934232f012901280a16140e0e0d140c7815]⟩,⟨2,0x1b6911b16939e16be09a8e,0x110102011100,[.raw 2 0x35dfd5f 8 0x13702012e020004]⟩,⟨2,0x1077d64eb81fe6811ffe9a,0x110101011200,[.raw 2 0x35ddd7f 10 0x137020130020c020006]⟩,⟨2,0x1a020066729d0cd54a8e12,0x110101000021,[.raw 2 0x35ddffd 19 0x13a022404053405300220041a0218020d0a0d]⟩,⟨2,0x2aaf48c259239e4141668a,0x110201000011,[.raw 2 0x35fdff5 24 0x13a022404012a01290128012701261421141a461801af11]⟩,⟨2,0xcea3eeda36c292b97ed8e,0x1001010200110,[.raw 2 0x1f77fd7 27 0x130020c04053a053301281e241e230a2208210220021c0a002315]⟩,⟨2,0x9bb24ab5c878a4abb1b2c,0x1001010100211,[.raw 2 0x1f777f5 10 0x130020c020006013702]⟩,⟨2,0x2da617f0289de52661aa0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x41a9170c556e53d6a6f30,0x1211011000011,[.raw 2 0x1d75ff5 25 0xa3a0a391934232f012901280a16140e0e0d140c7815012b02]⟩,⟨2,0x1ad56b91030896072b4f4,0x1001011200011,[.raw 2 0x1f75ff5 10 0x12e020004012b020a04]⟩,⟨2,0x20fcb8eaaa10ebd163964,0x1011011200011,[.raw 2 0x1d75ff5 26 0x413a41391934012902280a1e0a1d2e1914161e1501be15012b02]⟩,⟨2,0x29bcff7e83255f1ed7796,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x885dbefc2480f18f3c3d0,0x1001010110120,[.raw 2 0x1f775df 14 0x130020c020406013a0224020306]⟩,⟨2,0x6062e8c4f6dacb649771c,0x1001010101120,[.raw 2 0x1f7775f 14 0x130020c020306013a0224020406]⟩,⟨2,0x1546d0b1d11c2044330f6,0x1001012100010,[.raw 2 0x1f777f7 6 0x12e02013602]⟩,⟨2,0x624b478d5b76318b594a0,0x1001012100011,[.raw 2 0x1f777f5 8 0x12e020004013702]⟩,⟨2,0x6e4309cf429a075a9c310,0x1010100211,[.raw 2 0x3f777f5 8 0x130020004013102]⟩,⟨2,0x52f23cdfab7928c1fc25e,0x1010200111,[.raw 2 0x3f77fd5 29 0x130020004323423320f31022814245a2314220a2104200a0f1e046417]⟩,⟨2,0x1dc741752b77427bcb60,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13802012b02]⟩,⟨2,0x47beb614034f4295349e,0x121001010011,[.raw 2 0x377ddf5 8 0x13a020404013902]⟩,⟨2,0x1193d32113837fc8bdf588,0x112001000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0xbb1115ca61cd2aabb9828,0x111001000021,[.raw 2 0x357dffd 21 0x13a02053405300a240221021a02190218020f0a11]⟩,⟨2,0x11a4465dce6e2b4646aef8,0x110100201100,[.raw 2 0x35dff5f 26 0x13a0139012b06012a01290128012701261421141a461901af11]⟩,⟨2,0x74af91230b537edbd95e4,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5688.length) := [(0x8e89fbdfbbea8e8b2fbf2,4,40),(0xb4596c05e74fa37c7da6,13,40),(0x18960a1b33976ade5768b2,13,47),(0x60c61e9bd751c4ed4b094e,13,52),(0xe823fad7db9f1bef761dc,14,14),(0xd07bfcae30203eafbcabc,14,18),(0x32a5cedb3f763b5fb6aa8,14,22),(0x28caf528dd62fbdaa1734,14,26),(0xeefa16f7c5396fe98cadc,14,31),(0x28e263096d8cf3f222a30a,14,47),(0x15ac1c7f1a07e0effe6c0e,14,52),(0x183255ab0b9a4bf704f66c,15,26),(0x1d78900189cefaba165e7e,16,49),(0x215b1d0d1cfcee1c98cf90,17,43),(0x16eaa088e4d4dabf9d2320,17,57),(0xd224c36e91a63a939bbc,18,22),(0x99b1462ef70b39d4ae954,18,35),(0x192136f0b9cd7595128902,20,47),(0xc28453328d9066d4f98c8,21,47),(0xfaeeeed6e6cba5d4f70a8,22,22),(0x99a1ae18d2e7ccc8ea2ac,22,58),(0x1677aafb84788bf1e5c1b8,23,29),(0x10b4425845f9bd9a04eed4,23,48),(0x17e634faaf5c13cc89c04,24,38),(0x2fbb31249a166284a3f76,24,40),(0x609090137cf2b0da63199e,24,46),(0x174bc89dd1c93b80d85e44,24,52),(0x100ba2001159262bfe9998,25,25),(0x21635c59029711d48fa34,25,32),(0xb1018b80a20af4bccbd4,25,40),(0x2b0d806b83d3dec4f5613e,25,50),(0xdf0cbe6346cf66d45d0e8,26,35),(0x17042c836c7fe919a7640,26,40),(0xa766d7edf19cab04982e4,26,43),(0x5625f77bde8f3cabe6fc5e,26,47),(0x23388f60f98c6b836d93a2,26,52),(0x9b6fec05ad825c33bb0a0,27,52),(0x453953470ad07f4222eeb6,29,47),(0x26db506e04354e03c4410e,29,52),(0x57be0a34b7bd289360ac4,31,33),(0x5673dbe15be9ad4cf476,31,49),(0x2543686139ff869ec2c3e8,31,54),(0x147e61dbc3ab490e134340,32,32),(0xeed7b6cc4a63b789dd160,32,43),(0x93ff9ea2af8d5893fd22a,33,47),(0x52375a25a21df61c50ad08,33,52),(0x834a03d737305e414383c,36,38),(0x3d3bd566cd89306d5b6d6,36,41),(0xe1b06f056f635af0e2be2,36,42),(0x3e3577a5569c84e06e139,38,43),(0x2cd7df8ad7ab826285ca6,38,47),(0x31c939c3001c3f669c50e,38,51),(0x2ef52f2e733f5b838453b,38,52),(0xe5366649fa8c8364fa06,38,57),(0x169e83284d50cee3980d4,39,48),(0x5230bdee2e617cfa1d615,39,55),(0x64eb59e67993b83579519,39,57),(0x2cdd6a1674f24b320b5d,40,40),(0x25538242274be124971c0,40,54),(0x46699626668c62f991cab,40,55),(0x3a5bdc300c2cea0a1ec8d,40,57),(0x7349e9bdfe3cf7087d3d0,41,47),(0x265dac6d5e191622fe266,41,55),(0x3f1421652ca93897118a3,41,58),(0xee3a0ba95bba13de5b0,42,56),(0xb9099aa1637f0d807a566,42,57),(0xba35e6fcbcbcd9b8b657d,42,58),(0x3ccb613a363d819f51e987,50,50)]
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
theorem conclusion : AffineWireTree.Solves t5688 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5688

namespace W113Vega13.C00.N5691
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5691
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5691.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xbf1d6654d8dde070a86,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139020404012c02]⟩,⟨2,0x4b95fb341cabae1b1da0,0x200100111100,[.raw 2 0x3fdf55f 24 0x12b0219374b34322f192c022a03281416280e320d02ac13]⟩,⟨2,0x491f6296bb6d12738594,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0xb1735da4e66b4abb0f2,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13902012c020404]⟩,⟨2,0x45886d7412389f54f84,0x110101011102,[.raw 2 0x35ddd5f 6 0x13602013702]⟩,⟨2,0x21ab355a5467e49b48ac,0x110101011201,[.raw 2 0x35ddd7d 8 0x136020130020c04]⟩,⟨2,0x1cc2f12962bc023803d6,0x110101010120,[.raw 2 0x35ddddf 10 0x1350204040137020304]⟩,⟨2,0x131079eda07639832b5e,0x111021010011,[.raw 2 0x357ddf5 8 0x12c020404013902]⟩,⟨2,0x88ad397c99f5dff827c,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020137020404]⟩,⟨2,0x17ec779e26a0e8652a4,0x110102011101,[.raw 2 0x35dfd5d 6 0x13602012e02]⟩,⟨2,0x1209001ddac9bacb0180,0x111021000011,[.raw 2 0x357dff5 8 0x12c020139020404]⟩,⟨2,0xc965ed6b484cdb7bfb8,0x1010200110,[.raw 2 0x3f77fd7 27 0x130020f370a360534053201280a2414230a2208210420280c1e17]⟩,⟨2,0x590996499a1750bb76e,0x1010100120,[.raw 2 0x3f777df 12 0x13002013701360134020408]⟩,⟨2,0x1fecab5677a4e5e77f76,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩,⟨2,0xf39e68ccc7a6b4c763e,0x1001010101021,[.raw 2 0x1f7777d 10 0x1370203040135020404]⟩,⟨2,0x399589f5604fc2f612,0x1110012000111,[.raw 2 0x15f7fd5 8 0x138020c04013302]⟩,⟨2,0x71362683d71c96ea588,0x1011011200011,[.raw 2 0x1d75ff5 33 0x783755342333462c042846240e20061e061d36191416581501f00a03861b012b02]⟩,⟨2,0x8f4bd268ce564df7838,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1380222020c06013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5691.length) := [(0x1f8913c6892365c8d4280,3,13),(0x6506061bf13eb5f5bd70,3,26),(0x8d96b361042aaa9f300,3,31),(0xa2dc18cfba92c8cfca6,4,40),(0x79aee51a2f3a0860ccc,10,40),(0x73b798ccd866458b0ec,13,13),(0x4f1f53ed4c34b0df86d6,13,47),(0x17548d3d83cd206351b8,14,14),(0xdb99b6d36f38d923388,14,22),(0x24a21fcc5899c05fd2e,14,47),(0x14a63c9d5162a1cac0c6,14,52),(0x2bb672c84b90ba76afda,15,57),(0x1eace5499ef03c5d1aa4,17,29),(0x242e3e4207eeb3390d4c,17,43),(0x1f80df300947eaad5998,18,22),(0x18af9cc907775009c4f8,18,48),(0x17d7e0611f62c2531342,18,49),(0x359734fafb00833e7e4,20,43),(0x20c70c075c4f68d4fd5a,20,48),(0x1c2163b36d032a065ba,20,57),(0x2f889012d2ea55448c70,22,22),(0x714943e46b6db65430ea,22,45),(0x387d9fb024355ffc91d0,22,47),(0x5895b6d56d553a9b70b8,22,53),(0x913f6cde0c4f1e5edfe,22,54),(0xc8f6c37c6b3b32015468,22,57),(0x41c16e47ad7b82274e80,24,35),(0x47bd5d76e43a1e26348,24,47),(0x12cd8b6f1a8412683ae0,24,51),(0x4782135327bd45cca1a0,24,52),(0xf24f8b344810c3babb2,24,55),(0x8dff558107a5d3ab0042,24,57),(0x49270497781fac2c88a,25,51),(0x78784d9409e433c037aa,26,43),(0x58ecd53672b576624298,28,48),(0x1df2c47b86b657ca1964,29,43),(0x5898cee4b9c3b188fdf0,29,48),(0x57c5f2f4f6828c58f7e,29,50),(0x77fcc0de2d723b79f448,29,51),(0x53335af329e18cf2a6cc,29,53),(0xbf6cc28e326f5392533e,29,54),(0x584ba9bbfbc53fe996c,31,54),(0x3a6ca8715ac56888b230,31,57),(0x1a4d5f4fdefe340fb900,32,32),(0x110e9587d1f8c5f90,32,40),(0x2bb672c84b90ba76afda,32,43),(0x481992001ee99b0f2d2c,32,57),(0x5a02c1b041037f812da,33,40),(0x2ad3ef1487d60703840c,33,43),(0x174b9eb86e4d069e3c9a,33,49),(0x1d3290c5fd7f14cd5a82,33,54),(0x203bdd913d530e1a4ae6,35,40),(0x136fee4cf5c70f90210,38,52),(0x1493e63a9464d9b47aad,38,57),(0x5aac0823fa4337e2340,39,43),(0x7053845f955ec065881,39,48),(0xa5568250c08bbd5211,40,48),(0xb82102f022f98dcb720,40,49),(0x86ca4842983ee0d1cbb,40,51),(0xea1fa5dc89eac3f8159,40,54),(0x9acc07766595c968210,42,54),(0x2f68506811c00020a662,43,43),(0x1e6a1d4642caa07da935,43,45),(0x1dc97fbb6024adfc5ff4,43,48),(0xb19fa0b44af9ecee3a1d,45,45),(0x76605870e5ae7cbb7ccb,47,49),(0x129c46c5bc4ce7f4cef9,48,52),(0x21c0294034e2cf79119d,48,57),(0x6cc2e8458c56bdefe766,49,52),(0x1e550df4d9d8090920a5,50,50),(0x6f3a13644ae4c6bfb780,51,51),(0x250691841dca12f8162e,52,54),(0x5fe5661742a623c74ce0,53,53),(0xe89cf0183f3b07d0c6d,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5691 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5691

namespace W113Vega13.C00.N5692
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5692
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5692.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1bf14,0x200100111100,[.raw 2 0x3fdf55f 24 0x12b0219374b34322f192c022a03281416280e320d02ac13]⟩,⟨2,95661,0x100100211100,[.raw 2 0x37dfd5f 33 0x12b02783755342333462c042846240e20061e061d36191416581501f00a03861b]⟩,⟨2,56435,0x110101010021,[.raw 2 0x35dddfd 12 0x1390224040130020c020306]⟩,⟨2,77659,0x110101011021,[.raw 2 0x35ddd7d 12 0x13902240203060130020c04]⟩,⟨2,0x35839,0x110101000120,[.raw 2 0x35ddfdf 10 0x1350201370204020306]⟩,⟨2,0x1d4ae,0x1001010100120,[.raw 2 0x1f777df 12 0x130020c0401390224020306]⟩,⟨2,71978,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,81225,0x1001010101120,[.raw 2 0x1f7775f 12 0x130020c0203060139022404]⟩,⟨2,0x1a34d,0x1211011000011,[.raw 2 0x1d75ff5 24 0x19374b34322f192c022a03281416280e320d02ac13012b02]⟩,⟨2,145,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020137020404]⟩,⟨2,9825,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04013802]⟩,⟨2,39264,0x110012000111,[.raw 2 0x35f7fd5 8 0x138020133020c04]⟩,⟨2,6838,0x1110012000111,[.raw 2 0x15f7fd5 8 0x138020c04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5692.length) := [(7104,0,0),(14056,0,1),(14157,0,2),(14197,0,3),(14264,0,4),(13955,0,5),(13904,0,6),(13849,0,7),(13896,0,8),(13818,0,9),(13369,0,10),(14435,0,11),(14282,0,12),(3918,0,49),(6979,1,1),(14009,1,2),(13837,1,3),(14148,1,4),(14049,1,5),(13950,1,6),(14045,1,7),(14152,1,8),(13940,1,9),(13967,1,10),(14001,1,11),(14072,1,12),(7025,2,2),(13839,2,3),(14069,2,4),(14072,2,5),(13810,2,6),(14036,2,7),(14000,2,8),(14045,2,9),(13657,2,10),(14080,2,11),(14461,2,12),(6674,3,3),(14195,3,4),(14107,3,5),(14132,3,6),(14104,3,7),(14502,3,8),(14042,3,9),(14380,3,10),(13562,3,11),(0x1cf331,3,12),(0x5129f,3,13),(0x281da,3,43),(0xa86b6,3,49),(7179,4,4),(13900,4,5),(13833,4,6),(13961,4,7),(13729,4,8),(13915,4,9),(13263,4,10),(14337,4,11),(14482,4,12),(6990,5,5),(14101,5,6),(14016,5,7),(13980,5,8),(14060,5,9),(14182,5,10),(14085,5,11),(13869,5,12),(7079,6,6),(14142,6,7),(14006,6,8),(14199,6,9),(14413,6,10),(13893,6,11),(13921,6,12),(7018,7,7),(14080,7,8),(14049,7,9),(14357,7,10),(13920,7,11),(13767,7,12),(6827,8,8),(14234,8,9),(13996,8,10),(14158,8,11),(14189,8,12),(7021,9,9),(14605,9,10),(13829,9,11),(13522,9,12),(7762,10,10),(13442,10,11),(13422,10,12),(0x4e345,10,14),(0x8b24d,10,24),(0x42dbff,10,36),(58764,10,40),(0x1bf51c,10,47),(0xb73b2,10,50),(0xdb1a1,10,52),(0x967d5,10,54),(7034,11,11),(14361,11,12),(6946,12,12),(70614,13,13),(0x22a1d,13,47),(0x1e226,13,52),(0x18fa7,13,54),(0x1aa89,13,57),(0x835b9,14,36),(59548,15,22),(0x6b256,15,54),(79875,22,22),(0x61fe9,22,35),(1747,22,43),(0x51ca3,22,48),(84421,22,49),(53991,22,52),(0x64a96,22,56),(59545,24,34),(0xdd46d,24,35),(25138,24,40),(0x565e2,24,52),(0x93083,24,53),(0x261a3,24,54),(0x3b7cf,24,55),(53510,24,56),(5738,25,40),(62655,25,52),(0x386ac,29,47),(35538,29,51),(0x2ef6f,29,54),(0x190e3,32,43),(21434,33,40),(0x13b8fe,34,49),(0x110646,35,43),(0x155393,35,55),(16087,36,38),(9428,36,40),(0xebcd8,36,43),(0xcad3a,36,48),(0x43897,36,53),(0x82b21,36,54),(0x24b57,36,57),(43456,40,48),(15345,40,50),(13978,40,51),(5056,40,53),(0x4f347,43,43),(0x82703,43,48),(0x8f953,43,49),(0x59a00,44,54),(16667,47,51),(59441,47,57),(0x1778d7,48,55),(0x50ef9,49,52),(0x21341c,49,55),(0x1e4a3,51,51),(91962,51,52),(0x3e4c1,51,53),(0xdb298,52,54),(64599,52,57),(0x172803,53,53),(0x2e665,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(907,![6,-20,24,-11,-40,21,-3,-11,8,4,-2,17,4]),(0x1f944,![0,0,1,-1,-1,-4,-1,4,2,1,0,2,0]),(1271,![13,-10,-2,-40,15,6,2,0,27,-8,7,-19,-7]),(1058,![16,3,9,-6,19,-4,-10,-9,-2,-14,-40,16,17]),(2299,![8,0,-27,-12,-10,9,-4,13,-11,24,-5,-13,40])]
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
theorem conclusion : AffineWireTree.Solves t5692 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5692

namespace W113Vega13.C00.N5693
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5693
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5693.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1d39f93620f4523f2a,0x200100111100,[.raw 2 0x3fdf55f 24 0x12b0219374b34322f192c0229032814163c0e1e0d02ac13]⟩,⟨2,0xb2dfc919abc7e4c4,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370131012b06012c02]⟩,⟨2,0x473d528e256632cb6,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040137020604]⟩,⟨2,0x6f78d801062561de6,0x110101000120,[.raw 2 0x35ddfdf 10 0x1350201370204020306]⟩,⟨2,0xeadeea6d7469367c,0x110101011102,[.raw 2 0x35ddd5f 6 0x13602013702]⟩,⟨2,0x5a52d224bc401348a,0x110201000110,[.raw 2 0x35fdfd7 12 0x13502013801370136020708]⟩,⟨2,0x1f4ba077abbfca308,0x110101011201,[.raw 2 0x35ddd7d 10 0x1360201370131013006]⟩,⟨2,0x467006ac2982ec3d4,0x1002100111100,[.raw 2 0x1fdf55f 8 0x138020204012c02]⟩,⟨2,0xb02452e3ae819364e,0x110201000111,[.raw 2 0x35fdfd5 12 0x13701360135060138020704]⟩,⟨2,0x3c445a132f3955950,0x110102011101,[.raw 2 0x35dfd5d 6 0x13602012e02]⟩,⟨2,0x967b47abc33718fec,0x1001210111000,[.raw 2 0x1f7757f 12 0x13802070401370136013506]⟩,⟨2,0x36a28c902a520087a,0x1002100111000,[.raw 2 0x1fdf57f 19 0x13802053605300a2c0220021b021a040e140f]⟩,⟨2,0x40c77aa5f09a5492c,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩,⟨2,0x54b9eb6a4979fb64e,0x1001010200110,[.raw 2 0x1f77fd7 18 0x137013101300601380136012c022402230a]⟩,⟨2,0xa9d5b77bb6aad5b5a,0x1001010100021,[.raw 2 0x1f777fd 17 0x1370205340530042102200218020d0a0d]⟩,⟨2,0x481dc8f1295cfdd12,0x1001010100210,[.raw 2 0x1f777f7 10 0x1370131013006013602]⟩,⟨2,0x35da9314494a8a8bc,0x1001210111001,[.raw 2 0x1f7757d 12 0x13801370136020708013502]⟩,⟨2,0x417fbdd9cb962b97a,0x1001010110021,[.raw 2 0x1f775fd 8 0x137020404012d02]⟩,⟨2,0x2b2ad05388101fe4,0x1011011200011,[.raw 2 0x1d75ff5 34 0x19b3755342333232c04280e200e1f061e061d36190616581502b60a03861b012b02]⟩,⟨2,0x97be2a1408fab8552,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020138020204]⟩,⟨2,0x4bbf99cb63b2d9e86,0x201011000011,[.raw 2 0x3f75ff5 8 0x12f020131022204]⟩,⟨2,0x4b4796c2999f6a3c2,0x102011000011,[.raw 2 0x37f5ff5 10 0x12f020138020a020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5693.length) := [(0x38bf2962d0a8c20978,3,13),(0xf7bc897ed0c92ab28,3,15),(0x2da80b9009c63962,4,40),(0x3c821c2569cde1802,7,40),(0x6f269e08b5dc466c6,10,40),(0x1604c2b4343b9afde8,12,33),(0x13aa309be22756a19c,13,13),(0x3ca571bbecb6399e4,13,31),(0x23dd7611b6baf85a6c,13,47),(0xe604fa7456fd65816,13,52),(0x50e1ef1f23b6d32d4,14,22),(0x4d161618f91161c46,14,43),(0x783934c82d8045284,14,49),(0xc39866659b7164c82,14,56),(0x8a161e22590290eec,15,22),(0x2998d1dbeec4b983c,15,24),(0x2d3370ef33e9a7f2,15,47),(0x112fbcab679e66b58,16,49),(0x10ab03848e4b8c736,17,43),(0x22c934d6ade403e43e,20,48),(0xc584359f64ace1fac,21,36),(0x7ec32e33821d6a78c,21,43),(0x5910008ee9fbd51bc,22,24),(0x50c46f0dd7d968b5c,22,26),(0x76d1a9270862d962c,22,31),(0x305a381f4578678078,22,49),(0xa68daaa74b4183624,24,24),(0x34c3029e16c551fc8,24,31),(0x22faee9be865c3320,24,40),(0x25bdd1b44518d9227e,24,52),(0x79131d8a4fa8852e2,24,56),(0x247aef075459d8ff5c,25,35),(0x386c8fea64c2c9108,25,36),(0x642534b22598ed68,25,40),(0x6599dbe4c278ba49ec,25,56),(0x787fd4d46fd2cbac8,26,43),(0x4eaa0ecfff0822248,26,49),(0x385d1072ed0b212c6,26,52),(0x2a4f5a45dd08d6541c,26,55),(0x61cc3f8678a07ce40,28,36),(0x5cbc19c1f240ffd8,29,48),(0x4f76d7e4badd3717a,29,50),(0x3587e9b62573f258,29,53),(0x3b4e90ac27595ae3c,31,49),(0x3e160e65271b3f4800,32,35),(0x3df20675a4f66c96ec,32,36),(0xcb1ece182f98b37c,32,40),(0x1e8e760a81b922d7ac,32,56),(0xae9edbf6d6276cf6c,33,33),(0x223ea988af23838bb8,33,52),(0x4427ecfd64d3f9cc0,33,55),(0x1920254a906d84656a,33,56),(0x310621a18987c3860,36,38),(0xdddc43268754c1ebc,36,51),(0x72baeef8437dc153b,38,56),(0x12aa553a190b077da,39,48),(0x12fd6fcefefd1459d,40,54),(0x59f0d33816300909,41,48),(0x1d1ca1a31492e0151,41,54),(0x8b5b0b22734c2e41,42,48),(0x4e1f4b9f72421f3e72,43,43),(0x45156796d1b51c4942,43,49),(0x2b592103d0584938c,43,50),(0x21a23f584d38a4285c,47,49),(0x20d8a1e4a5f2b5f0,47,52),(0xee15c8acbb6a35a35,48,48),(0x600f9f82f314e6a0ca,49,52),(0x2b7b05d83c91cc0f18,49,55),(0x2284553f8749f357d,51,51),(0x2a9947db5fec15152f,53,53)]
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
theorem conclusion : AffineWireTree.Solves t5693 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5693

namespace W113Vega13.C00.N5695
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5695
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5695.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1dd41,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2b356,0x1001010111200,[.raw 2 0x1f7757f 8 0x137020135020004]⟩,⟨2,0x30f21,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b0219364b34322f192c022a03281416280e320d320002ac15]⟩,⟨2,15855,0x110101010121,[.raw 2 0x35ddddd 12 0x13502040200060136020304]⟩,⟨2,44550,0x100100211100,[.raw 2 0x37dfd5f 33 0x12b022d3637341433372c04280182243c230220121d2419201646153c0a029d1b]⟩,⟨2,17581,0x110101000120,[.raw 2 0x35ddfdf 12 0x13502013602040203020008]⟩,⟨2,0x27084,0x110101000210,[.raw 2 0x35ddff7 8 0x135020137020004]⟩,⟨2,57891,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013602]⟩,⟨2,38782,0x110101000211,[.raw 2 0x35ddff5 8 0x135020004013702]⟩,⟨2,10215,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,37228,0x1001010200011,[.raw 2 0x1f77ff5 24 0x136020004012a012901280127012614214620141a01af11]⟩,⟨2,85035,0x111021000011,[.raw 2 0x357dff5 8 0x12c020137022404]⟩,⟨2,33347,0x1010200110,[.raw 2 0x3f77fd7 33 0x130022834283207285a2401aa235022342112200216021302840c01a00001d719]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5695.length) := [(2371,0,0),(4807,0,1),(3544,0,2),(0x62357b,0,3),(3816,0,4),(4549,0,5),(4393,0,6),(3887,0,7),(3820,0,8),(11491,0,9),(0x37e1c7,0,10),(3574,0,11),(4336,0,12),(13604,0,22),(0x251734,0,43),(0x21ac03,0,52),(69950,0,54),(0xe2171,0,55),(3046,1,1),(2835,1,2),(3258,1,3),(4407,1,4),(3694,1,5),(4442,1,6),(3318,1,7),(2788,1,8),(4977,1,9),(4170,1,10),(3365,1,11),(5705,1,12),(2955,2,2),(3159,2,3),(2206,2,4),(5292,2,5),(4639,2,6),(3649,2,7),(6666,2,8),(4310,2,9),(4903,2,10),(3082,2,11),(3810,2,12),(0x13b07b,2,43),(2699,3,3),(5951,3,4),(3581,3,5),(4172,3,6),(4816,3,7),(3653,3,8),(4575,3,9),(0x33150a,3,10),(4707,3,11),(4263,3,12),(0x9cd20,3,29),(0x2de251,3,36),(0x25785,3,48),(0x1d4465,3,53),(4217,4,4),(3694,4,5),(3406,4,6),(3298,4,7),(2561,4,8),(3934,4,9),(3103,4,10),(4701,4,11),(5198,4,12),(94593,4,40),(0x60b3b,4,43),(0x5e76d,4,51),(3085,5,5),(3759,5,6),(2759,5,7),(5651,5,8),(2468,5,9),(4550,5,10),(3294,5,11),(3996,5,12),(2007,6,6),(4777,6,7),(3871,6,8),(4027,6,9),(3910,6,10),(4785,6,11),(3685,6,12),(3581,7,7),(3448,7,8),(5091,7,9),(4842,7,10),(5232,7,11),(2719,7,12),(3348,8,8),(3034,8,9),(4403,8,10),(3862,8,11),(3330,8,12),(2382,9,9),(3310,9,10),(5492,9,11),(4080,9,12),(2271,10,10),(4477,10,11),(2853,10,12),(2129,11,11),(4198,11,12),(2262,12,12),(0x60028,13,51),(10622,14,22),(0x269f0,14,52),(26406,18,29),(58331,21,43),(30367,22,31),(61441,22,33),(0xa741d,22,35),(0xf4a69,22,36),(0x34a88,22,47),(0x480af,22,49),(0x11d614,22,55),(0x28b88,24,35),(10449,24,40),(29540,25,43),(0x8f32b,28,36),(0x3ebcb,29,35),(11575,29,40),(68175,29,47),(46503,29,51),(0x7f754,29,55),(0x80140,32,36),(45350,32,43),(0x6cf7e,32,51),(0x89c9b,32,52),(18939,33,40),(0x284cd,33,52),(0x40d8b,33,54),(13556,35,36),(0x1abcee,35,43),(33005,35,51),(0x438bc,35,52),(0x4901c,35,54),(0xcb319,36,43),(0x5ac90,36,47),(0x1be644,36,52),(56767,40,55),(0x1a32e,43,48),(12748,43,50),(0x229927,43,55),(0x9d3f3,45,53),(0x4ef48,47,52),(0x20798,48,52),(0x1a57e2,49,54),(0x34d61,51,51),(0x9e2e1,51,54),(9960,51,55),(0x27ba76,52,55),(98260,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x25243,![0,2,-2,1,4,-1,-1,-1,-2,0,0,0,1]),(28,![0,18,-16,6,40,-10,-9,-11,-19,-3,0,1,10]),(47,![1,-27,-35,16,13,7,10,40,-10,0,26,-2,-24]),(1147,![0,15,1,7,-1,3,-8,-1,-5,-6,-22,9,-40]),(3187,![21,40,-18,-24,-34,-17,12,16,-32,16,11,-4,2]),(5274,![12,2,-2,2,-1,-32,33,-24,18,-29,28,40,-12]),(1008,![16,18,-19,-6,24,30,-7,-40,-7,-21,-5,-21,20]),(34870,![1,-1,3,-3,-4,3,0,-1,4,-2,2,-2,-2]),(568,![6,-11,35,-26,-40,34,0,-11,40,-24,25,-20,-17]),(39,![6,22,40,3,-6,-12,-24,-12,-6,-24,-29,29,4]),(10196,![3,1,1,2,-1,-1,-1,1,-2,-1,4,0,3]),(10177,![2,-2,-2,-4,1,-4,2,-1,4,-2,1,4,4])]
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
theorem conclusion : AffineWireTree.Solves t5695 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5695

namespace W113Vega13.C00.N5697
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5697
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5697.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3da74a2102aba94f98c,0x110101010120,[.raw 2 0x35ddddf 12 0x13502040401360203020006]⟩,⟨2,0x2130b2e90a03e76150de,0x110101011120,[.raw 2 0x35ddd5f 19 0x536052d042102200218020d0a0d0136020004]⟩,⟨2,0x81d23a0717b5fe3a80c0,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x2cc338d05d4c4379e95f2,0x200100111100,[.raw 2 0x3fdf55f 24 0x12b02193719367d347d2f0429062832166e0e3c0d04a613]⟩,⟨2,0xa8d72d1f1aba38f3f618,0x110101010021,[.raw 2 0x35dddfd 12 0x13702040401360203020206]⟩,⟨2,0x14a88b47cd6f0178c602,0x110101011021,[.raw 2 0x35ddd7d 12 0x13702040203060136020204]⟩,⟨2,0x917a683e277c36b98e62,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0201360204020006]⟩,⟨2,0x17c3a7a72072df632e414,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x214fc7c9741ab6637ca6,0x1001010101120,[.raw 2 0x1f7775f 12 0x13602030202060137020404]⟩,⟨2,0xa24000b936881a107dac,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13602020405380a37053301280a24142306210220021a02161915]⟩,⟨2,0x59cdbbe9172f8a583624,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xdaaf5d8187af3addce0,0x110101211101,[.raw 2 0x35ddd5d 25 0x323803281e211a200a1f0a1a0a1614150a121e007315013602]⟩,⟨2,0xbf637da726b8617d2494,0x1211011000011,[.raw 2 0x1d75ff5 24 0x193719367d347d2f0429062832166e0e3c0d04a613012b02]⟩,⟨2,0x2059ed7bb64b4cb05bf4,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110136020004]⟩,⟨2,0x57e5431159d5468e23f6,0x1001010200011,[.raw 2 0x1f77ff5 24 0x136020004012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5697.length) := [(0xbb8f531d636b236e41c,0,40),(0x63340b6c1e5382cb3d634,2,52),(0x1fb287cfdd3d84875b16c,3,13),(0x9810ee5b25c7c6891b3c,3,22),(0x2df22556f374cdb92570c,3,26),(0x43dd3d76fdd9046097174,3,32),(0x1e9ba58f55507a7c3990,4,40),(0x2e83714c7229008cb3c8,7,22),(0x553cd9cc32eb06dcdd3cc,10,31),(0x2cdd054fa872d05671dae,10,47),(0x142a99d7cd44f5a2bcc,13,29),(0x1a8066d0c954b045057e,13,40),(0x134f68c4877fecc443830,13,47),(0xcf9e1cd6e116ad687584,13,55),(0x99e48fdb5ec75f1b3cac,14,24),(0x1059159144af57e7dadd4,14,31),(0x7a064d62c01af59bf2c,14,36),(0x1df07b5cec850090d8570,14,49),(0x100f44203d1b47a9d850a,14,52),(0x18355a364d88352d6ef8,15,49),(0xc70bc1a98440a2302046,15,51),(0x190671ad774ae513ebbce,16,49),(0x1dbcbebef86a41a3f768,18,24),(0x28d2ff1dbd4c20f16d5e,18,49),(0x888278766eab077efb38,21,51),(0x3321408ad10386777098,22,24),(0xf3eda02df7813b128a54,22,31),(0x1b6fb0a6a07cbedcee4f4,22,35),(0x4562cb76dbc8b2d2b7c,22,38),(0x30dff8060f444640ea72,22,46),(0xae1e15d1f38b7b51517c,22,47),(0x11a290fa20e81e4cb8b16,22,48),(0x2b5e021170752fa0399e8,22,49),(0xd75df1f660188287387c,24,31),(0x3072b4b1df8e04feaaff8,24,32),(0x7bb38a69f4dac49686,24,39),(0x3e6b6b59da100c2b7e24,24,40),(0xb14a19c0f3ea7af7684,24,42),(0x1d0564ed0ffcbbcb2b7f2,24,52),(0x49853d0c99cf688189006,24,54),(0x77f9fdace908a9c4766c,24,56),(0xb3589e3a86f730f88ac,25,28),(0xb494a9e0f315a66551ac,25,29),(0x616944732128a3278124,25,51),(0xefed0f1b4b35d6ef3486,25,56),(0xa418cd4fe00feb0e2062,26,43),(0x468ed79b33f2fe22c3de,29,47),(0xef40e38143278e68e154,29,49),(0x142c3239d81ce74b8a4c,31,32),(0x1c05d8b925169fa6d5ae,31,48),(0xed8ae3bcf19750de6082,31,56),(0x92d1d7ce591e9f6549e8,32,33),(0x5c73809d82991d6eda864,32,36),(0x4a4fa2f6d6a614d92cce2,32,43),(0x333e1aa6b31dc6fa34dd6,32,51),(0x3bb2e0575466a61f7320c,32,55),(0x4deaacf0a5ee5e81793c,33,40),(0x2551a8894b99696f3f1ea,33,47),(0x2b3d39a014d79b1236c82,33,52),(0x1428cee49be334c332f48,33,54),(0x6cfc3f60b63c5450329ba,33,55),(0x6b5aa654c58b27899fe8,33,56),(0x1e069af8a8eadd6b98d2,36,51),(0x330e503a48b58039bebd,40,49),(0x80e7fe3a66228a22920,40,51),(0x28188cad3d165ec9dfb88,45,48),(0x1ddf89947065f1e8161e,48,51),(0xcf0c61774964f5cad5d4,48,52),(0x494a5e1528eff1120feec,48,55),(0x28f20841fcf87ad3068d,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x8ad34c1b616ba80c84ac,![1,-1,3,1,-1,4,-1,-2,-1,-3,-2,0,-1]),(0x32c28fbd062344458f44,![2,0,0,4,-1,-2,-3,4,2,-1,1,2,-3]),(0x182074bf338891cd28be0,![1,0,3,1,0,4,-2,-2,-1,-3,1,-1,-1]),(0x15449e2ad7155b7cd5a48,![0,2,-3,0,4,-1,0,-1,-1,-1,0,0,1]),(0x100a8250c48f5a10e6630,![1,4,4,1,-1,-3,-1,0,-1,-1,-2,0,1])]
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
theorem conclusion : AffineWireTree.Solves t5697 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5697

namespace W113Vega13.C00.N5698
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5698
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5698.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xd7899d392463940d788ed8a,0x200100111100,[.raw 2 0x3fdf55f 24 0x12b02193719367d347d2f0429062832166e0e3c0d04a613]⟩,⟨2,0xad769fb5aaafdc4ff6afcc,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x4dfc58196b25892817b176e,0x1001010200110,[.raw 2 0x1f77fd7 27 0x130020c040a37053301280a2414230a2206210420021a0a001e15]⟩,⟨2,0x34ea8c517099b953d18fda,0x110101011021,[.raw 2 0x35ddd7d 14 0x1380137012b0204080130020c04]⟩,⟨2,0x19d8f9e648b3af3e4b17c84,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xb158c04fe5087015e4f80bc,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x22114254df172f3f7e50e6c,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0201360204020006]⟩,⟨2,0x5163e00ced3bfbaf8487ea6,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013602]⟩,⟨2,0x9ed2ac0a5f6eb181893de34,0x1211011000011,[.raw 2 0x1d75ff5 24 0x193719367d347d2f0429062832166e0e3c0d04a613012b02]⟩,⟨2,0xb2287b17355f354dabc69a,0x1011011200011,[.raw 2 0x1d75ff5 26 0x323832371936192e03290228142014191e16281501e115012b02]⟩,⟨2,0x15bb39c767c60e85df7876c,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110136020004]⟩,⟨2,0x66262a05ef3034c8bf4764c,0x1001010101120,[.raw 2 0x1f7775f 14 0x1380136012b0202080137020404]⟩,⟨2,0x1bdc89b83a075f6bf69186,0x1001011200011,[.raw 2 0x1f75ff5 10 0x12e020004012b020a04]⟩,⟨2,0x18ea152195de2b4d00ca03c,0x110101211001,[.raw 2 0x35ddd7d 27 0xa37053301280a2414230a2206210420021a0a001e150130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5698.length) := [(0x3534b988a8e1a86714cae22,0,38),(0x3801664fb4a142c3cc32c04,0,40),(0x5a6ca61d7c035c0ef58358,2,40),(0x281ea217443f3872ff2aa598,10,31),(0x2419c709bc54e5f6b8bf5ea,10,40),(0x3824d72c2b0f4b2d06993e0,13,13),(0x2712388358b8277689d6150,13,29),(0x24dd339983a6721a640a692,13,47),(0x1040afdd3ce3e6e1808fcc84,13,56),(0x5698820025fdfc82ad13e40,14,24),(0x326bd28fcf09c24c368be34,14,31),(0x13b7527d1eea8ed2db45c49c,14,36),(0x86fdb9421e10e16c58ce9a,14,40),(0x12b48bf3c3c30114729e1600,14,54),(0x2237cd57d4ca6695738df4d6,14,55),(0x84d31371ece6185281b62a,14,56),(0x42323f5a7528d2f5a9dd9d2,15,51),(0x9c6ef245eeb7a33092329a6,16,49),(0x4494e9fa826a6673eb9032e,17,56),(0x293c33464dc84fc1bda4f10,18,49),(0x82e51941c3e76c0d0bf8884,22,31),(0x4b0a1bee21a0447d8c5e00,22,35),(0x99f6c4fe661b1a407c4158,22,36),(0x61f311d4edbbed02bde560e,22,46),(0x41528500888f18bfb6f74ee,22,47),(0x1023da1fe0fd2fc85ec95286,22,48),(0xcd3783f36b77ae0f9ddb190,22,49),(0x11763019f6f2f9fb0d22ec6,22,54),(0x28cb0915f9cd663b9feb29c,24,31),(0xee8088fd800b294025dca90,24,32),(0x80b2c8ea10e283e64eae26,24,38),(0x1b4c00c926b600b48c8a22,24,39),(0x1720794284026c87ae6e04e,24,40),(0x1049d7b660dab0bf37f4b8a,24,47),(0xaff3c3aab2065ee539ac0e2,24,52),(0x108bd8695bf3eadb351fcb96,24,53),(0x23fbf27f7c31c4c4ccccab92,24,54),(0x5e7cbae26f7a76b652dee18,25,29),(0x98218a5b22514b110fa1530,25,43),(0x1383d4847eaabb62cd73d8e,26,43),(0xd1ba7bfd56574d2fcf9574,26,54),(0xc6b6af389fa8ce2d9c5dde,27,56),(0x207efc588506d619b0be4db0,29,36),(0x1eaf099bb5cf644d2dbd555c,29,47),(0x1953fcfab215704acd2be94a,29,49),(0x2425159bd3b128a92c014e6,29,54),(0x6d72b7c22b1526874df27c0,29,56),(0x3b6a9c4f56d11c8113fca34,31,32),(0x6e662899b4f8ad136a381de,31,48),(0x8141793c377e065ac8ca10a,31,49),(0x5bd5719012de85ab51fd240,32,32),(0x510d57275d8d38def86e00,32,40),(0x276390a18e9dd9f5da992e9a,32,43),(0x877654df797fdc9e9cffbde,32,48),(0x18ab6fbd44852b94d2be75ce,32,55),(0xd52746faf9a91886d9bf18,33,40),(0xb4d93a7e9f1ed983a3a5d88,33,52),(0x2e2ef60a577ff9a2c496808,33,54),(0x22cdf2d73bae98e40ac328d8,33,55),(0x22a843c9b9c9c99f5194979,38,56),(0x51c33733707c9e2c8be183,39,48),(0xc80918183eea8560b812b5,40,49),(0xa11102451d13f6d5577a,42,48),(0x70db63aa5c0edf684517433,43,51),(0x61bc7fd0d39ab367cd38fcf,43,56),(0xa3e3d8faf63ddf55003e269,47,49),(0x522b04104559628fe17eaeb,47,56),(0x5f10c4c667d8b39d621c072,48,52),(0x329edfdb8c2162f5df889542,48,55),(0xb4f90820161b63eb2497ec,49,52),(0xc5c397dea13dd4ce5880f9f,49,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2378521a2c33a05b5e22350,![1,1,3,2,0,-2,-2,2,-2,0,-3,4,2]),(0x4669e488750bb63f36e35e8,![0,1,2,-1,-2,4,1,-4,-3,0,-1,-2,1]),(0x6443bc1e35fbe7f46514,![5,-11,-21,11,18,-40,-15,39,33,-5,10,24,-12]),(0xdaf1573a3e2bdfddbc7700,![1,1,4,2,-1,-1,-2,1,-1,-2,0,1,2]),(0x1cfd0772e3121f4db03c54,![5,15,40,23,-9,-12,-21,10,-11,-19,0,8,19]),(0x4ab989f01692fd130e8d52c,![4,0,-2,3,1,3,-2,-1,0,-3,2,-1,-2])]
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
theorem conclusion : AffineWireTree.Solves t5698 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5698

namespace W113Vega13.C00.N5699
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5699
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5699.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x36e8b,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b020a350a3405320f2c0a240a22080e020d1e11]⟩,⟨2,63203,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b020a3505340532052e0a2c14240a23021d021606150a0a1917]⟩,⟨2,2796,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,31628,0x1001010112001,[.raw 2 0x1f775fd 6 0x13502012d02]⟩,⟨2,90884,0x1001020111001,[.raw 2 0x1f7f57d 12 0x1350201310130012c022408]⟩,⟨2,0x2a466,0x1001010200110,[.raw 2 0x1f77fd7 25 0x130020c040a350534052c14240a230620021d021c14001413]⟩,⟨2,18100,0x1001020111100,[.raw 2 0x1f7f55f 12 0x1350131013006012c022404]⟩,⟨2,0x1f283,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013502]⟩,⟨2,0x24244,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13501310130022408012c02]⟩,⟨2,72254,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013501310130022408]⟩,⟨2,47414,0x110101211001,[.raw 2 0x35ddd7d 25 0xa350534052c14240a230620021d021c140014130130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5699.length) := [(18615,0,0),(36947,0,1),(37271,0,2),(37070,0,3),(36881,0,4),(37176,0,5),(37211,0,6),(37378,0,7),(37371,0,8),(37237,0,9),(0x3d2149,0,10),(37195,0,11),(37063,0,12),(0x367de,0,45),(0x64873,0,48),(0x27560f,0,49),(19078,1,1),(37066,1,2),(37565,1,3),(38344,1,4),(37193,1,5),(36868,1,6),(36301,1,7),(36465,1,8),(36857,1,9),(37110,1,10),(36814,1,11),(37558,1,12),(18621,2,2),(37217,2,3),(37142,2,4),(37293,2,5),(37244,2,6),(37115,2,7),(37218,2,8),(37106,2,9),(37332,2,10),(37160,2,11),(37058,2,12),(18472,3,3),(37077,3,4),(36914,3,5),(37135,3,6),(37306,3,7),(37164,3,8),(37174,3,9),(36899,3,10),(37189,3,11),(37231,3,12),(18933,4,4),(36954,4,5),(36875,4,6),(36723,4,7),(36717,4,8),(36931,4,9),(36866,4,10),(36785,4,11),(37521,4,12),(0x84884,4,24),(0x9b370,4,43),(0x121b3c,4,52),(18696,5,5),(37176,5,6),(37274,5,7),(37499,5,8),(36944,5,9),(37377,5,10),(36896,5,11),(37047,5,12),(18616,6,6),(37395,6,7),(37347,6,8),(37278,6,9),(37172,6,10),(37282,6,11),(37103,6,12),(18769,7,7),(37397,7,8),(37481,7,9),(37291,7,10),(37537,7,11),(36999,7,12),(18722,8,8),(37254,8,9),(37528,8,10),(37247,8,11),(37001,8,12),(18725,9,9),(37008,9,10),(37546,9,11),(37122,9,12),(18700,10,10),(36926,10,11),(37046,10,12),(8956,10,40),(0x565bc,10,43),(0x1e358c,10,51),(0xa9e4f,10,53),(18796,11,11),(37123,11,12),(18668,12,12),(0xad327,12,48),(0x307f5,12,53),(15418,13,22),(45885,13,52),(19056,14,33),(0x6ccbb,14,45),(0x274c3,14,51),(46088,15,22),(17503,22,31),(0x11c757,22,36),(51810,22,47),(0xfb01e,22,48),(0x6fab7,22,49),(0x555df,22,53),(0x47f90,24,35),(0xf8ba7,24,36),(0x525d8,24,48),(35298,24,49),(0x3c377,24,50),(0x9cd79,24,53),(23428,25,52),(46051,27,45),(0x5672d,28,36),(0x1e325,29,43),(45490,29,47),(0x3c3e4,29,48),(0x350bd,29,50),(0x59ed6,29,52),(0xac5a0,29,53),(372,32,40),(0x5e5b2,32,43),(21393,32,45),(0x3f509,32,51),(7112,33,40),(77779,33,43),(0x3cbd8,33,48),(0x4320f,33,50),(0x8e618,33,52),(0x296c81,34,49),(0x124689,34,53),(43389,35,52),(13149,36,40),(0x245a8a,36,43),(0x288b96,36,45),(0x4c6ea,36,49),(0x151667,36,50),(37540,40,49),(4016,40,51),(31621,42,45),(0x38557,43,43),(0x18ab19,43,48),(0x6fe4a,43,51),(0x1e117,43,52),(0xef090,43,53),(0x5c9dc,45,48),(86378,47,50),(0x96da7,48,48),(0xf114c,48,50),(0x39348f,48,52),(0x35ed9a,49,52),(0x637b7,50,50),(0x5684d,50,53),(0x3b33b,52,52),(0x1b73a9,52,53),(0x50ab7,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(967,![11,-40,3,-4,-33,4,11,23,20,11,7,14,-14]),(516,![4,0,12,-15,-2,38,-4,-11,22,-31,35,-40,-8]),(0x1ad77,![4,-1,4,-1,2,0,-3,0,0,0,-1,1,0]),(429,![6,-40,-13,37,28,26,3,-20,-23,10,19,6,7])]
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
theorem conclusion : AffineWireTree.Solves t5699 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5699

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve5699 : AffineWireTree.Solves t5699 goal := N5699.conclusion
theorem solve5698 : AffineWireTree.Solves t5698 goal := N5698.conclusion
theorem solve5697 : AffineWireTree.Solves t5697 goal := N5697.conclusion
theorem solve5696 : AffineWireTree.Solves t5696 goal := AffineWireTree.combine t5696 l5696 goal solve5697 solve5698
theorem solve5695 : AffineWireTree.Solves t5695 goal := N5695.conclusion
theorem solve5694 : AffineWireTree.Solves t5694 goal := AffineWireTree.combine t5694 l5694 goal solve5695 solve5696
theorem solve5693 : AffineWireTree.Solves t5693 goal := N5693.conclusion
theorem solve5692 : AffineWireTree.Solves t5692 goal := N5692.conclusion
theorem solve5691 : AffineWireTree.Solves t5691 goal := N5691.conclusion
theorem solve5690 : AffineWireTree.Solves t5690 goal := AffineWireTree.combine t5690 l5690 goal solve5691 solve5692
theorem solve5689 : AffineWireTree.Solves t5689 goal := AffineWireTree.combine t5689 l5689 goal solve5690 solve5693
theorem solve5688 : AffineWireTree.Solves t5688 goal := N5688.conclusion
theorem solve5687 : AffineWireTree.Solves t5687 goal := N5687.conclusion
theorem solve5686 : AffineWireTree.Solves t5686 goal := N5686.conclusion
theorem solve5685 : AffineWireTree.Solves t5685 goal := AffineWireTree.combine t5685 l5685 goal solve5686 solve5687
theorem solve5684 : AffineWireTree.Solves t5684 goal := AffineWireTree.combine t5684 l5684 goal solve5685 solve5688
theorem solve5683 : AffineWireTree.Solves t5683 goal := N5683.conclusion
theorem solve5682 : AffineWireTree.Solves t5682 goal := AffineWireTree.combine t5682 l5682 goal solve5683 solve5684
theorem solve5681 : AffineWireTree.Solves t5681 goal := N5681.conclusion
theorem solve5680 : AffineWireTree.Solves t5680 goal := AffineWireTree.combine t5680 l5680 goal solve5681 solve5682
theorem solve5679 : AffineWireTree.Solves t5679 goal := AffineWireTree.combine t5679 l5679 goal solve5680 solve5689
theorem solve5678 : AffineWireTree.Solves t5678 goal := AffineWireTree.combine t5678 l5678 goal solve5679 solve5694
theorem solve5677 : AffineWireTree.Solves t5677 goal := AffineWireTree.combine t5677 l5677 goal solve5678 solve5699
theorem solve5676 : AffineWireTree.Solves t5676 goal := N5676.conclusion
theorem solve5675 : AffineWireTree.Solves t5675 goal := N5675.conclusion
theorem solve5674 : AffineWireTree.Solves t5674 goal := N5674.conclusion
theorem solve5673 : AffineWireTree.Solves t5673 goal := N5673.conclusion
theorem solve5672 : AffineWireTree.Solves t5672 goal := AffineWireTree.combine t5672 l5672 goal solve5673 solve5674
theorem solve5671 : AffineWireTree.Solves t5671 goal := AffineWireTree.combine t5671 l5671 goal solve5672 solve5675
theorem solve5670 : AffineWireTree.Solves t5670 goal := AffineWireTree.combine t5670 l5670 goal solve5671 solve5676
theorem solve5669 : AffineWireTree.Solves t5669 goal := N5669.conclusion
theorem solve5668 : AffineWireTree.Solves t5668 goal := AffineWireTree.combine t5668 l5668 goal solve5669 solve5670
theorem solve5667 : AffineWireTree.Solves t5667 goal := N5667.conclusion
theorem solve5666 : AffineWireTree.Solves t5666 goal := N5666.conclusion
theorem solve5665 : AffineWireTree.Solves t5665 goal := N5665.conclusion
theorem solve5664 : AffineWireTree.Solves t5664 goal := AffineWireTree.combine t5664 l5664 goal solve5665 solve5666
theorem solve5663 : AffineWireTree.Solves t5663 goal := AffineWireTree.combine t5663 l5663 goal solve5664 solve5667
theorem solve5662 : AffineWireTree.Solves t5662 goal := AffineWireTree.combine t5662 l5662 goal solve5663 solve5668
theorem solve5661 : AffineWireTree.Solves t5661 goal := AffineWireTree.combine t5661 l5661 goal solve5662 solve5677
theorem solve5660 : AffineWireTree.Solves t5660 goal := N5660.conclusion
theorem solve5659 : AffineWireTree.Solves t5659 goal := N5659.conclusion
theorem solve5658 : AffineWireTree.Solves t5658 goal := AffineWireTree.combine t5658 l5658 goal solve5659 solve5660
theorem solve5657 : AffineWireTree.Solves t5657 goal := N5657.conclusion
theorem solve5656 : AffineWireTree.Solves t5656 goal := N5656.conclusion
theorem solve5655 : AffineWireTree.Solves t5655 goal := N5655.conclusion
theorem solve5654 : AffineWireTree.Solves t5654 goal := AffineWireTree.combine t5654 l5654 goal solve5655 solve5656
theorem solve5653 : AffineWireTree.Solves t5653 goal := N5653.conclusion
theorem solve5652 : AffineWireTree.Solves t5652 goal := N5652.conclusion
theorem solve5651 : AffineWireTree.Solves t5651 goal := N5651.conclusion
theorem solve5650 : AffineWireTree.Solves t5650 goal := AffineWireTree.combine t5650 l5650 goal solve5651 solve5652
theorem solve5649 : AffineWireTree.Solves t5649 goal := AffineWireTree.combine t5649 l5649 goal solve5650 solve5653
theorem solve5648 : AffineWireTree.Solves t5648 goal := N5648.conclusion
theorem solve5647 : AffineWireTree.Solves t5647 goal := AffineWireTree.combine t5647 l5647 goal solve5648 solve5649
theorem solve5646 : AffineWireTree.Solves t5646 goal := AffineWireTree.combine t5646 l5646 goal solve5647 solve5654
theorem solve5645 : AffineWireTree.Solves t5645 goal := AffineWireTree.combine t5645 l5645 goal solve5646 solve5657
theorem solve5644 : AffineWireTree.Solves t5644 goal := N5644.conclusion
theorem solve5643 : AffineWireTree.Solves t5643 goal := N5643.conclusion
theorem solve5642 : AffineWireTree.Solves t5642 goal := AffineWireTree.combine t5642 l5642 goal solve5643 solve5644
theorem solve5641 : AffineWireTree.Solves t5641 goal := AffineWireTree.combine t5641 l5641 goal solve5642 solve5645
theorem solve5640 : AffineWireTree.Solves t5640 goal := AffineWireTree.combine t5640 l5640 goal solve5641 solve5658
theorem solve5639 : AffineWireTree.Solves t5639 goal := N5639.conclusion
theorem solve5638 : AffineWireTree.Solves t5638 goal := N5638.conclusion
theorem solve5637 : AffineWireTree.Solves t5637 goal := N5637.conclusion
theorem solve5636 : AffineWireTree.Solves t5636 goal := N5636.conclusion
theorem solve5635 : AffineWireTree.Solves t5635 goal := AffineWireTree.combine t5635 l5635 goal solve5636 solve5637
theorem solve5634 : AffineWireTree.Solves t5634 goal := AffineWireTree.combine t5634 l5634 goal solve5635 solve5638
theorem solve5633 : AffineWireTree.Solves t5633 goal := AffineWireTree.combine t5633 l5633 goal solve5634 solve5639
theorem solve5632 : AffineWireTree.Solves t5632 goal := N5632.conclusion
theorem solve5631 : AffineWireTree.Solves t5631 goal := AffineWireTree.combine t5631 l5631 goal solve5632 solve5633
theorem solve5630 : AffineWireTree.Solves t5630 goal := AffineWireTree.combine t5630 l5630 goal solve5631 solve5640
theorem solve5629 : AffineWireTree.Solves t5629 goal := AffineWireTree.combine t5629 l5629 goal solve5630 solve5661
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
    have v5629 : Valid t5629 x := by
      refine push_valid 38 t5501 ⟨negLinear l5501, true⟩ x v5501 ?_
      change 0 < evalLinear (negLinear l5501) x
      rw [evalLinear_neg, e5501]
      exact neg_pos.mpr (hneg 3215 (by decide))
    exact solve5629 x (fun j => hw.nonneg _) (weights_mass w hw) v5629
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := W113Vega13.PhysicalCase.solution
