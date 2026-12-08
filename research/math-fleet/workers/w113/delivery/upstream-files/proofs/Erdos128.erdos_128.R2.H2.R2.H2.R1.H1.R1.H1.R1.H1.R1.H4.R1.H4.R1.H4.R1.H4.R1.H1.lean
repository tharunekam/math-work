import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1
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
def t8832 := AffineClosure.negative t0 l0
def l8832 : Linear 13 := ![1,1,-1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t11714 := AffineClosure.negative t8832 l8832
def l11714 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t12104 := AffineClosure.negative t11714 l11714
def l12104 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t15748 := AffineClosure.negative t12104 l12104
def l15748 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t17512 := AffineClosure.negative t15748 l15748
def l17512 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t18638 := AffineClosure.negative t17512 l17512
def l18638 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18639 := AffineClosure.positive t18638 l18638
def l18639 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t18640 := AffineClosure.positive t18639 l18639
def l18640 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t18641 := AffineClosure.positive t18640 l18640
def l18641 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,-1,-1]
def t18642 := AffineClosure.positive t18641 l18641
def l18642 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t18643 := AffineClosure.positive t18642 l18642
def l18643 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t18644 := AffineClosure.positive t18643 l18643
def l18644 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t18645 := AffineClosure.positive t18644 l18644
def t18646 := AffineClosure.negative t18644 l18644
def l18646 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,-1,1,1]
def t18647 := AffineClosure.positive t18646 l18646
def t18648 := AffineClosure.negative t18646 l18646
def t18649 := AffineClosure.negative t18643 l18643
def l18649 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t18650 := AffineClosure.positive t18649 l18649
def t18651 := AffineClosure.negative t18649 l18649
def l18651 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t18652 := AffineClosure.positive t18651 l18651
def t18653 := AffineClosure.negative t18651 l18651
def l18653 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,1,-1,1,-1,-1]
def t18654 := AffineClosure.positive t18653 l18653
def t18655 := AffineClosure.negative t18653 l18653
def t18656 := AffineClosure.negative t18642 l18642
def l18656 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t18657 := AffineClosure.positive t18656 l18656
def t18658 := AffineClosure.negative t18656 l18656
def t18659 := AffineClosure.negative t18641 l18641
def l18659 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t18660 := AffineClosure.positive t18659 l18659
def t18661 := AffineClosure.negative t18659 l18659
def l18661 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t18662 := AffineClosure.positive t18661 l18661
def t18663 := AffineClosure.negative t18661 l18661
def l18663 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t18664 := AffineClosure.positive t18663 l18663
def l18664 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,-1,-1,1]
def t18665 := AffineClosure.positive t18664 l18664
def t18666 := AffineClosure.negative t18664 l18664
def t18667 := AffineClosure.negative t18663 l18663
def t18668 := AffineClosure.negative t18640 l18640
def l18668 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t18669 := AffineClosure.positive t18668 l18668
def l18669 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t18670 := AffineClosure.positive t18669 l18669
def l18670 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t18671 := AffineClosure.positive t18670 l18670
def l18671 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t18672 := AffineClosure.positive t18671 l18671
def t18673 := AffineClosure.negative t18671 l18671
def t18674 := AffineClosure.negative t18670 l18670
def l18674 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t18675 := AffineClosure.positive t18674 l18674
def l18675 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t18676 := AffineClosure.positive t18675 l18675
def l18676 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t18677 := AffineClosure.positive t18676 l18676
def l18677 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,-1]
def t18678 := AffineClosure.positive t18677 l18677
def l18678 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t18679 := AffineClosure.positive t18678 l18678
def t18680 := AffineClosure.negative t18678 l18678
def t18681 := AffineClosure.negative t18677 l18677
def l18681 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t18682 := AffineClosure.positive t18681 l18681
def t18683 := AffineClosure.negative t18681 l18681
def t18684 := AffineClosure.negative t18676 l18676
def l18684 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,-1]
def t18685 := AffineClosure.positive t18684 l18684
def l18685 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t18686 := AffineClosure.positive t18685 l18685
def t18687 := AffineClosure.negative t18685 l18685
def t18688 := AffineClosure.negative t18684 l18684
def t18689 := AffineClosure.negative t18675 l18675
def l18689 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,-1]
def t18690 := AffineClosure.positive t18689 l18689
def l18690 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t18691 := AffineClosure.positive t18690 l18690
def t18692 := AffineClosure.negative t18690 l18690
def t18693 := AffineClosure.negative t18689 l18689
def t18694 := AffineClosure.negative t18674 l18674
def l18694 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t18695 := AffineClosure.positive t18694 l18694
def t18696 := AffineClosure.negative t18694 l18694
def l18696 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t18697 := AffineClosure.positive t18696 l18696
def l18697 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t18698 := AffineClosure.positive t18697 l18697
def t18699 := AffineClosure.negative t18697 l18697
def t18700 := AffineClosure.negative t18696 l18696
def l18700 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t18701 := AffineClosure.positive t18700 l18700
def l18701 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t18702 := AffineClosure.positive t18701 l18701
def t18703 := AffineClosure.negative t18701 l18701
def t18704 := AffineClosure.negative t18700 l18700
def t18705 := AffineClosure.negative t18669 l18669
def l18705 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,1,1,1,-1]
def t18706 := AffineClosure.positive t18705 l18705
def l18706 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,-1]
def t18707 := AffineClosure.positive t18706 l18706
def l18707 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t18708 := AffineClosure.positive t18707 l18707
def t18709 := AffineClosure.negative t18707 l18707
def t18710 := AffineClosure.negative t18706 l18706
def l18710 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,-1,1,1]
def t18711 := AffineClosure.positive t18710 l18710
def l18711 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t18712 := AffineClosure.positive t18711 l18711
def l18712 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t18713 := AffineClosure.positive t18712 l18712
def l18713 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18714 := AffineClosure.positive t18713 l18713
def t18715 := AffineClosure.negative t18713 l18713
def t18716 := AffineClosure.negative t18712 l18712
def l18716 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t18717 := AffineClosure.positive t18716 l18716
def t18718 := AffineClosure.negative t18716 l18716
def t18719 := AffineClosure.negative t18711 l18711
def t18720 := AffineClosure.negative t18710 l18710
def t18721 := AffineClosure.negative t18705 l18705
def l18721 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t18722 := AffineClosure.positive t18721 l18721
def t18723 := AffineClosure.negative t18721 l18721
def l18723 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18724 := AffineClosure.positive t18723 l18723
def t18725 := AffineClosure.negative t18723 l18723
def l18725 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t18726 := AffineClosure.positive t18725 l18725
def t18727 := AffineClosure.negative t18725 l18725
def l18727 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t18728 := AffineClosure.positive t18727 l18727
def t18729 := AffineClosure.negative t18727 l18727
def l18729 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,-1]
def t18730 := AffineClosure.positive t18729 l18729
def t18731 := AffineClosure.negative t18729 l18729
def t18732 := AffineClosure.negative t18668 l18668
def l18732 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t18733 := AffineClosure.positive t18732 l18732
def t18734 := AffineClosure.negative t18732 l18732
def l18734 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t18735 := AffineClosure.positive t18734 l18734
def l18735 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t18736 := AffineClosure.positive t18735 l18735
def t18737 := AffineClosure.negative t18735 l18735
def l18737 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t18738 := AffineClosure.positive t18737 l18737
def t18739 := AffineClosure.negative t18737 l18737
def t18740 := AffineClosure.negative t18734 l18734
def l18740 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,1,1]
def t18741 := AffineClosure.positive t18740 l18740
def l18741 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t18742 := AffineClosure.positive t18741 l18741
def l18742 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t18743 := AffineClosure.positive t18742 l18742
def l18743 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t18744 := AffineClosure.positive t18743 l18743
def t18745 := AffineClosure.negative t18743 l18743
def t18746 := AffineClosure.negative t18742 l18742
def t18747 := AffineClosure.negative t18741 l18741
def t18748 := AffineClosure.negative t18740 l18740
end W113Vega13.C00

namespace W113Vega13.C00.N18645
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18645
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18645.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x492a4ec8c1ef1a3a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x554b4a9e9efebf2,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0xd70510656dc8e784,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x5a25639e4fc412ec,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x68135ba982fb00e,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13302012c0209020306]⟩,⟨2,0x82dcc0562790685a,0x1010010001211,[.raw 2 0x1df7f75 10 0x133020304012c020904]⟩,⟨2,0x25cb2fd9b549e40,0x111001010211,[.raw 2 0x357ddf5 19 0x5370534053305310a23061d04110a0f013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18645.length) := [(0xbb0f9dfe8d77e198,1,17),(0xee5d61e8bef107ac,3,14),(0xa7325a9f7d388348,3,21),(0x1136b4cbbea32c8ec,3,26),(0x94875de42a31959c,3,31),(0x17ec8367b029caf1c,3,33),(0x220cd9f99f9577b8,3,38),(0x40d5dafc9cb82b04,3,40),(0x1651c0f51cb7355c,3,41),(0x40cfbf31f8328ca8,3,42),(0x24644775622691910,12,44),(0x1c7e3e6899327618,13,48),(0x137b777d17370d30,13,55),(0x7279a9f01cb8451e,14,54),(0xbbd99b0762a03378,16,46),(0x13e933d7a7588988,17,25),(0x43eee638701d0c00,17,29),(0x82159c3199fd044a,17,44),(0xefda9554a283ddec,17,47),(0x4eff2c2589a94ef2,17,54),(0x3a2975b04057412a,17,55),(0x30c90b5b071c0c52,18,44),(0xd6241abfa0323c12,18,51),(0x8d6920bd3394fcc,19,44),(0x833c28cc898b4c6c,20,46),(0x24f241064a9f626e,20,52),(0x1a69e23b35cf7e0c,22,29),(0x62aab5f59884abf6,22,48),(0x3652a8e20b0743e6,22,54),(0x70bde6ea8d5349bc,22,55),(0x452fc9f440bad960,24,32),(0x2adf3b2e581ff10,24,48),(0x50355c9cb79ae1c0,24,52),(0x384cd05773501cc,25,32),(0x77b162ae4a453d3a,25,46),(0x61442d38d884a1aa,25,49),(0x1ae36cb7840aa8fd8,25,51),(0x182995ea2ee97862,25,52),(0x193753542d4fb4ba8,26,35),(0x149b9da3a1d5fad94,27,35),(0x81cd59c74e67e94,27,47),(0x15f6aa9c6d31c2f48,29,29),(0x14df3ad8aeb89f59c,29,32),(0x273bf6f4149738474,29,46),(0x53ab1b9cc0650622,29,47),(0x814839da5a09d232,29,48),(0xa7b8c3e15a1518cc,29,52),(0x62c6083ef93d8114,30,35),(0x2a054e3dcd672c34,30,52),(0x4794e1eb37dd30ca,30,53),(0x84fa005b1a3b86d0,31,35),(0xaa66b7943f9717dc,31,51),(0x861985020374c268,32,32),(0x6e6ca516a78ebd7a,32,46),(0xdac35d1f3d6df4ae,32,52),(0x40759da26bf1a6a6,32,55),(0x17cbd0f8cb2a1974c,33,34),(0x99f3be08a07aadce,33,47),(0x8f50c601d97fbaf8,33,51),(0xb302df0250d962c,35,38),(0x130e2677b30d3332,35,40),(0x4dfd2dea9defdc90,35,41),(0x1fa8201b0e5f1138,35,55),(0x7d0a3c0031ffec32,36,51),(0x1c1a253b3e4ef92e,38,47),(0xca2d0ebf61ce4c6,38,48),(0x1a9e092b55109bd,38,54),(0x1e451258db69ecd7,38,55),(0x12f6929e0c85fbf1,39,44),(0x50073284ba4d036,40,48),(0x550bfce54193321,40,49),(0x5af269b4223ad3f,40,52),(0x3ce6e59f2e8939c,40,54),(0x19806a1990b98fe,40,55),(0x13a70c736ca0241e,41,48),(0x64c25967949fe15c,43,55),(0x3378b215a48913cd,44,47),(0x13e23bab3ae76d282,46,51),(0x208cfa017e1d52dcf,48,50),(0xea11f61b35d20b70,49,49),(0xc180984ffa7f8d5,49,55),(0x375ad1a9c289c8579,51,55),(0x285a629e1f583467,52,52)]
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
theorem conclusion : AffineWireTree.Solves t18645 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18645

namespace W113Vega13.C00.N18647
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18647
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18647.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x6bac53dc33f3d43090,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x2c1dabd73bb84888b4,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x1300205383c230420021e101d041c041a021602150213040d2d17]⟩,⟨2,0x17624ef0106adeafb6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x684af26ba00e8c680,0x1011010001211,[.raw 2 0x1d77f75 8 0x132020304012c02]⟩,⟨2,0xc70a61d45a2ef405c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013702]⟩,⟨2,0x260e98f1a9ac30dddc,0x1010010001211,[.raw 2 0x1df7f75 10 0x133020304012c020904]⟩,⟨2,0x39480215148304ac6,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020b04013702]⟩,⟨2,0x18bc03ccbeb3b8ca06,0x2010010000111,[.raw 2 0x3df7fd5 8 0x133020137020b04]⟩,⟨2,0x7eaccbfa6b9f2250e,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18647.length) := [(0x250437961e74f2c6f8,3,23),(0x1bb61d268889b777c48,3,26),(0x61c46dda5f7dee7b7c,3,33),(0x20958c3f6659191cd8,3,38),(0xf5f4d663147b8f966,3,39),(0x7ae1ee6d3c28fd570,3,40),(0x14bbfdefc333415932,3,41),(0x2614c7e33940b029d4,3,42),(0x3078e96036d9cbe3c,13,35),(0x30cbbd42867de922a8,13,46),(0xe2a0a24c3fa12f0a0,13,48),(0x1dfebb09f70d9776de,13,52),(0x4511715550ab5b95a,14,48),(0x1bb1d70076626638ca,14,52),(0xfb785e27f2bac0f24,14,56),(0x1643c0fe870b50c778,15,34),(0x7d0773465d8f95e93c,15,35),(0x872de264be496f2a08,15,51),(0x3d2df3c48e2cec0526,15,52),(0x1c1fa8812397669264,15,56),(0x7f5bdaefb553c1c74,17,25),(0x2d745f1909d4b23a98,17,29),(0x8c707da5c10d58784,17,48),(0xd13eb6595328c3ffa,17,54),(0x138ddf34c6fdb93434,17,55),(0x85ec9fda9a75560e76,17,56),(0x2b93a8066b38afed42,18,54),(0x908a0f35c687ad8e0c,20,46),(0xff08f6c59366c6a48,21,46),(0x9dced4806c384357e,21,52),(0xcaf613ade7ba8be32,21,56),(0x1169776f1c309c4494,22,29),(0x1c0b2f342715331820,24,32),(0xd1cc65af019ec553c,24,35),(0x672ec66b4bfb7fe9f0,25,35),(0x69bd42e2df918d50a,25,44),(0xf17c4d33f7aa2551c,25,46),(0x69d002795574ef734,25,49),(0x9082d3cd2b37f6ba5a,25,51),(0x504b909a87789d78,25,53),(0x51897eaa17d44aa818,26,35),(0x598dd89dd4cba09e4,26,49),(0xa0c3609fe641e0826,26,52),(0x5aa15ce67f59adb9a8,29,29),(0xb9ba6965bbfd3ab5e0,29,32),(0xcea2599352a15741c4,29,46),(0xadeff6b3e2ae313b0,29,50),(0xec2a125fbf258a8dc,30,32),(0x282cf6159a6b73c9d4,30,51),(0x1d9a07eef7009b49ac,31,32),(0xb87811e5f9a044ac24,31,35),(0x3cfb40e9cf0dc32686,31,51),(0x307235f50422ea8424,32,32),(0x23641d94ff3fca805a,32,44),(0x482577676460cca4d2,32,46),(0xa10ff72989e1514ba8,33,34),(0x4c4f12eb0891303b98,33,47),(0x42e19914642e70a6c,33,51),(0x6e16f1f16019c13ae,34,40),(0xeb4b3725bd31995ac,35,40),(0xf059b833df4116466,35,41),(0x431ed78510615aff2,38,48),(0x116e1b88c45b045efa,38,49),(0x813beaba7117a5c04,38,52),(0x39804618695c5bda0,38,56),(0x2b41b71d1330ea7b1,39,44),(0x8d474fead4548975a,40,48),(0xb954b4b77d1c0398,40,49),(0x9661e40572101153,40,52),(0x2931903d9e9edec32,40,56),(0x8ef94e8c856858524,41,46),(0x4996cb58b816ce671,42,56),(0x1509f83d5dbc86cb5e4,44,47),(0x7f563c85aaa1006214,44,55),(0x915e278f15ce11e4ca,46,51),(0x28602e306177f1f31e,46,53),(0x405d716047d83c10e2,47,47),(0xbda071f660a490ddc,47,55),(0x260a1e5f388403e29b,51,52),(0x2a59a2b8547dd8fb7a,52,52),(0xcd195da726f3bfb322,53,56),(0x4043cbb1a07c86a682,55,55)]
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
theorem conclusion : AffineWireTree.Solves t18647 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18647

namespace W113Vega13.C00.N18648
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18648
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18648.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x418cf95eac69d8,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x4430fca4beea78,0x1001010101210,[.raw 2 0x1f77777 12 0x12f0201380133012c020b08]⟩,⟨2,0x27d7c888137eec,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x1467c9cbd6fd16,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xab4e51add6fc6,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0x1f1842006f50c8,0x2010010000111,[.raw 2 0x3df7fd5 8 0x133020137020b04]⟩,⟨2,0x59a060bb51dc0,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020b04013702]⟩,⟨2,0x542e3c8cc4a94,0x1101010101210,[.raw 2 0x1777777 12 0x12f020b0401380133012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18648.length) := [(0x1b40bb9c2cea8,1,14),(0x4986bd35c5066c,1,17),(0x13c82cddb429ea6,1,56),(0x345102353a24bc,3,14),(0x666224f83b6060,3,15),(0xa209b146a7dcc8,3,33),(0x30e88e11899f3c,3,40),(0xb75e22a73549b0,3,44),(0x6f4e3f54218fa8,3,51),(0x3305a5ac7dc3fc,3,53),(0x12171561c4b2728,4,51),(0x572a69a7a095e6,7,49),(0x16ccfc1d9d5ade4,7,51),(0xae277dc79ff34c,7,53),(0x212617eb3b79a4c,7,56),(0x8398ff62771054,11,15),(0x84b688d78e28a8,11,16),(0x44f107cbd6e3b4,11,18),(0xc0ecb893187744,11,25),(0x80e0943fa4c38,11,26),(0x18c7abdea60260,11,31),(0x124390bcc6032,11,40),(0x12a69ba648e734,13,51),(0x5cd025d919308,13,52),(0x3d05b6776de000,14,47),(0x488b3c28920ad0,14,54),(0x4b2b02b2c28e60,15,51),(0x21a4d96ad5b060,15,52),(0x65ac100bbb1778,16,45),(0x281e000fda3432,16,46),(0x65e05351f2f824,17,36),(0xf113a80f81cb0,17,54),(0xe4462d173c5a2c,18,35),(0x80274bb01b816,18,44),(0xc80a5a8b5b83e,18,46),(0x492cbfc9eb0e7a,18,48),(0x251fb9142f916e,18,54),(0x8d9745d817a6e,25,44),(0x51f8ac51c8152,25,48),(0x2005a128430776,25,53),(0x292969f588c38c,29,32),(0xfa9fa4256027dc,29,46),(0x14362891e5c60,30,32),(0x85ecf344ec64e,30,44),(0x3f908d10c9a816,30,53),(0x139b36f1cbb8090,31,35),(0x145159f6f5a764,32,32),(0x667c5d8e9873ac,32,34),(0xfee22f2e645fc,32,44),(0x5d3ea04edb2416,33,44),(0x56682b43a91834,34,44),(0x8ef37c12338310,34,46),(0xfc2a5c840b0ac4,34,51),(0xc55849fae40360,34,53),(0x1f4c0085126c68,35,40),(0x573855a7c49208,35,44),(0x15a83a3cd8c2774,35,45),(0x245e5baf142e6c,35,46),(0x99293e11296ae6,35,48),(0x24ef310983af63c,35,51),(0x3b7b3f4e80a2386,35,53),(0x24a3ff8397391d8,35,56),(0x63aedfa3b83518,36,45),(0x220260257f55cf2,36,51),(0x2be522df722b70c,36,56),(0x6589efe1fb64a,39,46),(0x27df3f382539,39,47),(0x1135c23f7033,40,45),(0x4ec773e8544a0,40,46),(0xaed314706acff,40,48),(0x30c4e5041c6b2b,44,44),(0xdb223453217575,45,48),(0x4e5a6e0591905d,45,52),(0x6ffeb76c917e6c,46,55),(0x9a5c99c125acc2,47,47),(0x97f4fbb0496c57,47,48),(0xfc2aab7a6b765d,47,53),(0xb848a1fa4c9300,48,48),(0xe62dc1d892de1c,48,49),(0x11905a5449070,49,49),(0x815132639393ed,49,54),(0xa8d0fee23be317,51,52),(0x217d277d979454,51,54),(0x40e5e78cc63aaa,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18648 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18648

namespace W113Vega13.C00.N18650
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18650
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18650.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x3b5c74050b737ec,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xe7aa945a09bf30,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020404]⟩,⟨2,0x2f15dafc57b1d3a,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0x1519582b1b234e62,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x7449e4dba5ac676,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0x2d2bc7ad6c1905c,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0xe1d6e71699d4cb4,0x1010010001211,[.raw 2 0x1df7f75 10 0x133020304012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18650.length) := [(0x5b2221b5a32fe20,1,33),(0x715c4f213a53520,3,14),(0x23435b61324eb60,3,26),(0x77a8d36174419c8,3,27),(0x22222397d06cab40,3,31),(0x55e9e4c4901735c,3,40),(0x76e40f5f31e97c6,3,41),(0x158b89e6d14db9a,3,42),(0x3183005369b67274,12,44),(0x4cad72b712dac7e,13,44),(0x5b7edac65725f8,13,46),(0x251fd5bfedee22e,13,47),(0x4c56fcf948c634a,15,48),(0x28c7cc6876872c6,15,52),(0x6703b593e03188c,15,54),(0x612ed9144ea78fc,16,44),(0xfb240884b15e82c,16,46),(0x137b90ff73f7f70,17,25),(0x611a2792bb8788,17,29),(0x1c98959660c530f0,17,47),(0x38994302b864972,17,55),(0x25b4bb614d15d74,18,26),(0x11fc0904784a8088,18,36),(0x23ee01d5313290a,18,51),(0xbcdd1b4774bbece,19,44),(0xa6e7638cd04d4a0,19,51),(0xc7e8745a7906f60,20,46),(0x26e27a2215b3226,20,48),(0xdf84a1a8cc3edc,20,52),(0x2e112f221e3f15c,22,25),(0x12f912302d4e49d8,22,48),(0xc6ee7e0518e52b2,22,55),(0xdc0182faa4187ea,23,51),(0x5ff775cd82c1c18,24,25),(0xb2befbbe69ebb4c,24,32),(0x4dc4f4442b6644c,24,35),(0x72baf704b6330ce,24,47),(0x4606af3512cf2ae,24,49),(0x2f4d2b1cc08154c,25,26),(0x1a1f517bf5a2d0a4,25,46),(0x128fa58335cf5a08,25,51),(0x73500a77a137c08,25,52),(0xe16dc0b1a035e0,25,53),(0x1a5d8acbae2b728,26,33),(0x4e5c8b461bedb6a,27,47),(0x18c86b1cf9ca75f0,29,29),(0x22fc184f937157d4,29,32),(0x1658492c2646d40,29,33),(0x38188c031c03c8d8,29,46),(0xeedc287a38e8d7c,29,47),(0x69d79b75be07d3a,29,52),(0x1fdcf71078bb818c,29,54),(0xb2606d5f4eece40,30,35),(0xb17866da66b0aa,30,49),(0x38994302b864972,30,52),(0x4ac09f61ae418b0,30,53),(0x237faf81da1bd88,30,54),(0x3f6329efdde54a4,31,35),(0x5c457972bc5aeb6,31,47),(0x822a7aa6b36abe0,31,51),(0x10a4b20131dccee4,32,32),(0x1923b18169a312f8,32,46),(0x1146a7a90d4ed6a2,32,52),(0x1f36388b912c9b6,32,55),(0x11451568b25a5024,33,47),(0x892fdd6a3c78ea0,33,51),(0x359b183ba5164c,35,40),(0x26208b622ee12e2,35,41),(0x513817eca586544c,36,51),(0x2020e5b1018eb3d,38,47),(0x251f317adc9994b,38,48),(0x7c257d1540d966,38,49),(0x293f4aa26c45a5e,38,55),(0x196c0194ad13781,39,44),(0xd7d3a8bbb87364,40,52),(0x9fb712f6405f1d,40,55),(0x1e22da9e0769057,41,48),(0xcfca651d664d7,41,54),(0x98e67876af7712d,43,46),(0x2cb12f8a966ce160,46,51),(0x217fbc0ff46d2804,49,55),(0x61efe1fe0c8e4881,51,55),(0x3f1bdcba1fbb5c40,54,55)]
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
theorem conclusion : AffineWireTree.Solves t18650 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18650

namespace W113Vega13.C00.N18652
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18652
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18652.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x21fcca81ef2963a2a42,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x5a8f1e0677d4fb49fa6,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020137020b020306]⟩,⟨2,0xd25ff9c31394a4f70c,0x2010010001111,[.raw 2 0x3df7f55 10 0x1330203040137020b04]⟩,⟨2,0x59f33cf1a0e8472282,0x2110010000111,[.raw 2 0x35f7fd5 10 0x133020b040137020304]⟩,⟨2,0x1113fa21d55da841da4,0x1020010001111,[.raw 2 0x1ff7f55 27 0x1330203041938193719363235192c0328022764230a20321d7d15]⟩,⟨2,0x393d92c054e96b9e44,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13302012c0209020306]⟩,⟨2,0x83d764e879d68753324,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x1982ded39e830d74a26,0x110210001110,[.raw 2 0x35f7f57 25 0x138020b041e3719330a2e052c0221021d041c041708122813]⟩,⟨2,0x30c4eb719f9dccc24b0,0x10210001110,[.raw 2 0x3df7f57 22 0x1380232352333232c022a022906210e1d441201aa11]⟩,⟨2,0x3f4e395aba1eed43572,0x120100101100,[.raw 2 0x37df75f 31 0x13602193819371e331e31322b01280a210a200c1d081a0c19140d0a03691b]⟩,⟨2,0xfeee2adfdc0d6f986e,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013602]⟩,⟨2,0x11ed370e4562cb7b426,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x6187d8c747b20a082,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x1ac27a79c6db9600a4,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18652.length) := [(0x9acc681901b56c78e2,3,38),(0xe0c4ef21ddefd619b0,3,40),(0x387a69ba4a27d71cc2e,3,41),(0x3024719ba51eb13d8fe,3,42),(0x50378935c22afb9269c,11,17),(0xf3d7d015e434ea7796,11,39),(0x13ccaa77bde242176dc,13,14),(0x2758b40dcbbf15fcbcc,13,31),(0x3ad9eea85669826e728,13,33),(0x1c5b3417a8a7c372d22,13,46),(0x5ce0b7698f9664ad460,13,49),(0x62a208805c7bca63ea4,13,51),(0x3f7e92cbe257b3b1c7e,13,52),(0xbaa7f625a2ea30cffe4,14,47),(0x626819e10d955717b0,14,56),(0x85e82dd4d4b338f1e56,15,49),(0x7c636b2a1544aebb67a,15,51),(0xb01a56c488b53b6b44,16,44),(0x1215fb63801ae37f918,16,48),(0xce564544a7bd012154,17,17),(0x1dae90cb6148e91f028,17,29),(0x531fbf6187a844ef558,17,47),(0x564a70df35cac359418,18,18),(0xa809d31ed12df2e930,18,55),(0x358c1b4a74c3e14970a,19,44),(0x94d3102661e58cc87e,20,44),(0x48455ab8618b00a3cb8,20,46),(0x30829747cd9e7085e9e,22,52),(0x70b51f76b6b041d4eb8,22,56),(0x23839b5bb88f8934ca0,23,35),(0x453c3d99dbf0de880b4,24,35),(0x1c4176fcfb59b91db94,25,25),(0x10af3452c126c508c0c,25,46),(0x2e04ccf532da47bcf04,25,48),(0x340382a456a79d6481c,26,35),(0xa3fb3fced24f7f59d7c,26,47),(0x1d3e856eb24a3e1a6e6,26,54),(0xaf49d55fb6991171766,26,56),(0x99f1b086d203248a310,27,35),(0xa555320bc32216f84c,28,29),(0x5efab6f4588523a0734,28,35),(0x4d0b601bcce7760ebec,28,54),(0x93a0e9bcc5575fb4c88,29,29),(0x2eebc8e6fbc50733238,29,32),(0xcf37dc7c32cd98d3844,29,46),(0x2b91ff969dff9967978,29,52),(0x3dc9c157ed4478f6dcc,30,49),(0x5b318f6d32c2a224524,30,51),(0x748d4d6bae8bae7528,30,54),(0x153dc3476a92811d368,30,56),(0x35a0a5c730d65374098,31,47),(0x481e6c7ce76ebffb08a,31,49),(0xbd3a2463bc589e3371a,31,56),(0x16579ba6aef71997020,32,32),(0x7e19353ead2bcffa640,32,33),(0x1134b9001e319583b1aa,32,46),(0x2db497a179fb29c036e,32,56),(0x8716db7543cb9ef188,33,33),(0x5563953fae1589a7e10,33,47),(0x2434273d65e8f3e2fa,33,49),(0x131646f36be000fa2bc,33,51),(0x142b33734bf5d1e553a,33,53),(0x70cc202e890dd273f1,38,49),(0x49821440b261178f5,38,51),(0x6ac6f74c6be604768b,38,56),(0x1c5e8cf352f8650dfe2,39,44),(0x41176ff25c7d1a3de,39,46),(0xe2ffd8a7d919cc8cf,39,51),(0xd7182307a28af5bd41,39,56),(0x8b494fc88ebe41e580,40,48),(0xe967c9f8b537cfcae3,40,52),(0x116d5ce1f7cce6ee388,41,46),(0x1644f42ce71dafcf8ad,41,51),(0x575f6a60c777866524,41,52),(0x19d52f4a454184d2d57,41,54),(0xc77da5dedc1dae8fc2,42,51),(0x582a11a09bbcbdba631,52,56),(0x5cd6f16e86af31c845b,55,55)]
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
theorem conclusion : AffineWireTree.Solves t18652 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18652

namespace W113Vega13.C00.N18654
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18654
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18654.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x187b83b586d31eb8ad9de,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x36a9831e81ab80a7f6fa,0x1001010201110,[.raw 2 0x1f77f57 23 0x12f021e391e38373601290a240a230a21021d0a193c13]⟩,⟨2,0x9e243f6a3c010d4e9c2,0x120100111100,[.raw 2 0x37df55f 8 0x136020404012b02]⟩,⟨2,0x2403ce49b05ede759db8,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020404]⟩,⟨2,0x9c8c78a3aa4f03b64e1e,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x2e9e694936341bf8304,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0x3b8d86f99d7bfb756720,0x110121010001,[.raw 2 0x35dddfd 8 0x139020b04012f02]⟩,⟨2,0x1bba2a109f4bcd4a35c6,0x1021011010011,[.raw 2 0x1f75df5 31 0xf39233714341e331431022102200c1d0819041606141a0d3c035a1b013602]⟩,⟨2,0x96fc1e7ef119a94dee6,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13302012c0209020306]⟩,⟨2,0x12f34eda8197b311ba88,0x10110201110,[.raw 2 0x3dd7f57 12 0x1390136012f020108013802]⟩,⟨2,0x6871d642ca7ff7a2ad9c,0x1001020101110,[.raw 2 0x1f7f757 8 0x12f020139020b04]⟩,⟨2,0xe721c26fce3c7a644fa,0x120100101100,[.raw 2 0x37df75f 31 0x136020f39233714341e331431022102200c1d0819041606141a0d3c035a1b]⟩,⟨2,0x9a9d8be190988a95d8fe,0x2010010001111,[.raw 2 0x3df7f55 10 0x1330203040137020b04]⟩,⟨2,0x1185b013bbe647249b0,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0xcff783e52e76ca355f8,0x2110010000111,[.raw 2 0x35f7fd5 10 0x133020b040137020304]⟩,⟨2,0x78daec630fff587d90,0x10012001111,[.raw 2 0x3df7f55 8 0x134020137020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18654.length) := [(0xc15d5fd26789a31298b0,1,17),(0x9a63aca4e6067bc91a12,3,38),(0x6b73474a3d156c4e2872,3,40),(0x8d442b43cbaefaedb394,3,41),(0x1eaf9e6f97be3759a7de,3,42),(0x67f6ca2df9e307350e7c,11,18),(0x73992e8fe9b384136004,13,45),(0x3a504a2d103df0bab176,13,48),(0x4dc260e98edb6d2bb0c4,13,51),(0x70e1bef2aed49d81b0bc,13,52),(0xac0757e957cb2b13636e,13,56),(0xd21c9383d03b92234296,15,45),(0x1e6828602805a3b8d4c4,15,48),(0xff0bbd9f7f4ae081b47a,15,49),(0x19279639b2644fe4d29a,15,54),(0xbe492679e4abb6151762,15,56),(0x35c1437cf1f59784905a,16,44),(0x6bb941abb04348409a22,16,49),(0x168b0a495828b9656739c,16,51),(0xfbec8160c11c3a88cf92,16,53),(0x655b7d55d31f938d82da,16,56),(0x131e2eb1db7e33dadea0,17,25),(0x38cb4514a3d1322c75a4,17,36),(0xa4baca34feec70f6a86e,17,44),(0x14fa683aefd20b8ac26a,18,44),(0x2a8eeada3b283e8a553c,18,56),(0x97ecdcfb596635f04464,19,44),(0x33ee3cb76b65faeadeea,20,46),(0x4ea6a6de1097464295a6,20,52),(0x26f66ddd6731375c2492,20,54),(0x206bd9581a1c22a7054c,22,51),(0x11cbfa31bc3de8779dfb8,22,52),(0x5e5a816b1c348f30d63c,24,25),(0x1781cb3fafb1db04e31cc,24,35),(0x5eff3bf45fe118962494,24,44),(0xae9fbedaf60e5781fb5c,25,51),(0x100f8cc8f0889e9c81744,25,53),(0x237a05404baffd942144c,25,56),(0xc366881a9bf7e7f38372,26,51),(0x2f34512f0229c37ea115c,27,35),(0x117bb746745177bbcbfec,28,54),(0x19f25129539c9ab5e1198,29,29),(0x32a9f29831933e70d740,29,32),(0x211a3ad4f66f0333bccfa,29,46),(0x903644128dd2f99c844e,29,54),(0x1a5fc23ff69667cfbdaf2,29,55),(0x8a8a723ca60fe62b1960,30,51),(0x47c29b583b105ca1ee6,30,52),(0x6e59fbdf5d7e7242c6b4,31,44),(0xe01411d07cb9a3a20320,32,33),(0xebf9d82a6495db2742e6,32,46),(0x39999f96817cbdadcfea,32,52),(0x9054942075a8ddb1016c,32,57),(0x48e12344571b51a4c544,33,33),(0x146ed5e40668987fd91e8,33,35),(0x701af52922987c4f44cc,33,46),(0xc9a4922d023b196e7d8,33,54),(0x3062bd9e60874c492c1c,35,40),(0xed304b7ff32b72730fe,38,48),(0x439d4fbd285ffb8e533,38,52),(0x1c220061ecff0d8630f8,39,44),(0x136d8d1529f87fc5f4d5,39,47),(0x115054f6ab33e930ff4c,39,51),(0x107daa4c8d426767bace,40,44),(0x13cf093bc3d0c3a8183d,40,48),(0x11c9fee992a9c5388bb1,40,51),(0x114056738d472a145b80,40,56),(0x3a23b68dbb259381482,40,57),(0x2105b0ff4eea1eeaf271,41,46),(0x2faeb5393bfd3f51a13,41,48),(0x1e899e8b04015d8cdccf,41,52),(0x3cd1c4d463404112cc99,41,54),(0xc59af8c7ea5d51aa0bd0,46,55),(0x74b682f09e3dc55e2203,49,57),(0x2841be348341f7f06036,52,57),(0x3b54a9464b100e4d43e5,57,57)]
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
theorem conclusion : AffineWireTree.Solves t18654 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18654

namespace W113Vega13.C00.N18655
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18655
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18655.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3751095d2de12022ac3a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x27cdbdc7699a86afa64,0x2000110101100,[.raw 2 0x3fd775f 21 0x130020539053805370a330220041d040d14030f11]⟩,⟨2,0x219f691fa67e935d09e8,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x130023239322e032902982314212820421d141c141914161e0d028917]⟩,⟨2,0x2aa9afd571b3e68210dc,0x1001010110200,[.raw 2 0x1f775ff 23 0x13502053905370536053405330221041f021d02120f13]⟩,⟨2,0xb36de870888eebb7b64,0x120100101100,[.raw 2 0x37df75f 8 0x13602012b020404]⟩,⟨2,0x2401a2444686ac424810,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0x145844484d56cff5bde8,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020404]⟩,⟨2,0x74b2f48821b5aa369aa,0x111001210011,[.raw 2 0x357ddf5 29 0x3239322e032902982314212820421d141c141914161e0d028917013002]⟩,⟨2,0x9bdd953f3f25c657f60,0x2111001010011,[.raw 2 0x357ddf5 21 0x539053805370a330220041d040d14030f11013002]⟩,⟨2,0x45c3f9fdd3767fe1cc,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013602]⟩,⟨2,0x41c723fc718f7806e8a,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13302012c0209020306]⟩,⟨2,0xa87206e32008950482,0x1010010001211,[.raw 2 0x1df7f75 10 0x133020304012c020904]⟩,⟨2,0xc64f56422f4f49d222c,0x2010010000111,[.raw 2 0x3df7fd5 10 0x133020137020b020306]⟩,⟨2,0xa310bf92a9d7400a7f2,0x2010010001111,[.raw 2 0x3df7f55 10 0x1330203040137020b04]⟩,⟨2,0x4db3fef9bb2dce12ce0,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x5d6657a696cffc94282,0x110012001111,[.raw 2 0x35f7f55 8 0x134020b04013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18655.length) := [(0x144f23b4806d91f5d428,3,40),(0xd016f7353604078d02e,3,42),(0x219dbca4671497b324a,11,40),(0x1936a662e7a42f0883cc,13,13),(0x2b5afe1ff169f47dd61c,13,51),(0x2294d6655c2a67ae27a8,13,56),(0x296a8a24cc87b9723e0e,15,54),(0x1182b611ac159058d9d4,16,18),(0x37d5b220fe3db21070b0,16,51),(0x17a727f29da9af352748,17,25),(0x74df44341295397557c,18,19),(0x16d244db18f958282948,18,25),(0x2c9c4f7fc9c3a34f22ac,18,36),(0x119676ea068d03f9418,19,33),(0x1f144f7a7a215e773fca,19,57),(0x209e9d1be85c8d3aedb0,20,46),(0x219356ccb7aaa180fca6,21,52),(0x645da753bc7913e47c,22,33),(0x1e037de32f28ba226070,22,52),(0x1d739ed30606d0fb20b0,24,25),(0x121d9a0d1767ffa73938,24,47),(0x2a238bf3d955b5b54a8,24,53),(0x11e3cd8fcf3fe2f305a8,25,26),(0x3bfa3bae5648eb5970,25,29),(0xf130522f9b36a63f330,25,33),(0x6a671e45d19052d79698,25,55),(0x1895e33d0598e18ab49c,26,26),(0x7099489ce87b0ad081a,26,57),(0x1b64be39f378d6ed05c,27,54),(0x13056485aa199544efac,27,57),(0x182d7475f1119fcca9d8,28,29),(0x548c909e6304e2ad48a,28,46),(0x29fde1e7972bd853560c,29,29),(0x19bc6b912c46323a0dc8,29,32),(0x2af9cb9b9dd89cea1bd8,29,46),(0x6f28d6e810cbf45d5d68,29,55),(0x8c83875365d37edf608,30,33),(0x1b5979906ba3597b21e,30,46),(0x5f2c2f034ed44da7184,31,32),(0x47547c70c11d94cbacc2,31,52),(0x4cc3c14269b0af92706,31,54),(0x1796922e15ef71f2dbe2,31,56),(0x215da48819bd7a80f83e,31,57),(0x25d6c67714ea4ead2304,32,33),(0x16edf734cbb47bca4942,32,46),(0xe6b27fc31b5f89e32a2,32,54),(0x25b120ca7932e2276bae,33,52),(0x68d768845826a931f1e6,33,54),(0x43114407fe0a0254d2ce,33,57),(0x3e374bba6bd3e31b362,36,42),(0x12051e5dcbd4b08cf48,38,46),(0x33a12155e7905e8e336,38,48),(0xd03459e4929fd4fbcba,38,49),(0x627d9369a80ec468bf0,38,54),(0x66af53e890001c1f483,38,57),(0x593b48d55a1e358eae,39,44),(0x13a09ca77b59c1a1986,39,46),(0xeba50f060448f1566b,39,48),(0x306abdf21932b928878,39,52),(0x460ad846b0564163675,39,57),(0xa1ecb4cc7c655d4ddc,40,48),(0x1a8afb7659d60d46d01,40,51),(0x1a0f772817285b9e8b5,40,54),(0x2d06b03453c7c17d0ca,41,44),(0x9f99182d61c38a4ff6a,41,46),(0x21e24b522f62247581e,41,48),(0xf4f7a7137629b4634c,41,51),(0x102a1f082563ed24d788,41,52),(0x10ad464c7741515d285b,41,54),(0x174a1d68ba0da8cb2f0,41,56),(0x39822d61c2649758d2b,41,57),(0x41e1a5d8e7a59eca46,42,44),(0x109bc3510d67aba727c,42,48),(0x167b20976d733ee3967,42,52),(0xe2b8e06625a28ef89f,42,57),(0x11a96853e44d5a0bf6d7,46,46)]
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
theorem conclusion : AffineWireTree.Solves t18655 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18655

namespace W113Vega13.C00.N18657
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18657
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18657.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x20222b0695d2fb603ae750,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13602012b020b04]⟩,⟨2,0x857a5689d38c27326118,0x2100100111100,[.raw 2 0x37df55f 8 0x136020b04012b02]⟩,⟨2,0x290c79004194883e2cf080,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x1853dcc1a43f36f4454782,0x1001010201110,[.raw 2 0x1f77f57 27 0x12f0205360a350f33052e0f2c01280a230a220420061d02191917]⟩,⟨2,0xe54107634b17881cffbf0,0x1000100211100,[.raw 2 0x1fdfd5f 29 0x1360232357d2e322d01290528042701fa230a1e281d140d320701e117]⟩,⟨2,0x66ead8bf3d54fd2379d24,0x1001010112100,[.raw 2 0x1f775df 6 0x13102013502]⟩,⟨2,0xc2a856b242fe5767dfaaa,0x1001012110100,[.raw 2 0x1f775df 10 0x131012c012b06013502]⟩,⟨2,0x601877df651b6be050cf6,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0x1d8b04ac6ece289bdd7e6,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020136020904]⟩,⟨2,0x36ba9b9155b7d51d85122,0x110101002011,[.raw 2 0x35ddff5 6 0x13502013102]⟩,⟨2,0x4d3c6017ec84ba332ca1a,0x110102001011,[.raw 2 0x35dff75 10 0x135020131012c012b06]⟩,⟨2,0x1af8bf90e8d4dfe4502ec,0x110101210001,[.raw 2 0x35dddfd 27 0x5360a350f33052e0f2c01280a230a220420061d02191917012f02]⟩,⟨2,0x243a939d7509832d1eec2,0x1010010000211,[.raw 2 0x1df7ff5 12 0x1330201350131012c020908]⟩,⟨2,0x9352e894b7079fac68f5a,0x1010010001211,[.raw 2 0x1df7f75 12 0x1350133013106012c020904]⟩,⟨2,0x58222fe4807c5fac3195c,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1320201350131012c06]⟩,⟨2,0x4ef80cf8db52a3934d6c6,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201350131012c06]⟩,⟨2,0x23d5aff8765ad4252832a,0x11201010011,[.raw 2 0x3d7ddf5 21 0x53605340530052b0a23081d02180a0f0130020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18657.length) := [(0x185d7b6698256f008c2910,13,14),(0x1298be63fd77272e8c7b38,13,18),(0x2012aa262fbe5a6a5bee,13,39),(0x502e3bb97d8f4a35d6b884,13,47),(0x7a0141e3d8f72e2b8ab1bc,14,35),(0x26c081ae8445bc4a02c50a,14,45),(0xaf32a933a30dd5c1430b0,14,51),(0x10af4ad13a7184e64c230,15,15),(0x110b423347f4b5c36cf64,15,32),(0x2b5cf78fa3d6d8468cc28,15,35),(0xa9659325fbf2372e99d92,15,48),(0x23750cf20f70de76f0570,16,49),(0x8d5f7be0c87a920879a6e,17,44),(0x207359aee678859bb3710,17,48),(0x388422102b7ce01d689f8,18,18),(0x30fc47b47d229340ed780,18,26),(0xf0f395fe2316f61240de2,18,51),(0x2a529cf0ff9fa562df56d6,20,46),(0xd055cd8129c88e0327b2,21,46),(0x1cc157feb723c3f0533e00,22,45),(0x86b1ba86176a422b20fcc,23,46),(0x10f6f084cebfd75a57534,24,32),(0x4c223cd19edb84e3c8e4c,24,44),(0x67a575d8660c42272e040,25,29),(0x536c76162437987f7caf0,25,50),(0x64b8979369e45f05e6e81c,26,35),(0x3d40e122262135717830d8,26,48),(0x1b9067ad41f90fa38de7fe,26,54),(0xf9741287b395d5efa2bae,27,48),(0x18d82962169d5a11b2b72c,27,53),(0x3979f6fd39742f925602e,27,54),(0x18d06dd940487211e6de8c,28,29),(0x1aafb32cb06d947700bf8,28,46),(0x399b4b39cfc938a4fd57fc,29,29),(0x243ad1462645eae75f58e4,29,32),(0x2dd90c075de172ff97772,29,39),(0x2cbda3478738594925f7a6,29,46),(0xf6bd92a19ae44a742a78,30,32),(0x53d05e2b334400b72f8be,30,54),(0x91271bf55bce938a867f8,31,32),(0x237b878a4d3c06eebd63c8,31,51),(0x3e560510af85aeeb69880,32,32),(0x23662f85136775652850e,32,40),(0xca1bd8064a7e0df9c6b0bc,33,35),(0x59c2a300d03d2f9084c028,33,48),(0x357a9dfbcd753da76b9b64,33,53),(0x533c04c3ca632aa535ef8,34,40),(0xb590812511be4a9f650ce,35,38),(0x5f5522b9fb85ede0cb52c,35,40),(0x9618ce9d2f2a2957ca3fc,35,41),(0x9cf468215d1c9e160280c,35,42),(0x2bc68c6fcacfa62710714,38,44),(0x1037ffceb1a8beed77dd50,38,48),(0x7287774dbeacaa0b54c82,38,53),(0x45bffbead443539f04f8e,39,44),(0x5fb767497a13729bb99de,39,47),(0x600c381e6ca659d4cc71e,39,49),(0xb424fdadbf24402564af,39,51),(0x975204f6b6f9a1f5bf4f,39,52),(0x13847813392fce0c9cc3c,39,54),(0x3ee3185715675a33ff13,40,40),(0x19177fa161da60df7bbd9,40,45),(0x52543fec9d502368ff387,40,49),(0x27e5dcd4f166a6fa0db60,40,51),(0x331322b150a12f71f6ecb,40,52),(0x13a9669d663eb74ce4db4,41,46),(0xb3b321de9a1a67fc2e2ea,41,49),(0x539642e4896adf74a957,41,52),(0x346870ab88716b898e7fc,42,44),(0x258672d7725f0ef1058b6,42,46),(0x71a512cd172df1064d4db,42,48),(0x13f1253c25bca5ab0a9f3,42,51),(0x18f6289c8d122077dd751,42,52),(0x162b70266261d69c29c0c,42,53),(0x22c95421de4e36d986fae,42,54)]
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
theorem conclusion : AffineWireTree.Solves t18657 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18657

namespace W113Vega13.C00.N18658
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18658
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18658.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xd05482dbdf7e,0x111021000011,[.raw 2 0x357dff5 8 0x136020131022404]⟩,⟨2,0x11ac1181bbfb2,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x3a2dd08b5a32,0x1000120101100,[.raw 2 0x1fdf75f 8 0x130020136020404]⟩,⟨2,0x43752021fd8,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201350131012c06]⟩,⟨2,0x42c79b32a3de,0x1001010111200,[.raw 2 0x1f7757f 10 0x1310201350132012c06]⟩,⟨2,0x3cf6def2d778,0x110121000011,[.raw 2 0x35ddff5 8 0x136022404013102]⟩,⟨2,0x3f54c73963d0,0x110101000211,[.raw 2 0x35ddff5 10 0x1350132012c06013102]⟩,⟨2,0x4eb4d8259370,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1320201350131012c06]⟩,⟨2,0x28d7daec7e0,0x1011010001211,[.raw 2 0x1d77f75 10 0x1350132013106012c02]⟩,⟨2,0x49f5e2f5fd26,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0xe54c47b8d2a,0x110102001011,[.raw 2 0x35dff75 10 0x135020131012c012b06]⟩,⟨2,0x991eaa13f918,0x1010010001211,[.raw 2 0x1df7f75 12 0x1350133013106012c020904]⟩,⟨2,0x2e02c5d722c4,0x1001012110100,[.raw 2 0x1f775df 10 0x131012c012b06013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18658.length) := [(0x1aae91361f5c,3,40),(0x43ed4e737d8f0,9,25),(0xcc53220cac46,9,47),(0x1cd97f5f1a20,11,11),(0x12805920f3168,11,13),(0xf520195c56b4,11,14),(0xf142d03b9020,11,54),(0x87914b05c611a,12,44),(0x73f995f2b0a4,13,17),(0x173bdba46d74,13,18),(0x19c03319bce64,13,35),(0x20482be9aaeba,13,53),(0xc93a37fc2610,14,53),(0xe8652fa8b8a8,14,54),(0x349cf58f03498,15,35),(0xf6fa97dfd232,15,48),(0x7261bda3fa2,15,49),(0x1241f281b0816,15,51),(0x1d2316d4aabc4,16,35),(0x519f8b4c0f50,16,46),(0x93ed5bcd5294,16,48),(0xc1865477cefe,17,44),(0x1cadd5f4a31c6,17,47),(0x52d296496ed2,17,53),(0x40d170cdb3ec,18,25),(0x179217cce6bbc,18,35),(0x1d0138d5120c6,18,51),(0x205097050912,18,53),(0xa5add5eb658,19,35),(0x8692b3f0a394,19,53),(0x3e9f6ee7f7a6,20,46),(0x94ef6d9bc49e,20,48),(0x81d8920b9acc,20,49),(0x99f90ad0ff28,24,34),(0x2ad37eaa24032,24,49),(0x66e82c8e5b4,25,28),(0x3f568d285ca44,25,35),(0x60e2f527d538,25,46),(0x1c34835609414,25,50),(0x26fd0779ac888,26,35),(0x19cb872f5bebe,26,51),(0xc48fc44214ae,26,53),(0xd01bf59c5e64,27,53),(0x21f13ceddfd8a,28,53),(0x175cfc0c5a0c4,29,32),(0x3b8fbda63044c,29,46),(0x1e8725fd3c0,29,49),(0x2be4c23f4af08,31,35),(0x225c9660f8f64,31,51),(0x1d98778a055c,32,32),(0x34755d3d32264,32,34),(0x14a8efb1edcac,32,36),(0x2b8111987c6e,32,44),(0xbcacbfcf1d76,32,46),(0xdf6790d60ede,32,52),(0xb58c392b0b08,33,53),(0x482e7787405f4,34,49),(0xe6cbfaf8d10,34,52),(0x99509bca76c28,35,45),(0x778b6554868,38,44),(0x27562db0d088,38,52),(0x39f1925a1b9f,39,44),(0x11cffce5a668,39,52),(0x25a0d397db79,39,53),(0x14c7af4ae251,40,48),(0xa22e00955f7,40,49),(0x6e5e100c17f,40,51),(0x1eecc4055c457,43,46),(0x14c6273312cf2,45,51),(0x54b240eb2ec1,46,47),(0x150b3560fce35,46,51),(0x22958621e8710,47,50),(0x1008a095efc1f,47,54),(0x467442d68fbe1,48,48),(0x18e45902b851c,48,51),(0x50f0a5e9c54c4,48,54),(0x29d2aae4785ec,51,51)]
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
theorem conclusion : AffineWireTree.Solves t18658 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18658

namespace W113Vega13.C00.N18660
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18660
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18660.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x454b2cf61bb1eb8,0x1021011001011,[.raw 2 0x1f75f75 23 0x12b02030405350534053305300a230420041d02180a11]⟩,⟨2,0x435e3ab41d89420,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x237bf4a99eda7c0,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0x7d19aa7c7467c8,0x1211010001011,[.raw 2 0x1d77f75 12 0x1350134012b040308012c02]⟩,⟨2,0x1967a2b5b590dc20,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x12acc5397028a20,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x4a6feadae8da104,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x72822c472bf811e,0x1010010001211,[.raw 2 0x1df7f75 10 0x133020304012c020904]⟩,⟨2,0x2906987ae042552,0x210010000111,[.raw 2 0x3df7fd5 10 0x1350201340206020306]⟩,⟨2,0x3019241ac311110,0x2010010000111,[.raw 2 0x3df7fd5 10 0x1330201340206020306]⟩,⟨2,0x2eb2e036d94ea82,0x210010001111,[.raw 2 0x3df7f55 10 0x1350203040134020604]⟩,⟨2,0x12891f68d5c6862,0x2010010001111,[.raw 2 0x3df7f55 10 0x1330203040134020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18660.length) := [(0x1d96205bcd4fe58c,3,15),(0x1463d045ad71da0,3,16),(0x21acfac40f8afd30,3,20),(0x359751f518f2270,3,22),(0xc268a023f261f70,3,38),(0x29cc16244be0aa4,3,40),(0xa2d3e5116752a84,3,41),(0xa5d61305a486b2,3,42),(0xcdeea3533cd0134,13,35),(0x41021b0db0ab75e,13,46),(0x1828c59c86eaa0,13,47),(0x45278774458b5f8,14,47),(0x8df9dba7a987b18,15,35),(0x9cb8399c6c96f2c,15,48),(0x44e5593ffe40738,15,51),(0xa2ca7363d19d100,15,53),(0x11602b89adb88ea8,16,46),(0x2e05602b485d21c,17,44),(0x1f74ff65fae8fe60,17,47),(0x28c88cb569c1d04,18,25),(0x1acecbabac9395c,18,29),(0x530a844f32340c4,19,29),(0xbb199ea7dc9d8da,20,46),(0x390300d15b3972e,20,53),(0x1dbafc99c0bd502,21,25),(0xef641d7aa6cf830,22,25),(0x5d179b2e0846460,22,48),(0xcbe92f18d1b74a2,22,53),(0x8c74588eddb7bc8,24,32),(0xc1a97a663c60c74,24,35),(0x101854acdb65ed52,24,51),(0x77148c708561fc6,25,32),(0x1aa78862a22da367,25,44),(0x82e779e236e920d,25,46),(0x165df48318f45b60,25,49),(0x131067e59a7c5ac3,25,51),(0xec280084a249f89,25,52),(0x4e8bbedbace806e,25,53),(0x45278774458b5f8,26,47),(0xbdbfa7321de2a6c,26,48),(0x3f8790d1d0de9c8,26,51),(0x1545a58677c09ed8,29,29),(0x25ab5163b324de48,29,32),(0x33b65329907216,29,39),(0x43800da60357c8a6,29,46),(0x1ddfea2a653e58,30,32),(0xad3bf067453cccc,30,46),(0x198cc2d12337096c,30,51),(0x1531fc2a7887358,30,53),(0x2aa1b36dc7062124,31,35),(0xeb2eda2588fc5d8,31,51),(0x15f9e0ead5c37090,32,32),(0x6037042be67bd38,32,33),(0x26473ce77bac28,32,36),(0x124741c410e56cac,32,46),(0x152325d734e1399e,32,53),(0xa199c3e1e36484c,33,34),(0xeeb4f4902d2238e,33,47),(0x27cdcbc86a2db6,33,48),(0x21a6cfb9d731846,35,40),(0x46d7d626ee8f9be,35,41),(0x37426088a63e33,38,44),(0x38c7a68622075a6,38,47),(0x230bd6e83fa4ae2,38,48),(0xc5b91307dd8561,38,53),(0x3010ef1295b835b,39,44),(0x1a758e03d1f245,40,47),(0x1a91ec90391ff9c,40,48),(0x30b44b0216560c,40,51),(0x1552ee3a36a8672,40,53),(0x157503a3ab08a70,41,48),(0x20b6d8749589cfb,41,51),(0x236914af415a7986,44,52),(0x3b14460f728915d6,49,53),(0x28a4ea6ec8a3fd47,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa55eb797e02a2f4,![0,1,0,0,-1,1,-1,-1,1,0,1,0,-1]),(0x2627b9541352a58,![2,2,1,0,-1,0,-1,-4,0,-2,-3,3,4])]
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
theorem conclusion : AffineWireTree.Solves t18660 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18660

namespace W113Vega13.C00.N18662
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18662
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18662.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x866b3079679fd32,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0xc17bcf6764c818,0x1000100111200,[.raw 2 0x1fdf57f 10 0x136022404012d020904]⟩,⟨2,0x1f8bd6c2eeb80dc,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x16bdfae5f828174,0x2000100111100,[.raw 2 0x3fdf55f 10 0x136022404012b020b04]⟩,⟨2,0xe9e29bdd3e1c64,0x1010010001211,[.raw 2 0x1df7f75 10 0x133020304012c020904]⟩,⟨2,0x30bd70b1fbdcf8,0x2010010001111,[.raw 2 0x3df7f55 12 0x13302030401350134012d06]⟩,⟨2,0xabfb2a14578c4,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18662.length) := [(0x3ad5017ce0948a4,3,22),(0x314ec44be3ec950,3,26),(0x19128e5bee9ad68,3,38),(0xfb5082b7e9c4d4,3,40),(0x3c7684b5149b48c,3,41),(0x79d999bcf5a86c,13,44),(0x9a1e0b0e4a2f780,13,45),(0xfb7a62f76b808e,14,45),(0x25ede4514393d82,17,47),(0x275842e68ce51e8,18,31),(0x5917e5e1bb2c94,18,33),(0xaf9816e3510440,18,54),(0xf3b33379eb50d8,19,44),(0x157f65428af188,20,32),(0xf3b33379eb50d8,20,35),(0x16bcb76dbfd7502,20,46),(0x282086d23646668,22,31),(0x10b95ec0f9c98a0,22,33),(0x28c7d5de6cc3d46,22,46),(0x20a414e995e0fa8,24,32),(0x6104624831890bc,24,35),(0xd96a68dcc939a,24,46),(0x6024b7054ff98e0,26,35),(0x3f7af7c123d50c,26,46),(0x10f7e9c90200876,26,47),(0x59d9aef297e36a4,26,54),(0x55b6e694021ffc,27,46),(0xc29bc0c85c76428,27,48),(0x360da8c5dedf83c,28,29),(0x434c5636adc124,28,33),(0x1c6bce57e43ff6,28,46),(0x6365b969117fd8,28,51),(0x33f2ec231ed198,28,54),(0xd8bfb04a255c4f0,29,29),(0x8c8d55e7fe77fc8,29,32),(0x6cd468cae83bb4,29,39),(0x373fac43507670,29,42),(0xb415344cae390a0,29,46),(0x2afeca8515e310,30,30),(0x1aa5d61d7475b5c,30,31),(0x8f4b3b09b54b58,30,33),(0x503a8c9ff2a808,30,48),(0x217ed359d9aebf4,31,32),(0x2ee980747c60bc,31,39),(0x716d6a51824bba,31,48),(0x49113e749110b0,32,33),(0x2ada0af1dae217c,33,33),(0x143115d01b507ef4,33,35),(0x5b0f52edac657f0,33,46),(0xa14f5965039349c,33,48),(0xa3b569169e031c0,33,54),(0x1fd227e4963ed04,35,38),(0x35b787dedd66c4,35,39),(0x4d8837a7c9e296,35,40),(0x360013979e65dec,35,41),(0x1cbd9de136c193e,35,42),(0x21d095220b3ea3,38,47),(0x1270b25e341bd74,38,48),(0x14b0452bc738c0,39,44),(0xb891f789ad3434,39,45),(0x19ed1808769ec0d,39,54),(0xb0d320f4ea7655,40,45),(0xabfb2a14578c4,40,47),(0x19a0a2831d28e9,40,51),(0x1437a5fa57240b6,40,54),(0x24744d9c025a959,41,48),(0x6e91f4cc924395,41,54),(0x19b569e23655c7,42,45),(0x159d76ff126550,42,46),(0x663f4da19340d8,42,54),(0x15bb4932372df31,46,46)]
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
theorem conclusion : AffineWireTree.Solves t18662 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18662

namespace W113Vega13.C00.N18665
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18665
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18665.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xb321bac1ed3b4d2eb307f4,0x2011011000011,[.raw 2 0x3d75ff5 12 0x12b0201340133012c040308]⟩,⟨2,0x1e8116a2c6219ba27dded2ac,0x2010010001111,[.raw 2 0x3df7f55 17 0x13302030401350134012c012b020b020b]⟩,⟨2,0xada628f6d3a2172bc56ca06,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13302012c0209020306]⟩,⟨2,0x2b29336bc2e35cb0a824a67c,0x1000010100120,[.raw 2 0x1ff77df 15 0x13802192f01280a210c1d0a031e0b]⟩,⟨2,0x12868a990e2e350db552d23a,0x1000010101120,[.raw 2 0x1ff775f 24 0x138020304012a01290128012701261421461d141a01af11]⟩,⟨2,0x2c45b971afe6c06536de1afe,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x34a9137b341223c17254db98,0x1000010200110,[.raw 2 0x1ff7fd7 22 0x13802012a01290128012701261421461c141a01af11]⟩,⟨2,0x1d7cb237af8243910e1ca258,0x1001020111100,[.raw 2 0x1f7f55f 6 0x13102013602]⟩,⟨2,0x64b3f8c6ecbf575142d87c4,0x2100100110100,[.raw 2 0x37df5df 14 0x1340133012c020308012b020304]⟩,⟨2,0x230ac9cbf33729007227a59a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x10be82f4d46c3d59217b9d98,0x210011000111,[.raw 2 0x3df5fd5 8 0x12d020134020304]⟩,⟨2,0x589ecc3cbfed64e8455185c,0x210011001111,[.raw 2 0x3df5f55 8 0x12d020304013402]⟩,⟨2,0x37dffd609ebb37a3c167e78,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013502]⟩,⟨2,0x51ed586cecbf01d5003354,0x2010011001111,[.raw 2 0x3df5f55 12 0x1350133012d020308013402]⟩,⟨2,0x9566dd91751dacb2092e73c,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0xdab70fd1922484067c702c,0x100101210100,[.raw 2 0x37ddddf 10 0x12c02012b0222020306]⟩,⟨2,0xb432729d736f67ef4b36886,0x100101110200,[.raw 2 0x37dd5ff 8 0x12c020132020304]⟩,⟨2,0x3241d7d72b1537c43efaee0,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0xa6d001ddbc4d68518f7022,0x110121000011,[.raw 2 0x35ddff5 6 0x13602013102]⟩,⟨2,0xc028a015411ddb51d872daa,0x111001210011,[.raw 2 0x357ddf5 25 0x52e3c230620021e0e1d021c021a04160413060d2d15013002]⟩,⟨2,0x2992312ab66565db1e0f9c8,0x2001101111000,[.raw 2 0x3f5d57f 8 0x135020133020b04]⟩,⟨2,0x6b2082815e5e16af0f6117c,0x1001100111020,[.raw 2 0x1f5f57f 21 0xf380a35053405330a22081d021832030f11012d02]⟩,⟨2,0x1529859c8370db25b97cc2c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502012d02]⟩,⟨2,0x8f48ea686adac9c9eccbb42,0x1201100110000,[.raw 2 0x1f5f5ff 8 0x13402012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18665.length) := [(0x471bfa98bf4923bd061a5cee,3,38),(0x2a9b6a782abc2afb80bc71dc,13,14),(0x5d7e7be8698b2f0fdfa8bbc,13,18),(0x1a43aef5a9cba7d18617d1c2,13,55),(0x56d9b38fd8e985f51c74324,14,16),(0x1071f784273fb4c336297eb8,14,31),(0x4a5d627534b2a2fdb6986f8,15,15),(0x1c88749622437999a40c83d0,15,26),(0x593389acd4d03720d199304,15,31),(0x178d5e93d58ff7facba1fd0,15,33),(0xd94d29c7da69de57e2b640c,16,31),(0x3cc97ae9cdbba75bd5ab2a1c,16,51),(0x2800011e3915d0b71d9db6c,17,17),(0x7ceb10730736d3540607aa1a,17,52),(0x1c2f787251da098f195bcc50,17,55),(0xe2631a2826ec663ce811914,18,19),(0x4374f0273d021ca47d4c60,18,39),(0x13f697d8bd7a41610687e,18,41),(0x20d832c0cb2af0851649bdbc,18,55),(0xdb96414d7f25b4a268f9de8,19,52),(0x1a81276e11a1848d8c755f76,20,46),(0x837f3ce963e54022b7b8a6a,21,46),(0x61d1ff843a1a3acaa8ff000,22,31),(0x13cddf33d5097a6ee7ea3a6,22,40),(0xa56300d38a308c65a842c7a,22,45),(0xd189cd02c96e860bfb17232,22,51),(0x2b029e65af299a3b63aa134,23,26),(0x4b5d0381f53bbdf345d200,24,25),(0x2d3d09ec4685e46dd3f9900,24,26),(0x25f0a1191d0175314c40deb8,25,53),(0x129c42a945ee85a085272020,26,26),(0x14b4ca68bbf99008e0eab98a,26,48),(0x5e3efa85c92ff8ea7c4935ba,26,51),(0x3d70fc00c430b8325d0200c,26,55),(0x7d03badcbf01e5df78a05d72,26,56),(0x6fa5974cccb28a24fb550b4,27,28),(0x34dccd64588d12c7c05a8728,27,29),(0x3dc1940e66afdcc8de6908c,27,32),(0x49e675d5cab8cd7d7781f12,28,40),(0x51c907b14b7e6e97afa89776,28,44),(0x606194d13db4c044e442410,29,29),(0x82868e6cae03c596f156f4,29,42),(0x5f18cb53b8e83cb282043522,30,51),(0x164bcafe7057cfef82145e1c,32,32),(0x3186b747be16192fcf6fbd0,32,38),(0x76eec3999ab8e64071b158,32,40),(0x125e4b31cc054382f8b08fe,32,42),(0x162428cab82df94042d376d,38,44),(0xa10a9f7ef8dba7c8cc89af4,38,46),(0x25286f46fdd67af443d5261,38,48),(0x2bb74946bcd234f9b38f05a,38,49),(0x6e655cd1761b477545b1b8a,38,56),(0x50a6d053b6d1a40441d0c36,39,44),(0x5c480f0a0d25ce878020e56,39,45),(0xc9430af3f522f56a0b5335c,39,48),(0x363de8ab8ed1a2d3ce21842,39,51),(0x3367b71ee4934cf50928a9e,39,52),(0x67f4d52029a4cdc9f99ea64,39,55),(0x9e20778b0ee89a1be89d67,40,40),(0x9bc0fca456cf22fd97fcca2,40,46),(0x6ea42e000c2591293bff72c,40,48),(0x181d39234cddc87e0b4453b9,40,51),(0x2c436e20568c8f8a762796d,41,44),(0xc6fa9b7f7f5403a596426c7,41,49),(0x3b98a05db1778718baeca63,41,51),(0x2aa6fdf72c54d5e0044cf39,41,56),(0x3ee3bc6bde1f9d603d915ae,42,46),(0xe804283ca19fc8befc401b6,42,56)]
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
theorem conclusion : AffineWireTree.Solves t18665 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18665

namespace W113Vega13.C00.N18666
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18666
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18666.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xa2aa7a7b82318,0x2011011000011,[.raw 2 0x3d75ff5 12 0x12b0201340133012c040308]⟩,⟨2,0x9db52d2302bd00,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x831d6aab0785b4,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x8c5e9c92dbc0b0,0x1001010101210,[.raw 2 0x1f77777 10 0x12f0201380133012c06]⟩,⟨2,0x2f08771d817740,0x1001020111100,[.raw 2 0x1f7f55f 6 0x13102013602]⟩,⟨2,0x17c25c9aaeea88,0x2100100110100,[.raw 2 0x37df5df 14 0x1340133012c020308012b020304]⟩,⟨2,0x3506951fe16e8,0x2100100111100,[.raw 2 0x37df55f 12 0x1340133012c040308012b02]⟩,⟨2,0x20a1fd4a16e310,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x24f8b670291c18,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0xc395dd7729b10,0x110101010201,[.raw 2 0x35dddfd 10 0x1380133012c06012f02]⟩,⟨2,0x313a176de2fd34,0x2010010000111,[.raw 2 0x3df7fd5 8 0x133020135020b04]⟩,⟨2,0x3c08fc649173c0,0x2010010001111,[.raw 2 0x3df7f55 17 0x13302030401350134012c012b020b020b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18666.length) := [(0x11f72f7cb72c0d0,3,15),(0x4e46eb3017f268,3,18),(0xeefb0718794bb8,3,24),(0x5d8412947d82a0,3,38),(0x554f327d0ef4e0,3,40),(0x62b031cdeb2a8,3,41),(0x3692df9dbd9a0d4,11,52),(0x4deb103465d9c,13,45),(0x52f603e7e16908,13,49),(0x181dcb737e2f998,14,35),(0xfabd3c8adffdc0,14,47),(0xd9d81d66dac95c,14,54),(0x800e027b79b7f4,14,55),(0x8e4a53ef41dc70,15,49),(0x289e7da2d26a86,15,51),(0x5dd73b21f417a8,16,44),(0x316a192972d764,16,45),(0x3a30339c89834,16,49),(0x1410b25f24118e6,16,51),(0x15ef05658aecf0,17,36),(0x85d6cb0f73bd60,17,52),(0x67e080e5a1cabc,17,55),(0xb6cf319e10c4d4,18,44),(0x1631c93c4a9230,18,52),(0x389d198ec80618,18,55),(0x53a210984a407c,19,44),(0x90ef8299de339c,20,46),(0x37ed59a8e7eefc,22,51),(0x2100a01174ea050,23,35),(0x9c75c5f7b47a10,23,48),(0x1b6778a32d41ed0,24,35),(0x616dc73027bb60,25,46),(0x95c93ce0e964e4,25,49),(0x10bc783f488aac6,25,51),(0x1ab384e2bf9368,25,56),(0x3e511b2cdf6e30,26,35),(0x1de63af2daba3e,26,51),(0xf4e1fc10c5f510,27,35),(0x673d7761980878,27,48),(0x8122dd0ac85010,29,29),(0x7a5372ed4d9540,29,32),(0x1bce6538e172330,29,46),(0xd326f1f62c19c8,29,53),(0x84944e4a9dcb8,30,32),(0x153bf772be3c40,30,49),(0x300a95047dd934,31,44),(0x3e4d7ca599ad38,31,48),(0x63d84652c4cab4,31,51),(0xc6264fff443f4,31,52),(0x8ac6af3d209848,32,32),(0xd6df375fb7f50,32,36),(0xf7109ed5eb4c64,32,46),(0x1678452cb14aa22,32,51),(0x6a6a0458f6d520,32,54),(0x2e3b3f3a5db6a8,33,33),(0x296352206d9dc80,33,35),(0x1c687a4b3a3cbc,33,44),(0x46a5d13091335c,33,51),(0xbf33e3e6d41d00,34,46),(0x72b864c6d0fad8,35,40),(0x284f5bf46b93778,35,45),(0x51e52b8cec922d0,36,56),(0x124bbad70a3188,38,47),(0x108232e87470cc,39,44),(0xa532b544e55c,39,45),(0xe348ed8f8cc80,39,46),(0x61caeebb94d88,39,47),(0x5230ce91f3a92,40,48),(0x1a99d4548c3a57,40,51),(0x92bc82c94dba8,41,46),(0xa876cf8db67fe8,44,44),(0x2c7893594263a,44,47),(0x1992c362eff283e,45,51),(0x1ee35f173af994,46,46),(0x18602d554b4169a,46,52),(0x756d274af3baac,49,54),(0x1e368c9e795296,51,51),(0x451184442c9619,51,55),(0x1ce8dcd103783a,53,55),(0x390a063630b6774,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18666 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18666

namespace W113Vega13.C00.N18667
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18667
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18667.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x5613e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,4180,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201370204020306]⟩,⟨2,23991,0x1021011001011,[.raw 2 0x1f75f75 10 0x12b0203040137020404]⟩,⟨2,62988,0x2100100110100,[.raw 2 0x37df5df 14 0x1340133012c020308012b020304]⟩,⟨2,0x20df3,0x1001020111100,[.raw 2 0x1f7f55f 6 0x13102013602]⟩,⟨2,89767,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af110137020304]⟩,⟨2,2690,0x110100200100,[.raw 2 0x35dffdf 15 0x13702192f01280a210c190a031e0b]⟩,⟨2,91319,0x120100101100,[.raw 2 0x37df75f 10 0x137020304012b020404]⟩,⟨2,53737,0x2010010001111,[.raw 2 0x3df7f55 17 0x13302030401350134012c012b020b020b]⟩,⟨2,79080,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013502]⟩,⟨2,75775,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020b04013502]⟩,⟨2,29256,0x1010010001211,[.raw 2 0x1df7f75 10 0x133020304012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18667.length) := [(8122,0,0),(16012,0,1),(16005,0,2),(16147,0,3),(15741,0,4),(16252,0,5),(15965,0,6),(16347,0,7),(16268,0,8),(16198,0,9),(16187,0,10),(16287,0,11),(16016,0,12),(8395,1,1),(16335,1,2),(16150,1,3),(16213,1,4),(16034,1,5),(17047,1,6),(15671,1,7),(16040,1,8),(15752,1,9),(15985,1,10),(16305,1,11),(16600,1,12),(0x37088,1,17),(0x8f770,1,18),(0x2b1585,1,53),(0x1350c9,1,55),(8233,2,2),(16170,2,3),(16926,2,4),(15915,2,5),(16270,2,6),(15828,2,7),(15875,2,8),(16125,2,9),(16072,2,10),(16080,2,11),(16395,2,12),(0x810ba,2,35),(8062,3,3),(0x45b373,3,4),(16177,3,5),(16141,3,6),(16170,3,7),(16133,3,8),(16175,3,9),(16162,3,10),(16144,3,11),(16122,3,12),(0x125a79,3,15),(0x21cee,3,16),(0x4ae3b,3,30),(0x2daa4,3,33),(0x34902,3,41),(0x1330f2,3,44),(0xa19e0,3,45),(0x2343b9,3,54),(8317,4,4),(15893,4,5),(14952,4,6),(15548,4,7),(15983,4,8),(16693,4,9),(17118,4,10),(16618,4,11),(15147,4,12),(0x2ff54e,4,55),(8151,5,5),(16361,5,6),(16352,5,7),(16289,5,8),(16093,5,9),(16012,5,10),(15857,5,11),(16236,5,12),(8512,6,6),(15570,6,7),(16407,6,8),(15805,6,9),(16416,6,10),(16654,6,11),(15979,6,12),(8312,7,7),(16382,7,8),(16379,7,9),(16184,7,10),(16386,7,11),(15817,7,12),(0x281650,7,51),(0xc03c0,7,55),(8140,8,8),(16073,8,9),(15980,8,10),(15851,8,11),(16316,8,12),(8159,9,9),(16131,9,10),(15701,9,11),(16154,9,12),(7986,10,10),(15248,10,11),(16553,10,12),(8465,11,11),(17221,11,12),(0x6eb7e,11,44),(0x13e350,11,48),(0x17742f,11,51),(7801,12,12),(0x45e9b,13,44),(0x3a2fa,13,46),(0x22972,13,51),(62356,14,35),(0x2ebfd,14,48),(27955,15,46),(0x2caae,16,46),(0x2a9cc,16,51),(0x42c8e,17,36),(0x409d7,18,35),(13456,18,47),(81166,19,46),(0x5182c,23,35),(0x918d4,24,35),(0x52b94,25,46),(0x2eac5,28,35),(53345,29,44),(0xb91f8,29,46),(0x491e2,30,46),(495,32,46),(35481,33,35),(65936,33,46),(0x1936b8,34,51),(0x120726,35,49),(0x13de19,35,51),(0x19961,36,43),(0x16ff80,36,46),(0x15e639,36,53),(10481,40,51),(1458,41,46),(0x1c665,43,44),(0x31bed,44,52),(0x118542,44,54),(0x103af8,44,55),(0x3b630,45,45),(0x211d72,45,47),(50232,45,51),(0x6c531,45,55),(0xd7050,46,53),(0x8401d,47,48),(0xd4771,47,49),(0x9c31c,47,51),(0x4571d,47,52),(0x12a0eb,48,48),(0x199f6c,48,49),(0x407d6,48,51),(0x2e42d,48,52),(0x42961,48,55),(0x8fc64,51,51),(0x1817c7,51,54),(0x6e3b8,52,52),(95869,53,54),(0x8ed63,54,55),(0x5bfc5,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(30296,![1,-1,0,0,0,-1,-2,1,-1,0,-2,4,1]),(600,![5,-8,1,0,5,-8,-19,14,-8,-1,-16,40,12]),(424,![1,25,-5,0,-34,5,40,-7,5,-20,-13,21,17]),(869,![18,-30,-34,0,-40,19,-9,39,18,5,-11,-16,-4]),(1671,![9,-10,-13,0,39,-6,25,15,-9,-11,-31,-29,40])]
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
theorem conclusion : AffineWireTree.Solves t18667 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18667

namespace W113Vega13.C00.N18672
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18672.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3c5bf,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,38644,0x1001010110201,[.raw 2 0x1f775fd 8 0x134020004013702]⟩,⟨2,71907,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,59102,0x120100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,0x1efbc,0x1001010110200,[.raw 2 0x1f775ff 8 0x134020137020004]⟩,⟨2,51129,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,3586,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x3511e,0x110101001210,[.raw 2 0x35ddf77 8 0x137020134020004]⟩,⟨2,58665,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135020404]⟩,⟨2,9999,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1c300,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18672.length) := [(14751,0,0),(28983,0,1),(27603,0,2),(28292,0,3),(26919,0,4),(27785,0,5),(28245,0,6),(27980,0,7),(29139,0,8),(27639,0,9),(27471,0,10),(27951,0,11),(27623,0,12),(0x84e556,0,34),(14091,1,1),(27701,1,2),(28555,1,3),(27446,1,4),(28263,1,5),(27677,1,6),(28407,1,7),(27999,1,8),(27765,1,9),(28603,1,10),(27920,1,11),(27514,1,12),(0x29a45,1,18),(0x842c0,1,35),(14152,2,2),(28161,2,3),(28146,2,4),(28344,2,5),(27848,2,6),(28325,2,7),(27194,2,8),(28108,2,9),(28608,2,10),(28240,2,11),(28029,2,12),(14070,3,3),(27329,3,4),(28204,3,5),(28276,3,6),(28025,3,7),(28016,3,8),(27788,3,9),(27943,3,10),(0x40d25,3,11),(27828,3,12),(0xa33e4,3,13),(0xd7e58,3,18),(0x111262,3,29),(0xee885,3,46),(0x20c653,3,48),(0x87aa3,3,50),(0x8b670,3,52),(0x327cdc,3,53),(14902,4,4),(27511,4,5),(28231,4,6),(27475,4,7),(28680,4,8),(28610,4,9),(27376,4,10),(27748,4,11),(28976,4,12),(0xec9d3,4,53),(14377,5,5),(28080,5,6),(28146,5,7),(27090,5,8),(27712,5,9),(28810,5,10),(27961,5,11),(27658,5,12),(13855,6,6),(28310,6,7),(27931,6,8),(28138,6,9),(28352,6,10),(28023,6,11),(27972,6,12),(14016,7,7),(27825,7,8),(27956,7,9),(27876,7,10),(28347,7,11),(28003,7,12),(10043,7,18),(0x2281d8,7,35),(15079,8,8),(28245,8,9),(27005,8,10),(27594,8,11),(28299,8,12),(14199,9,9),(27617,9,10),(28228,9,11),(28468,9,12),(14324,10,10),(27902,10,11),(27762,10,12),(14368,11,11),(28110,11,12),(0x107ed3,11,49),(0x40b67,11,54),(14267,12,12),(0x58f47,12,45),(27992,13,18),(0x2254a,13,33),(0x7bd4b,13,35),(0x32c71,13,48),(0x261d9,13,50),(0x548d3,14,48),(76737,18,34),(0x1b3e1,18,36),(9601,18,51),(21101,24,53),(76810,25,51),(88378,25,53),(3768,29,32),(12435,29,33),(0xb6651,29,44),(0x1a865,29,46),(50841,29,51),(0x7766f,29,53),(71946,31,48),(0x3082b,32,34),(87352,32,53),(45946,33,34),(45893,33,36),(0x75b4c,33,48),(0x2b888,33,53),(0x251cee,34,49),(0x32071c,34,52),(0x780e0,35,35),(0x5706e8,35,36),(0xec74c,35,52),(0x371d61,35,55),(0x12f140,36,46),(0x19fe45,36,53),(0xd34d6,36,55),(41397,38,48),(4412,40,46),(35127,40,48),(0x303fd,43,43),(0xf304b,43,46),(53585,43,53),(0x70b12,43,55),(96326,44,47),(24034,44,51),(58374,44,55),(0xde962,45,48),(0xa141b,45,50),(0x437fc,45,54),(0xfd69e,45,55),(0x11be54,46,53),(0x1297da,47,52),(0x1ae3c2,48,48),(0x1073ba,48,54),(0x79d03,48,55),(0x545c8,50,50),(35989,52,54),(0xde626,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1263,![3,-8,6,6,-14,-15,-1,16,-8,13,-20,40,6]),(579,![25,-40,-24,24,22,-2,-37,29,-7,9,33,-1,-9]),(16816,![3,4,4,2,3,-3,-4,-1,-2,-4,1,1,4]),(28,![40,18,-14,11,-28,-4,-1,3,25,-11,-8,-4,-14]),(61189,![1,1,-1,2,3,4,-1,-1,-2,1,-4,0,-2]),(692,![3,-12,-12,-9,33,-25,-1,-8,40,13,-26,-6,17])]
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
theorem conclusion : AffineWireTree.Solves t18672 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18672

namespace W113Vega13.C00.N18673
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18673
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18673.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1570ff24f6,0x120100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,0x33135abd0a,0x1001010201110,[.raw 2 0x1f77f57 23 0x12f020a370535052d052b14240a230420041d02120f13]⟩,⟨2,0x19b5497c1c,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1370201350206020106]⟩,⟨2,0x31ee09c654,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0xa70436cd8,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xeb693bc9a,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x601669ab2,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135020404]⟩,⟨2,0xd2d97012c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1111d57e0e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18673.length) := [(0x83497f52c0,0,55),(0x3eadf05e60,1,33),(0x6fab8b21ce,1,50),(0x322c5dc524,3,14),(0x23986814b8,3,18),(0xf2b1b06c70,3,32),(0x9c2e8a4fd8,3,33),(0xd46fbf45c,3,40),(0x32f8a73b89e,3,45),(0x251a68f256,3,53),(0x45740b3e7be,3,55),(0x3a3541ce3a,4,53),(0xa3aaa6ab50,7,53),(0x1df3fe0338,10,33),(0x6b8e4dbf94,12,33),(0x14d3e2e000,13,14),(0x48156e4,13,17),(0x500a68236,13,46),(0x3a596f0458,13,47),(0x37d3addfa8,14,45),(0x313538efe4,14,48),(0x131899955a,14,54),(0x2fef07408,16,33),(0x42ab8e75e0,16,48),(0x28538cc38,17,25),(0x7518724de4,17,36),(0x39962faec,18,18),(0x11191cf212,18,44),(0x12729068c8,18,48),(0x195490fe4e,18,51),(0x43c59450e4,18,55),(0x2c62dc478e,22,48),(0xd31932e3ac,24,35),(0xf20f86fc2,25,44),(0x300802c23a,25,48),(0x1610a8268c,29,29),(0x15d37bbb5c,29,32),(0x1691fd83b8,29,44),(0x9ad120bdce,29,46),(0x5f85916682,29,47),(0x10124f5e9e,29,53),(0x364c3c56b8,31,48),(0x146cc8249c,32,32),(0x33c37d5284,32,35),(0x3e4386bf24,32,36),(0x2adc369f50,32,43),(0x5496eb8864,32,46),(0x5f1707ffdc,32,53),(0x33b3229d18,33,34),(0x512e5f1944,33,35),(0x6dc0fc0c78,33,36),(0x27905ff49e,33,54),(0x1b6fc797d0e,35,45),(0xdca0a1cf2,35,49),(0x1aff68281b8,35,52),(0x14320491eac,36,46),(0x3aa1bc89d80,36,49),(0xd635806a72,36,50),(0x3682f36458,36,52),(0xdc45d3b978,36,53),(0x35931013c3,43,43),(0x431b103f6b,43,46),(0x567f9c8837,43,48),(0x35931013c3,43,53),(0x8d9d56a71d,43,55),(0xc466f93dac,45,48),(0x1250433a2,45,49),(0xb66cde7db7,45,50),(0x167eaaa043,45,54),(0x5c682e488d,45,55),(0x4d196f2b9a,46,52),(0x1617f1dad3,46,53),(0x1faa1b60655,47,47),(0x7a0319c233,47,54),(0x5e0fcdcc52,48,48),(0x431713de6d,48,55),(0x66693fc710,49,54),(0x331e1f6d4f,49,55),(0x1f3aff1ab9,50,50),(0x70b2d00b47,50,55),(0x1f26955f84,52,54),(0x107a0706950,53,55),(0xc398f1b029,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18673 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18673

namespace W113Vega13.C00.N18679
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18679
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18679.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xaee4e0af616dc002,0x120100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,0x1fe2b86a9be50db3c,0x120101100,[.raw 2 0x3fdf75f 22 0x13a02012a01290128012701261421141a460d01af11]⟩,⟨2,0x6e335740230a6a736,0x210101100,[.raw 2 0x3ff775f 15 0x13a02193b01280c1d0a1a0a0c1e0b]⟩,⟨2,0x2e4a9f0159b757268,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x17078040afa85e7a2,0x110201100,[.raw 2 0x3fd7f5f 19 0x13a0205230120011d01160113010d050c050f]⟩,⟨2,0xd380e083e94539fa,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xd51309b5b3e1d4f4,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,0x22ee2e8eff5d93bda,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,0x22c9521d1d8785c74,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x10800cc374b7972a4,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135020404]⟩,⟨2,0x3174cab947157de4,0x1100120110100,[.raw 2 0x17df5df 12 0x1340224020b060136020304]⟩,⟨2,0x1489b44d04a071d26,0x1002010110100,[.raw 2 0x1ff75df 23 0x13402053b05390a3605350530052f061d041214030f13]⟩,⟨2,0x5acdacead8162eb8,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x24432ee0d8921da86,0x1110101000210,[.raw 2 0x15ddff7 10 0x13b0201370136013106]⟩,⟨2,0x1ada9ac581db8c8fe,0x1010110201,[.raw 2 0x3f775fd 12 0x1370136013406013b020304]⟩,⟨2,0x10245287ee366f55a,0x1010111201,[.raw 2 0x3f7757d 10 0x1370136013106013b02]⟩,⟨2,0x35b99a66fede83e8,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩,⟨2,0xd45ef85e1a4b38bc,0x110101000211,[.raw 2 0x35ddff5 10 0x13b0137013606013102]⟩,⟨2,0x3b7cc55cf6e7e9bba,0x110101001211,[.raw 2 0x35ddf75 25 0x233b143a14391e360a35052f052e1421041610124115013402]⟩,⟨2,0x103f810aa4a397f6e,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x244a2071ae1986e4,0x112101001011,[.raw 2 0x35ddf75 23 0x53b05390a3605350530052f061d041214030f13013402]⟩,⟨2,0x1c416588e6d685744,0x110020001111,[.raw 2 0x35fff55 21 0x13902053405330f30052b0220041d0219020d0a11]⟩,⟨2,0x207714a36e4ebeb5a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18679.length) := [(0xb8a88c03c1d8c71c4,1,32),(0x1976f3bc321ea79c1c,3,13),(0x38d46a6f80a2cfc,3,40),(0x2803b942f0e3b53d8,3,41),(0x1c2791fd414ec11f4,13,18),(0x10c10859f3ad41a12,13,47),(0xccd79eb689b995f0,14,47),(0x722a27b01e538484c,14,57),(0x26a507616b9d3ca18,14,59),(0x32158211b9b758c0e,15,53),(0x47f45cfecec083dc,16,33),(0x17bfad33797ab38e8,16,56),(0x4adac3bec6525070c,17,29),(0x11081fe1dacbb5d946,17,47),(0x8c26b52a0b37ecc50,17,57),(0x176009f145061d778,17,59),(0x359d475018adbcbb4,18,18),(0x29d6a3d2c063f1794,18,19),(0x549b777437ff48c44,18,29),(0x80e8e94d479eb2738,18,59),(0x59472866ac852c90a,19,54),(0x15db3b029bb03a910,20,35),(0x1e98f023453fb7db0,22,25),(0x7ad08ab18de349d8,22,33),(0x93c141171818a2e08,22,36),(0x471cbb67373c7482,22,50),(0x8435a980ea806875a,22,57),(0x47c7601f8e64f9944,23,53),(0x70d32c6808267c40,24,35),(0xa203833a6a0694770,25,33),(0x8c0fb482c6ca6270,25,53),(0x7d257f71338145a90,25,59),(0x89eb59ba7a2a17498,26,34),(0x5f0bc896e267223ee,26,49),(0x41d58a01c5ba66846,26,52),(0x2e0536f02f3dbfc2c,26,53),(0x3101afbc8c8707834,26,56),(0x21bb6641f4705586c,29,29),(0x2f6559038b35cbf6c,29,32),(0x99808094cdaa5b18,29,33),(0x413c7b291e945f878,29,44),(0x870ec7029ba201ea8,29,56),(0xa0e615f327132f4c,31,53),(0x9704f9dc3af322010,31,54),(0x4e597a656f2e940f0,32,33),(0xa0cf617f0552b5e5c,33,35),(0x556a1d4d55d9be4e8,33,43),(0x24550be4a6df7d5cae,33,53),(0x17c9ba1130baa7fbec,34,52),(0x8c0326b969ee38c4,35,38),(0x2762bcfebf2174000,35,39),(0x5d788320d46214874,35,41),(0x105c4a84ede899ed2,38,53),(0x145872766a5f1b920,38,58),(0x1951bac70d60a8f4e,39,58),(0x4dc59d12fdfc083f,40,48),(0x1076152a91458a5d3,40,58),(0x222ebec28ba26f22a,41,56),(0x26efdd8b31573748,42,54),(0x9314c34701df4a04,42,58),(0xfaf946f77078e0a80,43,43),(0xecf09a3110da5940e,47,52),(0x270864ef519d2b607,47,57),(0x304e4939c6848bc9e,48,48),(0x2bc0214cbfba79a8,49,57),(0x360e312874fff898c,56,56),(0x17f716b858bd38dafd,57,57),(0x46bce7a7a73f1598b,58,58),(0x20ca1dfd491afaf433,59,59)]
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
theorem conclusion : AffineWireTree.Solves t18679 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18679

namespace W113Vega13.C00.N18680
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18680
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18680.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2a6b5,0x120100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,6622,0x1120100111100,[.raw 2 0x17df55f 10 0x135020c020406013602]⟩,⟨2,0x1c476,0x210101100,[.raw 2 0x3ff775f 27 0x13a0205320a2b04210a1d0214041302120211040f020d1e0c2317]⟩,⟨2,0x22b04,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,60685,0x120101100,[.raw 2 0x3fdf75f 22 0x13a02012a01290128012701261421141a460d01af11]⟩,⟨2,68095,0x11010200011,[.raw 2 0x3d77ff5 12 0x136022204012c020c020306]⟩,⟨2,0x18fd8,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,46265,0x11010201011,[.raw 2 0x3d77f75 12 0x1360222020306012c020c04]⟩,⟨2,69873,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,88478,0x110101200110,[.raw 2 0x35ddfd7 14 0x135012c012b020108013b020c04]⟩,⟨2,567,0x12010000111,[.raw 2 0x3df7fd5 8 0x138020133020c04]⟩,⟨2,0x190cb,0x110020001111,[.raw 2 0x35fff55 21 0x13902053405330f30052b0220041d0219020d0a11]⟩,⟨2,22789,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1320224022306013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18680.length) := [(2216,0,0),(4694,0,1),(3706,0,2),(4949,0,3),(5083,0,4),(5126,0,5),(3428,0,6),(3526,0,7),(4487,0,8),(4046,0,9),(4596,0,10),(3876,0,11),(4235,0,12),(0x804e8,0,47),(1730,1,1),(4712,1,2),(4201,1,3),(3207,1,4),(3762,1,5),(4760,1,6),(4312,1,7),(3913,1,8),(4632,1,9),(3414,1,10),(5022,1,11),(4239,1,12),(0x21fb2,1,43),(0x2ee54,1,50),(1966,2,2),(3890,2,3),(4739,2,4),(4315,2,5),(4056,2,6),(4541,2,7),(4238,2,8),(3716,2,9),(4877,2,10),(3519,2,11),(4190,2,12),(2046,3,3),(4068,3,4),(4024,3,5),(3579,3,6),(4774,3,7),(4056,3,8),(4193,3,9),(4469,3,10),(3831,3,11),(4203,3,12),(36011,3,25),(0xc2d54,3,44),(0x6b69c,3,48),(0x16ec0f,3,56),(0x57678,3,57),(0x50ed3,3,58),(1376,4,4),(3046,4,5),(4657,4,6),(4844,4,7),(3862,4,8),(4954,4,9),(3117,4,10),(5163,4,11),(4233,4,12),(0x407966,4,58),(2121,5,5),(5023,5,6),(4264,5,7),(3987,5,8),(4375,5,9),(3880,5,10),(4120,5,11),(4199,5,12),(2322,6,6),(3927,6,7),(4359,6,8),(3591,6,9),(5070,6,10),(3216,6,11),(4210,6,12),(1978,7,7),(3874,7,8),(3948,7,9),(4094,7,10),(5214,7,11),(4195,7,12),(2407,8,8),(4962,8,9),(3765,8,10),(4057,8,11),(4211,8,12),(2219,9,9),(4571,9,10),(3405,9,11),(4217,9,12),(1602,10,10),(5384,10,11),(4219,10,12),(1576,11,11),(4205,11,12),(2107,12,12),(0x689ff,13,33),(9645,13,47),(52477,15,48),(83395,16,48),(0x263e7,16,58),(0x3ae8f,17,48),(49206,17,57),(0x5ff7b,17,58),(61160,18,58),(0x464a7,19,50),(0x4ee7c,24,35),(18171,25,29),(0x27856,25,33),(89559,25,53),(0x2b80a,26,48),(0x4a8ce,26,59),(37904,28,58),(0x43948,29,33),(0x2b3eb0,29,35),(0x4fe4b,29,46),(0x8eaa7,29,56),(6189,32,33),(0x72394,32,58),(0x7834a,33,36),(15976,33,39),(24319,33,43),(5688,33,44),(0x27c08,33,52),(0xdbabc,33,53),(0xa8180,34,47),(0x1929f9,34,48),(0x1c1fb,35,36),(0x1eee9,35,47),(0x17ffe5,35,48),(0x2f1da2,35,52),(0x1424bf,35,53),(0x115448,35,57),(0x4381a,36,47),(0x1c7a31,36,53),(0x34cbfe,36,56),(0x1773b1,43,47),(0x4ba06,43,57),(0x1e5acc,45,47),(0x7e982,45,53),(0x107774,47,48),(0x748f2,47,50),(0xfc38b,47,52),(0x4164d,47,53),(0xda912,47,54),(39985,48,53),(0x3ef97,48,55),(0x53523,49,57),(0x3222d,50,53),(0x12b4d4,50,57),(0x7476b,51,58),(0x3bec0,52,53),(0x169213,53,54),(0xe52ef,53,57),(0x5067e,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(336,![8,-30,25,-2,-39,-27,27,5,-11,19,-36,40,0]),(9434,![4,0,-2,2,-2,1,-1,-2,2,2,-1,-1,0]),(24166,![1,-1,-1,4,2,-2,-2,2,-2,-1,0,2,0]),(78308,![0,1,-1,2,-1,0,4,0,0,-1,-1,-1,0]),(147,![3,-13,13,-21,5,-4,-40,-3,2,14,7,10,0]),(5141,![26,-3,-12,-27,-25,-18,1,40,-8,-5,13,-32,0]),(501,![35,15,-28,16,13,36,-23,-23,19,3,17,-40,0]),(684,![10,-1,-4,15,15,-18,-40,13,-3,7,-4,17,0]),(2251,![12,9,-4,9,-4,15,2,22,-40,-39,19,4,0])]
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
theorem conclusion : AffineWireTree.Solves t18680 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18680

namespace W113Vega13.C00.N18682
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18682
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18682.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x17f1fd93d445cd508c0,0x2001010101100,[.raw 2 0x3f7775f 8 0x13b02013a022404]⟩,⟨2,0x5ff19e60a7854fbf00,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x15df889fc305ab5445c,0x2000110101100,[.raw 2 0x3fd775f 6 0x13002013a02]⟩,⟨2,0xfbd4cfb2b87ce19060,0x1001010101200,[.raw 2 0x1f7777f 19 0x13b02053a053819321e2c01290a2416213c0f]⟩,⟨2,0x170a8865d701c7bdefc,0x1002010101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x9d30ce280bda0820f0,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x433534292ae090e08,0x120100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,0x18d23b560a508720a86,0x120100101100,[.raw 2 0x37df75f 8 0x13502012b020404]⟩,⟨2,0x17248540808b34540c4,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,0xa6daac6afd7ff3fc4e,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,0x71b144875340c7704a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xcae86ba27a5b35344,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135020404]⟩,⟨2,0x5570e158de4b368682,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x1a07d710102220324,0x2110101100,[.raw 2 0x3fd775f 10 0x1380133013006013a02]⟩,⟨2,0x1023a4d94c42a627ba,0x112101010011,[.raw 2 0x35dddf5 22 0x12a01290128012701261421461d141a01af11013b02]⟩,⟨2,0x6dac75a11a545e8630,0x110121000011,[.raw 2 0x35ddff5 10 0x1360224020b06013102]⟩,⟨2,0x861ec06bea9e58aad4,0x11010200011,[.raw 2 0x3d77ff5 12 0x136022204012c020c020306]⟩,⟨2,0xad46b8fe001385442c,0x110020001111,[.raw 2 0x35fff55 21 0x13902053405330f30052b0220041d0219020d0a11]⟩,⟨2,0x345ca68bfcc288a360,0x100101210100,[.raw 2 0x37ddddf 10 0x12c02012b0222020306]⟩,⟨2,0x25f5b67aee5893ef52,0x111001010211,[.raw 2 0x357ddf5 23 0xa3b1e3a19380a33052d0f2c06210220021a2313013002]⟩,⟨2,0x4eb5de12c3cd4b153c,0x111001210011,[.raw 2 0x357ddf5 25 0x52e3c230620021e0e1d021c021a04160413060d2d15013002]⟩,⟨2,0x4b86753ee8712130ec,0x1110101010012,[.raw 2 0x15dddf7 12 0x13a022404013b0137013606]⟩,⟨2,0xe140418e21e2013402,0x110200101100,[.raw 2 0x35ff75f 17 0x13502053b0a300221041d0219020d050d]⟩,⟨2,0x688440f7c332b5b88,0x10210000111,[.raw 2 0x3df7fd5 10 0x1380224040133020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18682.length) := [(0x8e98e68bb95e151768,1,42),(0x2fe255f7815fc9fb914,13,13),(0x3dc98d4491fffc834c,13,14),(0x16e21c82272e121ba7c,13,57),(0x1d7b5c3dbeafcf9e0,14,16),(0x172711422b9b045fa30,14,57),(0xd383ec58f9ab57d8ec,14,58),(0x5de8b7b44ba4a35d0c,15,18),(0xa3eadb7c04a49b447c,15,26),(0xd39f55789db0cc3258,15,33),(0x45934e59626c786da2,15,55),(0x1b720cb4e2018dabc6,15,58),(0x2afb989061a5bf1ba30,16,33),(0xe4d7c3bd808f12ac7a,16,57),(0x4e1cac800d7d761214,17,18),(0x3cb14f97f4e0986c28,17,19),(0x9b6ad76efac9b0f23c,19,19),(0x26b6af25285108034c,19,25),(0xf9610d9c6b04f62150,20,25),(0x936ea5b1a8b069e724,20,54),(0x14109be6a8e81613a80,21,25),(0x2898d687abd264f364,21,32),(0x90cb6809b2605bed08,21,33),(0x13c4eb54f486a59c48,22,22),(0x7676aa28c9a5a02646a,22,48),(0x392a86a8c52dc26c5d2,22,57),(0x1b25ed4f3b9899eac0a,23,25),(0xd80a65c75168eb8aba,24,25),(0xd4577f716eb790b27e,25,25),(0x11c2b9d8ce6cf59ada2,25,26),(0x269e2d415323374ea14,25,33),(0x3c59fb9aff5cc9b49,25,39),(0x2704f6275763bb6b,25,42),(0x178b0faa4153349586,26,45),(0x718b890d34573de1c6,26,55),(0x6020f4b252d3cf4bdc,26,57),(0x145b64e6929ea144010,28,54),(0x4aad68e046e46ad7a,29,40),(0x84e1cf0b794842fc20,29,41),(0x460871776fe3452100,29,44),(0xd46db84ddbcf200988,29,54),(0x77a993c24803b501e8,30,33),(0x1137c8765b3d6ac1eac,31,33),(0x5a568247fcba46b2ac,32,32),(0x1c239d74f5f5246dac4,32,33),(0x2f276e4e9f349205b0,33,40),(0x1d706e46a4b97ddf8c,33,42),(0x26eec3bb85a21227a0,35,38),(0x177316481a33c70ac0,35,39),(0x9f815e38e7f5c895c,36,42),(0xed130aa1b9f1bb191e,38,48),(0x2be0d9407de0b7860b,38,57),(0x1f48612b68092e557b,39,44),(0xcd8d9f7fd006df9fc,39,48),(0x146448518e6354ccd,39,57),(0x697685cd4429484121,39,59),(0x8725d9d8ab278f485,40,49),(0x611026231d603ddaf,40,50),(0x11bcd410ea9c2f1f9f,40,53),(0x71240f94bb99bf21e,40,56),(0x1ea1db42ad718ed05d,40,57),(0xbd8437ca9c373e8ce,40,58),(0x118ac06a16de279ad9d,41,48),(0xe83f1aca810d48468f,41,53),(0xae422cc14807883bf4,41,54),(0xcc11f1797b44d39e61,41,59),(0x1487193ef43069b4b05,46,46)]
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
theorem conclusion : AffineWireTree.Solves t18682 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18682

namespace W113Vega13.C00.N18683
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18683.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x3a742170a0b947314572dc8,0x1001010101120,[.raw 2 0x1f7775f 6 0x12f02013b02]⟩,⟨2,0x96c3e6d31ef59b28792060,0x1021010101100,[.raw 2 0x1f7775f 10 0x1350131012b06013b02]⟩,⟨2,0x1dbb125b542c01d9ea52044,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,0x133842eb75a7fadc7ca8d0a,0x1001010121100,[.raw 2 0x1f7775f 6 0x13102013b02]⟩,⟨2,0x143b79bfe0ee0f2582d5dea,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x6eb5a56440766cbc01dd4,0x120100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,0x1ccbc67187486e53a98e9da,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135020404]⟩,⟨2,0x4584f8d9c8cc205039831ea,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x58903d0e1869fa4984cf0c,0x2000110101100,[.raw 2 0x3fd775f 6 0x13002013a02]⟩,⟨2,0x1b4616ff4a49c55a3025156,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x68f15183f79a70fba3f93e,0x120100101100,[.raw 2 0x37df75f 8 0x13502012b020404]⟩,⟨2,0x27d5acd182ebd6055bdadec,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,0xcb41b37f373b8854ae0468,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x768684d2401040cd6ec3de,0x1001010120100,[.raw 2 0x1f777df 8 0x13402013b020304]⟩,⟨2,0x169a940c51f94ec2a47e02,0x1021010100100,[.raw 2 0x1f777df 12 0x1350134012b06013b020304]⟩,⟨2,0x5053070af4e9e94e04292a,0x110201010011,[.raw 2 0x35fddf5 21 0x13b02053605350a30052f021d04180212020e0f11]⟩,⟨2,0x19ddb88f7574a7dc163cc94,0x110101010021,[.raw 2 0x35dddfd 6 0x13b02012f02]⟩,⟨2,0xa0184bce3a1b40eaddcf54,0x110121000011,[.raw 2 0x35ddff5 10 0x1360224020b06013102]⟩,⟨2,0x974bea8c549c79953c4222,0x11010201011,[.raw 2 0x3d77f75 12 0x1360222020306012c020c04]⟩,⟨2,0xa334ccad1d8bdf171227e8,0x11010200011,[.raw 2 0x3d77ff5 12 0x136022204012c020c020306]⟩,⟨2,0x476005eb44eb99c3babb0e,0x100101210100,[.raw 2 0x37ddddf 10 0x12c02012b0222020306]⟩,⟨2,0xdb4f1004850c539aec66c,0x111001210011,[.raw 2 0x357ddf5 25 0x52e3c230620021e0e1d021c021a04160413060d2d15013002]⟩,⟨2,0x56adf3e362a80056e672dc,0x1100100111102,[.raw 2 0x17df55f 8 0x137020c04013602]⟩,⟨2,0x55df2700febbaeca48e474,0x1121001010011,[.raw 2 0x177ddf5 12 0x13a02013601350131022408]⟩,⟨2,0x1c983f7ab6d65ddb695120e,0x110020001111,[.raw 2 0x35fff55 21 0x13902053405330f30052b0220041d0219020d0a11]⟩,⟨2,0x7bd7504eda6e60bcd1b926,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18683.length) := [(0xe3fcfb3de9fbea6b694ff0,3,40),(0x10bb4fe219dac308fab66d0,13,18),(0x46c324fae867af1e0019aea,14,47),(0x43fd12f318062f0e40a1aee,14,57),(0x4e8a8fc81f6ba1748cdb2dc,14,58),(0x36eff178eb8cdca5d01e30,15,55),(0x6d4816c5649c5aa7c8b5862,15,57),(0xfa6d20896b10e8c10e03e8,16,18),(0x2315da82b8d74bcd4764dbc,16,33),(0x1e700d85073ac81ce4e4468,17,19),(0xf28420021436bcbefe2284,17,25),(0x162d15594512b15b1a0683a,17,47),(0xd3c0575a2a387cfc304004,18,19),(0xa90fc258b45c84a5e192,18,39),(0x1045569d27ab9da3f1eee,18,40),(0xfdbcd6ddf50d4bedd8218,18,41),(0x1ac93ae27fedbf87f400456,18,47),(0x104a578c5ab9a8c072d2ea,20,44),(0x242ded55a409c2a2a00ada0,21,25),(0x1a034af8435fd86127dbee8,21,33),(0xd0a423597a93a1dd1846fe,21,43),(0x41ae7bf408aff8f52276088,22,25),(0x102558f13c2345f225195d8e,22,48),(0xa0f44e483446b6f1ac4486c,22,57),(0x234f92a2b6e2f760a01b6a4,23,25),(0x364594e5de8b0e1174f4684,24,25),(0x1165365307fb8702b2df2c0,25,26),(0x1f5d623a61d12f8e595704,25,33),(0x890fba870e995fa382fff34,26,35),(0x3c7354583fde2290675084,26,55),(0x274a086d1e76ae904bdedf4,26,57),(0x6c6023cf05d81b94007826,27,53),(0x6383aef736afdcc1750ec72,28,53),(0x26e1335bbb2634d77c1dae6,28,54),(0x4036f6ebdd7aa5f3a744be0,29,29),(0x37a2b079163d7bd95e6c452,29,44),(0x542d9a9ec152aea07659cce,29,54),(0x11f7b24184eeff57412e280,30,53),(0x334e11ac3e3a311ec8f2c7c,30,56),(0x16a9aea3a4ec18d9649679a,31,58),(0x1677dd538195ccbaa2d0a84,32,32),(0x39bb1e99ca94da4458083f8,32,33),(0x29dae95b51ba9237dc4fd0c,33,44),(0x26e6c19e778e44f92cdb8c0,33,48),(0x137c795c1a0732ca9924dac,35,38),(0x1344e7d8c50a048f80e6978,35,39),(0x286c5ea800b3a37dbf003d1,38,48),(0x68c4ada4b63aa25b211b78,38,57),(0xf0620aa1aa0b005ff0f5a,39,44),(0x6892ab6a109d834d646803,39,47),(0x463de7afbbc84ccfdaa244,39,48),(0x24489b0fd270c5122bbc6d,39,54),(0x52645a8702755672aa7b1a,40,49),(0x3605c428f44df5c20abfea,40,54),(0x169d513266ec16a0611ba6,40,57),(0x6b970186aba366b17a5fcf,40,58),(0x710e54d37f7dddbe90d7a1,41,48),(0x778e47a254b1d74d11e2f0,41,53),(0x213814e9ed08b5d96b80f5,41,54),(0x15855f1ba2cdb39c07f1e8c,41,56),(0x42c114fc1ca09b68791ff0,42,47),(0x449eea5535bed6f8ed0bbb,42,53),(0x40cb506257847f84a396e41,46,51),(0x480e0cf6773b389835214a0,51,51),(0x17283f151fcb15ef4296792,54,54),(0x47020ea51e6cf18e230ab92,57,57)]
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
theorem conclusion : AffineWireTree.Solves t18683 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18683

namespace W113Vega13.C00.N18686
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18686
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18686.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x7098861b644ca8944b1c,0x1000120101100,[.raw 2 0x1fdf75f 23 0x130020a3a0a3714360533052c0221021d040f0c0d1e13]⟩,⟨2,0x96d5418d7dfec7441e0,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x33ed83d08df647decdc6,0x1001020101100,[.raw 2 0x1f7f75f 25 0x13b020a3a0a3714360533052c3c240221021d040f0c0d1e15]⟩,⟨2,0x52e9054d2d0949c3bbfe,0x1001010101200,[.raw 2 0x1f7777f 22 0x13b024132412c022914240a233021041d020d018211]⟩,⟨2,0x32e3b42fb35583e618e8,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,0xd2a1ea67bc0b6c20f1c,0x1002010101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x85895ac00b5c53cde256,0x120100101100,[.raw 2 0x37df75f 8 0x13502012b020404]⟩,⟨2,0x11f02b1a01366ede1060,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x107d2141eda54c811e4,0x11021000011,[.raw 2 0x3d7dff5 10 0x136020130020b020406]⟩,⟨2,0xc6f5ec9c9abaf13d94a,0x110210000111,[.raw 2 0x35f7fd5 12 0x1380224020b060139020304]⟩,⟨2,0x4cd668b9025b6d958de,0x12010001111,[.raw 2 0x3df7f55 10 0x1380203040139020b04]⟩,⟨2,0x47ccad4930f2ddcc2fc,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,0x53355a2bab07072098c,0x1001201110000,[.raw 2 0x1f7d5ff 12 0x1390201380224020b020308]⟩,⟨2,0x168ab386ce869de7702,0x100101210100,[.raw 2 0x37ddddf 10 0x12c02012b0222020306]⟩,⟨2,0xbd305a4d26e46339ce8,0x110101210011,[.raw 2 0x35dddf5 19 0x193501290a240a230a21021d0a191e0f013b02]⟩,⟨2,0xd2cb1635e5ef79ec250,0x112101010011,[.raw 2 0x35dddf5 22 0x12a01290128012701261421461d141a01af11013b02]⟩,⟨2,0x9f1ade14c4a4e118388,0x111021000011,[.raw 2 0x357dff5 10 0x136020b040131022404]⟩,⟨2,0x159e7da596f68e3790e,0x111001010211,[.raw 2 0x357ddf5 17 0x53b05340a230421041d020e0a0d013002]⟩,⟨2,0x1fbfaa74f899345023e,0x1100100111102,[.raw 2 0x17df55f 8 0x137020c04013602]⟩,⟨2,0x5180cac429561d00ba6,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x24316b68e7b07f1c408,0x110200101100,[.raw 2 0x35ff75f 17 0x13502053b0a300221041d0219020d050d]⟩,⟨2,0x151367fd31f715ae9a0e,0x11010200011,[.raw 2 0x3d77ff5 12 0x136022204012c020c020306]⟩,⟨2,0x3caf80ad603cc7a686e,0x1001211010011,[.raw 2 0x1f75df5 17 0x53b0a300221041d0219020d050d013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18686.length) := [(0xd1863271811960123954,13,13),(0x305608bfa3c43c2c91a4,13,14),(0x2d4111744c7f4f11530,13,18),(0x13f6f9fa7fb2a2c3cfc,14,14),(0x5d22ca9c6ff8c3235074,15,33),(0x189d1fe16abaeada66ca,15,55),(0x72d3adb5b2f0d490d7c,16,18),(0x993f33183c9baddf968,16,26),(0x86823942f2fdcffee2b0,16,33),(0x8eb9a810fca63564404,17,18),(0x432cda7ac898ed37582a,17,44),(0xd4aac46171c70345f9c,19,19),(0x45929c416671857f84c,19,25),(0x10fe0ffeb9a3c4b3c02e,19,57),(0x35672258f216f49a550,20,25),(0x422a88fae5d26762ed54,20,35),(0xaf91571fd0d216d6206,20,55),(0x258a9b47f034d995c70c,21,33),(0xf3e4ad07349d6fd920,21,48),(0x16d5541eaf82618630d4,22,22),(0xbe0af5c40b58dc75d0,22,26),(0xb1e28bd7905ef6f5fa4,22,31),(0x68780a56623addb4170,22,45),(0x6a65b3686ce2fd3a25b2,22,48),(0x6e928242b8dd763bd62,22,55),(0x3bcf13f55cf8b8787a68,23,25),(0x23f830c3248f1c84ebdc,24,25),(0x3f9c53a3483d63a2808,24,35),(0x222f856b4fe901594bac,25,25),(0xb45fecb7c27551c1718,25,26),(0x916e99adeb4bff13eb8c,25,33),(0xe5254da9041a3f91ca8,26,26),(0x6905784adae33e3eac,26,40),(0x319ad534a25af969b884,26,45),(0x9d2b8fef1f8c52544318,26,48),(0x22232e5e0a71c6e33c30,26,55),(0xc1003317e88ac85f56c,29,29),(0xb192b7ba58ad3e7565c,29,41),(0x4fc4f23d786049fd46aa,29,57),(0xe5b97909ffcb1f722c4,30,46),(0x643b48d419304f55dac0,31,33),(0x445e71882fdf1da5003c,32,33),(0xc8b7978c8f03fefe16,32,44),(0xf4bc799c59608802030,33,33),(0xa179a3df730c50ac838,33,40),(0x4daf0054ef33ba9aada,33,42),(0x5f651be367c5e4305e0,35,39),(0xcff0fce794d1bf80d74,35,42),(0x1ee93ddf829118f0700c,36,42),(0x1e81cc67fa0488880d5f,38,48),(0x2bc6653c5fd8c6b3749,38,55),(0xe11af07a2986fa32d9a,38,59),(0x5ecdaeaf7e5ede51964,39,48),(0x16e1366a3a9cdc1c33f,39,57),(0xfa32804b00e7a8d88f9,39,59),(0x6a35ad5e4550002c768,40,53),(0x2e437423ce6ad1066c6,40,55),(0x7113aad97cb3270ddd,40,56),(0x466c7ece7b3753ddfc6,40,59),(0x2f6cbe82cbeaf64a6cd7,41,48),(0x3144360cba2b942e3439,41,53),(0x169e6ac9af2deee15541,41,54),(0x2f00451072cb9819eaa,41,55),(0x7df96e9bea399eb2f54,41,57),(0x7869cc0e5fd176f2dc8,41,58),(0x2632b13be458cba5e79c,41,59),(0xae2927df3af1db100e,42,54),(0x8c5640c59d267e8618e,42,58),(0x3b56596a9189748362bc,46,46)]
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
theorem conclusion : AffineWireTree.Solves t18686 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18686

namespace W113Vega13.C00.N18687
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18687
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18687.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x761fe59bae119b341f4,0x1001010101120,[.raw 2 0x1f7775f 6 0x12f02013b02]⟩,⟨2,0x4a4ad1230053f4618dc,0x1001010120100,[.raw 2 0x1f777df 8 0x13402013b020304]⟩,⟨2,0x14690c1226848d59720,0x1001010121100,[.raw 2 0x1f7775f 6 0x13102013b02]⟩,⟨2,0x16d2a764f86007ca500,0x1021010100100,[.raw 2 0x1f777df 12 0x1350134012b06013b020304]⟩,⟨2,0x1d4e2f48563dccf46f8,0x120100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,0x442147b5726b72bc96,0x1120100110100,[.raw 2 0x17df5df 14 0x13b01350134020c080136020304]⟩,⟨2,0x64e786ccd2af872d75a,0x1000120101100,[.raw 2 0x1fdf75f 29 0x13002053b143a14371e360533052c0420021f041d0218040f180d3719]⟩,⟨2,0x27958b6b002efdb1848,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x45bd1677951edbf1b2c,0x120100101100,[.raw 2 0x37df75f 8 0x13502012b020404]⟩,⟨2,0x100fa76764937375082,0x110210001111,[.raw 2 0x35f7f55 12 0x1380224020b020308013902]⟩,⟨2,0x1fcaa227e15e3a9ea8c,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,0xa9c0de0b05a093ed6a,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,0x131daba020380fcd876,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x14599571d7795d39cd0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩,⟨2,0xa2c940aa64bff04b84,0x21011000011,[.raw 2 0x3f75ff5 10 0x136020135020c020406]⟩,⟨2,0x9f4f1bee2dcbb5b820,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135020404]⟩,⟨2,0x107e611fef68d8b48ba,0x110210000111,[.raw 2 0x35f7fd5 12 0x1380224020b060139020304]⟩,⟨2,0x86785bf2a82e6d0f4a,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0xec6d3e56a2d708470a,0x1011010001211,[.raw 2 0x1d77f75 8 0x132020304012c02]⟩,⟨2,0x2147111757b51fd97d6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2b00eb155a3c864dbb8,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x18a7aa7da042b2389c6,0x110101010021,[.raw 2 0x35dddfd 6 0x13b02012f02]⟩,⟨2,0x180d3518a14c79a11d2,0x110101020011,[.raw 2 0x35ddff5 6 0x13b02013102]⟩,⟨2,0x1c880c0bc125ffe7688,0x1001201110000,[.raw 2 0x1f7d5ff 12 0x1390201380224020b020308]⟩,⟨2,0x2b0697319de80368c6,0x110121000011,[.raw 2 0x35ddff5 10 0x1360224020b06013102]⟩,⟨2,0x8063e81624768154cc,0x110121001011,[.raw 2 0x35ddf75 12 0x1360224020b020308013402]⟩,⟨2,0x40434cad455b1875dc,0x100101210100,[.raw 2 0x37ddddf 10 0x12c02012b0222020306]⟩,⟨2,0x57e9d2ba9d712922ec,0x1110101010021,[.raw 2 0x15dddfd 8 0x13b020c04013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18687.length) := [(0x28fff343ddd38c76bd6,3,40),(0x5f23ac94bc2a14bcdc,12,39),(0x4d538f849e4432fda3c,13,13),(0x720cb43c81c0bff8054,13,14),(0x29c32764a6255657718,13,18),(0x11818d3063a45d689254,13,49),(0x31c4bf1cb881bc10d06,14,45),(0xf6f99c2b491e128ca0,14,47),(0x9ef52ac766d725194bc,15,55),(0x125bb9f5a0869435d48,16,17),(0x4d8f475e00fc0c7acf8,16,33),(0x21c38b9316d4535522,16,50),(0x15836120ae26fce3c18,17,19),(0x5ecce9894a121b55070,17,25),(0x126a3e2f0b98fae1d50,18,18),(0x167b85ae8bdacaab524,18,19),(0x487cdbccc96885e5cc,18,25),(0x347b90c7aa33e4c162c,20,55),(0x3cd01395bc6d14f3360,21,35),(0x10aca74cd89458c59eca,21,48),(0x639665c3767e1943f54,22,35),(0x2e859d14fd64e0564c,22,48),(0x2f5f8cfed640ef27558,23,35),(0x141e8f42ee38071f86,24,55),(0xa407cc37473a87d8bb8,25,56),(0xcd1ae48ee130cc2ce8,26,26),(0x38ba222711d59d995f78,26,35),(0x2313cae67cce593bed86,26,48),(0x2397ec2a9c1c623327e,26,55),(0xa4386a72701df1496a4,27,35),(0x1376c281521b9fc84bc,27,53),(0x628142b1411e5643ae8,27,58),(0x3f13a14f093118b8160,28,53),(0x2a1c7a71850bca322a4,29,29),(0x10da7bac9aa0a3b4e74e,29,57),(0x2aca2d5c7b956537ace,30,53),(0x97f46d864195035366,30,58),(0x383d58206dd44599e6a,31,52),(0x43bac539acc4469acea,31,56),(0x18e788ff60eafb41c74,32,32),(0x549ba0c24d1c8e32b4a,32,44),(0x3576405a5267def1f34,33,33),(0x9f02158e8ebf1c3a23c,33,35),(0xfa0f481c247a335d1ac,33,45),(0x36ead4f274e8503b4fc,33,48),(0x2575df2497e36e4f58e,35,38),(0x1532c109fea6fcae43e,35,39),(0x839897b2f19987c500,35,42),(0x3cc48241ad311a43b7b,38,48),(0x869e2427675f4de7d5,38,53),(0xc8da069fd6cc0d5bd,38,58),(0xbf7bdb2803c1e0a85f,39,47),(0x4b51e5ef2d7d708850,39,48),(0xb8b278f6de0a97e0aa,40,54),(0xc45df7322861ab4f6c,40,58),(0x3b9d4927021248744d,41,53),(0x26591b0a5488b0bf9f5,41,56),(0x15262861a72d33fe622,42,48),(0xc7830cc8a670eb8a9e,42,53),(0xa4e8c283abc466a38ea,44,57),(0x1814b9c5204daf50bd47,45,50),(0x7807428f65f90c1631b,46,58),(0x2db822b45a16b5105e9,51,51),(0x3078c954dfc18f91675,56,59)]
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
theorem conclusion : AffineWireTree.Solves t18687 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18687

namespace W113Vega13.C00.N18688
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18688
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18688.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xa68f0456d6bf81b6c,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f02013a0138013306]⟩,⟨2,0x166b4c690c87e8eedc,0x1001010101210,[.raw 2 0x1f77777 12 0x12f02013a0138012c020308]⟩,⟨2,0xc52b70a22be68148e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x644577a17eb7260a4,0x1000120101100,[.raw 2 0x1fdf75f 10 0x130020136020b020406]⟩,⟨2,0xe23e0cb9868800b30,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x107fe44995b3424fc,0x21011000011,[.raw 2 0x3f75ff5 10 0x136020135020c020406]⟩,⟨2,0x232da4944891fba52,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135020404]⟩,⟨2,0x52816be40ac0a709e,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,0x8db1e227a7920128,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,0x64d35d2ae9523472c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1300204040136020b04]⟩,⟨2,0x1f0fb1e593ce324a0,0x1100120110100,[.raw 2 0x17df5df 12 0x1340224020b060136020304]⟩,⟨2,0x3fb3c4ffb1ece15a6,0x1100120111100,[.raw 2 0x17df55f 10 0x130020b020406013602]⟩,⟨2,0x9ad895f798663ac,0x1100102110100,[.raw 2 0x17df5df 10 0x12c020c040136020304]⟩,⟨2,0x7a103798379ab9674,0x110101010201,[.raw 2 0x35dddfd 12 0x13a0138012c020308012f02]⟩,⟨2,0x53176749950f14432,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020139020304]⟩,⟨2,0x2665757bb5d72ad18,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩,⟨2,0x30f2cdc58bfa5bf4e,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13902012d020304]⟩,⟨2,0x2b80c00d57cb09580,0x110210000111,[.raw 2 0x35f7fd5 12 0x1380224020b060139020304]⟩,⟨2,0x38c999716b7facb9c,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013502]⟩,⟨2,0x5ac364bfe92558b2,0x1001201110000,[.raw 2 0x1f7d5ff 12 0x1390201380224020b020308]⟩,⟨2,0xa70a239d4396cf38,0x1100100111102,[.raw 2 0x17df55f 8 0x137020c04013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18688.length) := [(0x5fb4b96fccdcbbf15c,1,17),(0x9a07435be5db19b34,3,13),(0x1c951a35bef4c94190,3,15),(0x1c3814cf2004e2ea8,3,38),(0x3abfe931cd9c9525e,3,40),(0x251aa3197248eb4ac,3,41),(0x37e3eaa782ed7a0bc,11,14),(0x2b68d1f9ee7c25e34,13,13),(0x9324da333fc4d78e4,13,14),(0x10c46275a824a1a30a,13,58),(0x4928c591671645a394,14,35),(0x38d9052ed93b28b90,14,45),(0x28cebb1f227fecb6de,14,47),(0x7a7c80eef47a50914,15,33),(0x1055b1e8db4582859a,15,55),(0x310be2c6ebd4c11cb2,16,52),(0x36df265de9558b918c,16,56),(0x636ba098c4760090e,16,58),(0xaeb9314f1c0879ff6,17,47),(0x3a1222c1bbe47b39c,18,51),(0xa996fec46baa73c70,21,35),(0x8656e945618923568,22,58),(0x4d3b5b7e47cf61e490,23,35),(0xc650be6f36db4f266,23,54),(0x27c0762dce8667328,24,53),(0xc1aa5f81e79bf30a4,24,55),(0x6c79569fe14c4efec,25,33),(0x23b79be1d2777cc66,25,49),(0x18fad38ef17da6781a,25,52),(0x141cafcd0102e60e96,25,55),(0x3149e00bbcfcf706f0,25,56),(0x2471f00b7292c49500,25,58),(0x1c12ef23ec088072e,26,55),(0x909e7e861eae78162,28,54),(0x117d1ad3c351a3c588,29,29),(0x271262c4efac8cb372,29,44),(0x10aa9f8be6fa566e00,29,51),(0x117f03a6a070f185d8,29,53),(0x4d57cf80126cec810,29,56),(0x7c28274df3bd7f3ee,30,48),(0x1281be783b7d8236,30,55),(0xccdf350ae8b36643a,30,56),(0x1760ca03f2fb073698,32,36),(0x4a83535b318752bb8,32,48),(0xec32932908899aa5c,32,53),(0xa33de303a57dabb54,32,55),(0xce2b73d8a53ba45b6,32,58),(0x9a7567d2d4a4eddb4,33,33),(0x452284da47094d580c,33,35),(0x15a0d9ade952340f48,33,36),(0x2a847c076e95c8f77c,33,45),(0x4bb276c739dc9b67a0,33,48),(0x3a2784fd463c46c97a,33,58),(0xa207de6c53df03fb0,35,38),(0x967a6e004dda7d298,35,40),(0x72e66d13d207e6416a,35,58),(0x4a682f6d6a8bf83ab,38,48),(0x43586eb402aa3dda2,40,48),(0x1bca8ced4060d9c44,40,55),(0x2b4c54ebaf71189b0,40,58),(0x6b319acb5f1cc658,41,55),(0x18384ad1343effee1,42,48),(0x259527bc3f6a0171e,42,53),(0x13add911c3161556b4,45,45),(0x59f91bfa4d1c329b5,46,46),(0x149cb66a40b8ac5d67,46,55),(0x2d03aa8df75ed7069,46,56),(0x36a33c884a5e511ac,51,51),(0x30f08717af104e0a6e,54,54),(0x2a9a685d4b785a6ef7,54,56),(0x36d5ba2ff8db6dc606,57,57)]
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
theorem conclusion : AffineWireTree.Solves t18688 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18688

namespace W113Vega13.C00.N18691
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18691
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18691.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x75e30ad5899434,0x120100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,0x2e4efed6a6f014,0x1120100111100,[.raw 2 0x17df55f 12 0x13801350132020408013602]⟩,⟨2,0x1744180e66e8cfc,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13a02013801370136020a08]⟩,⟨2,0xf69bc89178c764,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0xd04b4d69ccef84,0x1000120101100,[.raw 2 0x1fdf75f 19 0x130020539053705360220021d060d0a070f0f]⟩,⟨2,0x97405979ee7f7c,0x11012000011,[.raw 2 0x3d77ff5 21 0x136020f3805340530052c042102160211020e1411]⟩,⟨2,0x22080fcae7644,0x1001020111100,[.raw 2 0x1f7f55f 10 0x1310201360224020b06]⟩,⟨2,0x182841f1e050e4,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1f2e6115c5167c,0x110101211001,[.raw 2 0x35ddd7d 12 0x13801370136020a08013a02]⟩,⟨2,0x7eacc8390ff874,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1320224022306013302]⟩,⟨2,0x5de3d1ad0e62ac,0x1001010210100,[.raw 2 0x1f77ddf 14 0x13402013801360135020102000a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18691.length) := [(0x3d2cfc0c054906c,1,50),(0x3ef975ebecabca8,1,57),(0x6616dd33f5a964,1,58),(0xe635d3560ee2f28,3,13),(0x1d2c1698993e990,3,24),(0x1a70f9718593258,3,27),(0x4cf6d42b25c2b8,3,38),(0x3b45b3efdb39ee0,13,35),(0x140909d3e5bd4cc,13,45),(0x487cb77915232c,13,49),(0xcb1bca15e2d08,14,35),(0x203cf936ad3f68,15,35),(0xb4ac22d6f6b774,16,48),(0x181ead918b31adc,16,50),(0x193dccaa7f21a00,17,36),(0x4038be106589ed4,17,56),(0x381683ffade52c,18,53),(0x23cf7c43c3e43d8,18,54),(0x1beee20d7e3584,18,55),(0x7c32ffc225f85c,19,33),(0x3ea56b86d43e94,19,50),(0x5fd3a877cd9fa8,21,35),(0x465da65d686850,21,48),(0x106837ce79f7fb0,21,56),(0x8e2dde9cb95af4,22,33),(0x45fd898234a7e58,22,48),(0x173c891b073ae90,22,50),(0xfed52b21916100,22,55),(0x1a1df1d1a56eb68,23,53),(0x1a27a43dc23f328,23,54),(0x1ab1fbac880c88,23,55),(0x4200668b1dc188,24,54),(0xdac19bb2845cac,24,55),(0x140f1de2c401f30,25,48),(0x267445611567ed4,25,50),(0x4b401735dae990,26,26),(0x35a75ba539d400,26,55),(0x2dec1a450d64d94,26,56),(0x1164efc7c60591c,28,55),(0x46163d2e88a330,29,29),(0x1bca73c348126b4,29,57),(0xf57da8799f3cc0,30,48),(0x2513683e34d72f4,31,48),(0x3f4ff1115248c18,32,35),(0x1bd665e5327dd10,32,36),(0xb22f48898e106c,32,48),(0x132ee95ddec3250,32,53),(0x2493c579c7dbda8,32,54),(0xc2d40edb86ecc4,32,55),(0x12e80b2f3dcfef8,33,33),(0x4d1eae4957d1ec4,33,35),(0x1bc7bab851b90a8,33,36),(0x115d8ceb89e4550,33,43),(0x59270ea924daaa,33,46),(0x22c20cb916833ea,33,48),(0x72fc0939ab5a84,33,50),(0x2b55a53c9895024,33,53),(0x16822b33a632364,33,58),(0x3550a63b8410e64,34,52),(0x53c5341c6c2398,35,40),(0x819c10cad2851f8,35,50),(0x51d83bc96729ef0,35,52),(0x100618475652b68,35,56),(0xc8f199eb3713ad4,36,52),(0x68b7711c60482,38,53),(0x1cc6715d6522d0,40,48),(0x11a7a50be43319,40,49),(0x84a330e742c59,40,52),(0x180cc40974a8c0,40,53),(0x31bb70774056bc,40,54),(0x2ece86dfd85d2a,40,55),(0x4139144ad38bf4,43,43),(0x258f38407c5df12,45,45),(0x457cbab2aeca3f4,45,50),(0x227b8b052af69c5,47,58),(0x3a0014ca7c69e0c,48,56),(0x29e8cbd67b98a3c,52,56),(0x34074fa12624638,55,56),(0x2dc1a03ee443000,57,57),(0x353a12972327786,57,58),(0x15e28bfbfdd9a0d,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t18691 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18691

namespace W113Vega13.C00.N18692
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18692
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18692.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x4cd8d28e9f9bf0ad12,0x1002010101110,[.raw 2 0x1ff7757 21 0x12f020a3a053605350a340530061d0212020e0f11]⟩,⟨2,0x52babee48a30cd69e6,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013a02]⟩,⟨2,0x41f2d5feefc9cc52d6,0x120100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,0xe32448d2bd69cdc0,0x1000120101100,[.raw 2 0x1fdf75f 30 0x13002323a4b390534142e322d012808201e1d0a1908180a0f2e0d019119]⟩,⟨2,0x113d7f21e463cbcc074,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x59f3488c72d9e76de,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02012f02]⟩,⟨2,0xa66292bc6b1d55ae16,0x110101011002,[.raw 2 0x35ddd7f 10 0x13a0201380132012e06]⟩,⟨2,0x2c37ac129d7599c3b2,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x16dd557015ad4ae2ca,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,0x24a4bfcc2f672b98d8,0x120100101100,[.raw 2 0x37df75f 8 0x13502012b020404]⟩,⟨2,0x2cf36467ee75aaac70,0x112101010001,[.raw 2 0x35dddfd 21 0xa3a053605350a340530061d0212020e0f11012f02]⟩,⟨2,0x37591cd0407536f578,0x1001010100112,[.raw 2 0x1f777d7 10 0x1380132012e06013a02]⟩,⟨2,0x1c9fb064d0523bed2c,0x1001010120110,[.raw 2 0x1f777d7 8 0x134020104013a02]⟩,⟨2,0x2a54844ea37a7509d6,0x1001010101210,[.raw 2 0x1f77777 10 0x12f02013a0132012c06]⟩,⟨2,0x6cd8c5ee769e5598d8,0x11012000011,[.raw 2 0x3d77ff5 21 0x136020f3805340530052c042102160211020e1411]⟩,⟨2,0x86d6ce339f1b673b52,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1300204040136020b04]⟩,⟨2,0xc32566bbdb1fea808,0x1001010200111,[.raw 2 0x1f77fd5 16 0x1380132012e06013801360135020408]⟩,⟨2,0x363cb17424b72265c4,0x11010200011,[.raw 2 0x3d77ff5 23 0x1360222040f3805340530052c042102160211020e1411]⟩,⟨2,0x1ffc56d320c7b1904a,0x1011010200011,[.raw 2 0x1d77ff5 29 0x12b0222040a3a0f390a3805310530052d142c04210220021202112817]⟩,⟨2,0xb3c019342f6e09f4c,0x1011010201011,[.raw 2 0x1d77f75 12 0x13a012f012b022208012c02]⟩,⟨2,0x1a834227d9c66bb76e,0x110120001111,[.raw 2 0x35dff55 18 0x13a013901320224020b0a01380136013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18692.length) := [(0xba85e1aa0b00270e0,13,13),(0x97f2caf1976edcb7e8,13,14),(0x164de84cabed99d3c7c,13,47),(0x5e69e9f0d9cb42d748,13,57),(0x8dbe95552384085cf8,13,58),(0x10391ca1df60dac028,14,16),(0x112188c1dbb6e7b1ac,14,35),(0x1050d116ebf13736e90,14,45),(0xf1d154a0642283e3e0,14,47),(0x1728034e909f4a91f04,14,56),(0xb6f1fde23a577eec88,15,55),(0x3eef75915a314910d8,16,33),(0x128b7c7f414be3ed080,16,49),(0xd9f8fe51efa3d37398,16,50),(0x69371cc31f7dc69238,17,19),(0x4af6772a4365842f0,17,25),(0x1c3950fa44d66f5d40,17,46),(0x50e5011dc18470ba9e,17,56),(0xa10af94cb4732af8f4,18,35),(0xcaaeb1886e09b048c2,19,44),(0xad923697c234c8acda,19,52),(0xd9082bdfc4c70a2872,21,44),(0x49c3e39bbdf0538d8e,21,48),(0x3ff0f81572eb121690,21,54),(0x4e0c59b56225ee2aa0,22,45),(0x1bebd3b75bff8a3fe6c,24,56),(0x189d150c161e69dbe60,24,57),(0x10c74098a6fa531bee0,25,50),(0x1f9e32096a8b40459e6,25,52),(0x42d3018abbbb11fa8c,26,26),(0x5500096f1efc3bb530,26,47),(0x4040fe3dbb4731be78,26,55),(0x554596f6da7b042b34,27,35),(0x343a7576d863356f38,27,53),(0xe486659d05af3a314e,27,57),(0x185f53f2e6364fce2a,28,53),(0x3569992d55fffd24,28,54),(0x1b528820fc9a3fc67c0,29,29),(0xaf42003bf286408778,29,44),(0x1748ad88185b485158,29,51),(0x7f33ffa55ea006728a,29,53),(0x1e794d1a00914e3d3e,29,54),(0x12767348dfd41b9b26c,29,56),(0xd27169eea52d7ea99a,29,57),(0x73ff40bfcfda5274a2,31,50),(0x269976ad70ada691f2,31,52),(0x49765d4a7db47c0ca8,32,33),(0x4463808d116786f154,32,36),(0x473109e274c6ac49bc,33,33),(0x2eaf4f14ebe6bb57600,33,48),(0x3cf10fb2cf041e73fa,33,53),(0xc5529880efe4d38258,33,56),(0x4a166dc7de5abe968c,35,40),(0x5dcbda4ed36f77db16,35,42),(0x66e31a1006c6f40424,38,48),(0x14fde895c4bb758702,38,53),(0x84c5313b078f3eed4,38,55),(0x1959b38a526f1f6487,38,56),(0xb70aad7f6db9d18fc,38,57),(0xbd9d09029a09cac35,40,50),(0x10be5b004ae5b5e92,40,54),(0x779281df597d949a9,40,57),(0x41f5fa0706702d30a1,40,58),(0x506f6c46afad4707c4,41,48),(0x19b559554785d04e57,41,57),(0x45434f178237b5532c,41,58),(0x32ef216ad528a6c392,42,50),(0x16f620de5aa0b2f392,42,53),(0x1e541d0453057a1f06,42,54),(0xea674a427aafd1dd4c,44,44),(0xddfa2789600c579ab3,51,57)]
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
theorem conclusion : AffineWireTree.Solves t18692 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18692

namespace W113Vega13.C00.N18693
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18693
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18693.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x34fd03f3c0acc7e,0x120100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,0x9f427dee88037a2,0x1001010201110,[.raw 2 0x1f77f57 34 0x12f020196397d370196367d35192c0429012832243223322232200a1d321902ac1b]⟩,⟨2,0x2ae59280af6147c,0x1120100111100,[.raw 2 0x17df55f 12 0x13901350131020108013602]⟩,⟨2,0x4c1c243324c350a,0x1000120101100,[.raw 2 0x1fdf75f 10 0x130020136020b020406]⟩,⟨2,0xc5ca8ea3eccd12e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x73b281b7c9be808,0x2001010101110,[.raw 2 0x3f77757 6 0x12f02013902]⟩,⟨2,0x5a39ccd31b96212,0x1001020110100,[.raw 2 0x1f7f5df 12 0x1340201360224020b020308]⟩,⟨2,0x3549939005c138c,0x11012000011,[.raw 2 0x3d77ff5 21 0x136020f3805340530052c042102160211020e1411]⟩,⟨2,0x1cbd1dfaf31ff22,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1310224040136020b04]⟩,⟨2,0x2a2afa9596ab86,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,0x17fd618c223a7e0,0x1100100111102,[.raw 2 0x17df55f 10 0x1380137013206013602]⟩,⟨2,0x5abeee4992912a6,0x110101210001,[.raw 2 0x35dddfd 34 0x196397d370196367d35192c0429012832243223322232200a1d321902ac1b012f02]⟩,⟨2,0x275c39c48d7ab08,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x1675d98d620c514,0x1001010210100,[.raw 2 0x1f77ddf 16 0x134020138013701360135012b02010c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18693.length) := [(0x435bc118c90c3644,3,13),(0x37b2972c6b8df1a8,3,45),(0x200f604ed8cdcd9e,3,57),(0x498f94b426c19b0,11,13),(0x5417991063314,13,13),(0x3e3a9b9224c0fba,13,45),(0xcaf1bbdfa19d432,13,49),(0xc3723aa2da425e8,14,35),(0x12710811deae376c,14,45),(0x4afa630a4f828c8,14,56),(0x117abf405a2cdb3a,14,57),(0x1f444dd3be8ec3c4,15,48),(0x2c0ac12421b6732,15,55),(0x84db75964b70b0,17,25),(0x4f58406c25fb97c,17,29),(0x514552c0b8507820,17,36),(0xbbb5200339925f4,17,56),(0x1e3cef4267ccc3d0,18,35),(0x3862b507517bc7a,18,54),(0x1e5b6b0f8f44fa6,18,55),(0x849ae877f342842,18,56),(0xa1289964177aa06,18,57),(0x1179ce49511be8bc,21,35),(0x18b260bec298eb92,21,48),(0x10eaa219425249f2,22,48),(0x4e00c257c74f4c2,22,57),(0x3ef2320123bab8,23,48),(0x31de84efc6d56ce,23,53),(0x6983c6bb1262670,23,54),(0x23b8609c71d03dc,24,35),(0x1c6f77b1f6220a6e,24,56),(0x29cb9ae6eb0479c,25,48),(0x6f89d17e2cf53fa,25,50),(0xe4e17982a4bc504,25,52),(0x5a4da436a4ab2b2,25,53),(0x13d189299bd493a,26,46),(0xaf1cccd73eb6482,26,55),(0x899475b0db02f88,28,53),(0xd7b00dae39f708c,29,29),(0x415b5172435ae1c,29,44),(0x9666b1409f12636,29,46),(0x3443c45c225202,29,51),(0xbf510d33c657b58,29,53),(0x1607469bb6296dae,31,48),(0xb2ad1a207f86744,31,53),(0x171a6aa8de92ae,32,48),(0x9df0ecb63334976,32,53),(0xc7ea1d84790f8fc,32,55),(0x7c77ba266e851ae,32,57),(0x440db9e5c15e4dc,33,33),(0x68281b27a4faeee4,33,35),(0x2bf8726f3f12c970,33,36),(0x3ab38bb8fd0190c,33,44),(0xa7d5df3971118de,33,46),(0x1c2db635cc3ccba0,33,48),(0x1ebd9090244b4b2,33,53),(0x24193d1b15e669a0,33,57),(0x9f96c8a6e1f2c04c,34,52),(0x3d70e8c0469cea4,35,38),(0x1edc22d3bccfe8c,35,40),(0x767484dc26337378,35,57),(0xe5a9cd18b7af2d,40,48),(0x8458f4eb359efa,40,52),(0x1cefacbf3b1869b,40,53),(0x65896e014f54f1c,40,54),(0x3dd8e03be4a47fb,40,55),(0x7cb1e61d93dded,40,56),(0x2b9fed78cc1fba5,40,57),(0x6969e8de65a5e2,41,53),(0xbe7548c24aafa17,44,53),(0x2e931833f72c492b,44,54),(0x71e0bdd1fc7bd93,45,45),(0x19b5cde2fca216c,46,46),(0x1bc84fb65571b3e1,46,47),(0x4268c6ecdd47cc9b,49,56),(0x704f91eb285ae41,49,57),(0x233c75b8d3489525,52,56),(0x97ba6f6e8395b6,55,55)]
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
theorem conclusion : AffineWireTree.Solves t18693 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18693

namespace W113Vega13.C00.N18695
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18695
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18695.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1d41348cfa94,0x110020001111,[.raw 2 0x35fff55 24 0x138027d3719307d2c042901280a1d0a193218281701fa13]⟩,⟨2,0x14b8ad1ca574,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x1bbd52c977b4,0x1002010110100,[.raw 2 0x1ff75df 23 0x1340205380537053605350530052f0221041d04120a13]⟩,⟨2,0x1ac9282cf54,0x120100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,0x28f0414fb334,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1320224022306013302]⟩,⟨2,0xcd0357f2360,0x1000120101100,[.raw 2 0x1fdf75f 34 0x1300202f7384b3632343233192c0128092614200a1e018c1d781914183c0d03db1b]⟩,⟨2,0xf4776a3f118,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x558132a02ec,0x1120100111100,[.raw 2 0x17df55f 10 0x135020c020406013602]⟩,⟨2,0x75eff066f04,0x110121001011,[.raw 2 0x35ddf75 31 0x6e38373737363733012801dc24141f0a1d0a1916120a10320301a019013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18695.length) := [(0x490488768858,0,25),(0x14a79183a908,0,29),(0x45437c30bfd8,3,3),(0x25dc50d891c0,3,54),(0x71b7fcddd7d8,12,19),(0x120ab4c6de520,12,46),(0x1026c9167b12,13,33),(0x7ba8ed3c7974,14,55),(0x4e09893ddcc8,14,56),(0x12f566ea48b0,15,33),(0x771934180d20,15,35),(0x1483832e598,15,48),(0x852d016ca44,15,53),(0xca8b077bd24,16,53),(0x28fb40ce7444,17,47),(0x12dd1b6aa2b0,17,55),(0x1fe5ec30b70,18,18),(0x66174a816d0,18,29),(0x3ea244ea10bc,18,56),(0xac81087a6b0,19,19),(0x4f993f76eea4,19,56),(0x5ca76294d0c,21,55),(0xe7a7ef8354a8,22,36),(0xfe897b3ec98,22,55),(0x4574dd90fb40,22,56),(0x4fbece79c98,23,55),(0x16467f446818,24,54),(0x94d615ab70e0,25,35),(0x830f96bc7950,25,36),(0x960adce67274,25,50),(0x1ceb08a40e24,25,53),(0xfa16085733c,26,49),(0x14f1d0fb7b48,26,52),(0xd19f89ec848,29,29),(0x3a7d2f6f3434,29,53),(0x28af639db4f4,29,54),(0x4666cf72b38,30,48),(0x154b7f7e70f4,31,55),(0x35f1136f2f2c,32,53),(0x3468f97e34d4,32,55),(0xe22b2728fe0,33,33),(0xafd876eda644,33,34),(0x6dee48eb6d8e,33,35),(0xe91437f49a18,33,36),(0x520fbcc0aafd,33,44),(0x2341c0ad0a6e,33,45),(0x2dd5e835b67d,33,50),(0x60abc0288044,33,52),(0x32ab277e7afc,33,53),(0xdeb464595888,33,55),(0x27933af4fc46,33,56),(0x25b93af01eadc,34,50),(0x1ff0a8a74c044,34,54),(0xd4f401ac740,35,41),(0x2ac9f915c014,35,50),(0x4fdecc2294d0,35,52),(0x27bb19d56acd0,36,36),(0x89520230ba28,36,46),(0x134d40114ad74,36,50),(0x86a590eeea0,36,53),(0x5fa935924558,36,54),(0xa5b22cbe73a,38,48),(0x69f18484544,39,48),(0x20eb75959a6,40,48),(0x2a3c60fabd8,40,54),(0x593a684724e,41,48),(0x48d931bd7c0e,44,44),(0x37b84b7bbb06,44,46),(0x8b16f858580a,44,47),(0x264f82dc7164,46,52),(0x96c08a849e0a,46,53),(0xfdf1d37b075a,46,55),(0x944b2cb1a524,47,52),(0xb1e6805ccd8,47,56),(0x1a1fb4d1dcae,48,55),(0xb316325ac3ae,49,55),(0x9616db717860,50,50),(0x47cc8c7b4a08,50,56),(0xc84e96dfb5f8,52,53),(0xf069b5fd08e4,53,56),(0xace3bde74b2e,54,54),(0x1cf84f9cadc4,54,55),(0xabd56f272342,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t18695 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18695

namespace W113Vega13.C00.N18698
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18698
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18698.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x23e160e74aa2fc78,0x110101000210,[.raw 2 0x35ddff7 8 0x13a020131020004]⟩,⟨2,0x17ad57ffb67018fc,0x110101000211,[.raw 2 0x35ddff5 8 0x13a020004013102]⟩,⟨2,0x643fa491cb61116,0x1001010111201,[.raw 2 0x1f7757d 8 0x131020004013a02]⟩,⟨2,0x2d366b0f8441557a,0x120100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,0x37e98af12cff4116,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x294c78fb97e9b0fe,0x1000120101100,[.raw 2 0x1fdf75f 10 0x130020136020b020406]⟩,⟨2,0x4c43f89c15917ba,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x1f22ac93cc223104,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,0x13431b0d386467e2,0x21011000011,[.raw 2 0x3f75ff5 10 0x136020135020c020406]⟩,⟨2,0xba5734a031e81fc,0x11021000011,[.raw 2 0x3d7dff5 10 0x136020130020b020406]⟩,⟨2,0x45ed9609a1308494,0x1001010110201,[.raw 2 0x1f775fd 10 0x134020004013a020304]⟩,⟨2,0x449973ff760fd5a,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135020404]⟩,⟨2,0x1205269f0fdb74ce,0x110210001111,[.raw 2 0x35f7f55 8 0x139020104013802]⟩,⟨2,0xd1bd0413132f3f0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩,⟨2,0x1ce71494335e9d06,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0x2a7520b13fb877ec,0x110101001210,[.raw 2 0x35ddf77 10 0x13a0203040134020004]⟩,⟨2,0x3c1081a7380d6b4,0x110121000011,[.raw 2 0x35ddff5 10 0x1360224020b06013102]⟩,⟨2,0x5de8726e04d57b2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4a255db13871d4c,0x1011010200010,[.raw 2 0x1d77ff7 27 0x1370222040a39053605310a30052e0f2c14230a21021908121e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18698.length) := [(0x33d450967d013f58,0,29),(0x4c1761f6b95fd14,0,41),(0xfedebef3b543cba,3,39),(0x11224bcd7e5f27ec,3,41),(0x60e4ff7dd00e674,3,42),(0xc64879a9425fe960,11,14),(0x1f6d2de24723d910,11,18),(0x1c46f152f5b56968,13,18),(0x1f6616a39342e520,13,26),(0x24d330c37d8f9130,13,33),(0xd101a4d1cc4549d8,13,50),(0x7b841b1ddf5b7080,14,47),(0x20a4ad82dfb44f9a,14,48),(0x32a981fe5d09a63c,14,55),(0x6489742c39c1830,16,18),(0x3573d312c3ae7c68,16,33),(0x1c96e3b946077e4d0,16,35),(0x3d2bcf06370d8804,16,49),(0x3a5c8d683e996054,16,54),(0x249415d0335b0b68,16,57),(0x8b236b0734814ad4,18,29),(0xf150e11bb24d142,18,52),(0xbc46d3b37719ce8,19,33),(0xeb916501f1af9a8,19,54),(0x1243410f483b09fa,19,57),(0xb12a8ae80b46a6e,23,53),(0x415c6b21a13a0004,24,48),(0xc1454ad2e65d1eba,24,53),(0xc7fde150c6f6f4a,25,46),(0x2c97f87878f41034,25,50),(0x1ea68c5c9dbb0d00,25,54),(0x147d1849cf704718,26,26),(0xd67b03eeaca6290,26,29),(0x41c750c9b7631818,26,34),(0x1be00b9574ec8e78,26,50),(0xc98de91f628c6adc,26,52),(0x216e560ff9a28d40,26,57),(0x2b0986fdfb2eb2d0,29,33),(0xd371aea2db3ad208,29,35),(0x59de80be1d3a500e,29,46),(0x127fe90863a1a1a4e,29,52),(0xb0ae14847fb8c32a,29,53),(0xae0b78a3563f3c8a,29,54),(0x3786cb0b073bacfe,30,53),(0x728f0f934fa6d58,31,35),(0x2d735cdb320db82a,32,55),(0x53a5a8b3aa4fe34,33,33),(0xb998c3a35b417e08,33,34),(0x11c95ab45e5df70a8,33,35),(0x81d487907c92b824,33,36),(0xbf8042948441e3c6,33,53),(0x1a917e488705d01e8,34,49),(0x4aba45c1c4bc2c14a,34,52),(0xa8dd42e84549c90,34,54),(0x12e87b68227f1826,35,39),(0x592d0cfbf0f5c4e8,35,58),(0x4bef77b53f0d14a,38,53),(0x117a130fbe6cc777,39,48),(0x5b0f38c902734e3,40,48),(0x326efef8036a05e,40,50),(0x119933be2ec21ffd,41,53),(0xc96e59e0f5ae3b8,42,48),(0xc9b4e50fe79afa4b,45,58),(0x11c141c780fb9747,46,46),(0x69ae9273155306ff,46,54),(0x530d9df388f23aee,48,48),(0xb94d6b537bb2d25c,48,50),(0x1a15faa93593430e3,50,57),(0xdb4f1acecfec783e,54,54),(0x1a4752f37634b7492,55,58),(0x67885834eb30ccb8,56,56),(0xdeb87730f94104b3,57,57),(0x1f1e2febe2441f76e,58,58)]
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
theorem conclusion : AffineWireTree.Solves t18698 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18698

namespace W113Vega13.C00.N18699
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18699
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18699.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x267f5,0x1001010211001,[.raw 2 0x1f77d7d 31 0x13a027337019635282e052d4b2c012a0a242a211a19021512130e10019619]⟩,⟨2,0x188c0,0x1120100111100,[.raw 2 0x17df55f 10 0x135020c020406013602]⟩,⟨2,0x1877d,0x1100120111100,[.raw 2 0x17df55f 10 0x130020b020406013602]⟩,⟨2,37041,0x110121000110,[.raw 2 0x35ddfd7 12 0x1390137012c020108013a02]⟩,⟨2,0x267b1,0x1000120101100,[.raw 2 0x1fdf75f 10 0x130020136020b020406]⟩,⟨2,47288,0x120100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,91585,0x110101200110,[.raw 2 0x35ddfd7 31 0x7337019635282e052d4b2c012a0a242a211a19021512130e10019619013a02]⟩,⟨2,84190,0x1001020110100,[.raw 2 0x1f7f5df 12 0x1340201360224020b020308]⟩,⟨2,0x35bc0,0x110210001111,[.raw 2 0x35f7f55 8 0x139020104013802]⟩,⟨2,3734,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18699.length) := [(7008,0,0),(10297,0,1),(11164,0,2),(10947,0,3),(10451,0,4),(11120,0,5),(8719,0,6),(11905,0,7),(10152,0,8),(10625,0,9),(10049,0,10),(11542,0,11),(9741,0,12),(5468,1,1),(10689,1,2),(10668,1,3),(10416,1,4),(10540,1,5),(11234,1,6),(10867,1,7),(10807,1,8),(10701,1,9),(11010,1,10),(10849,1,11),(10947,1,12),(0x1160a6,1,46),(0x2fc99,1,50),(0x19a75c,1,52),(5445,2,2),(10781,2,3),(10835,2,4),(10929,2,5),(10555,2,6),(10776,2,7),(10784,2,8),(10836,2,9),(10383,2,10),(11130,2,11),(10638,2,12),(5455,3,3),(11124,3,4),(10960,3,5),(10500,3,6),(10621,3,7),(10713,3,8),(10777,3,9),(10836,3,10),(10603,3,11),(10785,3,12),(0x52009,3,44),(0x160bcf,3,52),(0x5e889,3,55),(6726,4,4),(12192,4,5),(10276,4,6),(9006,4,7),(11046,4,8),(11380,4,9),(9730,4,10),(10271,4,11),(11016,4,12),(0x16446f,4,35),(5848,5,5),(10279,5,6),(9986,5,7),(10826,5,8),(11073,5,9),(9782,5,10),(10917,5,11),(10756,5,12),(6175,6,6),(10512,6,7),(11151,6,8),(10734,6,9),(11198,6,10),(10761,6,11),(11492,6,12),(6135,7,7),(10357,7,8),(10275,7,9),(11373,7,10),(11300,7,11),(10458,7,12),(5562,8,8),(11049,8,9),(10565,8,10),(10592,8,11),(10755,8,12),(5581,9,9),(10321,9,10),(10528,9,11),(10609,9,12),(6418,10,10),(9415,10,11),(10983,10,12),(6491,11,11),(11100,11,12),(0x29412a,11,33),(0x6cc58,11,46),(0xc81a0,11,50),(5822,12,12),(0x340c13,12,52),(0x21d35,13,47),(0x3fa7c,13,53),(0x4e159,16,33),(0x47582,16,47),(0x7c630,17,53),(38955,17,55),(43288,18,33),(22829,18,44),(0xa6d81,18,55),(30502,19,45),(0x34eae,19,52),(0x5ed70,20,53),(37306,23,48),(0x22537,24,53),(0x34552,25,53),(0x43a3a,26,35),(0x2b93c,27,53),(25590,29,33),(86701,29,44),(0x7234c,29,45),(0x1d500,29,53),(7356,30,33),(0x3c622,30,48),(0x337f0,30,53),(0x45f56,31,33),(97088,31,48),(0x4ee01,32,48),(0x13093b,33,35),(0xd5212,33,36),(4810,33,40),(8261,33,51),(51593,33,53),(0x9df0d,33,55),(0x7ee8c,34,35),(0x1ac288,34,47),(0x244d2e,35,36),(0x4a635,35,52),(0xa6a02,35,55),(0x389bf,35,58),(24749,36,46),(0x2d28b,36,47),(0x171224,36,50),(13297,38,53),(6502,40,48),(44961,41,53),(0x1551d6,44,53),(0x66aae,44,55),(0xc5d78,45,46),(0x14a48f,45,47),(3207,45,50),(0x26fb90,45,55),(10044,46,46),(0x58e45,46,57),(0x3c249,47,52),(0x1997f7,47,55),(0xc1c8b,47,57),(0xbdd67,48,48),(0x1cff7,48,51),(0xc8135,48,54),(0x3240e,48,55),(0x3da17,48,58),(0x16f873,53,55),(0x134125,54,55),(0xf6a48,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(593,![10,3,6,-6,-27,-10,6,18,-1,-3,-17,40,5]),(1156,![8,-2,-5,13,17,5,-12,2,-26,-23,25,17,40]),(2391,![40,-7,1,4,-19,-13,-29,23,-7,-1,21,-19,-20]),(0x20ffe,![4,0,0,0,-4,-1,-1,4,-2,-2,1,2,-1]),(819,![40,3,0,-4,-38,-8,-13,39,-17,-20,6,20,-13]),(35,![39,-11,9,5,34,28,-31,-12,-2,9,-40,17,-11])]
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
theorem conclusion : AffineWireTree.Solves t18699 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18699

namespace W113Vega13.C00.N18702
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18702
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18702.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x204e4c3b8fcfe54da1f08,0x1001010101200,[.raw 2 0x1f7777f 21 0x13b020a3a3732372c02290a233021041d020d7811]⟩,⟨2,0x5533431f992c134e1c22,0x1001020101100,[.raw 2 0x1f7f75f 12 0x13b0201360224020b020408]⟩,⟨2,0x22bcd41a2e76a6629cea2,0x1000120101100,[.raw 2 0x1fdf75f 10 0x130020136020b020406]⟩,⟨2,0x1451fac99582abe62ce0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1310224040136020b04]⟩,⟨2,0x13f9f46fedf7b4636838e,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,0xf8c940970c299ce69a30,0x1000210100100,[.raw 2 0x1ff77df 17 0x13a02012801270a21181d0a1a46033c0d]⟩,⟨2,0x20d40169a182a08c6c60a,0x120100101100,[.raw 2 0x37df75f 8 0x13502012b020404]⟩,⟨2,0xa7e5b7a00200adf23a4c,0x1000110200100,[.raw 2 0x1fd7fdf 25 0x13a020f3332230621081d021c021906160210040d1e032315]⟩,⟨2,0x15f92ee4cad39b9a3376,0x10110200100,[.raw 2 0x3dd7fdf 18 0x136013501340224080139020b0203020008]⟩,⟨2,0x7b02bc346e37e7c5426,0x11012001011,[.raw 2 0x3d77f75 10 0x136020304012c020c04]⟩,⟨2,0x22a3a7cbc993af3da496,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135020404]⟩,⟨2,0x441292592125e61cefc0,0x111021000011,[.raw 2 0x357dff5 10 0x136020b040131022404]⟩,⟨2,0x26ea8caf6c1607772726,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1320224022306013302]⟩,⟨2,0x7fd34c2cc397f35606e2,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,0x500e11b43a7057ae7ace,0x112101010011,[.raw 2 0x35dddf5 22 0x12a01290128012701261421461d141a01af11013b02]⟩,⟨2,0x15dff0b166cd14a07b68,0x110121001011,[.raw 2 0x35ddf75 12 0x1360224020b020308013402]⟩,⟨2,0x610de5e965b52ca3bc42,0x1001010201101,[.raw 2 0x1f77f5d 18 0x13b0200040139013601350224020b02040c]⟩,⟨2,0x2cfedb9f6e304ef7b0dc,0x110101210011,[.raw 2 0x35dddf5 19 0x193501290a240a230a21021d0a191e0f013b02]⟩,⟨2,0x14fb98d18f45dae4dc,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13802012d020304]⟩,⟨2,0x1f986643a45330f9b09e,0x110200101100,[.raw 2 0x35ff75f 17 0x13502053b0a300221041d0219020d050d]⟩,⟨2,0x6be74bc189893f693054,0x1001211010011,[.raw 2 0x1f75df5 17 0x53b0a300221041d0219020d050d013502]⟩,⟨2,0xc2696d0f82d27b51738,0x110010200111,[.raw 2 0x35f7fd5 10 0x12d0222040138020304]⟩,⟨2,0xfa3dd8ca2be1de8f594,0x100101210101,[.raw 2 0x37ddddd 12 0x12c02000401370222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18702.length) := [(0x1b101921fb32a823f3d4,3,39),(0x896346b1143032691648,3,40),(0x92aca324a66240cde470,3,42),(0x2cc07709d7369981b4ac8,13,13),(0x22df259d870a3797f0904,13,14),(0x3f30cc8748a661f3613c,13,15),(0xea3d97744921dc01a4c,14,33),(0x60c981ca351ff3683ae4,14,45),(0x68a575abb81114596c0,15,15),(0x4e5dcc583f62227c96a8,15,26),(0x17dd760306383643a3928,15,33),(0x3cd9511e629c516b797c,16,18),(0x3204801e07edb71ba82a4,16,33),(0x2611a8779781f2a7f8ba,17,44),(0x76df45eb682a36991894,18,19),(0xe2c55a416989e4c14cbc,19,57),(0xae65d3bb90fec964db4,20,25),(0x2611a8779781f2a7f8ba,20,46),(0x2f662660245b49bcdac4,20,54),(0x45bfbacc7dc29e5f08c8,21,26),(0xecceee470b6a7435350,21,33),(0x19cf863a5a0c6adeaf74,22,26),(0x273d81ccf0d9374691c8,22,31),(0x1e107f394a53ad463a12e,22,48),(0x22b60cd22c3dd6ad2b994,23,25),(0x628c37857cdf52ff99e8,23,57),(0x3e354db997990b58a7a8,25,25),(0xc3f7e3c16db279691108,25,26),(0x3e82957223e040708660,25,29),(0x323311c5bbb22d52d7850,25,33),(0x720cdbbadb70cbc7d97c,26,26),(0x3b2f2f9811f82e4dba06,26,45),(0x18630dd72fd04e9b7c8e0,26,48),(0xc62a8961914343c19c58,29,29),(0xbb4ad2d09229397f035c,29,32),(0x2058e1a0297fa944cf16,29,40),(0x1dc8f97781a3cba7e9e,29,41),(0x193d471c056b683ba668a,29,51),(0x10c779523415e592e3106,29,54),(0x253a1ddfa00b9d72f649c,29,56),(0x5e28ae657971ca1bc9a2,30,46),(0x91029f9bb294042d0bd0,31,33),(0x2aea5c0c13386e6cd7250,32,33),(0x120b145935e57d1da18fc,33,33),(0x2c816dd73bc983522f5c,33,40),(0x48459e03d227786c21f4,33,42),(0x5a2b9185939aa98d0670,35,38),(0x1094474ece2ff72ac684,35,39),(0x13aaa8244bb13e08ace4,35,42),(0x80b0e0a673ab1e61517a,38,48),(0x33609b4fd9d3c763b72d,38,53),(0x2d29709411a860600782,38,58),(0x7c754e8a31e5f436f20a,38,59),(0x2ab24fc6453d6f3e47e0,39,46),(0xe132ed9e3bfc464c972,39,48),(0x35ed25d959120b3b3ea7,39,53),(0x13124befe845b41dff9a,39,54),(0x516a085cc2f70ebac6ae,39,57),(0x459baf0207720c37057e,40,53),(0xd3da7f79921a808584fd,41,53),(0x46460ea2ab79ec1560e5,41,54),(0x259acd5cf8feba8a3f2b,41,57),(0xca2795de8f2cd78a86c2,41,58),(0xdfd6231ae6b0ac2e0cf1,41,59),(0x38bc0f64b2251e43b724,42,46),(0x570ff9c5f49fac87b4f7,42,48),(0x66c54ce10f01cc82faa,42,53),(0x36e6f3acc0999dabd73,42,57),(0x95ab198e3c08ed900d1a,46,46)]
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
theorem conclusion : AffineWireTree.Solves t18702 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18702

namespace W113Vega13.C00.N18703
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18703
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18703.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x13329c3a49a1bb222a2da,0x1001010101120,[.raw 2 0x1f7775f 6 0x12f02013b02]⟩,⟨2,0x878a379a734b3d96be7a,0x1001010120100,[.raw 2 0x1f777df 8 0x13402013b020304]⟩,⟨2,0x8b9053f3ccfc907adfa6,0x1001010121100,[.raw 2 0x1f7775f 6 0x13102013b02]⟩,⟨2,0x902c64a601e42853b012,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1310224040136020b04]⟩,⟨2,0xd42a06c4bba2fa3ce1f0,0x1000210100100,[.raw 2 0x1ff77df 17 0x13a02012801270a21181d0a1a46033c0d]⟩,⟨2,0x56f3dea60963522187dc,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x6dcc5c882ad3f052c660,0x1000120101100,[.raw 2 0x1fdf75f 10 0x130020136020b020406]⟩,⟨2,0x4dfa602325e9679747a2,0x120100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,0x3bbeb6a11f28cd159570,0x1021010100100,[.raw 2 0x1f777df 12 0x1350134012b06013b020304]⟩,⟨2,0x22dd697918585e0a5940,0x111021000011,[.raw 2 0x357dff5 10 0x136020b040131022404]⟩,⟨2,0x6901cead1ad51ba9b7f2,0x110101020011,[.raw 2 0x35ddff5 6 0x13b02013102]⟩,⟨2,0x5cd9fb9b0c7d821624dc,0x110101021011,[.raw 2 0x35ddf75 8 0x13b020304013402]⟩,⟨2,0x4c46f394261338ced4f2,0x110121001011,[.raw 2 0x35ddf75 12 0x1360224020b020308013402]⟩,⟨2,0x3abfea87209a579d8e14,0x110101010021,[.raw 2 0x35dddfd 6 0x13b02012f02]⟩,⟨2,0x1c1bdddd200363635d3e,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13802012d020304]⟩,⟨2,0x267391317621b2424054,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,0x4b647aa0d85f90f29976,0x120100101100,[.raw 2 0x37df75f 8 0x13502012b020404]⟩,⟨2,0x56e5e970df0ca941a24a,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x103a8fc75bb0b2e8800e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x8ffdc7deed2789cd2e04,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩,⟨2,0x4195f973329ef8f57158,0x110010200111,[.raw 2 0x35f7fd5 10 0x12d0222040138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18703.length) := [(0x33d47d22be6278207b0a,3,39),(0x1183872719deb6067132,3,40),(0x180006755b9ab67ab1bb0,11,17),(0xcdd4759c42bcf69a8ee0,13,14),(0x91293f2d02c0d03fc568,13,18),(0x5bbe5ff0d44a871f3cd4,13,50),(0x78d3e92ca8a5347e6d98,14,16),(0x3695068bcddd39d508562,14,45),(0x5a6a3621abae409ed5e8,15,26),(0x2c863f4290c3efeacd38,15,33),(0x23d0ec052acb445a76dc,15,49),(0x85ad645548c5fc323ed8,16,33),(0x91af8bdc25706a767592,16,49),(0x354b5d1dd2929c3732bc,16,50),(0x32d0440873393cd91e0c,16,53),(0x31398c676bb7230a3ad0,17,25),(0x2cf19c87150ff4cd968,18,40),(0x7eb48b0a12f9e842074,18,41),(0x4639849310e8ee813b28,18,57),(0x47269e6aa161ae7a1692,19,57),(0x7b84e1b0e37b8ab86de4,20,35),(0xc95e58b64fa34982b14e,20,53),(0x17602b73da410ccc55112,21,48),(0x13264cfcba45644525d88,22,35),(0x1bfe3c0cc75db4461eba4,22,45),(0x14a9f9e0df63d0ab96e8,22,53),(0x4de9bcd6a875ceb80bf2,23,58),(0x358eb38252409a7b46ddc,24,35),(0x275e752d94daa99761de,24,46),(0x31c8775d52d0df2eabc8e,24,58),(0x141705da9d5e93c0b9518,25,52),(0x673bdc3257b5645fafbe,25,56),(0x662ff0b634af56eb0fefc,26,35),(0x4437816dda5542d6038,26,40),(0x44d5203d733d6f9130d8,26,45),(0x2f83d51d7fcb7601da7ce,26,48),(0x68aed5aef77a4f989a4c,26,49),(0x25e75c97b3110369d348c,27,35),(0x1f76eb00344dac3e1db12,27,58),(0x1308ce00504f6629a26ac,28,53),(0x170849eb2f14106a0c370,29,29),(0x21438a163f3a5204d5208,29,54),(0x4ed6d6ae38ee8eb0e75c,30,48),(0xac17d382a9e45205cb34,31,53),(0xe2559c627449f859822c,32,33),(0x11d2b4847ba3d5a22b818,32,59),(0x1cecbdce7f76cfab0c330,33,35),(0x46f788b4fd85946624c8,33,53),(0x98d01495246913c8e6d8,33,57),(0x33e882311c4b950b5ae24,33,58),(0x1a96490502a8c30661972,33,59),(0x34cd5363b8da8f740eec,35,38),(0x7cd15efce9fc41481dc8,35,42),(0x7519738a9e294d47bf02,38,48),(0x394234679bc2114c7125,38,58),(0x45e6fde766458d94e94,39,46),(0x20282276b5169d19e269,39,54),(0x60fda36fca02de0b5d2,40,46),(0x39c657872647a70b00a6,40,49),(0x1e5f02556d351b46653a,40,54),(0x1afaf510091df390bb9c,41,52),(0x400753876946604636bf,41,53),(0x1075690985b975c1cf7b,41,54),(0x2ab4adeb9d16641e7531,42,48),(0x1f9596b99a3d2b9e997e,42,53),(0x2a724a374bab89b16a9f,42,57),(0x19ad83d9934a354a9bf6,42,58),(0x2bdc372f19a67133defd,46,46),(0x25ae71f06e314ff2a55d3,50,59),(0x3752f63aa6ee96400d643,51,51),(0x1b2b45d8cfd6e94ee0653,54,54)]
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
theorem conclusion : AffineWireTree.Solves t18703 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18703

namespace W113Vega13.C00.N18704
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18704.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x19a993e6ea17c0a1ea37a,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1300204040136020b04]⟩,⟨2,0x20ab6a19c450a4ee6017e,0x120100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,0x35252e9a90101a889b18a,0x1000120101100,[.raw 2 0x1fdf75f 10 0x130020136020b020406]⟩,⟨2,0x269e03622e0ddd8d3ad3c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x5eeb4b6ad5fd7e97e0126,0x1001010120100,[.raw 2 0x1f777df 8 0x13402013a022404]⟩,⟨2,0x1265bf812b159b464aece,0x1021010100100,[.raw 2 0x1f777df 12 0x1350134012b06013a022404]⟩,⟨2,0x5fa43e4768949c26fe6,0x11021000011,[.raw 2 0x3d7dff5 10 0x136020130020b020406]⟩,⟨2,0x2f882f88ed53c3b80760,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,0x6ad67091359074d9144,0x1001020111100,[.raw 2 0x1f7f55f 10 0x1310201360224020b06]⟩,⟨2,0x125c88a97ebc336a8f920,0x120100101100,[.raw 2 0x37df75f 8 0x13502012b020404]⟩,⟨2,0xe0b9c1647a891700ef82,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,0xbae319123a2cad8129a4,0x21011000011,[.raw 2 0x3f75ff5 10 0x136020135020c020406]⟩,⟨2,0x1a715ca9bd15bdebddda4,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xd04aedf388a184fb5d64,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,0x27647949b07c3cd978c8e,0x110101021011,[.raw 2 0x35ddf75 8 0x13a022404013402]⟩,⟨2,0x1c892eb785000bd4b04b6,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩,⟨2,0x1d081e392f1771010439c,0x110121000011,[.raw 2 0x35ddff5 10 0x1360224020b06013102]⟩,⟨2,0x26be9549784fcc7a18cc,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x822bffa52714f6b64cd4,0x110010201111,[.raw 2 0x35f7f55 10 0x12d0222020306013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18704.length) := [(0x1b4fec8cbe22e214a364,0,41),(0x8416cd7af1184d7123e,3,40),(0x7e0ac48e5edfdd89d1f70,11,17),(0x3db50091841f3b2a257a0,12,33),(0x242bfe7399a1fa049b14c,13,18),(0xaf8bd44fa5c9c64a59b0,13,26),(0xaffd590161d00823ceac,13,33),(0x1dccd3e576ebf8e824f3a,13,49),(0x31856bb2d47fcca8be2fa,13,50),(0x7eec60f7acb2355490644,13,58),(0x14323b4fa4ab7da38123c,14,14),(0xf67c27160bc16471adee6,14,45),(0xb81c9016de4437264000,14,50),(0x35fd4beb578df4f6fa880,15,35),(0x1ea54c2ceb419d793dcea,15,46),(0x47f298038ad14cb3837c0,15,52),(0x2aed7656c6a34a33748,16,18),(0x2173606855635ef74f60c,16,50),(0x7db300cb71b8e6d5d6e50,16,58),(0x59b39e07d6a0eae99bf78,18,29),(0xce21938d4f42fb2c194e,18,58),(0x18e73ef537d91897a82e2,19,57),(0x12d528cc735cc10cad758,20,53),(0x65ce569aa60b293150d30,21,35),(0x27b8f4fc0899cc1ddaf68,21,48),(0x5b71c308eb8a8754f3350,23,35),(0x151301c1ec13ce7f4f95a,23,54),(0x3437dae359fc190c5fdd4,24,46),(0x5fc5effb7ec507e5493bc,25,44),(0x205ff598751a905316400,25,56),(0x14e3f75e99976a6fae78,26,26),(0x14d70568101d804755f78c,26,35),(0x21389c65aa96f909a1b4,26,40),(0xef0a27728293dd7850e42,26,48),(0x1e70251161906838f6e94,26,49),(0x58d165c86da392b0694c2,27,53),(0x6aa9828741b41a68427ca,28,53),(0xfe0468379ff1f598d9860,29,54),(0x574058fb620b75159b954,29,57),(0xe58d6960aa04f3b69646,30,46),(0x3cb5453c12555c4fbbcac,30,53),(0x5d0a32f6b2d699385424,31,53),(0x273569bfbb6cb89be197c,31,57),(0xb73c8278c943e034d5dac,33,34),(0xe665b8b5c4f71280394a4,33,35),(0x26798315f3e016f059bb18,33,36),(0x156440ce78be55d22ab740,33,53),(0x9a03acd0a7e23942d46ea,33,57),(0x9e33dc6de961faf3b400,35,41),(0x5a772149c338b9b8a874,35,42),(0x31bb75c0910b4e37b097,38,46),(0x269ed6c5789387282720a,38,48),(0x172455de9fe59932fd09,39,53),(0x30caa00f6a0809c2c41f,40,48),(0x12c75b70dd17f22a5c69,40,49),(0x909b5319ea7e761729,41,46),(0x2b30507be83482fc0308,41,48),(0x148b19e5ce3a6678eacc4,41,53),(0x4542e12e5385d2c0a1d2,41,54),(0x2522233911835eee9e03b,42,48),(0xb6f3a295ad8d2856d05b,42,57),(0x4d7df878526ef61461b8b,44,44),(0x7ecec9d158d600a8e7fc,44,46),(0x1430ae5d9d35c74577a891,45,50),(0x7a957818acfe65990e637,46,46),(0x22a50b72f67354bdf0c64,46,52),(0x67e0beec0a01aef8404f6,48,52),(0x1a48b52cf689b5b208fbb,51,51),(0x5e52587b209696a028ecf,54,54),(0x230b41f05a03e6c816fef,54,56),(0x10c4c239e597c8fc1982,55,55),(0x11e5b2e8f6f6d5510e74d,56,57),(0x8d59cc029196ebce9b850,58,58)]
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
theorem conclusion : AffineWireTree.Solves t18704 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18704

namespace W113Vega13.C00.N18708
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18708
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18708.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x174fa17d,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x134eea4,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x343d482,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4578387,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x5cb30fc,0x1001010100211,[.raw 2 0x1f777f5 8 0x12e020c04013802]⟩,⟨2,0x45a1f91,0x110101011200,[.raw 2 0x35ddd7f 8 0x13802012e020c04]⟩,⟨2,0x885e898,0x1001010120011,[.raw 2 0x1f777f5 8 0x135022204013802]⟩,⟨2,0x8cfa8b1,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18708.length) := [(0xbbfda,0,0),(0x177e4e,0,1),(0x177d8d,0,2),(0x177ed4,0,3),(0x177ad9,0,4),(0x17795f,0,5),(0x177b95,0,6),(0x177eec,0,7),(0x177d09,0,8),(0x177b7d,0,9),(0x1780bc,0,10),(0x177afe,0,11),(0x2897045c,0,12),(0x166ddb94,0,13),(0x190428fa,0,16),(0xfa5d4be4,0,34),(0xbc149,1,1),(0x177db1,1,2),(0x177f90,1,3),(0x1780e1,1,4),(0x177946,1,5),(0x177bde,1,6),(0x177f90,1,7),(0x177ac3,1,8),(0x17796b,1,9),(0x177a12,1,10),(0x177eb8,1,11),(0x178178,1,12),(0xbbdc1,2,2),(0x177df9,2,3),(0x177f90,2,4),(0x177f4f,2,5),(0x177c83,2,6),(0x177d23,2,7),(0x177b1a,2,8),(0x177a70,2,9),(0x177b7d,2,10),(0x177d22,2,11),(0x177cfb,2,12),(0xbbfaa,3,3),(0x177cad,3,4),(0x1779dd,3,5),(0x177b90,3,6),(0x177e6c,3,7),(0x177cd2,3,8),(0x177ae3,3,9),(0x177e97,3,10),(0xb8de4996,3,11),(0x177d74,3,12),(0x2246a8e8,3,19),(0x6e99722,3,24),(0x21087961,3,26),(0x2306e61e,3,34),(0x1e10509,3,40),(0xc6572,3,41),(0x1b43967b,3,52),(0x66f6463d,3,53),(0xbbfe2,4,4),(0x177a4d,4,5),(0x177cb4,4,6),(0x177cd7,4,7),(0x177cb1,4,8),(0x177c60,4,9),(0x177933,4,10),(0x178008,4,11),(0x178059,4,12),(0xbbf62,5,5),(0x177d3e,5,6),(0x17786a,5,7),(0x17805b,5,8),(0x177ff9,5,9),(0x177e72,5,10),(0x177d38,5,11),(0x177913,5,12),(0xbbf25,6,6),(0x177cfe,6,7),(0x177c9a,6,8),(0x177eac,6,9),(0x177b26,6,10),(0x177d7b,6,11),(0x177dbf,6,12),(0xbc114,7,7),(0x1779b3,7,8),(0x177b69,7,9),(0x177cf8,7,10),(0x177d07,7,11),(0x178176,7,12),(0xbbf80,8,8),(0x177db7,8,9),(0x177d13,8,10),(0x177ba8,8,11),(0x177959,8,12),(0xbc055,9,9),(0x177a17,9,10),(0x177d0c,9,11),(0x177c63,9,12),(0xbc2bf,10,10),(0x17781e,10,11),(0x177728,10,12),(0xbbffe,11,11),(0x2c04ecf1,11,12),(0x6928a6,11,13),(0x65fc4d,11,24),(0x3143a495,11,43),(0x464399b3,11,47),(0x3079138a,11,49),(0x37e06a9,11,54),(0xbc23f,12,12),(0x28760555,12,46),(0x5d68a9c9,12,48),(0x183dcedd,12,52),(0xfcb1d51,12,56),(0x86ddb188,13,35),(0x132c1daf,13,48),(0x19c81b40,13,50),(0x19f2651,13,55),(0x1895b1d1,14,48),(0x11089f4,15,35),(0x23dccfc2,15,48),(0x621295e,16,35),(0x497b6af,16,56),(0xf35d8c7,18,34),(0x3213e31,20,55),(0x53a5a6e,22,48),(0x113094de,22,55),(0x200cdab,24,35),(0x425fa8,25,55),(0x3e56fc0,26,48),(0x17cbf7c1,29,35),(0x119c0802,29,46),(0x28d67ab,32,56),(0x1a545ea7,33,54),(0x3a74a4,33,56),(0x20ec55c4,34,45),(0x1587f76a,34,54),(0x57c9b658,34,55),(0x1648f35f,34,56),(0xf6235e3b,35,48),(0x12bed0e9,35,50),(0x46b2845a,35,52),(0x1415f984,35,54),(0x24a18d48,35,55),(0xc1141a85,35,56),(0x3c8cf36b,36,49),(0x81f73b1,37,55),(0x8ae60e,40,55),(0xeb049a,41,55),(0x74c5c51,43,46),(0x490bf677,43,48),(0x6d56fd3,43,50),(0x2c2ae593,45,48),(0x1bd289b8,45,50),(0x204b9e1f,46,47),(0x23f783e6,47,48),(0xd7d63b0,47,52),(0x4969cd7e,48,48),(0x469a7498,48,49),(0x1e033417,50,50),(0x7f35c01,50,53),(0x7783af4,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xda05a,![26,34,12,29,-1,-40,-16,18,0,-26,23,-12,8]),(0x30e80,![13,-38,-23,0,-28,25,2,-16,18,16,29,-31,-40]),(0x8231f,![19,-15,-40,1,-12,1,19,32,-8,25,-34,3,19]),(0x23d8c0,![3,0,-1,0,-2,3,-4,3,-3,-2,4,4,1]),(0xe2c742,![1,-1,-1,0,1,3,-1,-3,2,-1,1,-4,-4]),(0x3d7ab44,![1,0,-3,0,2,0,0,1,1,2,-4,-1,0]),(0xb5736,![15,-12,-1,0,-19,3,-7,17,-15,-15,40,-11,-11]),(0xa6388,![6,0,-13,0,-4,-22,21,40,-27,11,-14,-5,37]),(0x2a4025f,![1,1,0,0,0,0,0,3,-3,-4,2,0,1]),(0x7dd89,![18,13,-20,0,1,-11,-11,23,-4,23,-28,14,40]),(0x77473,![11,-23,-37,0,7,40,7,1,-12,1,-10,-10,-10])]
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
theorem conclusion : AffineWireTree.Solves t18708 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18708

namespace W113Vega13.C00.N18709
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18709
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18709.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x10578d27,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0xfef0597,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13802012a012901280127012614214620141a01af11]⟩,⟨2,0x53fbfc7,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x6e65576,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1b725d0,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013802]⟩,⟨2,0x324b9cb,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x8c714f,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x85275fa,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩,⟨2,0x9f4cd5,0x1011010001211,[.raw 2 0x1d77f75 8 0x132020304012c02]⟩,⟨2,0xd40e4c,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18709.length) := [(27147,0,0),(54723,0,1),(55091,0,2),(55866,0,3),(55836,0,4),(56951,0,5),(57040,0,6),(55004,0,7),(56542,0,8),(56530,0,9),(54462,0,10),(57103,0,11),(54687,0,12),(0x2960882d,0,13),(0x759d713,0,16),(0x2752f179,0,29),(26743,1,1),(55164,1,2),(55897,1,3),(55742,1,4),(57296,1,5),(56706,1,6),(55366,1,7),(56326,1,8),(56420,1,9),(56335,1,10),(56362,1,11),(53513,1,12),(28202,2,2),(55909,2,3),(55878,2,4),(55864,2,5),(56524,2,6),(56356,2,7),(55314,2,8),(55282,2,9),(56807,2,10),(56324,2,11),(55111,2,12),(27938,3,3),(55874,3,4),(55897,3,5),(55857,3,6),(55878,3,7),(55865,3,8),(55883,3,9),(55843,3,10),(0xd9741b1c,3,11),(55875,3,12),(0x2d2baa43,3,13),(0x11710367,3,15),(0x14966e2e,3,23),(0x11a6bd1c,3,26),(0x2412b3a,3,31),(0x34ff21e2,3,53),(27909,4,4),(55818,4,5),(55978,4,6),(55800,4,7),(56048,4,8),(56088,4,9),(55797,4,10),(55658,4,11),(55719,4,12),(27438,5,5),(55550,5,6),(56288,5,7),(55790,5,8),(55870,5,9),(55349,5,10),(55058,5,11),(57469,5,12),(27252,6,6),(56196,6,7),(55398,6,8),(55330,6,9),(57017,6,10),(55250,6,11),(56545,6,12),(28067,7,7),(55204,7,8),(55282,7,9),(56361,7,10),(57158,7,11),(55561,7,12),(28415,8,8),(56680,8,9),(54959,8,10),(54914,8,11),(56131,8,12),(28233,9,9),(55089,9,10),(55166,9,11),(56293,9,12),(27651,10,10),(57533,10,11),(56396,10,12),(0xe7f8933,10,46),(0x219588a5,10,55),(27254,11,11),(56513,11,12),(0x896c6724,11,35),(0x1d0886b1,11,43),(0x133e4d84,11,47),(0x423241c2,11,49),(0x1ee155c1,11,50),(0x282e0a6d,11,56),(26894,12,12),(0x9a2c0839,12,45),(0x3d475f69,12,48),(0x4a8a3b51,12,49),(0x28ef1899,12,52),(0x46c69f1,13,46),(0x15196700,13,49),(0x7bf2916,13,50),(0xef0dd37,14,48),(0x362d09,14,55),(0x2d32088,15,45),(0x359acab,15,46),(0xa94363d,15,48),(0x45afa2,15,54),(0x88d006b,16,45),(0x1b957a,16,46),(0x2bc5e21,17,52),(0x9d889e5,21,55),(0x333a72e,22,48),(0xd780248,24,35),(0xcf13213,24,55),(0xa604da1,26,48),(0x20d30e84,26,56),(0x5358dd,27,55),(0x55fd701,28,55),(0x2ca2f504,29,35),(0x1040f330,29,46),(0x88c4c73,31,55),(0x151e28cc,32,52),(0x1d0fc24,32,54),(0x15370054,33,34),(0x3547e7,33,40),(0x174a9b88,33,54),(0x973d0b2,33,55),(0x1298ae3c,33,56),(0x11eab685,34,54),(0xac4f70fb,35,48),(0x2927c116,35,52),(0x2f6094de,35,53),(0x1d01dd48,35,54),(0x115d840e,36,54),(0x344db0,39,52),(0x1c1bd22,40,48),(0xd1e69,40,55),(0x2dc3ecee,45,50),(0x10f485fb,45,52),(0x4fe76ac,47,52),(0x339d503a,48,48),(0x3676bf22,48,49),(0x38fe420f,48,50),(0x3d5484c,49,53),(0xdbc82e8,50,50),(0xc213478,50,53),(0xb445f31,50,55),(0x18ff433f,50,56),(0xc2a443a,53,56),(0x1f80b906,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2e2b6,![3,25,14,0,-3,-15,1,-17,11,14,-40,20,28]),(0xd8afb66,![0,1,-1,0,0,-1,0,-1,2,3,-4,0,2]),(0x19203,![22,-8,-1,0,8,20,-40,-27,22,14,14,-12,-16]),(0x10414b,![40,34,8,0,-2,-29,-21,21,-12,-10,17,-35,36]),(0x5c450,![0,40,12,0,11,-10,-14,-9,-1,-12,-20,16,29]),(0x79228,![18,0,-21,0,7,15,-23,-37,40,33,-28,-18,-7]),(0x148b78,![21,4,-40,0,-20,11,11,21,-17,3,-17,-3,24])]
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
theorem conclusion : AffineWireTree.Solves t18709 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18709

namespace W113Vega13.C00.N18714
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18714
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18714.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x42baf20be488ab2b546,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13902053b0537142414230220021f021d041c0a031413]⟩,⟨2,0x52e99c509485db39b72,0x1002010100110,[.raw 2 0x1ff77d7 19 0x139020f3b05370a360220021f061d0a03140f]⟩,⟨2,0x2ec3d88b8cea8d38f14,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x2deafa08b5e6e5b125a,0x2000110101100,[.raw 2 0x3fd775f 8 0x13002013a020a04]⟩,⟨2,0x355e1fd9b9629b35f66,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x2c17e87deb92c8618ee,0x1001010210011,[.raw 2 0x1f77df5 12 0x13502220401360224022306]⟩,⟨2,0x43532430c847c1eda4,0x1001012010011,[.raw 2 0x1f77df5 10 0x1350201360224022306]⟩,⟨2,0x1a6968e1e146c2eb18a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x5c43b3c7a425d117ba,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x13a9a22f74dad209174,0x111001210011,[.raw 2 0x357ddf5 25 0x52e3c230620021e0e1d021c021a04160413060d2d15013002]⟩,⟨2,0x74dd4ee67bd9ad9496,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0xde5793c570076336b6,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18714.length) := [(0xb6454ebde12c4683afc,3,13),(0x2b16f14276aa18a60,3,31),(0x2556feb0ddcd1f37c26,3,38),(0x18f2d486d1ccb46e280,3,39),(0x11e6c3039c47ccf2264,3,40),(0x2bd3122728c1bde784e,13,43),(0x5c230af5f6d5cf12f2c,13,45),(0xa11acce68c8b149dfe4,13,58),(0x20ffb8c354a45b96528,14,58),(0x2d1505f4aad934eb114,15,35),(0x5ae462af8789e79c19a,15,45),(0x2d1505f4aad934eb114,15,48),(0x1f53a906748f659dce8,15,58),(0x204ebeabe0ca17054a6,16,45),(0x35bfc96587a17a566f4,16,46),(0xb1fd6f184e21c3a85f6,16,50),(0x65c3c19193556c951ec,16,54),(0x52821dd13d096cc91b4,16,58),(0x143534eacb8cfb5e238,18,36),(0x13c3c231483f9ae645a,19,46),(0x2db0d6361e043ff180,21,45),(0xae67fd9af057e683bc,21,52),(0x2f4b9345eb736174590,22,33),(0x45e431fa4359f4fed84,22,36),(0xac43e4a71273eb1e0e4,22,45),(0x2daf7c614579023045a,22,52),(0x9d24739d6de3bc68980,22,59),(0x10ec80e0dcb8d2ca1cc,25,33),(0x3e93115d66b7bcea4d2,25,45),(0x92cef8cdb2c85cefc18,25,46),(0xa964dc916faf690350c,25,50),(0x81e30842f6f0837a5f6,25,54),(0x1c17a4e76bea33b2590,25,55),(0x693d3450d32677c1db2,25,58),(0x3fd698f3f9b6168dcfc,26,33),(0x275528d6526d8ba8324,26,35),(0xfb5c1c9f7e099c15e36,26,48),(0xe51e57b560a39721d2a,26,58),(0x5260e20bc6e4b0083c0,27,35),(0x2d9e68baed96f32a96,27,48),(0x44c038f4e062535d360,28,29),(0x7a432597b289dbac296,28,59),(0x2a4ad90da7b7c48208,29,29),(0x1021fc7100085f105156,29,54),(0x599f03928f2a37cf132,30,54),(0x65bc137f0181261524,30,59),(0x6b378de1aa7b51c720c,32,44),(0x3db8868adc1fd1903ec,32,45),(0x2d51b8c211684f7a414,32,46),(0xba0b7722c43cfce7bfa,32,55),(0x1c25bce1571bb70e5e2,32,59),(0x37eb9999472476c514c,33,35),(0x9aa3f7a779b87019c0,33,48),(0x2e183612e7246e06974,33,56),(0x47615be461a56c01822,33,57),(0x4ef78420f5bf3b242d0,34,46),(0x51e9f2e72c08aeff58a,35,38),(0x126d83364832b2913c4,35,40),(0x270dc0988d4cf19c6c,35,42),(0x8b59b00399a50155f22,36,54),(0x22af5fa1858a89904f7,38,48),(0x30e14d4e455aa57d35,39,48),(0x4fd43a914321e737b4,39,53),(0x3387249ca25f23419b,39,58),(0x76b1070a8516511a6,40,45),(0x408b2ec234afae848b,40,55),(0x9058fb92c7985961f3,40,59),(0xd2ac1b6818853858c3,41,59),(0x867b5bf514368030ea,42,48),(0x6b30ff7102bc9865b,42,59),(0x36807f406b1b78092ac,43,59),(0x737612dad146d774407,44,55),(0x6827b72e7a685a65d03,45,45),(0x4a7f97f22cdf2239855,45,55),(0x1f237924be167bd5928,53,54),(0x13c1463ee715cb13633,55,55),(0x21445eb51cdbb2ea7d0,55,59),(0xa4f42f8c746dda0c7fd,57,57)]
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
theorem conclusion : AffineWireTree.Solves t18714 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18714

namespace W113Vega13.C00.N18715
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18715
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18715.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xacc2c5078cb6e9c,0x1001010111200,[.raw 2 0x1f7757f 8 0x13102013b020004]⟩,⟨2,0x1bd6580ead9f9e0,0x1001010110200,[.raw 2 0x1f775ff 10 0x13402013b0203020006]⟩,⟨2,0xd3e868d6b72efc4,0x2000110101100,[.raw 2 0x3fd775f 8 0x13002013a020a04]⟩,⟨2,0x13a8b2285fd89574,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x1a8751e591f7120a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0xf22f12d3d0afb34,0x1001010110021,[.raw 2 0x1f775fd 10 0x135022204013b020304]⟩,⟨2,0x1852fc47785868,0x1001010111021,[.raw 2 0x1f7757d 10 0x1350222020306013b02]⟩,⟨2,0x7a3df5def7858ee,0x110101000120,[.raw 2 0x35ddfdf 10 0x13b0201350222020306]⟩,⟨2,0xfc388cb63aa749a,0x110101001120,[.raw 2 0x35ddf5f 10 0x13b0203040135022204]⟩,⟨2,0x8b63c1a35a47eb4,0x2111001010011,[.raw 2 0x357ddf5 8 0x13a020a04013002]⟩,⟨2,0x1c17e913db2541a,0x110101000211,[.raw 2 0x35ddff5 8 0x13b020004013102]⟩,⟨2,0x7eb66963eb8cf32,0x2001010100110,[.raw 2 0x3f777d7 8 0x139020137020304]⟩,⟨2,0x99d9db630fc9f38,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x75fddad0d0e8dd4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18715.length) := [(0x5fa968eb550db8,0,15),(0x88421f05d9beeb0,0,16),(0x7cc60e0303f871c,3,15),(0x1ebfb00d733ad5a4,3,16),(0x5442d027cee3d250,3,22),(0x618b767daaec1c0c,3,31),(0x286b75653a30afb8,3,33),(0xbbfde9db0d0743e,3,38),(0x76bd49d4b573e85a,3,56),(0x8108b44ba2d08514,13,35),(0xd1464282e394460,13,50),(0x61914197605397c,13,54),(0x2e956c3c9c8fb52,13,56),(0x1ab10e2ca623053a,13,58),(0x620ae7c5f7758f98,15,35),(0x3669dd05958c5e2,15,48),(0xe22694001b3f77e,15,50),(0x9f406838407c662,15,54),(0x175654dbe3acee06,15,55),(0x22e879ba7c95839e,15,58),(0x95e6655263fa058,16,33),(0x1a58dd9cb28d4bfa,16,45),(0x3336b624dfddde06,16,48),(0x30dad093dc008286,16,54),(0x29b7a6028f0f654,16,58),(0x2176472aa25c4710,20,46),(0x53ce7cca60c606c,22,33),(0x5aa8f83faecbfe,22,45),(0x2487ffa691294364,24,34),(0xbbff358e3cef180,24,52),(0xc66886cd5542d00,24,55),(0x95124bdb44b8674,24,58),(0x1de96506047e4106,25,54),(0x57f0a3cb5231088,25,55),(0x11fa7c7e458ff3d0,25,58),(0x14a246496abb2460,26,34),(0x7af84b834f1112c8,26,35),(0x15e15584b434609a,26,50),(0x18d333c207b4f878,26,55),(0xaeb29008852c676,26,58),(0xa3cd54a9b938dd2,27,48),(0x111e4922799e0644,28,29),(0x8fb2637c90a171c,29,29),(0x9b55a4e35aaf7b8,29,32),(0xa5d7c7f7afb7b00,29,46),(0x47b650d7ba381b08,29,54),(0x3f87cf01435689e,30,48),(0x2eb523be26035de0,31,35),(0x616cd7b8ec31286,31,50),(0x15e5d8285098f322,31,55),(0x161539382dd6d16a,31,56),(0x3c9498afd147630,33,33),(0x60d0304b463e063c,33,34),(0x179fc3f16b290d10,33,55),(0xbdf1a52f64752892,34,52),(0x674935bb66214d0,35,38),(0x1df04a4bdf2308c,35,40),(0x1b45e93617cddf52,35,41),(0x75f1e15cb07d4262,36,54),(0x4b7a7037a0c0435,38,48),(0x45c3a5634061c,40,40),(0x23a84d461e6a2c5,40,43),(0x1363da2c9d6c98d,40,46),(0x185611ae592e447,40,49),(0x655e98621f8b6d,40,52),(0x564ecce68a2386,41,46),(0x27cb1ab91771e6d,41,48),(0x30d5da536bf06276,43,45),(0x1fe08bc48161393e,45,45),(0x3356e61d18d77f7b,45,50),(0x39f688b76e75792d,47,58),(0x756d40a6cf56acf4,49,49),(0x27b405bddc68e743,50,50),(0x15e959a7cb1f318e,51,58),(0x7b2e2ed3390ad72,53,56),(0x153486d41f37120c,53,58),(0x7b2e2ed3390ad72,56,56),(0x16de10a0481d2697,58,58)]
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
theorem conclusion : AffineWireTree.Solves t18715 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18715

namespace W113Vega13.C00.N18717
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18717
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18717.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6193ad2b454fa232e,0x1001010110200,[.raw 2 0x1f775ff 10 0x13402013b0203020006]⟩,⟨2,0x1e4f87caa16e0789e8,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0xb35bf7fe2ba37574e,0x110101000120,[.raw 2 0x35ddfdf 10 0x13b0201350222020306]⟩,⟨2,0xc27e6b2a0872a9d04,0x110101001120,[.raw 2 0x35ddf5f 10 0x13b0203040135022204]⟩,⟨2,0xa79e038a2c87e1672,0x1001010110021,[.raw 2 0x1f775fd 10 0x135022204013b020304]⟩,⟨2,0x21470db4bccbaf5cc,0x1001010110201,[.raw 2 0x1f775fd 12 0x1370131012e06013b020304]⟩,⟨2,0xb016e5538bcad8e40,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0xa7b62b05d2fb375e4,0x2001010100110,[.raw 2 0x3f777d7 8 0x139020137020304]⟩,⟨2,0x2c0cbd889dda5f58e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x142ce5e9d9a706d0a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1b9903b260a1fa41c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x4df44bcdf59e51c38,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18717.length) := [(0x1072bfec30d4c03940,0,13),(0x1911e080b7f10bb00,3,13),(0x6f1deabba0223d540,3,14),(0x18ed38a76483e0d8,3,15),(0x1b9609e50480b5e97c,3,22),(0x62d0563bbef37fdac4,3,31),(0x28dfed9b952d9c13d8,3,33),(0x6c0bb3cce425953ce,3,38),(0x1bbeeadfb7f00658e,3,56),(0x4fd3faeefa94b28f80,13,35),(0x4ee498f453234246e,13,48),(0x1d6af7c66196ee7062,13,50),(0x42fa17fd03a1fd92,13,55),(0x80d8b9f6371c7dc82,13,56),(0x2530deb901edecf248,14,48),(0x4b1f564fd2c3f50eb4,15,35),(0xc2b62bc62f81cfe42,15,48),(0x11514c1f91d602bc42,15,50),(0x501082fd7ee74f3ca,15,54),(0x110d3dc969cc6989de,15,55),(0x4089be877e8290874,16,45),(0x2b30808aae2d99f2e,16,46),(0x21c903aa57706e4c58,16,48),(0x1b57c133a0b1f61602,16,54),(0x4324aad9683695864,16,56),(0x20c988500b854c944,18,29),(0x4a404ecd2109cac,18,40),(0xc50e1162a13ac36e,18,56),(0x53c935a26173679fc,19,52),(0x326b25b38b4baa6d68,24,35),(0x3c4f7b8b8e542856c,24,52),(0x1d211e4bf5d4e97646,24,55),(0xcb12300064627872e,25,56),(0x439f9ae94fb351c38,26,34),(0x4fe0002b997ebfd024,26,35),(0xf4f5dca69394df016,26,49),(0x147b9ca9481f0592da,26,50),(0x1ebca618a7ad7e1eec,26,55),(0x15f205ae741c3a17da,26,56),(0xdc24d3cc310abd37c,28,29),(0x848349f5adbbe393c,29,29),(0x4649dd8a700438464,29,32),(0x12a0528369093d6026,29,46),(0x156e98710687c8d35c,29,52),(0x36901768030a781e34,29,54),(0x49c01f69063b959d8,31,35),(0x1fe1bb5bc7540648d2,31,55),(0x1d2aefe9185b69c41a,31,56),(0x71746d1f84a2fbb60,33,33),(0xad77d880e809e4cc88,33,34),(0x1237ccf79131be18f8,33,50),(0x2daea731469fe1cae,33,56),(0x14538f6b36d37b573e,33,59),(0x3311e861b34710deb4,34,46),(0xd7f4f48e948c7421f8,34,52),(0x6db6aad640c26eb4b6,34,54),(0x94f038ca1b09718fe,35,40),(0xf95e504576017308e,35,41),(0x40462205a08f03b168,36,54),(0x3641d2f109205704d,38,48),(0x2628ed58ed30de712,40,48),(0x1cc5fbd3c9ed9dfdf,40,54),(0xfe9e6155d933f338,40,55),(0x475d2bcf2121e68b,41,55),(0x329a29da0fd4644259,43,45),(0x14217e555e9d187919,43,58),(0x13ef84605bb76e154f,44,55),(0x2a06ffefe481174a9,45,45),(0x1a474e6d0c7ae64535,45,48),(0xfbbafb8b24247158f,45,50),(0x24dfb7d567d7681282,45,59),(0x48af964b1f78e305e1,46,58),(0x221002f106c9936444,47,56),(0x2e6e70a090537306f4,48,58),(0x317c24cde0e458290f,49,49),(0xd374ecea6bb8dce94,51,51),(0x72ca042c0783d4dda,51,54),(0x142c6781fc0cfd4049,54,58),(0x153d1cce1766db74f9,56,56),(0x4644e1b54911b3b83,58,58)]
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
theorem conclusion : AffineWireTree.Solves t18717 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18717

namespace W113Vega13.C00.N18718
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18718
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18718.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xd373a6c346bdb0,0x1002010100110,[.raw 2 0x1ff77d7 19 0x139020f3b05370a360220021f061d0a03140f]⟩,⟨2,0x10c7f8921a22c28,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13902053b0537142414230220021f021d041c0a031413]⟩,⟨2,0x1bc649b7cd63a4,0x110120101100,[.raw 2 0x35df75f 8 0x13a020b04013502]⟩,⟨2,0x9c2abcb7da4766,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0xea142352212ce4,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x1de697da70ee26,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x117a089c513528,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2626cfdc485f02,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x4a39dfd2dbc15c,0x1001010210011,[.raw 2 0x1f77df5 12 0x13502220401360224022306]⟩,⟨2,0x4b30aeced1d1e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18718.length) := [(0x51252e49743e6e,3,38),(0x2b429523a26854,13,33),(0x1d51c44e63a926,13,45),(0x117a83e1c11e66a,13,53),(0xb3a6156741f632,13,56),(0x2cf2f7b68a98e4c,14,35),(0x823e4c144f973e,14,48),(0x7aa887a0dfc820,14,53),(0x2856ac08692020,15,45),(0x3516a1b820a120,15,55),(0xc527a3740f110c,16,33),(0x1b3b04efac51a6c,16,50),(0x7ade4baf9cb112,16,53),(0x51cd9a1a77916e,16,54),(0x137bed0a1079b62,16,56),(0x11611bd8de39c2,16,59),(0xb9e6d798bb8c24,18,55),(0x21ffef7301b6fa,21,48),(0x2eecf79126a51c,21,55),(0xb1c9efe968092a,22,45),(0x43e06fd53ec1eec,24,35),(0x441e942cc240c0,25,33),(0x7169a76c5ac208,25,45),(0xa6c93f447c8c8,25,52),(0x10cc0229feadbe,25,55),(0xf011ae18f08d80,26,33),(0x833f0f405adf22,26,48),(0xc3500d241db09c,26,55),(0x2e4c6af869f14e0,27,35),(0x9e911d9349c6a,28,58),(0x21a952fb05348c8,28,59),(0x10f733da0379820,29,29),(0x2f9895be60274c6,29,54),(0x61d0220795d6a6,29,59),(0x178fa9ed8aa981c,30,54),(0x466dd5c28ed400,31,45),(0x2ec66bd8fcd288,31,59),(0x320f8ff52f5cb4,32,32),(0x1217c9c5204df98,32,35),(0x24775604a36376,32,44),(0x103f044f3675bd8,32,45),(0x1f979b21a2170,32,48),(0x22139f1ccddd8b0,32,55),(0xa983dc539fb9f8,33,35),(0x231c343a387db0,33,45),(0x1ea2b1a7b4c792e,33,48),(0x256dabe72435a8,33,52),(0x1079dff199e1e84,33,53),(0x36d73cd0a22978,33,56),(0x1db288c28aca760,33,57),(0x1383330e4a0b0e6,34,46),(0x48f7c3fa605522,35,38),(0x38b3c8f6a5fd50,35,40),(0xc271d14e57470,35,42),(0x79ced453935c5e,35,44),(0x4a25858e517b640,35,52),(0x462921275af2690,36,46),(0x64ed860666f6370,36,52),(0x90b036eff672250,36,54),(0x27f758cb4ec764,38,48),(0x99af4e1cba4ed,39,59),(0xc776ac2205737,40,54),(0x49744b807ff1a,40,55),(0x1f5086bcc06b2a,40,59),(0x17d3e571cc568a,41,48),(0x2d4cd355a5eb4,41,59),(0xa8a1e82334ef0,42,48),(0x1674a261427153,42,59),(0x12e361a0558b7f2,43,59),(0x10c09afa716a022,44,48),(0xcaff77c1283490,45,45),(0x3869131b6f610e1,45,55),(0x85a84ef0122029,47,52),(0x54e1ad7b8f855cc,47,53),(0x32734cb907a63cb,47,56),(0x7363760862df40,48,52),(0x30e0d083be50761,50,53),(0x8e42bdc22b5ef7,51,54),(0x7d02b2e203ec46,53,56),(0xcea470a1c63ba5,53,57),(0x3a2f5f131425e8c,57,57),(0x3abe089193ebf7,58,58)]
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
theorem conclusion : AffineWireTree.Solves t18718 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18718

namespace W113Vega13.C00.N18719
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18719
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18719.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5b25cc962b47379eb12,0x1002010101110,[.raw 2 0x1ff7757 25 0x12f02033901380137013602340230012e012b0223021d0415]⟩,⟨2,0x6813e0838e4c03caf18,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013902]⟩,⟨2,0x911294d635fc9b13c1e,0x1001010101210,[.raw 2 0x1f77777 10 0x12f0201390132012c06]⟩,⟨2,0x1cabaaa41f607dae60a8,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x58c6d6da698fa5e1a38,0x1001010120100,[.raw 2 0x1f777df 8 0x134020139020104]⟩,⟨2,0x543bdeb604f23c17cec,0x110101010201,[.raw 2 0x35dddfd 10 0x1390132012c06012f02]⟩,⟨2,0x4bd3c7a516b0203f9b2,0x112101010001,[.raw 2 0x35dddfd 25 0x33901380137013602340230012e012b0223021d0415012f02]⟩,⟨2,0x7ea842802809d469106,0x110101011002,[.raw 2 0x35ddd7f 8 0x13902012e020c04]⟩,⟨2,0xe6a88260c0eb911ff6e,0x1001010100112,[.raw 2 0x1f777d7 8 0x12e020c04013902]⟩,⟨2,0xdd6ca151995826cad1c,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x8100919d63ce4287d70,0x110102101100,[.raw 2 0x35df75f 10 0x1360224022306013502]⟩,⟨2,0x9bc7d6fd19fe0bb2982,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020139012f012c06]⟩,⟨2,0x1c6500bb990bb023ee0,0x1011010201011,[.raw 2 0x1d77f75 12 0x139012f012b022208012c02]⟩,⟨2,0x289c04020151078a554,0x1001010210011,[.raw 2 0x1f77df5 12 0x13502220401360224022306]⟩,⟨2,0x9e7db09816c5a65830,0x1010101112,[.raw 2 0x3f77757 10 0x139012f012e06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18719.length) := [(0x987003525e2d539a938,13,48),(0x256d685095b0b03d81ae,13,53),(0x4893f548a1431032500,13,55),(0x80f53b7a28a0e774e96,13,56),(0x6d8b0b580a2d1ffa80,14,25),(0x2e9fc32d18cfdf8259c,14,45),(0x1ad338f8b11c1aa98484,14,53),(0x82e3abadd9efb43bf90,14,55),(0x5d085419116c9e38b4,15,33),(0x19a4edb9971fc0430cb0,15,35),(0x11c0ca163580f1f5b766,15,45),(0xb33510f7e5d9391f420,16,33),(0x2ebd40f9ca716ac3c234,16,50),(0x1aafe83aff4b5b286c1e,16,53),(0x177319b0005074fd1e7a,16,54),(0x20f4427a261429a65b32,16,56),(0x9ea1e4510c9b4eeba98,16,57),(0xd8d1ad73d5285a00c70,17,35),(0x124154ab7f296ed1000,18,34),(0x26fcc740c24ed26b1d8,19,19),(0x1596b86396f9a4f2218,19,44),(0x2142795de7919aaf7e2e,19,52),(0x6177f221e5c50e0bc9c,20,46),(0x62b8f7947863a16f4a8,21,44),(0x112ebf70d987a67f2f66,21,46),(0x3ab80414e73432ce56e,22,48),(0xe872cf0154fc5a0e272,22,55),(0x10afa81682b9ae55f6e,22,56),(0x2e49f6a9c686e6b95f4,24,35),(0xe0ce748c01ab642a366,24,47),(0x1ab1d8141ede9921222c,25,50),(0xd5b2d0d014eaad05088,25,52),(0x6445a3f26c8ce7def14,25,56),(0x433cf42467d97bf648,26,26),(0x18a5a20623e1afc257c,26,33),(0x2ad718130c80cd1eace4,26,35),(0x136ece35e01b5c162e4c,26,48),(0x23cc606c0b9b1f9891e4,26,56),(0x43bd9262470f8f4d4f8c,27,35),(0x51bbfa4b1ffb4c66962,27,48),(0x24ea5372fc2e09a61320,29,29),(0x114e2bb5e68d8efb650,29,39),(0x10e9850acee8ce25e4e0,29,46),(0x27f9061107e3111c8caa,29,51),(0x16bcd2ce01f3a6c9c9ca,29,54),(0x796845101615f1e5f16,30,50),(0x4e0b5167860005fa13e,30,52),(0xc0a83d236f42976f884,30,54),(0xa399cc8365a44362b26,31,50),(0x3582ab0f0e7318e217e,31,52),(0x4941673aa808f269c10,32,44),(0x97c381af068fca4242c,32,46),(0xd10765a90738a401224,33,33),(0x37134f69e344e31d7450,33,35),(0x1e6d95ff27cbfc2cfafe,33,44),(0x6d28efa4fc5f5ad0c6,33,45),(0x2f481e6bf583a4875e6e,33,48),(0x160b4438248c3fea376e,33,55),(0x968e96e239936646012,35,38),(0x8b69ded11f76655f23c,35,40),(0xcb94d0e476c1ffc3d5a,35,42),(0xa97b41a331be86cd6a6,38,48),(0x15435662abbe8246efd,38,56),(0x156da3927ea4166db38,39,48),(0x145845e996224662e06,39,54),(0xe9d6d1635e75bb16a0,39,56),(0x49dfa2df9ecce0a4c7,39,57),(0x3a9b07bb535fdecca9,40,56),(0x72a2d706119b75e00a5,40,57),(0x5eeb60d9e92e70d11d7,41,48),(0x2797ac040272e28ab83,41,54),(0x26a11d394538d77545e,42,48),(0x3c35d2c6a834b988cb,42,52),(0x159cf6e06b4fea1b3765,44,44),(0x2ba80137e2b36fe52303,45,50),(0xf3abdd54be6ca31d786,45,55),(0x20930c3aca015c3ad6e5,46,52)]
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
theorem conclusion : AffineWireTree.Solves t18719 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18719

namespace W113Vega13.C00.N18720
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18720
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18720.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1a8899dc4c16fc63610f2,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020138020b04]⟩,⟨2,0x662903fe00a7c75b0338,0x1001010121100,[.raw 2 0x1f7775f 8 0x131020138020b04]⟩,⟨2,0x11dba2b6956091f3797a4,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0xe3b04f3ac69d9b36f6e4,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x7d50d8f7e7ad43ceceea,0x1001010120100,[.raw 2 0x1f777df 10 0x134020138020b020306]⟩,⟨2,0xd58597100e16a95451ee,0x110101010021,[.raw 2 0x35dddfd 8 0x138020b04012f02]⟩,⟨2,0x52cb43e9cd9a626efd48,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x592fd9204ad955a01eb2,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩,⟨2,0x42bc7c7a3c7532491960,0x10102101100,[.raw 2 0x3ddf75f 14 0x138013601300223080135020b04]⟩,⟨2,0x42fbdbabf1071516a8ec,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18720.length) := [(0x212e2df85320ad36ec28,0,15),(0x17c511bfa02ef8944e38,3,39),(0x1fe0e051d505fbd273344,11,26),(0x1d20f1483a1fee02acf0,11,38),(0xb1fba5b9f789b2afade8,13,14),(0x22af7780f43c70826ec8,13,18),(0x626ec17af7cf9ef189d0,13,26),(0x1c835041880c6bb50f348,13,48),(0x1598772c34b0de198ed40,13,49),(0x185ad0d9a98f283e884b6,13,53),(0x7748e06ffbde726f1672,13,55),(0x536a56274a24fd0bd3cc,14,16),(0x3439fdede0471a259be4,14,35),(0x1868a66681fd102d9f20,14,45),(0xa1a3eee6317ffe6f7b0,15,26),(0xb52336385f960b4af338,15,45),(0x95250ed25ed1ac6a1756,16,50),(0xc2e96429f7da66ce3a06,16,54),(0x1ad7c51bb11f61f7dc260,17,36),(0x926d432bd28866f5a94,18,25),(0x3a7d420bb7778ea29014,18,34),(0x1c790ab5869e81818c8d4,18,35),(0x4094b82dced1b02f950,18,40),(0x16a0d3aa7f53d4ffdd84c,18,47),(0x9463be6ac257cde3a9d2,18,51),(0x446f01295ebc7efca270,18,52),(0xc3e9cec3aeef1132be6,19,47),(0x4e8b7f2bb864414d591c,20,35),(0x152dc36d5787b779fd42,20,46),(0xe7f565d820a7ee6f9488,21,48),(0x401ab70897ec5aa7db790,22,35),(0x23a397c4be79e6dbaa564,22,48),(0x1cfeacbb0414fdcdf2910,24,34),(0x16f4a5832c66cdd65bac,25,55),(0xaa5cd0478125aeae9fa4c,26,35),(0x40a93fd58cb2654aee096,26,48),(0x2137c44acf5f875195b4,26,55),(0x4b14212546b41935f65d8,27,35),(0x12ee6703a64ac458bcf74,27,48),(0x2c6092d4d4151ec444bb8,29,29),(0x975bbc31e76779c54262,29,46),(0x8c8bc7e98318a48e8eec,29,52),(0x110dffeee474fe971d72,29,56),(0x9d719c868055f20440c0,30,54),(0xe79d129930561a23252c,31,35),(0xc531606b008b26179ed0,31,47),(0x16ecff32851028849f494,31,49),(0x6ce1e34795e1a332082c,31,54),(0x115f0315cd8348682b444,33,33),(0x4fd3c322e63978d611fbc,33,35),(0x31b61d9b81cb65ba4462,33,44),(0x4366e5c243ef35817fce2,33,48),(0x26b1122ca0d20e2228b40,33,55),(0x6ffd9fc76e9a452d06f0,35,38),(0x8640e9dfe00be1d2e63c,35,39),(0x32c18921a9a8ba47e546,35,40),(0x9e4293d0d379978ab58,35,42),(0x1d10e67f456cdcb3a566,36,52),(0x19b820bfc1ee62afb189,38,46),(0x6d3766a4bc739efcee78,38,48),(0x5806ecba07e93388188,39,46),(0x1726dc2e750213ec2b81,39,48),(0xd9abd0ad0d59d853fc,40,40),(0x3bf0477dcaa145f1e7e,40,49),(0x26a2224da03afa71bc7,40,50),(0xbd9c3137d0cc27b18c5,40,52),(0x685fbe1e42e283329a8,40,54),(0x66e3e3a2bc62dc35e28,41,48),(0x49afa2580ea10c2f51a,41,50),(0x23605ad192e592eb3188,41,54),(0x182e9fd4c5bcd26a25ac9,44,44),(0x176dfd0f6d6d062fa23b3,44,52),(0x24900c918ae55cb5049a,44,56),(0x4cf85655e9a17ba92b4c5,45,50),(0x1ee51c10356dff4c0073e,46,56),(0x796faaba779dd69bb47a,47,47),(0x18982cd4df0d961ab00f5,50,56),(0xb24135da7801f0e718a5,52,55),(0x196bec7dc11b39b9b3b55,52,56),(0x24b9bd5f49a42667898b6,54,56)]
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
theorem conclusion : AffineWireTree.Solves t18720 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18720

namespace W113Vega13.C00.N18722
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18722
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18722.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x675c9,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,33065,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,72536,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,93595,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩,⟨2,0x276c3,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x2dfa3,0x1001010110200,[.raw 2 0x1f775ff 8 0x134020137020104]⟩,⟨2,2954,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩,⟨2,24682,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18722.length) := [(3805,0,0),(7819,0,1),(9258,0,2),(7819,0,3),(8997,0,4),(7870,0,5),(8474,0,6),(9241,0,7),(7865,0,8),(8217,0,9),(8841,0,10),(9094,0,11),(9473,0,12),(4611,1,1),(8615,1,2),(8530,1,3),(8676,1,4),(9013,1,5),(8965,1,6),(8110,1,7),(9054,1,8),(7888,1,9),(8342,1,10),(8111,1,11),(7850,1,12),(0x21e23,1,55),(3939,2,2),(9272,2,3),(8473,2,4),(9023,2,5),(8576,2,6),(7675,2,7),(9056,2,8),(9041,2,9),(7883,2,10),(8114,2,11),(8249,2,12),(3904,3,3),(8769,3,4),(8141,3,5),(8420,3,6),(8961,3,7),(8153,3,8),(7922,3,9),(8911,3,10),(0x4dabb,3,11),(8671,3,12),(0x2edf1,3,16),(0x2aca1,3,18),(0x5b63b,3,19),(15571,3,22),(0xda104,3,34),(3142,3,42),(0x14bdcf,3,43),(0x293ec,3,46),(0x264d12,3,54),(0x58961,3,55),(3857,4,4),(8116,4,5),(9195,4,6),(8916,4,7),(8055,4,8),(8052,4,9),(8668,4,10),(8707,4,11),(9062,4,12),(0x35f6fb,4,35),(3970,5,5),(9480,5,6),(9173,5,7),(7905,5,8),(7217,5,9),(8873,5,10),(9074,5,11),(9225,5,12),(3870,6,6),(7285,6,7),(9511,6,8),(9209,6,9),(7757,6,10),(7878,6,11),(7145,6,12),(3963,7,7),(9194,7,8),(9980,7,9),(8330,7,10),(8109,7,11),(7706,7,12),(0x6784a,7,35),(3942,8,8),(7186,8,9),(8882,8,10),(9079,8,11),(9254,8,12),(3878,9,9),(9244,9,10),(9439,9,11),(10080,9,12),(4354,10,10),(8261,10,11),(8130,10,12),(0x7ad08,10,55),(3744,11,11),(7441,11,12),(0xe8193,11,48),(0x1c782,11,54),(3574,12,12),(56208,12,45),(0x23f7a3,12,46),(0x1ca9c,12,47),(0xeac0b,12,53),(0x229197,12,54),(0x460a1,13,35),(0x15d983,13,48),(0x63f5d,14,47),(0xbac00,15,35),(0x49ca6,15,47),(29028,16,48),(0xd0173,16,55),(0x1d84f,18,47),(37176,22,47),(69641,23,47),(0x1c464,24,47),(0x20126,29,29),(0x10b71a,29,35),(8604,29,51),(0xa385e,30,35),(0x264cc,31,47),(0xc0280,32,48),(0x781e2,32,55),(0x19118,33,35),(0x19462,33,55),(20848,34,44),(0xa6891,34,45),(0xd997e,34,46),(0xa41d9,34,53),(0xee843,34,54),(10065,35,41),(0x48405,35,44),(0x2f666,35,51),(0xe3240,35,53),(0x10d075,35,54),(13814,38,47),(30221,38,54),(31357,39,47),(24275,39,54),(15846,40,47),(5484,40,54),(0x2de9c,43,45),(0x12e9ca,43,46),(0x4674c,43,49),(0x164e24,43,55),(0x2b632,45,48),(0x38825,45,50),(0x67833,45,55),(0x54f53,47,48),(0xa8b7e,47,49),(0x2e35d4,48,48),(0x448b7,48,54),(0xd5c59,50,54),(0x7dfa3,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2815,![1,-4,-1,1,0,-2,0,3,-2,2,-2,4,3]),(408,![29,-29,-23,10,-5,8,-18,6,8,37,6,-40,-29]),(151,![13,-1,6,0,5,11,13,-32,11,12,-40,0,7]),(955,![21,-40,4,3,13,-14,-1,-7,-13,27,-17,2,31]),(10658,![1,-1,4,-1,1,-1,-3,1,-2,-1,4,-3,-1]),(707,![13,1,-7,9,-40,-27,39,36,-29,-30,23,9,33]),(841,![15,-40,-9,0,-1,-14,-17,28,-14,23,15,-4,8]),(1482,![6,-2,-15,0,-1,4,9,-5,4,20,-20,0,-4]),(1069,![40,25,1,0,-36,-3,-12,2,-3,4,13,-2,-30]),(850,![5,-27,-19,14,3,-12,23,8,-12,13,-18,16,40]),(299,![29,17,-31,29,-4,26,-2,-40,26,26,-29,-4,-12]),(55,![33,-26,-32,1,-29,-10,-16,32,-10,35,40,-35,-17])]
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
theorem conclusion : AffineWireTree.Solves t18722 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18722

namespace W113Vega13.C00.N18724
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18724
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18724.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1fb1d,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,70389,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩,⟨2,0x2fc1c,0x1001010121000,[.raw 2 0x1f7777f 29 0x13802193602ac3202ac2c012a0929322401e6210a20141d0a0d04f115]⟩,⟨2,0x43c23,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,9979,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x198cd,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,9536,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013202]⟩,⟨2,0x21625,0x102101111000,[.raw 2 0x37dd57f 6 0x13302013202]⟩,⟨2,40935,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1320224022306013302]⟩,⟨2,24795,0x1001020111000,[.raw 2 0x1f7f57f 31 0x1380219361935732d192c022a012901e6241421281f4c1b0a15140f039519]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18724.length) := [(8748,0,0),(16734,0,1),(16856,0,2),(17486,0,3),(17289,0,4),(16465,0,5),(17103,0,6),(17387,0,7),(16017,0,8),(17334,0,9),(16664,0,10),(16685,0,11),(18190,0,12),(0x1b9444,0,47),(8451,1,1),(16796,1,2),(17153,1,3),(17001,1,4),(17065,1,5),(16941,1,6),(17181,1,7),(16795,1,8),(17248,1,9),(16898,1,10),(17005,1,11),(16878,1,12),(8782,2,2),(17346,2,3),(17739,2,4),(16689,2,5),(17130,2,6),(17011,2,7),(15892,2,8),(16960,2,9),(16712,2,10),(17049,2,11),(17724,2,12),(0x26307c,3,3),(16885,3,4),(16852,3,5),(17015,3,6),(16645,3,7),(17430,3,8),(16417,3,9),(17079,3,10),(0xa0c2e,3,11),(17132,3,12),(0x15fa7d,3,16),(0x11bc03,3,29),(0x1d694d,3,34),(0x5c4627,3,36),(0x1f4f2a,3,45),(0x2384de,3,54),(0x1a22d,3,56),(8673,4,4),(16678,4,5),(17116,4,6),(16724,4,7),(16640,4,8),(16439,4,9),(16817,4,10),(17210,4,11),(17581,4,12),(8670,5,5),(17105,5,6),(16934,5,7),(17517,5,8),(17163,5,9),(16805,5,10),(17474,5,11),(16418,5,12),(8120,6,6),(17154,6,7),(16865,6,8),(16910,6,9),(17955,6,10),(16072,6,11),(16039,6,12),(8312,7,7),(17644,7,8),(16609,7,9),(17023,7,10),(16946,7,11),(17182,7,12),(8468,8,8),(18152,8,9),(16893,8,10),(17132,8,11),(16093,8,12),(8234,9,9),(17248,9,10),(17055,9,11),(16419,9,12),(7747,10,10),(18501,10,11),(18156,10,12),(56390,10,54),(7746,11,11),(15425,11,12),(0x47b2e,11,43),(0x357bf,11,56),(8569,12,12),(0x1007dd,12,33),(0x1153f0,12,45),(0x20e4cf,12,46),(0x11b555,12,54),(0x43589,12,56),(0x13c796,13,48),(0x2db0b,14,48),(47704,16,35),(0x275b4,16,48),(12040,18,47),(0xd9356,18,56),(29910,22,33),(0x20bdd,28,54),(0x3c77f,29,29),(44770,29,33),(0x47b1d,29,34),(0x6f89d,29,35),(0x2132a,29,46),(0xfd408,29,48),(0x78c58,29,54),(0x37d9c,32,47),(77868,32,48),(0x25256,32,54),(0x285ed,33,34),(0x232cf,33,35),(1999,33,39),(0x19e37,33,43),(0x7ece4,33,48),(4702,33,50),(0xb5bfd,34,35),(67971,34,45),(0x180841,34,46),(0xb8ad6e,35,36),(0x1ba276,35,45),(0x343ff1,35,50),(0x302e9,35,54),(0x2ab65e,35,56),(11438,39,44),(29720,39,46),(1459,39,48),(9712,39,54),(12810,39,56),(53772,43,45),(0x9eacc,43,46),(0x512d0,43,47),(0x142dfb,43,50),(36325,43,54),(0x2be44,44,47),(0x32eb5,44,48),(0x37e33,45,48),(0x29c2e,45,50),(0x14e957,45,56),(0x23ca4,46,50),(0xbb561,47,52),(0xe65af,47,56),(0x474c73,48,48),(0x99c9f,48,55),(0x1ced54,48,56),(0x60530,50,50),(0x13f005,50,54),(0x121639,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(410,![3,-3,-2,0,-9,-9,11,11,-7,0,-32,40,17]),(51024,![2,-3,-3,0,-3,0,1,4,-2,-2,3,0,-1]),(90906,![4,1,-1,0,-2,0,-1,0,1,2,-1,-2,1]),(1509,![15,-1,10,-2,1,1,-36,10,-5,-10,40,-35,-39]),(173,![30,-4,27,6,22,-24,-2,0,-34,-17,0,-13,40]),(515,![40,0,-38,3,-30,-12,-4,20,15,16,-1,-15,19]),(1785,![24,13,19,-27,-14,-3,6,-25,40,-36,3,9,2])]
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
theorem conclusion : AffineWireTree.Solves t18724 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18724

namespace W113Vega13.C00.N18726
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18726
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18726.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x7e24708,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0xab220e1,0x1000120101100,[.raw 2 0x1fdf75f 17 0x130020a3905360a330220021f060d0f0d]⟩,⟨2,0x4f73fcd,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0xf45a07e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩,⟨2,0x43aec91,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x244f680,0x1001010111200,[.raw 2 0x1f7757f 6 0x13102013802]⟩,⟨2,0x53e14aa,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x25d8d40,0x102101111000,[.raw 2 0x37dd57f 6 0x13302013202]⟩,⟨2,0x2a62e1,0x1011010001211,[.raw 2 0x1d77f75 8 0x132020304012c02]⟩,⟨2,0x3fea8e,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩,⟨2,0x24f116,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0x23ed392,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3dfeab9,0x1001010110200,[.raw 2 0x1f775ff 8 0x134020138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18726.length) := [(0x3937a,0,0),(0x72640,0,1),(0x7250b,0,2),(0x726d3,0,3),(0x7261c,0,4),(0x72890,0,5),(0x72707,0,6),(0x725f3,0,7),(0x72861,0,8),(0x7268d,0,9),(0x72688,0,10),(0x7230c,0,11),(0x721ab,0,12),(0x3942b,1,1),(0x72875,1,2),(0x7269e,1,3),(0x72732,1,4),(0x726af,1,5),(0x725ab,1,6),(0x72463,1,7),(0x72708,1,8),(0x72573,1,9),(0x72656,1,10),(0x72820,1,11),(0x7281b,1,12),(0x39561,2,2),(0x7265c,2,3),(0x728b5,2,4),(0x723a9,2,5),(0x72578,2,6),(0x725aa,2,7),(0x7243c,2,8),(0x7249a,2,9),(0x72801,2,10),(0x72a1d,2,11),(0x72cce,2,12),(0x39331,3,3),(0x726c5,3,4),(0x726a2,3,5),(0x72694,3,6),(0x72685,3,7),(0x72687,3,8),(0x7269d,3,9),(0x7266c,3,10),(0x72695,3,11),(0x72683,3,12),(0x12d3011b,3,13),(0x18291f98,3,19),(0x1a5aac75,3,22),(0xfa0c5a,3,25),(0x26d8ad72,3,29),(0xf5e589d,3,30),(0x255ed939,3,31),(0x4be5371,3,40),(0x2e2a1ee,3,41),(0x31e2697d,3,54),(0x39316,4,4),(0x724b1,4,5),(0x7266d,4,6),(0x72659,4,7),(0x72530,4,8),(0x726ad,4,9),(0x72668,4,10),(0x72b1c,4,11),(0x72ba1,4,12),(0x394f2,5,5),(0x72660,5,6),(0x72532,5,7),(0x729af,5,8),(0x72805,5,9),(0x72442,5,10),(0x72530,5,11),(0x7225b,5,12),(0x39380,6,6),(0x72784,6,7),(0x7263f,6,8),(0x72758,6,9),(0x72663,6,10),(0x7259f,6,11),(0x726ac,6,12),(0x394b2,7,7),(0x724eb,7,8),(0x72782,7,9),(0x726e1,7,10),(0x726d9,7,11),(0x72770,7,12),(0x394c8,8,8),(0x72768,8,9),(0x7249f,8,10),(0x7254b,8,11),(0x722c6,8,12),(0x3933b,9,9),(0x727ab,9,10),(0x72197,9,11),(0x72104,9,12),(0xb4fe0b5,9,54),(0x392cb,10,10),(0x72b74,10,11),(0x72d95,10,12),(0x4102a21e,10,35),(0x91084af0,10,54),(0x39136,11,11),(0x72301,11,12),(0x1441a822,11,43),(0xf337291,11,55),(0x393aa,12,12),(0x7b401602,12,45),(0x43fa3326,12,46),(0x67d30a28,12,47),(0x285d9659,12,54),(0x3a3238b0,13,35),(0x816ee8a,13,47),(0x1cd2df7b,15,35),(0xda6f612,16,33),(0x1ddcfa6,16,35),(0x23dafb12,16,48),(0x2adfe828,16,57),(0xe906037,17,48),(0x9a3c02f,17,54),(0x11f23f18,18,47),(0x249092a,18,54),(0x43b6cff,18,55),(0x22d1f54,20,48),(0x792d346,29,35),(0x6bd2d77,29,56),(0x1c1f0d73,30,35),(0xed6515c,31,35),(0x12561338,32,48),(0x70b2da0,32,56),(0x3eb94bda,32,57),(0xf727f09,33,35),(0xd0ee2,33,39),(0xcb3c88,33,43),(0x2541f9f,33,48),(0xb34b1d0,34,53),(0x9245d347,35,36),(0x387c65,35,41),(0x548e2c8,35,54),(0x1186b388,35,55),(0x40eff5,39,48),(0x455a00,39,54),(0xb8fb2b,39,56),(0xdcdee6,40,54),(0x2e3e6796,43,48),(0x1cd6cba9,43,54),(0x2d46aeca,43,56),(0x6990d967,43,57),(0x27ef5a4,44,55),(0x9c5ab6b,45,47),(0x170e4a4f,45,50),(0x27b59ed7,46,55),(0x4e094936,47,49),(0xbf31193,47,53),(0x1bf62638,48,48),(0x13ba618a,48,56),(0x40816025,50,54),(0x3e1e9795,50,57),(0xab1505e,51,55),(0x2a7ba596,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(50803,![14,22,6,0,-3,16,3,-40,20,-3,0,-36,-6]),(0x5acdb,![21,-22,-40,0,-24,16,10,13,11,31,-24,-9,-17]),(88102,![18,4,14,0,2,-18,-16,-17,8,33,-31,16,40]),(0x1c4476e,![4,-1,-1,0,1,-1,-2,2,-1,-2,1,-2,1]),(0x34499,![20,-12,-21,0,-26,3,3,4,3,32,-33,40,34]),(0x188f02,![13,11,-15,0,-8,32,-11,-23,32,2,-20,-1,-40]),(0x14f1c31,![1,-1,3,0,1,-2,1,-1,-2,1,-1,-1,4]),(0x32733d9,![2,1,3,0,2,0,-2,-3,1,-3,3,-4,-3]),(0x55796,![17,-13,-39,0,40,11,-26,-7,13,26,-35,-25,6]),(0x3ca84e3,![4,-1,-1,0,-2,0,-2,4,-3,0,2,-2,-1])]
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
theorem conclusion : AffineWireTree.Solves t18726 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18726

namespace W113Vega13.C00.N18728
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18728
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18728.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1ead7c880bb78,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13a0201330132012d06]⟩,⟨2,0x1cb8addd66d04,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13a02012b020b04]⟩,⟨2,0x56d2809aeecc0,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x231fa9153d60,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13202013a0133012d06]⟩,⟨2,0xe70ca58f5068,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩,⟨2,0xe94ce25965b4,0x1000100211100,[.raw 2 0x1fdfd5f 28 0x13a0219371930322e192d192b0328022701c823141f281d320b7d17]⟩,⟨2,0xe10251f38648,0x1011010001211,[.raw 2 0x1d77f75 8 0x132020304012c02]⟩,⟨2,0x1526df0530a00,0x1001010110200,[.raw 2 0x1f775ff 8 0x134020138020304]⟩,⟨2,0x574094031b10,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18728.length) := [(0x4d69eedf22918,3,20),(0x122d742b504e0,3,21),(0x78c8f87df81f8,3,22),(0x97deb9f3c6358,3,27),(0x6c4c4dc386028,3,28),(0x9e5622c7c1f0,3,32),(0x141677ea9a6320,3,33),(0x8dba30b70264,3,38),(0x2819d0148fa2c,3,41),(0x769b8c457948,3,42),(0x4be13c2b2960,11,18),(0x764e2d6b94e0,14,14),(0xb6d289cdfc84c,14,35),(0xe6a501b09db14,15,35),(0x2f41377feccda,15,48),(0x48b5d0ad4138,16,58),(0x3520604a22dd0,17,47),(0x5fcdcb93e1a0,18,18),(0xd472c81e1b98,18,46),(0x1e91e627a3008,18,47),(0x673277665650,18,52),(0x10012101d5858,18,53),(0x25c3684886a44,20,58),(0x146186976840,21,35),(0x673277665650,21,48),(0x11a462af7d600,22,45),(0x2b4bd4d8d8f30,22,46),(0x5c6f37248c88,22,54),(0x84911adfd4dd6,24,48),(0xd14a766e3a204,25,35),(0x234f33a7e4f5a,25,48),(0x5df744aef3334,26,35),(0x76282a9637924,26,48),(0x9ff788de96452,27,48),(0x55f00cd4d788,28,54),(0x62d39671f2650,29,29),(0xc570790616340,29,32),(0x174ef98ef43dd0,29,46),(0x6b71c16caed48,29,58),(0x673277665650,30,48),(0x1dff26094639c,30,58),(0x6b24271cd7410,31,35),(0x13b44aece8cc,31,48),(0x25f74a659480,32,32),(0x5d9496a12fc40,32,34),(0x479bf15ddbefc,32,35),(0x3d5fe1c7e27c0,32,43),(0x131c79291c6930,32,48),(0x113627ef710bc,32,58),(0xafdb8c344e60,33,34),(0x10bcd40daf9908,33,35),(0x9127606395c0,33,58),(0x1717775a1a24f8,34,46),(0x28b025ba40e58,34,54),(0x16c34323934d4,35,38),(0xdc3f6ba9c68,35,40),(0xb15cf799893e,35,42),(0x99c517fee5e0,39,45),(0x713a1ba9aee0,39,46),(0x1af760a4460c,40,46),(0x2158c71dbf78,40,54),(0xcf748c06f5894,43,46),(0x221539d136924,43,50),(0x1fb47b7832a38,43,55),(0x32010143e2e88,44,47),(0x1558c8094e1666,45,48),(0xa8e07ec1234f0,45,56),(0x173ee900fd987,46,48),(0x2ab4d9b285708,46,54),(0xcd15f8e08518,47,51),(0x260be5903eec,47,53),(0xb9cfcbe84a63,48,54),(0x5a8b077f4ba98,50,50),(0xc87a3ce51378,51,51),(0x2ba55667991b8,51,55),(0x8c03327df8b8,54,54),(0x76311d1ffb976,54,58),(0x27005bdd535ec,55,55),(0x1ab294f98de90,55,58),(0x563980fb86f7c,56,56),(0x46c36ad61fbda,57,58)]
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
theorem conclusion : AffineWireTree.Solves t18728 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18728

namespace W113Vega13.C00.N18730
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18730
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18730.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x405df,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩,⟨2,88092,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x23c0c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,66624,0x1000120101100,[.raw 2 0x1fdf75f 21 0x130020f3a0536053102210220021d0218020d0f11]⟩,⟨2,0x21498,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x24f18,0x1001010111200,[.raw 2 0x1f7757f 6 0x13102013802]⟩,⟨2,48144,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013202]⟩,⟨2,8728,0x102101111000,[.raw 2 0x37dd57f 6 0x13302013202]⟩,⟨2,90657,0x111021010011,[.raw 2 0x357ddf5 21 0xf3a0536053102210220021d0218020d0f11013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18730.length) := [(711,0,0),(2158,0,1),(1921,0,2),(0x2c20fd,0,3),(2148,0,4),(1283,0,5),(2472,0,6),(2076,0,7),(2243,0,8),(2680,0,9),(644,0,10),(2563,0,11),(2577,0,12),(0x24304,0,16),(840,1,1),(2009,1,2),(1941,1,3),(2084,1,4),(1962,1,5),(1456,1,6),(2357,1,7),(1393,1,8),(2305,1,9),(2326,1,10),(2147,1,11),(2568,1,12),(1444,2,2),(1961,2,3),(2263,2,4),(2193,2,5),(1585,2,6),(1928,2,7),(1004,2,8),(1084,2,9),(3191,2,10),(2012,2,11),(2125,2,12),(997,3,3),(1996,3,4),(1985,3,5),(1979,3,6),(1955,3,7),(1988,3,8),(1993,3,9),(1973,3,10),(0x460114,3,11),(1961,3,12),(0x698ec,3,18),(0x548fd,3,29),(0x8a9e9,3,31),(0x8c318,3,33),(0xcd277,3,46),(0x274c11,3,51),(0x8a11a,3,53),(0xccf4e,3,54),(49477,3,58),(1339,4,4),(2393,4,5),(1620,4,6),(1128,4,7),(2185,4,8),(1810,4,9),(2094,4,10),(1347,4,11),(1715,4,12),(740,5,5),(2167,5,6),(2244,5,7),(1664,5,8),(2413,5,9),(1398,5,10),(2568,5,11),(2647,5,12),(771,6,6),(2576,6,7),(1595,6,8),(2168,6,9),(2796,6,10),(1993,6,11),(2067,6,12),(942,7,7),(2405,7,8),(857,7,9),(2537,7,10),(1660,7,11),(767,7,12),(1141,8,8),(3787,8,9),(879,8,10),(2161,8,11),(2884,8,12),(1224,9,9),(665,9,10),(966,9,11),(1026,9,12),(0x124f8a,9,54),(1391,10,10),(2767,10,11),(2152,10,12),(672,10,45),(0x282041,10,54),(0x1a9b3f,10,59),(822,11,11),(1029,11,12),(67264,11,32),(0x298b8d,11,35),(0xeb943,11,43),(0xcac8d,11,57),(355,12,12),(0x2ab56,12,45),(0xb2283,12,48),(9407,12,54),(0xaf1b6,12,59),(0x18dd6,14,48),(0x353ef,16,33),(37143,16,45),(0x2e55c,16,46),(0x868eb,16,48),(0x299af,17,48),(22678,17,54),(0x28a79,18,54),(0x9a5e8,18,55),(86361,18,57),(0x77b9e,22,48),(24069,24,59),(0xfdde6,29,35),(0x4fac1,29,56),(63128,29,59),(0x1fb15,32,48),(47761,32,56),(0x37dc3,32,59),(0x71f08,33,34),(0xb5cab,33,35),(775,33,39),(0x38052,33,57),(0xd7b71,34,45),(98977,34,46),(0x1d07c,34,48),(0x6589f,34,59),(0x6892a,35,45),(0x205104,35,48),(0x83a94,35,54),(6886,40,54),(0x9008b,43,45),(0x5df96,43,46),(0x2a545,43,54),(23493,43,58),(0x992ed,45,50),(0x63881,46,55),(0x4cbe3,46,57),(0x2a50b,47,52),(0xa1474,48,48),(40894,48,50),(0xb064e,48,56),(0x5354b,49,54),(0xed325,50,50),(0x64abb,50,59),(0xa054d,52,57),(0xac32c,52,59),(0xac362,53,57),(0x189ee,54,57),(0xe266a,55,59),(0x641ba,56,56),(0x2730b,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(516,![8,-14,-22,0,-5,16,-2,11,10,-8,40,-37,-33]),(549,![22,-3,-16,0,20,5,-20,-27,29,40,-29,-31,8]),(421,![10,3,-23,0,-40,-14,20,19,19,10,-18,8,-6]),(10556,![2,1,-1,0,-1,2,0,-2,2,-2,2,-3,-4]),(574,![24,5,-8,0,-11,25,-4,-22,23,-23,21,-35,-40]),(1563,![10,-8,-37,0,-3,5,0,-2,30,34,-40,-1,-5]),(667,![26,-29,-16,0,7,14,-40,16,-19,27,33,-12,17])]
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
theorem conclusion : AffineWireTree.Solves t18730 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18730

namespace W113Vega13.C00.N18731
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18731
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18731.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2b8f7034220638a90,0x1001010201110,[.raw 2 0x1f77f57 23 0x12f020a3b053a05360a30052e0a230420041d021c0f13]⟩,⟨2,0x3fa60986104c06a0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩,⟨2,0x1a8b3bdf9887fa4e0,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x7ee9be76de54c500,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xd1a707d53211d00a,0x1000120101100,[.raw 2 0x1fdf75f 21 0x130020f3a0536053102210220021d0218020d0f11]⟩,⟨2,0x16b36c0a3b507fdca,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x583553ab2468b1ac,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x1e3a8d8b4749e140,0x1001010110200,[.raw 2 0x1f775ff 8 0x134020138020304]⟩,⟨2,0x194f4fabcd04e3b00,0x1001010111200,[.raw 2 0x1f7757f 6 0x13102013802]⟩,⟨2,0x71ba0985432575a0,0x1000120111100,[.raw 2 0x1fdf55f 19 0x53605350a30022102200418020f140f013a02]⟩,⟨2,0x5a9d3b3e8d200fe0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x8a8acf51675d9a40,0x110101210001,[.raw 2 0x35dddfd 23 0xa3b053a05360a30052e0a230420041d021c0f13012f02]⟩,⟨2,0x243ee47f6ba66cc0,0x111001210011,[.raw 2 0x357ddf5 25 0x52e3c230620021e0e1d021c021a04160413060d2d15013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18731.length) := [(0x1d8381aa823b3810,0,40),(0xdb91decab5c5e2d50,0,59),(0x21faf63774ec05f40,3,15),(0x368d1f8729086cac0,3,26),(0x6c720e565f3442c80,3,33),(0x18106132948d5e1680,3,45),(0x1270eeb1c218b52e0,3,49),(0xafc3c3753028aa320,3,54),(0xa65b978b3778963a0,3,59),(0x3ab10878281bf1d60,10,46),(0xb53a767d1a401fc0,11,14),(0x1a8d910a80fcef34c0,11,47),(0x6c97b9c686fe3200,11,57),(0x9ed0fe633b978980,14,14),(0x25e3d97f640b5e1b0,14,57),(0xb53a767d1a401fc0,15,35),(0x90fb91fdae99b300,16,33),(0x81d697f8d3ace5b0,16,45),(0xb53a767d1a401fc0,16,48),(0x470a3e839f10ac69e,17,48),(0x1923ca7d98b48ebd0,17,54),(0x48cdcf73d5d3c8700,17,55),(0xd359b5caa73fb240,18,52),(0x1a1e46206761113c0,18,59),(0x35df9bf11723184de,22,48),(0x13e9deab4c93f0110,22,52),(0x2d0af3024c2dfd6a0,24,35),(0x6f9864d5a636dd30,26,48),(0x2172e5d1de91e4b90,26,59),(0x6d7c33f2299cb790,28,52),(0xbc437a3df98fce80,29,29),(0x2e58b377150b42af0,29,46),(0x2a567ae07e09a2a5e,30,48),(0x2c8f5c9bf66a912c0,31,35),(0x3fa097d9480f57ff0,31,48),(0x3e4c1e4ff5c088aa0,31,50),(0x17a70325c2cd4f7e0,32,32),(0x4e3a9c2be87b5700,32,33),(0xded56cb3967b6400,32,45),(0x19e704ac5605f5390,32,48),(0x1c4152964c5afacc0,32,54),(0x2a797edb86b6de40,33,33),(0x8e790c14d42b45ce0,33,35),(0x34202bdc4c0d86000,33,48),(0x310eff46823c54490,33,57),(0x11a6a7534a329b5210,34,46),(0x38a24507183409ec0,34,52),(0x1031b72eb0d358380,35,40),(0xf7d296095d3da3de0,35,45),(0x3c02122f3d609d180,35,50),(0x8a6961f2b7f3ed0,39,45),(0x1e9eb8f0c1a4f8e8,39,46),(0x61a4fed4c3501a5,39,48),(0x5f6d7e96f2a0150,40,40),(0xf9a2944de658e58,40,46),(0x1b3df3741ac73f0,40,50),(0x6f2f27a4bf5afa8,40,59),(0xf26f98f4a92868,42,48),(0x144987bee11303e38,43,45),(0x8d353a9a5194da908,43,46),(0x2e54f9a28883739d0,44,57),(0x3d32a5c00590f6688,45,45),(0x3cec6822ad80dd9a0,45,56),(0x74935a339ddcd3d00,45,59),(0x9eafadd6a26cdae8,46,59),(0x3616de3faa1f731c0,47,47),(0xc643f71241da772b0,47,53),(0x37c9ec9d0eacd9a30,47,54),(0x9cad455267d2db9e0,47,55),(0x43e6162d25e101120,47,56),(0x4bf4826fd962b39ed,48,48),(0x8b3b22f5fd9449630,49,54),(0xdaaa9201fbb6a138,49,59),(0xb1c32e2c0240d68f0,50,54),(0x1311c789a0cc1a990,50,58),(0xe289141c60d027b0,53,55),(0x364bdce3437f1900,53,57),(0x2b53b0ddd9d2efdd0,56,56)]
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
theorem conclusion : AffineWireTree.Solves t18731 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18731

namespace W113Vega13.C00.N18733
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18733
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18733.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2a4fd,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1ef2b,0x1001010111200,[.raw 2 0x1f7757f 10 0x1310201340132012c06]⟩,⟨2,0x4f30b,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x2032f,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,31145,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,18551,0x110101000211,[.raw 2 0x35ddff5 10 0x1340132012c06013102]⟩,⟨2,37080,0x110101002011,[.raw 2 0x35ddff5 6 0x13402013102]⟩,⟨2,65584,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,2350,0x111001210011,[.raw 2 0x357ddf5 25 0x52e3c230620021e0e1d021c021a04160413060d2d15013002]⟩,⟨2,38632,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩,⟨2,50336,0x110102001011,[.raw 2 0x35dff75 10 0x134020131012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18733.length) := [(4013,0,0),(8537,0,1),(7635,0,2),(8843,0,3),(8646,0,4),(8468,0,5),(9037,0,6),(7725,0,7),(8252,0,8),(8695,0,9),(7189,0,10),(8686,0,11),(9211,0,12),(0xad730,0,52),(3718,1,1),(7510,1,2),(8688,1,3),(8467,1,4),(8863,1,5),(7918,1,6),(9376,1,7),(7375,1,8),(7864,1,9),(8872,1,10),(8275,1,11),(6904,1,12),(0x415dc,1,32),(3395,2,2),(7860,2,3),(8298,2,4),(9255,2,5),(8669,2,6),(8312,2,7),(9876,2,8),(9409,2,9),(7965,2,10),(7007,2,11),(6226,2,12),(4041,3,3),(8014,3,4),(7015,3,5),(8441,3,6),(8442,3,7),(8832,3,8),(8839,3,9),(7665,3,10),(7995,3,11),(10158,3,12),(0x84b36,3,36),(0x16fa05,3,53),(4038,4,4),(7609,4,5),(7987,4,6),(8677,4,7),(8588,4,8),(8497,4,9),(8434,4,10),(7889,4,11),(8243,4,12),(0x92252,4,52),(3851,5,5),(7791,5,6),(8001,5,7),(9150,5,8),(8486,5,9),(8667,5,10),(7588,5,11),(8159,5,12),(3653,6,6),(9585,6,7),(7039,6,8),(7555,6,9),(9355,6,10),(8758,6,11),(7769,6,12),(3209,7,7),(8960,7,8),(8650,7,9),(6732,7,10),(8417,7,11),(10852,7,12),(0xc6f38,7,35),(3141,8,8),(6464,8,9),(10191,8,10),(9341,8,11),(6202,8,12),(3331,9,9),(9393,9,10),(9426,9,11),(7990,9,12),(0x6d31c,9,25),(3654,10,10),(7228,10,11),(8310,10,12),(0x214b6,10,25),(0x45b12,10,53),(3976,11,11),(9593,11,12),(4130,12,12),(0x5227d,12,25),(0x138f98,12,46),(0x22de9,12,47),(0x278806,12,48),(0x106cb2,12,53),(0x104b21,13,35),(0xd9671,13,48),(0x2aa88,13,49),(0x44270,13,50),(0x1efa6,14,47),(0x1b94a,16,48),(27417,17,25),(12974,17,47),(0x5f03f,18,47),(0xbaf70,25,35),(1895,25,38),(74320,25,43),(0x37d8a,25,49),(0xabc3a,25,50),(0x4bf01,25,52),(0xba38d,29,35),(0x8c181,29,52),(0x2c5a2,30,35),(0x265d4,32,33),(0xcae4f,32,35),(0x1f8db,32,44),(48903,32,47),(0xd3350,32,48),(0x2bbdf,32,52),(0x2bff2,32,53),(0x73b33,33,34),(828,33,39),(19095,33,48),(0x2bf68,33,52),(0x17c8f6,34,46),(0x53c4e0,34,49),(0x32c39d,34,52),(0x639f78,35,36),(0x4bc87,35,44),(0x38d37,35,45),(0xb6cb2,35,52),(0xa9038,35,53),(0xe2a02,36,52),(22007,39,46),(24416,39,53),(0x469fb,43,43),(0x1d65ac,43,48),(0xd326b,43,53),(0x889e7,44,47),(0x90191,44,50),(0x32b34,44,52),(24940,45,48),(0xdba0d,45,52),(59463,46,51),(0xc7a3a,47,48),(39116,47,53),(0x1e9ac9,48,48),(0x1369b0,48,53),(0x32ecc,50,51),(0x1fbd01,50,53),(8716,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(242,![8,12,27,-13,-21,-9,15,-19,-9,-1,-36,40,40]),(918,![25,-15,3,-40,-19,16,-15,-7,15,-9,8,-2,-7]),(26616,![3,0,-3,1,0,0,-1,0,0,0,0,-1,4]),(210,![25,-23,-26,14,-10,-14,1,18,-13,10,-25,39,40]),(303,![15,0,-2,-40,-36,3,2,9,2,-2,8,-9,6]),(331,![17,-28,10,5,3,20,-20,18,-40,-39,31,21,-26]),(287,![4,-24,-40,10,-5,7,-6,37,1,16,1,-7,-37]),(1575,![14,3,-23,18,0,-15,5,16,-16,2,-15,11,40]),(731,![26,-1,-6,-40,-23,-15,-8,6,25,8,2,-20,14]),(67,![17,5,38,2,-15,-29,-39,40,-36,-19,38,15,-12])]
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
theorem conclusion : AffineWireTree.Solves t18733 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18733

namespace W113Vega13.C00.N18736
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18736
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18736.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x99ae286bc5e635f2bc,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13702012b020b04]⟩,⟨2,0x4530d42831f707a3ea,0x1000100211100,[.raw 2 0x1fdfd5f 29 0x1370232347d2e322d01290528042701fa230a1e281d140d320701e117]⟩,⟨2,0xff5d71ee7d88c72c,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0xbd73c2033b097ed5de,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x405cc7dcded996aff4,0x1001010111200,[.raw 2 0x1f7757f 10 0x1310201340132012c06]⟩,⟨2,0x4e3ab2fa322d27b52,0x1001010112100,[.raw 2 0x1f775df 6 0x13102013402]⟩,⟨2,0x353ac4e9685461588,0x110101002011,[.raw 2 0x35ddff5 6 0x13402013102]⟩,⟨2,0x15d71a2224083d3c84,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x1f6ec665e4c00d0d20,0x1001012110100,[.raw 2 0x1f775df 10 0x131012c012b06013402]⟩,⟨2,0x1d949c81b119034b66,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201350134013106]⟩,⟨2,0x2ad01a80d23d88d24,0x110012001111,[.raw 2 0x35f7f55 10 0x1340131012d06013502]⟩,⟨2,0xb5368324423e693e4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩,⟨2,0x2a913def316820e86,0x100101110200,[.raw 2 0x37dd5ff 10 0x12c0201340132013106]⟩,⟨2,0x3bcbe0bc030f56a112,0x1011010001211,[.raw 2 0x1d77f75 10 0x1340132013106012c02]⟩,⟨2,0x1ee4706f320cfc9f1c,0x111001210011,[.raw 2 0x357ddf5 25 0x52e3c230620021e0e1d021c021a04160413060d2d15013002]⟩,⟨2,0x15e760e4f1214c34f6,0x110102001011,[.raw 2 0x35dff75 10 0x134020131012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18736.length) := [(0x768c33374734478478,3,13),(0x14b743c9dcef986a50,3,40),(0x3c587b5e0dab7d34d2,3,41),(0x16632cd879ae985f7a,4,40),(0xa339b8cc82945ee38,10,40),(0xbd3549a2c4ec86a10,13,18),(0x39988c16f096b94feb0,13,35),(0xaacd69c2f554288676,13,47),(0x30f1e207c4ba7e3eb2,13,49),(0x3c5f2e876c86ead934,14,14),(0xd5eb8154ddc0244ec0,14,45),(0x1b40a83a1010af2a36,14,52),(0x5e74dddd5ed456d94a,15,48),(0x80c8332fe8cc28fe8,16,32),(0x6a1a682ca6fb096116,16,49),(0xd6584a408a2b4eef8e,17,47),(0x13c50d390893bf33c,18,25),(0xa3b73241886ed22524,18,35),(0x1736121065b6fc47da,18,54),(0x5ccd2e8ed1aca67e20,19,55),(0x2cdfe8cab725231f3c,20,32),(0x13f3a3481384be0e080,20,46),(0x2603c7dbef9d10cfec,22,26),(0x50083c24fc8fa4ec10,22,52),(0x19be5fc43a387043ec,24,25),(0x613f25e7e5f8c2ec1e,24,55),(0x4f57eb5840622bfce,25,47),(0x216cab5a3bd070b062,25,51),(0x1e18ee72cd473e2f7c,25,55),(0x700ca53dad09048f4c,26,35),(0x22c37f1fcd6f79183e,26,49),(0x118ed85c3de81834d6a,27,48),(0xd0f05aec325f57d6,27,52),(0x1db00b201f688a5f94,28,29),(0x6244e716f9d93667bc,28,46),(0x53fd0fb3520ddb658c,28,52),(0x11917e535288e517e9c,29,29),(0x9a4a3bf17c31f25c84,29,32),(0x3d27f64bcf1658d2d4,29,46),(0x9815e58d2a374946b6,29,51),(0x2eb3f0f3dbfc0df9a4,29,53),(0x3656dfe6ffd0d28b44,30,32),(0x265853ad456ef1a2ec,31,48),(0x307755d3f4e2a58d74,31,50),(0xcef1771577e3c664,32,32),(0x3a26f684f7694c10,32,39),(0x1140885999384717358,32,48),(0x11a6046aabe7bdbedf8,33,34),(0x3c052543d4fb848b408,33,35),(0x6bed4e002abca1d9be,33,48),(0x19938c2f073e603972a,33,52),(0x251df683a85c805848,35,38),(0x5e947faee784a1ebc,35,40),(0x449c12ea05f0b79dee,35,41),(0x3b8d1ba1eca46e720e,35,42),(0x1c3824a390d2ab2490,38,52),(0x1127aafaf2308f6d68,38,55),(0x115700aa85a39e04ce,39,45),(0x137de6dd22e8988919,39,49),(0x10feb9f76ef6d47b5e,39,55),(0x28213dee6709a83f5,40,43),(0x353c8d27fac9f1e58,40,45),(0x2dec426ec3aa0534db,40,49),(0x32d091a4cf6cbf7e6,40,50),(0x632b102f8c606998e,41,46),(0x1081fb56f630b0623c,41,48),(0x32e22941844295dbc,41,52),(0x243a4904262693a61,41,55),(0x633495b7d78d175ec,42,46),(0x33a000389080cdf5ab,44,44),(0x2e8cdb3073474b0a01,44,48),(0x1feb6912c4f67d8f56,44,51),(0x64b4076b9a5e776a26,46,46),(0xc78101025212db9a6,54,54)]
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
theorem conclusion : AffineWireTree.Solves t18736 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18736

namespace W113Vega13.C00.N18738
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18738
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18738.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xe1ff69d,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x6045720,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0x10c4a8f5,0x1001010111200,[.raw 2 0x1f7757f 10 0x1310201340132012c06]⟩,⟨2,0x1dead02,0x1000120101100,[.raw 2 0x1fdf75f 8 0x130020137020404]⟩,⟨2,0x879b34,0x211011000011,[.raw 2 0x3d75ff5 6 0x13702013602]⟩,⟨2,0x3ecf9fa,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x4b08c4f,0x111021010011,[.raw 2 0x357ddf5 8 0x137020404013002]⟩,⟨2,0x186ed52,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013702]⟩,⟨2,0x448622,0x110101000211,[.raw 2 0x35ddff5 10 0x1340132012c06013102]⟩,⟨2,0x5540fe,0x1001012110100,[.raw 2 0x1f775df 10 0x1350131012d06013402]⟩,⟨2,0x337377,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201350134013106]⟩,⟨2,0x113f105,0x110012001111,[.raw 2 0x35f7f55 10 0x1340131012d06013502]⟩,⟨2,0x4b02dc,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1320224022306013302]⟩,⟨2,0x24a7715,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩,⟨2,0x303c4aa,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1320201340131012c06]⟩,⟨2,0x2acad47,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18738.length) := [(0x4c991,0,0),(0x989af,0,1),(0x98a09,0,2),(0x98c3c,0,3),(0x98cac,0,4),(0x98bfd,0,5),(0x9864c,0,6),(0x98f72,0,7),(0x98b7a,0,8),(0x98b3c,0,9),(0x98dec,0,10),(0x98d37,0,11),(0x98d9c,0,12),(0x4c725,1,1),(0x98cb2,1,2),(0x98ca1,1,3),(0x98c1d,1,4),(0x98bf1,1,5),(0x98f21,1,6),(0x98b2b,1,7),(0x98c0e,1,8),(0x98d2b,1,9),(0x98b87,1,10),(0x98b9c,1,11),(0x98cb1,1,12),(0x1d7afeaf,1,53),(0x380f5a62,1,56),(0x4c792,2,2),(0x989c9,2,3),(0x989dc,2,4),(0x98ce3,2,5),(0x98df0,2,6),(0x98bd5,2,7),(0x98d07,2,8),(0x98c41,2,9),(0x98aef,2,10),(0x98d14,2,11),(0x9884f,2,12),(0x4c81c,3,3),(0x98f7d,3,4),(0x98b62,3,5),(0x98bf3,3,6),(0x98bdc,3,7),(0x98b78,3,8),(0x98c20,3,9),(0x98d54,3,10),(0x98c41,3,11),(0x99162,3,12),(0x4c7d0,4,4),(0x98c3f,4,5),(0x98b00,4,6),(0x98b6e,4,7),(0x98be3,4,8),(0x98c2a,4,9),(0x98db5,4,10),(0x98bae,4,11),(0x99052,4,12),(0x4c688,5,5),(0x98c3e,5,6),(0x98b4a,5,7),(0x98d35,5,8),(0x98c46,5,9),(0x98d1b,5,10),(0x98ad2,5,11),(0x98a37,5,12),(0x4c8f8,6,6),(0x98a44,6,7),(0x98c72,6,8),(0x98dae,6,9),(0x98a61,6,10),(0x98b98,6,11),(0x98ba0,6,12),(0x4c740,7,7),(0x98b7b,7,8),(0x98b34,7,9),(0x98bbe,7,10),(0x98e29,7,11),(0x98c9c,7,12),(0x4c6a7,8,8),(0x98ca3,8,9),(0x98d3f,8,10),(0x98af4,8,11),(0x98a5c,8,12),(0x4c668,9,9),(0x98c82,9,10),(0x98aab,9,11),(0x98baa,9,12),(0x4c793,10,10),(0x989a3,10,11),(0x98c80,10,12),(0x4c8b5,11,11),(0x98d81,11,12),(0x88af3b9a,11,48),(0x4c9ff,12,12),(0x1ed3ca3a,12,47),(0x3aac2ba,12,52),(0x18a6e2b3,13,35),(0xba527a6,13,47),(0x24e48f95,13,49),(0x21ba838,13,56),(0x1b7f3870,15,35),(0x951a6d8,15,48),(0x147f4049,15,52),(0x13cd7641,21,52),(0x65275b0,23,52),(0x788acbf,25,32),(0x11728772,25,34),(0x14a7918c,25,47),(0xb02ed2a,25,49),(0x102bcb0d,25,50),(0x13d54aec,25,53),(0x4ed0df6,25,54),(0x2241d47c,25,56),(0xf01c7c8,26,34),(0x3b0b4d,26,38),(0x2313bec,26,49),(0xa290b96,26,50),(0x2c406d1c,26,52),(0xcd6b771,26,53),(0x1744dd22,29,35),(0x10d70fd3,30,35),(0xa1cc08c,30,52),(0x45c2ae0,32,35),(0x22c740ca,32,48),(0x6b658e0,32,52),(0x3df4a0ea,33,35),(0x401689,33,39),(0x6f69f05,33,47),(0x416e503,33,54),(0x6489be65,34,46),(0x973e879c,34,49),(0xb7875247,35,36),(0xb183d79,35,37),(0x25b95ea,35,38),(0x4ce6c8,35,39),(0x6d5a425f,35,43),(0x2ed0b3d,35,44),(0x5f8e48db,35,45),(0x1ab0810d,36,47),(0xb9397269,36,52),(0x21dbd7a,38,46),(0xeadef4,38,48),(0x9f9d6c,39,46),(0x7cd5f30,44,52),(0x134d34c7,45,47),(0x70fd2d86,45,50),(0x577e91b4,45,52),(0xaf83f56,45,56),(0x88d2e67,46,50),(0x760a7bb,46,53),(0x1c861b1a,46,54),(0x177c7dc0,47,48),(0xa584aca,47,54),(0x8040df5c,48,48),(0x1f1dc409,48,49),(0xbfefb43c,48,50),(0x1566828d,48,52),(0x356c7c86,48,55),(0x7712962f,49,49),(0x308e2412,49,52),(0x3db6ca11,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xd0099,![4,-4,-7,2,11,15,-10,-15,15,8,30,-40,-13]),(0xa50bf,![33,-11,-27,26,25,-9,-29,11,-9,-8,12,8,40]),(0x1a489,![40,-24,11,-29,-22,5,-36,22,5,-11,3,13,-35]),(0x49023fd,![1,2,-2,1,1,1,-2,-1,1,4,-4,1,-2]),(0x32f10,![16,15,-26,-12,-40,-12,17,33,-12,22,2,-33,15])]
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
theorem conclusion : AffineWireTree.Solves t18738 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18738

namespace W113Vega13.C00.N18739
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18739
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18739.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3c546b642905f3b70f0310,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020138020004]⟩,⟨2,0x90a0156883811a1696ade,0x111021000011,[.raw 2 0x357dff5 8 0x137020130020404]⟩,⟨2,0x4db0b41f2943a99ae8108,0x1001010121100,[.raw 2 0x1f7775f 8 0x131020138020004]⟩,⟨2,0x73465f9c2cb06e666121e,0x1001010111200,[.raw 2 0x1f7757f 10 0x1310201340132012c06]⟩,⟨2,0xe3a5bd1d12e47d448a210,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201350134013106]⟩,⟨2,0x5d371a4777341de91b330,0x1001010121101,[.raw 2 0x1f7775d 8 0x131020004013802]⟩,⟨2,0x28bd9fb74818a297777650,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x13508dded7d1db6c416d38,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130020404013702]⟩,⟨2,0xbbf0e9ebc70614e5b2f2d,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x9d4eba108c1b7c8a6cb26,0x1001012110100,[.raw 2 0x1f775df 10 0x1350131012d06013402]⟩,⟨2,0x5a31aaeb03d06d330a655,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013702]⟩,⟨2,0x109f0d4746042805318d04,0x100102111100,[.raw 2 0x37df55f 10 0x1340131012c06012b02]⟩,⟨2,0xb3b710699035371e12a2,0x110101010021,[.raw 2 0x35dddfd 8 0x138020004012f02]⟩,⟨2,0xa913e265f1edd43e4567a,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0x1c2218b368f52407ede06,0x1010010200110,[.raw 2 0x1df7fd7 14 0x138013201300223080133020004]⟩,⟨2,0x5af0bc826c914409174ce,0x110101001021,[.raw 2 0x35ddf7d 27 0x134021e380f36053514321e310a2f142e052c06190210020d2d17]⟩,⟨2,0x41f946fa89fc452ce8674,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0xa3b0a169c114eb77e9492,0x110101011020,[.raw 2 0x35ddd7f 14 0x13801340131060136012e012b06]⟩,⟨2,0x19f1151f57ca9129a6fd6,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1320201340131012c06]⟩,⟨2,0x19b1bcef5f8ed4525baba,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0x15a9c957d08dbe827d7dae,0x1011010001211,[.raw 2 0x1d77f75 10 0x1340132013106012c02]⟩,⟨2,0x49d5161f8a67c1a548b42,0x111001210011,[.raw 2 0x357ddf5 25 0x52e3c230620021e0e1d021c021a04160413060d2d15013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18739.length) := [(0x74e30d332c57a7c14f344,3,40),(0xc7c323c3019483eea6108,13,14),(0xa3bae5149221b259c3a24,13,18),(0x1099325026be38b1ce410c,14,14),(0x3f29b24ab483c561fdab78,14,45),(0xcb600c9eececa41eba202,14,52),(0x1b997a7987d966d271fd20,14,54),(0x1507e0e5d3801aa4a52eae,14,56),(0x23a770627c62f8c8adca04,15,33),(0x36a77890eb5d3ce50c29aa,15,48),(0x3985d929719561e6b10f1,15,54),(0x5c1331424856f0dbdc8f40,16,49),(0x6edc7825384ca278104d0,17,25),(0x37298994f99bd1d09deb65,17,54),(0x537dc768dd98eaa2be7d46,17,56),(0x674f0eb06b99870688868,18,18),(0x1dcfbddb5bce35051dc172,18,47),(0x4bcc189382b0f748b64e0,20,35),(0xa0c69debbe12a690c330e,20,44),(0x1fe7d1a8f7cfccf7c742a6,20,46),(0x1ef5a067aea89490174006,20,48),(0x25270e68aa569b48c2a360,21,35),(0x1c55574aed5d21d3c4dbf2,21,52),(0x90a527353850f816380a2,22,48),(0xeb27c43dbe9d4f7cac764,22,52),(0x19a80b39c6aff4e1c10ab8,23,35),(0x39de5138936089f164a8a,25,43),(0x652a52be5254ff63c5914e,25,49),(0x3be04b1e325cdb50dcb3a2,25,50),(0x200b945e9ed636d95ab3ee,25,53),(0xdebbb4fc64569f8ed48020,26,35),(0x4889a9122ee23497dd2d08,26,48),(0x61467ef028ded5b63451c,26,49),(0x2bbeffebba5bca9f1b3969,26,54),(0x7a0047dec4f0ecd23f1f4,27,56),(0x62bf44096b2506df56a4,28,40),(0x5bba227c49398205cf5b2,28,46),(0x50938345c860ca9ce027d4,29,29),(0xc11bf721562622b53cac4,29,32),(0xcd990b9be35eecf125f4,29,40),(0x2a3c8a1d6a453e40b3a02e,29,53),(0x57738b7a938e79849b46,30,50),(0x2c4184151dbff36a44b898,32,56),(0xa13eada9e002a87ad5036c,33,35),(0x32513d8a559a3e94cf6abc,33,45),(0xb68b9694c1238e9cb48a8e,33,48),(0x1ee5d03e236fc0ef662ed8,33,52),(0x1e97fd199923769a543ba3,33,54),(0x1208f68d8f2d61624f447a,33,56),(0x232ddf9652a0e70444f9aa,35,38),(0x931b807784009b3371786,35,39),(0x10193275527b690cb937a0,35,42),(0x2f9f4753667c8f353a065,38,46),(0x1cad5907b29a91828c8010,38,48),(0x5d7011e10f78811259715,38,52),(0x1830a759b9fedec8f37c9,38,56),(0x1cf23a5904c5c0c0aaefc,39,46),(0xd201e59067b18133694,40,40),(0xe48aae2a18528087a3872,40,49),(0xcfb7e33d27016650fab0,40,50),(0x4e3dbb603eb55b478f40f,41,50),(0x5e9b9bbf7330270a8997,42,44),(0x41ff1c7c3d78cd980f4e3,42,46),(0xad4e1dff0509028fc6d75,42,48),(0x2a7bb57a8a94e90ffa840b,45,50),(0x2096d8a216188c1fa429bc,46,46),(0xb38e641740784949de900,46,53),(0x2104742c7c7d212221a392,53,53),(0xfab2907d921a9382c039a,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t18739 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18739

namespace W113Vega13.C00.N18744
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18744
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18744.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2a0c3,0x11021000011,[.raw 2 0x3d7dff5 10 0x136020130020b020406]⟩,⟨2,54005,0x11012000011,[.raw 2 0x3d77ff5 27 0x13602013a02390138013401330130012f022c0223020c020b0417]⟩,⟨2,92193,0x1000120101100,[.raw 2 0x1fdf75f 10 0x130020136020b020406]⟩,⟨2,0x22ac0,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,70172,0x111021010011,[.raw 2 0x357ddf5 10 0x136020b020406013002]⟩,⟨2,0x32d1a,0x1001010111200,[.raw 2 0x1f7757f 10 0x1310201340132012c06]⟩,⟨2,52830,0x1100120111100,[.raw 2 0x17df55f 10 0x130020b020406013602]⟩,⟨2,6909,0x1120100111100,[.raw 2 0x17df55f 8 0x139022204013602]⟩,⟨2,0x1ac75,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1320201340131012c06]⟩,⟨2,1676,0x1011010001211,[.raw 2 0x1d77f75 10 0x1340132013106012c02]⟩,⟨2,34999,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩,⟨2,55133,0x110102001011,[.raw 2 0x35dff75 10 0x1340201350131012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18744.length) := [(3603,0,0),(4690,0,1),(4325,0,2),(5738,0,3),(5137,0,4),(5102,0,5),(4182,0,6),(6890,0,7),(5123,0,8),(5641,0,9),(4981,0,10),(6297,0,11),(5633,0,12),(2897,1,1),(5802,1,2),(5213,1,3),(5562,1,4),(5657,1,5),(5975,1,6),(4356,1,7),(5702,1,8),(5232,1,9),(5637,1,10),(4806,1,11),(5778,1,12),(0x308c7,1,17),(3306,2,2),(4259,2,3),(4884,2,4),(5694,2,5),(6349,2,6),(4445,2,7),(5751,2,8),(5018,2,9),(5602,2,10),(5162,2,11),(5150,2,12),(3806,3,3),(6681,3,4),(4954,3,5),(5005,3,6),(5854,3,7),(4968,3,8),(5899,3,9),(5027,3,10),(5287,3,11),(5755,3,12),(0x638625,3,34),(0x10dd20,3,48),(0x34767b,3,58),(3238,4,4),(5212,4,5),(5393,4,6),(5089,4,7),(5239,4,8),(5450,4,9),(5870,4,10),(4366,4,11),(5570,4,12),(2798,5,5),(5627,5,6),(4996,5,7),(5569,5,8),(5371,5,9),(5525,5,10),(5225,5,11),(5457,5,12),(3257,6,6),(4145,6,7),(5599,6,8),(5270,6,9),(5268,6,10),(5248,6,11),(5646,6,12),(0x10fab2,6,35),(3788,7,7),(4968,7,8),(5723,7,9),(4967,7,10),(6701,7,11),(4733,7,12),(2778,8,8),(5321,8,9),(5487,8,10),(5235,8,11),(5457,8,12),(2909,9,9),(4726,9,10),(6182,9,11),(5686,9,12),(3597,10,10),(3156,10,11),(4772,10,12),(4217,11,11),(5428,11,12),(0x46717,11,47),(53471,11,48),(3220,12,12),(0xd9bcf,12,56),(0x72a4a,13,35),(12627,15,48),(0x7f890,16,48),(0x23993,16,52),(0x505d2,17,36),(0x474fd,17,58),(85143,18,47),(0x401a1,20,52),(15146,21,52),(0x32388,22,48),(9668,23,35),(0x594d3,26,34),(0x187df,28,47),(0x50450,30,35),(0x3d365,32,35),(0x3f60c,32,36),(0x5b71b,32,48),(0x4e755,33,34),(0x176333,33,35),(0xa46b7,33,52),(41616,33,53),(0x1a3d59,34,34),(0x6328b,34,45),(0xd045d,34,46),(0x1aa36,34,49),(0x19f7e6,34,55),(0x110d8c,34,56),(8528,35,38),(65022,35,41),(0x2ff0f3,35,43),(0xfa071,35,45),(0xd95c5,35,54),(0x7092a,35,57),(0x61e68,35,58),(6376,38,46),(12525,39,46),(11834,39,56),(1537,40,46),(4859,40,56),(16864,42,52),(0x66381,44,50),(0x676d4,44,52),(0x57dd6,45,48),(0x18d729,45,50),(0x111045,45,52),(0xbd46b,46,50),(0xe714b,46,53),(0x1a60b,47,49),(0x28039,47,50),(0x4dac9,47,51),(0xb02cc,47,55),(0x3ec64,48,48),(0x1fdb70,48,50),(0xa98f1,48,52),(0xfc56e,48,54),(0x9da35,50,52),(0x65ecd,50,54),(0x2a007f,50,58),(0x1127c8,51,58),(0xdb397,52,54),(0x1dbae,53,56),(0x1ff08,55,56),(0x426bc,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(294,![23,-21,-20,29,8,-14,-19,40,-14,6,-10,22,-10]),(17,![19,0,18,-26,-27,-1,8,-1,-1,0,-32,40,18]),(411,![14,-2,-40,-25,-29,17,15,14,17,22,-34,-37,-36]),(282,![22,-3,-22,4,4,-1,4,-9,-1,-2,-1,-15,40]),(554,![17,-7,-13,-4,-17,2,-10,19,2,15,-29,40,3]),(640,![40,-1,-33,23,17,-3,-33,8,-3,3,11,-25,20]),(304,![18,-10,6,-40,-23,2,-19,24,2,-15,27,-10,-27]),(60243,![1,0,-4,-2,-2,1,3,0,1,1,-3,-4,0])]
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
theorem conclusion : AffineWireTree.Solves t18744 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18744

namespace W113Vega13.C00.N18745
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18745
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18745.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xcf6a1e197973044e17e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x1f92dc8dc983cc9cdb6,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1300204040136020b04]⟩,⟨2,0xaba12ff2beb6c650a4c,0x1000120101100,[.raw 2 0x1fdf75f 10 0x130020136020b020406]⟩,⟨2,0x3d97e824e06e021fb5c,0x11021000011,[.raw 2 0x3d7dff5 10 0x136020130020b020406]⟩,⟨2,0xc6ccdae69ae4bddc66,0x11012000011,[.raw 2 0x3d77ff5 12 0x1360201340131012c020c08]⟩,⟨2,0xed1067f60a406c94526,0x1001010111200,[.raw 2 0x1f7757f 10 0x1310201340132012c06]⟩,⟨2,0x5a2d022c336f89737d2,0x21011000011,[.raw 2 0x3f75ff5 8 0x136020139022204]⟩,⟨2,0xb48a2dc88ff9dafb3b4,0x120100111100,[.raw 2 0x37df55f 8 0x13a020404012b02]⟩,⟨2,0x3383d21eef8a6140982,0x110101001012,[.raw 2 0x35ddf77 10 0x1340201380137013606]⟩,⟨2,0x41debe09f02bd620902,0x1001010112100,[.raw 2 0x1f775df 6 0x13102013402]⟩,⟨2,0x5100e1e9d11f8a1244a,0x1001012110100,[.raw 2 0x1f775df 10 0x1350131012d06013402]⟩,⟨2,0x3e9d660841129da62a,0x1001210110100,[.raw 2 0x1f775df 26 0xf370a360a3541323c2c02291e240a22021d3418018c15013402]⟩,⟨2,0x4de65fa3186b793f1ce,0x110121000011,[.raw 2 0x35ddff5 10 0x1360224020b06013102]⟩,⟨2,0x3644b5b23487cd8961e,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201350134013106]⟩,⟨2,0x4a57c2c514b08ec7bda,0x110102001011,[.raw 2 0x35dff75 10 0x1340201350131012d06]⟩,⟨2,0x50141457a13c9dfb9c0,0x110012001111,[.raw 2 0x35f7f55 10 0x1340131012d06013502]⟩,⟨2,0xff21ef4303519dd38ac,0x110100201100,[.raw 2 0x35dff5f 22 0x13a02012a01290128012701261421141a461901af11]⟩,⟨2,0x3a93823910141f9a3d8,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b02220401340131012c06]⟩,⟨2,0x93da9d6790cf7e0418,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0x2440fcc540a20a5b4a,0x1011010201011,[.raw 2 0x1d77f75 12 0x1340131012b022208012c02]⟩,⟨2,0x62140ecbba3b3c2552,0x1100100111102,[.raw 2 0x17df55f 8 0x138020b04013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18745.length) := [(0x2b41858d19d60ef8884c,1,33),(0x1ffade90540a85eb912,3,40),(0x43638001beec86b0360,13,47),(0xd59e4f01de9bce15384,13,49),(0x91b756b54d39d27aa00,14,14),(0x23a47c7560b109d093bc,14,45),(0x1736c6a164a6364e22ac,14,48),(0x7fec94d04f512312256,14,52),(0x10eaabdb86b17006f92,15,47),(0x110294254ee696cbcde6,15,49),(0x2b2eeddef9a89756a710,15,58),(0x457b6fd754442f1bb48,16,33),(0xd53e43b9f37b3a60260,16,47),(0x30b230e16c0bd78ee42,16,50),(0xe628ef957a2caa671f2,16,56),(0x57b21d9e4054c3f4948,21,35),(0xa359a9f2d81ea34252,21,44),(0x20635eccdeed7d4488f8,21,48),(0x8511e4c2d79cd573c2,21,52),(0x1ecd0ae9b7ce656416a,23,52),(0xa2a1b6d72efc77aa12a,24,58),(0x2e5db08ae5143e4b74be,25,47),(0x7184ff992e5c98325b6,25,53),(0xced8af87e93c9c5ad74,25,54),(0x1dd1c016b9ac2ad67170,25,56),(0x262b1fe408df40e0ceb4,26,49),(0x10b1f2509e6c46e80930,27,52),(0xf1626c53432cc819dec,27,58),(0x18155ffc1c559f18c7f8,29,51),(0x87ceef6608a3f3a73e0,30,58),(0x388b24d1f693923c7432,31,48),(0xf937d0de90745c94e7a,31,58),(0x87ceef6608a3f3a73e0,32,56),(0x11f41b03bca2ef107ac,32,58),(0x88cdcdd3949fa121988c,33,35),(0x94ebc60b880d2cf9768,33,36),(0x229a7e4b2333d59aaba2,33,52),(0x3aae24e1fe0febe023e,33,56),(0x259aa9a1bcb8f3c7014,33,57),(0x159ce122c69a737aac94,33,58),(0x8167dac4b65994ce188c,34,49),(0x3c676dcd91fc3b3581e,35,41),(0x160e31845d55159dca6,35,42),(0x41bd6be65b354799db1,38,47),(0x17110c4c624bbabc5b1,38,52),(0x1253ad5fbe6a3b27645,38,58),(0xe86f6f4cac450ad105,39,46),(0xbeb205b5a40d00954b,39,50),(0x254c570cd5b716be1ec,40,49),(0x9dd7373e00168f17e0,41,47),(0x2024e33e7ad4caf3b1c,41,54),(0x2db922abb4aa1ba2812,41,56),(0x29d6e003ec04186585c,41,58),(0x3f15171d22218df44a8,44,44),(0xe607fc1b7a83af29ccb,44,46),(0x615b6777abc8c2a8165,44,47),(0x5e7f765e09dd8c5f89,44,50),(0x45b725a77b97c25ef9bc,44,53),(0x12df06c50d41c6894220,45,50),(0x315eb737ba4f34d15c2e,46,46),(0x2122ab4aa2a6401fa21c,46,53),(0x849de86711de1415321,46,54),(0x142583ba7b2a92926693,47,55),(0x192bf63b5dc2b8094b75,48,48),(0xb32de204f373254fcf,48,50),(0x2843031d08d99bfe8720,53,53),(0x39c3edfe402faf19bdc,53,54),(0x2aded720b2bba5349468,54,54),(0x2af2120ee800e42a16f,55,55),(0x2a4aada4d0bb98116ed,56,56),(0x7fa2ddc442cc98f8586,56,57)]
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
theorem conclusion : AffineWireTree.Solves t18745 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18745

namespace W113Vega13.C00.N18746
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18746
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18746.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xbdfcc9e5608f255c17a,0x11021000011,[.raw 2 0x3d7dff5 10 0x1360201310224020b06]⟩,⟨2,0x19f48b42b2bf410821e2,0x11012000011,[.raw 2 0x3d77ff5 12 0x1360201340131012c020c08]⟩,⟨2,0x12bbf07b782b27cd9170,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1310224040136020b04]⟩,⟨2,0x42196100ed0ff0f57b2,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,0x21d56b47c75cacfb6bec,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x4c9e7fe92f1d96ba1cc2,0x1000120101100,[.raw 2 0x1fdf75f 17 0x13002053905310220021f021d040d0a0d]⟩,⟨2,0x15b73d8ea0197b9ab306,0x1001210110100,[.raw 2 0x1f775df 25 0x539053523320530232c0129021d1a18020f020d4615013402]⟩,⟨2,0x63e055a272ee54507c0,0x1001010110102,[.raw 2 0x1f775df 10 0x1380137013606013402]⟩,⟨2,0xf18af9e28b4abed946,0x1001012110100,[.raw 2 0x1f775df 10 0x131012c012b06013402]⟩,⟨2,0x1c3e27ab68dc8de2d0ea,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0x1f9bca4bee4a0e073e5e,0x100102111100,[.raw 2 0x37df55f 10 0x1340131012c06012b02]⟩,⟨2,0x34c1cddec411404c6bc,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1320201340131012c06]⟩,⟨2,0x251e90643020dddf0e2c,0x1011010001211,[.raw 2 0x1d77f75 10 0x1340132013106012c02]⟩,⟨2,0x316c7e9cce276043b06,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201350134013106]⟩,⟨2,0x9a339827347557f5ad6,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1350134013106012d02]⟩,⟨2,0x3d670a007790935f82a4,0x1001010200011,[.raw 2 0x1f77ff5 24 0x139020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x8aa6e2fc326c8fdb23a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩,⟨2,0x7e76ebc7c4c0d307c9e,0x110101001012,[.raw 2 0x35ddf77 10 0x1340201380137013606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18746.length) := [(0x1a32fde0ee3887586094,13,14),(0x65ad301a091b5351c5c,13,18),(0x1f4ed47b6374e7daa06c4,13,35),(0xd2d8b9912ebb40ea96bc,13,49),(0x85740ca6051ff51efcf0,13,52),(0x91b2095daa0a54c9cbc,13,55),(0x11495572b100b82ad7d4,14,14),(0x3bf87d8f4069bccd6a2,14,55),(0x3ba10ec2b7cc045f4804,15,35),(0x811cb7c4c29cd55021e4,15,48),(0x2462e2122fc87776e504,15,49),(0xf838e2c9712c2d03068,16,35),(0xf42624e7e1c41d7e924,16,49),(0x2b76ae8a4d147333b4b8,16,50),(0x7a2366000a56525b3cc,17,17),(0x147f8d7e9e3cb82ae858,17,29),(0x9bfed5659311e0eff546,17,47),(0x2d808f7edea7103a6794,18,26),(0xb25821dc2f07c6e63a4,18,29),(0x1384d7a37ce149d9e94,18,55),(0x1396eee21a5c40ac8816,18,56),(0x23aaac1899d96528e07c,19,56),(0x18472b5e051ddedf5f2c,20,35),(0x1c51408034036299e5ae,20,56),(0x8bc86ccd37fd3c241512,20,57),(0x11a9eaf288f5b724594,21,57),(0x66821d03d30d9909e0d8,22,48),(0xeea24ea104bfec2c61e,22,57),(0x1e5031abbf7c099dd808,23,57),(0x41340031791756956b9e,25,50),(0x3407d8315b396f07ff64,26,34),(0x4468d853d0d183f751a8,26,47),(0x4ce9645b891f32bc383a,26,50),(0x9a4119d1b692ae57d82,27,52),(0x1a503e6e69a904db1dec,27,57),(0x2598538652e2eb4762e8,28,57),(0x8eb401a27e68b53676c,29,29),(0x16150d4b0bc6d2ed66b0,30,35),(0x31b859dc64fa94f7a81e,31,50),(0x62653943d4f4e3ffb57c,32,32),(0xb75b03e6801f032f6bf2,32,48),(0x566e4423a6ead8c1dea,32,54),(0x1124d1eec58f31e0c33cc,33,34),(0x3f0fa350d2922100860,33,39),(0x16916010bacf8fa8166,33,40),(0x9bfd023e0e79dc7fe20,33,50),(0x3fef6528c7c8ed05d8a0,33,52),(0xafd7a2a8519607af624,33,53),(0x2cc1532b08900d38724,35,38),(0xb1324ad156547f73dee,35,41),(0xbc871a1424bb002e783,38,48),(0x2e7e03027d4bdde2152,38,52),(0x47f2356ddc1a3cffbcb,39,44),(0xfa567b425fbf7accad,39,45),(0x62ffa4890cbf20fb23a,39,48),(0x79a67c697333e8b0c3,39,57),(0xc7ddee391dc912bce19,40,49),(0x4dfc4e44a6d5812d019,40,52),(0x27053aadf767eda596d,41,57),(0x185c23c72b4cbd5d6f3,42,47),(0x1cea720b5756e6d51af,42,48),(0x759fa0c5e944116922,42,57),(0xa53b04b935b515eae806,44,47),(0x181827af35ca60296a8c,44,53),(0xedf2d2e32d768b44f3fb,45,50),(0xaf70d1abbdc1492880f,46,47),(0x408efe016ce40ee155cc,46,57),(0x63b02c61dcf4f59111b2,48,48),(0x10a14045223183ad98c4,50,56),(0x5addb1efbb97f0826ecd,53,53),(0x30cc1b18b83338a0c72,53,56),(0x33982d7e1989b22e49ca,54,54),(0x5f79e4d5e4e327f39de,55,55),(0x15d1cc0b4021d4d169fc,56,56)]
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
theorem conclusion : AffineWireTree.Solves t18746 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18746

namespace W113Vega13.C00.N18747
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18747
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18747.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x24f67,0x1001010111200,[.raw 2 0x1f7757f 10 0x1310201340132012c06]⟩,⟨2,25295,0x11021000011,[.raw 2 0x3d7dff5 10 0x136020130020b020406]⟩,⟨2,59860,0x1100120111100,[.raw 2 0x17df55f 10 0x130020b020406013602]⟩,⟨2,0x1d86e,0x11012000011,[.raw 2 0x3d77ff5 12 0x1360201340131012c020c08]⟩,⟨2,0x192d9,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x23bc1,0x1000120101100,[.raw 2 0x1fdf75f 10 0x130020136020b020406]⟩,⟨2,10301,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,45768,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,355,0x110012001111,[.raw 2 0x35f7f55 10 0x1340131012d06013502]⟩,⟨2,42417,0x110101002011,[.raw 2 0x35ddff5 6 0x13402013102]⟩,⟨2,95190,0x110101000211,[.raw 2 0x35ddff5 10 0x1340132012c06013102]⟩,⟨2,59122,0x110102001011,[.raw 2 0x35dff75 10 0x1340201350131012d06]⟩,⟨2,93373,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩,⟨2,35371,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1320201340131012c06]⟩,⟨2,11109,0x110010201111,[.raw 2 0x35f7f55 12 0x1340131012d022208013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18747.length) := [(1557,0,0),(1527,0,1),(1002,0,2),(2057,0,3),(1306,0,4),(1248,0,5),(2004,0,6),(2840,0,7),(1265,0,8),(1934,0,9),(1544,0,10),(2020,0,11),(3235,0,12),(0x1a9db6,0,52),(0x16ccb4,0,56),(1007,1,1),(2375,1,2),(1350,1,3),(1721,1,4),(2125,1,5),(2113,1,6),(1187,1,7),(2140,1,8),(1737,1,9),(1793,1,10),(1599,1,11),(1404,1,12),(1502,2,2),(1133,2,3),(1344,2,4),(1975,2,5),(2972,2,6),(749,2,7),(1975,2,8),(1789,2,9),(1794,2,10),(1092,2,11),(1664,2,12),(730,3,3),(1837,3,4),(2091,3,5),(1364,3,6),(2424,3,7),(2098,3,8),(1746,3,9),(2309,3,10),(1207,3,11),(767,3,12),(0x559bdd,3,34),(784,4,4),(1671,4,5),(2014,4,6),(2615,4,7),(1645,4,8),(1959,4,9),(2280,4,10),(1188,4,11),(1120,4,12),(801,5,5),(2205,5,6),(1959,5,7),(1598,5,8),(2031,5,9),(1617,5,10),(2147,5,11),(1959,5,12),(1065,6,6),(325,6,7),(2217,6,8),(1543,6,9),(1880,6,10),(1438,6,11),(2162,6,12),(1318,7,7),(1962,7,8),(1780,7,9),(1865,7,10),(2749,7,11),(1830,7,12),(797,8,8),(2016,8,9),(1617,8,10),(2115,8,11),(1957,8,12),(913,9,9),(1657,9,10),(2145,9,11),(1626,9,12),(1510,10,10),(720,10,11),(1866,10,12),(1464,11,11),(788,11,12),(1119,12,12),(0x35db7,12,33),(0xb8298,12,35),(0x10310e,12,46),(3747,12,54),(0x1ee7e,13,35),(0x5b1c1,13,49),(87518,13,50),(0x3a520,13,52),(0x246b4,15,35),(0x38e0a,15,48),(70262,16,35),(54934,16,48),(0x55c52,17,36),(96323,17,44),(453,17,46),(41726,18,25),(46967,18,46),(0x3c438,18,47),(73307,21,48),(68587,22,48),(0x803be,25,35),(55801,25,50),(0x50684,25,52),(0x272d2,26,49),(0x76f00,26,50),(95845,26,56),(64218,27,48),(0x2e0d5,30,48),(31726,31,48),(0x3e7b1,31,52),(29487,32,33),(0x2aaac,32,34),(0xde2e8,32,36),(0x41739,32,45),(0x3a2dc,32,47),(0x47cf2,32,52),(70538,32,55),(0x18a8f6,33,35),(22816,33,56),(0x10aaba,34,45),(0xa6030,34,46),(0x256826,34,49),(0x28a8b,34,54),(0x2f2d0,35,36),(0x1e33c,35,41),(0xbddc0,35,43),(0x184089,35,45),(0xff608,35,50),(0x2e2e6a,36,50),(0x142685,36,52),(0x72f57,44,52),(0x2358ca,45,50),(0xf0cf4,45,52),(0x51420,45,56),(0x2c616,46,48),(0x713d3,46,53),(0x7f27b,46,56),(4293,47,49),(80876,48,48),(0xbd395,48,50),(0x525a4,48,54),(0x68e6d,49,56),(0x97df5,50,56),(0x5bc44,52,52),(0x290f3,52,54),(0x3bac5,53,55),(0x312bf,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(766,![18,4,8,-21,-22,4,10,-7,4,5,-40,29,14]),(527,![25,-17,-39,12,4,-4,-29,40,-4,4,-6,23,-1]),(1137,![17,-15,-10,-40,-16,18,-4,3,18,-5,2,-27,-39]),(74435,![4,-1,0,0,-1,-1,1,0,-1,-1,1,-3,4]),(196,![39,-8,-3,-4,-6,-9,10,-2,-9,-7,14,-30,40]),(794,![27,-7,15,3,38,21,-39,-40,21,-13,5,15,4])]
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
theorem conclusion : AffineWireTree.Solves t18747 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18747

namespace W113Vega13.C00.N18748
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18748
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18748.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2a08c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1300204040136020b04]⟩,⟨2,0x27913,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,45069,0x1100120111100,[.raw 2 0x17df55f 10 0x130020b020406013602]⟩,⟨2,0x1a5e9,0x11021000011,[.raw 2 0x3d7dff5 10 0x136020130020b020406]⟩,⟨2,0x20917,0x1001010111200,[.raw 2 0x1f7757f 10 0x1310201340132012c06]⟩,⟨2,0x242e6,0x11012000011,[.raw 2 0x3d77ff5 12 0x1360201340131012c020c08]⟩,⟨2,21829,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131012c06]⟩,⟨2,86097,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013302]⟩,⟨2,55105,0x110201001011,[.raw 2 0x35fdf75 25 0x134020536053528320f302d2c01291422041d2018060d5515]⟩,⟨2,60954,0x110101002011,[.raw 2 0x35ddff5 6 0x13402013102]⟩,⟨2,7101,0x1011010001211,[.raw 2 0x1d77f75 10 0x1340132013106012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18748.length) := [(2142,0,0),(5755,0,1),(6042,0,2),(4479,0,3),(5319,0,4),(5563,0,5),(5018,0,6),(4669,0,7),(5563,0,8),(4798,0,9),(5725,0,10),(5216,0,11),(4530,0,12),(0x143e52,0,34),(2369,1,1),(4574,1,2),(5777,1,3),(5158,1,4),(4928,1,5),(5165,1,6),(5970,1,7),(5020,1,8),(5617,1,9),(4990,1,10),(5267,1,11),(5085,1,12),(0x4d7a0,1,17),(0x18b38,1,18),(0x3e9b5,1,49),(1816,2,2),(6756,2,3),(5925,2,4),(5443,2,5),(4428,2,6),(5677,2,7),(5463,2,8),(6294,2,9),(4432,2,10),(5238,2,11),(4743,2,12),(1624,3,3),(4138,3,4),(5327,3,5),(6287,3,6),(4470,3,7),(5296,3,8),(4466,3,9),(5401,3,10),(5235,3,11),(5534,3,12),(0x22abf,3,36),(2003,4,4),(4846,4,5),(6236,4,6),(5689,4,7),(4803,4,8),(4971,4,9),(5096,4,10),(5163,4,11),(5446,4,12),(0x42c0e3,4,34),(2192,5,5),(5727,5,6),(6255,5,7),(4371,5,8),(4844,5,9),(5726,5,10),(5231,5,11),(5874,5,12),(1995,6,6),(5266,6,7),(5684,6,8),(5781,6,9),(5158,6,10),(5221,6,11),(4057,6,12),(1466,7,7),(6263,7,8),(5023,7,9),(4879,7,10),(5238,7,11),(5882,7,12),(2179,8,8),(4851,8,9),(5711,8,10),(5196,8,11),(5887,8,12),(2169,9,9),(6003,9,10),(5228,9,11),(6001,9,12),(2090,10,10),(5239,10,11),(4994,10,12),(2607,11,11),(5237,11,12),(0x3dea4,11,17),(30804,11,39),(0x3cb81,11,47),(1074,12,12),(0x10dcef,12,33),(0x3bbfe7,12,49),(0x1b4acb,12,52),(13061,13,18),(0xa8b31,13,35),(0x25560,13,50),(15389,13,55),(0x3438d,14,35),(52927,14,52),(0xba63e,15,48),(0x702ef,16,35),(5390,16,48),(34564,16,52),(24282,17,26),(0x601fc,17,36),(0x4ec04,17,44),(67941,17,52),(0x2728c,18,34),(0x240a1,18,47),(0x65ccb,21,35),(0x3107e,21,55),(68972,23,35),(58586,25,49),(0x299ad,25,50),(0x4c4b7,25,55),(0x594db,26,34),(6032,26,38),(572,26,39),(27376,26,49),(0x35141,26,51),(94658,27,35),(75896,30,55),(94399,31,52),(21881,32,33),(0x457df,32,36),(0x2f93c,32,44),(8104,32,48),(0x34948,32,55),(0x113298,33,34),(0x7c26d,33,55),(0x37894,34,34),(0x33a081,34,36),(0x62855,34,48),(39385,35,40),(45884,35,41),(0x1711e9,35,45),(0x2456c,35,46),(0x4d386,35,50),(59187,35,54),(43353,36,55),(35599,39,46),(14172,39,48),(12719,41,55),(0x60621,44,50),(96952,44,52),(0x22734,44,55),(0x20f106,45,50),(0x1fbd96,45,52),(31000,46,47),(11353,47,47),(78027,47,49),(0x453ec,47,50),(0x1b74a3,48,50),(0x5febf,48,52),(0x1371fe,48,54),(0x320da,52,52),(0x3f699,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1151,![17,-11,-10,-23,-36,9,22,0,9,22,-40,0,-11]),(1241,![15,1,-13,11,13,7,3,-28,7,4,-13,0,40]),(634,![10,-13,-39,40,23,11,-32,13,11,28,-15,0,-35]),(259,![25,-17,-11,18,-10,-28,12,40,-28,0,5,0,23])]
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
theorem conclusion : AffineWireTree.Solves t18748 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18748

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve18748 : AffineWireTree.Solves t18748 goal := N18748.conclusion
theorem solve18747 : AffineWireTree.Solves t18747 goal := N18747.conclusion
theorem solve18746 : AffineWireTree.Solves t18746 goal := N18746.conclusion
theorem solve18745 : AffineWireTree.Solves t18745 goal := N18745.conclusion
theorem solve18744 : AffineWireTree.Solves t18744 goal := N18744.conclusion
theorem solve18743 : AffineWireTree.Solves t18743 goal := AffineWireTree.combine t18743 l18743 goal solve18744 solve18745
theorem solve18742 : AffineWireTree.Solves t18742 goal := AffineWireTree.combine t18742 l18742 goal solve18743 solve18746
theorem solve18741 : AffineWireTree.Solves t18741 goal := AffineWireTree.combine t18741 l18741 goal solve18742 solve18747
theorem solve18740 : AffineWireTree.Solves t18740 goal := AffineWireTree.combine t18740 l18740 goal solve18741 solve18748
theorem solve18739 : AffineWireTree.Solves t18739 goal := N18739.conclusion
theorem solve18738 : AffineWireTree.Solves t18738 goal := N18738.conclusion
theorem solve18737 : AffineWireTree.Solves t18737 goal := AffineWireTree.combine t18737 l18737 goal solve18738 solve18739
theorem solve18736 : AffineWireTree.Solves t18736 goal := N18736.conclusion
theorem solve18735 : AffineWireTree.Solves t18735 goal := AffineWireTree.combine t18735 l18735 goal solve18736 solve18737
theorem solve18734 : AffineWireTree.Solves t18734 goal := AffineWireTree.combine t18734 l18734 goal solve18735 solve18740
theorem solve18733 : AffineWireTree.Solves t18733 goal := N18733.conclusion
theorem solve18732 : AffineWireTree.Solves t18732 goal := AffineWireTree.combine t18732 l18732 goal solve18733 solve18734
theorem solve18731 : AffineWireTree.Solves t18731 goal := N18731.conclusion
theorem solve18730 : AffineWireTree.Solves t18730 goal := N18730.conclusion
theorem solve18729 : AffineWireTree.Solves t18729 goal := AffineWireTree.combine t18729 l18729 goal solve18730 solve18731
theorem solve18728 : AffineWireTree.Solves t18728 goal := N18728.conclusion
theorem solve18727 : AffineWireTree.Solves t18727 goal := AffineWireTree.combine t18727 l18727 goal solve18728 solve18729
theorem solve18726 : AffineWireTree.Solves t18726 goal := N18726.conclusion
theorem solve18725 : AffineWireTree.Solves t18725 goal := AffineWireTree.combine t18725 l18725 goal solve18726 solve18727
theorem solve18724 : AffineWireTree.Solves t18724 goal := N18724.conclusion
theorem solve18723 : AffineWireTree.Solves t18723 goal := AffineWireTree.combine t18723 l18723 goal solve18724 solve18725
theorem solve18722 : AffineWireTree.Solves t18722 goal := N18722.conclusion
theorem solve18721 : AffineWireTree.Solves t18721 goal := AffineWireTree.combine t18721 l18721 goal solve18722 solve18723
theorem solve18720 : AffineWireTree.Solves t18720 goal := N18720.conclusion
theorem solve18719 : AffineWireTree.Solves t18719 goal := N18719.conclusion
theorem solve18718 : AffineWireTree.Solves t18718 goal := N18718.conclusion
theorem solve18717 : AffineWireTree.Solves t18717 goal := N18717.conclusion
theorem solve18716 : AffineWireTree.Solves t18716 goal := AffineWireTree.combine t18716 l18716 goal solve18717 solve18718
theorem solve18715 : AffineWireTree.Solves t18715 goal := N18715.conclusion
theorem solve18714 : AffineWireTree.Solves t18714 goal := N18714.conclusion
theorem solve18713 : AffineWireTree.Solves t18713 goal := AffineWireTree.combine t18713 l18713 goal solve18714 solve18715
theorem solve18712 : AffineWireTree.Solves t18712 goal := AffineWireTree.combine t18712 l18712 goal solve18713 solve18716
theorem solve18711 : AffineWireTree.Solves t18711 goal := AffineWireTree.combine t18711 l18711 goal solve18712 solve18719
theorem solve18710 : AffineWireTree.Solves t18710 goal := AffineWireTree.combine t18710 l18710 goal solve18711 solve18720
theorem solve18709 : AffineWireTree.Solves t18709 goal := N18709.conclusion
theorem solve18708 : AffineWireTree.Solves t18708 goal := N18708.conclusion
theorem solve18707 : AffineWireTree.Solves t18707 goal := AffineWireTree.combine t18707 l18707 goal solve18708 solve18709
theorem solve18706 : AffineWireTree.Solves t18706 goal := AffineWireTree.combine t18706 l18706 goal solve18707 solve18710
theorem solve18705 : AffineWireTree.Solves t18705 goal := AffineWireTree.combine t18705 l18705 goal solve18706 solve18721
theorem solve18704 : AffineWireTree.Solves t18704 goal := N18704.conclusion
theorem solve18703 : AffineWireTree.Solves t18703 goal := N18703.conclusion
theorem solve18702 : AffineWireTree.Solves t18702 goal := N18702.conclusion
theorem solve18701 : AffineWireTree.Solves t18701 goal := AffineWireTree.combine t18701 l18701 goal solve18702 solve18703
theorem solve18700 : AffineWireTree.Solves t18700 goal := AffineWireTree.combine t18700 l18700 goal solve18701 solve18704
theorem solve18699 : AffineWireTree.Solves t18699 goal := N18699.conclusion
theorem solve18698 : AffineWireTree.Solves t18698 goal := N18698.conclusion
theorem solve18697 : AffineWireTree.Solves t18697 goal := AffineWireTree.combine t18697 l18697 goal solve18698 solve18699
theorem solve18696 : AffineWireTree.Solves t18696 goal := AffineWireTree.combine t18696 l18696 goal solve18697 solve18700
theorem solve18695 : AffineWireTree.Solves t18695 goal := N18695.conclusion
theorem solve18694 : AffineWireTree.Solves t18694 goal := AffineWireTree.combine t18694 l18694 goal solve18695 solve18696
theorem solve18693 : AffineWireTree.Solves t18693 goal := N18693.conclusion
theorem solve18692 : AffineWireTree.Solves t18692 goal := N18692.conclusion
theorem solve18691 : AffineWireTree.Solves t18691 goal := N18691.conclusion
theorem solve18690 : AffineWireTree.Solves t18690 goal := AffineWireTree.combine t18690 l18690 goal solve18691 solve18692
theorem solve18689 : AffineWireTree.Solves t18689 goal := AffineWireTree.combine t18689 l18689 goal solve18690 solve18693
theorem solve18688 : AffineWireTree.Solves t18688 goal := N18688.conclusion
theorem solve18687 : AffineWireTree.Solves t18687 goal := N18687.conclusion
theorem solve18686 : AffineWireTree.Solves t18686 goal := N18686.conclusion
theorem solve18685 : AffineWireTree.Solves t18685 goal := AffineWireTree.combine t18685 l18685 goal solve18686 solve18687
theorem solve18684 : AffineWireTree.Solves t18684 goal := AffineWireTree.combine t18684 l18684 goal solve18685 solve18688
theorem solve18683 : AffineWireTree.Solves t18683 goal := N18683.conclusion
theorem solve18682 : AffineWireTree.Solves t18682 goal := N18682.conclusion
theorem solve18681 : AffineWireTree.Solves t18681 goal := AffineWireTree.combine t18681 l18681 goal solve18682 solve18683
theorem solve18680 : AffineWireTree.Solves t18680 goal := N18680.conclusion
theorem solve18679 : AffineWireTree.Solves t18679 goal := N18679.conclusion
theorem solve18678 : AffineWireTree.Solves t18678 goal := AffineWireTree.combine t18678 l18678 goal solve18679 solve18680
theorem solve18677 : AffineWireTree.Solves t18677 goal := AffineWireTree.combine t18677 l18677 goal solve18678 solve18681
theorem solve18676 : AffineWireTree.Solves t18676 goal := AffineWireTree.combine t18676 l18676 goal solve18677 solve18684
theorem solve18675 : AffineWireTree.Solves t18675 goal := AffineWireTree.combine t18675 l18675 goal solve18676 solve18689
theorem solve18674 : AffineWireTree.Solves t18674 goal := AffineWireTree.combine t18674 l18674 goal solve18675 solve18694
theorem solve18673 : AffineWireTree.Solves t18673 goal := N18673.conclusion
theorem solve18672 : AffineWireTree.Solves t18672 goal := N18672.conclusion
theorem solve18671 : AffineWireTree.Solves t18671 goal := AffineWireTree.combine t18671 l18671 goal solve18672 solve18673
theorem solve18670 : AffineWireTree.Solves t18670 goal := AffineWireTree.combine t18670 l18670 goal solve18671 solve18674
theorem solve18669 : AffineWireTree.Solves t18669 goal := AffineWireTree.combine t18669 l18669 goal solve18670 solve18705
theorem solve18668 : AffineWireTree.Solves t18668 goal := AffineWireTree.combine t18668 l18668 goal solve18669 solve18732
theorem solve18667 : AffineWireTree.Solves t18667 goal := N18667.conclusion
theorem solve18666 : AffineWireTree.Solves t18666 goal := N18666.conclusion
theorem solve18665 : AffineWireTree.Solves t18665 goal := N18665.conclusion
theorem solve18664 : AffineWireTree.Solves t18664 goal := AffineWireTree.combine t18664 l18664 goal solve18665 solve18666
theorem solve18663 : AffineWireTree.Solves t18663 goal := AffineWireTree.combine t18663 l18663 goal solve18664 solve18667
theorem solve18662 : AffineWireTree.Solves t18662 goal := N18662.conclusion
theorem solve18661 : AffineWireTree.Solves t18661 goal := AffineWireTree.combine t18661 l18661 goal solve18662 solve18663
theorem solve18660 : AffineWireTree.Solves t18660 goal := N18660.conclusion
theorem solve18659 : AffineWireTree.Solves t18659 goal := AffineWireTree.combine t18659 l18659 goal solve18660 solve18661
theorem solve18658 : AffineWireTree.Solves t18658 goal := N18658.conclusion
theorem solve18657 : AffineWireTree.Solves t18657 goal := N18657.conclusion
theorem solve18656 : AffineWireTree.Solves t18656 goal := AffineWireTree.combine t18656 l18656 goal solve18657 solve18658
theorem solve18655 : AffineWireTree.Solves t18655 goal := N18655.conclusion
theorem solve18654 : AffineWireTree.Solves t18654 goal := N18654.conclusion
theorem solve18653 : AffineWireTree.Solves t18653 goal := AffineWireTree.combine t18653 l18653 goal solve18654 solve18655
theorem solve18652 : AffineWireTree.Solves t18652 goal := N18652.conclusion
theorem solve18651 : AffineWireTree.Solves t18651 goal := AffineWireTree.combine t18651 l18651 goal solve18652 solve18653
theorem solve18650 : AffineWireTree.Solves t18650 goal := N18650.conclusion
theorem solve18649 : AffineWireTree.Solves t18649 goal := AffineWireTree.combine t18649 l18649 goal solve18650 solve18651
theorem solve18648 : AffineWireTree.Solves t18648 goal := N18648.conclusion
theorem solve18647 : AffineWireTree.Solves t18647 goal := N18647.conclusion
theorem solve18646 : AffineWireTree.Solves t18646 goal := AffineWireTree.combine t18646 l18646 goal solve18647 solve18648
theorem solve18645 : AffineWireTree.Solves t18645 goal := N18645.conclusion
theorem solve18644 : AffineWireTree.Solves t18644 goal := AffineWireTree.combine t18644 l18644 goal solve18645 solve18646
theorem solve18643 : AffineWireTree.Solves t18643 goal := AffineWireTree.combine t18643 l18643 goal solve18644 solve18649
theorem solve18642 : AffineWireTree.Solves t18642 goal := AffineWireTree.combine t18642 l18642 goal solve18643 solve18656
theorem solve18641 : AffineWireTree.Solves t18641 goal := AffineWireTree.combine t18641 l18641 goal solve18642 solve18659
theorem solve18640 : AffineWireTree.Solves t18640 goal := AffineWireTree.combine t18640 l18640 goal solve18641 solve18668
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
    have v8832 : Valid t8832 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e8832 : evalLinear l8832 x = signedMass w 5771 := eval_mask w 5771 l8832 (by decide +kernel)
    have v11714 : Valid t11714 x := by
      refine push_valid 38 t8832 ⟨negLinear l8832, true⟩ x v8832 ?_
      change 0 < evalLinear (negLinear l8832) x
      rw [evalLinear_neg, e8832]
      exact neg_pos.mpr (hneg 5771 (by decide))
    have e11714 : evalLinear l11714 x = signedMass w 4920 := eval_mask w 4920 l11714 (by decide +kernel)
    have v12104 : Valid t12104 x := by
      refine push_valid 38 t11714 ⟨negLinear l11714, true⟩ x v11714 ?_
      change 0 < evalLinear (negLinear l11714) x
      rw [evalLinear_neg, e11714]
      exact neg_pos.mpr (hneg 4920 (by decide))
    have e12104 : evalLinear l12104 x = signedMass w 7512 := eval_mask w 7512 l12104 (by decide +kernel)
    have v15748 : Valid t15748 x := by
      refine push_valid 38 t12104 ⟨negLinear l12104, true⟩ x v12104 ?_
      change 0 < evalLinear (negLinear l12104) x
      rw [evalLinear_neg, e12104]
      exact neg_pos.mpr (hneg 7512 (by decide))
    have e15748 : evalLinear l15748 x = signedMass w 3409 := eval_mask w 3409 l15748 (by decide +kernel)
    have v17512 : Valid t17512 x := by
      refine push_valid 38 t15748 ⟨negLinear l15748, true⟩ x v15748 ?_
      change 0 < evalLinear (negLinear l15748) x
      rw [evalLinear_neg, e15748]
      exact neg_pos.mpr (hneg 3409 (by decide))
    have e17512 : evalLinear l17512 x = signedMass w 3667 := eval_mask w 3667 l17512 (by decide +kernel)
    have v18638 : Valid t18638 x := by
      refine push_valid 38 t17512 ⟨negLinear l17512, true⟩ x v17512 ?_
      change 0 < evalLinear (negLinear l17512) x
      rw [evalLinear_neg, e17512]
      exact neg_pos.mpr (hneg 3667 (by decide))
    have e18638 : evalLinear l18638 x = signedMass w 4796 := eval_mask w 4796 l18638 (by decide +kernel)
    have v18639 : Valid t18639 x := by
      refine push_valid 38 t18638 ⟨l18638, false⟩ x v18638 ?_
      change 0 ≤ evalLinear l18638 x
      rw [e18638]
      exact hpos 4796 (by decide)
    have e18639 : evalLinear l18639 x = signedMass w 5767 := eval_mask w 5767 l18639 (by decide +kernel)
    have v18640 : Valid t18640 x := by
      refine push_valid 38 t18639 ⟨l18639, false⟩ x v18639 ?_
      change 0 ≤ evalLinear l18639 x
      rw [e18639]
      exact hpos 5767 (by decide)
    exact solve18640 x (fun j => hw.nonneg _) (weights_mass w hw) v18640
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
