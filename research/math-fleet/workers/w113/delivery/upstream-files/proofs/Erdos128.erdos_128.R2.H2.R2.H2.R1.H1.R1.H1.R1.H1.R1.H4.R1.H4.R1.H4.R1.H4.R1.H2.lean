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
def t18749 := AffineClosure.negative t18639 l18639
def l18749 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t18750 := AffineClosure.positive t18749 l18749
def l18750 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,-1]
def t18751 := AffineClosure.positive t18750 l18750
def l18751 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t18752 := AffineClosure.positive t18751 l18751
def l18752 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,-1]
def t18753 := AffineClosure.positive t18752 l18752
def l18753 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,-1,1,1,-1,1]
def t18754 := AffineClosure.positive t18753 l18753
def l18754 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t18755 := AffineClosure.positive t18754 l18754
def t18756 := AffineClosure.negative t18754 l18754
def l18756 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t18757 := AffineClosure.positive t18756 l18756
def t18758 := AffineClosure.negative t18756 l18756
def t18759 := AffineClosure.negative t18753 l18753
def t18760 := AffineClosure.negative t18752 l18752
def l18760 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t18761 := AffineClosure.positive t18760 l18760
def l18761 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,-1,1,1]
def t18762 := AffineClosure.positive t18761 l18761
def l18762 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18763 := AffineClosure.positive t18762 l18762
def t18764 := AffineClosure.negative t18762 l18762
def t18765 := AffineClosure.negative t18761 l18761
def t18766 := AffineClosure.negative t18760 l18760
def t18767 := AffineClosure.negative t18751 l18751
def l18767 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t18768 := AffineClosure.positive t18767 l18767
def t18769 := AffineClosure.negative t18767 l18767
def t18770 := AffineClosure.negative t18750 l18750
def l18770 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t18771 := AffineClosure.positive t18770 l18770
def t18772 := AffineClosure.negative t18770 l18770
def l18772 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t18773 := AffineClosure.positive t18772 l18772
def t18774 := AffineClosure.negative t18772 l18772
def t18775 := AffineClosure.negative t18749 l18749
def l18775 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t18776 := AffineClosure.positive t18775 l18775
def l18776 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t18777 := AffineClosure.positive t18776 l18776
def t18778 := AffineClosure.negative t18776 l18776
def t18779 := AffineClosure.negative t18775 l18775
def l18779 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t18780 := AffineClosure.positive t18779 l18779
def l18780 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t18781 := AffineClosure.positive t18780 l18780
def l18781 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t18782 := AffineClosure.positive t18781 l18781
def t18783 := AffineClosure.negative t18781 l18781
def t18784 := AffineClosure.negative t18780 l18780
def t18785 := AffineClosure.negative t18779 l18779
def l18785 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t18786 := AffineClosure.positive t18785 l18785
def t18787 := AffineClosure.negative t18785 l18785
def l18787 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t18788 := AffineClosure.positive t18787 l18787
def l18788 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t18789 := AffineClosure.positive t18788 l18788
def l18789 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t18790 := AffineClosure.positive t18789 l18789
def l18790 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t18791 := AffineClosure.positive t18790 l18790
def t18792 := AffineClosure.negative t18790 l18790
def t18793 := AffineClosure.negative t18789 l18789
def t18794 := AffineClosure.negative t18788 l18788
def l18794 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,1]
def t18795 := AffineClosure.positive t18794 l18794
def t18796 := AffineClosure.negative t18794 l18794
def l18796 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t18797 := AffineClosure.positive t18796 l18796
def t18798 := AffineClosure.negative t18796 l18796
def t18799 := AffineClosure.negative t18787 l18787
def l18799 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t18800 := AffineClosure.positive t18799 l18799
def l18800 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,1]
def t18801 := AffineClosure.positive t18800 l18800
def l18801 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,1,-1,1]
def t18802 := AffineClosure.positive t18801 l18801
def t18803 := AffineClosure.negative t18801 l18801
def t18804 := AffineClosure.negative t18800 l18800
def t18805 := AffineClosure.negative t18799 l18799
end W113Vega13.C00

namespace W113Vega13.C00.N18755
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18755
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18755.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,15743,0x100120111100,[.raw 2 0x37df55f 12 0x13601320130020408012b02]⟩,⟨2,0x202e9,0x1000120101100,[.raw 2 0x1fdf75f 12 0x1300201360132012b020408]⟩,⟨2,0x1cbf0,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,77953,0x1001010110200,[.raw 2 0x1f775ff 8 0x135020138020004]⟩,⟨2,31485,0x1001010110201,[.raw 2 0x1f775fd 8 0x135020004013802]⟩,⟨2,0x18e13,0x100102111100,[.raw 2 0x37df55f 25 0x5340a3205310530052d0a2c04210220021202111e15012b02]⟩,⟨2,91633,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b0205340a3205310530052d0a2c04210220021202111e15]⟩,⟨2,16472,0x1011010200110,[.raw 2 0x1d77fd7 10 0x1370201040132020004]⟩,⟨2,0x1d8ea,0x110101001210,[.raw 2 0x35ddf77 8 0x138020135020004]⟩,⟨2,39340,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x1300205363c230620021e0e1d021c021a021904160413040d2d17]⟩,⟨2,31915,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13002040401360132012b06]⟩,⟨2,6256,0x110101001211,[.raw 2 0x35ddf75 8 0x138020004013502]⟩,⟨2,94581,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,95328,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13302013202]⟩,⟨2,26760,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18755.length) := [(7744,0,0),(14841,0,1),(14304,0,2),(15029,0,3),(14478,0,4),(14046,0,5),(14647,0,6),(13893,0,7),(15096,0,8),(13625,0,9),(13852,0,10),(14660,0,11),(14792,0,12),(0x1fe94f,0,34),(0xdb74b,0,36),(7394,1,1),(13866,1,2),(14102,1,3),(14557,1,4),(14432,1,5),(14137,1,6),(14581,1,7),(14465,1,8),(15144,1,9),(13892,1,10),(13551,1,11),(14993,1,12),(13361,1,18),(0x4b16b,1,46),(0x4e556,1,55),(7070,2,2),(13751,2,3),(13980,2,4),(14546,2,5),(14126,2,6),(15261,2,7),(13721,2,8),(14763,2,9),(15090,2,10),(14284,2,11),(14676,2,12),(0x18db8b,2,34),(7013,3,3),(14223,3,4),(14624,3,5),(13586,3,6),(14906,3,7),(14379,3,8),(15373,3,9),(14217,3,10),(14227,3,11),(14683,3,12),(0x3aef9,3,48),(0xfbb4c,3,50),(7062,4,4),(14346,4,5),(14029,4,6),(14303,4,7),(15111,4,8),(15164,4,9),(13712,4,10),(14626,4,11),(14408,4,12),(7159,5,5),(14488,5,6),(13907,5,7),(15090,5,8),(14329,5,9),(14198,5,10),(14792,5,11),(13930,5,12),(7108,6,6),(15658,6,7),(13066,6,8),(14675,6,9),(14949,6,10),(13995,6,11),(15309,6,12),(7021,7,7),(14283,7,8),(12426,7,9),(15083,7,10),(15067,7,11),(14323,7,12),(7267,8,8),(16376,8,9),(13192,8,10),(13447,8,11),(14293,8,12),(7297,9,9),(13231,9,10),(14308,9,11),(13050,9,12),(7628,10,10),(15844,10,11),(14468,10,12),(6737,11,11),(14266,11,12),(0x7a063,11,51),(7574,12,12),(0x2d78e,12,14),(0xd56ad,12,48),(0xbafc1,12,51),(0x6ac5c,12,52),(0x1276d6,12,53),(0x14adf1,13,35),(0x685f7,13,51),(0x39134,16,35),(0x2df41,16,48),(96113,17,48),(47872,17,50),(0x38d9a,18,34),(96165,18,36),(0x1df1a,18,50),(0x31a06,18,52),(0x412cd,22,48),(0x2291d,24,50),(16256,26,53),(13144,28,48),(0x64ce2,29,35),(42646,29,50),(0x505f4,31,48),(41885,32,34),(0x36b22,32,48),(0x6717d,32,50),(0x3a92c,32,56),(7777,33,33),(0x15fc53,33,34),(85917,33,48),(0x55859,33,56),(0x19ee3b,34,46),(0x35e587,34,49),(0x32384,34,53),(0xb0c34,34,55),(0x2b673f,35,36),(0xa831e,35,51),(29344,35,54),(0xbfe92,35,56),(0x18a088,36,55),(0x564b1,43,51),(0x932a5,43,54),(0x29fcd,44,56),(0x84b43,45,56),(2150,46,47),(0x72c1e,46,51),(4530,46,52),(0x27b1b,46,56),(0x7f70f,47,53),(0x37fe8,47,54),(0x9740d,48,51),(0x2de77,48,56),(0x17c1b5,50,55),(9285,51,53),(0x20168,51,54),(0x1a9e0,52,54),(0x8e9b0,52,55),(0x4ce38,54,56),(74229,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(470,![3,-21,-8,4,12,9,-11,-4,9,0,40,-35,-21]),(29634,![1,-3,-2,2,-1,-1,0,4,-2,0,1,3,0]),(7340,![0,1,-3,-2,-4,1,2,2,1,-1,-1,-1,-2]),(914,![40,2,-21,9,1,-2,-19,-8,29,12,-18,-3,7]),(885,![9,37,-1,-5,1,-11,17,1,-3,1,-40,-7,36]),(91332,![1,-2,0,4,4,-2,-1,0,0,1,-1,3,2]),(310,![15,-7,6,-4,-16,-10,16,24,-28,-40,27,16,24]),(421,![14,-4,-20,-8,-28,-16,-5,1,40,2,1,23,6]),(266,![20,-15,-24,-24,-7,12,-31,34,-25,40,2,-16,19])]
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
theorem conclusion : AffineWireTree.Solves t18755 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18755

namespace W113Vega13.C00.N18757
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18757
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18757.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x386e3,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,21233,0x1000120101100,[.raw 2 0x1fdf75f 17 0x13002053805340220021f021d040d0a0d]⟩,⟨2,93094,0x100120111100,[.raw 2 0x37df55f 27 0x5380f360535053414320a300a2404210218020f020d1417012b02]⟩,⟨2,0x4bcbc,0x1001010200110,[.raw 2 0x1f77fd7 10 0x139020132020a020006]⟩,⟨2,2407,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13102240401360132012b06]⟩,⟨2,87444,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020f3205310530052e052d052c0421022004111e13]⟩,⟨2,0x1ded9,0x100102111100,[.raw 2 0x37df55f 23 0xf3205310530052e052d052c0421022004111e13012b02]⟩,⟨2,55214,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,4588,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13302013202]⟩,⟨2,33460,0x1211010000111,[.raw 2 0x1d77fd5 8 0x136020c04013202]⟩,⟨2,38376,0x1011010201011,[.raw 2 0x1d77f75 12 0x1330132012b022208012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18757.length) := [(25702,0,0),(51111,0,1),(50593,0,2),(51077,0,3),(50863,0,4),(51124,0,5),(51370,0,6),(51043,0,7),(51147,0,8),(51030,0,9),(50788,0,10),(50862,0,11),(51462,0,12),(0x5c3e4,0,15),(25549,1,1),(50435,1,2),(51061,1,3),(50908,1,4),(51534,1,5),(50603,1,6),(51103,1,7),(50922,1,8),(52025,1,9),(50383,1,10),(50979,1,11),(50994,1,12),(0xdf639,1,52),(25055,2,2),(51022,2,3),(51320,2,4),(52094,2,5),(50281,2,6),(51524,2,7),(49960,2,8),(52695,2,9),(50502,2,10),(51121,2,11),(51116,2,12),(25516,3,3),(51099,3,4),(51066,3,5),(51087,3,6),(51080,3,7),(51103,3,8),(51094,3,9),(51046,3,10),(51075,3,11),(51076,3,12),(0x1cefb,3,24),(0x64218,3,50),(0x12b66c,3,54),(0x466e14,3,56),(25620,4,4),(51027,4,5),(51065,4,6),(51112,4,7),(50914,4,8),(50881,4,9),(51333,4,10),(51161,4,11),(51025,4,12),(25175,5,5),(51224,5,6),(50742,5,7),(51819,5,8),(50124,5,9),(51559,5,10),(51190,5,11),(50596,5,12),(0x1fb15,5,48),(25923,6,6),(51357,6,7),(50541,6,8),(50780,6,9),(51176,6,10),(50814,6,11),(52114,6,12),(25484,7,7),(51218,7,8),(50381,7,9),(51440,7,10),(51117,7,11),(51036,7,12),(25412,8,8),(52425,8,9),(50107,8,10),(50871,8,11),(51215,8,12),(25063,9,9),(51468,9,10),(51338,9,11),(49814,9,12),(25562,10,10),(51054,10,11),(51637,10,12),(25569,11,11),(50910,11,12),(0x1f5b3,11,56),(25879,12,12),(0x35b7a,12,17),(0x6a882,12,18),(0x2dce2f,12,52),(1238,13,35),(74050,13,51),(0x49580,14,34),(2933,15,45),(0x4f7ec,15,48),(0x82afa,15,51),(0x80221,16,48),(15141,18,29),(0x2c446,18,33),(0x74aea,18,48),(0x5ae83,18,56),(0x4bb22,22,33),(26474,23,48),(0x92c97,24,50),(0x3b0b8,26,48),(0x1ac30,28,48),(0x5811e,28,50),(60132,29,33),(0xfc0c8,29,34),(7278,29,35),(0x95fc9,29,50),(0x368fa,29,51),(0x2df61,29,52),(8051,29,56),(0x5d7be,30,51),(0x71edb,31,48),(9112,32,33),(0x1fa95,32,48),(0x1bb090,32,50),(0x55a42,32,54),(0x7eff2,33,34),(0x80efc,33,35),(0x3deaa,33,48),(0x6c15c,33,50),(0x73585,33,54),(7910,33,55),(0x19718,34,43),(0x20aab1,34,53),(0x80882,34,56),(25433,35,38),(0x2d45e7,35,48),(0x2005e2,35,53),(0x5ac5da,36,53),(63907,36,55),(8298,38,51),(16866,40,54),(6578,41,51),(0x9e4af,43,52),(0xdf6ba,43,56),(85777,45,45),(82601,45,54),(0x1f60b,45,55),(0x760a6,47,52),(0xa067e,48,50),(0xa0446,50,51),(0x13b0bb,50,54),(0x10c4b7,50,56),(0x5cce4,51,53),(0x696c5,52,56),(0xd4aa2,52,57),(0xbb1e6,54,56),(0x100b96,55,56),(0x38165,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x24f2f,![2,-3,-1,0,-2,2,0,-1,1,0,4,-3,-3]),(29081,![2,-1,1,0,-3,1,0,0,-1,0,0,4,0]),(590,![37,28,-31,0,-27,-5,10,-13,40,6,-35,-16,11]),(12294,![1,-2,-2,0,0,0,4,1,-1,-3,2,-1,4]),(1025,![12,-16,-17,0,2,-4,39,9,-15,-31,16,-8,40]),(1796,![4,18,38,0,-3,-28,10,-13,29,-40,19,4,-15])]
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
theorem conclusion : AffineWireTree.Solves t18757 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18757

namespace W113Vega13.C00.N18758
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18758
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18758.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x457cb27d4cd5886,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013902]⟩,⟨2,0x376563534d3a56e,0x2010101110,[.raw 2 0x3ff7757 21 0x134020a39053805370530061d0211020e140c0f11]⟩,⟨2,0xb31bf675d3b2644,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x21c70c3e32ad350,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x2ae15531dce3514,0x110101012001,[.raw 2 0x35dddfd 6 0x13902012f02]⟩,⟨2,0x4d2c6b56ca1723e,0x110101011002,[.raw 2 0x35ddd7f 8 0x13902012e020c04]⟩,⟨2,0xfaf226203815b4,0x1001010120100,[.raw 2 0x1f777df 8 0x135020139020104]⟩,⟨2,0x85b27933de41ce2,0x1001010100112,[.raw 2 0x1f777d7 8 0x12e020c04013902]⟩,⟨2,0x19970bfae677e4c,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020f3205310530052e052d052c0421022004111e13]⟩,⟨2,0x27ea74f9bf97940,0x100102111100,[.raw 2 0x37df55f 23 0xf3205310530052e052d052c0421022004111e13012b02]⟩,⟨2,0xc90d761e8bf0c0,0x1112101010001,[.raw 2 0x15dddfd 21 0xa39053805370530061d0211020e140c0f11013402]⟩,⟨2,0x2efceeb82283372,0x110121010001,[.raw 2 0x35dddfd 27 0xf39053805370535053405320f300a2d0a24061d040d0f17012f02]⟩,⟨2,0x4cb2ad73fb83b1c,0x1011010200011,[.raw 2 0x1d77ff5 25 0x12b0222040f3205310530052e052d052c0421022004111e13]⟩,⟨2,0x4cddfc77f2929c,0x1011010201011,[.raw 2 0x1d77f75 12 0x1330132012b022208012c02]⟩,⟨2,0x5c8733f6a127728,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13102240401360132012b06]⟩,⟨2,0x22aba904b48a3d8,0x120111100,[.raw 2 0x3fdf55f 14 0x13901350134022408012b020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18758.length) := [(0x110e4460809c62bc,1,17),(0x14f528ff4600cd50,11,26),(0x4b40eec5d5458d8,12,13),(0xa54ee03006658f0,12,25),(0x33fb2c929db9750,13,14),(0x266f82c6a63206c,13,18),(0x8c7373b252abb94,13,51),(0x1c6b4e861c46d64,14,14),(0x239328e333ec35c,14,16),(0x239328e333ec35c,14,25),(0x156d8c79cc4869bc,14,35),(0x10791b95c7934660,14,45),(0x227460d8d9ecea6,14,47),(0xaa56a71f7c1d8be,14,50),(0x7622469e6161a56,15,50),(0x32d68b9a2f0fa4c,15,57),(0x5fdcee632f630,16,33),(0x13f60ec1e91156f2,16,51),(0x38be4fdb5960114,16,52),(0xeba4a53644fabee,16,53),(0x23030af858db210,17,19),(0x657aeaf80d34a00,17,34),(0x80ad19e0760de00,17,50),(0xc088624b0773dc,18,29),(0x57879b6cde23d28,18,54),(0x31fe814d01acb48,19,44),(0xaaa7bdde232fdc0,19,53),(0x3401e07e205dba6,20,52),(0xd00f4fd07f66ec,21,44),(0x3ff4e3f4038ff24,21,46),(0x54e5aeb2260a5d4,21,55),(0x1f13dd552c6f98c,22,45),(0x3e546e27d1b4d9e,22,46),(0x29f64cc86dee758,22,54),(0xad829357a784d60,24,50),(0x8aad26075e57288,24,52),(0xaa1ba0f4fc78692,25,53),(0x75f8be240f3fa38,25,56),(0x2fdc574ba9f5348,26,26),(0xe4fb166b7e9c46,26,47),(0xa4c2ee71777c5a8,26,48),(0xb5b978ffc3adef2,26,53),(0x128b84dd2db884e0,27,35),(0x18f52e9bd9800c4,28,29),(0x11e372d32c4925d8,29,29),(0x56690eac31d026,29,39),(0x8a4510e8e4be228,29,43),(0x126afaf00c6f4fa4,29,50),(0xae5b3aa3f0adfe2,29,52),(0x6d240859c577552,29,55),(0x55dec3d37037cf8,32,34),(0xb1dc3d1e64d51da,32,46),(0x8cac8da38a6956,32,56),(0x1357392a4a8166,32,57),(0x2bdc1fc2bc435c14,33,36),(0x4fe66c69446f6ee,33,44),(0x144621d06fcc7ca,33,45),(0x17c73c08f639b902,33,48),(0x50aea600179dd84,33,50),(0x125ecfbc765c,35,38),(0x4b4bfdc029e222a,35,40),(0x1c1896772b429f8,35,42),(0x52ad38198f51dff,38,48),(0x29682ed69890bc1,38,50),(0xb85c168bdba82e,39,54),(0x2d4eff01d57ca54,40,57),(0x3227af4fa75c085,41,48),(0xf1806db5ed3de4,41,57),(0x132b7c27e6fd054,42,48),(0x1c786f98d4350e0,42,55),(0x15a1fd7b2582c2ce,44,44),(0x7f6d6e0582a6616,46,55),(0xe5c6327ff51c161,48,53),(0xac94cb117c994ae,50,51),(0x529be32a830873a,50,54)]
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
theorem conclusion : AffineWireTree.Solves t18758 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18758

namespace W113Vega13.C00.N18759
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18759
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18759.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,11991,0x100120111100,[.raw 2 0x37df55f 12 0x13601320130020408012b02]⟩,⟨2,0x1a8ea,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b0205340a3205310530052d0a2c04210220021202111e15]⟩,⟨2,0x32c52,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,68862,0x1000120101100,[.raw 2 0x1fdf75f 12 0x1300201360132012b020408]⟩,⟨2,0x259d6,0x100102111100,[.raw 2 0x37df55f 25 0x5340a3205310530052d0a2c04210220021202111e15012b02]⟩,⟨2,10661,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13002040401360132012b06]⟩,⟨2,0x1ee13,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,68681,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5350a240a22021d04160215020e0f0f013202]⟩,⟨2,46749,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13302013202]⟩,⟨2,9370,0x1001020111100,[.raw 2 0x1f7f55f 12 0x1310201360132012b022408]⟩,⟨2,63913,0x111021010011,[.raw 2 0x357ddf5 12 0x1360132012b020408013002]⟩,⟨2,9892,0x1011010200011,[.raw 2 0x1d77ff5 27 0x12b02220405340a3205310530052d0a2c04210220021202111e15]⟩,⟨2,86351,0x1001010120100,[.raw 2 0x1f777df 8 0x135020137020a04]⟩,⟨2,3428,0x110101021011,[.raw 2 0x35ddf75 8 0x137020a04013502]⟩,⟨2,22817,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18759.length) := [(5458,0,0),(11197,0,1),(12107,0,2),(12690,0,3),(12654,0,4),(11744,0,5),(12032,0,6),(11696,0,7),(11601,0,8),(12370,0,9),(11754,0,10),(12890,0,11),(11950,0,12),(5269,1,1),(11158,1,2),(12753,1,3),(12771,1,4),(11819,1,5),(11581,1,6),(12453,1,7),(11848,1,8),(12561,1,9),(12047,1,10),(12461,1,11),(11291,1,12),(0x25f001,1,46),(0x4cc2a,1,54),(5369,2,2),(12159,2,3),(12061,2,4),(11797,2,5),(11661,2,6),(13173,2,7),(11788,2,8),(11927,2,9),(12233,2,10),(11637,2,11),(11369,2,12),(0xa6007,2,48),(5486,3,3),(11594,3,4),(11664,3,5),(12184,3,6),(11700,3,7),(11915,3,8),(12416,3,9),(10608,3,10),(11480,3,11),(13286,3,12),(0x2c248,3,53),(5666,4,4),(11833,4,5),(11964,4,6),(11744,4,7),(12074,4,8),(11814,4,9),(11656,4,10),(11536,4,11),(12476,4,12),(5890,5,5),(12087,5,6),(12758,5,7),(11518,5,8),(11305,5,9),(12287,5,10),(11932,5,11),(11663,5,12),(5710,6,6),(11573,6,7),(12545,6,8),(12360,6,9),(11988,6,10),(11859,6,11),(11480,6,12),(4837,7,7),(13164,7,8),(12222,7,9),(12196,7,10),(11846,7,11),(11370,7,12),(5353,8,8),(11070,8,9),(12138,8,10),(12166,8,11),(12212,8,12),(6186,9,9),(10828,9,10),(12190,9,11),(13740,9,12),(96480,9,55),(6335,10,10),(11312,10,11),(10936,10,12),(5562,11,11),(12576,11,12),(0x7fb05,11,53),(0x1e372a,12,12),(0x12be99,12,43),(0xd2675,12,46),(0x26c4f8,12,53),(0x4306f,12,54),(0x215c8a,12,55),(0x48edf,13,35),(0x70555,13,51),(0x3a491,14,48),(0x63971,15,35),(88152,15,48),(0x66f47,16,48),(0x36bf2,16,51),(49669,17,34),(79995,17,52),(0x95bc3,17,55),(0x751a2,18,34),(0x4f60d,18,47),(29789,18,52),(57554,18,53),(32351,20,48),(0x76664,22,48),(0x5691d,22,52),(42471,24,34),(0x43053,24,48),(52822,27,48),(0x29262,29,35),(0x3661b,29,52),(81958,32,32),(0x2dd29,32,48),(0x9549e,32,50),(82280,32,52),(0x16a180,33,34),(0x6fc50,34,43),(0x462d1,34,49),(0x78d4c,34,51),(0x1c39d,34,52),(0x39d24,34,53),(0x1d295,34,55),(0x2baae1,35,36),(29923,35,40),(0x77258,35,43),(0xf971c,35,51),(0x21742e,35,53),(0xddea3,35,54),(83731,36,46),(0x15b4e6,36,51),(87241,36,54),(5994,39,53),(7906,39,55),(9426,40,53),(33547,43,53),(0x808f2,45,51),(0x70034,48,48),(0x121990,48,53),(0x25dc8,48,54),(67659,50,51),(22505,50,53),(36096,51,52),(0xf51d2,51,55),(0xc9522,52,53),(46175,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(134,![2,-24,-34,14,7,-10,-6,40,-10,2,7,2,-11]),(786,![29,-4,-28,1,1,21,-8,-19,22,21,-6,-40,-6]),(178,![2,-3,-5,26,12,-12,4,-8,-11,35,-35,15,40]),(555,![4,3,-3,-40,-1,-6,9,20,-5,-1,-22,-13,13]),(317,![40,21,1,14,-33,-24,-2,10,-4,-13,30,-10,35]),(0x41583,![2,-1,-4,0,1,0,-1,2,0,2,-2,-1,1]),(518,![14,2,-1,-14,-11,11,-24,-22,40,12,7,-12,-26]),(259,![39,40,-1,-25,-32,-5,6,20,-7,-31,6,-29,16])]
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
theorem conclusion : AffineWireTree.Solves t18759 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18759

namespace W113Vega13.C00.N18763
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18763
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18763.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3ba0ea5b351006e88,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,0x36e217ceb935d9700,0x1001010121000,[.raw 2 0x1f7777f 25 0x139020a35052d052c14240a220a21061d0215020e0a0c1e15]⟩,⟨2,0x330628f475bec0e60,0x1001020111000,[.raw 2 0x1f7f57f 17 0x1390219301e2d01290a240a210c1b3c0d]⟩,⟨2,0x6d7cd8a40a9f2adb8,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0xa2c391e5c4bd24a0,0x1000120101100,[.raw 2 0x1fdf75f 17 0x13002053705340220021f021d040d0a0d]⟩,⟨2,0x140e469dd41ab6792,0x1001102111000,[.raw 2 0x1f5f57f 8 0x136020904012d02]⟩,⟨2,0x35fdedbe233071738,0x100102111100,[.raw 2 0x37df55f 21 0xa380536053405320f2c0621022002171e11012b02]⟩,⟨2,0x1a4def1382ebc7ab2,0x100101211000,[.raw 2 0x37ddd7f 19 0x1320205350a240a22021d04160215020e0f0f]⟩,⟨2,0x17b5617bb51e300c,0x100102111000,[.raw 2 0x37df57f 10 0x132020133012c012b06]⟩,⟨2,0x1b560abb9ff1b2f20,0x1011010001211,[.raw 2 0x1d77f75 6 0x13302012c02]⟩,⟨2,0xbd96790eec306726,0x111021010011,[.raw 2 0x357ddf5 17 0x53705340220021f021d040d0a0d013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18763.length) := [(0x4b519a3de5502df78,12,17),(0x24b9a142d84438f34,12,19),(0x145ef6601725f0f90,13,51),(0x4ecd4672cfbb5c43a,13,54),(0xde994d48545f12e82,13,56),(0x79cc4d220e1b15e08,15,35),(0xe1c2d2fae0eafc164,15,54),(0x6c5aff42a4d5190fe,15,56),(0xd07cc9ff7a80ea3c,16,32),(0x203d8287844e71a50,16,33),(0x3b4c488c4226dc3c4,16,46),(0x9e39aaff65e094af2,16,51),(0x7745dcdcc1895f0c,16,54),(0x2f8acda6c8ae5cf12,16,56),(0x14e1b1771f04bce74,17,29),(0x43fa760b5d349e68c,17,34),(0x3ab1e2698f422d05a,17,54),(0x7bc0deb8641eabf8,18,34),(0x4c338eb82c6cfeaec,18,36),(0x17ff660fc8782c118,19,33),(0x87bd880a4ef67df38,19,46),(0x794d68f5856fadd62,19,54),(0x48f1bb0a1741d69c2,19,56),(0x8d8911e0ec9501bf4,20,35),(0xdf5bcc07893b299c,21,29),(0x2dc061d676b1f1d18,22,29),(0x843c18777d159f730,22,34),(0x13885676b91ef966a0,22,36),(0x29f0a49478b804bb2,22,46),(0x50265f73ba80828dc,22,55),(0x1e38da5dbe9448efb8,24,34),(0x2514a58768f105e90,24,54),(0x56d77b1013c6b422e,25,51),(0xc4e6f3362f2e0130,25,52),(0x4d5163df3f801c060,25,54),(0x9b44665d68260e2c,26,26),(0x48540dfd9e2057d4,26,33),(0x37440f5c3ddd549f0,26,34),(0x3214a703497c1aeda,26,51),(0x42e4b7740280968c2,26,54),(0x39078dbf379c16740,26,56),(0x2fd3f35fad03e31b4,28,34),(0x9c13c45d85b96f2f4,29,29),(0x2f96067ec0bcdc5a8,29,32),(0x11c81b948addb9633c,29,35),(0x207f191dada5e60e,29,42),(0x10ac17f2041075776,29,54),(0x8f245bfcaf76e768a,31,48),(0x27b5a537029aba2c4,31,56),(0x41f20eb163a290ce0,32,32),(0x1311ef71a47235178,32,50),(0x14c668cc68cc63e12,32,57),(0x492c3c0e38c79abcc,33,33),(0x121c53eaa4439664c4,33,34),(0x26518e2ffaac8d806,33,47),(0xa5c7318eaa1698c2c,33,54),(0xda0f7dcc78f95aa7c,33,56),(0x332678265cd1f478,35,38),(0x16f070f4e2725750,35,40),(0x323ce084319e1112,35,41),(0x23ef7a477fd67b1b,38,48),(0x3e71f37f8fef5923,38,52),(0x866206c665cf13b1,39,44),(0x1626c3f61c2c71cb0,39,48),(0x52f31130bce3a3ac,40,45),(0xd283226a7bf2ad45,40,48),(0x146bf78d243bfdc,40,50),(0x11070069e24aebff6,40,57),(0x292413fec79d7e48,42,52),(0x676dc6820c1c251e3,44,52),(0x7effda03f516f0d8a,44,56),(0x67f07f39eada619a,45,51),(0xd613c86e0bddd48a5,45,57),(0xeda262a202e448504,47,53),(0x1371fed6b547b67c2,50,50),(0xd374260b9132634b0,50,57),(0x6aa05afa4363a9aea,51,55),(0x2c0faf215ec099efa,52,53),(0xa35fee19929b047fc,53,54),(0x75b3eddb1e1505bb0,57,57)]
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
theorem conclusion : AffineWireTree.Solves t18763 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18763

namespace W113Vega13.C00.N18764
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18764
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18764.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x6b03fa92968637692a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x2f9822ce48ccb3e110,0x1001010111200,[.raw 2 0x1f7757f 6 0x13102013902]⟩,⟨2,0x29e21a8fd27e524e16,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f02013901370132020a08]⟩,⟨2,0x1e5b7ccafc26bed19e,0x1001010110002,[.raw 2 0x1f775ff 10 0x1370201390133013206]⟩,⟨2,0x33c9e214161b0f6730,0x100102111100,[.raw 2 0x37df55f 21 0xa380536053405320f2c0621022002171e11012b02]⟩,⟨2,0x159a1962046cbe4466,0x1001102111000,[.raw 2 0x1f5f57f 8 0x136020904012d02]⟩,⟨2,0x15eacb4061a57819ea,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,0x12fb218b7bfec10574,0x1011010001211,[.raw 2 0x1d77f75 6 0x13302012c02]⟩,⟨2,0x17093832534d38b4d0,0x111021010011,[.raw 2 0x357ddf5 17 0x53705340220021f021d040d0a0d013002]⟩,⟨2,0x1b63bcc6c36a3fc90,0x1011010200011,[.raw 2 0x1d77ff5 23 0x12b0222040a380536053405320f2c0621022002171e11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18764.length) := [(0xb4da57e556780f690,10,32),(0xfdd3ddfe5da8c272c,13,51),(0x8086741c5d6c624a2e,13,54),(0xbcc6c9359234d9082a,13,56),(0x2eb8e86d05dbc18c34,14,45),(0x2d9da4539aa698fa90,15,35),(0x38b6794d1413d5ffac,15,51),(0x37ec561ac1ae82d264,15,54),(0x275de01cda266f2778,15,56),(0x5b1d6d4a0bbbc90a3a,16,51),(0x184da946101998396e,16,52),(0x69661750733eb729a4,16,54),(0x6b50bf2025b47558f8,16,56),(0xa1526d6b34ed39fc08,16,57),(0x1cc4851adcd4c89470,17,34),(0xef1316072ba7671b8,17,50),(0x473b11320b0df07c96,17,54),(0x61f6c3b910c97a220,18,29),(0x1ab5b585e0d1ff4934,18,33),(0x4b15d9c639566103a6,18,55),(0x42b2a6fc197115446,19,46),(0x304eed51b4d4b4adc4,19,52),(0x4feafac8e1a2967e04,19,53),(0x52552495a748b67e10,19,54),(0x24896e4681e157403e,19,56),(0x17595b7a3ee55f0c8e,19,57),(0xb7ea5517ddc571aae,20,52),(0x1a385115c28f5668c2,20,54),(0xc8783cfe901bb05a0,22,29),(0x6b70a72de34276bf0,22,33),(0xb854d49180ba434e4c,22,36),(0x911d9eb4262b7974,22,53),(0x8b1e77822c731fdd9c,22,55),(0x125a2c22e1f0caa7a14,24,34),(0xab9aceffad8b2721b4,24,35),(0x6f451d23de3ceac30a,24,54),(0x3b1766375e4f59ae6e,24,56),(0x3049dedbb54ba499b4,25,51),(0xbca4c0cc65b413ce0,26,26),(0x13008809c4b22dca34,26,33),(0xba6c30103c23af26b8,26,34),(0x15e4d5b62dad9879f0,26,47),(0x4d0e043ca370c55e68,26,54),(0x482dc8480adf82a4cc,26,56),(0x1e269d722bfb6a61a4,26,57),(0x16248fd8d81403a086,28,50),(0x75e33bda63873904f8,29,29),(0xbc453a00b37507d3b0,29,35),(0x40105b4ec1c2db7a4e,29,46),(0x1e96d5b7f144d05084,29,52),(0x732dcfb4f3f30bef2,29,56),(0xd17105b31306fc1aba,31,48),(0x22603f3162c8b6526a,31,56),(0x65096a3fcb1d912c0,31,57),(0x295d0def1ccfb5fe40,32,32),(0xa6cc8a10af75c30090,32,34),(0x43e6a136132fa0a1e,32,40),(0x4d0c297668612e837c,32,50),(0x31c17830fd677cff3c,33,33),(0x52bdbbb5c59ca6f070,33,35),(0x16578eb15472437f8c,33,54),(0x7c61ce039d98cd0056,33,56),(0x57ade7cc9509b6ba6,35,38),(0x98b9ab1e537476a1c,35,41),(0x6007fc28d06212aa9,38,48),(0x2858c79e5380f569e,38,50),(0x6e784890388a4fda4,39,52),(0xad2065db221ba0a25,39,55),(0x3946e425afefe5536,40,48),(0xdc4f1799d83cfc45f,40,55),(0x179c43fe8321b85b1,41,51),(0x29f76bc39e69ab67d,41,52),(0x182609891b9ac4337,41,57),(0x467893e0c558711e4,42,48),(0x2fb241b1c73f4a1be,42,52),(0x338dd600965e92dfd,42,57),(0x2499837384add5b4fc,43,43),(0x114ef239a18417e975,45,45),(0x990a9a3010a1701c85,47,53),(0x15b7a125cfdc4e61f1,48,48),(0x8fe627199f88561cdb,50,51),(0x91a391a9b68446204d,52,53)]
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
theorem conclusion : AffineWireTree.Solves t18764 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18764

namespace W113Vega13.C00.N18765
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18765
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18765.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1cd99f19db09d10f5ee38,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020138020b04]⟩,⟨2,0x11786be89433dc30cbeb2,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0xe58f96b65fdb0ccbf852,0x1000120101100,[.raw 2 0x1fdf75f 17 0x13002053705340220021f021d040d0a0d]⟩,⟨2,0xbf61a568a10d79a4dd8e,0x1001010121100,[.raw 2 0x1f7775f 8 0x131020138020b04]⟩,⟨2,0x2bf215261d1aca06ae86,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x172b962f1916c79e4f0d2,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b0205340a3205310530052d0a2c04210220021202111e15]⟩,⟨2,0x3db133dda559dbbd1d14,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13302013202]⟩,⟨2,0x32d27b4e0aa27b277ab8,0x1001102111000,[.raw 2 0x1f5f57f 8 0x136020904012d02]⟩,⟨2,0xc96dcc9cbe7556acc974,0x110101010021,[.raw 2 0x35dddfd 8 0x138020b04012f02]⟩,⟨2,0x205f530c6d2c3fc384e,0x111001210011,[.raw 2 0x357ddf5 25 0x52e3c230620021e0e1d021c021a04160413060d2d15013002]⟩,⟨2,0x118fb6f32e94a2fd6b34,0x1010200111,[.raw 2 0x3f77fd5 10 0x12e020136020b020a06]⟩,⟨2,0x11ec003c72f5a7793e20,0x100102111000,[.raw 2 0x37df57f 21 0x13202053805360533052e052b02200218060e0f11]⟩,⟨2,0x24cf4fc7c79512e9b32c,0x100101211000,[.raw 2 0x37ddd7f 22 0x1320223383735032a462208212c16060e080d019111]⟩,⟨2,0x27ab47cc263cbbbff3d4,0x1000102111000,[.raw 2 0x1fdf57f 19 0x13602053405310a2d021d021c021b040e140f]⟩,⟨2,0x149a1d5468c2ba2d0fdcc,0x100101112000,[.raw 2 0x37dd5ff 6 0x13202013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18765.length) := [(0x15d3c55de8aa6392d1534,11,17),(0x150c19413d82b8911fb8c,11,33),(0x1912de618d7d87e6a6024,12,18),(0x39a6fc843d6395fce62dc,12,26),(0x4916bdb881b444fec66c,13,13),(0x138446709d01e19e95b8c,13,14),(0x6f016d65d725a354471c,13,55),(0x19edbc8e819cfcd4c4d4,14,19),(0x68957136a17569f38510,14,54),(0xf1e48ea509bc1886400,15,45),(0x24deda2ae94c6c1516804,15,51),(0x4ed0bfe82bf0c0cfc663c,16,51),(0xbabda58379f1e48dff80,17,50),(0x13dd026bd4fbba1c1f8dc,18,47),(0xfbdddc76886fd34ff8aa,18,54),(0x161494948e1048483ac00,20,35),(0x25511c65ded1f7869a746,20,48),(0x16c357fee6574ab58cc62,20,55),(0x5977284c50d9a86b2110,21,48),(0x463d71dcad1bd6177584,21,52),(0x1c5ee6816d0bc8b4802fe,22,48),(0x1e88d8e9211505399cd1e,22,52),(0x113270300470f0e5c723e,22,55),(0x58fb5a9b705f30720390,23,55),(0xf29fa1c9cca14b1f5c04,24,35),(0x118102857da1556f24754,25,51),(0x8c7dd744315826a2a674,26,26),(0x2b1644e0e81b86d3738b0,26,35),(0x1bbf512ebbd897e2b3786,26,55),(0x33b491a23a3186211f854,28,34),(0x17a7a23a9d6a7ae123d2,28,52),(0x472165c9809dc7e2914a,28,56),(0x229015fe7ffd6d2495564,29,29),(0x140db7aca8d22d9cdb5a,29,42),(0x7f3d0d84404afdcb5bc,29,44),(0xbdcf0dac7260f1670352,29,46),(0x15dba1f16f02d6d3cd366,29,56),(0xe4913f5111fb9af0bf3c,31,35),(0xff99fd65fff95bc68a98,31,55),(0x33780d96435286e1ad48,32,32),(0x20d524553ade0f2a385b0,32,34),(0x75a28f6d86d261e64252,32,45),(0x14884e19e3482e5b68c04,32,46),(0x2b6a3723e78b88ae34ec8,32,56),(0x14719e4ee6b0454ca53c0,33,33),(0x293e88bee373221c785d4,33,35),(0x4f594978851e68c06d56,33,44),(0x4b27c4160d5cfe9d6b6ae,33,48),(0xc55a33b7edea20b6f996,33,53),(0x2289a736e71ee9ecf284,34,38),(0x2a975465d4e1c7c3eab2,34,39),(0x62ac27e265c8b69f254,34,42),(0xa813bb5af1ea5f85444,35,38),(0x14bda859ae6363a1e9a4,35,40),(0x4d0a21deaf97da20c38e,38,45),(0x49c6f908168294224bb7,38,48),(0xa9c46f9839937ee81770,38,50),(0x173b055614aba9a3c2cd,38,55),(0x118f1bd260a5bcf257c2,38,56),(0x208efcd4a6e0b85938ef,39,52),(0xe1aed31038491225e88,39,54),(0x281c083afcc7c562db4c,40,51),(0x3fdf6f4241569d33426,40,52),(0x211a5ec093d440a15ef7,40,55),(0x40a9e9ad0d32a0372699,41,48),(0xf102e36084094289f6d,41,52),(0x285e058ccc4b993e84f9,41,53),(0x1eda93bbac66dc477792,42,48),(0x11a8b13451a94d2c08f3,42,52),(0x1c114ba1cccf5027c265,42,53),(0xa39bce27d418c75403b,42,56),(0x11d449ace3e34006f5188,44,44),(0x77e5df6aecf067f9c60b1,45,51),(0x3751557440879569e75e,46,56),(0x2d88abeabdd9916e16b23,50,51),(0x3d01988f3520169aa45d0,51,55)]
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
theorem conclusion : AffineWireTree.Solves t18765 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18765

namespace W113Vega13.C00.N18766
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18766
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18766.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x13be1a09,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0xa0b277e,0x100102111100,[.raw 2 0x37df55f 25 0x5340a3205310530052d0a2c04210220021202111e15012b02]⟩,⟨2,0x6dc0c8e,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,0x37b525,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x3fdb55d,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b0205340a3205310530052d0a2c04210220021202111e15]⟩,⟨2,0x1e90564,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13302013202]⟩,⟨2,0x4843151,0x1011010001211,[.raw 2 0x1d77f75 6 0x13302012c02]⟩,⟨2,0x841d09f,0x1001010110200,[.raw 2 0x1f775ff 8 0x135020137020004]⟩,⟨2,0x12e0c2e,0x110101001210,[.raw 2 0x35ddf77 8 0x137020135020004]⟩,⟨2,0x58a4d6,0x110101001211,[.raw 2 0x35ddf75 8 0x137020004013502]⟩,⟨2,0x28a5910,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18766.length) := [(0x7bfa9,0,0),(0xf7ee4,0,1),(0xf7b99,0,2),(0xf7b44,0,3),(0xf7c36,0,4),(0xf7e1d,0,5),(0xf7cda,0,6),(0xf7d5e,0,7),(0xf8010,0,8),(0xf7e8d,0,9),(0xf7b91,0,10),(0xf78b4,0,11),(0xf7b8d,0,12),(0x233c26ed,0,52),(0x5e6b8e4,0,54),(0x7c152,1,1),(0xf7d91,1,2),(0xf79f6,1,3),(0xf7a60,1,4),(0xf7bc8,1,5),(0xf7da1,1,6),(0xf7d0a,1,7),(0xf8134,1,8),(0xf7ed7,1,9),(0xf790f,1,10),(0xf7abc,1,11),(0xf7d8b,1,12),(0x2139d92,1,46),(0x7c033,2,2),(0xf7d4d,2,3),(0xf7bf9,2,4),(0xf7c68,2,5),(0xf7dfc,2,6),(0xf7db3,2,7),(0xf7d2e,2,8),(0xf7b70,2,9),(0xf8138,2,10),(0xf7dc7,2,11),(0xf7a5a,2,12),(0x7bff6,3,3),(0xf8066,3,4),(0xf7de8,3,5),(0xf7e12,3,6),(0xf7e34,3,7),(0xf7999,3,8),(0xf7d83,3,9),(0xf7f51,3,10),(0xf8114,3,11),(0xf8079,3,12),(0xc1cf3dc7,3,48),(0x1f0e9deb,3,53),(0x7c009,4,4),(0xf7e92,4,5),(0xf7d65,4,6),(0xf7d1c,4,7),(0xf7bfe,4,8),(0xf7e11,4,9),(0xf7e4b,4,10),(0xf8004,4,11),(0xf7f0b,4,12),(0x7bf3f,5,5),(0xf7d2a,5,6),(0xf7db4,5,7),(0xf7c47,5,8),(0xf7d54,5,9),(0xf7e58,5,10),(0xf7cff,5,11),(0xf7d58,5,12),(0x7bed9,6,6),(0xf7d01,6,7),(0xf7da9,6,8),(0xf7d1d,6,9),(0xf7df9,6,10),(0xf7e78,6,11),(0xf7d42,6,12),(0x7be80,7,7),(0xf7e6c,7,8),(0xf7cb9,7,9),(0xf7ed3,7,10),(0xf7d48,7,11),(0xf7b5e,7,12),(0x7bf08,8,8),(0xf7f1f,8,9),(0xf78bf,8,10),(0xf7b22,8,11),(0xf8035,8,12),(0x7c001,9,9),(0xf78da,9,10),(0xf7e5f,9,11),(0xf809d,9,12),(0x7c28b,10,10),(0xf7ef5,10,11),(0xf7a5c,10,12),(0x7c1e1,11,11),(0xf80c3,11,12),(0xa2167bb3,11,51),(0x4c945bf5,11,53),(0x7c02e,12,12),(0xb3423f7,12,33),(0x1494241a,12,46),(0x4933f24a,13,35),(0x55f8114,13,48),(0x33f20e8,13,51),(0x19511fc,14,33),(0x129a129a,14,48),(0xfc00eb5,14,52),(0x61b2488,15,35),(0x261af5e4,15,48),(0x77392e2,16,48),(0x106be842,17,34),(0x1439dde3,17,50),(0x1f03eb8,18,33),(0x23940b86,18,36),(0x80a2447,18,52),(0x688e01,18,54),(0xa4e6bbd,23,34),(0x95d4b01,25,51),(0xc4a37c4,26,51),(0xf63447b,26,53),(0x4d9910e,28,34),(0x18e00b5,29,34),(0x1b62bc7b,29,35),(0xaab2616,29,52),(0x2c9cb499,32,34),(0x166be5b,32,48),(0x2049d8f3,32,50),(0x3e320bf,32,55),(0x330e50fc,33,34),(0x3004948f,33,35),(0x2c839ac4,33,55),(0xa1b50cee,34,46),(0x641388c3,34,49),(0x744d270,34,51),(0x39590850,34,52),(0x293238d5,34,54),(0x6e4e05bb,35,36),(0x55b3bd91,35,48),(0x34ee7325,35,50),(0xafb415c,35,53),(0x405f8ed3,35,55),(0x9d15c50,36,51),(0x11fcfcb,39,48),(0x66b781,40,52),(0x92629b5,43,52),(0x7c23337e,45,48),(0x49fcbf2,45,55),(0x1394172a,46,47),(0x50f0071,46,51),(0x1afbe52d,46,54),(0x9a4af28,46,55),(0x38d77be4,47,48),(0x3512ba59,47,53),(0x1fe5489a,48,51),(0x5245be35,48,54),(0x3a1d0b4c,50,51),(0xd2c2201,50,53),(0x66996ff,50,55),(0x3f0518ce,53,54),(0x12d392a0,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x149c835,![1,2,1,-4,0,1,0,-2,2,-2,0,-4,-1]),(0xbf3fb78,![4,1,0,0,-2,-1,-2,2,-1,0,1,-1,3]),(0x8ef20,![2,25,-4,-4,-4,-12,0,-6,17,20,-40,18,29]),(0xda7d95,![0,1,4,-3,-2,-2,-1,1,1,-1,1,2,-1]),(0x5b787,![4,9,-5,19,-9,0,-10,-22,40,-1,2,4,-33]),(0x61479,![26,25,17,-7,-2,-10,0,-1,-7,-5,-37,25,40]),(0x1af1e50,![3,2,-1,-2,-1,0,-1,0,2,1,-2,-4,-2]),(0x3db7d,![28,19,-13,-24,-15,3,-8,0,23,8,-20,-40,-18]),(0xafcfa,![7,-14,-40,35,27,0,-3,-11,14,24,-21,-3,17]),(0x5cd88,![22,32,-12,-17,-6,-3,7,-9,10,4,-40,-19,30]),(0x1ed6760,![1,1,1,0,3,2,-4,-4,3,1,1,-2,-2]),(0x8717f,![0,34,40,-21,-35,-22,5,2,14,-23,14,-12,-31])]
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
theorem conclusion : AffineWireTree.Solves t18766 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18766

namespace W113Vega13.C00.N18768
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18768.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1a611,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0x3fe1b,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x2bdc2,0x1001010200111,[.raw 2 0x1f77fd5 12 0x136012e012b060132020a04]⟩,⟨2,26967,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b0205340a3205310530052d0a2c04210220021202111e15]⟩,⟨2,0x3394b,0x100102111100,[.raw 2 0x37df55f 25 0x5340a3205310530052d0a2c04210220021202111e15012b02]⟩,⟨2,40027,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,56429,0x1001010112100,[.raw 2 0x1f775df 6 0x13102013502]⟩,⟨2,37273,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13302013202]⟩,⟨2,78671,0x110101002011,[.raw 2 0x35ddff5 6 0x13502013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18768.length) := [(9054,0,0),(18191,0,1),(18830,0,2),(16864,0,3),(17676,0,4),(17917,0,5),(17622,0,6),(17095,0,7),(17937,0,8),(16940,0,9),(18376,0,10),(16885,0,11),(17217,0,12),(0x72720,0,54),(9171,1,1),(18491,1,2),(16789,1,3),(17569,1,4),(17764,1,5),(17433,1,6),(16902,1,7),(18538,1,8),(17523,1,9),(17587,1,10),(16972,1,11),(17388,1,12),(8703,2,2),(17440,2,3),(17526,2,4),(17904,2,5),(17160,2,6),(16377,2,7),(19209,2,8),(18881,2,9),(16242,2,10),(16821,2,11),(18047,2,12),(0x23ad1a,2,52),(0x236b66,2,53),(9180,3,3),(17906,3,4),(17664,3,5),(18074,3,6),(18819,3,7),(16295,3,8),(17083,3,9),(18686,3,10),(18445,3,11),(17669,3,12),(8913,4,4),(17761,4,5),(17898,4,6),(17699,4,7),(17486,4,8),(17643,4,9),(17796,4,10),(17687,4,11),(17697,4,12),(92902,4,53),(9105,5,5),(17935,5,6),(17248,5,7),(17677,5,8),(17599,5,9),(17829,5,10),(17040,5,11),(17744,5,12),(9011,6,6),(17563,6,7),(17590,6,8),(18003,6,9),(17506,6,10),(17497,6,11),(17859,6,12),(9392,7,7),(17030,7,8),(18327,7,9),(17391,7,10),(18956,7,11),(18202,7,12),(9168,8,8),(16902,8,9),(17911,8,10),(16973,8,11),(16973,8,12),(8161,9,9),(19020,9,10),(17874,9,11),(17020,9,12),(0x7bf46,9,50),(8184,10,10),(17869,10,11),(18627,10,12),(9477,11,11),(17770,11,12),(0x38176,11,49),(83073,11,52),(0x4627a,11,54),(8710,12,12),(0x1b079b,12,48),(0x673e6,13,35),(15021,13,46),(0x9e594,13,51),(0x1de92,14,33),(77309,14,48),(0x6eced,15,48),(26137,15,52),(56181,17,36),(5014,17,50),(0x2d403,18,54),(0x2ec9b,24,50),(0x288b4,24,53),(12004,26,47),(20580,26,52),(0x25388,26,54),(0x2d5e4,28,52),(21457,29,29),(90810,29,32),(17522,29,33),(0x4f459,29,35),(84204,29,46),(0x2832e,29,50),(0x25ac2,29,53),(9360,31,54),(0x23c8a,32,32),(0x40cce,32,48),(0x608f9,32,50),(45555,32,52),(0xdc3ee,33,34),(0x576b3,33,35),(372,33,39),(0x4d12b,33,53),(0x13374f,34,44),(0xff654,34,46),(0x2f5d0d,34,49),(0x853ce,34,51),(0x3848a4,35,36),(0xdc7fd,35,43),(0x330ab,35,45),(0x4c422,35,48),(0x25ca6,35,52),(0x1b95df,36,51),(0x110034,36,53),(5115,38,52),(0x71df4,43,46),(0xf64df,45,48),(0x5a06a,45,51),(0x867fc,45,54),(0xa46a0,46,47),(0x45e9c,46,50),(0xab35c,46,53),(0x56791,47,48),(0x47c26,48,48),(0xd0652,48,49),(0x1f67b,48,51),(0x2188b,48,54),(0x1ccfe,49,52),(0x4281e,49,54),(0x99d72,50,51),(0x64b48,50,54),(0xa5737,51,52),(0x21798,51,53),(0xc798c,51,54),(0xab4b4,52,54),(0x66fd6,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(303,![19,11,12,-9,4,23,8,-32,12,-1,4,-40,-1]),(54156,![0,3,3,-1,-1,-2,3,-1,0,-1,-4,1,2]),(229,![16,-2,-40,25,2,4,-5,-12,15,40,-35,-1,22]),(319,![38,17,14,1,-11,-4,-40,5,-12,-1,6,9,13]),(356,![16,10,5,-1,-5,-14,-11,9,-8,0,-38,40,19]),(802,![11,29,37,-40,-10,-8,-12,-20,32,-10,-9,-14,-16]),(39916,![1,0,-3,3,3,1,-3,-3,4,4,-3,-1,0]),(91555,![4,1,-3,-1,-3,1,-1,2,0,1,0,-3,1])]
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
theorem conclusion : AffineWireTree.Solves t18768 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18768

namespace W113Vega13.C00.N18769
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18769
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18769.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1f68c,0x11012000011,[.raw 2 0x3d77ff5 23 0x136020a320530052d052c02210220021a0411280c1913]⟩,⟨2,63078,0x1100120111100,[.raw 2 0x17df55f 10 0x1310224020b06013602]⟩,⟨2,0x35248,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,44527,0x1000120101100,[.raw 2 0x1fdf75f 23 0x130020536053505320a31052e052d041d020f040d0f13]⟩,⟨2,34935,0x1001020111100,[.raw 2 0x1f7f55f 21 0x1310205360535053214300a2d0a22061d040d0f11]⟩,⟨2,0x1a9db,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b0205340a3205310530052d0a2c04210220021202111e15]⟩,⟨2,89089,0x100102111100,[.raw 2 0x37df55f 25 0x5340a3205310530052d0a2c04210220021202111e15012b02]⟩,⟨2,8705,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1310224040136020b04]⟩,⟨2,23659,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,0x2dfa7,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,74413,0x110101002011,[.raw 2 0x35ddff5 6 0x13502013102]⟩,⟨2,17923,0x1001010112100,[.raw 2 0x1f775df 6 0x13102013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18769.length) := [(4242,0,0),(8113,0,1),(7933,0,2),(7629,0,3),(6973,0,4),(7891,0,5),(8888,0,6),(7622,0,7),(7338,0,8),(7440,0,9),(7485,0,10),(7860,0,11),(8604,0,12),(0x16556e,0,52),(4205,1,1),(8462,1,2),(7162,1,3),(7218,1,4),(7934,1,5),(8213,1,6),(7207,1,7),(8337,1,8),(7733,1,9),(7284,1,10),(7569,1,11),(7457,1,12),(3266,2,2),(7696,2,3),(7226,2,4),(8263,2,5),(7435,2,6),(8759,2,7),(7572,2,8),(9199,2,9),(6988,2,10),(6161,2,11),(6681,2,12),(0x376f08,2,53),(3470,3,3),(7632,3,4),(7529,3,5),(6261,3,6),(9483,3,7),(8234,3,8),(7803,3,9),(9396,3,10),(7333,3,11),(5689,3,12),(0x163407,3,48),(4182,4,4),(8088,4,5),(7506,4,6),(8265,4,7),(7974,4,8),(8173,4,9),(8012,4,10),(7859,4,11),(6853,4,12),(0x1549f4,4,35),(3870,5,5),(7628,5,6),(7371,5,7),(8297,5,8),(7611,5,9),(7631,5,10),(8333,5,11),(8233,5,12),(3299,6,6),(8578,6,7),(8698,6,8),(7857,6,9),(7804,6,10),(7525,6,11),(7785,6,12),(3672,7,7),(6994,7,8),(7006,7,9),(9263,7,10),(8372,7,11),(8682,7,12),(3807,8,8),(8447,8,9),(6133,8,10),(8297,8,11),(8627,8,12),(3686,9,9),(7983,9,10),(8504,9,11),(7220,9,12),(4736,10,10),(7049,10,11),(7878,10,12),(0xb0563,10,35),(0x1998a,10,52),(3622,11,11),(7165,11,12),(3643,12,12),(0xc55a1,12,26),(0x13f1a6,12,35),(0xeaa4a,12,46),(0x14d0e3,12,48),(22584,12,50),(6935,12,53),(3525,13,35),(0x8d0ea,13,51),(88688,14,33),(0x21175,14,52),(57525,15,35),(0x6ad93,15,48),(80495,15,52),(91579,16,48),(26126,17,34),(0x2ddb8,17,50),(72574,18,34),(73810,20,48),(61692,21,53),(27243,22,53),(0x21808,23,34),(33077,24,34),(11033,25,51),(92313,26,34),(72824,26,51),(15157,26,53),(0x4098a,28,34),(68434,29,33),(0x5b0c7,29,34),(0x696bf,29,35),(0x19775,29,48),(0x8a067,29,50),(0x5d115,29,53),(0x361e5,32,48),(0x9757f,32,50),(86537,32,52),(0xffb84,33,34),(160,33,39),(0x29a73,33,48),(0x2b6ab,33,53),(25403,33,54),(0xacafb,34,44),(0x414e5,34,45),(0x23855d,34,49),(0x51b75,34,52),(0x6ff3a,34,54),(0x3aec05,35,36),(0x303c9,35,51),(0x27df96,36,51),(16382,39,48),(0x2b16b,45,52),(0x112c5a,46,47),(0x3d13d,46,53),(6136,47,48),(34097,48,51),(0x2fadc,49,52),(0x13c12f,50,51),(0x4f8d2,51,52),(64875,51,53),(0x27740,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(79,![13,-13,-40,12,7,5,-8,8,7,18,-4,-24,-5]),(1326,![35,12,-5,-28,-40,-5,6,29,-18,-19,21,-24,17]),(156,![7,-28,-40,28,6,-8,-12,29,-12,10,2,8,-4]),(779,![38,8,-11,-6,-7,0,-1,-3,13,14,-40,-12,6]),(33424,![1,1,0,0,-2,-1,2,2,-3,-1,1,-1,4]),(191,![11,31,31,14,-23,-20,-34,27,-15,22,12,-21,-40]),(1573,![19,-4,-40,8,-13,-1,-10,28,-12,8,-5,4,17]),(246,![40,39,28,17,19,-24,-35,-17,15,13,-36,15,37]),(60619,![0,0,3,1,-1,-1,-1,2,-4,-2,4,3,2]),(604,![17,5,8,-40,-13,-9,-35,21,22,-5,17,-6,-22]),(496,![11,28,13,-26,-13,3,1,-20,19,3,-40,10,10]),(622,![2,-13,2,-27,-4,6,10,-1,21,-19,5,-19,-40]),(899,![15,14,-38,-12,-22,5,-14,40,-15,22,-18,-24,-9])]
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
theorem conclusion : AffineWireTree.Solves t18769 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18769

namespace W113Vega13.C00.N18771
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18771
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18771.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xcd5b842,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f0201340132012e020a08]⟩,⟨2,0x5e6ece5,0x100102111100,[.raw 2 0x37df55f 23 0xf3205310530052e052d052c0421022004111e13012b02]⟩,⟨2,0x22eb4d4,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x13c4c252,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x9a31be3,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020f3205310530052e052d052c0421022004111e13]⟩,⟨2,0x1b732b,0x110101211000,[.raw 2 0x35ddd7f 12 0x132020a040134012f012e06]⟩,⟨2,0x6e645d8,0x1001010200111,[.raw 2 0x1f77fd5 12 0x134012f012e060132020a04]⟩,⟨2,0x240d294,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13302013202]⟩,⟨2,0x50638,0x1011010200011,[.raw 2 0x1d77ff5 25 0x12b0222040f3205310530052e052d052c0421022004111e13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18771.length) := [(0xe326e,0,0),(0x1c6e2f,0,1),(0x1c6fa8,0,2),(0x1c6868,0,3),(0x1c6ba6,0,4),(0x1c6a27,0,5),(0x1c6bdc,0,6),(0x1c6aa7,0,7),(0x1c6b9b,0,8),(0x1c688b,0,9),(0x1c6b56,0,10),(0x1c6e75,0,11),(0x1c696f,0,12),(0xe321b,1,1),(0x1c68f1,1,2),(0x1c6e29,1,3),(0x1c6b21,1,4),(0x1c6cfd,1,5),(0x1c6a6c,1,6),(0x1c6e86,1,7),(0x1c6af6,1,8),(0x1c6c66,1,9),(0x1c7047,1,10),(0x1c6960,1,11),(0x1c65d6,1,12),(0x2a5789ae,1,46),(0xe32f1,2,2),(0x1c6c1f,2,3),(0x1c6a73,2,4),(0x1c6c59,2,5),(0x1c6c3d,2,6),(0x1c6dee,2,7),(0x1c6921,2,8),(0x1c6d68,2,9),(0x1c6c67,2,10),(0x1c669a,2,11),(0x1c6f44,2,12),(0xe34a0,3,3),(0x1c6adb,3,4),(0x1c6ade,3,5),(0x1c6c2f,3,6),(0x1c6a72,3,7),(0x1c6b26,3,8),(0x1c6a7f,3,9),(0x1c69d9,3,10),(0x1c6c78,3,11),(0x1c6ce0,3,12),(0xdb5be38,3,46),(0xe353a,4,4),(0x1c6be3,4,5),(0x1c6bc5,4,6),(0x1c6b42,4,7),(0x1c6aab,4,8),(0x1c6b77,4,9),(0x1c6b85,4,10),(0x1c6afe,4,11),(0x1c6c78,4,12),(0xe3552,5,5),(0x1c6bd3,5,6),(0x1c6b65,5,7),(0x1c6b0c,5,8),(0x1c6b06,5,9),(0x1c6b08,5,10),(0x1c6a8d,5,11),(0x1c6b99,5,12),(0xe353a,6,6),(0x1c6a42,6,7),(0x1c6c37,6,8),(0x1c6b55,6,9),(0x1c6bde,6,10),(0x1c6b8a,6,11),(0x1c691d,6,12),(0xe32e1,7,7),(0x1c6d95,7,8),(0x1c6a98,7,9),(0x1c66c8,7,10),(0x1c6f11,7,11),(0x1c6c7e,7,12),(0x1cffae93,7,48),(0xe34f8,8,8),(0x1c6be9,8,9),(0x1c6b92,8,10),(0x1c6a22,8,11),(0x1c6cac,8,12),(0xe353b,9,9),(0x1c6b45,9,10),(0x1c6c70,9,11),(0x1c697a,9,12),(0x1c0860a1,9,50),(0xe33b2,10,10),(0x1c6ad6,10,11),(0x1c71d3,10,12),(0xe3500,11,11),(0x1c6d8c,11,12),(0xe30cf,12,12),(0xa77af75d,12,46),(0x2c1b989,14,25),(0x2b3a7eb,14,26),(0x24d7ab07,14,36),(0xbccbf80,14,53),(0x1803a575,15,48),(0xad8b31,17,26),(0xa0e99d5,17,34),(0x2b5ef2,17,36),(0x24e4380,17,50),(0x53d1e3,18,34),(0x8bfe2f,18,49),(0x3876e0a,20,46),(0x5e31796,24,34),(0x3cd52f8e,24,35),(0x90dadb,24,46),(0x4ae0f3f,25,46),(0x1a194de7,25,48),(0x12006b91,25,49),(0x10242f7f,25,51),(0x71ae161,26,48),(0x11a3f05,28,50),(0x23384aae,29,35),(0x30107bca,29,46),(0x4e2fd58,29,52),(0x4133af3,30,48),(0x204e761,32,32),(0x14a9515,32,33),(0x288aa474,32,50),(0x1afbc8bb,33,34),(0xf3824b8,33,35),(0x147b4477,33,44),(0x28b2ec2b,34,46),(0x8f0ed893,34,49),(0x1de1fa0b,34,50),(0x4043533e,35,44),(0x8a33cfea,35,45),(0x2dd615a1,35,48),(0x444aab,35,50),(0x46c5e979,35,53),(0x13cffec3b,36,51),(0xea49be9,43,46),(0x73895901,43,49),(0x7495c29,43,52),(0x1de1f677,43,53),(0x46dcab1e,44,48),(0x224393e4,44,51),(0x1635e718,45,48),(0xc53e928,45,53),(0x243df37b,46,47),(0x3b6f403c,46,50),(0x1ff377ba,47,49),(0xa6f250d,47,52),(0xe7f1fed,47,53),(0x2a26ff14,48,48),(0x1ccfcb8a,48,49),(0x1f059be0,48,50),(0x2aaf46fb,48,53),(0x4f725191,49,50),(0x56934c40,49,53),(0x2530185b,50,51),(0x69fc2eee,50,52),(0x4365bf4b,51,53),(0x28925c6,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x391a9,![7,-40,-13,10,5,2,-4,37,-6,-1,37,-12,-37]),(0x3b767,![33,-2,-38,12,-2,-9,6,23,-12,16,-15,-21,40]),(0x4f443b,![2,0,0,0,-2,-3,1,-1,3,-4,3,1,2]),(0xd26e3,![30,-40,-11,20,-9,12,-8,4,0,9,14,7,-20]),(0x3d9752e,![2,-1,-3,-2,1,1,0,1,-1,0,-1,0,4]),(0x12ed5a,![9,-33,8,-10,7,18,-5,7,-9,-17,40,-10,-23]),(0x4b434,![40,-14,-12,18,8,13,-18,-26,19,9,-14,-3,-3]),(0x6d3ed52,![1,-1,-4,-2,-2,2,1,1,-2,1,0,-1,3]),(0x59234,![8,-10,-40,-17,-19,18,11,11,-15,7,-1,-14,26]),(0x98b97,![17,-8,4,9,6,-26,-9,5,-3,-14,21,17,40]),(0x20f52,![30,-30,-40,13,-6,-6,-6,33,-1,6,-18,22,-2]),(0x5bf5b,![40,-16,14,-2,8,15,-9,-23,27,-18,1,-6,-32]),(0x1808e3,![1,4,2,3,-1,0,-2,-1,-1,0,-4,3,-1]),(0x565140e,![1,2,0,-3,-4,0,0,2,0,-1,0,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t18771 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18771

namespace W113Vega13.C00.N18773
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18773
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18773.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4b9f0,0x1001010200110,[.raw 2 0x1f77fd7 10 0x136020132020a020006]⟩,⟨2,0x3eb92,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,78033,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x1b79c,0x100102111100,[.raw 2 0x37df55f 23 0xf3205310530052e052d052c0421022004111e13012b02]⟩,⟨2,0x1afbb,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020f3205310530052e052d052c0421022004111e13]⟩,⟨2,42468,0x1001102111000,[.raw 2 0x1f5f57f 14 0x135013401330132012f0a012d02]⟩,⟨2,11543,0x1012010001111,[.raw 2 0x1df7f55 8 0x133020135020b04]⟩,⟨2,60224,0x1001010200111,[.raw 2 0x1f77fd5 12 0x134012f012e060132020a04]⟩,⟨2,18011,0x1010010201111,[.raw 2 0x1df7f55 12 0x13302240223060135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18773.length) := [(3121,0,0),(5842,0,1),(5897,0,2),(4941,0,3),(5320,0,4),(5213,0,5),(7512,0,6),(7477,0,7),(5915,0,8),(4524,0,9),(6881,0,10),(7198,0,11),(7963,0,12),(0x14ce60,0,52),(2218,1,1),(7481,1,2),(5871,1,3),(6954,1,4),(6849,1,5),(6906,1,6),(6911,1,7),(3765,1,8),(5568,1,9),(7223,1,10),(6678,1,11),(6611,1,12),(0xd45a2,1,46),(3353,2,2),(6456,2,3),(6171,2,4),(6128,2,5),(6100,2,6),(5848,2,7),(6619,2,8),(6635,2,9),(5244,2,10),(5653,2,11),(5006,2,12),(2561,3,3),(7605,3,4),(6288,3,5),(6535,3,6),(6982,3,7),(4538,3,8),(6349,3,9),(6011,3,10),(0x1233b0,3,11),(7556,3,12),(0x1c813,3,46),(0x159940,3,48),(0x29d1a5,3,49),(0x124a4d,3,52),(2635,4,4),(6627,4,5),(5900,4,6),(5579,4,7),(6583,4,8),(6692,4,9),(6706,4,10),(6547,4,11),(4617,4,12),(2967,5,5),(6426,5,6),(6677,5,7),(5818,5,8),(6408,5,9),(5667,5,10),(6281,5,11),(6500,5,12),(2576,6,6),(4867,6,7),(8031,6,8),(6805,6,9),(5693,6,10),(5572,6,11),(5304,6,12),(2289,7,7),(8453,7,8),(7272,7,9),(6026,7,10),(5195,7,11),(4378,7,12),(1873,8,8),(4392,8,9),(7871,8,10),(7027,8,11),(8177,8,12),(2981,9,9),(7173,9,10),(6770,9,11),(6292,9,12),(2019,9,33),(0x227406,9,50),(2317,10,10),(5114,10,11),(6304,10,12),(2900,11,11),(7391,11,12),(0x31f59,11,26),(0x35adc,11,33),(55136,11,35),(78603,11,47),(0x18e559,11,51),(3306,12,12),(0x26cbc5,12,48),(0x21bf1,13,49),(0x81856,13,51),(0x2b12d,14,26),(4324,14,33),(0x6302e,14,34),(87269,14,45),(0x1e6a6,14,50),(0x4f267,15,48),(59858,16,46),(0x1dab1,17,34),(0x6465b,17,50),(0x11964f,24,35),(0x28477,24,51),(0x256c6,25,48),(0x26062,25,49),(63074,25,51),(89436,26,48),(0x6052c,26,51),(0x23e66,26,54),(86100,28,35),(0x51d58,32,33),(0x645fe,32,34),(50668,32,35),(10796,32,45),(0x43cf8,32,48),(0x27087,32,50),(0x2381c,33,34),(0x30bd9,33,46),(0x34106,33,48),(0x6316c,33,51),(0x30b6fd,34,49),(0x9a5d9,34,50),(0x506c8,34,53),(0x50b74,35,45),(0xf41f6,35,46),(0x1f189,35,49),(0x18fe0a,35,52),(0x1b40c3,36,46),(0x231f9a,36,49),(0x75baf,36,51),(0xeef54,43,49),(0xc82d3,45,48),(0x71591,45,52),(0x7bc04,45,54),(0x116c9b,46,50),(0x8b42c,48,48),(0x55aa2,48,49),(0xc3663,48,51),(0x4db41,48,52),(0x1c1451,49,50),(0x2dcd3,49,52),(0x7e9e5,50,51),(0xd4dc9,50,52),(0x13b448,51,54),(0x1ec26,52,52),(0x7594f,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(260,![13,-40,-2,0,6,7,-2,17,6,8,32,-25,-38]),(253,![26,-27,-34,0,-3,0,-1,-1,9,2,7,9,40]),(333,![24,-40,1,0,-13,22,-7,-16,0,1,37,-9,-15]),(836,![27,20,-5,0,16,7,-35,-33,40,29,-29,-30,-11]),(50626,![3,-4,-4,2,-3,2,0,1,1,2,3,-1,-2]),(1570,![4,-1,3,1,1,1,-1,-1,0,-4,2,1,-2]),(3235,![2,0,0,3,4,1,0,-4,0,2,-3,-4,1]),(1048,![24,-40,7,25,8,12,-6,6,-3,1,24,8,-28]),(240,![5,34,-8,33,-33,1,-14,-28,40,9,-6,7,-37]),(140,![34,-17,-40,13,10,-2,2,-1,15,28,-31,-17,24]),(42,![40,-7,3,-26,-29,-15,14,3,23,-34,9,5,10])]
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
theorem conclusion : AffineWireTree.Solves t18773 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18773

namespace W113Vega13.C00.N18774
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18774
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18774.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2702a7d8,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013602]⟩,⟨2,0xff493f0,0x110101012001,[.raw 2 0x35dddfd 6 0x13602012f02]⟩,⟨2,0x375c15f2,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x1b4082e,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x12272810,0x100102111100,[.raw 2 0x37df55f 23 0xf3205310530052e052d052c0421022004111e13012b02]⟩,⟨2,0x7617b30,0x1001010100112,[.raw 2 0x1f777d7 10 0x134012f012e06013602]⟩,⟨2,0xa59bbc0,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020f3205310530052e052d052c0421022004111e13]⟩,⟨2,0xadbe438,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601350134022f08012d02]⟩,⟨2,0x51b38f0,0x111001210011,[.raw 2 0x357ddf5 25 0x52e3c230620021e0e1d021c021a04160413060d2d15013002]⟩,⟨2,0x1b36c98,0x1112010001111,[.raw 2 0x15f7f55 8 0x133020b04013502]⟩,⟨2,0x5a7f9c0,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x7891ec0,0x1011010001211,[.raw 2 0x1d77f75 6 0x13302012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18774.length) := [(0x7f962a10,1,49),(0x3229834e0,3,34),(0x71dff018,3,49),(0x1055c8608,4,51),(0x47eb4aa0,11,26),(0x5e517bc0,11,47),(0xdf7eeea8,12,49),(0x12b05740,13,14),(0x34ed1fc8,13,46),(0x37b9b900,13,49),(0x9f38e10,13,51),(0xca3e80,14,25),(0x1ba47b10,14,35),(0x3ea81b30,14,36),(0x32b40f0,14,50),(0xac4bcd8,15,46),(0x491f19de,15,48),(0x3db3a940,17,34),(0xf5d8338,17,47),(0xb568000,17,50),(0x100c65d8,18,52),(0x3952acb4,21,48),(0xa0ce396,23,48),(0x1f52b0b0,24,35),(0x1e208b5a,24,48),(0x281592f8,24,50),(0x5cbf0e8,25,48),(0x271f0780,25,49),(0x6d5e98,25,52),(0x39745b88,26,51),(0xf9f0740,26,52),(0x16a36b60,29,32),(0xd583a60,29,44),(0x4d9933e0,29,47),(0x45918260,29,53),(0x44eb1f0,32,32),(0x85f541b0,32,34),(0x347fc130,32,45),(0x31360b68,32,48),(0x102ee388,32,50),(0x747a250,33,33),(0x13e32190,33,34),(0x718ca070,33,44),(0x8b27f48,33,47),(0x278aff58,34,45),(0x1bb832b30,34,46),(0x80aea080,34,47),(0x5b19c3b8,34,49),(0x44f2cad0,34,51),(0xe4dc250,35,38),(0x1225b15d0,35,46),(0xa70517a0,35,49),(0x1ebcab1a0,35,52),(0xdc2efc70,35,53),(0x21e95e848,35,54),(0x5f2302da,43,48),(0x16cff358,43,49),(0xd93190c8,44,47),(0x546ef164,45,45),(0x2a1249c0,45,46),(0x893564ff,45,48),(0x5766603c,45,49),(0x4e9fd438,45,51),(0x63404724,45,54),(0x77333c00,46,52),(0xc063c64c,46,53),(0x11745bce0,47,47),(0x5c5e67e7,48,48),(0x18e80fab3,48,49),(0x570ffd37,48,52),(0xaac6a836,48,54),(0x100efaf64,49,50),(0x34b828cc,49,52),(0x1c584000,50,51),(0xa87317b8,50,52),(0x2aa72e28,50,53),(0x584fa6fc,52,52),(0x1542cd6c,53,53),(0x56dfbe9c,53,54),(0x1175e08cc,54,54)]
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
theorem conclusion : AffineWireTree.Solves t18774 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18774

namespace W113Vega13.C00.N18777
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18777
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18777.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4e60f,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x2e9f0,0x1001010201110,[.raw 2 0x1f77f57 10 0x12f020133020a020006]⟩,⟨2,0x2f9a6,0x100102111100,[.raw 2 0x37df55f 23 0x5350f320531052f0f2c04210220021f02112313012b02]⟩,⟨2,48643,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,29138,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b0205350f320531052f0f2c04210220021f02112313]⟩,⟨2,16760,0x110101210001,[.raw 2 0x35dddfd 10 0x133020a020006012f02]⟩,⟨2,60615,0x1001010201101,[.raw 2 0x1f77f5d 10 0x135020133020a020106]⟩,⟨2,0x19cba,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,32205,0x1011010200011,[.raw 2 0x1d77ff5 25 0x12b02220405350f320531052f0f2c04210220021f02112313]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18777.length) := [(5399,0,0),(8836,0,1),(9617,0,2),(9278,0,3),(10210,0,4),(9373,0,5),(7832,0,6),(8458,0,7),(9074,0,8),(10164,0,9),(8281,0,10),(8178,0,11),(8806,0,12),(0x12b507,0,53),(5018,1,1),(9443,1,2),(8904,1,3),(9160,1,4),(8756,1,5),(8912,1,6),(9087,1,7),(8712,1,8),(8895,1,9),(8269,1,10),(9772,1,11),(9705,1,12),(0x99e9d,1,47),(5326,2,2),(9039,2,3),(8939,2,4),(9371,2,5),(8414,2,6),(9424,2,7),(7676,2,8),(8792,2,9),(9186,2,10),(9657,2,11),(8788,2,12),(4576,3,3),(0xf8f24,3,4),(9092,3,5),(9005,3,6),(9081,3,7),(9095,3,8),(9179,3,9),(9057,3,10),(8918,3,11),(0x128a77,3,12),(0xe815c,3,33),(0x4b9a0,3,34),(91379,3,40),(0x271ea6,3,52),(5177,4,4),(8956,4,5),(8215,4,6),(8555,4,7),(9509,4,8),(10039,4,9),(7789,4,10),(8318,4,11),(9343,4,12),(0x1f5c78,4,53),(4640,5,5),(9032,5,6),(9132,5,7),(8832,5,8),(9027,5,9),(9452,5,10),(8888,5,11),(8766,5,12),(4997,6,6),(9397,6,7),(9421,6,8),(8527,6,9),(10040,6,10),(9331,6,11),(8809,6,12),(4856,7,7),(8387,7,8),(8397,7,9),(9794,7,10),(9606,7,11),(8790,7,12),(5299,8,8),(9711,8,9),(8557,8,10),(8162,8,11),(9419,8,12),(4982,9,9),(8202,9,10),(8128,9,11),(9223,9,12),(0x124972,9,51),(5514,10,10),(9241,10,11),(8212,10,12),(0x19708,10,51),(5294,11,11),(9482,11,12),(0x15783e,11,33),(0x1b9e6c,11,35),(0x26e05,11,43),(0x5a595,11,48),(4814,12,12),(0x142f08,12,45),(0x3099d7,12,48),(0x3f776,12,49),(0x2abed,13,52),(60137,13,53),(60280,14,26),(72380,14,35),(26600,14,46),(0x2bd25,15,48),(0x2d0fe,15,53),(13125,16,33),(0x333bc,16,48),(0x1f294,16,52),(73289,17,51),(72411,20,51),(20731,22,33),(0x7b1c3,24,35),(89792,24,51),(68254,26,29),(0x3e574,29,46),(0xa2c5c,29,51),(0x1b2ce,31,35),(0x56932,32,33),(0xa432f,32,34),(0x2c07e,32,36),(0x2f239,32,48),(19320,32,50),(0xb4145,32,51),(9889,33,33),(48968,33,34),(1515,33,39),(9214,33,45),(0x30aee,33,46),(0x5a71e,33,47),(66107,33,53),(0xb3946,34,43),(0xf2e58,34,49),(0xa5010,34,53),(0x9ea40,35,48),(72528,35,49),(0xdc5a5,35,52),(0xc9065,36,49),(55964,43,45),(0x4c625,43,51),(0x6f16b,43,52),(0x1ced4a,45,48),(28875,45,52),(0x268dd,46,46),(85919,46,47),(0x9cdd2,47,47),(0x661be,47,52),(0x107eae,48,48),(0x1fe786,48,49),(0xb50ce,48,50),(0x4ff2f,49,50),(0x12a604,49,51),(0x5730b,50,52),(0x78b0b,50,53),(0xe92b5,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(340,![11,-28,-9,6,6,10,8,5,9,9,26,-40,-28]),(656,![2,-32,-4,16,9,-9,14,40,-37,-29,22,28,6]),(7272,![4,-2,-1,1,0,0,0,-1,0,1,-2,0,3]),(825,![24,-40,-2,1,-15,17,-1,-15,9,9,30,-15,-18]),(353,![29,-34,-5,3,14,-15,35,17,-23,-24,-6,0,40]),(17101,![4,0,-1,0,4,0,-3,-2,2,3,-4,-2,1]),(315,![38,0,-7,5,39,-4,-26,-21,18,31,-40,-24,11]),(337,![22,6,40,1,3,9,-21,7,-34,-2,1,7,-10])]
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
theorem conclusion : AffineWireTree.Solves t18777 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18777

namespace W113Vega13.C00.N18778
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18778
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18778.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x356aefcfa0,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020135020004]⟩,⟨2,0xafbce3550,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x6876128ca,0x1001010120100,[.raw 2 0x1f777df 10 0x1340201350203020006]⟩,⟨2,0xd3686a00e,0x1001010121100,[.raw 2 0x1f7775f 8 0x131020135020004]⟩,⟨2,0x113a5535c0,0x110101010021,[.raw 2 0x35dddfd 8 0x135020004012f02]⟩,⟨2,0x106f3fb540,0x100102111100,[.raw 2 0x37df55f 23 0xf3205310530052e052d052c0421022004111e13012b02]⟩,⟨2,0xa0d7c7dd0,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020f3205310530052e052d052c0421022004111e13]⟩,⟨2,0x10709d05a,0x110101210000,[.raw 2 0x35dddff 10 0x133020a04012f020004]⟩,⟨2,0x1549f84e0,0x110101210001,[.raw 2 0x35dddfd 10 0x133020a020006012f02]⟩,⟨2,0x55b14a4e6,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,0x1ca522b9f8,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x9bc0be120,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x541f08b88,0x100102110000,[.raw 2 0x37df5ff 10 0x13302012b0203020206]⟩,⟨2,0x159f11be30,0x100101210000,[.raw 2 0x37dddff 22 0x13302012a01290128012701261421141a461601af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18778.length) := [(0x48abaa160,0,12),(0x1f0951a5e0,0,13),(0xa2641ece84,0,52),(0x2c53b824d0,0,53),(0x42b4afe5a0,2,35),(0x613f233660,2,51),(0x3b292f12b4,3,14),(0x1017fbbb8a,3,40),(0xe12ff15250,3,47),(0x8dedf85f4a,3,49),(0x35a424a75a0,9,34),(0x131ac93ab0,9,35),(0x1b5961ca50,9,43),(0xaf845e5ef0,9,47),(0x240ebaa3150,9,51),(0x939972a560,9,53),(0x6c9b43f0,10,40),(0x48abaa160,10,43),(0x1d11773c0,11,14),(0x62d5f89d40,11,33),(0x3fe1ff3ae0,11,49),(0x79fcb6ea60,12,33),(0x3999a13d30,13,14),(0x7c8d83cc0,13,48),(0x6c2cf50260,13,49),(0x12fcf41cee,13,52),(0x3a22ee78,14,45),(0x83a46532d6,14,48),(0x7445dcf0,17,35),(0x3c8a159840,17,51),(0xefed036a0,18,26),(0x7445dcf0,18,47),(0x2f3e76fee,18,52),(0x12a9e2f520,22,22),(0x1d11773c0,22,34),(0x2aec3114d0,22,35),(0x2665944270,22,46),(0x2934e30a0,22,47),(0x806ec29900,22,48),(0x1209ca5d62,22,52),(0x1fa3640dbc,24,34),(0x16a839b0,24,40),(0xee9264cfe,25,48),(0xa0493a432,25,52),(0x432b386efe,26,48),(0x1e74a14982,26,49),(0xbd5fbf64a,26,52),(0x15380be30,28,40),(0x112ea3e2d0,28,53),(0x15f79c6aa0,29,29),(0xb7e8b26c4,29,34),(0x1f6d60e20,29,40),(0x650392f6e0,29,43),(0x7ab3deab38,29,52),(0x235eaa4d68,31,52),(0xd2804a800,32,32),(0x1d11773c0,32,34),(0x1f656acd70,32,45),(0x1d98f0a7c0,32,46),(0x6fd83befe6,32,48),(0x27d173be20,33,33),(0x3fb16d0380,33,34),(0x100f2176b2,33,52),(0x1c8b9598a2,35,48),(0x26aacf39134,35,49),(0xc1f3cc8ad4,36,52),(0x4b2e869bf,38,48),(0x6f79d433,40,49),(0x2c2c6e436e,43,52),(0xd3f057fe3,45,49),(0x14dafd68fc3,48,49)]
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
theorem conclusion : AffineWireTree.Solves t18778 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18778

namespace W113Vega13.C00.N18782
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18782
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18782.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3314c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x2179d,0x1001010201110,[.raw 2 0x1f77f57 10 0x12f020133020a020006]⟩,⟨2,61594,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,43323,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020f3205310530052e052d052c0421022004111e13]⟩,⟨2,0x258a5,0x100102111100,[.raw 2 0x37df55f 23 0xf3205310530052e052d052c0421022004111e13012b02]⟩,⟨2,74587,0x110101210001,[.raw 2 0x35dddfd 10 0x133020a020006012f02]⟩,⟨2,50858,0x110101002011,[.raw 2 0x35ddff5 6 0x13402013102]⟩,⟨2,42994,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,0x19b9f,0x1001010112100,[.raw 2 0x1f775df 6 0x13102013402]⟩,⟨2,15295,0x1011010200111,[.raw 2 0x1d77fd5 12 0x135012e012b022208013202]⟩,⟨2,84021,0x1011012000111,[.raw 2 0x1d77fd5 10 0x135012e012b06013202]⟩,⟨2,21843,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18782.length) := [(1214,0,0),(3184,0,1),(3588,0,2),(3312,0,3),(3413,0,4),(2992,0,5),(2608,0,6),(2889,0,7),(2829,0,8),(3315,0,9),(2268,0,10),(2986,0,11),(3392,0,12),(988,1,1),(2852,1,2),(3908,1,3),(2643,1,4),(3316,1,5),(2916,1,6),(3567,1,7),(3053,1,8),(2223,1,9),(3384,1,10),(2324,1,11),(3888,1,12),(871,2,2),(2980,2,3),(2554,2,4),(3060,2,5),(3562,2,6),(3331,2,7),(2447,2,8),(3212,2,9),(3719,2,10),(3227,2,11),(2393,2,12),(997,3,3),(2802,3,4),(2437,3,5),(3161,3,6),(2828,3,7),(2719,3,8),(3382,3,9),(2852,3,10),(3438,3,11),(2730,3,12),(79256,3,34),(1496,4,4),(3301,4,5),(3107,4,6),(2492,4,7),(3586,4,8),(0x6c189,4,9),(3379,4,10),(2960,4,11),(2140,4,12),(0x8797a,4,14),(1159,5,5),(3504,5,6),(2339,5,7),(3106,5,8),(2805,5,9),(3591,5,10),(3557,5,11),(2481,5,12),(1179,6,6),(2988,6,7),(3236,6,8),(3041,6,9),(2025,6,10),(2647,6,11),(3177,6,12),(1834,7,7),(2189,7,8),(3209,7,9),(2982,7,10),(3154,7,11),(3924,7,12),(1694,8,8),(3417,8,9),(3015,8,10),(3207,8,11),(1721,8,12),(954,9,9),(3785,9,10),(2530,9,11),(3764,9,12),(0x82453,9,13),(0xd68ac,9,36),(0x2ecede,9,51),(610,10,10),(2615,10,11),(3230,10,12),(0xe6cba,10,48),(1398,11,11),(3304,11,12),(0x9f357,11,54),(1649,12,12),(0x20a1ba,12,46),(0x3d433,12,49),(49744,13,22),(12359,14,26),(3429,14,33),(0x1f440,14,34),(0x121e55,14,36),(0x24eab,14,45),(16729,15,17),(0x54835,15,52),(0x2aa78,15,55),(414,17,34),(8449,17,45),(18816,18,49),(48391,22,29),(25611,22,36),(0x4ffa5,22,45),(0x422bc,24,34),(61467,24,35),(0xa488e,29,35),(56984,29,46),(0x87ec9,29,52),(8843,32,33),(14296,32,45),(34430,32,48),(0x573dd,32,51),(0x33226,32,52),(43537,32,55),(0x55e86,33,34),(0x764e8,33,35),(0x36e0e,33,48),(0x26dda,33,52),(0x103fae,34,43),(0xa9cdd,34,46),(0x38136,34,47),(0x189dc4,34,48),(0x2765e8,34,49),(0x9171a,34,55),(0x47924,35,45),(0x1e3185,35,48),(0x696be,35,55),(0x22cbf8,36,48),(0xa6df8,45,48),(0xd6191,45,52),(0x3caa8,45,53),(6917,45,55),(0x2a6c8,46,47),(0xac8bb,47,48),(0xa97c1,48,48),(0x13e29e,48,49),(0x13c0ed,48,53),(35948,49,51),(0x85681,49,52),(70445,51,53),(0x649de,51,54),(0xc6c6c,51,55),(0xae842,52,55),(0x3d9de,53,55),(0x129a39,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2cecf,![1,-4,0,0,1,1,1,1,-1,-2,2,2,-1]),(13870,![2,3,3,0,-2,0,-1,0,-4,-3,1,3,4]),(1553,![26,-16,-27,-17,0,-10,8,11,2,6,-12,-15,40]),(526,![35,10,1,-40,-37,12,-6,-6,28,-31,9,-14,-29]),(156,![35,-4,14,20,37,11,-15,-40,11,-11,-11,-9,6]),(871,![12,-22,-40,16,-5,24,3,9,1,7,8,-9,-20]),(546,![14,20,-24,-3,-8,-17,1,9,3,38,-40,-28,27]),(139,![3,13,-7,-10,-12,-3,-8,2,11,8,14,-40,0]),(686,![9,-23,-40,12,14,1,-1,7,2,26,-2,-1,16]),(2345,![2,14,10,4,-16,-17,-1,28,-30,6,0,2,40]),(383,![10,-28,0,17,-7,-7,13,2,10,-38,40,-4,14]),(271,![16,27,-32,-28,-7,-33,35,-6,-21,14,40,31,-29])]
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
theorem conclusion : AffineWireTree.Solves t18782 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18782

namespace W113Vega13.C00.N18783
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18783
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18783.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,78422,0x1001010201110,[.raw 2 0x1f77f57 10 0x12f020133020a020006]⟩,⟨2,88888,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x21f3b,0x100102111100,[.raw 2 0x37df55f 23 0xf3205310530052e052d052c0421022004111e13012b02]⟩,⟨2,62065,0x110101002011,[.raw 2 0x35ddff5 6 0x13402013102]⟩,⟨2,11355,0x111021000011,[.raw 2 0x357dff5 10 0x1370200040130020404]⟩,⟨2,8500,0x1001020111100,[.raw 2 0x1f7f55f 10 0x1310201370224020006]⟩,⟨2,65998,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,43017,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,57377,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020f3205310530052e052d052c0421022004111e13]⟩,⟨2,78615,0x1011010200111,[.raw 2 0x1d77fd5 12 0x135012e012b022208013202]⟩,⟨2,26253,0x1011010201110,[.raw 2 0x1d77f57 10 0x12f020a040133020004]⟩,⟨2,11684,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013302]⟩,⟨2,3725,0x110101210001,[.raw 2 0x35dddfd 10 0x133020a020006012f02]⟩,⟨2,0x27b1b,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1300204040137020004]⟩,⟨2,68757,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,50436,0x1001010112100,[.raw 2 0x1f775df 6 0x13102013402]⟩,⟨2,43252,0x110121000011,[.raw 2 0x35ddff5 10 0x1370224020006013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18783.length) := [(4664,0,0),(8752,0,1),(8519,0,2),(7612,0,3),(8695,0,4),(8937,0,5),(7883,0,6),(8127,0,7),(9619,0,8),(8164,0,9),(8936,0,10),(7376,0,11),(8294,0,12),(0x278f5,0,34),(0x45af0,0,52),(3859,1,1),(8033,1,2),(9804,1,3),(8791,1,4),(8073,1,5),(9177,1,6),(9191,1,7),(7061,1,8),(8096,1,9),(8480,1,10),(9968,1,11),(10272,1,12),(3384,2,2),(11079,2,3),(9630,2,4),(7322,2,5),(9240,2,6),(8854,2,7),(7800,2,8),(9981,2,9),(7141,2,10),(9293,2,11),(11057,2,12),(0x5d76b,2,48),(0x11d73a,2,51),(0x281f6d,2,52),(3712,3,3),(7711,3,4),(8725,3,5),(8137,3,6),(8191,3,7),(8537,3,8),(8066,3,9),(9828,3,10),(8084,3,11),(6780,3,12),(0x1746b1,3,34),(4262,4,4),(8942,4,5),(7759,4,6),(8309,4,7),(8927,4,8),(7661,4,9),(10259,4,10),(7807,4,11),(7622,4,12),(0xbfa97,4,53),(4376,5,5),(8506,5,6),(8442,5,7),(9186,5,8),(9189,5,9),(7956,5,10),(8139,5,11),(8534,5,12),(4545,6,6),(8526,6,7),(8238,6,8),(8883,6,9),(7327,6,10),(8938,6,11),(8147,6,12),(4154,7,7),(9015,7,8),(8942,7,9),(8002,7,10),(8244,7,11),(8051,7,12),(4034,8,8),(7259,8,9),(10121,8,10),(8850,8,11),(8825,8,12),(3521,9,9),(9933,9,10),(9702,9,11),(7481,9,12),(0xab964,9,51),(4711,10,10),(6452,10,11),(9352,10,12),(0x133086,10,52),(4296,11,11),(7974,11,12),(39904,11,22),(0x64065,11,47),(3822,12,12),(61600,12,22),(0x75d9b,12,26),(0x14494c,12,46),(0xfc812,12,49),(0x22611,14,52),(49576,14,55),(0x59ed1,15,48),(0x2609b,15,52),(53334,15,53),(85260,17,33),(84630,17,48),(74583,17,51),(43538,18,33),(77593,18,34),(0x2849e,22,34),(0x7bcdd,22,36),(0x5f4a3,22,45),(38412,22,48),(26177,24,48),(0x289f2,24,51),(56236,26,34),(78585,26,48),(16308,27,48),(0x517f0,28,51),(4354,29,32),(37123,29,33),(0xdf5c2,29,35),(21764,29,46),(41257,29,51),(0x58466,29,52),(26592,31,48),(45547,32,33),(0xcd532,32,48),(0x1c4fd,32,51),(0xd5fd5,33,34),(0x2bca4,33,48),(75575,33,53),(0xe5a65,34,43),(0x1f9ed,34,46),(0x674b4,34,48),(0x2ac616,34,49),(0x104d77,45,52),(0x28a7e,45,53),(0x4f2b2,46,47),(82841,47,47),(0x2750c,47,48),(0x2c37c,48,49),(0x51771,50,53),(0x82f70,51,53),(0x48b97,52,53),(0x31e99,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(66,![12,-40,-20,0,2,16,11,10,2,1,40,-39,-23]),(844,![3,11,40,-38,-23,7,-2,7,-15,-32,28,6,-11]),(88,![38,-4,-12,-15,-1,1,6,1,-3,-13,-7,-7,40]),(176,![27,-8,25,32,40,17,-13,-28,-5,-27,1,9,-11]),(37906,![1,-4,-1,1,1,0,0,2,-1,0,2,1,-2]),(57,![26,1,-22,-11,23,-5,-30,-4,34,0,29,-40,17]),(16663,![3,0,-2,4,1,-1,1,0,-1,1,-4,1,4]),(63947,![0,0,1,4,4,3,-3,-4,1,1,-1,1,-4]),(912,![10,-11,-30,-33,-10,22,4,0,24,2,-40,1,-27]),(670,![18,-35,-26,29,10,-2,14,17,-34,-13,9,29,40]),(550,![4,-38,-27,29,22,29,-12,-13,18,13,30,-21,-40]),(809,![21,10,-34,-5,17,-18,-13,0,28,27,-15,-32,40])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18783 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18783

namespace W113Vega13.C00.N18784
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18784
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18784.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x8c98360,0x1001010201110,[.raw 2 0x1f77f57 10 0x12f020133020a020006]⟩,⟨2,0xb52f229,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0xb02d74b,0x100102111100,[.raw 2 0x37df55f 23 0xf3205310530052e052d052c0421022004111e13012b02]⟩,⟨2,0x1e29819,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020f3205310530052e052d052c0421022004111e13]⟩,⟨2,0x7770651,0x1001010112100,[.raw 2 0x1f775df 6 0x13102013402]⟩,⟨2,0xa47c85,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0x2904ca7,0x111201001011,[.raw 2 0x357df75 10 0x1340209040136020404]⟩,⟨2,0x3588203,0x110101002011,[.raw 2 0x35ddff5 6 0x13402013102]⟩,⟨2,0x3f6bbca,0x110101210001,[.raw 2 0x35dddfd 10 0x133020a020006012f02]⟩,⟨2,0x23d46ba,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x194bd24,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,0x4cbd3eb,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53605220120021d011a03160115010e010d0a13013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18784.length) := [(0xa8b5f,0,0),(0x151d30,0,1),(0x151f86,0,2),(0x152114,0,3),(0x151e4f,0,4),(0x151944,0,5),(0x151fd3,0,6),(0x151c28,0,7),(0x151c09,0,8),(0x151a5e,0,9),(0x1517bf,0,10),(0x152026,0,11),(0x151dbf,0,12),(0x4e6aba99,0,35),(0x1205855,0,51),(0x7541050b,0,52),(0xa89f5,1,1),(0x1517b2,1,2),(0x152198,1,3),(0x151fd3,1,4),(0x152241,1,5),(0x1520f5,1,6),(0x1519f6,1,7),(0x151c28,1,8),(0x1518de,1,9),(0x15190b,1,10),(0x151c26,1,11),(0x151b97,1,12),(0xa89db,2,2),(0x1518e7,2,3),(0x151c13,2,4),(0x1524ec,2,5),(0x1519be,2,6),(0x151a2c,2,7),(0x152012,2,8),(0x15209a,2,9),(0x151fad,2,10),(0x1516d5,2,11),(0x15153d,2,12),(0x2bf603fd,2,52),(0xa88ad,3,3),(0x151bb3,3,4),(0x151fe5,3,5),(0x151605,3,6),(0x151823,3,7),(0x152019,3,8),(0x1520d1,3,9),(0x151e65,3,10),(0x151871,3,11),(0x151752,3,12),(0x18b71ce85,3,34),(0xa8b79,4,4),(0x1517ec,4,5),(0x151a4e,4,6),(0x1522aa,4,7),(0x151a26,4,8),(0x45f2ffbc,4,9),(0x152309,4,10),(0x1518dc,4,11),(0x152077,4,12),(0xa89b4,5,5),(0x151c27,5,6),(0x152341,5,7),(0x1517f4,5,8),(0x151c5a,5,9),(0x15201a,5,10),(0x151df5,5,11),(0x1521ba,5,12),(0xa8c4b,6,6),(0x151c22,6,7),(0x151de1,6,8),(0x151fec,6,9),(0x151f77,6,10),(0x1518fc,6,11),(0x151beb,6,12),(0xa89a8,7,7),(0x152143,7,8),(0x151b0b,7,9),(0x1514eb,7,10),(0x151f5a,7,11),(0x1515b7,7,12),(0xa8c6b,8,8),(0x151ae9,8,9),(0x151f62,8,10),(0x151db5,8,11),(0x1520fa,8,12),(0xa8bfe,9,9),(0x1518a7,9,10),(0x15212a,9,11),(0x151d0e,9,12),(0x23ac1e2f,9,33),(0x1247b34a,9,45),(0x922daf63,9,51),(0xa8916,10,10),(0x1524b6,10,11),(0x1517a0,10,12),(0xa8ad5,11,11),(0x151a31,11,12),(0xb82c05b,11,43),(0x637fe37,11,46),(0x9d32354,11,48),(0x81fc1fb6,11,49),(0xa8cad,12,12),(0x72024e5,13,14),(0xd530f7f,13,22),(0x32489f9,14,33),(0x1a2d62e2,14,36),(0x50d6997,14,45),(0xb5e65ab,15,49),(0x10331599,15,52),(0xccea426,16,54),(0x4faace4,17,34),(0xe2b4b8,18,51),(0x10f64fd6,21,54),(0x27c2a7,22,26),(0x5721ee,22,33),(0x137111b,22,34),(0x6767dbe,22,52),(0x20bef0e,22,54),(0x15ec7db,26,54),(0x1184fb56,28,51),(0x2a9ad902,29,35),(0x1ab0d45,29,47),(0x840d401,31,54),(0x8c4914b,32,48),(0x1207c8c4,32,52),(0x859b5f8,32,54),(0x1521dbe1,33,34),(0x3e4ba78a,33,35),(0x1eacb0c4,33,52),(0x16d04f30,33,53),(0xe0ed289,33,54),(0x135c104f,34,43),(0x9286ce81,34,46),(0xa96c590,34,47),(0x4d776736,34,48),(0x8f586de,34,52),(0x8f51f9ce,34,53),(0x9ac4a45,35,46),(0x9892a1cf,35,49),(0x69a57d5f,35,54),(0x6248b00,36,53),(0xa950238,45,48),(0x53d0ac87,45,52),(0x153d41e9,45,53),(0x32e63155,45,54),(0x2d0a1864,46,47),(0x1c69b21b,46,52),(0x12c7f161,46,53),(0x1dc1d9f4,47,54),(0x1a128bbd,48,48),(0x61b2c525,48,49),(0x495c4c04,48,53),(0x8b07c7f,48,54),(0x2df80606,49,52),(0x3165be43,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x32c5f,![5,-32,-13,1,1,15,2,13,1,1,40,-27,-27]),(0xc13ae,![26,-40,-9,-1,2,13,0,19,-8,-10,22,7,-10]),(25714,![18,3,-40,-6,-4,-10,9,8,-2,3,-12,-15,39]),(0x60a6a,![3,15,40,17,-21,-39,0,37,-30,-9,31,4,32]),(0x41268,![40,-34,-20,-3,6,14,5,0,-3,-9,-7,7,15]),(40188,![12,15,-37,1,-35,-24,-5,40,-6,29,29,-37,36]),(0x5231c,![17,17,-1,-40,3,-3,-13,-13,9,6,0,-1,-4]),(0x7887a,![24,-40,-32,-1,4,27,5,1,0,-4,17,-14,-4]),(0x6e25145,![0,1,-4,0,-2,-2,0,2,2,4,-2,-2,3]),(0x2248a,![7,-13,-5,18,-16,-8,23,29,-35,-19,-11,30,40]),(0x10bb3b,![8,-40,-10,-11,13,13,4,-3,13,0,13,9,-16]),(0xf0e4e,![20,-7,-21,-12,3,-21,4,6,8,6,-7,8,40]),(0x87d08,![25,25,-16,-40,-18,10,-32,0,6,24,29,-26,-13])]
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
theorem conclusion : AffineWireTree.Solves t18784 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18784

namespace W113Vega13.C00.N18786
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18786
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18786.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x4f07894850fec334,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020f3205310530052e052d052c0421022004111e13]⟩,⟨2,0xa65b7317fe39a68a,0x100102111100,[.raw 2 0x37df55f 23 0xf3205310530052e052d052c0421022004111e13012b02]⟩,⟨2,0x3ff7a29d31458ac8,0x1001020111100,[.raw 2 0x1f7f55f 25 0x131020535053405330a30052d052b021f041d020f020d0f15]⟩,⟨2,0x31fefc8a739ebbc,0x100120111100,[.raw 2 0x37df55f 21 0xa3605350a3305310220021f021d04180a11012b02]⟩,⟨2,0x23bc98b66ebc559c,0x1001010200011,[.raw 2 0x1f77ff5 24 0x135020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x3ad9d7c02018a14,0x1011010200011,[.raw 2 0x1d77ff5 25 0x12b0222040f3205310530052e052d052c0421022004111e13]⟩,⟨2,0x4b0fbcdea52d40b0,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013202]⟩,⟨2,0x10f4c214ce93b0a8,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x9ff11967aec1ad98,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0xa0b8da21978fb7a,0x1000120101100,[.raw 2 0x1fdf75f 17 0x13002053505310220021f021d040d0a0d]⟩,⟨2,0x1398e993db9d0cee,0x1001010112100,[.raw 2 0x1f775df 6 0x13102013402]⟩,⟨2,0x1a972fa4511a20ee,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0x2d8f42b8a4b7a44e,0x111001210011,[.raw 2 0x357ddf5 27 0x53523230620011e091d011c021a03160313010e040d1e17013002]⟩,⟨2,0x19a59067692728d8,0x1011010201110,[.raw 2 0x1d77f57 10 0x12f020a040133020004]⟩,⟨2,0x347c80c01782c48,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013302]⟩,⟨2,0x196e6fb1f7f21458,0x1211010001111,[.raw 2 0x1d77f55 8 0x136020904013302]⟩,⟨2,0x42d42ee4565e51f8,0x110121000011,[.raw 2 0x35ddff5 25 0x535053405330a30052d052b021f041d020f020d0f15013102]⟩,⟨2,0x2baf676b0757c78c,0x110101210001,[.raw 2 0x35dddfd 10 0x133020a020006012f02]⟩,⟨2,0x3527f6e91ed0210c,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18786.length) := [(0x9b41d575b9578cf8,0,32),(0x38526a1270b8b1596,0,51),(0x2e6561b7e7b585e18,2,51),(0x1f96c6c207d1dc63c,3,29),(0x4e41d081513fe76ae,3,54),(0x3629d4759373fc6ec,9,33),(0x996341a27f7da71f6,9,51),(0x15dbaa36c77314c,12,14),(0x40fa17680cc4abc8,12,18),(0x1ded0de3d8e7ca3c,12,24),(0x3b2c8bbe782f6500,12,26),(0x10fbf73ed7bbeb37c,12,43),(0x41a0672f17a3c59a8,12,46),(0x4add7881840bd4b4,14,29),(0x1b136edff2e7094dc,14,36),(0x793ab769cf3c1a1e,14,43),(0xbc9f2e43589274a,14,51),(0xb0920383be023cfc,14,52),(0x14f13eb45957e71fe,14,54),(0xe919bc90f73aa5e6,15,52),(0x2887e39ab18c224e,16,48),(0x6f220045a9fb970,17,18),(0x8eb397db765f3150,17,29),(0x57f423e046ef46b8,17,33),(0x978f5813c831c058,17,53),(0x7a4535207417dec,18,18),(0xd496521e1a34588,18,29),(0x125259f87463d1298,18,49),(0x1aabd4d1f07dd82e,18,51),(0x1957f6284ea9cd84,22,26),(0x160ae747dd1f33b0,22,29),(0x2cc2dccbf0d4b883c,22,36),(0x616fba39229c6e0e,22,48),(0x288b4695de193444a,22,53),(0xb6e26868b869f136,22,54),(0x30ebf9a00662bf58,24,35),(0x32b3e1de39283d2e,24,52),(0x57c531967d33dd14,24,54),(0x199da7f1ffbb64a8,28,51),(0x6373a8e2d94bbef0,29,35),(0x1f5958d6e8e7bf658,29,43),(0x280b5ddbca981aae8,29,52),(0x2b0927f77c5a44118,29,53),(0x8e7cd595a01464f0,32,32),(0x750090a70d0e3ec8,32,33),(0x78d042cb4102ec0,32,45),(0x6370aada18b8be30,32,48),(0x11ce512ddd9e1af92,32,52),(0x7a4b42c6d25e5a64,32,53),(0x3ea007b6d8c345d38,33,34),(0xefe98d7fc68b55d0,33,35),(0xaf73227744ad04a2,33,52),(0xf4ce8b4432376ad4,33,54),(0x5d10cc5e3f4c8691a,34,49),(0x27578015ecbed7e,38,54),(0x22c0e270f6df3816,39,48),(0x26f5ffdb281e629,40,48),(0x55a5f744344dfd8,40,54),(0x19a4f3522e75e8b55,43,43),(0x137df98a490eda4,43,48),(0x245e3a798ec8d5cd1,43,54),(0x1fc2fcb8376b4573d,44,52),(0x6495fef762c3a90d,45,52),(0x34c19fe58ee15efd8,47,49),(0x1bf4a51c16ef28a37,48,48),(0x9cccb5d3e9b8bae6,49,49),(0x3d9b7b6d46d7f9b7,49,54),(0x871c6774aa52578b,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x47ff61cca7222848,![3,-1,-4,3,3,0,0,0,0,0,-3,-1,3]),(0x5071501e03255304,![1,-3,-2,0,0,1,0,3,-1,-2,4,-1,-2]),(0x56e293098788b0,![21,-27,-40,13,14,-12,3,15,7,-2,-23,24,27]),(0x3689fa16db1fc2bc,![0,1,-1,0,0,-1,-2,2,0,4,0,-2,0])]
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
theorem conclusion : AffineWireTree.Solves t18786 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18786

namespace W113Vega13.C00.N18791
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18791
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18791.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x3522441fa15fa,0x1001010100120,[.raw 2 0x1f777df 12 0x13901350131060134020404]⟩,⟨2,0x29076bf887870,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020f3205310530052e052d052c0421022004111e13]⟩,⟨2,0x17e5ddd7ddd9a,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x3547cd91f03c4,0x100102111100,[.raw 2 0x37df55f 23 0xf3205310530052e052d052c0421022004111e13012b02]⟩,⟨2,0xc142b20fcd7a,0x1001020111100,[.raw 2 0x1f7f55f 25 0x131020535053405330a30052d052b021f041d020f020d0f15]⟩,⟨2,0x59cc47465fcfe,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x17a1c04c351a4,0x1000120101100,[.raw 2 0x1fdf75f 17 0x13002053505310220021f021d040d0a0d]⟩,⟨2,0x1d1a6b14c2b90,0x110101011021,[.raw 2 0x35ddd7d 12 0x13402040401390135013106]⟩,⟨2,0x3aa1f66a38fb8,0x1001010112100,[.raw 2 0x1f775df 6 0x13102013402]⟩,⟨2,0x956818ab3d4e,0x1011010201110,[.raw 2 0x1d77f57 10 0x12f020a040133020004]⟩,⟨2,0x9ccc126f0ae2,0x1102111000,[.raw 2 0x3f5f57f 12 0x1360134013106012d020c04]⟩,⟨2,0x4adfdff08dfe,0x111021010011,[.raw 2 0x357ddf5 17 0x53505310220021f021d040d0a0d013002]⟩,⟨2,0xe187420c55a4,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013302]⟩,⟨2,0x8481062fa6ba,0x110121000011,[.raw 2 0x35ddff5 25 0x535053405330a30052d052b021f041d020f020d0f15013102]⟩,⟨2,0xf5df7bc47f04,0x1110010201111,[.raw 2 0x15f7f55 35 0x1ff3a3c35019134233001c32d022878230a1a0a1966161410180f300d02d41b013602]⟩,⟨2,0x2127e6d564b76,0x1001010100021,[.raw 2 0x1f777fd 10 0x135020c040138020404]⟩,⟨2,0x866896acb8ca,0x100102111000,[.raw 2 0x37df57f 8 0x13202012b020204]⟩,⟨2,0x196b6593024a,0x100101210000,[.raw 2 0x37dddff 22 0x13302012a01290128012701261421141a461601af11]⟩,⟨2,0x252bb311e7c46,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18791.length) := [(0x4aeaaa0979e1c,0,25),(0x459f6acb2fd1c,3,13),(0xb3eed6927b938,9,15),(0x24287383bfac,9,16),(0x7c1096dcd1d76,13,49),(0x2672a63c4150,14,15),(0x29d268bf00aec,14,29),(0x69c98c118d178,14,45),(0x1109e9ab6f2548,14,51),(0x1fd45ca46ae60,14,53),(0x24d7011643270,14,57),(0x231a250f5cfbe,14,58),(0x27ee3359b9a84,15,22),(0x166f5c4dab09c,15,28),(0x8312baf8173c4,15,48),(0x165ca83b76c7ac,15,52),(0x12a111bd6ea78,15,56),(0x8a6594f5ce908,16,49),(0x1bf511e5b5c90,17,53),(0x66c00c4b2076e,17,58),(0x7561d4f9eec,18,29),(0x12b7f7fc237f8,18,33),(0x524b9baf0b4a8,20,49),(0x7b4db8e6e073c,21,48),(0x2349c51180a64,22,25),(0xfc7a78d2fae2,22,44),(0x64026b609d724,22,45),(0x8bf3e21cf84f2,22,46),(0x8bf6ede47b570,22,53),(0x538788cbc64f6,22,57),(0x9a6a667d4f4,23,58),(0x703b375a39e94,24,35),(0x125f3aab3e90c,24,49),(0x3e698f9cb1200,24,50),(0x5d83a6ab4b7ac,24,52),(0x3c66e6df7989c,24,53),(0x45d610ad76758,24,58),(0x36a5f4e0abe44,25,54),(0xf999c69ff20a4,26,58),(0x345678de22024,28,29),(0x9d9869f40016,28,51),(0x42472cf6d529e,28,53),(0x6c10fbb20dbc,29,32),(0x3a720fb412b7c,29,35),(0x62c6a2133841c,29,50),(0x50ac4dcc8363c,29,52),(0x4149ed60deb42,29,53),(0x823e0b352e134,29,56),(0x24d7011643270,30,48),(0x4e77ce37610a,31,48),(0x4acafa656aade,31,58),(0x644d0838408ac,32,32),(0x62b16d7dd03e6,32,48),(0x36b54efe70f38,32,53),(0xfaf6f7714eb78,33,52),(0x5ce4dd9c464e,38,52),(0x21c13dd386b89,40,49),(0x96399827773a,40,52),(0x119fcd1c289b1,42,48),(0x18a133f69bfc15,43,43),(0x994e40b9cb5b6,45,48),(0x9e2e171b9bdc1,46,56),(0x2e2b4cfd0ba29,47,49),(0x1820a0039462,47,58),(0xc46dbec50ff7b,48,48),(0x82721a8f0840,49,55),(0xf5c16fdae950,49,58),(0x15cab9578fba83,53,54),(0x783d94d790ca,53,56),(0x17aae0c57acfe3,54,54),(0x1a10e383708d89,54,58),(0x74b95345c7e4f,56,56)]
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
theorem conclusion : AffineWireTree.Solves t18791 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18791

namespace W113Vega13.C00.N18792
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18792
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18792.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x470c5e769be4c34ee81526,0x11012000011,[.raw 2 0x3d77ff5 27 0x13a021932053114300a2d0f2c14230c2102190e11020f640c4b17]⟩,⟨2,0x985ceaae377938e34f66dc,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020f3205310530052e052d052c0421022004111e13]⟩,⟨2,0xaedac17bfff00ad902ad5a,0x1001010200110,[.raw 2 0x1f77fd7 31 0x139013501310605360534053301280a2414230a220821022002160a001e17]⟩,⟨2,0x1094c17ed5beaadab0d9664,0x1000120111100,[.raw 2 0x1fdf55f 10 0x130020404013a020b04]⟩,⟨2,0x4b6f64be3cf8c61e77cf62,0x1001010112100,[.raw 2 0x1f775df 6 0x13102013402]⟩,⟨2,0x68e5ef6bfc4e561ec76fb8,0x100102111100,[.raw 2 0x37df55f 23 0xf3205310530052e052d052c0421022004111e13012b02]⟩,⟨2,0xcdfd0be42f5af5de357c60,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x12bfdd77eb44b3d41be63c,0x1011010200110,[.raw 2 0x1d77fd7 14 0x13901350131020a080132020004]⟩,⟨2,0x29c4fcf71edd569ae3a738,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110135020c04]⟩,⟨2,0xadcdd25439a62d0085e44,0x110101002011,[.raw 2 0x35ddff5 6 0x13402013102]⟩,⟨2,0x679e941b80662eee0b7678,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0xa3fde456bc55a808fa4f16,0x110121000011,[.raw 2 0x35ddff5 32 0x1e3a1e3523341e335f303c2d012832240a1f241d0a10020f180d01911b013102]⟩,⟨2,0x7f37904e3ce8abda837ada,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,0xabb7a55f3814173c25dbc4,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12e020c020a06013202]⟩,⟨2,0x1ddc7b1d163db78720454a,0x1011010200011,[.raw 2 0x1d77ff5 25 0x12b0222040f3205310530052e052d052c0421022004111e13]⟩,⟨2,0xe29af1f0b14b3e00b6812,0x1011010201011,[.raw 2 0x1d77f75 12 0x1340131012b022208012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18792.length) := [(0x703df838a77455d701530ec,0,52),(0x9a9bdc0f70d1a7ffeebe1e,2,56),(0x1394387b1d5a31a233fd1cc,3,15),(0x37e40bd569186c64a3e4ff0,4,22),(0x176a6e55c020ede543075c,9,33),(0x5197b66972d28b78ef355ec,9,51),(0x106f781827f119b558665c06,9,53),(0x140a53a67cf1c1bd3cd4778,12,13),(0x46d803a9be16acbe8e45d40,12,26),(0x338a423c5bf33298f23857e,12,49),(0x65c2c7c65db87a920da21c,13,14),(0x6268f6e0cea99305f330c0,13,22),(0x414c33839ebde51ee748f4,14,15),(0x2bd668b7ab14c4584db6764,14,35),(0x45b0eb9223545427e7b9ce,14,51),(0x6216a920080250d42eb0b2c,14,52),(0x1645914ba35f0d41d2a224a,14,57),(0x5b7f42fc603c4079e2d59a,14,58),(0x1cb2e58511d8fe87bfc050,15,22),(0x4a90abd3a8ba26fc12225e,15,48),(0x1df740dae45b9ce32f17d5c,15,52),(0x86016370abdeb014e765f8,16,48),(0x51b3ef01cc830ae4c8398c,17,33),(0x8f7e7b99593cf8a6bec190,17,34),(0x6d4c49a43137f6080c7dda,17,51),(0x4bf793dd671323a4540c72,18,18),(0x3c1d3effc541ff29627cc8,18,33),(0x2e1db2fb23419cf4f0627a6,18,49),(0x1f102e5468ba9ce1a6d8aa,18,51),(0x1855f48f030bb6bd58d4c84,20,48),(0xa77e92015ed91807837dca,21,48),(0x47bf3dccac9e7c535f60c8,21,57),(0xa6d3f2972aa352d4c9c610,22,33),(0x15b11f99f4052e068541360,22,36),(0x1ac6eaf8995c41dd603ffd6,22,45),(0x378c799ae62c0a585973554,22,53),(0x4cf8bf753bfc5d7d3a2364,24,33),(0x3d5781136dbd7a93d2ac78,24,34),(0x788270a5936b30db28ef62,24,57),(0x156571a5d1dc1d5c64feca4,28,52),(0xec6375535592cc66d431cc,29,33),(0x34b12ac783f8f9768d2c810,29,35),(0x1cc6f11de9488dad51da0f6,29,50),(0x250c7059bdc100f76b78450,29,52),(0x1cbef893a9fcb8a4dd3c8e,29,53),(0x224c4a51338dda7f022a694,29,54),(0xb10091f7a8df1c5c877b16,29,56),(0x1392eb7b42d1d157b4b56e,30,48),(0xe1c35d603f47c9424c2f38,32,32),(0x3b8e492c681e5f93d396a00,32,48),(0x30d90dc0fa891eb8f0cfd4a,32,52),(0x525121917a095d761ad008,32,56),(0x52b2ec045b677c699f023d0,33,34),(0xa2e352b9e674413855e42c,33,48),(0x540c791ce723b013f7201e,33,56),(0x48f065e99536d22af8f57e,33,57),(0xb3a374f59c373687ed6dc2c,34,49),(0x166bc34ff5f186da0dce3e8,34,56),(0x97c55fb98f441b96fe176,41,48),(0x65923cc23be16a9634f99,42,48),(0x17e9992f2f8080dc0b897ec,45,57),(0x1cd213371e5c811a6fa8dcc,46,57),(0x12cc509e0b0e58cf5a7e2c,49,57),(0x1bc5e26255e174e1bc4a9f,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1c545f6bbadf3367cb906a,![3,2,0,0,3,3,-4,-3,1,-2,4,-4,2]),(0x301bf15a096694456c436a,![1,-1,-4,3,2,-2,-1,2,2,2,-1,-1,1]),(0x84f4521a554a9fd63c818c,![0,4,2,3,-2,-2,-2,3,-4,2,2,-2,2]),(0x4c2495597117a471dbb2,![3,39,16,26,-24,-24,-18,35,-40,23,25,-18,18]),(0x1d4858d69a4fef130c0cc,![15,-36,-6,-11,-1,11,1,31,-13,-24,40,1,-15]),(0x4453ab0120403b6e2ffdfc,![4,3,-2,-2,-3,-1,-3,2,1,1,1,-3,3]),(0xda21239255ed8cbddf4,![14,-31,-40,-13,14,3,3,1,34,9,-29,3,-3])]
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
theorem conclusion : AffineWireTree.Solves t18792 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18792

namespace W113Vega13.C00.N18793
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18793
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18793.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x6fe71d2071fc,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020f3205310530052e052d052c0421022004111e13]⟩,⟨2,0x5ff18bb21ef2,0x1001020111100,[.raw 2 0x1f7f55f 25 0x131020535053405330a30052d052b021f041d020f020d0f15]⟩,⟨2,0xa059bd24f50,0x1001010112100,[.raw 2 0x1f775df 6 0x13102013402]⟩,⟨2,0x819157d302ee,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x38802054d234,0x1000120101100,[.raw 2 0x1fdf75f 17 0x1300205390531052d021e041d040d0f0d]⟩,⟨2,0x4d84a27e157a,0x100102111100,[.raw 2 0x37df55f 23 0xf3205310530052e052d052c0421022004111e13012b02]⟩,⟨2,0x7b11dee8f44,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,0x6c2903afcb56,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013202]⟩,⟨2,0x348350884e72,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,0x25e6aeef462,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601340131020c08012d02]⟩,⟨2,0x16d959ceade,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110135020c04]⟩,⟨2,0x394b54dd658,0x111001210011,[.raw 2 0x357ddf5 25 0x52e3c230620021e0e1d021c021a04160413060d2d15013002]⟩,⟨2,0xd75713f7214,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0x13bb49c12d92,0x110101002011,[.raw 2 0x35ddff5 6 0x13402013102]⟩,⟨2,0x31cb8bbbb60c,0x110101210001,[.raw 2 0x35dddfd 10 0x133020a020006012f02]⟩,⟨2,0xc0a2bd29e4e,0x1001010200011,[.raw 2 0x1f77ff5 24 0x135020c04012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18793.length) := [(0x17897c69d378,0,15),(0x17be3154e6e64,0,52),(0x56f629da61250,2,56),(0x22f47715912b4,9,51),(0x13fdd2d8a33c4,10,52),(0x958ad36dfb48,11,49),(0x116ed12982080,12,13),(0x1956575d1dc44,12,14),(0x4b0536eaa41c,12,18),(0x1bffa132d36a0,12,24),(0x126262edfd95c,12,26),(0x203a7b0d0b58,12,33),(0x5b354fd332a10,12,57),(0x6d9b9f95d8a8,13,14),(0x6951fb093e50,13,22),(0xc123b20a838,13,57),(0x22db2fe4d4c,14,33),(0xc682665fc940,14,34),(0x42981a66cf20,14,36),(0x18b6cbfbcfd14,14,52),(0x4eda1f5d394,15,18),(0x27b3ae132840,15,22),(0xfa3e7dc2f748,15,52),(0x6341332fe4a0,15,57),(0x3b8c568f68e4,16,48),(0xadde3c92a75c,17,34),(0x1487ce59c9478,17,51),(0x191b6eba9710,18,29),(0x3f3092c9423c,18,33),(0x1cd3554562c2,18,48),(0x72b7b0c16b98,18,57),(0x54c53de17b78,21,48),(0xc8668d9d14dc,22,33),(0x1f1953d43ec50,22,36),(0x8185289e5b40,22,48),(0x9f55608639f4,22,51),(0x2c9032e699e32,22,53),(0x15e21abc96ea,22,56),(0xf8f43503ee68,24,34),(0x8772ce2e9820,24,35),(0x4c073ca4fb2,24,52),(0x9ce6d74e0376,24,53),(0x70090fb5ea9a,24,55),(0x78d49d51e3f8,26,49),(0x1165be93127a0,29,35),(0x6f314701f238,29,46),(0x4956d4c26a90,29,51),(0x1949da08c603a,29,52),(0x19009e912aa50,29,53),(0xd1acdb446150,29,54),(0x5019b1e9afdc,29,56),(0x12be6b1b4728,32,32),(0x597477d595b4,32,33),(0x95e227d20f06,32,52),(0xa6a8d34232a4,32,56),(0x2376a4e4466b8,33,34),(0x4e8f71ffa678,33,55),(0x6354d702d54e4,34,49),(0x268b81f78dc86,34,56),(0x1a0e6a98d126,39,48),(0x5664785c3d1,40,57),(0xaa4d588906c,42,48),(0x7b1de9176eca,47,49),(0x11305fea6f64f,48,48),(0x6fd0376e560f,48,51),(0xaab8a3a2e728,49,49),(0x9bd1e87791a5,50,57),(0x5cdb18e13714,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6d2e212811b4,![0,2,0,1,1,0,0,-3,1,2,-4,0,2]),(0x9a082426b404,![2,3,1,-1,-3,-1,-1,1,-1,0,2,-1,4]),(0x40cf9349dc40,![1,-2,1,-3,-1,4,0,-1,-1,-3,3,0,-2])]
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
theorem conclusion : AffineWireTree.Solves t18793 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18793

namespace W113Vega13.C00.N18795
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18795
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18795.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x24aa31c7a,0x2100100111100,[.raw 2 0x37df55f 10 0x1390134013106012b02]⟩,⟨2,0x7cf0325c6,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020f3205310530052e052d052c0421022004111e13]⟩,⟨2,0xc7972ab18,0x100102111100,[.raw 2 0x37df55f 23 0xf3205310530052e052d052c0421022004111e13012b02]⟩,⟨2,0xc44f71b4,0x1001010201110,[.raw 2 0x1f77f57 37 0x12f0202c5390cf238323508cc3402932d642b0b2a092904a62405a82001dc1d5a150cf219]⟩,⟨2,0x3d1a2e9b2,0x2001010111100,[.raw 2 0x3f7755f 10 0x1310201390134012b06]⟩,⟨2,0x4f31619d4,0x1001010112100,[.raw 2 0x1f775df 6 0x13102013402]⟩,⟨2,0x274e9ba3a,0x1001012110100,[.raw 2 0x1f775df 10 0x131012c012b06013402]⟩,⟨2,0xb4a7e271c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x1b4b7d8ee,0x110101002011,[.raw 2 0x35ddff5 6 0x13402013102]⟩,⟨2,0x1a596a276,0x110101001012,[.raw 2 0x35ddf77 8 0x134020138020204]⟩,⟨2,0x6d1a7314,0x1001010110002,[.raw 2 0x1f775ff 8 0x138020134020204]⟩,⟨2,0x2f8736b48,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1360201340131012d020c08]⟩,⟨2,0x49bce0894,0x110101210001,[.raw 2 0x35dddfd 37 0x2c5390cf238323508cc3402932d642b0b2a092904a62405a82001dc1d5a150cf219012f02]⟩,⟨2,0x47107d0a2,0x111021010011,[.raw 2 0x357ddf5 17 0x53505310220021f021d040d0a0d013002]⟩,⟨2,0x187bd440a,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0x4e1925484,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013302]⟩,⟨2,0x732070b6,0x1011010201110,[.raw 2 0x1d77f57 12 0x12f020a0401380134012c06]⟩,⟨2,0x3055c09bc,0x110101211000,[.raw 2 0x35ddd7f 27 0x132020a040f39053705350530142e0f2b041a02160212020e2315]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18795.length) := [(0x664792b3c,4,22),(0xd389969bc,9,13),(0x4c9484ba8,9,16),(0x34de8c66f4,9,33),(0x8749def69a,9,51),(0x6a5242038,10,22),(0xf6f414a8c,13,49),(0x21dad89ca2,13,52),(0x109696949c,13,56),(0xa98bee168,14,29),(0x253afbd7c,14,33),(0xd97b697e4,14,45),(0x1493feae64,14,48),(0xc69eac520,14,57),(0x651a4448,15,22),(0xe0919a3e0,15,48),(0x1569f9230,15,52),(0x40da47b42,16,48),(0x1c1c0c91c,17,29),(0xc79f7ad0c,17,53),(0xc79f7ad0c,17,57),(0x1d96862faa,18,49),(0x5cf0c4cb4,19,52),(0x13f03e02c,19,54),(0x1eaf94d24,20,22),(0x66fd257c0,22,33),(0x39de9fc514,22,36),(0x3913e62160,22,53),(0x57d1f8d94,23,57),(0x17c8d0f07c,24,47),(0x2c371097a4,24,52),(0xa1fb66326,24,53),(0x1019e0500,25,52),(0x43e1bad68,25,54),(0x4f2badd0c,26,49),(0xa5066c27c,26,52),(0xe70e79c0c,26,54),(0x22cd7b2bf0,26,57),(0x6e3ddb5ec,28,32),(0xafc7bb3d0,28,33),(0x507b68ad0,29,35),(0x234db5f264,29,50),(0x732a6c410,29,53),(0xd943a1dd4,29,54),(0xf1313657c,32,32),(0x262125cbe,32,46),(0x2e6e70cadc,32,48),(0xa8be8d3b2,32,53),(0x76746e90c,32,56),(0x44d1fdd598,33,35),(0x473ee0d6f4,33,52),(0x74a4d990e,33,53),(0x1d90b88e7e,33,57),(0x172cd87ce,38,52),(0x2e99ef57f,40,56),(0x46ca870c,41,52),(0xfc31d5ec,42,48),(0x35700b94d3,43,43),(0x946f365bb,43,54),(0x42680d593,43,56),(0x9a4488a8e,43,57),(0x42223a2a9b,47,49),(0xc0a190da,47,54),(0xdb8cee1f2,47,57),(0x2ad4919def,48,48),(0xd027c2e5,48,57),(0x1305ec8c55,49,49),(0x36815b538,50,56),(0x1856fff12c,51,52),(0x3226cf56e0,53,54),(0x1e27044a3a,54,54),(0x365df44b9,54,55),(0x33773a25d7,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18795 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18795

namespace W113Vega13.C00.N18797
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18797
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18797.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x426e3ecb123bf920452c74,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020f3205310530052e052d052c0421022004111e13]⟩,⟨2,0x12d55c1d57300591efe8ac,0x1001010201110,[.raw 2 0x1f77f57 23 0x12f0219380f34053314240a220a20041d0215040e1913]⟩,⟨2,0x5038ad6f7e08ce01bebdfc,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x396ae376b853dd5f37007e,0x100102111100,[.raw 2 0x37df55f 23 0xf3205310530052e052d052c0421022004111e13012b02]⟩,⟨2,0x2642f544c9d2502978f1a8,0x1001020111100,[.raw 2 0x1f7f55f 25 0x131020535053405330a30052d052b021f041d020f020d0f15]⟩,⟨2,0x2e28c35b7d3f98c159afe,0x1001010200011,[.raw 2 0x1f77ff5 26 0x1380137013506012a012901280127012614214620141a01af11]⟩,⟨2,0x238953fdb50af0d8fbd9b4,0x1011010200111,[.raw 2 0x1d77fd5 12 0x1380137012e020a08013202]⟩,⟨2,0x1dbee99c01834f3a6148e,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13801370136013401310a012d02]⟩,⟨2,0x40a4e6a0973fb349ff2e4,0x1011010201110,[.raw 2 0x1d77f57 10 0x12f020a040133020004]⟩,⟨2,0x1209a7fe9e234252443ee,0x1001010110002,[.raw 2 0x1f775ff 8 0x138020134020204]⟩,⟨2,0xfa45675b5a4aa5ac13932,0x110101210001,[.raw 2 0x35dddfd 23 0x19380f34053314240a220a20041d0215040e1913012f02]⟩,⟨2,0x39a963bb9459676c1be5a,0x1001010112100,[.raw 2 0x1f775df 6 0x13102013402]⟩,⟨2,0xb7193122c00983adcc628,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x136020c0401340131012d06]⟩,⟨2,0xc311f21f3d5bb5e5b0da,0x111021010011,[.raw 2 0x357ddf5 17 0x53505310220021f021d040d0a0d013002]⟩,⟨2,0x230e96be92b3e1307205f8,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0x1ddc7e99a8c92a5b36cc1e,0x110101211000,[.raw 2 0x35ddd7f 12 0x132020a0401380137012e06]⟩,⟨2,0xb6ca55c51aef629333820,0x110101002011,[.raw 2 0x35ddff5 6 0x13402013102]⟩,⟨2,0xdc6bd060617cc89dcaa5e,0x110121000011,[.raw 2 0x35ddff5 25 0x535053405330a30052d052b021f041d020f020d0f15013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18797.length) := [(0x110423b29326c66830ed4,1,58),(0x18981d21a37412e94e1b3e0,2,51),(0x18d2b5300828dcbd0392c5e,3,56),(0x3a482b2229de5f7e6bc51e,4,58),(0x50a9badf6d643212960f14,10,14),(0x60648d7edc4adbe7f80b68,12,57),(0xd5f5f142d757bb4958a96,13,52),(0x38dc4a4c2835e439798cb4,13,56),(0x911d08471e77b6d17b662,13,58),(0x153dc8e297e54fbbce6f8e,14,29),(0x3dd2a0e6e4417a31075728,14,33),(0xbbe6402f7541ee2a580138,14,34),(0x3c459e073f21ea9e287a6,14,53),(0x3e2df4eb04c2f676b112f2,15,52),(0x8524709e8c0924b0d127b6,16,48),(0x10f1fa478eb50371ef61ca,17,29),(0x3a0d512736a2d73f83a8c0,17,33),(0x728855eb2323e5f0d47318,17,51),(0x2052f59ce143cd64d436de,17,53),(0x2dc8f0f8c7d8397ba17a4,18,48),(0x364ce5aea6598136054da2,18,56),(0x4f8e61e1303f8fcb5ff8c,22,33),(0x1a0ebd395b39ccc07794a08,22,36),(0x4ce582ffdeec602f08e8ea,22,45),(0x3906ca808bcf28d7518f20,22,51),(0xef0f60507175f5ae21fe36,22,53),(0x4aeb3e32692cc86c344452,24,47),(0xa954850b8a0d6dad91f78,24,56),(0x49264cec938f357a79a876,25,58),(0x425addd3e93e0a64ad357e,26,56),(0x16bea562fb932426db29d8,28,33),(0xecf2c5aa19a780e2f575c,29,33),(0xda1b75670215d82279ca54,29,35),(0xe93def6def99a93211b842,29,52),(0xfce3fc011f44eba5b0ff12,29,53),(0x79482b87ce27ab7fc2658d,29,54),(0x34e34bd616f239202bad49,29,57),(0x36936d8eaea2acf2d7c9e4,32,32),(0x2c34c0c373a1b5ae021360,32,33),(0x1169624c6bcdd1e933da24,32,46),(0xad715b639ffcc3ca5df9cc,32,48),(0x43fccd9f9e21718f19d3f4,32,52),(0x13706eba06c0b0618f28b58,33,34),(0x11947b9d57e00d21061470,33,35),(0xbb4b53028f213c176c144c,33,52),(0x1281f3295119ddb183327c,33,58),(0x15709076258c823d777e656,34,49),(0x5c23f3ceaf915adabb0a9a,34,54),(0x68f55ba718da06711e13a8,34,57),(0x1995f26e91b6e4459994a7c,35,48),(0x1575b5068cfc56a26e3dea,38,52),(0xa3d673f65de2bbda4c2,39,48),(0x7286aed996f1efae67842,40,48),(0xcad1fccef76775d072692,40,56),(0x2667339920dfceeb2040a3,43,55),(0x10dacf61d2cd71c955fc85d,45,52),(0x10dece7103cd1a59d74d292,47,49),(0x325218b23b88989b37ea73,48,48),(0x3de066af46ee13d022ee1,48,51),(0x1f59b41ba2013a1530b539,49,56),(0xd24b1b872f357b649d887,50,56),(0x23a0ce9d3bdcd26a8269575,51,54),(0x105ad4211ac138c69f6f141,51,58),(0xbb4123946c11136b85051,53,54),(0xdebf4c04d3a011858c4a25,53,55),(0x6d0eb6c43da26392c6bc69,55,56),(0x11156bc2ea07eb9b12ae63e,55,58),(0x331bd2374cf4467bb2c9f,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1bdac64e50ded5198d1d90,![0,4,0,1,0,0,1,-4,1,2,-3,-2,4]),(0x28e11184e5972a4f18f0ec,![0,0,2,2,3,3,-2,-4,1,1,-2,0,-3]),(0x14e23b1aac39dca8d700c,![1,3,3,3,0,1,-4,1,-4,1,2,-2,3]),(0x3ecb45fd3da26463bab4,![2,-8,2,-17,-5,28,-2,3,-13,-26,40,-26,-27]),(0xa0b477c6192c9d5ae10c,![1,12,1,-40,-32,-24,17,23,6,-2,1,-13,17])]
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
theorem conclusion : AffineWireTree.Solves t18797 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18797

namespace W113Vega13.C00.N18798
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18798
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18798.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1b232724f3e55e,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020f3205310530052e052d052c0421022004111e13]⟩,⟨2,0x1e0d537e5fd576,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x999f9f157877a,0x1000120101100,[.raw 2 0x1fdf75f 17 0x13002053505310220021f021d040d0a0d]⟩,⟨2,0xc3a4eab13cf90,0x1001020111100,[.raw 2 0x1f7f55f 35 0x131027d3a01963501af3403a93002932d04280126281f01a01d28100a0f6e0d048d19]⟩,⟨2,0xb95601ec03fa8,0x1001010112100,[.raw 2 0x1f775df 6 0x13102013402]⟩,⟨2,0x2c49d9c43ca98,0x1102111000,[.raw 2 0x3f5f57f 12 0x13602030401380137012d06]⟩,⟨2,0x315a3738f3da0,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13801370136013401310a012d02]⟩,⟨2,0x98a2f6e80992,0x1001010200111,[.raw 2 0x1f77fd5 12 0x1380137012e060132020a04]⟩,⟨2,0x8bf1dcaba310e,0x111021010011,[.raw 2 0x357ddf5 17 0x53505310220021f021d040d0a0d013002]⟩,⟨2,0x30dcd291aa0f6,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0x17251917d85f28,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013302]⟩,⟨2,0x28203530cdb18,0x1011010200111,[.raw 2 0x1d77fd5 19 0x53a0538021d04160210020e0a020a0f013202]⟩,⟨2,0x8162e142e1112,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x138013701360601340131012d06]⟩,⟨2,0x16a7bd31e6076e,0x100102111100,[.raw 2 0x37df55f 23 0xf3205310530052e052d052c0421022004111e13012b02]⟩,⟨2,0x76da5d1aa2e8c,0x110101211000,[.raw 2 0x35ddd7f 12 0x132020a0401380137012e06]⟩,⟨2,0x7a565bbc49f04,0x110121000011,[.raw 2 0x35ddff5 35 0x7d3a01963501af3403a93002932d04280126281f01a01d28100a0f6e0d048d19013102]⟩,⟨2,0xe6e0a2d0704a8,0x110101210001,[.raw 2 0x35dddfd 29 0x463a01b4387d34032a28231e2216213220161d160f140e01b417012f02]⟩,⟨2,0x4fcf97c527e1e,0x1001010200011,[.raw 2 0x1f77ff5 26 0x1380137013506012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18798.length) := [(0x2120b9ee72d2134,2,34),(0x813428dcdfb3d4,9,51),(0x71cec94ab054f6,9,53),(0x174afcc084ca9ce,9,58),(0x411270f967d3b6,10,52),(0x89bbbb3503fe68,11,24),(0x4d5d8cd58295f8,11,49),(0xfaa36b9b8410d4,12,49),(0x545d675f266e2a,12,56),(0x7e582c36cc1ada,12,57),(0x3590b3b1f7dcc,13,22),(0x4ccf3d9995428,13,52),(0x5682802f3011a4,13,56),(0xa1b88a83949d4,14,15),(0x2e7ba1ecdd2908,14,29),(0x13cb21f31dd328,14,33),(0x1376c8f684d098,14,45),(0x18db6d8b610d9a,14,52),(0x23faa33d214fea,14,55),(0x857ada07f411c,15,22),(0xb0ccb87f4811a,15,48),(0x736a3c3a66a4a0,15,52),(0x1c3db07ba08b8,16,22),(0x1bde0e37f18986,16,48),(0x1d4376266871c,17,29),(0x3f2e9677d5039c,17,34),(0x219ba92e7fba90,17,51),(0x15768a2d330a52,17,53),(0x65275975b493c,17,58),(0x1c4ea1110e9f62,18,56),(0x6af7ea9140dc0,22,33),(0x1108bfa5926eb84,22,36),(0xb777705d88552,22,45),(0x843703e4e54194,22,53),(0x307562d20a79ce,22,56),(0x70b03033804ccc,24,34),(0x10787fac429e88,24,47),(0x3f9d52266d2586,24,49),(0x6d6c16651a720,26,49),(0x174ab4a2c82804,28,33),(0x12ff1ec10d8b34,28,55),(0x1871a7eac0eec,29,32),(0x119e7126859d10,29,33),(0x47c05b24926bc,29,35),(0x591a4017f4b936,29,50),(0x1e49d5db85f5d4,29,52),(0x8e62a8ae881baa,29,53),(0x6dacfd428e1db8,29,58),(0xdf499de19d264,32,32),(0xbd23113289744,32,33),(0x149ddcd564e948,32,34),(0xa4eee6ab274a4,32,58),(0x460165aed4d284,33,34),(0x47c8d0448b2a0c,33,52),(0x266d9d85590072,33,55),(0x57baffe98f68b,38,52),(0x166ae43bb41be,40,52),(0x27180f6bf86ec,40,56),(0x3888c7f5d2a9b4,45,48),(0x6b4bdaf583617,46,48),(0x50fc4c5fd18d84,46,55),(0x35376ce47f108f,47,49),(0x15b25f086fe6b24,48,58),(0x1e0b51596454b4,49,55),(0x3977402e41731d,52,56),(0x18bda4753e85f6,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xd767926b271f4,![1,4,1,2,-2,-1,-3,2,-2,1,4,-3,1]),(0x854579110cd8c,![4,1,-3,-3,4,-1,1,-1,-4,3,1,1,-1]),(0x1b45c88d545248,![0,3,0,1,1,-1,0,-3,1,2,-3,0,4]),(0x296db3afa962a4,![1,2,0,-2,-4,-3,0,3,0,1,1,0,3])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t18798 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18798

namespace W113Vega13.C00.N18802
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18802
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18802.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xd67e2e4e72cc592,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020f3205310530052e052d052c0421022004111e13]⟩,⟨2,0x70afab16d59b0fe,0x1001020111100,[.raw 2 0x1f7f55f 25 0x131020535053405330a30052d052b021f041d020f020d0f15]⟩,⟨2,0x98b28953c1efaa4,0x1001010201110,[.raw 2 0x1f77f57 10 0x12f020133020a020006]⟩,⟨2,0x5b8627e324da44a,0x1001010112100,[.raw 2 0x1f775df 6 0x13102013402]⟩,⟨2,0xb3aa9aa8a809a2,0x110101210001,[.raw 2 0x35dddfd 10 0x133020a020006012f02]⟩,⟨2,0x5e8b07121b5fb34,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x54c17ab1ace395c,0x1000120101100,[.raw 2 0x1fdf75f 23 0x1300205380a370a31052d0221041e061d080d0a0b1e13]⟩,⟨2,0x662ad0f04985df6,0x1001010110002,[.raw 2 0x1f775ff 10 0x137020c040134020204]⟩,⟨2,0xbaa045a6d2cdcf2,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x47c9c05417a235c,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12e020c020a06013202]⟩,⟨2,0x5c1b0a18961d2ec,0x100102111100,[.raw 2 0x37df55f 23 0xf3205310530052e052d052c0421022004111e13012b02]⟩,⟨2,0x7cee9c3af17df4a,0x1102111000,[.raw 2 0x3f5f57f 10 0x136020304012d020c04]⟩,⟨2,0x2ef724fe99cb238,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x136020c0401340131012d06]⟩,⟨2,0x2742ab0fda55994,0x111001210011,[.raw 2 0x357ddf5 25 0x52e3c230620021e0e1d021c021a04160413060d2d15013002]⟩,⟨2,0x2f12a47db3669b4,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0x13c3a132276dbf0,0x1012110100,[.raw 2 0x3f775df 12 0x1360131012d060134020c04]⟩,⟨2,0x22ebdeb1e10a9ea,0x110101002011,[.raw 2 0x35ddff5 6 0x13402013102]⟩,⟨2,0x50a63199d1cccca,0x1010200011,[.raw 2 0x3f77ff5 23 0x135020539022108200217021502110210020f1e0c1913]⟩,⟨2,0x9fae64a4f8ce670,0x1001010200011,[.raw 2 0x1f77ff5 24 0x135020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x7bec8aeae6f044,0x1011010201100,[.raw 2 0x1d77f5f 19 0x13a0205350a3304210219021302100a000f0f]⟩,⟨2,0x374902f323ac51a,0x11012001111,[.raw 2 0x3d77f55 23 0x53a0f38053605310530052e0621040e14110133020c04]⟩,⟨2,0x4e69395a87bd83a,0x110121000011,[.raw 2 0x35ddff5 25 0x535053405330a30052d052b021f041d020f020d0f15013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18802.length) := [(0x183b2393c579b614,11,26),(0x55ee3c6fe2e6fb4,13,14),(0x1c10bec3192f74c,13,22),(0x15e97c03c190212c,13,52),(0x35bddf69e81f2ff0,13,57),(0xed99a0fb9bbd208,13,58),(0x8791defab8cf430,14,16),(0x32f23147f25f21c,14,29),(0x1e66b6fce31db8c,14,33),(0x1494dcbe06ab9dbc,14,43),(0x23c99170c8f5749c,14,45),(0x9521af138757160,14,53),(0x1faf648b2f08ccc,15,33),(0x99ee192634c4bc,15,52),(0x298002afb2539e5a,15,58),(0x343b1717f0e0b34,17,24),(0x14e5b530f3f50ac,17,29),(0x133dc324c698978,17,34),(0x397bfcab8c25024e,17,51),(0x6bb13741b6ab7ce,17,57),(0x111cef71e891808,18,24),(0x2dc327212f80e90,18,55),(0x14c0232405637e66,18,57),(0xd822ab529b178a6,19,57),(0xb3712f6fcd655e,20,53),(0xacaa9f1b1b78690,21,29),(0xb83a3b0bc88164e,21,48),(0x1da2f5c40b71310,22,45),(0x62d3f79734266f2,22,55),(0x316c3401367eae10,24,35),(0x1e7b97c116dc1c44,24,47),(0x277d447f17078616,24,57),(0xb83a3b0bc88164e,25,53),(0xc1d91c9e2bcdb0a,25,57),(0x28e614968c1ed99e,25,58),(0x3b5c0985902c590,26,26),(0x61cc76e9edb7fbc,26,47),(0x24de05c6df6f7ada,26,53),(0xc947cfa18996b02,26,57),(0x5969b687b8bc426,27,52),(0x45feb767d8b75b8,29,32),(0x214da3b3acf00c,29,39),(0xd5d71ac621e5b6e,29,46),(0x3b05dbc7766e452e,29,51),(0x1ee3d3f08e7f9d1a,29,53),(0x3510d07604a5862,30,58),(0x17fd1a2152d3d22,31,58),(0xf91f836de69178c,32,32),(0x17accda0ecc2742c,32,55),(0x10f2c0fac58f3be2,32,58),(0x176ef35019a5c728,33,34),(0x343967782567c4,33,40),(0x2afdff8c805c5384,33,52),(0x37dfd5192547326,33,55),(0x8e024bc25ae9f9a,33,58),(0x143e835a1b8f595,38,48),(0x3acaa1b45be8d3e,38,52),(0xd9c65c260e8e0e,38,58),(0x2b108ea97f90381,39,53),(0x2092cdc27a59c61,40,48),(0x1807950faa3325e,40,52),(0x4d6315956e44d7b,40,55),(0x2ea8aa120e2ef2,41,52),(0x2ed60ff03348465,41,53),(0x17b47ddf252ad67,42,48),(0x54b80e86ed4e0d,42,53),(0x51934ca2b39f1073,51,58)]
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
theorem conclusion : AffineWireTree.Solves t18802 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18802

namespace W113Vega13.C00.N18803
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18803
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18803.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x238c68aa3c1b5a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f02013a020a04]⟩,⟨2,0x30598eca67db72,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020f3205310530052e052d052c0421022004111e13]⟩,⟨2,0x64dfe77fe243a,0x1001210101100,[.raw 2 0x1f7775f 10 0x130020904013a020a04]⟩,⟨2,0x10002df3d93f22,0x100102111100,[.raw 2 0x37df55f 23 0xf3205310530052e052d052c0421022004111e13012b02]⟩,⟨2,0x34408c5bf682b0,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0xd31337ecc6a72,0x2000110101100,[.raw 2 0x3fd775f 6 0x13002013902]⟩,⟨2,0x241d404e96014,0x1011010101120,[.raw 2 0x1d7775f 8 0x12f020a04013a02]⟩,⟨2,0x72096ba325bf6,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0x7e518191b3532,0x2111001010011,[.raw 2 0x357ddf5 6 0x13902013002]⟩,⟨2,0x348a51b4cc99f6,0x110101010021,[.raw 2 0x35dddfd 8 0x13a020a04012f02]⟩,⟨2,0xc21c12df7aac2,0x1001010121100,[.raw 2 0x1f7775f 8 0x13102013a020a04]⟩,⟨2,0x3f6e3dcf70aaa,0x1001010110002,[.raw 2 0x1f775ff 10 0x137020c040134020204]⟩,⟨2,0x10b8d1b618952,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601340131020c08012d02]⟩,⟨2,0x24071321415ae,0x111001210011,[.raw 2 0x357ddf5 25 0x52e3c230620021e0e1d021c021a04160413060d2d15013002]⟩,⟨2,0xfd466d9917e8e,0x1001010112100,[.raw 2 0x1f775df 6 0x13102013402]⟩,⟨2,0xc1cadf8b61982,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,0x1791b293a03bc6,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x77d7097c84acc,0x100101210001,[.raw 2 0x37dddfd 10 0x133020004012f020a04]⟩,⟨2,0x80f12b98ca0d8,0x110101210001,[.raw 2 0x35dddfd 10 0x133020a020006012f02]⟩,⟨2,0x9bdea97bed45c,0x1001010200011,[.raw 2 0x1f77ff5 24 0x135020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x145f2118867b4,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013601340131020c08]⟩,⟨2,0x4b105d0275034,0x1010200011,[.raw 2 0x3f77ff5 23 0x135020539022108200217021502110210020f1e0c1913]⟩,⟨2,0xf79cf69938992,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x196507d97cb558,0x100102110000,[.raw 2 0x37df5ff 21 0x133020538053105300a2b042102160211020e0f11]⟩,⟨2,0x19fe6f7264d5f2,0x100101210000,[.raw 2 0x37dddff 22 0x13302012a01290128012701261421141a461601af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18803.length) := [(0xb03b83931613b0,0,33),(0xb3cf50508284a,3,40),(0x31843e762603f8,4,14),(0x4c815f938fb54,9,39),(0xa43a2eeb7c738,10,40),(0x23dc372c8d988,10,42),(0x7ab9365115d2,12,40),(0x55453807f31c1c,13,14),(0x48832ac75d5f76,13,49),(0xe32c20e0e85b0,13,55),(0xf1de8df641f7c,14,15),(0xf1de8df641f7c,14,25),(0x2d48bce0a7bd4,14,32),(0x18fd6cbfc07a00,14,33),(0x145988930a4e1e,14,57),(0x1948b4df109da4,15,33),(0x50a4b9a715b08e,15,48),(0x100b31ec57c2c0,15,52),(0x337084a8f64476,15,55),(0x15b082116140c0,16,22),(0x41f16c982f819e,17,47),(0x67a22177a8825a,17,51),(0x418e8e5f6da412,17,53),(0x10857a265f4ed0,18,33),(0xadf71c8d166968,18,49),(0x4d260a3fff5930,18,57),(0x4e5c665a2b4664,18,58),(0x50a4b9a715b08e,21,48),(0x15b082116140c0,22,25),(0x952895d26f2a4,22,47),(0x9a09c4bcc99f8,22,48),(0xa63e43abd4246,22,51),(0x8f31b1c1bc6220,22,53),(0x42f436434e2c2,22,58),(0x431027e008d058,24,35),(0x65dba57aa0684,25,49),(0x337084a8f64476,25,55),(0x1a325c961ad1c0,26,49),(0x3241cc4cd3f6c6,28,51),(0x38f5ef6a2e7bc8,29,29),(0x1897c0eda123a4,29,32),(0xca0392fb0e53f6,29,51),(0x4b7d035354f28,29,52),(0x26ec03cc507584,29,53),(0x565ea01ae8422e,29,54),(0x47151b0728f780,32,32),(0x38017cb8b0f446,32,46),(0x1de262596a1088,32,55),(0x1fd3894fa08880,33,33),(0x2e51b7da7d7028,33,34),(0x525137c8bb510e,33,57),(0x14ea11474c58ff,38,48),(0x90e8fda299487,38,52),(0x2252bd1516134,39,49),(0x1097b8eba7b6d,40,52),(0x7c641a8aa75d2,40,55),(0x66a087cb9eef4,40,57),(0x1a76b0758ceea,41,55),(0xd04009ec73d40b,48,57),(0x23e96601e0cd69,49,50),(0x32f96b34cd287f,49,53),(0x38064eaa04772a,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18803 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18803

namespace W113Vega13.C00.N18804
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18804
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18804.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1fe4a62066de5d92a,0x1011012000011,[.raw 2 0x1d77ff5 21 0x12b0205390a32052d052c02210220021a04111911]⟩,⟨2,0x35c682ddf828deb6e,0x100102111100,[.raw 2 0x37df55f 21 0x5390a32052d052c02210220021a04111911012b02]⟩,⟨2,0x6146e001dd4c26d2,0x1001010201110,[.raw 2 0x1f77f57 10 0x12f020133020a020006]⟩,⟨2,0x2ae78668c24f9d640,0x120111100,[.raw 2 0x3fdf55f 10 0x139020404012b020b04]⟩,⟨2,0x2e9561d66a8b5936,0x210101100,[.raw 2 0x3ff775f 29 0x13902052b0621121d02180215041404130412040f020e040d460c3719]⟩,⟨2,0x3bd529a70e85ffe26,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x7fbf836cabdf1480,0x1001010112100,[.raw 2 0x1f775df 6 0x13102013402]⟩,⟨2,0x3a829066992f5c38,0x1011010201110,[.raw 2 0x1d77f57 10 0x12f020a040133020004]⟩,⟨2,0x156e335dd344cb28,0x1010110102,[.raw 2 0x3f775df 10 0x1370202040134020c04]⟩,⟨2,0x21c77bf00c19bffc,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e020c040132020a04]⟩,⟨2,0x693e0530e4c5776e,0x1001010110102,[.raw 2 0x1f775df 10 0x137020c020206013402]⟩,⟨2,0x1d6c31d37471068a2,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013202]⟩,⟨2,0x33ff9f459441099e,0x111021010011,[.raw 2 0x357ddf5 23 0x5380a370a31052d0221041e061d080d0a0b1e13013002]⟩,⟨2,0x145c8f0503978feda,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0xabbdbd88e3fe1c40,0x1111021010011,[.raw 2 0x157ddf5 22 0x12a01290128012701261421141a460d01af11013902]⟩,⟨2,0xbc2092017c7717f4,0x110101210001,[.raw 2 0x35dddfd 10 0x133020a020006012f02]⟩,⟨2,0x2bf173df9def9ed2,0x11012001011,[.raw 2 0x3d77f75 8 0x13802012c020c04]⟩,⟨2,0x160fd7d18e4b5df42,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013302]⟩,⟨2,0x1b4b1d82e9c28b300,0x1010200011,[.raw 2 0x3f77ff5 29 0x13502052b06211220021904150214041204110210060f020d460c3719]⟩,⟨2,0x2121d092108f0dec,0x1001010200011,[.raw 2 0x1f77ff5 24 0x135020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x1b4ba8d5f4d3fd6a0,0x110101211000,[.raw 2 0x35ddd7f 10 0x132020a04012e020c04]⟩,⟨2,0x258e204b2961da7ba,0x110121000011,[.raw 2 0x35ddff5 33 0x1fa39193701af3419334b2d192b042a012901c824281d0a106e0d02de19013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18804.length) := [(0x28fcfe0deb7267e3c,1,22),(0x5b436e0eeed01595c,11,33),(0x4d29fc3584855a9e4,12,18),(0xb5991773dd31716e,12,39),(0x266fb76a9172cae8c,13,14),(0xa8085d0621ddbf6c,13,22),(0x737b23f7282bf49e,13,52),(0x3e4d3ddc9cb9da20,14,15),(0x90f402a3ee7f5504,14,16),(0xb755e1da7b49eeac,14,32),(0x19113c386c3079ba4,14,35),(0x1a3d1ef4d61f689c4,14,45),(0x23f2f7fd16ce4b938,14,51),(0x10a28e7db81520823a,14,52),(0x94a0594be5b96eea0,15,52),(0x138468fd83f9327d2,15,57),(0xcf4140808b392f24,16,22),(0x262ce0366a2c6c70a,16,57),(0x224f94fce9d08518,17,32),(0x23e9654454a6cc104,17,33),(0xe2635e87ab87f9b0,17,34),(0x4d9bb8772e48af566,17,49),(0xb872278ab85502b4e,17,51),(0x329e2e3fb0c95f204,18,34),(0x17e00290900231674,18,55),(0x10e8a07618e88bb58,19,55),(0x7e078fd19b53ce88,20,48),(0x23d5b7936f3674a2e,20,57),(0x512f229e0393c0a8,21,52),(0x3d937103d54f23fc,22,26),(0x2ac9932e00d33400c,22,33),(0xc90b5071111125360,22,36),(0xfd5955485fa6b0f4,22,51),(0xd5f352cb285f227f8,22,53),(0x7f3a6e318ee5724c,24,51),(0x16fd94581fc51a514,25,55),(0x35871157338ecedce,26,49),(0x405cfed843e8706bc,29,33),(0xb560ed8e673fd0aa0,29,35),(0xe0d8e1f673610598,29,50),(0x70f247591f8a7d44e,29,51),(0xee8cb164ed1c8250a,29,52),(0x7a9fdf91501af3908,29,53),(0xabb9f81997898b798,29,54),(0x239107f261f5b13ea,29,55),(0x40cde265ee0f172ac,32,32),(0x4dd3d81050c24a60,32,33),(0x5f00fa3bf8ad1b9d6,32,52),(0xe4cecbd19daaa56ec,32,57),(0x17db94a749746bed3c,33,34),(0x6257b0c21a55db6f4,33,49),(0xbd696c99b1f2529be,33,52),(0x3ee3971adc23d19024,34,49),(0x4e391ebb8c98adda,38,52),(0x17f997f9cccad167,40,52),(0xd0b48e64c30b392,41,55),(0xa190a7d6646f98b0,41,57),(0x6cc95d1a8297c6a7b,48,48),(0x3f45b9cf9cfbb6e85,48,54),(0x295c9d78a86450728,48,57),(0x24f4a211c1c308073,51,57),(0x76ff8bebcf827265b,52,55),(0x5cbc6f34d8ef51d3,54,55),(0xd2ba74cbbc5ed406,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x8f92d4aaba6f2b4,![5,-22,-6,-10,3,6,1,21,-15,-30,40,1,0]),(0x8b78d5a5a54c4a8,![1,-27,-40,32,35,4,3,3,-1,1,-17,3,0])]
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
theorem conclusion : AffineWireTree.Solves t18804 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18804

namespace W113Vega13.C00.N18805
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18805
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18805.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xdf8c7540db1518,0x2100100111100,[.raw 2 0x37df55f 10 0x1380134013106012b02]⟩,⟨2,0x3cc6c9457ba3f02,0x100102111100,[.raw 2 0x37df55f 23 0xf3205310530052e052d052c0421022004111e13012b02]⟩,⟨2,0xab77ca55b6541e,0x1001010201110,[.raw 2 0x1f77f57 23 0x12f023c383c373c34232b012901280a2118200a155513]⟩,⟨2,0x2809282e8e824da,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020f3205310530052e052d052c0421022004111e13]⟩,⟨2,0x3ee944d0d7bf88a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0xf57fdea1bc9ad0,0x1001010112100,[.raw 2 0x1f775df 6 0x13102013402]⟩,⟨2,0x4424c64f1331e6,0x1001012110100,[.raw 2 0x1f775df 10 0x131012c012b06013402]⟩,⟨2,0xba07f163b0543a,0x1001210110100,[.raw 2 0x1f775df 26 0x46380f370f36372d1e2b0129101d46180a150614019615013402]⟩,⟨2,0xd8d86cbec40af0,0x111021010011,[.raw 2 0x357ddf5 17 0x537052f0220021f021d040d0a0d013002]⟩,⟨2,0x10c20fb51761be6,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0x12da010c525e74c,0x1001010110002,[.raw 2 0x1f775ff 10 0x137020c040134020204]⟩,⟨2,0x1591ab2066c65fc,0x110101210001,[.raw 2 0x35dddfd 23 0x3c383c373c34232b012901280a2118200a155513012f02]⟩,⟨2,0x6c718b3c2b0782,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1360201340131012d020c08]⟩,⟨2,0x944c998ef8065e,0x110101200011,[.raw 2 0x35ddff5 19 0x1e381e353734052b01290c200a15370f013102]⟩,⟨2,0x172b30c6be4dc0,0x110101001012,[.raw 2 0x35ddf77 23 0x134020a380f37053105300a2b042102160211020e0f13]⟩,⟨2,0x1e233201906e42e,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013302]⟩,⟨2,0x2a9a8b562ce572,0x110101211000,[.raw 2 0x35ddd7f 27 0x132020a04143805340530052f192e142b041a02160212020e2815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18805.length) := [(0xd74f29b1abdb58,2,39),(0x2edc8e958a0c6c0,12,18),(0x2ec28f276592b4,13,18),(0x447a44fac94ff2a,13,49),(0xa42b964bb3b864,13,55),(0x14af88901d050e4,14,31),(0x96ce198924d2d4,14,33),(0xf7f6dcfc0d47ce,14,45),(0x3df6aa0476cbbe8,14,56),(0x5fe14351031498,15,22),(0x4a10dbc53d904be,15,48),(0xe1ba71d24be9b4,16,22),(0x8731ad7f95afde,16,49),(0x39c2f71b12d6828,17,29),(0x1755abe7720cd88,17,33),(0x14b1251cd4cdc72,17,47),(0x181c54faa61e698,17,50),(0x6781e2c4f85bb74,17,51),(0x241b01ab885d088,17,53),(0x803b788b0afc20,17,56),(0xebb80310dd9e792,18,49),(0x14eea75e932c960,18,56),(0x50e74499522bda,20,48),(0xe93fcac070ebd0,20,55),(0xbf71eafb2555c2,21,56),(0x1fae730b36f294c,22,25),(0x2bd8d233b513498,22,32),(0x38fe1983db7e808,22,33),(0xdabd718643a8970,22,36),(0x54354ff793ddc2,22,45),(0x96daa3d5ec9cb8,22,51),(0xddbe8e9866c71a8,22,53),(0x2dab0101d9081a6,22,56),(0x17a051d828860b0,23,52),(0x6eab46743f206ca,23,56),(0x9c2b9c1fee30a1c,24,35),(0xc002671052e6410,24,47),(0x1464ddbe58925a0,25,52),(0x20f7732916684,25,54),(0x13d010e72b400d6,26,54),(0x3d1b78315c6032,26,56),(0x579a1c3f1e3d184,28,33),(0x209ba9146df2508,28,56),(0x1215f5488fce448,29,29),(0x32004bac885848c,29,50),(0x519006d644c14dc,29,51),(0x5215cac2d81c8f4,29,53),(0x1045a4868085858,31,56),(0x45e5a0f649f3f18,32,32),(0x7adde832d05914,32,33),(0x577a0f8dca1530e,32,48),(0x5bd7b41a80e282e,32,55),(0x111ffc73bc8cea8,33,35),(0x1691a07dfea8c,33,39),(0xec9128595eaf42a,33,52),(0x587b1bcd153bf02,33,53),(0x4e83c7f91c82622,33,56),(0x109f962c464df37,38,48),(0x136e7f28ef03aaa,38,52),(0x3dd9707ee0d43f,38,55),(0x19044e1ecc44dc,39,48),(0x354b6935160863,39,49),(0x1a29e60b23d39b,39,55),(0x8d4b6c0a295c3,39,56),(0xed585b25965f61,40,43),(0x7f81ac69985f54,40,52),(0x133c65219407b70,40,55),(0x41195f7af02cca,41,52),(0x1479bace24c14b5d,43,43),(0x19df8d4a679f479,43,55),(0xbb569685f5b0d5,45,48),(0xaba4ab53a7541a9,48,48),(0xf9069d9d8bae201,53,54),(0x994da0f25402363,54,54)]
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
theorem conclusion : AffineWireTree.Solves t18805 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18805

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve18805 : AffineWireTree.Solves t18805 goal := N18805.conclusion
theorem solve18804 : AffineWireTree.Solves t18804 goal := N18804.conclusion
theorem solve18803 : AffineWireTree.Solves t18803 goal := N18803.conclusion
theorem solve18802 : AffineWireTree.Solves t18802 goal := N18802.conclusion
theorem solve18801 : AffineWireTree.Solves t18801 goal := AffineWireTree.combine t18801 l18801 goal solve18802 solve18803
theorem solve18800 : AffineWireTree.Solves t18800 goal := AffineWireTree.combine t18800 l18800 goal solve18801 solve18804
theorem solve18799 : AffineWireTree.Solves t18799 goal := AffineWireTree.combine t18799 l18799 goal solve18800 solve18805
theorem solve18798 : AffineWireTree.Solves t18798 goal := N18798.conclusion
theorem solve18797 : AffineWireTree.Solves t18797 goal := N18797.conclusion
theorem solve18796 : AffineWireTree.Solves t18796 goal := AffineWireTree.combine t18796 l18796 goal solve18797 solve18798
theorem solve18795 : AffineWireTree.Solves t18795 goal := N18795.conclusion
theorem solve18794 : AffineWireTree.Solves t18794 goal := AffineWireTree.combine t18794 l18794 goal solve18795 solve18796
theorem solve18793 : AffineWireTree.Solves t18793 goal := N18793.conclusion
theorem solve18792 : AffineWireTree.Solves t18792 goal := N18792.conclusion
theorem solve18791 : AffineWireTree.Solves t18791 goal := N18791.conclusion
theorem solve18790 : AffineWireTree.Solves t18790 goal := AffineWireTree.combine t18790 l18790 goal solve18791 solve18792
theorem solve18789 : AffineWireTree.Solves t18789 goal := AffineWireTree.combine t18789 l18789 goal solve18790 solve18793
theorem solve18788 : AffineWireTree.Solves t18788 goal := AffineWireTree.combine t18788 l18788 goal solve18789 solve18794
theorem solve18787 : AffineWireTree.Solves t18787 goal := AffineWireTree.combine t18787 l18787 goal solve18788 solve18799
theorem solve18786 : AffineWireTree.Solves t18786 goal := N18786.conclusion
theorem solve18785 : AffineWireTree.Solves t18785 goal := AffineWireTree.combine t18785 l18785 goal solve18786 solve18787
theorem solve18784 : AffineWireTree.Solves t18784 goal := N18784.conclusion
theorem solve18783 : AffineWireTree.Solves t18783 goal := N18783.conclusion
theorem solve18782 : AffineWireTree.Solves t18782 goal := N18782.conclusion
theorem solve18781 : AffineWireTree.Solves t18781 goal := AffineWireTree.combine t18781 l18781 goal solve18782 solve18783
theorem solve18780 : AffineWireTree.Solves t18780 goal := AffineWireTree.combine t18780 l18780 goal solve18781 solve18784
theorem solve18779 : AffineWireTree.Solves t18779 goal := AffineWireTree.combine t18779 l18779 goal solve18780 solve18785
theorem solve18778 : AffineWireTree.Solves t18778 goal := N18778.conclusion
theorem solve18777 : AffineWireTree.Solves t18777 goal := N18777.conclusion
theorem solve18776 : AffineWireTree.Solves t18776 goal := AffineWireTree.combine t18776 l18776 goal solve18777 solve18778
theorem solve18775 : AffineWireTree.Solves t18775 goal := AffineWireTree.combine t18775 l18775 goal solve18776 solve18779
theorem solve18774 : AffineWireTree.Solves t18774 goal := N18774.conclusion
theorem solve18773 : AffineWireTree.Solves t18773 goal := N18773.conclusion
theorem solve18772 : AffineWireTree.Solves t18772 goal := AffineWireTree.combine t18772 l18772 goal solve18773 solve18774
theorem solve18771 : AffineWireTree.Solves t18771 goal := N18771.conclusion
theorem solve18770 : AffineWireTree.Solves t18770 goal := AffineWireTree.combine t18770 l18770 goal solve18771 solve18772
theorem solve18769 : AffineWireTree.Solves t18769 goal := N18769.conclusion
theorem solve18768 : AffineWireTree.Solves t18768 goal := N18768.conclusion
theorem solve18767 : AffineWireTree.Solves t18767 goal := AffineWireTree.combine t18767 l18767 goal solve18768 solve18769
theorem solve18766 : AffineWireTree.Solves t18766 goal := N18766.conclusion
theorem solve18765 : AffineWireTree.Solves t18765 goal := N18765.conclusion
theorem solve18764 : AffineWireTree.Solves t18764 goal := N18764.conclusion
theorem solve18763 : AffineWireTree.Solves t18763 goal := N18763.conclusion
theorem solve18762 : AffineWireTree.Solves t18762 goal := AffineWireTree.combine t18762 l18762 goal solve18763 solve18764
theorem solve18761 : AffineWireTree.Solves t18761 goal := AffineWireTree.combine t18761 l18761 goal solve18762 solve18765
theorem solve18760 : AffineWireTree.Solves t18760 goal := AffineWireTree.combine t18760 l18760 goal solve18761 solve18766
theorem solve18759 : AffineWireTree.Solves t18759 goal := N18759.conclusion
theorem solve18758 : AffineWireTree.Solves t18758 goal := N18758.conclusion
theorem solve18757 : AffineWireTree.Solves t18757 goal := N18757.conclusion
theorem solve18756 : AffineWireTree.Solves t18756 goal := AffineWireTree.combine t18756 l18756 goal solve18757 solve18758
theorem solve18755 : AffineWireTree.Solves t18755 goal := N18755.conclusion
theorem solve18754 : AffineWireTree.Solves t18754 goal := AffineWireTree.combine t18754 l18754 goal solve18755 solve18756
theorem solve18753 : AffineWireTree.Solves t18753 goal := AffineWireTree.combine t18753 l18753 goal solve18754 solve18759
theorem solve18752 : AffineWireTree.Solves t18752 goal := AffineWireTree.combine t18752 l18752 goal solve18753 solve18760
theorem solve18751 : AffineWireTree.Solves t18751 goal := AffineWireTree.combine t18751 l18751 goal solve18752 solve18767
theorem solve18750 : AffineWireTree.Solves t18750 goal := AffineWireTree.combine t18750 l18750 goal solve18751 solve18770
theorem solve18749 : AffineWireTree.Solves t18749 goal := AffineWireTree.combine t18749 l18749 goal solve18750 solve18775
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
    have v18749 : Valid t18749 x := by
      refine push_valid 38 t18639 ⟨negLinear l18639, true⟩ x v18639 ?_
      change 0 < evalLinear (negLinear l18639) x
      rw [evalLinear_neg, e18639]
      exact neg_pos.mpr (hneg 5767 (by decide))
    exact solve18749 x (fun j => hw.nonneg _) (weights_mass w hw) v18749
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := W113Vega13.PhysicalCase.solution
