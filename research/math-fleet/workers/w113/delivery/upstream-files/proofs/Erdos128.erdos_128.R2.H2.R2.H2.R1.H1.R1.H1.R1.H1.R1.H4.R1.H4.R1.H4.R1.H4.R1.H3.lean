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
def t18806 := AffineClosure.negative t18638 l18638
def l18806 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,-1,-1,1]
def t18807 := AffineClosure.positive t18806 l18806
def l18807 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t18808 := AffineClosure.positive t18807 l18807
def l18808 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t18809 := AffineClosure.positive t18808 l18808
def t18810 := AffineClosure.negative t18808 l18808
def t18811 := AffineClosure.negative t18807 l18807
def l18811 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t18812 := AffineClosure.positive t18811 l18811
def l18812 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t18813 := AffineClosure.positive t18812 l18812
def t18814 := AffineClosure.negative t18812 l18812
def l18814 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t18815 := AffineClosure.positive t18814 l18814
def t18816 := AffineClosure.negative t18814 l18814
def l18816 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t18817 := AffineClosure.positive t18816 l18816
def t18818 := AffineClosure.negative t18816 l18816
def l18818 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,1]
def t18819 := AffineClosure.positive t18818 l18818
def t18820 := AffineClosure.negative t18818 l18818
def l18820 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t18821 := AffineClosure.positive t18820 l18820
def t18822 := AffineClosure.negative t18820 l18820
def t18823 := AffineClosure.negative t18811 l18811
def l18823 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,1,-1]
def t18824 := AffineClosure.positive t18823 l18823
def l18824 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t18825 := AffineClosure.positive t18824 l18824
def l18825 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t18826 := AffineClosure.positive t18825 l18825
def t18827 := AffineClosure.negative t18825 l18825
def l18827 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18828 := AffineClosure.positive t18827 l18827
def t18829 := AffineClosure.negative t18827 l18827
def t18830 := AffineClosure.negative t18824 l18824
def l18830 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t18831 := AffineClosure.positive t18830 l18830
def t18832 := AffineClosure.negative t18830 l18830
def l18832 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,1]
def t18833 := AffineClosure.positive t18832 l18832
def l18833 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t18834 := AffineClosure.positive t18833 l18833
def t18835 := AffineClosure.negative t18833 l18833
def t18836 := AffineClosure.negative t18832 l18832
def t18837 := AffineClosure.negative t18823 l18823
def l18837 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t18838 := AffineClosure.positive t18837 l18837
def l18838 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t18839 := AffineClosure.positive t18838 l18838
def t18840 := AffineClosure.negative t18838 l18838
def l18840 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t18841 := AffineClosure.positive t18840 l18840
def t18842 := AffineClosure.negative t18840 l18840
def t18843 := AffineClosure.negative t18837 l18837
def l18843 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t18844 := AffineClosure.positive t18843 l18843
def t18845 := AffineClosure.negative t18843 l18843
def t18846 := AffineClosure.negative t18806 l18806
def l18846 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t18847 := AffineClosure.positive t18846 l18846
def l18847 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,1,-1]
def t18848 := AffineClosure.positive t18847 l18847
def t18849 := AffineClosure.negative t18847 l18847
def t18850 := AffineClosure.negative t18846 l18846
def l18850 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t18851 := AffineClosure.positive t18850 l18850
def t18852 := AffineClosure.negative t18850 l18850
def l18852 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t18853 := AffineClosure.positive t18852 l18852
def t18854 := AffineClosure.negative t18852 l18852
end W113Vega13.C00

namespace W113Vega13.C00.N18809
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18809.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x6baf20a70d1aae334a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020131020404]⟩,⟨2,0x480e82755851cf7496,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x458c2419bdf8c4d700,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x286a49b93d94d2ca96,0x110201000011,[.raw 2 0x35fdff5 22 0x13102012a01290128012701261421141a461801af11]⟩,⟨2,0x2f37873a8a3318356,0x111201000011,[.raw 2 0x357dff5 10 0x1310209040130020404]⟩,⟨2,0x1587a9cdaa3c95fcf6,0x110101010021,[.raw 2 0x35dddfd 8 0x131020404012f02]⟩,⟨2,0x243b7e8b6a4b96e344,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012c020304]⟩,⟨2,0xf1e264a13527914b4,0x110102110100,[.raw 2 0x35df5df 19 0x5340f2c0a2b0a220620021d020f140f013202]⟩,⟨2,0x2c46f625b94fc767ce,0x1000210111100,[.raw 2 0x1ff755f 10 0x1300204040131020904]⟩,⟨2,0x194973779db16272f0,0x110101210100,[.raw 2 0x35ddddf 21 0x5340f2c0a2b0a220620021d020f140f0132022204]⟩,⟨2,0xc70e1d51b88287c1a,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x3f332e0966e65bafa,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x188430086aa7d8867e,0x1001012001011,[.raw 2 0x1f77f75 19 0x1320205340f2c0a2b0a220620021d020f140f]⟩,⟨2,0x2b638bdd877ac0d52,0x111001210011,[.raw 2 0x357ddf5 25 0x52e3c230620021e0e1d021c021a04160413060d2d15013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18809.length) := [(0x12ff3ad96f53b26edc,3,22),(0x262e96e6eb8106c04,4,40),(0x23c6516a7c2e9bd2dc,7,38),(0x27eeb71440d43779c2e,7,52),(0x5ed02d2d4e79a0b08,11,22),(0x1be97b4933d99661f4,11,47),(0x72b403cb05e3ab9558,11,52),(0x8a2be3ca3c49131c32,12,44),(0x181b93605d87b0fc1e,12,50),(0x10d1b4b6b50cc66010,13,24),(0x1f7e3cb6cfc9687368,13,51),(0x3c53fccf45e66a1016,14,49),(0x8580aca4029be57fb4,15,48),(0xff48655b1a9e029664,15,50),(0x59c24ee85ac801d152,15,51),(0x58f79b80aeaea3cfae,16,50),(0x4c9b902608b9eb1aa8,16,51),(0x33deec7651b477a14,17,25),(0xd0a89a8b4a2d44e2d0,17,34),(0x9ca0172a8471ef1e1e,17,44),(0x51db97570cdae1ee54,17,47),(0x26e216620c37318ffc,17,50),(0x8bc123a7099aae9d8,18,25),(0x1ab7e305b91a9fe0a0,18,29),(0x46d0dfb0b6f4b11d24,18,50),(0x2d7949f0463f48b8e8,18,51),(0x5e6dcc7aa83c5ddd40,20,46),(0x43cbc1cae79ff8386,20,50),(0x39059472fddc313f06,21,50),(0x34cc29a0b1639f5d3c,21,51),(0x3fa91bf738d6a25462,22,46),(0x65d2153b296571d16e,22,48),(0x34003c6de584aa481a,22,51),(0xa864689ea01ae82c8,23,50),(0x5241321831484e870,24,35),(0x3b88d256bd6fd1b7c,24,40),(0x4e3510d760f3b68a90,24,49),(0x3f18f6b28c1aafc7e0,25,51),(0x22e91df5de6e95dbf2c,26,35),(0xc365d802bf4b74daec,26,48),(0x1650b1c35249150be0,26,51),(0x7410e37a6754e37ad0,27,35),(0x8c7c70e3f77f969e0,28,34),(0x47cd754c8568e2d154,28,35),(0x636b6ca6e7ffddb5e4,29,29),(0xa6880e89e1e5bef79c,29,44),(0x15526d9e088346f8a8,29,46),(0x1cc10adcac9eca8a00,30,32),(0x192ab46640fce25608,30,35),(0xfb3287f84ad71f188,31,32),(0x1a8a9777c000ae387c,31,35),(0x659bc2c0b4d344e2a0,32,32),(0x9794b5c0b65b49250,32,34),(0x41f76129fbfdb017a2,32,48),(0x17bbeb475d7908dc8f4,32,49),(0x812b18d5854fb5e40,33,50),(0xabbdbdc69749cc5d98,33,51),(0x20c87435881d3a20fe,34,38),(0x1408914bd257c617e50,34,46),(0x2c13fba027a48350f4,35,38),(0x7943fb0963220ea4e,35,40),(0x11813f9b9a39c1ed776,35,46),(0x17a1c571ebe714014a,38,48),(0x141d21d292359317e,40,46),(0x43ad8c09fc30c0374,40,51),(0x7a0a644ae5418b498,40,52),(0x297b295b10c3c3e40a,43,45),(0x696f1e2744001b10b8,43,46),(0x94336e9deac26a46fa,43,50),(0x2b9db91b706a74712e,44,47),(0x146cdf47d3e097f72d5,44,52),(0x2504bb764c458876f50,46,49),(0x41912abf0f1663f9de,47,48),(0x1deacd665a754ea23f0,49,52),(0x15eab245f8fff9c6198,50,50),(0x42b5eedbd9c9df80ed,51,51)]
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
theorem conclusion : AffineWireTree.Solves t18809 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18809

namespace W113Vega13.C00.N18810
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18810
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18810.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x13c1454a0,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020a3405330532052e052c02210420021802111413]⟩,⟨2,0x2b16e6960,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020131020404]⟩,⟨2,0x22ae4db90,0x110201000011,[.raw 2 0x35fdff5 22 0x13102012a01290128012701261421141a461801af11]⟩,⟨2,0x13947ebb0,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x80d19090,0x1000210111100,[.raw 2 0x1ff755f 10 0x1300204040131020904]⟩,⟨2,0x3ffda630,0x110101010021,[.raw 2 0x35dddfd 8 0x131020404012f02]⟩,⟨2,0x1bae82b80,0x100102111100,[.raw 2 0x37df55f 23 0xa3405330532052e052c02210420021802111413012b02]⟩,⟨2,0x543bbe70,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0x11f0f8a0,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013402]⟩,⟨2,0x1985b9610,0x1211010000111,[.raw 2 0x1d77fd5 8 0x133020904013402]⟩,⟨2,0xa09dea90,0x110101210100,[.raw 2 0x35ddddf 21 0x5330a2c0a2b0a220620021d02180f0f0132022204]⟩,⟨2,0x4bbe9e70,0x110101211000,[.raw 2 0x35ddd7f 10 0x134020a04012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18810.length) := [(0x28c996e0,0,29),(0x1b27df1b90,2,47),(0x144b277900,2,49),(0x3a1c1ec610,2,52),(0x94e9c700,3,15),(0x9f5cb4a40,3,22),(0xe9184400,3,26),(0x61cb46140,3,32),(0x34dd38b0,3,40),(0x8bb77b960,3,52),(0x18c7b3b20,9,25),(0x357a930490,10,45),(0x6706c1030,10,46),(0x2466429c0,11,50),(0xbeb857e0,13,28),(0x1e62d71b0,13,50),(0x28f96cc60,14,44),(0x2e51ef720,14,47),(0xa74048c0,14,48),(0x63dc2fa40,14,49),(0xafc341be,14,51),(0xaf4312e6,15,51),(0x101a32120,17,26),(0x26d2f73e8,21,51),(0x2d55b6e40,22,34),(0x24386f8e0,22,35),(0x28417d2d0,22,46),(0x108521b70,22,47),(0x620994dc0,22,48),(0x1882a6f0,22,51),(0x5b76e1790,22,52),(0x108521b70,23,51),(0x5d476bd60,24,35),(0x7511e000,24,38),(0x18c60680,24,39),(0x2358ab70,24,40),(0x79fc0f1b0,24,43),(0x393a10fe0,24,48),(0x1ea197da0,24,49),(0x4cdf8a288,24,51),(0x1e62d71b0,26,51),(0x210a436e0,28,35),(0x1c801ff80,29,29),(0x9c1d000,29,40),(0x4e3b9cc0,29,43),(0x573b270,29,44),(0x2a41c3da0,29,49),(0x25c98c160,32,32),(0x1bcdfd00,32,33),(0xcabb3800,32,34),(0x3aa456b10,32,48),(0x4d799be80,32,49),(0x43e6f1980,32,52),(0x1f65d2080,33,48),(0x645c7330,33,49),(0x624c8e068,33,51),(0xcc1b7331,38,51),(0x1a6e9c58,40,43),(0xe4a933ae8,43,43),(0x4e7eb210c,43,51),(0xe2aceff58,50,51),(0xcb119b2f8,50,52),(0xcdaf53179,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18810 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18810

namespace W113Vega13.C00.N18813
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18813
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18813.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x525bc2c859370,0x2101001010011,[.raw 2 0x377ddf5 8 0x135020130020a04]⟩,⟨2,0x3066945613abc8,0x2000110101100,[.raw 2 0x3fd775f 8 0x130020135020a04]⟩,⟨2,0xfcf8845623c78,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020131020404]⟩,⟨2,0x23ae914c7422e0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x28eeb51a2bf48,0x111201000011,[.raw 2 0x357dff5 10 0x1310209040130020404]⟩,⟨2,0xbfc06649e6628,0x1000210111100,[.raw 2 0x1ff755f 10 0x1300204040131020904]⟩,⟨2,0x1348d0d7ea0170,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013102]⟩,⟨2,0x258a5145d8e300,0x110101010021,[.raw 2 0x35dddfd 8 0x131020404012f02]⟩,⟨2,0x50913b317752c,0x110101012001,[.raw 2 0x35dddfd 6 0x13402012f02]⟩,⟨2,0x7f04f2d3408dc,0x110101011002,[.raw 2 0x35ddd7f 8 0x13402012e020c04]⟩,⟨2,0x7f47d0bb536b0,0x110101210001,[.raw 2 0x35dddfd 12 0x134012c012b022208012f02]⟩,⟨2,0x4b3848ff21cb8,0x1101002010011,[.raw 2 0x177fdf5 12 0x1350201330130012d020a08]⟩,⟨2,0x3b1b05ee18ac0,0x110101210100,[.raw 2 0x35ddddf 10 0x12c020a040132022204]⟩,⟨2,0x57f9d2a7ea4d8,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x5d1a4830e8b28,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18813.length) := [(0x5ff2c4c36ac270,4,14),(0x260235b9aa728,4,40),(0x16fa6a2db39a90,9,16),(0x181c110711a20,10,46),(0x680522358e6d30,11,22),(0x499e2fd144f1e0,11,32),(0x705fe682ca920,11,33),(0x1783d84493c960,13,14),(0xcda3bc0dece60,13,35),(0x2eeabe535768,13,40),(0x22cb50ba3c2a28,13,48),(0x8f13cc83989a70,13,52),(0xd123f189019d0,13,53),(0x1001e7eef24210,14,25),(0x2d6cfbbb293910,14,34),(0x50195c6e533c0,14,36),(0x4f753328249328,14,45),(0x421d05f9b3570,15,46),(0x2711db365dee0,15,52),(0x1c90f4a1590a50,17,32),(0x5928784197810,18,29),(0x1712d0f1b235e0,20,35),(0x24685d5fd2d40,21,46),(0x639cdb225c8250,22,35),(0x41ac0c77936130,22,45),(0x87363954653268,22,48),(0x154b2b14f46bf0,22,49),(0x3402911ac73698,22,50),(0x3760dfe5b6820,24,25),(0x452380c9d8410,24,40),(0x19ebe9c1f74d28,24,44),(0x8070e921b7f010,24,48),(0x1e2fecf61118,24,49),(0x2792e86efac984,24,52),(0x149ba7eefb2868,24,53),(0x1b9e8032db28bc,25,52),(0x10a8f26b2331c10,26,35),(0x3738463fbc60,26,38),(0xa11d629cbb2c0,26,52),(0x6393609cca51e0,26,53),(0x1e016a93afdbc0,27,35),(0x14c953cd245140,29,34),(0x57e89956570f00,29,46),(0x2dbe3d095f3818,29,48),(0x118cd59f89f1f8,29,49),(0x4b4398480b9ec8,29,51),(0x12d8cd88486598,29,53),(0xd1141d7516110,32,32),(0x1be5c0b0fc7050,32,33),(0x7daed25b8fee90,32,46),(0x2b7eb3db83a048,32,48),(0xdfb06f7c0b1518,32,49),(0x2d763ae486fd40,32,51),(0x2afccb94922b60,32,52),(0x1d4373cc99e198,32,53),(0x69699862fd3a90,33,34),(0x591403b66d7190,33,48),(0x74c7102b6fb022,33,52),(0xd1373975b088,33,53),(0x2b43aeeb769590,34,45),(0xb859b5dfaa350,35,38),(0xbaae5b1ef8,35,39),(0x173e98adf55600,35,40),(0x34ab224470c10,38,47),(0x15baf4d11ed7f,40,52),(0x1a4611cdc65f40,43,46),(0x42def554f647ec,44,53),(0x134112cd6160dc,46,49),(0x7e034d1de37e84,47,47),(0x26a25ac5ab453,52,52),(0x7f7f259a817388,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18813 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18813

namespace W113Vega13.C00.N18815
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18815
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18815.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x35604443069e4,0x1011012000011,[.raw 2 0x1d77ff5 29 0x12b0228362330322c02211220021f041e041a021702120411020f6919]⟩,⟨2,0x888a866ab3e6,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0x3cf283822d7a,0x111201000011,[.raw 2 0x357dff5 10 0x1310209040130020404]⟩,⟨2,0x1350a6474119a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013102]⟩,⟨2,0x1180a34a60282,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020131020404]⟩,⟨2,0x3343d42c9b950,0x110101010021,[.raw 2 0x35dddfd 8 0x131020404012f02]⟩,⟨2,0x177222896b7fc,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x35ae8b1d3aa0,0x1001210101100,[.raw 2 0x1f7775f 10 0x1300209040131020404]⟩,⟨2,0x2baddcd12ecfa,0x1000120101100,[.raw 2 0x1fdf75f 36 0x1300202843602d43501cd2e502c01282820141f0a1e481d0a1914180a0f02ac0d04ec1b]⟩,⟨2,0xf4465d6e1820,0x100102111100,[.raw 2 0x37df55f 29 0x28362330322c02211220021f041e041a021702120411020f6919012b02]⟩,⟨2,0x7aa88b4fb5b2,0x110201000011,[.raw 2 0x35fdff5 22 0x13102012a01290128012701261421141a461801af11]⟩,⟨2,0x8a1dcdefc614,0x110101210001,[.raw 2 0x35dddfd 12 0x134012c012b022208012f02]⟩,⟨2,0xe732398f520c,0x100101211100,[.raw 2 0x37ddd5f 31 0x28362330322c02211220021f041e041a021702120411020f6919012b022204]⟩,⟨2,0x4c57fccd3b6a,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18815.length) := [(0x1ceacd9360b18,2,17),(0x6920de37095d4,2,44),(0xb56dabcfb90e,10,40),(0x2df0c251e6fc8,10,48),(0x56de9c152abfc,11,22),(0xc4f7024848c4,12,19),(0xa3f14ac7e3e,12,42),(0x8709e39e51aa0,12,44),(0x104d412c9f968,13,14),(0x539e1e6f2842c,13,35),(0x16fc2fa089aa,13,40),(0x918fbece7c192,13,52),(0x1019cfe0223e8,14,15),(0x6bfeb881e308,14,16),(0x2019a8a2d89a0,14,26),(0x4cb451de4d518,14,35),(0x3f6058c2d207c,14,45),(0x1a498386a26d0,14,47),(0x1be813e755d58,14,48),(0xdb1067a0bb5a,14,50),(0xccb74d344abe,14,54),(0x75c0446fa644,15,24),(0x2b6f4e0a955fe,15,48),(0x1aab1802c26f2,15,54),(0x10c43607d2f0c,16,54),(0x9a06acf42960,17,32),(0x2f1780472bac,17,33),(0x3b392a2ea6e60,17,44),(0x59c623a2b6202,17,54),(0x181a71a2fefec,18,24),(0x7efae3a37570,18,54),(0xaf0d7af3d255c,22,35),(0x13fd15dd7d3e4,22,44),(0x2b56c0414cfe4,22,45),(0x785439fbe464,22,46),(0x1f3204f13321a,22,47),(0xbcdb37a13e67c,22,48),(0x743695bad9efe,22,49),(0x28c7c0f8e422e,22,54),(0x321286b246ca8,24,34),(0x8dc7c617e7364,24,35),(0x2c338af998f6,24,40),(0x6496438aa7012,24,48),(0x11d25b6e84690,24,52),(0x11339483131418,26,35),(0x4186cd7e856e2,26,52),(0x2438f7fb64352,26,54),(0x336c499f98818,28,35),(0x52e9175528354,29,44),(0x69eeadec6f39a,29,46),(0x12d065dee2c26,29,49),(0x3db7131a066e0,29,51),(0x8d487cd9b99c,29,52),(0x46ca595eb7508,32,32),(0x1ad6be9cb370,32,33),(0x56de9c152abfc,32,34),(0x841d425c79aaa,32,46),(0xb69ccda5fa4bc,32,48),(0x11112c39fe90fc,32,49),(0x67a0abf81d73e,32,54),(0xd24cc249379bc,33,34),(0xf8f5aa6ac0ae,33,48),(0x1db77d33f2ef6,33,49),(0x932500ac00e64,33,52),(0xfa7824d0e264,35,40),(0x46d7ba5e52ea,38,48),(0x2e77e813935b,38,53),(0x55d3f5614dbf4,44,52),(0x17b34b2bec554,46,54),(0x6be748e352bfa,47,47),(0x2c417152b0bb8,53,53),(0x48ab1babd579,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18815 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18815

namespace W113Vega13.C00.N18817
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18817
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18817.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1f3b25e3120f9b8a4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013102]⟩,⟨2,0x5374f9d5127bf0e00,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020131020404]⟩,⟨2,0x15a6fc24a88c6decc,0x110101012001,[.raw 2 0x35dddfd 6 0x13402012f02]⟩,⟨2,0x41bbe81ab0e9da1aa,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x2f40b588f23db68c0,0x111201000011,[.raw 2 0x357dff5 10 0x1310209040130020404]⟩,⟨2,0x2798844aecd08e286,0x110101010021,[.raw 2 0x35dddfd 8 0x131020404012f02]⟩,⟨2,0x23cc09eea3508dc00,0x110101011002,[.raw 2 0x35ddd7f 8 0x13402012e020c04]⟩,⟨2,0x136fb2a9ed01e0c30,0x110101011200,[.raw 2 0x35ddd7f 8 0x13702012e020c04]⟩,⟨2,0x495266d9634159c32,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020134012f012c06]⟩,⟨2,0x107c07b4d654a79cc,0x110100211100,[.raw 2 0x35dfd5f 31 0x13702220414322d311e300f2f1e2e1e2b0f2532231a1906120611020e7319]⟩,⟨2,0x11c688d80c45df3b0,0x100102111100,[.raw 2 0x37df55f 10 0x134012f012c06012b02]⟩,⟨2,0x193d645b70b383e0a,0x120100111100,[.raw 2 0x37df55f 8 0x137022204012b02]⟩,⟨2,0x270eb8fa363d96112,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13002052e3c230620021e0e1d021c021a04160413060d2d15]⟩,⟨2,0x140bf92638f407f8,0x110200111100,[.raw 2 0x35ff55f 17 0x13702220405320f30061d0219020e0a0b]⟩,⟨2,0x70eff68e999cf2d8,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x325a830b9ff88140,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x1597b78ed63ea6d20,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x1b78a5efb7295066,0x1001011200011,[.raw 2 0x1f75ff5 31 0x14322d311e300f2f1e2e1e2b0f2532231a1906120611020e73190137022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18817.length) := [(0x148d29f1fcd065a24,11,13),(0x7680c86ed440f88ac,11,15),(0x2cc4f4d49c20e2294,11,20),(0x158ab02e34bd53b478,11,22),(0x2b7fef46da5a40bb84,11,26),(0x1acccc4b84a7776c,11,38),(0x2da8c741459c5118,13,13),(0x498d4abf2481645a0,13,14),(0x23d349ea335f3510c,13,24),(0x2d1a03db37892f14,13,40),(0x78eab6a3612e14062,13,48),(0x890de56f83c29f358,13,50),(0x49d130421011e95da,14,45),(0x1eb1a57775c31205e,14,46),(0xbda7f5fe8186b8774,14,49),(0x17ae5e0e714708db4,14,54),(0x3bbce25e7dee2e00e,15,48),(0x68d31e18afb718a04,15,52),(0x7c255fbc8d9cd239c,16,55),(0xb4389374559a3f54,17,17),(0x354d3289c213483dc,17,34),(0x8b2448e638e487b8,17,35),(0x47051d1e22c4243a6,17,44),(0x5192686116a7e7958,17,49),(0x1d2ee97a44f29f4fc,17,51),(0xf2151baca66b7818,18,29),(0x725b69b1f5eacffc,18,35),(0x42ffd1c5b5b64ddc8,18,51),(0x5ac83c2c74b452f9e,18,55),(0x1cd1e961849403f32,19,55),(0x458821fb199f490d6,21,46),(0x453ea8866701ed9de,21,48),(0x136ce50950175e3b90,22,35),(0x2243db8f215bf35aa,22,45),(0x42a983ff43e05b20,22,46),(0x16627a6a4e107114a,22,47),(0x1284e70980c98e6468,22,48),(0x85d3e121a8dc52eea,22,49),(0xb1d29fb7583906d70,22,50),(0xc353db1f46605a0b0,24,35),(0x4823c0ca0715ad288,24,50),(0x1cc44a05ece8ac110,26,34),(0xe6b8d955d8ad7a0a8,26,35),(0x14d0be918e4f5c57c,26,52),(0x5cff474f6775f5f1c,27,35),(0x34c4ddca9275b11d0,27,49),(0xf7336f26701e69038,28,35),(0x4a81d5c5b7238fc58,29,29),(0xc5ef782bc1bc27ed4,29,46),(0xd8254901f5477aca8,29,49),(0x593cad0df77ee2fb0,29,51),(0x47209df94540b7276,30,55),(0x6b1ac0e4e732684e4,31,55),(0x44b591e24a598f7c0,32,46),(0x37e274159a9c534be,32,49),(0xfaea652311290480,32,55),(0x170fe75a8bd6a3098,33,33),(0x3dbe1119da5f41c70,33,34),(0xfc2c6c28f1b5f4654,33,35),(0x66e05b249603163e,33,49),(0x66167c519c172a7f8,33,52),(0x18bd8c8664894ca96,34,39),(0x14ad77ccd9b885ae6,35,42),(0x82d4aad418086e22,38,48),(0x8c72778816611268,39,47),(0x11f7200617bee7c,40,40),(0x7eea2c564b9338057,44,55),(0x787ae31cebb3f2ff2,45,54),(0x15cb1675bf1fe417e5,49,55),(0x43f0c0c4bc2213a77,50,54),(0x4f63a76d34e93f49a,51,51),(0x7581fd6b7ea9d812,52,52),(0xeed913411999097e3,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t18817 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18817

namespace W113Vega13.C00.N18819
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18819
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18819.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x8a5432c76a8,0x111201000011,[.raw 2 0x357dff5 10 0x1310209040130020404]⟩,⟨2,0x4d573b84293c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020131020404]⟩,⟨2,0x4aae4110912c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013102]⟩,⟨2,0x742d20e0a598,0x110101010021,[.raw 2 0x35dddfd 8 0x131020404012f02]⟩,⟨2,0x1ce257ba3712,0x110101012001,[.raw 2 0x35dddfd 6 0x13402012f02]⟩,⟨2,0x29ff41311550,0x2111001010011,[.raw 2 0x357ddf5 8 0x138020b04013002]⟩,⟨2,0x4ca09f0355f6,0x110101011002,[.raw 2 0x35ddd7f 8 0x134020137020204]⟩,⟨2,0x444d0f793134,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0xbb897d412f8,0x1000210111100,[.raw 2 0x1ff755f 10 0x1300204040131020904]⟩,⟨2,0xe682bb2e61c,0x20110101100,[.raw 2 0x3fd775f 8 0x135020138020b04]⟩,⟨2,0x896819b70900,0x2000110101100,[.raw 2 0x3fd775f 8 0x130020138020b04]⟩,⟨2,0x2112a2cd22d8,0x110101210001,[.raw 2 0x35dddfd 32 0x323819374b3601fa341931322e7d2c012a042901962364220a1c029319012f02]⟩,⟨2,0xbf8d5f58c844,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020134012f012c06]⟩,⟨2,0x48a213414874,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,0x30244b78eec,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0x24b74263d674,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x8a9da0cc6e4,0x1010012000111,[.raw 2 0x1df7fd5 12 0x1380130012d060133020b04]⟩,⟨2,0x4999fd543fc,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18819.length) := [(0x37363d839b39c,9,51),(0x11d81b5111138,11,17),(0x1270e388e0940,11,20),(0x15b88db953e70,11,22),(0x27745033a4d98,11,24),(0x18edcc11ffe68,11,26),(0x51fa0f317148,11,28),(0x19969a86ea698,11,32),(0x278e089391310,11,33),(0xce28ba2ceeb0,13,14),(0xaff80e503c8,13,24),(0x2da2397ddc4,13,40),(0x18f5e5a33a0c4,13,52),(0xf07c6799a49c,13,55),(0xca64820840,14,15),(0x10cc015da2c8,14,16),(0x1d7786651f2b8,14,35),(0x1593f974f0d40,14,36),(0x16d59dc2d62d0,14,45),(0xc022faf1bf5c,14,53),(0x7a457839daf4,15,48),(0xeb0965828bb0,15,50),(0x2ac9f4e0e212,15,52),(0x55ce12e74c54,16,53),(0x392396a34d50,17,32),(0x7ea18451f3fc,22,45),(0x47db30be0c50,22,47),(0x1294ad30c9a70,22,48),(0xe48e4a3e5e00,22,49),(0x2b16cdd57818,24,24),(0x1e5e1350e00,24,40),(0x14dd4dc226c80,24,44),(0xa34d5a4aa54c,24,48),(0x4df7c6647a88,24,50),(0x568075d21fee,24,52),(0x69ec4c1b4750,24,55),(0x50ab96d5a970,25,52),(0x401fa44300298,26,35),(0x129087d58adae,26,52),(0xd8b96e860fa0,28,35),(0x1098d256a888c,29,44),(0x165af541ddc0,29,48),(0x103060fb743a0,29,49),(0x7913a189b0c4,29,50),(0xd20fc2036778,29,51),(0x2ac9f4e0e212,29,52),(0x22aee3f03fac,31,52),(0x9c87889a4350,32,32),(0x463f7a4a0b50,32,44),(0x32fa69ab8c40,32,46),(0x495f1b73832e8,32,49),(0xd315cdc7a98c,32,52),(0x109f145d7648,33,33),(0x8a7771df53b8,33,34),(0xcdcfd447b3f6,33,52),(0x2315c33ed9a3c,34,45),(0xe51a62052ac8,34,50),(0x40f89b151544,35,38),(0x1cc86fe72674,35,40),(0x1e82f7e6750,35,42),(0x25803e0ccbc9c,35,46),(0x168bfe1e595,38,52),(0x93ec6f072fd,40,52),(0x1a22fee332a18,44,46),(0x1d1f7802e23ea,44,56),(0x11a0be994345e,46,49),(0x19fc31e2e74d0,46,56),(0x21f54ce20a938,47,47),(0x29be2a8672e28,48,56),(0x1a8b0b77e3436,50,53),(0x2be24aec8f29c,50,56),(0x7fcdf5699fa4,52,53),(0x390523704e800,53,53)]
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
theorem conclusion : AffineWireTree.Solves t18819 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18819

namespace W113Vega13.C00.N18821
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18821
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18821.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x73ad54d2b5c4c36046258,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13902012b020b04]⟩,⟨2,0x65c26ee75512b2c379ea8,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x2bb82488a3b589141d3f8,0x1000100211100,[.raw 2 0x1fdfd5f 38 0x1390232383235323203a93106d22e322d1528132708fe2301961e501d01821c02c00d0adf1b]⟩,⟨2,0x17d469aeca30ec5cf38d4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13902012d020904]⟩,⟨2,0x3ba25648fa74cb3a8f466,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020131020404]⟩,⟨2,0x17aae5b9ca7a014cc76a2,0x100102111100,[.raw 2 0x37df55f 25 0x5390a38053305320a2c0a23042102200211020d1915012b02]⟩,⟨2,0x189d6d6ec7e46b9a0d18a,0x111211000011,[.raw 2 0x3575ff5 35 0x196387d377d35019632192e072907280627461f01b41d781b0a143c0d06871b013902]⟩,⟨2,0x6b51c6cdbccc0f97ae66,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013902]⟩,⟨2,0x5bedff12d8a62fadc05a,0x110101010021,[.raw 2 0x35dddfd 8 0x131020404012f02]⟩,⟨2,0x1cab4245c63ac0423efb4,0x110101011002,[.raw 2 0x35ddd7f 17 0x134021e391e371e2e012a0a1a0c0e550d]⟩,⟨2,0x45be9df17d6759381883a,0x102111100,[.raw 2 0x3fdf55f 12 0x1390133012d06012b020b04]⟩,⟨2,0x115893977f1241e8eb406,0x1001210100110,[.raw 2 0x1f777d7 31 0x53905370a361e311e2f052e0a2c061d02190e180210040e020d231b013402]⟩,⟨2,0x1d6264e4755bc070ba0de,0x1101021010011,[.raw 2 0x177ddf5 21 0xa3905380a32052e052c021d080d0a0b0f11013502]⟩,⟨2,0x2850643d041fa4443054a,0x110101210001,[.raw 2 0x35dddfd 32 0x193914375f3601be341931192e5f2c042901f0231c1d0a1c6400028919012f02]⟩,⟨2,0x33823bac6f575bca186e8,0x110201000011,[.raw 2 0x35fdff5 22 0x13102012a01290128012701261421141a461801af11]⟩,⟨2,0x1cab4245c63ac0423efb4,0x110012000111,[.raw 2 0x35f7fd5 33 0x12d0201af3919377d3332321931322b0228022701263223141d1411140d01e11b]⟩,⟨2,0x85ec6c088582b753ba78,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020139020904]⟩,⟨2,0x86ee93f9adb30bc677f2,0x1001012100110,[.raw 2 0x1f777d7 10 0x12f012c012b06013402]⟩,⟨2,0x4aabf1c89984e23893a0,0x1001012001011,[.raw 2 0x1f77f75 17 0x1320205360a2c0420021d0216020d0f0d]⟩,⟨2,0xed8d126d9c9facf4d0ba,0x1010012000111,[.raw 2 0x1df7fd5 12 0x139012d012b060133020b04]⟩,⟨2,0x562c7e65cab8517d1514,0x1000010200111,[.raw 2 0x1ff7fd5 29 0x1390137012d06323419334b2f022801270226322332221420281d7d15]⟩,⟨2,0xb5d50d2f9d59eb7e2002,0x1000010100112,[.raw 2 0x1ff77d7 12 0x1390137012d060134020904]⟩,⟨2,0x60901acf5ac918284797a,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩,⟨2,0x1e6d4829a95b2a78d805a,0x1001010100012,[.raw 2 0x1f777f7 19 0x1370205390f34052e022102200218040e0f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18821.length) := [(0x68adf6a0cbf6da3c05e38,13,13),(0x142f03f78d59ee0664fcc,13,16),(0x93edb1c719a31e462780,13,40),(0x854e6ffc7169cc8edf388,13,50),(0x287ca64e7f5b3258c29ee,13,55),(0x52d8e6119008f97ee2c0a,13,56),(0x26a25b83447744af6b31c,14,14),(0x49e0666b9631cdbd275c,14,39),(0x7b4ec918fb238aaaf8a84,14,45),(0x14b8a84fdf81abe30105e4,14,49),(0x29d9e1c2a9b8d94a2a458,15,57),(0x20a23567fdae3f9387a8,16,24),(0x26218147d7ddc2c38da44,16,26),(0x2e26dca9a94632d58cff0,16,33),(0xcc81eb3d8b36e7f3da10,17,32),(0x357d9028196da7e0f76a0,17,35),(0x5c726dbb36690bc16b1d4,18,32),(0x23649aba40bc84bf2ef4,22,22),(0x41da2ae027e9b6027882,22,50),(0x41da2ae027e9b6027882,22,56),(0x2cbebe33120eeea79804c,24,25),(0x10204ae9f5c1fbf3d01b8,24,30),(0x13d43118a7cb2d9ca20a8,24,32),(0xff92965e7ac35e729d3e,24,39),(0x8a2052b2296e637260ce,24,40),(0x83beb549cb3f9726e9ac0,24,48),(0x6ac383276d821ab3eed9a,24,56),(0x15b0084c6b88610e39558,26,26),(0xb69497fb4e988df4e566c,26,50),(0x1ec185765a5e66617174e,26,52),(0x11c19c79c3dfef49826a52,26,55),(0x5740d4c7b2ee270c034c2,26,56),(0x662632489299ad5d2c586,27,53),(0x782b695cb3f7ac92457a0,29,29),(0xe76f5557df1a757bbe2,29,49),(0x16bd4fa46662175284c534,29,51),(0x662632489299ad5d2c586,29,56),(0x12c3594700d6451a6593a,31,53),(0x5bde866816db81f90fc8,32,39),(0x4edaf01fb689b1868f708,32,50),(0x53094b68d59141206ae4,32,51),(0x540b84d643e2c598961ec,32,56),(0x6425034ef1d7d3689a84,33,50),(0x6af1dfddb9004a7cadb16,33,52),(0x988ff08a9b75c5ebc925a,33,56),(0x2ee310515d7e8fb4707ea,35,38),(0x1e3a1fe2bc7b08b6936d8,35,40),(0x22d34de694bac82619b96,35,42),(0x8119c3d0a279f83da1f5,38,53),(0x1db9e4d75fe70a992767c,38,57),(0x29b7fc46a3a676a1466,39,45),(0x17ac5d8a972b14fd69e3,39,46),(0xaff67fb4321f7ea616de,39,47),(0x3eb7a98c59ce9b190d53,39,53),(0x21a6bcbd6223d30b5a9,40,45),(0x5b23a7876e049ae0a5dc,40,46),(0x11d513eefe76fb2c2c5ca,40,52),(0x3eb7a98c59ce9b190d53,40,53),(0x3efb00cf892b7a4959bf,41,46),(0x2575e366b6c0d363c948,41,47),(0x5384a201aa524e1114d7,42,45),(0x91c6600599607acb341e,42,46),(0x18a3b36574bfee650796,42,53),(0x16bc4b769ffedc616ca2a7,53,53)]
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
theorem conclusion : AffineWireTree.Solves t18821 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18821

namespace W113Vega13.C00.N18822
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18822
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18822.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1a533da62,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020131020404]⟩,⟨2,0x3a76bc5fe,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020134012f012c06]⟩,⟨2,0xffc320a0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130020404013902]⟩,⟨2,0x4f7783372,0x111021000011,[.raw 2 0x357dff5 8 0x139020130020404]⟩,⟨2,0x5bcdd4c00,0x110101010021,[.raw 2 0x35dddfd 8 0x131020404012f02]⟩,⟨2,0x7b1d7fca,0x110201000011,[.raw 2 0x35fdff5 22 0x13102012a01290128012701261421141a461801af11]⟩,⟨2,0x56889912,0x110101011002,[.raw 2 0x35ddd7f 8 0x13402012e020c04]⟩,⟨2,0x15b4683c8,0x1001210100110,[.raw 2 0x1f777d7 23 0x53705360a310a2f052c021d0618020e0a010f13013402]⟩,⟨2,0x4c66a0018,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x34d29428a,0x1000120101100,[.raw 2 0x1fdf75f 8 0x130020139020404]⟩,⟨2,0x2e8fe40a6,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013102]⟩,⟨2,0x15aac312a,0x110101210001,[.raw 2 0x35dddfd 23 0x1e371e366e34372c01293c2332220c1d0a156e13012f02]⟩,⟨2,0x2b4e6ca56,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,0x2535f1d6,0x110101011102,[.raw 2 0x35ddd5f 8 0x134020204013702]⟩,⟨2,0x664a2502,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x2860312,0x110102011001,[.raw 2 0x35dfd7d 10 0x13402012f012c012b06]⟩,⟨2,0x17cffa33c,0x100102111100,[.raw 2 0x37df55f 10 0x134012f012c06012b02]⟩,⟨2,0x280068ca,0x100101210100,[.raw 2 0x37ddddf 12 0x12c020134012f012b022208]⟩,⟨2,0x310e335a,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18822.length) := [(0x9e2357fdc,2,17),(0xfefa20fc,3,38),(0x6f68a7576,9,51),(0x63b9bfb676,10,48),(0x171e8c9968,10,53),(0x3c03d3524,11,14),(0x8037831dc,11,33),(0x9e2357fdc,12,13),(0x833e93848,12,26),(0xeb3fe080,12,33),(0x39214e4c4,13,14),(0x9c6319f6e,13,52),(0x14237f2a8,14,14),(0x5589a4b14,14,32),(0xa0ba007ac,14,35),(0x40b4e4aa,14,39),(0x2e4453d50,14,44),(0x261b632c2,14,45),(0xc27aaa856,14,49),(0x46f8327be,14,50),(0x28f648d2c,14,56),(0x4046fd738,17,26),(0x327d4a488,17,32),(0xeb3fe080,17,35),(0x2f0cc680,18,24),(0xe17b93c0,22,25),(0x382787fa0,22,35),(0xc9f7c8a2,22,44),(0xb8cf042bc,22,45),(0x706164de4,22,48),(0xa4446c3e8,22,49),(0xda06f254,22,50),(0x30dbbe3b4,22,56),(0x8e6c2c1c,24,24),(0x465d0630,24,40),(0x179783970e,24,48),(0x8416bce5e,24,55),(0x21039c9964,26,35),(0x6033ead1a,26,52),(0x105cc5c648,28,35),(0x10226a6cce,29,44),(0x222b07128,29,49),(0x1770d6e9bc,29,51),(0x44c95d1c8,32,32),(0x491d4e6,32,39),(0xe185ee82e,32,48),(0x23e49c12f8,32,49),(0x248e81b84,32,50),(0x6104b7010,32,51),(0x859338b94,32,56),(0x20ec3fe0c,33,33),(0x26de35a19c,33,34),(0x1b25ab65e,33,49),(0x10c1879b92,33,52),(0x2184437ea,35,38),(0x1db6d77fe,35,40),(0xdf1524e9,38,52),(0x39bbe5c1,39,47),(0x12330ff4,40,52),(0x1a7803d724,47,47)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t18822 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18822

namespace W113Vega13.C00.N18826
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18826
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18826.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x19c8e,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020131020404]⟩,⟨2,77454,0x1001010200110,[.raw 2 0x1f77fd7 27 0x134020a330f31053002280a2428231e2210210620021914003c17]⟩,⟨2,65537,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013102]⟩,⟨2,0x1948c,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,2887,0x111201000011,[.raw 2 0x357dff5 12 0x1350131012b060130020404]⟩,⟨2,66875,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x25d22,0x1000210111100,[.raw 2 0x1ff755f 12 0x13002040401350131012b06]⟩,⟨2,0x281a3,0x110101011021,[.raw 2 0x35ddd7d 8 0x136022404013402]⟩,⟨2,0x1c3d1,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201360130012c06]⟩,⟨2,0x1c4e8,0x100102111100,[.raw 2 0x37df55f 10 0x1360130012c06012b02]⟩,⟨2,1172,0x110101211001,[.raw 2 0x35ddd7d 27 0xa330f31053002280a2428231e2210210620021914003c17013402]⟩,⟨2,26116,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201370134013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18826.length) := [(2476,0,0),(3630,0,1),(2829,0,2),(3929,0,3),(4501,0,4),(4032,0,5),(3760,0,6),(3784,0,7),(3994,0,8),(3756,0,9),(4597,0,10),(3934,0,11),(3838,0,12),(0x1d591,0,35),(2123,1,1),(4901,1,2),(4191,1,3),(3387,1,4),(3885,1,5),(3536,1,6),(4124,1,7),(3849,1,8),(3870,1,9),(3789,1,10),(4254,1,11),(3714,1,12),(3261,2,2),(4459,2,3),(2212,2,4),(3715,2,5),(3747,2,6),(4165,2,7),(3727,2,8),(3077,2,9),(3114,2,10),(0x42c77,2,11),(3841,2,12),(0x369bde,2,35),(0x2326c,2,48),(0x428b20,2,49),(13207,2,50),(2601,3,3),(3911,3,4),(3639,3,5),(3972,3,6),(3912,3,7),(3621,3,8),(3279,3,9),(4075,3,10),(4561,3,11),(3969,3,12),(33457,3,32),(2535,4,4),(3939,4,5),(4131,4,6),(3808,4,7),(3943,4,8),(4461,4,9),(4416,4,10),(3516,4,11),(4263,4,12),(0x792fe,4,14),(0x7012d,4,35),(18408,4,40),(0x13765b,4,50),(0x3b52f9,4,53),(0x343345,4,55),(2047,5,5),(3943,5,6),(3667,5,7),(4105,5,8),(4023,5,9),(3746,5,10),(3846,5,11),(4006,5,12),(2191,6,6),(4092,6,7),(3937,6,8),(3520,6,9),(3803,6,10),(3678,6,11),(4442,6,12),(2205,7,7),(3663,7,8),(3866,7,9),(4185,7,10),(3752,7,11),(3826,7,12),(0x1cf31,7,14),(0x954f9,7,55),(2050,8,8),(4051,8,9),(3732,8,10),(3848,8,11),(4000,8,12),(2867,9,9),(3955,9,10),(3460,9,11),(3592,9,12),(2263,10,10),(3903,10,11),(4069,10,12),(94489,10,35),(0x1252ef,10,48),(0x45188,10,50),(2253,11,11),(3710,11,12),(0x26acf,11,14),(0xbce1a,11,22),(0xc5694,11,24),(1801,12,12),(96339,12,50),(0x21e7c,14,34),(0x4af3e,14,44),(0x40190,14,48),(0x287f5,14,50),(0x3245f,15,35),(0x700ba,15,48),(0x20cc6,15,50),(0x71ffb,21,35),(15963,22,44),(0x2c654,22,45),(0x22ef9,22,48),(0x4d904,24,35),(0x9ecde,24,48),(48277,24,49),(0x76d65,24,50),(0xb75e6,26,35),(0x283e3,29,51),(60627,29,53),(18012,32,32),(75686,32,34),(8528,32,35),(19835,32,45),(0xfaa10,32,48),(0x8da24,32,49),(0x5e0ee,32,53),(0x2ae59,33,53),(0x98cb3,34,50),(52797,34,51),(59064,35,38),(0x209a2,35,44),(0x417eb,35,46),(0xa0941,35,53),(17164,38,46),(10509,40,54),(4968,44,55),(0x74809,45,55),(25047,46,52),(12147,46,53),(0x2b939,48,54),(0x1a6883,49,54),(35058,49,55),(0xa0722,50,52),(0x5a260,51,53),(0x42e11,51,54),(0x2e984,51,55),(0x4e434,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3741,![2,2,2,0,1,0,0,-4,0,-2,-4,1,2]),(1488,![5,-7,-21,-40,3,17,0,-20,17,21,-10,-14,-11]),(88,![40,-15,-34,11,21,2,-2,-6,2,-24,24,6,4]),(45933,![1,-2,0,3,-1,0,0,3,0,-3,4,0,-2]),(1410,![4,1,-3,-16,3,9,13,-15,9,2,4,-12,-40]),(2469,![5,27,16,-36,-40,-11,-7,24,-11,2,6,-4,-3]),(736,![3,-14,-40,-28,16,-6,27,23,-6,6,7,-33,24]),(43520,![3,-1,0,-2,2,0,1,-1,0,1,-4,1,1]),(508,![19,-19,-15,22,7,-6,-6,25,-6,-17,5,-3,40]),(406,![9,-1,-30,-2,21,-3,-15,2,-3,40,15,-6,-9]),(364,![2,22,-10,-40,-27,-13,12,22,-13,9,-3,-16,18])]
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
theorem conclusion : AffineWireTree.Solves t18826 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18826

namespace W113Vega13.C00.N18828
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18828
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18828.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x509a60bb9cc7d0db58,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020131020404]⟩,⟨2,0x3a054b98c5e063392,0x1001010100120,[.raw 2 0x1f777df 8 0x134020136022404]⟩,⟨2,0x2592c55a2b1c340478,0x1001010200110,[.raw 2 0x1f77fd7 25 0x13402053805330f3101280a2414230a2206210420021a1e15]⟩,⟨2,0x6f832eaffeb9bc7d78,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x1b548f11ef7a93a750,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0xb37f5a0908842e408,0x102100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x3b159a58b807cec90a,0x110101010021,[.raw 2 0x35dddfd 8 0x131020404012f02]⟩,⟨2,0x669167d454b3ebd004,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201360130012c06]⟩,⟨2,0x1438266906eec0c602,0x110101011021,[.raw 2 0x35ddd7d 8 0x136022404013402]⟩,⟨2,0x225564489f64f1a144,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013102]⟩,⟨2,0x218fb1d66d7c42d102,0x100102111100,[.raw 2 0x37df55f 10 0x1360130012c06012b02]⟩,⟨2,0x135dbfe5096baec564,0x110101210100,[.raw 2 0x35ddddf 10 0x12c020a040132022204]⟩,⟨2,0xd5167a5ce40ffa408,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x87b4583a5a7851310,0x110102110100,[.raw 2 0x35df5df 8 0x12c020a04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18828.length) := [(0x8d46426c394501922,10,45),(0x2c9bdcb28c7c08a2f04,10,49),(0x665b80dd79f4e5c64c,10,50),(0xb6db1b0f88fb102ef8,11,14),(0x17be5da0ece830586b8,11,22),(0x5f92fc913e5e30ce5c,11,32),(0x327eb63126f15f6b84,12,45),(0xc87f185d04b48d0722,12,48),(0x47df2283dbe6c96f622,12,50),(0x54bfeb1f60ac53da,12,56),(0x2668df03439d211550,13,14),(0x171d84288db8a780ba,13,48),(0x93e6bc623c4ef4b144,13,56),(0x1fd703a23fe0aca72ec,14,35),(0x28c1b71fe29603f54c8,14,36),(0x121c16576a47184852,14,44),(0x2610aa23357226557e,14,45),(0x5f5d71a7d3992fcf4,14,48),(0xb87108f5756b452a0,14,49),(0x627a21a7587292174,14,55),(0xddaf81b40599c0ad3e,15,48),(0x5cca28a3d840bfcf82,15,56),(0xa4a8aca3485a2d7964,17,35),(0xca6413903565cecc6,17,55),(0x2e2a2ce8c4bdf1bd3c,18,24),(0x587f0a4af8978e7bde,18,54),(0x387632d960090dce1e,18,56),(0x970d74ad90a6a46f0,22,33),(0x1ddaeb19803b8f6eaa8,22,35),(0x127ceaee79e1f03ffc,22,44),(0x9c404fe75b4975ccaa,22,45),(0x146556df80a446f8352,22,48),(0x326b1020d9a5fd3246,22,50),(0x610432b9ac15482fde,22,55),(0x2940102a053bff0c7cc,24,35),(0xc19b9995db9af5af6,24,40),(0xe353cc005fa435b756,24,48),(0x9068190597ffcea852,24,49),(0x22f7e5633b8c2d666e,24,50),(0x157aa698f315ed218c,26,48),(0x68d9f59d9673eee1d6,26,53),(0x2b846d27ba3160c72,28,55),(0x54c20c7fdf964706fc,29,29),(0x18816d5ba83fe43e8,29,40),(0x1d12ff5163e7067c84,29,49),(0x28b73755e623159020,29,51),(0x891cfd0779fc1e264,32,33),(0x751b9b43810a821720,32,35),(0x6adb50f25815c8b986,32,44),(0x1791e3cfa3418d4d89a,32,48),(0x1e691f0ae72a96bdfe8,32,49),(0xad2f083bc18ff6890e,32,53),(0x282d7f07a9ae2ea840,33,33),(0x2655c4dc9826ee7baa,33,48),(0x5a7bf955e84123b406,33,53),(0x3d9c18d05d5f876b6,33,56),(0x226805295ba8bcddc6,34,50),(0xdeca0e272616baab06,35,50),(0x5a9cc7da44368262ac,35,53),(0x22f9b37546a26fd3f5c,35,54),(0x1fd76aaa3024d671d2c,36,56),(0x8c58bb799e59a34a0,40,43),(0x472684ed212452f5b0,43,49),(0x21708c0508efbfe390b,43,55),(0x13f4e8417409808c83b,44,53),(0x1b7ae46ebed774b3760,48,52),(0x1671a43832103417905,48,54),(0x1ee1b7792c2554f209,49,55),(0xdd94333984f734db0d,49,56),(0x17797680df0f18797f,50,56),(0xad9b548cef19bc297d,51,55),(0x4484b9ae8e7267ea21,52,53),(0x172f30055b8ff39e54d,53,54),(0xb9d6515ed729f215c5,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x34672077a5d6d7b16c,![1,1,-1,-4,1,2,0,-4,1,2,-4,0,0]),(0x7c3aee05077fe69c,![22,-30,-14,15,33,37,30,-31,-12,-28,30,-3,-40]),(0x2112115c968a45f8,![3,-12,-18,40,21,9,6,10,-19,28,-25,-22,21])]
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
theorem conclusion : AffineWireTree.Solves t18828 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18828

namespace W113Vega13.C00.N18829
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18829
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18829.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2d9a6af3a42093f7e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013102]⟩,⟨2,0x542b0091efd0328e,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020131020404]⟩,⟨2,0x3b50ed2f0c7d4e5c,0x1001210111101,[.raw 2 0x1f7755d 17 0x12a01280a210a1a181846003c0d013802]⟩,⟨2,0x4f6825c512a509f44,0x1001010200111,[.raw 2 0x1f77fd5 29 0x134020004193814360a330f30012814241e230a220a20020f1e043717]⟩,⟨2,0x42fee16150c705e70,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x49925c3b458016c2,0x111201000011,[.raw 2 0x357dff5 12 0x1350131012b060130020404]⟩,⟨2,0x6cdb45f6d9d77796,0x110101010120,[.raw 2 0x35ddddf 12 0x13802040202060132022204]⟩,⟨2,0x49f67859eadaffcdc,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201360130012c06]⟩,⟨2,0x5813e3ed3505cefa,0x110101010020,[.raw 2 0x35dddff 29 0x138020404053505320a310a300a2f052e052d081a06160412020e2817]⟩,⟨2,0x4ad9fbcb66e5d3f8e,0x110101010021,[.raw 2 0x35dddfd 8 0x131020404012f02]⟩,⟨2,0x18d0ca9f230ce1c98,0x110201000010,[.raw 2 0x35fdff7 17 0x13802012a01280a210a1a181846003c0d]⟩,⟨2,0x8e269362b7b4e1ca,0x110101011020,[.raw 2 0x35ddd7f 14 0x138013601300204080134020004]⟩,⟨2,0x8c20ced7097b81cc,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0x278d181a6bb058d70,0x100102111100,[.raw 2 0x37df55f 10 0x1360130012c06012b02]⟩,⟨2,0x112a40632da8a4348,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18829.length) := [(0x4945ba994f3f9808c,0,10),(0xc2953a0828c41bd78,0,13),(0x78a8cafe570b2cfe0,0,15),(0xb997645ac34624134,0,33),(0x7861c96533e47fc76,0,45),(0xf8083ec952562ed86,0,54),(0x350b1aa0d864184f74,2,48),(0x2349278760cfcfeea0,2,56),(0x97ce5b299f978acc4,4,14),(0x4467055635b31cee0,4,53),(0x12c97b7894b2a5bf6,10,40),(0x24db4d29dc34190a0,10,45),(0x344e19d6efc7c608f2,10,48),(0x17bc9c02dfe2d77320,11,14),(0xf1e61c17ddc18d288,11,22),(0x9360fa1688a78fa54,11,24),(0xc067992ca201b7138,11,32),(0x1a6dad2d56c138c5a,12,48),(0x15164e962090fe266a,12,50),(0x1d53e07dccfb3cda56,12,55),(0x3aabca7b316105584,13,14),(0x167ccdb70acf39508,13,24),(0xe1c976156b8e934a,13,43),(0x1f51a8ffc9151a070,13,50),(0x5b5335ed1138619fc,14,26),(0x87ec77b9b745a5a6c,14,34),(0x7654ca95bf0f6db60,14,35),(0x2c0514a4d0138d360,14,45),(0x10c7d43f753a38156c,14,48),(0x60bd8ce00682be05a,14,50),(0x2dce6db1a3edb3aa4,14,55),(0x10701b2a1d8c94aff6,14,56),(0xd86278888edc8c10,15,32),(0x3e0e6939ca1608762,15,48),(0xd005f6f250ddfae4,18,24),(0x85c1d4568235c2bf8,18,35),(0x5ebb63cf9884fd59c,18,54),(0x14f20009ce0042a890,22,35),(0xb334140d4101c5ad0,22,45),(0x6ba416ccbc8941ca6,22,48),(0x5171d38f2bb455d10,22,50),(0x324fdfed74eb5a6ae,22,55),(0x4229906079aa65768,22,56),(0x19fc32bd4b4346ef58,24,35),(0xab463bdefea776b6,24,40),(0x95bdb7c3a9c57e5d4,24,48),(0x763c4bf8c5b7e3f70,24,50),(0x522b10399a07e7050,24,56),(0x36ea7eccbdbaaf764,26,53),(0x5ac976485c0635148,28,35),(0x3f3bf90f1dc32c328,29,29),(0x15409d8bf336dd38,29,40),(0x641baae24fc0480e,29,53),(0x38a1a7c596b102838,32,32),(0x11f937680da888d44,32,33),(0x20329ff97832aae74,32,44),(0x5688f833dcd313644,32,45),(0x2fc6e282f4a6c3810,32,48),(0x3d761d898569c7616,32,53),(0xd095f6d7edd22efb8,32,56),(0x9a0d6c6a6695293e,33,53),(0xe44b6040d3bea35c6,35,48),(0x1259b9f33d0a25d310,35,50),(0x110c195a35bc364534,35,54),(0x824c10915ac406d8,40,43),(0x3a375e78904c7c63a,44,53),(0x84e8ec5f3534b4abe,44,54),(0x43a0999ccf2d23cd7,49,54),(0xbf6f16b87de1a9fbc,51,53),(0xd32f847e76a25e2ad,51,56),(0x1dd9f9649f94aa774,53,53),(0x2ae2538484e7973c3,53,54),(0x476417969eb8b74ed,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3601bfd98f8582024,![1,-2,-1,-4,1,2,2,-1,0,1,-1,-1,-1]),(0x4cda6cedd236908,![7,32,22,-8,4,11,-6,-40,-2,-4,-30,-2,6]),(0xb0e27cfd3a72edc,![2,-31,1,18,28,9,-6,-1,15,1,-21,9,40])]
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
theorem conclusion : AffineWireTree.Solves t18829 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18829

namespace W113Vega13.C00.N18831
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18831
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18831.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x280d81fb8832e2fc9cc,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13402053605330a31012814230a2208210220021a1913]⟩,⟨2,0x688a4a7642eb20dea664,0x1001010100120,[.raw 2 0x1f777df 10 0x1340201310204020306]⟩,⟨2,0x186d5f892d9ea37f1a42,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020131020404]⟩,⟨2,0x9ec2302b00b85c512364,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x266c1d37cd9181d23ce2,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013102]⟩,⟨2,0xea457e5cd9cc29499aa,0x1000110200100,[.raw 2 0x1fd7fdf 27 0x13602053305320f2f462308210a1d0a1c021a0410060d14032d17]⟩,⟨2,0x2ca0929f6ac3a491df76,0x110102110100,[.raw 2 0x35df5df 21 0x37370a36372c02290a233020041d020d7811013202]⟩,⟨2,0x3192cb3f23d0d0ea5720,0x1001010201011,[.raw 2 0x1f77f75 23 0x13202220437370a36372c02290a233020041d020d7811]⟩,⟨2,0x1e6c8a9f93ad74741822,0x110101010021,[.raw 2 0x35dddfd 8 0x131020404012f02]⟩,⟨2,0x1b330c6cbe2879a45750,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0x56c5d3d01d4586a1e65a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x22e8aa98915169117598,0x1012010000111,[.raw 2 0x1df7fd5 8 0x137020133020b04]⟩,⟨2,0x113f1f4025bff865ede2,0x111201000011,[.raw 2 0x357dff5 31 0x7d377d3519344b333232029331032802273223281d140e02ac170130020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18831.length) := [(0xb50c3a05a67ec4a12ee,3,38),(0x522ee795fb0bcab30a40,11,17),(0xbeed5802e34f2cf2dc10,11,26),(0x112e627b28eccc3055508,12,26),(0x11532289578f84ec1d70,13,13),(0xdf2b46d5a8353bcba58,13,14),(0x3aafbfef941d90bfd86,13,40),(0x129e7dfb1af03326361da,13,50),(0x8ab238b404d993046,13,54),(0x945a0497d614700e0ac,14,33),(0x1309b153b461588a0a090,14,36),(0x455a74ef28d6f5fd1f8,14,54),(0x1790e87e1263655b0740,15,15),(0x18098686cbece1737d50,15,24),(0x543b18575f95c6959182,15,45),(0x155e252cf0a5c789b81ee,15,48),(0xba9fd6822039c954c,16,24),(0x8bb6aa6b46c4b7bd838,16,32),(0x39305947d4aa62dc4f24,16,45),(0x11ae9a918902ede74a7b6,16,50),(0x7ac7db95602f40b27fae,16,53),(0xc7619490ccd81137fcc6,16,55),(0x46c8ffd1edefc275a45a,17,44),(0x916bfcf8e853e02beca,17,52),(0x1c09749678f06bb0d420,18,26),(0x13803d7751f7f5b4e452,19,50),(0x3eaae15deb216588227e,19,53),(0xcc410afb950eb9f116e,19,54),(0x23456bac61ce705fbd08,20,35),(0xd492507568c9983c620,20,45),(0xa0ce2bd85f4fcda1a96a,21,54),(0x9e35b4161c10f5a87878,22,45),(0x46ae9eac01ad88f83d16,22,46),(0x797291e73008eee44472,23,50),(0x6c287516f0ec7bb354e,24,40),(0xe6a055e815664e2808b8,25,53),(0x3980bf62a1b197018c60,25,54),(0xdef7f731eb5fc980c284,25,55),(0x255100b17590ed3cdac98,26,35),(0x6113ef5cc88385dc54c8,26,50),(0xa0e989c7c81c961218ce,26,54),(0x924725b3c79becc52080,27,35),(0x14136413bee819040d8,28,46),(0x4dc28766279e62a35860,29,29),(0x9e8a0154e115bea65a70,29,46),(0x8067c0985cf358e7f358,29,49),(0xf2df5b70eac483324c32,29,53),(0x14c55f74df0859c7ac38,30,32),(0xa60d5c10c98c17e43d28,31,55),(0x4938a8e629e482002ac,32,32),(0x93ca0c890ecbffc39088,32,45),(0xa2b34caee90966d7772e,32,49),(0x2c7d6083746a714c31f4,33,33),(0x65e9217ccadb1e8b40,33,54),(0x6f86704cd5885f661aa,34,38),(0x377296b0bc0b77782172,35,38),(0x4fbeda7698fc4ff4e68,35,39),(0x1dde28aa2b4c63e400d0,35,41),(0x20d02998bb14daa8a068,35,42),(0x2b1be8b15ce2a49e079,38,45),(0xfbceb8b398becff80e4,38,48),(0x23e672720b42961824a,39,50),(0x1406c0fdc419717e4e6,39,52),(0x61cb9e9ed8007aae5d9,39,53),(0xfa2fbbc5f5adb54fb0a,39,54),(0x3628bb6ab1b136e5ddf,40,45),(0x2a0ceb5f82ba5d9577e,40,46),(0xa392340f1d20956062,40,55),(0x53d08ba2dcc4a8fc359,41,50),(0x15b096db68edff39b9b,41,53),(0x624a8e6e9f62a4f3a2a,41,54),(0x4d4dfc57fc49267f96c,41,55),(0x4015c607d34b1ad1f14e,43,46),(0x4ed19aca369ef7dad813,46,51),(0xb18e170c787b6dbdb2f2,49,51),(0x41434b56c1af16873adb,49,55),(0xfc767269f6b239bcbc2c,50,50),(0x11186cc4c4bc905592547,51,51)]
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
theorem conclusion : AffineWireTree.Solves t18831 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18831

namespace W113Vega13.C00.N18834
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18834
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18834.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xcd0f320ada,0x2000110101100,[.raw 2 0x3fd775f 6 0x13002013802]⟩,⟨2,0x9ba58c75f4,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x34109649dc,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013102]⟩,⟨2,0x12f2adcab1c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020131020404]⟩,⟨2,0x37bc1bf5a6,0x1001010100120,[.raw 2 0x1f777df 10 0x1340201310204020306]⟩,⟨2,0x4604384ea8,0x1001010111102,[.raw 2 0x1f7755f 6 0x13902013102]⟩,⟨2,0x8d18e9a0dc,0x2111001010011,[.raw 2 0x357ddf5 6 0x13802013002]⟩,⟨2,0xb7f2405da0,0x110101010021,[.raw 2 0x35dddfd 8 0x131020404012f02]⟩,⟨2,0xa67afefb6a,0x100102111100,[.raw 2 0x37df55f 25 0xa37053505320530052d0a2c02210420021a02111e15012b02]⟩,⟨2,0xdeca453cbc,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b020a37053505320530052d0a2c02210420021a02111e15]⟩,⟨2,0x4f08e5f0d6,0x110101210100,[.raw 2 0x35ddddf 25 0x5380a36052e052c0a20041d0215020f020d19130132022204]⟩,⟨2,0x1908b8450c,0x110101211001,[.raw 2 0x35ddd7d 23 0x53605330a31012814230a2208210220021a1913013402]⟩,⟨2,0x7de50389ae,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013702]⟩,⟨2,0x1973c8bed6,0x110101211000,[.raw 2 0x35ddd7f 25 0x137020a0405380a36053405310a2e041a02160212020e1913]⟩,⟨2,0x6aa6ed6800,0x100102111000,[.raw 2 0x37df57f 8 0x13702012b020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18834.length) := [(0x58172f7cb70,3,15),(0x13629c667e4a,10,45),(0x226841bfe5c,10,46),(0x1b1239a1b54,13,14),(0x1b17ec04744,13,50),(0x17e1be908c8,13,57),(0x11e1da11af4,14,33),(0x1c394665fe0,14,34),(0xf32246648,14,45),(0x86bec0612a,14,52),(0x333d243aac2,14,54),(0x1b3fea2d2cc,14,55),(0x866fc10da4,15,57),(0x1e6448cc90,17,35),(0x6d905095a8,18,26),(0x12afa3a9668,22,34),(0x58d05fb6840,22,35),(0x25335e4944c,22,45),(0x100a1505c06,22,47),(0x5b55801bed2,22,48),(0x7ec0c5fc58,22,54),(0x118a0348adc,22,55),(0x57228328f94,24,34),(0x256c063d968,24,35),(0x1d132b726e,24,40),(0x1c321531c78,24,48),(0x2521a4ba9f6,24,49),(0x156016b1464,24,50),(0x464869aa3d2,24,54),(0x29fda3495a,24,55),(0x3ea64832fa,25,53),(0x677bfba634,26,50),(0x86e1770994,26,53),(0x122e8d25198,26,56),(0xe31ba582a6,26,57),(0x11c1c712adc,29,29),(0x95e2b77708,29,35),(0x13ca03409c,29,40),(0xb43a359f14,29,51),(0x1ac8c68e8c4,29,54),(0xeebd43494,32,32),(0x1536dc369d4,32,35),(0x3cc8919920,32,45),(0x1e2d35a6db2,32,49),(0xd549603db6,32,53),(0x1044bce0e78,32,54),(0x2e48250f83e,32,55),(0xdc227ab028,33,33),(0xc36ebeca1c,33,35),(0x2b9a461953a,33,48),(0x30694b78ae8,33,53),(0x25790078dc2,33,54),(0x1e6448cc90,33,56),(0x156700b3f66,34,43),(0x39db2bd1f3e,34,51),(0x2bbfa92b9e6,35,51),(0x548c7cb9322,35,53),(0x25fd5affb4,43,46),(0x4bfab5ff68,44,56),(0x4bfab5ff68,46,49),(0x4280a6010a9,47,50),(0x616122b6172,47,53),(0xe01ed3ab45,49,51),(0x1de43517962,50,52),(0x25fd5affb4,50,56),(0x316b118aec3,51,51),(0x11a518300f1,51,52),(0x25aa46bcba4,52,53),(0x6064db18a0b,52,54),(0x2bd90835b26,53,55),(0x5ef234e4707,55,57),(0x138ecff5f16,57,57)]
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
theorem conclusion : AffineWireTree.Solves t18834 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18834

namespace W113Vega13.C00.N18835
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18835
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18835.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2055c249e9546,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020131020404]⟩,⟨2,0x14ff928bb694e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013102]⟩,⟨2,0x9a0db8a96be6,0x2000110101100,[.raw 2 0x3fd775f 6 0x13002013802]⟩,⟨2,0x139796d4c7f80,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x1494c3fb9ed28,0x2111001010011,[.raw 2 0x357ddf5 6 0x13802013002]⟩,⟨2,0x7968719f18e6,0x110101010120,[.raw 2 0x35ddddf 12 0x13902040202060132022204]⟩,⟨2,0x7d34ee2a322a,0x110101210100,[.raw 2 0x35ddddf 25 0x5380a36052e052c0a20041d0215020f020d19130132022204]⟩,⟨2,0xafcfa0d0179a,0x110201000011,[.raw 2 0x35fdff5 22 0x13102012a01290128012701261421141a461801af11]⟩,⟨2,0x1f5c5059252f0,0x110101010020,[.raw 2 0x35dddff 29 0x139020404053205310a300a2f0a2e0221061a06160412020e0a0b2817]⟩,⟨2,0xba9f2b44c22,0x110101010021,[.raw 2 0x35dddfd 8 0x131020404012f02]⟩,⟨2,0x16bb36c9afd96,0x1011012000011,[.raw 2 0x1d77ff5 25 0x12b020a37053505320530052d0a2c02210420021a02111e15]⟩,⟨2,0x23993408babb4,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013702]⟩,⟨2,0x156b47dfca01c,0x100102111100,[.raw 2 0x37df55f 25 0xa37053505320530052d0a2c02210420021a02111e15012b02]⟩,⟨2,0x48cd279c21ea,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012d02]⟩,⟨2,0xc3045893179e,0x110101211000,[.raw 2 0x35ddd7f 25 0x137020a0405380a36053405310a2e041a02160212020e1913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18835.length) := [(0x344e219dfd2f0,0,33),(0x14276fff0625c,0,45),(0x2c791e89f9e744,2,57),(0xca8d5915acfdc,3,15),(0x28a173f78d4,3,38),(0x7ed2be5f5024,3,40),(0x29a5c7904476,10,40),(0x29388fa31e8716,10,45),(0x3b8f933c54110,11,14),(0x2570725b92bcc,11,22),(0x35939ddb2a3a4,11,32),(0x2b3a44a97a94a,13,14),(0x25ce42463971c,13,24),(0x122b237f0dc84,13,43),(0x32d53e8b4645c,13,50),(0x1757983fa6a6a,14,15),(0x30c9d1848bbe4,14,26),(0x48e161564a1c,14,33),(0x26c011dc29a70,14,45),(0x10dadad4955bb,14,50),(0x7de934d5f1835,14,54),(0x1347a59a9a890,14,55),(0x3198e1244a374,14,57),(0x10f498aaaf4f8,15,32),(0x12b8392dc95e6,17,53),(0x2978558e93f78,18,35),(0x16c01c60ca992,18,56),(0xaa006af001f6c,22,35),(0x30d3569b8f7c8,22,45),(0x2422ad70a1234,22,46),(0x110dcb84907ce8,22,48),(0x44d132149c14c,22,50),(0x2bd0cc2c3e7d4,22,57),(0x638888f2bfec0,24,35),(0x5240ae01e85a,24,40),(0x1dd2c154c7686,24,50),(0xf2ed029c08b9a,24,54),(0x1a2bc0de147c8,24,55),(0x19f18bc6559f8,26,50),(0x7febb3b0d661c,26,53),(0x1219812975898,26,54),(0x46fa002a522f4,26,56),(0x7e215134baa48,28,35),(0x24bc2042a909a,28,45),(0x1e62b43210ab4,29,29),(0x709099bb5974,29,40),(0x334398406021c,29,54),(0x60440d8189e94,29,57),(0xb09cb4784680,32,33),(0xd47b1c8f4bd6,32,45),(0x4d32e2577c2ae,32,49),(0x16610b2005e7c,32,53),(0xd56a7e926b48,32,55),(0x1f07b571f5102,32,57),(0x1169295e0ca50,33,33),(0x232d654c2aa2e,33,48),(0x248f1b5997eaa,33,53),(0x3e3ff5b8255fe,33,54),(0x8f7b98f18a54e,35,51),(0xcd7b29416f,40,51),(0x32139db3f0b59,43,46),(0x7ebff78608ef,43,54),(0x21333c7663d97,44,56),(0x2d09c1b42f2c2,46,57),(0x4d007a85e6bcf,47,53),(0x2ecea3c08e687,50,50),(0x2761d1c139e38,50,53),(0x60e02ca668218,50,56),(0x57dd10e63b9e9,51,51),(0x5f49e2e590238,51,53),(0x255f488cbc2ce,51,55),(0x4e418af65cfa6,51,57),(0xbd6853dcb52b,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18835 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18835

namespace W113Vega13.C00.N18836
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18836
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18836.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1292009d28fe,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020131020404]⟩,⟨2,0x43a154175f0,0x1001010100120,[.raw 2 0x1f777df 10 0x1340201310204020306]⟩,⟨2,0xfb6288ecba6,0x1011012000011,[.raw 2 0x1d77ff5 21 0x12b0205380a37052d052c02210220021a04111911]⟩,⟨2,0x7381f5ac920,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0xf25365abeb6,0x120111100,[.raw 2 0x3fdf55f 10 0x138020404012b020b04]⟩,⟨2,0x372b0186bc2,0x100120111100,[.raw 2 0x37df55f 10 0x138020b020406012b02]⟩,⟨2,0x3dafad0d088,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x7b95c49af06,0x110101010021,[.raw 2 0x35dddfd 8 0x131020404012f02]⟩,⟨2,0x66e98a9ecaa,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013102]⟩,⟨2,0x2eceb088f24,0x100102111100,[.raw 2 0x37df55f 21 0x5380a37052d052c02210220021a04111911012b02]⟩,⟨2,0x62f38243dd8,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013702]⟩,⟨2,0x1d08bd9e2f4,0x110101210100,[.raw 2 0x35ddddf 27 0xf36052c0a230c20081d021a0215020f020e020d1e150132022204]⟩,⟨2,0xafd2867eaa6,0x110201000011,[.raw 2 0x35fdff5 22 0x13102012a01290128012701261421141a461801af11]⟩,⟨2,0x2e51b08d59c,0x100101211000,[.raw 2 0x37ddd7f 21 0x1370205360523031d011a03160115010f010e0a11]⟩,⟨2,0x8432d596268,0x110101211000,[.raw 2 0x35ddd7f 10 0x137020a040134020004]⟩,⟨2,0x1d038571842,0x100102111000,[.raw 2 0x37df57f 8 0x13702012b020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18836.length) := [(0x4a9bb2c8274,0,33),(0xc705464b0d8,2,18),(0x35e85012f14c,2,49),(0x5b8f40518daa,2,54),(0x6eb5038ebcd8,3,15),(0x53029d30e2e,10,40),(0xa5af7cc52764,10,45),(0xae44cfa51226,10,56),(0x3240e8b6174,12,33),(0xb79ef29eac,13,14),(0xa187d57d6b0,13,24),(0x10b7d6a1a9f8,13,28),(0x20b57f04236,13,43),(0x57596de27f2,13,50),(0x26193e4b26c,14,14),(0xfa82e2e9248,14,16),(0x38c336c7fe48,14,35),(0x356cfbcb4,14,39),(0x31c15192c36,14,45),(0x156f046704f2,14,50),(0xf2b9f01b5b0,14,54),(0x9c5886cb030,15,24),(0x83c477ef1a0,15,32),(0x1b03425d864,16,22),(0xc705464b0d8,17,35),(0x31c15192c36,17,51),(0x31c15192c36,17,53),(0xa6053a61c5c,18,26),(0x1dc88ab7150,18,29),(0x1dc0df84314,18,33),(0x483f4be3d98,22,26),(0x5ac84eb7f478,22,35),(0x180bf996f790,22,47),(0x17babdc51ea0,22,48),(0x1be28c6a876a,22,49),(0x6b51131b812,22,50),(0xd928b71b580,22,55),(0x26612583f7be,22,56),(0x425ec031fb30,24,34),(0x77222adc54,24,40),(0x3ec620363f42,24,54),(0xd22e6a5b430,24,55),(0xb238ee618,26,29),(0x44d546ce512,26,53),(0xdf60105d1d8,28,35),(0xfd902514040,29,29),(0x4ad1abfa790,29,35),(0xadf7fdef3b4,29,46),(0x207fb9e0bdb2,29,54),(0xebc3e95cda8,32,32),(0x64b8ab9f786,32,48),(0x43dbddd4d940,32,49),(0x1077b2dd76e4,32,53),(0x29d6ac144b44,32,54),(0xf8c697ddd0e,32,56),(0xb9d723b5740,33,33),(0xc37502229e4,33,34),(0x77b933efbdc,33,49),(0xa1dede42392,35,50),(0x415a0e5426f4,35,51),(0x35231f25d79,38,50),(0x2dbd000ff1fa,43,54),(0x5d12b17c21a,47,53),(0x921adc270e,50,50),(0x43fd43ff6205,51,51),(0x5d12b17c21a,51,52),(0x1975c5aa461a,51,53),(0x697192fd0850,53,55)]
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
theorem conclusion : AffineWireTree.Solves t18836 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18836

namespace W113Vega13.C00.N18839
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18839
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18839.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xda3fb76,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020131020404]⟩,⟨2,0x1f3d382,0x1001010200110,[.raw 2 0x1f77fd7 29 0x134020a350a330a310530052e052c02281e2328221221042002123719]⟩,⟨2,0x13035d0,0x110101010021,[.raw 2 0x35dddfd 8 0x131020404012f02]⟩,⟨2,0x2b02a37,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013102]⟩,⟨2,0x4df93b4,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0x9338a9,0x110101011201,[.raw 2 0x35ddd7d 6 0x13602013402]⟩,⟨2,0x3fb07c5,0x110101011021,[.raw 2 0x35ddd7d 8 0x137022404013402]⟩,⟨2,0x3898984,0x111201000011,[.raw 2 0x357dff5 10 0x1310209040130020404]⟩,⟨2,0x89bb47d,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x5f920a7,0x1010012000111,[.raw 2 0x1df7fd5 12 0x13601350134060133020b04]⟩,⟨2,0x261d98c,0x110101211001,[.raw 2 0x35ddd7d 29 0xa350a330a310530052e052c02281e2328221221042002123719013402]⟩,⟨2,0x45caee6,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370130012c06]⟩,⟨2,0x55a3be,0x110101210100,[.raw 2 0x35ddddf 10 0x12c020a040132022204]⟩,⟨2,0x577dc1,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020133020c04]⟩,⟨2,0x52abe45,0x100102111100,[.raw 2 0x37df55f 10 0x1370130012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18839.length) := [(0xe0be9,0,0),(0x1c1740,0,1),(0x1c17c0,0,2),(0x1c194f,0,3),(0x1c1689,0,4),(0x1c1668,0,5),(0x1c169a,0,6),(0x1c1898,0,7),(0x1c1658,0,8),(0x1c1535,0,9),(0x1c1867,0,10),(0x1c17ec,0,11),(0x1c1862,0,12),(0xe0aec,1,1),(0x1c16ec,1,2),(0x1c1455,1,3),(0x1c1a4b,1,4),(0x1c173d,1,5),(0x1c18a6,1,6),(0x1c12d2,1,7),(0x1c1b1b,1,8),(0x1c17f5,1,9),(0x1c1605,1,10),(0x1c17b6,1,11),(0x1c12d4,1,12),(0xe0b02,2,2),(0x1c1310,2,3),(0x1c175f,2,4),(0x1c17f3,2,5),(0x1c188b,2,6),(0x1c1578,2,7),(0x1c182e,2,8),(0x1c1935,2,9),(0x1c1661,2,10),(0x1c15a0,2,11),(0x1c13ca,2,12),(0xe0a69,3,3),(0x1c17d9,3,4),(0x1c185e,3,5),(0x1c17fb,3,6),(0x1c1851,3,7),(0x1c175f,3,8),(0x1c1804,3,9),(0x1c18a5,3,10),(0x1c14f5,3,11),(0x1c1619,3,12),(0x1023dc5f,3,32),(0x4f04af7c,3,35),(0xe092b,4,4),(0x1c1817,4,5),(0x1c1560,4,6),(0x1c1bdd,4,7),(0x1c116c,4,8),(0x1c18b6,4,9),(0x1c15f8,4,10),(0x1c1574,4,11),(0x1c1cb5,4,12),(0x3317d2ca,4,14),(0x7dfb54,4,17),(0x21b7a79a,4,54),(0xe0b2c,5,5),(0x1c173e,5,6),(0x1c1649,5,7),(0x1c17f0,5,8),(0x1c1688,5,9),(0x1c1743,5,10),(0x1c1803,5,11),(0x1c16e1,5,12),(0xe0b03,6,6),(0x1c1842,6,7),(0x1c1575,6,8),(0x1c170d,6,9),(0x1c1654,6,10),(0x1c179f,6,11),(0x1c1970,6,12),(0xe0ab1,7,7),(0x1c1afd,7,8),(0x1c14e7,7,9),(0x1c197f,7,10),(0x1c1844,7,11),(0x1c146a,7,12),(0x2962b44,7,14),(0xe090c,8,8),(0x1c187a,8,9),(0x1c165a,8,10),(0x1c1586,8,11),(0x1c1b13,8,12),(0xe0bcf,9,9),(0x1c1528,9,10),(0x1c18a9,9,11),(0x1c174f,9,12),(0xe0ccb,10,10),(0x1922ea47,10,11),(0x1c182d,10,12),(0x608bff8f,10,46),(0x50648a1f,10,48),(0xe0aaf,11,11),(0x1c16e8,11,12),(0x2dd642f7,11,14),(0x2210cea4,11,22),(0x3c59daa2,11,24),(0x4622fde,11,35),(0x2a221124,11,52),(0x9251b54,11,53),(0xa341da97,11,54),(0xe09ac,12,12),(0x272ceeb,12,44),(0x26ac4c58,12,46),(0x34c6d0a3,12,48),(0x11e4a635,12,50),(0x2233cdec,14,34),(0x1dbb79c2,14,36),(0x11a45b55,14,44),(0x9d800e,14,46),(0x34d8a5f,14,49),(0xba1f8b2,14,51),(0x3648d1d8,14,53),(0x1ce08d79,15,48),(0x5853c3d,17,35),(0x188c98b,17,55),(0xeeb748b,18,35),(0x24f5f43,18,55),(0x10c23f4,22,35),(0xc7b8c30,22,45),(0x32ef7a20,24,35),(0x3910814c,24,48),(0x16119859,24,50),(0x11a80347,24,53),(0xa3519dc,26,35),(0x13dbbd8a,28,55),(0x959ceb,29,55),(0x6201196,32,32),(0x8ef7a9b,32,34),(0x26503bee,32,48),(0x309e10c,32,49),(0x3597851f,34,35),(0x177699,34,38),(0x13e70aaf,34,44),(0x145f764c,34,45),(0x2af1ecab,34,50),(0x1a4f29fa,34,51),(0x2337c291,34,55),(0x50e40679,35,35),(0x1cdf1ddd,35,46),(0xa2da620a,35,48),(0x2b302d98,35,54),(0xe0c4ef,38,46),(0x103c3ae,38,49),(0xcb741,38,53),(0x7b7c96,40,52),(0xc5bb3a,40,55),(0xb7c49fa,44,54),(0x1f6434fb,44,55),(0x1e98b3a5,48,53),(0x1859a18a,48,54),(0x1276db57,52,54),(0x45e153de,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x8e48d3,![1,-2,-2,-4,1,2,0,-1,2,2,-2,-1,-1]),(0x107f7f,![9,-18,-20,-40,13,18,1,-15,17,21,-16,-10,-12]),(0x46bfb,![10,6,24,9,30,-14,1,-3,-16,-6,-40,23,35]),(0xd86cf,![20,-22,-7,40,2,-10,-7,33,-9,-40,38,7,18]),(0x169c16,![7,22,40,-3,-25,-11,-1,-6,0,-23,7,15,-22]),(0x3b89ef,![2,-24,0,7,40,-10,11,-30,37,-14,7,17,-28]),(0xe35fdf,![1,-1,-4,-4,1,1,2,-1,1,3,1,-3,-4]),(0x6a40d,![6,-12,-39,-37,8,10,24,-11,10,28,7,-29,-40]),(0x3ac91f5,![1,-2,-1,-1,4,0,-1,2,-1,1,-2,0,3])]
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
theorem conclusion : AffineWireTree.Solves t18839 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18839

namespace W113Vega13.C00.N18841
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18841
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18841.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x784eda1331fbb787d234,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020131020404]⟩,⟨2,0xaa67352d92f7a5708542,0x1001010100120,[.raw 2 0x1f777df 10 0x1340201310204020306]⟩,⟨2,0x617f25c98484b2624248,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013102]⟩,⟨2,0x51ef81761ed963d35dd0,0x110101010021,[.raw 2 0x35dddfd 8 0x131020404012f02]⟩,⟨2,0xe06601657014bc3e9646,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x815490dc531c5136f908,0x111201000011,[.raw 2 0x357dff5 10 0x1310209040130020404]⟩,⟨2,0x2e2abe31ac15fecb6246,0x110101011201,[.raw 2 0x35ddd7d 6 0x13602013402]⟩,⟨2,0x407d0b9414f0555de32,0x1001012001011,[.raw 2 0x1f77f75 21 0x1320237380a37372c02290a233020041d020d7811]⟩,⟨2,0x61cbae7255ba13cd4da,0x1101010200110,[.raw 2 0x1777fd7 14 0x134020b04013601350133022208]⟩,⟨2,0x9faf9bb75bd89e032134,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x26800b4fec9779fc640e,0x110101210100,[.raw 2 0x35ddddf 23 0x37380a37372c02290a233020041d020d78110132022204]⟩,⟨2,0x6e07acb8ca06651242b8,0x110102110100,[.raw 2 0x35df5df 21 0x37380a37372c02290a233020041d020d7811013202]⟩,⟨2,0x7b10bc1df579597e7d3a,0x1012010000111,[.raw 2 0x1df7fd5 8 0x138020133020b04]⟩,⟨2,0x2e725eee4fd265336312,0x1112010000111,[.raw 2 0x15f7fd5 8 0x138020b04013302]⟩,⟨2,0xdcfd40faabbc7acb0e,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13802012c020304]⟩,⟨2,0xb98816906bb8c3408,0x1102111100,[.raw 2 0x3f5f55f 25 0xa380f330532052e052c022104200218021114130135020b04]⟩,⟨2,0x82ad72257c0bef361fc,0x10101211001,[.raw 2 0x3dddd7d 14 0x136013501330222080134020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18841.length) := [(0x134a57d54a7f6412a1534,1,14),(0x13888df8b1969baab2a6,7,38),(0x438edd30bf6d724f97c60,11,13),(0x1f6a3c7f32490e808fdc8,11,17),(0x1cd59348aef0613eac2bc,11,26),(0x28c2f8983448eedc6d7e4,11,33),(0x236bbf55cc961ec18d22,11,38),(0x15c36b26bec5aa8c34488,12,26),(0x5fb9881a62da1385d944,13,24),(0x492719d9f68313fec50,13,40),(0x21a455c50ab9b8f889cd2,13,50),(0x3323a71ec57b2183b956c,14,34),(0xfdbfd73410cc6c3aa30a,14,49),(0x1283b5bbf701dc293a3c6,14,53),(0xc6c4d1c4a2aae63e80c2,15,45),(0x29871dd1f5a1f35793ddc,15,48),(0x7268bcba8ed80d3611b0,15,54),(0x661d3051e275fe908ed4,16,32),(0x3b42248e60263607a3c2,16,45),(0x7b997e0256873b4cec9a,16,50),(0xf05bd336044a70797f10,16,56),(0x5a4448c827f3deb32dc,17,26),(0x156084061911f3fb26fe2,17,44),(0x3ef679b0ba4192b5e94a,17,52),(0x2311f17a614ccaf396e8,18,26),(0x267641313b98d1a48efe,20,50),(0x176fd5e610efd80c0e24,20,55),(0x12e8294de18dcdd0c0934,21,35),(0xe3f07674f53bbdf5f09c,21,55),(0xae78ccab7b34169f4290,22,35),(0xefef1a974f4439ed2048,22,45),(0xadd9d1aee2519f734f2a,22,48),(0x1f32f61538c953f5e1944,24,35),(0xea4fe1c114774aa28c8,24,40),(0x4e936b27ee0a41aa5696,24,50),(0x160a342a3689bad605bf2,24,53),(0x75626fcaa7ffe41c4e6,24,55),(0x6a352e402179c0f3a854,25,55),(0x189fb5c59d7b5691c2bf8,26,35),(0x723855d2db50cba67bcc,26,55),(0x70c6faffae09eebe3204,29,29),(0x19dbfcc8fa9f13549748e,29,46),(0x8cc8231b642fa777747c,29,49),(0xe40b9e6c48557bc96ae4,29,51),(0x58d4fa208fc64f6360ee,30,56),(0x2c95e27e96232f010520,32,32),(0x2f6b7dda960a3eb37364c,32,45),(0x1af40c93e30b28e1ca650,32,49),(0x435bdf6b361e850c4cc0,33,33),(0x2ca46660a43d238ecd20,34,38),(0x2e912d37010f533c85412,34,46),(0x340ca92ccd151be9ba56,35,40),(0x4e89973dfdb6a44167a74,35,46),(0xafc6d73d5de329297d22,36,56),(0x267f315ed5d6bfbfcfb0,38,48),(0x107e4759c925c2d98e93,38,53),(0xe7294440680fbcf47d0,38,55),(0x1a00343266664cf48e01,39,46),(0x8a98f9de570811f7785,39,50),(0x1a18ad811da3a8402570,40,46),(0x1977a1921d3ff39fe781,40,50),(0x7829e54fac41fc3225f,40,51),(0xff9e6b094d2bb287035,44,52),(0x1854e1797a1d03e884819,45,53),(0x5972aa3f273bb63ba9ce0,45,56),(0x167206d44fea6427dff8d,46,49),(0xba6ad85c642521577ab,46,52),(0x1dfac241a94621b68eb46,47,47),(0x42a4f2aa41fbd20fb990d,47,48),(0x268ecafeb90d263e2d5e2,50,50),(0x1c3274f33c92853ba7d73,51,51),(0x113e8c6c8ee9387e00e98,52,52),(0x3f95f8b0780db4e6d3da2,53,54),(0xe96e76093fcc4fbe75d9,53,56)]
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
theorem conclusion : AffineWireTree.Solves t18841 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18841

namespace W113Vega13.C00.N18842
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18842
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18842.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x69e6a054ee,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013102]⟩,⟨2,0x1c81315bd50,0x1001010101120,[.raw 2 0x1f7775f 19 0x12f020538053705350a220421041d020d0f0f]⟩,⟨2,0xc603b2610a,0x1001210101100,[.raw 2 0x1f7775f 21 0x1300209040538053705350a220421041d020d0f0f]⟩,⟨2,0x12923ec9cfe,0x1001010100120,[.raw 2 0x1f777df 21 0x134020538053505310221041d021a020f14030f11]⟩,⟨2,0x2b388dd9e14,0x110101010021,[.raw 2 0x35dddfd 19 0x538053705350a220421041d020d0f0f012f02]⟩,⟨2,0x2649af50644,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x15e2e698302,0x111201000011,[.raw 2 0x357dff5 21 0x1310209040538053705350221021a0418020f0f0f]⟩,⟨2,0x2c28e61bd6,0x100102111100,[.raw 2 0x37df55f 13 0x1380136012f012c0209012b02]⟩,⟨2,0x20d169ac18,0x110201000011,[.raw 2 0x35fdff5 22 0x13102012a01290128012701261421141a461801af11]⟩,⟨2,0x8cecfb6cb0,0x110101210100,[.raw 2 0x35ddddf 27 0xf37052c0a230c20081d021a0215020f020e020d1e150132022204]⟩,⟨2,0x1f97b01efcc,0x1102111100,[.raw 2 0x3f5f55f 12 0x13601340133060135020b04]⟩,⟨2,0x1ad042d416,0x110101211000,[.raw 2 0x35ddd7f 10 0x138020a040134020004]⟩,⟨2,0x30b7908f116,0x1011012000111,[.raw 2 0x1d77fd5 10 0x1360134012b06013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18842.length) := [(0xcb6352c7034,3,22),(0x3569fefae4,3,38),(0x2187520c86ea,9,53),(0x27330797a46c,10,45),(0x1a94449f9b7c,10,46),(0x6147a7dd40,10,48),(0x5479a87b0e0,10,53),(0x195da58a301a,10,55),(0x963c8ecbb68,11,14),(0x164e326cf98,11,22),(0x137bb551eac,11,24),(0x32a56e25c60,11,26),(0x3e62b124462,11,52),(0x2c00b99ee8,13,40),(0x324da47e94,13,53),(0x77de95af2b2,13,54),(0x2242b50ecc6,13,55),(0x17d6e1221b8,14,15),(0x112e42cf848,14,26),(0xdf2d12c480,14,34),(0x277c9f3fbe,14,47),(0x8305ba84a60,14,48),(0xadadca55d22,14,52),(0x76820c8f3b8,14,53),(0x2a1612917c4,14,56),(0x24c0364b08,15,22),(0x2364c532b88,15,24),(0x29b62b089c,16,35),(0xd3cd40a9dc,17,26),(0x1b7b0d89f0a,17,52),(0x44adcd145cc,18,35),(0x8184d486b70,22,35),(0x2118121a8a6,22,45),(0x73d6dcaaf10,22,48),(0x1c76dd679ec,22,56),(0x24e6c0144a8,24,34),(0xf35e249b2f0,24,35),(0x11966f109a,24,40),(0x81c68864c50,24,48),(0x2fc534a7598,24,50),(0x470bd3db68e,24,53),(0x526ca7b179a,24,55),(0x5431414b4ee,24,56),(0x1f24bd98124,26,35),(0x20fdbb45378,29,29),(0x29ec4a9bebe,29,44),(0x223e0d0da8,29,53),(0xf00ea1c490,29,54),(0xa391b9d75c,29,55),(0x5759aa1bac,31,35),(0x3692475c068,32,32),(0x1573738edd8,32,33),(0x546fb18a320,32,34),(0x19699d458c4,32,47),(0xa712fd66a96,32,48),(0x79ba90a5a22,32,49),(0x2117044646,32,52),(0x5bd387fe36,32,56),(0x3e62b124462,34,54),(0x9e0c7e1e950,35,46),(0x5a29776c228,35,47),(0x7569c6b0392,35,50),(0x44b3a1d8d99,46,52),(0x1f315892231,48,52),(0x63e4fa6afca,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x128c6f1e9c,![7,7,30,3,-9,-22,-4,14,5,-40,10,-4,14])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18842 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18842

namespace W113Vega13.C00.N18844
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18844
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18844.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x330155d4f8e8f2abfc,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020131020404]⟩,⟨2,0xb89765aeb8b8697d3e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013102]⟩,⟨2,0x3309ef30ad5745ce14,0x1001010111120,[.raw 2 0x1f7755f 19 0x536052f02210220021a0218020d0a0f013102]⟩,⟨2,0x6ca144b038a94d1dd6,0x1001010100120,[.raw 2 0x1f777df 10 0x1340201310204020306]⟩,⟨2,0x699a6979d1e1f756,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0x1f6c14b039cd7ae47a,0x110012000111,[.raw 2 0x35f7fd5 25 0x12d020f370a360f3519330a32041d021804120811020f2d15]⟩,⟨2,0x3d389be89a8b2d05a6,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0xeab7e177383370bb0a,0x110101010021,[.raw 2 0x35dddfd 8 0x131020404012f02]⟩,⟨2,0x144c3b2897574e8cde,0x111201000011,[.raw 2 0x357dff5 10 0x1310209040130020404]⟩,⟨2,0x4acc10471c153ca34,0x1001102111000,[.raw 2 0x1f5f57f 25 0xf370a360f3519330a32041d021804120811020f2d15012d02]⟩,⟨2,0x9782dae07fc6979e12,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x197fede1ae477f4e7e,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110136020004]⟩,⟨2,0x76c68ff24473d5a3ec,0x1010012000111,[.raw 2 0x1df7fd5 10 0x1350202040133020b04]⟩,⟨2,0x1e4d8c559b66e2843a,0x1010100211100,[.raw 2 0x1ddfd5f 33 0x1370237364b33283232315a2e412d0f2c02283223061f021c101902b60b01aa1b]⟩,⟨2,0x5bee432e08b4b96044,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18844.length) := [(0x5c988f0d14ac8bda538,0,13),(0xa1f04d18c6d1801e8,0,33),(0x376a6cd6acbc1350bfc,3,15),(0x808e12bf117c653204,3,22),(0x3691b33432b75d7624,3,24),(0xe1bf15f7c769e3b22,3,40),(0x35788e28e9a0cac79c,4,14),(0x4ce7e35646fdd1fc4e8,9,35),(0x636c15e06427248b630,9,54),(0x11172274e421e189d68,11,14),(0x2a45747f65000a054ec,11,24),(0x22398a186c64c73f700,11,26),(0x109b6fb8efaa2a3a564,11,33),(0x8419ef8f617ae08d70,11,46),(0x289dbcad30e809d7684,11,55),(0xbfd86f06f58c4e1f8,13,14),(0x5ee26bdd8ce2a280e,13,40),(0x111cc50c3632639fb80,13,50),(0xb2cde7883d7da99738,14,15),(0x45e8b6d90bde78eca,14,40),(0x2851ca14804394a6922,14,45),(0x21ee08ca108d6d9223c,14,48),(0x7144ca7f69feec6414,14,50),(0x315ad1e022b8118740e,14,54),(0xef4a940a002c8a184,15,33),(0x678d2bda55cdf29504,15,45),(0xc97ab6aa4d542fb704,17,35),(0x8f6c536d088a3cf700,18,24),(0x4a8261a7e18c21d7d0,18,29),(0xff1dbf97af147d644,18,32),(0x2f824ed4ca5c74fdf3c,18,35),(0x29eedadaea61350626c,22,35),(0x2150d1aa6e91c13ccee,22,45),(0x218f7ed12520d24c270,22,48),(0x7f1c31476e1d20cff2,22,50),(0x2dc90e2c7fc9847c2,22,53),(0x290e01849faaee97acc,24,35),(0x24b23a79abade1a25c,24,40),(0x1a7514da3e118184202,24,48),(0x53e686d09e586e2e58,24,49),(0xa7ec7f121aa808c3fa,24,53),(0x3349d414d9b8ab2e29a,24,54),(0x17845328354b6cf9868,24,55),(0x327cb503edac0225a,26,40),(0x5338f4f6670fa74822,26,48),(0x33075e2772e0cc2884,26,55),(0x54830c48ab4d3fda20,28,35),(0x9f602fce21d17cd7a0,29,29),(0x59cce11950b2e9b240,29,32),(0x6d6097c9352320d48,29,40),(0x7c66c4859bad17c1fc,32,32),(0x1547e49d21ab08eccf8,32,34),(0xc201b1b97bfe0e2a,32,44),(0x612c586350fc3338bc,32,46),(0x22c2ed90383e46233fa,32,49),(0x3b979a83c2fed380e,33,40),(0xe81fadb47b810b0452,33,48),(0x1ea021c1bf0f54e99b6,35,46),(0x430ec61f0b09e9455da,35,54),(0x3e7054a3e668e6050,40,45),(0x134c6414d711ceda36,44,55),(0x3ccfa84c3cbace5b817,45,48),(0x3b5e78d2f737cbe3884,45,55),(0xb7f616d68050ef41b7,46,49),(0x618f84401803e767d0,46,54),(0xa5f1dcd1448acc9bf5,46,55),(0x3b45a912ef85dae06cd,48,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x73b5df9cc5a3b8b6a4,![0,0,1,-4,1,-4,1,0,3,0,1,1,0]),(0x876f8137831827932c,![0,0,4,3,-1,0,2,-2,0,-1,-2,2,-2]),(0xae1e34977480120a38,![1,1,0,1,3,-1,0,-2,-1,0,-2,0,4])]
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
theorem conclusion : AffineWireTree.Solves t18844 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18844

namespace W113Vega13.C00.N18845
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18845
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18845.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x767c8,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020131020404]⟩,⟨2,37564,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x7e81d,0x111021000011,[.raw 2 0x357dff5 10 0x137020a040130020404]⟩,⟨2,0x27b31,0x1001210101100,[.raw 2 0x1f7775f 10 0x1300209040131020404]⟩,⟨2,0x355e0,0x110101010021,[.raw 2 0x35dddfd 8 0x131020404012f02]⟩,⟨2,0x1adea,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1300204040137020a04]⟩,⟨2,3450,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013102]⟩,⟨2,71732,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12d020c04013302]⟩,⟨2,0x352cb,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,90374,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012d020c04]⟩,⟨2,0x1e85a,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110136020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18845.length) := [(0x274a66,0,3),(0x1027aa,0,13),(0x215ac0,0,24),(0x1b9f68,0,29),(0x5bb58,0,33),(0x21a8fe,2,2),(26340,2,17),(68640,2,32),(0xc3e2e,2,33),(0x4b5cc6,2,34),(0x536457,2,49),(0x1e60c2,3,11),(0x8cafa,3,14),(0x352be,3,15),(0x3165a,3,28),(0x649ec,3,32),(0xaa1cc,9,17),(0x6c624,9,32),(0x505a1e,9,35),(0x2902bb,9,44),(0x4bd4fd,9,51),(0x1bbc64,9,53),(0x450e84,9,54),(0x1ae18b,9,55),(0xb67ce,10,15),(0x281793,10,48),(0x29b170,10,53),(0x17a606,11,14),(0x54592,11,32),(0x10eb04,12,24),(7890,12,29),(0x10cc32,12,33),(6846,13,18),(0x3c39e,14,14),(24822,14,32),(0x98977,14,49),(0x9303a,14,53),(13170,14,55),(69098,15,22),(0x448fa,15,33),(7890,17,35),(0x10ad60,18,35),(17886,22,24),(0x2bf4c6,22,35),(0x1f83da,22,48),(0x856b0,22,55),(0x689e6,24,24),(0x66bba,24,29),(0x2c6be,24,33),(0x298c04,24,34),(0x98977,24,48),(0x122339,24,53),(0x2c3ea,29,29),(64578,29,33),(0x98977,29,49),(0x12d1e4,29,53),(0x4a00c,32,32),(0x2a2c9,32,46),(0x6fbb2,32,48),(0xb36b9,32,49),(0x5b3e7,32,55),(25336,33,33),(0x157c78,33,34)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x61c42,![1,1,2,4,-1,0,0,0,-1,-2,0,0,0])]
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
theorem conclusion : AffineWireTree.Solves t18845 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18845

namespace W113Vega13.C00.N18848
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18848.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x776696784b819a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020131020404]⟩,⟨2,0x54cf9d69e779fa,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xdc2c859182c66,0x110201000011,[.raw 2 0x35fdff5 22 0x13102012a01290128012701261421141a461801af11]⟩,⟨2,0x246af0c2199974,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1bb643e7c3460,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x4aa1f80a64745e,0x1000120101100,[.raw 2 0x1fdf75f 10 0x1300201340132012b06]⟩,⟨2,0xe9ffc46d69902,0x1000210111100,[.raw 2 0x1ff755f 10 0x1300204040131020904]⟩,⟨2,0x1c44d51aac1548,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013102]⟩,⟨2,0x2bfe41d4be452e,0x120100111100,[.raw 2 0x37df55f 8 0x132020304012b02]⟩,⟨2,0x240c50f08bc234,0x110101010021,[.raw 2 0x35dddfd 8 0x131020404012f02]⟩,⟨2,0x3a2758176109a,0x111021010011,[.raw 2 0x357ddf5 10 0x1340132012b06013002]⟩,⟨2,0x110ba0aecc00dc,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13302012c020304]⟩,⟨2,0xceaa589261fca,0x1011010001211,[.raw 2 0x1d77f75 8 0x133020304012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18848.length) := [(0x3084e21219fa24,3,22),(0x2045638d5e32a0,3,25),(0x5d60c0e504790,3,26),(0x119e3c45607e248,3,32),(0x2891b07d1dade6c,3,35),(0x2e91d769877813a,3,45),(0x1236d050f272d7e,3,52),(0x3421f4744da1250,11,12),(0x1e812c1989ab7c,11,13),(0x12aded1a61fb44,11,18),(0x109e6795836ddec,11,26),(0x6a744ce0a8954c,12,18),(0x1975553826ccac8,12,52),(0x18f6b7789743df6,13,51),(0x2691eafeb4007c,13,52),(0xc5ea6c7a0ee574,14,35),(0xe1308fd100dd54,14,48),(0xc466c7ce71b7d8,14,49),(0x55a48efab49b2c,15,52),(0x2633f279c26576,16,48),(0x124735a2b13b00,16,52),(0x2dc79e0d4b0b0,17,25),(0x518bc10ea7679e,17,44),(0x710505a706dd26,17,47),(0x46fa9da2efd54,17,48),(0x2b8ba80e93503c,18,26),(0xe2153043d0a14,18,47),(0x99dee47c30d5c,20,48),(0x60ba44b33a47c,21,48),(0x1ba53b3f19ce6b8,22,35),(0x2466a7db7a48fac,22,48),(0x3baf92cf79e184,22,52),(0x9a65ef74d5b138,24,29),(0xe3bad6cf95dae0,24,34),(0x29ece798eb67598,24,35),(0x476810946921c,24,40),(0x28e41d80b054be0,24,48),(0x4dbc97348e5096,24,49),(0x5b6d1a0e33648,26,26),(0xce8b235d1ca338,26,35),(0x22f24fe8b45dbe,26,51),(0x2d62e47fc91f8c,28,46),(0xcaee7451a71aa,28,49),(0x119502e0a10134,29,29),(0x5b84e92a4266,29,40),(0x6b535cb3c203f2,29,46),(0x26a59bb8522c8e,29,50),(0x2b65bbf0a8ceb4,32,34),(0x2b45166c2cd6190,32,35),(0x5d9dbb1bc95410,32,46),(0x15baa2a1613c9cc,32,48),(0x145ab2d2bb2ec70,32,49),(0xe43ea03b6b1d3c,32,50),(0x45f241ecf1e4bc,33,33),(0xee3da547559e66,33,48),(0x3121ca65cde2ae,33,50),(0x1a9d3d05fb0a,34,40),(0x863eda9ceb0c80,34,45),(0x21289b45a8f826e,34,51),(0x493ffa0ac6b65e,35,47),(0x1b016ba8f5a924c,35,51),(0x2900fdfaa5fd30a,35,52),(0x4e3efb11a768e,38,43),(0x1235a9bd1092ae,38,52),(0x70a0c83a965a5,39,48),(0xe7823db6152,40,40),(0x3112a5d2840ad,40,43),(0x214c316ed29cb,40,50),(0x1b1e33adc6736,40,52),(0x70ed9862f46f51,43,46),(0x1420a934db1fea8,45,51),(0x469949a863aac5,46,46),(0x126f2e37b98d716,46,47),(0x1b05099460d6803,46,49),(0xa282ef7ac3b6f,48,48),(0x188262946ffaa1d,48,51),(0x101e69e9d9909ec,49,51),(0x4dffdbfeec4956,51,52)]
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
theorem conclusion : AffineWireTree.Solves t18848 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18848

namespace W113Vega13.C00.N18849
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18849
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18849.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x46dc3,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020131020404]⟩,⟨2,5225,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x21263,0x1000210111100,[.raw 2 0x1ff755f 10 0x1300204040131020904]⟩,⟨2,30068,0x110201000011,[.raw 2 0x35fdff5 22 0x13102012a01290128012701261421141a461801af11]⟩,⟨2,0x198d0,0x110201001011,[.raw 2 0x35fdf75 25 0x131020304053419330530052e1e2c0129021d1a18040d4113]⟩,⟨2,3255,0x111201000011,[.raw 2 0x357dff5 10 0x1310209040130020404]⟩,⟨2,26034,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020132020304]⟩,⟨2,14525,0x110101010021,[.raw 2 0x35dddfd 8 0x131020404012f02]⟩,⟨2,0x2f9a8,0x120100111100,[.raw 2 0x37df55f 8 0x132020304012b02]⟩,⟨2,1696,0x120100110100,[.raw 2 0x37df5df 8 0x13202012b020304]⟩,⟨2,37872,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13302012c020304]⟩,⟨2,18056,0x1011010001211,[.raw 2 0x1d77f75 8 0x133020304012c02]⟩,⟨2,0x21988,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18849.length) := [(6942,0,0),(12512,0,1),(11995,0,2),(12355,0,3),(11056,0,4),(11824,0,5),(12384,0,6),(13295,0,7),(11818,0,8),(12461,0,9),(12322,0,10),(12116,0,11),(13336,0,12),(97799,0,49),(6112,1,1),(11853,1,2),(12273,1,3),(11928,1,4),(12336,1,5),(12680,1,6),(12221,1,7),(12374,1,8),(12937,1,9),(12028,1,10),(12410,1,11),(12676,1,12),(6033,2,2),(12266,2,3),(12906,2,4),(12714,2,5),(12190,2,6),(11729,2,7),(12747,2,8),(12583,2,9),(12406,2,10),(12477,2,11),(11852,2,12),(0x204675,2,35),(0x2bd2b7,2,49),(6172,3,3),(12338,3,4),(12343,3,5),(12357,3,6),(12361,3,7),(12341,3,8),(12349,3,9),(12325,3,10),(12324,3,11),(12346,3,12),(0x9c140,3,15),(4142,3,16),(0xa9f7f,3,26),(0x430d6,3,32),(0x914998,3,35),(0x458d4,3,44),(0x39eac3,3,45),(0x6a27a,3,47),(0x2345b4,3,48),(0x1749d6,3,52),(6619,4,4),(12785,4,5),(12426,4,6),(11584,4,7),(12776,4,8),(12261,4,9),(12357,4,10),(12536,4,11),(11208,4,12),(6328,5,5),(12135,5,6),(11637,5,7),(12652,5,8),(12010,5,9),(12432,5,10),(12277,5,11),(11579,5,12),(6211,6,6),(12317,6,7),(12106,6,8),(12445,6,9),(11843,6,10),(12356,6,11),(13164,6,12),(7164,7,7),(11593,7,8),(12459,7,9),(12769,7,10),(12286,7,11),(13332,7,12),(0xf3709,7,24),(6326,8,8),(11983,8,9),(12412,8,10),(12248,8,11),(11526,8,12),(5926,9,9),(12158,9,10),(12293,9,11),(12833,9,12),(6535,10,10),(12174,10,11),(11481,10,12),(6207,11,11),(12502,11,12),(0x1b451,11,13),(59293,11,14),(86896,11,20),(2547,11,21),(0x797b9,11,24),(0x101677,11,26),(0x37c90,11,27),(0x56310,11,29),(0x42d94,11,33),(0x9356c,11,43),(53495,11,47),(0x1d82a,11,51),(7253,12,12),(0xfa3e4,12,48),(0x3b5a8,13,51),(35749,14,45),(15804,14,46),(0x499f1,14,48),(31924,14,49),(75797,17,25),(43123,17,46),(70811,18,47),(0x2886c,22,48),(0x15bbfb,24,35),(1800,24,40),(36958,24,47),(0x83328,24,48),(0x8274d,24,49),(0x2f94e,25,51),(0x1a99d,25,52),(74527,26,35),(0x60ed0,26,48),(0xbb11d,32,48),(0x2270a2,35,35),(0x85f5c,35,44),(0x15e105,35,45),(0xe6a14,35,46),(79934,35,47),(0x9ff9e,35,48),(0xa0224,35,50),(9882,38,46),(27709,38,48),(11737,40,47),(3636,40,50),(0xe42a3,43,46),(0x1a846,44,44),(0xc1597,44,50),(0x7493f,45,45),(0x3cf24,45,47),(0x19dd1f,45,49),(0x49aae,45,51),(0x9d747,45,52),(0x5367e,46,47),(0x3b86b,46,52),(0x72b5a,47,48),(0x30e02,48,48),(0x155448,48,51),(0x55f56,49,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(58,![40,4,17,0,21,-5,-20,-23,-5,-33,-4,6,31]),(468,![9,-20,-4,0,22,1,-32,31,1,-15,40,-4,-29]),(1179,![13,5,5,0,-8,20,-9,-36,20,-2,-8,-21,-40]),(533,![31,5,-8,0,-40,-5,-2,13,-5,3,10,-9,4]),(707,![12,18,16,0,27,-10,-22,-1,-10,-40,9,0,13]),(1196,![30,6,-15,0,-20,-19,9,36,-19,7,-8,0,40]),(164,![9,-31,-39,0,40,10,-33,12,10,19,12,0,9])]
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
theorem conclusion : AffineWireTree.Solves t18849 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18849

namespace W113Vega13.C00.N18851
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18851.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xef2d70ac3b0e141e4,0x1000200111100,[.raw 2 0x1fff55f 10 0x1340201310209020706]⟩,⟨2,0x6461ddeec94dff6cb2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,0x3037860c7c11d184b8,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x36c519f561e1c5e448,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020131020404]⟩,⟨2,0x1fea73f0b6bd72c62,0x2100100111100,[.raw 2 0x37df55f 8 0x134020b04012b02]⟩,⟨2,0x94ea816c576e8204a,0x111211000011,[.raw 2 0x3575ff5 10 0x1310209020706013402]⟩,⟨2,0xd2a0da52049899650,0x1001210110100,[.raw 2 0x1f775df 19 0x5320530021d02190418020e0a0d0131020304]⟩,⟨2,0xf85a996d9f119894e,0x120100110100,[.raw 2 0x37df5df 8 0x13202012b020304]⟩,⟨2,0x5f519794e93d06aa0,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x1aa874b0d034a10904,0x1011012000011,[.raw 2 0x1d77ff5 21 0x12b0205340f33052e0a2d02210220021804111911]⟩,⟨2,0xf207906392f600ce0,0x110101010021,[.raw 2 0x35dddfd 8 0x131020404012f02]⟩,⟨2,0x8ad1953435700fb92,0x110100210100,[.raw 2 0x35dfddf 27 0x132020533053105300a2f052e0f2b0a23021f041904121e031917]⟩,⟨2,0x227c64cf0a5f72c040,0x110201000011,[.raw 2 0x35fdff5 22 0x13102012a01290128012701261421141a461801af11]⟩,⟨2,0x62d991581497de7f2,0x111011200011,[.raw 2 0x3575ff5 24 0x19314b2e032802270196230a1f0a1e141d140d7d13013402]⟩,⟨2,0x1e912b5b20ba6de32,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020134020904]⟩,⟨2,0x39a303f84ec32ad2ae,0x110101210000,[.raw 2 0x35dddff 27 0x1330132012b0605310530052f052e041a02160212020e0a031413]⟩,⟨2,0xd6fdb4534cee2d722,0x1011012000111,[.raw 2 0x1d77fd5 19 0x534052e0f2b022102200218040e0f0f013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18851.length) := [(0x289ded7a81d89180ec,3,26),(0x1ec449c474af112be,3,40),(0x58c58e02835a98fc6,4,40),(0x19a638848cac995858,13,13),(0x10b3a60a15a7266840,13,16),(0x3f8718e4704d88d98,13,40),(0x1725ec36e65eda94a,13,51),(0x1e278635381942181c,14,14),(0x164ab3a6303e1e748,14,16),(0x119c5d09209fea4f06,14,45),(0x3fa3a2c72644466aba,14,47),(0x7761f9c80486f3f86,14,48),(0xb06e813214c1a0548,14,49),(0x5337b83f8137515186,14,51),(0x8996cd851c9bb2d06,15,45),(0x8ae8db14ce5a8b286,15,50),(0x7b112711d2bc44af8,16,26),(0x74be44b0227e50938,16,35),(0x1ba300034f0525e598,16,45),(0x5222912c9b5ac81086,17,52),(0x5af8cf3e5a50ed7964,18,35),(0x29ad848d06993086d4,20,24),(0x433cf329573965bb16,20,46),(0x30cfabd366c52dc034,21,46),(0x150b73ec93cb3b6d40,22,26),(0x183c6140efe45d26ac,22,31),(0x1cae0fec43f98f7466,22,45),(0x97d8460005e70b56c8,22,48),(0x13ef0c58ae1727b672,23,46),(0x262ae69e4911f63210,24,29),(0x603a42d62842f460,24,30),(0x4349314c9468b8c52,24,40),(0x140a8135ed78b6e,24,41),(0x116f2ed77d83059ad80,24,48),(0x5023afd5c2bb5df652,24,49),(0x334b09187915a5cb2e,24,50),(0x1135feee9d3d762da70,24,51),(0x17042bc6852762f3b8,26,26),(0x3b218e701619632c4,26,34),(0xf3f76fec77bc4d8c4a,26,51),(0xed83d74fec36fffbc,27,46),(0x2f4de6d0a9223e04a4,28,46),(0x49bac33268189eb7d4,29,29),(0x77aa7143ba58d8d3c8,29,46),(0x3c663a14c5c0d213c,29,48),(0xf6d079f76c83e395c6,29,51),(0x1517f588329b294e4c,31,32),(0x184cad0613a8b6daa4,31,45),(0x16f4edc3f9d3320d0e,31,50),(0x562a5b36354b90780,32,32),(0x3fbe6cccc82946800,32,38),(0x6df4c8e691638cbbe,32,39),(0x61a644fe62b71f772,32,40),(0x15896b67eb94201dfee,32,49),(0xc4e992bfabd2edbdc,32,50),(0x8747c5ea0e3cf3fd94,32,51),(0x6d2fd537eb020d225c,33,48),(0xc772d1406e1addd266,33,49),(0x161d0b70536470c914,33,52),(0xb680be06f49584b80,35,39),(0x4f638fdfa902eeca0,35,40),(0x3960a82c6d695b302,38,43),(0x269515e335c255990,39,43),(0x269515e335c255990,40,43),(0x3b8095b2db98a6c75,40,45),(0x3ae3b7463027715a7,42,45),(0x4af366ea295b8fc1e,42,46),(0xc4253455dc9b1f80b,42,52),(0x18ef2a940ec401aac9,43,43),(0x56bf5a558981668a52,50,50)]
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
theorem conclusion : AffineWireTree.Solves t18851 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18851

namespace W113Vega13.C00.N18853
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18853
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18853.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x118d6c4b4b12,0x110201000011,[.raw 2 0x35fdff5 22 0x13102012a01290128012701261421141a461801af11]⟩,⟨2,0x1440ead16e78,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020131020404]⟩,⟨2,0xada03400072,0x111021000011,[.raw 2 0x357dff5 8 0x134020130020404]⟩,⟨2,0x37de21b7728,0x1000210101100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x4bbbe5c7b4,0x1000120101100,[.raw 2 0x1fdf75f 8 0x130020134020404]⟩,⟨2,0x9d3657bfcda,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x23371e3648c,0x120100111100,[.raw 2 0x37df55f 8 0x132020304012b02]⟩,⟨2,0x5f32a0ae61e,0x110101010021,[.raw 2 0x35dddfd 8 0x131020404012f02]⟩,⟨2,0xaead4ab81a,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0x89a24fc103c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130020404013402]⟩,⟨2,0x347144b46a6,0x110101211000,[.raw 2 0x35ddd7f 10 0x133020a04012e020c04]⟩,⟨2,0xcddeab2c9a,0x1011010200111,[.raw 2 0x1d77fd5 19 0x1e32052e1e2b012a0a1a0c160a0c3c0f013302]⟩,⟨2,0x8bf45349536,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18853.length) := [(0x3c52faa8c490,0,13),(0x2556f3912b24,3,15),(0x2650122d5fe0,3,22),(0x26e8402f6030,3,26),(0x94704e49720,3,31),(0xd122cd3cea8,3,32),(0xdbcd4fda612,3,47),(0x5c9ab11a22c,9,17),(0x1a664251a,9,39),(0x1745dc50acb78,9,51),(0x3b64fadf021a,11,53),(0xafd1d903e70,12,33),(0x13ea167f6c0,13,13),(0x15caed31fb3c,13,53),(0x5c6672595d4,14,14),(0x1082da31a6a6,14,43),(0x1cebd72b9a,14,45),(0x26fc16a6ba42,14,47),(0xd9a5bcd6dbc,14,48),(0x324585b0792e,14,49),(0x11a6e459c0d0,15,45),(0x5c5e56059fe,16,53),(0xedafab2970,17,29),(0x15ac92569fc,17,32),(0x2bf168ae72a4,17,35),(0x34cc84a34,18,29),(0x593f2fa6017c,22,35),(0x1d9d04b08dd0,22,45),(0x1c0ccb5372,22,47),(0x4fe1694c3d04,22,48),(0xcdb37aed9f8,22,51),(0x643afb4d46e,22,52),(0x1c0ccb5372,23,50),(0xcd0cf646024,24,24),(0x547a6dd2,24,40),(0x316b19069586,24,43),(0x327a45709882,24,48),(0x13b25876b3c6,24,49),(0x30723d372866,24,50),(0x107fd5cc6b8,25,50),(0x32c41c68fe4,26,26),(0x114d8ef6d4c4,26,34),(0x16f3b70ec86c,26,53),(0x8af78fa235c,28,35),(0x308dcc2e47c8,29,43),(0x51707c53104,29,44),(0xd4e41f28ee6,29,48),(0xa8a16fea1b4,29,50),(0x132118eed42c,31,35),(0x380cd797930,32,32),(0x5f72ebab01e,32,47),(0x39a7ec006ef0,32,48),(0x8a8d1d80392,32,49),(0x1b7d4914d89a,32,51),(0xcf546375d50,33,35),(0x2218308040c,33,48),(0x3d377c0867fe,33,49),(0x1f5e0a46dc00,33,50),(0x116ffe277304,33,53),(0x1f6da3870d86,35,46),(0x6b819bad056,35,47),(0xa043ddd0338,36,50),(0xe669496f0b,38,43),(0x69fe7d0181,38,52),(0x2ce145525,40,43),(0x95e9cb22de,40,52),(0x2a316a90ce71,43,43),(0x850426c6fb1,43,49),(0x5462d5219ce2,43,50),(0x1c312ad3b478,45,45),(0x1e6e084d315b,45,53),(0x1d12924748a9,46,47),(0x3f9069a3198c,46,49),(0x44c50a71561a,48,53),(0x2d0b83f50fda,50,50),(0x23cdd797ce3,52,52)]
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
theorem conclusion : AffineWireTree.Solves t18853 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18853

namespace W113Vega13.C00.N18854
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t18854
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18854.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x59ccf64,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020131020404]⟩,⟨2,0x1bdcf88,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x156edbc,0x111021000011,[.raw 2 0x357dff5 8 0x134020130020404]⟩,⟨2,0x168f822,0x120100111100,[.raw 2 0x37df55f 8 0x132020304012b02]⟩,⟨2,0x3e344b4,0x110201000011,[.raw 2 0x35fdff5 22 0x13102012a01290128012701261421141a461801af11]⟩,⟨2,0x957816,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x561224,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013102]⟩,⟨2,0x31e9d7c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130020404013402]⟩,⟨2,0x990568,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013002]⟩,⟨2,0x12f95dc,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110135020c04]⟩,⟨2,0x214f00,0x110101210100,[.raw 2 0x35ddddf 26 0x3c323c2c232b012901260a2118200a150191110135020c020306]⟩,⟨2,0x13791d8,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013302]⟩,⟨2,0x3fd474,0x100102111000,[.raw 2 0x37df57f 8 0x13302012b020204]⟩,⟨2,0x3ec268,0x100101211000,[.raw 2 0x37ddd7f 19 0x133021e32052e1e2b012a0a1a0c160a0c3c0f]⟩,⟨2,0x5fca08,0x110101211000,[.raw 2 0x35ddd7f 10 0x133020a04012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t18854.length) := [(0x5fa3610,0,13),(0xf7bb6f0,2,47),(0x6125bd20,2,49),(0x3adf590,3,13),(0x7801b80,3,14),(0x1a453700,3,15),(0x4698440,3,22),(0x124356e0,3,26),(0x104f98bc,3,32),(0x640618,3,38),(0x2f292370,3,45),(0x918e5a8,9,17),(0x43bfc578,9,51),(0x16be3e24,9,53),(0xbeb27f0,12,13),(0x1b06c938,12,24),(0x69da6b0,12,26),(0x15fba198,12,33),(0x12c9690,13,14),(0x53463a4,13,50),(0x2075dd0,14,14),(0x12933a8,14,16),(0x52574ca,14,43),(0x2fac9fc,14,45),(0x1619e4,14,47),(0x8e75240,14,48),(0x730852,15,43),(0x10060da0,17,35),(0x11c3f9b8,22,35),(0x39d891c,22,45),(0x11c0d7d8,22,48),(0x4b98710,22,53),(0x4896760,24,24),(0x36f840,24,29),(0xa1620c4,24,43),(0x8dedafc,24,48),(0xea78d1c,24,50),(0x570399c,24,51),(0x28593d0,24,53),(0x3cf8ac,25,50),(0x54a6dac,29,43),(0xcc68c,29,44),(0x18f57cc,29,48),(0x1c83948,29,49),(0x2d17dec,32,32),(0x1d1762,32,45),(0x105a60b2,32,48),(0x87811a,32,49),(0x2d31a10,32,52),(0x2180b62,32,53),(0x1706a10,33,35),(0x104c1fc,33,48),(0x53abcf4,33,49),(0x5876658,33,50),(0x3a3180,38,43),(0x3107e14,43,43),(0x404b6e1,43,48),(0xab03cdb,43,50),(0x102198c2,43,52),(0x5aed580,44,50),(0x102198c2,45,50),(0x957c142,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t18854 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N18854

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve18854 : AffineWireTree.Solves t18854 goal := N18854.conclusion
theorem solve18853 : AffineWireTree.Solves t18853 goal := N18853.conclusion
theorem solve18852 : AffineWireTree.Solves t18852 goal := AffineWireTree.combine t18852 l18852 goal solve18853 solve18854
theorem solve18851 : AffineWireTree.Solves t18851 goal := N18851.conclusion
theorem solve18850 : AffineWireTree.Solves t18850 goal := AffineWireTree.combine t18850 l18850 goal solve18851 solve18852
theorem solve18849 : AffineWireTree.Solves t18849 goal := N18849.conclusion
theorem solve18848 : AffineWireTree.Solves t18848 goal := N18848.conclusion
theorem solve18847 : AffineWireTree.Solves t18847 goal := AffineWireTree.combine t18847 l18847 goal solve18848 solve18849
theorem solve18846 : AffineWireTree.Solves t18846 goal := AffineWireTree.combine t18846 l18846 goal solve18847 solve18850
theorem solve18845 : AffineWireTree.Solves t18845 goal := N18845.conclusion
theorem solve18844 : AffineWireTree.Solves t18844 goal := N18844.conclusion
theorem solve18843 : AffineWireTree.Solves t18843 goal := AffineWireTree.combine t18843 l18843 goal solve18844 solve18845
theorem solve18842 : AffineWireTree.Solves t18842 goal := N18842.conclusion
theorem solve18841 : AffineWireTree.Solves t18841 goal := N18841.conclusion
theorem solve18840 : AffineWireTree.Solves t18840 goal := AffineWireTree.combine t18840 l18840 goal solve18841 solve18842
theorem solve18839 : AffineWireTree.Solves t18839 goal := N18839.conclusion
theorem solve18838 : AffineWireTree.Solves t18838 goal := AffineWireTree.combine t18838 l18838 goal solve18839 solve18840
theorem solve18837 : AffineWireTree.Solves t18837 goal := AffineWireTree.combine t18837 l18837 goal solve18838 solve18843
theorem solve18836 : AffineWireTree.Solves t18836 goal := N18836.conclusion
theorem solve18835 : AffineWireTree.Solves t18835 goal := N18835.conclusion
theorem solve18834 : AffineWireTree.Solves t18834 goal := N18834.conclusion
theorem solve18833 : AffineWireTree.Solves t18833 goal := AffineWireTree.combine t18833 l18833 goal solve18834 solve18835
theorem solve18832 : AffineWireTree.Solves t18832 goal := AffineWireTree.combine t18832 l18832 goal solve18833 solve18836
theorem solve18831 : AffineWireTree.Solves t18831 goal := N18831.conclusion
theorem solve18830 : AffineWireTree.Solves t18830 goal := AffineWireTree.combine t18830 l18830 goal solve18831 solve18832
theorem solve18829 : AffineWireTree.Solves t18829 goal := N18829.conclusion
theorem solve18828 : AffineWireTree.Solves t18828 goal := N18828.conclusion
theorem solve18827 : AffineWireTree.Solves t18827 goal := AffineWireTree.combine t18827 l18827 goal solve18828 solve18829
theorem solve18826 : AffineWireTree.Solves t18826 goal := N18826.conclusion
theorem solve18825 : AffineWireTree.Solves t18825 goal := AffineWireTree.combine t18825 l18825 goal solve18826 solve18827
theorem solve18824 : AffineWireTree.Solves t18824 goal := AffineWireTree.combine t18824 l18824 goal solve18825 solve18830
theorem solve18823 : AffineWireTree.Solves t18823 goal := AffineWireTree.combine t18823 l18823 goal solve18824 solve18837
theorem solve18822 : AffineWireTree.Solves t18822 goal := N18822.conclusion
theorem solve18821 : AffineWireTree.Solves t18821 goal := N18821.conclusion
theorem solve18820 : AffineWireTree.Solves t18820 goal := AffineWireTree.combine t18820 l18820 goal solve18821 solve18822
theorem solve18819 : AffineWireTree.Solves t18819 goal := N18819.conclusion
theorem solve18818 : AffineWireTree.Solves t18818 goal := AffineWireTree.combine t18818 l18818 goal solve18819 solve18820
theorem solve18817 : AffineWireTree.Solves t18817 goal := N18817.conclusion
theorem solve18816 : AffineWireTree.Solves t18816 goal := AffineWireTree.combine t18816 l18816 goal solve18817 solve18818
theorem solve18815 : AffineWireTree.Solves t18815 goal := N18815.conclusion
theorem solve18814 : AffineWireTree.Solves t18814 goal := AffineWireTree.combine t18814 l18814 goal solve18815 solve18816
theorem solve18813 : AffineWireTree.Solves t18813 goal := N18813.conclusion
theorem solve18812 : AffineWireTree.Solves t18812 goal := AffineWireTree.combine t18812 l18812 goal solve18813 solve18814
theorem solve18811 : AffineWireTree.Solves t18811 goal := AffineWireTree.combine t18811 l18811 goal solve18812 solve18823
theorem solve18810 : AffineWireTree.Solves t18810 goal := N18810.conclusion
theorem solve18809 : AffineWireTree.Solves t18809 goal := N18809.conclusion
theorem solve18808 : AffineWireTree.Solves t18808 goal := AffineWireTree.combine t18808 l18808 goal solve18809 solve18810
theorem solve18807 : AffineWireTree.Solves t18807 goal := AffineWireTree.combine t18807 l18807 goal solve18808 solve18811
theorem solve18806 : AffineWireTree.Solves t18806 goal := AffineWireTree.combine t18806 l18806 goal solve18807 solve18846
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro w cut hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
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
    have v18806 : Valid t18806 x := by
      refine push_valid 38 t18638 ⟨negLinear l18638, true⟩ x v18638 ?_
      change 0 < evalLinear (negLinear l18638) x
      rw [evalLinear_neg, e18638]
      exact neg_pos.mpr (hneg 4796 (by decide))
    exact solve18806 x (fun j => hw.nonneg _) (weights_mass w hw) v18806
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := W113Vega13.PhysicalCase.solution
