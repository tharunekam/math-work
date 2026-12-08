import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
def t1746 := AffineClosure.negative t2 l2
def l1746 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2172 := AffineClosure.negative t1746 l1746
def l2172 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t2173 := AffineClosure.positive t2172 l2172
def l2173 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2441 := AffineClosure.negative t2173 l2173
def l2441 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t2442 := AffineClosure.positive t2441 l2441
def l2442 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2443 := AffineClosure.positive t2442 l2442
def l2443 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2444 := AffineClosure.positive t2443 l2443
def l2444 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t2445 := AffineClosure.positive t2444 l2444
def l2445 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t2446 := AffineClosure.positive t2445 l2445
def t2447 := AffineClosure.negative t2445 l2445
def l2447 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t2448 := AffineClosure.positive t2447 l2447
def l2448 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t2449 := AffineClosure.positive t2448 l2448
def l2449 : Linear 13 := ![-1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t2450 := AffineClosure.positive t2449 l2449
def t2451 := AffineClosure.negative t2449 l2449
def l2451 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2452 := AffineClosure.positive t2451 l2451
def t2453 := AffineClosure.negative t2451 l2451
def l2453 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t2454 := AffineClosure.positive t2453 l2453
def t2455 := AffineClosure.negative t2453 l2453
def t2456 := AffineClosure.negative t2448 l2448
def t2457 := AffineClosure.negative t2447 l2447
def l2457 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t2458 := AffineClosure.positive t2457 l2457
def t2459 := AffineClosure.negative t2457 l2457
def l2459 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2460 := AffineClosure.positive t2459 l2459
def l2460 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t2461 := AffineClosure.positive t2460 l2460
def l2461 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2462 := AffineClosure.positive t2461 l2461
def t2463 := AffineClosure.negative t2461 l2461
def l2463 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t2464 := AffineClosure.positive t2463 l2463
def t2465 := AffineClosure.negative t2463 l2463
def t2466 := AffineClosure.negative t2460 l2460
def t2467 := AffineClosure.negative t2459 l2459
def l2467 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,-1,1,-1]
def t2468 := AffineClosure.positive t2467 l2467
def t2469 := AffineClosure.negative t2467 l2467
def l2469 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t2470 := AffineClosure.positive t2469 l2469
def t2471 := AffineClosure.negative t2469 l2469
def l2471 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t2472 := AffineClosure.positive t2471 l2471
def t2473 := AffineClosure.negative t2471 l2471
def t2474 := AffineClosure.negative t2444 l2444
def l2474 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,-1]
def t2475 := AffineClosure.positive t2474 l2474
def l2475 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2476 := AffineClosure.positive t2475 l2475
def l2476 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t2477 := AffineClosure.positive t2476 l2476
def t2478 := AffineClosure.negative t2476 l2476
def l2478 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t2479 := AffineClosure.positive t2478 l2478
def t2480 := AffineClosure.negative t2478 l2478
def l2480 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2481 := AffineClosure.positive t2480 l2480
def t2482 := AffineClosure.negative t2480 l2480
def t2483 := AffineClosure.negative t2475 l2475
def l2483 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t2484 := AffineClosure.positive t2483 l2483
def t2485 := AffineClosure.negative t2483 l2483
def t2486 := AffineClosure.negative t2474 l2474
def t2487 := AffineClosure.negative t2443 l2443
def l2487 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,1,-1,1]
def t2488 := AffineClosure.positive t2487 l2487
def l2488 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2489 := AffineClosure.positive t2488 l2488
def l2489 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t2490 := AffineClosure.positive t2489 l2489
def t2491 := AffineClosure.negative t2489 l2489
def l2491 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2492 := AffineClosure.positive t2491 l2491
def l2492 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t2493 := AffineClosure.positive t2492 l2492
def l2493 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t2494 := AffineClosure.positive t2493 l2493
def l2494 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2495 := AffineClosure.positive t2494 l2494
def l2495 : Linear 13 := ![-1,-1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t2496 := AffineClosure.positive t2495 l2495
def t2497 := AffineClosure.negative t2495 l2495
def l2497 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t2498 := AffineClosure.positive t2497 l2497
def t2499 := AffineClosure.negative t2497 l2497
def t2500 := AffineClosure.negative t2494 l2494
def t2501 := AffineClosure.negative t2493 l2493
def l2501 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t2502 := AffineClosure.positive t2501 l2501
def l2502 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t2503 := AffineClosure.positive t2502 l2502
def t2504 := AffineClosure.negative t2502 l2502
def l2504 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2505 := AffineClosure.positive t2504 l2504
def t2506 := AffineClosure.negative t2504 l2504
def t2507 := AffineClosure.negative t2501 l2501
def l2507 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,-1,1,-1,1,1,-1]
def t2508 := AffineClosure.positive t2507 l2507
def t2509 := AffineClosure.negative t2507 l2507
def l2509 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2510 := AffineClosure.positive t2509 l2509
def l2510 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t2511 := AffineClosure.positive t2510 l2510
def t2512 := AffineClosure.negative t2510 l2510
def l2512 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t2513 := AffineClosure.positive t2512 l2512
def t2514 := AffineClosure.negative t2512 l2512
def t2515 := AffineClosure.negative t2509 l2509
def t2516 := AffineClosure.negative t2492 l2492
def l2516 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t2517 := AffineClosure.positive t2516 l2516
def t2518 := AffineClosure.negative t2516 l2516
def l2518 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t2519 := AffineClosure.positive t2518 l2518
def t2520 := AffineClosure.negative t2518 l2518
def l2520 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t2521 := AffineClosure.positive t2520 l2520
def t2522 := AffineClosure.negative t2520 l2520
def l2522 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2523 := AffineClosure.positive t2522 l2522
def t2524 := AffineClosure.negative t2522 l2522
def t2525 := AffineClosure.negative t2491 l2491
def l2525 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2526 := AffineClosure.positive t2525 l2525
def l2526 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t2527 := AffineClosure.positive t2526 l2526
def l2527 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t2528 := AffineClosure.positive t2527 l2527
def t2529 := AffineClosure.negative t2527 l2527
def l2529 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,1,-1,1]
def t2530 := AffineClosure.positive t2529 l2529
def t2531 := AffineClosure.negative t2529 l2529
def t2532 := AffineClosure.negative t2526 l2526
def t2533 := AffineClosure.negative t2525 l2525
def t2534 := AffineClosure.negative t2488 l2488
def l2534 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,1,-1,1,1,-1]
def t2535 := AffineClosure.positive t2534 l2534
def l2535 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2536 := AffineClosure.positive t2535 l2535
def l2536 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2537 := AffineClosure.positive t2536 l2536
def l2537 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,1,-1,1,-1,-1]
def t2538 := AffineClosure.positive t2537 l2537
def l2538 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2539 := AffineClosure.positive t2538 l2538
def t2540 := AffineClosure.negative t2538 l2538
def l2540 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t2541 := AffineClosure.positive t2540 l2540
def t2542 := AffineClosure.negative t2540 l2540
def t2543 := AffineClosure.negative t2537 l2537
def t2544 := AffineClosure.negative t2536 l2536
def l2544 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t2545 := AffineClosure.positive t2544 l2544
def t2546 := AffineClosure.negative t2544 l2544
def t2547 := AffineClosure.negative t2535 l2535
def l2547 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2548 := AffineClosure.positive t2547 l2547
def l2548 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,1,-1,-1]
def t2549 := AffineClosure.positive t2548 l2548
def t2550 := AffineClosure.negative t2548 l2548
def t2551 := AffineClosure.negative t2547 l2547
def t2552 := AffineClosure.negative t2534 l2534
def l2552 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2553 := AffineClosure.positive t2552 l2552
def l2553 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,-1]
def t2554 := AffineClosure.positive t2553 l2553
def t2555 := AffineClosure.negative t2553 l2553
def t2556 := AffineClosure.negative t2552 l2552
def t2557 := AffineClosure.negative t2487 l2487
def l2557 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t2558 := AffineClosure.positive t2557 l2557
def t2559 := AffineClosure.negative t2557 l2557
def l2559 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,1,-1,1,-1,-1]
def t2560 := AffineClosure.positive t2559 l2559
def l2560 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2561 := AffineClosure.positive t2560 l2560
def t2562 := AffineClosure.negative t2560 l2560
def l2562 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,1,1,-1]
def t2563 := AffineClosure.positive t2562 l2562
def t2564 := AffineClosure.negative t2562 l2562
def t2565 := AffineClosure.negative t2559 l2559
def l2565 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2566 := AffineClosure.positive t2565 l2565
def t2567 := AffineClosure.negative t2565 l2565
end W113Vega13.C00

namespace W113Vega13.C00.N2446
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2446
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2446.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2e328,0x110101020001,[.raw 2 0x35ddffd 10 0x1340201310203020106]⟩,⟨2,0x573cf,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x19680,0x1001010111200,[.raw 2 0x1f7757f 12 0x13102030401320130012e06]⟩,⟨2,59134,0x110101000210,[.raw 2 0x35ddff7 12 0x1300201320131012e020308]⟩,⟨2,0x1d04b,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,83999,0x1001200111001,[.raw 2 0x1f7f57d 8 0x132020130020704]⟩,⟨2,13496,0x110211000110,[.raw 2 0x35f5fd7 8 0x130020704013202]⟩,⟨2,531,0x1001010110200,[.raw 2 0x1f775ff 10 0x131020132012f012e06]⟩,⟨2,8165,0x1001010121110,[.raw 2 0x1f77757 10 0x1310203020106013402]⟩,⟨2,65202,0x1001010120110,[.raw 2 0x1f777d7 8 0x131020104013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2446.length) := [(4720,0,0),(10303,0,1),(10276,0,2),(10289,0,3),(9210,0,4),(10526,0,5),(10113,0,6),(9941,0,7),(10480,0,8),(11136,0,9),(10935,0,10),(10749,0,11),(11341,0,12),(4994,1,1),(11192,1,2),(10249,1,3),(11055,1,4),(10143,1,5),(9486,1,6),(11065,1,7),(10128,1,8),(9859,1,9),(9060,1,10),(10048,1,11),(10291,1,12),(5663,2,2),(10264,2,3),(10040,2,4),(9980,2,5),(10099,2,6),(11524,2,7),(9947,2,8),(9662,2,9),(8950,2,10),(10750,2,11),(9692,2,12),(5158,3,3),(10310,3,4),(10306,3,5),(10293,3,6),(10273,3,7),(10318,3,8),(10298,3,9),(10297,3,10),(10314,3,11),(0x3cc6c5,3,12),(0x6c4f1,3,16),(0x699a6,3,22),(0xe584f,3,23),(0xd16da,3,25),(0x26f6f5,3,36),(0x235b26,3,44),(0x119045,3,50),(0x183dc3,3,53),(4523,4,4),(10329,4,5),(11708,4,6),(10575,4,7),(10282,4,8),(9818,4,9),(10905,4,10),(11116,4,11),(10489,4,12),(5278,5,5),(10584,5,6),(10385,5,7),(10592,5,8),(10432,5,9),(10470,5,10),(10055,5,11),(9603,5,12),(4969,6,6),(10078,6,7),(10595,6,8),(10321,6,9),(9898,6,10),(8854,6,11),(10428,6,12),(40689,6,34),(5845,7,7),(10381,7,8),(9265,7,9),(8431,7,10),(10457,7,11),(8938,7,12),(0x2b606,7,39),(0x101408,7,44),(0x52cc9,7,45),(5294,8,8),(10466,8,9),(10483,8,10),(10060,8,11),(9629,8,12),(5308,9,9),(11449,9,10),(11347,9,11),(9893,9,12),(10335,9,39),(0xebb1d,9,53),(6115,10,10),(8814,10,11),(11453,10,12),(0x4361e,10,23),(5036,11,11),(10841,11,12),(5439,12,12),(0x35bfbc,12,35),(45962,13,23),(0x18b1d,13,45),(0x34e86,13,50),(25239,13,53),(0x386c5,14,22),(0x804c4,14,35),(0x2b61c,16,35),(1619,18,53),(0x598ae,19,35),(0x7f3d6,20,43),(0x44651,20,48),(0x31b68,20,51),(72571,22,46),(0x6022b,22,49),(42042,22,53),(0x1e6cd,23,29),(72315,23,35),(0x37ae4,23,49),(0x77f86,24,35),(8535,24,52),(3829,25,39),(0x205d5,25,47),(0x6050d,25,49),(21391,26,35),(0x1af55,26,53),(11476,29,39),(0x4e86e,29,44),(0x7a8e8,31,35),(83708,31,53),(82452,32,53),(0x59f9e,33,35),(0x7b57b,33,53),(34517,34,40),(0x9adf0,34,45),(1151,35,41),(0x1e37b0,35,50),(0xe376a,36,49),(24585,39,43),(7518,39,45),(40479,39,46),(1774,40,43),(5418,40,51),(19396,40,52),(0x481f7,44,49),(0x3762d,44,51),(0x55969,45,46),(0x5ad57,45,47),(0xa1f5f,45,49),(0xff4c8,45,53),(0x2382b,46,53),(0xc39b8,49,50),(0x28b27d,49,53),(0x1b042,51,51),(0x155625,51,53),(0x3836a,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(613,![14,13,12,0,-7,-16,-20,4,-16,19,-31,40,13]),(104,![22,-21,0,0,-12,-3,-28,-27,-3,11,40,2,21]),(441,![1,20,2,0,23,-26,8,-21,-26,-40,2,-6,26]),(1353,![9,20,-27,0,-26,-8,40,-3,-8,7,22,23,-5]),(751,![10,2,10,0,-6,-25,-10,3,-25,-1,-5,24,40]),(1190,![11,-8,-40,0,-3,-1,21,-34,-1,25,37,1,17]),(1496,![17,-40,6,0,-10,7,-12,18,7,4,16,11,-6]),(2840,![6,7,5,0,-7,-3,11,-14,-3,-40,19,25,-17]),(841,![40,-6,-7,0,38,-13,-11,-11,-13,-9,-10,-16,-12])]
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
theorem conclusion : AffineWireTree.Solves t2446 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2446

namespace W113Vega13.C00.N2450
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2450
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2450.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5106183818c6f813fd6,0x1001100111200,[.raw 2 0x1f5f57f 29 0x5380f37053605320a310f30052d142c021d06180a1602112819012e02]⟩,⟨2,0x7c1a2d3d0190475932e,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202012e02]⟩,⟨2,0x8b9c11537059790ee5a,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201310203020006]⟩,⟨2,0x77547381588af6f10be,0x110101001210,[.raw 2 0x35ddf77 8 0x12f020131020004]⟩,⟨2,0x2d9cca74939198481cc,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13602012e02]⟩,⟨2,0xc5b2b9eece0ddb582e,0x1001210111001,[.raw 2 0x1f7757d 8 0x132020704013002]⟩,⟨2,0x56edb600dd0dc730338,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x6cd09db45e209d7d9a0,0x110101020001,[.raw 2 0x35ddffd 10 0x1340201310203020106]⟩,⟨2,0x5f73af6d5fb6b97447c,0x120101010000,[.raw 2 0x37dddff 22 0x13802012a01290128012701261421141a461601af11]⟩,⟨2,0x1a6758278e449c6624a,0x110101020000,[.raw 2 0x35ddfff 20 0x13802012a012901280127012614215a1a01af0f]⟩,⟨2,0x642c7bb89b44c49fc0e,0x110101021000,[.raw 2 0x35ddf7f 31 0x1380203044b3464314b30032a0229322432220a1d01821a0a190a0e029317]⟩,⟨2,0x37bacf9d8341493a044,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0x4d5bc9a7d24235f3318,0x101101021001,[.raw 2 0x375df7d 23 0x13702193805310530052e052c061a0419061604100f13]⟩,⟨2,0x123fe12313c4a9f5334,0x1001010111201,[.raw 2 0x1f7757d 10 0x1310203020006013002]⟩,⟨2,0x168b88811a15429f048,0x1010010120110,[.raw 2 0x1df77d7 23 0x193805310530052e052c061a0419061604100f13013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2450.length) := [(0x86f9ff263d853b8524c,3,16),(0x3f3f7fb09df3b5b4ec4,12,13),(0xaf7a3e59133b92bf34,13,13),(0x30b65aed93e18ff1ac0,13,14),(0x21db5de71a03308d7b8,13,16),(0x64a283a333f31727bc,13,18),(0x3b459f26eeb9f033448,13,25),(0x104f6d72efcd56ecab64,13,35),(0x5e46bf079dcd868f0e0,13,44),(0x2816942533f84f879baa,13,46),(0x155f2c52b73c21397f8,14,16),(0x4c63eba4d6d902db54,14,22),(0x64aea2a15a88b47e524,14,35),(0x14448c05e13f531a9a,14,39),(0xea7511817b4b94c,14,45),(0x790fafab2334ed3da30,14,54),(0x19bfd583ae03d045fec,15,54),(0xc551a615b2311d06bc,15,55),(0x8b7c00273a74de43d20,16,18),(0x18b7f40638dbe26e070,16,26),(0x43510cbb26ee0e1a200,16,31),(0x4275c6040687ce105a,16,40),(0x14cd8dd9af6155772f54,16,44),(0x14e95ccedf06e6126e8e,16,46),(0x41bf545fa12ef7f1212,16,51),(0x123cb8f5c76f155e224,17,54),(0x20d46eb421cb54ccb740,19,35),(0x75d5a80f90fdfdeecc,19,43),(0x149445c66de039a1aa7c,19,45),(0x77712115c39ab6103a4,19,46),(0x34f9acd956bdfe7fa518,20,35),(0x22d96f9f80c4898c030,22,22),(0x1b50cfa7f4c2ecf0ce6,22,39),(0x104440b28d0ef850a56,22,40),(0xa39aafe4a4e0893a44,22,42),(0xa924abae94fe3eb8c00,23,34),(0x5320a756fdc668e25ec,23,43),(0x166f68a249840cad5466,23,56),(0x42dcd17cd4a8a5c0c34,24,24),(0x75a6ad4a20d109ee908,24,25),(0x1de3b6886983e0059e94,24,34),(0x38c7a97770e71663800,25,25),(0x962d6aa0d6359a7efc,25,27),(0x6d34c59e0583cae3cc,25,29),(0x2997d8177ba11dac5e0,25,31),(0x17dac418f8c7ee182c4,25,39),(0x11a54495e17abe3ba992,26,43),(0x3864bf61bec93f71f234,26,54),(0x11f347e0bf79bbe2c58a,27,49),(0x143d297c3ccf4e1b8072,28,56),(0x16a3623c9229c499b03c,29,35),(0x14083c3399af245a2898,29,44),(0x1892bfb638be77aef21a,29,56),(0x323854e468fad5dad900,30,36),(0x1c36b2b29d82546f71c,31,43),(0x56a2866382ba47a3630,32,36),(0x7adb87c67d7a24c7e28,33,35),(0x2463597d5aa3cf48356,33,43),(0x3667556d01107be2684,33,54),(0x1268a6343370563cfb00,33,56),(0x269c3d957c71e6b7b64,34,38),(0x2501bdd659e53774a46,34,42),(0x69546b783b7b1e0523c,36,38),(0x3d1e7f1fcdc178948fc,38,54),(0xa2b374730e0339fcb6,38,55),(0x8d6f6bff46441c85c5,38,56),(0x1e56cc34c2f1775210,39,39),(0x5a3cf0cad0af16a53a,39,46),(0x12099f690f66147b4a0,39,48),(0x955f5d96b2507c7452d,39,56),(0x386d702a7ba5a59379f,40,50),(0x1d5a3f41c88485183ec,40,56),(0xb79a407cc132445009,41,44),(0x2a6bb3fda3ad4f93ecb,41,55),(0x15e87730db8bae481c8,41,56),(0x213576c0e1b02641627,42,53),(0x20ed53e2cb26e88a394,42,55)]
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
theorem conclusion : AffineWireTree.Solves t2450 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2450

namespace W113Vega13.C00.N2452
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2452
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2452.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2ca6e43d4b047cce1ef20,0x110101000210,[.raw 2 0x35ddff7 25 0x130020539053705330f31052e052c021a0217041602121415]⟩,⟨2,0x45013ee070046e0a68914,0x110201000110,[.raw 2 0x35fdfd7 26 0x13002643919377d320129042864240a1b281932180a1401e115]⟩,⟨2,0xf72830161c38bca0794,0x110010001211,[.raw 2 0x35f7f75 32 0x13902643701fa3501c8343231193002932d02de2c0c2a032646183c11048d17]⟩,⟨2,0x31dc015b741b64bb375fa,0x110010001121,[.raw 2 0x35f7f5d 21 0x1390205300f2d0a24021d02180217021402131411]⟩,⟨2,0x18839b07e15af6f1564d8,0x1000100121100,[.raw 2 0x1fdf75f 32 0x12c0202ac391937193532343231642d022801270726641d461901960702ac19]⟩,⟨2,0x5228a0d3316116ef168,0x111011020011,[.raw 2 0x3575ff5 32 0x2ac391937193532343231642d022801270726641d461901960702ac19012c02]⟩,⟨2,0x5102020d549cdcfa90e72,0x110101020001,[.raw 2 0x35ddffd 30 0x13402018c3901a52d012702260a210a1e0a1d321a42180a100a0d01f017]⟩,⟨2,0x156f29322bd61d52711be,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0x32f35c52d6b64ce3abf8,0x1001010111021,[.raw 2 0x1f7757d 21 0xf39053605330532052d0619021802140f11013002]⟩,⟨2,0x180dc02a23a6260efbad2,0x1000110121100,[.raw 2 0x1fd775f 14 0x12c02070401390134012d020908]⟩,⟨2,0xd8468673c2b0f66be56c,0x1001010101112,[.raw 2 0x1f77757 6 0x13802013402]⟩,⟨2,0x147727eb58ea5606f98ec,0x1100100111200,[.raw 2 0x17df57f 8 0x12b020c04013502]⟩,⟨2,0x121df322460284e0a1d4,0x1102100111000,[.raw 2 0x17df57f 6 0x13602013502]⟩,⟨2,0x1664b3c71ae3a997217b6,0x1011011000211,[.raw 2 0x1d75ff5 8 0x135020c04012b02]⟩,⟨2,0x8f210f1adb8ba41990c,0x1010010120110,[.raw 2 0x1df77d7 14 0x1390131012d0224020a0a013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2452.length) := [(0x8afdc83af78c0f5b8e88,12,42),(0x84f494dc3425f1ada06c,13,18),(0x94d6dc79798aa9208e00,13,25),(0x1271b179037b0b92afeb8,13,35),(0x2365ac804a1deee139f10,13,57),(0x3b056b1cd7f025089958,14,14),(0x5b2ca2d902af91aa7e58,14,16),(0x535d6557d7ccb46158fc,14,22),(0x3527620df6b3f3b1d5aa4,14,54),(0x7c2516e230e6f70de324,14,57),(0x13746e67189d0194c4010,15,45),(0x98288fd01b041be4f5d58,15,57),(0x47f68f92a55694e2e064,16,18),(0x3cc09a2a0d94e0a09580,16,25),(0x4dbe750271d21ff9e8d4c,16,35),(0x2af73b4987f48a300e320,17,45),(0x8ae5549551329d1c5087e,17,54),(0xd2619cd804d544b317e32,17,57),(0x2782564e7dc4a638b6ba6,18,57),(0xd47be74538f21735c39ca,19,45),(0x70141d777ddaeb00c9b0a,19,57),(0x3d746e0035a280dabaccc,20,35),(0xb0560f872f41b3be670,20,40),(0x6247d3a990c153ae841a,20,42),(0x7f821863a1adbcdcbeba2,20,43),(0x6838ebb3d9f94b495a3b8,20,46),(0x2ee3aeb735a5c84df67c,21,54),(0x782146ce9c1d83fa6aba,22,40),(0x2a3db288c4e037d9214c,22,42),(0xcb532c05b11fff69c5fa,22,49),(0x37f14c3da2381239a0054,23,34),(0x24424b6557b3c7c2b3a2,23,39),(0x14cd97eaaa4d96012604,23,40),(0x5969885dbbbadd1abb00a,23,49),(0x1d56faeb680e0d872ca14,24,24),(0x7ad9d2ca32717c41d6de6,24,43),(0x33abe7dc9b6b62f579290,24,49),(0x272acf5afca3dbcfb7580,24,55),(0xa20af6f39cd765b5f920,25,25),(0x4d6ef33be62174a245a,25,41),(0x584d65d16dc54665d18b0,26,57),(0x69bf755383d83eda673f6,28,52),(0x1df32919ee15343ca331e,29,48),(0x66c6f5a5471d6765ab0be,29,52),(0x56dd09b79cac1784934,30,39),(0x1ec59b61f1ad8322de97e,30,45),(0x196a02675063f56aa4c8,31,39),(0xaeae83a86be95d72ad788,32,36),(0x648dba4ff6734e03e6d68,33,35),(0x21c5d3cd4edbdb5d0c030,33,45),(0x2e426488101b91a3fe9a8,33,48),(0x3d3cacb82b1d10b3f809e,33,57),(0x34e58c21983ed9a4e7aa,34,38),(0xa73cc51e7b1588334ace,35,41),(0x47f2a6fd27fb1a20a3282,36,38),(0xec1e7ec9561c5d78bd56,36,41),(0x12976670427863f2050af,38,45),(0x19f76417206249ba7629c,38,54),(0x52ccf35700675be22fc,38,55),(0x9db2d31e5f6d77ebf6c8,39,47),(0x61abee7b7dd07a369616,39,51),(0x226bf3d43210aca1acd41,39,53),(0x4e4ebbc5283f115f9e02,39,55),(0x78cc3096cf44708ab8f,40,40),(0x1abbd81796a094f17c05,40,45),(0x108f56f280481384109b6,40,51),(0x14c1a4655a7281c28f237,40,53),(0x25f18ae7fc413ba4f1de,41,44),(0xa7f6fe7235192b837d70,41,48),(0xe93a4e763a32b0fd5aec,41,55),(0x886913aa3bc73ae36821,42,45),(0xeb50c672be5f99bcde5f,42,49),(0x3f594565840802c07813,42,50),(0x1055d20be955acb54c9ac,42,52),(0x8a5462a74e03684e55edd,49,50),(0x20d8cea1ae9ff352c59b,49,56)]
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
theorem conclusion : AffineWireTree.Solves t2452 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2452

namespace W113Vega13.C00.N2454
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2454
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2454.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x65b90bf1b78a6a,0x110101020001,[.raw 2 0x35ddffd 10 0x1340201310203020106]⟩,⟨2,0xdbdeb950dd26e9c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020135020b04]⟩,⟨2,0xa4f12593ee9c656,0x110101021001,[.raw 2 0x35ddf7d 8 0x133020131020104]⟩,⟨2,0xc1ee75075d9aa94,0x110101010002,[.raw 2 0x35dddff 6 0x13402013802]⟩,⟨2,0xadcde700d3cce5c,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201380133013106]⟩,⟨2,0x35e7e8d5c84ded2,0x110101001210,[.raw 2 0x35ddf77 8 0x12f020131020004]⟩,⟨2,0xcbfda2f68a04a4a,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0x6534233a10b1ede,0x1001210111001,[.raw 2 0x1f7757d 8 0x132020704013002]⟩,⟨2,0x165fc2cf7a0398,0x1001200111001,[.raw 2 0x1f7f57d 8 0x132020130020704]⟩,⟨2,0x380c23b23c774f6,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13902012e020304]⟩,⟨2,0x248f68dd59cc24c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012e02]⟩,⟨2,0x275be30e8495d50,0x100101211000,[.raw 2 0x37ddd7f 32 0x13a02193464311930322e322c032a0229322432221e1d0a196e160a0e02931b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2454.length) := [(0x2a278e3b8e921784,1,43),(0x90ca79bed26e1674,1,58),(0x83ccc60734c0626c,3,3),(0x477670bd8948df08,3,16),(0x6f438c1b4926cca0,3,36),(0x51638d75c5b43750,3,46),(0x13f06518b99a87f7a,3,54),(0x2305774c7a094a,3,56),(0x636014955e389de,7,58),(0xdc941e11974273f8,10,36),(0xbeeee4cd8a62fa58,10,50),(0x1ccabcc73ff2b264,11,13),(0xb82b0d2919ec9e0,12,13),(0x1821adf927b1c1e8,12,45),(0x1b6568e293e5dc38,13,36),(0x28000bac39c023b2,13,54),(0x300028b282d66e96,13,56),(0x836774d0e5beee0,13,58),(0x16473a789e4b1370,14,34),(0x3d796ed2bb7f022,16,44),(0x6cd1c0b891d4d48,16,47),(0x2ab6a10f31a9f2,20,39),(0x109bba475afa7c3a,20,58),(0xbc137b58e170d0c,21,34),(0x2ded496edde25738,22,34),(0xcc19ec842a34158,22,52),(0x1a6e021fd62316a0,23,34),(0xc5b3491ae13804,24,24),(0x4085d17169f3ab0c,24,34),(0x20ee15e67db3e100,24,58),(0xcb2ea34110747ae,25,49),(0x3310c4af98f6971c,29,36),(0x400c471e69810d6,29,46),(0x17db5343592782a0,29,52),(0xfcfbfe013bade10,29,55),(0x25773dca793ce6,29,56),(0x247d7581e8c3f9ca,29,58),(0x8eb1cb15c307b90,31,52),(0x15ec437932552c6,31,58),(0x578e35d090df62,34,42),(0x24e9b398128bf3d2,34,44),(0x65e2850f8fb89b76,34,53),(0x629d2ad654b61de,34,56),(0x1a49259afc3ea740,35,36),(0x5532013bcc7f5022,35,45),(0x2f8a132503c18398,35,48),(0x518566fe169cfdd6,35,54),(0xbf10f3c7c9c37e4,36,43),(0xd615f57c103942c,36,47),(0x163355181ff0e8618,36,49),(0x2c16f6a8ea667368,36,51),(0x14e67bf423c6f891c,36,58),(0x3bd1089ef51855,39,40),(0x5ed7ff0a60d2316,39,48),(0xa03d08e4af2c95,39,49),(0x110e7660e752e9e,39,52),(0x618922fe7c7ac0f,39,53),(0x18a3a467bbe578,39,57),(0xea0743db11206,40,40),(0x3216c485c8f44dd,40,52),(0x67ec081d540e6a,42,52),(0xdd0a711c06f32c,42,53),(0x21fdd65033bd3124,43,43),(0x3c6063a3100ec3a2,43,54),(0x5d905ce6277476d,44,45),(0x1f6dc9f96889f9a,44,47),(0x7664ccaf5783073,44,48),(0x142027bd28b74e86,44,54),(0x13da9f953895b725,45,45),(0x12acbf9c9f28abf3,45,48),(0xf8c8eb5f73cb199,45,54),(0x1c0b625db8c27d16,45,58),(0xb247c0c4ee6dde9,47,58),(0x4b483170c668a58c,48,52),(0x5b33a895c9659a2d,49,54),(0x66549697780a2d99,49,55),(0x29c2e86c7f3d4e0e,49,56),(0x23211394a736f7a7,51,58),(0xeb29cda60953966,53,55),(0x7668203282f7667,53,58)]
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
theorem conclusion : AffineWireTree.Solves t2454 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2454

namespace W113Vega13.C00.N2455
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2455.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x379a2,0x100100121100,[.raw 2 0x37df75f 12 0x12b02013a0133012d020708]⟩,⟨2,83978,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c020a3a19370a350f31282e052b01270a230a22061d0416020d3219]⟩,⟨2,64501,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0x1e869,0x110101020001,[.raw 2 0x35ddffd 10 0x1340201310203020106]⟩,⟨2,1405,0x110101010002,[.raw 2 0x35dddff 6 0x13402013802]⟩,⟨2,71535,0x1001210111001,[.raw 2 0x1f7757d 8 0x132020704013002]⟩,⟨2,27155,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x2ecc9,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201380133013106]⟩,⟨2,53965,0x1001200111001,[.raw 2 0x1f7f57d 8 0x132020130020704]⟩,⟨2,0x21a50,0x101101011002,[.raw 2 0x375dd7f 10 0x13702013a0224022306]⟩,⟨2,15186,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2455.length) := [(2648,0,0),(5483,0,1),(6077,0,2),(5949,0,3),(5910,0,4),(6486,0,5),(6462,0,6),(6827,0,7),(6060,0,8),(5502,0,9),(5726,0,10),(6111,0,11),(5563,0,12),(2315,1,1),(6592,1,2),(6016,1,3),(5299,1,4),(5540,1,5),(6023,1,6),(5958,1,7),(6760,1,8),(6019,1,9),(6667,1,10),(5954,1,11),(6076,1,12),(62611,1,35),(2493,2,2),(6040,2,3),(6321,2,4),(5483,2,5),(6145,2,6),(5096,2,7),(6802,2,8),(6544,2,9),(5611,2,10),(5904,2,11),(5600,2,12),(2965,3,3),(5835,3,4),(6012,3,5),(5906,3,6),(0x2507d4,3,7),(5882,3,8),(5900,3,9),(6091,3,10),(0x1bc876,3,11),(5816,3,12),(0x74c00,3,30),(0x41d31e,3,36),(0x67ee7e,3,54),(2746,4,4),(6401,4,5),(5841,4,6),(6115,4,7),(5794,4,8),(6066,4,9),(6314,4,10),(5627,4,11),(5747,4,12),(0x1795f2,4,35),(2332,5,5),(5895,5,6),(5277,5,7),(6553,5,8),(6172,5,9),(6141,5,10),(6259,5,11),(6579,5,12),(2724,6,6),(5745,6,7),(5303,6,8),(5964,6,9),(6212,6,10),(5829,6,11),(6373,6,12),(2592,7,7),(6200,7,8),(6694,7,9),(6305,7,10),(5680,7,11),(6288,7,12),(0x1b3ec1,7,36),(10719,7,39),(9346,7,40),(50132,7,55),(2234,8,8),(5446,8,9),(5717,8,10),(5963,8,11),(6211,8,12),(2664,9,9),(5406,9,10),(6397,9,11),(6045,9,12),(2764,10,10),(6171,10,11),(5907,10,12),(0xc140f,10,35),(0x305b8,10,55),(2656,11,11),(5508,11,12),(2637,12,12),(67663,13,36),(4559,13,40),(32777,13,50),(21108,13,55),(0x3e261,14,34),(0x33e15,15,55),(0x87712,20,35),(3322,20,40),(7902,24,39),(19710,25,45),(0x87206,25,54),(0x6dfb8,29,36),(7370,29,40),(0x1958e,30,45),(29466,34,35),(0x1ddfc5,34,44),(0x3c5b1f,34,49),(0x214d62,34,51),(0x13b019,34,52),(0xdf0d6,34,55),(0x1fdbb7,35,36),(90574,35,44),(0xd9d00,35,45),(0x6a1d7,35,51),(0x75dbf,35,52),(0x5b66e,35,53),(0x2afaec,35,58),(59757,36,38),(0x6fb6d,36,43),(0x8d072,36,47),(0x34e10c,36,49),(0x234c10,36,51),(213,39,40),(42210,39,43),(6971,39,47),(60139,39,48),(6110,39,51),(46276,40,45),(5830,40,47),(4522,40,48),(44574,40,52),(14941,40,58),(0x7539a,43,44),(0x99573,43,47),(0x4eebd,43,48),(0x528a0,44,54),(0x66a08,45,45),(0xaf698,45,48),(0x3efdd,45,52),(97811,45,55),(0x2682d,46,54),(0x15ed58,47,52),(0x5f41b,48,52),(0x14f8a3,49,54),(0x129103,49,55),(0xd3a5e,51,54),(0xbd758,51,55),(0x4305f,53,54),(0xe1dc1,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(11888,![2,0,1,1,1,-3,-2,-1,-2,-2,0,3,4]),(641,![18,0,14,7,14,-27,-20,-5,-25,-15,-2,27,40]),(597,![3,-40,25,-8,-22,-4,-11,0,4,13,22,-10,6]),(1270,![8,-17,-27,3,15,-36,12,-20,40,12,4,7,4]),(57327,![2,1,0,1,0,-2,-2,2,-2,0,0,4,2]),(671,![7,-40,35,-29,-12,-3,-22,8,-2,38,-16,-4,-2]),(224,![40,22,-25,-5,0,-8,-20,-40,-10,33,13,-22,5]),(1649,![6,-9,-26,-9,-20,11,9,40,-5,10,28,-12,26])]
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
theorem conclusion : AffineWireTree.Solves t2455 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2455

namespace W113Vega13.C00.N2456
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2456
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2456.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,9457,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201360135012e06]⟩,⟨2,0x25663,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1360135012c06012e02]⟩,⟨2,0x2dc9f,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,17652,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202012e02]⟩,⟨2,46064,0x1001200111001,[.raw 2 0x1f7f57d 8 0x132020130020704]⟩,⟨2,40677,0x1001210111001,[.raw 2 0x1f7757d 8 0x132020704013002]⟩,⟨2,0x211ff,0x120101010001,[.raw 2 0x37dddfd 12 0x13402013701360135020308]⟩,⟨2,28328,0x120101011001,[.raw 2 0x37ddd7d 10 0x1330201370136013506]⟩,⟨2,39836,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x39505,0x110101000210,[.raw 2 0x35ddff7 12 0x1300201320131012e020308]⟩,⟨2,64372,0x1001010121110,[.raw 2 0x1f77757 10 0x1310203020106013402]⟩,⟨2,42440,0x1020010101110,[.raw 2 0x1ff7757 12 0x13702030401360135013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2456.length) := [(913,0,0),(2459,0,1),(2219,0,2),(2167,0,3),(1378,0,4),(1961,0,5),(1700,0,6),(2521,0,7),(1664,0,8),(2961,0,9),(1500,0,10),(2784,0,11),(2915,0,12),(685,1,1),(1998,1,2),(1874,1,3),(2357,1,4),(1926,1,5),(1827,1,6),(1242,1,7),(2981,1,8),(1326,1,9),(2633,1,10),(1983,1,11),(964,1,12),(707,2,2),(1848,2,3),(1677,2,4),(1991,2,5),(2507,2,6),(2196,2,7),(1818,2,8),(2767,2,9),(2310,2,10),(2218,2,11),(2404,2,12),(768,3,3),(1581,3,4),(2119,3,5),(2229,3,6),(2412,3,7),(1942,3,8),(2241,3,9),(2394,3,10),(1954,3,11),(0x391bae,3,12),(0x7127a,3,25),(0x84842,3,26),(0x51717e,3,36),(0x35a513,3,43),(0x3163a8,3,46),(0x4f896d,3,54),(0x1d7e00,3,55),(654,4,4),(1987,4,5),(3650,4,6),(2191,4,7),(2290,4,8),(1991,4,9),(2632,4,10),(1668,4,11),(1641,4,12),(798,5,5),(2237,5,6),(2975,5,7),(2158,5,8),(1833,5,9),(1810,5,10),(3070,5,11),(2269,5,12),(728,6,6),(737,6,7),(2556,6,8),(755,6,9),(1566,6,10),(852,6,11),(983,6,12),(864,7,7),(1696,7,8),(2988,7,9),(1925,7,10),(219,7,11),(2390,7,12),(0x5789c,7,44),(573,8,8),(1978,8,9),(1873,8,10),(1551,8,11),(2378,8,12),(592,9,9),(2181,9,10),(2341,9,11),(2104,9,12),(0x976cd,9,54),(422,10,10),(3014,10,11),(2439,10,12),(68,11,11),(1793,11,12),(910,12,12),(0x261900,12,35),(50720,13,18),(43863,13,25),(59169,13,35),(0x436f3,13,36),(64235,13,43),(1934,13,50),(0x2c72b,13,54),(82915,18,54),(0x66e57,18,55),(0x719e8,20,35),(5190,23,40),(22682,23,55),(0x416ca,24,35),(5996,24,40),(0x59459,24,54),(57408,25,49),(26070,25,54),(0x209c7,25,55),(20185,29,35),(16770,29,40),(0x68f2d,29,43),(61612,29,44),(56672,29,45),(57249,29,54),(21379,31,40),(42235,31,49),(0x70098,31,55),(0x5edeb,34,44),(0x522e8,34,45),(0x445880,34,49),(0x107c90,34,51),(77845,34,52),(0xa26aa,35,36),(0x2e9a9,35,47),(0x68e74,35,50),(41586,36,38),(0x2b3394,36,43),(0x8110c,36,47),(0x1598dc,36,49),(0x78480,36,51),(761,39,39),(7723,39,48),(35919,39,55),(11515,40,47),(4486,40,48),(22975,40,50),(30383,40,51),(0x44eb9,43,51),(0x998a5,45,52),(0xbbd26,45,54),(64787,47,55),(0x1ddd6c,49,54),(82678,50,54),(0x19e729,51,54),(0xe02df,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(33311,![3,1,2,0,1,-3,-3,-1,-3,-1,-1,4,4]),(200,![2,-30,23,-6,5,-8,-30,40,16,-4,-9,-21,10]),(685,![14,-19,-9,40,16,-6,-3,-10,15,-23,12,5,-10]),(15323,![3,0,1,0,-2,-1,-3,0,-2,2,1,4,2]),(320,![35,3,6,1,-23,-6,-30,1,-22,16,6,40,17]),(275,![31,-8,1,-1,22,14,-33,-29,-16,-7,7,-40,-7]),(667,![2,33,-18,-1,10,-5,13,-40,-5,-24,12,25,-11]),(637,![3,-19,-11,8,37,-7,-8,-16,19,26,-40,24,-9]),(175,![15,-16,-40,-24,4,0,20,4,-2,15,18,-4,16]),(91,![29,-37,10,-13,1,-17,-2,17,31,-40,20,19,-38]),(400,![10,19,0,2,22,-20,-7,14,-21,-20,-20,40,14]),(2248,![22,-3,3,5,-13,13,-40,19,-21,20,2,-16,30]),(755,![16,22,-22,-10,-32,-5,40,7,-26,20,22,12,5])]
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
theorem conclusion : AffineWireTree.Solves t2456 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2456

namespace W113Vega13.C00.N2458
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2458
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2458.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xdd73b07,0x100100121100,[.raw 2 0x37df75f 19 0x12b020a3605330532052d02180214060d0f0f]⟩,⟨2,0x3c2e39b,0x100100111200,[.raw 2 0x37df57f 19 0x12b020a3605330532052d02180214060e0f0f]⟩,⟨2,0x2847589,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x4719a6,0x1100100111200,[.raw 2 0x17df57f 8 0x12c020b04013502]⟩,⟨2,0x53270c2,0x1001210111001,[.raw 2 0x1f7757d 8 0x132020704013002]⟩,⟨2,0x5dee320,0x101201010001,[.raw 2 0x377ddfd 17 0x1370205360533052c0219041404100f0d]⟩,⟨2,0x6c29b08,0x101101010002,[.raw 2 0x375ddff 12 0x1370201360222020c020308]⟩,⟨2,0x3038a97,0x101101011002,[.raw 2 0x375dd7f 12 0x13702030401360222020c06]⟩,⟨2,0x1b11d07,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0xa81a3c9,0x110101000210,[.raw 2 0x35ddff7 12 0x1300201320131012e020308]⟩,⟨2,0x1617d98,0x110101001210,[.raw 2 0x35ddf77 10 0x12f0201320131012e06]⟩,⟨2,0x165d3a6,0x1010110201110,[.raw 2 0x1dd7f57 19 0x5360533052c0219041404100f0d0137022304]⟩,⟨2,0x201f3e5,0x1011011020011,[.raw 2 0x1d75ff5 19 0xa3605330532052d02180214060d0f0f012b02]⟩,⟨2,0x237bea,0x1010010100112,[.raw 2 0x1df77d7 12 0x1360222020c060137020304]⟩,⟨2,0x13e20d1,0x1010210101110,[.raw 2 0x1df7757 17 0x5360533052c0219041404100f0d013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2458.length) := [(0x2f0b5,0,0),(0x5e3d8,0,1),(0x5e096,0,2),(0x5e298,0,3),(0x5e696,0,4),(0x5e3a7,0,5),(0x5de27,0,6),(0x5e568,0,7),(0x5df66,0,8),(0x5e066,0,9),(0x5e349,0,10),(0x5e3ce,0,11),(0x5eaa3,0,12),(0x2f193,1,1),(0x5e0fa,1,2),(0x5e2a5,1,3),(0x5e456,1,4),(0x5e364,1,5),(0x5e181,1,6),(0x5e204,1,7),(0x5e067,1,8),(0x5e2be,1,9),(0x5e2b5,1,10),(0x5e152,1,11),(0x5e35f,1,12),(0x2f14f,2,2),(0x5e29c,2,3),(0x5e1c6,2,4),(0x5e3bc,2,5),(0x5e199,2,6),(0x5e428,2,7),(0x5e311,2,8),(0x5e432,2,9),(0x5e0ab,2,10),(0x5e1fe,2,11),(0x5e4bf,2,12),(0x2f128,3,3),(0x5e282,3,4),(0x5e242,3,5),(0x5e289,3,6),(0x5e25e,3,7),(0x5e251,3,8),(0x5e23c,3,9),(0x5e26e,3,10),(0x5e276,3,11),(0x5e23b,3,12),(0x4bd9fa44,3,13),(0x21c3fbf1,3,15),(0xfd0e347,3,22),(0xf0456f9,3,28),(0xc88bf55,3,34),(0x3621e97c,3,37),(0xd0a898,3,40),(0x23f20e2,3,41),(0x4de9fa5a,3,49),(0x22622589,3,50),(0x2f377,4,4),(0x5e12a,4,5),(0x5dee1,4,6),(0x5e212,4,7),(0x5df01,4,8),(0x5e008,4,9),(0x5e2e7,4,10),(0x5e472,4,11),(0x5e3e5,4,12),(0x2efdf,5,5),(0x5e544,5,6),(0x5df33,5,7),(0x5e4bc,5,8),(0x5dffd,5,9),(0x5e4a5,5,10),(0x5e3a4,5,11),(0x5dc88,5,12),(0x2f343,6,6),(0x5e203,6,7),(0x5e4b1,6,8),(0x5e481,6,9),(0x5e376,6,10),(0x5de65,6,11),(0x5e188,6,12),(0x2f150,7,7),(0x5e2f6,7,8),(0x5e1fa,7,9),(0x5e121,7,10),(0x5e654,7,11),(0x5e029,7,12),(0x5b556fe3,7,51),(0x2f234,8,8),(0x5e684,8,9),(0x5e048,8,10),(0x5df09,8,11),(0x5e145,8,12),(0x2efd2,9,9),(0x5e463,9,10),(0x5e5b8,9,11),(0x5e037,9,12),(0x2f12d,10,10),(0x5de81,10,11),(0x5e1c4,10,12),(0x2e0e0fac,11,11),(0x5e803,11,12),(0x2ee26,12,12),(0x2d1c93bf,12,43),(0x1a9ffffb,13,35),(0x21cad1e2,13,36),(0x8a40b2,13,40),(0xd488f7,15,55),(0x129819a3,16,35),(0xb00499,20,40),(0x2c6a484,20,43),(0x128effc,20,45),(0x75fe07,22,55),(0xef1678f,24,35),(0xc26ad0,24,40),(0x3f00a26,24,43),(0x2a5954c,26,55),(0xac630b,29,40),(0x12b79054,29,45),(0x13a0cf6,29,51),(0x691973e,30,45),(0x347ad5e,34,44),(0x1740f44b2,34,49),(0xcdc87b70,34,51),(0xaa96194d,34,54),(0x451d7ffd,35,36),(0x3c30578a,35,50),(0xb759a0d,35,55),(0x8a4bac,36,38),(0x4dd3f74,36,40),(0x39d85fa1,36,43),(0x1ea0a049,36,49),(0x1bce1029,36,52),(0xe9da6c9,37,45),(0x19cf886,39,43),(0x7165b1,39,44),(0xdb8f51,39,45),(0x284205a,39,52),(0x30f1b3a,39,54),(0x144edda,40,47),(0x152aaea,40,50),(0x31975a2,40,54),(0xb3df50,40,55),(0x1c56e7,41,45),(0xe0fac,42,45),(0x482a1296,43,44),(0x9a5d07b0,43,47),(0x3655f247,43,50),(0x2dca15f6,43,54),(0xdab7e5e,44,55),(0xc78348,45,45),(0x7477ed1,45,48),(0x30b4f5a,45,50),(0xf83c0bd,45,54),(0x3c401a83,48,54),(0x4c858355,49,55),(0x14660a77,50,55),(0x23d3e45f,51,55),(0x5d272db4,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7d01a,![27,0,12,0,13,-19,-22,18,-22,-12,-13,40,27]),(0x731ad,![31,18,-18,0,35,15,-13,-27,-40,-4,10,-31,-6]),(0x3dd7174,![4,-2,2,0,-1,-1,-3,1,-1,2,-2,1,-1]),(70443,![40,-23,23,0,-13,-11,-27,13,-6,23,-25,13,-9]),(0x14dcd4,![13,5,14,0,-10,-34,19,-17,23,-31,19,34,-40]),(0xa983e,![26,8,-6,0,34,-8,-40,16,-26,-4,-11,20,30]),(0x10d371,![40,-3,3,0,4,-4,1,-19,-17,19,-16,-12,-38]),(0x1042db,![15,30,-16,0,10,-16,24,-14,-18,-37,40,-1,-5])]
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
theorem conclusion : AffineWireTree.Solves t2458 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2458

namespace W113Vega13.C00.N2462
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2462
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2462.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x336f925f344ea0a82a,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201310203020006]⟩,⟨2,0x51eaa428634336b4ea,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x71f471fd9fc99ec048,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1320131012f06012e02]⟩,⟨2,0x66df3729f93f776988,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020135020b04]⟩,⟨2,0x3ada8e96a7162bdac4,0x100100121100,[.raw 2 0x37df75f 19 0x12b020a3605330532052d02180214060d0f0f]⟩,⟨2,0x94a9e4bbe9ea21cb78,0x120101010001,[.raw 2 0x37dddfd 8 0x134020137020904]⟩,⟨2,0x96b17e01c4249d6ae,0x110101020001,[.raw 2 0x35ddffd 17 0x134021e3a05311e2d0126161a0a033c0d]⟩,⟨2,0x3d9439af8eb9e4352e,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e0201320131012f06]⟩,⟨2,0x9e56e16d8fba99b7f0,0x1020010101110,[.raw 2 0x1ff7757 8 0x137020134020904]⟩,⟨2,0x493fd46a52c2d58182,0x1101100111002,[.raw 2 0x175f57f 8 0x132020b04013602]⟩,⟨2,0x257cb12ffacd28176,0x121101010001,[.raw 2 0x375ddfd 8 0x134020904013702]⟩,⟨2,0x6ebcdb3cc86bcbcbf0,0x110110001120,[.raw 2 0x35d7f5f 27 0x13a0205380f360f32142d052b0a23021d021902130212020e1e17]⟩,⟨2,0x1ad0db9882894714dc,0x1011011000211,[.raw 2 0x1d75ff5 19 0xa3605330532052d02180214060e0f0f012b02]⟩,⟨2,0x1e295d664d5b884b48,0x1011011020011,[.raw 2 0x1d75ff5 19 0xa3605330532052d02180214060d0f0f012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2462.length) := [(0x4cb16b53c933cefd3d0,3,16),(0x1731c7e54c366675c18,3,18),(0x8c7d75621b4ffa868a,3,40),(0x10f3ed7747c0f30316,3,41),(0xc1e32dd151f67b862a,3,56),(0x27a6da0c1b598d7088,13,43),(0x12159eee3ec4107347a,13,45),(0x3e2dc939fe9f920bdc,17,58),(0xc588095bff4c99b0c,18,29),(0x6e985d312da6b8a498,18,35),(0xd6e31aaa4f4ce1413a,18,47),(0x3c50137b833963133e,18,49),(0x80f613d0aedb680782,18,51),(0xd458a4de0e203bc0c,18,56),(0x7973e6979e2bafc3c,22,43),(0x1fd4eafe41d4ffd0fa4,23,35),(0x3cc4302467b4a16424,23,52),(0xb64eb690832ddd42ec,23,58),(0x156c6e5286c2ca74c6,24,40),(0x2d92fb281ec9156628e,24,58),(0xf58d15108c618ae6d4,25,44),(0xb296769facf62d64c,25,49),(0x285b0765cec46aad546,25,52),(0xcf2e6077260445d0c6,25,55),(0xb7d180ae9902f7e9ba,25,56),(0x62ba008d2c2d4a7df2,28,58),(0xca44f641ce56e14bf2,29,43),(0x2eea0cab14489e7848,29,52),(0x4cd5bcd4b40ffc528e,29,58),(0x3ecfbfed5f8338b47e,30,52),(0x1f7280e64db06e46cc,31,52),(0x222ee75a66b337b78c,33,43),(0x13fb4a8fb7b4681f0e,34,38),(0x28a0f6b45ecc57f000,35,39),(0x59d9b23955d845162,35,40),(0x6389590070babb3cc8,35,42),(0x4bd5fc79c9add194846,35,44),(0x3634aa08cf8db36a544,35,56),(0x58f0fe413cf086130,36,38),(0x66d73b062e10e09940,36,47),(0x28400305258d2e00fa4,36,49),(0x2c61f7fd7eee0ce4be0,36,55),(0x1145af69d84e2d735f,38,43),(0x3f5d72471e3fc8fb2,38,45),(0x204195c39c64df5667,38,50),(0x21a18a2b0b552d93f7,39,48),(0x35a5a28779e21d579,39,49),(0x1538a3ea81f0ba724a,39,54),(0x16b80e22fae208a7ce,39,55),(0xdf55def40357bbd56,39,56),(0x65dc06c86603eb5a6,40,45),(0x2f2c9cf960faef485,40,49),(0xd301740fa86129285,40,50),(0x19e4cae11bb6e1af22,40,54),(0x11010da47606ea54ca,40,55),(0x6b13806338a6b6259,42,58),(0x6cc3d993f9220fd6b1e,43,44),(0x86bd7f64b5c416b195,43,50),(0x8d2558c1d967647108,43,51),(0x23f86a3fa15d638403a,43,56),(0x2fd2b165893a9cac1c4,44,45),(0xbf89dc7786c1961e8d,44,55),(0x12aa025f9e0fec78722,44,56),(0x14123aa1dc3f7a96017,44,58),(0x828fd34a76a48dc84f,45,49),(0x1ca972231b2ecb5eb76,45,57),(0xcf272b2fd1ca7c5bc6,47,52),(0x4762c9d57a01df3dc7b,48,58),(0x50fc1274e79489b7df7,49,50),(0xa260ef9ecf1ad64b44,50,51),(0x12094f529d323344407,50,58),(0x30b67cc06340b88a59,51,51),(0x5cad0008fd869a16077,51,52),(0x643103d6cb14aa3d7f3,52,58),(0x154fe96fbacf6ac4dee,54,55),(0x1b1507648c64bdff80d,54,56),(0x3700948acab84ed5ac,55,55),(0x4544d155ed6a3b52c30,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2462 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2462

namespace W113Vega13.C00.N2464
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2464
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2464.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3d480,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x21db7,0x110102000110,[.raw 2 0x35dffd7 10 0x13002013a0207020306]⟩,⟨2,18272,0x110102001110,[.raw 2 0x35dff57 8 0x12f02013a020704]⟩,⟨2,26435,0x1001010121110,[.raw 2 0x1f77757 10 0x1310203020106013402]⟩,⟨2,34906,0x1001010120110,[.raw 2 0x1f777d7 8 0x131020104013302]⟩,⟨2,6434,0x1001210111001,[.raw 2 0x1f7757d 8 0x132020704013002]⟩,⟨2,48332,0x1001012110001,[.raw 2 0x1f775fd 8 0x13a020704012f02]⟩,⟨2,43866,0x2101101010001,[.raw 2 0x375ddfd 6 0x13b02013702]⟩,⟨2,43779,0x1020010101110,[.raw 2 0x1ff7757 8 0x137020134020904]⟩,⟨2,99473,0x121101010001,[.raw 2 0x375ddfd 8 0x134020904013702]⟩,⟨2,41271,0x1021010101110,[.raw 2 0x1f77757 8 0x137020904013402]⟩,⟨2,20552,0x100100121100,[.raw 2 0x37df75f 19 0x12b020a3605330532052d02180214060d0f0f]⟩,⟨2,57101,0x100100111200,[.raw 2 0x37df57f 21 0x12b02053b0a360533052d021802160214040e0f11]⟩,⟨2,100,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13a02012f0222020706]⟩,⟨2,92531,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013a02]⟩,⟨2,12206,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13a02012f020704]⟩,⟨2,37543,0x1101102110000,[.raw 2 0x175f5ff 15 0x13b012d012b012502090136020304]⟩,⟨2,27515,0x1011011020011,[.raw 2 0x1d75ff5 19 0xa3605330532052d02180214060d0f0f012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2464.length) := [(2242,0,0),(2988,0,1),(3309,0,2),(3280,0,3),(4372,0,4),(3433,0,5),(3150,0,6),(3187,0,7),(2617,0,8),(3441,0,9),(2896,0,10),(3030,0,11),(3676,0,12),(2448,1,1),(3949,1,2),(3170,1,3),(3748,1,4),(3711,1,5),(3014,1,6),(2941,1,7),(2561,1,8),(2545,1,9),(2972,1,10),(2840,1,11),(3720,1,12),(27518,1,39),(2041,2,2),(3222,2,3),(3449,2,4),(3971,2,5),(3329,2,6),(2816,2,7),(2525,2,8),(3224,2,9),(2619,2,10),(2673,2,11),(3613,2,12),(1780,3,3),(3337,3,4),(3574,3,5),(3567,3,6),(3556,3,7),(3573,3,8),(3536,3,9),(3556,3,10),(3578,3,11),(3585,3,12),(0x476fc,3,15),(40385,3,24),(0x1d44f,3,34),(0xc1bea,3,37),(0x1c656,3,40),(0x53f6a,3,44),(0xd31ba,3,49),(0x168e22,3,50),(0xcc629,3,52),(0x943ff,3,55),(1814,4,4),(2932,4,5),(2900,4,6),(3713,4,7),(3732,4,8),(2275,4,9),(4254,4,10),(3222,4,11),(2568,4,12),(1608,5,5),(2737,5,6),(4159,5,7),(3369,5,8),(2626,5,9),(4087,5,10),(3941,5,11),(3704,5,12),(2058,6,6),(3315,6,7),(4451,6,8),(4209,6,9),(3828,6,10),(4114,6,11),(2998,6,12),(1829,7,7),(3301,7,8),(3696,7,9),(3341,7,10),(3077,7,11),(4099,7,12),(0x27458,7,56),(2084,8,8),(5310,8,9),(2869,8,10),(4189,8,11),(3800,8,12),(2088,9,9),(4521,9,10),(3957,9,11),(2119,9,12),(1192,10,10),(3640,10,11),(4562,10,12),(1372,11,11),(3060,11,12),(1359,12,12),(33192,13,45),(0x34220,13,50),(0x20ef9,16,43),(0x1e2c8,20,43),(7177,22,39),(0x4f4a3,24,35),(435,24,40),(19386,24,45),(47096,25,56),(879,26,39),(8199,29,40),(0x7ed53,29,43),(7875,29,52),(4879,34,38),(46851,34,39),(17159,34,40),(0x24e50c,34,49),(0x12a9ad,34,54),(0x6e91a,34,56),(0x28619f,35,36),(26673,35,39),(0xd3f58,35,50),(0x13052d,35,56),(0x201ae,35,59),(48355,36,40),(0x5fa39,36,43),(0x373d82,36,49),(0x1b515a,36,51),(454,39,39),(18771,39,46),(25822,39,48),(28944,39,49),(7857,39,53),(49210,39,54),(24975,39,56),(694,40,40),(29007,40,43),(13509,40,45),(0x2386b,43,43),(0x145cca,43,44),(0xea2b1,43,47),(80218,43,50),(81959,43,52),(0x4d9ab,43,59),(0x686c3,45,49),(0x21d5f,47,50),(0x94920,49,50),(0x1b538,50,51),(0x5c3ea,50,54),(0x1e8a4,50,55),(0x3fb99,55,56),(0x35c25,55,59),(0x42d4b,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(82,![35,-24,23,0,-35,26,20,37,-25,14,-36,16,-40]),(1011,![8,22,20,0,4,16,-28,8,-40,-36,-6,-12,19]),(1547,![12,24,30,0,-32,-40,-8,7,22,-36,39,24,-33]),(440,![34,-37,40,0,-39,-5,16,-2,-13,24,-19,9,-24]),(18417,![1,-1,-2,0,-2,2,1,-1,3,-1,3,-4,-4]),(410,![5,-14,-21,0,-16,15,13,-6,35,-11,28,-38,-40]),(1543,![9,32,17,0,-6,-40,9,-23,7,-28,18,21,-19]),(107,![1,26,38,0,-17,21,-35,14,-28,-29,1,-40,-5])]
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
theorem conclusion : AffineWireTree.Solves t2464 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2464

namespace W113Vega13.C00.N2465
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2465
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2465.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x181d4254b364bae3c8f3c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x3616cefcee762ac4600d8,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c02013b01390134020908]⟩,⟨2,0x3297b998337ff37241e30,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x19cffec4502dfc6badb3c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0xc87b4631463b17df7f4c,0x100100121100,[.raw 2 0x37df75f 19 0x12b020a3605330532052d02180214060d0f0f]⟩,⟨2,0x22f7f2ab93968642ed48,0x110102000110,[.raw 2 0x35dffd7 10 0x13002013a0207020306]⟩,⟨2,0x21374bbcdac94da5d604,0x110101000120,[.raw 2 0x35ddfdf 10 0x13002013b0139013206]⟩,⟨2,0x876874c588d15a25d760,0x120101010001,[.raw 2 0x37dddfd 8 0x134020137020904]⟩,⟨2,0x4474d54310c338360c724,0x121101010001,[.raw 2 0x375ddfd 8 0x134020904013702]⟩,⟨2,0xafbd9546ada3b36d173c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202012e02]⟩,⟨2,0x2733bdd9fdfa27d52730c,0x110110201110,[.raw 2 0x35d7f57 34 0x1c83b193901af2b0329032804276422321f281d1e1b141a0a18461003901b013a02]⟩,⟨2,0x22a6d855dc85ec9e0dcd4,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013a02]⟩,⟨2,0xb956c023bdb7e3031978,0x1021010101110,[.raw 2 0x1f77757 8 0x137020904013402]⟩,⟨2,0x86b14ca1c799077cf5e0,0x110112000110,[.raw 2 0x35d7fd7 10 0x130020704013a020304]⟩,⟨2,0x12b30c1baf2abebae6a38,0x1001012110001,[.raw 2 0x1f775fd 8 0x13a020704012f02]⟩,⟨2,0xc21f48518b5a5e73b184,0x1001012111001,[.raw 2 0x1f7757d 10 0x13a0207020306013002]⟩,⟨2,0xabd46dae157c49a246cc,0x1001010121110,[.raw 2 0x1f77757 27 0x233b053905381e2f232d1e2b0127221a1a18160d0a097d17013402]⟩,⟨2,0x2ba0ae5ea4763b7db804,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x35424b7ecd31b17c99ac,0x10100121100,[.raw 2 0x3ddf75f 14 0x13b01330132013101300a013902]⟩,⟨2,0xe665ae8f23f4b4f6c78,0x1101101010021,[.raw 2 0x175ddfd 10 0x1390132013006013b02]⟩,⟨2,0x884f3b0ed68c2a828328,0x1011011020011,[.raw 2 0x1d75ff5 19 0xa3605330532052d02180214060d0f0f012b02]⟩,⟨2,0x184c2e23e8f000010b0,0x1011011000211,[.raw 2 0x1d75ff5 19 0xa3605330532052d02180214060e0f0f012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2465.length) := [(0xc728f7f9af4bf6f336d40,3,24),(0x1fd03fbe4658f14307370,3,40),(0x99b12823031ee68484d0,3,41),(0x66fbeaaa80e1fcaffe90,9,39),(0x1454a87062a82ddd6170,13,16),(0x2c4fe2ce514fedca74c8,13,40),(0xef1e29815b095fa2b698,13,43),(0xb4aec49a2d4fd216acf94,13,45),(0x45b709a59f95dbcc979a8,13,50),(0x363ac59a42f19630b2888,14,36),(0xe0cf73bdc3db9c69b6ac,14,39),(0x3a89e0890811f75cd76e0,16,43),(0x51b905b4eaa4fc2f53d88,16,45),(0x5e3bdb35ddcc2a5558ca8,16,51),(0x20739c8a1bac245f0da88,16,56),(0x7191251ea7525c83af6fc,16,59),(0x42cb3cbbc55cbed05b894,17,43),(0x1d06d7ab4a0fc813b4204,18,43),(0x136eb033de5d9028a0848,18,48),(0x3feb36472c1f73089ea9c,18,56),(0x10d5c4fcc677d0c9d4c788,18,58),(0xda2869085acacb3fbc8,19,43),(0x256ec2c3d49bfcef9663c,20,43),(0xcd4cbbcf9ee47b9aa0f98,23,59),(0x63a86ead81fbb55a8f60,24,29),(0x403c80f3baaa1cab9318,24,40),(0x2b198bba43bcc2319c210,24,43),(0xf08466afe5afa91ec920,24,59),(0x309896c4ac224e6667d20,25,56),(0x32a9241f327c5ec521bf0,29,29),(0x54139e9c029439428244,29,40),(0xf323bcaa5a58973b566f4,29,43),(0xea1688c9921b9f58f958,29,57),(0x1482daed5049ae4493b84,30,56),(0x1c44ea1e0bcba53acdc24,31,47),(0x183547c1521c5b2fc7610,31,51),(0x56f7c66a63ff0a2bd3ed8,31,52),(0x24efe9acc155eb0ba29c8,32,56),(0x4255cc1a8b9175066bd0c,33,43),(0x2cd987888981fb7f02d2e8,35,36),(0xd4825cbf617a1fe98b5f8,35,56),(0x19e775df246334a9478b8,36,38),(0x7659a2d9f5fbdb269d220,36,59),(0x2b65b869abe7fc5ab6f,38,39),(0x156f2fe94d98b55ef5b76,38,50),(0x19bb5ae5f7be97e06eb7e,39,43),(0x1221d9e61e7126ad6a6b,39,49),(0x40e7e57870cb73f63471,39,51),(0x643ce347635589c7cc12,39,52),(0x35cbc96d64c3a49376d2,39,53),(0x376b6febc0b779957c1c,39,58),(0x112eee3199a5f200f894e,39,59),(0x148109edcc9144840b5,40,40),(0x3b9d51f81cfbc4cbb434,40,51),(0x617f6e21e3e19cf7e75c,40,57),(0x9564ac2bd6e870628174,40,59),(0x4ffff8552ce6244b7984,42,58),(0xeb24941b7e1eb91718ba,42,59),(0x24b76d1ec3ceae30249202,43,44),(0x9725fdc45a140c6d2aa8c,43,56),(0x2684a72c669c25210326,44,59),(0x4dd1355b2b2869b142108,46,50),(0xeaabaee15e6c0cd6efc20,46,56),(0x872473ee562dc3d929683,47,47),(0xb1f5451a41aa426cf9640,49,50),(0x8eb92c2710c5d250b8760,50,57),(0x36cd33a168acd7f4a04dc,50,59),(0xb8fc036ec77065aecfadf,51,51),(0x35a4fac294335f4439942,55,56),(0x1b662ce216d19929be4b42,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2465 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2465

namespace W113Vega13.C00.N2466
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2466
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2466.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x1f5009edb22764ba52303c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x2140da93a4c80e11d3a692,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1320131012f06012e02]⟩,⟨2,0x15f85bb26d0eeaf598dfdc,0x100100121100,[.raw 2 0x37df75f 19 0x12b020a3605330532052d02180214060d0f0f]⟩,⟨2,0x356c5c879164c774d892dc,0x110101000210,[.raw 2 0x35ddff7 12 0x1300201320131012e020308]⟩,⟨2,0xfb9e3ac58cbc909b27c8,0x100100111200,[.raw 2 0x37df57f 29 0x12b0205390f3605350a32052f052d052c0218021702140a0e040d1e19]⟩,⟨2,0x1d470f1d0f8908c3ac3628,0x10110201100,[.raw 2 0x3dd7f5f 25 0x1390207040538052d052b0a23021d021902130212020e0f13]⟩,⟨2,0x19058f7fa24c154eb164ec,0x110110201100,[.raw 2 0x35d7f5f 31 0x139020b02070605380f360f32142d052b0a23021d021902130212020e1e17]⟩,⟨2,0x200c68205a5439c1033f8c,0x20110101100,[.raw 2 0x3fd775f 25 0x13902070405390538053305320a2d052b021d040e040d0f13]⟩,⟨2,0x40de782b29c7756c9d79e4,0x110101020011,[.raw 2 0x35ddff5 23 0x53805370a34052f052b0a24061d041914110131020304]⟩,⟨2,0xe2bed8fc3457393b9675e,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202012e02]⟩,⟨2,0x1723bd0390e5e7bc184492,0x110100201100,[.raw 2 0x35dff5f 24 0x139020b04012a01290128012701261421141a461901af11]⟩,⟨2,0x3fa37c7007f48ce756c62,0x1001200111001,[.raw 2 0x1f7f57d 8 0x132020130020704]⟩,⟨2,0x144c365bc9db39f3f54384,0x1120010001111,[.raw 2 0x17f7f55 27 0x138024b3932361931322d192b032801270126281d0a190a186417]⟩,⟨2,0x36a2611aebf63d2cf2d8c,0x110101000211,[.raw 2 0x35ddff5 12 0x1320130012e060131020304]⟩,⟨2,0x1ef85c0570057db1d63de2,0x1101100111002,[.raw 2 0x175f57f 8 0x132020b04013602]⟩,⟨2,0x1612f7683fe563ed12463a,0x1001010121110,[.raw 2 0x1f77757 10 0x1310203020106013402]⟩,⟨2,0xa3129ce904daaa23afb2,0x1001010120110,[.raw 2 0x1f777d7 8 0x131020104013302]⟩,⟨2,0x6afcb9160b9ad52c277de,0x1011011000211,[.raw 2 0x1d75ff5 29 0x5390f3605350a32052f052d052c0218021702140a0e040d1e19012b02]⟩,⟨2,0xc7ceaaee1b6a30469d252,0x121101010001,[.raw 2 0x375ddfd 8 0x134020904013702]⟩,⟨2,0x5b3b6e9dd5d7e8a3d573c,0x1121001010011,[.raw 2 0x177ddf5 25 0x5390538053305320a2d052b021d040e040d0f130139020704]⟩,⟨2,0x2da21db7ca0206fce079e,0x10011000211,[.raw 2 0x3df5ff5 25 0x13602053905380532052d052b021d04180211020e140b0f15]⟩,⟨2,0x5e345fb2a5b0480f3a5a,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e0201320131012f06]⟩,⟨2,0x40b98d47b52e343c91b86,0x110011001211,[.raw 2 0x35f5f75 12 0x12e02030401320131013006]⟩,⟨2,0x14a1eea28901cf212d5b0,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2466.length) := [(0xfe4c88f064398836e22c20,3,15),(0x9872e8925a79904956b3bc,3,16),(0x18cda05b3c3a6b825f33dc4,3,19),(0x2d8742957b2689417685e2,3,40),(0x9e750184f5a85df8d251c,3,41),(0x27c3467af188d8a80f0f760,3,44),(0x1fa815acc93808d8be9fd0,7,14),(0x26939f410669727effe88,7,39),(0xf1ee84d0b6fbdbde317ec,11,38),(0x1869213eff53eb7ebb25e4,11,42),(0x64d23870d695e1dba9653c,13,36),(0x108d3af7e91091a688d3b0,13,48),(0x1850753f350e2907fc216a,13,56),(0x6f2749aa02aacbc0a33e,15,56),(0x3e4dc52898d66433c91d98,16,51),(0x321a10e849dc5075b0ea2e,16,57),(0x323702056ef5bfeb6993dc,17,43),(0x8605880af9ab6e6c624d2,18,43),(0x42c9fe810aa0a7af9df632,19,45),(0x585537d482414cd5599ed6,20,43),(0x7d9b33a7021407fbbc601c,24,35),(0x8e45d06f2b588bc9a58f0,24,40),(0x7cb8d83106f7651a074984,24,43),(0x39860a888dba80f193a2d0,24,45),(0x606e3653c4b1b461e04374,24,49),(0xe120b06be9cf34c56b306,24,56),(0x2ea8cd944efd3892cc1bcc,24,57),(0x2871423e33f8208bedbdd0,25,25),(0x2284fc1809aa3964c39558,26,50),(0x67e8acbaec219821e3c8ec,27,57),(0x200ed172f08775c3f91d4c,29,29),(0x28b8295c7af898d483b5a,29,38),(0x89f8b615458f66675be86,29,40),(0x2109e13ca2cf095f779ba6,29,43),(0x1749c9ba246721847ad238,29,45),(0x411299fd823eadb86a5f60,29,48),(0x1c9ab4d1cf87f4bd022334,29,52),(0xcaa3f40e42a245111143e,29,57),(0x10a5ceb51d55ca3bb77bba0,31,35),(0x242f34aaa7ba98e9c2b88,31,40),(0x5b31d60eb6c14d6a4d282a,31,45),(0x230ad0ca576872567ef09e,31,56),(0x32caed6bb94f621621dce8,31,57),(0x152172a2cb2fb3448dde7a8,32,36),(0x27927d55e0ccf47895acde,32,50),(0x81e7cb130acbf31408482,33,56),(0x6d6ef82ebc7878c540558,34,42),(0x9cc047c7aa5abe03a5453c,35,36),(0x819956f458b1821de50b40,35,50),(0x74c76299b3c6ed32f5dc,38,39),(0x26ab7a79df57395652e81,38,56),(0x5878ef5dec3222f08e2ec,39,43),(0xbba1faab478400930dff8,39,45),(0x12aa7f5d371b287ffdea1,39,47),(0x27698d88f55ce8c8a03e8,39,53),(0x1653b71e148109aa8ac595,39,54),(0x3403974e1971fdaa8b9c,40,40),(0x876cccfda11bf41152f9,40,51),(0xe5da3392502b865474c1b,40,57),(0x10719825c638e22506d30d,41,57),(0xf2e873ce0daa87b29e14f1,43,43),(0xb601c28503995a27708a23,45,50),(0x8ca14c3fd0f68085a7fa30,47,47),(0x432d1e6126a3a921c65bf9,47,51),(0x110727930b8a9280c29497e,49,50),(0x875d54ec2651e26b117399,51,51),(0xe07e202dd35368ec5970d5,56,56),(0xc56a72612dc07ce3334f67,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2466 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2466

namespace W113Vega13.C00.N2468
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2468
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2468.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x64185ccd77c0c39c174,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c02053905380a36052b0a22021d080d14030f11]⟩,⟨2,0x21be0f549f823384cf4,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c020f391435052f0f2e052b0a23041d021c021a080e040d3217]⟩,⟨2,0x8b1bfc344e81e0c0d4,0x100100111200,[.raw 2 0x37df57f 19 0x12b020a3605330532052d02180214060e0f0f]⟩,⟨2,0x7a409b5d96cd1b6e7c,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x138020c04012e020304]⟩,⟨2,0x2dd98ee67b3b20f05bc,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13802012e020c020306]⟩,⟨2,0x2c7a2cb1c4d1261eed4,0x1102111000,[.raw 2 0x3f5f57f 10 0x138020304012e020c04]⟩,⟨2,0x48832ac14065ec015c4,0x120101010001,[.raw 2 0x37dddfd 8 0x134020137020904]⟩,⟨2,0x16b090723df75db41b4,0x101102111000,[.raw 2 0x375f57f 12 0x1390133012d060136020c04]⟩,⟨2,0x155beaf4db09575c284,0x1001010111200,[.raw 2 0x1f7757f 12 0x13102030401320130012e06]⟩,⟨2,0x26dbab36c569e912b94,0x110101000210,[.raw 2 0x35ddff7 12 0x1300201320131012e020308]⟩,⟨2,0x4b319f92bd35ce4fc04,0x110101001210,[.raw 2 0x35ddf77 10 0x12f0201320131012e06]⟩,⟨2,0x10c6e18a2b55ec4b898,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x1dea10d0e3967e0d920,0x1001010121110,[.raw 2 0x1f77757 10 0x1310203020106013402]⟩,⟨2,0x80d3efdf58586a7374,0x1021010101110,[.raw 2 0x1f77757 8 0x137020904013402]⟩,⟨2,0x16fb2ef63af054af48,0x1001010111201,[.raw 2 0x1f7757d 12 0x1320131012e020308013002]⟩,⟨2,0xbfec31424d7d6e8290,0x101101210001,[.raw 2 0x375ddfd 27 0x5390a38053405320a2e052b0a22021d02190412020e1417013702]⟩,⟨2,0x2bcbe8b237180dc78bc,0x121101010001,[.raw 2 0x375ddfd 8 0x134020904013702]⟩,⟨2,0x507c41d01f90d9664fc,0x110110201100,[.raw 2 0x35d7f5f 14 0x13901370134060132012e012d06]⟩,⟨2,0x11d8daf3f81abee3814,0x1010010201110,[.raw 2 0x1df7f57 27 0x1370205390a38053405320a2e052b0a22021d02190412020e1417]⟩,⟨2,0x1adb9dbb536240b1324,0x111011000211,[.raw 2 0x3575ff5 27 0xf391435052f0f2e052b0a23041d021c021a080e040d3217012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2468.length) := [(0x1b7ef083a298940e8a8,3,40),(0x182463438c93efd633c,3,41),(0x8dc36a5efa61b006a8,3,42),(0x555e666ff674e8ccc58,11,17),(0x38897fd97125aff6098,13,13),(0x2c05bdf932a3b016458,13,18),(0x7c7b7796c46cb38d3c0,13,36),(0x26360137d1fffc434a0,13,45),(0x254ce5263a013957950,14,14),(0x1791a154d23144e2dec,14,43),(0x227243dd37305acc958,14,44),(0xc079d66884719e4870c,16,43),(0x1335ebfd56d4101a0,16,47),(0xda007773a19b5e60908,16,49),(0x8aadd878ccb4ccc90b8,16,51),(0x71bbd1ab23d221404cc,16,54),(0x30cfc1aae3d62b1fa48,16,55),(0x2193720ba852fc4a52c,17,43),(0x84baaf1d0f1e488bc8c,18,44),(0x983ceb03cf3d29615cc,18,47),(0x21f23507ee491ff7420,20,35),(0x9968a90fff1df4e88,20,40),(0x86d58d5119eb3406bd4,20,54),(0x5e269e5fe759aea5114,20,55),(0x9c08bacc1415666230c,22,57),(0x155e51a4c22a39acd8,24,25),(0xabd046e07daf8f6a8,24,35),(0x47471243605cec6f78,24,40),(0xd54d4b0e56f8ffd5220,24,43),(0x36f5ce995e7f8d9c5f4,24,55),(0x890dab80eb6ad05560,25,25),(0x17d8f3892450942b580,25,29),(0x748d81bbee0cb98eadc,25,45),(0x923bda540f529399290,25,56),(0xc0dd70359401595cac,26,44),(0x2f73a1db3ee7acfd12c,26,50),(0xb2e2c9a5e00621897f8,29,35),(0xe979dc71f971bbd2c0,29,40),(0xea5fe5dd075bb501330,29,43),(0xd5d019cfdc9b2b5c34,29,46),(0x231051b95e3aebbb630,29,51),(0x1079a454581c52b4d4,29,52),(0x4a9f1028dc6ad30e924,29,54),(0x68bbd5b9eef86920da0,29,56),(0x4d3afff1b2773414dac,31,45),(0x18b1baafc756666193e8,32,36),(0x1237cbd46e6a5cbc6f0,32,48),(0x4e3aa190c81f7fdf58,32,52),(0x7164c2d86ebd699a9a0,33,36),(0x89cc17e6506fc886984,33,43),(0xc3d6db16b403fa9152,33,51),(0x4c95c64871d927d19850,35,50),(0x303a97978260246b0d14,35,57),(0x2f548262d36d9b2400,38,50),(0x18f26990db2276dbda,38,52),(0x10f8d48aea75e3cc0e,39,45),(0x20210356355eb221f76,39,48),(0x66265c3fe9cd31ae82,39,52),(0x108049409c7594b7f36,39,55),(0x61392c8408ba439ed0,39,56),(0x1e7a1faf71859eb866d,40,51),(0x1dcfe880d1a6a4d80aa,40,55),(0x6e8df20a70bcecbd32,40,56),(0x2048bfff53d2ee32f72,40,57),(0x135c6d460b53b09b271a,43,44),(0x1858fe144e8a5996554,45,57),(0x3c8aa72a429c6a683b2,48,48),(0x28c03574ace94e439a6e,49,50),(0x12e3be76fb471c24ace,50,54),(0xddf2e7356c9ef62e055,51,51),(0x1372fc0cda30f533ffc4,56,56),(0xbc21550f90e50f040e8,56,57)]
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
theorem conclusion : AffineWireTree.Solves t2468 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2468

namespace W113Vega13.C00.N2470
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2470
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2470.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1ccd4,0x1102111000,[.raw 2 0x3f5f57f 10 0x138020304012e020c04]⟩,⟨2,0x18cd3,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13802012e020c020306]⟩,⟨2,0x58cef,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020135020b04]⟩,⟨2,1650,0x101102110000,[.raw 2 0x375f5ff 12 0x138020b040136020c020306]⟩,⟨2,0x1c6f9,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201310203020006]⟩,⟨2,126,0x1001200111001,[.raw 2 0x1f7f57d 8 0x132020130020704]⟩,⟨2,15435,0x1001210111001,[.raw 2 0x1f7757d 8 0x132020704013002]⟩,⟨2,49048,0x120101010001,[.raw 2 0x37dddfd 8 0x134020137020904]⟩,⟨2,34530,0x110101020001,[.raw 2 0x35ddffd 10 0x1340201310203020106]⟩,⟨2,96580,0x121101010001,[.raw 2 0x375ddfd 8 0x134020904013702]⟩,⟨2,74804,0x1020010101110,[.raw 2 0x1ff7757 8 0x137020134020904]⟩,⟨2,12599,0x1010010201110,[.raw 2 0x1df7f57 10 0x137020138020b020006]⟩,⟨2,15438,0x1110010201110,[.raw 2 0x15f7f57 10 0x137020b040138020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2470.length) := [(1406,0,0),(1069,0,1),(1554,0,2),(1458,0,3),(2050,0,4),(199,0,5),(1612,0,6),(573,0,7),(1569,0,8),(1402,0,9),(1781,0,10),(1425,0,11),(559,0,12),(859,1,1),(1476,1,2),(1427,1,3),(1287,1,4),(1901,1,5),(1429,1,6),(1784,1,7),(1319,1,8),(1457,1,9),(1368,1,10),(1503,1,11),(1802,1,12),(713,2,2),(1475,2,3),(1464,2,4),(1466,2,5),(1554,2,6),(1488,2,7),(1411,2,8),(1433,2,9),(1544,2,10),(1516,2,11),(1465,2,12),(738,3,3),(1497,3,4),(1506,3,5),(1494,3,6),(1508,3,7),(0x13f309,3,8),(1495,3,9),(1494,3,10),(1500,3,11),(1526,3,12),(0x78475,3,15),(0x6b653,3,18),(0x321dc,3,20),(0x26c4a,3,24),(43568,3,29),(0x32d30,3,33),(23254,3,38),(6223,3,39),(0x25592,3,48),(0x1750c8,3,51),(1073,4,4),(673,4,5),(1570,4,6),(887,4,7),(1385,4,8),(1392,4,9),(1527,4,10),(1448,4,11),(1405,4,12),(1460,5,5),(1245,5,6),(2537,5,7),(1461,5,8),(1676,5,9),(1163,5,10),(1497,5,11),(2260,5,12),(751,6,6),(1297,6,7),(1529,6,8),(1412,6,9),(1531,6,10),(1472,6,11),(1329,6,12),(1100,7,7),(1504,7,8),(1620,7,9),(1250,7,10),(1455,7,11),(1954,7,12),(0x394bad,7,36),(0x274e49,7,50),(0x2ccae,7,56),(809,8,8),(1558,8,9),(1585,8,10),(1504,8,11),(1270,8,12),(782,9,9),(1421,9,10),(1479,9,11),(1531,9,12),(810,10,10),(1483,10,11),(1112,10,12),(742,11,11),(1440,11,12),(0x7dd7b,11,21),(41786,11,27),(0x6616f,11,30),(0x20fee,11,33),(1197,12,12),(83293,13,18),(0x1f6deb,13,36),(19376,13,40),(0x22530,13,43),(0x3dbee,13,45),(0x4e7f1,13,50),(12384,16,25),(19112,16,40),(0x41cad,16,43),(0x2eb05,16,45),(0x4fb5c,16,54),(0x3463d,16,58),(54014,24,25),(0x3610c,24,35),(9038,24,40),(0x5aa9a,24,43),(0x18a2c,24,58),(19496,25,29),(76936,25,50),(0x1d1b9,25,56),(3670,28,56),(14472,29,40),(0x41307,29,43),(0x1fe06,29,45),(81437,29,56),(0x2bed7,29,58),(0x44f35,31,56),(0x2e0dd,32,56),(0x90e8f,34,58),(50182,35,39),(0x3523ea,35,50),(0x1e65b,35,56),(36389,36,39),(0xac28a,36,43),(0xdc71c,36,46),(0x14830a,36,47),(0x106ab3,36,51),(0xe4858,36,55),(0x5770e7,36,58),(11995,39,45),(4863,39,46),(2981,39,47),(20878,39,54),(1542,39,57),(10440,40,43),(6784,40,45),(6382,40,50),(52514,40,58),(0x92193,43,43),(0x147163,45,58),(50720,50,51),(0x1f2cf1,50,58),(0x5471f,51,56),(0x1e406,54,56),(0x78c9d,56,56),(0x18e9a,56,58),(56513,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(46,![21,4,-3,0,-30,26,-12,15,8,12,2,0,-40]),(2174,![3,-11,7,0,-40,6,4,13,23,4,18,0,-35]),(1089,![39,-13,1,0,20,-40,6,-28,2,-5,10,0,-25])]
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
theorem conclusion : AffineWireTree.Solves t2470 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2470

namespace W113Vega13.C00.N2472
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2472.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xba4ef4995d43333118a8930,0x1001010121110,[.raw 2 0x1f77757 10 0x1310203020106013402]⟩,⟨2,0x28883e19018b960de2213e3a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xa46ecbcadbf558c2ece4e98,0x1001010120110,[.raw 2 0x1f777d7 8 0x131020104013302]⟩,⟨2,0x83ef42fa711da72ef1e91c5c,0x120101010001,[.raw 2 0x37dddfd 8 0x134020137020904]⟩,⟨2,0x108bb9b8a92fa611010564ba,0x110101021001,[.raw 2 0x35ddf7d 8 0x133020131020104]⟩,⟨2,0x1c6ff9682a6dd105587c07b8,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013a02]⟩,⟨2,0x34101e388d813541ca2e64be,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013a02]⟩,⟨2,0x446c87efd5f63494813163e,0x100100111200,[.raw 2 0x37df57f 17 0x12b0205390a35052c02170214060e140d]⟩,⟨2,0x36d2a36b0deef56e30bf09ca,0x2100110101100,[.raw 2 0x37d775f 8 0x13b020139020904]⟩,⟨2,0x22f8a01ae41d2d1631832b14,0x1100210101100,[.raw 2 0x17f775f 31 0x13b020f390f381436053505330a320221161d021a0418021708140a033c1b]⟩,⟨2,0xece157c1868cc33fdfd9f2a,0x1102111000,[.raw 2 0x3f5f57f 29 0x138020304233b2339232e0421021f0419021502120210040f140e5517]⟩,⟨2,0xf5b5f992403a74ce3029146,0x101101210000,[.raw 2 0x375ddff 29 0x138020b041e3b373905371936322b01280a220c1f0a192a1608106e17]⟩,⟨2,0x19632e7bec49a453fa9c222e,0x1001010110200,[.raw 2 0x1f775ff 10 0x131020132012f012e06]⟩,⟨2,0x117e1b41dd24897f7879a3dc,0x101101210001,[.raw 2 0x375ddfd 12 0x1380132012e020b08013702]⟩,⟨2,0x19a1c8c300564e93727fd5f4,0x101102110000,[.raw 2 0x375f5ff 33 0x138020b04323b5f3964360532142c0127081f0a18081708161c0e02a20301a519]⟩,⟨2,0x15dea22f4d36507c929ccea0,0x1100110101200,[.raw 2 0x17d777f 12 0x13b0201390135012b020908]⟩,⟨2,0x4971b7b7284b74688418ff52,0x110101000210,[.raw 2 0x35ddff7 12 0x1300201320131012e020308]⟩,⟨2,0x1669468c57bc5a93136e83c4,0x110101001210,[.raw 2 0x35ddf77 10 0x12f0201320131012e06]⟩,⟨2,0xd0f3d4535c17329c3f1efbe,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x12c79f7afbeb606a6d71133a,0x1001010110201,[.raw 2 0x1f775fd 10 0x1320131012e06012f02]⟩,⟨2,0x729610af255672824bf5d0,0x1001210111001,[.raw 2 0x1f7757d 8 0x132020704013002]⟩,⟨2,0x471f14bbafb3aff0591a7d2,0x1001200111001,[.raw 2 0x1f7f57d 8 0x132020130020704]⟩,⟨2,0x1309a3011f52709c23b9a39a,0x1110012000111,[.raw 2 0x15f7fd5 29 0x233b2339232e0421021f0419021502120210040f140e55170138020304]⟩,⟨2,0x2d5291a2367116f4c5da62,0x2111011000011,[.raw 2 0x3575ff5 6 0x13a02012c02]⟩,⟨2,0x4b6223697e9178475e57310,0x1110010200111,[.raw 2 0x15f7fd5 23 0xa3b0a390f2e282202160213020f040e19110138020304]⟩,⟨2,0x4d9def047183b3733abc69e,0x1010010201110,[.raw 2 0x1df7f57 12 0x1370201380132012e020b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2472.length) := [(0x812122129e4d8b3de1a99d0,3,38),(0x29bde79d04a46578e3c5dc4a,3,40),(0x43cd8c11c99a89924aa79120,3,41),(0x3d2d4ba70053175acabe5310,13,18),(0x141fd541158f062893659f8f6,14,58),(0x37712196f3f17b1615335c56,15,59),(0x2dcd7c8837be3e42737fe0c4,16,44),(0x2a6123efd1df035a3d29753a,18,43),(0x1f550443b4776455fc0abd12,18,45),(0xfb227a55faafe84b974e6a2e,19,43),(0xc741106efda8443096e7d0a4,20,35),(0xa278fe78af781abeffdd7168,20,56),(0x888adeb019a370daed0a5cc4,20,59),(0x197f7aeb32481b9f848cbb68,21,56),(0x72721b11c9edcab63b0afcdc,22,22),(0x8b190635f24f541a2d21b52,23,54),(0x32cf8645dc8ba0eddfd336f6,23,55),(0x3fb30f259a7c7aca03be3d0,23,56),(0x14edc0ea7be28e24c35b220,24,25),(0x986ce74b1d03cb1782c0093c,24,34),(0x8a8185ce754c24970773f7dc,24,35),(0x36f29e34b8ced25569c965e8,25,45),(0xc175e3cf4a8193031c7830c,25,49),(0x509c179d752154e856dc7f14,25,57),(0x512f17e9216f5115b4996042,26,59),(0x72681ccb1b239d166fe99430,27,35),(0x64617907c6983a2991af718a,28,56),(0x2ddcdbc2d4e15346b91afc54,29,32),(0xdbb9cde98784bec349afd474,29,35),(0x614a68b98917aa81bd93dc4,29,40),(0x30ff1dcd361066dac42fc5ee,29,43),(0x1319e58294fcaf558988121a,29,45),(0xe88d46c572d8299ba94ed68,30,44),(0x250ba7f107059e563a4a5ff6,30,54),(0x333aa03451f1ef9fb8572312,30,57),(0xe62c3b73b0ecf47b6fdc4760,31,43),(0x4646a1f527deb72f6113e864,32,36),(0x85a7e5adefd789c62d836052,32,51),(0x23cee536bbab03c8b7bcd10,33,43),(0x55a67d04b491348c3b173968,33,57),(0xba20ca096b24fb39428aea2,34,38),(0xb72dff0ccf0a20fa91c8c86,34,40),(0x1a2782eb6d6cfb4db73b8cc38,35,50),(0x1b0cc832ae7483581b59d288,36,38),(0x14401c3082cbe03156989f70,38,50),(0x6245b0f58741f42459300a7,38,56),(0x1575d9c819b97bd71612a5b1,38,59),(0x8b61c225c91ddfe5ce1d08,39,39),(0x22ba61602d5a471b662d5cd2,39,47),(0x1eb7726663818e967f062425,39,54),(0x7e01107981c0857f7fa7e7a,39,56),(0x5d7c1316fafdb5292887de,40,51),(0x6f92d4fca5dba4d1a31e072,40,54),(0x13a08bf5e97890cc9228ba0,40,56),(0x970ac2017cd14cddde1f36c,41,49),(0xf95c7f4f15304716fd8aebf,41,54),(0x139a9f58b4a87b9c12992e8a,41,56),(0x8060627596e9e6b1e7bfd10,41,57),(0xdabeb3a77ecdd1d5b6081de,42,43),(0x4ceb56049f50bb5edca72a,42,49),(0x85db325757f013b3f3b2848,42,54),(0x5b7ed9b02c8b83c09941dc6,42,55),(0x338eb809f6828314f4b51a1,42,56),(0x33683eab651c3531e4c01a,45,45),(0x7a3837fb0549f6503c5010a1,56,56),(0x30d3d501c7f55c1fab315244,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2472 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2472

namespace W113Vega13.C00.N2473
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2473
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2473.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1e406a69c9a9c07956ce,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x48bbef7bf2b424c71768,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c02013b020b020706]⟩,⟨2,0x3fe4b438bfef4fea616c,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13802012e020c020306]⟩,⟨2,0xbca86f7df170195fadc,0x1101210000,[.raw 2 0x3f5ddff 12 0x1380201370132012e020b08]⟩,⟨2,0x2a6f9cae1c75d54e7568,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x138020c04012e020304]⟩,⟨2,0x4eda960a3be94effdab0,0x1102111000,[.raw 2 0x3f5f57f 10 0x138020304012e020c04]⟩,⟨2,0x1abf962f58597024c892,0x110101020001,[.raw 2 0x35ddffd 10 0x1340201310203020106]⟩,⟨2,0x9e3a6f93f612a4b215c2,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c020704013b020b04]⟩,⟨2,0x191eb887cfd4612864a,0x120101010001,[.raw 2 0x37dddfd 8 0x134020137020904]⟩,⟨2,0x2df9c4e72acf72f95818,0x101101210001,[.raw 2 0x375ddfd 12 0x1380132012e020b08013702]⟩,⟨2,0x8aaacf8be1a610c6c40,0x1010010201110,[.raw 2 0x1df7f57 12 0x1370201380132012e020b08]⟩,⟨2,0x29d2d2f1d38885a991ae,0x110101001211,[.raw 2 0x35ddf75 10 0x132012f012e06013102]⟩,⟨2,0x272471ffefc98f5b508,0x1100110121100,[.raw 2 0x17d775f 10 0x12c020b020706013b02]⟩,⟨2,0x131cb9445c58b0927f24,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x66b768befa86c11e80f6,0x110101000210,[.raw 2 0x35ddff7 12 0x1300201320131012e020308]⟩,⟨2,0x2b63d86c946e89dadf1c,0x110101001210,[.raw 2 0x35ddf77 10 0x12f0201320131012e06]⟩,⟨2,0x372b30bf7bee4ec3b440,0x1211011000011,[.raw 2 0x1d75ff5 6 0x13a02012b02]⟩,⟨2,0x23aa35e1b6282fa1674a,0x1101100111002,[.raw 2 0x175f57f 8 0x132020b04013602]⟩,⟨2,0x64d8f5f428f3df0024d0,0x121101010001,[.raw 2 0x375ddfd 8 0x134020904013702]⟩,⟨2,0x2e7f968c603596b29f42,0x1110010201111,[.raw 2 0x15f7f55 12 0x1370132012e020b08013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2473.length) := [(0x60be90407630272a9ed8,3,16),(0x8857197f7a1df0fe0708,3,24),(0x8e715796278251d64c80,3,40),(0x22b739116db3b56298fa,3,50),(0x700caedcddd38ec0ce0,7,40),(0x2feca344feb92454d9dc,13,25),(0xcaa37183a3e01aadf4c4,13,36),(0x63db850374cb5cf76318,13,43),(0xa6d758c18b38b676a058,13,50),(0x190207f981f4a920d9ba0,13,58),(0x8ab4fdcfe8e2eef9c014,14,58),(0x51696ca9661fdee7eb24,16,25),(0x2818498f50f723afc024,16,35),(0x29009b5bf4f6969ea00,16,40),(0x2365269b428b6efd7b938,16,43),(0x95db72368662756a4226,16,51),(0x229346efa46757c7f061a,16,54),(0x13f79788cfb040212b1b2,16,55),(0x58b2a0e58a4a9e021a16,16,56),(0x17a13957d2b0d9dbd1f7e,18,43),(0x3b13a9282fc3005eaad4,18,47),(0x790ee9e6285778cf9586,18,57),(0x85bdeeecb9bf30b7eada,19,43),(0x758c61242fe431889f1a,20,43),(0x3bc7ae4cfc712547ca7a,23,43),(0x212bf9f4095ffc7d9010,24,35),(0x76759e1511c54c07928,24,40),(0x1676389e48a8f84cc6fa4,24,43),(0x5bf221225238dff20426,24,49),(0xaa24c5c6bf2e34c04842,24,54),(0xb10aa3807e7415ba86d6,24,55),(0x2bcad681a104fd5e562c,25,34),(0x4f3d06bb584d16fe7bfa8,29,35),(0xe9c26199ef75e32dccc4,29,45),(0x271ca5ec3864f35293c0c,29,51),(0x4ba25ca3c44adc420048,29,57),(0x10959c45bbc525db9088,30,36),(0x129c00ee9df44aae839e,30,56),(0x114d4c15e0323f0b646,31,40),(0x133603ccf03ab5dfe4690,31,52),(0xc14d6adb10ea1d9ed0e6,31,56),(0x12abe2d3291ff2806c464,33,43),(0x4a6eaaf8952afc4f9cde8,34,34),(0x332fe654994ea4cbceea,34,40),(0x1689648b4ac960d29d68,34,54),(0x1735f9c6d69687bfdaea,35,39),(0x73d7414a57c14236ff2f4,35,50),(0x2fedffded3295ee030ce,36,38),(0xa7460a32bc50e8829eb4,36,48),(0xebcffcd0851051db1e68,36,51),(0x22fad92a019536e9c086e,36,52),(0x7095c916f67f6562b5,39,39),(0x1c74348349eb2d6db1,39,40),(0x11cdd833106fdfd512f,39,47),(0x15d2b4960c9678db279,39,48),(0x2aabfce7dee290c1e55,39,54),(0x8d4659280eb805bc603,39,56),(0x904ca71d0b66b15f022,39,57),(0x2ba4a54c1c7438511c,40,40),(0x1d4b2094189a4cc05e65,40,56),(0x11e127951b0e492de331,41,43),(0xe3cdddc0fee63c4dc5c5,45,45),(0x6090a4c44640fa14efe8,45,58),(0xcc13642a546896162b75,47,47),(0x15c8de956aa5f90550a2b,48,56),(0x9b493596eb248afde558,49,49),(0x2743e9b7e0f7873443abc,49,50),(0x178c3b8448c415e231ee4,50,59),(0xf3951126fafb1825af0b,54,56),(0x368bccee2d0d40ffd51d6,56,56),(0x9f849789b85e84e6409d,57,58),(0x6bc20a821189252ca9af,58,59)]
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
theorem conclusion : AffineWireTree.Solves t2473 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2473

namespace W113Vega13.C00.N2477
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2477
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2477.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1502af890ea31660,0x110101000210,[.raw 2 0x35ddff7 14 0x130020134013301320131012e0a]⟩,⟨2,0x406dd22d60999f4,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1320131012f06012e02]⟩,⟨2,0x3445399e8f6c2830,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x91d295610839f04,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c0201350133012d020708]⟩,⟨2,0x3fbaead1fb3e81c4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1d89b3de8910000,0x1001010121100,[.raw 2 0x1f7775f 16 0x134013301310601350133012d022408]⟩,⟨2,0xf2b139d586a47d8,0x1001010101120,[.raw 2 0x1f7775f 12 0x1340201350133012d022408]⟩,⟨2,0x768f5b26c75333c,0x1001210111001,[.raw 2 0x1f7757d 8 0x132020704013002]⟩,⟨2,0xaf044d48f22623c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202012e02]⟩,⟨2,0x18097ef9aeef435c,0x110101010021,[.raw 2 0x35dddfd 12 0x1350133012d022408013402]⟩,⟨2,0x1af3321d0b67f5a8,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013402]⟩,⟨2,0x5c774af87acb0e8,0x110011000112,[.raw 2 0x35f5fd7 6 0x12e02013202]⟩,⟨2,0x14d0c53b7fdcb5d0,0x110100201100,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩,⟨2,0x1ae44399b95349dc,0x110110001120,[.raw 2 0x35d7f5f 10 0x136020132012e012d06]⟩,⟨2,0xfa95820c0b7c680,0x110110201100,[.raw 2 0x35d7f5f 12 0x1370207040132012e012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2477.length) := [(0x1cdde064ad4154b4,9,40),(0xdb241d0dedfd1e44,9,54),(0x6a311afcd8eab60,11,14),(0x13f38d362698093d8,12,14),(0x1195f0d5ea93078,13,14),(0xc2ff5595757c428c,13,44),(0xbee4ae42e31e460,13,46),(0x14fe74d7a0956af0,13,51),(0x2e156ef27109ece4,13,52),(0x211e1caa456f2890,14,34),(0x166a6d6a46b4efb20,14,35),(0x172cb79a7c198bf8,14,53),(0x44bfebfc54411784,14,54),(0x645a3bc0f88c510,15,55),(0xa02821ec74bd07b8,16,35),(0x3f6d3e176884dcac,16,49),(0x1a9c991de37f5fd90,16,51),(0x13b7a15b7a9ccf434,16,52),(0x1b28622bff86deb0,16,53),(0x9f49a87b4560110,17,54),(0x279e582b41cdda04,17,55),(0x1a8c46bf363aad80,18,35),(0x42b7ecca8cacc93c,18,44),(0xb083769220d1b6d8,18,45),(0x9f49a87b4560110,18,49),(0xb251d09827662b98,18,51),(0xeb0640623b081af4,18,53),(0x42a90a51c7f7f06c,19,51),(0x3192f2b2f623db14,20,55),(0x1621805088f6a668,23,23),(0x5916e5e4b6c901c,23,40),(0x5ac066c34446ac60,24,55),(0x75ba90eb61fb7a30,25,45),(0xcf1d1b735a76b44,25,48),(0x4981db9fbf91656c,25,49),(0x271388bca6ceb9d8,26,44),(0x3d00dcbdd8993a8,26,50),(0x38c619cf17cb8690,26,55),(0x65e361f39e97cc,27,40),(0x35437092f5bafd8,27,55),(0x326fad8cf330d9e4,28,54),(0x2186a254b6f7cec0,28,55),(0xab32b59fc94ddf8,29,31),(0xd46235f9b1d56c0,29,43),(0x5adb5870c43e9dc4,29,48),(0xe343b1803867c8e8,32,36),(0x2fb5292dd67e8648,32,50),(0x28aea8c673141dce,33,51),(0x4c021bf30c29e104,35,50),(0x103f1d7b952530,38,55),(0x8758ea887fa50fa,39,45),(0x6b312fef2b303b8,39,48),(0x5874f9b98d2f5ea,39,55),(0xf4e0771b268e2e,40,49),(0xa2e6164be92d431,40,51),(0x19fa7659b39c1d4,40,55),(0x1253136e1e6d38a,41,46),(0xa845a0d09a682a0,41,48),(0x4b5b7b5903a528e,41,49),(0x1402c63e4f6e11c,41,55),(0x3916c8d6da99da8,42,53),(0x8e34759b82a27fa,42,55),(0x1c5f3296a37ada52c,43,44),(0x9246f8884187fa46,43,45),(0x84bd61bc0f25638,43,47),(0x84bd61bc0f25638,43,50),(0xd92302e5cd8c66a,44,44),(0x1fb3c741d42e4afe,45,45),(0x5f3a11ceae5071de,46,50),(0x43e47aea5c989146,47,54),(0xb381df8c2e89194c,48,54),(0x1f7fc5e756138cc70,49,50),(0x150a9645c80477692,49,54),(0x26fca4330eae51ec,50,51),(0x2a5262f746b90533,51,51),(0x3652c53fa1f8664e,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2477 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2477

namespace W113Vega13.C00.N2479
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2479
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2479.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x16484a4877820eaec,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1320131012f06012e02]⟩,⟨2,0x420005a9327f0772,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020135020604]⟩,⟨2,0xa4b27fb1dcd8f2be,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c020538283714361e350a33052e0f2d052b01281e230620061d2d19]⟩,⟨2,0x14a4f2bbf92c8f448,0x100100121100,[.raw 2 0x37df75f 8 0x12b020137020a04]⟩,⟨2,0xa9025b9a6a7a234,0x110101000210,[.raw 2 0x35ddff7 12 0x13002013401330131020008]⟩,⟨2,0x192749490ac937ee0,0x110201000110,[.raw 2 0x35fdfd7 31 0x130020a3814370f3619350a3432320a2b02283224061a0619061806175a1b]⟩,⟨2,0x4a73d267fd629112,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013302]⟩,⟨2,0x4f1c6a743767e514,0x110101021001,[.raw 2 0x35ddf7d 21 0x1330205360f310530052d021d041a021902101411]⟩,⟨2,0x112bfa4a894d8c6e6,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202012e02]⟩,⟨2,0x3983c4f6fae2557c,0x1001010111021,[.raw 2 0x1f7757d 12 0x13701360132022308013002]⟩,⟨2,0x446ba2b9b1bf800c,0x1001200111001,[.raw 2 0x1f7f57d 29 0x13202323864374b361931019630322e322b012a032801270a1901af17]⟩,⟨2,0xa013949a1c52a97c,0x110110001120,[.raw 2 0x35d7f5f 8 0x13602012d020004]⟩,⟨2,0xf0567589ae4c79f6,0x20110101100,[.raw 2 0x3fd775f 12 0x1380201350133012d020c08]⟩,⟨2,0x3ee0748d4a1223c8,0x10210101100,[.raw 2 0x3df775f 12 0x13802013701320130020b08]⟩,⟨2,0x194c58b8980a04ce4,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13802012d020b020006]⟩,⟨2,0xa0f6c26f508e7b8,0x1101201010011,[.raw 2 0x177ddf5 12 0x13701320130020b08013802]⟩,⟨2,0xc7d625bf9ba13a4c,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013402]⟩,⟨2,0xd13ba1f16614f600,0x110101010021,[.raw 2 0x35dddfd 12 0x1350133012d022408013402]⟩,⟨2,0x7f198f4ee32c892e,0x111011000211,[.raw 2 0x3575ff5 8 0x135020604012c02]⟩,⟨2,0x4771e6f5529aca40,0x1011011020011,[.raw 2 0x1d75ff5 8 0x137020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2479.length) := [(0x13c8932d0b7cddeaa4,3,16),(0xdbeb695897e3c6fc,9,40),(0xddf23992ca61e6b4,11,14),(0x7cb0b8b7868bd7c80,12,14),(0x5e2c439233e1a7970,13,52),(0x619ee4e31c7cdfed8,14,35),(0x234f92dacfaed4464,16,35),(0x36b9e9ff8971e78ea,16,44),(0xff517820089d5b88,16,46),(0x5c233d7033fd9f5a2,16,51),(0x4c6942959ffc60714,17,43),(0x983c1af9285fda32,17,50),(0x10f7a29c575e82f76,18,44),(0x5456087e71382136,18,45),(0x79e6af1b74fef2f0,18,49),(0x33791c0dbddde4428,18,53),(0x1e2c34050d41f45c,21,54),(0x7d096d8f4e9cd80e,22,52),(0x98f77c0a39583a7c,23,34),(0x82b044212b26f4f30,23,35),(0x6968795ff02a0d424,23,45),(0x4d2b712349c7d3568,24,35),(0x6af772f1e90d0ac5e,24,50),(0x28839c8701c2ae3ba,25,43),(0x7b6bfacfdfe6b5e,26,43),(0x16c13440f95663c94,27,43),(0xb1cab6e6153b0e3c,27,50),(0xf922c3a35a91f14e,28,50),(0x56a24d07984b87b0,29,29),(0x596c1d35112cd46a2,29,48),(0x1cd8b5707a6855b88,29,50),(0xcde4926ddd215634,29,56),(0x208ee5e6ab7b7bd8e,30,48),(0x4247112685b3426a4,31,35),(0xda0abca0c2c70ad8,31,48),(0x4cd85785c0b909eb2,31,51),(0x2fc4da764e97972a4,32,36),(0x64c56f570913702a8,32,50),(0x1d10de7f5fe3dc9a0,33,43),(0x461217255a8e2918,34,49),(0x20254525aba757938,34,52),(0x4fa27d20c1bdcd028,34,55),(0x292cc637adaf580e2,34,56),(0x57ba662eb1dd4b4c,35,42),(0x3c2e38cdae657e43a,35,44),(0x41690ac865ba9b12a,36,47),(0x8eb86e405b3ef172c,36,53),(0x24a1a31017883e0f,39,45),(0x2b0584356b673dd4,39,48),(0x36f44f147fd341d4,39,56),(0x3e68dabf67857785,40,45),(0xb0a11e9f56e7970,40,48),(0x3058e67dec84f4cf,40,49),(0x11439f521635affb9,40,51),(0x22e98e7ae5043c88,40,53),(0x774bffc15657a145,40,55),(0x72cd888b1c180e76,40,56),(0x6efafb5cc509373ad,43,44),(0x4093e0e2c42fd7cf4,43,45),(0xea43d7de2571dcf2,43,50),(0xbe0a634dbd5843be,44,46),(0x413d54078f2b194e9,44,51),(0x8391430d58c53e133,45,45),(0xacbe0de6f12bba933,45,54),(0x6f5ec8ca9be017902,47,54),(0x2b0c36eca16384fa8,48,56),(0xe850bd6799ca88ef6,49,54),(0x6fe6bdc3e60bf6936,51,51),(0x1337e39b4bd305fa5d,51,55),(0x3cb38571531aef5ed,52,53),(0x3b8d4b6416e772f53,54,56),(0xb5042afd050f38f90,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2479 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2479

namespace W113Vega13.C00.N2481
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2481
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2481.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xee38c1756e7b5e3f920,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1b6da70b7963837fdf0,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c0201350133012d020708]⟩,⟨2,0xd1aa4c7aed748eac0ec,0x110010001211,[.raw 2 0x35f7f75 12 0x13902013201310130020608]⟩,⟨2,0xa6ae9c06139375dd874,0x110201000110,[.raw 2 0x35fdfd7 27 0x13002643919361935019632032902283224141932182817029315]⟩,⟨2,0x476182d2d5b78d229d4,0x110101000120,[.raw 2 0x35ddfdf 21 0x13002233919361e321e2d0128081a0c1902183711]⟩,⟨2,0x1c3ce7e59f008491740,0x110101000210,[.raw 2 0x35ddff7 14 0x130020134013301320131012e0a]⟩,⟨2,0x1b8b70fe38317737874,0x100100121100,[.raw 2 0x37df75f 8 0x12b020137020a04]⟩,⟨2,0x1493a98a71488d9d4e,0x1001010101120,[.raw 2 0x1f7775f 23 0x1340205390a330a30052c0a240a22041d0419020d1413]⟩,⟨2,0x3818c4ab9885e9922b6,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013302]⟩,⟨2,0x84099125d2b030c434,0x110101021001,[.raw 2 0x35ddf7d 21 0x1330205360f310530052d021d041a021902101411]⟩,⟨2,0x9a8ad0883e61541d430,0x1001010111201,[.raw 2 0x1f7757d 14 0x134013301320131012e0a013002]⟩,⟨2,0x48a45bfd74454785ce,0x1001210111001,[.raw 2 0x1f7757d 27 0x643919361935019632032902283224141932182817029315013002]⟩,⟨2,0x673a553dda34b741eec,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013402]⟩,⟨2,0x86865fdc6a90b8f2e7a,0x110101010021,[.raw 2 0x35dddfd 23 0x5390a330a30052c0a240a22041d0419020d1413013402]⟩,⟨2,0x383f6bc531a9174890a,0x1011011020011,[.raw 2 0x1d75ff5 8 0x137020a04012b02]⟩,⟨2,0x2d565736a9f54106198,0x111001020011,[.raw 2 0x357dff5 12 0x1350133012d06012c020704]⟩,⟨2,0x6262954e801639ca6ca,0x110110001120,[.raw 2 0x35d7f5f 10 0x136020132012e012d06]⟩,⟨2,0x9be86a943a970185754,0x110100121100,[.raw 2 0x35df75f 8 0x12b020a04013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2481.length) := [(0xae81448e50e669084,3,40),(0xea6611d2990c131bcfe,6,40),(0x54803170242c8db2d6e,9,40),(0x17be0cdd27d266f714b0,13,35),(0x27a2b89448b4116d90,14,16),(0x286d58c2e18143f78940,14,34),(0x28652d0a11d011595da,14,40),(0x3580c0c037dc5ea593e,14,45),(0x47c30c4e16ed200e5b8,14,56),(0x3135c25abb40f8089c7e,14,57),(0x96b235110ad88337794,16,22),(0x9402bf76e3b33411de4,16,35),(0x2d796cba56ccb326a08,16,44),(0x447ae32cca40b7a5df2,16,45),(0x10c13db05b839b43dbb0,16,49),(0x382db1724300735a3314,16,51),(0x23c1221834c46235c698,17,34),(0x88c63402d2ccd3568bc,17,57),(0x6e8c94b715bfdb13248,18,29),(0x242c4c88638a2ddcae84,18,45),(0x18d9a844487533a11646,18,48),(0x252bbee2c8b482c909a4,18,49),(0x41c5eb9b8e4ca647ce52,18,57),(0xa35fe2cdc050d370d12,19,51),(0x32fd6058f0da0d7d96c,20,35),(0x2fe6ac52e516b35812a8,21,34),(0x11d62f1c30aff376708,21,36),(0xf1aba2da072efed18,21,40),(0x1b86826cf22f262d44,22,39),(0xb38089337e2c0e0e304,22,56),(0x2223fb62860158216f0a,22,57),(0x1e17132a488a4d105f4,23,40),(0x14a62620b3856ea9acd8,24,43),(0x728dc3aa830179a5ac,25,29),(0x16e08a25cec8d5775f2e,25,45),(0x55a7a3670668faf0818,25,55),(0x3c1392923124ef268e,27,40),(0xb31879dfdd469484c0,28,36),(0x4fc151d6afc4fd04f50,29,36),(0x8868082d217401d788,29,42),(0x83d8301a37e5d905ddc,29,43),(0x5bba9a91eefe98677be,31,45),(0x648e712da1551db6774,32,36),(0x1c5e2e07ac5d7f059ca2,32,44),(0x1325835b42c94b126f6,32,56),(0x3ea6ea63d1af942624bc,33,48),(0x1ab29c521104b929f6a0,35,44),(0x2d59af8613353a3ad358,36,49),(0x2c230ddd574259d298d,38,44),(0x312bddad64b8e6bda83,38,50),(0x29cae4f5660446e6c1a,38,52),(0x5e4f73eb7a5b93aa6b,39,44),(0x197bf356777317738cb,39,45),(0xc1b3b15314903c91077,39,48),(0x4ada0daca4154e3efcb,39,49),(0x4fba94ee576dbbc25fc,39,52),(0x7a1d431bb1472ade2a6,40,47),(0x610efd9d8adf69da2df,40,50),(0x4a22822bc5c3459a4af,40,51),(0x40e54e0899f42de834,40,55),(0x6e6825bc3d9bb54a7d,41,51),(0x17ab770e20db7a51db5,42,48),(0x6add90dc67fb13071d,42,49),(0x1356728d93688d59f4a,42,53),(0x263c0385bdf4df92ce71,43,44),(0x3157ff40697a5b873bb2,43,50),(0x431d9fb47df228891dde,43,51),(0x793a7aa17017e8fd468a,44,56),(0x3febc47c4a7fd5d4683e,44,57),(0xdd48ee7c7293810c7ec,45,56),(0x17ec02e1fd31775b610,46,50),(0x62922f68651c8288668a,49,50),(0x1fedf889be433a4557fb,50,53),(0x47fda1a21a82fc62e887,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2481 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2481

namespace W113Vega13.C00.N2482
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2482
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2482.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x97a6f06b9dd91164,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1d9ef527f204df6e,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1320131012f06012e02]⟩,⟨2,0x153e4740e3d53158,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1390134013306012e02]⟩,⟨2,0x26da0ba7b003a11a,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1390201340133012e06]⟩,⟨2,0x6505bdc24d67d6c0,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x2a0f9bcda391ef74,0x110210001111,[.raw 2 0x35f7f55 10 0x1360132012e06013902]⟩,⟨2,0x634b667d5245e77a,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013302]⟩,⟨2,0xb307bc9301a4194,0x110101021001,[.raw 2 0x35ddf7d 21 0x1330205360f310530052d021d041a021902101411]⟩,⟨2,0x21864db0656720f4,0x1001010111201,[.raw 2 0x1f7757d 14 0x134013301320131012e0a013002]⟩,⟨2,0x401fb074adbd0a24,0x100100121100,[.raw 2 0x37df75f 8 0x12b020137020a04]⟩,⟨2,0x189f3753db13ed18,0x110210001110,[.raw 2 0x35f7f57 10 0x1360201390132012e06]⟩,⟨2,0x405ddf3b3c64dd3c,0x110110001120,[.raw 2 0x35d7f5f 10 0x136020132012e012d06]⟩,⟨2,0xe7e93f906254714,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013402]⟩,⟨2,0x81937658c9472946,0x112101010001,[.raw 2 0x35dddfd 10 0x1390135013306013402]⟩,⟨2,0xc4522aeb1373b96,0x111001020011,[.raw 2 0x357dff5 12 0x1350133012d06012c020704]⟩,⟨2,0x207ade2670cc6158,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x1390132012e06013602]⟩,⟨2,0x215dc04c1d1cd510,0x1011011020011,[.raw 2 0x1d75ff5 8 0x137020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2482.length) := [(0xd1dafc972ed7c5c,9,40),(0xd68e395874386a95c,10,36),(0xf23a107db2eab1a,10,40),(0xfa31933076f77306,10,56),(0x3f5c859a16307cd2e,11,51),(0x2e2b97b1afc369ab2,12,53),(0x395ad2a69971902fa,12,56),(0x3838737d1b0083f0,13,56),(0x3400bcda7b4ce854c,14,35),(0x3450926eeb007dc,14,40),(0xfd3d54db9bc01e92,14,51),(0x1cd8e4adfca0288c8,16,35),(0x19138cc8a0bda9760,16,51),(0xd6924bc77c0c0672,18,49),(0x1c8ac775c7480e30,18,53),(0x98586e47724d916c,22,35),(0x1604e13c3e5e5626,22,40),(0x2e05ffaa8c5f69ae,22,56),(0x51ce81477b342aec,23,35),(0x49c0310bc95bc2ea,24,43),(0x9990bf3e6680eb6e,25,54),(0x8e372b69558dfe64,26,35),(0x20bd7d180dbff952,28,43),(0xc8c5d1a8a7b6b8e4,29,36),(0x3c9da846425ce20,29,40),(0x80ebc02b91f428a8,29,48),(0xe0aa5de8d72743b4,31,35),(0xfbb3bf9c7271cb58,31,54),(0x135fe9e5b58cec0c,34,38),(0x7e808ddba6b749d06,34,48),(0x462d7c0fb5ffcae5e,34,49),(0x563ae11ab5dffdcd8,34,53),(0x6a5e5d718a08fbc,35,42),(0x532e72dc524b36902,35,44),(0x73aac29ab0983a7e0,35,50),(0x1e93969887d5d7864,35,55),(0x6b9b4a9bae1f019e,35,56),(0x659cb9a5f85d591c,36,45),(0x92355f92de878e45c,36,49),(0xb119114b98e80799c,36,51),(0xb048fa050a858344,36,53),(0x1ae066d766747c16e,36,54),(0x1bb3437413421334,39,48),(0xe798a994f3ab3e4,39,54),(0x19f36dab657bf3b4,40,45),(0x9ff3e8070a6d3bb,40,47),(0x20b3e0c93bace60d,40,49),(0x9bd229400af23eb,40,50),(0x5cef5c53c5a9242f,40,51),(0x112e64c884e183cc,40,53),(0x38529243335db973,40,57),(0xbb497a868984e15,42,48),(0xa55ec11096bff6,42,53),(0xe7bb950ef6bfd8a1,43,43),(0xa25e28eb0887eb6a,43,44),(0x1d45fbe4b5cc5ec7,43,48),(0x52a9205b309e2feef,43,51),(0x32761041c02325ecb,43,57),(0x2e41c01844e28a015,44,44),(0x1fa380e1792629fd,44,53),(0x3a46cf16ca9f41615,44,54),(0x4a9d6125c1f6fcaef,44,56),(0x2a932d30e165bb42e,45,45),(0x9b4e0792af07a34a,45,52),(0x131116091e4b15066,48,48),(0x178d10beb2e570781,48,53),(0xa3a0a9b5b3e657a1,48,57),(0x22c0b0a9ff38d1856,49,50),(0x50592c33182e06a6e,49,52),(0x2b98d0a5f234fef9,50,53),(0x3bcef66d720ef8338,52,54),(0x28a3d0e2fe6dc11e7,53,56),(0x19b7a8ebab9a6cfdd,54,55),(0x2765bcdf278adf72,54,56),(0x1a980176b0f92d05d,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t2482 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2482

namespace W113Vega13.C00.N2484
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2484
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2484.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3e649,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,20626,0x111001020011,[.raw 2 0x357dff5 12 0x1350133012d06012c020704]⟩,⟨2,15211,0x110101021001,[.raw 2 0x35ddf7d 8 0x133020131020104]⟩,⟨2,27389,0x110102000110,[.raw 2 0x35dffd7 12 0x13002013601340133020708]⟩,⟨2,2112,0x110101000210,[.raw 2 0x35ddff7 14 0x130020134013301320131012e0a]⟩,⟨2,67083,0x111011020011,[.raw 2 0x3575ff5 12 0x1350133012d020708012c02]⟩,⟨2,0x1aa5b,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013602]⟩,⟨2,39118,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,12422,0x1001012111001,[.raw 2 0x1f7757d 12 0x13601340133020708013002]⟩,⟨2,78240,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013302]⟩,⟨2,81364,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013402]⟩,⟨2,75824,0x110101010021,[.raw 2 0x35dddfd 12 0x1350133012d022408013402]⟩,⟨2,22759,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013602]⟩,⟨2,2077,0x1010110120100,[.raw 2 0x1dd77df 10 0x1310224020a06013702]⟩,⟨2,48830,0x101001021011,[.raw 2 0x377df75 10 0x1370201310224020a06]⟩,⟨2,30604,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,68839,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13602012f020704]⟩,⟨2,42796,0x1001001110002,[.raw 2 0x1f7d5ff 12 0x13602013501340133022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2484.length) := [(4573,0,0),(10435,0,1),(9369,0,2),(8835,0,3),(10949,0,4),(9295,0,5),(9296,0,6),(9952,0,7),(10216,0,8),(9829,0,9),(9106,0,10),(10088,0,11),(10534,0,12),(4432,1,1),(10298,1,2),(10738,1,3),(9264,1,4),(10150,1,5),(10577,1,6),(9373,1,7),(9741,1,8),(9440,1,9),(10445,1,10),(9671,1,11),(9411,1,12),(4731,2,2),(9394,2,3),(10566,2,4),(9477,2,5),(9536,2,6),(9897,2,7),(10067,2,8),(9736,2,9),(9541,2,10),(10291,2,11),(10285,2,12),(4677,3,3),(10748,3,4),(9409,3,5),(8954,3,6),(10315,3,7),(10233,3,8),(9920,3,9),(9079,3,10),(10245,3,11),(10557,3,12),(4318,4,4),(10178,4,5),(10457,4,6),(9535,4,7),(9005,4,8),(9540,4,9),(10747,4,10),(9646,4,11),(9485,4,12),(4935,5,5),(9516,5,6),(10113,5,7),(10274,5,8),(10220,5,9),(9399,5,10),(9772,5,11),(9788,5,12),(4712,6,6),(9954,6,7),(10059,6,8),(10097,6,9),(9254,6,10),(9878,6,11),(9976,6,12),(4977,7,7),(9926,7,8),(9859,7,9),(10068,7,10),(9712,7,11),(9764,7,12),(4807,8,8),(10229,8,9),(10192,8,10),(9485,8,11),(9053,8,12),(5090,9,9),(9851,9,10),(9469,9,11),(9261,9,12),(4588,10,10),(10030,10,11),(10410,10,12),(0xe254e,10,36),(4935,11,11),(10128,11,12),(0x6a9e1,11,22),(0x2be041,11,34),(0x46547,11,50),(0x38c490,11,51),(5241,12,12),(0x531809,12,35),(0x2851f,13,34),(46970,13,50),(0x7abed,13,52),(64288,13,54),(0x2dc78,13,55),(0x3a567,14,48),(35016,16,48),(0x35aef,16,53),(34270,17,48),(0x18ad8,18,48),(0x4cb2a,19,48),(22910,22,40),(81506,22,48),(1312,24,40),(7148,25,40),(0x1a2b1,28,48),(9872,29,40),(0x1951a,29,55),(0x2d0bf,30,48),(0x1aa08,31,51),(0x57d71,31,53),(13292,32,40),(0xaca56,34,49),(0x93323,34,52),(0x1ec1e,34,55),(0x2655f6,35,36),(19089,35,39),(43732,35,50),(0x76b78,35,52),(0x8d4ad,35,53),(0x1ed2fe,36,45),(0x362d3f,36,49),(0x7769f8,36,51),(0x1cf5be,36,53),(0x15078d,36,54),(12097,39,49),(7281,40,44),(6423,40,45),(31478,40,49),(47240,40,51),(17114,40,54),(13685,40,55),(2302,42,48),(0x2e170,43,43),(0x11d589,43,44),(0xa1375,43,45),(0x42efc,43,52),(0x1f524,43,55),(0x9d793,44,55),(0x2de28,45,55),(0x26a39,46,53),(36212,47,48),(0x31f7e,47,53),(0x7b04c,48,53),(0xeddc5,49,50),(0x86c91,49,54),(0x358e3,49,55),(0x320a2,51,55),(0x3825f,52,53),(0xfca6e,53,54),(0x34095,53,55),(0xef0ab,54,54),(0xbbb28,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1507,![9,2,13,10,10,-17,-7,-4,-24,-28,6,19,40]),(402,![35,-31,21,36,-40,17,25,-10,-19,-7,31,-10,-19]),(693,![24,-13,-9,-40,13,-4,17,-17,-11,3,4,-7,3]),(1320,![17,40,-9,-8,-18,0,-10,16,-34,23,9,11,-7])]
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
theorem conclusion : AffineWireTree.Solves t2484 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2484

namespace W113Vega13.C00.N2485
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2485.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x270f6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x25247,0x1020110101100,[.raw 2 0x1fd775f 14 0x137013401330601350133012d06]⟩,⟨2,0x1a1a6,0x110102000110,[.raw 2 0x35dffd7 12 0x13002013601340133020708]⟩,⟨2,27365,0x110102001110,[.raw 2 0x35dff57 8 0x12f020136020704]⟩,⟨2,1410,0x110101210001,[.raw 2 0x35dddfd 33 0x7d377d3601fa330196307d2e7d2b0329022802ac220a1d281c3c1902f719013402]⟩,⟨2,8376,0x110101010021,[.raw 2 0x35dddfd 12 0x1350133012d022408013402]⟩,⟨2,86774,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013402]⟩,⟨2,91319,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1320131012f06012e02]⟩,⟨2,5435,0x110101021001,[.raw 2 0x35ddf7d 8 0x133020131020104]⟩,⟨2,0x1c8d3,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013302]⟩,⟨2,18806,0x1001010120110,[.raw 2 0x1f777d7 8 0x131020104013302]⟩,⟨2,13243,0x1001012110001,[.raw 2 0x1f775fd 8 0x136020704012f02]⟩,⟨2,8900,0x1001010111201,[.raw 2 0x1f7757d 14 0x134013301320131012e0a013002]⟩,⟨2,11679,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013602]⟩,⟨2,60787,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13602012f0222020706]⟩,⟨2,42375,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13602012f020704]⟩,⟨2,17652,0x1001001110002,[.raw 2 0x1f7d5ff 12 0x13602013501340133022408]⟩,⟨2,36489,0x111011020011,[.raw 2 0x3575ff5 12 0x1350133012d020708012c02]⟩,⟨2,33401,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2485.length) := [(7684,0,0),(16247,0,1),(15508,0,2),(15898,0,3),(16278,0,4),(15475,0,5),(15899,0,6),(15613,0,7),(16075,0,8),(16600,0,9),(15536,0,10),(15808,0,11),(15512,0,12),(7647,1,1),(16283,1,2),(15789,1,3),(14829,1,4),(16390,1,5),(15796,1,6),(16068,1,7),(15978,1,8),(15305,1,9),(16323,1,10),(15689,1,11),(15521,1,12),(7681,2,2),(15742,2,3),(16298,2,4),(15516,2,5),(15960,2,6),(15639,2,7),(16015,2,8),(16476,2,9),(15604,2,10),(15834,2,11),(15492,2,12),(7885,3,3),(15948,3,4),(15859,3,5),(15826,3,6),(15835,3,7),(15790,3,8),(15840,3,9),(15794,3,10),(15792,3,11),(15854,3,12),(0x381d8,3,50),(0x1bd5e,3,51),(0x9a335,3,53),(7279,4,4),(16703,4,5),(15784,4,6),(16135,4,7),(16318,4,8),(15478,4,9),(16416,4,10),(15464,4,11),(15148,4,12),(7641,5,5),(15863,5,6),(15699,5,7),(15519,5,8),(16064,5,9),(15453,5,10),(16129,5,11),(16460,5,12),(7919,6,6),(15849,6,7),(15709,6,8),(15670,6,9),(15815,6,10),(15823,6,11),(15998,6,12),(7899,7,7),(15804,7,8),(16155,7,9),(15637,7,10),(15849,7,11),(15935,7,12),(7564,8,8),(15025,8,9),(15731,8,10),(16193,8,11),(16851,8,12),(7182,9,9),(16172,9,10),(16190,9,11),(17054,9,12),(7729,10,10),(15856,10,11),(15934,10,12),(7729,11,11),(15138,11,12),(0x22f2b4,11,53),(0x16cc9e,11,54),(0x18c135,11,55),(7159,12,12),(0x35801c,12,35),(0x3273b,12,44),(0x3d94a0,12,51),(0x19b889,12,52),(0x9034d,12,55),(29,13,43),(0x51820,13,52),(0x723e9,14,35),(0x67c9c,15,52),(0x3bbff,16,43),(0x5efb5,16,52),(35598,16,55),(0x22f01,18,54),(14622,22,52),(0xb6ca7,24,34),(16570,24,40),(0x2926c,24,43),(0x4f61a,24,45),(321,25,39),(5578,25,40),(37762,27,48),(7742,29,40),(90165,29,43),(3726,30,40),(23499,30,48),(920,31,39),(0x4b00d,31,48),(70780,33,52),(0x62aa2,34,49),(0x5950b,34,52),(0x380f74,35,36),(0x1b76c,35,40),(0x626e0,36,43),(0x23fbc,36,44),(0x289b78,36,49),(0x5116b7,36,51),(0x139bee,36,53),(0x45501,36,54),(75102,40,51),(9076,41,52),(0x4f58f,43,43),(0x68782,43,44),(0xaa73f,43,45),(0xc9649,43,47),(0xcb218,43,51),(0x25d44,44,44),(0x20060,44,46),(0x41f23,44,51),(0x1a516,45,45),(0x1a32e,45,50),(42835,46,47),(0x53c7d,46,50),(81425,46,51),(28483,46,55),(0x557da,47,53),(0x2b27a,48,48),(0x60467,48,54),(0x6dd9e,48,55),(0xe8a09,49,50),(38863,50,52),(0x73b63,51,51),(0x58bce,51,53),(0x3b53d,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1449,![11,2,10,0,12,-10,-4,1,-26,-33,0,16,40]),(753,![22,-31,20,0,-40,27,-3,12,3,-26,20,-8,-8]),(2926,![4,1,1,0,-1,-1,-2,0,-2,2,0,2,-2])]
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
theorem conclusion : AffineWireTree.Solves t2485 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2485

namespace W113Vega13.C00.N2486
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2486
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2486.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1c4f5b7d,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x82724f3,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013302]⟩,⟨2,0x4721166,0x110101000210,[.raw 2 0x35ddff7 12 0x1300201320131012e020308]⟩,⟨2,0x53afc5c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x135020904012e02]⟩,⟨2,0x5422f17,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013402]⟩,⟨2,0x370df26,0x110101010201,[.raw 2 0x35dddfd 14 0x133013201310130012e0a013402]⟩,⟨2,0x4c42d93,0x1001200111001,[.raw 2 0x1f7f57d 8 0x132020130020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2486.length) := [(0x617f2,0,0),(0xc3258,0,1),(0xc3256,0,2),(0xc30e7,0,3),(0xc303d,0,4),(0xc3240,0,5),(0xc338f,0,6),(0xc30c0,0,7),(0xc3084,0,8),(0xc2ead,0,9),(0xc317b,0,10),(0xc30a8,0,11),(0xc310d,0,12),(0x61873,1,1),(0xc2f78,1,2),(0xc3181,1,3),(0xc327d,1,4),(0xc3109,1,5),(0xc3090,1,6),(0xc3206,1,7),(0xc31b8,1,8),(0xc3443,1,9),(0xc317b,1,10),(0xc3218,1,11),(0xc3147,1,12),(0x6184f,2,2),(0xc317d,2,3),(0xc30f5,2,4),(0xc321c,2,5),(0xc31b3,2,6),(0xc3260,2,7),(0xc32eb,2,8),(0xc3324,2,9),(0xc311f,2,10),(0xc3115,2,11),(0xc2eef,2,12),(0x618b6,3,3),(0xc3144,3,4),(0xc320d,3,5),(0xc3160,3,6),(0xc3261,3,7),(0xc3353,3,8),(0xc30aa,3,9),(0xc3090,3,10),(0xe6d29a3e,3,11),(0xc2fc8,3,12),(0xb034acb7,3,34),(0x23cae6d5,3,36),(0x3b3b019,3,40),(0x26bad0fc,3,44),(0x405b19b6,3,49),(0x1cd960050,3,53),(0x6186a,4,4),(0xc31f4,4,5),(0xc31c1,4,6),(0xc3411,4,7),(0xc3469,4,8),(0xc3030,4,9),(0xc30de,4,10),(0xc2fb5,4,11),(0xc2f7a,4,12),(0x6186e,5,5),(0xc30fc,5,6),(0xc2f70,5,7),(0xc2ec0,5,8),(0xc3133,5,9),(0xc3216,5,10),(0xc328f,5,11),(0xc33d9,5,12),(0x6184b,6,6),(0xc30d7,6,7),(0xc2f0a,6,8),(0xc328d,6,9),(0xc3201,6,10),(0xc32a0,6,11),(0xc326d,6,12),(0x6170d,7,7),(0xc2e9c,7,8),(0xc3013,7,9),(0xc316d,7,10),(0x5bdd7ff0,7,11),(0xc357d,7,12),(0x28ebb69d,7,34),(0x4366f979,7,36),(0x2dd5276f,7,48),(0x618f1,8,8),(0xc3199,8,9),(0xc307f,8,10),(0xc3256,8,11),(0xc3471,8,12),(0x6166e,9,9),(0xc3210,9,10),(0xc3163,9,11),(0xc32e7,9,12),(0x84e6b4de,9,34),(0x618ba,10,10),(0xc3193,10,11),(0xc3140,10,12),(0x1d89196,10,40),(0x61885,11,11),(0xc2fc1,11,12),(0x4490dc7,11,13),(0x23c284e8,11,29),(0xd39c886f,11,35),(0x4644a20,11,45),(0xbc16d255,11,49),(0x35b29e23,11,51),(0x616e6,12,12),(0x551573a5,12,35),(0x63cec032,12,51),(0x199d23ce,13,34),(0x6929128,13,43),(0x9325d9d,13,50),(0x219fe8f6,13,52),(0x1cc044cb,13,53),(0xe926d56,16,35),(0x30c3ce87,16,52),(0x1345468,18,49),(0x6a84c32,20,52),(0x2b8af6,22,40),(0x4bde0a1,22,43),(0x186987,23,34),(0x65592c63,24,34),(0x4e54b74,24,52),(0xd5fbd7a,24,53),(0x73b1075,25,48),(0x332977,26,40),(0x2bb47f37,29,36),(0x607743,29,39),(0x62e9f3,29,40),(0x526f49d,29,43),(0x6ddc714,29,50),(0x71afb77,29,52),(0x20cbb230,29,53),(0x348228f,31,43),(0xe4388d6,31,48),(0x305d5a57,34,45),(0x700b40a6,34,49),(0x7d8d9d71,34,51),(0x8143eb,34,53),(0x1be77c712,35,36),(0x18239c2,35,39),(0xac0f5aa7,35,48),(0x11d083865,35,50),(0x8001f4a4,36,43),(0x6b1f9d55,36,49),(0x1d77dd383,36,51),(0x2912e53,39,51),(0x1c3a574,40,45),(0x4aece60,40,46),(0x10afba6,40,49),(0x2e06e2e,40,51),(0x1f83b591,43,47),(0xec65f9,43,51),(0x13bc7647,43,53),(0xd2fe8f0,45,50),(0xa4c96f4,49,50),(0x118c7da,49,51),(0xd0d091a8,49,53),(0x207fd2fa,50,51),(0x370df1f2,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1c98f,![16,9,16,14,27,-24,-21,-25,-34,-22,4,12,40]),(0x324d5f,![2,-3,1,1,-3,0,0,-1,-1,0,4,-1,1]),(0x1cc6e,![26,-24,19,11,-40,20,16,-11,-22,-8,14,0,-21]),(0x121b23,![35,-8,10,20,36,-19,-19,-2,-40,-14,-4,-3,16]),(0x2be9c,![7,2,1,-11,-20,14,-7,40,40,-13,-4,-19,-37]),(0x5a5dd,![22,-9,8,10,-40,4,13,6,-23,-1,32,10,-5]),(33336,![4,29,-21,6,29,-11,-13,-16,-20,-17,6,2,40]),(0x8c4ecd1,![1,0,0,-2,-2,1,2,0,-4,0,2,1,1]),(0x39ea4,![8,-4,-5,-19,-24,14,24,4,-40,0,21,9,9]),(0x211f76,![32,-22,-11,8,15,-4,-20,8,-15,40,-2,8,0]),(0x8f6b0d8,![0,1,-1,0,4,0,-1,-2,-1,-2,-2,-2,3]),(0x26571b,![15,3,-7,-1,-2,-2,4,-10,-40,15,14,19,13])]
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
theorem conclusion : AffineWireTree.Solves t2486 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2486

namespace W113Vega13.C00.N2490
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2490.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x8a7fbcbed292a4cc8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x28c98b6deb9342ed6,0x1001010111200,[.raw 2 0x1f7757f 12 0x13102030401320130012e06]⟩,⟨2,0x24ce5bf3f9f54d36e,0x1001010111201,[.raw 2 0x1f7757d 12 0x1320131012e020308013002]⟩,⟨2,0x1512308718de57c08,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0xa9e811d55a9e597a,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202012e02]⟩,⟨2,0x7ee0d88f785f0dc6a,0x1000010201110,[.raw 2 0x1ff7f57 26 0x1360232323231322e032a022832221e20281d1e1c0a1901af15]⟩,⟨2,0x143560dbf0daeb5ae,0x1000010101120,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩,⟨2,0x2d9bb97b346fac836,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0xb82cd3b741c857f6,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x2026e1e8a89db797c,0x111101010021,[.raw 2 0x355ddfd 22 0x12a01290128012701261421461d141a01af11013602]⟩,⟨2,0x79df8817ba88615a,0x111101210001,[.raw 2 0x355ddfd 26 0x32323231322e032a022832221e20281d1e1c0a1901af15013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2490.length) := [(0x43db425fe8813c8cc,3,13),(0x142006afda0a7857d4,3,14),(0x4ddb00b1869829744,3,36),(0x4ffdb16b38404c9374,3,44),(0x2f7cfe2f003a6076c4,3,50),(0x5c28dd70af1ccea24,13,13),(0x1fdfba824318e125c,13,18),(0xff3ec8cde5100d96,13,43),(0x1e6e625608fa8d91de,13,44),(0x325d9f3e80315a90a,13,50),(0xedbb9217fa646d08a,13,54),(0x31e98fd079f80a350,14,14),(0x2ec2304efb3af8a160,14,35),(0x35cd00bc6e441ae6,14,40),(0x470b4c498538bab4e,14,46),(0x12e37154f323a6f0e,14,53),(0xeefde5753c73ec02,15,54),(0x3fa49668442c482f8,16,54),(0x7997c1e1693517db0,18,35),(0x146e694a5a0091236,21,48),(0xc67ba47156e70758,21,53),(0x2532522433a5c1290,22,31),(0x14b74dd3374624210,22,36),(0x794df895a80a43b4,22,40),(0x270921149d19cb126,22,46),(0x3cd97d9c9a9757b7c,22,49),(0x16e38341f01756c54,22,51),(0x2013a506205a6316,22,53),(0x7565feae9d8ff492e,22,54),(0x23fd96ecdd46fb2c,23,40),(0x193f9a87f7a42d0d4,24,24),(0x2c9c0fe5ab6c8e62c,24,34),(0x8758242413c2125cc,24,36),(0x7760da389c37e6d2,24,40),(0xf2c7e74cad480e364,24,51),(0x43e2065bd408d5994,25,54),(0x21fb8f967bc4fb710,26,54),(0x551e11ea7abd623c,27,27),(0x145704efa6f2b9ad4,28,40),(0x386e2a9295b0c2b6,28,48),(0xb7f79eb47862fe55a,28,49),(0xa31dbc05c9e6b5274,29,44),(0x97c8e8022814d4d0,31,31),(0x7ab2323dccf23588e,31,46),(0x219ba7e64ff0236,31,53),(0x39c1ef4208c262d0c,32,36),(0x8aaef3aea9671198,32,40),(0x22d75de1d174a7ca4,32,43),(0xca89dc4f22b905a8,32,44),(0x5399b8a5054c3feb6,32,48),(0xe3c503a4e874b33e,32,50),(0x123b6f675518703c8a,32,54),(0x9c2a6a65d093260c,33,40),(0x17b76440564341408,33,43),(0xbaccf7955ca9c1cda,33,44),(0x2826170c4a83a1ede,33,50),(0x3f95f8a661302eb2a,33,54),(0x27b25416aafb0178,34,38),(0x38365b316199348636,35,44),(0x43a1ee6b04ee47dba,35,48),(0x811043b1c098db378,36,52),(0x1b277907fa182f1e,38,48),(0xad06f76baacebff,38,54),(0x9c4f8c537df0b30d,39,48),(0x174e2839bdb32a7,40,40),(0x15c8f5e8ba2e4c7cf,40,46),(0x2875395c2e477005,40,49),(0x69b9913e364686e1,40,50),(0xa00b357d02859db8,42,46),(0x2627ffd9fa851bd3,42,53),(0x30d5b4e3b5ad69b41c,43,44),(0x18d6f0e65eb8a9d0d9,44,52),(0x1f0351b1b5941925c,45,45),(0x2406637aaaa238a13,45,52),(0x1736ad37a86a4a322,45,54),(0x28a74abc0b8cc1b9bb,46,48),(0x360147ff0fb806a83d,46,50),(0x2ae5b2f9a1d7655438,49,50),(0x73d536eed3f17db84,49,52),(0x141fa789710527de3d,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2490 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2490

namespace W113Vega13.C00.N2496
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2496.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x277e2,0x110101000210,[.raw 2 0x35ddff7 12 0x1300201320131012e020308]⟩,⟨2,41956,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x28904,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x26366,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13302013602240223020308]⟩,⟨2,23560,0x1002010100110,[.raw 2 0x1ff77d7 8 0x133020136020304]⟩,⟨2,0x1ae8c,0x1002010101110,[.raw 2 0x1ff7757 8 0x133020304013602]⟩,⟨2,0x1a29f,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202012e02]⟩,⟨2,19769,0x1001210111001,[.raw 2 0x1f7757d 8 0x132020704013002]⟩,⟨2,2949,0x1000210100110,[.raw 2 0x1ff77d7 10 0x1330224040136020304]⟩,⟨2,35089,0x1000210101110,[.raw 2 0x1ff7757 10 0x1330224020306013602]⟩,⟨2,75735,0x110110001120,[.raw 2 0x35d7f5f 10 0x135020132012e012d06]⟩,⟨2,87430,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013a020604]⟩,⟨2,11696,0x110101011201,[.raw 2 0x35ddd7d 12 0x136012e012c020308013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2496.length) := [(28480,0,0),(57153,0,1),(57105,0,2),(57220,0,3),(57301,0,4),(57179,0,5),(57229,0,6),(57184,0,7),(57149,0,8),(57274,0,9),(57210,0,10),(57196,0,11),(57188,0,12),(0x2e058,0,35),(28510,1,1),(57182,1,2),(57266,1,3),(57314,1,4),(57222,1,5),(57218,1,6),(57213,1,7),(57314,1,8),(57069,1,9),(57163,1,10),(57275,1,11),(57179,1,12),(28622,2,2),(57214,2,3),(57244,2,4),(57114,2,5),(57280,2,6),(57057,2,7),(57265,2,8),(57144,2,9),(57261,2,10),(57315,2,11),(57115,2,12),(28563,3,3),(57185,3,4),(57162,3,5),(57190,3,6),(57193,3,7),(57132,3,8),(57235,3,9),(57183,3,10),(57165,3,11),(57177,3,12),(0xf9b3f,3,16),(0x427e0,3,24),(0x1df2bc,3,25),(0x3d8d2b,3,34),(0x155aba,3,36),(0x4cd04,3,43),(0x42f78a,3,44),(0x363b2,3,53),(0x4967d,3,55),(0x9862b,3,56),(0xf7257,3,59),(28564,4,4),(57167,4,5),(57138,4,6),(57105,4,7),(57124,4,8),(57168,4,9),(57191,4,10),(57219,4,11),(57219,4,12),(28602,5,5),(57228,5,6),(57226,5,7),(57179,5,8),(57241,5,9),(57233,5,10),(57139,5,11),(57187,5,12),(28557,6,6),(57267,6,7),(57185,6,8),(57190,6,9),(57101,6,10),(57095,6,11),(57189,6,12),(0xfecad,6,53),(0xe8e0e,6,59),(28574,7,7),(57182,7,8),(57260,7,9),(57308,7,10),(57232,7,11),(57228,7,12),(28561,8,8),(57245,8,9),(57202,8,10),(57124,8,11),(57147,8,12),(28594,9,9),(57171,9,10),(57175,9,11),(57200,9,12),(0xb07be,9,59),(28539,10,10),(57084,10,11),(57186,10,12),(28562,11,11),(57206,11,12),(28631,12,12),(0x10dab2,14,35),(2007,14,53),(0x399d0,14,59),(0x29218,21,35),(0x24ce6,22,59),(0xa0452,23,35),(88442,25,57),(0x5dfa7,25,58),(0x741a3,26,59),(42651,27,35),(13721,32,36),(18967,32,40),(0x7a0d3,33,35),(0x1fa2c,33,59),(0x39534f,34,49),(0x56b5c,34,54),(0x319a6,34,58),(0x1f148a,35,44),(0x149f46,35,50),(0x7fe97,35,54),(0x1fb9bd,35,58),(0x32a4fc,36,44),(0x7badc,36,46),(0x2b34e7,36,49),(0x2ac469,36,54),(54207,36,56),(0xab070,36,58),(2346,40,40),(952,40,43),(3164,40,45),(23840,40,48),(6173,40,56),(5802,40,57),(0x38c7d,43,45),(0x72a9f,43,50),(0xd3696,43,56),(0x24540,44,50),(0x96547,44,53),(0x10c208,45,45),(0x124929,45,46),(0x14253b,45,49),(0x1f9b3,45,56),(0x4aa94,45,59),(41715,46,50),(0x93f0f,46,51),(0x910b0,46,59),(0x838b3,47,59),(0x309b2,48,48),(0xbce5b,49,50),(0x3417b,49,53),(0x34c94,49,59),(0xf19da,50,54),(39864,50,57),(0x240e0,51,57),(0x1e23b,53,58),(7349,56,56),(0x1efc0,56,57),(73757,56,59),(0x6b182,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(778,![14,17,14,0,40,-33,-14,-15,-33,-10,-16,29,28]),(281,![40,11,15,0,-25,5,-8,-2,5,-12,-3,0,1]),(504,![4,-26,12,0,23,10,-23,40,10,-17,-38,-21,2]),(2970,![14,5,-17,0,-4,-10,-11,16,-10,40,3,-21,22])]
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
theorem conclusion : AffineWireTree.Solves t2496 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2496

namespace W113Vega13.C00.N2498
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2498
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2498.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2039643ebf198b1c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xbf42c5d4c745c448,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13702012e0209020306]⟩,⟨2,0x863c3cd69b9f6480,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013a020604]⟩,⟨2,0x6aea8f9b7c2ac504,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x5c68de16d6d403d2,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0xa3eb92b88f406fcc,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202012e02]⟩,⟨2,0x35d87bedf703a8e,0x110101001210,[.raw 2 0x35ddf77 10 0x12f0201320131012e06]⟩,⟨2,0x42980fa2bcc02d72,0x1001210111001,[.raw 2 0x1f7757d 8 0x132020704013002]⟩,⟨2,0x8cf8d6f6c2e0f774,0x110110001120,[.raw 2 0x35d7f5f 8 0x13502013b020c04]⟩,⟨2,0x12d1982c28c5469e8,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13c02013b020c020b06]⟩,⟨2,0xb68d9bcafd69cd6a,0x1001010100120,[.raw 2 0x1f777df 10 0x13302013b0139013506]⟩,⟨2,0x6fe8c8de651f44c0,0x110101211001,[.raw 2 0x35ddd7d 27 0x53c053b0a39052b012832243c230821021f021d0a1c3c17013302]⟩,⟨2,0x17ee9a556440bde8,0x1000210100110,[.raw 2 0x1ff77d7 10 0x1330224040136020304]⟩,⟨2,0x142106c8006a7fa6,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13a02012b020604]⟩,⟨2,0x17d1ba8576a34d5a,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x40cdf84a938515a8,0x111011001211,[.raw 2 0x3575f75 10 0x12e0209020306013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2498.length) := [(0x349823e79463620b4,3,13),(0x872166fbb86d57b30,3,16),(0x119a70ce525b49576,3,40),(0x47a54f5869151944,3,41),(0x479fa54f52906fa4,11,14),(0x1940d65860016b84,14,16),(0x61d19eabddf5453c0,14,35),(0x1780b69e82d058a08,14,51),(0x96af029d3b9b22e4,14,57),(0x53681f71bcab092e,16,44),(0x8b31a64d57b1aa0a,16,58),(0xe88f0f86bf9e3ec8,17,50),(0xde6dd9ed6a880daa,18,48),(0x1272685d0736606f8,19,43),(0x54a5979de0e1ac6c4,23,35),(0x14ed5825c3f90bdf0,24,35),(0x8ac1651dabc89446,24,45),(0x15a98f44d5a497ab0,24,50),(0xc0afc1eb84f9586,25,43),(0xd43da562848a5428,25,44),(0xc4147c5e2ed1badc,25,45),(0x25687fd9b5de00c00,25,55),(0x331ae4581ce725a6,26,55),(0x4358432884c466c6,29,43),(0x213697b7c66022c40,29,48),(0x3083b77af0ebdb5d4,31,35),(0xcf44ab3150e48e0,31,47),(0x37ac18c245dfe784,32,50),(0x29fd4df1282e6664,32,53),(0x6809317525b67ddfe,34,49),(0x21699d7b2cdaa5a0,35,40),(0x501710e5a985b5a36,35,51),(0xbbf2c4f57c2d1b7ca,35,55),(0x276c91a980d3ec676,36,43),(0x232a52659383cc378,36,47),(0x365bd07a7925b80bc,36,49),(0xa2e7f37baea3b0d8c,36,54),(0x1198a39e3c3571f5e,36,56),(0x30de97c571397b6e4,36,58),(0x268f442f5f11b30,39,59),(0x1ad6fae4fbd11b5a,40,45),(0x8e4c871706d609,40,47),(0x16d5bc1fd397765b,40,49),(0x43078bff93fbf1c6,40,54),(0x1c833fdb9bc4b3db,40,56),(0x1705c0a69f19984e,40,58),(0x26f55dd746cfb266,40,59),(0x33e403582f1d52c0f,43,43),(0x294a8250a8979cfdc,43,44),(0x7b3ab21653ad978e5,43,45),(0x1037110aa1471aeff,43,50),(0x2be0377e4ac8a305f,43,53),(0x1cab5ee0214aed3dd,43,55),(0x37bc6eadac32c752b,43,57),(0x22c0cd7b2194421ee,44,44),(0xbe798c87f97f40a90,44,53),(0x15f0a20ff9e548d13,44,56),(0x5af715482c54c2d14,44,57),(0x46ef51c5c48c280f2,45,45),(0x773d424e2b96c196,45,53),(0x48597c9387efeab4f,46,57),(0x25b82b8a7222a7df,47,53),(0x19669f132d7b6314d,47,60),(0x2c7b981626a892e67,48,48),(0x404e044c4f4c6e233,48,60),(0x19ddf9086898cf96e,49,50),(0x431a661f2c526bc4a,50,54),(0x4801f87aed4c9168f,50,59),(0x1973365665e95b960,51,59),(0x4149caf97d751d005,52,60),(0x875b45ef2eb680e1,53,54),(0x2eea17a004dd7021c,53,56),(0x40c6826af28f7003c,53,59),(0x2a3cff2abb1ce1e48,55,56),(0x1ea2fe5602303bc3e,57,57),(0x47f01aedbf0791e54,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t2498 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2498

namespace W113Vega13.C00.N2499
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2499
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2499.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x484f221,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02013c013b013801360135012e0207020f]⟩,⟨2,0x135e1b,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x4cb39a3,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202012e02]⟩,⟨2,0x103d40a,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x210082e,0x110101000210,[.raw 2 0x35ddff7 12 0x1300201320131012e020308]⟩,⟨2,0x4819b4d,0x1001210111001,[.raw 2 0x1f7757d 8 0x132020704013002]⟩,⟨2,0x24a558e,0x110101011201,[.raw 2 0x35ddd7d 12 0x136012e012c020308013302]⟩,⟨2,0xb08b117,0x1001010100120,[.raw 2 0x1f777df 10 0x13302013b0139013506]⟩,⟨2,0x15c74cc,0x1002010101110,[.raw 2 0x1ff7757 8 0x133020304013602]⟩,⟨2,0x174a708,0x1001001110021,[.raw 2 0x1f7d5fd 23 0x53c0a3b053905370530052d0419041602121913013502]⟩,⟨2,0x6e1db18,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013a020604]⟩,⟨2,0x75723ad,0x110110001120,[.raw 2 0x35d7f5f 23 0x13502053c0a3b053905370530052d0419041602121913]⟩,⟨2,0x1cc6241,0x1011011000211,[.raw 2 0x1d75ff5 8 0x13a020604012b02]⟩,⟨2,0x3da2f75,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x14c1286,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013a02]⟩,⟨2,0x2d0bf67,0x112101010001,[.raw 2 0x35dddfd 8 0x136020133020304]⟩,⟨2,0x7ffb7f,0x110101211001,[.raw 2 0x35ddd7d 23 0x53b0a390538052e052b1e241423021f081c1e13013302]⟩,⟨2,0x201483b,0x112101011001,[.raw 2 0x35ddd7d 8 0x136020304013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2499.length) := [(0x21589,0,0),(0x42c05,0,1),(0x42345,0,2),(0x4297b,0,3),(0x42979,0,4),(0x42324,0,5),(0x42df1,0,6),(0x42312,0,7),(0x4256d,0,8),(0x429e3,0,9),(0x42d19,0,10),(0x42fdf,0,11),(0x4222a,0,12),(0x28c6851,0,40),(0x21650,1,1),(0x4235a,1,2),(0x426a6,1,3),(0x42754,1,4),(0x42309,1,5),(0x42bde,1,6),(0x42871,1,7),(0x424aa,1,8),(0x42df8,1,9),(0x429d0,1,10),(0x42c20,1,11),(0x42625,1,12),(0x21751,2,2),(0x428b7,2,3),(0x42392,2,4),(0x42e11,2,5),(0x4255a,2,6),(0x42927,2,7),(0x42d5e,2,8),(0x4215a,2,9),(0x428f6,2,10),(0x423a0,2,11),(0x42859,2,12),(0x2163d,3,3),(0x42cc3,3,4),(0x42540,3,5),(0x424f4,3,6),(0x426ec,3,7),(0x42949,3,8),(0x4242c,3,9),(0x42a2b,3,10),(0x42a09,3,11),(0x424c0,3,12),(0x26089fe,3,13),(0xb8451b7,3,15),(0x1d660a83a,3,36),(0x5e4f643,3,40),(0x628980b4,3,43),(0xf8dd4aa,3,45),(0x56df03a2,3,53),(0x159a283e,3,55),(0x7916a0f7,3,56),(0x504a9191,3,60),(0x219d3,4,4),(0x42137,4,5),(0x424d8,4,6),(0x4264d,4,7),(0x4285e,4,8),(0x425e0,4,9),(0x42b0e,4,10),(0x42d38,4,11),(0x42253,4,12),(0x219a2,5,5),(0x42770,5,6),(0x429f6,5,7),(0x42a39,5,8),(0x4255d,5,9),(0x422d5,5,10),(0x41f53,5,11),(0x4310e,5,12),(0x21641,6,6),(0x42809,6,7),(0x42227,6,8),(0x42d9a,6,9),(0x425e2,6,10),(0x428be,6,11),(0x42d0d,6,12),(0x69f8bd59,6,35),(0x213bc,7,7),(0x42a95,7,8),(0x4294b,7,9),(0x426fd,7,10),(0x42721,7,11),(0x4259e,7,12),(0x215db,8,8),(0x422bc,8,9),(0x426e2,8,10),(0x423ac,8,11),(0x42929,8,12),(0x219be,9,9),(0x42612,9,10),(0x42a04,9,11),(0x42957,9,12),(0x21467,10,10),(0x42ade,10,11),(0x426f7,10,12),(0x216f9,11,11),(0x42549,11,12),(0x2149d,12,12),(0x86bf846,14,36),(0x8456bc4,14,50),(0x14a4e7b2,18,56),(0x234d2d0,24,35),(0x1d3798,31,40),(0x722d194,31,56),(0x107131,32,40),(0x166f12c,35,38),(0x6324d84d,35,44),(0x302cc4e,35,45),(0x8d21e669,35,49),(0x44f1ce7e,35,55),(0x9a3523a,35,57),(0x7df4226d,35,58),(0x3bdd948b,35,60),(0x82c02ff1,36,44),(0x555d839,36,47),(0x8d039513,36,49),(0xd2c9236a,36,54),(0x3a90f1f8,36,56),(0xc33e5,40,40),(0x16d033d,40,44),(0x259816,40,46),(0x2e39573,40,54),(0x24d8ff9,40,56),(0x1571bc,40,57),(0x2ca2258,40,58),(0x23efe92,40,59),(0x6e89186,43,45),(0x8793307,43,56),(0x3a4f3b3e,43,57),(0x9145b8,44,51),(0x555a4b99,44,53),(0x3f7e679,44,60),(0x1b74f1eb,46,60),(0x209ded81,47,57),(0x11f493c6,48,57),(0x4378eb0c,49,50),(0xfc24b7b,49,60),(0x30dbc,50,51),(0x2b3d2671,51,56),(0xb1cfec1,53,54),(0xd6ca6f0,53,57),(0x247a8f1a,54,60),(0x4385ecc,56,59),(0x255691c,56,60),(0x30f32dd9,57,60),(0x4d80495,58,60),(0x16722377,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x31b4fd3,![3,1,0,0,2,-4,-2,0,0,1,-1,1,1]),(0x1ed567a,![0,2,-1,0,0,1,0,2,-4,3,-1,-2,0]),(0x1f9401,![13,8,-15,4,-17,-19,19,15,-6,1,40,12,-21]),(0x4b48b,![40,0,7,0,-23,4,-4,19,-17,0,1,-16,22]),(0x3fdd8,![28,-6,-2,31,39,-37,-10,-16,3,-40,31,33,-25]),(0x16e768,![38,13,5,14,-24,-23,-6,40,-29,2,17,-8,33]),(0xa1d4d,![10,10,1,-35,-27,-4,40,-16,1,-17,22,19,-2]),(0x9a67d,![18,11,-40,-8,34,-9,21,-19,-29,37,-21,19,16]),(0x743a7,![22,-6,11,0,14,-29,4,-7,7,-40,7,20,19]),(0x478f9,![28,-4,12,0,-40,24,17,4,-18,-6,4,-13,31]),(0x67a5d,![15,3,-2,0,25,-5,-19,0,-14,19,-40,-8,31]),(0x2b55c,![35,35,-23,0,-12,-40,17,11,-27,35,18,23,-14])]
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
theorem conclusion : AffineWireTree.Solves t2499 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2499

namespace W113Vega13.C00.N2500
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2500
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2500.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x7480a43a30e7654,0x110101011201,[.raw 2 0x35ddd7d 12 0x136012e012c020308013302]⟩,⟨2,0x1604588162237784,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x14c393aa42988b2,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1320131012f06012e02]⟩,⟨2,0x2efcdf1fb9ee99a,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201310203020006]⟩,⟨2,0x17b32e7b0226352,0x1001210111001,[.raw 2 0x1f7757d 8 0x132020704013002]⟩,⟨2,0x2e2542f795cc5ae,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202012e02]⟩,⟨2,0xd713aa31f27b6f8,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x745df2ceb90540,0x1001010111200,[.raw 2 0x1f7757f 10 0x1310203040130020004]⟩,⟨2,0x5b181f2b777e048,0x1001010111201,[.raw 2 0x1f7757d 10 0x1310203020006013002]⟩,⟨2,0xb9605c6b75584fc,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13302053a05390538052e1e2414230221081c0a001e13]⟩,⟨2,0x78a17c5d864e5c,0x1002010101110,[.raw 2 0x1ff7757 8 0x133020304013602]⟩,⟨2,0x1c561df554b5b54,0x112101010001,[.raw 2 0x35dddfd 8 0x136020133020304]⟩,⟨2,0x5affecc1c6b28a6,0x112101011001,[.raw 2 0x35ddd7d 8 0x136020304013302]⟩,⟨2,0xccc38fac1b1fb90,0x100101211000,[.raw 2 0x37ddd7f 31 0x13a0202933702933102932e0e2a0b29018c1d1e1a03d6161e151e0f09e215]⟩,⟨2,0x1326e8ce9be6424,0x1000210101110,[.raw 2 0x1ff7757 10 0x1330224020306013602]⟩,⟨2,0x364fa4490f9fd54,0x110110001120,[.raw 2 0x35d7f5f 8 0x13502012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2500.length) := [(0xd0132da4a0ed7348,3,13),(0x19c5278538c9cbd30,3,34),(0xcacfc2fa82e3d50c,3,53),(0x8fde0e6e5ba81448,3,55),(0xc0118037c83a5c26,3,57),(0xad7298017126644,11,43),(0x17fef0a395d13874,11,46),(0x7dceabc6a4c1024,13,13),(0xc3c3ba20a31f98c,13,14),(0x18081a6cb81a5b08,13,43),(0xd2e3a22d9875c78,13,44),(0x1c235a3ae2b9cd26,13,45),(0xe363f49f4fa940e,13,57),(0x29467a7759770550,13,58),(0x1667bbd71fa5b308,14,35),(0x3a4ba5e9bb6756,21,40),(0xf4efb6ae73e318,22,22),(0x19983fb45f0db8c,22,40),(0x15e803f489580c62,22,53),(0x85784528bf55f52,22,56),(0xd6aa501f0173f6,23,40),(0x1308b16ca5b41b24,23,53),(0xf079916e9ca6732,23,58),(0x6dfd6bb9aa88a46,24,53),(0x2affcb178c1a9502,24,58),(0x1b72f9a22f2044b0,25,55),(0x2f5fce82618eeb8,26,43),(0x30ea6ac65c62180,26,50),(0x1b5b30536464376a,26,55),(0x984c766350a20f8,29,48),(0x3958ddd85ae85b0,29,51),(0x1b0db4b5e8badc6,29,58),(0x1dadfa44a1e0de8,31,34),(0x1242816b8813d7be,31,53),(0x2959596384a39008,32,36),(0x30db853dab258b2,32,53),(0x1744c1606f0ec0bc,33,50),(0x4eac027257bfd256,34,46),(0xc0ac795256c88b1c,34,47),(0x99d7a031132b8c60,34,49),(0xcf72e370e09d04,35,40),(0x2c11d3a396289ba,35,43),(0x3744a0307b74843a,35,50),(0x17ec488b380031fa,35,55),(0x510a6e12fabcbc5a,36,49),(0xb3ce989a40aa7fe4,36,54),(0x29b33dedb18de0d2,36,56),(0x1e0e863fa3adfdf,38,58),(0x3253473506d72ab,39,56),(0x14ad68a5a352c4c,39,58),(0x5a2f42ca7be9095,40,46),(0x9b8fbfbea67172d,40,54),(0x671bc9ec815a8,40,56),(0x2a2a26cf92b910b8,43,43),(0x5e25d16e9d924ce2,43,50),(0x449f701575d0abb8,43,57),(0x18ce5b855690adc1,44,56),(0x68ddb22e8a2123b4,44,57),(0x2d46e829cae66c2,45,58),(0xa1da229282e46e3,46,50),(0x2ee78ebd7bc8c868,46,55),(0x5d7ec4d4ba5bafc4,46,57),(0x380a2906a1f09e12,47,53),(0x46e655cb034be663,47,58),(0x6db5b6cc8720093a,48,48),(0x14d064f29b5bd26d,48,58),(0x4bfaca24fca5ab5e,49,50),(0x479aa3bb7a009360,49,53),(0x7295b80b1e8d16e,49,57),(0x558ddc27e224fbed,50,54),(0x7a645c5cf7a37a9d,50,56),(0x9532f6f0546f2f8,51,51),(0x3114ad5ef375ee10,55,56),(0x1e575c02195a12f1,57,58),(0x558d67aab6b4cb0b,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2500 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2500

namespace W113Vega13.C00.N2503
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2503
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2503.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xc18409c0b751699df49a,0x1001100111200,[.raw 2 0x1f5f57f 25 0xa3a053405330532052c021d02180211040e0a031415012e02]⟩,⟨2,0x10362913e9d3baee98d70,0x1000100121100,[.raw 2 0x1fdf75f 15 0x12c02053a0539021f021c060d0a0b]⟩,⟨2,0x9d17a3a8b1c9dfe8628a0,0x100111200,[.raw 2 0x3fdf57f 22 0x13a02022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x8a64ed90632f975846740,0x100121100,[.raw 2 0x3fdf75f 22 0x13a02012a01290128012701261421141a460d01af11]⟩,⟨2,0x3e0a7f02c6208b7b71c48,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202012e02]⟩,⟨2,0x6e7c71004dd9fc659abd8,0x100101211000,[.raw 2 0x37ddd7f 31 0x13b0202933702933102932e0e2a0b29018c1d1e1a03d6161e151e0f09e215]⟩,⟨2,0x184057260b78a2201b2b2,0x1001210111001,[.raw 2 0x1f7757d 8 0x132020704013002]⟩,⟨2,0x13a180169c4ebdefd5f0a,0x1001010111201,[.raw 2 0x1f7757d 12 0x1320131012e020308013002]⟩,⟨2,0x375cc196f7fe6477b9f0,0x110101011201,[.raw 2 0x35ddd7d 12 0x136012e012c020308013302]⟩,⟨2,0x195332228fd522a1e09a4,0x1002010100110,[.raw 2 0x1ff77d7 8 0x133020136020304]⟩,⟨2,0x488cc03f55547a3b3dff2,0x1001010200110,[.raw 2 0x1f77fd7 29 0x13302053b053a05320530052e012814241e230621021d021c02161e19]⟩,⟨2,0x12c20a85bdaf8ee16a1ca,0x110101001210,[.raw 2 0x35ddf77 10 0x12f0201320131012e06]⟩,⟨2,0x332731327dbdda17fc612,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x5d8a9098f11955aecc8f6,0x112101010001,[.raw 2 0x35dddfd 8 0x136020133020304]⟩,⟨2,0x2f518feb46a0f85a3a9d6,0x1001001110021,[.raw 2 0x1f7d5fd 10 0x132012e012d06013502]⟩,⟨2,0x2b4109c18fb23e1421cb6,0x110110001120,[.raw 2 0x35d7f5f 10 0x135020132012e012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2503.length) := [(0x2fb490de851fac80e8128,3,16),(0xe2df7c465692c39eae08,3,39),(0x9c9ef74661960fcdb83a,3,41),(0x1a9f4c2b1023e7ce382c8,13,13),(0x306f55ae0b2a2781864bc,13,16),(0x413befad7411db8fd72a,13,40),(0xac0f89c09432af7da8dfa,13,45),(0x1e7f2c1b7b11801cee077e,13,59),(0x349e14d577bf92614e7b8,14,14),(0xc6d0ea025c89d49db644,14,16),(0x570e25a79527ad36d79c4,14,22),(0xeeee69cb3c016dac2974,14,40),(0xda9cacf1e9c56b5f4845a,15,50),(0x17cff54ccea1b33ac2dd0,16,33),(0x4e0dc309887f799c0b02c,16,47),(0x1381330b7fd5bb3609588e,17,59),(0x795c2cba9f4b6650f25f4,20,56),(0x1c804e2a71958f65a04e0,21,50),(0x1730d79eb9ba574e913b6,21,53),(0x330edf93d312e04df4f56,21,55),(0x184959ab1075407c82908,21,57),(0x58db5ecd70a81c4ac0aa,22,40),(0x64958532c81b95a5146ec,22,49),(0x5a7e8964770544e4dd7d6,22,54),(0x513376f3e5194731b89fa,22,55),(0x76fed78ee89ad44a7dcb6,22,56),(0x203da7e4cee3e93fd2698,23,36),(0x71c81ba9ddcefee0b70ee,23,53),(0x285a252066d293090c8b2,23,55),(0x704fc0ed8db832b9ae38a,23,57),(0x37a20f79bca580497272a,24,58),(0x36c9fae9d636ef461cea8,25,25),(0x339da323ede339f6736c4,25,56),(0x5097986bbb9ede1fae814,25,57),(0x1c6ccb853428e2a7e230e,25,59),(0x3bba6bb8fe50a3b3d7864,26,44),(0x22d0c4f2d0f2ead6fa5bb0,26,50),(0x20daf7576c625da7e7536,26,56),(0x162b83cc3573314a6a4fe,26,59),(0x4194c253675df4c0869c,27,40),(0x9826fac37a5eebfc74380,28,55),(0x3cdc644e30f2c4cb61b00,29,29),(0x136e941462945fb24010a,29,40),(0x740c152ebbac871d983e8,29,45),(0x6aef3f55939a84056d686,29,48),(0xae2e00bed036946983f4,31,53),(0xf3bec8df6f3c3a0664c8e,32,50),(0x121d94f365d5f50580fd3e,32,58),(0x11de83b66235b0d0b1b690,33,36),(0xd4c8670cad2e737a9992,33,40),(0xc7e53d3cd798eef1d232,33,50),(0xa31be1963891fe56801fa,33,53),(0x828a1cac4b947f5d93b10,33,59),(0x11d73f190f61cda77e960,35,38),(0x5f2e743b089c19efa7158,36,38),(0xf4342643232ee43ada13,38,50),(0xe6817ce7d1636a4d1c52,38,57),(0x27679f59c7b693be393c5,38,59),(0x219adb2d35bb7a4315b8,39,47),(0x4ab51dd718abf763e0f1,39,53),(0x726e1052172166d4be9e,39,56),(0x48ab7d941c8725072ba4,39,57),(0x347d8017d4312d3c77a5,40,40),(0x31fe1e145b670c5780a1,40,50),(0x2c9384db907d788dea09,40,54),(0x2e826f6ba54639c0a25,40,55),(0x1352b794b8601f92d4824,41,50),(0x1cf0cd4fd231e56c823e,41,56),(0x159fc5b029e88b5a91965,41,58),(0x2a936df389f200e28344,41,59),(0x1f8dfdb6239231d2b1844,42,48),(0x8dacd343c222506db42a,42,52),(0x4b883105ca803d75a976,42,55),(0x6b9ce61f1c68afa01981,42,56),(0x1b37301dd08887307c9e2,45,57),(0x2bb220ac79bc154bc1d1d,56,57)]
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
theorem conclusion : AffineWireTree.Solves t2503 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2503

namespace W113Vega13.C00.N2505
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2505
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2505.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x6417dd56ded79c08f91464,0x1101110200,[.raw 2 0x3f5d5ff 33 0x19b3a463905375f363c30282d0126042008191e170a150a111e0e01a01b013c02]⟩,⟨2,0x60f035a220fcb0134dce20,0x1110010001211,[.raw 2 0x15f7f75 33 0x13c02019b3a463905375f363c30282d0126042008191e170a150a111e0e01a01b]⟩,⟨2,0xaa55c07e073dd1c23e4ed8,0x1110010001121,[.raw 2 0x15f7f5d 26 0x13c027d3a32394b2d0128042732240a1f3c1d1e190a1701af15]⟩,⟨2,0x1c48a9b21178a678d7f1734,0x110201000110,[.raw 2 0x35fdfd7 25 0x130020f3c053a0a39143201280a24041f041d061908182315]⟩,⟨2,0xb8c751df79ab9db1f86328,0x120101000110,[.raw 2 0x37ddfd7 27 0x13002053c0a3b143a053801280a23021d02190416040d0a031917]⟩,⟨2,0x109244f2da739c7c756f2c8,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c0269393736372e01260a21141f141c0a1a340e0a0d3c0301d217]⟩,⟨2,0xbba5c7aa2860264319b980,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013b020604]⟩,⟨2,0x6dcf6c54cfc095181d68fc,0x21101110000,[.raw 2 0x3f5d5ff 23 0xa3b0f3a05390530052f052e0a2d0128021d0a13013c02]⟩,⟨2,0x43dec6c8fdba8708863464,0x110110201100,[.raw 2 0x35d7f5f 25 0x323c323a323919351930012a04280a204b110132012e012d06]⟩,⟨2,0xaf090246602a47a880e99c,0x1001010111201,[.raw 2 0x1f7757d 27 0x53c053b233a05390128061a021902120a0e020d0a031917013002]⟩,⟨2,0x5c03434a6d9f63972faef0,0x1001010110021,[.raw 2 0x1f775fd 21 0x53c053a0a390a320a240a220419060d1411012f02]⟩,⟨2,0x2c21b92eef3dbd456bc0320,0x100211100,[.raw 2 0x3fdfd5f 31 0x13a027d3c642e052a02290928092702de23321d321928162813140d03c219]⟩,⟨2,0x104ed9d76b61def01aa109c,0x1002010100110,[.raw 2 0x1ff77d7 8 0x133020136020304]⟩,⟨2,0xe25612dcf21b97992cfff8,0x110101120,[.raw 2 0x3fd775f 14 0x1390224020306013c0136012d06]⟩,⟨2,0x9d52df871e846bcc2fe950,0x1001010200110,[.raw 2 0x1f77fd7 25 0x13302053a053205300128142428230621021f021d021c1e15]⟩,⟨2,0x240c147445b44a627a9734,0x1011011000211,[.raw 2 0x1d75ff5 8 0x13b020604012b02]⟩,⟨2,0xcef44f9ee54226c5cfe980,0x110101011201,[.raw 2 0x35ddd7d 12 0x13c013a0136020608013302]⟩,⟨2,0x1b51ba34e0223489146718,0x1000210100110,[.raw 2 0x1ff77d7 10 0x1330224040136020304]⟩,⟨2,0x6e8aa2a058dedd489176f4,0x210100110,[.raw 2 0x3ff77d7 12 0x1390224040136020c020306]⟩,⟨2,0x96b810941c134007a05f68,0x1001001110021,[.raw 2 0x1f7d5fd 10 0x132012e012d06013502]⟩,⟨2,0x327e161df36d1abdeb9a0c,0x1111001020011,[.raw 2 0x157dff5 12 0x13c0136012d06013a020704]⟩,⟨2,0x479d8ebe173cbbf2245430,0x1001001210011,[.raw 2 0x1f7ddf5 25 0x132012e012d06323c323a323919351930012a04280a204b11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2505.length) := [(0x5127a7728f4770fb76d740,13,18),(0x12459a2a36f00d035a714,13,39),(0x2d3b0e3a43f86c2a3e502dc,13,45),(0x75e9ab02afdd0b2fb47628,14,16),(0x58eb76e9142b7f727246f8,14,29),(0x112bc6c0e828ecdba2ade4,14,40),(0x41b997a926b3762e6ebbc,14,41),(0x556abff46c3d926e6306f54,14,60),(0xd30c5e644d47cefae77088,15,18),(0x10f45ea4a2abe4a270695c,15,50),(0x54905ea290f174358a063f0,15,58),(0x29095c9faa6011baa0215c0,15,60),(0xd30c8a90e7f75d331fd450,17,50),(0x10fbc08bf1e171ad4756be8,18,29),(0x112224aab16eece09277d1c,18,49),(0x11f0e17e99f2c60700d6378,18,55),(0x36807defc7f79bca171e1e8,21,36),(0x272d7b10665b47a1f70672,21,40),(0xd10508452880d6106eda58,21,57),(0x2ca27a9d6b192a334db753c,22,57),(0x18942de37dfed40d7ced588,22,60),(0x47c5cb84592858728172a8,23,25),(0xe85d9ff0d915aaf3c3e42,23,40),(0x2d855d372bb904b7d6d2708,24,35),(0x812d48c35478f4d6672408,24,58),(0xd8d872557110bc15ba2030,25,25),(0x2de058827b3f2f50f13038,25,59),(0x3396ed642acfb4a7574f78,26,40),(0x2adab72aabfed09d7f3b1d0,26,50),(0x73778e0ba6fdac83b8804,27,40),(0x1350660a5a98190ed7d3ae8,27,48),(0x31006c26f30a090088041c,28,43),(0x104d7de3fcd9f0465b340bc,28,55),(0x1bf4564320a5f93346a9a8c,28,57),(0x893d81625c5a87240b9c50,29,29),(0x103062643c370d49545ff58,29,35),(0x3850d0b92330aac029aa370,29,45),(0x363c0108e2e3d34506141c0,29,46),(0xb63653a6f7f5e3a4af0138,30,59),(0x15d76aa9487c3b8310d798,31,31),(0x262d7af32df8a3d1e31a108,31,36),(0x205167d523533a06a3e674,31,39),(0x7eb2983b4833e95211118,31,48),(0x638ab9593c0616837c6e92,33,40),(0x1446444db88156cd38ffd20,33,48),(0x5175f8751a9a840c8ef614,35,41),(0x13663330fbfe61833015fe4,36,38),(0x162bc1cd4008a51e48cdeb,38,40),(0x10306cfa27c24200471ce7e,38,45),(0xbdf836ecca8bc36a77e832,38,47),(0x507cfb1fe5bf5fee0a2a9a,38,48),(0xf94bac6fd66d2f929dec5e,38,50),(0x1e1dd80736caeef4804d46a,38,57),(0x1c34389413c380a2db1138,38,58),(0xd375b951114fd82d04a280,38,60),(0x47736c6caee6525a2ef2cc,39,46),(0x31d592d24b5662d635cfa4,39,47),(0x118c931f33aa259eecdc8,39,60),(0xc8e438fdc4c02f89103c3,40,40),(0x6fc554834d3409fbb3d2c2,40,46),(0x45614c710688ff4a8d210,40,49),(0xd18ceb738433424c67b890,40,54),(0x62999d5c0dfd078d5f8a53,40,58),(0x389f896a3443d26c170c69,40,59),(0x6b56ca0e9b0f09f6f9d8f6,41,58),(0x2d76eebecdadfd2422f576,42,50),(0x224f77c16910185eec6ce8,42,55),(0x69d2ede2edf17122bdc0f6,42,57),(0x5c5d1c734ddbda343a7bc8,42,59)]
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
theorem conclusion : AffineWireTree.Solves t2505 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2505

namespace W113Vega13.C00.N2506
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2506
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2506.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x26ee1f6d045d3f8a76443b6,0x1102111000,[.raw 2 0x3f5f57f 10 0x13c020304012e020c04]⟩,⟨2,0xdfae70a7020e5c621bce0,0x1000100121100,[.raw 2 0x1fdf75f 15 0x12c02053a0539021f021c060d0a0b]⟩,⟨2,0x6b5e37b9d7af5d34c10ae2,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13c02013b020b020306]⟩,⟨2,0x2cd9e702895eaada91c73a,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13c020c04012e020304]⟩,⟨2,0x4243e8792a538265ab1998,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c020c020306012e02]⟩,⟨2,0x1a953b3f9e882267b900b6,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013b020604]⟩,⟨2,0x2d7ebc7cb9bf8a6a12682da,0x100121100,[.raw 2 0x3fdf75f 22 0x13a02012a01290128012701261421141a460d01af11]⟩,⟨2,0xa0a0b87dd3fd6d5eaf450a,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13c0201350132012e020c08]⟩,⟨2,0x29f3dcf7f4e44bbd4e433aa,0x100111200,[.raw 2 0x3fdf57f 22 0x13a02022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x1e2bc25c5520627c6bb5b1c,0x1100100111200,[.raw 2 0x17df57f 14 0x12b020c04013c013b012e020308]⟩,⟨2,0x13fc7ca6e1c83ae6848971e,0x102101110000,[.raw 2 0x37dd5ff 10 0x13c020b04013b020304]⟩,⟨2,0xc8baf5ea0d1feb6bfe3c5a,0x102101111000,[.raw 2 0x37dd57f 10 0x13c020b020306013b02]⟩,⟨2,0x2b84f40e2334bb3373e6d36,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x18a27725f2b79d0e18103a4,0x110210001110,[.raw 2 0x35f7f57 12 0x13502013c0132012e020c08]⟩,⟨2,0x6f64b4aca406d7d76ad918,0x1001010111201,[.raw 2 0x1f7757d 12 0x1320131012e020308013002]⟩,⟨2,0x1d0e6934516fb5bfbc9c598,0x1002010100110,[.raw 2 0x1ff77d7 8 0x133020136020304]⟩,⟨2,0x12a6b5171c960e6231799c6,0x1001010200110,[.raw 2 0x1f77fd7 25 0x13302053a053205300128142428230621021f021d021c1e15]⟩,⟨2,0x1ddbcc0bd4686ce3a639936,0x110110001120,[.raw 2 0x35d7f5f 10 0x135020132012e012d06]⟩,⟨2,0x23d2b4ac3a55ebc4e6685a,0x110101211001,[.raw 2 0x35ddd7d 25 0x53a053205300128142428230621021f021d021c1e15013302]⟩,⟨2,0xaa62fefdfcf3bcaf935046,0x1000210100110,[.raw 2 0x1ff77d7 10 0x1330224040136020304]⟩,⟨2,0x41f5fe7400920f20fae030,0x1111011020011,[.raw 2 0x1575ff5 22 0x12a01290128012701261421141a460d01af11013a02]⟩,⟨2,0x1a128c55caa4315668b828c,0x1001001110021,[.raw 2 0x1f7d5fd 10 0x132012e012d06013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2506.length) := [(0x1356c3d470548dcdddccb96,3,38),(0x65e41e61cb640859d44490,3,40),(0x1066c2ed300bcc764ad08dc,13,13),(0x5afe4c459319c06b60d8724,13,16),(0x30ab3d5084e1cb32427ffc0,13,29),(0x8c8dbd5ff21d8ae34681898,13,45),(0x775ac9057ac6ec5001c8b4,14,40),(0x1b46f9f6bcf767d58ec1674,15,50),(0x65c59ba1b2a3e58c1ee898c,15,58),(0x24b71ecd3eb7a8b72c99a3a,16,44),(0x1617b0dc28a4575eea0d7d2,16,56),(0x2860a6b339b3eeb0ab94ff0,18,29),(0x7ba2ba2e22c740c007f148e,18,43),(0x1f0e58739658187367b6ad2,18,55),(0x54524ebc4f9a6000ada222,18,56),(0x1350463d2627b9d68a4ca96,19,55),(0xab1843d636466f2b1956aa,20,58),(0x6ecf29315526a04b98077e,21,57),(0x226d6220d5b65a55757f5bc,22,22),(0x308d441a851bb307e0a5f20,22,35),(0x3c147ca9ef6f6c1f4c9594,22,40),(0x551d0b75428dfca42f0e4c8,22,55),(0x76287f7d6fdb6c9cc938e6,23,40),(0x8f09d4b85ad8d34823c63ac,24,35),(0x4de56bf851f2921388f0be,24,45),(0x355ff037e55150aa2197b70,24,58),(0x1539631011c7abedad13b14,25,56),(0x51aa9e32682ae746d7de0f2,25,59),(0x271e19d0f2b5a1a4b670c7c,26,50),(0x3a4d882018fa14ad23f18c4,26,56),(0x3fc26118581b5987b04202e,26,58),(0x408022f8b306842ad6e2ad4,28,57),(0xe3f639e63879b42d54234,29,29),(0x14a1aed86e0512600d2d3d10,29,35),(0xb08c1e5e6d66cce486c6ee,29,40),(0x6acf9aa89f5ce6df01dd9a,29,45),(0x6cf4e7dba8faebdc756561a,29,48),(0x9e71a25a607b317250a7b2,30,56),(0xb36cdce4f921e57eb2d3ae,30,58),(0x4909de5851ac2b6ba850ebc,31,36),(0xe57b46cd724960da244d5e,31,48),(0x6b8705e3a93ded2099540e6,31,53),(0xca3b2808b889d02799de562,32,50),(0x11c21bb17bc56cb05634a58,32,52),(0x1227e1091410114ae2276ec,32,53),(0x4deec5091b1c1c09d23bde6,32,58),(0x5317e7defbc35249efe7ca8,33,36),(0x543e9d111a6bedec0e53516,33,53),(0x2e5c24df5d70c1f567d86,33,55),(0x1ec52b0cde6cdf37d98aeba,35,38),(0x15f10b323b7742476e49cc,35,42),(0x2108b1ad91e090a32ef75b4,36,38),(0x24a51f1fd61d0cdb4f535b,38,53),(0x25e82e93fb81f410982a2c,38,58),(0xb2f81bc5d14a4d00e4eb34,39,48),(0x6b89d237d97bd87b5ba970,39,53),(0x40309ae8f128f3fdc9ae9b,39,56),(0xa59cb2ed2bad641a3e3719,39,57),(0xf8725466ffa5e6b9521e3,40,40),(0x26446ba384bcafe61a9de7,40,45),(0x8d007635523bf297e91f32,40,47),(0x686a34a93270186c08e391,40,56),(0x3d3bb322849bff3b2407a3,40,59),(0x86ae0f427fb217e39e47c,40,60),(0x1d39f29b49b27464e9ec64b,41,58),(0x23ce6a047baba6ef383f01,42,48),(0x6e5ffe5b52e7c2aa193857,42,55),(0xb9406efa5f3241f758b6d1,42,59),(0x686f742e41ade7483fc0a89,43,52)]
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
theorem conclusion : AffineWireTree.Solves t2506 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2506

namespace W113Vega13.C00.N2508
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2508
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2508.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x6ff75acf22393f91db9808,0x1000100120100,[.raw 2 0x1fdf7df 21 0x13702053905380a2e052b041d0217040d28030f11]⟩,⟨2,0x863da16c772692e0b7cb9a,0x2000100110100,[.raw 2 0x3fdf5df 8 0x13702013a020304]⟩,⟨2,0xdb31eb336e9ed0a55b332a,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013a02]⟩,⟨2,0xa7ecfa77678277e5b9949c,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x4dbcc4e9fbb2084a00cbb6,0x110101001210,[.raw 2 0x35ddf77 10 0x12f0201320131012e06]⟩,⟨2,0x85109680103b13a81b0358,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202012e02]⟩,⟨2,0xb3a10efa6180c57468dae8,0x110100200100,[.raw 2 0x35dffdf 17 0x13b02012801270a210a1a181946033c0d]⟩,⟨2,0xd14a878dbb36b703e3562,0x1001010111201,[.raw 2 0x1f7757d 12 0x1320131012e020308013002]⟩,⟨2,0x50111f529196a3e4f74362,0x2100111100,[.raw 2 0x3fdf55f 12 0x1390136012c020308013a02]⟩,⟨2,0x521284c5b56391ecc081a2,0x1001010110200,[.raw 2 0x1f775ff 10 0x131020132012f012e06]⟩,⟨2,0x1a66d1b46d730d037abc5e,0x1001010111200,[.raw 2 0x1f7757f 12 0x13102030401320130012e06]⟩,⟨2,0x3eda499653b3219cef3eee,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13302013602240223020308]⟩,⟨2,0x5ad8cabd0d2992cce83d02,0x110101010201,[.raw 2 0x35dddfd 12 0x136012e012c060133020304]⟩,⟨2,0x3cf5a371e4a9618d50b1c0,0x1000210100110,[.raw 2 0x1ff77d7 10 0x1330224040136020304]⟩,⟨2,0x665f7708750c7338537b3e,0x110110001120,[.raw 2 0x35d7f5f 10 0x135020132012e012d06]⟩,⟨2,0xce8b64651c4510e356722,0x111211000011,[.raw 2 0x3575ff5 28 0x643a6439193519320428012764241e1f321d141b0a1701e117012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2508.length) := [(0xd36ed78cdca0731dd12a6e,3,38),(0x286dc032b75096fa0a3148,3,39),(0x253c7cd37f38f19b4d8b4,3,40),(0x1e61599b39474ab5496122,3,42),(0x8574daaa816b4a74e4df7c,13,13),(0xeb41f6730510f30d2e7298,13,45),(0x9759cfb3f0941bf89b987c,14,35),(0x2bc7ec6ed6a0e3a00d4cafc,14,58),(0x164ba16c670eb0dbe6c5ae6,14,59),(0x1f12c6cac680b06c906966,16,43),(0x2045b0f0e2d36bb89fa89c2,16,44),(0x854a3f3d24f6a0b6dbcf4a,16,56),(0xb3740b3593a51aa4f94894,17,59),(0x2820b37006e43bc886c5bc,18,33),(0xdc9dabc3a5cb7688536cf4,18,43),(0xaacac1ac40275f25801d06,18,56),(0x3b7c1ccf16c5ba501122e2,19,43),(0x11bb6ee6bb69cbc2dac016,20,53),(0xd9e263d1457e105c582f74,20,57),(0x1bf7a2aefd86c3e485e198,22,31),(0x32d97eb8f3ebaa676985c,22,40),(0x6788af6876838d6e3eb7b6,22,44),(0x5c6577e05e64444a5bb1a,22,55),(0x648bae31aea4f4ac17101e,22,59),(0x7904f6b687a7e412333e18,23,23),(0x7ae6793372dce7b7d71cd0,23,25),(0x1e29db18b786f187ab248c,23,31),(0xcbe079217a67e32bebe38e,23,57),(0x12c71e1bb011861fd7cd7b0,24,50),(0xf59fc8cd95629480af31ae,24,57),(0x4898dfcb61c4c295312ba2,26,44),(0x164de75477f43d7974334dc,26,50),(0x1cc787afb9ce9c13179f0aa,26,59),(0x270c7cb6e1d552151485554,27,59),(0xef1d67eac95a9119227ecc,28,59),(0x149302f9eaea306bdbeaf8,29,29),(0x28c614708f172c1d93d644c,29,36),(0x262c9f574a47c321327cc8,29,43),(0xdbc587b3c7acb77409a524,29,45),(0xdc6328d7e6ef58e067971a,29,48),(0xb2899e94bb07450a453e6e,29,57),(0x476749e6bfefbc3d82748,29,59),(0x2dfceef2d2fa5379f9abd4,31,31),(0x1a93f54c973d2e4f18a5730,31,36),(0x62dc71c1ff7155c2b9a273c,32,36),(0xe363e18d809109ef2eede0,32,45),(0x23b27ddb73843acd33c4d44,32,50),(0x5c7c71270c062b96dea432,32,57),(0x89ca3376c4b5fc25cee66,33,40),(0xcc875a61891abc9bd52ac6,33,50),(0xe4e98731a976978c1aad3a,33,59),(0x4d51a46f22b06621df92da,36,38),(0x1e5cb8954d6f10defc1957,38,45),(0x13cf52e80f9de637edf35d,38,53),(0x214c63691e15516859f071,38,57),(0x37c75e011fdd12abd7d426,38,59),(0x19a4650e7a702f24590b72,39,46),(0x445ef9053f80565d2a04d,39,56),(0x4625d205396a85aca3d53a,40,44),(0x676eed69be1f288d73b9d,40,50),(0x9033ec47eed02147d39da5,40,54),(0x2ab4322ebde9de89fa7be4,40,56),(0x2ab0d135f00f0c8c189df6,41,57),(0x5dca31129c88cad232a2ee,42,44),(0x6ad46518333886f191a785,43,45),(0x11145914037088c3f3b1f08,43,52),(0x15769a1f481b07d116e7e81,45,45),(0xfc9918975d76bd1aacce01,46,50),(0x138bd9547a444d3b82564f5,46,58),(0x222c1702fec746331c6e497,49,50),(0x1b9f06c188fcef2f4f88d1c,49,58),(0xa591ac732f0ab6d403d92,52,53),(0x4f89d32d2f27a3e5195f14,52,57),(0xcf330a7a360a444c4491ae,53,56),(0x7efd8a676aa8052d24fc9e,55,57),(0x1969991ec2651fb511819af,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2508 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2508

namespace W113Vega13.C00.N2511
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2511
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2511.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x7fa394cdbe5793248a04,0x100100121100,[.raw 2 0x37df75f 19 0x12b02013c013b01380136012e012d0224020f]⟩,⟨2,0x18bc87e38b81bc2836650,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013c020604]⟩,⟨2,0x9574c45b22cbf74efc0f4,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13302013602240223020308]⟩,⟨2,0xce4d081070c313cb16d4,0x1000100110200,[.raw 2 0x1fdf5ff 27 0x13702053b0f3905380536052e052b0221041f041c0a0e32031e17]⟩,⟨2,0x120b03ad6bc31002afc814,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013a02]⟩,⟨2,0xabdb00d61e7156bc3fd8,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013a02]⟩,⟨2,0xc3ffbd7dccd9852f4dd8c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x9a7ec4bf02b30922c81e4,0x1000120101100,[.raw 2 0x1fdf75f 23 0x13d02053b193905380a2e052b01280821041d0a0d2313]⟩,⟨2,0x7013dfab40535b3569720,0x1002010100110,[.raw 2 0x1ff77d7 8 0x133020136020304]⟩,⟨2,0xb6941d0aaec0bdfa299ec,0x1000110201100,[.raw 2 0x1fd7f5f 32 0x13d023239322e012906dc235020141e01ca1d281c281a3c163c13460d058f19]⟩,⟨2,0x1ea6763cd06c2e6035e24,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13d0136012d020308012e02]⟩,⟨2,0x77033edbd6a9390b5838c,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13d0136012d06012e020304]⟩,⟨2,0xcf661b19d71b16116f354,0x1001010110201,[.raw 2 0x1f775fd 10 0x1320131012e06012f02]⟩,⟨2,0xa63b3f838daaf5ed3fdc,0x1001010111021,[.raw 2 0x1f7757d 8 0x13b022204013002]⟩,⟨2,0x28d199ca25542e3019f4c,0x1011010001211,[.raw 2 0x1d77f75 16 0x13c020304013d0136012e012d012b0a]⟩,⟨2,0x1514c5d1f8827a9fd01dc,0x110201000111,[.raw 2 0x35fdfd5 25 0x1320130012e06143d053b05390a38052b061d0212020d0f11]⟩,⟨2,0x37130f6a35caceef0d084,0x110101010201,[.raw 2 0x35dddfd 12 0x136012e012c060133020304]⟩,⟨2,0x52d214448e7314755e0c,0x110012000111,[.raw 2 0x35f7fd5 12 0x12e02013d0136012d020308]⟩,⟨2,0x30358a1f1bcd5a18c05fc,0x110021000111,[.raw 2 0x35fdfd5 21 0x12e02143d053b05390a38052b061d0212020d0f11]⟩,⟨2,0x1d48718e317b3d245244,0x112101010001,[.raw 2 0x35dddfd 8 0x136020133020304]⟩,⟨2,0x230359aa6c2b39b5f7764,0x1001201110001,[.raw 2 0x1f7d5fd 14 0x13d01360132012e012d0a013502]⟩,⟨2,0x24c987a04c4045b78710,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x132012e012d06013d01360135022308]⟩,⟨2,0xb07bc64e20791b967f80,0x111011200011,[.raw 2 0x3575ff5 33 0x1af3a01fa39012a072906280127058a236e1f3c1d281c0a160a1203f419012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2511.length) := [(0x97f98ad1fbc33cd3e406c,3,38),(0x1183c90dc0d4ff9f48e6a8,3,41),(0xfb37a15d67b419c525fd0,13,13),(0x10484ffd703f26e55743e0,13,14),(0x7bb9fb4e172c57dd10f98,13,18),(0xa419932e9fd4ac946cf2c,13,58),(0x16fdf4c42fa82b92b46a0,16,43),(0x5dc08cc310281ef6230d0,16,44),(0x7e2980e3f095f3a18ac50,16,49),(0x281b9f9a15cfbbb9116c,17,45),(0x3988029c8fc70d250728,18,25),(0x5f646712a26d728e10b50,18,26),(0x1a3d0e906aca876aafd94,18,49),(0x37c25f41b8bd4f065cc4,18,55),(0xb7efa6217d415c95a350,19,43),(0x4cc472d693a15aa589c8,19,49),(0x107c6a0348d2e459725d3c,19,55),(0x3a58d2a185ba160c52724,20,57),(0xb7efa6217d415c95a350,21,43),(0x367bf7e556568c24925a8,21,50),(0xa521006b5c60114e6b3c0,22,26),(0x90818c9ba377753610b48,22,61),(0x131d9cdf1de867bb4fc4,23,40),(0x28220fb3f819399e6d0898,24,35),(0x7fb5a70d80596864b0e,25,40),(0x274494ddb9d192d190b28,25,50),(0x1ecf3bd5cc1e62217c778,26,26),(0x20c548d8a7b361c9ccc4e0,26,35),(0x98bfbcd15651d8ebe1c3c,26,43),(0x1e2d07b01ec07d59d515d4,26,50),(0x12328a6fd61efb08c55f1c,27,57),(0xf99ac0d26b73979301b58,28,29),(0x8ddab7f782d1ac7f16de,28,40),(0x10873d460d403afe2514fc,28,55),(0x1072b8c424be4037180b0,29,29),(0xcbec26c78dfa27502b920,29,32),(0xdbc8d9b1badd6eba4f98,29,40),(0x7cf7e7275f01c46d5fe54,29,45),(0xc267a41cf9aeded31d2b8,29,57),(0x8cf5f11f4538fb4c582d8,31,31),(0x23eeee36f3b1e0fdfa1fc,31,46),(0x3bd51c850e38e3609969b0,32,36),(0x4815ddde030b62d9efb8c,32,50),(0x4d602e4b902343218fd4c,32,55),(0x29ba847db42ab17006f130,33,35),(0x89a87b46086a096ae4fa0,33,43),(0x44692b736054f73a685c8,33,57),(0x165d3eb37e37c0884be3d0,35,38),(0x3cfda56c994391f0b3c6c,35,41),(0x88e8d3b9256bc4499e46,38,47),(0x27ba7ec464880c2e6e838,38,50),(0x9489b0c417b946d36ad0,38,53),(0x7fc6f4ccc2e66fabccdea,38,61),(0xc8d0e0d873d444f8960e,39,43),(0x40f8e767920d308853ce2,39,47),(0x1d281890483d64990750,39,53),(0x525b0e86a431d076f136a,40,46),(0x4643abb0eb1accdd0e254,40,50),(0x3e432a133266a635b10e3,40,54),(0x5b1dcd761a9763e430f0,40,56),(0x6d6165b2fd39dd913dd0,40,57),(0xcf2b42adca022d3c2645,40,59),(0x8d723bd75de8c8a2eedc6,41,44),(0x43a9812944d0cf07b099a,41,54),(0x15d7259faf945048070f6,41,56),(0x7a0b6747f0bcd22903be6,41,57),(0x1a9fe2ceb7e00447b369c,42,46),(0x193608c8fe09904acfc9e,42,55),(0x831cde2a32193588ffa8,42,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2511 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2511

namespace W113Vega13.C00.N2513
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2513
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2513.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x8578a196936df08fc,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02053b193905380a2e052b01280821041d0a0d2313]⟩,⟨2,0x12dbe26b1fc22a684,0x1000100111200,[.raw 2 0x1fdf57f 26 0x12c02193d37391e361e2e0126141f0a1c0a1a200e0a03018715]⟩,⟨2,0x6e7a10c01b2362618,0x100100121100,[.raw 2 0x37df75f 19 0x12b02013c013b01380136012e012d0224020f]⟩,⟨2,0x3b186b41ea303b310,0x1001010111201,[.raw 2 0x1f7757d 12 0x1320131012e020308013002]⟩,⟨2,0x1aa274c7f7c795a98,0x1001210111001,[.raw 2 0x1f7757d 27 0xf3b2339233714353c320328101f081a02190218080d5017013002]⟩,⟨2,0x200af9fbe40deadc8,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202012e02]⟩,⟨2,0x46228f6b0fb08b8a8,0x1001010111021,[.raw 2 0x1f7757d 8 0x13b022204013002]⟩,⟨2,0x781e711782f3e0ed0,0x110201000110,[.raw 2 0x35fdfd7 27 0x130020f3b2339233714353c320328101f081a02190218080d5017]⟩,⟨2,0xfdc39b4a4e023118,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013c02]⟩,⟨2,0x46901c30890f8190,0x1000210101110,[.raw 2 0x1ff7757 10 0x1330224020306013602]⟩,⟨2,0x5200dcfec729a560a,0x1002010100110,[.raw 2 0x1ff77d7 8 0x133020136020304]⟩,⟨2,0x2947a628131a09966,0x1002010101110,[.raw 2 0x1ff7757 8 0x133020304013602]⟩,⟨2,0x59a79967aeea6122,0x1000110100120,[.raw 2 0x1fd77df 10 0x133022404013d020304]⟩,⟨2,0x15363eaed27bb3286,0x1000110101120,[.raw 2 0x1fd775f 10 0x1330224020306013d02]⟩,⟨2,0x447015724f93c2488,0x110101211001,[.raw 2 0x35ddd7d 12 0x13602240223020308013302]⟩,⟨2,0x5c5417a68c675778,0x1211011000011,[.raw 2 0x1d75ff5 6 0x13a02012b02]⟩,⟨2,0xf995e76fc60f9030,0x1001001110021,[.raw 2 0x1f7d5fd 10 0x132012e012d06013502]⟩,⟨2,0x320b9ab6095c43c80,0x1200110101100,[.raw 2 0x1fd775f 6 0x13e02013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2513.length) := [(0x870afeae9de5b5c350,3,16),(0xaab5659d2d4012ea0,3,23),(0x750e62f2b4e9ca644,3,30),(0x3ce5a7dc8e275ba48,3,40),(0x17c30e736e327d2826,3,43),(0x1144dd527650f389388,3,44),(0x2d711b7d32d976c3d2,3,62),(0x15366cbfed3d182430,14,35),(0x2eb02c454870a58ee0,14,36),(0x188396e0ad55dbe690,14,56),(0x295eb94bc6d6677ff8,14,62),(0x11c3167797dcb8a98,18,53),(0x8bc7a352f822e51a0,18,56),(0x36b26bb397d1bf42,22,40),(0xce0225d3a68cfd410,22,55),(0x11a7190885e4d92ff8,22,57),(0x7e50b4170002d5538,22,60),(0x22d4aaae3289e824,23,40),(0x35dce5db15d5fad70,24,35),(0xdaf506ce793731aa,28,40),(0xaaed2530445abbbc,31,40),(0x1a14440e9418e64e34,34,44),(0x407b7d3691174c320,35,38),(0x486fe5fb6ffcb945a,35,40),(0xa83596eca77ea5b81a,35,44),(0x47baf4535c6df775e2,35,55),(0x43bea35181f6910428,35,59),(0x3edc711d88aa4d84d8,35,60),(0x147c5d4e146bfa9662,36,40),(0x13ca663bbe2e85151fc,36,44),(0x6805a3939880211728,36,47),(0xd0948bf892d403e6d8,36,57),(0xeaa6ab1db111a4228,36,60),(0xdfb29d70e632fa8c,38,50),(0x114036cc2edc72a24,39,57),(0x1b718243aac60564,40,40),(0x111fb29ab8ee55ab2,40,45),(0x27f17c4ace3f3f037,40,47),(0x27d78e42874cc3eb7,40,56),(0x7faca4df2e879f86a,40,57),(0x43b71428ba59929b4,43,43),(0xe2f1b51a478bb9ac4,43,45),(0x1726bac41abaf76520,44,44),(0xafc147eadf5a283c9,44,47),(0x50b987cb9c749db5fc,44,50),(0x1c79d48e3724ef4f62,44,56),(0x6146dd7a915a16d690,44,57),(0x72fa3293224c59afaa,44,62),(0x22444cf85d8901210,45,45),(0x8b5268d7865e43f8c,45,47),(0x108c28c646dc8550d0,45,54),(0x177e5833317729de4c,45,56),(0x21706156174021681c,45,59),(0x4f8f343fa8d85705c,45,61),(0x3c83f7555c8329961c,46,50),(0x24453545f02c9f6ff4,46,62),(0xa76426891a5af32e8,47,56),(0x4b1013c805ccf15b90,47,57),(0x46a075fc4994cb6164,48,48),(0x4150ab602e99d070d1,48,55),(0x62d2df1e7ecdcea9f8,49,50),(0x2f29dd920c9bda4e34,49,62),(0x792a3d07176ffc0f08,50,54),(0x1b2a9503c69cf89954,50,59),(0xf85ca20b9613de2a4,54,56),(0x4b952336a0d11112f8,54,62),(0x258b73192382a7f368,55,57),(0x52ed006c3ad131b4c,56,56),(0x7e3d8088f4df18580,56,57),(0x5c183c0c8412400d64,57,57),(0x1fa16462f1a5692c28,57,62),(0x19a0fc1684458f091c,59,62),(0x74fabe7f08da9cdfc,60,62),(0x51dd267430d7f920,61,61)]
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
theorem conclusion : AffineWireTree.Solves t2513 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2513

namespace W113Vega13.C00.N2514
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2514
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2514.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x9b9280d,0x100100121100,[.raw 2 0x37df75f 32 0x12b02503e193c283b2838503701280127201f0a190617061506142c0d01af1b]⟩,⟨2,0x4a3ca67,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013c020604]⟩,⟨2,0xe0f2cf,0x110201000110,[.raw 2 0x35fdfd7 27 0x130020f3b2339233714353c320328101f081a02190218080d5017]⟩,⟨2,0xa36c7ac,0x110110001120,[.raw 2 0x35d7f5f 10 0x135020132012e012d06]⟩,⟨2,0x3d053b4,0x1001010100120,[.raw 2 0x1f777df 10 0x13302013d0224020306]⟩,⟨2,0x60b3151,0x1002010100110,[.raw 2 0x1ff77d7 8 0x133020136020304]⟩,⟨2,0xfaba36,0x1002010101110,[.raw 2 0x1ff7757 8 0x133020304013602]⟩,⟨2,0x96176a8,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202012e02]⟩,⟨2,0x5f50b9c,0x2111011000011,[.raw 2 0x3575ff5 6 0x13a02012c02]⟩,⟨2,0x10f10f7,0x1011011000211,[.raw 2 0x1d75ff5 8 0x13c020604012b02]⟩,⟨2,0x4259f10,0x112101011001,[.raw 2 0x35ddd7d 8 0x136020304013302]⟩,⟨2,0x2c4ab8b,0x1001001110021,[.raw 2 0x1f7d5fd 10 0x132012e012d06013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2514.length) := [(0xa40b1,0,0),(0x1481c6,0,1),(0x14832f,0,2),(0x1481dd,0,3),(0x148052,0,4),(0x148288,0,5),(0x148272,0,6),(0x1480c9,0,7),(0x14819b,0,8),(0x148276,0,9),(0x14828f,0,10),(0x1482f3,0,11),(0x1482b2,0,12),(0xa3fe5,1,1),(0x1481b1,1,2),(0x14822e,1,3),(0x147fd0,1,4),(0x14833a,1,5),(0x14833e,1,6),(0x148123,1,7),(0x14849b,1,8),(0x14819a,1,9),(0x148363,1,10),(0x1481f7,1,11),(0x147ef8,1,12),(0xa4103,2,2),(0x14823a,2,3),(0x14826f,2,4),(0x147ff6,2,5),(0x148071,2,6),(0x1481d8,2,7),(0x14836f,2,8),(0x14811f,2,9),(0x14834a,2,10),(0x14839c,2,11),(0x14832f,2,12),(0xa40e8,3,3),(0x1481dc,3,4),(0x148204,3,5),(0x1481e3,3,6),(0x1481e2,3,7),(0x1481da,3,8),(0x1481f3,3,9),(0x1481c1,3,10),(0x1481c5,3,11),(0x1481ff,3,12),(0x15f62633,3,16),(0x207e78d,3,24),(0x12337c45c,3,34),(0x75f00e9,3,36),(0xf361fba,3,40),(0x24c026ea,3,43),(0x11c3fd678,3,44),(0x33220286,3,53),(0x28417634,3,59),(0xa3ea7,4,4),(0x14867d,4,5),(0x1484a2,4,6),(0x14824f,4,7),(0x1482a6,4,8),(0x148356,4,9),(0x1482c1,4,10),(0x147d4b,4,11),(0x147de8,4,12),(0xa4014,5,5),(0x148116,5,6),(0x1482ce,5,7),(0x148135,5,8),(0x148129,5,9),(0x147fc3,5,10),(0x1482c7,5,11),(0x148273,5,12),(0xa407c,6,6),(0x148483,6,7),(0x14808d,6,8),(0x1481d8,6,9),(0x148053,6,10),(0x147f1b,6,11),(0x148214,6,12),(0xa3ef1,7,7),(0x1482e7,7,8),(0x148161,7,9),(0x1480d0,7,10),(0x148724,7,11),(0x147f95,7,12),(0xa3eb9,8,8),(0x148366,8,9),(0x14811e,8,10),(0x148116,8,11),(0x14870c,8,12),(0xa4083,9,9),(0x1481ab,9,10),(0x1483bf,9,11),(0x148108,9,12),(0xa4112,10,10),(0x148502,10,11),(0x14855f,10,12),(0xa3caf,11,11),(0x1484c1,11,12),(0x502bd627,11,44),(0xa4016,12,12),(0x6803f10a,14,35),(0x65961d0,14,45),(0x6aa09ab,14,50),(0xeaeb85f,16,44),(0x72007c4,17,50),(0x1380ea28,18,44),(0x16e511d6,18,48),(0x50b6aaa,18,55),(0xf6686bd,18,62),(0x6538e74,22,57),(0x7147a8a,23,56),(0x88f7d07,24,35),(0x95b4988,31,56),(0x65a2d0b,34,40),(0x30bdea56,34,44),(0x22488169,34,62),(0x418883c,35,40),(0x695156d2,35,44),(0x8824848,35,49),(0x8ac89c83,35,55),(0x4e048a4f,35,57),(0x243a94a1,35,59),(0xe15921d,35,60),(0x9b22c387,35,62),(0xa68e05a,36,40),(0x22f7a4cb,36,43),(0x169e82852,36,44),(0x2ddaca12,36,47),(0x57f3b1e5,36,54),(0x2a6f2ec5,36,56),(0x72adac9d,36,57),(0x82cd5534,36,60),(0x7d025162,36,62),(3290,38,50),(0x16f551,40,40),(0x16b6936,40,43),(0x3128b5c,40,45),(0x121991d,40,47),(0xe15aae,40,52),(0xc17573,40,56),(0x335d69e,40,57),(0x30ac03e,40,62),(0x288baef9,43,44),(0x84f0e8c,43,47),(0x10d718b8,43,50),(0x165050c8,43,62),(0x18ba67b5,44,44),(0x120cc882,44,45),(0xba23eb86,44,57),(0x17e87f61,45,57),(0x1160a16,45,60),(0x52716f53,45,62),(0x4eb099e1,47,53),(0x862d901,47,59),(0x574ed95,48,55),(0x1c8dfa52,49,50),(0x158f567b,50,54),(0x1500062c,50,56),(0x10348404,50,59),(0x7e97110,51,55),(0x42b1155b,53,62),(0x3ff97c1,56,57),(0x4065b492,57,57),(0x187b35e6,57,62),(0x3421954,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xeb3f5,![3,17,-7,0,40,-23,-6,-10,-13,-8,-19,36,17]),(0x30729,![14,-3,25,0,-28,-18,-24,-8,15,-1,34,23,40]),(0x386a9,![24,-9,-21,0,19,-24,-22,24,40,-21,9,-12,-19]),(0xafeb7,![5,17,0,0,7,-7,-19,33,-28,10,-2,-40,31])]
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
theorem conclusion : AffineWireTree.Solves t2514 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2514

namespace W113Vega13.C00.N2515
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2515
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2515.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xb56f4ac9340128ba5c8a4,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02053b193905380a2e052b01280821041d0a0d2313]⟩,⟨2,0x5db366998ab60f645c22c,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013a02]⟩,⟨2,0x50ec2f66531a9e790de8c,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013a02]⟩,⟨2,0x9b817fe959cf4f160ac48,0x100101211000,[.raw 2 0x37ddd7f 31 0x13c0202933702933102932e0e2a0b29018c1d1e1a03d6161e151e0f09e215]⟩,⟨2,0x7bb7fc6173434d6d226b6,0x110201000110,[.raw 2 0x35fdfd7 27 0x130020f3b2339233714353c320328101f081a02190218080d5017]⟩,⟨2,0x4eaa971fe36652aa05ebe,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13302013c01340132022e08]⟩,⟨2,0x357835c1211e3046c5ea4,0x110101011201,[.raw 2 0x35ddd7d 12 0x136012e012c020308013302]⟩,⟨2,0x830e805fe5293d39084c,0x1001010111200,[.raw 2 0x1f7757f 12 0x13102030401320130012e06]⟩,⟨2,0x43a626a434101f1338f88,0x1100111200,[.raw 2 0x3f5f57f 14 0x1390136012c020308012e020c04]⟩,⟨2,0x3d6719ec852940bcf1da,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202012e02]⟩,⟨2,0x91f672b9adbce6c943ba,0x2100111100,[.raw 2 0x3fdf55f 12 0x1390136012c020308013a02]⟩,⟨2,0x63370a2e1c8b5a9acda4,0x1001010111021,[.raw 2 0x1f7757d 8 0x13b022204013002]⟩,⟨2,0x654678201ce959603a7ba,0x1001010111201,[.raw 2 0x1f7757d 12 0x1320131012e020308013002]⟩,⟨2,0x6b6ce9539ee25fe8dd282,0x112101010001,[.raw 2 0x35dddfd 8 0x136020133020304]⟩,⟨2,0x18d67cef2c26a049054f0,0x1000210100110,[.raw 2 0x1ff77d7 10 0x1330224040136020304]⟩,⟨2,0x28a5aab8200dd75e9a76,0x110110001120,[.raw 2 0x35d7f5f 10 0x135020132012e012d06]⟩,⟨2,0x3ffd4ffec3f4fa9288e9c,0x1001001110021,[.raw 2 0x1f7d5fd 10 0x132012e012d06013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2515.length) := [(0x38e91ae2c62118a4ad3cc,0,40),(0x12779190293b0d45c7d5b4,3,15),(0x1fd52418eef3689d934e68,3,16),(0x2da5f5f92c09f057e9e9a,3,40),(0x176c2632d8fab714ea012,3,41),(0x33141abc3fb3ca5d3e3e4,13,13),(0x15a1030a2a55d58f8dd94,13,50),(0x16f16004bdf2b84e940ce0,13,58),(0xb08df0f9510e433e4543e,13,59),(0x1870e1fb22f56899ef2fc4,13,60),(0xafd2ddd5f7eece88b44,14,22),(0x149f6d37f1a230b227b94,14,35),(0x12a8222264af544ce7d70,16,43),(0x12c457a9644da290450a58,16,44),(0x9a67a091f8354567f5046,16,46),(0x2c3c348f8a2490350a140,17,60),(0x151c30bad22149bea0f506,18,43),(0x2c0d95954cce7a176735c,18,46),(0x3144b39360937b0acf2fc,18,56),(0x73ddca7282704bc4ba84c,20,57),(0x700bfcae9487673fae486,21,55),(0x13f1112cd0845d44c9819e,22,54),(0xfafa7266349b2f13cd916,22,56),(0x63ae8c7eb11bef67b5fe0,23,36),(0x5f6af802d0851742b3c,23,40),(0xa2d029a88059a451cacaa,23,57),(0x8d9a73a935d134f7f5d84,24,57),(0x3a01f8e0558e3688b8c88,24,60),(0x93d4c2b6269974998758c,25,50),(0x1285a44d2145577870e97c,25,60),(0x4bc551b17685b1e8c6e3a,26,50),(0x258c332626850bc666afe8,27,36),(0xdfe6df6cee0ddd4c1dd24,28,55),(0x76a103770d1b2d3741a18,29,29),(0x3891444d18618aa9921b8,29,36),(0x180c8696fb222d32910,29,45),(0x16b169f454e3ca5af4b86,29,52),(0x12d94dc03e822b6b1e5db0,29,57),(0x1d793165c1d148e2ff9f9c,29,60),(0x131928b9ddbbcbe7dc2c0,30,55),(0xe2f9e88be2792d4c8044,31,36),(0xecef8744f5157db41dfa,31,40),(0x28b6c987c99307b4f9f6c,31,48),(0x35e9faa1d6250fd4c3456,31,53),(0x2346ee1f2ee38c8ab71f60,32,36),(0x8a6b4c367a2a13a05417a,32,53),(0x3a2e5c08d26929a75ddb6a,33,50),(0x43526cf08bcf03ab388ea,33,58),(0xab2431d6e9dcdaef3b97a,33,60),(0x12b5fd94ab505f5678f8a,34,38),(0x5d48aaabf76ca58087330,34,59),(0x16387b4a71d5498919f86,36,38),(0x495d8629c0f6547a94be7,38,60),(0x57fbc70d5fec0fd5850d,39,53),(0x9e01c82d2c3f88250236,39,56),(0x756b75783beb0fbcddf1,39,57),(0x1a698eddb1a782a3de7eb,40,44),(0x2852eada1060fd8be738,40,50),(0x81dd6f25efab6838b3d00,40,54),(0x7f75ea2823b48ac0bbd7,40,56),(0x179640b3b79a5164155b4,40,57),(0x3b2403095036483d08a8,41,44),(0x14ea4aa6bf3b8b0c2174b,41,56),(0x22cb83cfbb8d790167ed,41,59),(0x770d77764e3f280083fe,41,60),(0x14c34d36c4056a5ab7b0d,42,55),(0x11dc81c64d7f2aa24dce5,42,56),(0xf294d0e60002cf3e06582,45,56),(0x338f253442dbbd00ced982,48,48),(0x7c667046af8263b6e73d45,49,50),(0x2d53f561908216e0d15c22,50,56),(0x10c58a843114ec8c82eb25,52,57),(0x123709174644bd0326ef94,57,57),(0x188bf175f9e16fcf5cbbf3,59,60),(0x1e48e413e21fd2c2f4b294,60,60)]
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
theorem conclusion : AffineWireTree.Solves t2515 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2515

namespace W113Vega13.C00.N2517
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2517
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2517.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x14c0e8a583918c2fa4,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13702012e0209020306]⟩,⟨2,0xad0b3b208ccd03dfa,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13302013602240223020308]⟩,⟨2,0x1f169a9f9b53845fc2,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x11c657073bcad763e8,0x1002010100110,[.raw 2 0x1ff77d7 8 0x133020136020304]⟩,⟨2,0x30f8bb1a44596784e,0x1002010101110,[.raw 2 0x1ff7757 8 0x133020304013602]⟩,⟨2,0x7ec0a19af6d9639f6,0x1000210100110,[.raw 2 0x1ff77d7 10 0x1330224040136020304]⟩,⟨2,0x50788b7b4272bc476,0x110101010201,[.raw 2 0x35dddfd 12 0x136012e012c060133020304]⟩,⟨2,0xb82d2d063b65afe,0x110101011201,[.raw 2 0x35ddd7d 12 0x136012e012c020308013302]⟩,⟨2,0x74be9e7db680cefb2,0x1001010111201,[.raw 2 0x1f7757d 12 0x1320131012e020308013002]⟩,⟨2,0xf7e8288b54de30f12,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1390136012d06012e020304]⟩,⟨2,0xdd22a05738820f7d4,0x1001010110200,[.raw 2 0x1f775ff 10 0x131020132012f012e06]⟩,⟨2,0x6c1582b92d81519fc,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13902012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x2225de28db5006710,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x5b224c386c3f27c36,0x110012000111,[.raw 2 0x35f7fd5 12 0x12e0201390136012d020308]⟩,⟨2,0xd6e459e1c2600508,0x110012001111,[.raw 2 0x35f7f55 12 0x12e02030401390136012d06]⟩,⟨2,0x9a9499c375f64baa,0x110110201100,[.raw 2 0x35d7f5f 16 0x139013601350223080132012e012d06]⟩,⟨2,0x76718a285ce9c2c6,0x110210001110,[.raw 2 0x35f7f57 14 0x13502013901360132012e012d0a]⟩,⟨2,0x7d66c9ebfccbed0b6,0x112101010001,[.raw 2 0x35dddfd 8 0x136020133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2517.length) := [(0x5d28b2356fc6378248,3,13),(0x7da896c671ec99188,3,39),(0x767f3d098c34f256a,3,40),(0x22f614d95297e22428,13,14),(0x6db28f60d719712fb8,13,44),(0x8d9a0da8d3c8067aa,13,45),(0x6f63193e1fc40e58,14,22),(0xaece683e9cf76ab4c8,14,35),(0x92cb1c69b0d407846,14,53),(0xf8e5bba9c94b34838,15,35),(0x242a52d2355b0b164e,15,44),(0x7741cf14079999380,15,56),(0x40ec851846f585ee2,15,57),(0xa7c343126a3fb90d6,16,49),(0xa59e5c3370d1b60c4,17,35),(0x1b7a1740fffbc37876,18,44),(0x107185a47fdf14453c,19,49),(0x115e75904bddf04364,20,35),(0x22722a676d143dedbe,21,57),(0x21c78946a57821e50,22,22),(0x225d307f059879d20,22,35),(0x1c873c7a295012fc4,22,46),(0xc7c225ea6ab3ecdc0,22,49),(0x5472d7309dac54bc8,22,56),(0x93bcb08d68e574464,22,57),(0x4a0c630fc20d014bfc,24,35),(0x7bb07dda2f415d3dc,24,51),(0x7741cf14079999380,25,43),(0x101f378a9f52e37500,25,49),(0x9715a31c516137338,25,50),(0x8c5e71e71208967cc,26,43),(0xf4348d4c5f3f8e4d0,26,49),(0x205b530ebaf07d9514,26,55),(0x94856020377fd286,26,57),(0xe86b1fa4fe35dad9e,27,53),(0x9c19d50b33f071c4a,27,57),(0x1ac354543dc3928dc4,28,29),(0x92d4073e681af6850,29,29),(0x1b75815359542d4b4c,29,32),(0x25765a99cefb14d66,29,48),(0x3d4481d677e628156c,29,54),(0xbde8a18b0eed96b20,30,54),(0x5e759f31544af3d14,31,31),(0x1fc1ffe3ab7c80a7c2,31,46),(0x1dbf042b31b2469606,31,57),(0xcd2259ab9941df5c8,32,50),(0x4376b495aeadd7bb2,32,52),(0x2d8b08e2ba86936ea0,32,55),(0x7b624f4c230a197b6,32,56),(0xc1361f53cf4b9c5268,33,35),(0xe52071b2b43f334,33,43),(0xaf6b2796a7857ffd4,33,56),(0x50e337b359044ed3b6,33,57),(0x12ebc94f52c6502ae6,35,38),(0x1ad18f17776dbe5018,35,40),(0x8129f8d0a9517450a,35,42),(0xa456f2c7c9ccce0a44,35,50),(0x2070ee1ae5c20ce6c,38,53),(0xb98c984b1574c9676,38,57),(0x52d92ccd30a3858a,39,47),(0x5a06e8025e9047,40,40),(0x74c72f4a600866c2,40,46),(0xbb92bd2fba89d2e59,40,54),(0x75962bcea2f24bf10,40,57),(0x4c9035b4779787bd3,41,49),(0x232476c6e3792384c,42,46),(0x143e8a63be98bc821,42,57),(0xb659cd93394a87ba0,43,44),(0xa79c641d45c63e3ce,43,55),(0x1a2e89dd2c7286a28d,45,45),(0x4bca98f837b180b02a,48,48),(0x2efb4fe85d47848e1d,51,51),(0x21ab6a0187a1252bb2,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2517 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2517

namespace W113Vega13.C00.N2519
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2519
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2519.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,61482,0x1000100120100,[.raw 2 0x1fdf7df 10 0x1370201390207020306]⟩,⟨2,11836,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020139020704]⟩,⟨2,0x2d424,0x100121100,[.raw 2 0x3fdf75f 22 0x13a0202290128012701261421141a0a0e3c0d01af11]⟩,⟨2,95396,0x100111200,[.raw 2 0x3fdf57f 22 0x13a02012a01290128012701261421141a460e01af11]⟩,⟨2,34442,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202012e02]⟩,⟨2,30625,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13702012e0209020306]⟩,⟨2,8799,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,34798,0x110101010021,[.raw 2 0x35dddfd 10 0x1390224040133020304]⟩,⟨2,0x23418,0x110101210001,[.raw 2 0x35dddfd 32 0x143a0a3837370a30372e04286424018c2302211e1d0c1c041678190133020304]⟩,⟨2,24479,0x110101211001,[.raw 2 0x35ddd7d 25 0xa3a0538052f0228322446230c21041d061c02163c15013302]⟩,⟨2,54226,0x112101010001,[.raw 2 0x35dddfd 8 0x136020133020304]⟩,⟨2,10128,0x112101011001,[.raw 2 0x35ddd7d 8 0x136020304013302]⟩,⟨2,0x218a0,0x1001001110021,[.raw 2 0x1f7d5fd 8 0x12d020004013502]⟩,⟨2,32037,0x1000110100120,[.raw 2 0x1fd77df 10 0x1330224040139020304]⟩,⟨2,0x1de5f,0x1000110101120,[.raw 2 0x1fd775f 10 0x1330224020306013902]⟩,⟨2,12126,0x110110001120,[.raw 2 0x35d7f5f 8 0x13502012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2519.length) := [(1128,0,0),(3218,0,1),(2561,0,2),(2827,0,3),(2714,0,4),(2344,0,5),(2548,0,6),(3160,0,7),(3463,0,8),(3305,0,9),(1795,0,10),(2559,0,11),(3087,0,12),(1411,1,1),(2481,1,2),(2594,1,3),(3016,1,4),(3268,1,5),(3266,1,6),(2478,1,7),(2201,1,8),(2915,1,9),(2457,1,10),(2717,1,11),(2807,1,12),(1288,2,2),(2593,2,3),(2625,2,4),(2517,2,5),(2653,2,6),(3239,2,7),(3390,2,8),(2934,2,9),(3008,2,10),(3098,2,11),(3034,2,12),(1424,3,3),(2846,3,4),(2772,3,5),(2782,3,6),(2822,3,7),(2831,3,8),(2796,3,9),(2833,3,10),(2801,3,11),(2820,3,12),(28013,3,15),(0xced05,3,16),(0x1be68,3,20),(84459,3,24),(20265,3,26),(78593,3,31),(1414,4,4),(2871,4,5),(2856,4,6),(2700,4,7),(2682,4,8),(2969,4,9),(2339,4,10),(2559,4,11),(2767,4,12),(1286,5,5),(2809,5,6),(2904,5,7),(3151,5,8),(3221,5,9),(1905,5,10),(2537,5,11),(2740,5,12),(1495,6,6),(2570,6,7),(2634,6,8),(3037,6,9),(2201,6,10),(2539,6,11),(2497,6,12),(0xbaf51,6,35),(1297,7,7),(2463,7,8),(2211,7,9),(3295,7,10),(2841,7,11),(2859,7,12),(1077,8,8),(1956,8,9),(3712,8,10),(2924,8,11),(2865,8,12),(1260,9,9),(2588,9,10),(2534,9,11),(2652,9,12),(2081,10,10),(3206,10,11),(2058,10,12),(1432,11,11),(2608,11,12),(0x5da18,11,50),(1775,12,12),(0x186705,12,35),(85242,12,46),(0x3cb5c,12,57),(0x1bf9c,12,58),(0x1bfa8,13,35),(82883,13,40),(0xe2ae1,13,45),(0x10cc8e,13,56),(0x1e053,14,35),(0x3ea48,14,50),(0x19f72,14,52),(33897,15,56),(10841,17,40),(0xa1048,17,58),(87629,18,50),(12206,19,40),(0x267a3,19,58),(4693,20,40),(0x22282,20,56),(0x6b190,20,58),(16321,21,40),(8935,22,39),(13933,22,44),(66142,22,51),(72953,22,56),(0x67670,23,48),(0xe22aa,23,58),(12053,24,40),(34715,24,55),(98625,24,56),(0x1f752,25,45),(0x48f3c,26,45),(0x542a1,27,56),(15085,28,40),(0x22c9e,28,55),(0x2c959,29,55),(16415,29,56),(39188,30,40),(38195,30,44),(0xce1da,32,56),(14170,33,40),(0xe4061,34,55),(0x139641,35,54),(0x281ba7,35,55),(0xfc55d,36,43),(0xc8db2,36,51),(3062,37,40),(2336,38,56),(66192,39,51),(63210,40,52),(34025,41,58),(0x9572b,44,58),(98394,45,46),(0x74c94,45,50),(0x8b102,45,51),(0xe8cd7,45,53),(0xa4707,45,58),(0x13c94a,48,48),(0x16760f,48,52),(0xa34ac,48,56),(0x5cf27,51,51),(0xa6a67,51,58),(10276,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(37469,![0,1,-1,0,4,-2,-2,-1,-1,-1,0,3,0]),(461,![36,-14,16,0,4,25,7,-22,-40,-26,22,0,2]),(1282,![15,-9,16,0,-6,-5,-18,11,11,-11,-14,1,40]),(1632,![11,13,-13,0,11,14,14,-9,-13,13,-40,-12,10])]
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
theorem conclusion : AffineWireTree.Solves t2519 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2519

namespace W113Vega13.C00.N2521
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2521
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2521.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x330451e112c961864,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13702012e0209020306]⟩,⟨2,0x13132387d0e745f0e,0x1000100120100,[.raw 2 0x1fdf7df 10 0x1370201390207020306]⟩,⟨2,0x8c8ae38cc1031425c,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x55659a9220fc6f964,0x110101001210,[.raw 2 0x35ddf77 10 0x12f0201320131012e06]⟩,⟨2,0x790faa7425dd51504,0x110100201100,[.raw 2 0x35dff5f 22 0x13b02012a01290128012701261421141a461901af11]⟩,⟨2,0x21892deacdd404186,0x110101010201,[.raw 2 0x35dddfd 12 0x136012e012c060133020304]⟩,⟨2,0x4ed17122e0329c4b6,0x110101011201,[.raw 2 0x35ddd7d 12 0x136012e012c020308013302]⟩,⟨2,0xf89eb278550daf62,0x1001010110200,[.raw 2 0x1f775ff 10 0x131020132012f012e06]⟩,⟨2,0x145bb110add7f4158,0x1001010121100,[.raw 2 0x1f7775f 10 0x1310203040139022404]⟩,⟨2,0x7390912df05e82836,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013a02]⟩,⟨2,0x7f2f6c9e946830b22,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013a02]⟩,⟨2,0x2f1f7ca3b3022e1f2,0x1001010100120,[.raw 2 0x1f777df 10 0x1330201390224020306]⟩,⟨2,0x23fe2989ac4ef7efc,0x1001010101120,[.raw 2 0x1f7775f 10 0x1330203040139022404]⟩,⟨2,0x673b9b5f60b02856,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202012e02]⟩,⟨2,0x1fdee3cebb8aaa1da,0x1000210100110,[.raw 2 0x1ff77d7 10 0x1330224040136020304]⟩,⟨2,0x2cfabee4f84abbef0,0x110110001120,[.raw 2 0x35d7f5f 10 0x135020132012e012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2521.length) := [(0x4ad41b23d24d195924,3,13),(0x33e9859fa5b096597c,3,16),(0x9900ee766c7e45026,3,40),(0x6112c9ea8eaaf5b2,3,42),(0x531f3625cfa7a2a68,13,13),(0x228355e07bde702656,13,44),(0x6a031b468c19f90d2,13,57),(0x2879729881e3ed190,14,22),(0x14e008243afc159b6,14,44),(0x17204ce872ab575f0a,14,58),(0x178accca53f08b4a2,15,50),(0xe3ab2499daa215aca,15,56),(0x73e0e2d982a298126,16,44),(0x989e865bd23194a08,16,46),(0x10d6369fee3fa7016c,16,49),(0x17d9a723738f356ea2,17,59),(0x23d8d76b54cbe99d0,18,44),(0x173e7cef129a11684,22,31),(0x50f2e53103c7da32,22,40),(0xb4e17d2d3a76f2af2,22,44),(0x5d2b00c8d76a40e1e,22,46),(0x48d80b242a27ad092,22,53),(0x2041a96083c2b2bb4e,22,59),(0x7a469a3cc0ccd7bd4,23,23),(0x3f7d423950d575784,23,25),(0x84071fea2da6d2050,24,36),(0xb55f14f60c20dadee,24,51),(0x2f1c15553826118f0,24,53),(0x10ae4f1f7966261346,24,59),(0x3ee89e537538afb4,25,38),(0x75e2623de08564aec,25,46),(0xe63f6ba6bc731a26c,25,48),(0x1504d8ebacb65e775c,25,49),(0x2a306c13a4e05f424,26,44),(0xd8e155db37b0be734,26,59),(0x213e64018dab8b77e,27,59),(0x1163d34676077dcd8,29,29),(0x1e1ffd8fdec2ba7a4,29,32),(0xa6d31e99830d89f4a,29,48),(0x5c2ba0ffa34d03688,31,52),(0x5672474f384e5a3a8,31,55),(0x3e5d16939e53a6d470,32,36),(0x90296b08fce16124,32,40),(0x3c23a98189cc7953c,32,50),(0x21508553be7e040c4,32,56),(0x41ee9157265275e6,33,40),(0x767a4b86b7b98bfcc,33,50),(0x158a2789b6df2408d8,33,56),(0xaf9d1e80856ece326,33,59),(0xaba4682432660ecc,36,38),(0xed7610714879c3da,38,45),(0x358fc764cd19a3fa2,38,53),(0x225d6766d30c1ffcc,38,59),(0xd239fa9d87769f40,39,48),(0x2820d3f348d12d82d,40,44),(0xcc0e1c39868ce16c,40,46),(0x3000c5b8d5624e7e1,40,49),(0x49180d00ac3342da3,40,54),(0x10517b697f630270f,40,57),(0x171b68be729ed0669,42,59),(0x53494d515c3b0a1ea,43,50),(0xce963d1be4699f824,43,57),(0x9f7eb085add234b3c,44,50),(0x1603bb0c9eb1815dcc,45,45),(0x5ca77896e6dcb7378,45,47),(0x4968f93e7df63a3aa,45,48),(0x67fe50fb16bd36e3a,46,50),(0x198d3783510d3a5777,46,58),(0x4e6cdf8c38fdecf9de,49,50),(0xdda86e4b0e184a919,49,51),(0xfcf70c392bd089dc4,49,56),(0x793dbce09aa87358b,51,51),(0x32cf661bb126719de,52,53)]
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
theorem conclusion : AffineWireTree.Solves t2521 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2521

namespace W113Vega13.C00.N2523
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2523
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2523.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4816020,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x5bf8f7b,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020139020704]⟩,⟨2,0x5832373,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x3d1a999,0x110101001120,[.raw 2 0x35ddf5f 8 0x12f02013b022204]⟩,⟨2,0x39e591a,0x110101000210,[.raw 2 0x35ddff7 12 0x1300201320131012e020308]⟩,⟨2,0x250d244,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13302013602240223020308]⟩,⟨2,0xb0ae0e4,0x1001010100120,[.raw 2 0x1f777df 10 0x1330201390224020306]⟩,⟨2,0x3255989,0x1001010101120,[.raw 2 0x1f7775f 10 0x1330203040139022404]⟩,⟨2,0x97e67b,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013a02]⟩,⟨2,0x46ba29e,0x110101211001,[.raw 2 0x35ddd7d 12 0x13602240223020308013302]⟩,⟨2,0x161d207,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202012e02]⟩,⟨2,0x1a5360f,0x112101010001,[.raw 2 0x35dddfd 8 0x136020133020304]⟩,⟨2,0x57c05cd,0x1001010110021,[.raw 2 0x1f775fd 8 0x13b022204012f02]⟩,⟨2,0x132bc97,0x110110001120,[.raw 2 0x35d7f5f 10 0x135020132012e012d06]⟩,⟨2,0x3a46c50,0x2111011000011,[.raw 2 0x3575ff5 6 0x13a02012c02]⟩,⟨2,0x125f69,0x111011001211,[.raw 2 0x3575f75 10 0x12e0209020306013702]⟩,⟨2,0x13966d1,0x1011011020011,[.raw 2 0x1d75ff5 10 0x13b0134012e06012b02]⟩,⟨2,0x3c2171,0x1211011000011,[.raw 2 0x1d75ff5 6 0x13a02012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2523.length) := [(81656,0,0),(0x27fbb,0,1),(0x27fe6,0,2),(0x27e28,0,3),(0x27e27,0,4),(0x27e4b,0,5),(0x27e4e,0,6),(0x27e45,0,7),(0x27e30,0,8),(0x27e30,0,9),(0x27e48,0,10),(0x27e70,0,11),(0x27e3d,0,12),(81864,1,1),(0x27e97,1,2),(0x27e55,1,3),(0x27ed4,1,4),(0x27e5a,1,5),(0x27e11,1,6),(0x27e06,1,7),(0x27def,1,8),(0x27ead,1,9),(0x27e17,1,10),(0x27e2d,1,11),(0x27e68,1,12),(81692,2,2),(0x27ea8,2,3),(0x27e0f,2,4),(0x27f23,2,5),(0x27e6c,2,6),(0x27e7d,2,7),(0x27e5a,2,8),(0x27ea8,2,9),(0x27ebe,2,10),(0x27dc2,2,11),(0x27e85,2,12),(81749,3,3),(0x27e97,3,4),(0x27e7a,3,5),(0x27e9a,3,6),(0x27eab,3,7),(0x27eb2,3,8),(0x27e81,3,9),(0x27ea6,3,10),(0x27ec6,3,11),(0x27e89,3,12),(0x16ea281e,3,18),(0x3c44982f,3,43),(0x36bc9bb4,3,44),(0x3c53a33d,3,45),(0x1b27d6c0,3,50),(0x44272da6,3,52),(0x933df39,3,53),(0x105b77b38,3,60),(81952,4,4),(0x27d65,4,5),(0x27e59,4,6),(0x27e68,4,7),(0x27e49,4,8),(0x27eac,4,9),(0x27dc3,4,10),(0x27fbd,4,11),(0x27ef6,4,12),(81808,5,5),(0x27ecf,5,6),(0x27ee2,5,7),(0x27ea4,5,8),(0x27e46,5,9),(0x27f09,5,10),(0x27e13,5,11),(0x27e5e,5,12),(81774,6,6),(0x27ec7,6,7),(0x27eea,6,8),(0x27e9c,6,9),(0x27eec,6,10),(0x27eb4,6,11),(0x27e95,6,12),(81754,7,7),(0x27ed3,7,8),(0x27e83,7,9),(0x27ec1,7,10),(0x27e8b,7,11),(0x27e94,7,12),(81812,8,8),(0x27ea9,8,9),(0x27f24,8,10),(0x27ea2,8,11),(0x27e6b,8,12),(81730,9,9),(0x27e68,9,10),(0x27ea6,9,11),(0x27e7b,9,12),(0x2cfb5b9,9,40),(81811,10,10),(0x27e5a,10,11),(0x27e51,10,12),(81874,11,11),(0x27ef3,11,12),(81763,12,12),(0x6f194e,13,40),(0x265d8f75,14,35),(0x1cb784a1,14,36),(0x3add50,14,40),(0x163d45b2,14,45),(0x1c9af06f,14,53),(0x663bf,20,40),(0x543b65,21,40),(0x37bce9,22,40),(0xba9212e,22,53),(0x6aed0b,26,40),(0x71efc6,27,40),(0x1d0c118,28,40),(0x52e72f,30,40),(0x4a331ac,32,56),(0x4a697d,34,38),(0x646ad9a0,34,49),(0x2934972,35,39),(0xdecf717,35,44),(0xf49733f,35,46),(0x4d4bdd83,35,49),(0x6148d19f,35,51),(0x3fd57b8c,35,55),(0x45497533,35,60),(0x542bd20,36,38),(0x32e40766,36,48),(0x8deb4e9a,36,49),(0x670227d,36,54),(0x12140b,38,40),(0xa92cc2,39,51),(0x9c5c7d,40,51),(0x27fbc90,40,57),(0x1d3a863b,43,44),(0x11cda4c2,43,50),(0x2c08f196,44,50),(0x3fda5acf,44,60),(0x12d7b6f,45,46),(0x1b97e09d,45,49),(0x11a800d5,45,54),(0x34ae6f9d,45,57),(0xeb524a5,45,59),(0x3a2e7b97,46,50),(0x63dce6be,46,60),(0x295ba7ca,47,53),(0x13b59fb3,48,56),(0x4683c534,49,50),(0x197ea3bb,49,60),(0x1f92bb2d,50,60),(0x24a609f3,51,51),(0x79b503e,52,56),(0xa27b44f,52,59),(0x6319d29,53,54),(0xaca395,53,56),(0x1e6c11d9,54,56),(0x5ca9fbf6,54,60),(0xf512f9,55,56),(0x10e2a544,56,57),(0x399b043,56,60),(0x283b08c4,59,60),(0xecf0fd4,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x8ded0,![1,-12,11,0,-40,25,8,8,11,-4,21,-24,-9]),(0x1207ea,![4,-2,1,0,2,1,-3,-2,0,-3,1,1,-4]),(0x63f92,![14,-7,12,0,-7,23,0,12,-40,-18,-10,16,28]),(0x4f8fbe7,![3,2,-1,0,-2,-3,3,-2,-1,-1,4,3,1])]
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
theorem conclusion : AffineWireTree.Solves t2523 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2523

namespace W113Vega13.C00.N2524
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2524
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2524.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x65f376fa7a37dba84ec,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c020f3c0a3b3c3932351931282e0228061d061a0a19020d5a17]⟩,⟨2,0x713716080e8421e0472,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013a02]⟩,⟨2,0x94a1aa4f33b7cb78f68,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013a02]⟩,⟨2,0x6543b47f87d9bdba8ea,0x100100121100,[.raw 2 0x37df75f 10 0x12b02013b0134012e06]⟩,⟨2,0xe8cfba36106b913fadc,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13302013602240223020308]⟩,⟨2,0x2b9491fab3ecccae49c,0x1001010100120,[.raw 2 0x1f777df 10 0x1330201390224020306]⟩,⟨2,0x5ff5db78b5816ef894e,0x111001020011,[.raw 2 0x357dff5 8 0x13902012c020704]⟩,⟨2,0x4eb37795751bc481df0,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13c013a013706012e020304]⟩,⟨2,0x117cfd586a91b277886,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020c04012e02]⟩,⟨2,0x164f273aa40ed517da20,0x1102111000,[.raw 2 0x3f5f57f 8 0x13c02012e020c04]⟩,⟨2,0x23fb66d638406b31344,0x1201111000,[.raw 2 0x3f7d57f 14 0x13c02013a013701350132012e0a]⟩,⟨2,0x30794beec24b63f4476,0x1002010100110,[.raw 2 0x1ff77d7 8 0x133020136020304]⟩,⟨2,0x5a935b0c4a6900f87dc,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x6c43413acbb287c8748,0x110101000120,[.raw 2 0x35ddfdf 10 0x13002013b0222020306]⟩,⟨2,0x51217049d2cbd74d314,0x110101001120,[.raw 2 0x35ddf5f 8 0x12f02013b022204]⟩,⟨2,0x578b702471beae87fd6,0x110101010021,[.raw 2 0x35dddfd 10 0x1390224040133020304]⟩,⟨2,0x1a341862527ad5a4d9c,0x110101011021,[.raw 2 0x35ddd7d 10 0x1390224020306013302]⟩,⟨2,0xc3e7675628b4b2f68a,0x1001010111201,[.raw 2 0x1f7757d 12 0x1320131012e020308013002]⟩,⟨2,0x1c74767937c0c9286f4,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013c02]⟩,⟨2,0x6078cc6127b9d92a5fc,0x1000110101120,[.raw 2 0x1fd775f 10 0x1330224020306013902]⟩,⟨2,0x2165adab66d8d2659a6,0x1110210000111,[.raw 2 0x15f7fd5 14 0x13a013701350132012e0a013c02]⟩,⟨2,0x24ba8bd68ccea90ff1c,0x110210001110,[.raw 2 0x35f7f57 25 0x13502053c053b143814370f3614320f2d0128041708153715]⟩,⟨2,0x12f12b48ba42488dff8,0x110100101120,[.raw 2 0x35df75f 8 0x12f022204013b02]⟩,⟨2,0x6c176ecb2d4b0cce,0x1001201110001,[.raw 2 0x1f7d5fd 25 0x53c053b143814370f3614320f2d0128041708153715013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2524.length) := [(0x642024f8a341760d1ae,0,40),(0xb7925816215bef7cf4,3,26),(0x88cb94d413e312b299e,3,40),(0x2bebd60bb7ff4a230230,10,56),(0x1ad35a39a6a5303572b4,13,13),(0xd0aafb9442995543e44,13,43),(0x272c1a0bf260145ee7c,14,55),(0xacf5b28a5b010a5960,15,50),(0x6ceaa6eabcdb0587d62,16,49),(0xd60fefa12172414100e,17,53),(0x263dd232fd848993f20a,18,44),(0xabc7e21e8a594d8d90a,20,55),(0x823da86b4150e165d0,22,22),(0x28bd9d6d181e7f30d3f0,22,34),(0x21f41c811d8a84f1b8d4,22,35),(0xe26c96a38a2865071a,22,40),(0x80884caea8dd422a9e6,22,53),(0x13407cce672c1641f5a8,23,53),(0x109712e9b1205fad8aac,23,55),(0xcabaed0c7cb6eb232320,24,35),(0x6b8bc86bae45767868ac,24,36),(0x1cd4496051a6c0a937b2,24,53),(0x7d3958ad9899764a500,24,55),(0x6a3724d50677bb358c,25,35),(0x32972ee31e5f8a59cd4,26,44),(0xe023852307207c56900,27,35),(0x70aa9f956d74dd64e82,27,55),(0x19e1bd4db481fc5f6084,28,35),(0x4523927f01a20e75ad4c,29,35),(0x6e0674069ea61f96408,29,48),(0x3e5907b1048362392a44,31,36),(0x2b59715316d7cc266fb6,31,53),(0xfbca740c0f1b7c9663e,31,55),(0x4614c52aa4d5fd04ed78,32,34),(0x44d2857eff1cbb86ede8,32,36),(0x1130516d16f2cdc23856,32,53),(0x3b80fc120041c743444,32,56),(0x675b07cdfa5358269c,33,40),(0x1622834d7ba1a095eb3a,33,53),(0xaf84a5630c21b5d5b40,33,55),(0x428c6f8498438f219c0,33,56),(0x874ef41b3a007545228,34,49),(0x52d5b8cfbba28aaa5e94,34,60),(0x2633eb6fb96e8a86fda,35,39),(0xae68f65494666c5caca,35,51),(0xa3096f59a61768b5e14a,36,54),(0x50c39fd48d250bab45,39,53),(0x14dd1275d2a06997dc,39,55),(0x1d37f3c5c0853d9f42,40,40),(0x1519d055f7bb55f2d7,40,43),(0x70dcc25746e7b7da36c,40,44),(0x7ab8ccdf0c025b63959,40,46),(0x2dfb27a19150d101a95,40,49),(0x5ac1c3ac3c0fc91c20e,40,54),(0x77f2d9ca3518b9ee3ed,40,60),(0x22bc117042a28ff2f1c,42,55),(0x12c7e9a93da76b90c4c4,43,43),(0x42952ee46ae0d921043e,43,50),(0x3c5411501acb007f9ec3,44,44),(0x9af0299a7afb4d65bae,44,50),(0x1f747519a3188a7eb8a6,44,56),(0x4fbb94782f047435151e,46,50),(0x4c6b9b36a56609fc8f9d,46,56),(0x27cdde2f2a9c8ed0ac8e,48,48),(0x11f933261a669af20dad,49,51),(0x40dba19d8130f3484ee5,49,56),(0x193fb3ce0978cfa042d7,56,57),(0x5cff275155a6ae90e794,60,60)]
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
theorem conclusion : AffineWireTree.Solves t2524 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2524

namespace W113Vega13.C00.N2528
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2528.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xa87f80b78fcdff6e82e,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020a3a0f370a31052e0a2b0221061d0419080d1e13]⟩,⟨2,0x3fe1e25da50ebb69f72,0x1001010111201,[.raw 2 0x1f7757d 12 0x1370131012c020008013002]⟩,⟨2,0x321c3a5f2ff27866ad8,0x1001210111001,[.raw 2 0x1f7757d 8 0x132020704013002]⟩,⟨2,0xe079d4a0abf735fbf8,0x1001010110201,[.raw 2 0x1f775fd 8 0x131020004012f02]⟩,⟨2,0x57bb236d06c860fa93e,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x1a162873e65e4d1350,0x110101000210,[.raw 2 0x35ddff7 12 0x1300201370131012c020008]⟩,⟨2,0x203ad522432420ca368,0x110101010201,[.raw 2 0x35dddfd 14 0x136012e012c0601370133012c06]⟩,⟨2,0x504e3c4f94cee5df2ae,0x1001010200110,[.raw 2 0x1f77fd7 14 0x1330201370136012c022402230a]⟩,⟨2,0x1415e90b4d50c27f33e,0x110101001210,[.raw 2 0x35ddf77 8 0x12f020131020004]⟩,⟨2,0x18f8ea33a39bd7f25cc,0x1002010100110,[.raw 2 0x1ff77d7 10 0x1330201370136012c06]⟩,⟨2,0xcb42c1ca9253546492,0x1000210101110,[.raw 2 0x1ff7757 12 0x1370133012c022408013602]⟩,⟨2,0x2681835c1b86951fee2,0x1000210100110,[.raw 2 0x1ff77d7 12 0x13302240401370136012c06]⟩,⟨2,0x28794c4408c87f55a1a,0x1000120110100,[.raw 2 0x1fdf5df 8 0x131022404013702]⟩,⟨2,0x19bd7229f7b91054c92,0x110110001120,[.raw 2 0x35d7f5f 8 0x13502012d020004]⟩,⟨2,0x9df2deda3da792cd30,0x111011200011,[.raw 2 0x3575ff5 34 0x643a0293374b3332304b2e642b082a022905280390236422461d3c1903c21b012c02]⟩,⟨2,0xa7c43b89f4fc37f1454,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13a02012d020b020006]⟩,⟨2,0x57252fd27e043a1ca90,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0xdde2c5e3b89b6547a8,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e0201320131012f06]⟩,⟨2,0x990886ede77e520ac,0x112101010001,[.raw 2 0x35dddfd 10 0x1360201370133012c06]⟩,⟨2,0x2076a2b14aafdd4ce96,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2528.length) := [(0x49a0ee7ebe846c8816c8,3,16),(0x429bd38a49da07c9308,3,40),(0xed985d14e6989eb18c,13,13),(0x17128b3899925dfa9e18,13,35),(0x2fe6d96d0cfef29a488,13,45),(0x102f0d4d06c95736956e,13,55),(0xe072b98e6b01e0967b0,14,35),(0x23a4b27d6a3bc96fe4a8,14,36),(0x1531c0b89c56518a54b8,14,57),(0xd3508a954bae589e124,15,44),(0x9fc429031dba77dd9d4,16,44),(0x119246d20a379c969a34,16,49),(0x2697fbe2a98cb17dc24,17,36),(0x190b3a2cc8a55bfb726,17,50),(0x22e43ae61bb7f3bf918,18,18),(0xe99c2c7767a930eacc,18,25),(0x3d393227e38f53ebf50,18,44),(0x875ee434ba73fbec1a2,20,55),(0x1f4a7e69b012a968ef8,22,44),(0x168af5adfec07c590378,22,56),(0x21a8d9733d1dc8db5f80,23,35),(0xaba5dd918c2830a6612,23,50),(0x221dc73bdd5df84ecf5c,24,35),(0x1acece0fd25399a05ec,24,45),(0x6c186ed899c62bff4fe,24,50),(0x1fb29d86664396f6e2e,24,55),(0x7193f8e3d3a3d9b0292,25,45),(0x1c80bc520d8b20528a0,25,48),(0x155a4aac2c2a7ebd1a6,26,44),(0x13a4467fa74871d9cc02,26,57),(0xa0e988e7ac14d83d9fc,28,44),(0x281fc63227ea8b1ac64,29,29),(0xdea2381ed0d0f89e274,29,43),(0xad4ee2de2469f4b672,29,53),(0x1a0dfe48a17ff246b248,31,35),(0x2168645ee4bf227a982,31,48),(0x1571483497cbc1e41eb6,31,50),(0xa296d3760e6e45805e4,32,36),(0x7fba44ff7ef1f3cc848,32,44),(0xa6653ff4759262a209e,33,44),(0xaa321f0f2fe751e97b4,33,57),(0xf31e29ae9ca0275fba6,34,49),(0x1ac17b3ecb4cf036de6,35,38),(0xae652153799100dcd0,36,38),(0x11026e01b70d0e00997a,36,54),(0x283909cd668627ac98f,39,48),(0x34055b11cac6118ea3,39,55),(0x5200fc7670032297d,40,40),(0x1101fe5ef717caa8d0b,40,46),(0x20dd52cb234975dcfca,40,49),(0x1dcf3243fc9fe90772c,40,54),(0x274a8def141a4be7161,40,55),(0x1fdc12ef3d5cc0b8a76,40,58),(0x135cb2ca6a2ef5d48bb,43,43),(0x1393e3b836a88fdc4a0e,43,45),(0x8f1d5959a8761d86e70,43,50),(0xb49f08c7dcb2fdb2e15,43,53),(0x1324e53b52fa42e78c3a,45,45),(0x100599edad576a1b6f14,45,53),(0xdca42322c7a022bd055,45,57),(0x18c02f55bc584bcf5f4,46,57),(0x7e8b1d21d9b58d43c7d,48,48),(0x182bd3389f7dddc91bd,48,51),(0x3c4368b57779cf57f207,48,58),(0x6696bff872a59ab0be19,49,50),(0xf484dcb25531b3af323,49,57),(0x414c6bfcb0a617108c6d,50,54),(0x1836238cdfcf0f8ffa95,51,51),(0x117ebc3817f505dbc923,52,58),(0x5f1595926340ef98604,54,58),(0x1816c6b5904894f12f3,56,58),(0x28decd7ed0137b16fbc7,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2528 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2528

namespace W113Vega13.C00.N2530
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2530
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2530.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x147747716c299510b2,0x1000200111100,[.raw 2 0x1fff55f 12 0x12c02013701360133022408]⟩,⟨2,0x96051853da8bb487e34,0x1000100111200,[.raw 2 0x1fdf57f 15 0x12c02013701360133012e0202020b]⟩,⟨2,0x63e1a84b3157c66f012,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x192b798920150ccc6a4,0x110101000210,[.raw 2 0x35ddff7 12 0x1300201320131012e020308]⟩,⟨2,0x3128c5b42ac85a77a9e,0x1001010111201,[.raw 2 0x1f7757d 12 0x1320131012e020308013002]⟩,⟨2,0x10f1e90c8cf6f413be4,0x1001210111001,[.raw 2 0x1f7757d 8 0x132020704013002]⟩,⟨2,0x1721d43fc756fef998e,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202012e02]⟩,⟨2,0x70b05e3ee3f7290a2e,0x110101011201,[.raw 2 0x35ddd7d 12 0x136012e012c020308013302]⟩,⟨2,0x145bb6f37a25685afba,0x110011000112,[.raw 2 0x35f5fd7 6 0x12e02013202]⟩,⟨2,0x55a2bae01bdb5bb242c,0x1001010200110,[.raw 2 0x1f77fd7 27 0x133020a3b0a370536052e052b28240a230420021c021902121917]⟩,⟨2,0x70140b01043f8de6404,0x110110001120,[.raw 2 0x35d7f5f 10 0x135020132012e012d06]⟩,⟨2,0x21092ec2de9ba2f24e4,0x1001001110021,[.raw 2 0x1f7d5fd 10 0x132012e012d06013502]⟩,⟨2,0x4cd25a19622f4f68b14,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x270c053661f6b7a78ea,0x112101010001,[.raw 2 0x35dddfd 8 0x136020133020304]⟩,⟨2,0x18d5b5bde476e68590a,0x1011011000211,[.raw 2 0x1d75ff5 8 0x138020604012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2530.length) := [(0xe668b007adc730f59a4,13,35),(0x1c6612797db3954ada10,13,44),(0x65b0eddb24df68d50e2,13,58),(0x80184b6bce024b065d4,14,34),(0xd0249cc3647db02d720,14,35),(0x16b75eaa886d148d4ec,14,51),(0x8405b9cc72ea3d91e9c,14,57),(0x33028bba529b07f637c,14,59),(0x32682bb211d8ef3069a,15,44),(0x89041778b3f3ace5922,15,55),(0xf037a397c6082cb733c,15,59),(0x4679cde8e657fc83bc4,16,44),(0x1ec36788e6813bbd518,16,55),(0x854ee9ed1a905389bee,17,53),(0xba90d3fa787f484c18,17,59),(0xa63fe8d2600cfe3671a,18,59),(0x4de30c1eaae72d64e90,19,59),(0x27daea509f5f0af5118,20,55),(0x44498026b3a19e0579e,22,56),(0x9d2a134769a5da1c8,23,40),(0x889b0b83ac77b67a7a,23,59),(0x5f3a2baf0b95a77c9cc,24,36),(0x99be35c1ae67b00450,24,40),(0x797b7ecbff733c52370,24,53),(0x438e45e682c2693776a,24,55),(0x43662e190713f49930e,25,49),(0xa6974886817915faeac,25,59),(0x3252839e3c569c4e8c4,26,59),(0x1336d2132cecc8110ba0,29,43),(0xbafddf43131faacb706,29,48),(0x354acbba1410fb83f56,29,54),(0x95effbf467771815b0,31,40),(0xdbf7527063a21c76bc,31,53),(0x2f749c3936b5ae3d061c,32,36),(0xa7c38a81b5b9584407c,32,45),(0xcbec56acbb07d45ae8,32,58),(0x51738f9beda68f08a5c,33,53),(0xf1e60b9b7df4f0677fe,33,57),(0x109d92275ac22782752a,33,59),(0x3df21b8da27edd769738,34,49),(0x35243e88eb49f25e3b0,35,38),(0x80ac65ede2b63ea692,35,39),(0x73c3c4ba3085bedc64c,35,45),(0x41f2b9c30a2cdc33cee8,36,49),(0x1aacca3156942e2694,38,45),(0x7a2a52e27fba3fc71c,38,55),(0x3926acc13aa85d5fab,38,57),(0x7e5773bb87f50211a6,40,43),(0x13ac82d20d660abf93b,40,44),(0x64a79e5e62028a8b1d,40,47),(0x117cb1d74603245c722,40,50),(0x334e81c5a99d2773cc1,40,54),(0xc4cc1a730058f49247,40,55),(0x9812651a1374317089,41,55),(0x1edb29291eb4b4b371c,42,48),(0x1006bc31f203cb0ac1f,42,55),(0x682f93e92bfdca9309,42,56),(0x712e116d35b19a9fa7,42,59),(0x64acfa9e2f46c8deedf4,43,44),(0x66075956cf60a0f7afb,43,45),(0x6de29ecd55b6827b4d,43,58),(0x1d3aac450c1b1bd79a20,44,53),(0x19c76b91c772ee27d3f8,45,45),(0xae4edb25eecf1c6f1bb,45,49),(0xbbdfa565ce500f2677b,46,50),(0xe3622dc2a31a5981d5b,46,56),(0x1d33cf1b37333b526954,46,58),(0x2806c1aedbce83fbdddb,47,53),(0x91dcfe876c0e00b33c,48,58),(0x4540e16c774cf7791c0d,49,50),(0x6a34be24c4b584018cb,49,51),(0x1483d446f6c41fa39796,49,57),(0x8e826d2dcbf6d99b530,50,54),(0x9eda45a4ed3f1889e42,53,55),(0x109f39829ded5e32ae9c,53,58),(0x1ee7a7ec66f8355a28d,56,57),(0x1eccfc3188ebf127509a,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2530 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2530

namespace W113Vega13.C00.N2531
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2531
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2531.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x11ba7254,0x1000100111200,[.raw 2 0x1fdf57f 15 0x12c02013701360133012e0202020b]⟩,⟨2,0x1b3714e,0x1001010111201,[.raw 2 0x1f7757d 12 0x1320131012e020308013002]⟩,⟨2,0xc40821b,0x1002010101110,[.raw 2 0x1ff7757 8 0x133020304013602]⟩,⟨2,0x243d295,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x46e4979,0x110101000210,[.raw 2 0x35ddff7 12 0x1300201320131012e020308]⟩,⟨2,0x5620de7,0x110101011201,[.raw 2 0x35ddd7d 12 0x136012e012c020308013302]⟩,⟨2,0x6381831,0x1001210111001,[.raw 2 0x1f7757d 8 0x132020704013002]⟩,⟨2,0x3cff281,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x4328aa4,0x112101011001,[.raw 2 0x35ddd7d 8 0x136020304013302]⟩,⟨2,0x17de964,0x1001001110021,[.raw 2 0x1f7d5fd 10 0x132012e012d06013502]⟩,⟨2,0x1fbb94,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2531.length) := [(0x213e2,0,0),(0x422c8,0,1),(0x4221a,0,2),(0x42155,0,3),(0x42535,0,4),(0x41f67,0,5),(0x41ee2,0,6),(0x41fdb,0,7),(0x42091,0,8),(0x42412,0,9),(0x422e2,0,10),(0x42170,0,11),(0x42505,0,12),(0x21192,1,1),(0x42270,1,2),(0x42205,1,3),(0x422f5,1,4),(0x42251,1,5),(0x42222,1,6),(0x42245,1,7),(0x4200b,1,8),(0x4227e,1,9),(0x420de,1,10),(0x42120,1,11),(0x42337,1,12),(0x2113c,2,2),(0x4202d,2,3),(0x4219b,2,4),(0x4224e,2,5),(0x422b6,2,6),(0x4224d,2,7),(0x42153,2,8),(0x42297,2,9),(0x42220,2,10),(0x421c8,2,11),(0x42225,2,12),(0x20ea3,3,3),(0x42314,3,4),(0x42359,3,5),(0x42585,3,6),(0x420ca,3,7),(0x4206e,3,8),(0x42282,3,9),(0x422df,3,10),(0x423fd,3,11),(0x42238,3,12),(0x682a57,3,40),(0x85d0bf4e,3,52),(0x7469721a,3,57),(0x2127f,4,4),(0x42114,4,5),(0x420c1,4,6),(0x420e6,4,7),(0x42017,4,8),(0x42340,4,9),(0x4217f,4,10),(0x421c1,4,11),(0x42460,4,12),(0x211f5,5,5),(0x423ef,5,6),(0x42382,5,7),(0x421ef,5,8),(0x42104,5,9),(0x42189,5,10),(0x4225b,5,11),(0x421ce,5,12),(0x21238,6,6),(0x423e9,6,7),(0x423b4,6,8),(0x41f61,6,9),(0x420fe,6,10),(0x422c4,6,11),(0x42073,6,12),(0x2116d,7,7),(0x421cc,7,8),(0x421bb,7,9),(0x42277,7,10),(0x422a1,7,11),(0x421c0,7,12),(0x213fb,8,8),(0x42116,8,9),(0x42442,8,10),(0x424c0,8,11),(0x41dae,8,12),(0x2121d,9,9),(0x422b7,9,10),(0x4211f,9,11),(0x42407,9,12),(0x211d0,10,10),(0x42268,10,11),(0x421d7,10,12),(0x2118d,11,11),(0x42083,11,12),(0x2135a,12,12),(0x553697c8,12,44),(0x2b27b3,13,35),(0x98fd1b,13,40),(0x21ef3ea,13,50),(0x6eb6525,13,58),(0x1ab06025,15,55),(0x20055a,16,40),(0xdf855dd,16,55),(0x334feda,18,53),(0x63738bc,18,55),(0x5c639d2,22,55),(0x8f32c8,25,40),(0x3e5a4b,29,40),(0x159f8f8d,32,36),(0x89869ea,32,45),(0x1d69a9f,33,40),(0x2997bdeb,34,44),(0x592af77,34,55),(0x3679544,35,38),(0x53e8f88,35,40),(0x16742b2ef,35,44),(0x119b8c7e,35,46),(0x3ba5f849,35,47),(0x5ac97ab5,35,54),(0xb3181804,35,56),(0x1763a01,36,38),(0xa6c3e,36,40),(0x9cffa25,36,43),(0xcc40adda,36,44),(0x46f7bcf,36,46),(0x2a994ee6,36,49),(0x113dc1cbe,36,54),(0x4021a819,36,55),(0x151af167,36,59),(0x171e45,40,40),(0x2a809dc,40,43),(0x106b25a,40,45),(0x4e1b7be,40,50),(0x2b57a16,40,52),(0x2b1bf,42,55),(0x12fee99e,43,45),(0x18aa9b,43,52),(0xc9e30ff,43,58),(0x7ef94cdc,44,44),(0x1c781f04,44,45),(0x251cdee4,44,52),(0xfc4c6f26,44,53),(0x3f4d7fc2,44,58),(0x38d2c0dd,45,46),(0x1ff2e8bc,45,49),(0x618fced,45,54),(0xbd84f4b,45,58),(0x10dc4fe1,46,50),(0x8d03cb78,46,57),(0x8966911,48,51),(0x1dd2b7f6,48,55),(0xbe3272b6,49,50),(0x97e7926,49,52),(0x7673d1a7,49,57),(0x638895a,50,58),(0xb1169f,52,54),(0x1f59feaf,52,58),(0x38325e8e,52,59),(0x11ff02ca,53,58),(0x7c192be,54,55),(0x1549c8fb,54,57),(0x2d4a3480,55,56),(0x4a84a303,55,57),(0x3d445db,57,59),(0x7be6186,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x87dd345,![1,0,1,1,-1,0,-1,4,-1,-1,-2,-1,2]),(0x5e8593,![1,-1,1,0,-3,0,1,1,0,-1,4,-2,3]),(0x18e134,![40,7,2,11,19,-10,4,-10,-18,-21,-11,-3,25]),(0x1b4290,![9,15,-17,15,40,-7,13,-28,3,-13,-30,14,-24]),(0xad7c9,![40,8,-2,-4,28,-16,-32,-13,-34,29,1,-16,37]),(0xee949,![23,-8,5,-14,-5,-26,-23,-15,40,5,18,7,-22]),(0x17a564,![3,-1,8,40,-2,-3,-16,11,10,-6,-7,-9,2])]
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
theorem conclusion : AffineWireTree.Solves t2531 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2531

namespace W113Vega13.C00.N2532
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2532
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2532.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xba687b7,0x100100121100,[.raw 2 0x37df75f 10 0x12b020139020c020706]⟩,⟨2,0x203b09b,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0xd49e7c,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x1cb8151,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013802]⟩,⟨2,0x32c320d,0x1001210111001,[.raw 2 0x1f7757d 8 0x132020704013002]⟩,⟨2,0x601f893,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202012e02]⟩,⟨2,0xb0a5c65,0x110110001120,[.raw 2 0x35d7f5f 10 0x135020132012e012d06]⟩,⟨2,0x6096274,0x111011000211,[.raw 2 0x3575ff5 27 0xa390f3705330a31142e0a2b021c081b02160211060e3217012c02]⟩,⟨2,0x27246fe,0x1011011000211,[.raw 2 0x1d75ff5 8 0x138020604012b02]⟩,⟨2,0x2cde30,0x1001010200110,[.raw 2 0x1f77fd7 25 0x13302053905320530052b01281e2428230621021f041c2315]⟩,⟨2,0x20fc297,0x1001010100120,[.raw 2 0x1f777df 14 0x1330201390137012c0224020b0a]⟩,⟨2,0x16329b,0x1002010100110,[.raw 2 0x1ff77d7 10 0x1330201370136012c06]⟩,⟨2,0x56bac18,0x1002010101110,[.raw 2 0x1ff7757 10 0x1370133012c06013602]⟩,⟨2,0xf97308,0x110101211001,[.raw 2 0x35ddd7d 25 0x53905320530052b01281e2428230621021f041c2315013302]⟩,⟨2,0x1c357ac,0x112101010001,[.raw 2 0x35dddfd 10 0x1360201370133012c06]⟩,⟨2,0x27ba82e,0x112101011001,[.raw 2 0x35ddd7d 10 0x1370136012c06013302]⟩,⟨2,0x1a54f0f,0x1001001110021,[.raw 2 0x1f7d5fd 10 0x132012e012d06013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2532.length) := [(0x6e1cb,0,0),(0xdc85a,0,1),(0xdc96b,0,2),(0xdc7f0,0,3),(0xdc724,0,4),(0xdca7e,0,5),(0xdc838,0,6),(0xdcc5f,0,7),(0xdc4b6,0,8),(0xdc6c5,0,9),(0xdc85d,0,10),(0xdc425,0,11),(0xdc67f,0,12),(0x6e372,1,1),(0xdc6c3,1,2),(0xdc722,1,3),(0xdc808,1,4),(0xdc8e0,1,5),(0xdc83a,1,6),(0xdc9dd,1,7),(0xdc5f2,1,8),(0xdc8f1,1,9),(0xdc8df,1,10),(0xdc79f,1,11),(0xdc753,1,12),(0xaff8f,1,40),(0x6e2cf,2,2),(0xdc977,2,3),(0xdc8b1,2,4),(0xdc825,2,5),(0xdc827,2,6),(0xdc8c0,2,7),(0xdc717,2,8),(0xdc936,2,9),(0xdc810,2,10),(0xdc8a8,2,11),(0xdca76,2,12),(0x6e497,3,3),(0xdc842,3,4),(0xdc7cb,3,5),(0xdc5c2,3,6),(0xdc767,3,7),(0xdc9b1,3,8),(0xdc72d,3,9),(0xdc6df,3,10),(0xdc7f1,3,11),(0xdc81b,3,12),(0x135952e8,3,34),(0x4860fa8,3,40),(0x405e49f1,3,43),(0x9fcd8083,3,53),(0x6e4b9,4,4),(0xdc7ed,4,5),(0xdc7f8,4,6),(0xdc8cb,4,7),(0xdc57d,4,8),(0xdc68f,4,9),(0xdc7a5,4,10),(0xdc87d,4,11),(0xdc8c1,4,12),(0x6e2ae,5,5),(0xdc7be,5,6),(0xdc2b1,5,7),(0xdcc1e,5,8),(0xdc843,5,9),(0xdc6f1,5,10),(0xdcaab,5,11),(0xdc8b3,5,12),(0x6e433,6,6),(0xdc70b,6,7),(0xdc7fc,6,8),(0xdc781,6,9),(0xdc88d,6,10),(0xdc83d,6,11),(0xdc62d,6,12),(0x6e088,7,7),(0xdccef,7,8),(0xdc7ce,7,9),(0xdc6ae,7,10),(0xdcd08,7,11),(0xdc960,7,12),(0x6e3a7,8,8),(0xdc8ed,8,9),(0xdc8e9,8,10),(0xdc31b,8,11),(0xdc65b,8,12),(0x6e417,9,9),(0xdc780,9,10),(0xdc67e,9,11),(0xdc644,9,12),(0x6e431,10,10),(0xdc85c,10,11),(0xdc786,10,12),(0x6e284,11,11),(0xdc792,11,12),(0x2366ffc,11,40),(0xcd33a34,11,44),(0x2d152a1d,11,57),(0x6e337,12,12),(0x427fc759,14,35),(0x24928e5,14,50),(0x1db60d6,16,44),(0x5c7d82,18,45),(0x6e11b1c,18,48),(0xd09751d,18,57),(0x11188c7c,23,35),(0x15e3f9b,23,52),(0xef30938,24,35),(0x7b5a5e,24,48),(0x3092487,31,48),(0xafb609,31,52),(0x3dc19f3,31,53),(0x1433ce9,34,40),(0x851b3a83,34,44),(0x5261287a,34,57),(0xa8ba84d0,35,44),(0x2fa04b2e,35,49),(0xe0064e3,35,56),(0x2d60c98d,35,57),(0xb11c2d7,36,40),(0x627a59e6,36,43),(0xbda7dfbf,36,44),(0x3e60388,36,49),(0x569e7302,36,52),(0x61a077c3,36,55),(0xaaaec493,36,56),(0xb77609e8,36,57),(0x178a343,40,43),(0x12c414b,40,45),(0x37c9cef,40,47),(0x36034a7,40,50),(0x11f9282,40,53),(0xc2a5cf,40,55),(0x349a0d4,40,57),(0xaab56df,43,44),(0x41f8ac74,43,47),(0x12c5614e,43,57),(0xb8c4183,44,48),(0x1e1fa805,44,51),(0x47a8a4a9,44,53),(0x1366a749,44,55),(0x3c941f,45,49),(0x396148f7,45,57),(0x143d8c45,47,48),(0x5689266,47,53),(0x22b66978,48,48),(0x2d1783db,48,50),(0x7eec9849,49,50),(0x212cd084,50,55),(0x18eca465,51,57),(0x6a0f490d,55,56),(0x357355f7,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3af5a,![17,15,9,1,38,-32,-7,-13,-32,-15,-17,40,39]),(59802,![8,40,16,-33,-22,-14,-19,6,-13,33,-13,-36,20]),(0x5378f,![21,21,-6,10,12,-34,7,-35,14,-1,-11,29,40]),(0x18245ca,![1,-1,1,0,-2,-3,-2,2,4,-1,2,1,-1]),(0x12e5e1,![15,18,-22,-33,2,-24,36,-4,-15,-4,35,17,-40]),(0xf13a9,![32,0,3,-11,10,-26,-6,-40,24,-4,-1,36,-4]),(0xce937,![15,3,-9,-40,3,0,-4,5,-14,19,-4,-8,7]),(0x251c818,![1,-1,2,0,-4,3,-2,1,0,0,3,-3,-1]),(0x58da4,![5,2,-10,-40,8,13,16,-11,-25,8,3,-1,-9]),(0x84c76,![19,2,1,4,23,-30,13,-33,8,-35,17,40,15]),(0x20d907,![2,-1,2,0,-4,0,-2,1,1,0,3,0,3]),(0x24fe9f,![10,12,-8,-40,-7,-12,9,6,-9,9,11,5,-10]),(0x25aa37,![24,-29,-40,15,5,11,13,14,-11,21,13,12,14])]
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
theorem conclusion : AffineWireTree.Solves t2532 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2532

namespace W113Vega13.C00.N2533
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2533
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2533.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x595ff,0x1000100111200,[.raw 2 0x1fdf57f 15 0x12c02013701360133012e0202020b]⟩,⟨2,0x1e8bb,0x110101011201,[.raw 2 0x35ddd7d 12 0x1370136012e022c08013302]⟩,⟨2,17923,0x1001010111201,[.raw 2 0x1f7757d 12 0x1370131012c020008013002]⟩,⟨2,97622,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,81151,0x1002010101110,[.raw 2 0x1ff7757 10 0x1370133012c06013602]⟩,⟨2,0x1de58,0x1001010200110,[.raw 2 0x1f77fd7 10 0x133020138020a020006]⟩,⟨2,19389,0x110110001120,[.raw 2 0x35d7f5f 8 0x13502012d020004]⟩,⟨2,36806,0x1001001110021,[.raw 2 0x1f7d5fd 8 0x12d020004013502]⟩,⟨2,0x20954,0x100101211000,[.raw 2 0x37ddd7f 19 0x1380205310a240a22021d04160215020e0f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2533.length) := [(4942,0,0),(7700,0,1),(9876,0,2),(8731,0,3),(7889,0,4),(9293,0,5),(7923,0,6),(8917,0,7),(8087,0,8),(7993,0,9),(8667,0,10),(9125,0,11),(8221,0,12),(4129,1,1),(6384,1,2),(8737,1,3),(9971,1,4),(8575,1,5),(9913,1,6),(7621,1,7),(9301,1,8),(9273,1,9),(8043,1,10),(8573,1,11),(8699,1,12),(3922,2,2),(9078,2,3),(9127,2,4),(9875,2,5),(9163,2,6),(7995,2,7),(8712,2,8),(8400,2,9),(8177,2,10),(9619,2,11),(8076,2,12),(4269,3,3),(8278,3,4),(8513,3,5),(8296,3,6),(8812,3,7),(8445,3,8),(8436,3,9),(8740,3,10),(8570,3,11),(8581,3,12),(0x507a3,3,13),(0x56d229,3,36),(42465,3,40),(0x2b9152,3,43),(0x8ee28,3,50),(4131,4,4),(7757,4,5),(8163,4,6),(8952,4,7),(8462,4,8),(8676,4,9),(8830,4,10),(7968,4,11),(8928,4,12),(4352,5,5),(7807,5,6),(9210,5,7),(8154,5,8),(8163,5,9),(8944,5,10),(8697,5,11),(8496,5,12),(4085,6,6),(8990,6,7),(8477,6,8),(8626,6,9),(8858,6,10),(8011,6,11),(8842,6,12),(4121,7,7),(8691,7,8),(8673,7,9),(8362,7,10),(8918,7,11),(8436,7,12),(4309,8,8),(8665,8,9),(8696,8,10),(8234,8,11),(8716,8,12),(4413,9,9),(8648,9,10),(8200,9,11),(8835,9,12),(4223,10,10),(8762,10,11),(8507,10,12),(74281,10,40),(0x19d028,10,50),(4373,11,11),(8467,11,12),(0x51af8,11,55),(4366,12,12),(15769,12,25),(0x293b2,12,29),(0x8000c,12,35),(0x1f984d,12,46),(0xb438e,12,49),(0x4014bd,12,55),(86277,13,13),(11759,13,36),(0x14e04c,13,44),(0x1db99,13,45),(0x6a0c5,13,56),(0x757a6,14,35),(0x28e5a,14,52),(0x2d097,14,56),(3403,22,34),(3832,22,40),(0x4320f,22,53),(98402,23,34),(0x3590e,23,53),(12980,23,56),(0x28f74,24,34),(0x24557,24,53),(0x90870,24,56),(1817,25,40),(12437,29,55),(0x3279f,29,56),(40818,31,34),(5571,32,40),(0x2ce27,33,36),(12162,33,40),(0x1e993,34,47),(5356,34,48),(0x574b7,34,52),(0x23925,35,36),(0x3ad91f,35,44),(0x700c5,35,48),(0x20c8e,35,51),(0xbb39f,36,43),(0x17bb49,36,44),(0x1d6a79,36,46),(0x272c1c,36,49),(0x4c3178,36,54),(0x212bb8,36,56),(707,40,45),(38811,40,46),(66265,40,49),(48648,40,55),(0xb2d96,43,55),(0x2ce990,44,44),(20461,44,50),(0x8e048,44,53),(0x991c5,44,56),(0x39ee8,46,48),(0x11706d,47,53),(0x200a9,48,48),(0x3a1f8,48,49),(0x983f4,48,51),(0x731aa,48,54),(0x4715b,48,56),(0x1ed609,49,50),(0x688a9,49,51),(0x31c06,49,55),(0x63631,50,52),(0xa6f60,50,54),(0x3173b,51,52),(0x1524ca,51,53),(0x1bc8f,52,53),(0x9374a,54,55),(0x9f5e0,54,56),(0x9a11a,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(576,![10,10,8,10,32,-30,-10,-16,-26,-7,-20,40,29]),(494,![40,-33,30,6,-17,24,-15,7,-12,-17,2,19,-12]),(47015,![4,1,-1,4,2,-2,-1,0,3,-3,0,-4,1]),(1746,![5,-39,-40,10,26,23,25,-21,10,8,-13,13,-5])]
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
theorem conclusion : AffineWireTree.Solves t2533 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2533

namespace W113Vega13.C00.N2539
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2539
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2539.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1eeded141bc912befab4,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13802012e0209020306]⟩,⟨2,0xe7f510cda8da7bed17e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x15719ac27024b6002ec,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x138020904012e020304]⟩,⟨2,0x54dfe20fdaf489e9e1a0,0x1001010200110,[.raw 2 0x1f77fd7 29 0x13302053a05360535052f052b01283c243c230821021d0c1c14033c19]⟩,⟨2,0x1437336c6be2d40cd1dc,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x119274e000fe4fb0995a,0x110102000110,[.raw 2 0x35dffd7 10 0x1300201350207020306]⟩,⟨2,0x78a393004c41c0fbd08,0x110102001110,[.raw 2 0x35dff57 8 0x12f020135020704]⟩,⟨2,0x88c18bfe5165036c4c4,0x1001010111201,[.raw 2 0x1f7757d 10 0x1310203020006013002]⟩,⟨2,0x1e7d81e77b4295c745cc,0x1001012110001,[.raw 2 0x1f775fd 8 0x135020704012f02]⟩,⟨2,0x4b91293a562adac4ad6,0x1010010001211,[.raw 2 0x1df7f75 21 0x13a0203040136013501330130022b04090206020f]⟩,⟨2,0x2131edad628b1d4ae18,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202012e02]⟩,⟨2,0x629ce301f5ad1a9b9aa,0x110101211001,[.raw 2 0x35ddd7d 29 0x53a05360535052f052b01283c243c230821021d0c1c14033c19013302]⟩,⟨2,0x8282d3c5b4f26478d20,0x100100121100,[.raw 2 0x37df75f 33 0x12b0202ac3a048d3902de3501af34323107280326781d781a321902980d07e817]⟩,⟨2,0x178db5a1f3f7bb4e3c9a,0x100100111200,[.raw 2 0x37df57f 25 0x12b026939019b375035192d01261421141714153e0e02b613]⟩,⟨2,0x27c07a5dc513ee5d8a4,0x110121010001,[.raw 2 0x35dddfd 8 0x136020133020304]⟩,⟨2,0xfa857bdeb809629bb00,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013502]⟩,⟨2,0xd9ef7397e116b7a8bea,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013502]⟩,⟨2,0x2876c523de3746ac3a8,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b02323a1939323502280327322332220a1f141d14190a166417]⟩,⟨2,0x8a7eec52eb9744e69a,0x10110201110,[.raw 2 0x3dd7f57 10 0x1390222040135020b04]⟩,⟨2,0xe12d1a85e2b2be13fee,0x1110010000211,[.raw 2 0x15f7ff5 14 0x13a020b0401390135012b020908]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2539.length) := [(0x94abd732f32078c36488,3,13),(0x43e1ecb97ee2cfa4b3c8,3,16),(0x5969d4cc2629e1e9ed24,3,19),(0x2330ff235bfaf78e8e14,3,38),(0x3d4d6404bea7e395f28a,3,39),(0x1c431f1032ab5c759b8,3,41),(0xa7e10abe9c0bbac44794,11,13),(0x6f801df4bcbc2692ba48,11,14),(0x9ce8a0163c4165f8664,13,13),(0x48bc2ddd7294d83e0306,13,45),(0x7c47aa1352614649c8b8,13,50),(0x187289455c02d5655a3a,13,58),(0x2ec793f41c45e5272534,14,36),(0x1ab2a628f3aa972c3360,15,43),(0xa011c2c4742c83d8998,16,43),(0x605c24e6b8bec00752f6,16,49),(0x4e0d081f914e7a95d22e,16,55),(0x109a2936fcab92c2a84,18,18),(0x1196d3b5ceafedc2f392,18,43),(0x3106c55fe78c4349b7c2,19,58),(0x1139696ef76805eb584,22,40),(0x1ac79558ac78d00a4acc,22,58),(0xc70ade40307a4799c9c8,24,34),(0x1e99453f9478d4791f6c,24,35),(0x1f34a517503e9858d52,24,40),(0xbb5bd93c0b7c72ce410,25,58),(0x51b39fd54a8413c758a6,26,58),(0x2d667c5935105ac24468,28,36),(0xc9651d55bf1587d6d02,28,40),(0x86898a519eddfe5fe12,28,43),(0x1710652e0dc11b31246,28,54),(0x2b42cc2bd5f88af5d02a,28,58),(0x1a626a89c699e355fa8c,29,29),(0xa4bbb09688f8dcf3dd0,29,30),(0x80aa5417386ce5631ba,29,39),(0x20b87016e63733075d22,29,46),(0x1bcdaa13a2e34a97c0a8,29,51),(0x7dd3f1e9a30613a4c56,29,57),(0x7623f2f9643535bd0fe2,30,51),(0xe1caec219626244581c,30,58),(0x483117aeabbc863d530,31,31),(0xc3b5756c3b3c954e398,31,40),(0x5669255b45f1b8f5dda6,31,58),(0x2048caed554df136d5e,32,40),(0x592d95d6af9eac2c046e,32,48),(0x127a11be58bac7adda716,33,43),(0x7a5beb6e8af330368650,33,58),(0x1321bb94e31f93609bfc,34,38),(0xa5887922e802b3833ec6,34,49),(0x35f38624a9d244d67bc8,35,52),(0x2005644e66697326ddae,36,38),(0x1eaa2bafbe1f4cf59ff92,36,49),(0x1da13d198168fc8d5021a,36,53),(0x700df00faf2c37edcc,38,45),(0x120f90caa58c550ab9bf,39,46),(0x133fe51635ab25ee823,39,47),(0x3ed5761735261288d1,39,51),(0x1929a8987440ce1430,40,40),(0x677376e3ebb026d7891,40,43),(0x1a5616e3d464c9c7b8b7,40,49),(0x12e50fbf734107c3b7ac,40,53),(0x5241b3e83a6cfc253b3,40,57),(0xb121a61c41954f93178,40,58),(0x867168575fe9c33146,41,58),(0x15a397b2567821bf85bd,43,50),(0x64800c9afe22915c966,43,52),(0x1f3d5dfd7fc509b694d1,45,45),(0x1891cd68f4ab648f9e5b0,45,49),(0x3685a2ed9c0808748297,45,53),(0x126771baa081b4bf48242,46,58),(0x8bd481e253994c3871e9,51,51),(0x31d0ac09d644038cbf60,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2539 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2539

namespace W113Vega13.C00.N2541
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2541
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2541.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x29acf,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,43046,0x110101011201,[.raw 2 0x35ddd7d 16 0x13701360135012f012b02030c013302]⟩,⟨2,99564,0x100100121100,[.raw 2 0x37df75f 12 0x12b0201370136012d020308]⟩,⟨2,22869,0x100100111200,[.raw 2 0x37df57f 25 0x12b026939019b375035192d01261421141714153e0e02b613]⟩,⟨2,77385,0x1001010111201,[.raw 2 0x1f7757d 12 0x1320131012e020308013002]⟩,⟨2,74424,0x101101211000,[.raw 2 0x375dd7f 10 0x13a0201370224022306]⟩,⟨2,0x28494,0x1001010200110,[.raw 2 0x1f77fd7 12 0x1330201360132012f022308]⟩,⟨2,0x21121,0x110102000110,[.raw 2 0x35dffd7 10 0x1300201350207020306]⟩,⟨2,14505,0x110102001110,[.raw 2 0x35dff57 8 0x12f020135020704]⟩,⟨2,21073,0x110110201110,[.raw 2 0x35d7f57 10 0x1390222020b06013502]⟩,⟨2,1663,0x1001012110001,[.raw 2 0x1f775fd 8 0x135020704012f02]⟩,⟨2,28610,0x102101111000,[.raw 2 0x37dd57f 6 0x13a02013702]⟩,⟨2,25891,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x135020139020b04]⟩,⟨2,4147,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1370224022306013a02]⟩,⟨2,12849,0x10110101120,[.raw 2 0x3dd775f 8 0x139022204013b02]⟩,⟨2,3101,0x1011011020011,[.raw 2 0x1d75ff5 12 0x1370136012d020308012b02]⟩,⟨2,91218,0x1101001010021,[.raw 2 0x177ddfd 8 0x13b020139022204]⟩,⟨2,8483,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2541.length) := [(2707,0,0),(2821,0,1),(4658,0,2),(3632,0,3),(1710,0,4),(2813,0,5),(3769,0,6),(3699,0,7),(4268,0,8),(3360,0,9),(5983,0,10),(3369,0,11),(2799,0,12),(2654,1,1),(1901,1,2),(3636,1,3),(4675,1,4),(3722,1,5),(3238,1,6),(4364,1,7),(2755,1,8),(3615,1,9),(3436,1,10),(3488,1,11),(5522,1,12),(2400,2,2),(3640,2,3),(1970,2,4),(3729,2,5),(4487,2,6),(3151,2,7),(5320,2,8),(3846,2,9),(4065,2,10),(3023,2,11),(1309,2,12),(1835,3,3),(3608,3,4),(3671,3,5),(3623,3,6),(3680,3,7),(3648,3,8),(3635,3,9),(3641,3,10),(3599,3,11),(3642,3,12),(0xf9625,3,13),(0x249b7,3,15),(0xe468b,3,16),(68481,3,24),(0x19bc34,3,34),(41536,3,40),(0x2ae022,3,50),(0x172b74,3,52),(0x72c5e,3,54),(0x7c964,3,55),(0x49591,3,56),(3074,4,4),(4153,4,5),(3853,4,6),(2759,4,7),(3830,4,8),(3434,4,9),(1673,4,10),(3761,4,11),(4223,4,12),(1956,5,5),(3472,5,6),(3540,5,7),(3174,5,8),(3564,5,9),(3162,5,10),(4326,5,11),(3990,5,12),(1592,6,6),(3584,6,7),(3107,6,8),(3275,6,9),(3762,6,10),(3886,6,11),(4282,6,12),(2391,7,7),(3085,7,8),(3817,7,9),(4548,7,10),(3236,7,11),(4512,7,12),(1455,8,8),(3375,8,9),(3769,8,10),(4539,8,11),(3677,8,12),(1443,9,9),(4675,9,10),(4451,9,11),(4353,9,12),(2291,10,10),(2850,10,11),(2412,10,12),(328,11,11),(4076,11,12),(1463,12,12),(74053,13,51),(7328,13,59),(0x2d58f,16,57),(0x699dc,24,35),(5710,25,40),(23758,29,40),(0x27685,29,44),(0x24b96,29,51),(14848,29,53),(0x26706,29,56),(0x34c64,32,36),(0x3cd52,34,44),(0x1cf10d,34,49),(0x170d52,34,55),(0x20a753,35,36),(72325,35,40),(0x19fa1,35,43),(0xa4f4a,35,50),(0x59434,35,55),(0x336c1,35,59),(0x18c667,36,43),(0x2556dc,36,49),(0x2aadcd,36,55),(0x49271,36,57),(56151,40,43),(24639,40,44),(4535,40,45),(20420,40,49),(5503,40,53),(96244,40,54),(47851,40,57),(0x155215,43,44),(0x4563a,43,46),(0x19b859,43,47),(58782,43,53),(0x1d166,43,54),(93561,44,52),(0x92f41,46,48),(0xe9b90,47,54),(0x8de43,48,57),(0x20a58,49,50),(0x22bf8,49,59),(0x3ca5c,50,52),(45632,50,53),(0x181e4c,50,54),(79851,50,57),(0xa8de6,51,52),(87564,51,55),(0xb7e26,52,53),(0x4a078,52,59),(0xa4576,54,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(354,![8,-13,18,0,24,-15,-23,-16,-15,-34,25,25,40]),(113,![29,-40,38,0,-40,-3,0,-13,21,0,36,-7,-28]),(125,![28,1,2,0,-6,-2,-15,16,-15,18,0,-40,28]),(2220,![3,13,-11,0,40,-6,0,-10,-20,6,-35,-5,18]),(16342,![1,0,0,0,2,-2,-1,-3,-1,-1,3,4,1]),(94,![8,-3,4,0,17,-18,-13,-27,-9,-11,29,40,6]),(506,![27,-22,3,0,13,-2,12,3,27,-23,-35,23,-40]),(40,![24,-21,25,0,-33,-5,16,16,15,-2,-4,2,-40]),(553,![40,-12,5,0,20,-22,-10,-10,4,-25,11,1,14]),(597,![5,11,10,0,5,-9,-7,10,-29,7,-8,40,-7]),(258,![28,26,-11,0,-40,-9,-11,38,-24,24,40,-27,25])]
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
theorem conclusion : AffineWireTree.Solves t2541 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2541

namespace W113Vega13.C00.N2542
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2542
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2542.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x339c82d1b784cc84,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13802012e0209020306]⟩,⟨2,0x1615b81d361e0dfc,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x52080b224130ab58,0x100100121100,[.raw 2 0x37df75f 23 0x12b02053b053905370535052c021d0219060d0a030f13]⟩,⟨2,0x58b5cacd1c5f24c8,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13b020135020b020106]⟩,⟨2,0x164e6279cbe3f338,0x1001010111201,[.raw 2 0x1f7757d 12 0x1320131012e020308013002]⟩,⟨2,0x467f5473ea42ba8,0x110102000110,[.raw 2 0x35dffd7 10 0x1300201350207020306]⟩,⟨2,0x31e3aa380e989208,0x1001210110001,[.raw 2 0x1f775fd 10 0x1360133013206012f02]⟩,⟨2,0x1596f882c793d730,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x138020904012e020304]⟩,⟨2,0x5a44420a4df4c88,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x434241c4e6927778,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13302053b05350532052f052b0128142428230621021f041d1e17]⟩,⟨2,0x227fc2117028a4d8,0x110101011201,[.raw 2 0x35ddd7d 16 0x13701360135012f012b02030c013302]⟩,⟨2,0xf9922513843b332,0x110112000110,[.raw 2 0x35d7fd7 10 0x1300207040135020304]⟩,⟨2,0x38499dbafc037466,0x110112001110,[.raw 2 0x35d7f57 8 0x139020b04013502]⟩,⟨2,0x1d2d13c39288f6e8,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202012e02]⟩,⟨2,0x1e0b1d3c5eec92c0,0x101101211000,[.raw 2 0x375dd7f 10 0x13a0201370224022306]⟩,⟨2,0x57ab3481efc5b58,0x1101001210011,[.raw 2 0x177ddf5 10 0x135020b020106013b02]⟩,⟨2,0x2f11445d1135b90,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x152aa81eba288e18,0x1011011000211,[.raw 2 0x1d75ff5 25 0x6939019b375035192d01261421141714153e0e02b613012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2542.length) := [(0x24462588baac7720c,3,15),(0x2f71bcd63a20e0018,3,16),(0xc6ec2e0986768b50,3,24),(0x6b0578c863122630,3,29),(0x486cc5f5b25b2d18,3,40),(0x203aadd8d0b823392,3,50),(0x147cd02e7677d5606,3,56),(0xe88f836ed5a39f40,11,14),(0x139cd4274a3c9770,13,16),(0x1292581e0eb92f70,13,34),(0x4530135cd2ef5170,13,36),(0x5c64e84c97688b0,13,40),(0x69a28e83713c1a10,13,43),(0x239e7cebfff68a90,13,44),(0x203f4c92bf989d08,13,50),(0x2137d40b86c6aa48,13,51),(0xeaa7440d46470d90,13,56),(0x5de65110c1f41de0,16,49),(0x1f6c3a4ceb3c7c08,16,55),(0xd029ff713e6c0698,18,43),(0x21869ae2f9615dae0,24,34),(0x1116159c26943f960,24,35),(0x1a0c6e3032a2fe30,24,43),(0xd2d1e822918d390,29,40),(0x893592a665bfee8,29,43),(0x5f35b178ae9dafb8,29,44),(0x791cc1c3321818c8,29,45),(0xb317a7217e3f1710,29,50),(0x54bf274a6553e158,31,43),(0x5acf1ee4875b540,31,47),(0xdb4588c665e0e4f0,32,36),(0x6489adc41db67560,33,36),(0x95a914688dab948,33,50),(0x23edc6ccc898ae5f0,34,55),(0x882856066e2dfb10,34,56),(0x1382889f4526d7f90,35,36),(0x1f142e80d6b837d68,36,43),(0x164ed81dd0fbc51f8,36,44),(0xcc97a2fe0d485a40,36,52),(0x39e43d305984faf78,36,53),(0x400eb0ca2641f4908,36,55),(0x486318a9649b3b2,39,53),(0x7fc326d0c77f560,40,46),(0xc7585d8d4a9aac4,40,49),(0x2a128be1ec9ffc36,40,53),(0x45b70cc28fe94ac,40,54),(0x505ddbe8d94e1a0,40,55),(0x609a8d34a905580,40,57),(0xe8707cfe02e77bc,40,59),(0x149690d45540a0a0,43,43),(0x25072e05173e39404,43,47),(0x75ec229f98b60280,43,48),(0x38fd2d944a0b24c64,43,56),(0x6054f827e21e06d8,44,44),(0xf3fea4abc1ba4f8c,45,45),(0x12037976773b2a3d4,45,51),(0x40238ac1794fb7c,46,50),(0xf480ce1e3e2c02e0,46,55),(0x3b2d8c22e5dfb595,47,48),(0x177b77aeb4430baa3,48,48),(0x1b5fd9770276c89ee,48,53),(0xbdbbfa54d0b5f1dc,48,58),(0x28a7971cda4ae9964,48,59),(0x1e4f161c8b4710f14,49,50),(0x2b6b37c85dc56c7f0,50,53),(0xbcb8c8ae8c62b12c,51,51),(0x404b287c53dcf2ca,51,53),(0x2b33303b279b7bc0,52,54),(0x44fbdd62e148477c,52,57),(0x1367f828978610d9c,52,59),(0x79eeafaccc5b8768,55,55),(0x2724971010452b78,55,59),(0xb51ecf50bac815f0,56,59),(0x1d75adf6360ec32dc,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2542 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2542

namespace W113Vega13.C00.N2543
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2543
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2543.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x9fcff16b6ab674c9ea2,0x1001010111201,[.raw 2 0x1f7757d 25 0x539053705360a350a2e052b021a061802161e031415013002]⟩,⟨2,0x1699a06a3c726b2d2650,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x86c178af6b7d4a631ac,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,0xbf6597b4174c8fc556c,0x100100121100,[.raw 2 0x37df75f 12 0x12b0201370136012d020308]⟩,⟨2,0x3157167a63c16149882,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x3927ebc14a740e7c4c2,0x110102000110,[.raw 2 0x35dffd7 10 0x1300201350207020306]⟩,⟨2,0x4555d97e6c5bd109a88,0x110102001110,[.raw 2 0x35dff57 8 0x12f020135020704]⟩,⟨2,0x7dc4020a74dae9af2f8,0x110101000210,[.raw 2 0x35ddff7 25 0x130020539053705360a350a2e052b021a061802161e031415]⟩,⟨2,0x3b4e18be7b040cfb108,0x1001010111200,[.raw 2 0x1f7757f 21 0x1310203040539053805350a30061f021d02160f0f]⟩,⟨2,0x1163a6910c37516e1090,0x1001010200110,[.raw 2 0x1f77fd7 27 0x1330205390a3605350534052f1e241e230221021f061c14031e17]⟩,⟨2,0xd43536a08528d2c9e26,0x110101010201,[.raw 2 0x35dddfd 16 0x13701360135012f012b0a0133020304]⟩,⟨2,0x2aac616ee3e1848a7a,0x110101011201,[.raw 2 0x35ddd7d 16 0x13701360135012f012b02030c013302]⟩,⟨2,0x11c5659f5f8068ec48e2,0x1001012110001,[.raw 2 0x1f775fd 8 0x135020704012f02]⟩,⟨2,0x2da8aca9e731ec4e778,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013502]⟩,⟨2,0xb4a412a33dd4e165d8,0x110101211001,[.raw 2 0x35ddd7d 27 0x5390a3605350534052f1e241e230221021f061c14031e17013302]⟩,⟨2,0x3a33d2909f16f58b2b4,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2543.length) := [(0x45c330dae6308efc34b0,3,13),(0xf961cf68262d7619acf0,3,15),(0x5ad3bd726c528fbc5f8c,3,19),(0xbe87ff805f7ef99f134,3,24),(0x37fe1d45411b8f5ee64,3,41),(0x5e2649af1ee4b460af88,3,56),(0xdd04dd737ec072ec358,9,40),(0x9cc2d5f3f84a51e368,13,13),(0x2663a83e97e4d109c68,13,25),(0x5f3245bc302fcf9ebde0,13,36),(0x1a2d8d82277d191fac74,13,45),(0x8647ee50ae1d014644,13,53),(0x48c0e277e92c0eb37dd8,13,57),(0xebc7b51bda20b35b6c,16,49),(0x21935607fe5d06c35f7c,16,55),(0x8f1e98ac173dd07f270,22,55),(0xd87e342d46fadc62b98,23,52),(0xc0de5781a44ca51d7b8,24,29),(0x17e517be1fe99a223b90,24,34),(0x1e079acdb19d1e152980,24,43),(0x1005c11721942805497c,24,52),(0xdb7b028d40d01dae3d4,24,57),(0x2ad478127da905ba788,27,40),(0x74443e32b48153d665c,28,48),(0x1b9d808dffd3b9fcf374,29,51),(0xd2cb0adc96e9d068a84,30,52),(0xec6b2f3b64ce67018bc,31,48),(0x1eb407af96596a8720c4,31,55),(0x56365395b9d6cb32bb18,32,36),(0x625eabe65e2d42e0288,32,48),(0x387e26e53200046086c,32,52),(0x3d2b7fdcf2d7b6237c74,33,57),(0xbfcdb6bd3e213e531c14,34,49),(0x7a78372699fa0ff9a94,34,55),(0xdf38130432a9f33a30,35,39),(0xfd1401f0ac0a9abb7b0,35,40),(0x226da8520f37717aa5c0,35,45),(0xbe568b881fafacdee460,35,56),(0x20721b24c4b2b42fbf720,36,49),(0x1801e0b30c04d93faf9c,36,53),(0x16b57f499570a8bd7bc90,36,54),(0x65b2dbb161d9b64e,38,40),(0x2dac0d613f59f72b902,39,46),(0x8dd8c06da37557b1a8,39,51),(0x2f0d6b39310b87c08e2,39,54),(0x8c522900de6e4cd9ca,39,55),(0x2fa140c1da7d7ea6d8,40,40),(0x1a0ad8497c9c8ea2f2e,40,46),(0x925dac741048f56bc1,40,48),(0x13e7e9f121fa7011978,40,49),(0x863a646934e3022f3f2,40,51),(0xf2a36067ecaa1473dc,40,53),(0x30dfbe1eedda854e648,40,54),(0x369e58aa3fb59996e54,40,55),(0x3716a56053f430a52f1e,43,47),(0x3775c49b896407f04a04,43,48),(0x2d787c80fc49efd4b9ca,44,44),(0x3675df816b0332cc328,44,45),(0xcebfb58e69b54a71f93,44,52),(0x6a59475395467f760e8a,44,57),(0x177585f129e147fe03ac,45,45),(0x4f35c3bc56d29a3dbb2a,45,52),(0x7bf91531d8ef8c5bde0,45,54),(0x2b73855a77d70577c5ae,46,48),(0x436e13d7fb4f65d8929c,46,55),(0x6de29be2f9edeea86227,48,48),(0x6bc757457bffded0e7f4,49,57),(0x6246f38df9809dd562c6,50,54),(0x119d98cea101c2a4b3c7a,51,51),(0xf1edc2ee84d7b5057be,52,52),(0x97cf4e6b2c299e68041,52,56),(0x73821cf04579b33e1c3a,53,54),(0x7f708191c1bb7b924d6,54,56),(0x2d33153f4d241d0dcf94,54,57),(0x31b1e4fd5eacdc837f86,55,57),(0xc3640f392bdb89f49b0,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2543 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2543

namespace W113Vega13.C00.N2545
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2545
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2545.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x9b0061f988cd3612c76,0x1001010200110,[.raw 2 0x1f77fd7 12 0x1330201360132012f022308]⟩,⟨2,0x8119b5d43238fe1563a,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b020a390a380a37053505341e3001280a241423021d0c1908162319]⟩,⟨2,0x479fa42e2cccf5e46f0,0x1000102110100,[.raw 2 0x1fdf5df 31 0x32394b3601e13502ac304b2e02de2c012a04260a1f46191e18039017013802]⟩,⟨2,0x318d83351c3caea713a,0x1000120110100,[.raw 2 0x1fdf5df 10 0x1360133012c06013802]⟩,⟨2,0x2f20753179fbc4124c0,0x1001010101210,[.raw 2 0x1f77777 18 0x1380133012c06013701360135012f012b0a]⟩,⟨2,0x23fc95fdef86c32c8cae,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0xb471067ba2e1223b782,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13902012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x3cf58b30d657ab14cba,0x1000120101100,[.raw 2 0x1fdf75f 14 0x13902013801370136012d012b0a]⟩,⟨2,0x1a6dc4002178b0d2c92,0x1001010110200,[.raw 2 0x1f775ff 10 0x131020132012f012e06]⟩,⟨2,0x1a48109d15fcea231da,0x100100121100,[.raw 2 0x37df75f 14 0x12b02013801370136012d012c0a]⟩,⟨2,0x2e996537b2dea0afbe,0x100200111100,[.raw 2 0x37ff55f 27 0x12b0228390a38233705360535192f0a2d01280a240e1d08192317]⟩,⟨2,0x4d08d8cded40574ff5c,0x110201000110,[.raw 2 0x35fdfd7 27 0x13002283923382336463201290a22021d0c1a02190e18020d6917]⟩,⟨2,0xbcc44867ff2848aa068,0x110102000110,[.raw 2 0x35dffd7 27 0x130020a39193805360f3505310f2c0220021a02190217020d1917]⟩,⟨2,0x89dadd8f6ade3bccdb0,0x1001010110201,[.raw 2 0x1f775fd 10 0x1320131012e06012f02]⟩,⟨2,0x9d23d45dd92d7c753f0,0x1001012110001,[.raw 2 0x1f775fd 23 0x5390538053623351e31192e01280c190a175a13012f02]⟩,⟨2,0x62d0914d4477c13a848,0x1001010101201,[.raw 2 0x1f7777d 16 0x139013801370135012b0a0130020404]⟩,⟨2,0x4bbd033e65f04f51f30,0x110101010201,[.raw 2 0x35dddfd 18 0x13701360135012f012b0a01380133012c06]⟩,⟨2,0x121c4a789071e12de10,0x1001020100110,[.raw 2 0x1f7f7d7 10 0x1330201380136012c06]⟩,⟨2,0x19873e2a633c2c13cd2,0x100101111002,[.raw 2 0x37dd57f 12 0x1380135012b022408013702]⟩,⟨2,0x2a2e7900d88c246e0dc,0x111001010211,[.raw 2 0x357ddf5 29 0xf380f370a350f310530052d0f2b0a2308210220061d040e1e19013902]⟩,⟨2,0x5caa4d43423d72be078,0x1011010000112,[.raw 2 0x1d77fd7 12 0x1370201380135012b022408]⟩,⟨2,0x5a75a7d6ecbcc8d0f54,0x111011200011,[.raw 2 0x3575ff5 29 0x32396e3837363733032a01fa232822081e2a1d081c081901b917012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2545.length) := [(0x1108d8115384f8a55bd0,3,13),(0xc1d2dbdf254e3039650,13,13),(0x14f184cf25e98b6af8a8,13,14),(0x2a9390708aae3076c4ec,13,35),(0x2e0dc7147b447e46acf8,13,43),(0x1eadcf481f59ee8450c6,13,44),(0xe7b9c58c38fa9f9e9d4,14,33),(0x249ab873fb3138fa09b0,14,44),(0x2d373fc5589034686ce,14,46),(0x254662561fd4aa0848b0,15,35),(0x36a1d013b1529586153c,15,44),(0xd8656a1adabf53db8a2,16,46),(0x4cdbb32707024e9d12a,16,49),(0x3a84d2ad859796668c6,16,55),(0x24370f42071b062a5b28,18,43),(0x7b45e9b62612c21677c,18,44),(0x40c11708a07b2bafeb6,18,56),(0x1008b2b7b973133985e2,19,49),(0x1a6ca39b6a2b6e4ee64,22,22),(0xe5960adbab9bff4718,22,26),(0xa07b484923c033fc52a,22,46),(0x1d8b7994eeedca0988f6,23,53),(0x4a13aa0980965c9c7bc,24,29),(0x684acc098977956d2a94,24,34),(0x17544619c8d852b40e2e,24,50),(0x1a2df0a45a4bd1aee274,25,52),(0x15f35ee91656405a896e,25,55),(0x1e56f337d4ad2746d3c4,26,35),(0x1e2b8198e7aaae53832,26,53),(0x2261f4ca2bc60622297e,26,56),(0xf67456bfc5b5d749b60,28,29),(0x30f156faafa2a9f92b7c,29,29),(0x27ddad18921b3edcc00c,29,32),(0x208bb3eeefff872d369a,30,48),(0x752eba6bcfdafcc25e4,30,55),(0x7ed06e634e28e13d3be,31,46),(0x151628233302059a8818,32,36),(0x15b1f6903ca72a3fce90,32,48),(0x14eb18d700e96e41529c,32,52),(0x7c90856aa76e77f8386c,33,35),(0xed949594e8868348784,33,43),(0x1366fe082d167c4b838c,33,44),(0x269392e3e74ef93405c,33,46),(0x2644d6b79372d07af11e,33,57),(0x2bed5b6e03d83a832ce,34,38),(0xd6f3a84d1ea732e010a,35,38),(0x106b6b6a84b7a5d96406,35,41),(0xa524f9229696c930dd,38,53),(0x19171d37d054e3c0f34,38,56),(0xe7c3d21b797df0350b1,38,57),(0x1c635d36727a6f57648,39,43),(0x25c267235c7c2b6acdf,39,45),(0x4979c5f6a3f0b6600f0,39,56),(0x4004c8b360e8d2404e,40,43),(0x84e345de0df8fde160b,40,44),(0x389e648e226b0c03cb1,40,46),(0x3133029bfde1389623f,40,53),(0x4191eceb0159cc79b3e,40,54),(0x332095da8ab1366149b,40,55),(0xbbe4da5d3501712367c,40,56),(0x26fb4cae6e6d05c6fef,41,43),(0x2e2b23500acfe547acd,41,49),(0x779ec4288815f5a55d7,41,53),(0xb0971a15c09b33e4ba,41,55),(0x811d70b1aa7c9692f8e,41,56),(0xb2f6d20b385f9649655,41,57),(0x38cee5481dc55bf691e,42,43),(0x5f13b4cd7713b7abd6c,42,55),(0x1aff661971ea0d68df6e,45,45),(0x4cbffc3ae4fede98ae3,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2545 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2545

namespace W113Vega13.C00.N2546
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2546
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2546.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xb066303,0x1000100121100,[.raw 2 0x1fdf75f 15 0x12c0201390138013601310201020b]⟩,⟨2,0x34e087e,0x100100121100,[.raw 2 0x37df75f 14 0x12b02013801370136012d012c0a]⟩,⟨2,0x2d5252e,0x110102000110,[.raw 2 0x35dffd7 12 0x1300201380135012c020708]⟩,⟨2,0x957e20,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013502]⟩,⟨2,0x36e4a09,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013502]⟩,⟨2,0x2d7c3e8,0x1001010111201,[.raw 2 0x1f7757d 14 0x13801320131012e012c0a013002]⟩,⟨2,0x294388c,0x1001012111001,[.raw 2 0x1f7757d 12 0x1380135012c020708013002]⟩,⟨2,0x2314520,0x110101010021,[.raw 2 0x35dddfd 12 0x13902240401380133012c06]⟩,⟨2,0x446a1ba,0x110101011021,[.raw 2 0x35ddd7d 12 0x1390138012c022408013302]⟩,⟨2,0x80613c6,0x1001010100120,[.raw 2 0x1f777df 12 0x1330201390138012c022408]⟩,⟨2,0x16b94d9,0x1000110101120,[.raw 2 0x1fd775f 12 0x1380133012c022408013902]⟩,⟨2,0x24df93c,0x111011000211,[.raw 2 0x3575ff5 25 0x5390a3805350a31052f0a2e052b061b0216020e1e15012c02]⟩,⟨2,0x4f1268f,0x111011020011,[.raw 2 0x3575ff5 15 0x1390138013601310201020b012c02]⟩,⟨2,0xbb7429,0x1011011000211,[.raw 2 0x1d75ff5 8 0x137020604012b02]⟩,⟨2,0x14d6405,0x1011011020011,[.raw 2 0x1d75ff5 14 0x13801370136012d012c0a012b02]⟩,⟨2,0x19ae2ed,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13502012f020704]⟩,⟨2,0x566ffca,0x1001001110002,[.raw 2 0x1f7d5ff 12 0x1350201380137012b022408]⟩,⟨2,0xce0a8b,0x100101111002,[.raw 2 0x37dd57f 12 0x1380135012b022408013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2546.length) := [(0x9434d,0,0),(0x128358,0,1),(0x1288c8,0,2),(0x1286a6,0,3),(0x1283c8,0,4),(0x128916,0,5),(0x128589,0,6),(0x12895e,0,7),(0x128411,0,8),(0x128522,0,9),(0x128908,0,10),(0x1286fb,0,11),(0x12880a,0,12),(0x9443a,1,1),(0x128680,1,2),(0x128778,1,3),(0x128600,1,4),(0x1285f6,1,5),(0x12881d,1,6),(0x12876e,1,7),(0x128745,1,8),(0x128346,1,9),(0x1287bc,1,10),(0x1286ff,1,11),(0x1286aa,1,12),(0x947b2,2,2),(0x12878c,2,3),(0x1281f2,2,4),(0x128664,2,5),(0x1284e5,2,6),(0x1285ba,2,7),(0x12811b,2,8),(0x1283ea,2,9),(0x128902,2,10),(0x12871f,2,11),(0x12895a,2,12),(0x94315,3,3),(0x1285ee,3,4),(0x1286ab,3,5),(0x1285a6,3,6),(0x12865c,3,7),(0x128465,3,8),(0x1287be,3,9),(0x1285ca,3,10),(0x128619,3,11),(0x128774,3,12),(0x7cb2a5ba,3,50),(0xb967b80,3,56),(0x942f0,4,4),(0x128829,4,5),(0x128896,4,6),(0x1287fa,4,7),(0x128a0f,4,8),(0x128844,4,9),(0x128404,4,10),(0x1285d5,4,11),(0x1284ba,4,12),(0x94214,5,5),(0x1286a6,5,6),(0x128424,5,7),(0x128856,5,8),(0x128570,5,9),(0x128672,5,10),(0x1287af,5,11),(0x12859b,5,12),(0x94297,6,6),(0x1286eb,6,7),(0x12849d,6,8),(0x128851,6,9),(0x128633,6,10),(0x128554,6,11),(0x1286d3,6,12),(0x9417d,7,7),(0x1288d7,7,8),(0x12880c,7,9),(0x1283ba,7,10),(0x1286eb,7,11),(0x128544,7,12),(0x9424b,8,8),(0x128b17,8,9),(0x1285b1,8,10),(0x128428,8,11),(0x12864a,8,12),(0x940c8,9,9),(0x128ab6,9,10),(0x1287c9,9,11),(0x128466,9,12),(0x9414e,10,10),(0x128527,10,11),(0x12862c,10,12),(0x94368,11,11),(0x128815,11,12),(0x794fc3,11,40),(0x166757d1,11,55),(0x943d7,12,12),(0x23b07f3d,12,35),(0x88fbd9,12,40),(0x7db7331e,12,43),(0x19cb6055,12,52),(0x47d6ce77,12,55),(0x11b00573,12,57),(0x3102f02,13,48),(0x935fa07,13,50),(0xcc27715,13,53),(0x343b2031,13,56),(0x6a2a60b,14,34),(0x29c1aeb,16,55),(0x1a42193,18,52),(0xa6a7e1d,24,53),(0x1b85cce4,24,56),(0x7f38cb3,29,48),(0xd12be02,29,53),(0x4e5b2b3,29,56),(0x6e614c,34,40),(0x354d7cb,34,48),(0x62302d50,34,49),(0x4883f0d4,34,56),(0x6fa56de,35,40),(0xba2f9956,35,51),(0x38ff7e3,36,38),(0x2d851a9b,36,43),(0x131c7126,36,48),(0x347c495e,36,49),(0x655052b1,36,52),(0x33a20d59,36,54),(0xb633599b,36,55),(0x9f380c76,36,56),(0x52906b10,36,57),(0x6a2eef7,40,44),(0x45e21a,40,46),(0x4e8f49,40,48),(0x17a3afd,40,55),(0x2439ef7,40,57),(0x468565be,43,44),(0x498845b4,43,47),(0x158c1ffc,43,48),(0x1e5fa976,43,50),(0xb73fa47,44,50),(0x9d04302,45,48),(0xe34fde9,45,53),(0x192f899,48,48),(0xbe027ec,48,52),(0x99b60ec,48,57),(0x41be6055,49,50),(0x1e65881,49,51),(0x1973d690,50,53),(0x28d49427,50,54),(0x7ee5e54,51,51),(0x28001a1d,51,52),(0x108b4574,51,53),(0x1bc6771a,51,55),(0x2f2bacc,52,53),(0x57cadd25,52,56),(0x6115710,53,53),(0x2035eedd,54,56),(0xda6e8f0,55,56),(0x3faa12be,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6a57c,![24,26,2,6,28,-15,-15,-11,-25,-25,-16,40,37]),(14985,![36,-30,40,2,-31,6,-5,-9,-7,-1,3,8,4]),(0x5528d,![4,0,-1,-1,1,-4,0,-3,4,4,-3,-1,0]),(0x1553d3,![7,17,-9,1,40,-20,-14,-8,-12,-14,10,10,9]),(0x44e33,![38,-1,15,5,-5,-23,11,-40,28,0,-24,13,-11]),(0x2f3d0b,![2,-16,-40,-8,20,6,2,6,23,15,-8,1,-14]),(0x6d6d9,![8,18,-1,-12,3,6,-14,-9,-24,40,-28,-12,7])]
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
theorem conclusion : AffineWireTree.Solves t2546 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2546

namespace W113Vega13.C00.N2549
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2549
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2549.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1fe3ca402f62a53e8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x107c297b020140614,0x100100111200,[.raw 2 0x37df57f 12 0x12b0201390133012e020c08]⟩,⟨2,0xa05d971a6b872bda,0x112101011001,[.raw 2 0x35ddd7d 8 0x139020b04013302]⟩,⟨2,0x8aadf32594a06f14,0x110101211001,[.raw 2 0x35ddd7d 29 0x5390a3705350530052e01281424142314220821021c02162319013302]⟩,⟨2,0x384419364beea556,0x110101011201,[.raw 2 0x35ddd7d 12 0x139012e012c020b08013302]⟩,⟨2,0x45cad0481830e468,0x110102000110,[.raw 2 0x35dffd7 10 0x1300201350207020306]⟩,⟨2,0x14cd9112cfb5dc50,0x110102001110,[.raw 2 0x35dff57 8 0x12f020135020704]⟩,⟨2,0x43fd128256b62ddc,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x2d8d5cc0cd20e344,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13901370133020c08012e02]⟩,⟨2,0xc74cb40b549dcadc,0x1102111000,[.raw 2 0x3f5f57f 12 0x1390137013306012e020c04]⟩,⟨2,0x111ed69a5daa5625a,0x1002010100110,[.raw 2 0x1ff77d7 8 0x133020139020b04]⟩,⟨2,0x487b25b835f587d2,0x1001010200110,[.raw 2 0x1f77fd7 29 0x1330205390a3705350530052e01281424142314220821021c02162319]⟩,⟨2,0xe78eeb111de2ea54,0x1001012110001,[.raw 2 0x1f775fd 8 0x135020704012f02]⟩,⟨2,0xf2b3cd9aa3d5c5c,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13502012f020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2549.length) := [(0x727e1f7c5cd90fe70,3,13),(0xdb738f1a6158ee40,3,24),(0x111d7987ce47d471b0,3,43),(0x2e507ae82d69feab0,3,44),(0x1173e5649d1c2652b8,3,52),(0x74d6d820e0e4b5ec8,12,13),(0xc8422c02646672318,12,43),(0x10dbffc3fd05fa8d8,13,13),(0x304ed5f7a67f1438,13,34),(0x6903c49bf30a750,13,40),(0x3001e273a50760714,13,43),(0x25b3d14dd5298d800,13,44),(0x4ceb1486ed39197cc,13,50),(0xdf8981235c71d0bc,13,55),(0x101c99a25eae0620,14,40),(0x12316dda2cf9c5434,14,46),(0x1b53efecb5fb32300,15,36),(0x17c41df5a9029acdc,15,50),(0x17fe4db3bb6c2f618,16,43),(0x724c5bcd2affad04,16,52),(0x19f610c01f3f9238,16,54),(0x1706affe7ea75d60,16,56),(0x47f01cd4f81a7e388,24,34),(0x56a4729a018319bb8,24,36),(0x3ab0ee5dbd768baa4,24,55),(0x64a8362cbccbefa4,25,55),(0x3bd604a7b7e327570,26,36),(0x2c32763bcb8dc35b4,26,55),(0x13582ae80d5c2c960,29,36),(0x2da86836600084fc4,29,55),(0x13acc604e0f869c30,31,34),(0xe632270274afb278,32,36),(0x295281ca4fd6303c,34,38),(0x573344d7706d96bc0,34,47),(0xe176848e1c6e59498,34,57),(0x962169a6f510657c,35,40),(0xffdfcf126f13d9870,35,50),(0x90403e40cb0ea8100,35,51),(0xdba016e5027edb698,35,56),(0x1445855f05d2d86c4,36,43),(0xd522ce4c85b28dc84,36,49),(0x4551e3faa83e02344,36,54),(0x675b1466421921438,36,57),(0x44d11f80898e3f96,39,57),(0x5b41451f134e1d4,40,40),(0x1193f17413ee1f984,40,46),(0x269b803ddc297618,40,48),(0x51aef4c156158da,40,49),(0xcfcc51223ab60df1,40,51),(0x339da93ee44fe014,40,52),(0x720c5c95f14edd6e,40,57),(0x146a9fd482aa35b4,42,46),(0x17e93fbf4c4cd000,42,54),(0x34bf8005b9a8b6310,43,43),(0x120dfa677ff09bab8,43,44),(0x1a9b9b4f59c0d803a,43,50),(0x2619c86d8a7ba30a4,44,44),(0x2caccc6dbdf46598,44,50),(0xe8a30f0439afe69a,44,55),(0x6ae6e7ffbfea4db64,46,48),(0x211a692a8ad0fc5f6,46,51),(0x4bfdee6efb4fda1c8,48,48),(0x1e038ea9c50c30752,48,51),(0xc6a079adfc146ef6,48,54),(0x5f89e707b7dfa30ba,48,57),(0x57bfb835da36a92ca,49,50),(0x8bb7ef78773b6ffe6,49,51),(0x23d2dec99af3b4f1e,50,52),(0x5c51492d0d1b86ea6,50,54),(0x875cc60ae538b6e2c,50,57),(0xe0824ada94310f791,51,51),(0x5c9922615189fede0,51,57),(0x1634ce8b7726acf2,52,52),(0x915bd4b00bd2ea9de,52,55),(0x3da6c047019c1f7aa,53,56),(0x82ba72b26c41545c8,54,55),(0x6e6250f84828af548,55,55),(0x13294936ad70e5b6c,55,57)]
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
theorem conclusion : AffineWireTree.Solves t2549 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2549

namespace W113Vega13.C00.N2550
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2550
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2550.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,49046,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13802012e0209020306]⟩,⟨2,0x5301f,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,59461,0x1001010111200,[.raw 2 0x1f7757f 12 0x13102030401320130012e06]⟩,⟨2,85035,0x1001010111201,[.raw 2 0x1f7757d 12 0x1320131012e020308013002]⟩,⟨2,0x2739a,0x110101210001,[.raw 2 0x35dddfd 23 0x13701360135013401320130022e022202110133020304]⟩,⟨2,1542,0x110101211001,[.raw 2 0x35ddd7d 12 0x13701340132022e08013302]⟩,⟨2,31138,0x100101211000,[.raw 2 0x37ddd7f 31 0x1370202933802933102932e0e2a0b29018c1d1e1a03d6161e151e0f09e215]⟩,⟨2,40891,0x1001012110001,[.raw 2 0x1f775fd 8 0x135020704012f02]⟩,⟨2,0x20ade,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13302013701340132022e08]⟩,⟨2,57551,0x110102000110,[.raw 2 0x35dffd7 10 0x1300201350207020306]⟩,⟨2,40817,0x110102001110,[.raw 2 0x35dff57 8 0x12f020135020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2550.length) := [(928,0,0),(3938,0,1),(2806,0,2),(3237,0,3),(3231,0,4),(3326,0,5),(3422,0,6),(3530,0,7),(4073,0,8),(3980,0,9),(2819,0,10),(2826,0,11),(2412,0,12),(1634,1,1),(4162,1,2),(2902,1,3),(2461,1,4),(3102,1,5),(3114,1,6),(2444,1,7),(3137,1,8),(2812,1,9),(3793,1,10),(3438,1,11),(3092,1,12),(1221,2,2),(3045,2,3),(3318,2,4),(3075,2,5),(3399,2,6),(3818,2,7),(3648,2,8),(4041,2,9),(2769,2,10),(2823,2,11),(2544,2,12),(1706,3,3),(3315,3,4),(3384,3,5),(3324,3,6),(3354,3,7),(3373,3,8),(3298,3,9),(3369,3,10),(3379,3,11),(3342,3,12),(0x92483,3,13),(0x9a519,3,16),(0x347c5b,3,44),(0x3f56bc,3,50),(0xa3c25,3,54),(0x2f844,3,55),(0x3fa69a,3,57),(880,4,4),(3885,4,5),(3653,4,6),(4088,4,7),(3803,4,8),(3667,4,9),(3714,4,10),(3107,4,11),(2376,4,12),(1542,5,5),(3161,5,6),(2923,5,7),(3140,5,8),(3067,5,9),(3239,5,10),(3507,5,11),(3832,5,12),(1493,6,6),(2971,6,7),(2861,6,8),(3084,6,9),(3175,6,10),(3656,6,11),(3843,6,12),(11303,6,40),(616,7,7),(3290,7,8),(2219,7,9),(4117,7,10),(4119,7,11),(4408,7,12),(37242,7,40),(0x96e06,7,57),(1083,8,8),(2775,8,9),(3046,8,10),(3675,8,11),(4163,8,12),(1061,9,9),(3827,9,10),(3540,9,11),(4123,9,12),(1238,10,10),(3005,10,11),(3299,10,12),(53081,10,40),(1234,11,11),(2767,11,12),(956,12,12),(0x2f31e9,12,35),(0x84f9b,12,52),(2300,13,40),(0x36957,13,44),(21540,13,50),(0x2c245,13,52),(0x7ec42,13,53),(0x2940f,13,55),(0x338fc,13,57),(61085,22,29),(0x512a2,24,34),(72641,24,35),(0x77678,24,52),(0x433f3,24,55),(3431,27,40),(11442,28,40),(0x40cb1,29,36),(25068,29,40),(0x1b9f6,29,44),(9131,29,48),(0x6d0b9,29,50),(0x3fb45,29,55),(0x64011,29,57),(2131,30,40),(0x25bbb,31,47),(44212,31,48),(0xc52a8,34,47),(0x121690,34,48),(0x46749,34,51),(0x5c51b,35,36),(24965,35,48),(0x23f9f5,35,50),(0xc214d,35,56),(0x12c93a,35,57),(0x190530,36,43),(0x1332e6,36,46),(0x3802cd,36,49),(567,38,40),(17832,38,55),(963,40,40),(0x2e5c2,40,46),(2,40,54),(0x7b2bb,43,53),(0x1fb2b,44,54),(0x1172b4,44,55),(73002,45,52),(0x20eba1,46,48),(0x39f7c,47,48),(0xb6a27,47,54),(0x75c5e,47,55),(0x72008,48,48),(0x16b25e,49,50),(0x11b242,49,57),(0x18969,50,52),(0x2416eb,50,54),(0xa90a5,51,51),(0x3be69,52,52),(0x525cb,52,53),(0x7bcc2,52,55),(0x4236f,53,54),(0x83e0f,53,55),(0x3f75e,54,55),(0xaa888,54,57),(0x32c51,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(654,![24,-14,24,0,15,-11,-17,-40,-22,-24,11,29,37]),(497,![11,-29,17,0,-40,10,10,-5,19,-7,24,-6,-7]),(942,![20,8,11,0,31,-11,3,-20,-12,-40,5,-20,26]),(547,![21,-31,18,0,-25,19,8,-14,-1,-24,40,12,-24]),(791,![31,3,11,0,-15,5,-4,40,-35,-1,-14,-3,4])]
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
theorem conclusion : AffineWireTree.Solves t2550 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2550

namespace W113Vega13.C00.N2551
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2551
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2551.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1898a195,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c0219380a3514310a300f2e0a2b0221021d081b0416040e3217]⟩,⟨2,0x7ce146a,0x110101211001,[.raw 2 0x35ddd7d 10 0x137020a020006013302]⟩,⟨2,0x846d476,0x1001010111201,[.raw 2 0x1f7757d 12 0x1380131012c020008013002]⟩,⟨2,0x198a271,0x1001012111001,[.raw 2 0x1f7757d 12 0x1380135012c020708013002]⟩,⟨2,0x2ad81f2,0x110102000110,[.raw 2 0x35dffd7 12 0x1300201380135012c020708]⟩,⟨2,0x5b72866,0x1001010200110,[.raw 2 0x1f77fd7 10 0x133020137020a020006]⟩,⟨2,0xcdef08,0x111211000011,[.raw 2 0x3575ff5 14 0x13801360133013201300a012c02]⟩,⟨2,0x22defe,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13502012f020704]⟩,⟨2,0x24a5c90,0x110121011001,[.raw 2 0x35ddd7d 10 0x1380136012c06013302]⟩,⟨2,0x1930d48,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13502012f0222020706]⟩,⟨2,0x421bae4,0x100101211000,[.raw 2 0x37ddd7f 31 0x1370214360a35143319310a30192e232c012a012914220e1d2e16040e731b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2551.length) := [(0xbd943,0,0),(0x17ae61,0,1),(0x17b3e0,0,2),(0x17b01d,0,3),(0x17b077,0,4),(0x17b021,0,5),(0x17afe1,0,6),(0x17aea2,0,7),(0x17af86,0,8),(0x17b0f1,0,9),(0x17b388,0,10),(0x17b486,0,11),(0x17b20a,0,12),(0xbd6f4,1,1),(0x17b169,1,2),(0x17b162,1,3),(0x17ac42,1,4),(0x17b1dc,1,5),(0x17b2ce,1,6),(0x17b40d,1,7),(0x17b5a9,1,8),(0x17b34e,1,9),(0x17b2f5,1,10),(0x17ab55,1,11),(0x17ad33,1,12),(0xbd891,2,2),(0x17b143,2,3),(0x17b36d,2,4),(0x17afd8,2,5),(0x17afbe,2,6),(0x17af3a,2,7),(0x17ae24,2,8),(0x17b02f,2,9),(0x17b026,2,10),(0x17b418,2,11),(0x17b357,2,12),(0xbd67e,3,3),(0x17afbc,3,4),(0x17b0bb,3,5),(0x17b1b1,3,6),(0x17afd3,3,7),(0x17b227,3,8),(0x17b0ba,3,9),(0x17b18b,3,10),(0x17b243,3,11),(0x17ae96,3,12),(0x5335ab2e,3,16),(0x36f9b451,3,43),(0x101e77,3,44),(0x11c38d0a1,3,50),(0x788ac861,3,52),(0xbd67e,4,4),(0x17b13d,4,5),(0x17b235,4,6),(0x17b125,4,7),(0x17b38c,4,8),(0x17b281,4,9),(0x17b433,4,10),(0x17b02b,4,11),(0x17ae89,4,12),(0xbd8a1,5,5),(0x17b11b,5,6),(0x17b14e,5,7),(0x17b13f,5,8),(0x17b0b8,5,9),(0x17b077,5,10),(0x17b095,5,11),(0x17b0ad,5,12),(0xbd860,6,6),(0x17b13c,6,7),(0x17b085,6,8),(0x17b072,6,9),(0x17aff9,6,10),(0x17b08f,6,11),(0x17b16a,6,12),(0xbd8d3,7,7),(0x17b1d5,7,8),(0x17b05e,7,9),(0x17aff8,7,10),(0x17afce,7,11),(0x17af99,7,12),(0xbd7fd,8,8),(0x17afcd,8,9),(0x17ade5,8,10),(0x17afbd,8,11),(0x17b1ed,8,12),(0xbd7f4,9,9),(0x17afea,9,10),(0x17b200,9,11),(0x17b1ac,9,12),(0xbd6f3,10,10),(0x17b256,10,11),(0x17b37a,10,12),(0xbd929,11,11),(0x17b29e,11,12),(0x10d0913f,11,53),(0x752b4c47,11,56),(0xbd7c6,12,12),(0x4c31499,12,29),(0xb83fd718,12,35),(0x1a4c4a8f,12,52),(0xa51a1b14,12,54),(0x5ad6e0e5,12,56),(0x61d0b8ea,13,44),(0x47d8f1e,13,50),(0x186fae5d,13,53),(0x23b44c27,13,56),(0x93dbdd3,15,56),(0xd231584,16,49),(0x7913a7f,16,54),(0x1a57b699,24,34),(0x17f6580,24,51),(0xe48ef52,24,55),(0x11b25d2d,24,56),(0x25ec090f,29,36),(0x1746c9d,29,40),(0x27d0516d,29,50),(0x10ce385e,29,55),(0x70f6cb3,29,56),(0xea2b5e3,32,36),(0xee625e,32,40),(0x183e4ae,32,55),(0xf5883f1,33,55),(0x1bf3fefb,34,44),(0x358c0249,34,47),(0x18f1dca9,35,36),(0x1d643a9,35,40),(0xc64db9a,35,48),(0x7d5a4975,35,50),(0x92cf5bc6,36,43),(0x4bd4ffc9,36,46),(0x1e316c42,36,47),(0x10fae40,36,48),(0xa9bce223,36,49),(0x6be15db1,36,52),(0x7afc39c3,36,56),(0x2bd7f08,38,55),(0x53ac5c6,40,46),(0xe43443,40,49),(0xb5bbb0,40,53),(0xcab7e1,40,54),(0x262b364,40,56),(0x85117f,41,56),(0x4ea1c8a,43,50),(0xee9a3c7,43,53),(0x7ddcfdc5,44,44),(0x625dfa2,44,52),(0x4386afc7,44,55),(0x7fd653d,45,55),(0x2dab2231,46,48),(0x13caeea9,47,55),(0x23bf7f81,48,48),(0x165a53c9,48,56),(0x9321dc7a,49,50),(0x190edcaf,49,51),(0xc7079ca,49,55),(0xafbbd6a,49,56),(0x24cddded,50,52),(0x693dbdba,50,54),(0xa932db9,51,51),(0x316e0dd5,51,52),(0xa208942,53,55),(0x1b9d2c8e,54,55),(0x83eea81,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xbf560,![2,-40,16,-3,-30,4,11,8,21,16,17,-18,-17]),(0x60600,![39,-34,28,-2,5,-10,-10,-25,-24,0,13,40,21]),(0x2649a,![2,-11,-2,40,7,5,-7,13,-7,4,-1,-16,21]),(0x284ca8a,![1,-2,1,2,3,-1,1,-4,-4,-2,4,3,4]),(0x5d3f350,![4,-2,1,0,-1,-2,2,-1,3,-3,1,-1,-1]),(0x360ede,![3,1,-1,1,2,0,0,0,-2,0,-4,-1,2]),(0x127c6c,![33,8,-14,8,23,-1,3,4,-18,-1,-40,-9,16])]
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
theorem conclusion : AffineWireTree.Solves t2551 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2551

namespace W113Vega13.C00.N2554
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2554
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2554.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x62148,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,61289,0x1001010111201,[.raw 2 0x1f7757d 10 0x1310203020006013002]⟩,⟨2,0x1d294,0x1001010111200,[.raw 2 0x1f7757f 10 0x1310203040130020004]⟩,⟨2,0x2c79a,0x110102000110,[.raw 2 0x35dffd7 10 0x1300201350207020306]⟩,⟨2,2772,0x1001210111001,[.raw 2 0x1f7757d 8 0x132020704013002]⟩,⟨2,58702,0x1001010200110,[.raw 2 0x1f77fd7 16 0x1330201380135012e0224020a02030c]⟩,⟨2,65400,0x110101211001,[.raw 2 0x35ddd7d 16 0x1380135012e0224020a02030c013302]⟩,⟨2,75386,0x1001012111001,[.raw 2 0x1f7757d 10 0x1350207020306013002]⟩,⟨2,33101,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13502012f0222020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2554.length) := [(14361,0,0),(28901,0,1),(28975,0,2),(28688,0,3),(28821,0,4),(28611,0,5),(28688,0,6),(28484,0,7),(28546,0,8),(28704,0,9),(28622,0,10),(28744,0,11),(28816,0,12),(13860,1,1),(27926,1,2),(29235,1,3),(28902,1,4),(29152,1,5),(29023,1,6),(29007,1,7),(28989,1,8),(28939,1,9),(29071,1,10),(28887,1,11),(29067,1,12),(14032,2,2),(29155,2,3),(28912,2,4),(29023,2,5),(28789,2,6),(29033,2,7),(28888,2,8),(28989,2,9),(28991,2,10),(28943,2,11),(29069,2,12),(14574,3,3),(28519,3,4),(28547,3,5),(28521,3,6),(28710,3,7),(28740,3,8),(28593,3,9),(28784,3,10),(28546,3,11),(28666,3,12),(0x259482,3,13),(0x3fd7e1,3,34),(0x850687,3,35),(0xcbc5ad,3,36),(0x35bc7,3,40),(0x2fd8ed,3,44),(0x1aa091,3,54),(0x31f3f0,3,55),(0x7d929,3,56),(14390,4,4),(28621,4,5),(28617,4,6),(28635,4,7),(28654,4,8),(28709,4,9),(28675,4,10),(28811,4,11),(28685,4,12),(14315,5,5),(28725,5,6),(28683,5,7),(28687,5,8),(28687,5,9),(28641,5,10),(28635,5,11),(28562,5,12),(14302,6,6),(29004,6,7),(28900,6,8),(28758,6,9),(28668,6,10),(28644,6,11),(28518,6,12),(0x508a8,6,54),(14209,7,7),(28564,7,8),(28648,7,9),(28666,7,10),(28602,7,11),(28702,7,12),(0x112012,7,22),(0x42f8e,7,40),(0x45b3b9,7,54),(43973,7,56),(14248,8,8),(28826,8,9),(28624,8,10),(28632,8,11),(28743,8,12),(14265,9,9),(28718,9,10),(28638,9,11),(28598,9,12),(37450,9,40),(14328,10,10),(28652,10,11),(28706,10,12),(0x431aac,10,36),(39537,10,40),(0x95634,10,51),(0x3a1fdb,10,54),(14394,11,11),(28742,11,12),(14323,12,12),(0x1b2521,12,35),(0x18c24,13,13),(0x1304f7,13,35),(1699,13,40),(0x105071,13,44),(0x2426a,13,52),(0x380b0,13,53),(0x40043,14,35),(0x325da,15,52),(0x2429b,15,56),(0x8de03,16,46),(34479,16,53),(11412,16,56),(0x3fc29,20,56),(4327,22,40),(0x23b70,22,46),(0x34649,22,48),(29799,22,51),(1294,23,40),(50261,24,56),(13274,25,40),(0x3f717,25,55),(8303,28,40),(0x70572,29,34),(38803,29,40),(0x67d85,30,56),(92041,31,46),(0x16c375,34,49),(0x1737cc,34,53),(0x1a77bc,35,44),(0x10d72e,35,50),(0xc4976,35,54),(0x2d263,36,43),(0x34cbbb,36,46),(0x4ae0cd,36,49),(0x3ca86,36,53),(0x158e71,36,56),(5338,39,56),(2015,40,40),(0x265ce,40,46),(49751,40,49),(0xb82db,44,44),(0x32456,44,52),(0x1a1f06,44,56),(0x3d647,45,52),(0x18ace,45,54),(0x6a000,45,56),(0x1d3a8c,46,48),(0x108402,46,51),(0xc9e26,46,54),(3221,48,48),(95382,48,51),(0x70411,49,51),(0x95119,49,54),(0x1bdfe,51,51),(0xa371b,52,55),(0x26fb7,52,56),(0x1da61,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(466,![39,-15,18,5,29,-23,-40,-25,-22,-15,2,34,28]),(0x20b16,![0,2,-2,1,4,0,1,1,0,-3,-2,-2,1]),(475,![20,9,-3,-10,-4,-3,-38,40,30,-3,4,3,-17]),(4885,![3,18,-14,2,-1,-5,-8,15,-30,40,-14,3,8]),(4200,![0,6,4,40,-9,-3,-5,3,3,-1,10,-8,5])]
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
theorem conclusion : AffineWireTree.Solves t2554 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2554

namespace W113Vega13.C00.N2555
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2555
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2555.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x152e420f,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xb0fbaa0,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020904]⟩,⟨2,0x6bd5474,0x1001010111200,[.raw 2 0x1f7757f 10 0x1310203040130020004]⟩,⟨2,0x4d96a03,0x1001010111201,[.raw 2 0x1f7757d 10 0x1310203020006013002]⟩,⟨2,0x5327259,0x1001012110001,[.raw 2 0x1f775fd 8 0x135020704012f02]⟩,⟨2,0x6f3abb,0x1001012111001,[.raw 2 0x1f7757d 10 0x1350207020306013002]⟩,⟨2,0x8c686d9,0x110102001110,[.raw 2 0x35dff57 8 0x12f020135020704]⟩,⟨2,0x15ddaed,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2555.length) := [(0x61c87,0,0),(0xc3a0f,0,1),(0xc3aea,0,2),(0xc3839,0,3),(0xc3b41,0,4),(0xc3b4b,0,5),(0xc3af5,0,6),(0xc39d9,0,7),(0xc38e9,0,8),(0xc3bb4,0,9),(0xc36e0,0,10),(0xc3a46,0,11),(0xc3b16,0,12),(0x61c82,1,1),(0xc350b,1,2),(0xc3c66,1,3),(0xc3fc2,1,4),(0xc3b15,1,5),(0xc3d22,1,6),(0xc3778,1,7),(0xc3823,1,8),(0xc3a07,1,9),(0xc3a55,1,10),(0xc3c6b,1,11),(0xc3c13,1,12),(0x61d26,2,2),(0xc3bdd,2,3),(0xc3890,2,4),(0xc3a4c,2,5),(0xc3aee,2,6),(0xc3e03,2,7),(0xc3fc4,2,8),(0xc3c20,2,9),(0xc3a6b,2,10),(0xc3baf,2,11),(0xc38de,2,12),(0x61fdc,3,3),(0xc3bd9,3,4),(0xc38d3,3,5),(0xc3b63,3,6),(0xc38d0,3,7),(0xc3afe,3,8),(0xc37ba,3,9),(0xc3a14,3,10),(0xc3c6c,3,11),(0xc384b,3,12),(0x3f45bbde,3,13),(0x106d75460,3,34),(0x358f3a93,3,36),(0x12ffc4a1,3,40),(0x10144e75f,3,43),(0x35d68fe2,3,44),(0x11956c74,3,50),(0xc9c32669,3,52),(0x1b4304807,3,54),(0x144d676d2,3,55),(0x61e5d,4,4),(0xc3a1c,4,5),(0xc38fd,4,6),(0xc3a9e,4,7),(0xc3828,4,8),(0xc369e,4,9),(0xc3b1b,4,10),(0xc3d50,4,11),(0xc3a68,4,12),(0x46ecae9,4,40),(0x61cfd,5,5),(0xc3994,5,6),(0xc386f,5,7),(0xc3743,5,8),(0xc3b71,5,9),(0xc3cf9,5,10),(0xc3a3c,5,11),(0xc3d28,5,12),(0x61d17,6,6),(0xc37ef,6,7),(0xc392e,6,8),(0xc3894,6,9),(0xc3f8b,6,10),(0xc3a67,6,11),(0xc3a9b,6,12),(0x61ee0,7,7),(0xc3ae6,7,8),(0xc3e2a,7,9),(0xc356e,7,10),(0xc3c3e,7,11),(0xc3b1b,7,12),(0xdad1abe,7,22),(0x18634ba,7,28),(0xad6e2e6,7,40),(0xc2344aa0,7,54),(0x61f2e,8,8),(0xc393d,8,9),(0xc3bb4,8,10),(0xc3dfa,8,11),(0xc378a,8,12),(0x62015,9,9),(0xc3810,9,10),(0xc36bf,9,11),(0xc3cc5,9,12),(0x1bfc2366,9,34),(0x61ca3,10,10),(0xc36bc,10,11),(0xc3781,10,12),(0x722c97,10,40),(0x9b9f1fe3,10,54),(0x61c28,11,11),(0xc36ec,11,12),(0x61e40,12,12),(0x5a3ff7,13,24),(0x230d0cd2,13,35),(0x33fcae,13,40),(0x9e657ed,13,43),(0x290d6d3,13,52),(0x5e41315,16,35),(0xa6315c7,16,46),(0x32d92f3,22,31),(0x15a315a,22,40),(0x142a6538,22,51),(0x4e507e,23,40),(0x5371602,24,29),(0x4af121a0,24,34),(0x1a075f5,25,29),(0xb8370c,25,40),(0x7a8073b,25,43),(0xbe32e71,25,52),(0x2915759,25,54),(0xb6fc2c,28,51),(0x39f72071,29,34),(0xf7e2fc2,29,35),(0x34c059d9,29,36),(0x2b0c585,29,40),(0xe2d7f8,29,51),(0x1f8319c8,29,54),(0x15f9f34a,31,31),(0x1707f05,31,46),(0x78fcce,32,34),(0x10ca4fed,34,46),(0x42d22398,34,47),(0x967052a8,34,49),(0x430dab0d,34,53),(0x2132200f6,35,36),(0x196b7bf6,35,51),(0x1291ab,35,54),(0x1052cead0,36,49),(0x12381a89,36,52),(0x13a670c6,36,53),(0x169c0b,40,40),(0x61b7017,40,46),(0x598e14a,40,49),(0x2a62188,40,56),(0xa301ce,43,43),(0x944793b,43,44),(0x155661a4,43,49),(0x59eb1a74,43,52),(0x11ec2cda,44,52),(0x2870272a,45,49),(0x276069f8,45,52),(0xea334b2,45,54),(0x2f4d21f3,46,51),(0xda3b6dfb,46,54),(0x6bab6fe,49,51),(0x5cd184a2,49,54),(0xf64259e,51,53),(0x180800f5,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa73a5,![1,-25,26,-9,-40,-6,-6,8,18,17,15,0,2]),(31589,![29,-4,5,-5,19,-14,-16,23,29,-17,-10,-40,8]),(0x238ecf,![15,7,-5,2,40,-7,-14,-9,-14,-21,-16,6,16]),(0x177600,![25,17,-5,3,-11,-4,-17,5,-3,-9,40,-3,6]),(0x2273c4,![15,-5,-11,-40,-2,13,-8,13,-8,17,-9,-18,14]),(0x9d712,![2,16,-22,-1,36,25,15,4,8,-15,-38,-40,-18]),(0x6e4b4,![1,-10,7,3,40,-19,-7,-25,-17,-4,-7,10,13]),(0x756de,![2,16,-20,-3,-6,15,18,-38,-19,-14,40,-16,7]),(0x34d705,![2,7,-6,1,-10,10,-4,7,-36,40,-18,-16,30])]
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
theorem conclusion : AffineWireTree.Solves t2555 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2555

namespace W113Vega13.C00.N2556
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2556
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2556.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x66063,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c020f370a361431192e0221021d041c081b040e3213]⟩,⟨2,79801,0x100100211100,[.raw 2 0x37dfd5f 16 0x12b020137013501340133012e02240c]⟩,⟨2,61021,0x1001010111201,[.raw 2 0x1f7757d 14 0x13701320131012e012c0a013002]⟩,⟨2,32946,0x111011000211,[.raw 2 0x3575ff5 23 0xf370a361431192e0221021d041c081b040e3213012c02]⟩,⟨2,16229,0x1001012110001,[.raw 2 0x1f775fd 8 0x135020704012f02]⟩,⟨2,1394,0x1001012111001,[.raw 2 0x1f7757d 12 0x1370135012c020708013002]⟩,⟨2,58747,0x110101000210,[.raw 2 0x35ddff7 14 0x13002013701320131012e012c0a]⟩,⟨2,85200,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,55444,0x110102000110,[.raw 2 0x35dffd7 12 0x1300201370135012c020708]⟩,⟨2,0x1b2ec,0x1001010200110,[.raw 2 0x1f77fd7 16 0x13302013701350134012e012b02240c]⟩,⟨2,17084,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13502012f0222020706]⟩,⟨2,57980,0x110101211001,[.raw 2 0x35ddd7d 16 0x13701350134012e012b02240c013302]⟩,⟨2,3432,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013502]⟩,⟨2,1492,0x1011011200011,[.raw 2 0x1d75ff5 16 0x137013501340133012e02240c012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2556.length) := [(19323,0,0),(37427,0,1),(38403,0,2),(37930,0,3),(37476,0,4),(37967,0,5),(37945,0,6),(37871,0,7),(38293,0,8),(38371,0,9),(38367,0,10),(37960,0,11),(37973,0,12),(0x15dcfd,0,35),(19194,1,1),(37508,1,2),(38289,1,3),(38775,1,4),(38145,1,5),(38188,1,6),(38200,1,7),(37833,1,8),(37640,1,9),(37718,1,10),(38119,1,11),(38140,1,12),(19388,2,2),(37937,2,3),(37303,2,4),(38065,2,5),(37851,2,6),(37740,2,7),(38326,2,8),(38194,2,9),(38366,2,10),(37979,2,11),(37846,2,12),(19019,3,3),(38200,3,4),(37976,3,5),(38042,3,6),(38087,3,7),(37907,3,8),(37989,3,9),(37929,3,10),(38028,3,11),(38045,3,12),(0x30d2c2,3,36),(0x36f64,3,44),(0x381620,3,52),(19417,4,4),(38053,4,5),(38270,4,6),(38333,4,7),(37662,4,8),(37801,4,9),(37641,4,10),(38152,4,11),(38221,4,12),(19020,5,5),(38001,5,6),(38091,5,7),(37989,5,8),(38090,5,9),(37992,5,10),(38000,5,11),(38096,5,12),(19042,6,6),(38058,6,7),(37957,6,8),(37956,6,9),(37916,6,10),(38013,6,11),(38043,6,12),(19080,7,7),(37922,7,8),(37971,7,9),(37860,7,10),(38041,7,11),(38150,7,12),(0x1982b,7,40),(19078,8,8),(38204,8,9),(38203,8,10),(38005,8,11),(37982,8,12),(19109,9,9),(38207,9,10),(38006,9,11),(38047,9,12),(19116,10,10),(37961,10,11),(37934,10,12),(0x31feb7,10,35),(50585,10,40),(0xdb929,10,54),(19013,11,11),(38025,11,12),(19072,12,12),(15066,13,13),(0x1f7c1,13,34),(0xc2651,13,35),(0x15da48,13,44),(96901,13,52),(0x4fea2,14,34),(0x97857,14,55),(0x51618,16,55),(0x83b3f,18,55),(0x11ec54,22,36),(59269,22,55),(6298,23,55),(0x17583a,24,34),(0x87483,24,36),(3091,28,40),(0x9fc72,29,34),(38943,29,40),(0x3c67b,29,45),(92362,29,54),(97177,31,34),(0x1c9c4,31,43),(64089,31,48),(0x36a2a,31,51),(0x49039,31,55),(0x1f7c8d,32,36),(30510,32,40),(0x73cf1,32,54),(2509,34,38),(0x200a1d,34,46),(11319,34,48),(28985,35,40),(0xe807a,35,44),(0x36983,35,50),(11873,35,53),(0x2bdd33,35,54),(0xe34ef,36,43),(0x29454e,36,49),(0x9810f,36,52),(0x1fef4d,36,53),(13417,39,55),(27822,40,43),(77361,40,46),(0x1ac9b,40,49),(43683,40,53),(8247,40,55),(1341,42,55),(0xc450c,43,43),(0x12f9ac,43,44),(0x1dd39,43,47),(0x5bf45,43,48),(0x519b8,43,50),(0x27e2d,43,52),(72095,43,54),(0x1aa22,44,52),(0x2bbaa,44,55),(0x281ae,45,54),(0x15f47e,46,48),(0x5ec21,46,51),(45564,46,54),(0xb18e9,48,48),(0x284e2,48,51),(0x661c7,48,54),(0x295cc7,49,54),(0x2e850,50,55),(93011,51,51),(16254,52,53),(0x1a577,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x199b6,![3,0,1,1,1,-1,-1,-1,-3,-3,0,3,4]),(968,![31,-32,32,-7,-40,-1,-9,-13,16,16,20,-4,-8])]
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
theorem conclusion : AffineWireTree.Solves t2556 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2556

namespace W113Vega13.C00.N2558
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2558
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2558.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xcef9a8306a9bf13d9eb2,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02053505340a23041d0218040d0a030a0f]⟩,⟨2,0x178f3872a950b4f4129cc,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c020a352334053101260a23101d0a16060e0a0914032d15]⟩,⟨2,0x22bb70d0ed19b04825638,0x10110201100,[.raw 2 0x3dd7f5f 23 0x1350205340a320a2d142302210413020e020d140b1913]⟩,⟨2,0xd1697592a5fcbaf72f92,0x1001010200110,[.raw 2 0x1f77fd7 25 0x13302053505340a32052f01281424282306210220041d1e15]⟩,⟨2,0x623967a8796a4ca3a058,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1320131013006012e020304]⟩,⟨2,0xbece37950a8a97c13884,0x1001010110201,[.raw 2 0x1f775fd 10 0x1320131012e06012f02]⟩,⟨2,0x808849aa55dce74d343a,0x110101211001,[.raw 2 0x35ddd7d 25 0x53505340a32052f01281424282306210220041d1e15013302]⟩,⟨2,0x2405e480412af2778ee4,0x111011000211,[.raw 2 0x3575ff5 25 0xa352334053101260a23101d0a16060e0a0914032d15012c02]⟩,⟨2,0x6214aa2624f564f09fe,0x111011200011,[.raw 2 0x3575ff5 31 0xf3528340f330228012746231422041e1a1d04190a16020d0a03411b012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2558.length) := [(0xffbd3c8a0e8a8ebe5c84,3,13),(0xa435584b2b00381d01010,3,16),(0x8b4f75f44e94be5a9858,3,21),(0x1d4ecb254d2f0bb1915d8,3,26),(0x70f0e52db20077306968,3,33),(0x707434ad01e6217e5c78,3,38),(0x4262a41d9f4bae30962a,3,39),(0xd37f590c42cd5ebc297a,3,40),(0xa78d1abf26bbfdaff9da,3,41),(0x1823003046f492925cd2,10,40),(0x4f32082956896d532eec0,12,14),(0x7d169da67002944934134,12,22),(0x23472405bc4ee0675d084,12,32),(0x59b9396c6f727d6ff8e8,13,35),(0x20297a08fdddf9109838a,13,44),(0x163f87e4f8d3dca423270,13,45),(0x1bda90f047bc417e1062c,13,52),(0x1a425ac13ca9e14a71f4,14,16),(0xa6df66969073eb66cac4,14,35),(0x113c766587e11c98b60d4,14,36),(0x2b13a11474489e05cad6,14,40),(0x10b5c2930d956bb3896b0,14,52),(0x54da49b82ee5cf0ff5c66,14,53),(0x2ffa52471476ae49d516,15,44),(0xcbf71421072a23ae9186,16,43),(0x51a889f875d61f568460,16,45),(0x296ec8b59cd1833309b1a,16,49),(0x3d249f3e3d75434407c0,17,50),(0x25f3a58c9e8dc4f5e6bb8,17,52),(0x2bec45d0e4a853c0f60ac,18,52),(0x1499f7f2ef51b9b9bb704,19,43),(0x1965dbc1e9aebb6184748,19,45),(0x316e3aa7af687bc022aee,19,52),(0xcbf71421072a23ae9186,21,47),(0x3fbc465e5afccc3167c,22,22),(0x2edbd4a6b03b21d122ce,22,47),(0x31c7dd39e61b10a73e692,22,52),(0x2e7f64ac9d6d66cbd33dc,23,35),(0x6d923337c9f0f50d28d70,24,35),(0x2f3ad6f5ed115b9c992dc,24,45),(0x2a65fa1477c2a66791bd6,24,50),(0x4bd171565f819aa6e3966,26,50),(0x38440eef95d348a7608,26,52),(0x132dda00cf3cf36b276ec,28,36),(0x237bb45424b2897a1c66a,28,48),(0x2fec8de915d782b747404,28,50),(0x39055626e77fe12ea49c,29,29),(0x2d157d57039153ce1aff4,29,36),(0x21b9471ed50c40d0ac1e,29,39),(0x464d2226e945822351be,29,40),(0x5a1c7f793ab1c5962aa0,29,48),(0x4e961eff9f7b197d141b8,29,50),(0x27ec12abaed2b35c60bcc,29,51),(0x240255353a77b09062a72,29,53),(0x2d4827e605faf4271b25c,31,35),(0x148bb83fb7db88b12854,31,47),(0x1a2c8475f64f1e8138d44,32,36),(0x10a7b90d946b6a3983be,32,40),(0x35a3b1d79a8e670c79226,32,44),(0x8ca1b76c3786ffa95c58,32,48),(0xa2e81d0e6b86ec175b0c,32,52),(0xed4f44719189d1d147f2,33,44),(0x3f315f4563521965e38c,35,39),(0xe0b8f086917881b85f0a,35,40),(0x290b64853baf7050d9c28,35,52),(0x44efa9cba172d4be8772a,36,43),(0x116a741c7876c23789cc,38,47),(0x6c7fdc90a6916dee3370,38,50),(0x3ceb23da4cf59719758f,39,47),(0x30dee305bc8bb4da323,40,40),(0x199dd8223048acfa3f3,40,43),(0x2b9bf1a3d61ca36c5424,40,44),(0x5dcb645b9c548aac4bb7,40,49),(0x88d3748be093ac6940b,41,43),(0x131c459656b520adc20df,43,45),(0x3c06e5fe0434e19c4a2d0,43,51),(0x4eb3952faccae74339134,44,44),(0x4ca2c1790432e9659c0f4,45,51),(0xc49c096080f0c20e246,45,52),(0x1fb69473f1be389b8644f,47,53),(0x15c05f2f1d1275491d4f,48,53),(0x4e173191c9f4af4fda099,51,51),(0xb14807a0307355b1e75cb,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2558 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2558

namespace W113Vega13.C00.N2561
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2561
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2561.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x27a78d58fa6fa962e8,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020137020a020706]⟩,⟨2,0x1b2e8e0e71b23c742c,0x110101010021,[.raw 2 0x35dddfd 12 0x1370224020a060133020304]⟩,⟨2,0xa3e65c442fd5d450a,0x110101011021,[.raw 2 0x35ddd7d 12 0x1370224020a020308013302]⟩,⟨2,0xc33a5658804ddbd2e,0x101001010021,[.raw 2 0x377ddfd 12 0x1370201330224020a020308]⟩,⟨2,0x1148beb9dd6a9ad728,0x1001010100120,[.raw 2 0x1f777df 12 0x1330201370224020a020308]⟩,⟨2,0x177883557e1f5202a,0x1010110100120,[.raw 2 0x1dd77df 12 0x1330224020a060137020304]⟩,⟨2,0x6796eb1ebf7ae18d8,0x1010110101120,[.raw 2 0x1dd775f 12 0x1330224020a020308013702]⟩,⟨2,0x4a4f5341bab0cce72,0x110101000210,[.raw 2 0x35ddff7 12 0x1300201320131012e020308]⟩,⟨2,0x19c32e32541af46cc,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0xd59ef3669e9af5714,0x1001010111201,[.raw 2 0x1f7757d 12 0x1320131012e020308013002]⟩,⟨2,0xe58d9088d7cc46ed4,0x1001210111001,[.raw 2 0x1f7757d 8 0x132020704013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2561.length) := [(0x15b99285ed4609a16c,3,15),(0x981b8c0ac796bd4db0,3,16),(0x58376036ca12c0729c,3,18),(0x95c31ed72faea8f0c,3,32),(0x200292c21bb85d6f60,3,33),(0xda809f7058fbef3214,3,44),(0x76204471c405eb88c,10,16),(0x5922404aee6f53d504,10,50),(0x6c7ffee454f2942f34,12,22),(0x833712ba88888d444,13,22),(0x33059bc427f17ac4a,13,40),(0x4dd0f80f956e2b8f2,13,44),(0x151aabc2a1692184c,13,52),(0x53e70860dab1f2ee0c,13,55),(0x497842fb3eb40b61b4,14,35),(0x6ad1c654046d627ef6,14,44),(0x19b007dcc15144fcda,14,52),(0x8c8998f2dec807a0,15,40),(0x419d4719465386ce4a,15,52),(0x8838b3210315afe8a,16,46),(0x3e0e6348b3d3b0520,17,35),(0x6abdbeb1f88638f0,17,40),(0x16bef56705cde4afc,20,40),(0x1e5a8d53a49a1be8cc,21,52),(0x10285b02b57876992c,22,22),(0x23b1825b6f80a98ace,22,44),(0x28d98eb7e17c7bf344,22,52),(0x14ccf54f9427016e22,22,53),(0xbe4fa9c8e30434fe0,23,24),(0x157bfa1deeca23fe44,24,35),(0x220dcb8650f7033710,24,48),(0x3c5980f28d3e315c2,24,54),(0xf8eb50a67e21c0028,25,52),(0x71e33b1d178d1e436,26,40),(0x8e4496262657034a,27,40),(0x10030297abb71f8910,28,45),(0x22fcddbe75f79ed4e,29,40),(0x91bbcf0a0cf9295edc,32,36),(0x24992a7f3f596ca70,32,43),(0x21dd6e6ac4be02f14c,32,44),(0xe34715c1dd5f3ab44,32,50),(0x199bdbbc7971545dc,33,40),(0xb7e07edcaf93c254c,33,44),(0x1d403f5c1fb03fbda8,33,55),(0x3d73d5b21271aab7e,34,46),(0x111344e879bf6c1706,35,38),(0x2b95cb66f0d0ae38a,35,39),(0x8629f548ad52e8c04,35,50),(0x20f2bd4fcff542c9a72,35,51),(0x79c1b69e1cfd88d2e,36,38),(0x19918da083241173492,36,55),(0x6155f3dfcac18a26,38,40),(0xa88f92bc434fdff,39,40),(0x3a8eaa653228add8,39,45),(0xb0063a405b858b98b,39,48),(0x862c5859869a3e5f,39,51),(0x16a3d98e7225fa31,40,40),(0x494a0d84a953e15a,40,41),(0x231f6e36e1159df6,40,42),(0x6ac61e56150d0bebff,43,44),(0x224f97d74b63d5dc90,43,54),(0x99e15d78ff9b1ed3da,44,44),(0x70ffcb680c142b2b1c,44,46),(0xefea5db700b4ee7a38,44,53),(0x5d0897a8bba62c77a9,44,55),(0x36eed648515114ef56,45,47),(0x31f22c308890b253b,45,48),(0x5b7eea3e1e5f8fa18,45,55),(0x112b79e574d122128a,46,50),(0x99d0b2d85dcb916eae,46,53),(0x1011fdd7e698b8680e0,48,54),(0x11eb146aed773b2f564,49,50),(0x25780fb3a801957603,49,52),(0xe4d272c83190044bb5,50,54),(0x4b8bba4639512ab0ae,50,55),(0x71c5231a8e9c9f4963,51,51),(0x4333e27f2ed996467e,52,54),(0x33cecd3ee1173f6379,53,53),(0x230778769763ad7da7,53,55),(0x8fb3a733d52b993e18,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2561 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2561

namespace W113Vega13.C00.N2563
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2563
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2563.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x22ef5da44491876448,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201380133012e06]⟩,⟨2,0xfc814cd0091c628d4,0x1001010200110,[.raw 2 0x1f77fd7 10 0x1330201380224022306]⟩,⟨2,0x156e78007ab3c0a5d8,0x1002010100110,[.raw 2 0x1ff77d7 6 0x13302013802]⟩,⟨2,0x10cbf9bc6fad2bbf38,0x2010110101100,[.raw 2 0x3dd775f 6 0x13702013502]⟩,⟨2,0x40c87cba0a59e3bd6,0x1001010111201,[.raw 2 0x1f7757d 29 0x28380a363c341e323c31282c01280a23061a1416060d46035f19013002]⟩,⟨2,0x847a13714bfd13c50,0x1000210100110,[.raw 2 0x1ff77d7 8 0x133022404013802]⟩,⟨2,0x99e72bff133613c18,0x110101011201,[.raw 2 0x35ddd7d 10 0x138012e012c06013302]⟩,⟨2,0xbd56a5726197d8458,0x2101001010011,[.raw 2 0x377ddf5 6 0x13502013702]⟩,⟨2,0x5e7c56193324dbe56,0x1001010110201,[.raw 2 0x1f775fd 8 0x131020004012f02]⟩,⟨2,0xd4d5064dd303829cc,0x112101011001,[.raw 2 0x35ddd7d 6 0x13802013302]⟩,⟨2,0x747479de40801c258,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x7494b0c2af6c1ac14,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e0201320131012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2563.length) := [(0x1d489e5748498fd328,3,13),(0xa7ea676cf8602dfd60,3,15),(0x6528fc9f68f2a3b170,3,16),(0x5a3b0a29483a8ab0c4,3,24),(0x6527b295de1432c7d4,3,29),(0x9428bac1efeb148650,3,53),(0x1572749a10fc97458,13,40),(0x7dd83a66d86d35a1dc,13,44),(0x4109d2d91c109b2d8c,13,53),(0x477aca41f377bdb3a0,13,55),(0xee2cceb5ea0ac6158,14,22),(0x13058d7321c61242c8,14,34),(0x7d263f3aa94172b6ec,14,35),(0x1e99c33c193a023f68,14,36),(0x1d58e121ae07b9aa,14,40),(0x3eab6234620466f882,15,52),(0x8af6c512930fb4478,16,55),(0x67d8479d79fc9400c,18,35),(0x12d4156ab81f5e8c40,19,52),(0x1b272fbddd9a7e08,21,40),(0x2c792f29a7f06292a6,21,52),(0x14284d496749e7dca,22,40),(0xfb8f654b2ef36107c,22,48),(0x2bcff5a81eb4022f08,22,55),(0xcd9e308a3fb808150,24,35),(0x1c9e4e9f51e8651e6c,24,45),(0x1d25e63714cfbb7cec,24,51),(0xb409bbfcf723d610,25,44),(0xe0dacbb6b30887c54,25,49),(0x305db56a0d26f9e08,25,50),(0x44a6596afbd12d38,26,50),(0x43e0842d39e0fd468,28,40),(0x18e110e62841c1aac,28,50),(0x1b39b96495f6989cc,29,40),(0x154d663b7d1f06bef4,29,47),(0xf025533895351277a,29,55),(0x1083fad5503545a684,32,36),(0x3f66380fd57d9b8f6,32,40),(0x21a7947e0737a10800,32,50),(0x1fa4371030864296b0,32,52),(0x101c49e53d92a3426,33,40),(0x1e6e839ea0c8f85a58,33,44),(0xa05b4f611e5d94700,33,52),(0x672018054d1148528,34,38),(0xa5ce0725dd0d765ecc,34,49),(0x8780c2b0d9a5e58cec,34,56),(0x1603f1bae2f87f7b798,35,44),(0x704c897cd2c60a54ea,35,48),(0x54f87a6a42b1ee3f7e,35,50),(0x69506e27bfc453a5a6,35,52),(0x91caab5f87a25d0296,35,53),(0x3c2cbcfd028a7473e,36,38),(0x341c89e6f725e39ad0,36,43),(0x3c7552da91e0dac202,36,44),(0xdd18782d8becfcd528,36,49),(0xe06e3aecc1f43e37e4,36,56),(0x386637c074a6238c8,38,45),(0x27f558948fff05520,39,48),(0x4d12ee7fc5d888c4,40,45),(0x512de56a8b25f4e87,40,46),(0x5430016cfa9c5a56c,40,49),(0xeaed824035fa0381,40,53),(0x3fdf4ba44c6b0fc6e,40,56),(0x330c7d893c9299f01,41,52),(0xadb7005a2f35c91c,42,52),(0xa9a957315eee075b56,43,44),(0x17c6f0cfea3796d37a,43,54),(0x783a3d2109c92cc25a,44,44),(0x6cae53600faecd0eb,44,52),(0x4bd0ca8189a45a47e5,46,52),(0x5086f0c75c9f2538bc,47,47),(0x60ae905c3e4adfef60,48,48),(0x7d37bb7140076bde14,48,54),(0x7bcf64b9958a680f4a,50,54),(0x2376aa16628e7b31f8,51,51),(0x551b1dc281d33fbf7e,52,53),(0x42bc959a513979f414,53,53),(0x67549e5270329264d7,54,55),(0x5110dc4e81f4132204,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2563 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2563

namespace W113Vega13.C00.N2564
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2564
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2564.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3cf78f31fb2efad8ecd4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xea3c0b14f2236e268e8,0x1010210101100,[.raw 2 0x1df775f 35 0x1370264384b3501e1347d32192f192d4b2b0228032701be1d3218141701c80302f71b]⟩,⟨2,0x15414d66a18fc7fd5400,0x1001010110200,[.raw 2 0x1f775ff 8 0x13102012f020004]⟩,⟨2,0x199b6a351db3386bffdc,0x1000010100120,[.raw 2 0x1ff77df 15 0x13802192f01280c1d0a1a0a031e0b]⟩,⟨2,0x99bc4bc93f580a50318,0x1000010101120,[.raw 2 0x1ff775f 24 0x138020304012a01290128012701261421461d141a01af11]⟩,⟨2,0xb26c570851e9e93e8ac,0x1010010101120,[.raw 2 0x1df775f 39 0x138020a02030664384b3501e1347d32192f192d4b2b0228032701be1d3218141701c80302f71b]⟩,⟨2,0x13c9c217cfd497a6307c,0x1000010200110,[.raw 2 0x1ff7fd7 22 0x13802012a01290128012701261421461c141a01af11]⟩,⟨2,0x566ad749c617a3f23d8,0x1001210110001,[.raw 2 0x1f775fd 27 0x14380a37053614341932053101280c1d06180216020d1e17012f02]⟩,⟨2,0x83f786cbe9fc5da3cc0,0x101101210001,[.raw 2 0x375ddfd 35 0x14382334053319320f311430052d052b01280a1d101c041802122d1b0138020a020306]⟩,⟨2,0xc3414df26fdb17eca34,0x111101210001,[.raw 2 0x355ddfd 35 0x1e13601c83519343231322c0c2a032864230a203c1d01d21c320004f1190138020304]⟩,⟨2,0x76b92be9856ab6e3918,0x110201001110,[.raw 2 0x35fdf57 27 0x12f0214380a37053614341932053101280c1d06180216020d1e17]⟩,⟨2,0x7cdb960d9118cbe2b0,0x10110120100,[.raw 2 0x3dd77df 8 0x136020135020304]⟩,⟨2,0x6cd9f8585339274f650,0x1101001020011,[.raw 2 0x177dff5 8 0x135020136020304]⟩,⟨2,0x10e50b3f5dc51d473ae4,0x110011001211,[.raw 2 0x35f5f75 12 0x12e02030401320131013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2564.length) := [(0x6890621318a5edda9930,3,14),(0x4e0954593db349feee00,3,15),(0xc6fb9cf31b23d255f0,13,40),(0xcc1a5fa43418e2314434,13,44),(0x46ee207c0143ffd93634,13,53),(0x259331d7107de8f40c08,14,22),(0x1e930132021dc0642a48,14,28),(0x14cf8745c99ab952d8b0,14,35),(0x28874ae0542978777c18,14,46),(0x1beadbb3c6f4ee94c38,14,47),(0xc1d2820a333ab31fc38,14,52),(0x2e3318c91d25886d4a30,15,56),(0x199913031abf92150448,16,46),(0x3d598e74a5097b0b310,16,52),(0x64666e13f4d49d81bb78,18,35),(0x5734e982aebcde06378,18,52),(0x13438da1db376b67ff58,20,49),(0x1b76352c994b4d6dce8,22,22),(0x165738aa9b3038484c80,22,24),(0x105906ff5541e92db28,22,31),(0x25f9aebcc3dfadc9406,22,40),(0x13f1837696695552cb24,22,55),(0x1eacc73a5284bd85988,23,43),(0xfeaf8576b3e08575188,24,24),(0x16ce89b93b96fff73358,24,28),(0xe59b76434f36bc48850,24,29),(0x995fe4239c97b39bfa8,24,45),(0x11dd9e9e9a7fc3f8cc8,24,49),(0x674c978905aeb8a8278,24,51),(0x7ab31ce94a12f616620,25,50),(0x2540b402c514267ba860,25,56),(0x777b39fedfc4c3ac6a,26,40),(0x6380f32e76756a085104,26,44),(0x3d958cca7350e81af320,26,56),(0x768dcbc049a96199810,27,29),(0x98cba4587b72bf970e,27,40),(0x4ee784ba5e9aaa4d0ee,28,40),(0xb162af7433e30425370,28,49),(0x5080fc9c3fca91b9e8d4,28,52),(0x5694bbbbd171ff12b74,28,55),(0x58dec3ad9a4144660a8,29,29),(0x430756643d5254bc6f18,29,48),(0x13a1fb51aa61793a104c,29,54),(0x3ef2e0b8bd6feaf19130,30,55),(0x1a479320d32e6d7cacc0,30,56),(0x1afc7591a19eece0bf0,31,31),(0x5ef7f34e1e50e2b7c2,31,40),(0x19b06a46f786107025fc,31,47),(0xc24d5af62816402ede4,31,52),(0x4a2b0fe17af7c26c1a88,32,44),(0x4c7f15f6fe6cdd9dd660,32,48),(0x365cde8c726ab9893e08,32,50),(0x81fca84f422149f4150,32,52),(0x1c1fbf3c1c7c2a1607c,32,56),(0x65b4803fa8f3f6d134a,33,40),(0x51ccbdf0dc0ca40eec0,33,43),(0x153a2f7ff733eefd5440,33,52),(0x995fe4239c97b39bfa8,34,54),(0x3e99c4f4f931ffa3220,35,42),(0x2839e27a72b418ad5158,35,44),(0x41ac955cbc06527d48,38,40),(0x1df4250cb76a20fff3e,38,50),(0x2b034cb607d8fa08122,38,51),(0x4e392da889d06a49896,38,56),(0x6228e3edd4dbf811e8,39,45),(0x15ae3bc414f7e03afd8,39,48),(0x46e51d368384b1fec0c,39,49),(0x62bfaed1fb21eba1b1,40,40),(0xb3f5a1deb0e89c20d4,40,43),(0x42071feaac62ef23fe9,40,46),(0x84dd486b09b548cba53,40,49),(0x1a4697901ab6436468f,40,54),(0x3bf7c64863ee2428a24,41,49),(0xd962a911e22f0768334,42,52),(0x13e50b449db0985b2c94a,43,44),(0x4caff211ce4bd9cdfd4,45,45),(0x3cf4962d0a93b06422ae,50,54),(0x22fbe038a92c9cddafc8,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2564 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2564

namespace W113Vega13.C00.N2566
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2566
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2566.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x261bb68294c31aaf6e4,0x1001010111200,[.raw 2 0x1f7757f 12 0x13102030401320130012e06]⟩,⟨2,0x56f394f60b9e3f4a6,0x1001010121100,[.raw 2 0x1f7775f 12 0x13102030401370224020a06]⟩,⟨2,0xba19c36fe6c4f84046,0x1001010111201,[.raw 2 0x1f7757d 12 0x1320131012e020308013002]⟩,⟨2,0x2d2b21226166a2df100,0x101001020011,[.raw 2 0x377dff5 10 0x13702012c020a020706]⟩,⟨2,0x1ad8949c2238d841d6e,0x1001010100120,[.raw 2 0x1f777df 12 0x1330201370224020a020308]⟩,⟨2,0x4098ef980b680903fba,0x110101010021,[.raw 2 0x35dddfd 12 0x1370224020a060133020304]⟩,⟨2,0x26b38980d6258987bae,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x27ce62b5972cb9e4f44,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020137020a020706]⟩,⟨2,0x194042a3dd7702330e,0x1011010121100,[.raw 2 0x1d7775f 12 0x131020a0203060137022404]⟩,⟨2,0x2bbbc4a5ceb9ff5ae5e,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0xdba118c3be2d258ff6,0x1010110101120,[.raw 2 0x1dd775f 12 0x1330224020a020308013702]⟩,⟨2,0x22024737465327a100,0x1010100121100,[.raw 2 0x1ddf75f 10 0x12c020a040137020704]⟩,⟨2,0x16f5c7c92aca3842a2,0x110011000112,[.raw 2 0x35f5fd7 6 0x12e02013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2566.length) := [(0x5f777aa349fd453317c,3,18),(0xbe4f30075fe6f8e2796,3,54),(0x710115c1a42dffd1ef0,7,28),(0x160af9ef778c9caf0a0,10,40),(0x34a5e897ceb633e55c,13,32),(0x421b908b94242ae1170,13,35),(0x1cfdbe0903159d7cf6,13,40),(0x17513a10187f1f9ec6e,13,46),(0xc0d32c5008e466162b0,13,54),(0x38f9f640ed226199806,13,55),(0x2a05d02de59953b7e8,14,22),(0xd396afee79848ba1db4,14,35),(0x91dd0044189ec5fb0d8,14,36),(0x57aa1b06e303caecb6a,14,44),(0x95b5a3ea8747acafd2,15,40),(0xe1d7a5abe7012e5b500,15,44),(0x62393dcfc2a428d506a,15,46),(0x57c0d4bfdd12e031696,15,55),(0x1492610db31fede7b3c,16,32),(0x7f9e67dc245d0586496,16,46),(0xe211b826bb563dd774,16,52),(0x790936872cb8d961450,17,35),(0x88aa4e9b7d316ee8e88,18,35),(0x34d90537c76c61edee,20,39),(0x31db1dcd14eb2cb9c4,20,40),(0x97ecbe414d250518e10,20,48),(0x4f77ef683fb6a5560a,21,40),(0xe211b826bb563dd774,21,52),(0x3f41a7f14f9cb87010c,22,22),(0x105fdb3de9fcb9700,22,38),(0x40cdbe54744eacf6a2,22,40),(0x1d88f42218bdba4ddda,22,44),(0xfdabb20263676e1620,22,49),(0x6473f17a0609031300,22,51),(0x7d7e3d4460233c286e4,22,52),(0xda4a12b34f8f9e2f66,24,40),(0x1492610db31fede7b3c,25,32),(0x463db48247910759c8,25,40),(0x30cd54caec5efd4afcc,25,55),(0x3035558c23de79fa704,26,35),(0x4303e7a3d5f59549d8a,26,44),(0x81a2a282ebc13faaf74,28,36),(0x1950a0a5a350f1fe7f0,29,29),(0x76614eaeeee4f41ae8,29,32),(0x6ccd763ad3e1d6e604,29,40),(0xbf6b1182b6b3c109de,30,47),(0x8f2e7a8490f597d302,31,40),(0x7e82f5d9391917ae4c2,31,48),(0x49383a186e28c40c38a,31,52),(0x45cc4aaef87b0ae7250,31,54),(0xe727dab05ae37313f00,32,36),(0x6e596b776e7bcd78c1e,32,50),(0x65ba86a61f7cb4a42c,32,54),(0x1c4045297e39e67a16,33,40),(0x71a57f5db0577e4770a,33,44),(0x766a2aa8c6e062dbc,33,52),(0x12120f64edc0e86e7a6,33,54),(0x19a11a3cbaa10c5208e,35,39),(0xc4f6549486fae528fbc,35,54),(0x9078c3959849861d72,36,38),(0x2aacb566b5db838934a8,36,55),(0x40cb2551a5c2fd5693,39,51),(0x2dd58dd3a8256149b,40,40),(0x43873ce6cae16bb62f,41,52),(0x194cffeb22d0ca6cd4,41,55),(0xe028652457bdece85,42,49),(0x2d9497e9eece58921e,42,52),(0x6f3d574416a909b6a24,44,52),(0x66af80bc7076bad9f13,44,54),(0x6160bfe459c1b7400f9,45,55),(0x27d3f5f5b5ff8816be6,49,49),(0xdfccb22539c66cbc052,49,50),(0x39830ade3d2990cac28,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2566 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2566

namespace W113Vega13.C00.N2567
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2567
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2567.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x35045,0x1001010111200,[.raw 2 0x1f7757f 12 0x13102030401320130012e06]⟩,⟨2,0x3353b,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,56429,0x1001010111201,[.raw 2 0x1f7757d 12 0x1320131012e020308013002]⟩,⟨2,66858,0x1010210101100,[.raw 2 0x1df775f 25 0x137020f3614340f2b0a24161d041908180217021402133215]⟩,⟨2,68464,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020132020704]⟩,⟨2,0x211b1,0x110101000210,[.raw 2 0x35ddff7 12 0x1300201320131012e020308]⟩,⟨2,0x3be07,0x2101001010011,[.raw 2 0x377ddf5 6 0x13502013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2567.length) := [(22860,0,0),(44748,0,1),(45427,0,2),(45114,0,3),(45946,0,4),(44659,0,5),(44557,0,6),(44753,0,7),(44633,0,8),(44586,0,9),(45138,0,10),(45468,0,11),(45649,0,12),(22630,1,1),(44827,1,2),(45226,1,3),(44768,1,4),(45510,1,5),(45587,1,6),(45184,1,7),(45522,1,8),(45398,1,9),(45219,1,10),(45049,1,11),(44618,1,12),(22708,2,2),(45247,2,3),(45633,2,4),(44904,2,5),(44841,2,6),(44766,2,7),(44912,2,8),(44640,2,9),(45343,2,10),(45453,2,11),(45352,2,12),(22532,3,3),(45082,3,4),(45057,3,5),(45052,3,6),(45138,3,7),(45059,3,8),(45081,3,9),(0x96ae79,3,10),(45067,3,11),(45160,3,12),(0x218df3,3,35),(9027,3,40),(0x42a9d5,3,44),(0xcec81,3,48),(0x1a33a9,3,50),(0x3610ca,3,54),(0x3dcfba,3,55),(22668,4,4),(44483,4,5),(44142,4,6),(45358,4,7),(44552,4,8),(44596,4,9),(45463,4,10),(45109,4,11),(46440,4,12),(30199,4,40),(22713,5,5),(45541,5,6),(45403,5,7),(45441,5,8),(45556,5,9),(45001,5,10),(44818,5,11),(44712,5,12),(22808,6,6),(45640,6,7),(45568,6,8),(45701,6,9),(45038,6,10),(44635,6,11),(44706,6,12),(22428,7,7),(45325,7,8),(45412,7,9),(44789,7,10),(45265,7,11),(44374,7,12),(0x662bf,7,35),(34456,7,40),(0x99343,7,54),(22715,8,8),(45527,8,9),(44947,8,10),(44859,8,11),(44642,8,12),(22865,9,9),(44950,9,10),(44868,9,11),(44556,9,12),(24542,9,40),(22465,10,10),(45250,10,11),(44965,10,12),(0xf50cd,10,45),(0x37f12,10,51),(22520,11,11),(45719,11,12),(22647,12,12),(16230,13,28),(0x1d1606,13,35),(0x19a31,13,43),(0x677d9,13,44),(8499,13,50),(0x8b9b9,13,54),(10028,15,40),(5922,20,40),(0xec04b,22,34),(0x2dd5b,22,50),(0x6b885,22,51),(0x493a6,22,55),(21421,23,29),(21255,24,29),(0x1077f4,24,35),(7129,24,40),(0x2b1bf,25,28),(51107,25,32),(0x2278c,25,43),(0x6e5a6,25,49),(0x7d863,25,54),(12565,26,40),(0x38630,28,29),(0x475e4,28,34),(3072,28,40),(0x4ff7d,28,52),(3570,29,32),(88892,29,35),(11268,29,40),(19714,29,51),(0x8a0a1,29,52),(0xabf41,29,54),(0xd7226,29,55),(0x34750,30,52),(40206,30,54),(0x45021,31,52),(0x13ee58,32,34),(7541,32,40),(0x2a148,32,54),(5974,33,40),(0xd5482,34,49),(0x55a1a,34,50),(0x2ecfcc,34,52),(0x3c155a,35,36),(0x5eaf2,35,43),(0x81789,35,45),(0x1c907a,35,47),(0x12dff1,35,52),(0x1c8458,35,54),(0x23b23,36,52),(0x57066,36,54),(4593,40,43),(0x16129e,43,44),(0xc233e,43,54),(78043,44,44),(0xc608b,45,48),(0x4254c,45,54),(0x1a826,46,55),(0x50c1c,47,48),(0xa7867,48,52),(0x29db6,49,49),(0xd9df3,49,50),(0x246b5,50,50),(0x86e2d,52,52),(0x25852b,52,54),(0x21e66c,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(488,![35,-22,22,1,40,-27,-36,-16,-27,-32,7,17,37]),(0x191e0,![1,0,-1,0,-3,2,1,-3,2,-4,3,1,0]),(1619,![10,2,5,-2,-40,-5,-16,36,1,3,18,-21,39])]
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
theorem conclusion : AffineWireTree.Solves t2567 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2567

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve2567 : AffineWireTree.Solves t2567 goal := N2567.conclusion
theorem solve2566 : AffineWireTree.Solves t2566 goal := N2566.conclusion
theorem solve2565 : AffineWireTree.Solves t2565 goal := AffineWireTree.combine t2565 l2565 goal solve2566 solve2567
theorem solve2564 : AffineWireTree.Solves t2564 goal := N2564.conclusion
theorem solve2563 : AffineWireTree.Solves t2563 goal := N2563.conclusion
theorem solve2562 : AffineWireTree.Solves t2562 goal := AffineWireTree.combine t2562 l2562 goal solve2563 solve2564
theorem solve2561 : AffineWireTree.Solves t2561 goal := N2561.conclusion
theorem solve2560 : AffineWireTree.Solves t2560 goal := AffineWireTree.combine t2560 l2560 goal solve2561 solve2562
theorem solve2559 : AffineWireTree.Solves t2559 goal := AffineWireTree.combine t2559 l2559 goal solve2560 solve2565
theorem solve2558 : AffineWireTree.Solves t2558 goal := N2558.conclusion
theorem solve2557 : AffineWireTree.Solves t2557 goal := AffineWireTree.combine t2557 l2557 goal solve2558 solve2559
theorem solve2556 : AffineWireTree.Solves t2556 goal := N2556.conclusion
theorem solve2555 : AffineWireTree.Solves t2555 goal := N2555.conclusion
theorem solve2554 : AffineWireTree.Solves t2554 goal := N2554.conclusion
theorem solve2553 : AffineWireTree.Solves t2553 goal := AffineWireTree.combine t2553 l2553 goal solve2554 solve2555
theorem solve2552 : AffineWireTree.Solves t2552 goal := AffineWireTree.combine t2552 l2552 goal solve2553 solve2556
theorem solve2551 : AffineWireTree.Solves t2551 goal := N2551.conclusion
theorem solve2550 : AffineWireTree.Solves t2550 goal := N2550.conclusion
theorem solve2549 : AffineWireTree.Solves t2549 goal := N2549.conclusion
theorem solve2548 : AffineWireTree.Solves t2548 goal := AffineWireTree.combine t2548 l2548 goal solve2549 solve2550
theorem solve2547 : AffineWireTree.Solves t2547 goal := AffineWireTree.combine t2547 l2547 goal solve2548 solve2551
theorem solve2546 : AffineWireTree.Solves t2546 goal := N2546.conclusion
theorem solve2545 : AffineWireTree.Solves t2545 goal := N2545.conclusion
theorem solve2544 : AffineWireTree.Solves t2544 goal := AffineWireTree.combine t2544 l2544 goal solve2545 solve2546
theorem solve2543 : AffineWireTree.Solves t2543 goal := N2543.conclusion
theorem solve2542 : AffineWireTree.Solves t2542 goal := N2542.conclusion
theorem solve2541 : AffineWireTree.Solves t2541 goal := N2541.conclusion
theorem solve2540 : AffineWireTree.Solves t2540 goal := AffineWireTree.combine t2540 l2540 goal solve2541 solve2542
theorem solve2539 : AffineWireTree.Solves t2539 goal := N2539.conclusion
theorem solve2538 : AffineWireTree.Solves t2538 goal := AffineWireTree.combine t2538 l2538 goal solve2539 solve2540
theorem solve2537 : AffineWireTree.Solves t2537 goal := AffineWireTree.combine t2537 l2537 goal solve2538 solve2543
theorem solve2536 : AffineWireTree.Solves t2536 goal := AffineWireTree.combine t2536 l2536 goal solve2537 solve2544
theorem solve2535 : AffineWireTree.Solves t2535 goal := AffineWireTree.combine t2535 l2535 goal solve2536 solve2547
theorem solve2534 : AffineWireTree.Solves t2534 goal := AffineWireTree.combine t2534 l2534 goal solve2535 solve2552
theorem solve2533 : AffineWireTree.Solves t2533 goal := N2533.conclusion
theorem solve2532 : AffineWireTree.Solves t2532 goal := N2532.conclusion
theorem solve2531 : AffineWireTree.Solves t2531 goal := N2531.conclusion
theorem solve2530 : AffineWireTree.Solves t2530 goal := N2530.conclusion
theorem solve2529 : AffineWireTree.Solves t2529 goal := AffineWireTree.combine t2529 l2529 goal solve2530 solve2531
theorem solve2528 : AffineWireTree.Solves t2528 goal := N2528.conclusion
theorem solve2527 : AffineWireTree.Solves t2527 goal := AffineWireTree.combine t2527 l2527 goal solve2528 solve2529
theorem solve2526 : AffineWireTree.Solves t2526 goal := AffineWireTree.combine t2526 l2526 goal solve2527 solve2532
theorem solve2525 : AffineWireTree.Solves t2525 goal := AffineWireTree.combine t2525 l2525 goal solve2526 solve2533
theorem solve2524 : AffineWireTree.Solves t2524 goal := N2524.conclusion
theorem solve2523 : AffineWireTree.Solves t2523 goal := N2523.conclusion
theorem solve2522 : AffineWireTree.Solves t2522 goal := AffineWireTree.combine t2522 l2522 goal solve2523 solve2524
theorem solve2521 : AffineWireTree.Solves t2521 goal := N2521.conclusion
theorem solve2520 : AffineWireTree.Solves t2520 goal := AffineWireTree.combine t2520 l2520 goal solve2521 solve2522
theorem solve2519 : AffineWireTree.Solves t2519 goal := N2519.conclusion
theorem solve2518 : AffineWireTree.Solves t2518 goal := AffineWireTree.combine t2518 l2518 goal solve2519 solve2520
theorem solve2517 : AffineWireTree.Solves t2517 goal := N2517.conclusion
theorem solve2516 : AffineWireTree.Solves t2516 goal := AffineWireTree.combine t2516 l2516 goal solve2517 solve2518
theorem solve2515 : AffineWireTree.Solves t2515 goal := N2515.conclusion
theorem solve2514 : AffineWireTree.Solves t2514 goal := N2514.conclusion
theorem solve2513 : AffineWireTree.Solves t2513 goal := N2513.conclusion
theorem solve2512 : AffineWireTree.Solves t2512 goal := AffineWireTree.combine t2512 l2512 goal solve2513 solve2514
theorem solve2511 : AffineWireTree.Solves t2511 goal := N2511.conclusion
theorem solve2510 : AffineWireTree.Solves t2510 goal := AffineWireTree.combine t2510 l2510 goal solve2511 solve2512
theorem solve2509 : AffineWireTree.Solves t2509 goal := AffineWireTree.combine t2509 l2509 goal solve2510 solve2515
theorem solve2508 : AffineWireTree.Solves t2508 goal := N2508.conclusion
theorem solve2507 : AffineWireTree.Solves t2507 goal := AffineWireTree.combine t2507 l2507 goal solve2508 solve2509
theorem solve2506 : AffineWireTree.Solves t2506 goal := N2506.conclusion
theorem solve2505 : AffineWireTree.Solves t2505 goal := N2505.conclusion
theorem solve2504 : AffineWireTree.Solves t2504 goal := AffineWireTree.combine t2504 l2504 goal solve2505 solve2506
theorem solve2503 : AffineWireTree.Solves t2503 goal := N2503.conclusion
theorem solve2502 : AffineWireTree.Solves t2502 goal := AffineWireTree.combine t2502 l2502 goal solve2503 solve2504
theorem solve2501 : AffineWireTree.Solves t2501 goal := AffineWireTree.combine t2501 l2501 goal solve2502 solve2507
theorem solve2500 : AffineWireTree.Solves t2500 goal := N2500.conclusion
theorem solve2499 : AffineWireTree.Solves t2499 goal := N2499.conclusion
theorem solve2498 : AffineWireTree.Solves t2498 goal := N2498.conclusion
theorem solve2497 : AffineWireTree.Solves t2497 goal := AffineWireTree.combine t2497 l2497 goal solve2498 solve2499
theorem solve2496 : AffineWireTree.Solves t2496 goal := N2496.conclusion
theorem solve2495 : AffineWireTree.Solves t2495 goal := AffineWireTree.combine t2495 l2495 goal solve2496 solve2497
theorem solve2494 : AffineWireTree.Solves t2494 goal := AffineWireTree.combine t2494 l2494 goal solve2495 solve2500
theorem solve2493 : AffineWireTree.Solves t2493 goal := AffineWireTree.combine t2493 l2493 goal solve2494 solve2501
theorem solve2492 : AffineWireTree.Solves t2492 goal := AffineWireTree.combine t2492 l2492 goal solve2493 solve2516
theorem solve2491 : AffineWireTree.Solves t2491 goal := AffineWireTree.combine t2491 l2491 goal solve2492 solve2525
theorem solve2490 : AffineWireTree.Solves t2490 goal := N2490.conclusion
theorem solve2489 : AffineWireTree.Solves t2489 goal := AffineWireTree.combine t2489 l2489 goal solve2490 solve2491
theorem solve2488 : AffineWireTree.Solves t2488 goal := AffineWireTree.combine t2488 l2488 goal solve2489 solve2534
theorem solve2487 : AffineWireTree.Solves t2487 goal := AffineWireTree.combine t2487 l2487 goal solve2488 solve2557
theorem solve2486 : AffineWireTree.Solves t2486 goal := N2486.conclusion
theorem solve2485 : AffineWireTree.Solves t2485 goal := N2485.conclusion
theorem solve2484 : AffineWireTree.Solves t2484 goal := N2484.conclusion
theorem solve2483 : AffineWireTree.Solves t2483 goal := AffineWireTree.combine t2483 l2483 goal solve2484 solve2485
theorem solve2482 : AffineWireTree.Solves t2482 goal := N2482.conclusion
theorem solve2481 : AffineWireTree.Solves t2481 goal := N2481.conclusion
theorem solve2480 : AffineWireTree.Solves t2480 goal := AffineWireTree.combine t2480 l2480 goal solve2481 solve2482
theorem solve2479 : AffineWireTree.Solves t2479 goal := N2479.conclusion
theorem solve2478 : AffineWireTree.Solves t2478 goal := AffineWireTree.combine t2478 l2478 goal solve2479 solve2480
theorem solve2477 : AffineWireTree.Solves t2477 goal := N2477.conclusion
theorem solve2476 : AffineWireTree.Solves t2476 goal := AffineWireTree.combine t2476 l2476 goal solve2477 solve2478
theorem solve2475 : AffineWireTree.Solves t2475 goal := AffineWireTree.combine t2475 l2475 goal solve2476 solve2483
theorem solve2474 : AffineWireTree.Solves t2474 goal := AffineWireTree.combine t2474 l2474 goal solve2475 solve2486
theorem solve2473 : AffineWireTree.Solves t2473 goal := N2473.conclusion
theorem solve2472 : AffineWireTree.Solves t2472 goal := N2472.conclusion
theorem solve2471 : AffineWireTree.Solves t2471 goal := AffineWireTree.combine t2471 l2471 goal solve2472 solve2473
theorem solve2470 : AffineWireTree.Solves t2470 goal := N2470.conclusion
theorem solve2469 : AffineWireTree.Solves t2469 goal := AffineWireTree.combine t2469 l2469 goal solve2470 solve2471
theorem solve2468 : AffineWireTree.Solves t2468 goal := N2468.conclusion
theorem solve2467 : AffineWireTree.Solves t2467 goal := AffineWireTree.combine t2467 l2467 goal solve2468 solve2469
theorem solve2466 : AffineWireTree.Solves t2466 goal := N2466.conclusion
theorem solve2465 : AffineWireTree.Solves t2465 goal := N2465.conclusion
theorem solve2464 : AffineWireTree.Solves t2464 goal := N2464.conclusion
theorem solve2463 : AffineWireTree.Solves t2463 goal := AffineWireTree.combine t2463 l2463 goal solve2464 solve2465
theorem solve2462 : AffineWireTree.Solves t2462 goal := N2462.conclusion
theorem solve2461 : AffineWireTree.Solves t2461 goal := AffineWireTree.combine t2461 l2461 goal solve2462 solve2463
theorem solve2460 : AffineWireTree.Solves t2460 goal := AffineWireTree.combine t2460 l2460 goal solve2461 solve2466
theorem solve2459 : AffineWireTree.Solves t2459 goal := AffineWireTree.combine t2459 l2459 goal solve2460 solve2467
theorem solve2458 : AffineWireTree.Solves t2458 goal := N2458.conclusion
theorem solve2457 : AffineWireTree.Solves t2457 goal := AffineWireTree.combine t2457 l2457 goal solve2458 solve2459
theorem solve2456 : AffineWireTree.Solves t2456 goal := N2456.conclusion
theorem solve2455 : AffineWireTree.Solves t2455 goal := N2455.conclusion
theorem solve2454 : AffineWireTree.Solves t2454 goal := N2454.conclusion
theorem solve2453 : AffineWireTree.Solves t2453 goal := AffineWireTree.combine t2453 l2453 goal solve2454 solve2455
theorem solve2452 : AffineWireTree.Solves t2452 goal := N2452.conclusion
theorem solve2451 : AffineWireTree.Solves t2451 goal := AffineWireTree.combine t2451 l2451 goal solve2452 solve2453
theorem solve2450 : AffineWireTree.Solves t2450 goal := N2450.conclusion
theorem solve2449 : AffineWireTree.Solves t2449 goal := AffineWireTree.combine t2449 l2449 goal solve2450 solve2451
theorem solve2448 : AffineWireTree.Solves t2448 goal := AffineWireTree.combine t2448 l2448 goal solve2449 solve2456
theorem solve2447 : AffineWireTree.Solves t2447 goal := AffineWireTree.combine t2447 l2447 goal solve2448 solve2457
theorem solve2446 : AffineWireTree.Solves t2446 goal := N2446.conclusion
theorem solve2445 : AffineWireTree.Solves t2445 goal := AffineWireTree.combine t2445 l2445 goal solve2446 solve2447
theorem solve2444 : AffineWireTree.Solves t2444 goal := AffineWireTree.combine t2444 l2444 goal solve2445 solve2474
theorem solve2443 : AffineWireTree.Solves t2443 goal := AffineWireTree.combine t2443 l2443 goal solve2444 solve2487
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
    have v1746 : Valid t1746 x := by
      refine push_valid 38 t2 ⟨negLinear l2, true⟩ x v2 ?_
      change 0 < evalLinear (negLinear l2) x
      rw [evalLinear_neg, e2]
      exact neg_pos.mpr (hneg 3469 (by decide))
    have e1746 : evalLinear l1746 x = signedMass w 4920 := eval_mask w 4920 l1746 (by decide +kernel)
    have v2172 : Valid t2172 x := by
      refine push_valid 38 t1746 ⟨negLinear l1746, true⟩ x v1746 ?_
      change 0 < evalLinear (negLinear l1746) x
      rw [evalLinear_neg, e1746]
      exact neg_pos.mpr (hneg 4920 (by decide))
    have e2172 : evalLinear l2172 x = signedMass w 3406 := eval_mask w 3406 l2172 (by decide +kernel)
    have v2173 : Valid t2173 x := by
      refine push_valid 38 t2172 ⟨l2172, false⟩ x v2172 ?_
      change 0 ≤ evalLinear l2172 x
      rw [e2172]
      exact hpos 3406 (by decide)
    have e2173 : evalLinear l2173 x = signedMass w 4793 := eval_mask w 4793 l2173 (by decide +kernel)
    have v2441 : Valid t2441 x := by
      refine push_valid 38 t2173 ⟨negLinear l2173, true⟩ x v2173 ?_
      change 0 < evalLinear (negLinear l2173) x
      rw [evalLinear_neg, e2173]
      exact neg_pos.mpr (hneg 4793 (by decide))
    have e2441 : evalLinear l2441 x = signedMass w 4788 := eval_mask w 4788 l2441 (by decide +kernel)
    have v2442 : Valid t2442 x := by
      refine push_valid 38 t2441 ⟨l2441, false⟩ x v2441 ?_
      change 0 ≤ evalLinear l2441 x
      rw [e2441]
      exact hpos 4788 (by decide)
    have e2442 : evalLinear l2442 x = signedMass w 4921 := eval_mask w 4921 l2442 (by decide +kernel)
    have v2443 : Valid t2443 x := by
      refine push_valid 38 t2442 ⟨l2442, false⟩ x v2442 ?_
      change 0 ≤ evalLinear l2442 x
      rw [e2442]
      exact hpos 4921 (by decide)
    exact solve2443 x (fun j => hw.nonneg _) (weights_mass w hw) v2443
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
