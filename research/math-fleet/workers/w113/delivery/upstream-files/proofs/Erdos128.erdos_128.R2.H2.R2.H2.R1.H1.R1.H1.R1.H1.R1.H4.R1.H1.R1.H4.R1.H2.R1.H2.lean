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
def t2568 := AffineClosure.negative t2442 l2442
def l2568 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2569 := AffineClosure.positive t2568 l2568
def l2569 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t2570 := AffineClosure.positive t2569 l2569
def l2570 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t2571 := AffineClosure.positive t2570 l2570
def l2571 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,1,1,1,1,-1]
def t2572 := AffineClosure.positive t2571 l2571
def l2572 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2573 := AffineClosure.positive t2572 l2572
def t2574 := AffineClosure.negative t2572 l2572
def t2575 := AffineClosure.negative t2571 l2571
def l2575 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2576 := AffineClosure.positive t2575 l2575
def t2577 := AffineClosure.negative t2575 l2575
def t2578 := AffineClosure.negative t2570 l2570
def l2578 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,1,1,-1,1,-1]
def t2579 := AffineClosure.positive t2578 l2578
def l2579 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2580 := AffineClosure.positive t2579 l2579
def t2581 := AffineClosure.negative t2579 l2579
def l2581 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t2582 := AffineClosure.positive t2581 l2581
def t2583 := AffineClosure.negative t2581 l2581
def l2583 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t2584 := AffineClosure.positive t2583 l2583
def t2585 := AffineClosure.negative t2583 l2583
def t2586 := AffineClosure.negative t2578 l2578
def l2586 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2587 := AffineClosure.positive t2586 l2586
def t2588 := AffineClosure.negative t2586 l2586
def l2588 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2589 := AffineClosure.positive t2588 l2588
def t2590 := AffineClosure.negative t2588 l2588
def t2591 := AffineClosure.negative t2569 l2569
def l2591 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2592 := AffineClosure.positive t2591 l2591
def l2592 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2593 := AffineClosure.positive t2592 l2592
def t2594 := AffineClosure.negative t2592 l2592
def l2594 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t2595 := AffineClosure.positive t2594 l2594
def t2596 := AffineClosure.negative t2594 l2594
def t2597 := AffineClosure.negative t2591 l2591
def l2597 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t2598 := AffineClosure.positive t2597 l2597
def t2599 := AffineClosure.negative t2597 l2597
def l2599 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2600 := AffineClosure.positive t2599 l2599
def l2600 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t2601 := AffineClosure.positive t2600 l2600
def t2602 := AffineClosure.negative t2600 l2600
def t2603 := AffineClosure.negative t2599 l2599
def t2604 := AffineClosure.negative t2568 l2568
def l2604 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t2605 := AffineClosure.positive t2604 l2604
def l2605 : Linear 13 := ![1,-1,1,-1,1,1,-1,1,-1,-1,-1,-1,1]
def t2606 := AffineClosure.positive t2605 l2605
def l2606 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t2607 := AffineClosure.positive t2606 l2606
def l2607 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2608 := AffineClosure.positive t2607 l2607
def l2608 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2609 := AffineClosure.positive t2608 l2608
def t2610 := AffineClosure.negative t2608 l2608
def t2611 := AffineClosure.negative t2607 l2607
def t2612 := AffineClosure.negative t2606 l2606
def t2613 := AffineClosure.negative t2605 l2605
def t2614 := AffineClosure.negative t2604 l2604
def l2614 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2615 := AffineClosure.positive t2614 l2614
def l2615 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2616 := AffineClosure.positive t2615 l2615
def l2616 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2617 := AffineClosure.positive t2616 l2616
def l2617 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2618 := AffineClosure.positive t2617 l2617
def t2619 := AffineClosure.negative t2617 l2617
def t2620 := AffineClosure.negative t2616 l2616
def t2621 := AffineClosure.negative t2615 l2615
def t2622 := AffineClosure.negative t2614 l2614
def l2622 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t2623 := AffineClosure.positive t2622 l2622
def l2623 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2624 := AffineClosure.positive t2623 l2623
def l2624 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2625 := AffineClosure.positive t2624 l2624
def t2626 := AffineClosure.negative t2624 l2624
def l2626 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t2627 := AffineClosure.positive t2626 l2626
def t2628 := AffineClosure.negative t2626 l2626
def t2629 := AffineClosure.negative t2623 l2623
def l2629 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t2630 := AffineClosure.positive t2629 l2629
def l2630 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t2631 := AffineClosure.positive t2630 l2630
def t2632 := AffineClosure.negative t2630 l2630
def t2633 := AffineClosure.negative t2629 l2629
def t2634 := AffineClosure.negative t2622 l2622
def l2634 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2635 := AffineClosure.positive t2634 l2634
def l2635 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t2636 := AffineClosure.positive t2635 l2635
def t2637 := AffineClosure.negative t2635 l2635
def l2637 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t2638 := AffineClosure.positive t2637 l2637
def t2639 := AffineClosure.negative t2637 l2637
def l2639 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t2640 := AffineClosure.positive t2639 l2639
def t2641 := AffineClosure.negative t2639 l2639
def t2642 := AffineClosure.negative t2634 l2634
def l2642 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,1,-1]
def t2643 := AffineClosure.positive t2642 l2642
def t2644 := AffineClosure.negative t2642 l2642
def l2644 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t2645 := AffineClosure.positive t2644 l2644
def t2646 := AffineClosure.negative t2644 l2644
end W113Vega13.C00

namespace W113Vega13.C00.N2573
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2573
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2573.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x22d4f,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201310203020006]⟩,⟨2,23988,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020537053605350a33053205310a23041d06190a030f15]⟩,⟨2,0x27dc9,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x1f1aa,0x110101020001,[.raw 2 0x35ddffd 27 0x134020196371935193201af2d012804260a2001821a141802de13]⟩,⟨2,0x255c5,0x120101010001,[.raw 2 0x37dddfd 21 0x13402053505330532052d0a230218041604141411]⟩,⟨2,87561,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,15514,0x1001100111201,[.raw 2 0x1f5f57d 10 0x12c0209020006013202]⟩,⟨2,0x2dcd3,0x110110001120,[.raw 2 0x35d7f5f 8 0x13702012d020004]⟩,⟨2,98960,0x1021010101110,[.raw 2 0x1f77757 21 0x53505330532052d0a230218041604141411013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2573.length) := [(7991,0,0),(15953,0,1),(15998,0,2),(16507,0,3),(17904,0,4),(16602,0,5),(16484,0,6),(17352,0,7),(17678,0,8),(17965,0,9),(16457,0,10),(16291,0,11),(15925,0,12),(0x59823c,0,35),(0x137c4b,0,50),(0x1d6060,0,53),(8233,1,1),(16460,1,2),(16602,1,3),(16758,1,4),(16837,1,5),(17099,1,6),(17150,1,7),(17662,1,8),(17394,1,9),(17078,1,10),(16620,1,11),(16241,1,12),(8252,2,2),(16827,2,3),(16499,2,4),(17114,2,5),(17064,2,6),(17180,2,7),(17663,2,8),(17379,2,9),(17150,2,10),(16411,2,11),(16374,2,12),(8879,3,3),(16915,3,4),(17491,3,5),(16023,3,6),(17441,3,7),(16553,3,8),(17840,3,9),(16242,3,10),(0x34820a,3,11),(17566,3,12),(0x28aa9d,3,34),(0x4849b6,3,36),(0x1f597,3,40),(0x77394,3,54),(7766,4,4),(17885,4,5),(17483,4,6),(16531,4,7),(17094,4,8),(16069,4,9),(18044,4,10),(15642,4,11),(16548,4,12),(8347,5,5),(15779,5,6),(17278,5,7),(16064,5,8),(17706,5,9),(15577,5,10),(17196,5,11),(17758,5,12),(8561,6,6),(16616,6,7),(17035,6,8),(16573,6,9),(16701,6,10),(17824,6,11),(16314,6,12),(0x12e416,6,34),(0x6a135,6,52),(8415,7,7),(16183,7,8),(16717,7,9),(16736,7,10),(16851,7,11),(17674,7,12),(8014,8,8),(15712,8,9),(16704,8,10),(18069,8,11),(17279,8,12),(8170,9,9),(16856,9,10),(16702,9,11),(18212,9,12),(0xe791e,9,34),(8073,10,10),(18092,10,11),(16651,10,12),(8162,11,11),(15829,11,12),(0x51ae3,11,22),(0x156945,11,35),(55483,11,44),(0x24506a,11,45),(0xbfe5e,11,51),(8512,12,12),(0x4bc52,12,14),(0x60ad7,12,22),(0x2e78f5,12,35),(17786,13,52),(97789,14,18),(0x19703,14,34),(72730,14,36),(57511,14,48),(54511,14,52),(83382,18,22),(0x43783,18,29),(0xb8106,18,35),(52253,18,43),(0xb5ed4,18,44),(0x39eef,18,47),(0x1a308,18,48),(0x342c4,18,49),(0x66eea,18,50),(0x21a7d,18,53),(0xb46f1,22,50),(23613,22,53),(85380,23,53),(5622,24,40),(0x2218f,29,52),(29162,33,52),(0x6ab30,34,35),(0x102d06,34,44),(0x66b73,34,49),(0x1dfb54,34,54),(0x3273f9,35,36),(0xa3ce7,36,44),(0x398b5,36,47),(0x20d8b5,36,49),(0x205a8c,36,50),(0x3e5cfd,36,51),(0x430f9,36,54),(4953,38,52),(932,39,39),(13159,39,48),(950,39,54),(5138,40,43),(3551,40,44),(32583,40,47),(11161,40,51),(17277,40,54),(0x1f511,43,44),(0x31f6e,43,45),(0x98f20,44,44),(0xb749b,44,45),(0x6aadd,44,54),(0x2372af,44,55),(0x3786d,45,45),(0xb2bf1,45,49),(0x3edb2,45,52),(0x20926,45,54),(0x15f362,47,50),(39617,47,55),(0x44f04,48,50),(61676,48,53),(0xdd69c,48,55),(0x29371,51,52),(0x35051,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(490,![28,21,24,2,31,-25,-14,-14,-40,-21,-27,37,27]),(700,![35,13,8,10,-40,24,16,-14,-12,-32,27,-11,14]),(0x29ff0,![1,-2,2,4,0,-2,-2,0,3,-2,0,1,-1]),(1301,![5,-8,-3,40,0,32,-31,18,-21,29,-20,-26,35])]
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
theorem conclusion : AffineWireTree.Solves t2573 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2573

namespace W113Vega13.C00.N2574
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2574
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2574.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x184e0a8f0ee9129920a,0x110102000110,[.raw 2 0x35dffd7 10 0x1300201370207020306]⟩,⟨2,0x2d2f81e2ed24fce18d2,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201310203020006]⟩,⟨2,0x123ee9f8e51e6659ebe,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x38bd932bcc7c2ea504c,0x120101010001,[.raw 2 0x37dddfd 21 0x13402053505330532052d0a230218041604141411]⟩,⟨2,0x1c23c08a7405158390,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x176371f5bd57658c6c,0x110101020001,[.raw 2 0x35ddffd 32 0x134021e351e335a325a2d192b01280a220c1d461a26180a140c10460301d21b]⟩,⟨2,0x216140625b9e7bc1684,0x110110201110,[.raw 2 0x35d7f57 21 0x5321422021f021e021d021802100a030f11013702]⟩,⟨2,0x6a75e965d78f2cd26,0x110112001110,[.raw 2 0x35d7f57 21 0xa32052f021f021d0218021702100a030f11013702]⟩,⟨2,0x87651f42bc4fa7d0b4,0x2110110001110,[.raw 2 0x35d7f57 8 0x135022404013702]⟩,⟨2,0x8b863342eee95077d2,0x1001010111201,[.raw 2 0x1f7757d 10 0x1310203020006013002]⟩,⟨2,0x9f0f337c4f891683b6,0x1001101210001,[.raw 2 0x1f5ddfd 27 0x143705360530052c0a24021d041702140213191301320222020306]⟩,⟨2,0xb632ce73205d22eae0,0x1021010101110,[.raw 2 0x1f77757 21 0x53505330532052d0a230218041604141411013402]⟩,⟨2,0xdafa5a5077975a368a,0x1001010121110,[.raw 2 0x1f77757 32 0x1e351e335a325a2d192b01280a220c1d461a26180a140c10460301d21b013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2574.length) := [(0x1e6d15ec5cd3f2c2e74,3,40),(0xebaa0d0c8ff5be31f8,3,42),(0x744f4d2ee822d8a2030,11,22),(0xca17f9e83fe3793f3e8,11,26),(0x42c622f839c7e547328,14,34),(0x74e9309bb9de9ddb0a,14,53),(0x24dfa5070cd75db9e00,15,43),(0x152e25f960eee5041a4,16,22),(0x21c63b217ad7ea6b752,16,43),(0x7b5a4273ddea2fea096,16,50),(0x87a341d5cefee4edca2,16,51),(0x559b2194a5356c6a214,16,53),(0x64635262ef1f7ffb80,16,55),(0x11ac303cfde7ebf4ba4,17,43),(0x22ee4a0abaa02181f9c,18,29),(0x81ec5a023b1027a2fc,18,34),(0xe66f7e814e377965ea,18,43),(0x351d0ace4a6114a9ba6,18,44),(0x15b6b2dd95ebfcac49c,18,49),(0x85508cda5c6d30d1524,18,52),(0x1b7a3848498303d7fa6,19,44),(0x4e55fcde3310a2c3ee6,19,50),(0x584b87d9e72ff654020,19,53),(0x3baea1cb5b2a6a4aa14,19,55),(0x9326f499f9b063264c,20,50),(0x2f23d936d397b3a75c2,20,54),(0x122b9c05b4d38d9994,22,31),(0x1434ca4390a726f05dc,22,36),(0x1d4f6f5340e66e0018a,22,54),(0x85d9094b4bb09b1b94,24,34),(0x32d3fd5f209c5536cc,24,40),(0xbddd75f53b9429a6c2,24,48),(0x2fe2756cb96b9419e30,24,52),(0x134807802be5d62d440,25,45),(0x289c2b5af06e03bf07a,25,55),(0x93dd4d10fed9ad70148,26,34),(0x411ffc607241de7a512,26,53),(0x1deaf8eac06642a0,28,39),(0x4e0cbaed47039bd514,28,54),(0x2a5fd4550082abb8ba,29,40),(0x6a197f7f5ddc0012220,29,43),(0xbaa865a86ad7e22a332,29,50),(0x7dd1d1ecd1d709d9fce,29,52),(0x3be9db0a43deca63770,31,35),(0x1ce127ce9de0f44b1c4,31,44),(0x84525b61b51d9b3578a,31,50),(0x5867f195fbd05b7bdee,31,51),(0x110c4b50a9d2d06ac38,31,53),(0x9e55d30bea621128fb0,31,55),(0xbf84322ce7b4e40c5d4,32,36),(0x588fa03ce14053f1de4,33,36),(0x539f3fb6fb276b364c6,33,53),(0xadf73b09883a1dad56,34,39),(0x300194299a9a3f773e,34,40),(0x8bb7b5b8de23b55514,34,42),(0x35f29423733c17370c2,34,54),(0x157206e5bf7b76d38b1c,36,49),(0xbcf69a9417b70584e0c,36,50),(0x1936f9f57d7d284a3a,38,48),(0xcc44c2abca1bf88ea,39,39),(0x78715ecfe37cc976,39,40),(0x309076c81dc88d030c,39,48),(0x2905e163a77f06d714,39,54),(0x48c1b89f4b731b74b3,39,55),(0x2da38896f7c029c90,40,40),(0x31266057368ef52a2,40,54),(0xc758472933c45c728,42,44),(0x41333c1df32f15eec59,43,43),(0x47fa6a35938913db8aa,43,44),(0xb072497a6094ac83d0,44,48),(0x377640b9fe186ee5b,44,50),(0xc31fd35131890594b2,44,54),(0x636c6a2a7fd26205186,46,53),(0x36f344fa00d0b9ceeed,47,50),(0x182d7ac4ed9d05f21dd,47,52),(0x502e3f32bf31a493438,48,54),(0xcba37c04153421104f,51,54),(0x17b80156f3ee3b6d1fb,52,53),(0x1e7080a5cc00c5e3255,53,54)]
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
theorem conclusion : AffineWireTree.Solves t2574 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2574

namespace W113Vega13.C00.N2576
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2576.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2a140,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x25dba,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201310203020006]⟩,⟨2,54185,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x25695,0x110101020001,[.raw 2 0x35ddffd 26 0x134023c3705360535053205313c2d0226021c301a0418018215]⟩,⟨2,97926,0x120101010001,[.raw 2 0x37dddfd 19 0x134020536053505320531021c04160414140f]⟩,⟨2,75078,0x1021010101110,[.raw 2 0x1f77757 19 0x536053505320531021c04160414140f013402]⟩,⟨2,19341,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,90819,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x2c6ec,0x110110001120,[.raw 2 0x35d7f5f 8 0x13702012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2576.length) := [(16527,0,0),(33849,0,1),(34213,0,2),(32925,0,3),(35967,0,4),(32650,0,5),(32671,0,6),(33353,0,7),(33450,0,8),(34321,0,9),(32316,0,10),(34163,0,11),(34546,0,12),(0xc5f8b,0,34),(0x1cb091,0,35),(0x1060f3,0,50),(0x17c0fa,0,53),(16983,1,1),(34229,1,2),(33613,1,3),(34500,1,4),(33203,1,5),(33271,1,6),(33411,1,7),(33493,1,8),(33892,1,9),(33241,1,10),(34256,1,11),(34068,1,12),(17308,2,2),(33831,2,3),(34812,2,4),(32753,2,5),(33047,2,6),(33066,2,7),(33075,2,8),(33900,2,9),(32922,2,10),(34866,2,11),(34248,2,12),(16964,3,3),(34205,3,4),(32542,3,5),(33673,3,6),(34315,3,7),(34223,3,8),(34574,3,9),(33560,3,10),(34319,3,11),(33625,3,12),(0x41ebfb,3,34),(0x38d5ac,3,36),(87474,3,40),(0x73cef,3,54),(17030,4,4),(33896,4,5),(33086,4,6),(32392,4,7),(32150,4,8),(33072,4,9),(33227,4,10),(34805,4,11),(34521,4,12),(17349,5,5),(34057,5,6),(34355,5,7),(34628,5,8),(33668,5,9),(34068,5,10),(32098,5,11),(33491,5,12),(17169,6,6),(34687,6,7),(34744,6,8),(34110,6,9),(34406,6,10),(32995,6,11),(33264,6,12),(0x6cc84,6,34),(17277,7,7),(34509,7,8),(33732,7,9),(34782,7,10),(33150,7,11),(33026,7,12),(17241,8,8),(33646,8,9),(34880,8,10),(33109,8,11),(33088,8,12),(16821,9,9),(34131,9,10),(34294,9,11),(33501,9,12),(0x1ce5fb,9,34),(30222,9,40),(17164,10,10),(32835,10,11),(33239,10,12),(17764,11,11),(34263,11,12),(0x11197e,11,22),(0x145ed8,11,47),(0x8f7cc,11,48),(27296,11,51),(17055,12,12),(0x3432db,12,35),(0xce40b,12,44),(0x28ee6,13,52),(72331,14,14),(51211,14,22),(0x286ec,14,34),(3500,14,42),(0x9ec6b,14,54),(99757,17,52),(25430,18,22),(96257,18,29),(0xaf9b7,18,35),(0x4e176,18,43),(0x35905,18,45),(40899,18,48),(0x8a381,18,49),(36613,18,50),(0x6577a,18,52),(0x61129,18,53),(14337,22,40),(0x888e9,22,50),(0x1940d,23,53),(509,24,39),(4652,24,40),(0x2737e,24,44),(2973,27,39),(0x3119f,27,48),(0x78b0a,29,35),(97583,29,43),(4299,29,50),(44640,29,52),(0x18e1c,34,44),(0x2ccfbe,34,49),(0x55ba60,35,36),(0x4188e,36,43),(90389,36,44),(0x9caa7,36,49),(0xdcf32,36,50),(0x413d3b,36,51),(9257,37,48),(50957,39,48),(18271,39,52),(46126,40,47),(367,42,48),(0x4f27e,43,48),(0xaba2c,43,54),(0x45988,44,44),(0x47d25,44,45),(0x25758a,44,55),(0x7431a,45,45),(0x4dee4,47,55),(0x758a7,48,50),(0x62c31,48,52),(1277,48,55),(0x4cf27,49,54),(41739,50,55),(0x20005,51,52),(0xdd80f,52,52),(0x2ab9f,52,53),(0x3b873,52,54),(0x2aa18,53,54),(9578,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(373,![30,18,33,2,38,-30,-29,-32,-33,0,-32,40,22]),(1535,![40,9,6,23,-34,21,11,-12,-16,-19,17,8,-4]),(1188,![0,1,-1,-3,-1,0,1,-2,-1,4,2,1,1]),(628,![12,1,-7,-40,18,39,-10,-19,-12,-23,-8,-36,13]),(720,![27,-25,19,-12,-10,-4,-40,11,20,18,20,-6,4])]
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
theorem conclusion : AffineWireTree.Solves t2576 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2576

namespace W113Vega13.C00.N2577
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2577
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2577.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xffcf1ecc1e5ba1f06e2,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x290ad6c5c5d6ee7fd6da,0x110102000110,[.raw 2 0x35dffd7 10 0x1300201370207020306]⟩,⟨2,0x3f3abaa765a53313915a,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201310203020006]⟩,⟨2,0x194b267f26e16898160e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xb88384b16efcf12790a,0x1001010111201,[.raw 2 0x1f7757d 10 0x1310203020006013002]⟩,⟨2,0x1d2156d8d41f0cffc2f2,0x110101020001,[.raw 2 0x35ddffd 19 0x13402053605350531021e021d041a02180f0f]⟩,⟨2,0x1ad140f8d1f677be8272,0x110110201110,[.raw 2 0x35d7f57 35 0x64364b3501c832642b0428012707842201961f321e461d461828141e1004d81b013702]⟩,⟨2,0x2fd46ca1ed4961c66d8,0x110112001110,[.raw 2 0x35d7f57 36 0x1fa367d3503c23201c82f08280527022602de1f321e01961d01e618321009b019013702]⟩,⟨2,0x20e2d78dac20659625d6,0x2110110001110,[.raw 2 0x35d7f57 8 0x135022404013702]⟩,⟨2,0x27b5bff4d5034c17cd5a,0x120101010001,[.raw 2 0x37dddfd 19 0x134020536053505320531021c04160414140f]⟩,⟨2,0x793a81294a9e650d5a,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x156989281a5fc5a6d5f0,0x1001102110001,[.raw 2 0x1f5f5fd 21 0xa370a24011d011b0118011401120a0f0132020304]⟩,⟨2,0x1ce46cc03ed49a0fabe6,0x1021010101110,[.raw 2 0x1f77757 19 0x536053505320531021c04160414140f013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2577.length) := [(0x2acc5bece6af4d11fe9a,3,40),(0x163decdc2ff6ef4f690a,9,39),(0x9cb581ba6ce73470a870,11,22),(0x7724e99b96434de873b0,11,26),(0x40145481fa9b07d98a6a,11,54),(0x12f4eb81c39086ee69f8,13,54),(0x3d3ffb423f83da661950,14,34),(0x12e7418828de5255cab8,14,53),(0x3215f0dab7d156bc1036,14,54),(0x237c0c35288982a958c0,15,43),(0x2b1477cbb87063a92c84,15,53),(0xa048258a92ba9fa4300,16,22),(0x25363b9fbaead3973984,16,43),(0x52bcd1f936eaf3859ffe,16,50),(0x4aa2e3c060c0ae245a20,16,51),(0x81aa279ee202787f9078,16,52),(0x3cda295554a92b964a7e,16,53),(0x189367aa99451252809c,17,43),(0x1216ef37b7eb6a0e4d38,18,43),(0x3d97057d34511be85196,18,50),(0x21b1a10bdecd91146a3c,18,51),(0x6045c48676c89d65f0a4,18,52),(0x767502dfe0d74a162bc,18,54),(0x56db5b3c360845531acc,19,43),(0x1f8a9aa19d6c36580a40,19,50),(0x69b1281d973c46c1d494,19,53),(0x69c994f2dc67eaed8d5e,19,55),(0x39307c2be7d77a57672,20,40),(0x332af14150c5277b9468,20,43),(0x3718641370bd7a18eaf6,20,52),(0x1df996df05ab97857ffc,22,31),(0x491108734ee5f9427670,22,36),(0x46b62b83ff2a581c7d6,22,42),(0x1b56674060c8ac89805c,22,53),(0x98ac5897cb4fd56509c,24,24),(0x2c49129f6868bf987a6,24,39),(0x2e0cf3bbe57cd946976,24,40),(0x5790a4d8bb0dc732d192,24,52),(0xd30522790604f859cfa,24,55),(0x516134838fa281613c4e,25,54),(0x35533ada8ec753be52b6,25,55),(0x1188b1d557073e313b490,26,34),(0x9df92f150fb7e9130808,26,53),(0x279125e29eb2b89c458,26,54),(0x4291c1773a0b895b3908,27,34),(0x17717831edc735ba83e0,28,34),(0x8fff3a20385afc548c,28,39),(0x3794ba86348b1fad534,29,40),(0x6dd5deb6541234ad63d0,29,43),(0x420e7ae16b16c408cd32,29,49),(0xd1926bb16214aacace8c,29,50),(0xcd7d961c9ec96bc330e4,29,52),(0x42def9ad1e77921dc784,29,55),(0x313761cba0d3d0e41616,31,44),(0x524288a2cd5bc27dc34,31,48),(0xbeec6d377200fb6ca160,31,50),(0x103ca2f8f22e06fde29fc,31,52),(0x27c240b2bbdf6d06efa6,31,54),(0x1613efc38c92f06f73d14,32,36),(0x2d0be3754ca9d61525c6,33,43),(0x1731aa41fefa860cd780,33,52),(0x9357c8207b6927af9ab2,33,53),(0xe57f8d436f56174c870,34,38),(0xbe4a1fc263eca205ff4,34,39),(0x27be0483c9c80602de,34,41),(0x366211ad1d5fed2b306,34,42),(0x1e80b8ee75ccefab6982e,36,49),(0xd5caecdf632dfa63e536,36,50),(0xbd6b69d084977de4dca,36,54),(0x1c9702d05a0db4f524962,36,55),(0xa0cb61e57fb63843f4,39,39),(0xd805339bd9ceb521254,39,48),(0x783f1109dfa32a67ba4,39,50),(0x3a767a84ec62ea2ea1,40,40),(0xa1f8b8a3f5dd1d720dc,42,53),(0xc43dffb9e50be27f069f,43,44),(0x69114e1c5e85fe38d8d1,47,52),(0xbc3cb4386847475ac21,51,51),(0x5c67d864214325af6c72,52,53)]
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
theorem conclusion : AffineWireTree.Solves t2577 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2577

namespace W113Vega13.C00.N2580
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2580
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2580.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x672fa95a6ed464ec,0x120101010001,[.raw 2 0x37dddfd 19 0x1340205370532052d0218061602100a090f0f]⟩,⟨2,0x14a1a52c1059867c,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c020f370f36283201280a230a22101d0e1a02190616040d3717]⟩,⟨2,0x38d4041916100680,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x36dff55f66ecef00,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201310203020006]⟩,⟨2,0x164ad3b612b6adbc,0x1001102111001,[.raw 2 0x1f5f57d 12 0x135020c0209020308013202]⟩,⟨2,0x3c3cb16cfb3858ac,0x1101210001,[.raw 2 0x3f5ddfd 14 0x13502090401320222020c020308]⟩,⟨2,0x20d56ab3d231902c,0x110101020011,[.raw 2 0x35ddff5 10 0x1340201040131020304]⟩,⟨2,0xcba7b480838bb4c,0x110012001110,[.raw 2 0x35f7f57 12 0x1320203040135020c020906]⟩,⟨2,0x15e142b08ed718c4,0x110010201110,[.raw 2 0x35f7f57 14 0x13202220203060135020c020906]⟩,⟨2,0xa3997fc40fa80d0,0x1110010201110,[.raw 2 0x15f7f57 14 0x1320222020c0203080135020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2580.length) := [(0xa6f4ba365777b328,0,43),(0x158656f42f946375b8,3,11),(0x10d61a5f960b2e7a0,3,12),(0x380e5031cba829694,3,44),(0x2f3f1d4ea18f2ebc,3,45),(0x5b9040846c3d064,3,48),(0x1fff85d389f93c11c,3,52),(0x881fe59e72f53874,3,53),(0x26fb6389b250b78ec,3,54),(0x3da0763503147c2cc,11,11),(0x7fbee2da78624a7b4,11,12),(0x2f06b56b9ab93fe8,11,14),(0x19126fbb3d089d828,11,22),(0x49a9784887453040,11,26),(0x299f359a329d92af0,11,29),(0x663fefda89c90820,12,26),(0x15bc840297e840e6a,12,43),(0x11597f8d94e39de6e,12,44),(0x38d8e398ca7bb8,13,29),(0x29e5e74bce54c028,14,18),(0x2f3151096e3e1038,14,34),(0xaf63f81c3202bac,14,55),(0x3bdd360f6fe28dd0,16,34),(0x19de7ca280826c74,16,55),(0xaf153c6118fdb20,18,22),(0x3ef1764adba3d90,18,26),(0x7f08cebede0b6410,18,45),(0xc7b49583350e16c0,18,49),(0x87adfdb40c4ac9e8,18,50),(0xd47854d537cd9bb0,18,53),(0x12084a5686a053f57,18,55),(0xa0dd792b2b613b0,20,39),(0x7fcc1ac5620b7f0,20,45),(0x1530fe662979aa80,20,50),(0xa6d24403f5382b68,20,53),(0x85c46137af468cdb,20,55),(0x37761c67dbda61c,22,45),(0x5d3840f368f19b4,24,54),(0x97a61c2dd9a8415f,24,55),(0x5f4e6e0180df4890,25,29),(0xd856c4df11ae04b8,25,36),(0xa17435d61005410,26,36),(0x1f82abdcbbf9ea3,27,55),(0x8f8c10563d2dd718,29,35),(0x4a3a357415def9c,29,43),(0x7eb7e5915c2d9380,29,44),(0x8bd98c4a32aa8e8,29,49),(0x59d11ac6294d4fc4,29,50),(0xa6a7f846820e94c0,29,52),(0xdf4236eb19c7e207,29,55),(0xe8af2c12986d474,31,45),(0x9cba0675f20cf1a0,31,55),(0x1541a132a67ca1db8,34,36),(0xf27e963c842b8f04,34,43),(0x2b0b5aa30645984ac,34,44),(0x36cf3d88cfa0da5c,34,52),(0xe7f03a0461fe2a68,35,36),(0x27b4796f920d165a8,36,43),(0x6bf0a7bb61c6c7f0,36,44),(0x52f7a91c5e2bbe5c,36,45),(0x270230bf1d215eab8,36,49),(0x6dcacacc36b5c25a4,36,50),(0x52d4405c9904779e6,36,55),(0x2f013f7fe5aa802,39,48),(0xbfe2f92089da28,40,48),(0x1ca4190a692ae8ef,43,43),(0x46e5c9aa17fec47a,43,54),(0xf188f1269ceff6f3,44,44),(0x129aeb316afe3ef2a,44,54),(0x1177bcf4e8b43fc,45,54),(0xd549df8c7b100e80,47,53),(0x1d78ab1c6e5bf50ba,48,50),(0x1460944ee5c469e9a,49,54),(0xc0a5f6d47a96f198,50,54),(0x1b84ac14e53b0e2f0,53,54),(0x13d4a6237c0191e4,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x464965e25c2b00,![38,-1,12,3,-6,-5,26,-40,-11,-10,-1,-20,-4]),(0x4bd309b16bf35b98,![4,0,-2,1,0,-1,2,0,1,-2,0,-3,1]),(0x1c6714b3e51212c8,![1,3,0,3,-4,1,-2,4,-2,-1,3,1,0])]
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
theorem conclusion : AffineWireTree.Solves t2580 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2580

namespace W113Vega13.C00.N2582
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2582
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2582.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x342e0,0x110101020001,[.raw 2 0x35ddffd 21 0x134020532052d052b041a02180214020d0a030f11]⟩,⟨2,20944,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,55045,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c02053605330a3205310a22041d02190216020d14030f15]⟩,⟨2,0x25f15,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,97664,0x110101021001,[.raw 2 0x35ddf7d 29 0x13302053805370f320f310a2d052c0a22061d061a0219041802102319]⟩,⟨2,0x20489,0x110101000210,[.raw 2 0x35ddff7 12 0x13002013701330131020308]⟩,⟨2,0x1a861,0x1101210001,[.raw 2 0x3f5ddfd 10 0x1350209040138022304]⟩,⟨2,26010,0x1110010200110,[.raw 2 0x15f7fd7 14 0x1320222020c0601350209020306]⟩,⟨2,73149,0x1110010201110,[.raw 2 0x15f7f57 10 0x1380223040135020904]⟩,⟨2,3177,0x1001010100112,[.raw 2 0x1f777d7 6 0x13702013302]⟩,⟨2,0x19f26,0x1110210001110,[.raw 2 0x15f7f57 8 0x138020135020904]⟩,⟨2,7719,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2582.length) := [(6410,0,0),(13749,0,1),(13897,0,2),(14138,0,3),(15173,0,4),(14131,0,5),(13579,0,6),(14333,0,7),(15048,0,8),(13861,0,9),(13339,0,10),(13860,0,11),(13941,0,12),(7466,1,1),(14937,1,2),(14100,1,3),(12927,1,4),(13941,1,5),(13870,1,6),(15091,1,7),(13566,1,8),(13721,1,9),(14490,1,10),(13605,1,11),(14471,1,12),(7191,2,2),(14091,2,3),(13249,2,4),(13429,2,5),(14004,2,6),(16190,2,7),(13384,2,8),(13829,2,9),(14447,2,10),(13451,2,11),(14281,2,12),(7015,3,3),(14155,3,4),(14070,3,5),(14058,3,6),(14043,3,7),(14032,3,8),(14065,3,9),(14077,3,10),(14076,3,11),(0x9dee7,3,12),(0x89be1,3,19),(0x181939,3,37),(0x27fb82,3,43),(0x43a404,3,44),(0x4d075,3,45),(0x35ae4,3,49),(0x5113b3,3,56),(7512,4,4),(14563,4,5),(14663,4,6),(11775,4,7),(14629,4,8),(14756,4,9),(13929,4,10),(15065,4,11),(13576,4,12),(6854,5,5),(14269,5,6),(14783,5,7),(14104,5,8),(14260,5,9),(13973,5,10),(14117,5,11),(13850,5,12),(6936,6,6),(13550,6,7),(14658,6,8),(13974,6,9),(13752,6,10),(14175,6,11),(13976,6,12),(6872,7,7),(12864,7,8),(13417,7,9),(14847,7,10),(13427,7,11),(15289,7,12),(7079,8,8),(14587,8,9),(14092,8,10),(14786,8,11),(13567,8,12),(7060,9,9),(13785,9,10),(14269,9,11),(13946,9,12),(0x20a964,9,43),(6975,10,10),(13729,10,11),(14251,10,12),(7230,11,11),(13645,11,12),(0xca234,11,22),(7181,12,12),(0x3a477,14,34),(13900,18,22),(55373,18,24),(48022,18,29),(7241,18,44),(0x24170,18,45),(0x2f8ad,18,49),(0x9441d,18,50),(7220,20,40),(954,20,43),(14592,22,34),(885,22,40),(0x38898,22,53),(7757,24,39),(69793,24,43),(27755,24,45),(0x4760a,24,53),(12770,29,39),(16687,29,40),(0x1e93b,29,43),(0x6cc3a,29,50),(1224,31,40),(42354,34,40),(0x1cc81a,34,43),(0x1c782d,34,50),(0xb7566,34,51),(0x83670,34,52),(0x21e938,34,56),(18781,39,44),(6279,39,45),(41460,39,50),(14573,39,51),(19905,39,53),(6270,39,54),(37815,40,47),(33686,40,52),(16136,40,53),(0x8a519,43,45),(0x1a0f7,43,53),(25821,43,54),(0xb9d14,43,55),(32685,44,45),(0xda75f,44,53),(0x16e25b,44,54),(16782,44,55),(0x76f7a,44,56),(0x9346a,45,45),(0x321df,45,47),(0x8ca40,45,54),(0xf5878,45,55),(0x1069cd,45,56),(0x18491c,47,50),(0x1c1cef,47,52),(0x340f2,48,50),(0x51fac,49,54),(0xe63ab,49,56),(0x2134d8,50,53),(0x4bb37,50,54),(0xd9312,50,55),(0x2fe4e2,50,56),(0x424d6,51,52),(0xfdf33,52,53),(0x21ef0,53,53),(0xab46b,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(61730,![3,4,0,0,4,-2,-2,-1,-3,-2,-3,3,4]),(1136,![25,1,18,0,-25,15,5,-40,-13,2,13,8,8]),(36491,![0,0,2,0,0,-1,3,-1,0,1,-4,-2,0]),(1813,![10,-25,-30,0,39,2,11,-40,24,13,-11,22,-20]),(2451,![40,0,-29,0,-10,-21,29,29,-27,21,15,12,-12])]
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
theorem conclusion : AffineWireTree.Solves t2582 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2582

namespace W113Vega13.C00.N2584
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2584.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2bbbb7e1afb61ea21cdc9b8f3a400,0x110101020001,[.raw 2 0x35ddffd 21 0x134020532052d052b041a02180214020d0a030f11]⟩,⟨2,0x136aba6d9a19d847d0da0e28ef0aa,0x110101021001,[.raw 2 0x35ddf7d 8 0x133020131020104]⟩,⟨2,0x526e54c2bef34db10a725b08d99e,0x110101000211,[.raw 2 0x35ddff5 25 0x5390f370f341430052c041f021d021602121e130131020304]⟩,⟨2,0x21f0841443855e3c7f5433244f356,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0xf2d645d14f1a347a491adfc6544e,0x1101210001,[.raw 2 0x3f5ddfd 25 0x5380535011d011b0118011401120a0f01320222020c020308]⟩,⟨2,0x16a3fc5e32c27e4e9e20db257b44e,0x110110201110,[.raw 2 0x35d7f57 23 0x5321422021f021e021d021802100a030f110138020c04]⟩,⟨2,0x94051a94f16b6e83b16a5c99f29a,0x1010110201110,[.raw 2 0x1dd7f57 23 0x5330532052c0a2402190216041402100f110138020b04]⟩,⟨2,0x148032837fb9de66eda4d449c08a4,0x111011000211,[.raw 2 0x3575ff5 29 0x53905380a361932052b021d041c061b041a0616080e0a093219012c02]⟩,⟨2,0x7e602321a8fa39476d702bb881c0,0x1110010201110,[.raw 2 0x15f7f57 25 0x1320222020c02030805380535011d011b0118011401120a0f]⟩,⟨2,0x22c6421e7917201fd182e51588c8,0x110112001110,[.raw 2 0x35d7f57 23 0xa32052f021f021d0218021702100a030f110138020c04]⟩,⟨2,0x7da1aef0170fc6a96d259fa7f1e8,0x1110112000110,[.raw 2 0x15d7fd7 29 0x323232304b2c012a042701fa240a1f14181e0e320d01c8150138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2584.length) := [(0x54d61cd4b208711e323df6c571a4c,3,13),(0x892d7677cc86b18b4783b09a19780,3,15),(0x57dbc5e77de981fcf7bcdfd33b1a8,3,24),(0x531909c46d86c7f687faf93140070,3,25),(0x6af30b90d18e029c153994485dc4,3,41),(0x81b2a6299da0e4dbfac7be1f76f40,11,22),(0x1acbe306d513ed62d60357500d5cca,12,50),(0xd52c72ce79301f835f93cd9c9730,13,54),(0x503b4fa5d825f24cba4338b481cd8,14,34),(0x24a9a707e358849f513cb99be99e8,14,57),(0xb797265408f073c7e3b4d6820d08,16,16),(0x12098fac0885f6689bcef63cfa28,16,22),(0x607a7e53b7c8b619b862242055080,16,34),(0x10307b679bd26e155dc9de6862682,16,44),(0x321d7ddb31edddfede4de6ff43f46,16,47),(0x48b6084cdc8d1e9a43ca4d3396410,16,51),(0x7f49affd47c11c18a848c69b1278,16,52),(0x37b5b0b18d8b750ab396861609654,16,57),(0x12223d807c029b9a944428a0fd168,18,43),(0x18047ae4e42b4b5bcbee7b9bf14c4,18,44),(0x22d91c3f9e134d3ecd28a2b5c8fa4,18,49),(0x8bf23eea946b58c27f1827676e9e,18,50),(0xc3001c232e7c5ecbabf58737ff72,18,51),(0x2427f6f8ea50627399d765f8b21d0,18,52),(0x3d95037a82f005716d759b59dc9c6,18,56),(0x1c7d2b2bdb83974f272428f8550a8,18,57),(0x27994338c36423bf622e40b205f58,20,34),(0x4372e066f5f2acb33f2c3de77090,20,43),(0xc6c238902e3041831a73a18e9604,20,45),(0x143c7de603cc1c360478ce5072548,20,50),(0x1b9a1c4d930d85643f53253e84ba8,22,36),(0x4d1e96c8053ffd429078146250f7c,22,54),(0x1dfab6cb4bec0adbf33b658bec30,24,39),(0x36248885258ac3648814caf2af4c,29,31),(0x215700ef68b596ef5c0aea61a,29,39),(0x506cc60e0b10f62aa26f35298c70,29,40),(0xbc0dcecc37606e6cca688ab2a44,29,42),(0x42f8dea53a79af95698737138f86,29,43),(0x3f69fd9c807b55439e2b5d0504a0c,29,44),(0x5e4322c16b7a902cd4a9824242502,29,48),(0x4ee565b0ec006def52cfa102718a4,29,50),(0xf61190da191d2d20eec64c95de56,29,53),(0x483851aaf9c4f900bfbc2b4dd299a,29,57),(0x3037c8466b86de5bdf88b869f95a6,31,52),(0xcdf4613fae4f0e461aaf85803cca,31,57),(0x3dbf13c2a764edcad38d608044730,34,44),(0xc41466457d82a1d174ff5d9e1af5a,36,44),(0x4e723745f3653814272aa84eaabc4,36,45),(0x1fa02463e5c11edeeb9125460fbdf4,36,49),(0x256ad4c4893dd846114fc81f908f06,36,50),(0x2e418d8aeb5ea43d26e88a64761ae,36,57),(0x3019b779bba85a1e46c995605caa,39,44),(0x5cf298376b3283ec904dce09518,39,48),(0x483cbbeee53fb03689320c44347,39,52),(0x3a30c8d043f4c1ba3a4bbafd883f,40,47),(0xe8e948181306d54e9b92bf368f4a,40,48),(0x3e3659878304ac11ff64625cf814d,43,44),(0x60b7c382a390262f114cea7791b75,43,47),(0x15535485553f9067f7090a8d75cad,45,47),(0x95ec40f17b0dc3d39fee205aaec12,45,54),(0x9ac8e38cedd1b4e30c5b2907d6b9b,45,55),(0x18b4ec446c213b985db62b3c5eb8cc,47,50),(0x5b31a7653d06b1ebac7084ede28b5,47,52),(0x3c8fd8bebb4faba6671120a25563,47,53),(0x602c5fc1a68425472a482650b2ae7,49,54),(0x1a966be7073449d0d1a26af79b679,49,55),(0x19a986cf017ee3d632868118587fbe,50,55),(0x783b82e033a3db25169865a9078fd,54,56),(0x798f71dfd36bc05b10f505d70085,54,57),(0x2c092499ca5bdbe31958752e88543,55,56),(0x535d21b36a5efd96d5a8424fdf037,55,57),(0x31b95e6853bf03f5be273b606682a,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x115f49e8d819684255b86a977a374,![2,-3,-2,0,-1,-1,1,3,0,-2,4,-1,0]),(0x767966c6c50e13c391c2299a640c,![1,-1,1,0,-2,-1,3,2,-4,4,-2,3,2]),(0x4b67a1a198d8693f55174faa3090,![4,0,-2,0,-3,0,3,0,-2,0,2,-2,1]),(0x4623f968d6cbb42b0a5fb2189c4,![40,-2,-17,0,-27,1,27,-5,-16,3,22,-16,9]),(0x1fe22b07b1910052deaf794d2cff0,![1,0,1,0,0,1,-1,1,-3,0,-2,-1,4]),(0x1068eebabe25bd7bba04ee4262dc0,![1,2,-1,0,1,0,-3,2,-1,-1,1,4,1]),(0x45a03d224376b4aba6efbe25e7c,![25,-30,-9,0,-17,-3,12,16,1,-28,39,5,-40]),(0x254a05c1d27a549318de885400c,![0,35,34,0,-40,5,-13,13,-26,-1,14,-19,-4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2584 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2584

namespace W113Vega13.C00.N2585
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2585
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2585.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5f7aa36a6f8,0x110101020001,[.raw 2 0x35ddffd 21 0x134020532052d052b041a02180214020d0a030f11]⟩,⟨2,0x56cbc7c1428,0x110101021001,[.raw 2 0x35ddf7d 21 0x13302053905320a310530052d021d061a02101411]⟩,⟨2,0x664ec5cb2a8,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x1390138012f020c08012e020304]⟩,⟨2,0x6243c0fa3c8,0x1102110000,[.raw 2 0x3f5f5ff 14 0x1390138012f06012e020c020306]⟩,⟨2,0x689fbcc4a30,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x4875d87af30,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c02053805360f32052b021f021d021c021b021a0416060e0a091e19]⟩,⟨2,0x2e9873ae300,0x1101210001,[.raw 2 0x3f5ddfd 25 0x5380535011d011b0118011401120a0f01320222020c020308]⟩,⟨2,0x185fdcd8460,0x110101000211,[.raw 2 0x35ddff5 12 0x1370134012f060131020304]⟩,⟨2,0x4926c7d4f30,0x110101020011,[.raw 2 0x35ddff5 10 0x1340201040131020304]⟩,⟨2,0x5cdef0fa7e0,0x110102001110,[.raw 2 0x35dff57 10 0x12f020138020c020706]⟩,⟨2,0x3e689cbc0a0,0x1001210100110,[.raw 2 0x1f777d7 10 0x1390137012f06013302]⟩,⟨2,0xa2896e11b8,0x111011000211,[.raw 2 0x3575ff5 29 0x53805360f32052b021f021d021c021b021a0416060e0a091e19012c02]⟩,⟨2,0x3dc99a5cac0,0x110110201110,[.raw 2 0x35d7f57 33 0x1e395532372b012801e622221f161e161d0a1a16141610780301e1190138020c04]⟩,⟨2,0xb529362778,0x1110012000111,[.raw 2 0x15f7fd5 14 0x12e020c0401390138012f020308]⟩,⟨2,0x88896833e8,0x1110010201111,[.raw 2 0x15f7f55 16 0x12e0222020c02030801390138012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2585.length) := [(0x206cd82e9018,1,44),(0x1aa0e4174900,3,13),(0x1a2e7f4dbe40,3,17),(0x182aa0324640,3,18),(0x85f149d76368,3,43),(0x533ed6e5958,3,50),(0xfe12bba150,9,39),(0x1342fa842bd20,11,12),(0x2227fbdf8eb0,11,13),(0x30e77214dae0,11,29),(0x69ca520ea610,11,44),(0xe4db763d3ec0,12,12),(0x8e56ef402c0,16,29),(0x192d18158fe8,16,43),(0x486a5692fa0,18,22),(0x176cdff25720,18,49),(0x126b17bdeea0,18,50),(0x297a6040bc68,18,56),(0x636cbaebc14,18,57),(0x84145cfdd0,20,40),(0x1f661dc5290,20,56),(0x1689ff6e2b80,22,34),(0xe2ea193bce0,22,36),(0x11e30af55cb8,22,48),(0x1c5c83b8ea10,22,52),(0x2faaaf80190,22,53),(0x846238c91fc,23,57),(0x3455b1ccef8,24,43),(0xc44a31858b4,25,57),(0x2061c2a5b740,27,34),(0x10cba9c697d0,29,36),(0x1bc103541ac0,29,43),(0x1fccafca9400,29,45),(0xb2a71ecdd98,29,50),(0x78832f1baa,30,57),(0x9040c7a3d20,31,52),(0xa35fe2ea570,32,57),(0x742a1ecd20,34,34),(0x30ab979de90,34,39),(0x53427360e38,34,40),(0x4aeb9a7f78,34,42),(0x64544fbd46f8,36,44),(0x933fa016d2a8,36,50),(0x1f5b8f61b048,36,56),(0xc97d65fbd4,39,47),(0x6ac3165034,39,51),(0x84b816390b,39,57),(0x1dd1d3d4cc0,40,47),(0x3eea3174130,40,48),(0x282a5b5d928,40,51),(0x33b7dc0b397,40,57),(0x1c4989d169a8,43,43),(0x3335fdcbed6c,43,44),(0x2740c1b7e2a0,43,55),(0x1532804ad252,43,57),(0x49dd4bb3070,44,44),(0x1d0b3713162c,44,45),(0x4d306241c370,44,47),(0x2f04fc631ac,44,54),(0x7abf4eef0f0,44,55),(0x4fd9e024196d,44,57),(0x3d705cc9a798,45,55),(0x2071ecf258e5,45,57),(0x357fa9272a78,47,47),(0xaac725a3e3cc,47,50),(0x6605395b62c0,47,52),(0x34972bc51ba0,48,56),(0x2609ac4a2924,50,54),(0x7964db591960,50,55),(0x62985aa47973,50,57),(0x2203a892b850,51,52),(0x20f28a0e7610,52,52),(0x3515e2f8bb28,52,53),(0x2225a23cbb8c,52,56),(0x21c4d8d8f1f8,53,57),(0xda8b6820395,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2585 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2585

namespace W113Vega13.C00.N2587
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2587
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2587.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1a63153116b73b88,0x110101020001,[.raw 2 0x35ddffd 21 0x134020532052d052b041a02180214020d0a030f11]⟩,⟨2,0x6a8e1128261a872c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xc84ed787839cfe4c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x1b830cb63b2c81eba,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201310203020006]⟩,⟨2,0x9dcd7ff5d5aaae3a,0x1020010101110,[.raw 2 0x1ff7757 10 0x1360207040134020904]⟩,⟨2,0x14e301e3244eae5e,0x1101210001,[.raw 2 0x3f5ddfd 32 0x1350209044b3732364b32192d322b0328022732233222141a1e100a0d01c819]⟩,⟨2,0x85236c23848c012c,0x1110010201110,[.raw 2 0x15f7f57 32 0x4b3732364b32192d322b0328022732233222141a1e100a0d01c8190135020904]⟩,⟨2,0xf9d9be7343f2717c,0x110101020011,[.raw 2 0x35ddff5 29 0x53705360a3405330532052b142402210a1d0619021023170131020304]⟩,⟨2,0xce17e6595ada53e8,0x121101010001,[.raw 2 0x375ddfd 10 0x1340209040136020704]⟩,⟨2,0x8db222d6a0f594f0,0x1001101210001,[.raw 2 0x1f5ddfd 14 0x135020c02090601320222020306]⟩,⟨2,0x28d8e660541a0428,0x1010010201110,[.raw 2 0x1df7f57 12 0x1360207040135020b020906]⟩,⟨2,0x7b4a5fd3be2d10a2,0x1110010001112,[.raw 2 0x15f7f57 8 0x137020135020904]⟩,⟨2,0x28cd9732a132ae24,0x1001010121110,[.raw 2 0x1f77757 21 0x532052d052b041a02180214020d0a030f11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2587.length) := [(0x548749cc9543442bc,3,13),(0x37e6463255c436b18,3,14),(0x3e186d3c45c52a48,3,24),(0xe33b088262b9d0e2,3,39),(0x6de2a4fdac1d84e,3,40),(0xe3554750901846c8e,3,44),(0x233db33182f065ca1c,3,52),(0x2fa7c49e285c9b3c,3,55),(0x1d9e15a2db2c2c058,11,17),(0xd7a8c2d921d5d444,11,22),(0x467385973b72feea0,11,26),(0x1041466229ab0aae0,11,32),(0x55e5767afa19ee49a,11,49),(0xa44aa872815b14ba4,11,54),(0x3c4a096430ca9f9b8,12,25),(0xdc175b9171cfbfe8,13,29),(0x613c703cc348fea,15,43),(0x6c919a10495eeee8,16,43),(0x1921321228f60de4c,16,50),(0x50fdaf7c6256f6f8,16,53),(0x5dcfec7db9cd3568,18,18),(0x733d6d12a41a94c,18,40),(0x3d2b42bb6f2591dc,18,43),(0x8c09eef143f58e9e,18,49),(0x14078f7b75aa6e05a,18,50),(0xfe5bab5f93f17234,18,52),(0x12f2d466557c85d88,19,45),(0x19a53603a736a45c6,19,50),(0x14d6b242b94221b02,20,50),(0xf7411b0b854e6b48,22,34),(0xf95ffa01874495f0,24,24),(0xfee29d61339c8a60,24,36),(0x26a21904db115f86,24,40),(0x33ac588eb629974b8,24,43),(0xcb2a47d8ffe20df4,25,44),(0x20c6178d3fc932d4,25,45),(0x1536db631ec6bad46,25,55),(0x20b0cba19bf544e1a,26,55),(0xf48e3068b99a2c8,29,40),(0x2dbd87747cea3780e,29,43),(0x14fa78e2a7512eb4,29,45),(0x1e456dc35f4772692,29,49),(0x3a856bca2aa99ad84,29,50),(0x140cb42f45dc5327a,29,51),(0x39b06201bfb9758ac,29,52),(0xca499e54b43cec5c,29,54),(0x2cfe38a7fd9a4854,31,40),(0x1e0c5688072949f14,31,50),(0x1d2b14dd2e69aa5ba,31,52),(0x11fae262e4cccdc00,31,54),(0xa9707fb5acba3f3e,34,40),(0xbd2ebf8f6214678,34,42),(0xff49bfb191151804,34,50),(0x42e97b1a05d8d4fe,34,52),(0x641852ae26bf4d824,34,54),(0x1862474688e0c9f56,35,55),(0x327acbf7ab6abe06,36,38),(0x6746c86703db6952,36,40),(0x91282512953f1cb72,36,44),(0xe97f3bd4cc6b7ec,36,45),(0x95468204f2274638,36,49),(0x1d567d54ac9c76b3b0,36,50),(0x22e4a0a6434b52076,36,51),(0x8c6d37cb447715f32,36,53),(0x92616f32dba238c5c,36,54),(0x7271fd4844249fec,39,50),(0x4a7011c8ef5d34a3,39,51),(0xa3a4e0324c0a47c,39,53),(0x303e3e3d759b2be8,39,54),(0xa330e4dd2a51f93,40,43),(0xa5d5cc7ef2f9ede,40,53),(0x2de0a5e6dbcdd61b,42,50),(0x1f7137be0d4dd62,42,53),(0x2fae6193811d5383d,43,43),(0x9bcca19a4f9aa6ac,43,52),(0x82bf8549d2191f363,43,55),(0x173f0967fbffb6621,50,55),(0x4adfa72ecc34932d7,54,55),(0x5f424759956c30ad1,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2587 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2587

namespace W113Vega13.C00.N2589
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2589
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2589.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x59c51d5067fc5937c068,0x110101000211,[.raw 2 0x35ddff5 10 0x1300200040131020304]⟩,⟨2,0x1a1e47754eb6afc71f132,0x110101020011,[.raw 2 0x35ddff5 31 0xa380f360f350a330a320a2b282402210e1d021902130a0d3c190131020304]⟩,⟨2,0x86c66026b9127390c74e,0x120101010001,[.raw 2 0x37dddfd 33 0x13402323701af3601af32032807276422321d1e1a5a186e16280d01c80303c219]⟩,⟨2,0x414537ec85ac18324174,0x110101020001,[.raw 2 0x35ddffd 21 0x134020532052d052b041a02180214020d0a030f11]⟩,⟨2,0xaee804157303d00f4982,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xb86d98b4fd3cab9f18c6,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x13cdb00413ae0b661c610,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201310203020006]⟩,⟨2,0x892f828a6f805ff38756,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x137020c04012e020304]⟩,⟨2,0x2365c5f8456d66f91ea,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012e020c020306]⟩,⟨2,0xf6f72beff099a71f3be6,0x1102111000,[.raw 2 0x3f5f57f 10 0x137020304012e020c04]⟩,⟨2,0x3fe1963c60694c9a9f66,0x101101210001,[.raw 2 0x375ddfd 12 0x137020b0200060136020704]⟩,⟨2,0x246e14b0ff27e360c608,0x110210001111,[.raw 2 0x35f7f55 8 0x138020137020c04]⟩,⟨2,0x1b672d17cbd7cdbb8644,0x110110001121,[.raw 2 0x35d7f5d 6 0x13802012d02]⟩,⟨2,0x47e7a816bd5c0aa7cefe,0x121101010001,[.raw 2 0x375ddfd 10 0x1340209040136020704]⟩,⟨2,0x478e1de98d6504358a08,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040137020304]⟩,⟨2,0x6ab46aa2c438df8e186e,0x1110010201110,[.raw 2 0x15f7f57 12 0x136020b0207060137020004]⟩,⟨2,0x55f3df090be092d27f16,0x1001010121110,[.raw 2 0x1f77757 21 0x532052d052b041a02180214020d0a030f11013402]⟩,⟨2,0x30ba6e9c2cd5e4da9558,0x1001101210001,[.raw 2 0x1f5ddfd 25 0x5370a35021d021802160212020e140c0f1101320222020306]⟩,⟨2,0xdb33ca94c2c2a908b248,0x1020010101110,[.raw 2 0x1ff7757 10 0x1360207040134020904]⟩,⟨2,0x655c5f96590e0aa9dcbe,0x1010010201110,[.raw 2 0x1df7f57 12 0x1360207040137020b020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2589.length) := [(0x235fe3271ea0b7afeb3d0,3,16),(0x154464d5407f097a6e42,3,40),(0xcd0f9bb9d87ca5c10fc,3,42),(0xd1e65906fe2a1779b8d68,3,52),(0x20686f41b14ff2085066,9,40),(0x24021f74a8e201486a8e0,11,13),(0x6c5e82bcb47de0ba1abf8,11,14),(0x2f91bcbab67e72a1bfe9c,11,17),(0x153cd08ea2ccadb6c568c,11,24),(0x9e4a418e09dc197ef7798,11,26),(0x560277df5a93ffad3cdc,11,44),(0x4e1fae6c68604abe43d64,12,13),(0x2dea87d94106585db027c,12,25),(0x9ce64226211e3ffd2be4,13,13),(0x32fc148bc72c9c0dad84c,15,36),(0x1d0078235bb5f00bb804,16,44),(0x294935fd73c5bf73eab16,16,54),(0x36931a0b721dc09b27b2,18,40),(0x274a848869599a0d1c9b0,18,43),(0x10ce3aa82e2283fe6056a,18,44),(0xc58aeeb084cbeaae8424,18,45),(0x41aab17a06d7461b8d17e,18,50),(0x14b5be02f3fc209027336,18,54),(0x72d2e591952930281972,19,54),(0x255a2c73e1964c23771c6,20,50),(0xfa1933166c2520323368,24,24),(0x38fd7adeff6e36fa18a68,24,36),(0x161f9f206311d55e2c40,24,40),(0x46a324cbd3b47caf0c07e,24,43),(0xb8a1cffb1e3bb071d8e4,24,50),(0x1a7f6d7208105ab242cf4,25,36),(0xb2edbb0961a8e8ec0146,25,44),(0xbd3ff4d54e4d78a55b3c,26,36),(0xeb2b6ce9cf59246ab0c0,29,29),(0x2a4a792b634f92f4fa23c,29,43),(0x650d4a7dd0479b8cdd250,29,50),(0x1f71683eee8864b285708,29,51),(0xe9a0d95d56136d833cac,29,52),(0x22464d25473e6ba60ebd8,29,53),(0x209f1a569dd23606c3ffa,29,54),(0x169b1d6c6906c763e65e8,31,50),(0x8d460ccb88add37faedc8,34,34),(0x125629b09cf4765e56f6,34,56),(0x19f0fd87ff70381aa2b82,36,43),(0xacb58b79bb9f9fd55bf9e,36,44),(0x2a67d2353cfc00859feea,36,45),(0x22ad17725048208d2594ec,36,50),(0xea20f07d928fecd08aa4e,36,51),(0x935c61f6bea16bd9a2,39,40),(0x24a6801b25327548be1b,39,44),(0x7a4d67ba49c3f4636a3c,39,50),(0x4cd0e1f0c423e4c7c475,39,52),(0x2c39f9bb4f92823f8363,39,54),(0x5646473c1e748ab87d55,39,55),(0x13ed26e5a56467fd49e,40,40),(0x9312001b69a214d9f18,40,43),(0xe57e2072e9f6bd52a9,40,47),(0x44b25ced787e224f07c2,40,54),(0xdd204096506ad91ac3b8,40,55),(0x1170a9691090ded73768b,40,56),(0x257b9fdebb857477507c,42,50),(0x291f3fb456abecb12f8eb,43,43),(0x2796d12142862350935b6,43,51),(0x137ec864278486cf42539,44,45),(0xb18bdbb8add279e9c67e,45,45),(0x1b9d0df9ea9a7f79c7a9f,48,50),(0x9dd2110285c3aab5fc3dc,50,56),(0x3a65e03da60e9c1bb8a81,51,51),(0x2c39cd47eebdfd96e775,51,56),(0x69da3a61e2a7ae8047240,54,56),(0xf304b16e9933d638f6a1,55,55),(0x12221cb1fa241f2b8df34,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2589 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2589

namespace W113Vega13.C00.N2590
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2590
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2590.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x280d6e949f5a0,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0xf2fb640db4d6,0x110101000211,[.raw 2 0x35ddff5 10 0x1300200040131020304]⟩,⟨2,0x1e21a159a7050,0x120101010001,[.raw 2 0x37dddfd 33 0x13402323701af3601af32032807276422321d1e1a5a186e16280d01c80303c219]⟩,⟨2,0x86cdb1f30b32,0x101101210001,[.raw 2 0x375ddfd 12 0x137020b0200060136020704]⟩,⟨2,0x19bff5450d9e9,0x1001102110000,[.raw 2 0x1f5f5ff 23 0xf3805371424021d021802140212020e1411012e020304]⟩,⟨2,0x7bc57bf72ed1,0x110101020011,[.raw 2 0x35ddff5 21 0x5360535052b0a24021f041d040d0f0f0131020304]⟩,⟨2,0x269948aa3d35d,0x121101010001,[.raw 2 0x375ddfd 10 0x1340209040136020704]⟩,⟨2,0x19b4429b0d132,0x1001010121100,[.raw 2 0x1f7775f 21 0x13102030405360535052b0a24021f041d040d0f0f]⟩,⟨2,0x23b0dc5a76911,0x110112000110,[.raw 2 0x35d7fd7 29 0x1af326430042901276424281f0a1d0a1b321802ac1301380203020006]⟩,⟨2,0x11f6fc783052,0x110112001110,[.raw 2 0x35d7f57 23 0x5370532052f041f02180210020d0a030f110138020004]⟩,⟨2,0x21822cbd24139,0x110110201110,[.raw 2 0x35d7f57 27 0x532052b1422021f021e021d021402100a070a0314150138020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2590.length) := [(0x49bbe672ebb82,3,13),(0x1ed221efa6cf,3,40),(0x322dbaae6590,9,42),(0x4159227eaa966,11,13),(0xb29221d28f38e,11,14),(0x1ebfe0c8c792a,11,15),(0x4f74f3f8ccc94,11,26),(0x108fd2ca345282,11,33),(0xd1bb4925bb98,13,18),(0x249c226e77618,13,29),(0xc15520eae46c,16,16),(0x79f5a2289ce7a,16,43),(0x27ba79fc6664a,16,50),(0x3cb850c2b0b5,16,51),(0x148f048bd7900,16,52),(0x81d4b520aa204,16,54),(0xeb586e7f24c2,18,26),(0x219147dddf5c,18,34),(0x42047cf919cd2,18,35),(0x16b84f9925d9,18,40),(0x785ee442d077f,18,43),(0x34035b95d958,18,51),(0xa18c032794608,18,52),(0x4d389835de0,18,53),(0x4e3e9ca6dcf85,18,54),(0xacd9c1ee2244d,18,56),(0x4db9a7cabebf,20,40),(0x33123dd6ad07b,20,50),(0x11b9c43792b50,20,52),(0x2c3aae98421f5,20,56),(0x1213bc4e2ee8e,22,27),(0x1d7ccf7cdd06e,24,24),(0x1b7339832e630,24,29),(0x1ea730f796a5,24,38),(0x79f5a2289ce7a,24,43),(0x2382c89a43707,24,49),(0x1f6d448017bc3,24,50),(0x73a1277983f8f,24,52),(0x8629ef3e015d,24,54),(0x37b4e568626da,24,56),(0x2456e0548c5b4,27,34),(0x10f9c4545ec6,27,39),(0x1920c54067eff,27,43),(0x82127110c3fc1,27,50),(0x3ab7de07bb10c,27,54),(0x29cb798478ee0,27,55),(0x27885813271da,29,29),(0x26566e9e5bcc,29,40),(0xd57bf83cc75b6,29,43),(0x1421d478b5351,29,49),(0x34b72f1646af6,29,51),(0x32e8280ea93ca,29,52),(0x4449abcb4f849,29,54),(0x8707666b558ba,29,56),(0x24ddf33975dc1,31,43),(0x865cf93ed3327,31,51),(0x1d296abd8c285,31,52),(0x9a1aa9ae420b,31,54),(0xaa2f5dde4e172,32,36),(0x3e91f3691757,36,38),(0x2b37d31d0296,36,40),(0x235e6c0b20388b,36,50),(0x6919931884011,36,51),(0x60ac11de947df,36,54),(0x3e8466915c42b,36,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t2590 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2590

namespace W113Vega13.C00.N2593
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2593
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2593.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,38182,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x31e19,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x22757,0x110101021001,[.raw 2 0x35ddf7d 27 0x133024b364b3519344b320196314b2d032902271e1d501a02ac15]⟩,⟨2,0x19a9a,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013302]⟩,⟨2,51578,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x358c5,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013402]⟩,⟨2,34034,0x110101000210,[.raw 2 0x35ddff7 12 0x13002013401330131020008]⟩,⟨2,0x325e0,0x110110001120,[.raw 2 0x35d7f5f 8 0x13502012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2593.length) := [(3115,0,0),(4592,0,1),(4519,0,2),(4464,0,3),(5350,0,4),(3152,0,5),(3577,0,6),(3203,0,7),(2433,0,8),(3068,0,9),(2543,0,10),(4812,0,11),(5276,0,12),(0x19698,0,34),(37331,0,40),(0x27c72,0,45),(0x5c611d,0,50),(0xe1c35,0,51),(3375,1,1),(4643,1,2),(3380,1,3),(5077,1,4),(2774,1,5),(3906,1,6),(2664,1,7),(2835,1,8),(3778,1,9),(1876,1,10),(4635,1,11),(4457,1,12),(0x9c7fb,1,54),(2355,2,2),(3775,2,3),(3852,2,4),(3028,2,5),(4025,2,6),(3891,2,7),(3449,2,8),(3729,2,9),(3477,2,10),(4118,2,11),(5296,2,12),(1893,3,3),(4402,3,4),(3232,3,5),(4219,3,6),(4457,3,7),(3407,3,8),(3630,3,9),(4053,3,10),(0x3acbe0,3,11),(5105,3,12),(0x1b54f,3,40),(0xa293c,3,53),(3348,4,4),(2581,4,5),(3733,4,6),(2818,4,7),(2134,4,8),(2966,4,9),(2284,4,10),(5136,4,11),(4941,4,12),(2873,5,5),(4151,5,6),(4583,5,7),(5333,5,8),(4711,5,9),(4989,5,10),(2880,5,11),(1954,5,12),(2171,6,6),(3833,6,7),(4299,6,8),(3807,6,9),(3979,6,10),(3605,6,11),(3248,6,12),(2337,7,7),(4690,7,8),(4309,7,9),(5092,7,10),(3524,7,11),(3822,7,12),(2781,8,8),(4582,8,9),(5432,8,10),(2865,8,11),(2210,8,12),(2309,9,9),(4413,9,10),(3456,9,11),(3206,9,12),(0xfeefc,9,34),(0x1b8d22,9,36),(3044,10,10),(3268,10,11),(3104,10,12),(47731,10,18),(2399,11,11),(5104,11,12),(0x6956f,11,47),(0x1ca486,11,52),(3581,12,12),(62515,12,14),(85061,13,18),(0x397eb,13,35),(26805,13,52),(0x1b582,14,18),(0x4109b,14,34),(0xa2907,14,35),(0x45e52,14,45),(0x19653,18,22),(0x731c9,18,29),(0x109228,18,35),(48933,18,45),(0x7cd7c,18,49),(0x54222,18,50),(0x9925f,18,51),(0xcd0bc,18,54),(8365,20,54),(33986,22,36),(0x29e54,22,50),(0x1d190,23,34),(7136,23,40),(0x5e4ca,23,50),(0x330ed,23,54),(90954,24,54),(0x39eac,25,35),(0x1f1da,25,52),(0x51026,25,54),(0x4b19b,27,34),(2034,27,40),(10013,28,40),(0x1b05c,28,54),(0x2feed,29,50),(0x518da,29,52),(0x2a8ea,29,54),(69628,30,54),(1061,31,40),(0x64db6,34,47),(0x4e8f6,34,48),(0x2ea905,35,36),(0xb7bfd,36,48),(0x1c7a04,36,49),(0x1707cc,36,50),(0x5b5026,36,51),(13952,40,43),(86634,40,47),(52484,40,52),(28227,42,51),(0x15ac8e,43,44),(0x5f077,43,45),(0x4719a,43,52),(0x1c6fe0,44,53),(62444,45,46),(0x7209b,45,49),(0x15a0d9,45,52),(33602,45,54),(0x98fbe,47,53),(0x11c73a,48,48),(0x1b8220,48,50),(0x8cbb9,48,51),(0x2912c8,52,53),(0x17fc16,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(126,![16,26,7,5,40,-35,-17,-14,-34,-9,-23,31,38]),(947,![40,-16,27,10,-33,25,-1,-11,-21,-40,28,10,21]),(1003,![6,0,-8,-40,3,-15,19,8,-4,-13,11,-8,5]),(568,![40,33,18,2,24,-21,9,-21,-27,-20,-39,7,19]),(450,![40,0,9,-35,-27,24,-18,-6,1,-9,14,12,-9]),(657,![17,-33,11,22,-7,-9,-4,16,-8,-10,17,3,40]),(645,![25,-33,-37,12,40,21,1,-5,-7,-7,-3,5,-22]),(392,![7,8,5,40,-14,32,-36,-2,-1,40,-31,2,6])]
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
theorem conclusion : AffineWireTree.Solves t2593 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2593

namespace W113Vega13.C00.N2595
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2595
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2595.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x31795,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,81419,0x1000100121100,[.raw 2 0x1fdf75f 30 0x12c0219360a3519335a321e31052e032814222a1d201a0819040d018219]⟩,⟨2,0x1b562,0x100101211000,[.raw 2 0x37ddd7f 19 0x1370205310a240a22021d04160215020e0f0f]⟩,⟨2,0x333fd,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013402]⟩,⟨2,0x1b709,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013302]⟩,⟨2,0x1b191,0x110101000210,[.raw 2 0x35ddff7 12 0x1300201360131012c020008]⟩,⟨2,28396,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x22bbc,0x110110001120,[.raw 2 0x35d7f5f 8 0x13502012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2595.length) := [(6632,0,0),(13418,0,1),(12977,0,2),(12688,0,3),(13331,0,4),(13874,0,5),(13965,0,6),(13278,0,7),(13123,0,8),(12739,0,9),(13303,0,10),(13051,0,11),(0x17f40f,0,12),(0x39e200,0,34),(0x3fc64,0,44),(6440,1,1),(13435,1,2),(13574,1,3),(13191,1,4),(13347,1,5),(13182,1,6),(13406,1,7),(13751,1,8),(13711,1,9),(13511,1,10),(13312,1,11),(13251,1,12),(6587,2,2),(12847,2,3),(13492,2,4),(13731,2,5),(13660,2,6),(13217,2,7),(13259,2,8),(12931,2,9),(13088,2,10),(13145,2,11),(13326,2,12),(6386,3,3),(13543,3,4),(13658,3,5),(13755,3,6),(13332,3,7),(13294,3,8),(13232,3,9),(13115,3,10),(12957,3,11),(13125,3,12),(0x1b52df,3,43),(0x7052d,3,44),(6546,4,4),(13201,4,5),(13118,4,6),(13431,4,7),(13684,4,8),(13808,4,9),(13520,4,10),(13151,4,11),(13080,4,12),(6567,5,5),(13100,5,6),(13309,5,7),(13153,5,8),(13142,5,9),(13472,5,10),(13659,5,11),(13576,5,12),(6555,6,6),(13360,6,7),(13327,6,8),(13358,6,9),(13629,6,10),(13649,6,11),(13512,6,12),(6681,7,7),(13292,7,8),(13398,7,9),(13313,7,10),(13350,7,11),(13351,7,12),(6488,8,8),(13204,8,9),(13060,8,10),(13565,8,11),(13506,8,12),(6838,9,9),(12994,9,10),(13374,9,11),(13279,9,12),(0xa5928,9,34),(6609,10,10),(13431,10,11),(13490,10,12),(6438,11,11),(13032,11,12),(0x7ec37,11,18),(0x3ce33,11,22),(0xb4b0b,11,45),(0x2ea6c,11,51),(6574,12,12),(0x1dfae,12,18),(0x4d5c69,12,35),(0xcc699,12,44),(0x13fbd8,12,45),(0x1e89fe,12,52),(87063,14,45),(0xda76c,14,51),(0x1f10c,18,45),(0x43ec9,18,48),(0x803b3,18,49),(0x502f8,18,50),(0x91a76,18,51),(61620,20,53),(0x4fd53,22,34),(22033,22,40),(87624,22,43),(0x2d1ca,22,50),(84982,22,53),(0x45a51,23,34),(0x64a0a,24,36),(23227,24,40),(38017,24,44),(0x29f40,24,48),(31315,24,55),(0x642e5,27,34),(38697,27,48),(5132,28,40),(62159,29,34),(62847,29,36),(0x9637d,29,52),(0x633ed,29,55),(874,31,40),(0x670f9,31,48),(0x1c34c2,34,44),(29064,34,48),(0x4f355,34,52),(0xb0c63,36,45),(0x96f90,36,48),(0x591fee,36,49),(0x125300,36,50),(0x9928f7,36,51),(0x1fe240,36,54),(0x4ee41,36,55),(4510,39,48),(22093,40,43),(7645,40,47),(46515,40,48),(4917,40,51),(71645,40,54),(6860,40,55),(45839,42,48),(0x2b1c8,43,44),(0x30af3,43,51),(0x88d29,43,55),(0x42f19,44,44),(0x5c98e,44,49),(0x31758,44,52),(0x132bf5,44,53),(0x616bc,45,49),(45456,47,53),(0x7fc33,48,48),(0x5db2b,48,53),(0x4a884,48,55),(0xe2146,49,52),(0x47974,49,55),(0x619c7,51,51),(0x56692,51,55),(0x2b429e,52,53),(62288,53,53),(0x39f05,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(488,![4,28,-3,8,35,-19,-7,-5,-40,-21,-24,37,30]),(759,![31,-5,15,-11,-19,19,13,-6,-11,-40,10,-2,9]),(617,![36,-18,26,40,-13,-23,-29,4,9,18,17,21,9])]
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
theorem conclusion : AffineWireTree.Solves t2595 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2595

namespace W113Vega13.C00.N2596
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2596
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2596.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,60648,0x110101000210,[.raw 2 0x35ddff7 12 0x1300201360131012c020008]⟩,⟨2,96899,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,55208,0x110101021001,[.raw 2 0x35ddf7d 21 0x1330205350f310530052d021d041a021902101411]⟩,⟨2,0x2c616,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013302]⟩,⟨2,94921,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,64262,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013702]⟩,⟨2,89843,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013402]⟩,⟨2,0x38277,0x110110001120,[.raw 2 0x35d7f5f 8 0x13502012d020004]⟩,⟨2,12581,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012b020604]⟩,⟨2,0x1bcb8,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2596.length) := [(6085,0,0),(14605,0,1),(12704,0,2),(13657,0,3),(15243,0,4),(13709,0,5),(13932,0,6),(16078,0,7),(15114,0,8),(14906,0,9),(13343,0,10),(12626,0,11),(12770,0,12),(0x19d741,0,35),(48037,0,40),(0x117533,0,50),(7194,1,1),(14403,1,2),(14530,1,3),(13108,1,4),(14093,1,5),(12951,1,6),(15235,1,7),(15178,1,8),(12723,1,9),(15672,1,10),(12755,1,11),(13115,1,12),(6846,2,2),(14545,2,3),(13591,2,4),(13206,2,5),(13792,2,6),(15546,2,7),(16153,2,8),(14674,2,9),(14113,2,10),(13282,2,11),(13354,2,12),(7371,3,3),(13250,3,4),(13215,3,5),(13821,3,6),(14265,3,7),(15442,3,8),(14807,3,9),(14130,3,10),(14415,3,11),(14217,3,12),(0x32949e,3,34),(0xecd84,3,43),(0xf2109,3,50),(7130,4,4),(16943,4,5),(14401,4,6),(14557,4,7),(12478,4,8),(11961,4,9),(15218,4,10),(12965,4,11),(13289,4,12),(7152,5,5),(14930,5,6),(13708,5,7),(12237,5,8),(14866,5,9),(12519,5,10),(14456,5,11),(14452,5,12),(8076,6,6),(12868,6,7),(13245,6,8),(15378,6,9),(13105,6,10),(15968,6,11),(15554,6,12),(6458,7,7),(12677,7,8),(13224,7,9),(14631,7,10),(14388,7,11),(14550,7,12),(7553,8,8),(14817,8,9),(14534,8,10),(15699,8,11),(15399,8,12),(7056,9,9),(15067,9,10),(15630,9,11),(15262,9,12),(0x3af732,9,34),(29354,9,40),(6651,10,10),(13657,10,11),(13681,10,12),(7556,11,11),(14700,11,12),(0x23b62,11,44),(0x8c331,11,45),(0x1acff4,11,51),(7206,12,12),(0x4896e,12,18),(0x6ab27,12,55),(0x52856,13,52),(63376,14,48),(0x65f2e,18,34),(0x52f49,18,45),(0x92a71,18,48),(0x2929f,18,50),(0x3ca35,18,51),(0x64fe9,18,55),(5172,22,40),(0x6e7e3,22,50),(0x30b6e,23,34),(4746,23,40),(46862,23,50),(89558,24,34),(63240,25,45),(10104,29,40),(0x312e9,29,50),(0x25406,29,52),(0x27401,34,44),(0x809bc,34,49),(0x4790e,34,52),(0x75431,34,55),(0x59d4d6,35,36),(0xcd557,35,43),(0x71773,35,49),(0x297263,35,55),(0x1fb390,36,43),(0x1b120b,36,44),(0x6248b,36,45),(0x199af5,36,48),(0x202be0,36,49),(0x2569b3,36,50),(0x726965,36,51),(0x50226d,36,55),(10368,39,48),(10448,39,55),(0x25c45,40,44),(29414,40,47),(51946,40,51),(93688,40,54),(5036,40,55),(6147,42,48),(0xadcd5,43,44),(0x8a832,43,45),(0x13c29b,43,51),(0x8aaa1,44,45),(0xe29c5,44,52),(0x23e18f,44,53),(0x36a50,45,45),(0x8beeb,45,49),(0x98989,45,50),(0x115e00,47,50),(43969,48,48),(0x7d0d8,48,53),(0x27606,49,52),(0x14cc71,50,51),(0x2e42b,50,54),(0x4158b,51,54),(0x1e8482,52,53),(0xc8f31,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(111,![40,-13,23,3,-39,35,2,-24,-17,-29,27,14,12]),(4142,![3,-2,-4,-1,2,2,1,-1,-1,3,-1,-2,3]),(874,![29,25,28,3,27,-27,-15,-40,-35,7,-14,27,25]),(38,![13,22,-3,-13,32,5,-33,18,-25,-32,9,-40,-29]),(754,![35,-27,10,13,-15,8,4,-10,-4,-34,40,4,10]),(80791,![0,3,2,2,-3,-4,-3,1,4,0,2,-1,-1]),(558,![1,28,23,21,-29,-40,-34,9,39,2,16,-8,-7]),(1824,![3,25,0,-40,-25,-7,20,1,-14,4,19,2,-3])]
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
theorem conclusion : AffineWireTree.Solves t2596 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2596

namespace W113Vega13.C00.N2598
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2598
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2598.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x27380,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,98763,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,85006,0x110101021001,[.raw 2 0x35ddf7d 21 0x13302053405320a31052c041d021a021902100f11]⟩,⟨2,0x30c79,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013402]⟩,⟨2,0x19533,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013302]⟩,⟨2,12567,0x110102000110,[.raw 2 0x35dffd7 12 0x13002013501340133020708]⟩,⟨2,15942,0x1001010111201,[.raw 2 0x1f7757d 12 0x13401330131020008013002]⟩,⟨2,51867,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x18b49,0x110110201110,[.raw 2 0x35d7f57 23 0x534053305321422021f021e021d021802100f13013502]⟩,⟨2,0x1c86b,0x110112001110,[.raw 2 0x35d7f57 25 0x536053405330a32052f021f021e021d021802171415013502]⟩,⟨2,53647,0x1001101210001,[.raw 2 0x1f5ddfd 25 0xa350a24011d011b0118011401120a0f013401330132022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2598.length) := [(9276,0,0),(17518,0,1),(18456,0,2),(18339,0,3),(17365,0,4),(18542,0,5),(18401,0,6),(18008,0,7),(18203,0,8),(18041,0,9),(18633,0,10),(17921,0,11),(17728,0,12),(0x163d4b,0,50),(9154,1,1),(17780,1,2),(17849,1,3),(18369,1,4),(18097,1,5),(18112,1,6),(18510,1,7),(18423,1,8),(18437,1,9),(17905,1,10),(17753,1,11),(17862,1,12),(9218,2,2),(18321,2,3),(17505,2,4),(18529,2,5),(18254,2,6),(18152,2,7),(18013,2,8),(18113,2,9),(18425,2,10),(17869,2,11),(17966,2,12),(9145,3,3),(17788,3,4),(18344,3,5),(18203,3,6),(18085,3,7),(18092,3,8),(18046,3,9),(18346,3,10),(18088,3,11),(18053,3,12),(89148,3,40),(0x7b6e0,3,43),(0x3f8a3,3,44),(0x1efd9e,3,54),(9371,4,4),(17876,4,5),(18117,4,6),(18443,4,7),(18641,4,8),(18517,4,9),(17808,4,10),(17999,4,11),(17897,4,12),(9091,5,5),(18104,5,6),(17865,5,7),(17824,5,8),(17891,5,9),(18252,5,10),(18327,5,11),(18334,5,12),(9045,6,6),(17990,6,7),(17936,6,8),(17959,6,9),(18187,6,10),(18349,6,11),(18367,6,12),(9042,7,7),(17993,7,8),(18041,7,9),(17921,7,10),(18379,7,11),(18404,7,12),(8968,8,8),(18027,8,9),(17912,8,10),(18484,8,11),(18553,8,12),(9033,9,9),(17898,9,10),(18339,9,11),(18393,9,12),(64673,9,40),(0x2b9c3,9,54),(9177,10,10),(18228,10,11),(18183,10,12),(24757,10,40),(8878,11,11),(17699,11,12),(37484,11,14),(0xb245d,11,22),(0x13848e,11,34),(0x238655,11,48),(0x444c1,11,49),(0x367e25,11,53),(8826,12,12),(28244,12,40),(35708,13,53),(0x3f395,14,34),(0x1035cc,14,51),(0x2202e,18,29),(0x5d1a3,18,34),(0x5db3d,18,49),(0x4ec04,18,50),(52517,20,50),(0x9586b,22,36),(10548,22,40),(0x2ef6a,22,50),(49966,23,50),(0x49276,24,43),(0x19090,24,45),(0x2cde0,24,51),(5087,25,53),(0x3bd72,27,34),(0x2795f,27,48),(0x4e073,27,50),(0x815f6,29,36),(5839,29,39),(90423,29,43),(0x32219,29,44),(345,29,50),(0x669a7,29,52),(70936,29,53),(0x5fc2a,31,34),(0x25de5,31,48),(0x1a743,31,50),(0x309f8,31,51),(36268,34,39),(479,34,40),(17997,34,42),(0x99e81,34,52),(0x19e8a1,34,54),(0x75b9a,36,43),(0x200aa3,36,44),(0x3a1225,36,49),(0x3a0e78,36,50),(0x720af0,36,51),(0x288029,36,53),(4398,39,43),(29238,39,48),(19,39,54),(26550,40,44),(2126,40,45),(20552,40,47),(82346,40,51),(0x44fd9,43,43),(59219,43,44),(0xfb48d,43,45),(0x1aa6e,43,47),(0x1fb4e7,43,51),(0x52c52,43,54),(0x1ccf1,44,52),(0x85007,47,54),(0x304b2,48,48),(0x28f5fd,49,52),(0x45fbc,50,52),(0x173b3c,50,54),(0xab3db,51,52),(0x21d23a,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(836,![25,27,15,5,21,-20,-18,-22,-31,-20,-9,36,40]),(730,![39,-27,27,18,-40,21,8,-14,-14,-13,24,-1,-3]),(0x5abfc,![2,0,-2,-3,0,-1,4,-1,-2,2,0,-1,1])]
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
theorem conclusion : AffineWireTree.Solves t2598 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2598

namespace W113Vega13.C00.N2601
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2601
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2601.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x18089a4a81352632,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c02053805360532052b021f021d0216040d0a11]⟩,⟨2,0x51c6d074575c8d2,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0xb75c267cdfed4ea,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013402]⟩,⟨2,0x136e3c36bca3de40,0x110101021001,[.raw 2 0x35ddf7d 25 0x13302053705340a320f31052d061d061a0219021804101e15]⟩,⟨2,0xe9c82b61123aace,0x1102111000,[.raw 2 0x3f5f57f 12 0x1380136012f06012e020c04]⟩,⟨2,0x4fcd3dfd94413b0,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x138013501300601340133012e06]⟩,⟨2,0xf7dfb74bfc1f1f8,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380135012f06012e02]⟩,⟨2,0x1072934aa239e88,0x110102011001,[.raw 2 0x35dfd7d 32 0x13302503750365a342d320a30232f0527121f3619121804150411200e01e11b]⟩,⟨2,0x6131d30919c47ba,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13802012e02]⟩,⟨2,0x3f880af5110b8c8,0x1001210111000,[.raw 2 0x1f7757f 8 0x138020130020004]⟩,⟨2,0x76f4a28bab905ca,0x110102000110,[.raw 2 0x35dffd7 14 0x130020138013501340133012e0a]⟩,⟨2,0x359f9c4a8e2982,0x110101000210,[.raw 2 0x35ddff7 12 0x13002013401330131020008]⟩,⟨2,0x4441075ba168f9a,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020138020004]⟩,⟨2,0x112aecf0d121ff3a,0x1001010201110,[.raw 2 0x1f77f57 30 0x134024b3701963601e1334b2e192b032a072964221e200a161e1002ac17]⟩,⟨2,0x141e2b8641f81b8,0x110101000211,[.raw 2 0x35ddff5 12 0x13002000401340133013106]⟩,⟨2,0xabc147e855e0f7c,0x110110201110,[.raw 2 0x35d7f57 23 0x5380532052b0a22021f021e021d021602100f13013502]⟩,⟨2,0x3fea7619c9a040a,0x1010110201110,[.raw 2 0x1dd7f57 23 0x5330532052c0a2402190216041402100f110136020b04]⟩,⟨2,0x196025916bcf274,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12e020c0401380136012f06]⟩,⟨2,0x6194d91fa56411a,0x1110010201110,[.raw 2 0x15f7f57 31 0x134013301320222020c0a0538053714360a24021f021d021b021402121413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2601.length) := [(0x28f0dd813695b678,1,29),(0x700f3e321cd1d9c0,11,13),(0x1b6921ec67be8bd4,11,14),(0xa1f932978ec62494,12,13),(0x244aee5ed42964,13,18),(0x110bd0ea64dd56a8,13,29),(0x7c7f342cfecbcb3a,13,52),(0x5c5e41ae4e559a8,14,16),(0x39743eac29637ec,16,22),(0x15572c870cd09004,16,24),(0x14615f774dcdc9b0,16,29),(0x542aea527e8592ee,16,43),(0x863eb2bc42ae6a16,16,51),(0xd348bfc9c3e8d988,16,52),(0x1bbbb545f3da910,18,40),(0x1db796281baeef58,18,43),(0x64acf05f69b13f8,18,45),(0x2a6d4c395527ceba,18,49),(0x2649736500b86292,18,50),(0x4dce1898f830a910,18,54),(0x4589efb41a29b836,18,55),(0x25c98701a3840ea,20,40),(0x84faa268fc9e25a,20,54),(0x333f3f74c80fb588,21,55),(0x26c18fee901c8148,22,34),(0x33e45e9d992bb404,22,36),(0x20d836275d3c8aa,22,40),(0x9be51400cacdb26,22,43),(0x34dea9ecd51ea030,22,48),(0x5a21a5110932f74,24,34),(0x49d68f8315274334,24,36),(0x154026b41a77aca,24,52),(0xf7f33a75ace338,25,55),(0x23446538549825c0,25,56),(0x1580f355d963bd8,26,43),(0x87b57b192a7375c,26,55),(0x6fb307da85aa3824,27,34),(0xa12a4191b6d3c98,27,36),(0x65134389a778ab26,27,50),(0x42636f23b821c28a,27,54),(0x271ac2714a3de18,29,29),(0x681fa9069c1b0d04,29,36),(0x5e196bf550b8290e,29,43),(0x6809ed6419840a8,29,45),(0x17f23363f2d394b8,29,50),(0x3de8cc661b63366,29,52),(0x295bf3db9322c1fc,30,56),(0x533ceee7990b8ec0,31,51),(0x4fb385a9dea2e3fe,31,55),(0x14e9f046347254e8,33,51),(0x7add73ba0cd372e,34,39),(0x8b6d6f316569f74,34,40),(0x105b20ad1a352df4,36,49),(0x1fe1aea07218bcb4e,36,50),(0x1f0cc8bb990ea3a,38,56),(0x47f61244fea1e35,39,48),(0x1f76423a0ed312e,39,51),(0xe9aee37fff2197,39,55),(0x563c79133c44c68,40,48),(0x124c9493c6e2eebd,40,51),(0x336c8c9e196958a,41,51),(0x171e04a945e53cb,42,51),(0xf0247e5704dfdfec,43,44),(0x38383648f922825e,43,52),(0x6cb3889d5a95ccca,44,44),(0x6e03937bf902416,44,52),(0x24a9c58452a42139,45,56),(0x45e585e510c23449,48,48),(0x295c4c2dc7b7662a,50,56),(0xb4a654817af4d9c1,54,56),(0x493ec389d3199a67,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2601 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2601

namespace W113Vega13.C00.N2602
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2602
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2602.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x532060cda85340da38cb337e,0x110101010021,[.raw 2 0x35dddfd 25 0x53805370f33053214240a22061d0219020d14011e15013402]⟩,⟨2,0x20d5a76d96366968c2456034,0x110101210001,[.raw 2 0x35dddfd 28 0x4b384b374b364b33192b0729032864221e201e1f0a1601e117013402]⟩,⟨2,0x1b72b3e312397e4e695f8740,0x110101021001,[.raw 2 0x35ddf7d 25 0x13302053705340a320f31052d061d061a0219021804101e15]⟩,⟨2,0x2b81a3b39f20a3fb4a37ccbc,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x6d85069c29b07190c55feb46,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c020536053405330532052b041b0216020e020d0f13]⟩,⟨2,0x492819741fcb5b648d98666,0x1110111200,[.raw 2 0x3f5757f 23 0x5360534053305320a22021f021d06180a110138020c04]⟩,⟨2,0x3373f8c54def5ab38d1e6bf6,0x1001010101120,[.raw 2 0x1f7775f 25 0x13402053805370f33053214240a22061d0219020d14011e15]⟩,⟨2,0xd64432342bab7d3dc72ed58,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013302]⟩,⟨2,0x3b2a6dae7d5f40b90f997782,0x1101210001,[.raw 2 0x3f5ddfd 27 0xa360a24011d011b0118011401120a0f0134013301320222020c0a]⟩,⟨2,0x9e6173b8d60aab3f7fbe25e,0x1001010111201,[.raw 2 0x1f7757d 12 0x13401330131020008013002]⟩,⟨2,0x2833a1afb0fe3dcd1f7d0c0e,0x111011000211,[.raw 2 0x3575ff5 23 0x536053405330532052b041b0216020e020d0f13012c02]⟩,⟨2,0x1da7758277cec7e7a987cb96,0x110101000210,[.raw 2 0x35ddff7 12 0x13002013401330131020008]⟩,⟨2,0xf2ab865ca34a7b08fbe39c4,0x1001010121100,[.raw 2 0x1f7775f 29 0x1340133013106053805370f33053214240a22061d0219020d14011e15]⟩,⟨2,0x2bb06d4f1ed58d3481c2352e,0x110110201110,[.raw 2 0x35d7f57 27 0x53405330532052b1422021f021e021d021402100a071417013502]⟩,⟨2,0x135ac583d2318ac6f69c8ada,0x1010110201110,[.raw 2 0x1dd7f57 23 0x5330532052c0a2402190216041402100f110136020b04]⟩,⟨2,0x63f354de79eb0ea29514a74,0x110112001110,[.raw 2 0x35d7f57 23 0x53405330a32052f021f021d0218021702100f13013502]⟩,⟨2,0x1af0e57d147e42d9cfeefad8,0x1110112000110,[.raw 2 0x15d7fd7 27 0x14370532052f01271e24061f0218040e0a0d231301360134013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2602.length) := [(0x673b6e6db5993bf36001934,3,39),(0xbbfcde8665c5f13c447f9f2,3,40),(0x1c2d75de02d77352787bed860,3,55),(0x334cc37b76ab24f0664793d2,9,40),(0x1e79f98c2656a25d05167c21c,11,22),(0xfbe8923f13001c2a997aaf4,11,39),(0x4e8fb255ea1b6ae3d3b8ef558,11,44),(0xc7bb7fefcd6bcfe6d71dbdb0,11,47),(0x1cea4e30d7c83b75862d43910,12,13),(0x2ccd8cbdfad83a776342e358e,12,43),(0x60b53f6166befca032e21e44,13,18),(0xc2e960089d56c0f25b1b05b8,14,34),(0x2d58804499cb10820ba372e,14,40),(0x525e262fde0a3a007cce1fda,14,50),(0x320cdb602d9dd38decdc3870,14,54),(0x9ece2ac532419d92f2c37550,14,56),(0x52162eb156e452431358d410,15,36),(0xa2bf36e2ca4f2d1039bdb94,16,16),(0x2d2e935bc0aeb740c62cf042,16,43),(0x951d57899f701fe90babbf0a,16,44),(0x63c12b6252279644954f33f4,16,47),(0xd62a8a9d68daa151ccf0c126,16,51),(0x7336af3bc07a00f13001e216,16,52),(0x48e56e3f4a67467a390a98c6,18,43),(0x83ce87dbab36f79d8ae81f7c,18,44),(0x3a7ff0399a6c8092bb598094,18,49),(0x140d43241c5f1a457d356bbcd,18,50),(0x27613cac8e67b170ef4b30ec,18,51),(0x169afab85309def116f98f9b6,18,54),(0x509da20805ab1c61ad0dce8c,18,56),(0x4c6d9773d0d5aeaff2fd79e4,19,51),(0xc4811001b3b67edef8c887bf,20,50),(0x1e504e86b971d939fb1a7d04,22,36),(0xa0524fbd9462e8037e4fc7c,22,40),(0x7c689bc1d409294a1f860904,22,52),(0x5d8ebb3a4391063d5ea185c,24,39),(0xb8996137e49726ef95c8de,24,40),(0x3d93742defbea5b6576bd8d2,24,43),(0x841344fd2a18d93967954688,24,45),(0x6c47877962698275cbe7295,24,50),(0xa3714c961f5ce5a4b850c092,24,51),(0x73cf18852c32d28421bf8936,24,54),(0x4166ec0ba2a50b163c2f7db3,27,50),(0x4ab3e6b002174c119cda9f5a,27,54),(0x13fe889ea262790fddd8c8c8,29,29),(0x19c077ff1ffe58bb5f92f1534,29,36),(0x11db3fa075089777ca876a1c,29,40),(0x1014ec5fda03fb4e4974bc31c,29,43),(0xe8a6ea5d4802f8b721b8d4c4,29,48),(0x864f0942e658c535af6c8cb,29,50),(0x92e404642152656749bf7c82,29,54),(0xdb46816d14140c6b275190a,31,40),(0x2ceb1dda16f80c4ce2c0040e,31,55),(0xfd4ba3b5d0ded63bbbe6973e,31,56),(0x1d7c965b6c63e046030e8972c,32,36),(0x24f55722bb8d9119e70ec4f4,33,36),(0x2a323f6df8e64fa365153ec,34,39),(0x195cf697a765770351555c12,36,38),(0x6e3d8c8acc04dfc211ba824d6,36,49),(0x2b9d02429cf18ac951aa9d4fe,36,50),(0x52302faba4d4534930eaaa94a,36,51),(0x4e511f21bc55bce50450454,39,51),(0x3d62b066c9ae42d3b9a2e78,40,51),(0x61cbe642e6748f3608513540,43,51),(0x1e92b1f0f047dd452057b54c,48,51),(0x207464933b9c2410569a60d4,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3f36583ea3fab0f25aaa4ee0,![3,1,-2,-3,0,-2,4,-2,0,1,-1,-3,1]),(0x5de252e0175a4eb238faa26c,![1,2,0,0,4,-2,-2,0,-1,-1,-2,0,1]),(0x467151ca8a487aa93a216bb4,![2,-1,1,1,0,0,-1,1,0,-2,1,-4,-1]),(0x157c3f2bbe92f0b86c34f4b4,![3,-1,0,2,-1,1,0,0,-4,0,1,2,2]),(0xf1a31d0f98273205bc402a5c,![0,4,1,-2,-3,-2,1,1,-1,0,2,1,-1]),(0xacde1974525c5074865204,![26,-11,-24,13,16,-40,40,-24,20,-22,27,21,-23])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2602 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2602

namespace W113Vega13.C00.N2603
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2603
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2603.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x6eab3c8021bda8a55d67f6,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c02053705360533233201280a220e1d0c1a0218040d0a072d17]⟩,⟨2,0x564388e19737faa6f26437c,0x1000100111200,[.raw 2 0x1fdf57f 31 0x12c020f370a3614320a31052e0a2b0221021d041c0c1b041a04160c0e461b]⟩,⟨2,0x55b0022648f860c36656302,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013402]⟩,⟨2,0x8da3b4df8b55efb1c08430,0x110101021001,[.raw 2 0x35ddf7d 21 0x13302053405320a31052c041d021a021902100f11]⟩,⟨2,0xa5cca956d2ee1e36136e8e,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x1b3222fd085cb1a376df2ce,0x110101000210,[.raw 2 0x35ddff7 12 0x13002013401330131020008]⟩,⟨2,0x1cf3150052da128880aa6d6,0x1101210001,[.raw 2 0x3f5ddfd 27 0xa360a24011d011b0118011401120a0f0134013301320222020c0a]⟩,⟨2,0xc034f9476a50001e4889a6,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013302]⟩,⟨2,0xe21fba97caede60cd614c2,0x1110010201110,[.raw 2 0x15f7f57 27 0x134013301320222020c0a0a360a24011d011b0118011401120a0f]⟩,⟨2,0x16315cd4108f19509fe49c,0x100101210001,[.raw 2 0x37dddfd 12 0x1360224020b060134020a04]⟩,⟨2,0x96ad8ea1537b1220756d6,0x110010201110,[.raw 2 0x35f7f57 25 0x134013301320222080a350a24011d011b0118011401120a0f]⟩,⟨2,0x16f5991932c33b378a5df62,0x110110201110,[.raw 2 0x35d7f57 31 0xa3705330f320a2b0a243222041f061e041d021a041804140610321b013502]⟩,⟨2,0x48a934574623ad165a9d54,0x110112001110,[.raw 2 0x35d7f57 25 0x53705330f320f2f041f021d02190618021704101e15013502]⟩,⟨2,0x119a45604bbf7b2e6f1ade0,0x1010110201110,[.raw 2 0x1dd7f57 23 0x5330532052c0a2402190216041402100f110136020b04]⟩,⟨2,0xb6baef5785b8078310cc0,0x101001210001,[.raw 2 0x377ddfd 23 0x136020b0405330532052c0a2402190216041402100f11]⟩,⟨2,0xb9e8fe429e83d5a8b3f9aa,0x111011000211,[.raw 2 0x3575ff5 31 0xf370a3614320a31052e0a2b0221021d041c0c1b041a04160c0e461b012c02]⟩,⟨2,0x1351e23d71719fb865fdbe6,0x111011020011,[.raw 2 0x3575ff5 27 0x53705360533233201280a220e1d0c1a0218040d0a072d17012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2603.length) := [(0xbf49cc11d9b94ae02bd8b0,0,40),(0x192e78898415002eb3b4fac,3,40),(0x9b5312b4ce7faeae75c946,11,39),(0x1c6d02d01d58f2c1dba4dc6c,11,44),(0x3ce0d395642b86691592d96e,11,52),(0x6ecbb2dde02fa0d1d0db31c,12,13),(0x17e660504438355a96d5600,12,33),(0x169c2089b84ad4748ed672c0,13,36),(0x87bd80dadf86f8b6f634e74,14,34),(0x7fc8b62abe06855600e69c8,14,48),(0x2a0e13252a3026b7f1a10f0,14,53),(0x7191ab7a838cf4ba639ad20,14,54),(0xbd723ddd45c48d3be71bfac,14,55),(0x4864e32b7410812ad7e67d0,15,55),(0x28f94cb7c15ed03b35dadbc,16,16),(0x225d8a00ecbac9929a19b1c,16,22),(0x204341f46f4aaff339e584,16,29),(0x66df5c68ffa02d0a16ed1ea,16,43),(0x725cbcf2730c13773c070c,16,47),(0x324b5ef0e8f350c5e5bde84,16,52),(0x29cfddba3faeab532741458,18,29),(0x2d2459c007364f47ab013a,18,40),(0x32c62172171a86267f0c8b6,18,44),(0x5e5bf3f7a9387ea1a1ea846,18,48),(0xca5c16c2cf77a0c9779cdfa,18,49),(0x937504cc58d99027537b32e,18,50),(0x135474aed95b1cd347509528,18,51),(0x1a95593c38b3fe26d759604,18,53),(0xc5a27be284b11977a936cb8,18,54),(0x11272aad2be3a85b2aa7b0,20,43),(0xaecf607a14e24fed06a6e8,20,48),(0x384fd55b97c62d455bed6cc,20,50),(0x2aa8063967396479c676fc,22,40),(0x5605c4d0de96dd5fd7732dc,22,48),(0x1a1f6dd97e8a18c78c9858a,22,50),(0x4480d5abd8376960e470b7a,22,55),(0x62dbbf7904bcf0fe5b107c4,24,34),(0x18ffe95331b1d04be7271d2,24,43),(0x8837ff8983528712770136c,24,44),(0x436a1cbbe5ee50acd5d8b94,24,45),(0x73c354548a11fa77b4e758e,24,52),(0x1bb094b4862b2d93d1ff3d0,27,34),(0x4f3d26ec511f199f4b339f0,27,48),(0x1a7c8547e07ee56d33cc0580,29,36),(0x53470a2575d1b1f1c31920,29,40),(0xa3a36125cc4c56edad7a822,29,43),(0x7937cdd586ba7ddb80269de,29,50),(0x113a793bfa299448f4c9ff40,29,52),(0x9e2d33ca584bfb691c9d0aa,29,54),(0x72b527c3860d376fbc5ae38,29,55),(0x19a2194dffb797fdc8f95c8,31,34),(0xc78abaf8b1c2c6ca95b0814,31,51),(0x1994b3b2c5e0a7f7bfe9df30,32,36),(0x3185fbeef352dfce21c01e,34,39),(0x1229560955b18b601e0518,34,40),(0x1710c3cbe30368c61d073b06,34,55),(0x23b2d103a9c0154be772e36a,36,49),(0x2c0689d93cc23ebcfa410502,36,50),(0x148a834feb529224078b8f18,36,51),(0x387aab9b3caa2fbad84d966e,36,54),(0xbbf4b4d62e339631c8e5ef,39,48),(0x6b6afad361fcbcd7231e5a,40,47),(0x6ef28de6ee94836c89047e,40,52),(0x2b0825ad88521dd793c698,40,55),(0xed5db8ea9c05ac7bdd1225,42,51),(0x10d9337062b65e32341ac2b2,43,44),(0x1d0381e3a93073501d3749d,44,55),(0x6ea84cdf6338b334e8626b5,48,55),(0xe1d4767644b4a5f67bb012b,49,55),(0x99d9f1a46979816979a6341,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x274cdbbd2608bb3f14af4e8,![2,3,1,0,2,-1,-1,-3,-3,-2,-1,4,4]),(0x5593db0bf2ec413094ab8,![40,-36,24,-30,-20,15,13,-3,-11,-8,-1,-5,-6]),(0x110252d673a3cc729d7f0,![10,2,-19,-24,21,-9,12,-6,40,-25,-25,-36,29]),(0x228b73a82f9b14156932498,![1,-2,0,2,1,4,-4,3,-3,2,-3,-3,3])]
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
theorem conclusion : AffineWireTree.Solves t2603 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2603

namespace W113Vega13.C00.N2609
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2609
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2609.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xf5affb67a8a739bbf0ba6,0x110020001111,[.raw 2 0x35fff55 25 0x1380201963419321931192d012804263c1d28190a17019613]⟩,⟨2,0xb70ba9b7afdf1d921ed1c,0x110010001121,[.raw 2 0x35f7f5d 17 0x138020534052d192c01270c1d0a191e0d]⟩,⟨2,0x1e429624d4f7bea72ccba,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x42d49773506dc199c7c2da,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c0205380532021d021c02190218020d0a0f]⟩,⟨2,0x39811b6ce3767096a70e60,0x1000010101120,[.raw 2 0x1ff775f 26 0x1380134012d06012a01290128012701261421461d141a01af11]⟩,⟨2,0x42ddf2f17554ecd1914564,0x1000010201110,[.raw 2 0x1ff7f57 32 0x1380134012d0602933501e131162a0b2902266e2001dc1d03a41c141a0aad13]⟩,⟨2,0xa0f48f4509804c09ef51c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0xa3d95fe6d7dcd65c8eb4c,0x1000010121101,[.raw 2 0x1ff775d 21 0x135020304053705340532052d061d021c02180a0f]⟩,⟨2,0x4fccc11f2dabbb4d30e38,0x1001010111200,[.raw 2 0x1f7757f 10 0x1310203040130020004]⟩,⟨2,0x1339d1b9689bb253ca3c4e,0x1001010111201,[.raw 2 0x1f7757d 10 0x1310203020006013002]⟩,⟨2,0x1f7dd39a99b530ccd1829a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,0x5dd7eb7a8a3e505e70766,0x110101001210,[.raw 2 0x35ddf77 8 0x12f020131020004]⟩,⟨2,0xe8849b85bf09f963a4ec,0x1000010120101,[.raw 2 0x1ff77dd 21 0x13502053705340532052d061d021c021814030a11]⟩,⟨2,0x1d675c75ff602ace577b0,0x1001101110020,[.raw 2 0x1f5d5ff 17 0x534052d192c01270c1d0a191e0d013802]⟩,⟨2,0x7b4b88afeac82b5567740,0x1001121110000,[.raw 2 0x1f5d5ff 25 0x1963419321931192d012804263c1d28190a17019613013802]⟩,⟨2,0xec3842dfea397105a0ba4,0x111101210001,[.raw 2 0x355ddfd 32 0x2933501e131162a0b2902266e2001dc1d03a41c141a0aad1301380134012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2609.length) := [(0x6ebf9cd90982898420524,3,39),(0x6e07b76038265b707302,3,40),(0x63c70318e134d40a218,3,41),(0xcee77ea0f93c3acb84780,13,25),(0x429b9a0cb223d6373cb280,13,45),(0x7c146b1658a3311b38f22,13,53),(0xa7051e5622802adcbe440,14,15),(0x2b92b9971e142a3a50120c,14,18),(0x6a822c08f4c7851503868,14,21),(0xb9fad9f6007f2b1529c08,14,22),(0x13bbec2c88594a2cdcb604,14,32),(0xdc8b49e29f4e7ad571a48,14,33),(0x3aa21cd98e1abd456407c,14,40),(0x872c365145cf82b0ac8,14,41),(0x3bde742f155c9d6cec3f4,16,45),(0x1a9bc6e619f5e5336d1ac4,16,53),(0xdf526c581014ef342c030,17,18),(0x18acf99601772a842ce148,17,22),(0x1acb8f094126a4ea4952bc,17,43),(0x2381b02ca926b00fe3f326,17,44),(0x2291430322e8ef4d5712b8,18,32),(0x16d3cc8c447cafb2f373c8,18,49),(0x31fb6f87238d9d2071e782,18,55),(0x20a6008c05c892e8c56b32,19,53),(0xee07d40a92091103d424,20,50),(0xe77c9f367e0ba997be7bc,21,31),(0x26a6187c55afcccb8d58,21,38),(0x16c1b43e78fefac28aae8,21,40),(0x31bb5d97712f4fc0702,21,42),(0xe143bdfffa80c851b0644,22,26),(0x34a9820b928e01c1730a6,22,38),(0x5687e158ccf291b80dea6,22,39),(0x7623203fd27ce0191b45da,22,53),(0x17d1c5f02773f8b233b040,23,24),(0x1be2ada46436f331a10490,23,25),(0x23c7a7c1698ee24ce5e4e,23,38),(0x1cfb68d8b6421e9782d98,23,40),(0x69de049d393e5f080b090,24,24),(0x146bdb88b800e3df436c90,24,25),(0x23700788348aaf8ac9621c,24,28),(0x188febc647bfd4bbaa6aa8,26,45),(0x2e18a8e447a22516807886,26,51),(0x83145d08ef8ab182ff4f00,26,52),(0x226825136611963f238844,26,53),(0x8f8bf7b922115f90360d86,26,55),(0x273f286e8334ef377ed6ec,27,29),(0x30ac6c241378dcc3ea4694,27,52),(0x2cb40c7a8b03a87a5c620,28,38),(0x78fdd09579fbb970f0df4,28,40),(0xcd407e62543be6f132364,29,29),(0xd887520ef499ba8f37de,29,42),(0x55fa5ded2b605b9b3e36f4,30,44),(0x8d16a7878d2dfc775d76ac,30,52),(0xf93ccd2bfb6662b336356,31,50),(0x238511f43ce4938310e514,32,44),(0xa681cd6000735f347f546,33,48),(0x4dcd2a331a9820c1b31d18,33,50),(0x4b4d835677477219e91cce,33,53),(0x3784f851070acf0b9596,33,55),(0x152ab9828cd7346ba480e7,38,44),(0x661d08ccc5251d76954d,38,52),(0x2f37d931343541260623d,39,44),(0xd7b6a6f3f470d6456fc2,39,45),(0x1da8c396b18d99ad00eaaf,39,50),(0x280e48bb973fbe710b6b7,39,53),(0x507bbbf154a5713f407f,40,40),(0x310bb925d443e4d7d78b7,40,46),(0x87c546706ca5c21d358cc,40,50),(0x1e1827e717ea29c5cc462,40,53),(0x135a7e1b56d34f4a008050,40,56),(0x328d364b74593b9079cc2,41,45),(0x33ead134c66c109f4e87a,41,50),(0x1208273815ac116b7b243,41,53),(0x150ac071c01f298ae7eca,42,48),(0x542f8eb02b1a440cc0bbd,42,49),(0x7b568416542e0f98637199,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2609 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2609

namespace W113Vega13.C00.N2610
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2610
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2610.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x44216,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x2b73b,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201310203020006]⟩,⟨2,0x30be7,0x2110010001110,[.raw 2 0x35f7f57 8 0x137020138020004]⟩,⟨2,12279,0x2110010001111,[.raw 2 0x35f7f55 8 0x137020004013802]⟩,⟨2,54623,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020138020304]⟩,⟨2,11369,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013802]⟩,⟨2,45554,0x1001010111200,[.raw 2 0x1f7757f 10 0x1310203040130020004]⟩,⟨2,0x1dc55,0x1001010111201,[.raw 2 0x1f7757d 10 0x1310203020006013002]⟩,⟨2,9460,0x110101001210,[.raw 2 0x35ddf77 8 0x12f020131020004]⟩,⟨2,46314,0x1000210101100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,41763,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2610.length) := [(14627,0,0),(29486,0,1),(29479,0,2),(29512,0,3),(29743,0,4),(29452,0,5),(29562,0,6),(29758,0,7),(29488,0,8),(28965,0,9),(30038,0,10),(28988,0,11),(29538,0,12),(14887,1,1),(29304,1,2),(29488,1,3),(29525,1,4),(29550,1,5),(29860,1,6),(29082,1,7),(29493,1,8),(29749,1,9),(29387,1,10),(29783,1,11),(29192,1,12),(14985,2,2),(29507,2,3),(29499,2,4),(29405,2,5),(28886,2,6),(30288,2,7),(29323,2,8),(29064,2,9),(29866,2,10),(28853,2,11),(29964,2,12),(14763,3,3),(29500,3,4),(29501,3,5),(29519,3,6),(29488,3,7),(29530,3,8),(29499,3,9),(0x68eb18,3,10),(29515,3,11),(29488,3,12),(0x5ff2e,3,15),(0x53fa4,3,22),(0x7e869,3,28),(0x42c27,3,40),(0x682ec6,3,44),(0x1e9d74,3,52),(0xf7fe1,3,53),(0x1e5954,3,54),(14744,4,4),(29103,4,5),(29434,4,6),(28188,4,7),(29149,4,8),(29556,4,9),(29682,4,10),(31910,4,11),(29444,4,12),(14844,5,5),(29937,5,6),(29573,5,7),(29716,5,8),(29331,5,9),(29496,5,10),(29267,5,11),(29369,5,12),(15194,6,6),(29061,6,7),(29930,6,8),(30557,6,9),(28525,6,10),(29250,6,11),(28809,6,12),(15152,7,7),(29603,7,8),(28809,7,9),(29527,7,10),(29558,7,11),(30178,7,12),(0x7f59a,7,29),(14860,8,8),(29401,8,9),(29521,8,10),(29274,8,11),(29413,8,12),(13999,9,9),(31073,9,10),(30035,9,11),(29147,9,12),(13981,10,10),(29763,10,11),(29687,10,12),(13979,11,11),(29118,11,12),(0xda4ec,11,35),(15007,12,12),(0xc257d,13,35),(0x6829f,14,35),(0x395a5,14,55),(18036,17,35),(0x5bf3c,18,35),(0x2ece0,18,50),(28836,22,25),(0x21dd5,22,26),(0x33af9,22,29),(0x6a9d4,22,34),(43671,22,40),(0x5be23,22,43),(0x947e6,22,46),(0x661fb,22,50),(0xd495d,22,51),(99860,22,55),(39137,25,28),(0x4083d,25,44),(52924,27,35),(0x2781a,28,29),(11182,28,31),(0xb7abe,28,34),(0x18a46,28,43),(0x60036,28,50),(0x3de76,28,51),(0x1101f3,28,52),(0x1a57e,29,32),(0xb31d9,29,35),(31618,29,40),(0x31df1,29,43),(0xd1045,29,46),(0x7bf71,29,49),(0xcaf88,29,50),(0x34ef7,29,52),(0x27128,29,53),(6135,32,55),(0xaa56c,33,35),(0x27e8f,33,55),(0x31ef85,34,44),(0x12b071,34,49),(61969,35,40),(3161,35,41),(0x8e462,35,43),(0x53bf3b,35,50),(0x1e4dba,35,55),(60349,40,44),(40345,40,50),(0x93258,43,44),(0x56d90,43,55),(0xb1082,44,45),(0xa4f18,44,53),(0x4d601,44,55),(0x6590a,45,45),(0x33680,45,49),(0x23dc4,45,50),(0x6bf2d,45,53),(0x131c03,47,48),(0x372a4,47,55),(0xbf02f,48,50),(0x339a8,48,55),(0x179b06,49,52),(0x5b6bca,50,52),(0x18f508,50,55),(0x176fe5,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(577,![16,-4,11,0,-30,2,-7,-11,2,18,-26,40,5]),(3989,![0,1,-1,0,-4,2,4,1,2,0,-1,-3,-1]),(1401,![1,-6,11,0,39,-21,-40,-8,-21,-1,15,25,14]),(101,![5,1,-1,0,21,3,-17,11,3,40,-34,-27,-2]),(2254,![7,-17,26,0,-28,1,-27,40,1,-18,2,-20,27])]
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
theorem conclusion : AffineWireTree.Solves t2610 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2610

namespace W113Vega13.C00.N2611
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2611
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2611.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x5c40b,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x46a82,0x1000210101100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,31597,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,71451,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201350209020306]⟩,⟨2,42149,0x110101001210,[.raw 2 0x35ddf77 8 0x12f020135020904]⟩,⟨2,45755,0x1001010110201,[.raw 2 0x1f775fd 8 0x135020904012f02]⟩,⟨2,0x1aa8f,0x1110010201110,[.raw 2 0x15f7f57 12 0x1320222020c020308013702]⟩,⟨2,32572,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2611.length) := [(7443,0,0),(15063,0,1),(15100,0,2),(15032,0,3),(15500,0,4),(14674,0,5),(14721,0,6),(14882,0,7),(15122,0,8),(15498,0,9),(89194,0,10),(15022,0,11),(15353,0,12),(0x385d4,0,28),(7489,1,1),(14991,1,2),(15077,1,3),(15050,1,4),(15071,1,5),(15019,1,6),(15011,1,7),(15096,1,8),(15059,1,9),(15007,1,10),(15012,1,11),(15048,1,12),(7504,2,2),(15056,2,3),(14839,2,4),(15197,2,5),(15156,2,6),(15082,2,7),(15024,2,8),(14868,2,9),(15144,2,10),(15027,2,11),(14929,2,12),(7506,3,3),(15040,3,4),(15020,3,5),(15049,3,6),(15035,3,7),(15012,3,8),(15033,3,9),(15031,3,10),(15024,3,11),(15017,3,12),(0x69aec,3,15),(0x1c63f7,3,16),(0x7afe9,3,17),(0x57912,3,21),(0x45349,3,23),(0x1732b9,3,32),(0x28f359,3,44),(0x118836,3,53),(6769,4,4),(16126,4,5),(16096,4,6),(15451,4,7),(14729,4,8),(13620,4,9),(16250,4,10),(15136,4,11),(13980,4,12),(7115,5,5),(14273,5,6),(14736,5,7),(15232,5,8),(16029,5,9),(14161,5,10),(14952,5,11),(15790,5,12),(7143,6,6),(14754,6,7),(15241,6,8),(16033,6,9),(14199,6,10),(14966,6,11),(15783,6,12),(0xdee35,6,35),(7462,7,7),(15121,7,8),(15406,7,9),(14692,7,10),(15011,7,11),(15327,7,12),(0x1b7387,7,35),(7470,8,8),(14745,8,9),(15303,8,10),(15071,8,11),(14783,8,12),(6871,9,9),(16162,9,10),(15152,9,11),(14041,9,12),(9234,9,22),(45373,9,45),(7039,10,10),(14940,10,11),(15873,10,12),(7515,11,11),(15116,11,12),(0x64ba2,11,22),(7144,12,12),(0x456be,12,43),(0x11b67c,13,35),(0x5d35c,13,44),(0x9c71b,14,35),(0x490dd,14,47),(0x2fb55,15,35),(0x45f9b,16,35),(0x2debf,17,35),(0x230e8,18,22),(0x46b3a,18,43),(0x9760f,18,50),(0x6c61b,19,35),(0x31768,22,27),(50169,22,28),(0x2a0ba,22,29),(0x126b63,22,34),(65159,22,43),(95807,22,47),(37559,22,48),(48118,22,54),(3797,23,35),(0x6f91c,24,35),(0xc4f10,24,52),(0x39f19,26,35),(0x261a7,26,52),(0x2d140,28,29),(80475,28,51),(0x54ebf,28,52),(0x680b8,28,55),(0x1dfe9d,29,43),(90695,29,49),(0x4c56d,29,50),(0xd8409,29,55),(0x196efc,34,43),(0x39f742,34,44),(0x5af326,34,50),(10241,35,38),(0x85860,35,53),(0x3d97e,36,44),(41597,40,43),(18388,40,44),(16653,40,50),(38686,40,52),(0x108faa,43,44),(52667,43,48),(0x14ff80,43,52),(0xda0de,44,44),(0x100639,44,45),(0x8d3b8,44,50),(0xce0f6,44,53),(31420,45,49),(0x272b5,45,55),(0x18d85,46,47),(0x277dac,46,52),(0x18b34,47,47),(0xb3bf6,47,50),(0x84912,47,55),(0x298db0,48,50),(0x49d5e,48,55),(0xf781e,49,52),(0x17119b,50,52),(0x304df,51,55),(0x247f1,52,53),(0x1c9e1d,52,55),(0x271fc,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(47860,![3,-1,3,0,-4,0,1,-2,0,2,-4,4,0]),(11993,![2,-1,1,0,2,-2,-2,1,-2,-4,0,2,2]),(354,![13,0,-5,0,-40,29,28,11,-8,-37,32,3,-28])]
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
theorem conclusion : AffineWireTree.Solves t2611 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2611

namespace W113Vega13.C00.N2612
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2612
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2612.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x205ae2c12892483d61a594,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x47ad23d577da1744bfb878,0x1000210101100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,0x1b006575aa1435a9cc5324,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1330205360530012814241e230a220821041c0a002313]⟩,⟨2,0xde818a9c1ee362f711aec,0x1102111000,[.raw 2 0x3f5f57f 10 0x136020904012e020c04]⟩,⟨2,0x15585e4d31eee51f0a9734,0x1101211000,[.raw 2 0x3f5dd7f 12 0x136020904012e0222020c06]⟩,⟨2,0x20ec89837b7dd37ffc5984,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x134023232012902842314203e1d141c141a141614130a0d01cd15]⟩,⟨2,0x12a7442ffee84907cc0f00,0x100101211001,[.raw 2 0x37ddd7d 12 0x136020b0200060133020a04]⟩,⟨2,0x3bb853a9cd1054ff398a0,0x1001010200111,[.raw 2 0x1f77fd5 31 0x13302000414360532142f052c052b01280a231e220420021d060d0a0a2819]⟩,⟨2,0x6ffca98e46e4bc17b176c,0x1110010200111,[.raw 2 0x15f7fd5 12 0x12e0222020c060136020904]⟩,⟨2,0x121366a53e90aefa556924,0x110101001210,[.raw 2 0x35ddf77 8 0x12f020135020904]⟩,⟨2,0xa395e37432d795962291c,0x1001010110201,[.raw 2 0x1f775fd 8 0x135020904012f02]⟩,⟨2,0x2841eccf85a6f936359170,0x102111000,[.raw 2 0x3fdf57f 22 0x13602012a01290128012701261421141a460e01af11]⟩,⟨2,0xeffb53739159447b7d494,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013402]⟩,⟨2,0x1f7dcc00972abf0c617f64,0x100200111100,[.raw 2 0x37ff55f 17 0x12b0205360a34041d0216020e020d050d]⟩,⟨2,0x84f525952cab544fb48d8,0x111001210011,[.raw 2 0x357ddf5 27 0x3232012902842314203e1d141c141a141614130a0d01cd15013402]⟩,⟨2,0x5b447144a4c3b56aaab1c,0x1011211000011,[.raw 2 0x1d75ff5 17 0x5360a34041d0216020e020d050d012b02]⟩,⟨2,0x80f060da951d2b51b9d30,0x1111210000111,[.raw 2 0x1577fd5 17 0xa34052b041d0216020e020d050d013602]⟩,⟨2,0x12adc4c7a1760a240e8a48,0x201111000,[.raw 2 0x3ffd57f 17 0x136020a34052b041d0216020e020d050d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2612.length) := [(0x37756658070768f7f1b6a0,3,40),(0x25c036308970ba6d020968,3,41),(0x1c0961a78ad043a68e9928,13,13),(0x2cd928de7c59397e19abc8,13,14),(0x219c90ec28cc0cb78f2228,13,43),(0x76b26681f5af9b2eaf52f0,13,44),(0x451d2933c9a87c1dcab578,14,14),(0xcaf052e92932f0d5edbd8,14,15),(0x133b93093a49c244ca9d18,14,31),(0x115d3a0a7ab4fed651280,14,42),(0x1821c3849a055a8c3383c8,15,22),(0x171d46ee864acf5a019ad2,16,22),(0x4f51dacee6cdf9a27312d4,16,43),(0x52dfa906753976b487238,16,44),(0x1300a2934c8af1819e4100,16,53),(0x6f17fd4b20c974193c090,18,24),(0x271141c3b86c7adbc65d0,18,26),(0x34b36dbaa3c8d6e551764,18,49),(0x40ce5f5ca28c8658e32f0,19,26),(0x711eded3832971461fc9c,19,44),(0x204e7f3e0f0807f71a0cec,19,49),(0x7500d2920b0080df5b2de,20,22),(0x1ce224a6d874bd7ed470f8,20,35),(0x8f18a8363c0daf7572890,20,43),(0x59ffa0d8ea23ce65e363f8,20,50),(0xa8e33f12ed60ebc4b0400,20,54),(0x1c3d2a3b55ff6b887ba2c0,21,29),(0x32ff2b2a4a88a2bf8f8268,21,52),(0x37a81f3c0a41305d3d8f88,21,54),(0x28f5e98efcc5aa00385be0,22,22),(0x18ca6cc8de55ce50292f82,22,24),(0x4d9a130a8872bfad0dd0a,22,28),(0x175bf8013b6ede58e9e88,22,30),(0x13c9d3ff50c03840b93e0,22,31),(0x1d2d687621ea0cd01226b,22,40),(0x549fead3c0cb1b6c1145c,22,41),(0x12790958eb5bf5051fb14b,22,43),(0x427d52b4b18fead478da8,23,54),(0x8c0d400747a25e36ca65e8,24,35),(0x2d26b5c87e053f104c3430,24,51),(0x2c2ce57d7ddc883f640518,25,29),(0x1e5455e2ac47408d43c788,26,26),(0x3b1fcbfaff8fa1e42c4d2c,26,44),(0xa3ad733e4d1fed2092d268,28,29),(0x123feca3c6bf50c890776c,28,54),(0x3558ceaf1c7b07f3aca9c,29,39),(0x61d8090f472d3955ce498,29,42),(0xd571b05528c4802f8fce8,29,50),(0x279ac2f3765e40bb807340,29,51),(0x19970382f2127682a36bbc,30,44),(0x65f3cebcf48d4b03ee268,31,31),(0x72e9c33536b9e6197ef64,31,48),(0x2d067367f1e4bf00115e78,32,44),(0xb83ee0cc50bc77a517ce0,33,33),(0x8ebf9eee42ca0cfc2aa87c,33,43),(0x1ad1fb4a984746d3fb7df0,33,48),(0x23cdab6e4c2e56be0a649c,33,53),(0x31792d46955af68ae50d0,35,40),(0x126e8c441523c87f572f52,38,52),(0x10265ad5f8e021ab8395b6,38,54),(0x59f52bd88bb034fd3eb4,39,54),(0x42b1ac9794316d5c37be,40,40),(0x1047938e6c81b5526be9fe,40,43),(0x1b731248dc5cf1a926634,40,44),(0x7d6b7fbcd74c972664cec,40,50),(0x1a1d69234c715d9dbb284,40,52),(0x15e815b47abd7a874acafc,40,53),(0x1c847c306a80bdbb1ec7e,41,44),(0x5c9fcfa2bf31a58a5bbd2,41,49),(0x598b7cf48ae80ea1d27ac,41,50),(0x42824abfb4bd5ad69f7f0,42,50),(0x8b48b43f4a2f5bb586752,42,53),(0x69d39145a41208361bcac,42,54),(0x679793481287d461a8ec6,45,45)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2612 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2612

namespace W113Vega13.C00.N2613
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2613
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2613.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0xae10b4e326,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1071f0ad28,0x1001010111200,[.raw 2 0x1f7757f 10 0x1310203040130020004]⟩,⟨2,0x4090e4810c,0x1001010111201,[.raw 2 0x1f7757d 10 0x1310203020006013002]⟩,⟨2,0x5ed43671f2,0x1000210101100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,0x5c82a02f60,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201310203020006]⟩,⟨2,0x91a69dfb4,0x1002010110100,[.raw 2 0x1ff75df 8 0x131020135020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2613.length) := [(0x2ad3e0eff4,0,14),(0x2049386ca88,0,22),(0x66b916650,0,40),(0x6165698ff36,0,43),(0x79f1b133960,0,46),(0x11f958cc52a,0,50),(0x1e96775fee8,3,13),(0x194adc2fbf8,3,16),(0x5a2ca49da0,3,18),(0x5a2ca49da0,3,22),(0x15ea52d8a20,3,26),(0xe1f15eaa7f8,3,34),(0x8d40f68ca4,3,40),(0x10c4e4a75080,3,44),(0x2475b2d13f2,3,45),(0x51ebc5b844,4,44),(0x4e45d3f0ac,6,53),(0x6ac25001f4,9,22),(0x19adea2a9c,12,50),(0x19121a36688,13,35),(0x36976fc6ce,13,44),(0x352d5f7874,14,14),(0x100128d074,14,22),(0x4753598f6,14,40),(0x9b07ebcd94,16,35),(0x35612800fa,17,53),(0x4b0ab04e4,18,22),(0x33bc91955c,18,43),(0xc41d842600,18,49),(0x2802e60922,18,50),(0x5005cc1244,21,35),(0x629c98c04,22,22),(0x100128d074,22,24),(0x3341e37b4,22,26),(0x3b1a2a38fc,22,43),(0x66b9761be4,22,49),(0x75d98a3a0,23,34),(0x19a0f1bda,23,40),(0x4fcf46d5ba,23,53),(0x14e3cd8816,24,52),(0x65aba2d1c,25,28),(0xb27b42e608,25,35),(0xbe85d68f46,25,44),(0x3aecc51d0,25,52),(0x8024b8b42,26,43),(0x224e0eab148,27,52),(0x44a6fe53ea,27,53),(0x1a1980ce898,28,29),(0x6fdc965220,28,34),(0x67c42482c8,28,51),(0x22817b2438c,28,52),(0x58082228a0,28,53),(0xf98b2c522e,29,44),(0x2eeca7f290,29,52),(0xc8cd7c2af4,31,35),(0x43734deb74,31,52),(0x8c555eab1e,31,53),(0x1004971684,32,34),(0x226cbc7ff3a,33,35),(0x47f2a80202,33,53),(0x2b5ee58e192,34,44),(0x7f3a8cf1c84,34,49),(0x4dfd9b917f,35,39),(0x34e1b4d5e8,35,40),(0x130bbe5ff6,35,41),(0xaa028f2409,35,47),(0x2e6fcc712d6,35,48),(0xcb5435a992,35,50),(0x275df72504,36,44),(0x7a861a93,40,40),(0x31606f5112,40,44),(0x1e530d0f8b,40,46),(0xe5aceb18f,40,49),(0x101230648a,40,52),(0x934fecc88,43,43),(0x59ec0f8c7d0,44,44),(0x52de2c49bad,44,50),(0x2f93c3980a4,46,53),(0x24fded0abf8,48,50),(0x1e820ccd67,49,49),(0x8b2462d883,49,53),(0x3d7bbd5e7a1,50,52),(0x1b7b2e0cffc,50,53),(0xdad9ad60dd,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2613 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2613

namespace W113Vega13.C00.N2618
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2618
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2618.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xf360f97d803a7fc07a,0x1001010101120,[.raw 2 0x1f7775f 10 0x1330203040134022404]⟩,⟨2,0x9669d6bc628fd2a70f0,0x110010001121,[.raw 2 0x35f7f5d 21 0x1380205300f2d0a24021d02180217021402131411]⟩,⟨2,0x95eb46713f11c12853c,0x1001010100120,[.raw 2 0x1f777df 10 0x1330201340224020306]⟩,⟨2,0x4802bb79d6b18ff7fc0,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201310203020006]⟩,⟨2,0x398e56dc4156dedd5a6,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x486b73450c7f1c740ea,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x13ec5c611079b4a5d10,0x1000100121100,[.raw 2 0x1fdf75f 22 0x12c027d381934193201280426321d32190a18019611]⟩,⟨2,0x33536324355e6c8d4a6,0x1001010121100,[.raw 2 0x1f7775f 10 0x1310203040134022404]⟩,⟨2,0x398ef44646068f55dd2,0x1001010111201,[.raw 2 0x1f7757d 10 0x1310203020006013002]⟩,⟨2,0x57c75befcf72b43bb94,0x110101010021,[.raw 2 0x35dddfd 10 0x1340224040133020304]⟩,⟨2,0x1325338c532f9e597ae,0x1000110101120,[.raw 2 0x1fd775f 10 0x1330224020306013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2618.length) := [(0x20ab38961e470dbfde4,3,38),(0x20374651d1c3ef0872c0,13,44),(0x34e1ff18e0682c39a0a,13,45),(0xb18d19d417fa7981110,13,56),(0x550e61361c71c06ee80,14,34),(0x28258ca1e9829defe522,14,45),(0x48f82a79889ebbffcf4,14,48),(0x93c2dc78d058dcaf512,14,53),(0x73a87971cec037a640a,14,56),(0x41ac62bd89c2f3e5fa8,15,44),(0x1ba7fd1fc31c857cc8c,16,44),(0x559fdea9155d5747b2,16,55),(0xc392898d2f7c91053c,17,40),(0x58233c13843b4dc528d,17,44),(0xbdc9f3557c7b268df24,17,45),(0x8186b1b9d15bf9164a0,17,56),(0x16851a1ba58fe63ef7c8,18,34),(0x205fda4fad5d1a54654,18,35),(0x135d5e7a109793cd166,18,45),(0x3d0d7fd22d23b3b0874,18,49),(0xcdac36a3cc9949a3990,18,50),(0x2a8b596de4357010944,18,52),(0xf7787dda3ad1d0a9d9e,18,53),(0xa700acbacfacbe9d61c,18,56),(0x26dbeb048f00e0edc21,19,44),(0x4f48566005198e4b28,20,23),(0x226e51b8941bd509f98c,21,36),(0xbbc04c10afc29ff600,21,40),(0x1a6c3a2da56f78dcc596,21,51),(0x3598e9f234948debeaa,22,49),(0x149f4747da18c485ef18,22,50),(0xa4948f8143e870fb266,22,51),(0x9f4e144acf09530c576,22,56),(0xddfa9636dae3aca0df0,23,36),(0xde5e4f869dd97181e6,23,40),(0x498a231c474884b9790,24,45),(0x8d3c8c274ad27233704,24,51),(0x1cbf17b0d421ba61428,25,25),(0x6c100838a8e31a7cdcc,25,29),(0x2a711965e16b57ef38,25,49),(0x753eee45657cd5f4156,25,55),(0xa2addaa22f07294e66,26,40),(0xa3e161301583021142a,26,44),(0x18060f168cdd7c26b36,27,40),(0xf82b1ecc33ab104f2b,27,44),(0xa4d321f24cb6626b6ce,27,48),(0x1673a3d05b25fa74486,28,40),(0x15b9319130abf975c41d,28,44),(0x44f1869a601d9ed6a38,28,48),(0x2c5c0fc3ed023a57ef92,28,51),(0x487ca11128b256105ce,28,53),(0x9ba15de219dd1dfaa00,29,29),(0x13259174483530a23a,29,40),(0xc02a7cba916e2aa220f,30,44),(0x1bd980612345045e38b2,31,50),(0x53decaa1d111b7ef694,32,53),(0x10bc05bc7920a28eed1d,33,44),(0x22ebdcb5d6292af55b2,33,45),(0x260440355add79853f6c,34,49),(0x2a88b3f00f2e832613e,35,39),(0x25d0e5757ab5ec8f1d8,36,38),(0x45f39e11fe6b01e6daa8,36,49),(0xadd99cc7f0e1168f3,38,40),(0x15294b755f3d04499b8,38,44),(0x48f7fb8609e6b41aba,38,47),(0x9deaa5eba94ce8342,39,40),(0x184b1bd94757b35e3f3,39,50),(0x1047f1118facea5317,40,45),(0x45cb3b6b665df226507,40,52),(0x32c407e39916104da2a,40,55),(0xc7eca21279dc7fb0a6,42,48),(0x11fd76f20c91cac93453,45,49),(0x163ad7a13a2f21d6f96c,45,52),(0xb3aa54112dd2ccdfdfa,45,56),(0x16b9e327ad7f368e1d84,47,47),(0x2675731f8162663d6e04,49,51),(0x1abf3e31e6edd4ae261f,51,51),(0x75156c43f9251eb964b,52,53),(0x7fcf5f950b1a2bd3c68,53,55),(0x430256cb7b7df8153507,55,56)]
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
theorem conclusion : AffineWireTree.Solves t2618 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2618

namespace W113Vega13.C00.N2619
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2619
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2619.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1dfdb408880e4fe6420,0x1001010101120,[.raw 2 0x1f7775f 10 0x1330203040134022404]⟩,⟨2,0x5cdbd68172a8ec8c350,0x2110010000111,[.raw 2 0x35f7fd5 8 0x135020138020304]⟩,⟨2,0x490f4bfa6763d9f042c,0x1001010100120,[.raw 2 0x1f777df 10 0x1330201340224020306]⟩,⟨2,0xb9c149d97ce1fedccc,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x2daa8a1973bc5db6658,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201310203020006]⟩,⟨2,0xcc91b353c56378bad4,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x1349bc009d2b4d87b0c,0x1001010110201,[.raw 2 0x1f775fd 8 0x131020004012f02]⟩,⟨2,0x22f82a43be408f2c440,0x1001010111201,[.raw 2 0x1f7757d 10 0x1310203020006013002]⟩,⟨2,0x152a2a01083d0745e8c,0x1001010121100,[.raw 2 0x1f7775f 10 0x1310203040134022404]⟩,⟨2,0x3810ba830b7cb346b24,0x110210001110,[.raw 2 0x35f7f57 8 0x136020138020004]⟩,⟨2,0x1ac9c563ab5e42f5b64,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201380137012e06]⟩,⟨2,0x2e5fdeeb3817f4ae26c,0x110101010021,[.raw 2 0x35dddfd 10 0x1340224040133020304]⟩,⟨2,0x4180e4409cb5996cfc,0x110101020011,[.raw 2 0x35ddff5 10 0x1340224040131020304]⟩,⟨2,0xcab27d318ed7ba1d4,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13802012e020304]⟩,⟨2,0x139fb68f03620318e78,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012e02]⟩,⟨2,0x2fa66b97c53b582bac,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x138020004013602]⟩,⟨2,0x186754ea634c292820c,0x111001020011,[.raw 2 0x357dff5 8 0x13402012c020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2619.length) := [(0x45dec97376b088a0bc0,0,40),(0x6d84919c58bdcd0c298,3,13),(0x95ab6a36205ba3d8f08,3,26),(0x869bbfd44e424c2c18,3,33),(0x5de75fc1a277e56e300,13,43),(0x11d699f79db3e895408,13,52),(0x6ed129269617f5c958,14,34),(0xe38845e57f37bdd50,15,43),(0xa8c23e9738f15c9c64,15,44),(0x88e7a654cbfbbdc0760,16,55),(0x2f40249a155d41159a0,17,35),(0x5ac83947e21092597c,18,40),(0xc367fa258dc72ac13fc,18,44),(0xd534dceca00e0ac21f0,18,45),(0x6e18147340eaca08530,20,50),(0x797708e02f58eaeba,21,40),(0x590182625a6a1c755b0,22,35),(0x75b3b2a4f1012c3f84,22,40),(0x2958f638537f2da1ef4,22,43),(0xfaa51d80cc0d4868b54,22,51),(0x25a7769fac7709f412c,22,53),(0x2feeb7c56726814172,23,40),(0x668211a628be1cb1e24,23,44),(0x1048f6c957ad0ec0cd40,23,50),(0x48f4f175b7b82a41a20,24,35),(0x1da7834e6fb92ab0e0,24,40),(0x31f4cec9cbef5709548,24,44),(0x3bda9fffb90d661a148,25,29),(0x71faac85f5988bdf148,25,49),(0x11eae95265c384ccaa48,25,55),(0x125cb460978d9a7dd6,26,40),(0x5c78d5f2a8abd0cb440,26,44),(0x21c6ac0c6d11de3c700,27,36),(0xa46592d8f6c87db842,27,40),(0x7e7b812331ca36b3440,28,34),(0x125cb460978d9a7dd6,28,40),(0x2cde55f96fc4dce3d08,28,53),(0x6540204127287006c40,28,54),(0x208a021ce3ec5ff7230,29,29),(0x64681457430e5c311e,29,40),(0xa32ddd3c5924dba4814,30,50),(0xbc3cdb0ce9417b547a4,31,44),(0x50b7af8416a01dc8d10,31,54),(0x5da35bdbfc394dda9d8,31,55),(0x32b227f964dddb3deb8,32,36),(0x6f4958c6f8d0f32520c,32,53),(0x77bb01b6f04ce8268c,33,44),(0x822cf7831dedce2d754,34,43),(0x39aa0694fbcb877b1d1c,34,49),(0x98c27e28d6236b4f80,35,38),(0x2339a3404c5a0c88714,35,39),(0x15b3a03c1c5f64ed9b0,36,38),(0x1003b0be550fadb2de84,36,49),(0x11281b527e58561ebda,38,44),(0x6a960950145c04f356,39,48),(0x7984f91fd05b2937ac,39,50),(0x397005148e5dd50c8,40,42),(0x38480748d6197977c7,40,44),(0x1606fd29d7ba2716a0b,40,55),(0xa7e9d776bc8b5c8118,42,51),(0x675e678cd0bdf214d62,43,43),(0x663a9b7d562c8eb26ae,43,44),(0x7f07d02cc33005bae06,43,45),(0xa2037e51f08276792c0,43,52),(0x19ff67113b2e95fa8b2a,43,53),(0x12dbcc78c00ed7333996,45,46),(0x32e8d31bab539f7fe42,46,54),(0x1d11473a87bc21e561e4,47,53),(0x1473f41d4e55f9b785e0,48,48),(0xb34d4e7723522a70efc,52,52),(0x3686248d2f6e22940c9a,52,53),(0x269bc415ec1e76e93e4c,53,53),(0x6978e676b26c7866b62,53,55),(0x656df69a840a77df394,54,55),(0x53635f0f4a2bdfd0ba4,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2619 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2619

namespace W113Vega13.C00.N2620
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2620
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2620.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xf1f499550e8da7db2e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x191c10413ebf9fdf808,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x17a0dbb723842840f18,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201310203020006]⟩,⟨2,0x2940b649ea377140310,0x110101010021,[.raw 2 0x35dddfd 10 0x1340224040133020304]⟩,⟨2,0x4f8bf82b813f8e474c,0x110101011021,[.raw 2 0x35ddd7d 10 0x1340224020306013302]⟩,⟨2,0x2739f842bec63d55b50,0x1001010200110,[.raw 2 0x1f77fd7 12 0x133020137020a0203020008]⟩,⟨2,0xe1fa3b9991db341510,0x110101001210,[.raw 2 0x35ddf77 8 0x12f020131020004]⟩,⟨2,0x1dfce107dab5a2a1d3e,0x1001010121100,[.raw 2 0x1f7775f 10 0x1310203040134022404]⟩,⟨2,0x4958c7f5e923e231e8,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x2c8195263742ba922aa,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1350201370209020306]⟩,⟨2,0x85ac903ffc411611a2,0x1210010001111,[.raw 2 0x1df7f55 10 0x1350203040137020904]⟩,⟨2,0x1216d6295710ab5fd58,0x1001010120100,[.raw 2 0x1f777df 10 0x1310201340224020306]⟩,⟨2,0x7a816aa7b0156ab91c,0x100101210001,[.raw 2 0x37dddfd 12 0x1370200040133020a020306]⟩,⟨2,0x4f5b829341ce74ebc4,0x100101210000,[.raw 2 0x37dddff 22 0x13702012a01290128012701261421141a461601af11]⟩,⟨2,0xbf5e4f89a67e8e9c9a,0x1001010110201,[.raw 2 0x1f775fd 8 0x131020004012f02]⟩,⟨2,0xe50820fdf79b240c8a,0x110101210001,[.raw 2 0x35dddfd 12 0x137020a0200060133020304]⟩,⟨2,0x62ea765dbffdf016ec,0x200101111000,[.raw 2 0x3fdd57f 10 0x1370203040135020904]⟩,⟨2,0x5a919a7030ef9a4f04,0x1000110101120,[.raw 2 0x1fd775f 10 0x1330224020306013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2620.length) := [(0x3472ec8eb3e41089dda,0,40),(0x605f80ada45939d5f8c,3,13),(0x125b9e57ee2cf9e14754,3,14),(0x31a8deffb7011bdf98,13,25),(0x4d8f3da658b0d52980c,13,53),(0x11f27a719e8015300074,14,36),(0x1c4ae198e18109a9e,14,40),(0x376d0a5945cc1e020de,14,45),(0x8d2f1d2932495eba068,14,53),(0x337d1687852d9146fea,14,55),(0x775840be87dbb2c89d0,15,44),(0x321019adbbc3ffcfb6,16,49),(0x4bdcdad4f94220a1f48,17,55),(0x14032303d97e69d6cb4,18,35),(0x43504f90895c8715d8e,18,44),(0x435e9f8718a092aa3de,18,45),(0x475ad8e8bd73575736e,18,52),(0x14d78bd0fa852d19f0a,18,53),(0x5166866aa635ffa8f0,20,23),(0x22fd235306a2c15144,20,27),(0x68e64dd8f4595de4cc,20,28),(0x99ce2398fca1434f46,20,48),(0x444e80cb9b65835650,20,50),(0xaa55dc82827e47c218,22,27),(0x2bb3f65d5c1ec6b1048,22,28),(0x3041fe53f4d0416dea,22,39),(0x5508202dab55b9e72e2,22,51),(0x1daf580d47bc658d626,22,55),(0x19dda2a835e7701e2d8,23,29),(0x18ec3f9fc97c2f360c,23,36),(0x66a389d9ee7cd01f78a,23,44),(0x2dccff3f776ba5b6cb2,23,45),(0x308c5646b72b2fcb88e,23,50),(0x37b52aa0d421c29d33a,23,53),(0x1fb1212ee114b5ce7a4,23,54),(0x181b8d39d4ae353b86,24,40),(0x9a566539d3a453652ec,24,51),(0xf8d0bd7717a73b3680,25,25),(0x1140c525fd76428d3f4,25,53),(0xa13b3df2872f86ce172,26,53),(0x72ce11cdb556776218,27,40),(0x48aafdb9c3fa36126c,28,40),(0x36edc8a3d5d5e123834,28,54),(0x6bfc636cb9c5c0295ae,28,55),(0x27989fe08d29edeb9a8,29,29),(0x2a6328e678fd5884d8,29,40),(0x11dac92a874e807584c,29,45),(0x624a4b1cdbc452e7b6a,29,55),(0x70449cdf3a1f08c8bc,31,40),(0x9492d27b35b0b272f70,31,44),(0x4c6f66214928f34277c,31,50),(0x555f720146a64c558a0,32,36),(0x9fff557447a23daff6,33,44),(0x42ce4e10a172c2ef506,33,55),(0x1ad8a9b2f61fefb2e1c,34,49),(0xb977d5f109cb6843cf2,36,49),(0x72ad943d57535380bc,39,50),(0x760ce6fa15d9b2617,40,40),(0x95859c0c0f66fc0c59,40,44),(0x81135a7b6df8e35f4b,40,49),(0x11db6903da53190cda5,42,50),(0x2a42d262d12bb30561b,43,43),(0x3a42297d804520ec8a7,43,44),(0x6b3f4015ac2ff86c23f,44,44),(0x1079c06eff1d55ad31eb,44,46),(0x2a8fa2eb8fbd072525a,44,55),(0xc8011c0e85c70abb30,46,53),(0x3521b6f956b60bdcef,47,47),(0xa33529dc86547b47dda,48,48),(0x2c8350ae04287156bc5,49,51),(0x19db7317ad4db51abf0,49,53),(0x46b5d211f6b7716eb63,49,55),(0x1574c45eb3010a8fbea,52,55),(0x7accfe23db9aefea95,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2620 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2620

namespace W113Vega13.C00.N2621
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2621
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2621.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,89654,0x110102000110,[.raw 2 0x35dffd7 10 0x1300201360207020306]⟩,⟨2,0x4f31e,0x1001010100120,[.raw 2 0x1f777df 10 0x1330201340224020306]⟩,⟨2,13712,0x1001010101120,[.raw 2 0x1f7775f 10 0x1330203040134022404]⟩,⟨2,99036,0x110101010021,[.raw 2 0x35dddfd 10 0x1340224040133020304]⟩,⟨2,72365,0x110101001210,[.raw 2 0x35ddf77 8 0x12f020131020004]⟩,⟨2,0x23e33,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,79762,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,33275,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,83007,0x1001010110201,[.raw 2 0x1f775fd 8 0x131020004012f02]⟩,⟨2,2804,0x1000110101120,[.raw 2 0x1fd775f 10 0x1330224020306013402]⟩,⟨2,14535,0x110112000110,[.raw 2 0x35d7fd7 27 0x1af326430042901276424281f0a1d0a1b321802ac130136020304]⟩,⟨2,40473,0x110110201110,[.raw 2 0x35d7f57 21 0x5321422021f021e021d021802100a030f11013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2621.length) := [(650,0,0),(2149,0,1),(1907,0,2),(1365,0,3),(1123,0,4),(1564,0,5),(1297,0,6),(1437,0,7),(1092,0,8),(1994,0,9),(1237,0,10),(1718,0,11),(1367,0,12),(674,1,1),(566,1,2),(1518,1,3),(2386,1,4),(1165,1,5),(1532,1,6),(1386,1,7),(1031,1,8),(2037,1,9),(1376,1,10),(1499,1,11),(1314,1,12),(630,2,2),(1534,2,3),(1988,2,4),(1583,2,5),(1423,2,6),(1150,2,7),(2036,2,8),(709,2,9),(1600,2,10),(1403,2,11),(1430,2,12),(758,3,3),(1350,3,4),(1512,3,5),(1544,3,6),(1616,3,7),(1514,3,8),(1536,3,9),(1568,3,10),(1554,3,11),(1536,3,12),(87827,3,16),(53961,3,20),(0x39ff0,3,23),(38698,3,38),(26540,3,39),(0x380732,3,44),(0x17b061,3,47),(752,4,4),(1176,4,5),(1220,4,6),(1372,4,7),(1158,4,8),(1689,4,9),(1192,4,10),(1557,4,11),(1440,4,12),(0x6adc6,4,48),(802,5,5),(1821,5,6),(1683,5,7),(1892,5,8),(908,5,9),(1825,5,10),(1016,5,11),(1543,5,12),(0x59ecf,5,53),(695,6,6),(1527,6,7),(1339,6,8),(2100,6,9),(1400,6,10),(2053,6,11),(1579,6,12),(820,7,7),(1370,7,8),(2087,7,9),(1504,7,10),(1847,7,11),(1626,7,12),(1075,8,8),(776,8,9),(1583,8,10),(1744,8,11),(1660,8,12),(1116,9,9),(1641,9,10),(704,9,11),(1395,9,12),(0x6af16d,9,36),(0x1a5d3e,9,45),(752,10,10),(1865,10,11),(1616,10,12),(0x22208,10,18),(203,11,11),(1519,11,12),(815,12,12),(5295,13,40),(94467,14,34),(12183,14,40),(0x3c235,14,45),(0x31f36,16,50),(0x30480,16,53),(0x481ef,16,54),(38480,18,22),(16345,18,40),(0x2d893,18,50),(88844,18,52),(0x24eef,18,53),(0x3b959,20,50),(4341,21,53),(21475,22,40),(0x1af30,22,50),(0xcd2e9,22,51),(92194,22,53),(0x1d4fa5,24,34),(93833,24,35),(17971,24,40),(0x2b691,24,54),(766,25,40),(98596,25,54),(19825,26,40),(0x3bbfa,26,53),(631,27,40),(17496,28,40),(15979,29,40),(74901,31,53),(88085,32,53),(0x93d25,33,53),(0xceb3c,34,50),(0x8f7cf,35,51),(0x11e00d,35,53),(83604,36,38),(0x84237,36,47),(0x174208,36,48),(0x2bbf9e,36,49),(0xcb302,36,50),(34253,36,54),(181,39,40),(64357,39,50),(19885,40,51),(3056,41,54),(0x28a24,43,43),(0xacf4c,43,44),(0x31e86,43,45),(0x925da,43,48),(0x130351,43,51),(0xb40be,43,54),(13815,44,44),(0x8e411,44,47),(0x2f304,44,50),(0x7b2d8,44,53),(0x9be48,44,54),(0x2d9e8,45,49),(0x9d5ac,45,54),(0x271ba,48,49),(0x4c25b,50,51),(0xa0cde,50,54),(0xfc82f,51,54),(0x3f00d,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1058,![14,-14,14,0,-40,31,6,1,4,-1,4,-9,-10]),(236,![13,-3,-3,0,7,-18,18,9,10,-32,12,-40,-2]),(1169,![29,4,-8,0,34,-40,9,2,9,-22,-10,-12,-13]),(2726,![8,22,-18,0,5,-9,3,7,-30,40,-6,2,-5])]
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
theorem conclusion : AffineWireTree.Solves t2621 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2621

namespace W113Vega13.C00.N2625
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2625
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2625.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x13e05420e8c3ca1d72,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x75f3e84e30b4de0fc,0x110101010021,[.raw 2 0x35dddfd 10 0x1340224040133020304]⟩,⟨2,0xf8eec6733c44f0e84,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201310203020006]⟩,⟨2,0x78134e5fc226d8bce,0x1001010100120,[.raw 2 0x1f777df 10 0x1330201340224020306]⟩,⟨2,0x5ded9e9a67373f0a6,0x1110010200110,[.raw 2 0x15f7fd7 14 0x136013301320222080135020004]⟩,⟨2,0x29aa199b09c60f43c,0x1110010200111,[.raw 2 0x15f7fd5 12 0x1360133012e022208013502]⟩,⟨2,0x5c2597e2b74f20414,0x1001010200110,[.raw 2 0x1f77fd7 12 0x1330201360135012e022208]⟩,⟨2,0x122ef6a23750326c6,0x110101211001,[.raw 2 0x35ddd7d 12 0x1360135012e022208013302]⟩,⟨2,0x164fb5a02e239714e6,0x1102111000,[.raw 2 0x3f5f57f 10 0x1350201360133012e06]⟩,⟨2,0x13d124591f5bbac44,0x1000110101120,[.raw 2 0x1fd775f 10 0x1330224020306013402]⟩,⟨2,0x159c1c97695955926,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1360133012e06013502]⟩,⟨2,0x1eb9e1d192f86bffe,0x111001020011,[.raw 2 0x357dff5 8 0x13402012c020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2625.length) := [(0xd2694dc5481d62aac,0,14),(0x6d128aef269bc3b84,0,46),(0x488770be47fbafe000,0,54),(0x1558216eb1c1ad3fd4,3,16),(0x2eb5e1a34971d3e004,3,45),(0xa5933202cbd7499a88,9,35),(0x9eb76ed6c16dfc88,10,36),(0x14f4745d7bca7307c4,13,13),(0x2a90c6ae742cf1f7e,13,54),(0x1089a516e13c0c2c22,14,54),(0x262b7e740afac674d0,14,55),(0x27f094de267b828bc,18,22),(0x17737ed040deff6d58,18,35),(0x63d9742b6034c65d6,18,43),(0x867ed16f96172e114,18,49),(0x1c1aff5454723a450c,18,50),(0x168ec5d18ececba176,18,52),(0xa71fefb3c659dc390,18,55),(0x25a2ab428aee8306ce,20,50),(0x31f83e4a75c19c81d4,22,34),(0x56b63fd389caaac8,22,40),(0x1f623eca70f945e8,22,42),(0x645b8c1be8193b89e,22,51),(0x4a24905f19d696bd8,23,55),(0x4ccfc7cf6de83b379c,24,34),(0x1f933fd70335b2e36c,24,35),(0x142935f07ad87a9958,24,36),(0x16602f8f02cc003e04,26,56),(0x16ef26ef8ec0e10bc,27,54),(0x8f94736ff3ffde120,27,55),(0x2027acf84d8a750ae8,28,34),(0x864a6257afae9f74,28,40),(0x3f1f00ff9d7e15566,28,55),(0x21d68e06a7fd680600,29,35),(0x30f2cf06fc5e800698,29,36),(0xe51d87af198f7bae,29,40),(0xaa5cef60e28ddf90e,29,43),(0x37a54c88053f9dd50,29,46),(0x158b0c96e21863dd30,29,50),(0x120c0da503e4249f8,31,31),(0x2edf8cd19dbf8f51c8,31,36),(0x2ec6beda8281ae038,31,40),(0x9cdbe0750252a3d86,31,54),(0x11849d8a51f0c4a7d4,31,55),(0x408af42d2afb61108,31,56),(0x31e85aea540cc74600,33,36),(0x758d0f30ba9ecdbae,33,56),(0x685310c930ac375ce,34,40),(0x4d5a93d0ab324dcabc,34,43),(0xc8119668336b36af2,34,49),(0x612075211b88e55f9a,34,52),(0x57a4c19d221a23b8,35,39),(0x8132b2b1abde32e388,35,51),(0x448424538372ab4aba,35,56),(0xf688832e84864c1efe,36,49),(0x23e14758be326acc6,36,50),(0x8777f557e88d3cf15a,36,53),(0x15e06b73b08d0a83,40,40),(0xa900ede56f337d85,40,46),(0xa4177edf00c808b4,40,50),(0x5e5a4eb821c1414d6,40,53),(0x5629369c37b04b879,40,55),(0x237ef147491d097c7,40,56),(0xc1d58e2820ff8df5,42,50),(0x14742833e2e24471d,42,55),(0x3bee081007696bee11,43,44),(0xfa4240591a6182611,43,45),(0x152154b65a86218a5a,43,54),(0x17d32dd38836b5e465,43,56),(0x7bd36a1a08f2051102,44,44),(0x14bfe889f0a0af0,44,45),(0x3b78d75b94453a276,44,51),(0x136c23ba5f9cb0cee,44,53),(0x4414fdd97116851fb7,46,55),(0x564e5d109ab87bc7a7,46,56),(0x1a8807b6888745680f,48,48),(0x4ef6e54416e32e8eb1,48,50),(0xbade163ed81765c83,49,51),(0x3b123433741c208957,53,53),(0x14b78ae181aaf0df07,54,56)]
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
theorem conclusion : AffineWireTree.Solves t2625 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2625

namespace W113Vega13.C00.N2627
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2627
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2627.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x63135624ad9de6a69fa,0x1001010111200,[.raw 2 0x1f7757f 10 0x1310203040130020004]⟩,⟨2,0x17f78114a33a3323b1c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xfece21fab95c0b229ba,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0xbf8baeb0272c248867c,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201310203020006]⟩,⟨2,0x44d810f9e82acdded2,0x110102000110,[.raw 2 0x35dffd7 10 0x1300201380207020306]⟩,⟨2,0x21c3da32260371d37c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0xdd462516f45e94dd7e2,0x110101010021,[.raw 2 0x35dddfd 10 0x1340224040133020304]⟩,⟨2,0xa0c48ba9f0e8f73b9e,0x110101001210,[.raw 2 0x35ddf77 8 0x12f020131020004]⟩,⟨2,0xac3a03ab8027862ceb6,0x1001010100120,[.raw 2 0x1f777df 10 0x1330201340224020306]⟩,⟨2,0x21d9403820a769df1c,0x1001010101120,[.raw 2 0x1f7775f 10 0x1330203040134022404]⟩,⟨2,0x5790ab9db22e844c2a2,0x1001010200110,[.raw 2 0x1f77fd7 12 0x1330201360135012e022208]⟩,⟨2,0x323610b1a2c2e56e8d2,0x110102001110,[.raw 2 0x35dff57 8 0x12f020138020704]⟩,⟨2,0x2fe0b5341d0f57b24e4,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013402]⟩,⟨2,0x999ab419df6cfbf1d2,0x1001012110001,[.raw 2 0x1f775fd 8 0x138020704012f02]⟩,⟨2,0x81f1131d3f8bd9e2962,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1320222020c060135020004]⟩,⟨2,0x15113a75c965dd2ac596,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012e020c04]⟩,⟨2,0x301870a695a2627bfee,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13502012e0222020c06]⟩,⟨2,0x225a34228d7ab83280,0x111001020011,[.raw 2 0x357dff5 8 0x13402012c020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2627.length) := [(0x3e9d70e2461f9b2a078,0,40),(0x14788c2a53d341712e3c,13,13),(0xabb7f9177c22c9b414,13,26),(0xabe59e1d880ea1b8b2a,13,57),(0x18a4014936b316f62dc,14,22),(0x32b6613e1a82c0dfdc30,14,55),(0x40b483f7838f79fce0c,15,43),(0x2e5d344c3e43969d66a,15,57),(0x1acaf27d937f4a611cc,16,22),(0xa4e34a7ddf7446b3fc0,16,43),(0x17ed3f77aee7f2944c3e,18,50),(0xbf19dbebd3b11c134ec,18,55),(0x6381a67d9d9a1853e40,20,35),(0x302b5eb98cd6ec63222,20,43),(0x2ffd735df2da78aad7f2,20,50),(0x9dee5f951715a72b8f4,20,56),(0x73483c6d189c1bf2348,22,22),(0x1a63f198b1f75f6ba790,22,34),(0xd94d499f15b56390da,22,40),(0x1ec0d52755f8abf282,22,42),(0x102872f36e565aa797ee,22,51),(0x174755810b651d62e162,22,57),(0x2957f18d838b265e0af8,24,34),(0x440d06f936d4984e966c,24,35),(0x98cfc312abdd49ec1894,24,36),(0xaccf2039a23e477d4e,24,40),(0x11769ddede264720d0f0,24,44),(0x58e8d60494e97abecc,25,25),(0x7cb06573c26d5c9f00,25,49),(0xb2d01d58282e5e7951a,26,43),(0x3646e9e75dc19e5ce0c,26,57),(0x24e44b99e4e5e1925adc,27,34),(0x1fc5b7c3447d4beeda2,27,40),(0x2968494324b840d22ab8,28,34),(0x82ba783f00f18da9f50,28,36),(0x4efd1d40c9f37418c1cc,29,36),(0xb4c436a44eae7e19f4,29,40),(0xffad28b5ffb987f27d4,29,43),(0x27ae3040a3bf09433f66,29,50),(0x19a600e7193fbefb3862,29,56),(0x1d0da7e651b6a0ccb30,31,31),(0x5ae939397aaea4b7af0,31,46),(0x16c3b953824586427586,31,50),(0x2a095320400871e7315e,31,54),(0x17c76affb69564034f2c,31,55),(0x29dd5ca17416a88b6838,32,36),(0x6da619ccf5ed322cd48,32,55),(0x11600242035bdf29a128,33,36),(0xf86ef532013c016be36,33,55),(0x36f8d96d393067fed52,34,40),(0xd0784bcdb579be93198,35,51),(0x830b4c03615654d29d46,35,57),(0x4a38bde1ae44fe88fe,36,38),(0x156df40e1c93f033164,36,40),(0x415fa23c644ad0d017be,36,49),(0x144d7d148b4377bbace,38,57),(0x20b86057be6318d201c,39,50),(0xea85cc844c078d9f8,40,40),(0x640521bf3b15958bd91,40,53),(0x28ca21b8e5b9ce1abcc,40,55),(0x4079b912cafb90e4b29,42,50),(0x1055ce289445e129dd9,42,55),(0xaed106d0ceea932bdf,42,56),(0x34fd959a4508ab3b7d00,43,44),(0x194f62d20cd88da3a9ed,44,44),(0xcbd4e5bc544cb182b32,48,48),(0x11f5d0fc1ef6e51d4b45,49,57),(0x2c93a1bd8d834aba84e6,51,56),(0x49e02bc431d448f871c8,52,57),(0x352f46cf34f2e57c5d80,53,53),(0x13ed4b84eee1fd4e0f9e,53,56),(0x1e744c54a6b7bd1031f6,54,54),(0x239345aadb84aa773c68,55,56),(0x14b0e4f4fce1637c1448,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2627 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2627

namespace W113Vega13.C00.N2628
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2628
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2628.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1af8132e66526df472ab9ef01fe97a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x82582eb3c9499fb32c7a136ccf7a4,0x110101011021,[.raw 2 0x35ddd7d 10 0x1340224020306013302]⟩,⟨2,0x4d5e8d67aa607d8cc4d3551fb7d2,0x110101211001,[.raw 2 0x35ddd7d 29 0x5390a360535052b012832243c230a220821021f021d0a1c3c19013302]⟩,⟨2,0xa648fbc4442f7c4cdc8a03a300fe6,0x1001010100120,[.raw 2 0x1f777df 10 0x1330201340224020306]⟩,⟨2,0x1572eac248c7a718e072960c7c5460,0x1001010101120,[.raw 2 0x1f7775f 10 0x1330203040134022404]⟩,⟨2,0x10b3135a499dc353184b726f035d4,0x1001010200110,[.raw 2 0x1f77fd7 29 0x1330205390a360535052b012832243c230a220821021f021d0a1c3c19]⟩,⟨2,0x54fd89f41f89fe2b3d7a20854374c,0x110101000211,[.raw 2 0x35ddff5 10 0x1300200040131020304]⟩,⟨2,0xa946d1ff601a0f5e5d5663645fa62,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012e020c04]⟩,⟨2,0xca9a2b64a1d52945b338b79cdf41a,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013402]⟩,⟨2,0x5614b3e3124732c1e4421bb7e48c2,0x101101211000,[.raw 2 0x375dd7f 12 0x135020b0401390222020c06]⟩,⟨2,0x6c12afa1c1d61aaad1d64884e362e,0x1101211001,[.raw 2 0x3f5dd7d 12 0x13502000401320222020c06]⟩,⟨2,0x103dbe7cfab69471bdf980390d561c,0x110101010021,[.raw 2 0x35dddfd 10 0x1340224040133020304]⟩,⟨2,0x19b606e275b68335c17f1097b1fc96,0x1001102111000,[.raw 2 0x1f5f57f 8 0x135020c04012e02]⟩,⟨2,0x1f3f455da8ab90af56a4644a3ef52,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201310203020006]⟩,⟨2,0x9cffd5bf93f34e4222c87f5ec6c0a,0x1000110101120,[.raw 2 0x1fd775f 10 0x1330224020306013402]⟩,⟨2,0xe08620ecae3e5c407fd2d6975c0b6,0x110110201110,[.raw 2 0x35d7f57 30 0x1e353c32192b0128018222181f0c1d0a1a02180a1418100a037819013802]⟩,⟨2,0x1e9671e4ab5f9fb6d4b85ecf5fe98,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0xabe0eae4a9b2fd9c9cdf6a219b98c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013502]⟩,⟨2,0x53e16da6537060a06307720b0102e,0x111001020011,[.raw 2 0x357dff5 8 0x13402012c020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2628.length) := [(0xae4e113808a6fbbc9c2bf50fb1be9c,3,16),(0x125956160c0d6f736275ce9f1e2fe8,3,18),(0x1c928fc699450c1c0242b465ace864,3,40),(0x2a150a3bafc9f700b27a761e32b9958,3,44),(0x1379724ca19792f4625fe089473ecd6,11,55),(0xcb5c2d79677451fe228c54dd141244,11,57),(0x27a0736e156691d94d5d2c5c2b5020,13,54),(0x379bf45680d0988f73910cb05688cc,14,34),(0x4618667c18265839386e1684e27afa,14,50),(0x1680720b47d016418d02f85552f74a,14,57),(0x4f50de0f415d9de06a6a8f58a8cb60,16,43),(0x4b1ef646da73ac9ad2c336742ee78,18,35),(0x26c01fe17255a91b7f4773153ad8a,18,40),(0x31daa45d1beb96f1bddc22f2a6ab56,18,43),(0x12e4a1fb8c26cdd3092f8ce0a9e5a0,18,44),(0x6718fad54a66a3a62345e692839343,18,50),(0xce9abf71b107b01f46ac4c3e99e4e,18,52),(0x48b806c39f582802b7c80c7d4256ca,18,56),(0x3f31aebfcf728eaa1b44cd2f5d1a4,18,57),(0x1085d2673066e5bc4f13a8526bce8,20,40),(0x11f89c394a4586c9b4cfa27592de78,20,43),(0x43666180268c71aca7fd2a7de7351b,20,50),(0x2f6a13445beb8d0361eb0eea9b73a0,22,34),(0x5e1d94c1b764d7339b4e0b9f493580,22,36),(0x233edc74d01a695c540c682ed32f8,22,40),(0x2c0891704d02027dc4c9ea332f6cb2,22,51),(0x14141ebcfbd478e0dedf35714b5971c,24,35),(0x11704d1c606783644793fd65168ba30,24,36),(0x2ad829624669dd445e5ec458d5e20,24,40),(0xa80a1d4f99f42fab5bcc9ee767700,24,43),(0x40a4335cf9d2b349ede354de7c589c,24,44),(0x1d0de7ba336e581468bdf6741cb909,24,50),(0xb04d1d7e71b6412dc64a90be36fc0,24,53),(0x4080f7cba559dd7386006154a0dd20,24,56),(0x41ec81651377bf3bc37505eb1f788,25,54),(0x23b7b9c51fc005f3d809f62a8c0ace,26,54),(0x2bb4004b0c33a2e89768b777dfffdc,27,34),(0x148fcd6f31f237f7174553384fcfab,27,50),(0x4fcbff72c5f375f736851a0b17b20,27,57),(0x1d70dd4520e56e235b635f946d9480,29,34),(0x4fea51954a74126ab69bb27645a84,29,40),(0x3d04a07d69e2f88ea38aace6733a58,29,43),(0x2e9b058cab9b149cd3b6f7b6cdaea6,29,48),(0x197c028fed55483aabd18e3db54e57,29,50),(0x19718df79443dc25163dae3db08c62,29,55),(0xbb2b2f121f538b2f1c61843263a5a4,32,36),(0x7abad9413464fbd4d1e88ace6cb2,34,38),(0x5742fdc4832779710f0e1c7b3a068,34,39),(0x1a3d0e81448e8e85cd59c006db94c,34,40),(0x1c1b29c3791bc7d11ca7e9ff3009f8,34,53),(0x1051bd851461248ce1f2e6b86220c,36,40),(0x70ec100875c5c38bedd9ad3493566c,36,44),(0x44e7e1efaa212e613bca4cfab49a14,36,49),(0x784a35de242ef45e20169a000865e0,36,52),(0xa8f6149db4720f5abb069355401b9a,36,57),(0x1b0f66b3633ce980c4618acab8ac0,38,51),(0xd1e8740a2474742e6ace0036dca6,40,51),(0x58de617602fbc3280f8519cdcda6ee,43,54),(0x3aa04ac6f7ccbbc49f575605a517a1,49,51),(0x8500f00c3afd4dd9cd1496892e5f7,50,51),(0x29407b38fe75037f50e884bb6f1d63,51,52),(0x1d1c14943ae6e0515aa116b4a971a7,51,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x448c0fe84d6fb6e5e2f5b4c93b8c,![0,4,-19,0,12,8,6,-19,18,13,-18,-3,-40]),(0x25daf8d284eb5160d8cf186805048,![2,0,-1,-1,0,3,-1,-1,-3,4,-2,-3,3]),(0x3123cffe273983e52c1dcd867d20,![17,4,-15,-10,-2,33,-9,-15,-31,40,-18,-27,28]),(0x8829d06ca47811a126a5c5f2a3820,![4,1,-1,-4,1,-3,2,-1,1,-1,1,-3,0]),(0x94cf966d60afc9555bbfe8a0e4c,![33,-34,40,6,-36,1,11,40,-10,-25,2,0,-18]),(0x1814889801bb6209b2be57caab06a4,![2,-1,-2,-3,2,-4,4,-2,4,-2,1,1,-3]),(0x135012ae45a9b1caf614ee6be769b4,![1,2,1,0,4,-3,-2,1,-1,-1,-2,1,1]),(0x81afe1fa7a384ec653fd088ccda30,![2,4,-4,-1,0,-1,2,-4,-3,3,2,3,4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 142
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2628 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2628

namespace W113Vega13.C00.N2631
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2631
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2631.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x397a6d53dc7e6a19b6bd4ec6c817bca7c,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c02053905320531052e021c041b0216020e1411]⟩,⟨2,0x10ff1ac70f26c4018f93be98939e15568,0x110101011021,[.raw 2 0x35ddd7d 12 0x1370134012c022408013302]⟩,⟨2,0x1e6c4696103ee86e6a3a34ebe1d07b028,0x1001102111000,[.raw 2 0x1f5f57f 8 0x135020c04012e02]⟩,⟨2,0x346b01c2b717f99f0c2bfec06fcfab32,0x111011000211,[.raw 2 0x3575ff5 21 0x53905320531052e021c041b0216020e1411012c02]⟩,⟨2,0x4906f2fd06d39b4090c6d69f37671734,0x111011020011,[.raw 2 0x3575ff5 8 0x134020704012c02]⟩,⟨2,0x84c77cb9d9deb18420b05cc87ddd27c,0x1001010111201,[.raw 2 0x1f7757d 12 0x1370131012c020008013002]⟩,⟨2,0x2d594f03f3f1c2ba50e4833c96fe2b3c,0x110101000210,[.raw 2 0x35ddff7 12 0x1300201370131012c020008]⟩,⟨2,0x4a76eaba3840e83bf58cb98b1d809338,0x1010110100120,[.raw 2 0x1dd77df 10 0x1330224020a06013902]⟩,⟨2,0x57d434d2f847d92397807510694bfb98,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013402]⟩,⟨2,0x1ea93aad9a592d5c3e92d10f60ffbfaea,0x1001010101120,[.raw 2 0x1f7775f 12 0x1370133012c060134022404]⟩,⟨2,0xe1ab2732ab375430ec93a80ad134cb6e,0x110101010021,[.raw 2 0x35dddfd 12 0x13402240401370133012c06]⟩,⟨2,0x1892a1cc9bfc16acbfb054c13dc4f75d2,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013502]⟩,⟨2,0x56820c8c3b20c69a837699cfc74201cc,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012e020c04]⟩,⟨2,0x33bdd8242fe79fd2af2ad77db26c9250,0x1101211001,[.raw 2 0x3f5dd7d 12 0x13502000401320222020c06]⟩,⟨2,0xfaf30ee6fd96fcb7ac2e51a3dcfd5ea2,0x110101211001,[.raw 2 0x35ddd7d 12 0x1360135012e022208013302]⟩,⟨2,0xb216e8884fea9750847c625f2bad7046,0x1000110101120,[.raw 2 0x1fd775f 12 0x1370133012c022408013402]⟩,⟨2,0x7477c21ed99fa12d5a5c22b49e3af0be,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1320222020c060135020004]⟩,⟨2,0x24499ecfcdbe800eb6e65ec6b144e19e,0x111001020011,[.raw 2 0x357dff5 8 0x13402012c020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2631.length) := [(0x10bfd8ea1e32e24964e744078f02363ba,0,40),(0x24106b0728aa9fc975ff1ccd88187b75e,0,56),(0x28682bb8db481ee5b715dd0ac7474b0d6,3,40),(0x22158bd2f79222d69e7e10900e4396668,14,46),(0x28680fcfee6a9737ef76a23f5bc5b65ca,14,50),(0x131947774451ecc558c55ce10375736e0,16,22),(0x453d91304273ec3773fb0d86748e2cfa,16,43),(0x6fec866a2825fd535f7ae0fdafb5185c4,16,44),(0xee25cfbc479f7b0bf0cde892b54b1d12,16,57),(0xc04cabbf460f9db50ae7455f514746bcc,18,35),(0x22745682e1fb798dba63d42594e50efa,18,40),(0x63318e9cc5797e0150e3bb2fdc61d342e,18,50),(0x2d6321d064a14e4384a37e273e84d2ed8,18,52),(0xb7bc7b989e55cf7b51bfcb288f2335c8,20,43),(0xb0e3e51ec72224bba0cb50f953b25752,20,44),(0x39669112b99c3fa86e15336781d5889a4,20,50),(0xc777fda4abbaed6912568a26fbb225be,20,57),(0x124170b1a39da6aa44f0c5ac7509ff7c0,22,34),(0x20e412553ee674b9343d664bfb9fea4c,22,40),(0x327bb15669215779644375649e1d74b14,22,43),(0x4761d9058537f33a9f98361a63cfc4fb2,22,51),(0x208ad72d7d4327324c421382cb6fed322,22,56),(0x13eb13b5cae09c53bc9ce74bbd73d677cc,24,35),(0x2550560df6f55a925a5291cdf3c9c212a4,24,36),(0x4f317a2018855d28b9007838b1e157dc,24,40),(0x5fd07df667f0f2b23bf657540263753d8,24,44),(0x2b81c07cd8e1d1d8265c47dd64f20daa4,24,57),(0x2357edf09b797ef12b64a27cb2768be5a,27,50),(0x36889eaac162df31f570622974672b150,28,36),(0x2a1b0b3f3fdb82f985995a2b389194378,29,36),(0x816701ccb7f055f80362a4e1b280b9de,29,40),(0x675377e38f252ef8f19479d00e7efc72,29,43),(0xee42d48dce7e78618d22f619c6f46424,29,50),(0x6791f79439486cde16d83125e71b5b0be,29,57),(0x2126d341b3994576791472beddad6c138,31,34),(0x11949c65e1e40cd5a27c95f341eb12d60,31,48),(0x6349f92545382c0042121f4229f3c56b4,32,34),(0x13ddb62cf16e8692529ef0dc21220c18dc,32,36),(0xd5e6e623bd88c084b6b6f631ee38760c,33,36),(0x61ea752afa2c365c8e1dec1a2a20d96a,34,39),(0x19ff943c13e36419c72752cd71931ebd2,34,47),(0x4d49946115a7606a6e266d264e7287ff8,34,53),(0xbd5bf26e48fbd0312d15022daa976fff8,34,55),(0x191269667488d545d70c0eff601f907dea,35,51),(0x208ff13882e0f3ea25c1ce089e078e37c4,35,54),(0x90700017480f77349fe55b3caafa6076a,36,43),(0x66a8940bbc3c3fecbd368e62065073898,36,49),(0x25471a24c5ae642353dcc703a0acb6d598,36,52),(0xa32e8f18bba31db8ed93a8c9a46091abc,36,57),(0x106c41e670951597d38ed0fb5993f88fe,40,44),(0x616e557e41ba46f6338458c9d3accb2,40,57),(0x5e2fb30779e6dfe7f0cc8ae488c037889,43,48),(0x5b860d881bce48b32e9a97a802bda6e57,43,55),(0xb62fee8d0f639cfea62f27684b918d4d4,44,44),(0x2f99d5a4f975b54e879d206c8a8049651,44,51),(0x2468e04a979e79d421ea09c8036a02b719,44,57),(0x76b87d05e2a35b5b163d14ee88c1ef76,45,54),(0x4590e28970d19ee27d65fc551f8fd15da,46,54),(0x2d2436bd1bf01b870f2ca6394e5d6bf25,48,48),(0x138ee6cc0a5d25c4fd5e74bec2cfbd54c,48,54),(0x3ea1ed8d0da8605adeda7229846610426,49,51),(0x35c5d2a249bf98c68c35ce1cf911d604d,50,54),(0x8b2ab755e03ebd4192e56c95232c64f00,50,55),(0x290b6ef9ea76bd3d4a0da09b1f4a139c,53,54),(0x57015df4499a780e7498175c7dfd64468,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x722a2662bf5a9825228de28e4323f3b4,![4,-1,3,-1,2,-2,-2,2,-3,-3,0,3,3]),(0x1dbb6d0b511329cad865a14ed3b67e808,![1,0,0,4,-4,1,0,3,0,-1,3,-2,1]),(0x151d26cca2360afb109b7ee7c909a6034,![1,2,1,3,2,-2,-2,2,-3,-3,-1,1,4]),(0xd4154ffd2a05166c9f09a39eb4f9064,![12,8,4,-12,-5,-16,4,8,33,-40,14,3,-10]),(0x1853f4bd28c592089d6122ba05b5b30,![22,-22,35,-40,-18,-1,-4,-5,-6,-9,38,12,5]),(0x42336a06379f950b136ccb413520930,![31,14,-18,-23,5,0,4,2,-4,0,-16,-15,40]),(0x8262be780570cc01f25d7a5246201aa8,![0,1,1,4,-2,0,-1,3,-2,-2,1,0,3]),(0x22c74492a91f5bb9a39872ad50b4604,![24,33,-19,-13,-36,17,-5,32,-18,24,2,8,-40])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 154
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2631 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2631

namespace W113Vega13.C00.N2632
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2632
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2632.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3bfdaa6ddd9ecc4,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c0205370535053405310a2e052b041b0216040e1913]⟩,⟨2,0x4872f4637534534,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x18775f338e1e604,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x1a78f5ecc953800,0x1020110101100,[.raw 2 0x1fd775f 10 0x1390137012c06013402]⟩,⟨2,0x34a316351582120,0x1001010200110,[.raw 2 0x1f77fd7 12 0x1330201360135012e022208]⟩,⟨2,0x3b7939cecdcf93c,0x1001010100120,[.raw 2 0x1f777df 12 0x1330201370134012c022408]⟩,⟨2,0x581394468ce678,0x1001010101120,[.raw 2 0x1f7775f 12 0x1370133012c060134022404]⟩,⟨2,0x11dec3e65ead508,0x2010110101100,[.raw 2 0x3dd775f 10 0x1390137012c06013802]⟩,⟨2,0x7cee9062c0d340,0x110101211001,[.raw 2 0x35ddd7d 12 0x1360135012e022208013302]⟩,⟨2,0x32d9768ade5258,0x110101000211,[.raw 2 0x35ddff5 12 0x13002000401370131012c06]⟩,⟨2,0x2da2a22490cd348,0x110101010021,[.raw 2 0x35dddfd 12 0x13402240401370133012c06]⟩,⟨2,0x21c2bc002127418,0x110101020011,[.raw 2 0x35ddff5 12 0x13402240401370131012c06]⟩,⟨2,0x3149d70495d2330,0x110101000210,[.raw 2 0x35ddff7 12 0x1300201370131012c020008]⟩,⟨2,0x2d13fa4b0d15b04,0x2101001010011,[.raw 2 0x377ddf5 10 0x1380201390137012c06]⟩,⟨2,0x1807d55fe8b6394,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x13901380135060137012e012c06]⟩,⟨2,0x3b569c258a21044,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012e020c04]⟩,⟨2,0x1bb3dce5f770f8c,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020135020c04]⟩,⟨2,0x1e36980a022f2c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x920546b739f27c,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1320222020c060135020004]⟩,⟨2,0xf3229423f55950,0x210110101100,[.raw 2 0x3dd775f 10 0x1390137012b06013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2632.length) := [(0x3901102b73330c,0,43),(0x6ac267677509f30,0,54),(0x844bd40e6788ba2,11,46),(0x14ecd89603ee624,13,55),(0x11a6cbfa9156aa08,14,34),(0x4bf0507fa43d030,14,46),(0x264d1b9394b12f4,14,56),(0x29130c11d7a3ff0,16,22),(0x58591867962f4b4,16,44),(0x3ea05abd4341624,16,50),(0x3b798b8bafc0c288,18,35),(0x6da3fe8a7f002c,18,43),(0x4acb63f48d19ce8,18,50),(0x5d476dca616cfa0,18,53),(0x4b7b9ef98274ba8,22,34),(0x13b452baa801ff4,22,50),(0xfb791f4f86bd8c,22,51),(0x1ce345ccf05f30e,22,55),(0x53926532274e08,22,57),(0x3165878790f88438,24,35),(0x2681a5b8642d0fe0,24,36),(0x166127ef5e55538,24,40),(0x16c0c63723770a68,24,44),(0x31f313a2067dc2c,25,43),(0xb6e805acd38b068,25,55),(0x273415a8a034a80,26,43),(0x21e6e73a4c3165c,27,50),(0xaa42a0b1f51e340,28,36),(0x14c1fb30ca944ea0,29,36),(0x15528a6b89084d4,29,40),(0x4af31710b183a6a,29,43),(0x97dcebd5da33a98,29,53),(0x1966e118d7c2ce0,31,31),(0x78ef211768a6d48,31,43),(0x1546c3a82e04998,31,50),(0x1026a8c03faa4f18,32,36),(0x76fa106ba87a7fc,32,55),(0x624e695de413a9a,33,43),(0x19873fa38faf48,34,38),(0x8f006ea03c7fb8,34,40),(0x16003cb013019d14,35,51),(0x151ae0730e6c5ca,35,55),(0x42ff3f0d3f424924,35,57),(0x7b57a1625cfa4,36,40),(0x54986dd9b7fbb4cc,36,46),(0x306ae2f870d819b8,36,49),(0x166d8fe22d2b2244,36,53),(0x8dfa351cad11aa,40,43),(0x5ef118ef823e19,40,55),(0x32ca81d2478d32,41,43),(0xeef3d054357fd7c,43,43),(0x1cde68623eacb83c,44,56),(0x56956de3faa45e1,45,55),(0x17208e310754144e,46,54),(0x3e1b055108251d1,46,56),(0x1fec79f1c4598d7d,46,57),(0xf933360febbfbea,48,48),(0x155c1bb7bee37c42,48,53),(0xaeeeda94faa386a,48,57),(0x2e1697ece1db3ee,49,56),(0x8840b5462bb0d2a,50,51),(0xaa64e6eedb3c29c,50,55),(0x23df7c31bfc93d10,50,56),(0xbed234e5661be1a,51,52),(0x537b89613693bda,51,53),(0x186da72ea119724,52,55),(0xd61a95485bc6046,53,57),(0x1cd3b8da43f6bdfc,54,54),(0xed4936669b11a34,55,55),(0x1e8c5703b486916a,56,56),(0x1cf08944cb2062e,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2632 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2632

namespace W113Vega13.C00.N2633
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2633
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2633.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3969b6fa2d562dc53ee,0x1020110101100,[.raw 2 0x1fd775f 10 0x1380136013306013402]⟩,⟨2,0xc7990bcc0d045cc510a,0x20110101100,[.raw 2 0x3fd775f 10 0x1380201360134013306]⟩,⟨2,0x50ff3d8f50a9d8b6752,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13802012d020b020006]⟩,⟨2,0xce83af7e8017adf0b84,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020a380f370a31052e0a2b0221061d0419080d1e13]⟩,⟨2,0xa45d1f4d3abab4f96ce,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c0205370535053405310a2e052b041b0216040e1913]⟩,⟨2,0x3aa5c938d3d7079493a,0x110101211001,[.raw 2 0x35ddd7d 29 0x5380a360535052b0128322446230821021f041d081c0a003c19013302]⟩,⟨2,0x42415e6e8f552250a72,0x1001010100120,[.raw 2 0x1f777df 12 0x1330201370134012c022408]⟩,⟨2,0x6894b6afa32d8cbd4fa,0x1001010200110,[.raw 2 0x1f77fd7 29 0x1330205380a360535052b0128322446230821021f041d081c0a003c19]⟩,⟨2,0xb6a9b91c6287e22ddc4,0x1102111000,[.raw 2 0x3f5f57f 10 0x1350201360133012e06]⟩,⟨2,0x3a59026297b205e8620,0x1110010200110,[.raw 2 0x15f7fd7 14 0x136013301320222080135020004]⟩,⟨2,0x15f62c8b9e1374e310,0x1110010200111,[.raw 2 0x15f7fd5 12 0x1360133012e022208013502]⟩,⟨2,0x4f85f56b53d38cdf18,0x110101001211,[.raw 2 0x35ddf75 8 0x12f020004013102]⟩,⟨2,0x1c2e5b9c4b2139930,0x110101010021,[.raw 2 0x35dddfd 12 0x13402240401370133012c06]⟩,⟨2,0x9873f2919f783d6342c,0x110101020011,[.raw 2 0x35ddff5 12 0x13402240401370131012c06]⟩,⟨2,0x41ddabebc0890043e2e,0x111011000211,[.raw 2 0x3575ff5 23 0x5370535053405310a2e052b041b0216040e1913012c02]⟩,⟨2,0x6a39c4a86c83f7f3fea,0x110101001210,[.raw 2 0x35ddf77 8 0x12f020131020004]⟩,⟨2,0xb446ce4c5f59698884,0x1001010111201,[.raw 2 0x1f7757d 12 0x1370131012c020008013002]⟩,⟨2,0x41c506d40e392d7180e,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1360135013306012e02]⟩,⟨2,0x39c98bfe05a89d0951e,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0201360135013306]⟩,⟨2,0x3338bd326bcd562ede6,0x1101001210011,[.raw 2 0x177ddf5 10 0x12d020b020006013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2633.length) := [(0x14b94bdf3fb8b311ddbc,0,14),(0xcf6669fbeafe790c48,0,40),(0x615bef3c3b660e9b4a6,0,42),(0x20157467fc69b430f80,11,26),(0x760618680ced491e088,13,54),(0x11c8b256bcc7a6ce5104,13,55),(0x5960b1aa5446304cd64,14,14),(0x778f78e2586ea2e5a,14,40),(0xa1c7578606393a58c8,14,43),(0xa16e8da9c49ac7f6176,14,54),(0x783f09166d83b77c946,15,43),(0x3f764f27c1264261bd4,16,22),(0x26f0d2de2108d279d00,16,35),(0x2206b61d6fdb1a7db8e,16,43),(0x2199256c9e669529b97c,16,44),(0xd1c67df93fa17209c28,16,50),(0x8fdc076b38ae6c20198,16,52),(0x3e1cd03178046e84d6a8,18,35),(0x163a97754579b841d442,18,43),(0x307862059a7dcf1d4fa,18,44),(0x1fc7854f156102a1b10,18,46),(0x4b48ca8b387b61167c0,18,48),(0xe16a73288f5ef2745d6,18,50),(0x2fa723e3c45b247c949a,18,53),(0x103706cd056ae8eedb6c,20,35),(0xee1e844cce866ae0a4,20,50),(0x240fb886ba9ab178860,21,36),(0x149c7d02603ed9045de6,22,43),(0x11c1996b58b803da37ca,22,55),(0x1d4bf027425d6e8ce9c,24,25),(0x69c343d9d16512154cd8,24,35),(0x3b790eb538194e62be8,24,43),(0x22ec678dfbafd883d4d8,24,44),(0x3f44018f33aee78edcc,24,54),(0x17547722d7402b88db3a,25,51),(0x2b8429e54f45d0df45e8,26,36),(0xfa26e0dd3bff6288f22,26,43),(0x11928e9f4d9d9a6ed0c8,26,54),(0x19320f7a88a3465c9d0,26,55),(0x162aa5d2c89670432af0,27,35),(0x17dd00277e935808526,28,55),(0x3bfe84adb0ac341108,29,29),(0xeddb08872bd4b6294e,29,40),(0x63447bdea1ecd4d8c6a,29,50),(0x142f3f3128f3525bca9e,29,53),(0x42792fae2420c9bf476,30,55),(0x69d52291dbe1af6c2fe,31,43),(0x5f296e8fa6e0d6602734,32,36),(0x948036a479e2b7366a6,32,55),(0x87d2cf251c91c27bb0,33,54),(0x1cdae6ec6edef584589c,36,49),(0xad16a7702229e6c4d89a,36,52),(0x273fe8e642a813f987,39,47),(0xaf7847ac22484b82b,39,51),(0xc8cac915d54946dea0,40,43),(0xe9823d2cb60497eb77,40,44),(0x1fff3188e54c64b36c2,40,56),(0x2d6258626f081dd6b48,41,55),(0x14668d3264ab9bad63c,42,43),(0x9238c3c38ae5c7767b,42,48),(0x227267f1dcc7c202e04,42,56),(0x168d2929bd24370386c6,43,43),(0xf8a85a7146b6041b03f,45,51),(0x9aa6a987b863ee4385a,45,55),(0x5907de24a424809f8178,48,48),(0x110a2eec26bf99cd597d,49,54),(0x16778a23ee6bacaad7d1,51,51),(0xdf67319c2106f72e3fe,52,55),(0x46ab965220646035cfea,53,56),(0x33b88cbcd5fe23f72d17,54,54),(0x4cb3509e6105b785fa90,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2633 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2633

namespace W113Vega13.C00.N2636
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2636
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2636.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x11c64c8c2fe99e2e0,0x1001010101120,[.raw 2 0x1f7775f 10 0x1330203040134022404]⟩,⟨2,0x38b3dceab41a8f2460,0x1001010100120,[.raw 2 0x1f777df 10 0x1330201340224020306]⟩,⟨2,0xb898c5648cdc65e20,0x1000100111200,[.raw 2 0x1fdf57f 17 0x12c02053605340531041f021c040e0f0d]⟩,⟨2,0x372e9ece5597304c00,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x1bbbe91a46f6c8bc80,0x110101010021,[.raw 2 0x35dddfd 10 0x1340224040133020304]⟩,⟨2,0xa6bf833a91ce876c0,0x1001102111000,[.raw 2 0x1f5f57f 8 0x135020c04012e02]⟩,⟨2,0xde0afcf4980763f40,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1320222020c060135020004]⟩,⟨2,0x143e234e04541f6be0,0x1000110101120,[.raw 2 0x1fd775f 10 0x1330224020306013402]⟩,⟨2,0x6c32455d844372840,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201310203020006]⟩,⟨2,0x7c4dbb1fc4247e300,0x110101001210,[.raw 2 0x35ddf77 8 0x12f020131020004]⟩,⟨2,0x161c4e9103d966140,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013502]⟩,⟨2,0x455ac6c77d87189d80,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012e020c04]⟩,⟨2,0x64de9dd7d78354880,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13502012e0222020c06]⟩,⟨2,0x4eaa17ac88fff7e0,0x1101211001,[.raw 2 0x3f5dd7d 12 0x13502000401320222020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2636.length) := [(0xd65f008bf5e6e86cc0,3,24),(0x4f85fa40c41c97a40,3,39),(0x4062bdc5183c5b3cc0,13,13),(0x115d4d64dbbb20cb20,13,43),(0x1a740713174998bf80,13,52),(0x58017d3f189b26880,14,14),(0x4cd61a19d45c716a60,14,55),(0x1c3ec2a17c59f0c320,15,43),(0x1fabd67045e1291d80,16,50),(0xc637b02e451d053ea,16,54),(0x27740f183ce18d0fa0,17,44),(0x1c8b8a6344a35c5c60,18,55),(0xfdeb0365ca76afe0,19,40),(0xa210c357c7eebfa480,20,35),(0x1df04d6eed3a0a1c0,20,40),(0x946e9ccb383090e60,20,43),(0x23efe649e692833440,20,50),(0x1bc1eefa93ba8b28a0,21,55),(0x364cf7dd2bf1f1980,22,22),(0x76b410ced014d6f1c0,22,34),(0x564f07275da5554840,22,35),(0x34476702dc7db74e0,22,40),(0x50fd242dcb3e826280,22,51),(0x1fbf58eeae1ad1a260,22,55),(0xfdeb0365ca76afe0,23,40),(0x149ac1e2423e9ae0ec0,24,35),(0x277ede70cdf29f4d6c0,24,36),(0xff736680e5bc38160,24,43),(0x8dc97a1885d6b28e0,24,44),(0x440fae278dc2ee3a6c,25,54),(0x1255f8ece87d9d960,26,40),(0x4a762faa7503d08e60,26,44),(0x4fd26d0b26a05daa0,28,40),(0x5b28ca9f8bb7e1a272,28,54),(0x6d5ec76d5644e833c0,29,36),(0x17deb15f24adf3cae0,29,43),(0x274de50a98d893ec40,29,50),(0xa8f2a2800e8e4220,30,40),(0x1cfff44e54dea8aa6,30,54),(0x1692b6955567a72680,31,31),(0x4627a265af01b4460,31,40),(0x10153f6a1f4e686a0,31,50),(0x26e5231f8b6a53089c,32,54),(0x19e308048f37aaec20,32,55),(0x1b893cef0b0c79a0940,33,36),(0x1847f162ae8c9716360,34,43),(0x174311722ce2700660,34,52),(0x728ff1f675cb84220,35,39),(0x976abd5ee3288b4172,35,54),(0x68db68bba31c8ed3c0,35,55),(0x29e5480c53807fe9aa0,35,56),(0x81040cbed6d82a7ce0,36,49),(0xd46015a6a7cd8d3180,36,53),(0x29c3a829e76c742d0,38,44),(0x4aa3758a21f0c4e0,39,44),(0x89d55b7152eeaaf0,40,41),(0x32ccd44317f4e1eb0,40,43),(0x88397577d04a27870,40,53),(0x84c6ff49184699ed3,40,54),(0x85217ef7b764db900,40,55),(0x52a0b08b8f3659886,41,54),(0xab63c9b3b3c7e7e20,42,50),(0x2e09528bb532b5dea,42,54),(0x90fdcb07d3fe4aea0,42,55),(0x3851c42f5c12f64cd0,43,44),(0x5d4a1426e663ef4760,43,45),(0x77cef3f9627a049b40,44,53),(0x31afa04dd4b6f52e90,45,53),(0x1d46a9a06d248c24ab,45,54),(0xc84d56840b35609740,46,55),(0x49e72056f78e97dc30,46,56),(0x64f544838b802a020,48,50),(0x77fa961ea899ef23b0,49,56),(0x587dbb42d677ce4bf0,52,56),(0x3421eea8d53e1efa40,53,53),(0x9afb9efad76e301995,54,54),(0x29555c95ecf48ce379,54,55),(0x1fb37ad5b9d144490,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2636 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2636

namespace W113Vega13.C00.N2638
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2638
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2638.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x3e5cdea740b47e7ed85a0,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x5c1da48897080e816a88,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x137020904012e020304]⟩,⟨2,0x4713a233eacf4759897c,0x110101001210,[.raw 2 0x35ddf77 8 0x12f020131020004]⟩,⟨2,0x336a047d3752f4a521dc,0x110101001211,[.raw 2 0x35ddf75 8 0x12f020004013102]⟩,⟨2,0xbbe592aac02d1611cdfc,0x110101010021,[.raw 2 0x35dddfd 10 0x1340224040133020304]⟩,⟨2,0x2da610c61cd318e6d4f0,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013502]⟩,⟨2,0x104783ee876f035ed0a30,0x1010010200110,[.raw 2 0x1df7fd7 21 0x138020c0405360534052b021f021c021704120f0f]⟩,⟨2,0x8883c476f529b4f116f0,0x1010010201110,[.raw 2 0x1df7f57 31 0x138020c02030614371e3605351e2e0a2b01280c1d021c021710120a003217]⟩,⟨2,0x9736569c8ccf10bf0eb4,0x1001010100120,[.raw 2 0x1f777df 10 0x1330201340224020306]⟩,⟨2,0x1589c8e2b8d4c3c4fe0,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13302053805350a340a2f052c052b01281424142302211e001917]⟩,⟨2,0x3de352a2d9067decac0ac,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012e020c04]⟩,⟨2,0x1df69d3f60f8e441b14d4,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020135020c04]⟩,⟨2,0xe4d32dc14349d49fb1b4,0x1000110100120,[.raw 2 0x1fd77df 10 0x1330224040134020304]⟩,⟨2,0x1230e349adbe793f7030c,0x1000110101120,[.raw 2 0x1fd775f 10 0x1330224020306013402]⟩,⟨2,0xf2ad743eb4a5f9c28574,0x1001010110200,[.raw 2 0x1f775ff 8 0x13102012f020004]⟩,⟨2,0xb3ad6ea285aff095b9f4,0x1110210000110,[.raw 2 0x15f7fd7 10 0x139020c040135020004]⟩,⟨2,0x3339f1994e9bc6f2fdc,0x1110210000111,[.raw 2 0x15f7fd5 10 0x139020c020006013502]⟩,⟨2,0x5a1663ce8cf1a0db8b68,0x110101211001,[.raw 2 0x35ddd7d 27 0x53805350a340a2f052c052b01281424142302211e001917013302]⟩,⟨2,0x53a9a86cafc5051d1d48,0x1010010200111,[.raw 2 0x1df7fd5 12 0x138020c0200060135020b04]⟩,⟨2,0x13f7a64b96380e2cebe50,0x110110000120,[.raw 2 0x35d7fdf 10 0x13902012d0203020006]⟩,⟨2,0x3317d9c91c0b52bc540,0x1201111000,[.raw 2 0x3f7d57f 10 0x135020139020c020006]⟩,⟨2,0x1091db0451754f7554440,0x101101210001,[.raw 2 0x375ddfd 31 0x14371e3605351e2e0a2b01280c1d021c021710120a0032170138020c020306]⟩,⟨2,0xd1ef1699014284f6bb0,0x101101211000,[.raw 2 0x375dd7f 12 0x135020b040138020c020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2638.length) := [(0xd5e15a0aa9b24e83746e,0,40),(0x2ab9f5b7ffbcde9fbc6c0,3,16),(0xa355d732e1ceb345765f0,3,20),(0x186fdf74ef4a9f90f67c,3,39),(0x47107d24e075e4b821948,13,13),(0x134e40faf8c385c304d10,13,22),(0x1c0cfb75ec15035651640,13,44),(0x29f5f2d860387ede2ddf8,14,14),(0x1d0b8bd37871cee3610e8,14,18),(0x5d21e4f6253a268abef54,15,44),(0x36878a1659d68081cdb0,16,22),(0x1f2b32fbfca2da0cf2040,16,44),(0x15c9ea2f1225d8cfb8adc,16,49),(0x2030b692bcb50823d16b4,17,55),(0x7a4d7a92639437a209474,18,43),(0x1df533569c3b8c4f49ca0,18,52),(0x50173e5dde267fe1d1d44,18,53),(0x1556ef569842b8e763150,18,55),(0x2014ddcb0820adfc42760,19,55),(0x27a36035140a39ebc4d08,20,43),(0x2495c567485179a11589c,20,50),(0x8764d3dca7a30755fbce0,20,56),(0x30cd001b7bd79e1766450,22,35),(0x16d6071490d0d63a6ab6,22,40),(0x21be2cd13c6c9b2a0e64,22,50),(0x1317c9fc65d97fd5ba36c,22,56),(0x5f251940ca6063fd5810,23,56),(0x8949d31ac790d3e6695e0,24,35),(0xd2e012e403a5ea1ed76c,24,44),(0x9fbca92b6de5c461ec75c,24,56),(0x6683b2f1e95de1fa9710,25,54),(0x42d40fcd6aa4797832c4,26,26),(0x1d622da973c09a34e3900,26,34),(0x2e0e27c62caaa7a172e94,26,44),(0x5417df30c9e27669d50f4,27,55),(0x561169f255bdf16aab58,27,56),(0x1b261b757cc67270d014,28,40),(0x29e1ce7feacc0c8d71ac0,28,43),(0x5cf5cc826c1b8621174a,29,40),(0x1d68e555a5cdaf3909354,29,43),(0x3afb7f08049c5c96f53d8,29,50),(0x6177ea92f8b080d084c14,29,56),(0x3295c442d32941c7a5300,31,31),(0x801bab1086fdc6df0f1e,31,40),(0x830b58853a49ae30a0e78,31,55),(0x3f6527c4f07e97a4717a0,31,56),(0xeed68c29c9f6233f1948,31,57),(0x16cda9fe8d2e448d19f7c,32,54),(0x5db23b7aa66f8a7543568,33,36),(0x4c294dab87fd8bd2efb8,33,55),(0x30ded7dd83480fb551270,33,57),(0x2fac950cffce2ae6341e,36,40),(0x884ed07276c27fdb3b3e,38,44),(0x7592e2e1a5b2b8eb2b8,40,40),(0x1b4a07557b074237f40,40,42),(0x91320b6e8c829f6d1d70,40,53),(0xca377c19b9b32a880df9,40,54),(0x1ffecb5ecc4503e72f59,40,55),(0xc29e90af0a3917f0509,40,56),(0x587a2d7f08a7e4b7f12e,41,56),(0x458eb8b1194363125cca,42,43),(0x11532369ca75cea6ce08,42,50),(0x466f874bf817935cc0de,42,54),(0x4dc7fcfdc3f6e7af2168,42,55),(0xa0418db13105611721c9e,46,57),(0x4c148af490c22e7b1dc59,48,48),(0x23a9bd1ac684eb74565b8,53,53),(0x92fb1df242f57cf0ca00,54,54),(0x3810389a2b138c90c870,54,56)]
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
theorem conclusion : AffineWireTree.Solves t2638 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2638

namespace W113Vega13.C00.N2640
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2640.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xef19c72508e4172b68b4ff4,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x2bc43ffcf8ce601f2e407c6,0x1000100110200,[.raw 2 0x1fdf5ff 21 0x1370205360534052e021f021c0218040e1e030f11]⟩,⟨2,0x8893314ccc909f058938ca0,0x1001010100120,[.raw 2 0x1f777df 10 0x1330201340224020306]⟩,⟨2,0x13b19d45ddb32c306cee118,0x1001010120100,[.raw 2 0x1f777df 10 0x1310201340224020306]⟩,⟨2,0xb86a2d446c9edab94026d6c,0x1001010121100,[.raw 2 0x1f7775f 10 0x1310203040134022404]⟩,⟨2,0x9a249709a1e065b98052428,0x110101010021,[.raw 2 0x35dddfd 10 0x1340224040133020304]⟩,⟨2,0x60ddda9ee43a5eeb9de7f22,0x1010010200110,[.raw 2 0x1df7fd7 21 0x138020c0405360534052b021f021c021704120f0f]⟩,⟨2,0x45b82e76ea78e919d22dba0,0x1000110100120,[.raw 2 0x1fd77df 10 0x1330224040134020304]⟩,⟨2,0xc80a7336009843c84e39a5c,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012e020c04]⟩,⟨2,0x796990d2520ce8257d1bc3a,0x110102000110,[.raw 2 0x35dffd7 8 0x130020139020704]⟩,⟨2,0x2253ed0b14f113735fc3622,0x1001010110201,[.raw 2 0x1f775fd 8 0x131020004012f02]⟩,⟨2,0x44243c96761d386aaa33286,0x110101001210,[.raw 2 0x35ddf77 8 0x12f020131020004]⟩,⟨2,0x1f3e37816d48855c9e6e36,0x110101001211,[.raw 2 0x35ddf75 8 0x12f020004013102]⟩,⟨2,0x275648a47dc4e9b388b0d4c,0x1110010200110,[.raw 2 0x15f7fd7 12 0x138020c020b060135020004]⟩,⟨2,0x60888ca03d58c9fbaac8124,0x1200110101100,[.raw 2 0x1fd775f 6 0x13a02013402]⟩,⟨2,0x1e15f5d0acc2ed016fd3ffa,0x1010010200111,[.raw 2 0x1df7fd5 12 0x138020c0200060135020b04]⟩,⟨2,0x1008284b0ebb613f616c622,0x110012000110,[.raw 2 0x35f7fd7 19 0x1320205390537052f021d0417021602120f0f]⟩,⟨2,0x42f50f158112b2cde256830,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020135020c04]⟩,⟨2,0x4c356ebea1c85cef3b7b372,0x101101210001,[.raw 2 0x375ddfd 31 0x53914371e36192e0a2b0128021f0c1d021c02170e122d170138020c020306]⟩,⟨2,0x2724c75e2d25759cec88ab4,0x111001010021,[.raw 2 0x357ddfd 10 0x1340201330224020306]⟩,⟨2,0xa36cef2bdb84e406ff6bdc,0x1100110201100,[.raw 2 0x17d7f5f 17 0x13a02053905380220041d021902160a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2640.length) := [(0x10e4497102233d34ddb47a34,13,13),(0x8cbc9c191271f7337d52960,13,22),(0x8033abfd436995a3478f8ec,14,14),(0xae0b620066eb8b9ba8af4cc,14,56),(0x1812e4c3bbdc5b7b2354f50,15,31),(0xe15f0d93e531ac9126ac226,15,44),(0x95299416cd3ec1c7a7a6cd8,15,58),(0x23b661a0d1330e7e7891330,16,22),(0x70a75f22f8dcc3029860a68,17,55),(0x50cef0610eb674e8014f9e,18,40),(0x3e432aa8e29bd199575bb2c,18,54),(0x2a427576a6f3f0f8e5679b8,19,43),(0x50b502e275f3b8029af3fee,19,54),(0x5f91bae0f2eea91c3026c,20,40),(0x1c2e4541874d4685810c1334,20,50),(0x2dc58620b04512aafd501a6e,20,56),(0x68ffbc7940a320127cdaad0,22,22),(0xd2767d7f9855f83ed40fb0,22,40),(0x1dc617f3e598e7b8ab598e4,22,56),(0x1219b4425068d400151d596,23,40),(0xb5ee5b67184f07099acd2c,24,40),(0x132826e6daba8d508714d1e,24,43),(0x5923923fdce7ac721f42f4e,24,54),(0x3285b94cd36a65b86166c90e,24,56),(0x2b0f815a55e36e227347af88,24,57),(0x145fcfca1528ce59d7c4eaa,25,49),(0x3300eebdd55e223746a6244,25,54),(0x6297e1dd5c3355fc339f0f0,25,57),(0x8764c77340ff1e9a2bd840,26,26),(0xdd74479e71e69da089e1a5c,26,55),(0xea903a56fb0fc0c936eddfa,26,57),(0x30d5575a4bb36b11aee6ca44,26,58),(0xd28bcad6ef573c9c92237b4,27,55),(0xb54b7123227b50566d1fd00,27,56),(0x9fdb5401afa9851146c66ea,27,58),(0xb7cb766aecfcfe40278476,28,40),(0xb22b60fa93c2fa7a9e244f2,28,55),(0x3300eebdd55e223746a6244,28,58),(0x7eaf5b84272dd67087e1a60,29,29),(0x342a6ea90df82cb3d70ad00,29,32),(0x208a2bf91af8875462fe9ea,29,40),(0xb98733d64281a473b0fe934,29,50),(0xd4ec2cd03a9f71ad98e01d2,29,53),(0x9e10a1fef0ddc5087b1e728,31,31),(0x10289a8aa5f7d993bea982c,31,40),(0x62b9526b4a70ad9dbac07ac,31,55),(0x17a6bbfa48b9c3d8ddf1c8e,33,44),(0x1fdcaeb706e7e21639fb1aa8,33,55),(0x3cf7b4775168c36cc4555b4,33,58),(0x646fc70c769807b2b56c702,36,38),(0x4e635e1ee6fa603fb8dd1e,38,55),(0x61d4dc8e93e32ebe06957d4,38,58),(0x21476fa76252f86ac01934,39,47),(0x18c6b695a58d268dc096cc6,39,48),(0x85bd691271429f0c2ab52f,39,50),(0x444c0fb6a10788e52b314aa,39,57),(0xadcd877933595bca5c6ae,40,40),(0xe60aedd654cbcac7468b8,40,42),(0x1ca75d6055c575d4ffc3b18,40,53),(0x4ec8eddaaa609002048414e,40,54),(0x525caa6d8b8d1c3fe1fb5a,40,55),(0xbb1a79f3bc33e830588c38,41,43),(0x1a45b3e6e9c270282aaec22,41,57),(0x66c3952ded5eb621a253b2,42,43),(0x106ed3db22b07ffbfecd75a,42,50),(0x1f9b2c3ea83ccf86b63b7a6,42,54),(0x3929c52e92c40cc873cacc4,42,55),(0x15c9a99490d38e5833f46f,42,57),(0x1d4bef36406fbe340a65e56,42,58),(0x436f69f55af596000f501c4,47,47),(0x1bd2f72104da45c69ddc5df4,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2640 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2640

namespace W113Vega13.C00.N2641
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2641
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2641.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2f268eebffe21b5f95da,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012e020c04]⟩,⟨2,0x57e95d1b5e09a7295d0,0x1001102111000,[.raw 2 0x1f5f57f 8 0x135020c04012e02]⟩,⟨2,0x65fad1922ff05369002,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13502012e0222020c06]⟩,⟨2,0x2fd1eeeb45427de8c2,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x198a5f75211d5393c7d8,0x1000100111200,[.raw 2 0x1fdf57f 19 0x12c0205360534052e021f021c0218040e0f0f]⟩,⟨2,0x129874ccb366cb20d584,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013402]⟩,⟨2,0x3f484785dcb5575d8f4,0x1001010100120,[.raw 2 0x1f777df 10 0x1330201340224020306]⟩,⟨2,0xd65596b1e3d1095de36,0x1001010101120,[.raw 2 0x1f7775f 10 0x1330203040134022404]⟩,⟨2,0x5df106782470f2541d0,0x101101210001,[.raw 2 0x375ddfd 31 0x53914371e36192e0a2b0128021f0c1d021c02170e122d170138020c020306]⟩,⟨2,0x7033a2bd6e59da495fa,0x101101211001,[.raw 2 0x375dd7d 21 0x5360534052b021f021c021704120f0f0138020c04]⟩,⟨2,0x8dfa2ece99e9f68b5f4,0x110101000210,[.raw 2 0x35ddff7 10 0x1300201310203020006]⟩,⟨2,0x3a87317b1ead54e6a6a,0x110101000211,[.raw 2 0x35ddff5 10 0x1300200040131020304]⟩,⟨2,0x3ae3c350f8217f52a12,0x1001010121100,[.raw 2 0x1f7775f 10 0x1310203040134022404]⟩,⟨2,0x1a8acf1e1ca4ff535b3c,0x110101010021,[.raw 2 0x35dddfd 10 0x1340224040133020304]⟩,⟨2,0x1503f048094e7d2435d4,0x1000110101120,[.raw 2 0x1fd775f 10 0x1330224020306013402]⟩,⟨2,0x88b5425c3f0fd0b74ce,0x1100110101120,[.raw 2 0x17d775f 12 0x1330224020b020308013a02]⟩,⟨2,0x919155e9ed31a83ff8c,0x110110200110,[.raw 2 0x35d7fd7 31 0x2c538323764364b2e02c52b0b2904283224281d781b01aa1005ee17013902]⟩,⟨2,0x74f19d6d6f7361d5998,0x111011000211,[.raw 2 0x3575ff5 19 0x5360534052e021f021c0218040e0f0f012c02]⟩,⟨2,0x3e65746369db7204162,0x111011001211,[.raw 2 0x3575f75 29 0x4b3a7d3632344b2b03280226461f141c141a640e03f40302ac17013702]⟩,⟨2,0xa993847cea8f508e262,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020135020c04]⟩,⟨2,0x9cd66b9aebdcb238568,0x1010010201110,[.raw 2 0x1df7f57 31 0x138020c020306053914371e36192e0a2b0128021f0c1d021c02170e122d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2641.length) := [(0x771aa6c3798ddbe0b9cc,3,16),(0xc4744774f1e02fb38a20,11,55),(0x43543b002dc77b9fc584,12,13),(0x2ab35f737915973d2ea4,12,26),(0x1e5156b1b934c45da28,13,22),(0x2d3a76f4d61b08370fd8,14,14),(0x4d6d626fb9d425ae934,14,29),(0x1ba951e6ad2a2c1303b6,14,54),(0x21aa1d8016e3bdcfe2c2,14,55),(0x236b4d8f6dc7b1b29dda,16,43),(0x6cd2982800205674ae48,16,44),(0xdb70425cff502af50cc,16,47),(0x1e170a93fd8b1d93fa2,16,50),(0x1ffa25fb55b69a2ad2bc,16,58),(0x4473ab2ef800edddc3e,18,40),(0x9ede3dcf0d54bcb789a2,18,43),(0x14ff743e5e35fb0adfbf,18,50),(0x328a36b5d451d2357248,18,54),(0xee24f50a87418e55ffe,18,56),(0x4f1ebfd49639b524b3f0,18,57),(0x3d130fd3072abc6d5b48,18,58),(0x241b363fb7cc904aeb6,20,40),(0x3b686c34485b4b0bed38,20,43),(0x32cf67bf058d3db8788f,20,50),(0x1a31cfe8179aa9e214ae,20,56),(0x42c06230fb0d8d3e9a8,22,40),(0x684c996c88452cb1d168,22,54),(0x4204831ba89ee07d034,24,25),(0x133734844c00b75665060,24,36),(0x2ab5435c15760d24388,24,40),(0x5c15f30e70c8de34b49a,24,43),(0x7682ace3dcb13c39517b,24,50),(0x24df7d036cebb27473c4,24,55),(0x919fb446c267a2175c66,24,56),(0xf3fd5a4cd6ca4d131186,24,57),(0x2bcc7b2cc0a9c50be0e4,26,36),(0x1ca69d185e6626360cc,27,40),(0x28395c8e26f79431f494,27,43),(0x17727400d89074ca68ff,27,50),(0x1d3334cb51ef597f4262,27,54),(0x16ca5dbd7f7792bfa42a,27,55),(0x3f44224e7303e8b1864c,28,36),(0x241b363fb7cc904aeb6,29,40),(0x1425065600e3fbba40c6,29,48),(0x19b273493cc07b31eb05,29,50),(0x582f00c3381eeec7d694,29,55),(0x48d0927f973769423066,29,56),(0x2b5f319bac81706d9fca,29,57),(0x457392cecad62635200,29,58),(0x28cab594c8175eb9e940,31,31),(0x3cdeb60131c7ad7f0ebc,31,34),(0x4bbfeafe77ae507e4f8,31,36),(0x36353814c7a7d3dcbbc,31,40),(0x8c7b8a9a742b71f8e10,31,43),(0x103071a0fd2cafb6036a,31,54),(0x4beb6ef6d0b383e9574c,31,55),(0xb38b8c908526fb6724fc,32,36),(0x187ed59c9895446e31e4,33,36),(0x733ea9efabcb971e352,34,39),(0x2bfca65bf2c20dc642,36,40),(0x1d8ad510915f712e5faa,36,43)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x20deb6edbdeeceb59e50,![2,0,1,0,4,-2,-3,1,-1,-1,0,1,1]),(0x24d0b1dd5a4c154d04,![14,27,7,14,-23,-23,12,7,-13,-16,27,-19,40]),(0x4b0b950f1b7abfd2198c,![2,1,-2,-3,1,-4,4,-2,1,0,1,3,-2])]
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
theorem conclusion : AffineWireTree.Solves t2641 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2641

namespace W113Vega13.C00.N2643
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2643
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2643.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x219256a9c48a9f919a4,0x110101000210,[.raw 2 0x35ddff7 12 0x1300201370131012c020008]⟩,⟨2,0x3476490798d58598f3c,0x1001010100120,[.raw 2 0x1f777df 12 0x1330201370134012c022408]⟩,⟨2,0x512c3ec0e06f60fb4,0x1001010101120,[.raw 2 0x1f7775f 12 0x1370133012c060134022404]⟩,⟨2,0x29bb451ad0787496c10,0x1001102111000,[.raw 2 0x1f5f57f 8 0x135020c04012e02]⟩,⟨2,0x280d30355a0b606c81c,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,0x16fa02aa2cfb4ab379c,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c020a3805360a35053405311e2e061c081b041a0c0e4115]⟩,⟨2,0xdb318643fc48a82534,0x1000110101120,[.raw 2 0x1fd775f 12 0x1370133012c022408013402]⟩,⟨2,0x1efa54d8cc9dd623208,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012e020c04]⟩,⟨2,0xdbca59e4378ab3ac80,0x111001020011,[.raw 2 0x357dff5 8 0x13402012c020704]⟩,⟨2,0xccf4f2e0cbabccad00,0x110101010021,[.raw 2 0x35dddfd 12 0x13402240401370133012c06]⟩,⟨2,0xef5c9387c92a6710f0,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1320222020c060135020004]⟩,⟨2,0x375537971246a9cbb8,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013502]⟩,⟨2,0x8bf2b664372f47dee8,0x110110001120,[.raw 2 0x35d7f5f 10 0x138022404012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2643.length) := [(0x35230ec05bc760c5dd48,0,34),(0x28c18cc1d30d9a6a618,0,36),(0x22f63847abd70a3298,0,42),(0xf6c7ab6ad5020f75ca4,0,46),(0x15ebdcce4b2fcb6b743c,3,55),(0x2171a5f74e723519a368,12,35),(0x30b271f63a3dc4e5e48,13,13),(0x28a8d6be36452363538,13,55),(0x3bf162e591ec2900a60,13,56),(0x84d820f7e7c3eea040,14,14),(0x5ae7fdeff8ad8c17850,14,34),(0x26834ba71c6b0c0f570,14,35),(0x3add949861a68901dc,14,48),(0x1edd9854d70215d391e,16,44),(0x6e6908c55a85a5c09b0,18,35),(0x168109244129fbee2c,18,40),(0x11319750af4a3cdb816,18,44),(0x2551d6a874ee7343680,18,50),(0x14c1c526bc369d490a0,18,52),(0x3012c9aa662d7552c,19,40),(0x4f7cc3f36a5ae18e290,20,35),(0x7138d4169d7675fd5c,21,54),(0x1eec44d1f02ac432720,22,36),(0x23676a7cf6f6aba568,22,40),(0xc5e81ed93444e7a940,22,48),(0x18f354bae1aa24c8d40,22,50),(0x86295278e3dfab9634,22,54),(0x3c93b98cad3186d18c8,24,34),(0x3dcfb8d2c99002f3a58,24,35),(0xa7f640bfc11249f27e0,24,36),(0x301b6e826d8b865f7a,25,40),(0xfcc59c335ed63bb7edc,26,44),(0x3750c01ab5fbf879cb8,27,50),(0x64df58ce92686f7d1a,28,40),(0x4527070f1cf66bd790,29,34),(0x121e38658a87d2c61760,29,35),(0x2b4ac6bf836f12ad060,29,43),(0x2827290ed8760a73ac,29,50),(0x2c2dbb36f3002664a68,29,54),(0x4cc00bee6f8cac294e,30,40),(0x18031e32a4ac61bd10,31,40),(0x763eff2bfb3f5b965fc,31,54),(0x1beea20e45b0525a714,32,44),(0x1d2b8ad212e7b2220c70,33,36),(0x93b3163f1be0801eaa0,34,49),(0x16e1cd683226d2ba20bc,34,56),(0x101687d8a54b502fee6,35,40),(0x2bf8df1393c98d2aad26,35,44),(0x5717ad2cb4eb8ecd720c,35,51),(0x2150adf40567d925182c,35,56),(0x25026572dea1ed0db66,36,40),(0x16ac4b4b10f008a11eb0,36,46),(0xd7bb60cb48626d56c5c,36,49),(0x17a6d2115807a487fb7c,36,53),(0x178454e776846d05e520,36,54),(0x20d1413c6a991b0df3e8,36,56),(0x1613c2cbf16775434aa,39,44),(0x19759bf9f6b29c960,40,42),(0x105d373f87831e7c50d,40,44),(0x430be7edd77a2c8131,40,53),(0x107a168b85b593309d0,40,54),(0x6e21935d95f94fb98c,42,54),(0x120d979b03448fc21289,43,44),(0x45a111f962f6d7a8106,44,50),(0xa6e323dc5c83da57e91,44,55),(0x3b6ae06ab99021b8b1c,45,45),(0x7b5eb533464b47e277a,45,55),(0xc3e64fc2f56625d546,45,56),(0x3ae70a42e66b8e8fc42,46,48),(0x7c07cc0babc653cac62,48,48),(0x9c451fdb8db6ece2f96,48,50),(0x3e86009e13539edcd8,50,53),(0xa8658514503386eb2ba,53,54),(0x9e209e37ff1e688f9e2,54,54),(0x124a3f15c5d55b92f368,55,56)]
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
theorem conclusion : AffineWireTree.Solves t2643 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2643

namespace W113Vega13.C00.N2645
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2645
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2645.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x9092cc9839723d6eee88e0847d2,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c02053705360531052e0221021c021b040e1411]⟩,⟨2,0xcb9a3620765ba23fa80030a3a18,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201390134012e06]⟩,⟨2,0x10143d51ccf84f1e771cc7f76c,0x110101011021,[.raw 2 0x35ddd7d 12 0x1370134012c022408013302]⟩,⟨2,0x72f919d5366ca7269ece3d43a96,0x110101010021,[.raw 2 0x35dddfd 12 0x13402240401370133012c06]⟩,⟨2,0x2c1c833c69fa9a16b96fe3afc92,0x1001102111000,[.raw 2 0x1f5f57f 8 0x135020c04012e02]⟩,⟨2,0x8eb17ac7fa220b9d70c528608,0x1001010111201,[.raw 2 0x1f7757d 12 0x1370131012c020008013002]⟩,⟨2,0x3b9e4f0dcc7f631a95d6d7b6d52,0x110101000210,[.raw 2 0x35ddff7 12 0x1300201370131012c020008]⟩,⟨2,0xa91ed314adb275d080992e2bcc,0x110101000211,[.raw 2 0x35ddff5 12 0x13002000401370131012c06]⟩,⟨2,0x2a5decc8994c632c5508c0e3f78,0x1001010100120,[.raw 2 0x1f777df 12 0x1330201370134012c022408]⟩,⟨2,0x987c6d40488881a0aec072c1394,0x1001010101120,[.raw 2 0x1f7775f 12 0x1370133012c060134022404]⟩,⟨2,0x20f5dd2f942c90f2869bacd551c,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020139020004]⟩,⟨2,0xe95a999d65cf3ae67d9e169b6f0,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012e020c04]⟩,⟨2,0x51b7c59fad8e5f3d2985074a1e4,0x1101211001,[.raw 2 0x3f5dd7d 12 0x13502000401320222020c06]⟩,⟨2,0x688646eb7924878c43b3808e28e,0x1000110101120,[.raw 2 0x1fd775f 12 0x1370133012c022408013402]⟩,⟨2,0x12acda6555b96d9ad214278cf5e,0x100101211001,[.raw 2 0x37ddd7d 12 0x1380137012b060133020a04]⟩,⟨2,0x399a648d4d64c873a618c2e6002,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020135020c04]⟩,⟨2,0x3ff6ec23f5d505af241c9f9163a,0x111001020011,[.raw 2 0x357dff5 10 0x134020139012e012c06]⟩,⟨2,0x29418506b0c80c1412cac9d56fc,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1320222020c060135020004]⟩,⟨2,0x795210f3b9ed1d596d23998742,0x110010201110,[.raw 2 0x35f7f57 14 0x1370132012c0222080138020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2645.length) := [(0xabb0d8a5042a6cda2f5d4d279636,3,44),(0x8c24b181edd92da787d572ae844,12,13),(0x4ea4de78989d8c95620f69aaaa0,12,52),(0x3000486462a46a051bfebbdf85da,14,50),(0x4dbfe5b5aa08dde876c497e6dda,14,56),(0x143cd17c0fa00e9a456e6949084,16,22),(0x86f04cb71893db01612fa498baa,16,43),(0xcd8306265268ff780437cf40ec8,16,44),(0xce47992173e83c645df5f12b2ec,16,54),(0x15b315d4fa561bcefc4a521f834e,16,55),(0x308d693766b461737b03a162122c,18,35),(0x103b97e65a63a9190a891d78735,18,40),(0x1424281717a20c10acd0d094def0,18,50),(0x1ce7263cee70f7dfe0d0d1b53ab2,18,52),(0x87223416c1b2637d71c701b6f3e,18,53),(0xe40d6b1b7d6b5216d851a1b2864,18,54),(0x8622bb9dede8b3a7366b025ed1,20,40),(0x37e91f791338a1d3c664b803f08,20,43),(0x23a183d1d66d386de3dad1d5c52a,20,50),(0x6633892946b85ce74d982cc2578,20,54),(0x4ad288a0512f6ca12cfe072d206,20,55),(0x1144414644d92a46904a04e8a554,22,34),(0x19030b48318e3620d70a2c07b02,22,40),(0x122626b2662e872cd49ec8c450dc,22,44),(0x2a5f1d2b0c3b3bfe0b42712cda32,22,54),(0x12477b277022bacc8313ef13c92c,24,34),(0x122d590962b36a5f3b1118a7795,24,40),(0x9d656c23526682322f943e0ca9c,24,43),(0xe83680f2f129288faa72beb6a3a,24,44),(0xb2613545cef42169939ff6ce2dc,24,55),(0x41a61b400377639ae6fdfebb3fec,24,56),(0x576e21ff8892f7c60a9011c6900,26,44),(0xd9f536e4c6ac3bd68d3a4603bdc,27,34),(0x172fea8de4ff058c9d66f1c63b,27,40),(0x1afbb5d1ea25da8cbd46db2d16f4,28,36),(0x1daeb91b9d9008b014e38da61f0,29,29),(0x18521808e727f20fba4a7b82c208,29,36),(0xe7e0f9907793c24fd108ebfbd7,29,40),(0x18d28b0003c6a1609cc3f5882a0,29,48),(0x1f4304cb1f5921c08fc824257f70,29,50),(0xb88b1b8e6486ae41878bb1a8c36,29,54),(0x1222f4a45c8fb7b83068cb17adca,29,56),(0xd1c708fb2c9353d17593ea774e,30,44),(0x15dc1b3580af555087dee66f34d8,31,34),(0x7c47361a97e2adaafe43f2c7f6,31,40),(0x7bce3727f461530737beacb31f4,31,43),(0x1e36b2f5f38e1564fe5f34271ef2,31,44),(0x10b6c3b3bf139b2c6b2e79e06e4c,32,36),(0x49f9192daa14fb50550c9bf85124,33,36),(0x41dc99a23ecdee85db8d2fde4f4,34,38),(0x13ae4ad687ccbc94d2e1346cb8d20,35,57),(0x439331fa9e1d92e066575846332,36,38),(0x64e4725a2155921fdb670eef8a5,39,44),(0x5495e8e35dd593b0ef781ce62f0,40,47),(0x69ec63fcca6e1650fec8288b7e,40,55),(0x6d926246b667f68237c09fcfd22b,43,44),(0xb9fc6de1a3d05080765166df529,43,47),(0x1339281986f498e8e4d7dfb6ee9c,43,54),(0x90f7d80da05b86d20fee6b534e4,44,44),(0x52b77911b0ddc4d3aa0ae682fcb,46,48),(0x72afdd834a5038342ff55dbabce4,47,54),(0x20e8b5cbbdea69bc6d6c1ae3a79f,48,50),(0x125939e8fe99ee889e3e7d35cc33,48,52),(0xbc9bc1641b85cd6ad267a241cf6,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2852bd4d43793f9e33ceb60db0,![13,19,10,2,-2,1,-3,-40,-28,6,19,2,34]),(0x47d1312fd55675e336fd2181d68,![3,-1,-1,-4,2,-1,2,-3,3,-2,-1,0,0]),(0xb705622dea55c320f197c5c21f4,![1,1,0,4,-1,-3,3,0,2,-3,1,0,0]),(0xab64f34a423669898829f0a0e04,![1,-1,1,0,-4,3,2,-1,0,0,-1,-2,-2]),(0x1189cf3b52dbc286c9b527efc4,![28,-1,40,0,-16,-3,-5,10,-28,-24,-1,15,27]),(0x3318bc9577a4a8b03c433121c,![8,25,16,-2,3,-23,7,-40,26,-38,25,8,-26])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2645 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2645

namespace W113Vega13.C00.N2646
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2646
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2646.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x9996aeeba2389e3e,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013402]⟩,⟨2,0x5ad470400d15f5436,0x111001020011,[.raw 2 0x357dff5 8 0x13402012c020704]⟩,⟨2,0x5f55375f8adf8db16,0x110101010021,[.raw 2 0x35dddfd 12 0x13402240401370133012c06]⟩,⟨2,0x4ccb594b6a5a3cc04,0x111011000211,[.raw 2 0x3575ff5 28 0x3c393c37193619342331322e02260a1c2c1b141a140e01f517012c02]⟩,⟨2,0x22faad1ee26d99dfc,0x110101000211,[.raw 2 0x35ddff5 25 0xf390530052c1424021d041b02160212191101370131012c06]⟩,⟨2,0x111ff05d594de9c58,0x110101001211,[.raw 2 0x35ddf75 19 0x539052f052c041f021d021602120f0f013102]⟩,⟨2,0x8be2f2881c5d7ad60,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c023c393c37193619342331322e02260a1c2c1b141a140e01f517]⟩,⟨2,0xdc8fa7669c35efc8,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020135020c04]⟩,⟨2,0x2720922ca4c5f3744,0x1001010101120,[.raw 2 0x1f7775f 12 0x1370133012c060134022404]⟩,⟨2,0x60dbc12d31f79b272,0x1000110101120,[.raw 2 0x1fd775f 12 0x1370133012c022408013402]⟩,⟨2,0x91134b5a4273b6440,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012e020c04]⟩,⟨2,0x2e6ad8ce3497a0e40,0x110102000110,[.raw 2 0x35dffd7 12 0x13002013802370131012c08]⟩,⟨2,0x228bb5890f6fb97d8,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1320222020c060135020004]⟩,⟨2,0x3c8a10f7ee24c13e,0x110012000110,[.raw 2 0x35f7fd7 21 0x1320205390535052c021d0417021602120a0c0f11]⟩,⟨2,0xe13e13bddefbacbe,0x110012001110,[.raw 2 0x35f7f57 12 0x1370132012c060138020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2646.length) := [(0x1b62bbb748e11eb264,11,13),(0x2db9d7606aaf32f94,11,26),(0x4305752fb9193fc284,12,13),(0x18a64507a5903f160,12,14),(0x408cbb97663d0b02c,13,29),(0x10fc86316502d7e84,14,14),(0x95dd9ffd17d705f6e,14,51),(0x214a3da08a538369d2,14,57),(0x148c2bda83c55a86c,15,34),(0x3323d71864f1ee18c,15,36),(0xd83f74feb5821914,15,43),(0x233937b07db933204,16,16),(0x440c5f24677a6b8a4,16,22),(0x640801da6b17d3912,16,43),(0x331526e4bda0b0df2c,16,44),(0x9c93498510b55e8fc,16,55),(0x127ba6bdb78beab6d8,16,57),(0x2a0844a54b2f9086c,18,22),(0x2138280c59dbf1050,18,32),(0x175d95aa92e100cd7c,18,35),(0x316b4230de463c8f,18,40),(0xfeb38a66e6413dd8,18,49),(0x16fdcfcad2dc2ba6ac,18,53),(0x8151fe38d2ff35138,18,54),(0x931d131ad52bd46c3,18,57),(0x18ff9dd990e69b147,20,40),(0x23993ee342e9722e4,20,44),(0x79b77f0d690f1b978,20,50),(0xa43718ecebc3ec9ec,20,53),(0x252046cecbd90c0e68,20,54),(0x145e7da7b60317fb0,20,56),(0x1673c66d1a1a9de611,20,57),(0x3d1a9e0290db7ef4a,21,55),(0xd05286fa7e19b82,22,40),(0x1db1038ec04ffae68,22,45),(0x7582df587f70f0d0,22,50),(0x10355eee66d5628bac,22,55),(0x13ce12c41a36029f,24,40),(0x32db07771ab6a6646,24,43),(0x3d0f1797b34ca772e,24,44),(0x62dfa9da567a146c6,24,56),(0x245566ba0581d96c7,24,57),(0x12076748182d3d8278,25,34),(0x26827b568a0ddf18a,25,55),(0x1f8e44db00a8fdd254,27,36),(0x9f0210a390b09227,27,40),(0xd222bd5e3a248f934,27,54),(0x878c92cdbeef7bb1f,27,57),(0x1ee4c4f9a570dc274c,28,36),(0x2e8aec17095b2dfc0,29,29),(0x13ce12c41a36029f,29,40),(0xecc3560c027f9850,29,43),(0x6c1e7b0593300d506,29,44),(0x107ba396cd22017fa6,29,50),(0x29d6f55cd58f60ea2,29,52),(0x9705945d05737cd4c,29,56),(0x17c486b0d7cae01509,29,57),(0x1ef779dafd82411f0,31,31),(0x612e21f4c4638d90,31,40),(0x88682f9a2b923444,31,43),(0x3aab6351f064d93ec,32,34),(0x1e5991e5fe185ef00,33,34),(0x22af025131e81b2ee0,33,36),(0x16cb47cef6aa7538e,34,40),(0x3ef11866b5a51b0a8,36,38),(0x2025db30f5342ab7c,36,40),(0x6a316b7b9a5bf0eb,39,48),(0xcfe045eb049162f3,39,55),(0x24ec70dd3fb1e03d,39,57),(0x533d843d88a33443,40,55),(0x3a5a9d7adf455f01,41,55),(0x7f1f998b0aeab0be,42,57),(0x106b3ad0915e9474a3,43,43)]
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
theorem conclusion : AffineWireTree.Solves t2646 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2646

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve2646 : AffineWireTree.Solves t2646 goal := N2646.conclusion
theorem solve2645 : AffineWireTree.Solves t2645 goal := N2645.conclusion
theorem solve2644 : AffineWireTree.Solves t2644 goal := AffineWireTree.combine t2644 l2644 goal solve2645 solve2646
theorem solve2643 : AffineWireTree.Solves t2643 goal := N2643.conclusion
theorem solve2642 : AffineWireTree.Solves t2642 goal := AffineWireTree.combine t2642 l2642 goal solve2643 solve2644
theorem solve2641 : AffineWireTree.Solves t2641 goal := N2641.conclusion
theorem solve2640 : AffineWireTree.Solves t2640 goal := N2640.conclusion
theorem solve2639 : AffineWireTree.Solves t2639 goal := AffineWireTree.combine t2639 l2639 goal solve2640 solve2641
theorem solve2638 : AffineWireTree.Solves t2638 goal := N2638.conclusion
theorem solve2637 : AffineWireTree.Solves t2637 goal := AffineWireTree.combine t2637 l2637 goal solve2638 solve2639
theorem solve2636 : AffineWireTree.Solves t2636 goal := N2636.conclusion
theorem solve2635 : AffineWireTree.Solves t2635 goal := AffineWireTree.combine t2635 l2635 goal solve2636 solve2637
theorem solve2634 : AffineWireTree.Solves t2634 goal := AffineWireTree.combine t2634 l2634 goal solve2635 solve2642
theorem solve2633 : AffineWireTree.Solves t2633 goal := N2633.conclusion
theorem solve2632 : AffineWireTree.Solves t2632 goal := N2632.conclusion
theorem solve2631 : AffineWireTree.Solves t2631 goal := N2631.conclusion
theorem solve2630 : AffineWireTree.Solves t2630 goal := AffineWireTree.combine t2630 l2630 goal solve2631 solve2632
theorem solve2629 : AffineWireTree.Solves t2629 goal := AffineWireTree.combine t2629 l2629 goal solve2630 solve2633
theorem solve2628 : AffineWireTree.Solves t2628 goal := N2628.conclusion
theorem solve2627 : AffineWireTree.Solves t2627 goal := N2627.conclusion
theorem solve2626 : AffineWireTree.Solves t2626 goal := AffineWireTree.combine t2626 l2626 goal solve2627 solve2628
theorem solve2625 : AffineWireTree.Solves t2625 goal := N2625.conclusion
theorem solve2624 : AffineWireTree.Solves t2624 goal := AffineWireTree.combine t2624 l2624 goal solve2625 solve2626
theorem solve2623 : AffineWireTree.Solves t2623 goal := AffineWireTree.combine t2623 l2623 goal solve2624 solve2629
theorem solve2622 : AffineWireTree.Solves t2622 goal := AffineWireTree.combine t2622 l2622 goal solve2623 solve2634
theorem solve2621 : AffineWireTree.Solves t2621 goal := N2621.conclusion
theorem solve2620 : AffineWireTree.Solves t2620 goal := N2620.conclusion
theorem solve2619 : AffineWireTree.Solves t2619 goal := N2619.conclusion
theorem solve2618 : AffineWireTree.Solves t2618 goal := N2618.conclusion
theorem solve2617 : AffineWireTree.Solves t2617 goal := AffineWireTree.combine t2617 l2617 goal solve2618 solve2619
theorem solve2616 : AffineWireTree.Solves t2616 goal := AffineWireTree.combine t2616 l2616 goal solve2617 solve2620
theorem solve2615 : AffineWireTree.Solves t2615 goal := AffineWireTree.combine t2615 l2615 goal solve2616 solve2621
theorem solve2614 : AffineWireTree.Solves t2614 goal := AffineWireTree.combine t2614 l2614 goal solve2615 solve2622
theorem solve2613 : AffineWireTree.Solves t2613 goal := N2613.conclusion
theorem solve2612 : AffineWireTree.Solves t2612 goal := N2612.conclusion
theorem solve2611 : AffineWireTree.Solves t2611 goal := N2611.conclusion
theorem solve2610 : AffineWireTree.Solves t2610 goal := N2610.conclusion
theorem solve2609 : AffineWireTree.Solves t2609 goal := N2609.conclusion
theorem solve2608 : AffineWireTree.Solves t2608 goal := AffineWireTree.combine t2608 l2608 goal solve2609 solve2610
theorem solve2607 : AffineWireTree.Solves t2607 goal := AffineWireTree.combine t2607 l2607 goal solve2608 solve2611
theorem solve2606 : AffineWireTree.Solves t2606 goal := AffineWireTree.combine t2606 l2606 goal solve2607 solve2612
theorem solve2605 : AffineWireTree.Solves t2605 goal := AffineWireTree.combine t2605 l2605 goal solve2606 solve2613
theorem solve2604 : AffineWireTree.Solves t2604 goal := AffineWireTree.combine t2604 l2604 goal solve2605 solve2614
theorem solve2603 : AffineWireTree.Solves t2603 goal := N2603.conclusion
theorem solve2602 : AffineWireTree.Solves t2602 goal := N2602.conclusion
theorem solve2601 : AffineWireTree.Solves t2601 goal := N2601.conclusion
theorem solve2600 : AffineWireTree.Solves t2600 goal := AffineWireTree.combine t2600 l2600 goal solve2601 solve2602
theorem solve2599 : AffineWireTree.Solves t2599 goal := AffineWireTree.combine t2599 l2599 goal solve2600 solve2603
theorem solve2598 : AffineWireTree.Solves t2598 goal := N2598.conclusion
theorem solve2597 : AffineWireTree.Solves t2597 goal := AffineWireTree.combine t2597 l2597 goal solve2598 solve2599
theorem solve2596 : AffineWireTree.Solves t2596 goal := N2596.conclusion
theorem solve2595 : AffineWireTree.Solves t2595 goal := N2595.conclusion
theorem solve2594 : AffineWireTree.Solves t2594 goal := AffineWireTree.combine t2594 l2594 goal solve2595 solve2596
theorem solve2593 : AffineWireTree.Solves t2593 goal := N2593.conclusion
theorem solve2592 : AffineWireTree.Solves t2592 goal := AffineWireTree.combine t2592 l2592 goal solve2593 solve2594
theorem solve2591 : AffineWireTree.Solves t2591 goal := AffineWireTree.combine t2591 l2591 goal solve2592 solve2597
theorem solve2590 : AffineWireTree.Solves t2590 goal := N2590.conclusion
theorem solve2589 : AffineWireTree.Solves t2589 goal := N2589.conclusion
theorem solve2588 : AffineWireTree.Solves t2588 goal := AffineWireTree.combine t2588 l2588 goal solve2589 solve2590
theorem solve2587 : AffineWireTree.Solves t2587 goal := N2587.conclusion
theorem solve2586 : AffineWireTree.Solves t2586 goal := AffineWireTree.combine t2586 l2586 goal solve2587 solve2588
theorem solve2585 : AffineWireTree.Solves t2585 goal := N2585.conclusion
theorem solve2584 : AffineWireTree.Solves t2584 goal := N2584.conclusion
theorem solve2583 : AffineWireTree.Solves t2583 goal := AffineWireTree.combine t2583 l2583 goal solve2584 solve2585
theorem solve2582 : AffineWireTree.Solves t2582 goal := N2582.conclusion
theorem solve2581 : AffineWireTree.Solves t2581 goal := AffineWireTree.combine t2581 l2581 goal solve2582 solve2583
theorem solve2580 : AffineWireTree.Solves t2580 goal := N2580.conclusion
theorem solve2579 : AffineWireTree.Solves t2579 goal := AffineWireTree.combine t2579 l2579 goal solve2580 solve2581
theorem solve2578 : AffineWireTree.Solves t2578 goal := AffineWireTree.combine t2578 l2578 goal solve2579 solve2586
theorem solve2577 : AffineWireTree.Solves t2577 goal := N2577.conclusion
theorem solve2576 : AffineWireTree.Solves t2576 goal := N2576.conclusion
theorem solve2575 : AffineWireTree.Solves t2575 goal := AffineWireTree.combine t2575 l2575 goal solve2576 solve2577
theorem solve2574 : AffineWireTree.Solves t2574 goal := N2574.conclusion
theorem solve2573 : AffineWireTree.Solves t2573 goal := N2573.conclusion
theorem solve2572 : AffineWireTree.Solves t2572 goal := AffineWireTree.combine t2572 l2572 goal solve2573 solve2574
theorem solve2571 : AffineWireTree.Solves t2571 goal := AffineWireTree.combine t2571 l2571 goal solve2572 solve2575
theorem solve2570 : AffineWireTree.Solves t2570 goal := AffineWireTree.combine t2570 l2570 goal solve2571 solve2578
theorem solve2569 : AffineWireTree.Solves t2569 goal := AffineWireTree.combine t2569 l2569 goal solve2570 solve2591
theorem solve2568 : AffineWireTree.Solves t2568 goal := AffineWireTree.combine t2568 l2568 goal solve2569 solve2604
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
    have v2568 : Valid t2568 x := by
      refine push_valid 38 t2442 ⟨negLinear l2442, true⟩ x v2442 ?_
      change 0 < evalLinear (negLinear l2442) x
      rw [evalLinear_neg, e2442]
      exact neg_pos.mpr (hneg 4921 (by decide))
    exact solve2568 x (fun j => hw.nonneg _) (weights_mass w hw) v2568
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
