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
def t2647 := AffineClosure.negative t2441 l2441
def l2647 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t2648 := AffineClosure.positive t2647 l2647
def l2648 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,1]
def t2649 := AffineClosure.positive t2648 l2648
def l2649 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t2650 := AffineClosure.positive t2649 l2649
def l2650 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2651 := AffineClosure.positive t2650 l2650
def l2651 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t2652 := AffineClosure.positive t2651 l2651
def t2653 := AffineClosure.negative t2651 l2651
def t2654 := AffineClosure.negative t2650 l2650
def t2655 := AffineClosure.negative t2649 l2649
def l2655 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2656 := AffineClosure.positive t2655 l2655
def t2657 := AffineClosure.negative t2655 l2655
def t2658 := AffineClosure.negative t2648 l2648
def l2658 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t2659 := AffineClosure.positive t2658 l2658
def l2659 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2660 := AffineClosure.positive t2659 l2659
def t2661 := AffineClosure.negative t2659 l2659
def l2661 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2662 := AffineClosure.positive t2661 l2661
def t2663 := AffineClosure.negative t2661 l2661
def l2663 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2664 := AffineClosure.positive t2663 l2663
def l2664 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t2665 := AffineClosure.positive t2664 l2664
def t2666 := AffineClosure.negative t2664 l2664
def l2666 : Linear 13 := ![-1,-1,-1,1,1,-1,1,1,1,-1,1,1,-1]
def t2667 := AffineClosure.positive t2666 l2666
def t2668 := AffineClosure.negative t2666 l2666
def t2669 := AffineClosure.negative t2663 l2663
def t2670 := AffineClosure.negative t2658 l2658
def l2670 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2671 := AffineClosure.positive t2670 l2670
def l2671 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t2672 := AffineClosure.positive t2671 l2671
def t2673 := AffineClosure.negative t2671 l2671
def l2673 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t2674 := AffineClosure.positive t2673 l2673
def l2674 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t2675 := AffineClosure.positive t2674 l2674
def l2675 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t2676 := AffineClosure.positive t2675 l2675
def l2676 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2677 := AffineClosure.positive t2676 l2676
def t2678 := AffineClosure.negative t2676 l2676
def t2679 := AffineClosure.negative t2675 l2675
def t2680 := AffineClosure.negative t2674 l2674
def l2680 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2681 := AffineClosure.positive t2680 l2680
def t2682 := AffineClosure.negative t2680 l2680
def t2683 := AffineClosure.negative t2673 l2673
def l2683 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t2684 := AffineClosure.positive t2683 l2683
def l2684 : Linear 13 := ![-1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t2685 := AffineClosure.positive t2684 l2684
def t2686 := AffineClosure.negative t2684 l2684
def t2687 := AffineClosure.negative t2683 l2683
def t2688 := AffineClosure.negative t2670 l2670
def l2688 : Linear 13 := ![-1,-1,-1,1,-1,1,1,-1,1,1,-1,1,-1]
def t2689 := AffineClosure.positive t2688 l2688
def t2690 := AffineClosure.negative t2688 l2688
def l2690 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2691 := AffineClosure.positive t2690 l2690
def t2692 := AffineClosure.negative t2690 l2690
def l2692 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t2693 := AffineClosure.positive t2692 l2692
def t2694 := AffineClosure.negative t2692 l2692
def t2695 := AffineClosure.negative t2647 l2647
def l2695 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2696 := AffineClosure.positive t2695 l2695
def l2696 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t2697 := AffineClosure.positive t2696 l2696
def l2697 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2698 := AffineClosure.positive t2697 l2697
def l2698 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t2699 := AffineClosure.positive t2698 l2698
def t2700 := AffineClosure.negative t2698 l2698
def l2700 : Linear 13 := ![-1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t2701 := AffineClosure.positive t2700 l2700
def t2702 := AffineClosure.negative t2700 l2700
def t2703 := AffineClosure.negative t2697 l2697
def t2704 := AffineClosure.negative t2696 l2696
def l2704 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2705 := AffineClosure.positive t2704 l2704
def l2705 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2706 := AffineClosure.positive t2705 l2705
def l2706 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,-1,1]
def t2707 := AffineClosure.positive t2706 l2706
def l2707 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2708 := AffineClosure.positive t2707 l2707
def l2708 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2709 := AffineClosure.positive t2708 l2708
def t2710 := AffineClosure.negative t2708 l2708
def t2711 := AffineClosure.negative t2707 l2707
def t2712 := AffineClosure.negative t2706 l2706
def l2712 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2713 := AffineClosure.positive t2712 l2712
def t2714 := AffineClosure.negative t2712 l2712
def t2715 := AffineClosure.negative t2705 l2705
def l2715 : Linear 13 := ![1,1,-1,1,1,-1,-1,-1,-1,1,-1,1,1]
def t2716 := AffineClosure.positive t2715 l2715
def l2716 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t2717 := AffineClosure.positive t2716 l2716
def l2717 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2718 := AffineClosure.positive t2717 l2717
def l2718 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2719 := AffineClosure.positive t2718 l2718
def t2720 := AffineClosure.negative t2718 l2718
def t2721 := AffineClosure.negative t2717 l2717
def l2721 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,1,-1,1]
def t2722 := AffineClosure.positive t2721 l2721
def t2723 := AffineClosure.negative t2721 l2721
def l2723 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,1,-1,1]
def t2724 := AffineClosure.positive t2723 l2723
def t2725 := AffineClosure.negative t2723 l2723
def l2725 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,-1,1,1,-1,1,-1]
def t2726 := AffineClosure.positive t2725 l2725
def t2727 := AffineClosure.negative t2725 l2725
def t2728 := AffineClosure.negative t2716 l2716
def l2728 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,1,-1,1,1,-1]
def t2729 := AffineClosure.positive t2728 l2728
def t2730 := AffineClosure.negative t2728 l2728
def t2731 := AffineClosure.negative t2715 l2715
def l2731 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2732 := AffineClosure.positive t2731 l2731
def t2733 := AffineClosure.negative t2731 l2731
def t2734 := AffineClosure.negative t2704 l2704
def l2734 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t2735 := AffineClosure.positive t2734 l2734
def l2735 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,1,-1,1]
def t2736 := AffineClosure.positive t2735 l2735
def t2737 := AffineClosure.negative t2735 l2735
def t2738 := AffineClosure.negative t2734 l2734
def l2738 : Linear 13 := ![1,-1,1,1,-1,1,-1,-1,1,-1,-1,-1,1]
def t2739 := AffineClosure.positive t2738 l2738
def l2739 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t2740 := AffineClosure.positive t2739 l2739
def t2741 := AffineClosure.negative t2739 l2739
def t2742 := AffineClosure.negative t2738 l2738
def t2743 := AffineClosure.negative t2695 l2695
def l2743 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2744 := AffineClosure.positive t2743 l2743
def l2744 : Linear 13 := ![1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2745 := AffineClosure.positive t2744 l2744
def l2745 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,-1,1,1]
def t2746 := AffineClosure.positive t2745 l2745
def l2746 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,-1,-1,1,-1]
def t2747 := AffineClosure.positive t2746 l2746
def l2747 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t2748 := AffineClosure.positive t2747 l2747
def t2749 := AffineClosure.negative t2747 l2747
def l2749 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,-1]
def t2750 := AffineClosure.positive t2749 l2749
def t2751 := AffineClosure.negative t2749 l2749
def l2751 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2752 := AffineClosure.positive t2751 l2751
def t2753 := AffineClosure.negative t2751 l2751
def t2754 := AffineClosure.negative t2746 l2746
def t2755 := AffineClosure.negative t2745 l2745
def t2756 := AffineClosure.negative t2744 l2744
def l2756 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t2757 := AffineClosure.positive t2756 l2756
def t2758 := AffineClosure.negative t2756 l2756
def l2758 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2759 := AffineClosure.positive t2758 l2758
def t2760 := AffineClosure.negative t2758 l2758
def t2761 := AffineClosure.negative t2743 l2743
def l2761 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2762 := AffineClosure.positive t2761 l2761
def l2762 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2763 := AffineClosure.positive t2762 l2762
def t2764 := AffineClosure.negative t2762 l2762
def l2764 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2765 := AffineClosure.positive t2764 l2764
def t2766 := AffineClosure.negative t2764 l2764
def t2767 := AffineClosure.negative t2761 l2761
def l2767 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2768 := AffineClosure.positive t2767 l2767
def t2769 := AffineClosure.negative t2767 l2767
end W113Vega13.C00

namespace W113Vega13.C00.N2652
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2652
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2652.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3efcf,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,81488,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x26170,0x1001210110100,[.raw 2 0x1f775df 17 0x53205300a2202190618020e0a0d013102]⟩,⟨2,0x36263,0x120101010001,[.raw 2 0x37dddfd 10 0x1320201330223020906]⟩,⟨2,0x21d25,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020135020704]⟩,⟨2,171,0x1021010101110,[.raw 2 0x1f77757 10 0x1330223020906013202]⟩,⟨2,60806,0x1020010101110,[.raw 2 0x1ff7757 10 0x1330223040132020904]⟩,⟨2,83192,0x110211000110,[.raw 2 0x35f5fd7 8 0x130020704013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2652.length) := [(1407,0,0),(3298,0,1),(4291,0,2),(3189,0,3),(3332,0,4),(4082,0,5),(3407,0,6),(3772,0,7),(4148,0,8),(3874,0,9),(3531,0,10),(3482,0,11),(3142,0,12),(32728,0,35),(851,1,1),(4159,1,2),(3849,1,3),(4472,1,4),(4603,1,5),(2987,1,6),(3606,1,7),(4677,1,8),(3842,1,9),(3339,1,10),(2854,1,11),(2640,1,12),(1357,2,2),(4019,2,3),(3761,2,4),(2967,2,5),(4131,2,6),(3321,2,7),(2964,2,8),(3033,2,9),(3814,2,10),(3731,2,11),(4053,2,12),(1276,3,3),(2833,3,4),(3703,3,5),(3881,3,6),(4611,3,7),(3677,3,8),(4227,3,9),(3803,3,10),(3532,3,11),(3369,3,12),(0x2f19e,3,23),(0x21033,3,25),(94699,3,42),(83744,3,44),(0x111b62,3,49),(0x224969,3,50),(0x1939f9,3,53),(0x2f7da0,3,54),(1448,4,4),(3358,4,5),(3862,4,6),(3854,4,7),(3313,4,8),(3812,4,9),(3735,4,10),(3990,4,11),(3716,4,12),(1440,5,5),(4035,5,6),(3454,5,7),(2908,5,8),(3325,5,9),(3694,5,10),(4042,5,11),(4174,5,12),(1454,6,6),(3410,6,7),(3993,6,8),(3688,6,9),(3304,6,10),(3437,6,11),(3368,6,12),(0xcf204,6,51),(1632,7,7),(3459,7,8),(3116,7,9),(3577,7,10),(3504,7,11),(3950,7,12),(10030,7,42),(0x491fa,7,44),(0x1f7451,7,48),(0x254fe,7,49),(1442,8,8),(3278,8,9),(3660,8,10),(4006,8,11),(4187,8,12),(1730,9,9),(3555,9,10),(3828,9,11),(4040,9,12),(0x1b8e7,9,39),(1766,10,10),(3547,10,11),(3663,10,12),(1642,11,11),(3170,11,12),(1581,12,12),(0x2d882a,12,35),(0x2d178,13,23),(800,13,40),(877,13,42),(0x4265b,13,44),(0x1f2b0,13,45),(89341,13,48),(0x2ee42,13,50),(0x2d8f0,13,54),(0xb044c,14,35),(0x4c188,14,51),(0x546b9,16,35),(17251,17,51),(0x16b44e,18,35),(52045,18,51),(25412,21,43),(0x45f7f,22,35),(3335,22,38),(17816,23,35),(0x287ee,24,24),(0x4083f,24,34),(9225,24,39),(9366,24,40),(0x140f4b,24,54),(0x54bee,25,52),(0x83f5a,26,35),(0x49368,29,48),(97607,29,50),(0x96895,29,54),(0x3e0f6,31,35),(19752,34,38),(0xbbbce,34,46),(0x32cba,34,52),(87755,35,42),(0x8b52e,35,49),(0x1d8c6b,35,51),(0x282673,35,54),(73311,36,43),(63122,39,46),(5569,39,51),(1136,40,46),(7023,42,43),(2529,42,52),(0xe829c,43,44),(0x68e29,43,45),(0x44b1f,43,48),(0x14d88b,43,49),(0x15b125,43,50),(16032,45,51),(0xeaf09,45,54),(0x4720f,46,48),(0x164ecd,46,54),(0x117da6,48,51),(0x9fbad,49,52),(30740,50,52),(0x73fa2,51,54),(0xf03c1,52,53),(0xf14a3,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(83405,![1,0,2,0,0,-2,-3,-1,-2,0,-1,2,4]),(14515,![0,2,-2,1,3,-1,2,-1,-1,-4,-2,-2,1]),(211,![21,-21,-6,3,34,-19,-6,-9,-19,-40,13,-7,31]),(1036,![22,-13,27,-23,-9,-12,-28,40,-12,18,-11,15,15]),(2229,![5,-11,-22,-15,22,-1,4,-14,-1,40,-9,-8,11]),(109,![9,40,-21,-22,-17,-24,28,3,-24,-1,9,18,12]),(203,![11,-32,8,-4,-17,-24,-3,29,-24,32,22,34,40]),(611,![30,9,-29,40,22,-22,-1,-24,-22,-28,-2,7,27]),(849,![18,-40,-23,-9,32,6,14,7,6,9,6,-19,-11]),(1729,![2,18,-19,-40,3,-11,30,-24,-11,6,7,27,-10])]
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
theorem conclusion : AffineWireTree.Solves t2652 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2652

namespace W113Vega13.C00.N2653
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2653
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2653.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3445c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x4f84c,0x100100121100,[.raw 2 0x37df75f 23 0x12b02053605330a32052d021902180216040d0a030f13]⟩,⟨2,0x38b28,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020135020704]⟩,⟨2,26920,0x120101010001,[.raw 2 0x37dddfd 10 0x1320201330223020906]⟩,⟨2,50135,0x1011011000211,[.raw 2 0x1d75ff5 21 0xa3605330532052d052c02170216060e1411012b02]⟩,⟨2,27120,0x110211000110,[.raw 2 0x35f5fd7 8 0x130020704013502]⟩,⟨2,0x1c80b,0x121101010001,[.raw 2 0x375ddfd 10 0x1320209040133022304]⟩,⟨2,7030,0x1020010101110,[.raw 2 0x1ff7757 10 0x1330223040132020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2653.length) := [(4108,0,0),(7825,0,1),(7555,0,2),(7521,0,3),(8954,0,4),(7283,0,5),(7640,0,6),(7876,0,7),(7371,0,8),(6713,0,9),(7468,0,10),(7285,0,11),(7662,0,12),(3634,1,1),(7202,1,2),(7916,1,3),(7539,1,4),(8053,1,5),(8019,1,6),(7847,1,7),(7859,1,8),(8142,1,9),(8019,1,10),(8002,1,11),(7875,1,12),(3366,2,2),(7798,2,3),(7960,2,4),(8093,2,5),(8273,2,6),(8036,2,7),(8131,2,8),(7774,2,9),(8060,2,10),(7700,2,11),(7968,2,12),(4298,3,3),(7632,3,4),(7975,3,5),(7930,3,6),(8786,3,7),(6820,3,8),(6276,3,9),(8042,3,10),(0x30802,3,11),(8248,3,12),(0x16846a,3,18),(0x18e22b,3,34),(0x4d2c74,3,36),(16388,3,39),(10885,3,40),(3841,4,4),(8148,4,5),(6966,4,6),(6773,4,7),(7329,4,8),(8135,4,9),(7518,4,10),(7177,4,11),(7251,4,12),(3427,5,5),(7892,5,6),(8714,5,7),(7303,5,8),(6960,5,9),(7674,5,10),(8501,5,11),(8155,5,12),(3765,6,6),(7576,6,7),(7596,6,8),(8093,6,9),(7742,6,10),(7831,6,11),(7666,6,12),(4132,7,7),(6687,7,8),(6849,7,9),(8167,7,10),(7356,7,11),(8060,7,12),(0x19292,7,48),(0xc4839,7,50),(0x11e301,7,53),(4464,8,8),(9495,8,9),(7365,8,10),(8016,8,11),(7198,8,12),(4472,9,9),(7241,9,10),(7534,9,11),(7135,9,12),(0x3358b,9,36),(3931,10,10),(7953,10,11),(7961,10,12),(0x1258a3,10,49),(3480,11,11),(7598,11,12),(86695,11,13),(3989,12,12),(11615,13,40),(87249,13,43),(0x96ef8,13,49),(0x64303,14,43),(0x4e4e9,18,35),(6162,22,39),(5820,23,49),(0x1aa43,24,29),(0x18d266,24,35),(45483,24,40),(0x139160,24,43),(0x38493,24,50),(0x3f3f3,24,51),(0x5718c,24,54),(57633,25,29),(0xed417,25,35),(15354,25,40),(0x3e9dc,25,48),(50667,25,50),(0x557e7,25,51),(95386,25,52),(0x1a8c0,25,54),(0x216c9,29,36),(8848,29,40),(96636,29,43),(0x4a0e9,29,45),(0x1c3b1,29,49),(0x277ac,30,49),(0xca032,32,34),(0x539a2,32,49),(0x2c90b,33,43),(98580,33,49),(48681,34,35),(0x2dd044,34,44),(0x2ed953,34,46),(0xa5df3,34,50),(0x2c3e5,34,51),(0x1f078,34,52),(0x1bfb9d,34,54),(22396,35,39),(0x20fa06,35,49),(0x96772,35,53),(220,39,39),(53510,39,46),(52225,39,51),(22793,39,54),(710,40,40),(43491,40,45),(49008,40,50),(19886,40,51),(15495,40,53),(34379,40,54),(0x96fee,43,44),(0x5a547,43,45),(68879,43,47),(0x15ea7d,43,48),(0x4b6b3,43,49),(0xb0e58,43,50),(0xb3e3a,43,51),(0x75e89,45,45),(0x267c9,45,51),(0x2e883,46,49),(0x3b4db,49,51),(0xce68b,49,52),(0x112429,49,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23979,![2,-1,2,1,0,-2,-3,-3,-2,1,0,3,4]),(35658,![3,-3,3,1,-4,2,0,0,0,2,0,-1,-3]),(121,![9,0,2,34,-9,17,0,28,-37,-40,10,-5,14]),(992,![18,-5,21,9,-8,-22,-16,4,-16,26,-6,40,4]),(712,![21,-8,4,16,-37,40,-14,-21,-12,15,8,-18,-6]),(1387,![8,-1,-4,9,5,8,-11,11,-32,-40,18,10,19])]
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
theorem conclusion : AffineWireTree.Solves t2653 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2653

namespace W113Vega13.C00.N2654
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2654
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2654.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x5968e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x2c098,0x110101020001,[.raw 2 0x35ddffd 21 0x132020535052d052b041a02180214020d0a030f11]⟩,⟨2,0x4cbdc,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,73847,0x121101010001,[.raw 2 0x375ddfd 10 0x1320209040133022304]⟩,⟨2,5966,0x110201001011,[.raw 2 0x35fdf75 17 0x13102053205300a2202190618020e0a0d]⟩,⟨2,43394,0x1020010101110,[.raw 2 0x1ff7757 10 0x1330223040132020904]⟩,⟨2,15863,0x1020110001110,[.raw 2 0x1fd7f57 10 0x1330201320223020906]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2654.length) := [(16169,0,0),(33968,0,1),(33692,0,2),(33995,0,3),(34364,0,4),(33774,0,5),(33884,0,6),(32836,0,7),(33895,0,8),(32416,0,9),(34286,0,10),(0x3ee9f,0,11),(34790,0,12),(0x3bf90b,0,34),(0x260864,0,53),(16716,1,1),(34146,1,2),(33819,1,3),(33441,1,4),(33882,1,5),(33984,1,6),(33174,1,7),(33331,1,8),(33876,1,9),(34089,1,10),(34307,1,11),(34284,1,12),(16717,2,2),(33777,2,3),(34264,2,4),(33510,2,5),(33713,2,6),(33886,2,7),(34033,2,8),(33565,2,9),(33793,2,10),(33708,2,11),(33780,2,12),(17034,3,3),(34082,3,4),(33579,3,5),(33589,3,6),(33591,3,7),(33477,3,8),(33762,3,9),(33761,3,10),(34191,3,11),(34305,3,12),(0x11930e,3,18),(0x69eba4,3,36),(26074,3,39),(16812,4,4),(33710,4,5),(33705,4,6),(33153,4,7),(32901,4,8),(34062,4,9),(33874,4,10),(34780,4,11),(34686,4,12),(16985,5,5),(33886,5,6),(34541,5,7),(34401,5,8),(34028,5,9),(33622,5,10),(33254,5,11),(32900,5,12),(16868,6,6),(34487,6,7),(34255,6,8),(34095,6,9),(33517,6,10),(33404,6,11),(32989,6,12),(16640,7,7),(34130,7,8),(33295,7,9),(34437,7,10),(33065,7,11),(33874,7,12),(17052,8,8),(34267,8,9),(33870,8,10),(33389,8,11),(32927,8,12),(16325,9,9),(34266,9,10),(32749,9,11),(34105,9,12),(0x80e65,9,49),(0x248cc,9,53),(16682,10,10),(33932,10,11),(33306,10,12),(16940,11,11),(35125,11,12),(88942,11,22),(0x440f3b,11,35),(0x1e3389,11,44),(0x1360bb,11,45),(0x1acd96,11,49),(17326,12,12),(0x5ba9e3,12,35),(21808,13,18),(44542,13,25),(0xb8978,13,44),(12934,13,45),(68607,14,14),(24568,14,18),(0x272ff,14,35),(0x24e06,15,49),(76527,18,22),(54263,18,26),(50000,18,29),(0x1e107,18,53),(0x7522d,21,49),(0x2a26f,22,25),(0xb915a,22,34),(5389,22,39),(19057,22,40),(15522,22,49),(0x56fa5,22,53),(0x1e149,23,34),(45103,23,53),(0x2e29b,24,24),(0x1ef0da,24,34),(0xa660b,24,43),(0x5bfe9,24,45),(0x5b1db,24,50),(0x675a6,24,51),(0x80d3a,24,53),(90726,25,25),(0x3bb86,25,34),(0x5c3b1,25,45),(0x49a8f,25,50),(0x34763,25,51),(0x5db67,26,49),(0x8616d,29,36),(0x442d6,29,37),(10653,29,40),(0x5764d,29,49),(0xa7db2,31,34),(0x49e8a,32,49),(0x18ccc7,34,43),(0x162288,34,44),(0xc61e9,34,48),(0x1d65ad,34,50),(68365,35,42),(0x3b6c9,36,45),(0x684f6,36,50),(14881,40,44),(53424,40,50),(14534,41,49),(87352,42,53),(80633,43,43),(0x8f691,43,44),(0x21111a,43,45),(0x26a0b,43,48),(0x5b444,43,49),(0x10c269,43,50),(0x2a89c,43,51),(0x6cae5,44,51),(0x10eb58,44,53),(0x77f27,45,50),(0xec4be,46,49),(0x6551e,49,52),(0xfa41c,49,53),(0x3be15,50,50),(0xaab13,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(677,![10,10,3,15,24,-22,-17,-18,-27,-8,-3,31,40]),(0x2bd68,![3,-1,0,1,0,1,1,2,-2,-4,0,-1,0]),(342,![7,-36,24,-1,-40,23,20,-28,-21,12,18,17,15]),(1053,![40,1,4,-1,-7,-6,-9,24,-7,35,-17,24,-20])]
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
theorem conclusion : AffineWireTree.Solves t2654 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2654

namespace W113Vega13.C00.N2656
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2656
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2656.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x38ecd5378f877672359c9c,0x1000200110100,[.raw 2 0x1fff5df 10 0x1350201310209020706]⟩,⟨2,0x5882542b56bcb1aa4e4444,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x129eeff514a98c46a79abe,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x86dc7da6efec71dcc6c52,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x1cf0b0db0854adf4e9823c,0x1000210111100,[.raw 2 0x1ff755f 14 0x12c020704013401320130020908]⟩,⟨2,0x13fd7c18b3ca0a817a6e08,0x1000210110100,[.raw 2 0x1ff75df 10 0x1350207040131020904]⟩,⟨2,0x1b00798bbdd9176e15a77e,0x110101000120,[.raw 2 0x35ddfdf 8 0x130020134020404]⟩,⟨2,0x1b9ceee194a39593008cac,0x110201000110,[.raw 2 0x35fdfd7 21 0x13002193523340a3202280a1f0a1d0a1a0e183c11]⟩,⟨2,0x24870ec4a77b6dfd8f13f0,0x1001010101112,[.raw 2 0x1f77757 8 0x134020204013202]⟩,⟨2,0xb6f4aa7b4e9bb88863568,0x1001210101110,[.raw 2 0x1f77757 21 0x3734373001270a1f0a1a20180a140a136911013202]⟩,⟨2,0x1555f12cc15b302e224ba2,0x110201010001,[.raw 2 0x35fddfd 21 0x132023734373001270a1f0a1a20180a140a136911]⟩,⟨2,0x155778ed69fdb93f107902,0x110101010002,[.raw 2 0x35dddff 8 0x132020134020204]⟩,⟨2,0x82e47a88e8097eef6a610,0x110101011002,[.raw 2 0x35ddd7f 14 0x13202030401350134012e020908]⟩,⟨2,0x30faceb6d9f87672e1fe8,0x1001100111002,[.raw 2 0x1f5f57f 12 0x1340132012c020908012e02]⟩,⟨2,0x50a3f13fd96a6e51650d0,0x110011000112,[.raw 2 0x35f5fd7 12 0x12e0201340132012c020908]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2656.length) := [(0x1fddf80d32a4ff117325a4,3,13),(0x1bf164d1cee74d8b8fb736,3,39),(0x4635261a1c7dc5896db1aa,3,40),(0x5d05b6ae34a651e74ff53e,9,39),(0x1173b907b19324f1b47364,13,24),(0xee5178ac10a3dad1afccf4,13,44),(0xdde3194ffed57b5fa7301c,13,45),(0x3180b74399189c298740e6,13,51),(0xc9358e30794ecec3497fc4,13,52),(0x2e23799f862a985df5236c,14,22),(0x152fc1857021c2d610aa110,14,35),(0x66eaf5f835af8f9e05228,14,43),(0x3915d7985229db9ecf01de,14,46),(0xbf7952e96915c620e716e,14,51),(0x10a63d9bee657271c71ad8,15,45),(0x27a0482bd5a62c6af31eb8,15,51),(0x14a719ca4b150dfc01b4be4,16,35),(0x59f16447e1b7f525ea4650,16,46),(0x2838d4f9ca405266bf1e8e,17,50),(0x2fa33ed18fad2a88d87e12,17,51),(0x24c145aa6d2e9b41d4cc81c,18,35),(0x5481baae420d7c607a30bc,21,35),(0x2ccf4eaaec84d5a03c0fa,21,43),(0x1476059feb08bd9b0c453c,22,35),(0x21f40af17023691fc10178,22,43),(0x31afa39a56ca53a471aeca,22,46),(0x4c8311ac52acc8238e400e,22,52),(0x1ab9cff0586bea5c710350,23,35),(0x1013455403e7602e63af18,24,39),(0x10d21ce8c5338b0ac7ecf0,24,40),(0xd961f5ad9da0fbf07f2448,24,43),(0xec03bbffc70c9b17ddb44,24,48),(0x1762a880710e16a63d150ce,24,52),(0x1ad4feb5552198b703ff42,26,51),(0x87764b574cfb7b06dc437a,27,48),(0x4544832600648cd2cb261c,27,50),(0x69ae0791ddf5f99c80668,29,29),(0x3ae3f27cf0e9539883a0a,29,39),(0x4b3fbd4f5b477b41847f0,29,40),(0x581331c0d4b975edc0a298,29,43),(0x1df62234bb61563b0c2574,29,45),(0x6af7dc4c8f51aa3200fa8e,29,49),(0x12b16f4f17de62f23904e82,29,50),(0xd639b218d596909d1068ee,29,52),(0x4d1a441dbd87c8f34baa76,31,46),(0x318b3ada7d0134961ef62,32,45),(0xaedc99b1fe2bcfe3d215fe,32,48),(0x4002800f9b6514a7ad0726,32,49),(0x19d9cc5ad1be9e1bfad048,32,51),(0x209d1ec04ba3cd5eefddb42,32,52),(0xf713f5ce87bf591f5bd94a,33,43),(0x22c1582fa4c9eaaf15704c,35,38),(0x8320b4527fee353d2480c,35,39),(0x139d05ddfc62870a86ad24,35,40),(0x32ed68ee57bb1b1d5def068,35,44),(0xc63a31a7c249570dfda8c8,35,51),(0x161019086ae0a8a5883c2d,38,43),(0xf2374afcb121619a68f3e,38,45),(0x3ac7d12a095cb26cd992f2,38,50),(0x15ccb061a962317eb709ee,38,51),(0x10622f082416b2fdb0c3ce,38,53),(0x1a96fbd79dd011fe3f8ea2,39,46),(0x5603a5baf749059e4b7e6,39,47),(0x24adc1cca63c75e470b523,40,46),(0xa690cee7521386bdd2252,40,50),(0x1045b5273d16d82b146aa3e,43,45),(0x2de6e4f90f7e750df4d960,43,51),(0xa861bc9f5b408dba758312,43,53),(0x1a251e5c80b9b8ace75bfdb,44,51),(0x9e765fd0e558d5ec98618d,44,53),(0x10f93932f9bd42afcf886a,45,45),(0x322ef3595ee6f5e88071ff,46,51),(0x17c77892c46267ba541b5d5,46,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x26d1a7e08f44defb6329f8,![1,-4,-1,1,3,1,-1,0,1,0,-1,0,0]),(0xa884c9ad6993e4d8fc6c,![2,-1,2,7,5,-14,0,-4,-14,-21,-11,19,40]),(0x18c4189c6d981cecbbd550,![2,-2,2,-2,-1,-1,-2,2,-1,4,0,4,0])]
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
theorem conclusion : AffineWireTree.Solves t2656 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2656

namespace W113Vega13.C00.N2657
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2657
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2657.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x24e509405e5f244904,0x1000200111100,[.raw 2 0x1fff55f 23 0x12c0205350f340a320a300525041d041b021814071913]⟩,⟨2,0x4ea3f611dca98d01dc,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b0205350a3405330f32052d05250a230219061502141915]⟩,⟨2,0xd6259cf46c405c9196,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x16db1e91bcc119f94fa,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x16a867d25c23c4f09a,0x1000210111100,[.raw 2 0x1ff755f 14 0x12c020704013401320130020908]⟩,⟨2,0x151490f88bc629a4028,0x110201000110,[.raw 2 0x35fdfd7 27 0x130020182346932322c012a01290428141f141d1e1a3e1801cd15]⟩,⟨2,0x84e8375947848b0168,0x1001010111021,[.raw 2 0x1f7757d 8 0x134020404013002]⟩,⟨2,0x8327bd95ea760d5322,0x110101020001,[.raw 2 0x35ddffd 23 0x1320205350533052e0a2d0a2b021a04180216020d0f13]⟩,⟨2,0xf52cc217e9a9899cea,0x110101010002,[.raw 2 0x35dddff 8 0x132020134020204]⟩,⟨2,0x10a4e314d573ce7ac3c,0x120101010001,[.raw 2 0x37dddfd 10 0x1320201330223020906]⟩,⟨2,0x1a821030025e43bcc2,0x1001210110001,[.raw 2 0x1f775fd 19 0xa340f3205300a2202190618020e0a0f012f02]⟩,⟨2,0xda2c09244997a1c420,0x100200111100,[.raw 2 0x37ff55f 23 0x12b0205350f34053314320a30052d06180215020e0a13]⟩,⟨2,0x63b8caeccac7423996,0x1011211000011,[.raw 2 0x1d75ff5 23 0x5350f34053314320a30052d06180215020e0a13012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2657.length) := [(0x38e9fef0b1e228c386,9,39),(0x88eefdccd8cd806d60,13,13),(0xc40e421defab339514,13,14),(0x15bff0060fa9ca43374,13,18),(0x2073988f39132d21c3e,13,43),(0x5e389c3c9a325c22fcc,13,44),(0x4dd58ee3dacf1dcfdc,13,46),(0x50f9583b53d4da1901a,13,49),(0x12378732b04f9a4a824,14,14),(0x8bd765f4203adc8878,14,22),(0xf43c57609ff157478c,14,35),(0x3a2184b94a390c3312a,14,52),(0x35f6c4f34fc90a0dd6,14,53),(0x16a2cd74e7985846e64,15,44),(0xc1ed1bf7bc23beb638,16,46),(0x2fe6418111f2a205a12,17,43),(0x218700ddc55afff2458,18,35),(0x1753049b7cfda5f50c6,18,51),(0x1b599eba8a4d1559f14,18,53),(0x23963b030bbd2a55060,19,45),(0x4e58ae133aeaf2def0,20,46),(0x13c5c46b2b4451ef0b4,20,48),(0x246f1c70d18d11ebbb4,21,35),(0x3531bea5d25e2d29d8,22,39),(0x2c467f95d2f5c8a15c,22,40),(0x7a41c3744a5469e86,22,42),(0x26138d3ef9c52f7e218,22,46),(0x13858e062d41d58e6ea,22,52),(0x3e16f1c91f2e299fd04,23,35),(0x2a9e87657a873d68be2,23,50),(0x137403576733f97d322,23,53),(0xe783c8f285d45d14f8,24,24),(0x9189ef8228cc2cdd64,24,29),(0xcfc4fdd13f14ee499c,24,34),(0x288a52e4b27e040026,24,39),(0x57114b544770c1a9a4,24,40),(0x2263cef2fe366e2c38,24,41),(0x2457af0cf35d8eec42,24,42),(0x273b0c85e0f5c100e10,24,52),(0x18933ce594f4fc1094c,25,45),(0x24d6734d23b480708e6,25,51),(0x19e961ead446735e74e,25,53),(0x32e4d24b690a1ba3b9c,26,52),(0x34045504cdb94b09f42,27,48),(0x6bbb6a5f758f69927c,28,48),(0x209787ea82edee346a0,28,50),(0x4069a1f0d4f6f64e4e,28,51),(0xc45c642147d7d2cbd2,29,46),(0x174d967c494318164ec,30,45),(0x1d8d05b116a17f34f06,30,50),(0x164c8f281d5971e7c3c,30,51),(0x1a988d17e550be720b4,31,53),(0x29e3393152f491ee908,32,44),(0x422736507882523ae5c,32,49),(0x6e112586b9fd96ecdbe,32,52),(0x1c740d6c47746356648,33,35),(0x1889726e6f8ae8ca764,33,43),(0x8e45e74ecab310f166,35,42),(0x555936f022c8e1e829,38,43),(0xbaf865f15970c2b80,38,44),(0x1a35b72c7c94d698dd,38,45),(0x6c4cc9203ff94611a4,38,50),(0x94fca7f2d2e19fd4a,39,45),(0x88e02dcc42d5519e44,39,48),(0x29c9b3db00cf9c6baf,39,53),(0x4caa962805d03f14d0,40,45),(0x4d045f87d0baf6b887,40,46),(0x66cb53f802c475dc9,40,50),(0x112beb367cafcbe9a6,40,51),(0x44e84a564e476f01b3,40,53),(0x1a45dcbde285d16c41,41,45),(0x1dafdb86f90559e8ee,41,46),(0x633ce60f07518ed067,41,50),(0x53417077443c18036a,41,53),(0x7135a817ffb473396,42,48),(0x72a4bd5ba28b5f3981,42,50),(0x4a38c83f94694ed8a,42,51),(0x36502be1c27d20ac7d,42,53)]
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
theorem conclusion : AffineWireTree.Solves t2657 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2657

namespace W113Vega13.C00.N2660
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2660
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2660.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x6022c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x4580d,0x110101020001,[.raw 2 0x35ddffd 8 0x132020135020104]⟩,⟨2,0x2610b,0x1001010111200,[.raw 2 0x1f7757f 8 0x135020130020004]⟩,⟨2,1686,0x1001010111201,[.raw 2 0x1f7757d 8 0x135020004013002]⟩,⟨2,0x27736,0x110101000210,[.raw 2 0x35ddff7 8 0x130020135020004]⟩,⟨2,2351,0x1001010121100,[.raw 2 0x1f7775f 8 0x135020132020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2660.length) := [(19075,0,0),(38749,0,1),(38906,0,2),(39727,0,3),(37908,0,4),(39357,0,5),(39734,0,6),(39433,0,7),(39603,0,8),(40216,0,9),(40152,0,10),(40217,0,11),(40451,0,12),(0x2cc74d,0,35),(0x1121c6,0,53),(19819,1,1),(39295,1,2),(39246,1,3),(39087,1,4),(39687,1,5),(39459,1,6),(39484,1,7),(39697,1,8),(39159,1,9),(38817,1,10),(38862,1,11),(38540,1,12),(19933,2,2),(39099,2,3),(38615,2,4),(39434,2,5),(38882,2,6),(39568,2,7),(39396,2,8),(38713,2,9),(39420,2,10),(39466,2,11),(39147,2,12),(19528,3,3),(39886,3,4),(38857,3,5),(39165,3,6),(38893,3,7),(38873,3,8),(39294,3,9),(38987,3,10),(39001,3,11),(39216,3,12),(0x3b0c0,3,14),(0xe6c52,3,22),(0x3bd64,3,44),(0x1128d8,3,51),(0x179952,3,52),(19009,4,4),(40479,4,5),(39904,4,6),(40033,4,7),(40578,4,8),(40200,4,9),(39275,4,10),(39279,4,11),(38656,4,12),(0x23a5d9,4,52),(19134,5,5),(39728,5,6),(38765,5,7),(38367,5,8),(38275,5,9),(38868,5,10),(38958,5,11),(39544,5,12),(19592,6,6),(39289,6,7),(39606,6,8),(39252,6,9),(38426,6,10),(38361,6,11),(37919,6,12),(0x12cb74,6,49),(19540,7,7),(38774,7,8),(38239,7,9),(38944,7,10),(39010,7,11),(39129,7,12),(0x3a9c2,7,23),(0x16aee5,7,24),(72699,7,39),(0x3676bc,7,44),(0x2154aa,7,51),(19190,8,8),(38266,8,9),(38812,8,10),(38850,8,11),(39363,8,12),(19937,9,9),(39237,9,10),(39105,9,11),(39988,9,12),(71457,9,39),(19789,10,10),(39521,10,11),(39636,10,12),(93533,10,24),(65950,10,40),(0xce80f,10,51),(19718,11,11),(39464,11,12),(19527,12,12),(54756,13,23),(44555,13,25),(105,13,39),(0x6a050,13,49),(48148,13,51),(0x1205d8,14,35),(0x3e59c,14,46),(0x1b331,14,49),(0x69e91,15,49),(0x275b7,20,51),(0x87583,22,46),(61326,22,50),(0x3946e,22,52),(0xcfbe4,22,53),(0x1ddaa,23,29),(0x231dc,23,47),(50428,23,48),(0x48143,23,53),(0x1f5b7,24,29),(0x52de3,24,47),(0x89e17,24,48),(0xfc04f,24,53),(0x10ba3c,25,35),(1386,25,39),(0x67b1b,25,49),(0x1e85a,25,52),(0x117f00,25,53),(0x19ec5,26,49),(0x3a4e7,26,52),(0x13be98,27,35),(0x6a387,29,35),(14587,29,39),(0x6ba9b,29,44),(85315,29,45),(0xa0cd1,30,49),(0x36bc8,32,52),(51420,33,52),(63930,34,40),(0xae57e,34,45),(0x4db465,35,44),(0x12dbca,35,48),(0xa713e,35,49),(0x64310,35,50),(0x2c4d0,35,51),(0x18f309,35,52),(1261,39,39),(746,39,40),(4293,39,45),(0x1af54,39,46),(2081,39,51),(8698,40,46),(31897,40,48),(30610,40,50),(25934,42,53),(0x1da947,44,47),(88559,44,52),(0x28470,45,45),(0x8b4e2,45,52),(0x53142,47,51),(0xa6d73,50,52),(0x20e80,51,53),(0x37a779,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1b104,![1,3,0,0,-1,-1,-1,1,-1,1,-4,3,0]),(475,![24,-25,3,3,-26,-12,-31,-11,-14,26,33,29,40]),(722,![10,-13,-7,5,-32,40,-26,18,36,25,-1,-4,-38]),(668,![7,2,-28,11,14,-3,14,-16,-3,40,-9,-12,2]),(611,![40,0,3,17,20,7,-24,-7,-20,-18,-1,-19,-12])]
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
theorem conclusion : AffineWireTree.Solves t2660 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2660

namespace W113Vega13.C00.N2662
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2662
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2662.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x40d3f2683aa5e5a52,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020136020a020706]⟩,⟨2,0x1ef6a97254cb9aa2a8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x634115685902cd050,0x111011020011,[.raw 2 0x3575ff5 10 0x136020a020706012c02]⟩,⟨2,0x1938188de31e35dae2,0x111001020011,[.raw 2 0x357dff5 10 0x136020a04012c020704]⟩,⟨2,0x1089e3f11c784063e4,0x101001020011,[.raw 2 0x377dff5 10 0x13602012c020a020706]⟩,⟨2,0x63f6166d85e9cdb8e,0x1001210110100,[.raw 2 0x1f775df 17 0x53205300a2202190618020e0a0d013102]⟩,⟨2,0xfcd2d9c358efccb04,0x110201000110,[.raw 2 0x35fdfd7 21 0x1300205360535053405320418021704160a070a11]⟩,⟨2,0x951ba2941fa8c4cd4,0x1001200111100,[.raw 2 0x1f7f55f 10 0x12c0209040135020704]⟩,⟨2,0x7baba8d6f10043a6,0x110211000011,[.raw 2 0x35f5ff5 10 0x135020704012c020904]⟩,⟨2,0xff69a96b84b9b182,0x110201001011,[.raw 2 0x35fdf75 17 0x13102053205300a2202190618020e0a0d]⟩,⟨2,0x28c2e8a68f63adff8,0x1001210111001,[.raw 2 0x1f7757d 21 0x5360535053405320418021704160a070a11013002]⟩,⟨2,0xdbe05d75ff6f8c010,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x643c222ef9d0556fc,0x210011000111,[.raw 2 0x3df5fd5 8 0x12e020134020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2662.length) := [(0x2b4da27b60cccbb178,3,14),(0x1e67f95a4a90232bc,3,39),(0x3bea79f8522f97de6,3,40),(0xed2c241e8cdcd0082,3,41),(0x117ce78e16a51f256,3,42),(0x1af452853a5586a58,7,39),(0xb26428863de3a5668,7,40),(0x12fdf389c7da3c0408,9,25),(0x5b270dc6ccacd726,10,39),(0xe48d66488dcee92f0,13,14),(0xa30ba29a3d8eb7fe0,13,22),(0x13140d3df0d963effc,13,35),(0x929c6f749f248a1b6,13,52),(0x345822b8bb7744eeb4,14,35),(0x2fca64ace6fda7a8ce,14,44),(0x12a8853ec3b28bb07e,14,46),(0x3032e51f7930ca351c,14,52),(0x22b299997c00213782,15,50),(0x78ec281a2809d72994,16,35),(0x17d53ea9e610de27ec,16,54),(0x77b80c769c970ec04,17,22),(0x159218b08df514bc54,18,35),(0x2b068de3708a3e790,19,22),(0x4550e4b9d3313d4d8c,19,35),(0xcf286de407aa4fb40,19,54),(0x17f1a893388df484da,20,51),(0xe91f721374034a438,21,22),(0x5b854980bf4c905cc,22,23),(0xa6fc7eb4065832e94,22,25),(0x429e1cb571aeca6c,22,26),(0xcbc54ad2eed74a90,22,27),(0x318b9803b2db55690,22,29),(0xeed50729a8f7b08d4,22,33),(0x241a4bb3f2754ccd4,22,39),(0x16dac4b01a6a92c0,22,41),(0x2c5321bcf1f9209bb4,24,24),(0x1c821dfd22725eada0,24,27),(0x2678bcc7c7f0e1704,24,30),(0x3225e8fa9138e60244,24,34),(0xb30e7b0e66dcd1b8,24,40),(0x2b73c7ba144407f732,24,51),(0x7841b10bcc9a7d9b4,24,53),(0x14a383b8316e69916,25,40),(0xc169fe8dcf6892352,25,50),(0xd7c6c8302616a5504,25,51),(0x204d194b069289889c,25,54),(0x35947b736159989f86,26,49),(0x2443d1f80746634078,26,50),(0x377ceb3cc956129b88,27,53),(0x2bf4270ded9e8f146c,29,45),(0x710d41d2b476b6ba58,29,53),(0x511227469becd3dbec,30,53),(0xaaef5e3da0ca1d0a0,31,31),(0xfee9a8b4589494cfe,31,43),(0xa63048cb17f91970c,32,52),(0x189ca1006b309f29e,32,53),(0x62c7c932750fc2c3ec,33,35),(0x361e72a5a086de9ad4,33,49),(0x24081d4de5b1d86a52,33,52),(0x9a0f95ffbfece98c2,35,40),(0xab85d8d1770d32a2f2,36,51),(0x7deae59464be1083c,38,44),(0x6686d4d60fe260cdb,38,45),(0x936c44caa3550ae3a,38,49),(0x1ab5dc8bb253f9595,38,53),(0x24ffe769e753beb99,39,45),(0xdabcfc057d73743d,39,46),(0x2281880d5177a82cb,40,44),(0x941a6de9cdb91f72e,40,50),(0x6486b15dae9a5c493,42,46),(0x69bef4a41a9afb411,44,50),(0x111d8e019be00203ac5,44,52),(0x8080d708434f5b857e,44,54),(0x892848e9df4def0374,45,54),(0x3e3d14b96099c39982,46,52),(0x7a72889b1aa79aee21,49,54),(0xd135f9fb11b59a7c7,53,54)]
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
theorem conclusion : AffineWireTree.Solves t2662 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2662

namespace W113Vega13.C00.N2665
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2665
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2665.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3ad61,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201350209020706]⟩,⟨2,0x23ee6,0x1000200110100,[.raw 2 0x1fff5df 10 0x1370201310209020706]⟩,⟨2,64607,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13702012e0209020306]⟩,⟨2,0x43b7c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x2459f,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,18444,0x110201001011,[.raw 2 0x35fdf75 25 0x131021437052e05250a230a22021d061b02191018040d2815]⟩,⟨2,57518,0x110011001211,[.raw 2 0x35f5f75 10 0x12e0203040137020904]⟩,⟨2,44997,0x101001210011,[.raw 2 0x377ddf5 8 0x133020104013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2665.length) := [(3556,0,0),(8978,0,1),(7657,0,2),(7859,0,3),(7811,0,4),(7982,0,5),(8151,0,6),(8144,0,7),(8094,0,8),(7943,0,9),(8020,0,10),(7623,0,11),(8287,0,12),(0xfb861,0,35),(3035,1,1),(7285,1,2),(7956,1,3),(8551,1,4),(8395,1,5),(7947,1,6),(8278,1,7),(8463,1,8),(8035,1,9),(8110,1,10),(8291,1,11),(7053,1,12),(4055,2,2),(8055,2,3),(7847,2,4),(7611,2,5),(8506,2,6),(8351,2,7),(7522,2,8),(8237,2,9),(8506,2,10),(7879,2,11),(8731,2,12),(3987,3,3),(7973,3,4),(7977,3,5),(7930,3,6),(7930,3,7),(7964,3,8),(7999,3,9),(7938,3,10),(7921,3,11),(7980,3,12),(0x52a41,3,28),(0xffca8,3,37),(0x3596a,3,41),(247,3,42),(0x3f95ef,3,49),(0xcef9c,3,54),(3921,4,4),(8219,4,5),(7988,4,6),(7923,4,7),(8178,4,8),(7820,4,9),(7687,4,10),(7722,4,11),(7655,4,12),(33525,4,40),(0x990aa,4,52),(4132,5,5),(7496,5,6),(7588,5,7),(8252,5,8),(7888,5,9),(7582,5,10),(8118,5,11),(7571,5,12),(3493,6,6),(7347,6,7),(7490,6,8),(7188,6,9),(8145,6,10),(7824,6,11),(9064,6,12),(3403,7,7),(7586,7,8),(7625,7,9),(7999,7,10),(8226,7,11),(8330,7,12),(0x69651,7,24),(0x5d59f,7,45),(4121,8,8),(7893,8,9),(7581,8,10),(8115,8,11),(7563,8,12),(4058,9,9),(7865,9,10),(8518,9,11),(7985,9,12),(3964,10,10),(7989,10,11),(8126,10,12),(0x6b0d2,10,24),(0x67855,10,52),(3945,11,11),(7847,11,12),(3883,12,12),(0xafcdca,12,35),(0x2e606,13,24),(0x78c46,13,35),(3578,13,40),(0x1f8bb,13,45),(21479,13,52),(32616,13,53),(0x37c10,14,35),(5128,16,35),(0x19551,19,35),(0x8f0b0,20,35),(4960,22,38),(0x3fe5f,22,47),(0x18e02,22,48),(0x3bbfa,22,51),(0x36872,22,56),(88439,24,29),(13178,24,38),(26492,24,39),(0xc79e5,24,47),(0x1dda30,24,53),(63299,25,29),(0xeb3e1,25,35),(0x2f088,25,48),(0x1c3e6,26,35),(0xc1ea6,27,35),(1711,29,39),(11518,29,40),(89099,29,45),(0x733a3,29,49),(0x1cd538,29,53),(53535,29,54),(0x2102d,32,52),(0xd2d0b,33,35),(0x77284,35,49),(0x1d58d2,35,53),(5822,38,45),(4880,39,43),(4391,39,46),(1308,39,48),(0x276fb,39,56),(54055,40,43),(7083,40,45),(21583,40,46),(22321,40,56),(0x941cf,43,52),(0x20d88,45,45),(0x2207c,45,48),(0xe6b58,45,50),(0x14afdb,45,52),(0x1931a1,46,49),(0x940fc,46,51),(0x492f18,46,53),(0x4971b,47,49),(0x3ffb2,47,52),(0x95a20,50,52),(0x4db5c,51,54),(91629,51,56),(0x9e34a,52,56),(0x150de9,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68033,![1,-1,1,0,0,-2,0,-1,-2,-2,-1,1,4]),(132,![12,-17,13,0,2,-11,-26,-40,-11,-20,17,-3,31]),(69069,![2,2,3,0,0,-4,3,-2,-4,2,-3,1,0]),(1466,![1,-20,10,0,-19,13,23,23,13,35,2,3,-40]),(778,![22,-13,40,0,-12,-9,-24,1,-9,-16,-11,13,-9]),(29,![30,-40,-24,0,27,3,5,-5,3,-13,2,4,-7]),(65078,![1,-1,1,0,1,-2,0,-1,-2,-3,1,-1,4]),(1218,![8,-15,12,0,7,-21,4,-15,-21,-31,13,-12,40]),(677,![15,0,-40,0,34,14,-5,-13,14,-25,-11,-9,-6]),(1287,![22,30,10,0,-9,-16,19,-40,-16,-9,-17,17,-24])]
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
theorem conclusion : AffineWireTree.Solves t2665 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2665

namespace W113Vega13.C00.N2667
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2667
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2667.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x126c4f45ab8,0x1000200111100,[.raw 2 0x1fff55f 12 0x12c0201380135012e020908]⟩,⟨2,0x651839c5f86,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x9ca7e1da06,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020539053805360a350533052d021904160215020e0f15]⟩,⟨2,0x6333992eb2,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x62cad5f5554,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020138020004]⟩,⟨2,0xda7a14dfd6,0x111201000011,[.raw 2 0x357dff5 27 0x1350209040539053705360534052e052c021f021a021904181415]⟩,⟨2,0x3d8a80a0912,0x101101210000,[.raw 2 0x375ddff 25 0x138013301300605390537053405310a2e052c021908160f11]⟩,⟨2,0x24569a582c0,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x6a6bdd8d72,0x1001210111001,[.raw 2 0x1f7757d 8 0x138020004013002]⟩,⟨2,0x11aa0872cd6,0x1010010201111,[.raw 2 0x1df7f55 25 0x5390537053405310a2e052c021908160f1101380133013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2667.length) := [(0x52278a6a92ae,1,48),(0x163af2480768,3,13),(0xf11639ca6c,3,29),(0x99b14e6268,3,38),(0x1497782f3cc,3,39),(0x1043f75d0c50,3,52),(0x101140da819c,9,14),(0x1fcff3586f0,9,46),(0x2bf8f13a6e0,10,26),(0x1870bfe88f0,13,13),(0x118a69f56194,13,35),(0xdcbc1c7a16,13,44),(0x61785344296,13,52),(0x6050c1a90c,14,14),(0x120ce39e8fc,14,35),(0x268c5950490,16,35),(0xad205d5962,16,57),(0xae39ad629f4,17,35),(0xd2bbd792f52,20,57),(0xc36eafb45cc,22,22),(0x920ff35914,22,24),(0x53305621950,22,25),(0x1b687595218,22,26),(0xb594b4f8f0,22,29),(0xefb6e792b8,22,31),(0x62f44ab85d2,22,43),(0x118ca5cc1e86,22,44),(0x6da70ea6748,22,50),(0x1b026f0c7a6a,22,53),(0x81b5a82be50,22,55),(0x4d579728f50,22,57),(0x4956286b11c,23,57),(0x4f831efe40c,24,35),(0x119c3d1ebe6a,24,51),(0xf362f47423e,24,54),(0x38de4eeef6,25,48),(0x8c8fe82298e,25,50),(0xee14613e238,26,35),(0x1cc2fe0914a,26,48),(0x73295c48d2a,26,50),(0x400114d68bc,26,52),(0xd17ba447760,29,35),(0x11a0d4da43f6,29,44),(0x7d5b53f9304,29,49),(0x213f82a8718,30,48),(0x3c3bcde1c68,31,51),(0x47005e95d80,32,34),(0x4fbaea41466,33,57),(0xfc1e5535f3c,34,46),(0x1c67acad22,34,47),(0x21008f930e80,34,48),(0x6cc34e879fa,34,50),(0x5149ea9de6a,35,52),(0x1814306a43,38,43),(0x615d61b19c,39,46),(0xd2547ce037,39,51),(0xca0a7913bf,40,51),(0x70d51b7df4,40,57),(0xbd25d52f56,41,57),(0x4d64713cde,42,57),(0x44be7a0bddc1,44,52),(0x189c3e32c65f,44,57),(0xd8402c0e70a,45,45),(0x240c73f76db,45,49),(0x5ddd039c1bf,45,52),(0x2b9a2747bb60,46,52),(0x1f8b95844de3,46,53),(0x182abbe4a216,48,53),(0xc501a4d6333,49,51),(0x17b8058b5590,49,57),(0x118246515859,50,50),(0x944fd13ea4d,50,52),(0x210c1f637bc,50,55),(0x2c7f508a033,50,56),(0x5e3fb262fed,51,51),(0x4217f4fbcae,51,52),(0x2ce3eb101f75,51,53),(0x15f4dcd4b2a,51,54),(0x19637ff775aa,51,56),(0x1594cc7cd2d,54,57),(0x585499d96cf,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t2667 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2667

namespace W113Vega13.C00.N2668
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2668
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2668.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x59b6c8fe14d921a1e8a2,0x1000200110100,[.raw 2 0x1fff5df 12 0x1370201380131012e020908]⟩,⟨2,0x21c15e42864334db2398,0x1000200111100,[.raw 2 0x1fff55f 12 0x12c0201380135012e020908]⟩,⟨2,0x24523bc47757dafcdaee,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13702012e0209020306]⟩,⟨2,0xcaa00201c7121a64b7e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x38b779ae83179d97c9a8,0x1000210111100,[.raw 2 0x1ff755f 12 0x138012e012c060135020904]⟩,⟨2,0x23aa144b4338c86e5674,0x1001210110100,[.raw 2 0x1f775df 29 0x2337053305300f2e0a251e22041d081b041922180215080d5019013102]⟩,⟨2,0x47aa4f26de400ff633c2,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x42cd23cb924ac1c84c2,0x1001210110001,[.raw 2 0x1f775fd 12 0x13902380132012e08012f02]⟩,⟨2,0x8afa59dcf4f9bd555222,0x110101010002,[.raw 2 0x35dddff 12 0x1320201390138012e020308]⟩,⟨2,0x1321f1aea6030752b3b0,0x110101011002,[.raw 2 0x35ddd7f 12 0x13202030401390138012e06]⟩,⟨2,0xae5c1ac09a458f89a26,0x111211000011,[.raw 2 0x3575ff5 12 0x1380135012e020908012c02]⟩,⟨2,0x42aa57602a6a47d66dd6,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020138020004]⟩,⟨2,0xc9ea6a959bb01f5602,0x1001100111002,[.raw 2 0x1f5f57f 12 0x13901380132020308012e02]⟩,⟨2,0x164fe89417005b906686,0x110011001211,[.raw 2 0x35f5f75 10 0x12e0203040137020904]⟩,⟨2,0xad4bf9559d87cb136b2,0x111011001211,[.raw 2 0x3575f75 10 0x12e0209020306013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2668.length) := [(0x21f644d0c04144e8da14,3,16),(0x263472b93a9a0535b4ec,3,40),(0x1f3a08655a0446d1e730,3,41),(0x245ecad21cecf6350690,10,14),(0x4710c27e19251a47b4b8,10,39),(0x190e680f9a0f0c02b634,10,40),(0x1928b8117731cdb581484,10,57),(0x37abc2bfc022ad36a894,13,23),(0x10e54aba9244cb2665a4,13,24),(0x65587abe0e5ec754328,13,25),(0x2a4ebb1bbf1894ae01e,13,39),(0xd89f6b8375551a73a4be,13,45),(0x174331b906853962b129e,13,52),(0x1fe6d4211828323244f2,13,54),(0x6ded42f1481b15aff91c,13,57),(0x9e4cdfc6645d2feba28,14,22),(0x390b18d8370d9a07350,14,24),(0x1ea441df1c91010a95514,14,35),(0x21ee64a07da72351b190,14,43),(0x123116ca671fb2dd672d8,16,35),(0x1cb0659b72a6eeda9424,16,46),(0x267c7146f8d3406300198,18,35),(0x5ce6e825d66404741acc,18,46),(0x15ae32806583cf753b02,20,51),(0x16fd00bed25ca87376994,21,35),(0x7e4e4ff25a86e043b2c,22,35),(0x878e7806841a31ba84,22,38),(0x40d91251c48dad0b9730,22,46),(0x95931b5e53573ef26df0,23,35),(0x91d9208e27bee6ca52e,24,38),(0x184975252c55bf8c239c,24,39),(0x259d3a4fa9b09101e54c,24,40),(0x6bcb9d8b182941c7fab4,24,45),(0x250b6c9796e8e2ed49aa,24,48),(0xb37237662fdc9a6530dc,24,52),(0x2714e8715aca18b73554,24,55),(0x221eab64a77889dd477c,25,32),(0x654e2575d5c8e330fcd4,25,47),(0x106ee7e8e8e00510caf84,26,35),(0xaf0a7f96d7e67a1d4a08,26,52),(0x5c15438b5204b392776,29,39),(0x137e08515026256ccf628,29,51),(0x231be147c0b3f4836c03a,29,53),(0xcb2e642df74de6044536,29,56),(0x17f27919457a6d00d394,31,35),(0xe4016beb5b60009daf0,31,43),(0x219acdace6732d52cb60,31,46),(0x2465edca353706007b8e,31,51),(0x5df20fbed9b74c50418,32,39),(0x1b01621d8bb209a87ec12,32,49),(0x14ce4d1795b9a625973da,32,52),(0x1f4017818503978be5d96,32,53),(0x2d6dda57dea04e43162a,32,56),(0xf15b5f2547ba84eb5c,35,39),(0x1411a6025c07c3f73966,35,40),(0x19b6fc0b617ab68d78d,38,45),(0x16614804d06f384d9293,38,57),(0xb850dd99578f4378feb,39,43),(0x2196bf542d1578a91c90,39,46),(0x151fc3f3cce91fb858a,39,47),(0xb5982bb1ef161cd0f5,39,48),(0x225ceb2fd4daa9480e84,40,46),(0x171b2f6705a70a071a28,40,50),(0x12ece7a8001f8e6c24fa,42,46),(0x8215b27e3f6c66ce26a3,43,57),(0x189cd329ab3cd831a0d63,44,52),(0x9f3f91fba4c0e674bad1,45,45),(0xd573103ca28a6d19ce56,45,52),(0x690c13baa6f75fcfa74c,45,54),(0x36af85a1727b78a5d57f,45,56),(0x727aafe9f283f3591177,47,52),(0x1e57354aa349e397a4abc,50,56),(0x173859f26891dea3061e5,51,56),(0x1635e58849e420ff0dbda,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6e9033f2f174efc06cd4,![1,-1,1,0,0,-1,0,-1,-1,-2,0,1,4]),(0x6a3dc51105b12ad3e14,![2,-3,-2,0,1,-1,2,4,-1,1,2,-2,1])]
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
theorem conclusion : AffineWireTree.Solves t2668 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2668

namespace W113Vega13.C00.N2669
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2669
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2669.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x5e68df16ea03a,0x110201000110,[.raw 2 0x35fdfd7 21 0x1300205370535053405320219061802160a000a11]⟩,⟨2,0x45c4840b0427c,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c020537053305300a2e021d04180216020e0f11]⟩,⟨2,0x11cecd63a8ec8,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020537053605350532052d05250419041602151413]⟩,⟨2,0x23b8c987dc8e0,0x1000200111100,[.raw 2 0x1fff55f 25 0x12c020f37193505250a22021d061b02190818020d0a072315]⟩,⟨2,0x1a8cdebdcc9cc,0x111011000211,[.raw 2 0x3575ff5 21 0x537053305300a2e021d04180216020e0f11012c02]⟩,⟨2,0x2274ee6ca132e,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x4310c1b46656,0x111201000011,[.raw 2 0x357dff5 10 0x135020904012c020704]⟩,⟨2,0x1c6da1305e1c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x22df7405f02c,0x1001210111001,[.raw 2 0x1f7757d 21 0x5370535053405320219061802160a000a11013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2669.length) := [(0x8fe1ae4e0d02,3,38),(0x3de1813c66788,9,14),(0xab1da147b61b4,9,43),(0x8187f9cdd3704,9,46),(0xe2847a31e2500,10,13),(0x7ebb22cb23be0,10,26),(0x4c1f6c1239294,10,33),(0x4a060e7c453fa0,10,44),(0x80a2e578df5f8,13,35),(0x73f306661a166,13,44),(0x623b5ddbcde48,13,52),(0x3556403a99b10,14,22),(0x9165e7f5232f6,14,51),(0x698326878ce7a,14,52),(0x1c614c72409b6,15,45),(0x17bc20091c71c,16,35),(0x553ee75e117e0,16,48),(0x397cc584639d4,19,35),(0x44720e0646ac6,19,55),(0x1fb73934c6878,20,32),(0x3b7b4de8d8670,20,35),(0x4328523e322c,20,50),(0xc2fd5021fa32,20,55),(0x4d0d9282f218,22,22),(0x3535b13980d50,22,31),(0x31089f841352,22,42),(0xf9dcd06b335a,22,44),(0x769c987bedfb8,22,46),(0x5b32dd1ee1f6c,22,51),(0x583d88efc69e0,22,53),(0x4beb77bf6b062,22,54),(0x108e630e307360,23,35),(0x80f7d1db7c030,23,50),(0x89f2f7dbce036,23,55),(0x920ba4aa8ebe4,24,24),(0x6d5d5f8be03c,24,40),(0x12f1aee42a9bd4,24,51),(0x1bd8dd1d5e9ab8,24,53),(0x10b0ce87bca05e,24,54),(0x4d8d4cf49e7c0,25,48),(0xa119e786ac5b6,25,50),(0x28b235dfd0508,26,35),(0xcb843c5f6680,26,48),(0x22e1e211bfc0,27,51),(0x2d87ef227a078,29,43),(0x7f91ff99f4268,29,48),(0x70a3ab1eecc06,29,53),(0x2d87ef227a078,29,54),(0x2057a68b263be,30,50),(0xc6d0951d91146,31,48),(0x22ae0cc9df29a,31,50),(0x10404287fc9c60,32,34),(0x505a5eb0957f4,32,52),(0x38563d730889c,32,53),(0x16db9dad054,32,55),(0x481374563770,33,35),(0x3f387de013fd0,33,52),(0x8c863a5c72dea,33,55),(0xd5fedb4cc628,35,41),(0x1d260d03114e3e,35,49),(0x6c6f123ca8532,35,52),(0x351b0e583344,38,55),(0x88196c30563b,39,55),(0x105e5bad773f4,40,50),(0x8d0113b4bc0d,40,55),(0xe072856a52a6,41,55),(0xc745301c32f65,43,51),(0x1f6d07750f5e2,43,52),(0x3e0884a2c66dc7,44,52),(0x355bf0ed49362,44,55),(0x1061f3f0651b29,45,45),(0x5bd7e271cf99f,45,47),(0xb712cfb52d65f,45,54),(0x11a3f63f671214,46,48),(0x247a89e1379baf,46,52),(0x5977195ceb4a6,46,53),(0xdee3b9de87f5e,46,54),(0xe84f363344c2c,48,53),(0x122fde30d2b338,50,53),(0x8fda8a2a739c8,50,54),(0x23cfdf5ca54ce8,51,53)]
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
theorem conclusion : AffineWireTree.Solves t2669 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2669

namespace W113Vega13.C00.N2672
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2672.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x19e5fbae90ab93e15d5fb9adcc8,0x100100111200,[.raw 2 0x37df57f 8 0x12b020134020c04]⟩,⟨2,0x192d8f8862bfec4cd9579f2dbe8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020134020b04]⟩,⟨2,0xca055c36ebfe7abe94beaa1530,0x1000200110100,[.raw 2 0x1fff5df 12 0x1350201360131012e020908]⟩,⟨2,0x64babe10326bd525dabb4ae6d8,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020136020004]⟩,⟨2,0x21794a546d73d3c824902dec68,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x29171ce0eaa0f48251bc7958e8,0x1001210111001,[.raw 2 0x1f7757d 8 0x136020004013002]⟩,⟨2,0x2f60650264adecbbfa5e0bd8b0,0x110211001011,[.raw 2 0x35f5f75 12 0x1360131012e060135020904]⟩,⟨2,0x497b5be2533165191398d4f580,0x111011000211,[.raw 2 0x3575ff5 8 0x134020b04012c02]⟩,⟨2,0x588677fee191d5b5bf354eb570,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x706480ca63c5a474d0d1da308,0x1011011000211,[.raw 2 0x1d75ff5 8 0x134020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2672.length) := [(0x4e524622cb3c928b239571c23e0,3,15),(0xf275e8e17f84bb8a62596d5018,4,43),(0x245b01b7f32f77f40e6d0ec71b8,10,43),(0x86e15ad3d275dd09322f41414e8,10,53),(0xae5a88dbae817371fdfd50ee0,13,24),(0xafce39d8315d642cff8faf30c98,13,35),(0x4b18ec816234680734804ff6a3c,13,49),(0x14181df584f72911499f9a50a68,13,50),(0x10e5399e885779b5da678027408,13,53),(0xd8ef6ca361f40ccc5f4520f678,13,54),(0x8e43a72833a3e78d76d652e7a8,15,43),(0x3a2ad1fb516aaab47c4349ba58,16,50),(0x382efe38e265aed70d0fec32508,18,35),(0x27b7017095e905efd615718dde8,20,35),(0xe6d1effe4806ac3e9355fc408,20,53),(0xad5f925952d0196d65af6a9f8,22,22),(0x5151109fec5d96aa7c73949ee0,22,25),(0x473c96967081eff473287d8570,22,35),(0x1cdfdc243a8c6d554fe1bf6fa0,22,39),(0x2f3ec4a567790a2dc8393ee8c08,22,46),(0x6b9a53b6e57b46dc4541cce4e2,22,49),(0x3f6f4e0ce11af83fc1a22b4fd40,24,34),(0x226f5281dbe38ffd8c4664c898,24,45),(0x26a8f92754c2a23e70748cd39d8,24,46),(0x193f413b42d532dbfd9fbdf32e0,25,34),(0x415dba074483441ffa0e301490,25,48),(0x28328ee314cc0ad2df552f54bc0,26,34),(0x3ddba04220a0e528cc0a45d7622,26,49),(0x6dd336dda2e3b5ffcc70fe69c8,26,50),(0x4acab439521eda7e634cb0a4100,26,54),(0xdad12e5aaddcaf47b8dcb0b6e2,28,49),(0x11f3717e5849e7f32c1278d69d8,29,35),(0x7219dca7018c8a0798e21b16d8,29,43),(0x374dbfc2a539f48285de09fd640,29,49),(0x142346ec9aa342bf8c2f6685350,29,53),(0x545631cd0262fd32d7127eea488,29,54),(0x3a7dd5bef8a2a820c94b3f4ba96,30,49),(0x1448da1a2d7b99010f08dd33520,31,34),(0xa8b7a4bec3ab2276b57cc04f10,31,48),(0x3e19d6e5a9192dfbb00dc4697d0,32,34),(0x33a72a77973f65e4d3604cb658a,32,49),(0x52a6147ed10d604cfa6e2d46b10,32,54),(0x29c5a85ff413f9d3054a9a511d8,34,43),(0x3b2ac49948acd154cf1742731b0,34,50),(0xf8be10ddb36a79781a3cf54f888,34,52),(0x23e0b0a0acbe469d5d91154800,35,40),(0x17558422b47257e8563cf4f3f94c,35,44),(0x441b4019157605bf13d2671e7c0,35,45),(0x87b87f66a3da131f042bfd40ca0,35,53),(0x114ec1fce0e624b996166b14fb,38,49),(0xe9e03965be206b9bb4cdbec54,38,53),(0xaffbd1ee132806b0c34050d388,39,52),(0xa7ccd0fc369c5b80f23856dbc,40,45),(0x1e17c118d29852dbdc604c032c8,43,43),(0xccb08d7c70635d420c618140a8,43,44),(0x4940152cddb2bf19f8c6cb1a83c,43,45),(0x127a0acf4fac76919881ad7ae18,43,47),(0x264e7add302e2bf41c93eef1f92,43,49),(0x44f4f4772ade043abde7986e408,43,50),(0x215b5f923ea28e7326a8b002ff0,43,54),(0xd92fee3695d723a74bb1c0ce1c,44,45),(0x75dd325a1eed4a856bbb2c5f28,45,53),(0xfbcdd60e926a4312038db2d90,46,48),(0x375ddcb170aa705664202eaa287,46,49),(0x1c8e4591a8f010585e77ad805a0,46,51),(0x19537b3b32194ecdbad6bad4f8b,47,49),(0x5d837ac74ee30165129927ccd10,47,53),(0x12a5dff5693bf4f79c29253d7c0,48,51),(0x32b6ae249281dd25da132e1628,48,53),(0x50fb8f7e16003ece25acc408c2d,49,51),(0x98a856b492dac5c73e9def2b5b2,49,52),(0x17555831789b36334944efb5734,50,54),(0xb84b78021a412bc7fa985ff4ac8,51,52),(0x21eca58587400b8fbeb572d305e,52,52),(0x74468adde55b1691875970eead6,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xc913c7ffebbcd94c50f56040,![3,-26,2,6,-40,-4,11,6,-4,39,0,32,20]),(0x141211d51c38cb935be02ea3568,![4,-1,0,0,-1,0,-1,2,0,0,1,-3,0]),(0x130b6605536afc0b22abbee70,![2,10,26,18,-12,7,-40,4,7,0,1,12,-16]),(0x1413f98747f3127c6ec18d138,![1,4,1,13,8,-21,-15,-33,-18,17,-5,33,40]),(0x3b9e38fc729f14634c8188d0b8,![3,-1,2,0,-3,-2,1,1,0,4,-1,0,-1]),(0x7637901e244af27095073578,![3,23,0,40,-26,17,-3,8,-15,-1,6,-31,24])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2672 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2672

namespace W113Vega13.C00.N2677
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2677
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2677.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1a879465644d630f3c4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020134020b04]⟩,⟨2,0x2ae609d4f3e3b7f3164,0x101001020011,[.raw 2 0x377dff5 10 0x13a02012c020a020706]⟩,⟨2,0x121f87fd314f613960a,0x111001020011,[.raw 2 0x357dff5 10 0x13a020a04012c020704]⟩,⟨2,0x8b4c7edeee241da0f4,0x111011020011,[.raw 2 0x3575ff5 8 0x138020a04012c02]⟩,⟨2,0x81a2ecbce1a5818fd0,0x100100111200,[.raw 2 0x37df57f 8 0x12b020134020c04]⟩,⟨2,0x202d2fa1e68b4c0262,0x1000200110100,[.raw 2 0x1fff5df 10 0x1350201310209020706]⟩,⟨2,0x1d919c28ec2aa921a,0x1000210110100,[.raw 2 0x1ff75df 10 0x1350207040131020904]⟩,⟨2,0x1a82c916c6c360ae08,0x1010110121100,[.raw 2 0x1dd775f 10 0x12c020a020706013a02]⟩,⟨2,0x7e21ab53c855682ede,0x110201001011,[.raw 2 0x35fdf75 31 0x1310201af3804bf3501af341029092602de225a1b141a02f218460e08fe15]⟩,⟨2,0x44c89a74e4045259ea,0x110211001011,[.raw 2 0x35f5f75 10 0x1310207040135020904]⟩,⟨2,0x450d26b39ee67e6c4a,0x111011000211,[.raw 2 0x3575ff5 8 0x134020b04012c02]⟩,⟨2,0x721a225b4e4141d34c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x14306e52edb3dca1b52,0x210001000111,[.raw 2 0x3dfdfd5 8 0x136020137020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2677.length) := [(0x2db198442a69b757c18,3,16),(0x647a9a2cdccb696934,3,39),(0xb238420fc135742646,3,40),(0x26807f893c6bc29bb6c,7,40),(0xc466c7a6d8420fc95e,7,42),(0x15a3fc28d52cf6199e8,10,40),(0x2b2c9ae83bc29779750,12,13),(0x5107ef3aea5fda7100,13,18),(0x1c5042f8d9e56ad60,13,39),(0x14291b97683f39410a,13,40),(0x2348d0394d3d2f7eaac,13,49),(0x111b8069c01e976fd1a,13,54),(0xa9314b64213092fa50,14,25),(0x52598d9b5dafd6a7950,14,35),(0x20a1b500384e5f53c34,14,44),(0x12722558484121e77a,14,45),(0x2047b45040023d79c70,14,54),(0x34d40a659bd729d5970,15,44),(0xde7429cd3bbf99e108,16,16),(0x9a06dfae94d0b77520,16,26),(0x1459b47bc1705c87c18,16,46),(0x5a6eb21e9006205f3c,16,49),(0x61a520c824f3039a1b8,16,54),(0x717e54bab38211936c,16,56),(0x1e51960fb5f5301b63e,19,49),(0xe0acf33d5dbf888e08,20,24),(0x43a1a7018c608c4a57c,20,51),(0x61c243648dd81576128,20,52),(0x1993cb37d9a6f4bfe58,20,57),(0x1754decaf40df2a17ac,22,25),(0x159a838e059ecc5a48,22,39),(0x889a92d74dfb8200b0,23,34),(0x172f59c2113af0cb11c,24,24),(0x1abf52d4470629e6b0,24,29),(0x9ef3094fc9aa2125b4,25,29),(0x3f94cbd1a2ddc808e20,25,34),(0x1109d7d71b2f2faf00,25,39),(0x2fb606126383c787c10,25,51),(0xb3ddfb71819529a30e,25,55),(0x7496785cd6b91de1b80,25,58),(0x3cae8ac0f96bcafc4ac,26,49),(0x26c59176a2ffa7d1a4,27,36),(0x1a476f7c77c1ebc82c2,27,49),(0x3177ccecfe413b04064,28,49),(0x3299f362e4bef54f8e2,29,49),(0x272cf2b321ed3f2e200,30,34),(0x469e78ed672369188a,30,56),(0x1b9d5a81fc183e507ca,30,57),(0x7c0b856e7f1590d098,30,58),(0x487f0a2f5524185716,31,43),(0xfffa3026c98233b272,31,56),(0x75c0ee2ee8fbeb0778c,33,35),(0x16dbc870511d87d384e,33,49),(0x2cc7be91c0f3948cf68,33,58),(0xc2b45af147ccdbd79c,35,40),(0x2780f01a00e37c8076,35,42),(0x3e011db50fd8743052,36,51),(0x3f1f64a173f9c30dcb,38,49),(0x884a934483a3db534f,38,53),(0x555971725c6464a034,39,45),(0x41283d6e01a7033690,39,49),(0x1bddbc7ffdfda17bc0,39,52),(0xe30100be1850934ff7,40,44),(0x3388841cb43a3dffe,40,45),(0x619c42a690add9f5e7,40,46),(0x34a7bb9733e40a228c,40,52),(0xc95a4a8c75e5ebfc7,41,49),(0x153b2e62eed4eb6d02,42,45),(0x5852d0af2e88871e91,42,49),(0x11d030c711e4f5dc26,42,50),(0x1cb4250f25146a9882,42,52),(0x9b8dd2f1ecb3f66f844,44,51),(0x43f33cf099e0640f7ab,44,55),(0x9cb6e2f8c7cafe16a1,45,51),(0x12aea837e41e67daf65,45,55),(0x60a1a153f3b208fbff4,50,51),(0x32ed32f018d50bc9d79,51,53),(0x320a096c52b3be73b1a,52,52),(0x28b3e73e6af48df9508,52,57)]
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
theorem conclusion : AffineWireTree.Solves t2677 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2677

namespace W113Vega13.C00.N2678
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2678
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2678.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1ced13dce7b19e05a1e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020134020b04]⟩,⟨2,0xeeb67457709068a1cae,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020a04]⟩,⟨2,0x9b7438835a72774442,0x111011020011,[.raw 2 0x3575ff5 8 0x138020a04012c02]⟩,⟨2,0xb11ce974d3b437f760c,0x100100111200,[.raw 2 0x37df57f 8 0x12b020134020c04]⟩,⟨2,0xc64bb09a77fb71afa86,0x101201010011,[.raw 2 0x377ddf5 27 0x23391e3805370f3519310f30052d041d081a061402133c17013a02]⟩,⟨2,0x9a2b27902ccbe98431e,0x101021010011,[.raw 2 0x377ddf5 6 0x13802013a02]⟩,⟨2,0xa9e71deecf92fa5622,0x111011021011,[.raw 2 0x3575f75 10 0x138020a020306013502]⟩,⟨2,0x9001902829e87b13cb8,0x110201001011,[.raw 2 0x35fdf75 31 0x1310201af3804bf3501af341029092602de225a1b141a02f218460e08fe15]⟩,⟨2,0x7e3a014c69a16df7e58,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x1d58798a0679237871e,0x101201010001,[.raw 2 0x377ddfd 8 0x13902013a020104]⟩,⟨2,0x2063b2ed7fc334d4710,0x110002000111,[.raw 2 0x35fffd5 14 0x13602013a0139012d020702030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2678.length) := [(0x125930625fbd8c8662d8,3,13),(0x25f6f6ba138dd79c7ca0,3,14),(0x416687163958e63d8b6,3,40),(0x94e47cef41b744877c2e,3,55),(0x2b75413db6cbbdce87e,10,40),(0xd2d601a7d5fc5dfd110,13,35),(0xeed35975cf08ff8ae8,13,40),(0xab64c3904697bb2f8fc,13,49),(0x17bd5f48f1a0340ef266,13,55),(0x1e1646894fc368f781de,13,56),(0x841062cd242b35e5634,14,35),(0x3937a825c3a86aa0f4a,14,45),(0x355dbcd6c271d4e902ee,14,54),(0x133a6a71508930424a22,16,54),(0x3e9321f1347a96368f6,17,45),(0x199f204bb12f0ec432a,18,45),(0x2f22df51ed047abc89c0,18,54),(0x1e22870ade57105c6e36,18,56),(0xf35b568d04172315420,19,56),(0x29bcd6630a5dcb75d5c,20,24),(0xe6083ecd6c644ac0218,20,51),(0x25766880b7f1f1c7da1a,20,52),(0x3f45fc83d108067c76,22,39),(0x17bd9968b5790c00a3f4,22,45),(0xc222398d6078a9845fc,23,34),(0x21942a3996b0ca5d9014,23,35),(0x100a8d001dedc2a11e34,24,24),(0x76dd601ecfac1fbdfc4,24,29),(0xb4e0f814417ef15d2c,24,39),(0x112282e9065bc7f12ba,24,40),(0x124c754ebe65468a2e4c,24,51),(0x731cf4ebe1efc8a2584,24,57),(0x76495c97911afc9f54,25,25),(0x6a3ebbc02a63c13484,25,42),(0x1a0f4055ed645a8f173e,25,51),(0x13a7bf97a9dd01d6d8c4,25,54),(0x23a832d65145fece6a16,26,49),(0x682ce0dc096aa6903be,26,51),(0x62c4f974f6fef54bf42,26,54),(0x642752a06c52c149e72,26,55),(0xad78e740e6215b6f3e,26,57),(0x23f6355e152c2dd45690,27,49),(0x89ea4b9b59583ea2a9e,28,49),(0xe5298d6e0ba7e424d9a,29,45),(0x132708b87d0da75ae6aa,29,49),(0x1c30fc11eed70b7570b6,29,51),(0x7468ee2af4589eb8b82,29,56),(0x8d240f4a997b687192a,29,57),(0x1c0448d41f8a178de0c,30,34),(0x4c04b1143442799bca2,30,49),(0x5a7a2dcab6a60c874c,31,56),(0x4edb67816bbea0e0ff0,32,43),(0x57f0aabe49d28540954,32,50),(0x187766910f07b440f7ac,33,35),(0x373ef5157aacdb22654,33,43),(0x14cd135772944d89100c,33,49),(0x1970b84e52f81096e97a,33,51),(0x1c7fb2242f726ab9946,33,55),(0x7fe7b7085466c514774,33,56),(0x78df5cb50f7636aa2a,35,40),(0x1a0f4cf7b56b76f21fc,35,41),(0x31ce9e47d3d557ecbb2,38,53),(0x2b03cb8e9dbf2cc61c1,39,45),(0x2f730a1df0590bc08d1,39,49),(0x5f1b275cf7002a719b,39,52),(0x11ece0d4b362331fd27,39,53),(0x7e0ee27b17b1c8ca2c,39,58),(0x10ad9ec9a0915c66c74,40,45),(0x236ae99d6442af0db13,40,50),(0x165a5f1e921568c21d9,40,58),(0x2e2da635152e1fd02b6,41,49),(0x2bde1d162a573355b3,41,56),(0xc4761fc583e849373ae,43,43),(0xce56d3c0f35318c87bc,43,47),(0x179c8fd27c64741b33ff,43,50),(0x6dfbc54281510377c58a,44,54),(0x7295810dc8df6987ef2b,44,55),(0x219e6d29f6921d679344,45,57),(0x4bd3a2a724ee9c52ae4,51,52),(0x3c47263b83ca18427bec,52,57),(0x21b62bf596f54bb783d,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2678 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2678

namespace W113Vega13.C00.N2679
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2679
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2679.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6430cc4c5eeae79ebf6c6,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020a04]⟩,⟨2,0x292d848a2f7a57043d6de,0x100100111200,[.raw 2 0x37df57f 8 0x12b020134020c04]⟩,⟨2,0xbaa47c628671ce4f9e76,0x111011020011,[.raw 2 0x3575ff5 8 0x138020a04012c02]⟩,⟨2,0x2e41b2ad7c797a81a2046,0x110101020001,[.raw 2 0x35ddffd 23 0x1320205390538052f052d052b021a04180216020d0f13]⟩,⟨2,0x14271009bebfda3286e54,0x110101021001,[.raw 2 0x35ddf7d 27 0x13202030405390a38053605350530052d0a2206180216020d0f15]⟩,⟨2,0x62bd47b9f8cd7a2ed9784,0x120101010001,[.raw 2 0x37dddfd 8 0x132020139020904]⟩,⟨2,0x84b8defb34048ad0e0b4,0x110001000211,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x7115c3f74c135392f1e6e,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x1ff10664bd1f5a1bd9b84,0x101101210001,[.raw 2 0x375ddfd 27 0x193501af333231642b042a0129281d0a1b14182817029315013902]⟩,⟨2,0x16e62d6e807cdb0e9914a,0x210001000111,[.raw 2 0x3dfdfd5 8 0x136020137020704]⟩,⟨2,0x34dda274cd74fcd2e4940,0x101011020011,[.raw 2 0x3775ff5 8 0x13802012c020a04]⟩,⟨2,0x8269a57341d2f43ce14c,0x101011010021,[.raw 2 0x3775dfd 25 0x138020a3905370a3505320f310a30052d0a2c061604141e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2679.length) := [(0x8fcd6e89232c7c18fbc,3,39),(0x1f5be8514e3e9256e946a,3,40),(0x112cdcacda0c0a8ca18a8,7,29),(0xc3841ed54d79c62f77ae,13,40),(0xb7e5a8e6d3836afc4e4f8,13,44),(0x4912aa12baa665af5eba8,13,49),(0x1f911fba2719a8b38da78,13,51),(0xa8e242de9a954a7782c,13,55),(0x32d47b91c4df4a3436268,13,56),(0x134721a7061ff171915fe,14,45),(0xe04ce2132ac13dda543f4,14,54),(0x2a83cc0b6c73bea0db4e2,14,57),(0x9e6eebae12da53f6260a,15,43),(0xcb25d3746e4ef39eb07e2,17,54),(0x3bd561401f19a428247a4,17,55),(0x2f3023892149a8e607926,18,45),(0x1b7a26e348d8b937abf818,18,54),(0x12ad0046d0311927a40e14,18,55),(0x1974b8f91e0287e733350e,18,57),(0xc4bdfd233e04a423612a8,19,56),(0x277d72f4edcfb4c4decc,20,39),(0x69a908207870852db08a2,20,51),(0x35231fa4895f6e9c061ac,21,51),(0x27298e142f70ac8eafb4,22,39),(0x12ea82429d1348e92dbc,22,40),(0x7b0a5658ffe383818c7cc,22,57),(0x293c2ff50ba1900d7529a,23,43),(0xa50dd787fabb68cba5486,23,51),(0x1009dceb090debb2c4c34,23,55),(0x8ca3691cb0488cd589f24,23,56),(0x5577b0ad0d34ef056a228,24,24),(0x14e8796780c506083ffc0,24,29),(0x8d206eed471e242f26300,24,34),(0x14d30341da39d99e1928c,24,39),(0x29f989fae194460c8ae7e,24,43),(0x4970d3954f872effc54c2,25,49),(0x234b0143d40c7491dfaae,25,50),(0x5988bda1fc417062554b8,26,49),(0x61fffe94db4b343537e9e,26,56),(0x134721a7061ff171915fe,28,48),(0x134f7893325acf95280d6,28,49),(0x8f3f954a78c3ea3e32a1e,28,50),(0x142ef59f0fdcb2b3de1b4,29,30),(0xbd1e835ca996fecdbe3d4,29,36),(0x75af040d363c45ffbc04,29,39),(0x60d527d6af40c24525d10,29,56),(0x3f223f744e3351671b4f0,30,34),(0x21d78a60e1508dbeb4b6a,30,49),(0x5095905e53cb2980e5cc,30,50),(0x68cbd6a8d73f5ba1c7de,30,52),(0x9b111c6e062ce259a18b0,31,57),(0x585f272f2384806774d72,32,49),(0x8d7a0a1619f52c92acf26,32,53),(0x606e745f8cdc7f3f2cb94,33,43),(0xbffdbc3824278517e3658,33,49),(0x6d64c4fadc34004eb94e2,33,51),(0x56b3a130c9433dffe62aa,33,56),(0x30c4d240527a12a0eb528,38,49),(0x2daa504d95535c0bd126b,38,53),(0x2122af930bbe0b231ff49,38,55),(0x9469af8f81f5f084004e,39,45),(0x1ddeeb4fb8c3514f045ac,39,49),(0x205841c20c7e9b37d54ce,39,52),(0x10d725e41d48af9799a4,39,57),(0xc6535e5361aa474a13e,40,40),(0x7b84bca8649ad97e002a,40,51),(0x2ca9050838489e16a1389,40,52),(0x11882ddb8f33bb0c3ae99,40,54),(0x3655eec0c2471b566e21,41,43),(0x16aba05b44c9fcde16e4d,41,49),(0x362305fc0ea3e41730f3,41,50),(0x18898c82019c6bd8ed0c,41,51),(0x8d985de6ec88cde28f3a,41,56),(0x9f166d089831ff3472a0,42,45),(0x4319b51f7acdf61f3ad1,42,50),(0x1d565ae5a7756abaa4b23,42,57),(0x951a6cca11402e6a5d847,44,55),(0x7c1c8ac1e2e9bf6dcb9c9,51,53),(0x766dcb5d00c498421adea,52,52),(0x137521d4880f92e22ab567,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2679 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2679

namespace W113Vega13.C00.N2681
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2681
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2681.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x8c49aaa4fad4f2388fd3e,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020a390534053305320a23021d02190218040d0a030f15]⟩,⟨2,0x19276b627e7299a1a48d20,0x100100111200,[.raw 2 0x37df57f 21 0x12b0205380a340531052c02190218040e020d0f11]⟩,⟨2,0x166b8f7f70558aa75af4d2,0x1000200110100,[.raw 2 0x1fff5df 35 0x1350201e1393234323301c831042801270a1b0a1a1e1928170a0e0a0d02de0902ac1b]⟩,⟨2,0xf087977fa09f025e0b970,0x111011020011,[.raw 2 0x3575ff5 25 0xa390534053305320a23021d02190218040d0a030f15012c02]⟩,⟨2,0x5dff651e2886ba261189ea,0x110100201100,[.raw 2 0x35dff5f 26 0x1390138013306012a01290128012701261421141a461901af11]⟩,⟨2,0x364509ba7d0e6f0de83a9a,0x100100210100,[.raw 2 0x37dfddf 40 0x139013501330632383234029331192e322d0528022708260a1e0182190182160a0d01c80303a91b]⟩,⟨2,0xe2605888082498fce16fa,0x110210001110,[.raw 2 0x35f7f57 23 0x1390205380a3505330531021d02190417020e0a090f13]⟩,⟨2,0x113638106481b0e437d880,0x1001100111200,[.raw 2 0x1f5f57f 25 0x53805370f36052d052c041d0c18021602120a031915012e02]⟩,⟨2,0x1ca27a672abdfdfcf74850,0x110201001011,[.raw 2 0x35fdf75 23 0x131020a39233519340a330f2b012a012922180a0d5513]⟩,⟨2,0x5bbd71876e56f1888ce546,0x210001000111,[.raw 2 0x3dfdfd5 8 0x136020137020704]⟩,⟨2,0x41541f0c967841303e85a,0x111201001011,[.raw 2 0x357df75 10 0x1310209040135020704]⟩,⟨2,0x4adc59308733d7a4d69eb6,0x110101020001,[.raw 2 0x35ddffd 23 0x1320223390536232d01260a23181a0618020d0a034613]⟩,⟨2,0x13fe0dbf65297f8dc86e4e,0x110101021001,[.raw 2 0x35ddf7d 21 0x13202030405390a36052d0a2202190618020d0a0f]⟩,⟨2,0x5cd107f61fc264538bd06,0x111001001211,[.raw 2 0x357df75 12 0x13602090203060135020704]⟩,⟨2,0x4f622cd598e0e803af12fc,0x120110001110,[.raw 2 0x37d7f57 25 0x139020f3805340a330a32052d021902180216040d0a030f15]⟩,⟨2,0x3bd49d98e79de9b5cdec2,0x1001200110100,[.raw 2 0x1f7f5df 10 0x1350209040131020704]⟩,⟨2,0x728d40d571f258566ad32,0x1210110001110,[.raw 2 0x1dd7f57 8 0x139020c04013302]⟩,⟨2,0x272d1d2f7e177d0afdb430,0x1001010110120,[.raw 2 0x1f775df 19 0x5390a36052d0a2202190618020d0a0f013102]⟩,⟨2,0x50df5f60f72990b1f6ac4,0x101011210011,[.raw 2 0x3775df5 30 0x1b93901eb33322b0228281e0a1d141b281a5e190a131e0d02b617013802]⟩,⟨2,0xc8c28a04d1b6d508036b2,0x110100101200,[.raw 2 0x35df77f 19 0x13901380133060a36053102190618020d050b]⟩,⟨2,0x18cc71930259e2f0bef3d4,0x1001011010211,[.raw 2 0x1f75df5 19 0xa36053102190618020d050b01390138013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2681.length) := [(0x33e4204a7bf72cf3259778,3,40),(0x68221a2901618e5dda9be,3,41),(0x13aa8e6a6e0d82c85fda5c,3,42),(0x34a97f3cf4e771776c13d0,13,18),(0x1ee9641a7e234951f7e8,13,40),(0x2bee011c9cc897662a2124,13,54),(0x215ab934fa72b5cb92e5fc,13,55),(0xe51a81aae3e4b0acd5a64,14,14),(0x3d1cf9531d34b9a439200,14,15),(0x19ef35c938fd389809fa88,14,16),(0x15deae0a1304d9dfad59a8,14,22),(0x1dcea9db841f872e1c9718,14,55),(0xb76ebc73aa82ecd95cd6d2,15,55),(0x4512415436677b0a3b2ada,15,56),(0x110353c4cf7185bdad4977e,17,55),(0x5e9bd73ea9861c62b5d60,18,22),(0x47f7d7267b1d2ff2c9c78,19,45),(0x27321bc791e9c111be0cc8,19,51),(0x3f86dbdcebd766cd419224,19,54),(0x2347cd0fd5cbbe57782ab8,22,23),(0x5df31c7aebfb379865014,22,24),(0x10cdb0e92bfe6bcfc8a90,22,26),(0x202f42a2bd7318a66e0158,22,31),(0x67fae9b179e6eb625862e,22,40),(0x428b51caf28d6b465387cc,23,25),(0xf6ae76af2ca803f5b74cb2,23,45),(0x32f5f391702a9b434676b2,23,51),(0x325ddd7fdfd26d04bc5442,23,52),(0x25f8cb21dfcd3f742288c0,24,24),(0x5c90316534d6402239fc10,24,25),(0xb783f362d443c3b67230c,24,30),(0x77e9fd33390dbaaa2b95c,24,39),(0xe02c577141cdd2a52f064,24,40),(0x17b6697218e3c829ba25c,24,42),(0x626c5fd4427dd9289e4c78,24,51),(0x3a301ce7bd5adb5fee6184,25,25),(0xc5efc4f8ba9889729082,25,39),(0x4904bcb8d8e92e44265aaa,25,52),(0x1ae2b4a84663dfb2daa8,26,39),(0x334c850b6987509f7e7da4,29,29),(0x40e6fbe56c8fe9f48909c,29,32),(0x46e8253728f798a4bcbe,29,39),(0x6a288e4d2e30e6f566d4,29,40),(0xf809f10035c08f38cf5c,31,39),(0x18d2c6a456de0944e87ff0,32,56),(0x7356bbe9cec2f3df2e5c8c,33,54),(0xdae89a6184ef2574f65c2,33,55),(0x1b8909af76ad23e2de5f3a,33,56),(0x1515bb23bcd2303b5659c9,38,49),(0x155f5095df44ba71066616,38,53),(0x1695dec6c8348be610eda,38,55),(0xeb90129acd3f493c23af8,38,57),(0x6bdef6c2b5a6397595024,39,43),(0x13fd55e25065c1500b480,39,49),(0x1025b7d190f3bfe4cfd52c,39,50),(0x309ddad11157691ad35c,39,51),(0x2050e4832d5d4f250bf60d,39,52),(0x154b2634158ec5ccabea0,39,54),(0xc8852dc25554bfc2eada2,40,49),(0x3a2a576d527931ae0a5ec2,40,50),(0x2364c3c9a393a8399633ad,40,52),(0xe66a83684a917240d35c9,40,56),(0xf2e8b79b6f337ecc6fbbd,40,57),(0x7f340a559bec2483a1205,41,45),(0x2cb925250aaf5f24e495e,41,51),(0x118f652f5e3e0da82fa46d,41,54),(0xfe58b61d7a2f6950b3cde,42,45),(0x35f90720bf14699282f75,42,51),(0xb2fb1e655b88cd0cd686d,42,54),(0x132afb139a50323001c441,42,56),(0x10419eb9d82d1518fe0812,42,57)]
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
theorem conclusion : AffineWireTree.Solves t2681 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2681

namespace W113Vega13.C00.N2682
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2682
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2682.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,95541,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020134020b04]⟩,⟨2,0x2cf48,0x100100111200,[.raw 2 0x37df57f 21 0x12b0205380a340531052c02190218040e020d0f11]⟩,⟨2,30936,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b023238193632341931012902280227322228190a160a0d7d17]⟩,⟨2,0x3137a,0x1000200110100,[.raw 2 0x1fff5df 10 0x1350201310209020706]⟩,⟨2,15245,0x1000210110100,[.raw 2 0x1ff75df 10 0x1350207040131020904]⟩,⟨2,0x19cc5,0x1001100111200,[.raw 2 0x1f5f57f 21 0x53905370536052f052c021d061802160f11012e02]⟩,⟨2,93971,0x110102000110,[.raw 2 0x35dffd7 10 0x1300201390207020306]⟩,⟨2,0x1ea71,0x110102001110,[.raw 2 0x35dff57 8 0x12f020139020704]⟩,⟨2,18113,0x1001012110001,[.raw 2 0x1f775fd 8 0x139020704012f02]⟩,⟨2,8836,0x1001012111001,[.raw 2 0x1f7757d 10 0x1390207020306013002]⟩,⟨2,24080,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013902]⟩,⟨2,96325,0x101011210011,[.raw 2 0x3775df5 10 0x1330207020106013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2682.length) := [(13914,0,0),(28767,0,1),(27816,0,2),(28619,0,3),(29224,0,4),(28769,0,5),(28609,0,6),(28676,0,7),(28187,0,8),(28130,0,9),(28931,0,10),(28284,0,11),(28868,0,12),(13874,1,1),(28539,1,2),(28012,1,3),(27725,1,4),(28848,1,5),(28802,1,6),(28641,1,7),(29190,1,8),(29503,1,9),(28740,1,10),(27721,1,11),(27625,1,12),(0xb0a08,1,51),(14695,2,2),(29067,2,3),(29059,2,4),(27912,2,5),(27968,2,6),(28096,2,7),(28672,2,8),(28063,2,9),(28790,2,10),(28706,2,11),(28208,2,12),(0xf952d,3,3),(28066,3,4),(28364,3,5),(28402,3,6),(28311,3,7),(29081,3,8),(29014,3,9),(28601,3,10),(28161,3,11),(27713,3,12),(0xee36f,3,34),(29212,3,40),(0x22dab6,3,49),(0x1db24c,3,55),(0xe9c2c,3,56),(13720,4,4),(28511,4,5),(28473,4,6),(28445,4,7),(29228,4,8),(29398,4,9),(27942,4,10),(28228,4,11),(27747,4,12),(0x11ba25,4,34),(61773,4,55),(14299,5,5),(28670,5,6),(28602,5,7),(28029,5,8),(28209,5,9),(28324,5,10),(28704,5,11),(28969,5,12),(14336,6,6),(28675,6,7),(28058,6,8),(28269,6,9),(28355,6,10),(28722,6,11),(29038,6,12),(0x2a91ca,7,7),(28313,7,8),(28463,7,9),(28486,7,10),(28454,7,11),(28596,7,12),(0x2d3ddd,7,34),(0x67207,7,43),(0x5914ef,7,49),(0x2972b9,7,51),(0xb31d7,7,52),(13888,8,8),(27438,8,9),(28121,8,10),(29361,8,11),(29431,8,12),(13592,9,9),(28278,9,10),(29400,9,11),(29763,9,12),(13756,10,10),(29343,10,11),(29294,10,12),(20213,10,24),(0x19bf91,10,55),(13716,11,11),(27160,11,12),(13479,12,12),(0x79ec6,13,34),(0x5c865,13,35),(10806,13,43),(0x47b3f,13,49),(0x2485e,13,51),(0x34253,13,55),(0x27ac7,15,34),(23201,16,43),(12814,22,39),(0x2c163,24,29),(0x835c4,24,34),(0x17d5f7,24,35),(4126,24,38),(18429,24,39),(0x77cc6,24,43),(0x22ef9,24,48),(0x6c899,24,50),(0x82989,24,52),(0x30c4a,25,35),(64387,25,49),(0x2e783,25,51),(0x2ee00,26,34),(66269,26,51),(0xb370e,29,49),(0x5bb71,29,51),(7308,29,55),(0x34737d,34,35),(0x167f31,34,44),(0x125f0b,34,50),(0x3880fd,34,52),(55564,34,56),(5162,34,57),(0xb42a5,35,45),(0x45e31d,35,49),(0x119c23,35,53),(20192,39,46),(55418,39,52),(51177,39,54),(26430,40,44),(24186,40,45),(37439,40,50),(1194,40,56),(0x27643,43,43),(0x7195b,43,48),(0x333580,43,49),(0x2971f,43,50),(0x1b780c,43,55),(0x6299f,45,45),(0x293a4,45,49),(0x7725b,45,50),(0x8a444,45,55),(0xe72a4,49,50),(0x2e35d1,49,52),(48722,50,53),(0x47aa5,50,56),(0x8664e,51,52),(0x1ee219,54,54),(0xa664c,54,55),(0x27aad,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(538,![30,-4,16,-5,-35,-4,-4,0,0,9,-40,22,13]),(723,![10,-27,6,-17,-24,9,9,1,29,36,13,-30,-40]),(636,![16,7,-40,-17,-7,19,19,14,-14,4,0,-8,13])]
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
theorem conclusion : AffineWireTree.Solves t2682 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2682

namespace W113Vega13.C00.N2685
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2685
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2685.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3afd4bc10c3ae286512f54e,0x110201001011,[.raw 2 0x35fdf75 32 0x1310201963519341933322e192d012a032901266422281b018c181e0d02de19]⟩,⟨2,0x9a5bd91188249864999e4c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x1886d0433a761d17cdeb658,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020134020b04]⟩,⟨2,0x137315e23227f903e4be532,0x100100111200,[.raw 2 0x37df57f 25 0x12b0205390a370531052d052c021d041802170416080e1415]⟩,⟨2,0xfbb401620f0703119b77e,0x1101100111200,[.raw 2 0x175f57f 10 0x12b020c020906013702]⟩,⟨2,0x14e3e08e708ebd4e84e5a,0x1000200110100,[.raw 2 0x1fff5df 10 0x1350201310209020706]⟩,⟨2,0x165d2447a61297fc3155084,0x110102001011,[.raw 2 0x35dff75 32 0x1310232391938193764361933192e322c0227032632233c195018140e01af1b]⟩,⟨2,0x12a2076d78f49372c9d65fe,0x120101001011,[.raw 2 0x37ddf75 30 0x131020182393c353c341e2b01260182233c22341832160e0e240d019b17]⟩,⟨2,0x20bdd400bd80992a2e2af5c,0x110101020000,[.raw 2 0x35ddfff 20 0x13902012a012901280127012614215a1a01af0f]⟩,⟨2,0x7834bfaccfbed9770dec58,0x1001110111200,[.raw 2 0x1f5757f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0xfc1babbad4e036f7760ed2,0x1001112111000,[.raw 2 0x1f5757f 23 0x1939142d0127081e021912181a17080d32035a13013602]⟩,⟨2,0x5d5d4eea5bfeb8d0cfffd0,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x28224b776cc961ee2c6bc,0x1010110201110,[.raw 2 0x1dd7f57 19 0x5370531052c021904140210020f0f0f013302]⟩,⟨2,0xdf31b0ec7f6fb23098c83c,0x10012000111,[.raw 2 0x3df7fd5 26 0x1370232394b317d2d7d2b0727032632187812320d640303a915]⟩,⟨2,0x8c081fbbe00cdbd2d361c4,0x10011000211,[.raw 2 0x3df5ff5 10 0x13702012b020c020906]⟩,⟨2,0x8bc2db3490a261d5136758,0x1010112001110,[.raw 2 0x1dd7f57 23 0x5390a370a31052d06180210020e0a0c0a030a13013302]⟩,⟨2,0x1048283da003f6918bf77ae,0x101002110001,[.raw 2 0x377f5fd 23 0x1330205390a370a31052d06180210020e0a0c0a030a13]⟩,⟨2,0x1dbfe43228e4ea6f86e6af0,0x110201010000,[.raw 2 0x35fddff 17 0x1390205360a310a2202190618020e050d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2685.length) := [(0x1e8870b1d35aac8de0093a,7,40),(0xfa5cfc59c129b2f55f8bc4,13,14),(0x1c1d5948c86813014790e90,13,16),(0x2b17f5d2f5857e8517145e0,13,18),(0x4dcbadb8fb556669c19558,13,25),(0xc98eb1da5e17abc76d75e,13,40),(0x9154d1c3cddd300fd91848,14,14),(0xd19054645305f994168bac,14,18),(0x40464b5bd79069fa83a7f8,14,39),(0x9b1c095b691a633b757b8,14,40),(0x550e065af81c9e2475878,14,49),(0x158ff1a8f4b95e689dae52c,16,16),(0xb2a9096fdad6404a1b1e9c,16,17),(0xf62d5ddb9d1fee23232b58,16,18),(0x19fb99d2cadbefaa71fd924,16,26),(0xee4dda34aade8dfa5c3d68,16,31),(0x10d40d07cf708fb2f49ec8,16,39),(0x54e4b5b585bdbe9d7d46070,19,35),(0x2e8531649ee491abb586bea,19,43),(0x28d8166474e50992bfa6546,19,45),(0x331a741ce8d0709ee0767fa,19,51),(0x4abd13a8dba465cfd0355b2,19,54),(0x4502548817e0d2482ebfe4,20,39),(0x60d6fa0832951360ef1f238,20,51),(0x5ae78a03594d6ffde0c584,21,25),(0x4a897957fd3d9aba39751c,22,39),(0x1c208c6937841025819c46,22,40),(0xef4c43e19566044f04e24,22,42),(0x24a8cc0501419aab55994f4,22,49),(0x6ebc84b3dace3f2a3a74c10,23,34),(0x2f01847fee8f61ed2ede5e6,23,51),(0x5e74b329129502bd9ef8092,23,57),(0x1bf68e8d2d11ab8e1cfb4c4,24,24),(0x3618c886cf47ba0daed0d6,24,38),(0x805380af4ac957f7d662a0,24,39),(0x6630c045d2c8052785dcfc,24,40),(0x434c3255f140e970988cdc0,24,51),(0x4f68844883601e629d3c7d6,24,53),(0xa9afebc9fe8ed31c4b4de4,25,25),(0x8111ed573942fb0c9392b0,25,26),(0x104736ebb147b3c5302afa,25,38),(0x48145b629e14dc55e3216a,25,55),(0x139bc26d9f80d0dc47cfe6,26,53),(0x1f2d196d2afcb400de7264,27,39),(0x7e83caffdddaf7e30218200,28,34),(0x1060a675a514a470b47b68c,28,49),(0x5aba466a4ca772704c72cca,28,57),(0x34259efabd8c049513e3aa,29,39),(0x239fc0e1deba6c3abc98230,29,51),(0x2d7245250d244ffb28232a4,29,53),(0xe91e3282c9e03df0282d6,30,49),(0x11db48920d07bdaf11d8c66,30,57),(0xe3ed228a9a897909a42dd6,31,46),(0x495b66fe63e1759d03f838,32,49),(0x1fb89937cbb7f0c33c53080,33,34),(0x6cab2b392f3eee695e3e68e,33,57),(0x7129765d2b1afb24a6d0d2,34,38),(0x7a434ea80cf6dadf17eab3,38,53),(0x5d9ce16482241b35493bb,39,40),(0x1f95253cc0f26b1693bc4b,39,43),(0x1d76aca51dea58bdbd9f3f,39,50),(0x7d0bfaa070760c06591781,39,53),(0xd65a5cd41367ea7ef9b258,39,57),(0xb26ab1aa62291e909662,40,40),(0x7a3929aff1ac82a327fe29,40,49),(0x43917040f649d57a235274,41,45),(0x6bf589ba93c0461cb76c2,41,57),(0x28f9dcc7e450f02ceaa303,42,45),(0x60f7285296f5ae60ac9eaf,42,49),(0x9995b19428313f05f6fb36,42,51),(0x1c5870bd8c574324b0c2c74,42,55),(0x41068cf8f5e210b5d41294,42,56),(0x5cd46ebfd84ef735bfc085,42,57),(0x25aaad4eebac289bec12a8d,45,53)]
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
theorem conclusion : AffineWireTree.Solves t2685 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2685

namespace W113Vega13.C00.N2686
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2686
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2686.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x26a6917d9b7106ca5e6a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020134020b04]⟩,⟨2,0x2de4d396fc213473b800,0x100100121100,[.raw 2 0x37df75f 19 0x12b02053705320531052d04180216040d0a0f]⟩,⟨2,0x2435b46afd64af539aaa,0x1100100111200,[.raw 2 0x17df57f 8 0x12c020b04013402]⟩,⟨2,0x109b3020e911c25ff118,0x1001110111200,[.raw 2 0x1f5757f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x5c8b9f5ce3dfc561c142,0x110101000210,[.raw 2 0x35ddff7 12 0x13002013901380135020708]⟩,⟨2,0x22b0802c9b4c286103b6,0x111001021011,[.raw 2 0x357df75 10 0x1380201040135020704]⟩,⟨2,0x289778b4520e5a09b80,0x111011021011,[.raw 2 0x3575f75 10 0x1380207020106013502]⟩,⟨2,0x18c6e1db4b12d742640,0x1010110201110,[.raw 2 0x1dd7f57 19 0x5370531052c021904140210020f0f0f013302]⟩,⟨2,0x1f5f06a78f818fb435da,0x110101010002,[.raw 2 0x35dddff 6 0x13202013902]⟩,⟨2,0x1202dc3b02503f280ef2,0x1011011020011,[.raw 2 0x1d75ff5 19 0x53705320531052d04180216040d0a0f012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2686.length) := [(0xc1b28fa071577033da28,3,13),(0x15cb03760d147babeeac8,3,16),(0x98bf19dec66588db2fe,7,40),(0xac16b39af18d7856eb0,7,41),(0x615d0968fc5a67d2ac14,11,13),(0x3752e8d0d3681a2e27e8,11,14),(0x73cc12d10bb8c738e8fc,11,16),(0xb9e69d51fcbd869993c,12,16),(0x2642c5d283ef34843c64,13,16),(0x3d61618365bd4a517f84,13,43),(0x2182889b94822ee816e4,13,45),(0x1220c74f7bacdeff573a,13,49),(0x55f4ee98a7f293778d0,15,43),(0x122f9066dc0d2e49adcc,15,45),(0x7ec0294f42507b9e94c,16,35),(0x106faa93f124f84d83ee,16,44),(0x40ccf42a083c725e48c6,16,45),(0x88cb8896eddc24f8734a,16,56),(0x27b59961dd959d08ec68,17,34),(0x284fb45235bd8d1f44ac,18,56),(0x954c300a2fe781735d2,20,51),(0x905aa4dcc9ce57c8832,20,55),(0x9e8d9c78e74350747914,21,34),(0xee0f99943ec38043a748,22,34),(0x3571f2064695fb49bb74,22,35),(0x14d557d3583931f3db8f0,23,34),(0x412d9391bd49404819dc,24,24),(0x1b051206288d8c2dfa30,24,29),(0x1c07d69fe86afc922e4,24,38),(0xf5e677ee56744a29480,24,39),(0x3514d8dfbb86b0f89cc,24,40),(0x3b38cb7bc0ad52274608,24,43),(0x1261dca8c38c6b0eec834,24,50),(0xc0383baf40fe1739b144,24,51),(0x3e7ea90f956d835b095e,25,50),(0x5a23bf6d1db32dda9866,25,56),(0x5879c7196c3a0bf18038,26,34),(0x2924bb277dd76e87a2a,27,39),(0x6c2e87bde2360590fb16,27,51),(0x2bbffea43271bfc52dde,27,53),(0x36df6ab413933215e9c,29,36),(0x7123ebb80f98fc1a22,29,39),(0x1ef6c4ad43b913fff9e,29,40),(0xd3f7bc900d2a42a665ca,29,49),(0x33d51b545da9943b04d4,29,51),(0x402fa97e71bbf1e965ae,29,55),(0x3b04e0945e0cd1bd4444,31,34),(0xabd753d5284d19b6d6a,31,51),(0x10516a03cea18cbd04b94,32,49),(0x42f554672e949f72bed2,32,53),(0xfe6c18c972e0b65ceca,34,38),(0x2049c2fd1dc34116b060,34,44),(0x1557d7a24e67a2d509d7,38,49),(0x21b2d6ae745c20f7b21,38,53),(0x176d6b319ea43bd1f7,39,39),(0x14d6cc285792032fec7b,39,48),(0x80658ecfb2571928f3e,39,49),(0x2743c5b36f7079ad647e,39,55),(0xd658af3eceeb8a556b,39,56),(0x626f1718b7d94cbfbb,40,40),(0x12f0afa15acee448c8b9,40,45),(0xf70ef6543584f73d399,40,48),(0x9a78465ef2d99230cc0,40,50),(0x6eedf866572876ccafe,40,55),(0x9aacbd743f7e2b48fb9,41,49),(0x702b363705116e7005c,41,55),(0x24ac16e548b36720997,42,48),(0x4b6d146a976677126c2,42,55),(0x997373c87e5939cbbeca,43,43),(0xd54edd0089aca2273ee7,43,44),(0xe9821658a796d537f2fa,43,53),(0x1a2e0efa30fd9810d8aae,45,45),(0x5e584c5f68c58df968e3,46,53),(0x2177ccaafc76e6153cf5d,48,51),(0x6c3f46abc9feba752d0a,48,53),(0x316aeed0ff9c7d297519,49,51),(0x815db01b173da44bb5f1,49,54),(0x1fa939f58266539fd01a0,49,55),(0x3b1e4c0a879771c6f918,50,51),(0x2e1fc9440e5d1f41b11d,50,53),(0x11343bba7d208dfa72397,53,55),(0x5bd16b4b892c82578c37,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2686 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2686

namespace W113Vega13.C00.N2687
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2687
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2687.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x7d27df2f73c9e12f6c,0x100100111200,[.raw 2 0x37df57f 19 0x12b02053705320531052d04180216040e0a0f]⟩,⟨2,0x1571cf6ca062b91faf2,0x100100121100,[.raw 2 0x37df75f 19 0x12b02053705320531052d04180216040d0a0f]⟩,⟨2,0x13b0fc25536a03ab1ca,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020134020b04]⟩,⟨2,0x3f7786094769c1a88,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b0201c8374b3101c82d052a06290b2803271e196e160a1503f415]⟩,⟨2,0xd7ba4fbc34456654a,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x135020134020b020306]⟩,⟨2,0x371e2f257e89248cfc,0x111201001011,[.raw 2 0x357df75 10 0x1310209040135020704]⟩,⟨2,0x2587458dbf96639a2c,0x111211001011,[.raw 2 0x3575f75 10 0x1310209020706013502]⟩,⟨2,0xb3159cd06457e40a10,0x110201001011,[.raw 2 0x35fdf75 32 0x13102323801e1357d3432334b2b082902266422281b01d2181e0e280d04bf19]⟩,⟨2,0x2f289fa320f162d912,0x111011000211,[.raw 2 0x3575ff5 8 0x134020b04012c02]⟩,⟨2,0x19403ab51a82814e266,0x110201010001,[.raw 2 0x35fddfd 10 0x1320201380209020306]⟩,⟨2,0x3544ffbc1fa2ae23e0,0x1011011000211,[.raw 2 0x1d75ff5 19 0x53705320531052d04180216040e0a0f012b02]⟩,⟨2,0x5e633fef8e8889fece,0x1011011020011,[.raw 2 0x1d75ff5 19 0x53705320531052d04180216040d0a0f012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2687.length) := [(0x86d9bd43aaadb949d54,3,13),(0x598f4da69e1dc46ac90,3,15),(0x1564605a5d1f33748e,3,38),(0x47bf3e46848d4362d0,3,41),(0x1d7de09bdfd1e2d4084,7,29),(0x8084ac9f2dc419306e,9,39),(0x2f4782e8e94e31f3f2,10,56),(0x30be9735eff770fa370,11,13),(0x35b511adb9d2890c69c,11,14),(0xffe39a54021d1d3e8,13,25),(0x128b5074b0790e4132,13,40),(0x857d5a93dd01374dba,13,45),(0x325a081cd35fcfab500,13,49),(0x3942141f3408e89d322,13,56),(0x575d4864d96197f13e,14,49),(0x27b138d6f9526e8bedc,20,35),(0x57bb88ddaaa67e6eb9c,20,55),(0x2122d84bf414bb3c452,21,49),(0x126ec6151b6fdbcb74c,22,35),(0x2292bfb509fbeb343e,22,39),(0x1f56fd350141a622de,22,40),(0x2217498c7bcc8799c80,22,49),(0x3496bbfc84f104e724,22,51),(0x9d5be2554798ac2392,22,55),(0x28b1ecf3bbdcad8e8b8,23,35),(0x1ac580c9ee6b8b3be9c,24,29),(0x1cfecae82bcd417d2e,24,30),(0x833ed5b2af8e9c3794,24,32),(0x985f7bae725163abce,24,34),(0x8686d7b822de06263,24,38),(0x6458a8cd03710d72b8,24,39),(0x200b3e8981aa63b8fe,24,40),(0x20356befaa205b14b46,24,43),(0x63151c666e5e944ae5,24,45),(0x1321069f28196b043b8,24,55),(0x3fdc9da416aa88429a8,25,34),(0x14c2a6adf60f5211656,25,45),(0x18bf6e064f82d05a232,26,49),(0xd7cb02f4fb02a5caa,29,40),(0xb99170699567baac58,29,45),(0x5a34015dc6db2235ac8,29,49),(0x17b3659f5926c9ac4ae,29,51),(0x33fa4f454cc6f13f4c2,29,56),(0x316265b9a0ef87ea662,30,49),(0xefd69086e1c96f8572,31,51),(0x3f6dd7cde2e1d12518c,32,49),(0x29196c81b37017c3e68,32,56),(0x2c55185381694e68ee0,33,51),(0x2497444dd14bdc0ad6,34,39),(0x12cfcb393b90f993bdc,34,45),(0x3271b325768aa1c64c,34,55),(0x4c3bcdbbb0f63b8b8a,35,40),(0x426640ad6061aa08e,35,42),(0xc28bcfdee0b664c67f2,35,53),(0x14548940f3e01a2ff,38,43),(0x5198c7feebe0830aa9,38,51),(0x47845f994b1d90710d,38,56),(0xdbe4980e7fb5c433,39,39),(0x3c1f75258167c2e1ae,39,48),(0x1af70ada92ae7b84ea,39,49),(0x7eb94e23face63a2e,39,52),(0x28fda4752bd39184b4,39,54),(0x3252438f71355ba6fa,40,45),(0x7e2cc4014733cb83a2,40,50),(0xd1cd9d32df8d48a7b,40,51),(0x4b5c256ea32a9d103,40,53),(0x3cdf5270d9c9c7f9ca,40,54),(0x4dc603121275d6126b,40,55),(0xdfe868f60410827e702,43,44),(0x2d8c975647bd02b5c03,45,45),(0x39510f75ce125f950c,48,56),(0x26f8381f06d79328775,49,52),(0xb3ea48025b559a87b07,51,52),(0x29d79690c711d5307ce,51,54),(0x1105ba3735ffec359bf,51,55),(0x364e270fadb1f33023d,53,55),(0xaafedfcd799e0d548ea,54,54),(0x26133e1023a26e4ad60,55,55),(0x5c7ee78c6241a27da42,55,56)]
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
theorem conclusion : AffineWireTree.Solves t2687 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2687

namespace W113Vega13.C00.N2689
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2689
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2689.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0xa4497,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c021e3555341933192e502b01270a22141b0816180e140d01be17]⟩,⟨2,0x1946b,0x111011000211,[.raw 2 0x3575ff5 28 0x1e3555341933192e502b01270a22141b0816180e140d01be17012c02]⟩,⟨2,0x26351,0x100100111200,[.raw 2 0x37df57f 8 0x12b020134020c04]⟩,⟨2,67053,0x110201001011,[.raw 2 0x35fdf75 17 0x13102053205300a2202190618020e0a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2689.length) := [(17259,0,0),(34070,0,1),(34523,0,2),(34288,0,3),(33934,0,4),(34145,0,5),(34455,0,6),(34050,0,7),(34091,0,8),(34334,0,9),(34016,0,10),(34538,0,11),(34755,0,12),(17257,1,1),(34110,1,2),(34301,1,3),(34616,1,4),(34513,1,5),(34139,1,6),(34556,1,7),(34540,1,8),(34260,1,9),(34593,1,10),(34055,1,11),(33897,1,12),(17248,2,2),(34257,2,3),(33917,2,4),(34168,2,5),(34486,2,6),(34036,2,7),(34081,2,8),(34324,2,9),(34009,2,10),(34542,2,11),(34775,2,12),(17180,3,3),(34372,3,4),(34315,3,5),(34287,3,6),(34337,3,7),(34342,3,8),(34317,3,9),(34332,3,10),(34287,3,11),(34268,3,12),(0x6a2d70,3,34),(56130,3,40),(0x5dc5fe,3,44),(0x168065,3,45),(17489,4,4),(34614,4,5),(34007,4,6),(34698,4,7),(34688,4,8),(34252,4,9),(34744,4,10),(33918,4,11),(33589,4,12),(0x1acca8,4,49),(17183,5,5),(34162,5,6),(34600,5,7),(34506,5,8),(34351,5,9),(34604,5,10),(34034,5,11),(33868,5,12),(17216,6,6),(34125,6,7),(34148,6,8),(34313,6,9),(34095,6,10),(34493,6,11),(34626,6,12),(17282,7,7),(34545,7,8),(34230,7,9),(34613,7,10),(34079,7,11),(33811,7,12),(0x11a665,7,49),(17250,8,8),(34271,8,9),(34568,8,10),(34065,8,11),(33849,8,12),(17132,9,9),(34244,9,10),(34380,9,11),(34375,9,12),(17337,10,10),(34013,10,11),(33752,10,12),(0x5a148,10,44),(0x56973,10,49),(17271,11,11),(34770,11,12),(17570,12,12),(0x948a39,12,35),(0x3e6ea0,12,53),(0x113f8e,13,35),(0x380ff,13,36),(71435,13,49),(17613,14,52),(0x53e4b,14,54),(0x4fbd7,15,44),(0x3c575,15,49),(41167,16,44),(0x19c0d,20,25),(90813,20,44),(48583,20,46),(0x2ebb8,22,22),(0x1f26ce,22,46),(0x661a8,22,48),(0x344e0,22,52),(2991,22,53),(0x66f06,22,54),(0xe1c6e,24,24),(0x4731ac,24,34),(0x227437,24,35),(0x6240e,24,36),(0x10d529,24,45),(0x1461cc,24,49),(0x194250,24,50),(0x112161,24,53),(6385,25,25),(0x5a15a,25,34),(0x2cdb3,25,36),(0x404fb,25,45),(0x8d228,25,49),(0x23276,25,50),(0x4f9ef,25,52),(0x77f8f,25,53),(47591,26,54),(0x2f86a,28,49),(0x8fb70,29,35),(0xdfae8,29,49),(11860,29,54),(0x5285b,32,49),(0x1de5a1,34,34),(0x501ce8,34,35),(88779,34,44),(0x255edd,34,45),(0x524a3d,34,49),(0x21b579,34,50),(0xf7b3b,34,52),(0xa1f4c,34,54),(0x14c28b,35,45),(0x4028ed,35,50),(0x5c6f4d,36,43),(0x119bab,36,45),(0x1835fe,36,46),(0x8132c,36,48),(0x4259ea,36,50),(0x44b7f8,36,52),(0x36445,36,53),(9950,39,46),(7433,40,43),(9166,40,49),(15477,40,52),(5683,40,53),(27507,42,52),(0x67a6b,43,54),(0x23fc46,44,45),(0x16bb54,44,53),(0xc0bb3,45,50),(0x134998,46,54),(0x150191,48,54),(0x222848,49,53),(0xa685d,51,54),(0x2c12f8,52,54),(0x1798d6,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(26357,![2,-2,2,0,-3,-2,2,-2,-2,0,-3,2,4]),(269,![20,-20,20,-2,-33,-18,15,-23,-20,3,-26,22,40]),(40170,![4,-1,-1,-2,-2,2,-3,-2,1,3,-1,-1,-3]),(50015,![3,-2,-2,1,4,-2,-1,-1,-1,0,3,-1,2]),(2021,![8,3,21,-11,-13,-40,2,26,7,25,19,-15,-7])]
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
theorem conclusion : AffineWireTree.Solves t2689 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2689

namespace W113Vega13.C00.N2691
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2691
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2691.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1f23ca05950ecd201e1bb4,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c02193705350a34192e052b01260a220a1b0816040e4115]⟩,⟨2,0x223997e2276f3f9c4d7efa,0x100100111200,[.raw 2 0x37df57f 8 0x12b020134020c04]⟩,⟨2,0xf917228a67d28161d3bbe,0x111011020011,[.raw 2 0x3575ff5 31 0x1e371936233505340f3205300a2d012614231e220a1d02185007461b012c02]⟩,⟨2,0x17254bc09ade17df81b010,0x111001020011,[.raw 2 0x357dff5 10 0x137020a04012c020704]⟩,⟨2,0x3cf269a41da760ea1d0c52,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x18e6216f2d37047eda531a,0x110101020001,[.raw 2 0x35ddffd 23 0x13202053705360535052f052d0a23021a061802100f13]⟩,⟨2,0x53d1878d1265f79e64715a,0x101001020011,[.raw 2 0x377dff5 10 0x13702012c020a020706]⟩,⟨2,0xc3c8edcd7fd5ff434cfe6,0x110201001011,[.raw 2 0x35fdf75 17 0x13102053205300a2202190618020e0a0d]⟩,⟨2,0x3f5e06f090592ef34502e,0x1100100111200,[.raw 2 0x17df57f 8 0x12c020b04013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2691.length) := [(0x8cd9c029e2285554d6efc,7,22),(0x5b79ebe6336c43065a420,7,42),(0x1006e2c3842a5ec2beeec,9,39),(0x60a70bd0faf785448ae364,12,14),(0xa42b6de63d6967c434d928,13,49),(0x35290c459cc958e0c5278c,14,16),(0xe0de074aba4bbad2cbe90,14,25),(0x8c29c52b0ef7452052f474,14,35),(0xc16cfbd14b6bfa2a7f80,14,39),(0x99fe556e36b3af5ca2b33e,14,44),(0x60e2fa67a83b00257a2a16,14,46),(0x91bd42208a1cbb1d73c96e,15,44),(0x152713c37e28a071e72cc,16,18),(0x62773de77b6efb80932b5e,16,44),(0x94ffc3d6fec303dd5768e,16,49),(0x21493a72120de8544703a6,16,54),(0x19e2ae25022f5584ff6bd2,16,55),(0x468a424b4f6a610446b31a,17,49),(0x7d107a972ee34428cc7cc0,18,35),(0x2d839aa017405099f6b954,18,45),(0x3dfe386ba0bea7f9ec00dc,18,46),(0x1b45a7384d0caeaf2e9dd2,19,49),(0x14e642711a201950aaa242,19,53),(0x426b621356739ba6666654,19,55),(0x5ea7dfbc37069f750c4,20,24),(0x32562a814d5fd563b5d41a,20,52),(0x1644504980a3c1dbf67a74,22,25),(0x2cda8987a79c2e5d22dca,22,40),(0x8e8a20354c12b63e5f25a,22,46),(0x21a8632e9161bf460bcf26,22,53),(0x73f57422e9336b65b5ac00,23,34),(0x13aff615454f01ac0d6450,23,51),(0x34f11d271a48674d258830,23,53),(0x4dd08cb306a3024c70c7bc,24,24),(0x13777f219b789bc8688c94,24,25),(0x161beaeb3ade222291338,24,39),(0x2808c8dc491bc519fcf1c,24,41),(0x395c5f81683e488f11f248,25,55),(0x7fd6b85a87996160f35772,26,49),(0x13cbb036d442ef4b656f7c,26,55),(0xa15a957a9c6132a5ad62b8,30,34),(0x7709ddb4a701ef33bf2ad2,30,49),(0x1fb728f60fbd87ccdbae4a,30,50),(0x73d05895d43c6d5804679a,30,51),(0xa9332039047e51eaa612c,31,34),(0x2272194af7d8ffb03b58d4,31,35),(0x393d60f66f76836c573e80,31,46),(0x15211f0f1d9e6c060739d2,32,50),(0x67ba9da6bd1f77fe98daaa,33,49),(0x2e709d3755baa1b76275fa,33,55),(0x3a039a30cbceb6014a380,34,41),(0x9f3dc61da3fb4eadd5eba,35,40),(0x6e39b7f6d2c569b6e8184,35,42),(0x50ae0873d1d165463c1da,36,40),(0x3fe2eb3e758a48db4984,38,40),(0xf497bfd02dc66de6f3524,38,44),(0x296a185b2d26c5c666f03,38,49),(0x3c75df9e7d284c8b1c64,39,40),(0x6696dc2ee3f645d5713ec,39,45),(0x1a7e683332bde2af1976a,39,48),(0x4f164992af47c878a2b5b,39,49),(0x324b01889619607fdb5ba,39,50),(0x9aed1177233e7e4879980,39,52),(0x468893f75a359328132b,40,40),(0x465ed15f0cb180ec5688c,40,44),(0x86474d893318305c5ac7c,40,46),(0x138a03cb06319e33259b2e,40,50),(0x85ea153d0df821f771403,40,52),(0x9799928fcb33ec50f2a32,40,54),(0x6a85b96ce5826303958a5,42,45),(0x460b3fd1667b9d84918a,42,48),(0xe0220f35a093db7d66542,42,49),(0x3ec997e53996dcfbbd8ca,42,50),(0xc226c72a06860abd326e3,42,52),(0x20773de2d89e851ac7adc,42,53),(0x39cc5fb29409eb8fd710,43,54),(0x151598bc0ce8d26e38da48d,44,51),(0x6b7bbcac9cc6aac2e2ec7d,45,51),(0x828d85c866ae557972a424,45,55),(0xd1ec071d382ce473e5ad0e,46,54),(0x570b31f6a69d014cdbda55,47,51),(0x1b49ce43f8a7cd6ecd9d203,51,54),(0x90f2d12ba380463f231700,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2691 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2691

namespace W113Vega13.C00.N2693
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2693
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2693.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x7bffa8e9a780d76398,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c021e3555341933192e502b01270a22141b0816180e140d01be17]⟩,⟨2,0xdb3a9a77481e9c4d6e,0x100100111200,[.raw 2 0x37df57f 8 0x12b020134020c04]⟩,⟨2,0x1e193bffb6bc690b276,0x1000100121100,[.raw 2 0x1fdf75f 14 0x12c02013801360135013301300a]⟩,⟨2,0x2dbf12b0d64bf9ea1c,0x100100121100,[.raw 2 0x37df75f 19 0x12b0201380136013501340132012d020c020f]⟩,⟨2,0x28f9d8991d87f93786,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x1425ac1085713ccc14,0x111011000211,[.raw 2 0x3575ff5 28 0x1e3555341933192e502b01270a22141b0816180e140d01be17012c02]⟩,⟨2,0x29b7cfac828451767e,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x194e4e238107584b9e2,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020138020004]⟩,⟨2,0x8596a8dd541048f7d6,0x101001210011,[.raw 2 0x377ddf5 8 0x133020104013702]⟩,⟨2,0x255b92dd3b263f4204,0x1010010021111,[.raw 2 0x1df7f55 14 0x1360135012c0601380133013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2693.length) := [(0x38a2365bb0bd206a9b4,0,51),(0x141cf3dbdf4821b7694,3,13),(0x2a09ed769c308f68bfc,3,14),(0x1366b3782759d18b93c,11,13),(0x55fee95f316e81b5d10,12,53),(0xc25567634248b3b4e8,13,13),(0x4388ff481ff46a8ac7c,13,35),(0x1053dca97f0f5c4ebd6,13,43),(0x2f1acccfa1928593f0e,13,49),(0x2bd815c2e817b0a7d0,14,14),(0x8a650559673bb5368c,14,22),(0x30d6182712d0e89e784,14,44),(0x15c5ba8c72a9bbdc86c,15,44),(0x1d9fa6142c617d78992,16,43),(0x11715d6ede422e279be,16,45),(0x27c9679f59b73a5cbc8,16,53),(0x11aa7c63498b6e8c08,18,51),(0x1ef48fd6a9f0b93363a,18,53),(0x167b43c58ed6a162510,19,43),(0x8a82a792cd3f9c0c58,19,53),(0x1145007c3e5399d3808,20,34),(0x2cab7a2dd90dc35648,22,22),(0x2f63ea16b8a60194b8,22,24),(0x11622c086509fd37b0,22,39),(0x3dd0aa481ccffebb2,22,42),(0x505771f3dc2a709dfb0,22,44),(0x15a483de2e2dd5c4002,22,51),(0x1fec1fa8c26a225078a,23,51),(0x15a2ce3acc03616ee0,24,24),(0x23fd8e97a2b3d9cda4c,24,34),(0x211a6eaf9cd462f96be,24,52),(0x787ae5e9e88caac368,25,48),(0x16e7338fb4bce19e548,25,49),(0xa6c51a9bbeb384c94,26,39),(0x1fd812ed69bd67384ec,26,49),(0x1ee7c7d7cf198fadcdc,27,34),(0xc7b581daab198eb7e8,27,51),(0x1568f0e500ad13c2294,29,43),(0x2d8b9ffac73decbce9a,29,49),(0x1389ff7ba118e54ed74,29,51),(0x1c711c07e300b13b74,30,45),(0x126d5961633b1d3de96,30,49),(0x1ecd865f8680771adc4,31,34),(0x3af5d9d4af6e10410c0,32,34),(0x4bf5498773e1c6c2e10,32,49),(0x39bb0ff8222722fae3e,32,56),(0xb1934b3eea7bded3e,34,40),(0x104c0fe0a0e3c1cf071e,34,52),(0x646bf72240c0f59d1d0,34,54),(0x53e87dce8de0f28a36,35,40),(0x16445a357bb8c1a9120,35,44),(0x4634cf4dfce78bbc3ba,35,45),(0x437a321b2fb50124086,35,50),(0x36a1735821f40effc4a,35,54),(0x3c5b22dc60fbbaa1e98,35,56),(0x96d2f53428eda72a2,38,44),(0x573cb14b17ca70fa4,39,52),(0x17238e567238c8338,39,54),(0x48e893d92208a94c82,40,44),(0x149953a450d4e1f657,40,50),(0x1888e5f456b8f7abc2,40,54),(0x6c755d53ee775d4d2,42,51),(0x240686d2531b32bb3d1,43,43),(0x106614d8fab8a5d13feb,43,44),(0x1f1e671a34b2737db22,43,45),(0x3543e0d11feb981ca29,44,44),(0x482e213c2b6017f0b74,45,45),(0x1cf97a85837851e3e0,45,46),(0xcba59cd8cfeee2a310,45,54),(0x41fc495fb0191218c00,46,49),(0x3505f9153a2bd856ed2,48,48),(0x412bee243b7cf1bc312,48,52),(0x78abf2c012cc9c08e,49,51),(0xafd6725d93f313371f9,49,52),(0xe172c03c1de979ab1ea,50,56),(0x2b6b99596a39062a7b9,51,52),(0x16d688737a06f0ff7da,52,52),(0x5fcd49d17f0c563d93a,52,55),(0x9818c855c5f1c6c8765,52,56),(0x5905a18b53624083410,53,56),(0xcefcef16109dfc3da5,55,56),(0xa03bf2e4062696bfc18,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2693 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2693

namespace W113Vega13.C00.N2694
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2694
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2694.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x5ad3e,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c021e3555341933192e502b01270a22141b0816180e140d01be17]⟩,⟨2,35206,0x100100111200,[.raw 2 0x37df57f 8 0x12b020134020c04]⟩,⟨2,36721,0x111011000211,[.raw 2 0x3575ff5 28 0x1e3555341933192e502b01270a22141b0816180e140d01be17012c02]⟩,⟨2,16213,0x110201001011,[.raw 2 0x35fdf75 17 0x13102053205300a2202190618020e0a0d]⟩,⟨2,98096,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,58681,0x110001000211,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x32a65,0x110101020001,[.raw 2 0x35ddffd 21 0x13202053805360a350a2d052b021a061802100f11]⟩,⟨2,74889,0x1010110201110,[.raw 2 0x1dd7f57 21 0x53705360531052c021e0219041402101411013302]⟩,⟨2,0x18961,0x101001210011,[.raw 2 0x377ddf5 27 0xf3814350f330f2d192b1422041d021b021a081904133217013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2694.length) := [(15006,0,0),(31359,0,1),(30213,0,2),(30338,0,3),(31180,0,4),(30236,0,5),(30725,0,6),(30249,0,7),(31055,0,8),(30922,0,9),(30366,0,10),(31110,0,11),(31105,0,12),(14773,1,1),(30195,1,2),(31262,1,3),(31386,1,4),(30746,1,5),(30568,1,6),(30385,1,7),(30059,1,8),(29798,1,9),(31275,1,10),(30573,1,11),(31319,1,12),(0x4737d,1,51),(14646,2,2),(31041,2,3),(32116,2,4),(30699,2,5),(30326,2,6),(30080,2,7),(31262,2,8),(30592,2,9),(30888,2,10),(30680,2,11),(31184,2,12),(15118,3,3),(30527,3,4),(30054,3,5),(31035,3,6),(30355,3,7),(30179,3,8),(30473,3,9),(30493,3,10),(31233,3,11),(31715,3,12),(14731,4,4),(30323,4,5),(30969,4,6),(31148,4,7),(29706,4,8),(30418,4,9),(30153,4,10),(31273,4,11),(30834,4,12),(15351,5,5),(30887,5,6),(30531,5,7),(31023,5,8),(31031,5,9),(30829,5,10),(30305,5,11),(30391,5,12),(15185,6,6),(30820,6,7),(30946,6,8),(30801,6,9),(30499,6,10),(30575,6,11),(30258,6,12),(15059,7,7),(30862,7,8),(30616,7,9),(31082,7,10),(30492,7,11),(31164,7,12),(0x352636,7,34),(0xe2865,7,44),(15237,8,8),(30696,8,9),(31262,8,10),(29846,8,11),(29846,8,12),(15303,9,9),(31343,9,10),(29879,9,11),(30162,9,12),(15104,10,10),(30486,10,11),(29642,10,12),(15651,11,11),(31820,11,12),(0x8585d,11,44),(0xc8849,11,45),(0x85db0,11,51),(0xeaf2c,11,56),(15744,12,12),(0x7ba2a4,12,35),(0xab176,12,43),(0xfe743,12,45),(0x64d81,12,53),(26443,13,43),(0x4525d,13,44),(0x21ab1,13,49),(20179,13,51),(10902,14,51),(0x2a116,14,56),(0x34773,16,24),(0x94653,16,56),(0x438c2,18,43),(0x45268,18,45),(0xe0155,18,53),(0x3b0a8,24,34),(0x73872,24,35),(0xf6518,24,43),(0x70215,24,45),(0x59e0c,24,48),(0x87a3b,24,49),(0x4829b,24,50),(0x28e6a,24,53),(98374,25,44),(60974,25,45),(0x66e33,25,51),(0x77505,25,53),(0x37d7c,25,54),(73167,25,56),(73800,26,51),(0x5809c,29,36),(4427,29,39),(0x57195,29,49),(0x612c1,29,51),(0x47714,30,34),(8789,34,39),(0x1368d8,34,43),(0x6ebe5,34,45),(0x9c2c8,34,48),(0x2dfe3,34,53),(0x101dab,34,55),(0x3899d3,35,49),(0x1862ab,36,43),(0x3a6657,36,45),(0xd960b,36,50),(0x1e9473,36,53),(0x1309db,36,56),(10825,39,48),(50920,39,52),(24211,39,53),(415,39,56),(30800,40,43),(32495,40,50),(35294,42,53),(40667,43,43),(0x9db74,43,44),(0x10b7c2,43,45),(0x13272d,43,49),(0xc6d3e,43,50),(0x3b744,45,45),(76461,45,51),(0x25293c,48,49),(0x8b5ba,49,50),(0x1d175,49,52),(0x1b3131,49,53),(0x19701d,49,54),(0xc9bdc,49,56),(0x173702,50,55),(0x29bacf,51,56),(0x60378,53,55),(0x23990,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1246,![8,13,5,20,17,-15,-5,-1,-24,-20,-18,32,40]),(323,![32,-40,10,11,-9,10,4,3,-27,-25,26,-15,2]),(1212,![9,21,40,-7,-40,-2,6,19,-15,4,-15,6,-13]),(974,![15,-2,-7,40,11,17,-25,24,8,4,-20,4,-28])]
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
theorem conclusion : AffineWireTree.Solves t2694 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2694

namespace W113Vega13.C00.N2699
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2699
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2699.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x96474,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x4f01f,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,14949,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,45896,0x110101001021,[.raw 2 0x35ddf7d 21 0x1310205340533052d052b021d02190418020e0a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2699.length) := [(6233,0,0),(12211,0,1),(11553,0,2),(12260,0,3),(12505,0,4),(12146,0,5),(12286,0,6),(12366,0,7),(12194,0,8),(11841,0,9),(12344,0,10),(11834,0,11),(12257,0,12),(23719,0,39),(28801,0,40),(0x12e0d0,0,48),(0xd9d4b,0,49),(0xcbb57,0,54),(6147,1,1),(11786,1,2),(12243,1,3),(12624,1,4),(12108,1,5),(12031,1,6),(11867,1,7),(12658,1,8),(12094,1,9),(11849,1,10),(12109,1,11),(11932,1,12),(5964,2,2),(12209,2,3),(12769,2,4),(12060,2,5),(12072,2,6),(12024,2,7),(12326,2,8),(12041,2,9),(12502,2,10),(11903,2,11),(12523,2,12),(6007,3,3),(12124,3,4),(12275,3,5),(11974,3,6),(12131,3,7),(12510,3,8),(12662,3,9),(11971,3,10),(12348,3,11),(11710,3,12),(0x9d6c61,3,34),(0x20b67,3,40),(0x1a981d,3,44),(0x4fca98,3,45),(0x9852c,3,49),(5803,4,4),(12325,4,5),(12109,4,6),(11968,4,7),(12196,4,8),(12306,4,9),(11494,4,10),(12612,4,11),(11792,4,12),(6084,5,5),(12250,5,6),(12272,5,7),(11957,5,8),(11812,5,9),(12350,5,10),(11917,5,11),(12513,5,12),(6117,6,6),(12497,6,7),(12211,6,8),(12291,6,9),(12309,6,10),(12145,6,11),(11893,6,12),(6407,7,7),(11697,7,8),(11856,7,9),(12659,7,10),(12008,7,11),(12419,7,12),(0xd7123,7,22),(5902,8,8),(11765,8,9),(12060,8,10),(12028,8,11),(12805,8,12),(6065,9,9),(12751,9,10),(12067,9,11),(13055,9,12),(0xed010,9,43),(0x188703,9,48),(0x46fb78,9,49),(0x17c8bc,9,51),(0x29b93f,9,54),(6136,10,10),(12657,10,11),(11744,10,12),(5898,11,11),(12660,11,12),(5630,12,12),(0x14cd39,12,35),(14684,13,22),(0x1bc370,13,44),(0x87761,18,35),(0x2ccd7,18,52),(38243,22,25),(7735,22,40),(0x686ba,22,43),(0x2f4ac,22,46),(0x652cc,22,50),(0x5523e,22,51),(0x227ee,23,51),(0x275c2,23,52),(0x3278d,23,54),(0x25352,24,35),(0x21e0f,24,45),(0x485bf,24,52),(0x1c7ed,25,29),(0x10c1fa,25,34),(0x2a8d6,25,44),(30440,25,45),(0x423de,25,49),(29419,26,40),(92107,26,45),(44986,26,49),(1824,28,39),(19201,28,40),(36196,28,45),(83546,28,50),(0x393b2,28,54),(0x17bb12,29,34),(17331,29,35),(0xd8605,29,36),(49469,29,40),(14416,29,42),(0x30013,29,43),(0x6ff68,29,45),(0x24a03,29,49),(0xa1ea5,29,50),(0x14d7b1,34,43),(0x272675,34,53),(0x1acd83,34,54),(0x4f936,35,36),(13714,35,40),(0x29c69,35,42),(0x286ae2,35,45),(0x39582c,35,51),(50593,40,43),(32078,40,44),(39310,42,52),(0x45dcaa,43,44),(0x1d13f,43,45),(0xa023f,43,49),(0xca7af,43,54),(0x20a431,44,52),(0x4f6aa,44,54),(0x3a4c7,45,52),(0xea0fe,45,53),(0x3eb1ea,46,49),(0x22d2c8,49,53),(0x8155a,52,54),(0x9c3db,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(49381,![2,-1,2,-3,-4,3,3,0,3,1,-2,-1,-3]),(1553,![19,9,-26,-9,30,11,-2,11,11,-40,-18,-29,-10]),(67,![11,-24,-9,-11,8,3,-30,40,6,26,12,-2,-3]),(2309,![40,19,-25,12,-29,-10,22,19,-21,-2,20,7,-4]),(49048,![1,0,3,-2,-3,1,-1,1,1,3,-2,3,-4]),(545,![12,0,27,-16,-34,13,-5,8,15,34,-25,31,-40]),(30882,![1,2,2,2,-4,-1,2,-1,-4,-1,0,2,3]),(92,![11,21,25,21,-40,-11,19,-13,-38,-10,2,20,29]),(1402,![2,30,-1,14,13,-11,-15,-40,18,5,-26,1,1])]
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
theorem conclusion : AffineWireTree.Solves t2699 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2699

namespace W113Vega13.C00.N2701
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2701
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2701.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x24484c07,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x15349243,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x181dbec,0x110101001021,[.raw 2 0x35ddf7d 21 0x1310205340533052d052b021d02190418020e0a11]⟩,⟨2,0x9c0fca,0x1101101210001,[.raw 2 0x175ddfd 27 0x19636642c012a042832240a1d281b0a1828130a12029315013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2701.length) := [(0x92340,0,0),(0x124b9c,0,1),(0x1249ba,0,2),(0x1244b4,0,3),(0x124897,0,4),(0x124ceb,0,5),(0x124d84,0,6),(0x1246b6,0,7),(0x124d5e,0,8),(0x124d56,0,9),(0x124bdf,0,10),(0x124c9c,0,11),(0x12417a,0,12),(0xf5b4baf,0,20),(0x104a509e6,0,34),(0xb7e61a,0,39),(0x8bb4609,0,40),(0x4fb16356,0,45),(0x200936b3,0,48),(0xc1aad955,0,49),(0x92539,1,1),(0x124480,1,2),(0x124a3f,1,3),(0x12475a,1,4),(0x1249fc,1,5),(0x124f46,1,6),(0x124bd6,1,7),(0x12439c,1,8),(0x124e90,1,9),(0x12516d,1,10),(0x124d59,1,11),(0x124c22,1,12),(0x92328,2,2),(0x124b27,2,3),(0x124eaa,2,4),(0x124e0c,2,5),(0x124701,2,6),(0x124f4c,2,7),(0x125232,2,8),(0x12490b,2,9),(0x124913,2,10),(0x1246d4,2,11),(0x124450,2,12),(0x92800,3,3),(0x124ed7,3,4),(0x124793,3,5),(0x12468a,3,6),(0x12463b,3,7),(0x1247f0,3,8),(0x1247dc,3,9),(0x124b16,3,10),(0x124a77,3,11),(0x1251c9,3,12),(0x1d099b7,3,20),(0xff745c01,3,34),(0x128dc270,3,40),(0x1203162e0,3,45),(0x924dd,4,4),(0x124886,4,5),(0x1246b3,4,6),(0x124816,4,7),(0x124676,4,8),(0x124bd3,4,9),(0x124c7b,4,10),(0x124c41,4,11),(0x125394,4,12),(0x92595,5,5),(0x1249b0,5,6),(0x124bb2,5,7),(0x124f2a,5,8),(0x124962,5,9),(0x1245e8,5,10),(0x12489c,5,11),(0x1245f4,5,12),(0x92816,6,6),(0x124c65,6,7),(0x1248d7,6,8),(0x124b0a,6,9),(0x12494e,6,10),(0x124aa2,6,11),(0x1245d9,6,12),(0x921e6,7,7),(0x124b90,7,8),(0x124aa3,7,9),(0x12498b,7,10),(0x124be2,7,11),(0x124660,7,12),(0x927eb,8,8),(0x124a44,8,9),(0x1246a9,8,10),(0x1247d9,8,11),(0x12492c,8,12),(0x92327,9,9),(0x12471b,9,10),(0x124850,9,11),(0x1248a1,9,12),(0x5cd20597,9,36),(0x3d8448cf,9,48),(0x11d3da49b,9,49),(0x1a01fad7,9,51),(0x923f6,10,10),(0x124a48,10,11),(0x124c89,10,12),(0x9247e,11,11),(0x124ba8,11,12),(0x92732,12,12),(0x5b3e2380,13,44),(0x55e1d65,13,45),(0x111bd637,14,22),(0x33f273b,20,43),(0xeeced35,20,52),(0xc054767,20,54),(0x9a134c1,22,24),(0x3d65f49,22,46),(0x172737a,22,50),(0x12711e5c,22,51),(0x234ba578,22,52),(0x2eb6b95f,22,55),(0x8a8762b,23,51),(0x501a3c5,23,52),(0x7ff7068,24,24),(0x1380455f,24,29),(0x43e497ea,24,34),(0x1e9773e1,24,44),(0x7569384,24,49),(0x3a51f9d7,24,52),(0xbe24d8,25,40),(0xa9cc8a7,25,49),(0x1742c80a,25,52),(0x2668a826,26,34),(0x1bf416,26,40),(0x121b69,26,45),(0x7bf126a,26,49),(0x7e1d0d5,28,34),(0x3c53b,28,42),(0x65e23df,28,48),(0x9859663,28,51),(0x4023d7e0,29,34),(0x5a0dedd6,29,36),(0x33866b6,29,40),(0x7b852f,29,42),(0x248120ec,29,45),(0x167a2a09,29,49),(0x268337aa,29,50),(0x801b561,29,52),(0x15f4cb7d,34,52),(0x8f91c87b,34,53),(0x78ed057,35,42),(0xd685d5a5,35,44),(0x454bb89c,35,45),(0xabe271b1,35,51),(0x2785a6c,40,44),(0x585dee1,40,52),(0x31c5242,40,54),(0x3a30367,42,52),(0x5d118a83,43,44),(0x3385cb8e,43,45),(0x5af6027a,43,49),(0x6044fd4,44,51),(0x9c8f292e,44,52),(0x14ae36e6,44,53),(0x8c24a299,44,55),(0x8e7cbdb,45,51),(0x1538e289,45,53),(0x339be9f0,45,54),(0xf1f268a4,46,49),(0x5956bb83,49,52),(0x55e79b61,49,53),(0x1740a90f,49,55),(0x2376ed64,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x75507,![19,-20,25,-29,-40,29,29,15,32,5,-24,-11,-37]),(0x62c3e,![30,24,-32,3,28,-13,-21,40,18,-22,-32,-19,-24]),(0x33c0c,![24,13,10,1,-29,-40,3,26,-2,20,18,3,11]),(0x1d393f,![14,6,-22,-8,30,3,4,4,-5,-40,1,-31,10]),(0x8e5f5,![26,-2,8,-29,-3,14,-12,16,24,2,-13,-7,-40]),(0x175953,![40,-13,22,3,-25,3,4,20,-18,-2,-10,-7,32]),(0x314b19,![18,40,-28,-23,-20,-12,38,5,-32,11,14,12,-17]),(0x4b7cd,![4,-38,-40,12,5,18,4,33,2,24,29,-1,-1])]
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
theorem conclusion : AffineWireTree.Solves t2701 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2701

namespace W113Vega13.C00.N2702
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2702
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2702.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x968c6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,18312,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,26713,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b0201c8374b3401e13132304b2d0129062803276e1932151e141e0d03db19]⟩,⟨2,0x48b3e,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,40539,0x110101001021,[.raw 2 0x35ddf7d 21 0x1310205340533052d052b021d02190418020e0a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2702.length) := [(12974,0,0),(26369,0,1),(26506,0,2),(27011,0,3),(27011,0,4),(26876,0,5),(27346,0,6),(27010,0,7),(27256,0,8),(27807,0,9),(27561,0,10),(26756,0,11),(25846,0,12),(0x2df4a,0,40),(0x83714,0,45),(0x67ff7,0,49),(13241,1,1),(26593,1,2),(27272,1,3),(27034,1,4),(26710,1,5),(26912,1,6),(27151,1,7),(27067,1,8),(27546,1,9),(27276,1,10),(26751,1,11),(26609,1,12),(13307,2,2),(26889,2,3),(26973,2,4),(26979,2,5),(27223,2,6),(27022,2,7),(26986,2,8),(27435,2,9),(27067,2,10),(26698,2,11),(26310,2,12),(13276,3,3),(27044,3,4),(26891,3,5),(26703,3,6),(26579,3,7),(26529,3,8),(26364,3,9),(26718,3,10),(26897,3,11),(27059,3,12),(0x626e9e,3,34),(0x1b275c,3,36),(3509,3,39),(0x41ce1,3,40),(0x46469,3,44),(0xa4a7f1,3,45),(0x39aaf9,3,49),(0x1b5396,3,50),(0x2a42f6,3,51),(13464,4,4),(26693,4,5),(26391,4,6),(26829,4,7),(26671,4,8),(26458,4,9),(26778,4,10),(26931,4,11),(27461,4,12),(13454,5,5),(26957,5,6),(26917,5,7),(26985,5,8),(26949,5,9),(26769,5,10),(26816,5,11),(26685,5,12),(13462,6,6),(26855,6,7),(26937,6,8),(26571,6,9),(26413,6,10),(26884,6,11),(26999,6,12),(13323,7,7),(26716,7,8),(26527,7,9),(26671,7,10),(26852,7,11),(26832,7,12),(0xcef1a,7,55),(13383,8,8),(26463,8,9),(26561,8,10),(26918,8,11),(27012,8,12),(12883,9,9),(26058,9,10),(26989,9,11),(27621,9,12),(0x59e03a,9,34),(0x16093a,9,48),(0x3cab9d,9,49),(0x17759c,9,50),(13214,10,10),(27037,10,11),(27695,10,12),(13464,11,11),(26830,11,12),(0x18a631,11,55),(13075,12,12),(0x1b8fb0,13,44),(0x2cf55,14,52),(0x7a5e3,18,52),(0x1bac4,20,52),(0x3bf8d,23,34),(64765,23,49),(0x2ab2e,23,51),(42016,24,29),(0x12294e,24,43),(0x42503,24,49),(64671,24,51),(0xd7b44,24,52),(37409,25,25),(0x128fcd,25,34),(15075,25,40),(0x2e9f1,25,45),(0x19721,25,51),(0x4fe0e,25,54),(25084,25,55),(5211,26,40),(0x18e2c,26,49),(0xaf8e9,29,34),(0x1efb40,29,36),(48201,29,37),(7122,29,39),(42105,29,40),(3782,29,42),(0x686a0,29,49),(0xc5a5a,29,50),(15783,31,52),(0x16e750,34,43),(0x1ae3ca,34,53),(62721,35,40),(0x5b132a,36,52),(23839,39,52),(52824,40,44),(13085,40,53),(44937,40,54),(0x34fb06,43,44),(0x73e8e,43,45),(0x2d90a2,43,49),(0x42035,43,51),(0x8a4f9,44,44),(0x7bc03,44,45),(0x118a7d,44,52),(98703,45,51),(0x59c7f2,46,49),(0x1a6939,46,50),(0xdb687,46,55),(0x272cc3,48,54),(0x85c5c,48,55),(0xbd018,49,52),(0xe91bd,49,53),(78927,50,51),(0x7f99d,50,52),(0x42a86,50,53),(0xc7bad,50,55),(0x1c622f,51,52),(0x22c211,51,54),(0x1216ce,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(76817,![2,-1,2,-2,-4,2,4,1,2,1,-3,-1,-3]),(107,![17,-14,22,-17,-40,24,36,8,17,8,-26,-9,-32]),(0x2061c,![1,0,-2,0,3,-1,0,2,3,-3,0,-4,-1]),(21193,![3,-4,-1,-2,1,3,-2,3,-3,0,2,2,-1]),(49901,![2,3,1,-1,0,-2,-4,1,2,3,-1,1,-3]),(20932,![4,2,2,-1,-1,0,-1,-1,-2,-4,-3,0,3]),(618,![37,23,19,-13,-12,2,-14,-9,-15,-40,-30,4,33]),(2874,![11,-30,11,40,-18,-11,-17,25,17,10,-8,-1,26])]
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
theorem conclusion : AffineWireTree.Solves t2702 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2702

namespace W113Vega13.C00.N2703
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2703
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2703.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3cde189df269583fe,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x82f7b34a9516988cc,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x3694e97650ee981c4,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x4bc34edf6d9de4a78,0x1000100211100,[.raw 2 0x1fdfd5f 29 0x12c024b3519341932642e192b02280227012632231e1d141c0a197d19]⟩,⟨2,0x1dd1c1be333211ed4,0x110101000120,[.raw 2 0x35ddfdf 23 0x130020a350534052c052b021d021a0217040d14030f13]⟩,⟨2,0x253e67645db27a712,0x110101001120,[.raw 2 0x35ddf5f 8 0x12f020135020404]⟩,⟨2,0x2b1d4a7337c42c66c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x1a6227f20c4ce5fc6,0x1001010110120,[.raw 2 0x1f775df 21 0x5340533052d052b021d02190418020e0a11013102]⟩,⟨2,0xf4c4109e596cef64,0x1001010111021,[.raw 2 0x1f7757d 23 0xa350534052c052b021d021a0217040d14030f13013002]⟩,⟨2,0x1055af7b7c54d8cdc,0x110101011120,[.raw 2 0x35ddd5f 25 0xa34232f0a2d0a2b0a240c210420021d0a180c0d3715013502]⟩,⟨2,0x2d677d616d30dc6e8,0x1000010200111,[.raw 2 0x1ff7fd5 38 0x135012e012c0602ac3402ac2d02ac2b0d280d2718260a2101f01d01f01c0a1a04a60309b017]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2703.length) := [(0x4450672bed9f7ccc70,2,43),(0x2e390294393bdc0204,3,13),(0x20df4ee77fde4db68,3,18),(0x12cc5d7c8ce1ea3e0,3,22),(0x14fdfff5e00532cb0,3,40),(0xbd0bb8743089e1ac8,3,49),(0x300522ca0f45872514,3,51),(0x307d6e67a0f0b9b3a,4,40),(0x2fcf0763d39f36aec0,7,29),(0x3ece7bb0b478061e2,9,39),(0x2534e058860260d3ec,9,43),(0x55d8d44a33ae490f0,13,13),(0x2b88541957a3f053a4,13,35),(0x40294b2a3fb139647e,13,44),(0x24eae2cd416e84fc0,13,45),(0x54ec6aec06f91758c,14,14),(0x4116e015c7967e29c,14,35),(0x6f85fef124af88f90,14,49),(0x1d74e5dab23481158,14,51),(0x209b5bf5ae9863c8c,14,52),(0x31c163eab5c6d32bc,15,44),(0x873e9484a8e3d0ece,15,52),(0x48a460723fb5aaca8,21,52),(0x48a460723fb5aaca8,22,43),(0x1c4380b26f0d21e80,22,45),(0x9b8361ed15dc49c22,22,46),(0x64e7e124aec2ccb28,23,52),(0x95e970b70a1a3e14,24,24),(0x1324d4562901683f8,24,27),(0x7d8b47389926abc0,24,28),(0x5629155965fb9b948,24,29),(0x87c909a4448abf1e,24,40),(0x589406b82b2a10e4,24,43),(0x1690f11534434d6de8,24,52),(0x9247b69d3240957a4,24,53),(0x62a7d167f6a16e74,25,29),(0x59d33edcf69dd066a,25,44),(0x61332ad8b13e2526,25,52),(0x1ebaa0b928c9214a,26,40),(0x339a151baafbf2356,26,44),(0x9fa2571757112f74c,26,49),(0x444c852f002a68e9c,26,51),(0x2cbee19f4ce51bece,26,52),(0x11523ac09617df63f6,26,53),(0xcde765290c4a515c8,27,46),(0x3f75c3fa78a3db58,28,38),(0x4ba4f8899c4d7ac4,28,39),(0xa8a05544cf218894,28,40),(0x2c60dfbfd0a888e28,28,45),(0xac0cabb6414a01c6a,28,53),(0x5942de28592742270,29,29),(0x47836ee08f6908c2,29,40),(0xe00c4f022e4e7cb4,29,43),(0x4be612dce7667fb74,29,45),(0x4c21145c19fde9ef4,29,53),(0x6d0bd48ebe628a302,31,52),(0x37c3e39cd819ca8,32,40),(0x70ad64eed0d2f1cc4,32,43),(0x3f9a7d993e74db38c,32,48),(0x11de6c2a9b823ef48c,32,49),(0x99c1bb380f1bca516,32,53),(0x52d8c71085bd723c6,33,43),(0xaef876cdf10d4eada,33,49),(0x8b87ace370fb9ac94,33,52),(0x10b19a3506552ee90,35,39),(0xb76cc270dabad092,35,40),(0x3a7261805986d2bb8a,35,45),(0x30a3dec1cdec1b813e,35,51),(0x1da2dab19481097fb,38,44),(0x5a6d6f0f17eece71,38,52),(0x471671097a9ceddb6,40,46),(0x52bd16298a12e993,42,52),(0x5b22572b3a838f94b4,43,44),(0x31360104b7ab024df9,44,52),(0x3de277052798372dc1,46,48),(0x230752db4f3b2522ee,46,49),(0x19cd64b845f999eec,46,51),(0x5e2df956bdc537e993,46,53)]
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
theorem conclusion : AffineWireTree.Solves t2703 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2703

namespace W113Vega13.C00.N2709
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2709
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2709.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4202d,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x2b378,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x3046f,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,4982,0x1001010111200,[.raw 2 0x1f7757f 8 0x135020130020004]⟩,⟨2,11004,0x1000200110100,[.raw 2 0x1fff5df 10 0x1360201310209020706]⟩,⟨2,96097,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13802012b020604]⟩,⟨2,0x34b7c,0x110101000210,[.raw 2 0x35ddff7 8 0x130020135020004]⟩,⟨2,26845,0x210110001110,[.raw 2 0x3dd7f57 8 0x139020134022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2709.length) := [(5921,0,0),(12374,0,1),(12289,0,2),(12375,0,3),(12576,0,4),(12305,0,5),(12857,0,6),(12368,0,7),(12244,0,8),(12022,0,9),(12420,0,10),(12309,0,11),(12776,0,12),(0x13f156,0,57),(6097,1,1),(12297,1,2),(12533,1,3),(12432,1,4),(12333,1,5),(12481,1,6),(12316,1,7),(12566,1,8),(12238,1,9),(12428,1,10),(12565,1,11),(12262,1,12),(6194,2,2),(12520,2,3),(12497,2,4),(12247,2,5),(12539,2,6),(12247,2,7),(12489,2,8),(12141,2,9),(12373,2,10),(12568,2,11),(12313,2,12),(6208,3,3),(12425,3,4),(12173,3,5),(12269,3,6),(12199,3,7),(12109,3,8),(12441,3,9),(12169,3,10),(12650,3,11),(12639,3,12),(0x50504a,3,45),(0x514f1,3,50),(0x1c20ab,3,57),(6144,4,4),(12350,4,5),(12060,4,6),(12322,4,7),(12282,4,8),(12624,4,9),(12214,4,10),(12529,4,11),(12430,4,12),(6384,5,5),(12620,5,6),(12706,5,7),(12706,5,8),(12263,5,9),(12723,5,10),(11696,5,11),(12008,5,12),(5937,6,6),(12532,6,7),(12550,6,8),(12779,6,9),(12405,6,10),(12142,6,11),(11940,6,12),(0x5b4c8,6,35),(0x15386a,6,57),(6331,7,7),(12640,7,8),(12330,7,9),(12658,7,10),(11843,7,11),(12078,7,12),(0x7c3434,7,35),(6318,8,8),(12188,8,9),(12646,8,10),(11635,8,11),(11932,8,12),(6099,9,9),(12402,9,10),(12565,9,11),(12866,9,12),(0x126536,9,57),(6314,10,10),(11789,10,11),(11998,10,12),(6725,11,11),(13279,11,12),(6459,12,12),(0x26941,13,43),(0x3e38a,13,49),(4228,21,40),(6297,22,40),(0x44ca9,23,34),(4603,23,40),(0x5b1d3,23,57),(17680,24,40),(0x911c8,24,57),(2052,25,40),(95809,25,45),(0x1b9b6,25,49),(0x70105,25,54),(0x6c317,27,49),(0x21e0a,27,56),(0xb0f13,28,34),(0x2ea67,28,49),(233,29,39),(18439,29,40),(0x61287,29,45),(0x1a9e5,29,49),(0x84078,29,50),(28440,29,52),(0x364af,29,54),(2593,31,40),(0x34519,31,49),(0x247e5,32,34),(3304,32,40),(0x29ac0,32,45),(90805,32,49),(38120,32,57),(27856,33,40),(0x1a8029,34,46),(0x211ead,34,53),(0xa191b,34,55),(0xb43aa,34,56),(62366,35,39),(0x62e28,35,43),(0x207f96,35,44),(0x10cfdd,35,45),(0x1c5aad,35,46),(0x303f24,35,49),(0x1e0d58,35,50),(0x12c561,35,52),(0x1e5385,35,54),(20752,39,46),(4422,40,54),(38850,40,55),(29531,40,56),(35892,43,43),(2153,43,51),(0x43a91,43,53),(0x1e7b87,43,54),(0x15d80b,43,55),(0x20c178,43,57),(0x1047ba,44,57),(0x6e204,45,46),(0x89b7f,45,53),(0x4bef9,45,55),(0x32aa2,46,48),(0x2e9636,46,49),(0x19b3b3,46,56),(0xee8d6,48,48),(0xdc729,49,53),(0x12cbcb,49,55),(0xae51b,50,55),(0x1ed2bb,50,56),(0x7c3df,51,53),(0x89a60,51,55),(25005,53,54),(0xd72db,54,55),(0x46752,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1175,![2,0,2,12,6,-22,-9,-18,-22,8,-19,40,29]),(0x34404,![1,1,-1,1,4,0,-3,0,0,-2,1,0,-1]),(727,![40,-2,6,2,-17,7,-39,2,7,32,-6,7,-21])]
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
theorem conclusion : AffineWireTree.Solves t2709 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2709

namespace W113Vega13.C00.N2710
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2710
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2710.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2dc24,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x545c6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1fc07,0x1000200110100,[.raw 2 0x1fff5df 10 0x1360201310209020706]⟩,⟨2,35374,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x27b97,0x110102001110,[.raw 2 0x35dff57 8 0x12f020139020704]⟩,⟨2,69996,0x1001010111201,[.raw 2 0x1f7757d 8 0x135020004013002]⟩,⟨2,5874,0x1001012110001,[.raw 2 0x1f775fd 8 0x139020704012f02]⟩,⟨2,6813,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13802012b020604]⟩,⟨2,56206,0x1011010000112,[.raw 2 0x1d77fd7 12 0x1380201390131012b020708]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2710.length) := [(1453,0,0),(3437,0,1),(1260,0,2),(2144,0,3),(3956,0,4),(4577,0,5),(3643,0,6),(2959,0,7),(4931,0,8),(4475,0,9),(2982,0,10),(2367,0,11),(1915,0,12),(2216,1,1),(2471,1,2),(3875,1,3),(3239,1,4),(3744,1,5),(2774,1,6),(2932,1,7),(3002,1,8),(4134,1,9),(2457,1,10),(2824,1,11),(2896,1,12),(686,2,2),(2760,2,3),(3859,2,4),(5069,2,5),(6158,2,6),(3117,2,7),(4597,2,8),(3435,2,9),(3705,2,10),(1749,2,11),(2524,2,12),(1271,3,3),(4139,3,4),(4023,3,5),(4008,3,6),(1759,3,7),(3171,3,8),(2777,3,9),(2547,3,10),(2933,3,11),(3076,3,12),(11874,3,40),(0x5b9b6,3,50),(1721,4,4),(1970,4,5),(2011,4,6),(2872,4,7),(2153,4,8),(2902,4,9),(2395,4,10),(4363,4,11),(4245,4,12),(857,5,5),(1604,5,6),(3614,5,7),(1424,5,8),(2932,5,9),(2955,5,10),(4263,5,11),(4095,5,12),(849,6,6),(3918,6,7),(2196,6,8),(1793,6,9),(3894,6,10),(4299,6,11),(3928,6,12),(1654,7,7),(4072,7,8),(3457,7,9),(3846,7,10),(2846,7,11),(2475,7,12),(0x6571b,7,24),(0x6b7be,7,28),(0x6be552,7,34),(3000,7,40),(0x805e7,7,45),(0x90c0b,7,54),(879,8,8),(3020,8,9),(3689,8,10),(3975,8,11),(4295,8,12),(1772,9,9),(3453,9,10),(2993,9,11),(2762,9,12),(1888,10,10),(3307,10,11),(2996,10,12),(0xfe871,10,24),(0x2a1a45,10,43),(0x4d23f6,10,49),(0x1b1b87,10,54),(1314,11,11),(3022,11,12),(1355,12,12),(24809,13,24),(0x7e5c1,13,35),(694,13,40),(23922,13,49),(0x2d0c4,13,54),(0x1ef96,15,43),(0x2ae21,20,43),(90447,20,46),(12998,22,48),(0x1f218,24,43),(0x1976a,24,45),(0x97edd,25,34),(11059,25,40),(0xce464,27,49),(0x87372,29,34),(0x3a0ac,29,35),(23014,29,40),(0x3ccf5,29,49),(85502,29,50),(0x481f4,29,54),(93961,32,36),(0x647c1,32,49),(0x6eef8,32,50),(49332,32,54),(0x751e1,34,43),(0x41f813,34,49),(0x83a4b5,34,53),(0x131412,34,57),(95480,35,40),(14157,35,41),(0xb856b,35,45),(0x3926ac,35,48),(0x22d63c,35,49),(0x2328b,35,51),(0x2884bb,35,54),(0x29bd48,35,56),(13796,38,49),(25953,39,46),(44348,39,53),(78639,40,46),(84719,40,53),(62060,40,55),(0x4380f,43,45),(0x107e54,43,49),(0xc4bd6,43,54),(0xe87b4,46,49),(0x1f2e82,46,50),(0xed61e,47,50),(0x158785,48,56),(0x10ec48,49,53),(0x7bb74,50,53),(0x8f0f8,50,55),(0x16c76b,50,56),(0x114945,50,57),(0x84dc9,53,54),(0x27945,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(5790,![3,2,-3,-1,3,3,-4,-2,3,0,-1,-4,-2]),(140,![33,23,-34,-7,35,29,-39,-18,25,-4,-10,-40,-22]),(227,![4,-7,40,-27,2,-10,-31,-11,11,-33,18,10,-11]),(1770,![33,17,-13,-40,-23,1,6,5,-33,0,27,-14,25]),(996,![7,-8,27,-10,-40,-15,-6,9,2,23,-4,19,-5]),(3271,![6,-1,6,-21,-40,5,7,27,11,26,9,-3,-17]),(140,![37,-10,-26,-6,15,22,-40,4,14,1,6,3,-12]),(15592,![4,0,4,3,-2,-3,-4,2,-4,-1,1,2,2]),(399,![36,-1,40,27,-25,-35,-39,22,-36,-12,10,18,23]),(944,![5,40,-15,24,-8,13,-6,-4,-20,27,-24,-10,-4]),(45,![27,9,-15,-40,2,-10,17,-13,-29,2,9,-9,20]),(610,![10,-15,40,-11,-39,-7,-5,26,6,-3,35,-7,-14]),(365,![0,21,30,-5,-18,-40,2,-9,-32,12,-28,27,19]),(602,![40,13,-25,-31,0,-16,-16,6,9,39,2,-6,-10])]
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
theorem conclusion : AffineWireTree.Solves t2710 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2710

namespace W113Vega13.C00.N2711
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2711.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x6328a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x3858a,0x1000200110100,[.raw 2 0x1fff5df 10 0x1360201310209020706]⟩,⟨2,3554,0x111211001011,[.raw 2 0x3575f75 10 0x1310209020706013602]⟩,⟨2,93625,0x1001010111201,[.raw 2 0x1f7757d 8 0x135020004013002]⟩,⟨2,0x2a808,0x110101000210,[.raw 2 0x35ddff7 8 0x130020135020004]⟩,⟨2,89149,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020138020904]⟩,⟨2,2132,0x100101211000,[.raw 2 0x37ddd7f 17 0x1380205360a22021b04160215020d0f0d]⟩,⟨2,502,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5360a22021b04160215020d0f0d013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2711.length) := [(2234,0,0),(4512,0,1),(4376,0,2),(5317,0,3),(5646,0,4),(5756,0,5),(4709,0,6),(5482,0,7),(5477,0,8),(4550,0,9),(6050,0,10),(4001,0,11),(3806,0,12),(0x386678,0,34),(2288,1,1),(5076,1,2),(4669,1,3),(4896,1,4),(4803,1,5),(5232,1,6),(4688,1,7),(4819,1,8),(4202,1,9),(5067,1,10),(4717,1,11),(4764,1,12),(2526,2,2),(4357,2,3),(4242,2,4),(4585,2,5),(4787,2,6),(4798,2,7),(4754,2,8),(5294,2,9),(4725,2,10),(5345,2,11),(4666,2,12),(2711,3,3),(4531,3,4),(4544,3,5),(4828,3,6),(5223,3,7),(4583,3,8),(5103,3,9),(4339,3,10),(4244,3,11),(5583,3,12),(0x3b04ff,3,34),(0x19701,3,50),(2393,4,4),(4818,4,5),(4758,4,6),(4818,4,7),(4750,4,8),(4492,4,9),(4235,4,10),(3933,4,11),(5364,4,12),(2169,5,5),(4300,5,6),(4085,5,7),(4250,5,8),(4702,5,9),(3701,5,10),(5683,5,11),(5513,5,12),(2329,6,6),(4255,6,7),(4541,6,8),(5522,6,9),(4281,6,10),(5192,6,11),(5055,6,12),(2257,7,7),(3986,7,8),(4604,7,9),(3838,7,10),(5849,7,11),(5910,7,12),(0x2016c7,7,49),(2219,8,8),(4946,8,9),(3583,8,10),(5506,8,11),(5386,8,12),(2569,9,9),(4729,9,10),(5069,9,11),(4296,9,12),(0xe7f62,9,50),(1424,10,10),(5906,10,11),(6623,10,12),(0x23517,10,23),(0x4f2de,10,24),(0x663cb,10,31),(14850,10,40),(0x1cf33e,10,54),(0x307949,10,56),(2080,11,11),(3345,11,12),(2123,12,12),(0xdec70,13,35),(0x83e9e,13,54),(64296,20,35),(0x2fa70,20,46),(0x1fb9a,22,34),(13983,22,40),(0x85f2a,22,48),(45995,22,51),(0x92b70,23,34),(0x36f17,24,34),(52613,24,35),(0x1db16,24,43),(0x762f5,24,49),(0x5572c,24,56),(0x210f0,25,35),(33626,25,53),(0x4a77f,27,49),(0x1f6d3,28,34),(9725,28,50),(0x57c28,29,34),(0x6f3fc,29,35),(40978,29,40),(0xce6ff,29,49),(0x5c35b,29,50),(0x25a4b,29,56),(0x1b266,30,49),(0x354c4,32,50),(0x1a4b6d,34,34),(0x5acd73,34,53),(0x8f764,34,55),(0x1e74a,35,39),(0xd16f4,35,45),(0x72f18,35,48),(0x608e3d,35,49),(0x263148,35,51),(0x9add7,35,52),(0x22269d,35,54),(0x7e0f7,36,56),(10573,40,43),(0x24962,40,46),(0x25b6d,40,53),(29518,40,55),(45071,43,45),(22682,43,50),(0x1518e1,45,53),(0x7624e,45,56),(0xfa152,46,49),(0x33e904,46,50),(0xaf230,48,48),(0x76fa9,48,49),(40478,48,56),(0x19bf2a,49,53),(0x143c70,49,56),(0x273537,50,53),(0x8b8de,50,55),(0x469cf,51,54),(0x19a8cb,53,54),(0xf1889,54,56),(17891,55,56),(0xdced0,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68,![18,11,-11,19,30,-25,-28,-26,-28,-10,-24,30,40]),(997,![7,19,-17,12,40,-12,-14,-3,-15,-29,3,-7,27]),(384,![40,16,-36,-29,9,28,-34,5,7,18,-3,4,-25]),(231,![0,3,2,40,-3,-1,-21,13,13,11,4,-1,-7]),(689,![8,7,-15,11,21,-6,-2,-24,-8,-26,0,-25,40]),(1887,![8,-7,-11,40,4,-5,-1,19,-1,22,-2,-6,3]),(433,![17,-12,21,-3,-23,-24,7,-14,-26,-25,-34,20,40]),(81926,![1,2,-3,2,4,-1,0,-3,-2,1,0,-2,3]),(484,![11,15,-32,20,40,-11,-1,-29,-16,11,-2,-19,28]),(26,![23,20,-21,-35,-25,2,-8,-4,3,40,-27,0,-4]),(846,![5,-9,10,27,14,-12,-16,2,-23,-40,0,12,36]),(790,![10,-15,-29,18,40,12,-9,-3,24,-3,0,-19,-8])]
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
theorem conclusion : AffineWireTree.Solves t2711 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2711

namespace W113Vega13.C00.N2713
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2713
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2713.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1b13707798b3a63a130d4,0x210101011001,[.raw 2 0x3dddd7d 17 0x13802013701330132012d020b0209020d]⟩,⟨2,0x3e3e825fee21aa36f2a,0x110101010201,[.raw 2 0x35dddfd 12 0x1380136012e020908013202]⟩,⟨2,0x167c0deb84d66e83e2bee,0x1000200110100,[.raw 2 0x1fff5df 10 0x1360201310209020706]⟩,⟨2,0x26af55029f377fd4f21e,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x1360201350131012e020908]⟩,⟨2,0x1981b0aa1634347196d16,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1f3daf9bbfe283dd035e,0x111011001211,[.raw 2 0x3575f75 12 0x1350131012e020908013602]⟩,⟨2,0x504acd43976a56937298,0x1001010111200,[.raw 2 0x1f7757f 8 0x135020130020004]⟩,⟨2,0x28d3bbd8e094b8c5c3d82,0x110101000210,[.raw 2 0x35ddff7 8 0x130020135020004]⟩,⟨2,0x110d738f6c19f26b08798,0x1000100210100,[.raw 2 0x1fdfddf 12 0x13602013102230209020708]⟩,⟨2,0x238bf72d4d92bc339f8d2,0x1001010201110,[.raw 2 0x1f77f57 34 0x1320201a5384637643619311e2e0429018c230a20121d161c0a190a16121501dc1b]⟩,⟨2,0x2e4e62962ac0bffafc52,0x1201010100110,[.raw 2 0x1f777d7 17 0x13701330132012d020b0209020d013802]⟩,⟨2,0xb9673c7908a9382f8fc4,0x1001010101210,[.raw 2 0x1f77777 12 0x1320201380136012e020908]⟩,⟨2,0x969f9964d897343ee9ee,0x1210010000111,[.raw 2 0x1df7fd5 16 0x133020138013701350131012d02090c]⟩,⟨2,0x1548f7ee1193c94eff4fc,0x200101110000,[.raw 2 0x3fdd5ff 16 0x1380137012d06013501330131020908]⟩,⟨2,0x1679ba436944d321561c,0x110110200100,[.raw 2 0x35d7fdf 14 0x137020a0401350131012d020008]⟩,⟨2,0x13ee5c15ef0986559f2d0,0x110110201100,[.raw 2 0x35d7f5f 14 0x13701350131020a08012d020004]⟩,⟨2,0x291817742ab55cf677aa,0x100101210001,[.raw 2 0x37dddfd 14 0x1380137012d0200080132020a04]⟩,⟨2,0x43ef256e6b72a9e0ddd0,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x12d020004013701350131020a08]⟩,⟨2,0x31035ba341747f51d628,0x200110101100,[.raw 2 0x3fd775f 16 0x137013501310601380133012d020908]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2713.length) := [(0x197143a0d920764ea84bc,10,23),(0x7112f5b0b1ee7f530236,10,39),(0x15abb62ad0a045b90770,10,40),(0x6d7e35111e1c4363d9a4,13,44),(0x12722af5a7b5b1c17be6a,13,45),(0x229fc07af0b744be6f2e,13,47),(0x2418e1ff0b8dd4afff786,13,49),(0x1a992f858910d21d993da,13,50),(0x2c1311e801b88cf546dbe,14,45),(0x247ca92421b95e562c030,14,51),(0xee1ec178d316ab570f30,14,54),(0x2953c8f703fe724c768a6,15,56),(0xd9a07206153c986440d9e,16,53),(0x1a13c0267dd3645f9e650,17,45),(0x10a4a3530369c2e74044e,17,51),(0x2de32761a7a05ee6376aa,18,51),(0x1363cd7842cd18564a250,18,54),(0x5e2d3578b2c3ede22b54,18,56),(0x2fac8236f7835bd454c0,19,56),(0x973934388502593891b8,20,22),(0x172d8112b1705b97aca0,20,25),(0x48097e0e8553031d2968,20,27),(0x16569f04982a6ad6d438,20,29),(0x1d6843ede4cc779665f6a,20,46),(0x2752e0aebb8e18420762c,20,55),(0x20672b3c6af481522ca4,21,21),(0xd00b3c0c0f8ed8ecab10,21,25),(0x43019b93bc4289ec2eb6,21,40),(0x437e9bd6ca31f7c9e616c,21,48),(0x18a0ebe7087619a11c492,21,55),(0x15faee60837fb430b4fb8,22,22),(0x458abb8c310fead8cc64,22,40),(0x6d90ef17ce0f5af49222,22,55),(0x11da9e7ec57978f487734,23,29),(0x2b4d0a9aa9ddde3c75f34,23,45),(0x328b882659c98bc4bd14,24,29),(0x288fffcd52a190680496c,24,35),(0x12a1ede6570c6e1f11e1c,24,45),(0x4aead3ab4df01bfeb1fdc,24,53),(0x73077149f1b4dd62de54,25,25),(0x255c8e983191a526080e8,25,54),(0x11b9f07d39865464f28c6,26,45),(0xff3ceb2a3606a19e898e,27,55),(0x806fa22d42d820bf5194,28,29),(0x103053b411daf17c8c16,28,40),(0x69fb2bc2f7720c20e1886,28,55),(0x1b7e8fa29ca772e207e20,29,29),(0x22211ec7c6eb178a4760,29,39),(0x4eb72b84501a8659ab9e,29,40),(0x567d2ded2e183f9a93076,29,50),(0x3b97264d0af481edc77e0,31,46),(0x1a328828e3cfef1bdebaa,31,48),(0x2bbba5e4c6b21fb08e84,31,55),(0x1cd76f4f6e30669c118,32,40),(0x69d10aa8f9d993fbbd780,32,49),(0x628869aa25f8ae0bdf256,32,54),(0x1e6f26ff32fc68f326626,33,51),(0x88bf645cc672323b0ec9a,35,52),(0x7daf0726ea71894212a7,38,49),(0x1429a9b6d5c87fadc270,38,55),(0x2b7e7892ee5d6daceda6,39,46),(0xa60e01dcfcadd165884e,39,48),(0x9a88e41281cb359eb22b,40,48),(0x15069904b93b0b9499969,40,53),(0x8434d08df990ffcc407c,40,55),(0x13abcef630af7d81c40a9,40,56),(0x56a6cced18d4e9bbea26,41,53),(0x31eef3e8c321eb81e8f0,42,55),(0x29ce8e80bb3ec9ad3300,42,56),(0x3f2aea5a38ef174645ad6,43,44),(0x38e7b45beadd6cc395ca3,44,51),(0x863b887ad45d079872fe7,51,51),(0x9fdb51fb32a0e1aedca6,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2713 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2713

namespace W113Vega13.C00.N2714
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2714
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2714.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2df9e262a59a19fc5d76,0x1000200110100,[.raw 2 0x1fff5df 10 0x1360201310209020706]⟩,⟨2,0x40a6bd7d381e1c2225d8,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x1360201350131012e020908]⟩,⟨2,0x2d241af3ce5b82a7be24,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1cdd373c23a005fda490,0x1000210110100,[.raw 2 0x1ff75df 10 0x1360207040131020904]⟩,⟨2,0x15d9883effebbdab19ae,0x1001010111200,[.raw 2 0x1f7757f 8 0x135020130020004]⟩,⟨2,0xd4ee94ac26f5b468274,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x42d08e75e8e919838ab2,0x110101000210,[.raw 2 0x35ddff7 8 0x130020135020004]⟩,⟨2,0x22017f3e26bde63ba30c,0x110101011021,[.raw 2 0x35ddd7d 8 0x131020404013802]⟩,⟨2,0x85288409cc4297299988,0x1001010100120,[.raw 2 0x1f777df 8 0x138020131020404]⟩,⟨2,0x222182037e428a172b04,0x1000100210100,[.raw 2 0x1fdfddf 12 0x13602013102230209020708]⟩,⟨2,0xfa48448317cf81e3e9a,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x73fdd885eab7ef4c312,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x12d020004013701350131020a08]⟩,⟨2,0xd9be4ab1f41c607695c,0x110110201100,[.raw 2 0x35d7f5f 14 0x13701350131020a08012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2714.length) := [(0x214c848f221f7842dcb4,7,29),(0x2077c603e3bfe777d9d0,10,23),(0x2be453c95960385b628c,13,13),(0x13281941f1f38ac1164,13,25),(0xdf1a9b7a788e5e475494,13,44),(0x145348ee1826fb15b5020,14,35),(0x377c33694e362b5a1e00,14,45),(0xd46ae420c30f5fdeadc,14,46),(0x54ab88d447623e20fcac,14,48),(0x1c6a7f435f6ae6a96998,14,49),(0x966a96f9bee9e2a6,15,40),(0x7e0f8181033c35b81794,16,35),(0x136a36f38679ad56c08f4,16,53),(0x14589c852cc69202a67f0,18,35),(0x120b72184ad718daa69c,18,51),(0x2328b886a7c653d8f9e,18,53),(0x135b5991cadcb1bf702c,20,28),(0xa8e1cec854f856274,20,35),(0xd684d603f076ec823d2,20,55),(0xb60550235051b8cfc4,21,39),(0x529a7129eaf7104ae96,21,40),(0xff3871619d5c2e98f2c8,21,46),(0x1bded1a369c98c26d142,21,48),(0x12f34f700040a5ee2018,21,49),(0x300df590f9bda5ed992a,21,55),(0x1076ed6745ff5750bd664,21,56),(0x27213369f160dfb48eb4,22,22),(0x4d2dec27b6a0a69d120,22,28),(0x398c3cbb6ea1bea300c,22,40),(0x31d9c9367a18d91cb0ca,22,46),(0x12993e892362afffbe20,22,49),(0x48fc6468c87415c2996c,22,55),(0x29086022650b122fadb0,24,28),(0x143b86ae02b1a142a19c,24,29),(0x268dddf6aa61ada2861c,24,32),(0x269fa0f5dff12a228e60,24,35),(0x21c75c6717bda2d5b7a8,25,29),(0x9a998f3d7ced7f9b737e,25,54),(0x759350d9b50e0ef21fc,26,40),(0x51d851b5e7ba4f262d2,27,40),(0x6b389e21f7151c05b720,27,49),(0x9eec133ae90b10db3d36,27,55),(0x232b33f4bc010e6e0f4,28,40),(0x9a7073cb4859f4fa5844,28,49),(0x11313a62749551ba60a0a,28,56),(0x176cc6eb0d90adaf50d8,29,29),(0x16b3b2270da1fd70dde8,29,34),(0xfc7f1cf8beaf1080600,29,40),(0xf0b19706b6c7ee4f698a,29,49),(0x7468de34c5e05d8bdfa,32,40),(0x158a6115a929d9be4f8ae,32,54),(0x127f50fa22038628cff34,33,49),(0xa90a93a95ed2bc39f42,33,51),(0x13bf95641026dbcc7a70,35,39),(0x1aaa6831b1534bf33fa8c,35,51),(0x1039f8c8efebf29effee2,35,52),(0x9e0c5a0738278fa33f,38,40),(0x262779707a5cd876d86,38,48),(0x2d0728d9177480f0c723,38,49),(0x199b702112c36de4dde,38,55),(0xc047894494b867a57f5,39,46),(0x9ab00361c4da0897395,39,48),(0x89dfb285193055e114,40,40),(0x11088befee7363b0ad29,40,46),(0xe3caba6777d5e0820f1,40,53),(0x96d57b09fb803406067,40,54),(0x1897c824e43b38c5b850,41,53),(0x1e4065e55c0f0d5502e,42,55),(0xd9fc153b58b5281f281,43,54),(0x8d00d9f45bf18d134921,44,44),(0x26a20d2f05fce7d84869e,44,51),(0xb3042c5adb6e640e87b9,44,53),(0x5cfd241db6c04c96df39,45,45),(0x2db78a795066b86b6f6c6,46,49),(0x6bb4aa285695a62c87c6,46,51),(0x9427c15f21b8b3000d3d,46,54),(0xc4519c45813e3c86eef0,51,51),(0xbb70f1741ebc817dade5,51,52),(0x5b8f210ade7174045c1f,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2714 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2714

namespace W113Vega13.C00.N2719
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2719
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2719.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x174abcf3ab741dd63586c8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x45c8aff49f0b4f908dee0,0x1000100211100,[.raw 2 0x1fdfd5f 25 0x12c020a381e360a300f2e0f251e233222021d021b06193215]⟩,⟨2,0xef94f22830a079e457a34,0x110101000120,[.raw 2 0x35ddfdf 23 0x13002053a05390537053505310a220619021802160f13]⟩,⟨2,0x6bd532b3f2a37acc6a70c,0x110101000210,[.raw 2 0x35ddff7 8 0x130020135020004]⟩,⟨2,0x5bc559e118d90b9939146,0x110101010021,[.raw 2 0x35dddfd 25 0xa3a05390533052e052d052c14240a23081d02191915013202]⟩,⟨2,0x2da91e2d086d6fe4ce7a2,0x1001010111200,[.raw 2 0x1f7757f 25 0x1350214380f330a311430052c052b0221021f0216040e2315]⟩,⟨2,0x695281bc423e8e15deeb8,0x1001010101120,[.raw 2 0x1f7775f 25 0x132020a3a05390533052e052d052c14240a23081d02191915]⟩,⟨2,0x83c4b4461aa422befcc,0x1001010111201,[.raw 2 0x1f7757d 8 0x135020004013002]⟩,⟨2,0x7293c437dd061bdcd0b46,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02013202]⟩,⟨2,0x1c93f35779aa593a9b638,0x110210001110,[.raw 2 0x35f7f57 8 0x139020138020c04]⟩,⟨2,0x34b816355651aecbac92c,0x1110001020011,[.raw 2 0x15fdff5 14 0x13a0133012d0601390138013506]⟩,⟨2,0x6c45cf8a40b78fdec23d6,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1330201380135013106]⟩,⟨2,0x1a01763b4563513990146,0x1110010201110,[.raw 2 0x15f7f57 31 0x7d3901af3501c83364314b2f642d192c042801270390233c1002f717013802]⟩,⟨2,0x6f5b8a3400f1df5484468,0x1110010000121,[.raw 2 0x15f7fdd 14 0x133020139013801350131012d0a]⟩,⟨2,0x1149271595baf44e206c8,0x210110001110,[.raw 2 0x3dd7f57 8 0x139020134022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2719.length) := [(0x312a7104f4a2261d19db0,10,39),(0xc6a6604998a9ffead11c0,13,25),(0x153de6499a6786f013d7d2,13,44),(0x2b54f3c59c4135eeead50e,13,49),(0x10d3beb5928942fd59f9fc,14,34),(0x290b14c01058cc11cbc38,14,51),(0x24ff871b9d2ea94c269250,16,35),(0x2c742f3dab14f56822c682,16,53),(0x114e5fc8b82d13704d91a8,16,58),(0x153f0201e82d6b6b198144,17,35),(0x13c9623cc0cd775d2d9770,18,35),(0x14d1345b26ddbfcd5de754,19,35),(0x409e0bab6426880282212,20,46),(0x3aad7d8e54db97fa0b5ac,20,54),(0x4282a3aa3791a3556845a,20,57),(0x6417a1537ef337fc456fc,21,57),(0x442adec394dc331fa63f18,22,35),(0x165d29dac2b5d858c9c16,22,40),(0x10327b8866c59a52bfd682,22,43),(0x88ef8e79c7eab68982d5c,22,46),(0xc277570044e5749a01a66,22,51),(0x11343748ee4e52ba364296,22,54),(0x2200d3552823e822145842,23,57),(0x5d5a09fcac0fe110d85d4,24,24),(0xf511b4b624c592d7802,24,40),(0x19370bbffdaa09ebc05fe,24,45),(0xee86570ffbe45ac430742,25,44),(0x19d1a89d060b80051abfe0,25,45),(0x71a64ecf81f9c19447858,25,53),(0x2b05a56f6a0ef16479b684,25,58),(0x247d7dc4544d946ed09f5c,26,35),(0x24b2c947e33367f94a30c,26,51),(0x3911cbeff4fee307cc6c78,27,34),(0x3e763f1c7d1de966aeabc8,27,48),(0x125a38106e4b2e4078814c,28,48),(0x590fa32e64fbcaa451a8,29,40),(0x22085e2cf82450cf98fd36,29,43),(0xd0a38ee3367829ac531e,29,56),(0x58dfaa895ba92824ecc1c,31,51),(0x1bc3e9fc20e9451fa6192,31,57),(0x69c404b746a552c213479c,32,36),(0x15ce4e55d71f8eab541f60,32,43),(0x12e414b5902bd815cce77c,32,44),(0x9c21de9406f106f2fef52,32,45),(0x7bd6832dc2c586056fa10,32,49),(0x203cdf33ee141044836dd4,32,55),(0x1686c61bb9cac58a7091f0,32,57),(0xc8085bda16e1014e2096,33,57),(0x1b2de16064506a1e80f62,34,38),(0x2c369976d372a23b6fb94,35,39),(0x22f7c7b200a0f7fc4fe,35,42),(0xb50bb9d42e6246810ed6,35,55),(0x1e67dc835722ccc1ee1a9,37,56),(0x7d3ae0bf5ddb1ec23a26,38,45),(0x2a70ca38f15ee4f35079b,39,48),(0x2a306b8a79edd8ce1b9c2,39,54),(0x968fcd23c60872617436,39,56),(0x3680b75dbd0127b71ecc6,40,46),(0x7884cb776ad60e73ad969,40,48),(0xa17457c970eb47dd649ac,40,53),(0x3ac85d27eddf457521b1e,40,54),(0xeaaa93a409b73e0da170,40,55),(0xb413baadcf71dbfed73f6,40,56),(0x610e8af502e85610b426c,40,58),(0x751ec2e48b9bdee9d6f3,41,53),(0x9dbc699f4795d78ec61f,42,48),(0x1c071ce07a08460b9618d,42,54),(0x4ec731792d042999ba27,42,56),(0x151a625e6731648a4d545,43,43),(0x62d8e4f8c4e1a7162adaa,43,44),(0x7ae6e994b9839c059fc6d,43,55),(0x2779144be6ad8f62f8bcdc,46,49),(0x1d49b610dae5214e88b541,49,58),(0x20998e538082c682ecfcb,51,54),(0xfec8b8aae5a9aadf3ce11,51,55),(0x21a4bf825f428d05ddcb3d,53,55),(0x1f7e2015cee2b1c5e0c693,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2719 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2719

namespace W113Vega13.C00.N2720
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2720
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2720.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4ca95c5af69625003c11a8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xe3ccbe7acf1da69c495380,0x1000100211100,[.raw 2 0x1fdfd5f 36 0x12c0202933a01c83803db36323002932e062a08290b2805bc230390223c1e5a1d078419]⟩,⟨2,0x83a10ff71b232f9f921c40,0x110101000210,[.raw 2 0x35ddff7 8 0x130020135020004]⟩,⟨2,0x379bc285b771f03a2161e0,0x110101011021,[.raw 2 0x35ddd7d 8 0x131020404013a02]⟩,⟨2,0x34d8c6957dcce5b15332c0,0x1001010111201,[.raw 2 0x1f7757d 8 0x135020004013002]⟩,⟨2,0xb581cb87fa0127cc8a9c40,0x1001010200110,[.raw 2 0x1f77fd7 25 0x13a0205380a31052e052c01280a2314220621042002191e15]⟩,⟨2,0x51edd7c5dc5ec8149cb68,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1330201380135013106]⟩,⟨2,0x686a53b2cac9f239f6998,0x1110010201110,[.raw 2 0x15f7f57 31 0x7d3901af3501c83364314b2f642d192c042801270390233c1002f717013802]⟩,⟨2,0x1249dd04da96a18bff4e80,0x110210001110,[.raw 2 0x35f7f57 8 0x139020138020c04]⟩,⟨2,0x38c1614f2a9683a39f6068,0x1110010000121,[.raw 2 0x15f7fdd 14 0x133020139013801350131012d0a]⟩,⟨2,0x27436c85af27058511360,0x1001001110021,[.raw 2 0x1f7d5fd 35 0x1cd38019b3705346433503101ff2d692c01286e231e213e1948150812049c1b013902]⟩,⟨2,0x10f2f3b9e848160b59d4b0,0x110101211001,[.raw 2 0x35ddd7d 25 0x5380a31052e052c01280a2314220621042002191e15013a02]⟩,⟨2,0x759488ffcdcb6b814ec0,0x110110001120,[.raw 2 0x35d7f5f 35 0x1390201cd38019b3705346433503101ff2d692c01286e231e213e1948150812049c1b]⟩,⟨2,0x3e0765014854c7901b828,0x210110001110,[.raw 2 0x3dd7f57 8 0x139020134022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2720.length) := [(0x7d425f082cc93e7abd7f60,3,13),(0x9642011ad363539d7c7290,10,25),(0x3056440d9a4b014798d6e4,10,40),(0x640677dcf06a51690f19d0,13,25),(0x2a4992ec14eb036ce40298,13,44),(0x343bd5a525a61babaac8,13,45),(0x115069f20f0c89e81edb3f8,13,49),(0x46c56f1074c1d8e3bfb480,13,55),(0xdc2640bfe4be2e5c82d580,14,35),(0x988c24a81511b939591f8,14,40),(0x8434d688220075388b6b80,15,35),(0x51ab1202b6fb29acebff48,16,46),(0x2705d0a14fcd4eb560481f0,16,53),(0x10f67659ee6b8770d0b9420,17,35),(0xaed382a88d4405dbbd48d0,20,35),(0x1213945090906f551103060,20,54),(0x2f09039f0a26d0566978,20,56),(0x7c798784a05cfe9efe64f0,20,58),(0x802c3c1e0aa9deb8765910,22,34),(0x8977136d5eb1a79c31bd90,22,35),(0x3556066ced86d81a91dd80,22,43),(0x6365cf41c29d0369ffe028,22,51),(0x471a84bf0dfdb07c4c6b38,22,55),(0x2ab03d17dca499e68bfe30,23,29),(0x10e7608b560dd4f95d27ab0,23,57),(0x236dbee5881850bfe87a20,24,34),(0x6cf31fb11f60f52e72f74,24,40),(0xe435e4ad1636ef8f4100c8,24,57),(0x109ac54eb3b16fc6a0b860,25,29),(0x103aeb1a3363b7dd693f738,25,53),(0x2444a76c3c4e666fb7dec8,25,55),(0x13bf55e86d78f0f0e7df16,28,40),(0x135ae2c2d2a1b87c7020170,28,57),(0x5fc32c9ef0e990f53540e,29,40),(0xb224a3a0271fae521cf928,29,43),(0x203af83ad22be9c5867514,29,49),(0xaa444384ef66aa9caa3238,29,57),(0x94477ebf8366941323a400,29,58),(0x7f2d1f6a06272b1d22320,31,57),(0x15c5e05ab8fd7079d2e5590,32,36),(0x94804c507b150cb622266,32,40),(0x410a4a92a3fcb3b5072358,32,43),(0x7cfca82d7aeed3eeee8a60,32,44),(0x783d74efdb67d7f46090d0,32,49),(0x285318156fb28c043b0758,32,51),(0x49b0e4e178a142cd0c3ee8,32,55),(0x569b8e145ab4be89ac81e0,33,35),(0x96538326cab5e7f0eb2f6,33,40),(0x269f5f63ae186b0341574,33,49),(0x1409fdd126069f05169460,35,42),(0x89e62337220fd082494298,35,44),(0x2e656e668df71edbc78d8b0,35,52),(0xd24eb6a3a47fe0510559c,38,45),(0x2c1eb80040c024938aac6c,38,49),(0x247f2a91c9476b84a143d8,39,46),(0x2c54d32476ecd837da17b8,39,48),(0x902aedb8aefc2e9b1f47e,40,44),(0x13890902a1c4f600291c5b,40,51),(0xbbd48938036d175886be6,40,52),(0x4671b3616f4c7d33fbce10,40,53),(0x3487d52acba6c08504f37f,40,56),(0x296a05d1345153d4e8cc,41,53),(0x1b271625934a4d5c956e10,41,54),(0xb73e3b74510f246ade488,42,46),(0xad3fe84db2b9aab6a7d00,42,56),(0xb9fac5a2d52fe0a5ee04,42,58),(0x118c49087dfd080e5f55570,44,54),(0x10087dd41e2bf35ec017c5c,45,45),(0x768b667b8320154d0e97fc,45,53),(0x5ad26281ca6b1f5ca37eac,46,48),(0x2b95626dfdabfb9d18fed8a,46,49),(0x1947ea53bdadd89ffbd76bc,46,51),(0x3d65cc798b7a95ee89a602,49,54),(0x3eb14ca72a5ff4047c4bf4,53,55),(0x1daaa3eadbd309fd386154,54,55),(0x137195bedf4cb55792bb5cc,55,55),(0x118c49087dfd080e5f55570,56,56),(0x688c3feae1a17b1b395268,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2720 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2720

namespace W113Vega13.C00.N2722
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2722
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2722.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x76155,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,2847,0x110102000110,[.raw 2 0x35dffd7 12 0x13002013901350131020708]⟩,⟨2,0x4434d,0x110101000210,[.raw 2 0x35ddff7 8 0x130020135020004]⟩,⟨2,0x2020e,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,39316,0x1001010111201,[.raw 2 0x1f7757d 8 0x135020004013002]⟩,⟨2,18209,0x1001010111200,[.raw 2 0x1f7757f 25 0x1350214380f330a311430052c052b0221021f0216040e2315]⟩,⟨2,18089,0x1001012110001,[.raw 2 0x1f775fd 8 0x139020704012f02]⟩,⟨2,26899,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1330201380135013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2722.length) := [(17650,0,0),(34782,0,1),(34268,0,2),(34292,0,3),(34128,0,4),(34859,0,5),(34245,0,6),(34505,0,7),(34811,0,8),(33734,0,9),(34941,0,10),(34628,0,11),(33868,0,12),(17236,1,1),(34582,1,2),(34366,1,3),(34126,1,4),(34759,1,5),(34345,1,6),(34551,1,7),(34555,1,8),(34312,1,9),(34575,1,10),(34566,1,11),(34336,1,12),(17324,2,2),(34620,2,3),(34680,2,4),(34449,2,5),(34479,2,6),(34579,2,7),(34313,2,8),(34430,2,9),(34405,2,10),(34406,2,11),(34654,2,12),(17234,3,3),(34438,3,4),(34403,3,5),(34541,3,6),(34445,3,7),(34467,3,8),(34866,3,9),(34347,3,10),(34512,3,11),(34660,3,12),(17164,4,4),(34270,4,5),(34704,4,6),(34505,4,7),(34387,4,8),(35328,4,9),(34245,4,10),(34598,4,11),(34832,4,12),(17339,5,5),(34319,5,6),(34440,5,7),(34709,5,8),(34001,5,9),(34736,5,10),(34540,5,11),(34131,5,12),(17330,6,6),(34468,6,7),(34401,6,8),(34883,6,9),(34344,6,10),(34484,6,11),(34737,6,12),(17207,7,7),(34512,7,8),(34537,7,9),(34466,7,10),(34467,7,11),(34453,7,12),(0xd4d79,7,49),(3058,7,55),(0xff6d7,7,57),(0x281a81,7,58),(17349,8,8),(34135,8,9),(34718,8,10),(34549,8,11),(34287,8,12),(17554,9,9),(34163,9,10),(34336,9,11),(35120,9,12),(17351,10,10),(34569,10,11),(34179,10,12),(86743,10,40),(0x3ace3,10,50),(17240,11,11),(34406,11,12),(17474,12,12),(0x5ec90,13,35),(0x803f0,13,44),(0x85c72,13,49),(0xd22b3,22,34),(1300,22,40),(0x4969a,22,48),(0x28898,22,51),(0x64db3,22,54),(21232,22,56),(53372,24,34),(0x868ce,24,35),(25710,24,48),(0xcc072,24,54),(0x1bc62,25,57),(34657,29,40),(0x52b25,29,49),(0x3869f,29,50),(0x2d973,32,48),(0x2cbf5,32,49),(0x3cf89,32,50),(0x290b3e,34,46),(0x655b2e,34,53),(0x2d4a48,34,54),(0x3dae60,34,56),(0x20459c,35,36),(0x325d0,35,40),(0x3a6397,35,44),(0x30d5ee,35,45),(0x568263,35,48),(0x10815e,35,49),(0x2654bf,35,51),(0x2f051e,35,55),(0x13aab5,35,58),(0x47a2f5,36,43),(0x26677,36,54),(0x2e0939,36,58),(8185,39,46),(88894,39,54),(12352,40,44),(4408,40,45),(0x1a222,40,46),(30030,40,53),(7894,40,56),(0x5298d,43,43),(0x733cf,43,44),(0xb7ec0,43,49),(0x3b6bb,43,51),(0x20fc9,43,58),(0x48139,44,45),(0x1ce6d,44,55),(0x2129e9,44,58),(0x1fa9f,45,45),(99880,45,53),(91421,45,58),(0x2304fc,46,49),(0x2d370c,46,50),(0x17b0b2,46,51),(0x49fca,46,57),(0x186942,48,48),(0x115f1b,48,54),(0xd6559,48,56),(0x117d4b,48,57),(0x77b00,49,53),(0x1be1cc,49,54),(0x6b69a,50,53),(62820,50,54),(0x3d260,51,55),(0x43b5d,51,56),(0x57479,53,55),(0x128dbb,54,56),(0x205c7a,54,57),(0x7dd04,55,55),(0xcf503,55,58),(0x65ada,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1504,![5,-20,14,-18,-40,7,-4,-5,8,31,-7,10,0]),(1812,![2,-1,-3,-4,1,0,2,1,1,1,0,-2,1]),(358,![37,15,-6,-11,-24,21,-16,-1,17,-40,20,5,-31])]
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
theorem conclusion : AffineWireTree.Solves t2722 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2722

namespace W113Vega13.C00.N2724
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2724
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2724.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xc0b50646a9ba6fec9c559e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1a43ee8ff0c722563c0e512a,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c02053b053a053605350a23081d020d14071411]⟩,⟨2,0x10b7819cd25f7eecbaec5e12,0x110101010021,[.raw 2 0x35dddfd 30 0x5a3b463a0f3905370a334b310f2d232c0f2b022964244a1d01be19013202]⟩,⟨2,0x21259b534856debfdcf5baa,0x110102000110,[.raw 2 0x35dffd7 27 0x13002143b0a3a14390537143605350532022002190e1702123717]⟩,⟨2,0x8642a022d7be77c50d49dd8,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x16c59ae28c9789b009d0618,0x1001010111021,[.raw 2 0x1f7757d 25 0xa3b053a0a3705360f311422021d0819081802161915013002]⟩,⟨2,0xdb1f91533e5840b4bd25700,0x1001010111201,[.raw 2 0x1f7757d 29 0x143b193a14390a380f3705360f330221021f081c141808163219013002]⟩,⟨2,0x2457a26e9aeb89bdc7cfedc,0x1001012111001,[.raw 2 0x1f7757d 27 0x143b0a3a14390537143605350532022002190e1702123717013002]⟩,⟨2,0x8e8c894c07d3cb99b2d2c38,0x1001010101120,[.raw 2 0x1f7775f 30 0x132025a3b463a0f3905370a334b310f2d232c0f2b022964244a1d01be19]⟩,⟨2,0x21757f9164c819bc671bdfc,0x110101210001,[.raw 2 0x35dddfd 34 0x693b693a69395f383c3341314b3001290728018c240298223220381d02ac1b013202]⟩,⟨2,0x3ec870d180e3fd2ef011786,0x1110010000211,[.raw 2 0x15f7ff5 10 0x1330201380135012f06]⟩,⟨2,0x6e4368076e662f0825c51a0,0x1110010000112,[.raw 2 0x15f7fd7 8 0x133020138020304]⟩,⟨2,0x52b32e1a29fe8cc587af424,0x1110010201110,[.raw 2 0x15f7f57 25 0x1e3b053a193705361433053001273c23061e10105515013802]⟩,⟨2,0xb8da6d1e0722d4b51bf5878,0x110102001110,[.raw 2 0x35dff57 8 0x12f020139020704]⟩,⟨2,0xcf1e15f7e3da587cb14e9e,0x1101210001,[.raw 2 0x3f5ddfd 25 0x138021e3b053a193705361433053001273c23061e10105515]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2724.length) := [(0xa39d240caa18bd382eb9200,13,25),(0xea6b0aaadd0fcf317b3957a,13,49),(0xe08be88fe6d4882b57aef14,13,57),(0x20617fbe51eabbf19dd902,14,40),(0xdd31731c6f400e99fa30462,14,51),(0x196daddc2326c221ce7f74e,14,59),(0x2ff4da6d027b137d609afdc8,16,59),(0x39c3e80cf022f3fa5939574,17,57),(0x1e1c4d2494b1431af56c9a4,18,35),(0x1f27b48097ce7ba4ec1caf18,18,51),(0x12a9eeb178e387e72637feee,18,55),(0x12d0647dbda6a0b93d02e6ba,18,58),(0x19ad6d342ab20376600e9fe2,18,59),(0xb2bbd43b5fa28ed9f1001d8,19,35),(0xc8d60759c489fdb4e8bd044,19,43),(0x87d1e1c71aae04de6645a64,20,24),(0x106e49609c5d5bd11cff8032,20,54),(0x1ec022ee981178cabe241ca6,20,58),(0x1bf3a47545184215ddc3e4,21,40),(0xe9110b855750b9aec60c6a4,22,35),(0x4e3ed0716438b3ac8eba4,22,39),(0xccfda5e8061919981fa48dc,22,50),(0x138dc73541d696aa1027ae78,22,51),(0x580f6e945a7bcd1b46b0dfa,22,58),(0x1707559b483178975043740,24,24),(0x13297d872b5ade54a23978c,24,39),(0x440de16274a5ce3b16401bc,24,40),(0x1ecd19b119fac57277cc118e,24,56),(0x5457e5dbefdf13a89636e4,25,40),(0x121abe8d83ac1e9041cc7b6,25,45),(0x9b7e7a0ab56d3516be8ec8a,25,55),(0x1c472c55f4015dbcf8e171fa,25,57),(0x1072e361025253c632605b40,26,35),(0xefd7d1900784f26d6bd2ed4,26,55),(0x1eb976a72319dea74cfda48a,26,59),(0xfd827e99ef294bd49856bc,29,30),(0xc0010c43e1f1c1f98e7d120,29,36),(0x325fb3ac82c54c98225b70c,29,40),(0x24c19a946f3a413882384b8,29,41),(0xe1353ad2ef7f2b8ffa95800,29,43),(0x9c28be00e471ee11be97ca,31,40),(0x294923d5a67992f4c87e030c,31,48),(0x9078bac4b7f1ef7443fdd84,31,59),(0x77a9218050e5be7f37522e2,32,43),(0x1ff70bf938f447024fb12c86,32,44),(0x1add3039d91da36d321f11de,32,49),(0x1f804d81afafe0352be027e8,32,55),(0x462d837f91faefcc4987524,33,49),(0xf476bc3513d56e04a4c7328,33,51),(0xd091332159cea2b6c9860ea,33,58),(0x893a84688bf4f3f60610db6,34,38),(0x18d0607b72859fcb22050b0,34,42),(0xbc4650451349b5e2940250e,35,39),(0x855abf6486f6d885a0265e,35,42),(0x26724d6799b16855af054dc,36,38),(0x2f2f072119783cf3716ac,38,39),(0x7c727aa5b7e1ffdfd0ec9a1,38,44),(0x6c1c4bb78a95aef6b057439,38,48),(0x473739dbe5ccb8ffcbc699c,38,49),(0x2de79c9259fb983c7c099ad,38,57),(0x15f781c91c08945ccabe47,39,39),(0x2a1ae3ae351f438d42f3910,39,48),(0xeb3ca3a8ef899f0b3dcca8,39,50),(0x3268bbb6def30178d77ed6b,39,54),(0x24872af55e546305a72f880,39,57),(0xba00563f5387d75e14f0788,40,54),(0x5214f491f252ee042dd2d41,40,56),(0x256ddddf91ca7611c145c77,40,57),(0x3ceeeb56e83db9afe1c6262,40,58),(0x7c347b36e1056d312e6bc27,40,59),(0x2219bea7097831492a151ae,41,54),(0x2e2d0f7d6e762980ca0fb9a,41,56),(0xaae3b851ef90eb96929dc,42,59),(0x14ce5991330d64e2122304b2,44,58),(0x91440c792f6caa7fca0fd2f,45,58),(0x197e9a8bb931c878fdf4019a,55,55),(0x44275f64ccb5100d425b1dd,55,58)]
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
theorem conclusion : AffineWireTree.Solves t2724 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2724

namespace W113Vega13.C00.N2726
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2726
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2726.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x634285fa077ef3891348e90,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c02053c053a0a360f350f2e0220061d041b02160215040e2817]⟩,⟨2,0x3471153399fce2f7afd12a4,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c02013b020a020706]⟩,⟨2,0x64f4a5d82cd469a7c0e5592,0x110102000110,[.raw 2 0x35dffd7 10 0x1300201390207020306]⟩,⟨2,0x8ead7dafb5a4cfd3a9003a,0x110101000210,[.raw 2 0x35ddff7 8 0x130020135020004]⟩,⟨2,0x6f4ae5d11d7887add500b6,0x101201000011,[.raw 2 0x377dff5 10 0x13b02012c020a020706]⟩,⟨2,0xa69482e5c22889f4f9f512,0x1010100111200,[.raw 2 0x1ddf57f 31 0x12c020a040a3c143b323a05380f362835052d0221041d061b0216060e4b19]⟩,⟨2,0x5e068ab3da6f5c6a2f5932,0x1002010111100,[.raw 2 0x1ff755f 8 0x13502013b020a04]⟩,⟨2,0x965912775ce95b440730,0x102101000011,[.raw 2 0x37ddff5 8 0x13b020135020a04]⟩,⟨2,0x558bd14e5ae0a8cccbbd06,0x101011000211,[.raw 2 0x3775ff5 31 0xa3c143b323a05380f362835052d0221041d061b0216060e4b19012c020a04]⟩,⟨2,0x18d0e1455f47df9929a487c,0x1001010111201,[.raw 2 0x1f7757d 8 0x135020004013002]⟩,⟨2,0x76585aa4b6bfef3c81e2a8,0x1001012110001,[.raw 2 0x1f775fd 8 0x139020704012f02]⟩,⟨2,0x64b2d1dca90c5d3c7c6c52,0x111011200011,[.raw 2 0x3575ff5 37 0x2ac3c02ac3805ee36193103f42e2229012809e2233222281e0a191e165a140ac61b012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2726.length) := [(0x3944ff8b3769e892ea9c44,4,40),(0x1ec2f904768f19af89f5a46,7,40),(0x5a20bc0b98b6e172e3e352,10,39),(0x169d22ef251cb2c3f0886828,13,35),(0x1c6f39555c91d963c062768,13,44),(0xdb0eede0d543da69fd985c6,13,49),(0x206a6e02b53d1010f0fee1c,13,55),(0x5aeeaa3a4d1ada530428cf4,14,51),(0x7dacbee92c4dcd22c5e3d8,14,60),(0x6589736fe37757ee1bdd2be,15,44),(0x159651ec52a553f3caae120,16,32),(0x1113be935589abcf2a31a970,16,35),(0x8d6b51377960198b59daf6c,16,53),(0x2ab80e16786c54a0706c4d4,19,35),(0x27a5ca1587ff17bbfd10388,20,32),(0x42d2829bd247a128929bdee,20,46),(0x94272970255bc83707313b2,20,54),(0xa7583297108be767c0b700,22,22),(0x4579308b05a4c586ed88f50,22,51),(0xba19fba20f5cab8c060d54,22,57),(0x2b2d1eb8232adb153205a6,22,58),(0x118e8d6ac114e144f5fd0fa,22,59),(0x75fca3ab56a365385df7c2c,22,60),(0x60a6a572e83e11641baa9e8,23,34),(0x599bc732395f20633442146,23,54),(0x38a2b922d2f2139e268a648,24,29),(0x15dfd7c354c6041d344f373c,24,34),(0x4b771750c62c0e9f47dd0d8,25,34),(0x3f521538fdededa009fa7a0,25,35),(0x535cbf9f0707919f9d9e6,25,40),(0x5bdc6b4cbe7d5511418c3ce,26,49),(0x11e68257fcaf4c1e93891da,27,60),(0x5b4ad7b3a0fdf82866f2a10,29,34),(0x6f064529ef6b7cb5b0ee88,29,40),(0x13c9dfc8ae41cf1da71fe96,30,49),(0x19140fac0d12938ff37177c,31,49),(0x226fd4e6cafdb82db2771a6,31,54),(0x76e885a8c811bfb736dbdf2,31,60),(0x35e88b767e099ec3b4cd442,32,44),(0x65dfb92514eedab658a1d2c,32,45),(0xf3077e0676fbb34b4e4a242,32,49),(0x3e173a5c930c96a1342d6d4,32,51),(0xdd4cc9e49b0830820fc84a4,33,34),(0x9e16d0149033bf5db17e442,34,56),(0xe43d754f8da8d2758a99ee,35,41),(0x26848bd7f22485f5cc2b8aa,35,44),(0x1b93190461271c00d4225386,35,55),(0x8d2b988f6704b00d564eba,38,44),(0x19c5464eb3a70306d36a03,38,48),(0x5ebff2b40cf7a34bd052bf,38,49),(0x65236dae5ba42dce4381ae,38,51),(0x1b2b96d8fb3f4cce2e64ca,38,60),(0xb94705853617e34baebd40,39,46),(0xf51a8928a224b0859caaef,39,53),(0x1c3e3253b4ba9c1bdf29ef,39,54),(0x8a76c261e84d3fda9db9a6,39,57),(0x5b5b53a63c077cfc74123,40,40),(0xc15ae00f8a09b304e8ad35,40,43),(0x122c85354fd56de341b773b,40,53),(0x1e33b84e8767768a3a36b5,40,55),(0xccd0c3e9187a03c8589a4f,40,56),(0x1660def7f1b5390d2632bc,40,58),(0x4efb3fab65621017414c58,41,54),(0x6c926411e0e82344f18731,42,54),(0xf0c0b21efc8f75fb4dd58fe,44,55),(0x168d1f7c6cc9515d5d2489d,45,45),(0x94ca24d4679bd7848c256b3,45,53),(0x50209b162cf189e9acccfb9,45,55),(0x6b93164f618e229d367a9d7,45,57),(0x1c4f501a8881f4827eb394a5,46,49),(0x11e5b6d1ba82342e78853747,46,60),(0x44825d1a07f301f2967f454,47,48),(0x182b691c39d8d69f3dfe1be3,48,60),(0x6c375a89688da3c84d3fe7b,49,54),(0x478faa42b4cd63983f52fc2,51,51),(0x28801036009b2101acf24,53,55),(0xa8cf6579fbf7af5156a0a12,54,59),(0x766c71c3118654c6494b1b8,55,55),(0x6c10ba50dfaa1855788f802,56,60),(0xa24597945a0efd991e47f5e,60,60)]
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
theorem conclusion : AffineWireTree.Solves t2726 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2726

namespace W113Vega13.C00.N2727
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2727
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2727.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xf65f1fee2d52bb8d5b1c8c59f2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x6eed6f9af721ba15cb751e7e64,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c02013b020a020706]⟩,⟨2,0x63ade1fc555b88153f1f6b35c2,0x110201000110,[.raw 2 0x35fdfd7 33 0x130025f3c413b193a5f38233741333731052801c822041f641804170c1601e61b]⟩,⟨2,0x55810048c49c1f8d2bdbaa9d06,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x2338c515a0931ab3020f8398a4,0x111211000011,[.raw 2 0x3575ff5 10 0x13b020a020706012c02]⟩,⟨2,0x27be2b17d1d7b6ffa6dd1857f6,0x1001010111021,[.raw 2 0x1f7757d 21 0x53c0537053605311422021a041904181411013002]⟩,⟨2,0x2464c319f51dd9ea0617f42202,0x1001010111201,[.raw 2 0x1f7757d 8 0x135020004013002]⟩,⟨2,0x2d16df9277c1c8402f82b41adc,0x1110010000112,[.raw 2 0x15f7fd7 8 0x133020138020304]⟩,⟨2,0x4ff6c5b963e5858ee450e481a,0x1001012110001,[.raw 2 0x1f775fd 8 0x139020704012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2727.length) := [(0xaa54e6df1df94c207ed4838578,7,22),(0x14db037024b8ba72ca0fc1bf5c8,10,58),(0x69db4d4dc6a05698c713147fc2c,10,60),(0x1603bc5a283aad28e8266de065c,13,35),(0x128941786ae965b8765c93e05e6,13,49),(0x683b59b53810fa78d632484af0,13,57),(0x47cd830d6ab2e198709ae38d78,15,35),(0xaae4066a8c43b057b1b858042,15,44),(0x1e0e3761e516537e5ccc0122f08,16,35),(0x3e3c7a7cc56f65d65f24a6a7be,16,53),(0x6e8a2b5dfffeef72b0ce0fff20,20,29),(0x33dfa94433dcf862a33ad805c8,20,43),(0x1884b0f2b54256d7c6f05f5a9f6,20,53),(0x18b67311f54c3246fcb031a99ce,20,58),(0x121305de49d2549c17a16ddb754,22,34),(0x179d6be80405cf14007ac4c706,22,39),(0x89262f2ec51e368f2e36132c2,22,40),(0x81a1456344667c06f4f46fc74,22,50),(0x8b73eb0e8e59eab989d1acfc70,22,51),(0x1b0cbae660944b1821b32341208,22,54),(0x67c1f03588c38d284c286aa19c,23,54),(0x9e61469b97a9566027ae6ee470,24,35),(0x607fb239146ddbed5ad1d5a4b0,24,49),(0x3c7414b43889e297fff247ebd8,24,55),(0xf4ea319dce78dd9a03ad87c674,24,60),(0x66963573f3000171d4ad19b066,25,54),(0x1ba93e05a45b4fb5dcdc376a560,29,34),(0x1626e7370df365d325f7771e62,29,40),(0xec95830bf87a83200fac079c8c,29,49),(0x164dbbd74a61b2e476c00526ad6,29,50),(0x1115fed9a8e2451c8831b7e8410,29,59),(0x68c677d0fc4e44d5393297818,32,40),(0x15d7c1d3ea7eb1f4af6b4ddd090,32,45),(0x183f4fb21653c19af393078598c,32,49),(0x84a6d05e749e111db1e732f606,32,51),(0x1a36895d7d94af738d39886b92,32,55),(0x2a870c97c36d0f1a2e41b6f8270,33,34),(0x12ee0f3faf830b85349c12ed5b2,34,43),(0xbc48f7bebd2916d6a4918e4886,34,53),(0x880b8b487030d06b0e0f43298ac,34,56),(0x12f33641161bce1839ed75762,34,58),(0x3e266319c24ec0df31ed2065dac,34,60),(0x5450b4bde9108657e97d5c70e6,35,39),(0x27422f86b29f5199a49a1775a,35,41),(0x47051b006aa97098079c99fe116,35,44),(0x3bbfd7aacb91fe5fdb2c01d958e,35,51),(0x22149b98eb37312feba3c4c767c,35,52),(0x2f101b23c3f1982ac06fdf4d1b0,35,55),(0xe03a2ab2296bfd5abd5f1e2ac4,36,54),(0x60501b107d118fedbc835631a,36,55),(0x325463bb8708b3531aae31f533,38,49),(0x1ad2213701272fd58b6f588c3,39,43),(0x1c0aa9a541c03bdb656580e6df,40,43),(0x130eb44dc67f3be228a6e7981,40,44),(0x499b2e3dc9339fba800ff03d27,40,53),(0x13d8f1e67277e0f5df8eff54ee,40,56),(0x8f777936ad08a1eb6a09ac6120,43,50),(0x1d0fed2f5e5524e426dc1b15f30,44,45),(0x3479b2e2ae179b9b756c996925b,44,55),(0x1138ca43f08027d7cbcd5ce84a0,45,53),(0xa9513fb8a344c7a4806e9c8ead,45,56),(0x308626d1df2d31b99efd320bc32,46,49),(0x1057bf21cb7710f99ecf124d88f,48,48),(0x19e117c5a32d87feb89a47d0d1c,48,50),(0x2a5999f85c22e013a321ed21bb6,48,59),(0x7e49f8eff7a8bb4dd88f837b6b,49,58),(0x2d38ab3f25554da5cd049a1da54,49,60),(0xd255451cd883801b2c89d75172,51,54),(0x17123c2d1a19610ce1eb98c782d,54,56),(0x20f7d8478148a4f010a108351dc,54,57),(0x2c5ba7d259462687a89bf3d8220,54,58),(0x58fda5fc355e1fae9ef852f1529,54,59),(0x6279b5c49019be4a89b8cbe968,55,56),(0xe9cae6c864aebc4971eb2654c8,55,58),(0x1c22dd41aeea6df7a1eca1d8e14,55,60),(0xe1ab4160b8e21074af47ef0afb,57,57),(0x3071036b9abfd5d1d7230472fd1,57,58),(0x16ea8f608698693f478e27f9c1c,57,60),(0x39d3c28f9a30d2c318c7e85891,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x472a06b3bb41f5e16f8e869e00,![3,-2,3,-4,-4,1,0,2,1,3,0,-2,-2]),(0xd453f3a05f076f675466ce90,![11,2,40,-11,-15,-19,-28,-20,-25,-14,-17,33,21]),(0x1ccc0541cb5e69bc2be74a03c,![18,13,-22,-27,16,-3,14,-7,-40,32,-11,-15,26])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2727 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2727

namespace W113Vega13.C00.N2729
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2729
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2729.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x10f09c39d6762903d4da0,0x1001010111201,[.raw 2 0x1f7757d 8 0x135020004013002]⟩,⟨2,0x294a9994d56fd11e5ff9c,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020a3905380a360f350a2e052d0a22081d02191913]⟩,⟨2,0x108f6d7b53f1b6f13f914,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x16f1ec2c6cb0f818bebc8,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x64191b08bcd2f7685484,0x1001010111200,[.raw 2 0x1f7757f 8 0x135020130020004]⟩,⟨2,0x1b78dbb252a7463553a38,0x110101000210,[.raw 2 0x35ddff7 8 0x130020135020004]⟩,⟨2,0xcff810eda053d5f6bec8,0x1001010101120,[.raw 2 0x1f7775f 23 0x132020a3905380a310a2e052d0f2c0a22081d02191913]⟩,⟨2,0x16d0604bad86ee7743314,0x110101010021,[.raw 2 0x35dddfd 23 0xa3905380a310a2e052d0f2c0a22081d02191913013202]⟩,⟨2,0x40cd92360a55a636284c,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2729.length) := [(0xc1cfc487dcf65c96da8,10,18),(0x3167de9f07672cb305fe0,10,25),(0x848718d063c67e57fa06,10,40),(0x290372342d068098019f4,13,35),(0xf9a06b1e0d1cf245f02,13,44),(0x36946a13263861a44e9b0,13,49),(0x39a39fe8fd73a1c2e5b10,13,55),(0xb222c7ec4cd72626a9db8,14,35),(0x1d95e521ee5f4d12abc8,14,40),(0xb9a539ceec121df5794,14,42),(0x95555eb90ddc9dd70598,14,48),(0x226044bc49941bf4362ec,14,51),(0x2560b95a7731b45752f14,16,35),(0xc5017efe80d3c9bccf98,16,53),(0x6380599327f0674de8790,18,35),(0x84a28e97f37984d5d3bc,18,56),(0x14bcc77c1edee1496170,20,54),(0x177b5af83152fd2bf7ce,21,40),(0xf0ceef33482479347bf0,22,25),(0x15b69a478b7ecc3a643ac,22,35),(0x1548e0f6e2fb6f46a1bd4,22,43),(0xe9ff29f2311aa5e82d5c,22,46),(0x318ec86bbca37910c8734,22,50),(0x15d425ed81369d0ab5ad4,22,51),(0x25373e44f2c24d7b11898,22,56),(0xf7260d874899cab16fac,23,35),(0x14b669e1562f21b193e,23,40),(0x1cda76c31404c7d44622c,23,56),(0x367074a76fdaeb986338,24,24),(0x608c6def9816ab606d0d8,24,34),(0x3038d0b2dc9948f7a8b4,24,40),(0x5481e7eb303d70df1c40,25,29),(0x36ab55d229e24ee5384c4,25,35),(0x14ab52311fa3b0b80cbc4,25,45),(0x1445e19cefe9039f05574,25,49),(0x219dba21fd105cb484f94,25,55),(0x3ada474aa09c4e24d90c0,25,57),(0x11640b0ee2f9d8861ca0,27,34),(0xafd883b167e1c5b2f2330,28,34),(0x59ad68cfd48c5a96d79d8,28,36),(0x4166d92808f2b09d6e52,29,40),(0x1040d9499449a3ed734f0,29,43),(0xa65298d4cada22cb73ec,29,52),(0x14439136f489673a9dfc8,29,57),(0x50edc7bcd018ffa75e120,32,36),(0x6b748b3eb3fb0eff7df84,32,44),(0x3d07b3286a439b4cc5c78,32,45),(0x4aeb1910d4fb180d15d88,32,49),(0x193e8e21cb4f194180990,32,50),(0xc1f8587fd7ba867709c4,32,51),(0x1dad9cdc973d757e3674c,32,52),(0x18e7286528a8765bed12c,32,56),(0x2817e2a1d1a1676dc5538,33,34),(0x2764ac8cbe88ae9e4742,33,40),(0x1810f22a9777f70626cb70,34,53),(0x64517259ee58b80d4499c,34,57),(0xab50674439a645931404,35,39),(0xe9dc5e22438937efc05e,35,55),(0x6ffedf8fa1a21d77fd474,35,56),(0x26bee8f2081434165bd7,38,44),(0x3de4bd219bacebf64e1c,38,48),(0x325f9fa648e0535a1f8c,38,49),(0x14f77fcb5a2b82a5b31a,38,52),(0x71584b6fe158216b4d76,39,48),(0x4acc11a4752947635a26,39,54),(0x59462a369482c406906,40,47),(0x9c3f7bac5eddf667979c,40,53),(0x6ce7f4dc4d88c6254d3e,40,54),(0x33ba21c6adb1b3b95387,40,57),(0x5fdf74b6926f8b3062c,41,57),(0xaa4512448342b69da0e,42,48),(0xa93d5804986fedda550,42,53),(0xf5958ed11eabb2cac0a20,44,46),(0x1c633cf38bf972e6cc257,44,51),(0x5b28c557caa9776506fbc,44,53),(0xbe449c24317aa99afc1c6,44,55),(0x8656204a75c8e83010dad,44,56),(0x3257b6a2fa52d7658b052,45,45),(0x312f3a14ee6a985a1769c,45,54),(0x13f1f6ad7c23edc37b639e,46,49),(0x34fdffb1cfc43916db854,46,51),(0x48d1c7f208c164fb225ca,49,54),(0x3628761ee148ca2450ea4,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2729 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2729

namespace W113Vega13.C00.N2730
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2730
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2730.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x5d79e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,30808,0x1001010111201,[.raw 2 0x1f7757d 8 0x135020004013002]⟩,⟨2,0x5353d,0x110101000210,[.raw 2 0x35ddff7 8 0x130020135020004]⟩,⟨2,0x27808,0x1001010111200,[.raw 2 0x1f7757f 8 0x135020130020004]⟩,⟨2,83206,0x110011000211,[.raw 2 0x35f5ff5 19 0x12e0205390534052c0220021d041802160f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2730.length) := [(23254,0,0),(45254,0,1),(46000,0,2),(45682,0,3),(44985,0,4),(45707,0,5),(45835,0,6),(46569,0,7),(45826,0,8),(44054,0,9),(45651,0,10),(45016,0,11),(45140,0,12),(0x1324b0,0,34),(0x295f4d,0,56),(22607,1,1),(45570,1,2),(45618,1,3),(45733,1,4),(45676,1,5),(45470,1,6),(45439,1,7),(45941,1,8),(45803,1,9),(45795,1,10),(45382,1,11),(44922,1,12),(22559,2,2),(45442,2,3),(45277,2,4),(45422,2,5),(45784,2,6),(45366,2,7),(45132,2,8),(44870,2,9),(45066,2,10),(45711,2,11),(46113,2,12),(22715,3,3),(45267,3,4),(45423,3,5),(45813,3,6),(45666,3,7),(45201,3,8),(44997,3,9),(45352,3,10),(45483,3,11),(45859,3,12),(0x1185b3,3,43),(22643,4,4),(45312,4,5),(46248,4,6),(45362,4,7),(44912,4,8),(45430,4,9),(45420,4,10),(45623,4,11),(46085,4,12),(0x22cee,4,40),(22700,5,5),(45550,5,6),(45508,5,7),(45173,5,8),(45187,5,9),(45239,5,10),(45564,5,11),(45907,5,12),(21819,6,6),(45113,6,7),(46242,6,8),(46472,6,9),(45574,6,10),(45459,6,11),(44556,6,12),(90823,6,56),(22889,7,7),(45430,7,8),(44772,7,9),(45145,7,10),(45502,7,11),(45829,7,12),(0x140443,7,57),(22268,8,8),(44596,8,9),(44895,8,10),(45787,8,11),(46719,8,12),(23207,9,9),(45397,9,10),(45969,9,11),(46441,9,12),(22525,10,10),(45831,10,11),(46304,10,12),(0x590d0,10,25),(0x92f09,10,36),(0x2a0d1,10,40),(0x18721f,10,43),(0x2b7d6,10,51),(0x25f3e,10,52),(0xad699,10,56),(0x3c6650,10,57),(22691,11,11),(45021,11,12),(21961,12,12),(0x33826,13,35),(11364,13,40),(20056,13,49),(0x75c10,22,34),(0x52723,22,46),(0x25551,22,51),(0x4210a,23,34),(16979,23,40),(508,24,28),(2097,24,40),(66492,24,43),(0x1fa35,25,29),(0x159310,25,35),(26074,25,49),(0x40133,25,57),(0x16077b,28,34),(0x1cc7b,28,36),(0x6b87f,29,35),(17904,29,40),(0xe54c0,29,44),(15913,29,49),(29658,29,57),(0x1044e1,32,36),(7028,32,40),(0x48a9e,32,45),(0x91eeb,32,57),(6557,33,40),(0x24dedf,34,46),(0x60f5aa,34,53),(0x43d94,34,54),(0x45e7d7,35,36),(0xbf796,35,44),(0x212076,35,48),(0x4a2ef,35,49),(0x2805c4,35,52),(0x1ee574,35,56),(0x81f9e,37,54),(87086,40,46),(62478,40,47),(33066,40,48),(21729,40,53),(0xa6316,43,44),(0x7d8c5,43,49),(0x682c6,44,44),(0x5dbab,44,45),(0x77d5e,44,55),(0x175edb,44,56),(0x6b246,45,49),(0x79bfe,45,55),(0xb6380,45,56),(0x92bd9,45,57),(29549,46,46),(0x245cf1,46,48),(0x1ef910,46,49),(0xa0e04,46,56),(0x1412c3,46,57),(0xeb69c,48,48),(0x8d228,48,54),(0xb8ff2,49,54),(0x5084e,51,54),(0x4daf9,52,54),(71455,52,56),(0x26d1e,53,55),(0x1188b3,53,56),(0x4214f,53,57),(0x258a1,54,54),(0xf2ae9,54,57),(0x5a708,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2365,![4,-14,9,-20,-40,9,-5,3,10,17,-12,16,1]),(232,![1,11,-17,-10,-16,-9,32,-5,-31,-21,-16,11,40]),(1041,![40,-5,9,8,-10,5,-5,23,8,-40,-4,-9,-4]),(1432,![25,8,-12,4,12,-6,-40,-19,-6,9,-20,12,14])]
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
theorem conclusion : AffineWireTree.Solves t2730 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2730

namespace W113Vega13.C00.N2732
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2732
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2732.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x86a77af95986e9c2088,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x2cb60c92b6914e393c0,0x110101012001,[.raw 2 0x35dddfd 6 0x13802013202]⟩,⟨2,0x4c4e624eec06ef4370c,0x110101000210,[.raw 2 0x35ddff7 8 0x130020135020004]⟩,⟨2,0x25cef492e91a65300a8,0x1001010102110,[.raw 2 0x1f777d7 6 0x13202013802]⟩,⟨2,0xa8c2b509d1f0396c44,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0xa2dfd6c72984e1c8b4,0x1001010111201,[.raw 2 0x1f7757d 8 0x135020004013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2732.length) := [(0xc60bfbd76ec43c15d0,0,40),(0x2cb31e76f5daae2f992,7,45),(0x3457f880a5d4df888dda,10,50),(0x146917890516a0c1d14c,13,36),(0xb9ab34df9ce6b613bce,13,44),(0x11060f49ccea5add2670,13,49),(0x4db3cf1a2f394d763f4,14,34),(0x5225f8c97a2353662,14,40),(0x8d6d4a1b2eeb8242e4e,14,51),(0x156853b53ba18403722,15,44),(0x3f8bb2e692c7bf688ca,15,45),(0x6ea07add5d24785f788,15,50),(0x40739d66d2aea7ef944,16,35),(0x7948b1011299d15a02c,16,53),(0x565f523602c2ed13fec,18,34),(0xd845e3d23de4402745c,18,35),(0xa8febac241ec01637a,18,51),(0x362de5753f5fc23ec4a,20,43),(0x4ab02f0831e3e951e10,22,34),(0x50281d4439b1850204,22,35),(0x3d70da6897bccaa72f0,22,51),(0x68408002dec26e707c0,23,34),(0x1339dc475d37f2c6dbb0,24,34),(0x9dea0d1095b5a6b666,26,43),(0x598268273bf6b9902e8,27,34),(0x156853b53ba18403722,28,51),(0xc65b804ccd3f8023de4,29,35),(0xfc678e85d4a69a5178,29,40),(0x46b80d89a9229fc17cc,29,43),(0x15319b6c171c45ae968,29,49),(0x57f19b5c561ec5e16f6,29,50),(0x1309d3b9897d42a5256,29,52),(0x2716be6216160d6e608,29,55),(0x5c9bec2b46da1342e8e,31,43),(0x4873973a3b3fc3a20dc,32,35),(0x197cd977a538d05a312,32,49),(0xc85e91a8d93ebbbb1e,33,43),(0x3b1a058890e66783b50,34,50),(0x181e99a1d795cfc9493e,34,54),(0x1fe301e3c29aea207f8,35,40),(0x22d3b2e4dfb0c55a26,35,42),(0xf9c9aec8fe7e8606dee,35,44),(0x1cd12f7ef47cae3946d8,35,48),(0x263ad2a46d35769151a4,35,49),(0x3fa106faad155176f64c,35,51),(0x126934f48633daffa670,36,43),(0x301ed69474a1d97d9b60,36,53),(0x28fd3d901310c682be86,36,56),(0x2b5440517db08fdc8b,37,55),(0x3c109df87661b03f12,38,51),(0x37483b206273ed6655,39,48),(0x10595bd033fe574c3bc,39,54),(0xcd88acd54f0fed6d5,39,55),(0xcb7d033eb3d316bffe,40,46),(0x460b6d903152cda4a8,40,51),(0xfc28d6ef683496f252,40,52),(0x33e1d885768579db275,40,53),(0x160eb4ecaad030e998d,40,55),(0x1489b5082d1184a7f58,40,56),(0x82cf5e42656c9a4d99,41,43),(0xf546b4c903638c3ec,42,54),(0x44c8b9c422933ce3bf,42,55),(0x1424056ab5d2bdac8a8,43,43),(0x23bb6ab40cec99b73f2d,43,44),(0x688b0a0c55eb2cab37,43,49),(0x236c6fae3ab599af8c0,43,55),(0xbdfb67b2964d5e6b65a,44,53),(0x1dd00517cfe8da7145ab,44,56),(0x15a0106dad52ebd78452,45,45),(0xb037fe81da32c0dd7c1,45,51),(0x19bf680063be347a5f75,45,53),(0xdd7cbd5c2922511627c,45,56),(0x2d669008e02c51d4dd4,48,48),(0x1405166c84489a0cd15b,48,49),(0x1d7343c5b00d139f9b00,48,50),(0x286fc45401ea370f02fc,48,52),(0x1d4f0f3d1ad2bf3c2d7c,48,55),(0x678f3ff4efd708b60d5,49,54),(0x25cc9b48f4b5f7f1545f,49,55),(0x27363e9bc8b3a7b39cf4,49,56),(0x1fa3c55d64eab0a93b62,50,54),(0x94078ace58ee3664dd,51,52),(0x14696b5fda46fbc55917,51,56),(0x100de6ba1404f9a5ba1,52,52),(0x1da629f87fd93a80065a,52,54),(0x86ad412e8f4d47fa330,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2732 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2732

namespace W113Vega13.C00.N2733
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2733
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2733.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1990cca4e6e503fe845e6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xfae54c15a41c23129500,0x1000100211100,[.raw 2 0x1fdfd5f 40 0x12c0201e13801fa3706b936323101af2e01fa2b122a0829092807e82303f42201aa1d641909e21b]⟩,⟨2,0x15519297e70bbb3184074,0x100100211100,[.raw 2 0x37dfd5f 34 0x12b0201af3801af374b3302933101af2d01290e281e1d46196e165015280d058a19]⟩,⟨2,0x49dac81f486f86e8aea,0x110101011021,[.raw 2 0x35ddd7d 8 0x131020404013802]⟩,⟨2,0x1d2889557dffec2d48d44,0x110101000210,[.raw 2 0x35ddff7 8 0x130020135020004]⟩,⟨2,0x6d69ca51e9d5f364c5c0,0x1001010111201,[.raw 2 0x1f7757d 8 0x135020004013002]⟩,⟨2,0xf51f16bbe4d8fe0e2a92,0x1001010200110,[.raw 2 0x1f77fd7 31 0x13802143705331e31142c142b0328462314221421061d041c06190a005a1b]⟩,⟨2,0xec094c54a1f6e46a0dec,0x1001010100120,[.raw 2 0x1f777df 8 0x138020131020404]⟩,⟨2,0x5a50a6186bc97be1a0e,0x111011200011,[.raw 2 0x3575ff5 40 0x1e13801fa3706b936323101af2e01fa2b122a0829092807e82303f42201aa1d641909e21b012c02]⟩,⟨2,0x3e973ba94723344d612a,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0xf38f164231f59ad3e30,0x1011011200011,[.raw 2 0x1d75ff5 34 0x1af3801af374b3302933101af2d01290e281e1d46196e165015280d058a19012b02]⟩,⟨2,0xc7eeefc2c4425ea0430c,0x110101211001,[.raw 2 0x35ddd7d 31 0x143705331e31142c142b0328462314221421061d041c06190a005a1b013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2733.length) := [(0x1eb23e94ee8f9ed612b14,7,29),(0x2a68d7a494fac0e357164,10,25),(0xa0451611812d3de79e08,13,13),(0xce5cb2b6f562b71bbc38,13,25),(0x14406f75873b4907105d0,13,36),(0x6786ef609c4e523eb9b18,13,44),(0x69ec67faa7a5f3e0a938c,13,49),(0x18e5aea0b97926d68c6f4,13,54),(0x32da36b2a32fe3f388fe0,14,35),(0x1d609900212a3da96f48,14,40),(0xd05abae4268b73354acc,14,51),(0xfb0df63ebe151833c730,15,43),(0x173b49cfdcf151100eb28,15,44),(0x7e2ac3cdad587f8152602,16,53),(0x254bc8a3a6886a429aa48,16,54),(0x2708e01c9a5e90d42a7bc,18,51),(0x71167b241b753d399bd6,19,54),(0x13b0e9b7189de02ac190,20,25),(0x1323a5f320179eb999de,20,54),(0x10949a396fda5dc1ae2c2,21,49),(0x67cf2b7a2ef3b6f10f94,22,22),(0x1e947aeef85cc40566a7c,22,34),(0x585636c05a6fb13b1854,22,35),(0xe7ad0175bb716135f008,22,49),(0x2ef50675f44b375f93e24,23,34),(0x3b3534d1c5e586344a74,24,24),(0x763606411d98ca74b250,24,25),(0x834a36d8b187235dd84,24,29),(0x581ede65e63ead97f5c10,24,34),(0x40d15c797625ce406c7fe,24,54),(0x2409ef6f7adc58759cac,25,29),(0x8f488595907624c3528,26,34),(0x57f9f3ffba19b56aed42,27,43),(0x2b9cbf517972f397c7060,27,49),(0x308300240d590d8f4f12,27,56),(0x26f567232d50f8b33410,28,40),(0x26c2853b49cae42c6e59a,28,51),(0xf949d25ef9ffe6d982e4,28,56),(0x4b3428784b7cbd09fa36,29,40),(0xe37fedc876176e96f044,29,43),(0x169ee1e11e1fb8520bdc2,29,54),(0x16781b905070b943ca420,29,56),(0x219fd5d81d029e7a6705a,31,49),(0x7a6257ec9cbb0fef0398,32,36),(0xee1c58185c601882908,32,40),(0x2d32fd78b6dabb7fbd770,32,44),(0x8c1522fb280020e7e0aca,32,49),(0xa88187dc7a47f6e6d240,32,51),(0xc734ba92ad1a926d4f72,32,56),(0x30c0248fd23ecb50ee22,33,40),(0x9f53f8cb5461f584ba8,33,49),(0x1d9ad9b98be9fff9ab8,33,51),(0xbfb36d353f5b186008f6,33,56),(0x1bfb4777079abb456d15,38,43),(0x24718eaec6f3cbc499f7,38,45),(0x1cd69203fa3ad3498c07,38,49),(0x3a2f7a7d0f38a9a0bf02,39,46),(0x5a5c976118b9e4e116f1,39,48),(0x11d2f02af7815fbc4cab,39,54),(0x246833f92b1c3f472fc,40,40),(0x1c6480d74441a0b89d5,40,46),(0x36ffc60747a76a927fe,40,51),(0x1ffde055d3b5f161c226,40,52),(0xb6d4d882790f2f1caddd,40,53),(0x436e9249848b3a1690ae,40,55),(0x127a5785295ae95c9f50,41,43),(0x3a6de6ec609c0cb3d420,41,53),(0x1309cbdda7cc3fd53490,41,54),(0x3ebf99f02f9313b85115,42,55),(0x632a6369c7a38ea695ef7,43,43),(0x6ed9b44e599d5dafd9324,43,52),(0x6aab8c7bf4c3bed1735c,44,55),(0x3eb3c51add30b6d9850a0,45,45),(0x21ba4bac31a98b8e4caea,46,48),(0x42d610bafa59c5658a99a,46,51),(0x16d0fdeba00734f9ca9b2,48,52),(0x4b825572e525aca05416c,51,51),(0x422ca962a1852b891f337,52,54),(0x20a8a055f548e71b8be2a,52,55),(0x3c77c0a31d33e9493d9b4,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2733 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2733

namespace W113Vega13.C00.N2736
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2736
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2736.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1c84a30ac0c08,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201350209020706]⟩,⟨2,0xba1b19f4f2628,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1eb27ddaa813c,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x1d302b128f644,0x110101010021,[.raw 2 0x35dddfd 21 0x5370a35052b0a240221041d0219020d1411013202]⟩,⟨2,0x18973a1d17fb4,0x1000210111100,[.raw 2 0x1ff755f 10 0x12c0207040135020904]⟩,⟨2,0x4c3f3c8174650,0x110101000120,[.raw 2 0x35ddfdf 8 0x130020136022204]⟩,⟨2,0x73f30783c9a08,0x1001010101120,[.raw 2 0x1f7775f 21 0x1320205370a35052b0a240221041d0219020d1411]⟩,⟨2,0x236e1ce62f14,0x1001010111021,[.raw 2 0x1f7757d 8 0x136022204013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2736.length) := [(0x1845d2802c5f0,3,25),(0xee4a15772254,3,39),(0x40bba344645a8,3,40),(0x7b0607b97309b4,3,44),(0x188c4db9ed2474,3,45),(0x68d8462ad92d24,3,50),(0x559981cb090484,3,51),(0x25eef618ca80,7,22),(0x91e3667052e80,7,24),(0x155a803e589c0,7,28),(0x880df895c5fc0,9,24),(0x75438a540eb2c,9,40),(0x4deef45391d2a8,9,50),(0xb43a0b6ba1dbb8,9,53),(0x536c80ec80188,13,43),(0xfa5daf4859ca4,13,44),(0xaa3a3e738f354,13,45),(0x494ec2dd5b8b4,13,52),(0xb9e92d03a20fc,13,55),(0x921f58e55f128,14,35),(0x6c67486a54afc,14,46),(0x4f7b9105abe6c,14,48),(0x52f1029261cdc,14,53),(0xec4cd3a58efa,17,43),(0x11031391fc05e0,18,35),(0x1d956f432110f0,22,35),(0x23782b3e5c94,22,38),(0x16d9d8ed41feb8,22,46),(0x7ce7d0e7b48a8,22,50),(0x4da298706f420,24,24),(0x8239cb647fbc0,24,27),(0x6dd5a74e7e520,24,28),(0xae72914e45fc8,24,34),(0x1a02add9f71338,24,35),(0x330fb31a76d4,24,39),(0x3e1e7836a418,24,40),(0x5cfa1d6f1ef62,24,43),(0x16411468f9bef0,24,48),(0x18cff38b88d850,24,53),(0x9e7be13317de8,25,43),(0x875d23765e5a0,25,55),(0x3c5f65cbeea8,28,40),(0x844ce14daad98,28,50),(0x689a052f5f9d8,28,53),(0x1b7b93575114,29,40),(0x1dc25ab7f3dd28,29,53),(0x283cb65c4e8b4,29,55),(0x90f5af677f5b0,31,46),(0xac47822ad110,32,40),(0x91404bebf4e08,32,43),(0xbe5d27ceceed4,32,50),(0x22b4cad882e414,32,53),(0x4aad9492bb548,33,43),(0x28b6e68a67354,35,39),(0x12e8bb13093d4,35,42),(0x1c8dedf7b4c050,35,50),(0xcd3f66b5a2214,35,51),(0x381c3769a6891c,35,52),(0x7ea24e5e2a26,38,50),(0xed1a7395ac6a,38,53),(0x1513f106c2fd6,39,46),(0x3159eba40d2e4,40,46),(0x173b3554149e8,40,54),(0x1177cd9d0337e,40,55),(0x67f6ac9b361c2,43,43),(0x160511708e64fc,43,44),(0x15f25d590a479,43,45),(0x11c64f32821555,43,46),(0x9261e76b17623,43,52),(0x5a7fd5b8552b3,43,54),(0x1f86de79765e14,43,55),(0x13ed9736e9d08,44,46),(0xf9182462099dc,44,47),(0x32675d4d5cfa32,44,55),(0xe0156ba94d34,45,45),(0x90e44a61998ba,45,54),(0x18b06f3b1d7d24,46,49),(0x272ea46542bd64,46,50),(0x519ab83955b4c2,46,53),(0x50ea36e2fa0c4,50,50),(0x7c8c123104cee,51,51),(0x11b71b34d332dc,51,52),(0x793f8628b1d52,54,54),(0xd929527f3a0be,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2736 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2736

namespace W113Vega13.C00.N2737
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2737
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2737.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3d9be09af5a9f71aedc,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201350209020706]⟩,⟨2,0x3f044aa0e99aab55664,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x3098f5c1c0d40b67cd4,0x110101010021,[.raw 2 0x35dddfd 8 0x135020404013202]⟩,⟨2,0x44511fa14c499107648,0x1000210111100,[.raw 2 0x1ff755f 10 0x12c0207040135020904]⟩,⟨2,0x171dd5d81799a99def8,0x110101000120,[.raw 2 0x35ddfdf 8 0x130020136022204]⟩,⟨2,0x43911f7781581b0f18,0x1001010111021,[.raw 2 0x1f7757d 8 0x136022204013002]⟩,⟨2,0xc4fdb0f0c366addc8c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x2281571dea94c7f193c,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x208a4140e4530201ee4,0x1001010101120,[.raw 2 0x1f7775f 8 0x132020135020404]⟩,⟨2,0x357aaa0649064c5a7c,0x1001011011021,[.raw 2 0x1f75d7d 8 0x136020130022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2737.length) := [(0x34a78537d466178ea4,3,15),(0x66b1fddfc1d49a0c57c,3,16),(0x4872d7926e31595f154,3,18),(0x1221dc990134d5b4b34c,3,19),(0x42e6d667c83afde3d88,3,21),(0x147f2b61d1f08a76940,3,23),(0x29cf31093240d63fa58,3,40),(0x5f5fd1a2c86eac2c8,3,42),(0xf541a67f831610a9f4,4,40),(0x2f1fc8557382a0a98,9,39),(0x12f3249e7d908adf80d4,9,48),(0x2c34c2449fe0acbb19b4,9,53),(0x236edfa06f18eee8a84,10,40),(0xbab4f01151f96402be,10,43),(0x8707ffee4aa6cff6070,10,52),(0x591dd720f365109fc4,13,13),(0xbe1dfad66513e0aee14,13,35),(0xd074d6eb44afb51b984,13,44),(0x1b04289681741fbc1f4,13,54),(0x164588d022f7394c3a30,14,35),(0x2de3a034e6684379176,14,49),(0x202b4a3734a5a54b806,14,53),(0xcb01ab625ff34bfc548,15,44),(0x5aeeecf5324bb2c8f8,16,32),(0x720d274841bdfa837f0,16,35),(0xef1da4b668cd2ef0448,18,35),(0x9f3fac58de2227c6078,19,35),(0x1156fcca50085da738e,20,43),(0x9a780666e75375b93a4,22,35),(0xf31dea18866949d25f8,22,46),(0x4b25e045bf96649a71c,22,47),(0xfd0ee752966304ba88,22,49),(0x810617727ad46f88728,22,50),(0x1481a5c46455a6536dc,22,55),(0x79c4ab6a18c903fd564,23,35),(0xbc0fe4cc12557488,23,43),(0x6224db153f92908b0b8,24,35),(0x7e092b51682bd2b28e,24,39),(0x100b4ab237914088b72,24,40),(0x1f382d336394ea26f30,24,43),(0x3e1fc1baa1fdd455692,24,49),(0xef96b6d91192483442e,24,53),(0x4498c39cdb47470de88,24,55),(0xa25f964f60e937168,25,35),(0x3a843c277cde2e81d2,25,43),(0x26a561d58bbda43b9c,26,35),(0xcbc67fdace6e08e290,29,40),(0x48b019e892a03606824,29,43),(0x723a300da82119bf1cc,29,45),(0x1398fd060cfb5724c354,29,53),(0xa7fa9aba23a8558b010,29,55),(0x41739e0b3e20b4a13f8,31,46),(0x1103c63059c30536678,32,45),(0x8e6da155011c25aab6,32,47),(0x722f074f1b385ceee4c,32,49),(0xa40c026c40ba38a26aa,32,50),(0x1575a31bb8778f645678,32,53),(0x24d8762f66e2d3efc9e,33,43),(0xe08432cf2062734332,35,39),(0x1e2ef0a290ec4bfd5e0,35,40),(0x103a80e91fb45822af70,35,44),(0x8a7cb8fbade5476126,38,44),(0x4356336bbd1d5f2a36,38,54),(0x13620cdca0093156cbe,39,46),(0x1bab92e0053ec07fe7,40,43),(0x27ccd8d572ad79c0af8,40,46),(0x3329d6e3dc2ebc7fb3c,43,44),(0x4d5602038ca9c09a22d,43,54),(0xbaa9ab4fbe70b91df4,44,44),(0x4728d3780e67715c970,44,45),(0x3a0346d6c79776c32a,44,50),(0x7b3cb7bf7913157db2e,44,51),(0xab01f7a08400632a846,46,51),(0x225ee05cf243edda4558,46,53),(0x19744ebc2f4268274ddc,46,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x33c4fb9d750bc398898,![1,1,-3,0,4,0,-1,0,0,-2,1,-1,0]),(0x1e7aa844bfef6546e5c,![0,0,0,0,0,1,0,2,1,1,0,-2,-4]),(0x3cc6fb0824e15434a24,![0,0,1,-1,-2,1,-1,1,1,4,1,-1,-3]),(0x18f09ef218f1bff9a88,![4,4,-4,3,-2,-3,1,2,-3,4,0,-2,3])]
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
theorem conclusion : AffineWireTree.Solves t2737 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2737

namespace W113Vega13.C00.N2740
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2740
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2740.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x10e599a79f6,0x1001010101120,[.raw 2 0x1f7775f 8 0x132020135020404]⟩,⟨2,0x2e43e49b90,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x76f5d0d592,0x1001210110100,[.raw 2 0x1f775df 23 0xa3805360220061d021a04190a18020f040e1913013102]⟩,⟨2,0x8c11705b1e,0x1000210110100,[.raw 2 0x1ff75df 10 0x1380204040131020904]⟩,⟨2,0xbadfc197de,0x1000210101100,[.raw 2 0x1ff775f 24 0x138020304012a01290128012701261421461d141a01af11]⟩,⟨2,0x1338fa41424,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x3ee8bc7cb8,0x1001200111100,[.raw 2 0x1f7f55f 10 0x12c0209040135020704]⟩,⟨2,0x4c8aa22778,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0xd9f559be90,0x110101010021,[.raw 2 0x35dddfd 8 0x135020404013202]⟩,⟨2,0x42e8047ed4,0x111201010011,[.raw 2 0x357ddf5 24 0x12a01290128012701261421461d141a01af110138020304]⟩,⟨2,0xb44bce659e,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2740.length) := [(0xef4d3a6af3c,2,49),(0x7556dcc4150,3,22),(0xdc7bc89670,3,26),(0x8a4d3487c88,3,33),(0xc22c97b82,3,38),(0x5451a7d244,3,40),(0x92a304d7f2,9,39),(0x39934e1af02,9,54),(0xfbb264df30,13,13),(0x6814c99c68,13,24),(0xed3f7b48f0,13,35),(0x15cc3f806e,13,38),(0x4c0a10a84,13,40),(0x8c78c425c78,13,44),(0xf414f8c146,13,46),(0x99c281d9d4,13,52),(0x2dd13a382b4,13,55),(0x56da1d0b754,14,35),(0xd9fdd684e,14,43),(0x36c4937d26,14,45),(0x1018617e840,14,46),(0x15d3fcd2970,14,47),(0x1b3ecfb936,14,49),(0xb6f486ed4e,14,50),(0x2924b614d8,14,51),(0xc76c74c762,14,56),(0x38a7b1172a,16,46),(0x5cf40170600,17,35),(0x14b31487c4,19,35),(0x49b050ba118,22,35),(0x6089b9f48,22,40),(0x96d7328e08,22,50),(0x44f2df616fe,22,56),(0x86af25248,24,39),(0x3d36e81e3a,24,40),(0x96d7328e08,24,43),(0x96d7328e08,24,45),(0x148ce8f71be,24,50),(0x1c179332a48,24,53),(0x514adb1915a,24,56),(0x48674b7760,25,29),(0x6d5b92ac5c,25,46),(0x662ca8aaf10,26,35),(0x2eb4f4bcc,26,43),(0x2eb4f4bcc,26,45),(0x1501bb2c458,28,29),(0x1c06bd54b5c,29,29),(0xb5023caa70,29,43),(0xd51b57d50a,31,46),(0x2eb4f4bcc,32,43),(0x1173742b3ba,32,44),(0x2eb4f4bcc,32,45),(0x50584b4128c,32,49),(0x4cc98e3d938,32,56),(0x5ba12aba154,33,35),(0xe8dcb13b2,33,46),(0x22c68f09a60,33,56),(0xa7055563d0,35,39),(0xfb56fd3614,35,40),(0x22896b2e94,35,41),(0x26beff6a92,38,44),(0x4d9a7b2761,40,46),(0x3baa69cb4e,42,46),(0xc8a787ee393,43,44),(0x3d0910119df,44,44),(0x2b10d8a2d87,44,47),(0x83c1b3f4fd,46,51),(0x4df0025896d,46,53),(0x2d2f828977c,46,55)]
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
theorem conclusion : AffineWireTree.Solves t2740 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2740

namespace W113Vega13.C00.N2741
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2741
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2741.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xc1ad0552a04ad1f2e,0x1000210111100,[.raw 2 0x1ff755f 10 0x12c0207040135020904]⟩,⟨2,0x1047921b949097b56a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1038b68c97121b3b78,0x110011000211,[.raw 2 0x35f5ff5 27 0x12e022338193714360534052f142d142c041d1c180214060e4617]⟩,⟨2,0x3c87e6975bb8323b8,0x1001210110100,[.raw 2 0x1f775df 37 0x1e136323401af33323001af2e7d2c032a02290526781d018c19038618141505ee1b013102]⟩,⟨2,0x7c3af55766d42b50,0x1001200111100,[.raw 2 0x1f7f55f 29 0x2338193714360534052f142d142c041d1c180214060e46170135020704]⟩,⟨2,0x98a172eb6d83e39e6,0x110100201100,[.raw 2 0x35dff5f 24 0x136020304012a01290128012701261421141a461901af11]⟩,⟨2,0xd85be96825982a78e,0x110101010021,[.raw 2 0x35dddfd 8 0x135020404013202]⟩,⟨2,0x12682e3956bce644a,0x110100200100,[.raw 2 0x35dffdf 17 0x13602192d01280a1f0a1a02190a031e0d]⟩,⟨2,0x70dd40df130565e90,0x1001010101120,[.raw 2 0x1f7775f 8 0x132020135020404]⟩,⟨2,0x842710f483c6ef836,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af110136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2741.length) := [(0x30151af2441d493c94,3,15),(0x4014c033bbdd33db0,3,21),(0x203d8c63fc4177442c,3,22),(0xa0e5065c9fd750874,3,26),(0x11fcc8762207b603f2,7,55),(0x505e8a68b2bf1cc0,9,39),(0x483b29131e5cd09f0,10,40),(0x56d9089dcaaf8cbbf8,13,44),(0xf766c2310c4fbfd8a,13,52),(0x11753a243b88df640e,13,54),(0x14173777915df368a8,13,55),(0xb8947ac71bdf25910,13,56),(0x4b59214799a4e0676c,14,35),(0x1999929735f605662c,14,46),(0x12e2c2d2ff63267508,14,50),(0x35fa8197119059ca,14,54),(0xac6c094fd15f2fa0,16,24),(0x574d294c03497faba,16,56),(0x7ce8afbe83b773168,17,45),(0x178d0658746ce5359c,18,35),(0x78a2decf5abeb7a74,18,56),(0x1029369b98a65672b0,21,46),(0xee4784db77cc0ac3c,21,49),(0x90c789e74bc2db7e,21,50),(0x83d440a2359db9d58,22,35),(0x1e334f6887c2e482,22,40),(0x1862c437ee2b0b5596,22,50),(0xa14d7ec48f2b6376c,23,25),(0x11bd0811767f8d709c,23,46),(0x9ebc8d6cbd4f5aa30,24,24),(0x3cff5b1529420281c,24,30),(0x13817285d9cc86de8,24,39),(0x3001a5de5ac25fe3c,24,40),(0x30f0535e1d2c074f60,24,53),(0x24726f004c1b4ab268,24,54),(0xad56be27408b5545c,25,25),(0x238f7ec90f9b149d4,25,31),(0xe48b646371f885186,25,49),(0x2239c82233239adf84,27,53),(0x285f3f011ace80952,27,54),(0x69fa7deccf8444284,29,29),(0x6f516aea0a82a56fc,29,43),(0x1ee5465cadfd82b70,29,45),(0x70c477807b6742198,29,53),(0x65c7ce981bb4be51e,29,54),(0x11dd94559de94da7aa,30,55),(0x562384bd4898b0530,32,45),(0x1d87c02f6ac614ec16,32,49),(0x1374a4913e6da08a98,32,53),(0x924d1c23484eaaaea,33,45),(0x17aae71745fa049f38,35,55),(0x2ca051a6151c2c7d6,38,50),(0x16049dd45df59a357,38,51),(0xe986222873921bb,38,52),(0x1886bbe16b3eaa4f6,38,54),(0x1a8989e0a4c993433,39,46),(0x3608d854866b44e3d,39,54),(0x45194352e511fdead,39,56),(0x26fbae1d0460aacd8,40,44),(0x1a6be478ec61669ea,40,46),(0x1cfaeb764dce7d1a8,40,51),(0x1e5e17fdf4138720f,40,54),(0x1d883c718275820a,40,55),(0x48a88e91580237c48,40,56),(0x6aa6f0f4c7b5ddb3bd,43,44),(0x13845b75c494a9fb84,43,54),(0x243294edd677f49963,43,55),(0x38c7b7187671fc1d24,43,56),(0x5d66e8064fd5456d89,44,44),(0x67284773e7eeecc4f,45,45),(0x433716e1d502e8abd,45,47),(0x61e8c3d12733a3bbd9,46,49),(0x3ba48fe7729864f2d2,46,55),(0xf4157e2b2aeb6529c,47,52),(0x3af43580d607ede230,50,50),(0xc912e948a1e8c7671,50,55),(0x23714b5929db603720,51,51),(0x54ad1f38d02604bd2,51,56),(0x31d3a3452fe99fa464,52,56),(0x57970f2c3436cd51bf,53,56),(0x2cbdb8117633afaf66,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2741 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2741

namespace W113Vega13.C00.N2742
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2742
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2742.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2155bc7ac2f3b04,0x1000210111100,[.raw 2 0x1ff755f 10 0x12c0207040135020904]⟩,⟨2,0x32409cb639fabdc,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x2f9488706d1fd22,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020004]⟩,⟨2,0x7e7c3c297b1b4,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x2c3a62b7733c3f4,0x110101010021,[.raw 2 0x35dddfd 8 0x135020404013202]⟩,⟨2,0x61953638e5df7a,0x1000100211100,[.raw 2 0x1fdfd5f 12 0x12c02013502230209020708]⟩,⟨2,0x202f9232db238ee,0x1001010101120,[.raw 2 0x1f7775f 8 0x132020135020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2742.length) := [(0xfe00d4dc1fab3e,0,40),(0x7ac246a157bebb4,3,13),(0x43f8c97ebccc470,3,15),(0xd85ee6fdc3cbf40,3,17),(0x3e9760e735e5d00,3,19),(0x38c789edc3e2,3,38),(0x81feca240aa536,3,39),(0x129f39a0c126dc,3,40),(0x209986903e0a8ac,4,25),(0xab6d5269af486a,4,40),(0x39d9614f7b6056,9,39),(0x16ac569539529e18,9,54),(0x48af5f0a1b4ef80,10,25),(0xdde9ba8e21d19c,10,40),(0x43744ec1429448,13,13),(0x505e264416c6a00,13,44),(0x4987192f9acdfb0,13,52),(0x55b16df0bfd30ac,14,35),(0x216f494c309f03c,14,43),(0x3f02bdaf8588b88,14,45),(0x4575b43025bc178,14,47),(0x1def00eddec45ca,14,49),(0x304d9fd2c25872a,14,51),(0x68de2248342719c,14,54),(0x2d9239666980426,15,44),(0x5069ca2c0a6466c,16,35),(0x3b14a9cbf4de5e4,17,35),(0x77d9bdb8cae78dc,18,35),(0x2830e9d1ca45b6c,19,35),(0x376a0262b981334,21,46),(0x33b9feb6f42b04,22,40),(0xddc20fd332f0e,22,43),(0x137f08984d5fa70,22,46),(0x1ec93d570b06018,22,49),(0x954de63a74e1c62,22,50),(0x2abddbd88fc7f98,22,53),(0x229c2b6567419a4,22,55),(0x93073424092d04,23,24),(0xd4b9d7928f88b2,23,46),(0x5fbb34d6cfe678,23,55),(0x2e02623a2d759a0,24,24),(0x14045c5a3af7d8,24,40),(0x46b704b1adc0b00,24,49),(0xe2870afa17b690a,24,53),(0x974c657e0dc2888,24,54),(0x71b980cab13d93c,24,55),(0x54ff8f22d35ecc,25,26),(0x314b27e865e0d2a,25,46),(0x13bbc8c72b82f66,25,55),(0x12d9e5c94d3b694,26,44),(0x18d9ba04c54e6d0,26,51),(0x1abd5ad4a62652,28,40),(0x83b6e97a26f9834,29,43),(0x99c24786172134,29,45),(0x9e616b1e29872a,29,52),(0x14755465722dfa68,29,53),(0x6c11699bc50c65a,29,55),(0x1093bc0c00eca9c,31,46),(0x14b49810cdc3a16,32,44),(0x87faa23d737bcde,32,50),(0x10503afba1a34eb2,32,53),(0x2fe97b2c61ef192,32,54),(0x1b124971eb14b0,33,40),(0x31459a80948e000,33,44),(0x6388056a6cc0fe,33,51),(0x3a4317ef7616da,35,39),(0x23d724ef1299c2,35,42),(0xe8b87facfe1ba4,38,44),(0xe96194bd0a7295,40,46),(0x98bd3bbec179a6,40,55),(0x10b8213f095c8e51,43,44),(0x9e45f708149009,44,44),(0x11a6c3715ba49b3b,44,46),(0x1cdf4df895c04b3,44,51),(0x58b0d1a512235bd,45,52),(0x18661b7194dff12,45,55),(0xa4a1662c296e45e,46,46),(0x1935909cfba9c0d2,46,49),(0x46fc2cfe0ceb283,46,51),(0x14fe1537bf5e442,46,53),(0xcd8ed8cea4aade,50,55),(0x22a65278fff5a3,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2742 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2742

namespace W113Vega13.C00.N2748
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2748
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2748.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x16c0dac0229eca9d82,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c020538053605330a2e0a23041d0218040e0f11]⟩,⟨2,0x2b668f77841eeb351c,0x1000100211100,[.raw 2 0x1fdfd5f 39 0x12c0203c23801e13701e1360293320196317d2e042a0b2806a02301e61d5a19500e1e0d04bf1b]⟩,⟨2,0x1700319861c5dee24,0x10110201100,[.raw 2 0x3dd7f5f 27 0x1380205370f3605350f2d3c230421021d0c130412020e060d3c17]⟩,⟨2,0xef0f6f4f266f0c78,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b02019638193564317d2d012a042832220a1d32191e163c0e0a0d01e119]⟩,⟨2,0x1e8c6924ea2a273d8a,0x10210101100,[.raw 2 0x3df775f 27 0x138020a37193605350a300a2d052c0a240c1d0617020d1e0c2317]⟩,⟨2,0xc85614b595ca2db74,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013302]⟩,⟨2,0x79607456c26643648,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012e020c04]⟩,⟨2,0x15f53847c21c54ba5a,0x110201001011,[.raw 2 0x35fdf75 25 0x1310205380537053505300a22021d02190a18040e020d1415]⟩,⟨2,0x4de7d3118d783fd2a,0x110101210000,[.raw 2 0x35dddff 23 0x137020a0405370a36053505330532021f021906161411]⟩,⟨2,0x5d686ac1355e2884,0x1101201010011,[.raw 2 0x177ddf5 27 0xa37193605350a300a2d052c0a240c1d0617020d1e0c2317013802]⟩,⟨2,0x9cc47cfc7983623ae,0x100101211000,[.raw 2 0x37ddd7f 29 0x1370203040538053505301422021d0219021806160215040e020d1917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2748.length) := [(0x9971e795af343de8cc,3,13),(0x5032ae1eedebdd8d2,3,40),(0x3d4b867c4423a873a0,13,13),(0x88de4759e0cb26cf50,13,44),(0x8370c6f3f7b14b4da,13,54),(0x9bd02e2d43cd48f82c,13,56),(0x17baa168bb2e2b4ce0,14,14),(0x3cc7dc62f8c4577eb0,14,48),(0x8ee6ff095737e3212,14,54),(0xcdd4614efeab421c4,15,51),(0x17580524327d97d586,15,54),(0xe5b1c36ff49728eae,17,54),(0x112340f797eebb36d4,18,29),(0x546db9171ca41daee,19,54),(0xdd74c91ffc7b0d36e,20,29),(0x17c733c17f74933ee8,20,46),(0x10ba6bf2b5f82e8060,20,56),(0x70a47527078ad3246,22,48),(0x3643326e462ff9d1e,22,53),(0x2cf66490805a804948,22,54),(0x4af46ec26f1b6a28b8,23,35),(0x646dd61f6b3db3b378,24,35),(0x120a76e0e372e28064,24,43),(0x119a006825e56fb96c,24,51),(0x788c2a86a13b548ee4,24,56),(0x4b94f8b265bca00c14,26,34),(0x126f94b5e2369bb4fc,26,45),(0x66bc35b95286bd6240,26,49),(0x1bfe24638e18914fae,26,54),(0x7ea597f390bd0807c,26,55),(0x435ddf25dd8a21d50,29,29),(0x18939236fc87d3b122,29,34),(0x608e0758d52d6ee,29,39),(0x10670ec326c2fd091,29,40),(0xbc29573ba250961f,29,41),(0xe2d0ea224589b528,29,42),(0x480d931f8befc95887,29,49),(0x43dca50da0886b4328,29,51),(0x1c7ad4856c0ceb9ce0,29,52),(0x2aee1affa34c9e61f,29,54),(0x6b6a82592b4b1b51c,29,55),(0x5748bb03f2ffad1adc,31,56),(0x27aca667f2c517eb8a,32,44),(0x2110af87f1d5b33bc2,32,49),(0x2b4bc6bf9c3910c82c,32,54),(0x3e36308e588c20e3e8,33,34),(0x16a36a5b5357bc0fa,33,45),(0x2526d658759244ed50,33,49),(0x7ba982306e3bc1832,33,50),(0xe17fd8b2835a6985a,33,52),(0x35048c0d4c82406176,33,55),(0x11916f3381b2697e3c8,35,36),(0x7216f757d1a2c7528,35,39),(0xae9923f10ac0730c8,35,41),(0xaccd04fd1678f310,35,42),(0x2959119eb42ce9f30,38,51),(0x5be7087bb97fbb940,39,43),(0x26a1a95e4a45e6e92,39,51),(0x59ab7ed46084f0621,40,43),(0x27e3beb988bea70a1,40,46),(0x5a77a0ab80c91924,40,56),(0x5863ce03073cb74ff,41,46),(0x5b2589ca3eed5cf2f,41,51),(0x6a4c1fae535e64aec,42,46),(0x4259643b8f086201b,42,51),(0x1d6329139e13c9428,42,54),(0x211fddea70e2d3706e,43,45),(0x174c789dad04d1f0e9,43,49),(0x12994133a7d4064ae5,43,52),(0x3db9b33045fd228a5d,43,55),(0x2b351b288e82106201,44,45),(0x663941386414403053,46,49),(0x372966e6e7820221fb,46,55),(0x22565fae6bfc9c09c,48,51),(0x74bd86aa70e4b5384,51,53),(0x5c8fce86c06c69bb3,51,55),(0xd1a9498ae2fb4780a,52,56),(0x6fe53838c1f90dde7e,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2748 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2748

namespace W113Vega13.C00.N2750
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2750
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2750.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x7c134c70b5cd00a793680,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x3c24f9282e584f0163980,0x110101010021,[.raw 2 0x35dddfd 25 0x5390537053505340a31052e052c041d0219040d1415013202]⟩,⟨2,0x13c703f0651036ff21c80,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020133020c04]⟩,⟨2,0xc0613c0d1b180297900,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x208e65ce9c7c50fdc680,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x164917e02e9a904959700,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013302]⟩,⟨2,0x1f169e70d4badc7b49580,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012e02]⟩,⟨2,0x75f800756ae3f6a86000,0x10110121100,[.raw 2 0x3dd775f 8 0x139020704013802]⟩,⟨2,0xafe3134a4766c2d0de80,0x1101001020011,[.raw 2 0x177dff5 8 0x138020139020704]⟩,⟨2,0x97fb3ce581c5551f6600,0x110101210001,[.raw 2 0x35dddfd 38 0x4f13904f13707b635048d3107b62e042a1a29322809e22301822002a21d5a1c12f919013202]⟩,⟨2,0x2b26b729701106ea21580,0x1001010101120,[.raw 2 0x1f7775f 25 0x1320205390537053505340a31052e052c041d0219040d1415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2750.length) := [(0x5f5f91c24fcf80cc96d00,3,25),(0x885e673f5c5b53cf422580,3,44),(0x19a0f81df84983a86a700,13,13),(0x2dc2c31bde8931db6b500,13,25),(0x5b2e05a46736b0d904000,13,36),(0x8eb424bf4d60a6cff6a0,13,40),(0x1c0a7c9fcd416b3e72f880,13,44),(0xb6f4bd66b9d356c6a5300,13,49),(0x33789e6fb436df13bc880,13,53),(0xb6b3de7d7428bccddff00,13,54),(0x1c19a676c551b62d59400,13,55),(0x402c986975be27eda9d00,14,22),(0x1ab683b92168cfb4ad900,14,34),(0xf02a2d62df4cf9766d00,14,46),(0x66ba42993bd8bbe559f80,14,48),(0x56cf8f3c5cc882919ad00,17,55),(0xbb80f4aa3d6c52a5d700,20,51),(0x2f23d76f56f78c811b80,20,57),(0x1ece67271c4d289b61500,22,22),(0x65a2c1819b3e9f94d4400,22,35),(0x64942ea75ca037dd98e0,22,40),(0x2a70f5c27f26cf2aad500,22,43),(0x54537ac5366b9edc0f780,22,48),(0x974a23bee2dc8170f5080,22,51),(0x639ee5bef5189b1b32080,22,54),(0x7dbb41bc45cccd6809b80,23,55),(0x7b9c37b106572ad4b600,24,52),(0x2b0edad348d54e983fd80,24,55),(0x466ec3a7cc2b4c083400,25,25),(0x25252422049a7adba4d00,25,26),(0x4d258f29f727e66d1bf00,25,57),(0x6c780e9849e45d037d400,26,36),(0x48f1b6492be4259ba3fa,26,40),(0x4f4596cfd08c02b2d7c00,26,44),(0x345828574e78ec9e2f900,26,49),(0x2bdd35a05c6907677c200,26,55),(0xa1fd0f8c751c44489c00,27,27),(0x12c09ca0be4486455b40,27,40),(0xa8fbabba96bd619411d00,27,52),(0x38eed69a3e4c9068c5000,28,34),(0x3a42378acb0f4deecc40,28,40),(0x22725ec795e35c4e29200,29,29),(0x8f289ec35d2a7a7be9a,29,40),(0xba3a8866de4e44cd4380,29,52),(0xe1472eefbfa045f755c00,29,55),(0x1070ea20398bc47ef7da,30,40),(0x1653573f69da7022611a,31,40),(0x52e1c19c586df789f1700,31,46),(0x60f1f2739b9689a5fb080,31,52),(0x1a69c760a7b09ed394b80,32,49),(0x23de71a0933f4a804a680,33,49),(0x30d3509124adcd076fe00,33,55),(0x8a30c7332cf5353b65480,34,43),(0x3f2e12f5e2e1bc10cf600,34,51),(0x27aec6a56cddb0c7f3e80,35,39),(0x8022a7f4cc85db21af80,35,42),(0xe696b823dcdb2b83ff080,35,44),(0x369ed4b6494272b2e5ae00,35,54),(0x12717834d253ebba085780,36,43),(0x914819d2a891205827d80,36,46),(0x2c9e13526ca7dd2b914e00,36,57),(0x11f54513aa5a4437529,38,40),(0x35f0bd5f9d9ef322c400,38,49),(0x2ddeafcb1aefd2c2e700,38,55),(0xf140bb6b169fd09cf5bf,40,46),(0x867628df16965aec97bf,40,51),(0x1c8da317aae62d07dfff,40,52),(0xa95f37f5aa0a8c902690,40,57),(0x847dc187e6e5ed431ec0,41,57),(0x6f5e116a705acb016640,42,46),(0x8e3dd133fc9b8f7a8840,42,51),(0x261322c55f0d9d1e907600,43,44),(0xe7bca358078018fff7cc0,44,57),(0x29f2605bcd2ebb6a9c000,46,48),(0x1991c0df26dfc5dde1b00,46,49),(0xcf511b722ab7356892940,46,53),(0x189db211ccaeb4ba883d80,49,51),(0xda971378c8e967e44ea00,49,54),(0x41049e8c30caa6487f440,51,52),(0xc643a518869aef6bfac0,53,57),(0x1e62e0aa9fb27036e9d40,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2750 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2750

namespace W113Vega13.C00.N2752
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2752.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x22357019916ab7819b44dc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b020139020a04]⟩,⟨2,0x1560e4ca0b28da655c75ea,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020139020a04]⟩,⟨2,0x47d5d542dc080cb5cdeac,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x2326bf58b6ea50803408fe,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02013202]⟩,⟨2,0x5ae98d931951a64bfa7e6,0x100101210000,[.raw 2 0x37dddff 22 0x13702012a01290128012701261421141a461601af11]⟩,⟨2,0x68a40f8f867909abbb8b8,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020133020c04]⟩,⟨2,0x6ad9bce2acda6f6b63830,0x1001010201110,[.raw 2 0x1f77f57 27 0x132024b3a01af374b354b2e0229032814201e1d3c16320a01e115]⟩,⟨2,0x3537f57dd5e568f7dd134,0x1001010102110,[.raw 2 0x1f777d7 6 0x13202013a02]⟩,⟨2,0xc06e57aff3b49642f764,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013302]⟩,⟨2,0x8ff4f64f75cd24a82de94,0x1001010201111,[.raw 2 0x1f77f55 25 0x5390536053505330532052b021f0219061614130137020a04]⟩,⟨2,0xc072e6b4ead42e8fdf9d4,0x111011200011,[.raw 2 0x3575ff5 14 0x1390133012e0222020a0a012c02]⟩,⟨2,0x3d9d62b8c0473f65747b4,0x2101011000011,[.raw 2 0x3775ff5 8 0x13902012c020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2752.length) := [(0xc58b4128c5f4d43d0cb2,10,40),(0x44097ba80ed2bf5ddb0a0,13,13),(0x48b73f2ccfd1d827ea1fc,13,22),(0x7e78362fcf9bc0329c698,13,25),(0x3d3fef6b22317da05230d4,13,49),(0x9a67795437fd624e9ab7c,13,50),(0x66a6f2dea0fee79799fb8,13,52),(0x60b2c690192933aeaa0c7e,13,57),(0x284dad24bb14eb7a368bc,14,14),(0x3b0ef2d2991d4e7e90780,14,22),(0x11b5236db311c8364ad678,14,49),(0x1a9bc367deb98ff256f184,14,58),(0xafba909941fc8cdfd74ee,15,45),(0xe425332d4ce5611dba7b4,16,44),(0x12539ee15358b0177007a2,16,52),(0x1bdf44cacf8ff7be6bb168,18,44),(0x39d2f8cb50c795b25ee1c,19,43),(0x27437cd73dfd3d52491d4c,20,24),(0x284743de27bad8f396a114,20,52),(0x953e4698e85966a672748,21,22),(0x3ff69c0ba70f33e868dfc,22,22),(0x15b339a87220e7028ce66,22,40),(0x35be6a314d03a857aed00,23,44),(0x332e1644bef60be59da64,24,25),(0x23fd07b68157666997d0c,24,40),(0x2b09c49a01c9ce63f58ca,24,41),(0xe4887c45cf34d6fe4ee22,24,45),(0x1db2ecdcc080174fee0fca,24,49),(0x95b14d5a2f24b899eff12,24,51),(0x4b6b5658ddf4c2bc44315a,24,55),(0x833107fc17d5d9da0d3f4,24,57),(0x13f5d0d99374428efbe0a0,25,26),(0x22908d7a90a6dd87697efc,25,29),(0x1475acbf5c49c19545dcfe,25,44),(0x32aa7e4105d801c3f2571c,25,58),(0x4c8f21aea6c537afda646c,26,34),(0x148fce321fea4ba0bc40e0,26,49),(0x4ec1d48d6dbce52b225742,26,52),(0x325edc23848ff5a4e207a4,26,55),(0x824eeb3d7ca1de015a198,27,48),(0x6cba6ff3cfd03c322bba8,29,31),(0x1069aaf623dac97764e38,29,39),(0x2969ec4d103dc96c00f00,29,40),(0xbab0347011eba6015c26,29,42),(0x3f7142d5f0db284194b3ae,29,49),(0x1cc829e66225d3d7fb34c,29,51),(0x1510cbfed22f26e823ac8e,29,55),(0x18236a53fb1b88a522dd1c,29,57),(0xa06c0ad99cde5799ebde,31,43),(0x2ebd5d2e626ee989273e84,31,46),(0x1a62af3427deb2586e2604,31,58),(0x66f951416fd40fbd317e60,32,49),(0x46531172415140db8b7ee8,32,55),(0x17a4fe03cb7c07f9ea6d3c,32,57),(0x622915f8f0211bf4c471e,33,52),(0x16241aa5e856f934cfdde,33,55),(0x7fd854f04c1670a0c75cc,35,40),(0x2afb17c9cf093298ce194,35,41),(0x93c88f39796e1b4192c20,35,42),(0x4059c01dc0f72f70ec2a,39,43),(0x23cdbe7d4bc1cebf5f163,39,48),(0x72ce29f03ee9f4eea5741,40,44),(0xb9de6acf615a2aa41e985,40,46),(0xb4f2272b48c4d460bd7e,40,51),(0xb949ff3096872e17abbbc,40,58),(0x29b618f46e8346f3a448e,41,51),(0x246d32434b68d16c64eb7,42,46),(0x4fe7d7f48c136dbccd3bb,42,48),(0x28619c769b151aa2a0bf9,42,58),(0xd0b3b7a7ce89bfc7c5e36,43,49),(0x17a54efa624d396499e3b6,44,54),(0x13af0cd9980592208938ef,44,57),(0x1de72eeb8f5270435253b9,45,52),(0x594bd28ee6b1178e48a15e,46,53),(0x2825168b1359c046646380,51,53),(0xe6b98b39a14e42cd62245,52,52),(0x1c271452c5ec99345ae1fd,53,58),(0x68512e4ae959b3522d714,54,54),(0x1452b96e86c5cc79cf5bc2,54,56)]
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
theorem conclusion : AffineWireTree.Solves t2752 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2752

namespace W113Vega13.C00.N2753
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2753
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2753.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x13233dd51b4fe,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b020139020a04]⟩,⟨2,0xe8830a8719dd2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020139020a04]⟩,⟨2,0x6a0ce5e73fb2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x23f848e2b6a6a,0x1000100211100,[.raw 2 0x1fdfd5f 33 0x12c02233a3239553732342333462e042801a023061e281d0c1b0619361601a51b]⟩,⟨2,0x3e159cca36d7e,0x110101011021,[.raw 2 0x35ddd7d 8 0x131020404013a02]⟩,⟨2,0x357e9d42d7e42,0x2111011000011,[.raw 2 0x3575ff5 8 0x139020a04012c02]⟩,⟨2,0x33656becd7358,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0xc89d7476a506,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013302]⟩,⟨2,0x2e1b7680562f6,0x110101211000,[.raw 2 0x35ddd7f 12 0x137020a020306013a020004]⟩,⟨2,0x15cd043fec974,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012e02]⟩,⟨2,0x3b1c1b426cfc,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0xaca42b787ee0a,0x1001010100120,[.raw 2 0x1f777df 8 0x13a020131020404]⟩,⟨2,0x149cb2b36f8c6,0x111011200011,[.raw 2 0x3575ff5 33 0x233a3239553732342333462e042801a023061e281d0c1b0619361601a51b012c02]⟩,⟨2,0x6e8bb6659262,0x1001010200111,[.raw 2 0x1f77fd5 12 0x13a0200040137020a020306]⟩,⟨2,0x1096ec82e5ef2,0x100101211000,[.raw 2 0x37ddd7f 25 0x137020304323a1935192e0128121d1c160815080f0a0a5f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2753.length) := [(0x71a5d80a50ae84,3,13),(0x622a1484c54c0,3,29),(0x1f8c99ea6d06c,3,40),(0x152063caef8f90,3,54),(0x1dfa8cf6cd6e,4,40),(0x5c01553fa2650,13,13),(0x1da2f5f2e710,13,25),(0x9b99b5786bde,13,40),(0x1549095d3d436,13,55),(0x1992f13716310c,14,35),(0x1507f3ca5543f0,14,48),(0x75bca0a0325f0,14,55),(0x35efbe67b7250,14,57),(0x5540e47ebcc5c,15,44),(0x87659970e32a,16,43),(0x1ce42a1b46af0,16,44),(0x5d441a963c1ca,18,44),(0xa34a5907feabc,19,44),(0x65bbd8c3d6980,21,46),(0x305199a7879cc,22,22),(0x6542ea410d794,22,31),(0xeb7d82bd6bea,22,40),(0x32048f727d0cc,22,43),(0x3bf7d5ec704fe,22,49),(0x18e7c64d49566,22,51),(0x125a6bdd2ed96,22,52),(0x1f4c07243adf4,22,55),(0x1a9400524445b6,22,58),(0x3ca9f3a02c7cdc,24,34),(0x59c09d29c0cb60,24,36),(0x13eeea99dc987c,24,49),(0x232ea520aadbf8,24,51),(0xb24ba37f4c51a,24,52),(0x905d1170536fa,24,55),(0x412b815755418,25,26),(0xc0670fe819a60,25,29),(0x6eb46171ff0f0,26,34),(0x8bd75bd2cfcc,26,40),(0xe7dbc99bb1d0,29,40),(0x1407b37c7bbfce,29,49),(0xde4125ced5d04,29,52),(0x12b1840946a14e,29,55),(0x2d5c433d7a26a,29,57),(0x15b1e85bc42b0,32,40),(0x1e6f39c35b984a,32,49),(0x3ab10124b4f80,32,52),(0x60d27c4ae5c64,32,55),(0x1092e30580e8c4,32,58),(0xa85dcf82ed28,33,44),(0x168badcd9535fe,33,49),(0x13e51e8b3bc566,33,52),(0x20cf223821b82,35,39),(0xb1c0cb69140,35,40),(0x2eb460c2f153a,35,42),(0x3959cdca1360ac,35,55),(0x210d3a26deee44,35,57),(0x5ed17ad9b59346,36,46),(0x16f739600657,40,43),(0x1110dc6677231,40,46),(0x49179d5b5a31,40,51),(0xbc150fa9589a,42,46),(0x2a90e449b716,42,51),(0x8853d8c64cc95,43,44),(0x2df9f32dfba20,43,45),(0x1696346e16149a,43,49),(0x9de04a4e1d413,43,50),(0x22c2991badfb3,44,44),(0x193a40508338d8,46,53),(0x731f9266eb6dc,46,55),(0x1ae5ecc5ee4b4,46,58),(0x1d2b8f44e7518c,48,51),(0xa3643aa005b26,51,53),(0x18d2133458237,54,54),(0x53d7f1519e43f,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t2753 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2753

namespace W113Vega13.C00.N2754
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2754
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2754.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0xa7508,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,6230,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x2c6f7,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013302]⟩,⟨2,0x1edea,0x110110001120,[.raw 2 0x35d7f5f 27 0x13402053705360f350a330a310f2d1423021d0419020e020d1e17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2754.length) := [(5367,0,0),(10871,0,1),(10843,0,2),(11738,0,3),(11694,0,4),(11295,0,5),(12037,0,6),(10463,0,7),(11822,0,8),(12013,0,9),(10707,0,10),(10619,0,11),(11104,0,12),(5540,1,1),(10938,1,2),(11249,1,3),(11105,1,4),(11714,1,5),(11602,1,6),(10848,1,7),(11591,1,8),(12186,1,9),(10888,1,10),(11218,1,11),(10853,1,12),(5723,2,2),(13125,2,3),(12797,2,4),(9994,2,5),(12670,2,6),(10158,2,7),(11919,2,8),(11380,2,9),(10326,2,10),(9198,2,11),(11779,2,12),(5392,3,3),(10766,3,4),(10627,3,5),(10755,3,6),(10659,3,7),(11382,3,8),(10667,3,9),(11421,3,10),(11151,3,11),(11850,3,12),(31271,3,44),(4320,4,4),(11023,4,5),(10967,4,6),(11821,4,7),(10722,4,8),(11963,4,9),(11687,4,10),(12627,4,11),(11450,4,12),(0x2976e6,4,34),(6181,5,5),(10766,5,6),(12414,5,7),(10731,5,8),(11372,5,9),(11770,5,10),(12444,5,11),(10723,5,12),(5110,6,6),(11702,6,7),(10934,6,8),(9847,6,9),(12006,6,10),(11766,6,11),(12009,6,12),(5107,7,7),(12082,7,8),(12473,7,9),(10696,7,10),(11056,7,11),(10461,7,12),(5355,8,8),(10552,8,9),(11792,8,10),(11760,8,11),(11833,8,12),(4644,9,9),(12285,9,10),(11959,9,11),(11700,9,12),(5375,10,10),(10894,10,11),(10719,10,12),(0x21328,10,34),(5467,11,11),(10419,11,12),(5624,12,12),(0x4f853c,12,35),(0x82195,12,55),(0x174cb6,13,44),(0x3e0ed,13,49),(87341,14,49),(0x7c6f7,20,43),(23701,20,46),(1125,20,52),(63598,22,29),(0x4b969,22,46),(0x20fd2,22,52),(15833,22,54),(20807,22,55),(0x5376d,24,49),(96667,24,52),(0x1ad11,25,36),(0x241c3,25,53),(14127,26,40),(0x5fb4e,26,44),(0x1431c8,29,34),(35333,29,36),(9963,29,39),(19682,29,40),(0xc786d,29,49),(0x7a5e3,29,50),(0x18d1f,34,36),(17060,34,40),(0x35e228,34,46),(0x61df5d,34,51),(0x29ff9d,34,52),(0xd4c4f,34,53),(0x179974,35,37),(0x32ff5,35,40),(0x2124d4,35,44),(0x281cc5,35,45),(0x14058a,35,49),(0x3d3ac8,35,50),(0x34453f,35,53),(0x1c563b,35,54),(0x94c52,36,46),(0x210635,36,51),(0x1d345,36,52),(0x22cc36,36,55),(72896,37,46),(8728,38,49),(0x22414,39,46),(19835,39,51),(47484,39,55),(49537,40,43),(35019,40,49),(61212,40,51),(40828,40,52),(2126,40,54),(77759,40,55),(24623,42,52),(22362,42,55),(0x24a72d,43,44),(0xaeec8,43,48),(0x23ca87,43,49),(0x136465,44,44),(0xd1b79,44,51),(0x178212,44,52),(0x4c2f6,44,55),(0x1ff24,45,51),(0x24b43,46,48),(0x2bd33b,46,49),(0x3d706,46,50),(0xf38a6,48,51),(0x33385,48,54),(0xfc3b6,49,51),(0x109c36,49,55),(0xf4cd5,50,52),(0x207f1e,50,55),(0x14d673,51,52),(0x98085,52,53),(62492,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(69589,![1,1,-1,1,4,-1,-1,1,0,-3,1,-2,0]),(1259,![8,14,-13,11,40,-6,-6,13,-4,-33,5,-16,4]),(22445,![4,-1,1,-2,-2,0,0,3,3,-2,-2,-2,0]),(789,![12,-11,34,-15,-40,6,7,-4,16,30,-14,-1,-39]),(52584,![1,-4,0,0,0,1,1,4,3,-2,4,-4,-1]),(233,![1,3,-16,40,-25,-18,26,36,-22,18,-1,8,0]),(64,![6,-7,40,24,3,-38,12,-18,7,-13,-7,-27,21]),(2014,![27,17,40,-20,-33,-11,-38,33,-26,-37,28,34,17])]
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
theorem conclusion : AffineWireTree.Solves t2754 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2754

namespace W113Vega13.C00.N2755
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2755
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2755.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x59a6fead7debdf9fe75f161bee26a0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x306054adae3abf4618122c7db9d3a4,0x100100211100,[.raw 2 0x37dfd5f 26 0x12b024b3619323231022a0228012728192816140e0a0d01af15]⟩,⟨2,0x147b8d4ecf8f2a9199b9b570423c18,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x5b0ddaa5e3d5fb1971c1b6382d44,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012e02]⟩,⟨2,0x16aae8fbaa36340981392a59a7534e,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013302]⟩,⟨2,0x9332da81777bd82d608c6f6a1e0d2,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020133020c04]⟩,⟨2,0x51dd05257be6e4e0b85be860f0288,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012e020c04]⟩,⟨2,0x26c54918a11cc4ba52d47b44f6e296,0x110101010021,[.raw 2 0x35dddfd 25 0x536053505340a31052e052c052b041d0219040d1415013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2755.length) := [(0x2cbb6cd7e98c369d13b5bf221b2850,3,16),(0x2a5184a6a4424cea7f0fb7d1601364,3,25),(0x355b62c1ff9260865799bb71ecd87c8,3,36),(0x25349b2beb28b109d129f527f1994,3,39),(0x27362783659bf55c4999a67ee6487c,3,40),(0x9a091bd61106576495cce65061c36,3,41),(0x3628612b52a71173a1ac00b120742,3,42),(0x4cc5de125dff8dcd631389023926a6,12,46),(0x3bf24bead5771cebc56e3b24b083ba,12,54),(0x17e932cb39d4ffd81e6a5618e18ed0,13,25),(0xb52b4d63c88a32d897a17e17e878a8,13,36),(0xca5797fbcf8a9823407bf752fd42c,13,45),(0x32226ed937efc765b0a8ddd84c9e14,13,49),(0x63da7e961c42ebabf0266014e0edf2,13,53),(0x111b42d9fdd9b32f6232a48b660428,13,54),(0x2f96cbebfe5e10eac9d43b0d1b047e,14,50),(0x5793b6124b54312c000a931fafaba,16,51),(0x59f935e9b7d6d2abfbfa8919532c58,18,43),(0xcf8731645b575d6e38346fe00d80e,19,43),(0x1ed3479800f56e7781402ac2b283f4,20,46),(0x2a278d0c58407ce22ae0837929f2bc,22,25),(0x1fb67b27372ddcbf8b12e5173e9194,22,36),(0x7bfa005fc53500721123c858891a0,22,37),(0x2141d2395a2cd85dd4ac27202c1fc,22,39),(0x366e7d3ef3f98b359f158f2d3a5b2,22,40),(0x1adb7e8106aaa93ffe928e764b9f4,22,42),(0x505400f058123ef194394b53f120ba,22,49),(0x8039df856787624915ad94606617d4,22,50),(0x1fe48bef92130a6440151d93724eb4,24,25),(0x1e2c436dbc4fa4f230f94a3a9caf84,24,34),(0x179a8498d8254c9ccc76a58f2347d0,24,35),(0x4fce4c66ad7048b417c21eafe008d8,24,36),(0xb41de5497d158bd94d0d3bbcfea6,24,40),(0xa1d61eb6555ed1a0e0569d18f12678,24,49),(0x468567971f7761e8dff06212ddee60,24,54),(0x141252a2a7bad6d7ce6be485f0479c,25,29),(0x3453041a16361c4a9e358126959b64,25,44),(0x1b198440eca5efae99e91011c1b622,25,54),(0x24a5f407c2d88cd84bb82f46a90020,26,36),(0x405c0af119abda8772003f3df46ec,26,40),(0x598d527cca2927879c60016d2170c8,26,49),(0x791f53279e1d994483edea1fd118fc,29,36),(0x286cadc7367b2517d6b47893cc748,29,39),(0x76d8cf58ca47177302550c86da44a,29,40),(0x40f7409e91ba11a9ab7d323101dbd2,29,43),(0x22f9a3ff860e95a17035b6d5d35f96,29,45),(0xe8539f3dd5306d671694aa3e8a13bc,29,49),(0x253e57136d1ec3b419a2678d4edf5e,29,50),(0x4ac04810228d94f50953c16f06f86c,32,49),(0x16b1284630f92c0140f3fea0a68b30,32,52),(0x76e3977f141c3ab1cfce4a063e7980,33,34),(0x6066ec12207b383ae1f1959c52d58,33,36),(0x20ba0dfc568a36b0b1cc7df32e7808,33,50),(0x719d5e39a4b0413debde9ea8e5056a,34,51),(0x21747997237ad0687dbd55441fbdf58,35,44),(0x1e6bf47c46cd501f3f84f889a0fe8c,35,53),(0xcbbdb105237ca3c60d0f3f272dac90,36,43),(0x18e301f83dd44f54afe0d2d561a8228,36,54),(0x14b1c82176504dfb28b3aabdbae15,39,46),(0x96fb2d5c778549d806791d14d2dd9,40,46),(0x7f509d44c519c309ae97a816bcffe,40,54),(0x65c1d2cabf48d484b8b18e3526c4c,41,43),(0x4c674543674eecb7ba5df6580d004,41,51),(0x303c05bd755f2d78837d31bbce549,41,54),(0x1420b270de7b848f1517158b070d59,42,46),(0xf75f681e0f55e204d64e6a63bf7f4a,43,44),(0x9aa6ca1aa6edae2585c597a1ac65e9,43,52),(0x1701829a77b2523d97f489a83a33b34,44,52),(0x694a173cfdfe8997384377811e165,44,54),(0xcc76f94b40d5005a03a7ebfa63de15,45,51),(0x2c44ebcbf28b81736fd3f7838e998cf,46,49),(0xee923e7e8824c51bd51b5649be7c4a,46,50),(0xf256fc2b5d451e0c69bab2fa52dba3,49,51),(0x6a97ae217f3cbac676f610cc98791c,49,54),(0x13b425018570b312e3dca186a852bd,51,52),(0x6d3479b1d2bdfae516e5fcf81bdcc8,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3a05b0ebc14e464e53533fdd2758,![13,13,-19,2,40,-19,-17,22,6,-27,-6,-14,9]),(0x2d66a5181072fb5a4caf3a9ad64c,![15,15,-27,13,-1,24,24,-26,-24,1,-9,-40,12]),(0x83b5c330f4d9ed77c21db4bb2b50,![5,5,-8,20,21,-7,5,-18,-23,-22,-11,23,40]),(0x36c673bd12c53a53399de65fb1ac,![2,2,-16,-15,40,5,-17,0,5,12,-25,11,-18]),(0x93ba1d9a7cfe91b73ef9f9e9437b0,![1,1,0,-3,2,2,-3,3,-2,-4,2,-4,2])]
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
theorem conclusion : AffineWireTree.Solves t2755 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2755

namespace W113Vega13.C00.N2757
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2757
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2757.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x1cd5bb5799131034,0x1000100211100,[.raw 2 0x1fdfd5f 34 0x12c0201af351933323101962e062a042802ac23039022141d1e1c321b461903c219]⟩,⟨2,0x5af1eaa9d69bd4e6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x243df95136ece5e0,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020133020c04]⟩,⟨2,0xb32b58b5fc5c71c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x229537552a3cc8c8,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013302]⟩,⟨2,0x150df49f3032bc02,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2757.length) := [(0x6c466bda6062a8a0,0,16),(0xaeab2d40d9a077c8,0,25),(0x1f307c6e3952ab70,0,40),(0x2666831b53084084,0,41),(0x5d12fdfa111f1a7a,0,53),(0x4614b492378875ec,9,48),(0x54e043c2590a72f8,12,35),(0x6a33a7a198123138,12,43),(0x39130e21889a677c,13,13),(0x30d711930b186110,13,25),(0x1c08090751194a94,13,35),(0x1702489acbc2962,13,40),(0x6dbf204f1b816b6,13,43),(0x1fdb7104f665e4d32,13,44),(0x20c75da1b2c5e6a,13,49),(0xfc84d1e980cae14,13,53),(0x583239853e38efdc,14,14),(0x13dbb414df5d6850c,14,34),(0x30038c209be666dc,14,43),(0x1917d5e231a4b46e,14,48),(0x113f3659c6a59ab4,14,49),(0x4b613f146f71cd56,14,50),(0x1dbe562e0ea0d566,14,53),(0xb0e9af0ffc41a284,15,54),(0x1bf28d989fe81c810,16,35),(0x543cb9b3d21740,16,43),(0x983a0c2558110ed4,18,35),(0x1c8b98ad118426c4,18,43),(0x2a52f2719ac1050e,18,53),(0x1c8b98ad118426c4,20,43),(0xeba2b060b432588,22,25),(0x37d4d973c2a59ee,22,45),(0x3a13b555f567f3c4,22,53),(0x149846f75f98b5d00,24,34),(0x99f6edfd3815df4c,24,35),(0x4fe7ce32396ca7d4,24,49),(0x9427bbaa847b5376,24,54),(0x8846b92ff01d5382,25,54),(0xb7ab7fd017ada938,26,34),(0x3b13bb7a14ce3a04,26,36),(0x4a34ec2a0bac5422,26,44),(0x63ed074f6adcaf84,26,49),(0xce4fe22ddc8c5d6,26,54),(0x1858a1465209655e6,29,34),(0x11616ecb8f7355172,29,36),(0x125a9b8e1a9f612,29,39),(0x25bf5f48360dec2,29,40),(0x28d2e7ac1dffeaf,29,42),(0x4bf8a06c56240232,29,43),(0x1c0e871c909da22,29,45),(0xbcfc4aa21a0af9e,29,48),(0xff019e4d518785a,29,49),(0x35b6b0d7a4ece66d,29,51),(0xc6cf0f8979a1efde,29,53),(0x713904c0244b4478,31,54),(0x4673064eb1c21310,32,34),(0x2ab2eae05f70c8b4,32,49),(0x8207c8af46e45f50,33,34),(0x6d620c124e1f66ac,33,49),(0x1beb918a4c21707c,33,53),(0x5e88c962daab35fe,34,46),(0x250beeeaedea00540,34,51),(0xf765a065dc58ef4,35,40),(0x8dfe903cc4b9faa,35,41),(0x79a7b3dddeb25214,35,44),(0x2e93f3656997ee04,35,45),(0xa281d5ac1a737b,39,43),(0x2d49ca33c25e3c1,40,43),(0x71e9e162ad4b19d,40,51),(0x416499426be8ed0,40,54),(0x77119ae468b3b44,42,43),(0xbbe9a083e85ea21,42,46),(0xa4ad604c3992666,42,54),(0x21ae773daddc67444,43,44),(0xa29f7303b5768432,44,44),(0x649e3fc21becafbb,44,45),(0x3cd41bd2dc2b5aad,44,53),(0xf8c0bc1b0e78962e,45,51),(0x1961755365a47d8a,46,50),(0x1929a0cf725c0e7f,46,52),(0x303446f06f23b328,46,54),(0x3bc0063c86a40de8,48,51),(0x578cbcbf07d1c8c1,49,51),(0x2ecc236c1f4a3252,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2757 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2757

namespace W113Vega13.C00.N2759
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2759
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2759.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1e29d87d08e924c324,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x8ae16f0a739211ddc,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020133020c04]⟩,⟨2,0x1196add709d4d4d2c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0xc69dd9593c82ec0a8,0x110101012001,[.raw 2 0x35dddfd 6 0x13702013202]⟩,⟨2,0x200a4cb278e5fc4f4,0x111011200011,[.raw 2 0x3575ff5 34 0x1af351933323101962e062a042802ac23039022141d1e1c321b461903c219012c02]⟩,⟨2,0x1e332b88ff68856ac,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013302]⟩,⟨2,0x1a210d7c7719faa50,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2759.length) := [(0x4e66051087ef958fe4,4,49),(0x3dddbaf1b6356cc498,12,35),(0x3ec9fe712bad3ec370,12,53),(0x73a6d080ebd61f440,13,25),(0x6c07a84a87d967ec20,13,44),(0x1a2cef9a9fe5500c84,13,50),(0x386639399ff551ecc,13,54),(0xd65380fcea71af9e8,14,14),(0x12160090860a56c7d4,14,43),(0xab41776f4142a8d34,14,53),(0x2a766d23e393832360,16,35),(0x1d23eed252dfed6f0,16,43),(0x15fc086404df7e371a,16,44),(0x3ca78215b62637cf0,17,34),(0x44cc511bfb0d03364,18,29),(0x2edd46228a6f557b20,18,35),(0xbf70cc26171b0387c,18,55),(0x18ab1c90179f90340,19,43),(0x1c948fe543495adaa4,19,53),(0x5e86d659fde393aac,20,53),(0xdca3346b5213d4870,22,36),(0xa84f3da56e77a2d2,22,40),(0xc17898ff581f1ee8,22,42),(0x5422cc6d4592998a8,22,43),(0x3836af13b2cf043e,22,46),(0x9c6dd252267a91224,22,49),(0x603620bc7d1f7b146,22,50),(0xf84b9a82160c648d8,22,53),(0x5d2569085e66ec6b30,24,34),(0x4bd99199e0b1891498,24,36),(0x5674fd8903da3af04,24,49),(0x398ff60c21fa2763ec,24,51),(0x112136e71a50ee1b04,24,53),(0x8cfaf8bed1768e788,25,25),(0x7b0c34ef31e7afd38,25,29),(0x2d7bf5e055c697d060,25,34),(0x1d9fc4e7cf483dfb9a,25,44),(0xcad286321f995b1bc,25,52),(0x2a4151694e8c1a3f50,25,55),(0x283d2b1af0de91e8b0,26,34),(0x1081c66ffd503ad5c0,26,36),(0x1bda81beee010be16,26,44),(0x37a0196dbc5dfa730,26,49),(0xaa5ab336f1d3b44c4,26,52),(0x32fcb95f66c08fca18,27,34),(0x15ca18bf90198a67ac,27,48),(0x9bedf7422fdce51f8,29,34),(0x4e28ef4a42d95fbbcc,29,36),(0x1753ad6a134bdf89a,29,40),(0x2f2d2160ff77de7c,29,42),(0x162861477a51b66220,29,43),(0x29da0ece4e6430f60e,29,49),(0xd01c004ed637f4166,29,50),(0x73bf883b23baa5d0a,29,53),(0x152bb77b42ef28bf18,29,54),(0x7c7c0f858d21746a8,31,46),(0x10c6183f5e209945b0,32,34),(0x23f03c8202872d4324,32,49),(0xd4a33d1bca9de194,34,38),(0x27ba4932f9ebe6134,34,39),(0x12549365df1e81724,34,42),(0x2b68f17b21c35c3664,34,45),(0x125b86a565c2ff778,35,40),(0x17255b1ff50a8bd60,35,42),(0x45c7fbf56d88372c48,35,44),(0x425bb669af201349d4,35,49),(0xa7482262a2d5c491f8,36,46),(0x2cd2109d95b1f735d4,36,51),(0x4859c7535c4d3ff71c,36,55),(0x22c56e3870916140,40,44),(0x45478b6bf9663ae2e,40,46),(0x44ed3972e5ed8cff8,40,55),(0x3292dfc5301f80778,42,46),(0x4f106f4edd30ed64,42,48),(0x8c62b0de46ec4022,42,51),(0x913b7bc084db47f482,43,44),(0xf2ae2c2479c7963ec,43,49),(0x660d2a63f20515706d,44,44),(0x14883ab78ce86efabf,44,54),(0x964602091ead30ca6,46,52),(0x4d540924cdc624a47e,48,51),(0x10015dcb0bf6c7e9da,49,55),(0x39216766ccb73a5802,50,55),(0x32a0aa926a44955b96,52,52),(0x94ab37a8f2df97584,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2759 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2759

namespace W113Vega13.C00.N2760
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2760
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2760.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x8b2b7cd070acbcc88,0x1000100211100,[.raw 2 0x1fdfd5f 34 0x12c0201af351933323101962e062a042802ac23039022141d1e1c321b461903c219]⟩,⟨2,0x7def5fe09229d12076,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xfbbd1d0416e8c8dda,0x1001010100120,[.raw 2 0x1f777df 8 0x137020131020404]⟩,⟨2,0x311983e2d6b910d81c,0x1001010200110,[.raw 2 0x1f77fd7 29 0x1370205330a310f2e0f2c01280a23142204210220021d021c02191e19]⟩,⟨2,0x18190d9c5742b3aea2,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0xd689a53ca8243f40a,0x110101011021,[.raw 2 0x35ddd7d 8 0x131020404013702]⟩,⟨2,0xded12221e15702e12,0x110101211001,[.raw 2 0x35ddd7d 29 0x5330a310f2e0f2c01280a23142204210220021d021c02191e19013702]⟩,⟨2,0x5cd9617ede737f34c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013302]⟩,⟨2,0xbbcfbf67cfe1cf896,0x111011200011,[.raw 2 0x3575ff5 34 0x1af351933323101962e062a042802ac23039022141d1e1c321b461903c219012c02]⟩,⟨2,0xc1683d2f47723956,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x1b2210743ca51e026,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2760.length) := [(0x15763c65fa813a0daa,0,40),(0x1f8dfe3cc63420be84,10,40),(0x258600c047ab8b00402,12,53),(0x1e18aabb7e229e5ea8,13,13),(0x38c996879aa257448c,13,26),(0x16589308b316b936c,13,40),(0x9af037c1132b999fe,13,43),(0x135baf65cf9913dfd54,13,44),(0x271c5879eddeafb4dc,13,49),(0x2d4e70232e7cf62d0e,13,53),(0xff259e9645036c8c0,14,14),(0x1210da3f4a446bd4b8,14,22),(0x1fd222c57c6313108c,14,34),(0x3c7f8845c136b9ffc4,14,43),(0x5c024677c5b1c52cf2,14,49),(0x7589e7dd9830f29224,14,55),(0x33b790ca26f92360f2,15,44),(0x5fdb23465ea88771b0,16,35),(0x1a7fdf3e71b4f51d3c,16,43),(0x670892c414e6b64664,18,35),(0x723f2e9944fb031c4,18,53),(0x28a4ea134a0621341c,19,53),(0x39935ad35ca971ea2,20,46),(0x1c69d08b6770a5acbc,20,53),(0xa43f8bc26b43bc298,22,31),(0x418c7d07e0d578e98,22,40),(0x1a7fdf3e71b4f51d3c,22,43),(0x77dcd673777945e8ce,22,46),(0xc276fd6da5b1e7a968,22,49),(0x19717253503cfa1554,22,53),(0xcdbc560e294b47e632,22,55),(0x33a8ee94447fd288e,23,53),(0x25475f03a9bd14a3e7c,24,34),(0x1a0b4ccb34100c23414,24,36),(0x8875c813ab7fce8d1c,24,49),(0xa90cfbf468e209f6c2,24,51),(0x590aa05b9c75e44e74,24,52),(0x2805a7354c4f576a3e,24,53),(0x136a36e79e08eeb10c,25,26),(0x9dd157481fe99db7c,25,29),(0x1dab65f7044661a290,25,35),(0x28296f53d1146efdd0,26,34),(0x3755089c2d6896b7b8,26,36),(0x81d8fbd3ea860d8afe,26,44),(0x36f5d919edb0fd89ce,26,49),(0x346fcd26c19e20f628,26,52),(0x37bd0b6ac5df6ea1ee,27,51),(0x45a4c10dfeac82fd4,28,40),(0x14f1bee2881ac181c,29,29),(0x76f34e5dc25ffa5374,29,34),(0xf925c06709bb8f6bf8,29,36),(0x2474cc6466ace3baa,29,40),(0x209245204b0cc3796c,29,43),(0x152a34b90e74a0ffe38,29,49),(0x3ab10caba4e742795a,29,51),(0xd3f83e6f35fab98c64,29,55),(0x18b1b1fc13ee46cce0,31,46),(0x6b3b554352eea43942,32,49),(0x5f082f5452521c108,33,40),(0x8118c42e8a47e4f8e6,33,44),(0x10feeecb5eba80b186,35,42),(0x36b59b9805e51e21934,35,44),(0x1e68e2be2a7cfe9f8d0,36,46),(0xd87c6a83751503f912,36,51),(0x9d7a31d65103c0ccb,40,46),(0x50daadc1112061f64,40,51),(0x5721d3fcd4d7dacb9,40,54),(0xae1f3fce124c4b57,42,43),(0x19817f25e2e423ea7e,42,46),(0x516dacd0bb9fe8af8e,43,48),(0x1497494a3bab529945d,43,49),(0x170daab2df85181d976,44,44),(0x61ba3ab06229b95ef0,44,46),(0x2111b35354fa9c6d73e,46,49),(0x29bc6fc5545404aec0,46,52),(0xd67d2a7833ee6780e,48,51),(0x961afa73cc99d9da93,49,53),(0x423fae1c1c4464c916,51,52),(0xba49245fb86fa262e1,51,55),(0x423fae1c1c4464c916,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2760 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2760

namespace W113Vega13.C00.N2763
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2763
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2763.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xdd575631677858ae325f2,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020136020a020706]⟩,⟨2,0xd1cd301fed0d7f23219a8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x10934095516dfd4253e94a,0x1000200110100,[.raw 2 0x1fff5df 10 0x1350201310209020706]⟩,⟨2,0x18888f966e7bee02abad5a,0x111001020011,[.raw 2 0x357dff5 10 0x136020a04012c020704]⟩,⟨2,0x1581c8e6928abece054f2e,0x110101010021,[.raw 2 0x35dddfd 10 0x1360224020a06013202]⟩,⟨2,0x50a3969be3d1b2ccb75ec,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x149443f6056e550f30a7ea,0x101001020011,[.raw 2 0x377dff5 10 0x13602012c020a020706]⟩,⟨2,0x39f84b126c9a4035fb5b6,0x1001010110120,[.raw 2 0x1f775df 14 0x13601350132020a02070a013102]⟩,⟨2,0xa9bcc23a66e28dee92a26,0x1010110101120,[.raw 2 0x1dd775f 10 0x1320224020a06013602]⟩,⟨2,0xd3d8cce7aaa14df2f08,0x1010110121100,[.raw 2 0x1dd775f 10 0x12c020a020706013602]⟩,⟨2,0xecd17a4e106f4c67cd37e,0x110101210001,[.raw 2 0x35dddfd 27 0x23350a340a3314312d2e02283c22022108200a1d04193c17013202]⟩,⟨2,0xb8c199218671c391bbf8,0x110101001021,[.raw 2 0x35ddf7d 14 0x13102013601350132020a02070a]⟩,⟨2,0xb19a7b32657a4ad9d7a48,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x106ec03a8aae754c83fa4e,0x110102000110,[.raw 2 0x35dffd7 10 0x1300201340207020306]⟩,⟨2,0x12c4d86503d8ed24cc1a3e,0x1102111000,[.raw 2 0x3f5f57f 8 0x13302012e020c04]⟩,⟨2,0x70e989d531f99e8b0e5ce,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13302012e0222020c06]⟩,⟨2,0xf39b903118a957ada934,0x110102001110,[.raw 2 0x35dff57 8 0x12f020134020704]⟩,⟨2,0x4c3ff1136837171d9b816,0x1001012110001,[.raw 2 0x1f775fd 8 0x134020704012f02]⟩,⟨2,0x1cd8ef335513aa76bceb6,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13402012f0222020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2763.length) := [(0x265334651e432e1fe103e,3,39),(0x20d1380f370c178b5e936c,4,40),(0xee0684007185cf33dc136,7,40),(0x138dde372eb3cba0cbe15c,10,40),(0x118c4a52a180e33db4e286,10,42),(0x194bdf91cb4256427de908,13,14),(0x20bd6448a6b47674432c,13,40),(0x16e0c195edd8c9fa3dde0a,13,44),(0x66bd3dbf9039956578acb8,13,49),(0x31354184e4d297e6a37d18,13,52),(0x39eb7e1ae6b788ca5fb4,14,32),(0x125e32cee0ea29ec6fa5a6,14,46),(0x14d0c68176e832b3f4baf6,14,47),(0x2de721ee2008c0b7447cce,15,43),(0x174d4b63fa75a9962600d4,15,44),(0xa2d5291a29e5e7178ac4a,15,49),(0x44b387e61240a9a86d0bb8,15,54),(0xfdf5aa8de27abe2a2041e,16,43),(0x101cf30e6ae0f0faf58d26,16,46),(0x302cb42f878e653e3761fe,17,53),(0x58b5353883dc98a354c8c0,18,35),(0xb0181a9b81a8ed129012,18,44),(0xa17b84f99ea812d00fe40,20,34),(0x37a655099e2c47ee0555f4,20,35),(0x2ae1160c9b7f672296e844,20,46),(0x5376145dc14ae127130290,20,51),(0xfce394b8eee161f2afbce,20,54),(0x66cf86b0954903635f5fc,22,22),(0x9b5271013c00fc7ddeb6,22,39),(0x7e6a497ee47c61307503c,22,50),(0x2e00cd053796ef3ff48ee2,23,43),(0x20eb4840f4e5d04087f06,24,40),(0x366a2b77f517a8d918a678,24,46),(0x7c6badcefe1ea228cce92,24,51),(0x2e6f2c5e57dc7041bfcd2,25,40),(0x2a44186f6bceb711e175a,25,43),(0x75ba46bacd29210061ea1a,25,54),(0x3185c4f3f1a69aa38472b8,26,35),(0x14f68541142051b4dd18ee,26,53),(0x152f1bc1400f657db69f56,27,46),(0x49830d3ae75306a8dc3d56,27,51),(0x62c7189d137bfc47c58b92,28,49),(0xb4527f95eda214dd97704,29,29),(0x38ce5537a44da4fe02c294,29,46),(0x7c9faac03500cc8095722,29,51),(0x420283e7db513bf3512,30,49),(0x16af69bc0c57f24848514,31,40),(0x2a1fb62eab0e13fb45de44,32,49),(0x12ef83bbdb412d085df58c,32,54),(0x267afbc99f239ee5168282,33,43),(0x6839ad5706df955ebf40ac,33,46),(0x336c8cc3727441a1600946,33,49),(0x4a4b4c0dc02779895bece2,33,53),(0x3b16c8c9e14c82e7ab164e,33,54),(0x4511ba324cec93c767e58,34,41),(0x2af74fdc28779c1381a5e,35,39),(0x5c87c20590a6789fae097,38,49),(0x804d2152f95fa6b218d5,38,52),(0xb4c2561903f480f8ca9f1,38,53),(0x87ba2d833984e8127b6,39,49),(0x5e6725880545c64ecbc5,39,50),(0x526d20d47b1c7a0c7765,39,51),(0x513ca56167f3eae7e69d,40,40),(0x871e6b1d3ee427433ed8f,40,44),(0xfba48e9df4d936a5c865f,40,46),(0x5b9616720a595fbc935e0,40,51),(0x52105a9a2a0e0fd511b38,40,53),(0x19b44e2322ff604b05d63,41,43),(0xa670cfd7e7c2122cdeda8,42,46),(0x3e06caefb532c9756daf8,42,53),(0x6a4c428e173853d39bbf5b,45,54),(0x4dec5b73a1daf443552dba,51,51),(0x2012e32e02103c9697789e,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2763 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2763

namespace W113Vega13.C00.N2765
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2765
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2765.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x7565c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x30207,0x1000200110100,[.raw 2 0x1fff5df 10 0x1350201310209020706]⟩,⟨2,70540,0x1001010111200,[.raw 2 0x1f7757f 27 0x1370219350a341e310a300f2e0a2b0221021d081b0416040e3217]⟩,⟨2,41538,0x1001010111201,[.raw 2 0x1f7757d 8 0x137020004013002]⟩,⟨2,34859,0x110101000210,[.raw 2 0x35ddff7 8 0x130020137020004]⟩,⟨2,2272,0x1001010201110,[.raw 2 0x1f77f57 27 0x1320223350a340a3314312d2e02283c22022108200a1d04193c17]⟩,⟨2,62598,0x110102001110,[.raw 2 0x35dff57 8 0x12f020134020704]⟩,⟨2,0x19948,0x110101210001,[.raw 2 0x35dddfd 27 0x23350a340a3314312d2e02283c22022108200a1d04193c17013202]⟩,⟨2,5430,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2765.length) := [(22380,0,0),(43650,0,1),(44168,0,2),(44227,0,3),(44571,0,4),(44333,0,5),(44900,0,6),(44042,0,7),(44475,0,8),(43734,0,9),(44592,0,10),(44135,0,11),(44476,0,12),(22855,1,1),(44058,1,2),(44897,1,3),(44731,1,4),(44307,1,5),(43832,1,6),(44828,1,7),(44505,1,8),(44840,1,9),(44076,1,10),(44161,1,11),(43892,1,12),(21848,2,2),(44097,2,3),(44433,2,4),(44243,2,5),(45247,2,6),(42980,2,7),(44964,2,8),(44770,2,9),(44254,2,10),(44351,2,11),(44126,2,12),(22047,3,3),(44888,3,4),(44426,3,5),(43828,3,6),(44839,3,7),(44609,3,8),(44449,3,9),(44161,3,10),(43902,3,11),(44281,3,12),(0x790c6e,3,34),(0x23ae2,3,40),(0x127df9,3,53),(22430,4,4),(44280,4,5),(44415,4,6),(45059,4,7),(44018,4,8),(43167,4,9),(44721,4,10),(43878,4,11),(44217,4,12),(80021,4,40),(0x1bd99,4,53),(22148,5,5),(44632,5,6),(44054,5,7),(44331,5,8),(44394,5,9),(44349,5,10),(44454,5,11),(44417,5,12),(21439,6,6),(45791,6,7),(44006,6,8),(44178,6,9),(44300,6,10),(44419,6,11),(45082,6,12),(21423,7,7),(44707,7,8),(44076,7,9),(44322,7,10),(44031,7,11),(44084,7,12),(0xa5fc5f,7,34),(0x1e18d3,7,46),(0x1e67ae,7,51),(0x237dd9,7,52),(21826,8,8),(44038,8,9),(44409,8,10),(44784,8,11),(44793,8,12),(22912,9,9),(43984,9,10),(45219,9,11),(44230,9,12),(0x612657,9,35),(0xd876f,9,49),(22166,10,10),(44145,10,11),(44646,10,12),(0x2293f,10,40),(0x54fcd5,10,49),(0x4e5541,10,50),(0x41d9a0,10,53),(22190,11,11),(44045,11,12),(21872,12,12),(0x3ebd66,12,35),(0x3c7cd,13,34),(0x1adb9,13,35),(20732,13,40),(0x5ce47,13,51),(0x1c338,13,52),(0x72201,13,53),(0x29607,13,54),(0x37663,16,51),(48732,19,43),(0x2d6e6,20,43),(0xad666,24,51),(54000,25,43),(138,28,43),(0x9b0f6,29,34),(0x91418,29,35),(24611,29,40),(0x6ecf2,29,49),(36618,29,51),(0x1e0f5,29,54),(9713,30,43),(8295,32,40),(65606,33,43),(89112,34,35),(0xed7d0,34,46),(0x197c8a,34,49),(0xada2f,34,51),(45007,35,40),(0x114cb0,35,50),(0x15ace6,35,52),(0x4139c3,35,53),(0x33920,35,55),(0xc93aa,36,43),(0xe3cbb,36,51),(0xab530,37,46),(70588,39,46),(6188,39,55),(12507,40,43),(36558,40,46),(3307,40,47),(31932,40,55),(31793,41,43),(12844,41,51),(0x18b2cb,43,44),(0x10a0e2,43,49),(0x7e578,43,51),(80526,43,54),(0x41cc2,45,51),(0x62053,45,55),(36103,46,46),(0x4e2113,46,49),(0xc08a7,46,50),(0x4f58f,48,54),(0x277ea7,49,51),(0x109448,49,52),(0x194025,49,55),(47512,50,51),(0x69262,50,55),(0xad76c,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(78975,![0,2,-2,2,4,-1,0,1,-1,-4,0,-2,1]),(138,![2,24,-19,18,40,-6,-3,12,-6,-36,2,-18,9]),(1151,![8,-6,18,-13,4,7,-40,37,-4,3,-4,0,14]),(1708,![14,2,-1,-40,12,15,-6,-29,-15,-14,4,8,7]),(67962,![0,2,-2,2,4,-1,0,-2,-2,-2,-1,0,4]),(1435,![1,-21,24,-16,-39,11,4,16,17,21,11,-4,-40]),(1405,![25,-40,4,-13,8,2,11,-3,2,-32,13,-7,11]),(1662,![7,6,34,27,-24,-1,-11,26,-40,-20,11,25,11])]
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
theorem conclusion : AffineWireTree.Solves t2765 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2765

namespace W113Vega13.C00.N2766
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2766
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2766.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x214c6ced4300e1ba8,0x1000200110100,[.raw 2 0x1fff5df 10 0x1350201310209020706]⟩,⟨2,0x3463dadb654c1d4c,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201370209020706]⟩,⟨2,0x31081767bc4df66fa,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xe49787acdb57b34a,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x1cad095b53ae64f8e,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020f370a360a3305250a23061906160215020e040d1e15]⟩,⟨2,0x5065bb3ea732d4f6,0x1000210110100,[.raw 2 0x1ff75df 10 0x1350207040131020904]⟩,⟨2,0x232972d363f831346,0x1000210111100,[.raw 2 0x1ff755f 10 0x12c0207040137020904]⟩,⟨2,0xa77b967e89d4dafc,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x116029c686b8397c4,0x1001010111120,[.raw 2 0x1f7755f 8 0x132020404013702]⟩,⟨2,0x8cddd14c237fb81c,0x110102001110,[.raw 2 0x35dff57 8 0x12f020134020704]⟩,⟨2,0x73acda5018809770,0x1001010101120,[.raw 2 0x1f7775f 8 0x132020137020404]⟩,⟨2,0x419a9eed3eb875120,0x110101010021,[.raw 2 0x35dddfd 8 0x137020404013202]⟩,⟨2,0xcf8deefdcfb6e0e4,0x1001010201110,[.raw 2 0x1f77f57 27 0x13202143719350a340a33232e02283c2206210820061d04193c17]⟩,⟨2,0xa60b974ca6685222,0x110101210001,[.raw 2 0x35dddfd 27 0x143719350a340a33232e02283c2206210820061d04193c17013202]⟩,⟨2,0x7c8d2b52825866be,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013302]⟩,⟨2,0x94949d1369f94410,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013302]⟩,⟨2,0x10a6b9200463ece76,0x1011011200011,[.raw 2 0x1d75ff5 25 0xf370a360a3305250a23061906160215020e040d1e15012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2766.length) := [(0x1875fdff0951b7698,3,25),(0x28b88a49fcc88358e,3,40),(0x46c88a6963a99eed04,3,44),(0x10eb2ddb5095562eea,3,49),(0x1f81ab8e98464efca,4,40),(0x3f9e95a52e288ec00,7,24),(0x433622227669a8da2,7,53),(0x40e4200b215127bb0,10,40),(0x88f08ca7d2dfc5d7c,10,55),(0xfcff48262032e390,13,13),(0x69bf314df1feea6d0,13,25),(0x4cd7dc74c3d34800,13,26),(0x3f6a981014b76b080,13,34),(0xbccd78844a3d412e4,13,43),(0x1418639b43ffd670cc,13,44),(0xa2f2d6819792f5f7e,13,49),(0x122ed4d9e7bd70744,13,55),(0x3924b567023c6f94c,14,14),(0x10fa41c8b4c3c138dc,14,35),(0x11106acf060daab4,14,46),(0x28e7e9d03c4c593dc,14,48),(0x10e3983c140fa6f40,15,44),(0x38f918f45a8fab3b4,17,43),(0x23e222a9b123540b4,18,35),(0xa1cb3b0ddf6721b4,18,43),(0x707ce318b550456d4,18,46),(0x334010d04733cd612,20,51),(0x1f3f406808d833b34,21,51),(0x974ef585dfa537d5c,22,35),(0xc4425c3577048b0,22,39),(0x156a0ea32180e098,22,40),(0x6e1328fce3f6b8c0a,22,46),(0x1113ff2ee5499c170c,22,50),(0x14e18a3737907ec32,22,51),(0x12258765278b31408,22,54),(0xe7fa80803fe463724,22,55),(0xb71e405876b97f35c,23,35),(0x3ff6e5e137c754680,24,35),(0x2cdc82138992b63c,24,39),(0xb281875bc8c21130,24,40),(0x4028e82ea72c21716,24,54),(0x15ed4a3dd37ea4d080,24,55),(0x74ac3b3e4b90809a,25,44),(0xdf00e69e7092a8da,25,51),(0x43993333dd2744c4e,27,51),(0x202d0bde374554fc,29,40),(0x1237bf04c636ee5e8,29,51),(0x14e1f028ade539e30e,29,55),(0x6f71502b15b8602,31,43),(0x1a041953711803b6,31,46),(0x83c70be951b76bfaa,32,50),(0x18a735a08579f6f592,32,55),(0x3bbdd0f49c018b194,33,35),(0x22f658f0031549a0,33,40),(0x1bb16f800fcf97ed2a,35,44),(0x9fe93eb30b7253040,35,52),(0x797c2a24e6542ac4,38,50),(0x4be123586368217e,39,43),(0x4585d349bf717a85,39,46),(0xabb778b27c10aeae,40,43),(0x4ac8143f570e4a67,40,46),(0xbaccc3253b0f9983,40,52),(0x74c9253de4ee07fc,42,46),(0x30c0464e664ec910,42,51),(0x16182acebdcb9baf9a,43,43),(0xb46dfb577289b754,43,50),(0x24ae563bf6e090c5c2,44,44),(0xb50695abb577318c4,44,45),(0x288e81692372d25b81,46,49),(0x28c998fa9bccf8a901,46,54),(0xc56c56e58e4ce91bc,51,51),(0xc7b16736dcfcfd101,52,55),(0xd5145219f02b44798,53,54)]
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
theorem conclusion : AffineWireTree.Solves t2766 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2766

namespace W113Vega13.C00.N2768
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2768.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 3 → CachedRows.Data := ![⟨2,0x4dd2ab45ec5a575cf504e6d2748,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xc1eadb975d4c9ac607466fc0d4,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x26e955a2f62d2bae7a8273693a4,0x110201000110,[.raw 2 0x35fdfd7 8 0x130020136020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2768.length) := [(0x11129d18c4ad61830918634a308,3,24),(0xb458e3d854e6411785ed4d75d0,10,16),(0x2a5fceebac49f1c9e027e7b05910,10,34),(0x3f301cbe7ab87bc712423489aed8,10,36),(0x8166175a974b6f6eadd7ba5f64,10,40),(0x237c481eaa7ddb46edc4dd092a0,10,49),(0x142c1d5b6595fe4a7014cc67e988,10,50),(0x1051afb72e647fcc5fa8481bed40,10,54),(0xa02a49d204bd0895941d9c874f8,12,35),(0x9256e95447ab629d609bf2079c8,12,53),(0xfc3166902212d1a2abfe16b7e60,13,35),(0x9d88e01cbb1522f8cb95d2ea090,13,44),(0x19d09a2c452fd0865f0945f454,13,45),(0x281ca1f098fd3a19f880b6afdc,13,48),(0x111260ea9e8a4db5d3c1676e900,13,51),(0x17f268f80b5d6550da2212592c,13,52),(0x1ce7375e1e32b2875ea8bb60a7c,14,53),(0x1fcba0f96e6146620454830490,16,22),(0x126712a6bd1671cd64f3ea2e760,16,29),(0x751381fbec5095a5480071730e,16,43),(0x28c655c83d74d4b3abebb40ffa8,20,35),(0x14bcc743afe16df3f605367fbec,20,43),(0xae30f5199c7b00dc47b6b0dd90,20,53),(0x1a60cd219f3d822b4415d1c4878,22,24),(0x8884334dc0cb8dbf23faffd68,22,40),(0x5024dac61373adb84e5cb10a14,22,43),(0x2a56556ccee761e095edbca6420,22,48),(0x22aa444e3e11afc2dab42fffb24,22,49),(0x2fcc6b7ef808d9f4bc70d38ce4,23,53),(0x13405054583790b6e5002e3e1808,24,34),(0x1c58cbdcf9006b84b912e00da80,24,35),(0x2e2764720bcab43811a8f91638,24,40),(0x15b7077bcf1d45b9d386ebc3d08,24,44),(0x57f794c5b8c32cd29db43a359b0,24,49),(0x1e1c790b7c82ff2a658a979c5e4,25,51),(0x4634c6a707ce44b0cff3a8310,29,39),(0x1be5bd84fa4c115f7000f19a5c,29,40),(0x50a26fc656801965e3bc2c1a68,29,45),(0x42c0ee306b9e10fc572df721de4,29,48),(0x669bc0eb8260c523a3ae5e5aed0,29,49),(0x18bd3aa8808d5e850c8a3fe67384,34,43),(0x3846c730445bb6db912ef96081c0,34,46),(0x3af0bfbb712cbc5b83b8f97b40c,34,51),(0x24e503add2a7859a3eff2deb5620,34,52),(0x23a21cc796008e45c632d74ee0,35,39),(0x1537989b0fd46cdd5c8ee61528c4,35,44),(0x1a3adcecdb3e9a32d94ad070ec08,35,48),(0x212302ebb1f4b64af4aa44bb8bb4,35,49),(0x1543e69ddf1d29d2ac38280e4b28,35,50),(0xc1c43cdb15da3c8be09d956e770,35,54),(0x1033fdd08839c2070ecff2e20ffe,36,43),(0x7535bd96d5ee19f874695ff6654,36,51),(0x6a2262f49194b7e19b2ac44f82,39,46),(0x65be7f9f8ab4ed75f62ca9a962,39,53),(0x815277ff5c1f74d1bca70f0a34,40,43),(0xbc07be5ea012fd654b546311a4,40,46),(0x541b9357a0b25d6662a8e70546,40,51),(0x63626e691b3d11e267bfa40036,40,52),(0x3785c8d378d7d645b91fd7df0e,40,53),(0x59d143a8e1dea9ff6ac7091c04,42,53),(0xc60dbca8b0731075cfc6ae765ac,43,44),(0x465bb47985a279649d2a31e615d,43,45),(0xabbd43061c7b91c573b959b58ab,43,49),(0x7529f84eb5cee40b9ad475907f1,43,50),(0xcf9bbd0a79ee0fc626c565616d,43,54),(0x808f2bae7a7a125cf2a608d8858,44,44),(0xa15e3adc16143b9f69c16b90da,45,45),(0x15967872cdf86891b820af4586e,45,48),(0x1c968d360efa5bb4d7875b30fd32,46,49),(0x486c16e0bd73d449b0c23e15b9c,46,50),(0x2cf794fdce104c873aa7ebf1b08,47,50),(0xb0bb8ea2bd6b0b3beedda23bca,48,48),(0x83f10160cac17fe040b6fe4ccd4,48,50),(0x369415cf65dd490e6bbbc56dd4e,49,51),(0x4e402015ce5f3aa80dddfc841e,49,52),(0xa21ca98a7ca8577ff1d8d1ea20,50,53),(0x342798500c3cf3c66285d450aec,51,54),(0x42cb6da91787ed87c50879c442,52,53),(0xfdd6fff009883f1e789bdc541c8,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5e04e9e01a9f6dff8e12dcdf8,![3,-2,1,4,1,-2,-2,2,3,-4,1,-2,-1]),(0x14ef78c7b56baa69c4df7cedb30,![1,-1,4,-3,-4,0,0,2,1,3,-2,-1,-3]),(0x605d0e4cc1aa605e94709b9ce8,![2,1,0,-2,-2,0,1,2,-4,1,1,0,2]),(0xa3894b81471fbc44b6f4b3f30,![24,13,-3,-15,-19,-2,7,16,-40,6,13,3,21]),(0x3f8fd6f8bb002b00ae28eaae28,![0,2,1,1,-2,0,1,-4,-1,0,-1,1,2]),(0x50cf8243ed05e6b6e7d20af2b8,![3,-4,-1,3,2,0,-2,1,-2,0,0,2,4]),(0x9bd7b99ed941216305d1d560,![6,9,29,-20,-5,-23,-13,14,-2,-30,-4,40,-6]),(0x5f3a88c9d8eff56bb975fbda70,![3,2,3,-2,-4,1,-3,-3,-1,2,-1,2,-1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2768 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2768

namespace W113Vega13.C00.N2769
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2769
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2769.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x9c770,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c02053605350534052e052b021d021b02180216020e0f15]⟩,⟨2,80125,0x111011000211,[.raw 2 0x3575ff5 25 0x53605350534052e052b021d021b02180216020e0f15012c02]⟩,⟨2,56279,0x110201001011,[.raw 2 0x35fdf75 19 0x13102053605340a240a22021d0618020e0a0f]⟩,⟨2,48430,0x110102000110,[.raw 2 0x35dffd7 12 0x1300201350134012c020708]⟩,⟨2,48540,0x110102001110,[.raw 2 0x35dff57 8 0x12f020134020704]⟩,⟨2,0x1c1c4,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013302]⟩,⟨2,10607,0x110110201110,[.raw 2 0x35d7f57 31 0xf3605350a31052b3222041f061e041d021a061802140410020f2d1b013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2769.length) := [(8480,0,0),(17799,0,1),(17833,0,2),(17761,0,3),(18309,0,4),(18238,0,5),(18218,0,6),(17413,0,7),(18504,0,8),(18620,0,9),(17716,0,10),(18144,0,11),(16732,0,12),(65165,0,40),(0x18db54,0,48),(9122,1,1),(17756,1,2),(18038,1,3),(18324,1,4),(17979,1,5),(17939,1,6),(18080,1,7),(17911,1,8),(17739,1,9),(18173,1,10),(17825,1,11),(17815,1,12),(9065,2,2),(17770,2,3),(17670,2,4),(18042,2,5),(18062,2,6),(17772,2,7),(18124,2,8),(18347,2,9),(17901,2,10),(18243,2,11),(17737,2,12),(8977,3,3),(18276,3,4),(18054,3,5),(18040,3,6),(17934,3,7),(17996,3,8),(18045,3,9),(17981,3,10),(17891,3,11),(17777,3,12),(9162,4,4),(17906,4,5),(17873,4,6),(18472,4,7),(17617,4,8),(17420,4,9),(18296,4,10),(17554,4,11),(18545,4,12),(0x39411b,4,34),(0x1b715,4,40),(66871,4,49),(8938,5,5),(17930,5,6),(18057,5,7),(17876,5,8),(17824,5,9),(17971,5,10),(17969,5,11),(18240,5,12),(8964,6,6),(18078,6,7),(17915,6,8),(17851,6,9),(17979,6,10),(17965,6,11),(18267,6,12),(8901,7,7),(18156,7,8),(18043,7,9),(17908,7,10),(17878,7,11),(17397,7,12),(8918,8,8),(17841,8,9),(18040,8,10),(18080,8,11),(18557,8,12),(8953,9,9),(17895,9,10),(18141,9,11),(18582,9,12),(8976,10,10),(17892,10,11),(17687,10,12),(41773,10,24),(9109,11,11),(18103,11,12),(0x2987c5,11,52),(8298,12,12),(0x2fa72,12,52),(0x747afb,12,53),(0x6cc766,12,54),(17330,13,13),(69343,13,25),(0xb4af9,13,34),(0x25a308,13,44),(0x2d26e,13,52),(0x591fc,14,54),(65268,20,29),(0x51f13,20,43),(47863,20,54),(0x2019d,22,24),(6655,22,39),(21317,22,40),(28784,22,42),(0x77a16,22,49),(0xdc18b,22,50),(0x340be,23,34),(38867,24,29),(0x4d173,24,43),(0x87df1,24,49),(0x9512a,24,51),(0xce6cd,24,54),(0x51971,25,34),(0x23e15,25,44),(9502,26,40),(0x8d385,26,49),(0x328e8,26,50),(99340,28,49),(0x8a6db,29,36),(92191,29,37),(7414,29,40),(0xfc7e1,29,49),(0xb2dda,29,50),(0x85e97,32,49),(0xd157e,33,34),(0x34c738,34,36),(95150,34,38),(0x19b994,34,43),(0x1e4143,34,44),(0x13ef47,34,46),(0x5d134,34,52),(0xb8abc,34,54),(0x112360,36,43),(33846,36,51),(70740,36,52),(0x26f7df,36,53),(22884,39,43),(50048,39,46),(22206,39,54),(11969,40,44),(50069,40,51),(21410,41,52),(10721,42,43),(0x1aff6,43,44),(0x64aad,43,48),(0x1c1ab3,43,49),(0xfec07,43,50),(0x5f1d92,44,44),(0x1b69b,44,45),(0x9588b,44,54),(0xc5953,45,52),(0x186278,46,48),(0x42765,46,49),(0x11b103,48,51),(0x46938,48,52),(0x3fdf2,49,51),(0x19c996,49,52),(0x100bfd,49,53),(0x240547,49,54),(0xaf836,50,52),(0x4897a,50,54),(0x271d5,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1477,![10,-24,24,-10,-40,1,1,-14,10,26,-12,23,1]),(83927,![2,-1,0,-2,-2,1,1,3,4,-1,0,-4,-2]),(2040,![36,4,9,7,-15,-9,-9,16,-17,-19,6,-4,40])]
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
theorem conclusion : AffineWireTree.Solves t2769 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2769

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve2769 : AffineWireTree.Solves t2769 goal := N2769.conclusion
theorem solve2768 : AffineWireTree.Solves t2768 goal := N2768.conclusion
theorem solve2767 : AffineWireTree.Solves t2767 goal := AffineWireTree.combine t2767 l2767 goal solve2768 solve2769
theorem solve2766 : AffineWireTree.Solves t2766 goal := N2766.conclusion
theorem solve2765 : AffineWireTree.Solves t2765 goal := N2765.conclusion
theorem solve2764 : AffineWireTree.Solves t2764 goal := AffineWireTree.combine t2764 l2764 goal solve2765 solve2766
theorem solve2763 : AffineWireTree.Solves t2763 goal := N2763.conclusion
theorem solve2762 : AffineWireTree.Solves t2762 goal := AffineWireTree.combine t2762 l2762 goal solve2763 solve2764
theorem solve2761 : AffineWireTree.Solves t2761 goal := AffineWireTree.combine t2761 l2761 goal solve2762 solve2767
theorem solve2760 : AffineWireTree.Solves t2760 goal := N2760.conclusion
theorem solve2759 : AffineWireTree.Solves t2759 goal := N2759.conclusion
theorem solve2758 : AffineWireTree.Solves t2758 goal := AffineWireTree.combine t2758 l2758 goal solve2759 solve2760
theorem solve2757 : AffineWireTree.Solves t2757 goal := N2757.conclusion
theorem solve2756 : AffineWireTree.Solves t2756 goal := AffineWireTree.combine t2756 l2756 goal solve2757 solve2758
theorem solve2755 : AffineWireTree.Solves t2755 goal := N2755.conclusion
theorem solve2754 : AffineWireTree.Solves t2754 goal := N2754.conclusion
theorem solve2753 : AffineWireTree.Solves t2753 goal := N2753.conclusion
theorem solve2752 : AffineWireTree.Solves t2752 goal := N2752.conclusion
theorem solve2751 : AffineWireTree.Solves t2751 goal := AffineWireTree.combine t2751 l2751 goal solve2752 solve2753
theorem solve2750 : AffineWireTree.Solves t2750 goal := N2750.conclusion
theorem solve2749 : AffineWireTree.Solves t2749 goal := AffineWireTree.combine t2749 l2749 goal solve2750 solve2751
theorem solve2748 : AffineWireTree.Solves t2748 goal := N2748.conclusion
theorem solve2747 : AffineWireTree.Solves t2747 goal := AffineWireTree.combine t2747 l2747 goal solve2748 solve2749
theorem solve2746 : AffineWireTree.Solves t2746 goal := AffineWireTree.combine t2746 l2746 goal solve2747 solve2754
theorem solve2745 : AffineWireTree.Solves t2745 goal := AffineWireTree.combine t2745 l2745 goal solve2746 solve2755
theorem solve2744 : AffineWireTree.Solves t2744 goal := AffineWireTree.combine t2744 l2744 goal solve2745 solve2756
theorem solve2743 : AffineWireTree.Solves t2743 goal := AffineWireTree.combine t2743 l2743 goal solve2744 solve2761
theorem solve2742 : AffineWireTree.Solves t2742 goal := N2742.conclusion
theorem solve2741 : AffineWireTree.Solves t2741 goal := N2741.conclusion
theorem solve2740 : AffineWireTree.Solves t2740 goal := N2740.conclusion
theorem solve2739 : AffineWireTree.Solves t2739 goal := AffineWireTree.combine t2739 l2739 goal solve2740 solve2741
theorem solve2738 : AffineWireTree.Solves t2738 goal := AffineWireTree.combine t2738 l2738 goal solve2739 solve2742
theorem solve2737 : AffineWireTree.Solves t2737 goal := N2737.conclusion
theorem solve2736 : AffineWireTree.Solves t2736 goal := N2736.conclusion
theorem solve2735 : AffineWireTree.Solves t2735 goal := AffineWireTree.combine t2735 l2735 goal solve2736 solve2737
theorem solve2734 : AffineWireTree.Solves t2734 goal := AffineWireTree.combine t2734 l2734 goal solve2735 solve2738
theorem solve2733 : AffineWireTree.Solves t2733 goal := N2733.conclusion
theorem solve2732 : AffineWireTree.Solves t2732 goal := N2732.conclusion
theorem solve2731 : AffineWireTree.Solves t2731 goal := AffineWireTree.combine t2731 l2731 goal solve2732 solve2733
theorem solve2730 : AffineWireTree.Solves t2730 goal := N2730.conclusion
theorem solve2729 : AffineWireTree.Solves t2729 goal := N2729.conclusion
theorem solve2728 : AffineWireTree.Solves t2728 goal := AffineWireTree.combine t2728 l2728 goal solve2729 solve2730
theorem solve2727 : AffineWireTree.Solves t2727 goal := N2727.conclusion
theorem solve2726 : AffineWireTree.Solves t2726 goal := N2726.conclusion
theorem solve2725 : AffineWireTree.Solves t2725 goal := AffineWireTree.combine t2725 l2725 goal solve2726 solve2727
theorem solve2724 : AffineWireTree.Solves t2724 goal := N2724.conclusion
theorem solve2723 : AffineWireTree.Solves t2723 goal := AffineWireTree.combine t2723 l2723 goal solve2724 solve2725
theorem solve2722 : AffineWireTree.Solves t2722 goal := N2722.conclusion
theorem solve2721 : AffineWireTree.Solves t2721 goal := AffineWireTree.combine t2721 l2721 goal solve2722 solve2723
theorem solve2720 : AffineWireTree.Solves t2720 goal := N2720.conclusion
theorem solve2719 : AffineWireTree.Solves t2719 goal := N2719.conclusion
theorem solve2718 : AffineWireTree.Solves t2718 goal := AffineWireTree.combine t2718 l2718 goal solve2719 solve2720
theorem solve2717 : AffineWireTree.Solves t2717 goal := AffineWireTree.combine t2717 l2717 goal solve2718 solve2721
theorem solve2716 : AffineWireTree.Solves t2716 goal := AffineWireTree.combine t2716 l2716 goal solve2717 solve2728
theorem solve2715 : AffineWireTree.Solves t2715 goal := AffineWireTree.combine t2715 l2715 goal solve2716 solve2731
theorem solve2714 : AffineWireTree.Solves t2714 goal := N2714.conclusion
theorem solve2713 : AffineWireTree.Solves t2713 goal := N2713.conclusion
theorem solve2712 : AffineWireTree.Solves t2712 goal := AffineWireTree.combine t2712 l2712 goal solve2713 solve2714
theorem solve2711 : AffineWireTree.Solves t2711 goal := N2711.conclusion
theorem solve2710 : AffineWireTree.Solves t2710 goal := N2710.conclusion
theorem solve2709 : AffineWireTree.Solves t2709 goal := N2709.conclusion
theorem solve2708 : AffineWireTree.Solves t2708 goal := AffineWireTree.combine t2708 l2708 goal solve2709 solve2710
theorem solve2707 : AffineWireTree.Solves t2707 goal := AffineWireTree.combine t2707 l2707 goal solve2708 solve2711
theorem solve2706 : AffineWireTree.Solves t2706 goal := AffineWireTree.combine t2706 l2706 goal solve2707 solve2712
theorem solve2705 : AffineWireTree.Solves t2705 goal := AffineWireTree.combine t2705 l2705 goal solve2706 solve2715
theorem solve2704 : AffineWireTree.Solves t2704 goal := AffineWireTree.combine t2704 l2704 goal solve2705 solve2734
theorem solve2703 : AffineWireTree.Solves t2703 goal := N2703.conclusion
theorem solve2702 : AffineWireTree.Solves t2702 goal := N2702.conclusion
theorem solve2701 : AffineWireTree.Solves t2701 goal := N2701.conclusion
theorem solve2700 : AffineWireTree.Solves t2700 goal := AffineWireTree.combine t2700 l2700 goal solve2701 solve2702
theorem solve2699 : AffineWireTree.Solves t2699 goal := N2699.conclusion
theorem solve2698 : AffineWireTree.Solves t2698 goal := AffineWireTree.combine t2698 l2698 goal solve2699 solve2700
theorem solve2697 : AffineWireTree.Solves t2697 goal := AffineWireTree.combine t2697 l2697 goal solve2698 solve2703
theorem solve2696 : AffineWireTree.Solves t2696 goal := AffineWireTree.combine t2696 l2696 goal solve2697 solve2704
theorem solve2695 : AffineWireTree.Solves t2695 goal := AffineWireTree.combine t2695 l2695 goal solve2696 solve2743
theorem solve2694 : AffineWireTree.Solves t2694 goal := N2694.conclusion
theorem solve2693 : AffineWireTree.Solves t2693 goal := N2693.conclusion
theorem solve2692 : AffineWireTree.Solves t2692 goal := AffineWireTree.combine t2692 l2692 goal solve2693 solve2694
theorem solve2691 : AffineWireTree.Solves t2691 goal := N2691.conclusion
theorem solve2690 : AffineWireTree.Solves t2690 goal := AffineWireTree.combine t2690 l2690 goal solve2691 solve2692
theorem solve2689 : AffineWireTree.Solves t2689 goal := N2689.conclusion
theorem solve2688 : AffineWireTree.Solves t2688 goal := AffineWireTree.combine t2688 l2688 goal solve2689 solve2690
theorem solve2687 : AffineWireTree.Solves t2687 goal := N2687.conclusion
theorem solve2686 : AffineWireTree.Solves t2686 goal := N2686.conclusion
theorem solve2685 : AffineWireTree.Solves t2685 goal := N2685.conclusion
theorem solve2684 : AffineWireTree.Solves t2684 goal := AffineWireTree.combine t2684 l2684 goal solve2685 solve2686
theorem solve2683 : AffineWireTree.Solves t2683 goal := AffineWireTree.combine t2683 l2683 goal solve2684 solve2687
theorem solve2682 : AffineWireTree.Solves t2682 goal := N2682.conclusion
theorem solve2681 : AffineWireTree.Solves t2681 goal := N2681.conclusion
theorem solve2680 : AffineWireTree.Solves t2680 goal := AffineWireTree.combine t2680 l2680 goal solve2681 solve2682
theorem solve2679 : AffineWireTree.Solves t2679 goal := N2679.conclusion
theorem solve2678 : AffineWireTree.Solves t2678 goal := N2678.conclusion
theorem solve2677 : AffineWireTree.Solves t2677 goal := N2677.conclusion
theorem solve2676 : AffineWireTree.Solves t2676 goal := AffineWireTree.combine t2676 l2676 goal solve2677 solve2678
theorem solve2675 : AffineWireTree.Solves t2675 goal := AffineWireTree.combine t2675 l2675 goal solve2676 solve2679
theorem solve2674 : AffineWireTree.Solves t2674 goal := AffineWireTree.combine t2674 l2674 goal solve2675 solve2680
theorem solve2673 : AffineWireTree.Solves t2673 goal := AffineWireTree.combine t2673 l2673 goal solve2674 solve2683
theorem solve2672 : AffineWireTree.Solves t2672 goal := N2672.conclusion
theorem solve2671 : AffineWireTree.Solves t2671 goal := AffineWireTree.combine t2671 l2671 goal solve2672 solve2673
theorem solve2670 : AffineWireTree.Solves t2670 goal := AffineWireTree.combine t2670 l2670 goal solve2671 solve2688
theorem solve2669 : AffineWireTree.Solves t2669 goal := N2669.conclusion
theorem solve2668 : AffineWireTree.Solves t2668 goal := N2668.conclusion
theorem solve2667 : AffineWireTree.Solves t2667 goal := N2667.conclusion
theorem solve2666 : AffineWireTree.Solves t2666 goal := AffineWireTree.combine t2666 l2666 goal solve2667 solve2668
theorem solve2665 : AffineWireTree.Solves t2665 goal := N2665.conclusion
theorem solve2664 : AffineWireTree.Solves t2664 goal := AffineWireTree.combine t2664 l2664 goal solve2665 solve2666
theorem solve2663 : AffineWireTree.Solves t2663 goal := AffineWireTree.combine t2663 l2663 goal solve2664 solve2669
theorem solve2662 : AffineWireTree.Solves t2662 goal := N2662.conclusion
theorem solve2661 : AffineWireTree.Solves t2661 goal := AffineWireTree.combine t2661 l2661 goal solve2662 solve2663
theorem solve2660 : AffineWireTree.Solves t2660 goal := N2660.conclusion
theorem solve2659 : AffineWireTree.Solves t2659 goal := AffineWireTree.combine t2659 l2659 goal solve2660 solve2661
theorem solve2658 : AffineWireTree.Solves t2658 goal := AffineWireTree.combine t2658 l2658 goal solve2659 solve2670
theorem solve2657 : AffineWireTree.Solves t2657 goal := N2657.conclusion
theorem solve2656 : AffineWireTree.Solves t2656 goal := N2656.conclusion
theorem solve2655 : AffineWireTree.Solves t2655 goal := AffineWireTree.combine t2655 l2655 goal solve2656 solve2657
theorem solve2654 : AffineWireTree.Solves t2654 goal := N2654.conclusion
theorem solve2653 : AffineWireTree.Solves t2653 goal := N2653.conclusion
theorem solve2652 : AffineWireTree.Solves t2652 goal := N2652.conclusion
theorem solve2651 : AffineWireTree.Solves t2651 goal := AffineWireTree.combine t2651 l2651 goal solve2652 solve2653
theorem solve2650 : AffineWireTree.Solves t2650 goal := AffineWireTree.combine t2650 l2650 goal solve2651 solve2654
theorem solve2649 : AffineWireTree.Solves t2649 goal := AffineWireTree.combine t2649 l2649 goal solve2650 solve2655
theorem solve2648 : AffineWireTree.Solves t2648 goal := AffineWireTree.combine t2648 l2648 goal solve2649 solve2658
theorem solve2647 : AffineWireTree.Solves t2647 goal := AffineWireTree.combine t2647 l2647 goal solve2648 solve2695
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
    have v2647 : Valid t2647 x := by
      refine push_valid 38 t2441 ⟨negLinear l2441, true⟩ x v2441 ?_
      change 0 < evalLinear (negLinear l2441) x
      rw [evalLinear_neg, e2441]
      exact neg_pos.mpr (hneg 4788 (by decide))
    exact solve2647 x (fun j => hw.nonneg _) (weights_mass w hw) v2647
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
