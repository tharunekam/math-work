import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
def t3091 := AffineClosure.positive t3090 l3090
def l3091 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t3941 := AffineClosure.negative t3091 l3091
def l3941 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t4187 := AffineClosure.negative t3941 l3941
def l4187 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4283 := AffineClosure.negative t4187 l4187
def l4283 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4284 := AffineClosure.positive t4283 l4283
def l4284 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4285 := AffineClosure.positive t4284 l4284
def l4285 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4286 := AffineClosure.positive t4285 l4285
def l4286 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t4287 := AffineClosure.positive t4286 l4286
def l4287 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t4288 := AffineClosure.positive t4287 l4287
def l4288 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4289 := AffineClosure.positive t4288 l4288
def l4289 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4290 := AffineClosure.positive t4289 l4289
def t4291 := AffineClosure.negative t4289 l4289
def t4292 := AffineClosure.negative t4288 l4288
def t4293 := AffineClosure.negative t4287 l4287
def l4293 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t4294 := AffineClosure.positive t4293 l4293
def t4295 := AffineClosure.negative t4293 l4293
def l4295 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4296 := AffineClosure.positive t4295 l4295
def t4297 := AffineClosure.negative t4295 l4295
def t4298 := AffineClosure.negative t4286 l4286
def l4298 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t4299 := AffineClosure.positive t4298 l4298
def l4299 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4300 := AffineClosure.positive t4299 l4299
def l4300 : Linear 13 := ![-1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4301 := AffineClosure.positive t4300 l4300
def t4302 := AffineClosure.negative t4300 l4300
def l4302 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t4303 := AffineClosure.positive t4302 l4302
def l4303 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t4304 := AffineClosure.positive t4303 l4303
def t4305 := AffineClosure.negative t4303 l4303
def t4306 := AffineClosure.negative t4302 l4302
def t4307 := AffineClosure.negative t4299 l4299
def l4307 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t4308 := AffineClosure.positive t4307 l4307
def t4309 := AffineClosure.negative t4307 l4307
def l4309 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,1,1,-1,1]
def t4310 := AffineClosure.positive t4309 l4309
def t4311 := AffineClosure.negative t4309 l4309
def l4311 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t4312 := AffineClosure.positive t4311 l4311
def t4313 := AffineClosure.negative t4311 l4311
def t4314 := AffineClosure.negative t4298 l4298
def l4314 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t4315 := AffineClosure.positive t4314 l4314
def t4316 := AffineClosure.negative t4314 l4314
def t4317 := AffineClosure.negative t4285 l4285
def l4317 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t4318 := AffineClosure.positive t4317 l4317
def l4318 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t4319 := AffineClosure.positive t4318 l4318
def l4319 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4320 := AffineClosure.positive t4319 l4319
def l4320 : Linear 13 := ![1,-1,-1,1,-1,1,-1,1,1,1,-1,-1,1]
def t4321 := AffineClosure.positive t4320 l4320
def t4322 := AffineClosure.negative t4320 l4320
def t4323 := AffineClosure.negative t4319 l4319
def l4323 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4324 := AffineClosure.positive t4323 l4323
def t4325 := AffineClosure.negative t4323 l4323
def t4326 := AffineClosure.negative t4318 l4318
def l4326 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4327 := AffineClosure.positive t4326 l4326
def t4328 := AffineClosure.negative t4326 l4326
def t4329 := AffineClosure.negative t4317 l4317
def l4329 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t4330 := AffineClosure.positive t4329 l4329
def l4330 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4331 := AffineClosure.positive t4330 l4330
def l4331 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t4332 := AffineClosure.positive t4331 l4331
def t4333 := AffineClosure.negative t4331 l4331
def l4333 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4334 := AffineClosure.positive t4333 l4333
def t4335 := AffineClosure.negative t4333 l4333
def t4336 := AffineClosure.negative t4330 l4330
def t4337 := AffineClosure.negative t4329 l4329
def l4337 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t4338 := AffineClosure.positive t4337 l4337
def l4338 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4339 := AffineClosure.positive t4338 l4338
def l4339 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t4340 := AffineClosure.positive t4339 l4339
def t4341 := AffineClosure.negative t4339 l4339
def t4342 := AffineClosure.negative t4338 l4338
def l4342 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4343 := AffineClosure.positive t4342 l4342
def t4344 := AffineClosure.negative t4342 l4342
def t4345 := AffineClosure.negative t4337 l4337
def l4345 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t4346 := AffineClosure.positive t4345 l4345
def t4347 := AffineClosure.negative t4345 l4345
def t4348 := AffineClosure.negative t4284 l4284
def l4348 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4349 := AffineClosure.positive t4348 l4348
def l4349 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t4350 := AffineClosure.positive t4349 l4349
def l4350 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4351 := AffineClosure.positive t4350 l4350
def l4351 : Linear 13 := ![-1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t4352 := AffineClosure.positive t4351 l4351
def l4352 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t4353 := AffineClosure.positive t4352 l4352
def t4354 := AffineClosure.negative t4352 l4352
def t4355 := AffineClosure.negative t4351 l4351
def l4355 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t4356 := AffineClosure.positive t4355 l4355
def l4356 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t4357 := AffineClosure.positive t4356 l4356
def t4358 := AffineClosure.negative t4356 l4356
def t4359 := AffineClosure.negative t4355 l4355
def l4359 : Linear 13 := ![1,-1,-1,1,-1,-1,1,-1,1,-1,1,1,1]
def t4360 := AffineClosure.positive t4359 l4359
def t4361 := AffineClosure.negative t4359 l4359
def l4361 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4362 := AffineClosure.positive t4361 l4361
def t4363 := AffineClosure.negative t4361 l4361
def l4363 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t4364 := AffineClosure.positive t4363 l4363
def t4365 := AffineClosure.negative t4363 l4363
def l4365 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t4366 := AffineClosure.positive t4365 l4365
def t4367 := AffineClosure.negative t4365 l4365
def t4368 := AffineClosure.negative t4350 l4350
def t4369 := AffineClosure.negative t4349 l4349
def l4369 : Linear 13 := ![1,-1,-1,1,-1,-1,1,-1,1,-1,1,1,1]
def t4370 := AffineClosure.positive t4369 l4369
def l4370 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t4371 := AffineClosure.positive t4370 l4370
def t4372 := AffineClosure.negative t4370 l4370
def l4372 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t4373 := AffineClosure.positive t4372 l4372
def l4373 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t4374 := AffineClosure.positive t4373 l4373
def t4375 := AffineClosure.negative t4373 l4373
def l4375 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4376 := AffineClosure.positive t4375 l4375
def t4377 := AffineClosure.negative t4375 l4375
def t4378 := AffineClosure.negative t4372 l4372
def t4379 := AffineClosure.negative t4369 l4369
def l4379 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4380 := AffineClosure.positive t4379 l4379
def l4380 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t4381 := AffineClosure.positive t4380 l4380
def t4382 := AffineClosure.negative t4380 l4380
def t4383 := AffineClosure.negative t4379 l4379
def l4383 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t4384 := AffineClosure.positive t4383 l4383
def t4385 := AffineClosure.negative t4383 l4383
def t4386 := AffineClosure.negative t4348 l4348
end W113Vega13.C00

namespace W113Vega13.C00.N4290
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4290
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4290.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x7caea47d62000013812,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360131012b06012c02]⟩,⟨2,0x295256fc95b701422378,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201360131012c06]⟩,⟨2,0x12df32b53f3d5c45b322,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b0205380f36053519310a301e2f0f2c01270a23101910163217]⟩,⟨2,0xc781abed02ef9bd975e,0x101101210000,[.raw 2 0x375ddff 33 0x131012c012b0602380636013501340133023201310430012f0423021902160919]⟩,⟨2,0x1922645ba8658d410b4,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13302012c02]⟩,⟨2,0x1bfc639ed96fd1a97b78,0x110201001011,[.raw 2 0x35fdf75 17 0x135020538052f0a2202190618020e0a0d]⟩,⟨2,0x154c93d23be253457174,0x110012001111,[.raw 2 0x35f7f55 8 0x137020304013102]⟩,⟨2,0xa95208b05ce9891409e,0x2110010001111,[.raw 2 0x35f7f55 6 0x13602013102]⟩,⟨2,0x41f5a05fef6c82fc312,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13102013602]⟩,⟨2,0x134ce7f5ec5c896eaae,0x110012000111,[.raw 2 0x35f7fd5 8 0x137020131020304]⟩,⟨2,0x2d1f3cf9d76cacf44c0,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201360131012b06]⟩,⟨2,0x3240710f00b1ac1b9bc,0x120101011000,[.raw 2 0x37ddd7f 19 0x134020538052f0a22021902180416020e0a0f]⟩,⟨2,0x122820f8b206fdb0d060,0x110101021000,[.raw 2 0x35ddf7f 19 0x134020538052f0a22041a02190218020e0a0f]⟩,⟨2,0x64b6a8de22231131a62,0x111011000021,[.raw 2 0x3575ffd 6 0x12c02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4290.length) := [(0x19f8378edf3b392d6b4,13,36),(0x9089a8940efe737a2ba,13,52),(0x45af7150245cd3830f4e,13,53),(0x124a6047bf9108c13cb8,13,54),(0x625c7650a3cfd99c3b0,14,24),(0x11c0c678628227a43d4c,14,53),(0x5468cf06dc624bafe390,15,52),(0x7c12029eaffed571454,15,53),(0x137bd83f6753114b2a7c,16,26),(0xa7ef9d3beb73c216458,16,51),(0x372baea5b3e5210e184,16,52),(0x2220da9edd4ad68697e,17,43),(0xe815a7f569fe41f6d48,18,35),(0x5ef3aa538db53c54504,18,43),(0x1b02de37b5dd79b584bc,18,49),(0x36f1996d498b0251b0fc,18,56),(0xb122d3d10a0b89e23fc,20,25),(0x27b31ad6ecf4c0aba626,20,48),(0x1c62aeaa5e52d3153432,20,52),(0x253207a0764e05c2ff88,21,36),(0x2f7d7059f84db33599c,21,53),(0x12964caccd282887608,22,39),(0xa6bc0636b9b979f181a,23,48),(0x1fd2877b272abd6aab04,24,35),(0x239b2eefc3855fe54d0,24,39),(0x341c2d5d05073ffd672,24,40),(0xdfc337e32a3d1934938,24,44),(0x3b461b899e4ac8032b5e,24,54),(0x2a91093e82b20353015c,25,29),(0x55e4b11be8a9fe064c10,25,36),(0x22810e9cd823edfa3d8,25,41),(0x37af1480c4c9911516b6,25,48),(0x22cbd711fbd7835bf620,25,49),(0x129f959b740a39ebe0f2,25,56),(0x360ba7cc2b4d1b304b54,26,34),(0x7ec7b5533c89d6915848,26,36),(0x1293ec64a80564b3d5a,26,39),(0x11d8c76a860a2b3fda8,26,40),(0x66899e46ed7e67c9650a,26,44),(0xe2667721e76911c5da2,27,44),(0xf075d2b0e79383e72c8,29,43),(0x12b71ce5b281f8da1fc6,29,44),(0xc2bf59e0df8056b4532,29,48),(0x525f83fcbf44c7bb3020,29,52),(0x1341cef3def5210b9ba6,29,54),(0xac8c42b55ce44df71c4,31,48),(0x2d0eaee0db37b69b98aa,31,56),(0x64d71696c4a380985590,32,34),(0x2b40949b9e7fbaa73428,33,34),(0x2090a317a0cd330bf754,33,36),(0x1659929f45096af9a5312,34,50),(0x78a72e9594eaed6792aa,34,51),(0x13ff0d0bb9393ee51045e,34,53),(0x2c610173c4942a45457c,35,53),(0x1049c2f842251647bf020,36,47),(0x9c437130d2031a49257,39,46),(0x2f3ca086c254b8f11d7,39,52),(0xa33fc2280d11591604f,39,56),(0x40217b31a31164b39b2,40,46),(0x2617d19267ff92e0fb,40,52),(0x62e80436964e503790,41,48),(0x110b1d357df3983e93b,41,52),(0x17faa390345bbeb85d,42,50),(0x9fc144f479b2e822e25,42,56),(0x9768df72d8b027a9d06e,43,43),(0x121e83653f5a06d060e8,43,49),(0x174790af9b0c90912626,43,51),(0x84ca053a916b1e144e6c,44,46),(0x1e5b7bb97a17f5b28b3b,44,48),(0x735016da5d4114ce591b,46,53),(0x36f6ce9b39d6987d4c14,46,54),(0xa9377a6cdc2258cb853a,47,53),(0x78ef70d8b6fe26dfff2e,48,48),(0x48110f7e9e506e87e157,49,49),(0x33e3217d38a965f2587b,49,50),(0x8ddeefe40ac8b28815a,49,51),(0x3118b0b0ecba27c8d0e7,53,56),(0x48662219eb0a4a8f6900,54,54)]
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
theorem conclusion : AffineWireTree.Solves t4290 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4290

namespace W113Vega13.C00.N4291
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4291
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4291.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x38d90eb8745b384c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201360131012c06]⟩,⟨2,0x4e4dfba5049cd9c,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b020a360a3519310a30052f0f2c0a230619061604150210020d2319]⟩,⟨2,0x129ba1722fa81920,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360131012b06012c02]⟩,⟨2,0x17ac27c3235a358,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380131012d06013702]⟩,⟨2,0x10b15d26c4652e44,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013802]⟩,⟨2,0xa8f6f871fa1dca4,0x110102001110,[.raw 2 0x35dff57 10 0x12d0201380137013106]⟩,⟨2,0x9c2ee9ed112d664,0x1001010112001,[.raw 2 0x1f775fd 6 0x13802012d02]⟩,⟨2,0x63947bb414ad0ca,0x2110010001111,[.raw 2 0x35f7f55 6 0x13602013102]⟩,⟨2,0x45a1bdf41e3e28,0x110012001111,[.raw 2 0x35f7f55 10 0x1380137012d06013102]⟩,⟨2,0x733c65414633c7e,0x110010201111,[.raw 2 0x35f7f55 27 0xf370f360a350a300a2c0a2b14231e22021e021c061a2817013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4291.length) := [(0x91ed3457761ef9c,2,39),(0xe4cfac6201e8ebc,13,52),(0x2417f1a3394df918,14,24),(0x23b2d0835c2e70bc,14,53),(0x2111f1db60a4b20c,14,54),(0x817d75a5c6b82a0,16,26),(0xa6c83135679d0e8,16,51),(0xbe0d031827ceb90,16,52),(0xc50cd8a75a1c730,18,24),(0x9b82f81cd12daf0,20,25),(0x283ae3bb50793b44,20,52),(0x14a693993717126c,20,55),(0x1b1e777db1c2db18,21,34),(0xdb8e6e318dc5d2c,21,53),(0x26109cdb8a0e6508,22,24),(0x5356487ff5df40,22,36),(0x9a248d1d849540,23,29),(0x12188475415b4e00,24,27),(0x7f997d2cf7a7430,24,29),(0x1cc812f82360b74,24,40),(0xc42b96ac0e0364,24,42),(0x1fd0c88793b183d8,24,44),(0x317f912f613b5150,24,47),(0x3eff241c852114e4,24,53),(0x486dd043093fe134,24,56),(0xe0255469029d3a8,25,29),(0x892b5de37dc1c0,25,34),(0x39098b1c6bd10b28,25,36),(0x2519a0639218b0f8,25,48),(0x22404e0134da2ed4,25,51),(0x173255ca8a14fac0,25,52),(0x1127fbc5e0eea01d0,26,34),(0x3d0c44c0c0a9a4c0,26,36),(0xa218c50f647adc,26,39),(0x24ae99a3a6350780,26,52),(0x303d832984ae6b60,26,53),(0x86064827f72e68c,28,49),(0xb742374ffdbc31c,29,43),(0x529da42797ceacb8,29,44),(0x235448d58e44e9f8,29,47),(0xb9dce993fd6b2bc,29,48),(0x4cf7471785938f0,29,49),(0xae290f88f48fa98,29,56),(0x7ce7d5dd0a1a960,31,44),(0x490d58ca39b27750,32,34),(0x6f4e5513a9c978c,32,48),(0x3fca4c3226c840fc,32,53),(0x2cf4de73080dfe78,33,34),(0x10af28f037cf9a2c4,34,46),(0x6117e9f2484b1ef8,34,50),(0x423f5479a5375ce0,34,51),(0x755c352434314b9c,35,51),(0x15b80e3af45d7e,39,43),(0x9614551a1402bba,39,45),(0x579aeb70497ebf2,39,46),(0x76bc84fc7649ae,39,48),(0x595f46f532815e8,39,51),(0xf98686d516de7e,39,52),(0xdf8ea6cb072d4,39,55),(0x1e55db35b18dbe,40,52),(0x65c893c198bd8f0,41,52),(0x35485808506409a,42,48),(0x9debab959fa1e25c,43,43),(0x9796f98e5b010b0,43,45),(0xe505413e3b4bb43c,43,48),(0xd8de97a02532e014,43,49),(0x1a22639039adb524,45,45),(0xe9edeaa2b907309a,46,53),(0xbd0b4c73dc3f2086,46,54),(0x6bdac72c76c13490,47,53),(0x111f3d8f7e9c89b8,47,56),(0x8446824187445bfe,48,48),(0x84cd365de7afe2ea,48,49),(0x9dd6e20279cf398d,49,50),(0x4da9df998fd5e2bf,49,51),(0x21cfee249975925a,49,53),(0x78f1a128f1537b1a,51,52),(0x7d2223bd7b0617aa,52,52),(0x168d82f6a5dda0a,52,53),(0xd266cade03bd49ae,52,56),(0xddf695ffdfc7a944,53,55),(0x181a365d508912e4,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4291 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4291

namespace W113Vega13.C00.N4292
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4292
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4292.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x1a59fd5a070,0x1002100111100,[.raw 2 0x1fdf55f 8 0x137020204012c02]⟩,⟨2,0x102c22a904e4,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201360131012c06]⟩,⟨2,0xec1f8cc919c,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b020f360a35053423310a300a2f192c0a230a190a16061504103219]⟩,⟨2,0x120d838c08c8,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13702012c020204]⟩,⟨2,0xb3af813ed48,0x1001200111000,[.raw 2 0x1f7f57f 23 0x137020530052f052b0a24021f021b0219040e0a010f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4292.length) := [(0x560cfb85760,2,22),(0x2c12fc06cd0,2,39),(0x15cdfd5a448,2,42),(0xe4c16ddd4a0,2,53),(0x4230fc04320,13,25),(0x73db8349020,13,55),(0x80f65f89ea0,15,55),(0x133310d799b0,16,26),(0x19fbd03fbde0,16,52),(0xee0c0505fa,19,48),(0x731492e46a0,20,25),(0x1c704dd9c400,22,49),(0x50324ba3ac0,23,25),(0x3b15fb09de8,23,51),(0x18a024a85a20,24,25),(0x16435b5e7ec8,24,43),(0x580837b9090,24,47),(0x579329e00038,24,55),(0xad3a02527f8,25,25),(0xb7b4cd78980,25,26),(0x1d3691402588,25,29),(0x19a6e953d8c0,25,31),(0x8cf90f80f8,25,33),(0x1f29c24b0388,25,48),(0x4caef5a2e4,25,51),(0x1c380349dd90,25,52),(0x8a397ec81210,26,35),(0x9231fad88,26,40),(0x1174d436f48,26,42),(0x207dabf84014,26,47),(0x11381df96882,26,48),(0x197352a12b90,26,53),(0x3adaf4e73290,26,54),(0x229e48f865d4,26,55),(0x6c82ccefae,28,48),(0x3b15fb09de8,28,51),(0x1140a2fc0a8c,29,43),(0x11e1ab5195d4,29,47),(0x926d91e1aa0,29,48),(0x199e9701eefc,29,51),(0x2360bc905a5c,29,55),(0x461fff32234,30,43),(0x7ae9fe64038,30,51),(0x294c1ff8e654,31,43),(0x6c82ccefae,31,48),(0x1564289288c,32,43),(0x2588e6f4718c,33,48),(0x14ec4445fbc4,33,55),(0xdc148b4e968,35,46),(0x120384308ac90,35,49),(0x39d32ff3096c,36,43),(0x16020dee424,39,46),(0x21b958d7112,40,51),(0x7360afc1eac,40,52),(0x1d5f2eb57ac,41,43),(0x16ac704b1e9,41,48),(0x1250d8df990,41,52),(0x10978054272,42,43),(0x33ce7406fdd,42,48),(0x5981c2b418e0,43,43),(0x15bcad2f30d0,43,47),(0x4076b2b25c0,43,49),(0x9e61e7b4b2ec,44,46),(0x8ad616f13930,44,47),(0x17602d111616,44,51),(0xa50f687af0e,45,47),(0x1426da02246a,46,55),(0x614a0155922f,48,48),(0x9b8664f041b,48,50),(0x3caf996d8578,48,53),(0x369cde5c1618,49,53),(0x60a815cf7650,50,50),(0x3d291e97a28c,50,52),(0x4f973763fa38,51,52),(0x5050a6d7a0b8,51,53),(0x237ef737d3c4,52,53),(0x4d26631520a8,52,54)]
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
theorem conclusion : AffineWireTree.Solves t4292 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4292

namespace W113Vega13.C00.N4294
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4294
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4294.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x115a75cb61bb0aead2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x165b7e46db6c59f50,0x1002100111100,[.raw 2 0x1fdf55f 8 0x137020204012c02]⟩,⟨2,0x8f2bbd9215254f282,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b020a35053414310a300a2f192c0a230a190a16061504101e0c3219]⟩,⟨2,0x12f6de21aa3cf1992a,0x1002100111000,[.raw 2 0x1fdf57f 19 0x13702053605300a2c052b0221021a060e0f0f]⟩,⟨2,0x3a176a1fe88daa52c,0x1001200111000,[.raw 2 0x1f7f57f 23 0x137020530052f052b0a24021f021b0219040e0a010f13]⟩,⟨2,0x60d609d6e09037f86,0x10110201100,[.raw 2 0x3dd7f5f 27 0x1300214370f350533052f192b1e23021d0a1902130e0e020d1e17]⟩,⟨2,0x11b19ed2a3b5cce1a,0x1101001210011,[.raw 2 0x177ddf5 27 0x14370f350533052f192b1e23021d0a1902130e0e020d1e17013002]⟩,⟨2,0x205b8e319594e5cee,0x110211000111,[.raw 2 0x35f5fd5 23 0x530052f052b0a24021f021b0219040e0a010f13013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4294.length) := [(0x1322a49960ccabea0,13,26),(0x386ea84ba266bba0a,13,44),(0x5ac4c66efc1e5ad38,13,52),(0x79c4c14b4f9621a58,14,14),(0x2003cc5c4bf230c20,14,22),(0x59057cf8a945f43a4,15,26),(0xc533322114fbe5bbc,16,26),(0x6e1672ca12fcb0434,16,46),(0x1369aab9e0dd33e8da,16,52),(0x169dbca382ddb4589c,17,35),(0x12c271f753da200172,18,50),(0xd133303d941f4265a,19,43),(0x38ad132804a9b83d4,21,22),(0xb2df7c7772455e05e,21,48),(0x9fb72f549f574570,22,22),(0x1a8147db9435bbfa2,22,45),(0x611e327232554e704,22,50),(0x277a19e2da104120c,22,51),(0x88971da438d48fcfc,22,54),(0x4060b9b487725e160,23,25),(0x947166ec238ab4ea4,23,51),(0x2896efbbaa72b5a54,23,52),(0x2b101d698d85d9c2c,24,34),(0x2655eda8b3b0e9d22c,24,35),(0x2044830d2cabec4916,24,53),(0x26727e7b2a319cf1ce,24,55),(0xc3562f282ca9dc888,25,26),(0x4269c7884c0b93b4,25,28),(0x6462c43bae8d75064,25,29),(0xec39d9876bb24560,25,30),(0x62adc3af8ef393200,25,33),(0x1d96a0a5bd7087280,25,43),(0x7f55fe957e30529e6,25,53),(0x966ac2f1e26a6304e,25,54),(0x630b66582b319f4,26,32),(0x5fd906407a99662b8,26,35),(0x606377e36398a5c,26,38),(0x118af5c1c8b538ad4,26,40),(0x16241a3ea1631988c,26,41),(0x27fa30af34d26f5a,26,52),(0xb873a2378fc7cece0,27,43),(0x2e783320ebfeabe34,28,51),(0x2ec37ad633cde2dda,28,54),(0x13eecb428657ba8978,29,34),(0x557c4590ff201b608,29,36),(0x169c3976914b40148,29,47),(0x4c60526d7ea64bb54,29,48),(0xbb5206e7cd7abafce,30,51),(0x172f1e2eb0121610c,30,54),(0x1f41ac86e085e95224,31,35),(0xc9c3bcb3227836766,31,43),(0x7cb0cf9177c747f68,31,47),(0x118b3d25fe0c12188,32,48),(0x9362ba8e5b49f4522,32,51),(0x2665937e9aae0cfee,32,53),(0x3cf2ebcc7ecc37b62,32,54),(0xb5ed35547e6cf1366,33,48),(0x1ac096291ee3da7432,33,53),(0x225455a5490246e7ba,33,55),(0x16b67c7be01cfb9eda,34,54),(0x119d2dafefa6f8f7f6,35,45),(0x2753da9111516444e0,35,50),(0x12a1779a1d1fb0ea8,36,41),(0x123f4f5a30dbddcd2,40,51),(0x5257cbd8220c5a146,40,52),(0x210e60b8efd507572,41,48),(0x2af104a9c00aa0d86,41,52),(0xa34cd438b021b486,41,54),(0x159d674dde00555f0,42,43),(0x1f6bff539fb334a27,42,54),(0x3759084712364f74be,43,43),(0x17dea7f516a86a58e,43,47),(0x5dd76a5d14d950df85,44,47),(0x8f7469ef3ea47f086,47,53),(0x3b4e6037c1efa3b236,48,48),(0x2b8696cd8c6971f3d4,48,50),(0xd83ada66e84066247,48,54),(0x9fe9d86931725fe19,50,53),(0x415fbb5c1f2445a05,50,55),(0xbccad672ac51b2155,51,52),(0x3c5ef55f11dac94c36,51,53),(0x15517822c38185fe7b,52,55),(0x6a1f23b00b6218c6b,54,54),(0x212ac109998c67b5c4,55,55)]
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
theorem conclusion : AffineWireTree.Solves t4294 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4294

namespace W113Vega13.C00.N4296
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4296
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4296.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x9b54f968f0f5da580c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5c2f31a3b2abe8670,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2e9f570735a0c555c4,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b02053805350a310a301e2f0f2c01270a23101910161e0c3217]⟩,⟨2,0x17844ebc57669cea50,0x110101021000,[.raw 2 0x35ddf7f 19 0x134020538052f0a22041a02190218020e0a0f]⟩,⟨2,0x1df44cb6afaff937f0,0x120101011000,[.raw 2 0x37ddd7f 19 0x134020538052f0a22021902180416020e0a0f]⟩,⟨2,0x18551e62ec7f535caa,0x1102110000,[.raw 2 0x3f5f5ff 10 0x136020137020c020306]⟩,⟨2,0x24044d74b75e8bedc2,0x1101210000,[.raw 2 0x3f5ddff 12 0x1360201370222020c020308]⟩,⟨2,0x5008b9101dc4a57a18,0x110201001011,[.raw 2 0x35fdf75 17 0x135020538052f0a2202190618020e0a0d]⟩,⟨2,0x18e7933a2935e55afc,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x30d533511d04ec97c,0x110012000111,[.raw 2 0x35f7fd5 8 0x137020131020304]⟩,⟨2,0xa45ce7899117f4950,0x1110012001111,[.raw 2 0x15f7f55 10 0x137020c020306013602]⟩,⟨2,0x37aa94ad69dcefd200,0x110012001111,[.raw 2 0x35f7f55 8 0x137020304013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4296.length) := [(0x49e721a66e4a099b04,13,44),(0xfe9dffa84ea3e99954,13,52),(0xb243ba03c00082b436,13,53),(0x2fb99156276d8e2370,14,14),(0x4777477e9b95ae8750,14,24),(0x19ee249d6cc8b601d0,14,53),(0x12f933ed5e7d3b87ac,15,52),(0x46587e803d4ee2e252,15,53),(0x1faa90cb40d82cb818,16,24),(0x86fb312e794ecb87a8,16,26),(0xd5093e34d32ed8088,16,46),(0x20034e1b93e77ef9ac,16,48),(0x97295837e134abeb98,16,52),(0x89ea7b05dbdbdc3244,18,34),(0x3889f46f316f0fc0,18,54),(0x490afd2637bc54151c,18,56),(0x253025700990723df8,20,25),(0xbda3b909a6c4d9e088,21,36),(0x24282a6f09bb17116e,21,53),(0x2967ce67650f75340,22,39),(0x1b53f82221c30ab88,22,40),(0xf1af99bacad4c0d9c,22,43),(0x5b09cebad98b80e348,22,44),(0x5b6af45f5e0282db90,24,35),(0x45845eb4f55adb084,24,39),(0x85b7ccfdaa14a0a10,24,40),(0xc0bd72d8eab1e29d64,24,44),(0xfbf7610bc7d48087a0,24,52),(0x6ad784729d29e81d18,25,29),(0x1b81ef386fda6593ac0,25,36),(0x1be733d0c6157112a8,25,47),(0x306e706db37b7e6804,25,48),(0x970bd56a220139ee2c,26,34),(0x2066549d296417628,26,40),(0x10b7608953997331ecc,26,44),(0x9800195667d6542900,29,35),(0xda1022a4f438808f20,29,36),(0x16aa6625e2a02c928,29,40),(0x54fa7fff333d09b19c,29,44),(0x6a42eb69867ca51b58,29,52),(0x32eaeec3da5f7161b4,29,53),(0x19be0f474cd9ff0a74,30,48),(0xd856a0f13df26e4c8,31,44),(0x331d96e594039e74c4,31,48),(0x1a0dba5f3ce7bbf354,31,56),(0x17479a1c862c9df97a8,32,34),(0x2c3ca5ffdb65daf828,33,36),(0x1fd65b31c62a501f86,34,43),(0x1cce3597f38042b917c,34,50),(0x1e47690b93afab5b95a,34,51),(0x7ba8ff350056f2457c,34,53),(0x1302656d7c2cd861ae4,35,53),(0x4d921ee3e30bd73a6f8,35,54),(0xff9096e73ca038d38,36,41),(0xebc2ea885c139f7568,36,47),(0x1d156e6c669aabeb0,38,52),(0x185a907d00492d3ccc,39,46),(0x1b4bbcb30be645d8a0,39,56),(0xd85afb48862b1134a,40,46),(0x7d41a366d1b0fecf4,40,51),(0x8fca5d09ae0d4e896,41,52),(0x149383a39304fcc4c8,42,56),(0x12095d56cb0011b1a98,43,43),(0xa4eb969961bd1f0e98,43,46),(0x5a09bea0f857a13804,43,51),(0x305202f16591c000e0,43,52),(0x811f4ea56c4ceaedcf,43,53),(0x5ba7458e9ed4e69e8a,43,56),(0x11ae9a25943361dd04c,44,44),(0x101ca7e6603706bdc38,44,46),(0x21c2a53e9567785d9a7,46,53),(0xcd264bd1597e6736b0,47,53),(0x14bf55a729e09c5b780,48,48),(0xf1530fbc8e9a219500,49,49),(0x2329ac8f9cfb9f0288,49,50),(0x2c2e3b364988b79416,52,52),(0x4dd3e949ca4cfba4df,53,54),(0x1f048307739602244,53,55),(0x1def3cbc391ec934b67,53,56),(0x120f46cf94e0aa23cc4,54,54)]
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
theorem conclusion : AffineWireTree.Solves t4296 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4296

namespace W113Vega13.C00.N4297
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4297
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4297.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x41cb64ab466b7ff0a034,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2ef23d20e8a2518ccbe3e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x119be0b7578984d86666,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b020a350f310a30052f052c0a23061906160210040e020d1917]⟩,⟨2,0xc200d1406b9639b38ca,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380131012d06013702]⟩,⟨2,0x142f6ae33ca60d5bf4e34,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013802]⟩,⟨2,0x88ecfa15704c83738d2,0x1110012001111,[.raw 2 0x15f7f55 12 0x1380137012d020c08013602]⟩,⟨2,0x15a633daed2dc5100c98,0x1001010112001,[.raw 2 0x1f775fd 6 0x13802012d02]⟩,⟨2,0x3283b4d15585b1a3979c,0x1110010201111,[.raw 2 0x15f7f55 29 0x28381e3723351932192e6e23081a021602132410120e040d7319013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4297.length) := [(0xa9aaeb7bb1179c9a7e48,13,29),(0x3b65e272a6042c178e2c2,13,52),(0x16ccc3bffac9cdbd4b88c,14,14),(0x1c2376fadcc62c8e8aa98,14,24),(0x3b1e770b5e30216e644b6,14,53),(0x2ba5d39cf2fa39a72b74,16,24),(0xd557140ca840f7aa6cd8,16,26),(0x24cba1955e979b58bc50a,16,46),(0x2ae42dd5717b87dae96ea,16,52),(0x254a69983b80d6c946686,16,55),(0xcede7a283fc394bc29c8,18,46),(0xb2099df107d73882a52,18,48),(0x1ec670da6288fdd282a0,20,25),(0x4eb4b660bd33475e4762,20,47),(0x40b5eb97e71caef5d864,20,55),(0x9d7f4b97d1e8cf2e0d58,21,36),(0xe3223e1b61cfeba68912,21,53),(0xd40acd78b14a63ead524,22,24),(0x83e78f70a776c4913d42,22,48),(0x8dd78c34fc637835fb20,24,34),(0x4b3f8c746be4e45425c0,24,40),(0x3af01925f22805ab2ba,24,41),(0xddadf63b70813d51c14,24,42),(0x17428de36ce907ceeb414,24,44),(0x446dce83e53fc2bb567a,24,46),(0x8f4c0e7fe19ff537c1a8,24,53),(0x133684a0ead0fee95fc4,25,29),(0x202b77882aa9a5e8eb4e4,25,36),(0x211a02fd2ba156cc2d0c0,25,51),(0x2af897691c7b6861e1336,25,52),(0xf0011c11a94b4e85d89e,25,53),(0x6c1b986671aaa8f05ff78,26,34),(0x875ad5ea599f10f79828,28,36),(0x5995d9689aba05e6f8b2,29,44),(0xb802f4977c52bb5bc3e6,29,56),(0x12dee940228ec0863e270,30,54),(0x5d6e7b1129e5f4bf1ca54,32,34),(0x321a0329558f2595a178,32,43),(0x106d00e67c92b9a604410,32,48),(0x39f19d3d150d3e9b41f8,32,51),(0x143ede9bd7f4ace881694,32,53),(0x1d4176b807e93fb4abafa,32,54),(0x17ad62ca269b15cd22e34,33,34),(0x37817aef309efcf4b64ac,33,53),(0x74f1b8a4c00b16b11bb8c,34,50),(0x8e4da154b037ed7167ca,35,48),(0x147df563f2c4215e469a2,35,51),(0xa373f53e9b82404dbbc,36,42),(0x54a6526fbf396d1b93c9,38,53),(0x24a475f9cbafc4747561,39,43),(0x56bf070e28230891322c,39,45),(0x1a3983b1cddac1dcdb54,39,46),(0x778e4f6ca994c856c7eb,39,51),(0x92f4c0b528b44c79cd,39,54),(0x149092444b77d408fa6c,39,55),(0xe9f6d91e108796912b,40,51),(0x12f0456e42eccc0e436,40,52),(0x4443e397779d38d490e,41,51),(0x18e39be72807406b5be,42,45),(0x115ae470411e7805af80,42,48),(0x8ec1def36704d432f51,42,54),(0x10e6abca14572c6684dbc,43,43),(0x17f877bf28520ae191ac5,43,48),(0x3a7219a29399cf1fd571c,43,50),(0x42b0ed27769d700483f1e,43,54),(0x26b9b5a7141fb4374d71d,44,44),(0x1b4238954084ab30a1317,45,54),(0x4579802063c310a038d7e,46,53),(0x32ad64085734f2c8f166a,46,56),(0x3b0b1e05f08487c881a68,47,53),(0x1f47d2590c7599ab1dac,48,48),(0x137a8fd8972a1e3342cd5,48,50),(0x280755455693ef478a585,48,54),(0x1bfd0366165c01ba2de82,49,50),(0x5582637404a52b330af7,49,51),(0x8143c56ea7527c66d0c7,50,50),(0x5232cbc9d595df6f01ca,50,53),(0x16e675836996d2b1a7bc3,51,52),(0x329a49ee9c0e9085ea86,51,54),(0xd2fc4a8813c9aa44e2ef,52,52),(0x44a1811d12a0cd1fb88e3,52,56),(0x23e60c6886945a5ced8b9,53,55),(0xb05da3abcff21d106be2,54,54),(0x27e15f3a6c23303aea87,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4297 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4297

namespace W113Vega13.C00.N4301
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4301
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4301.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x36f4330bb968b5a17d3e,0x110101000210,[.raw 2 0x35ddff7 10 0x1370201350203020006]⟩,⟨2,0x10d807766926153f0f5e,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201350203020106]⟩,⟨2,0x5e3271c0ecfd79e5e46,0x120101011000,[.raw 2 0x37ddd7f 30 0x134024b3764354b2f042a0129322432220a1d141a0a196e160a0d029319]⟩,⟨2,0x4b8e94f99b911e0fd88,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3c7179169cd54fbc6a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x56078f241c9587a0f4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4301.length) := [(0xc5c2298001dc99dfae90,3,16),(0x3a693514d0cc7ccd2a74,3,34),(0x1e1f0ee505455d5bebe4,12,30),(0x3450c35594bff2c01d4c,12,31),(0x52cf4a08cc3808798fd4,12,33),(0x4b5167f17cbe9753e9a,12,38),(0x2a592b53bda1c588e16,12,41),(0x6d5c591d6f0326e251a,12,42),(0xbdeddd2fe77f92ef5e4,14,16),(0xc0fd3162bccec71d208,14,20),(0x152d75b866d1f51d6d40,14,29),(0x724e62eddb5386e9cdb8,14,34),(0x9525805cb6e1fa14da04,14,36),(0x23b8033fbbd161038600,14,44),(0x2e6f1b6fa135fc9b1b8e,14,55),(0xb85c904ec7b1f56ab86,15,54),(0x5261a47ceebcc8b3720,16,22),(0x68e8216be1382284c2c,16,23),(0xf4a851654bf8197ea70,16,25),(0x7af5d33862f88d853e7c,16,35),(0x12a588075f1806e25774,16,50),(0x6b7ff376ece7e884b080,16,53),(0x17de7217d50a6810d7be,16,54),(0x11d9ed26ab9a5922fb7a,17,44),(0x80723eb6f039af23ad0,18,20),(0x3f79492b5f4974aa214,18,22),(0x4f0d8ce7cd774bd7b04,18,29),(0x3bea6300ff96d0843550,18,36),(0x14de98114d28a42d1b06,18,55),(0x3ee0b07e964850250ee,20,43),(0x169c45b0ad42e35b517c,20,48),(0x2818ca1333d868e4ef2,20,54),(0x1b2ba9bf2693c1bb925e,20,56),(0x176f89c3c68a7ce4bdb6,21,56),(0x86a1838739b1e15d8b0,22,22),(0x2840be9444e9ff27218,22,31),(0x12d5e623874bcf20f97e,22,44),(0x8b53e65d819e0b0a1ec,22,46),(0x2429006bd7bec6b053e,22,52),(0x1997427ba23905f4831a,22,54),(0x9c88b807f04c375aa9c,23,34),(0x1a578340213ebfa6a956,23,44),(0xdc05a4a84d3b1716994,23,55),(0x268a67f5d9fa743517f2,23,56),(0x10c9ee855d1c9a7b6fe4,24,54),(0x27d0094da18848db430c,25,44),(0x91a12b1e4b4f4402da4,26,44),(0x2e76d95aa5b2d5b1b7c6,26,54),(0x9d262db3dc1cda7e4be0,29,35),(0x23ebeaf5f7bffb50af52,29,43),(0x32934a0abf740cee32c,29,48),(0x704084d3b2745ff89dac,31,34),(0x22d68fbecd409911c6f2,31,44),(0x40424cf38fc9937a44b4,31,55),(0x11038ee6a3aa99a6c3a6,31,56),(0x16a600278b7520f9d044,32,44),(0xeb8a11e9e0f2a15d020,33,56),(0xad2c85c6751a68b668b8,34,35),(0xad6fcd8febe55db4718,34,40),(0xcef3483f44f3686751a2,34,48),(0xaf0b62dd0b0daefcf154,34,50),(0x9a96a6c427f62ba0156e,34,52),(0xa7085385fcb87dd5fadc,34,53),(0x6983242b36979773287c,35,36),(0x9df1f8b78904c019ab02,35,55),(0x1ae25cbb48eeba624c4,36,39),(0xf12607f6db3292337c76,36,48),(0x2078edbd962d6fc00ced0,36,52),(0x60633003eb6b98b647c,38,54),(0x4515788a23d5fd2505b,39,55),(0x3c9d615648208f1b9f7,40,54),(0x2884b60a23d4f5d2791,40,55),(0x36f39ad57773a9d46e01,43,51),(0x2641c0494dfaa968fda9,44,45),(0xe761a5c497f015368237,44,52),(0x6732bf9c3d3d5426b6b3,45,56),(0x1dbb7215433198d9e938,46,52),(0x1fe806763a209df08a80,46,54),(0x154a7ff1aa1e173e9d0f,47,52),(0x3b87bb2fe40f22d9fb84,48,55),(0x941379074be684f97183,49,56),(0x82508178f67571fe7991,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1fb5b1f7a04e2b286c,![2,-16,-17,17,0,-11,4,5,-1,9,27,-3,40]),(0xe0e7954dc81eb1ca21c,![1,-4,1,-2,-1,-1,-2,2,3,2,1,-1,0]),(0x28e34891ec9f73e3b8,![14,-9,8,1,24,-19,-40,16,-8,-6,10,20,-1])]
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
theorem conclusion : AffineWireTree.Solves t4301 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4301

namespace W113Vega13.C00.N4304
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4304.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x16e714fea6cece0fc2,0x110101000211,[.raw 2 0x35ddff5 14 0x1380137012f0601380135013406]⟩,⟨2,0x1062be33861db09cdae,0x110101000210,[.raw 2 0x35ddff7 12 0x13702023801350134012f08]⟩,⟨2,0x3e43a85d77c778afde,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380134013106013a02]⟩,⟨2,0x5bfdaa51cda3cf98f4,0x120101011000,[.raw 2 0x37ddd7f 34 0x13402643a4b394b3702de35643301fa2f0e2a0129019622461d3c1902de1606eb19]⟩,⟨2,0x6b23d59f008889e2c2,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13102013a0138013406]⟩,⟨2,0x5a7ceeaaad415ad9c2,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13801350134022408012c02]⟩,⟨2,0x5d39bc0e5bb5dc0c84,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8d7b47ddece222a124,0x110101020001,[.raw 2 0x35ddffd 12 0x12f02013801350134020108]⟩,⟨2,0x483405070389516834,0x110101020011,[.raw 2 0x35ddff5 12 0x12f02010401380135013406]⟩,⟨2,0x2144612fad21d122f8,0x110010201111,[.raw 2 0x35f7f55 12 0x13a01380134022208013102]⟩,⟨2,0x5ac1bd6c981cf0144a,0x110012001111,[.raw 2 0x35f7f55 10 0x13a0138013406013102]⟩,⟨2,0x1499627a60dec3bb80,0x1001101210000,[.raw 2 0x1f5ddff 12 0x13102013a01380134022208]⟩,⟨2,0x12a792db072d92ce1c,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013801350134022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4304.length) := [(0x1a34163817f05214680,11,22),(0x1236d11ee597f8742a8,12,13),(0x1a1ff7e681ad720808,12,39),(0x4144b5b94e9ead9548,12,40),(0x95ebd7edc494d39724,14,22),(0x4e5896a78c6b2d74e,14,44),(0x4d5ef880142610721e,14,57),(0x6097a87a85cfd2347e,15,54),(0x4bc6ca4d48291b8ac0,16,26),(0xe5e69043243cf86ce4,16,50),(0x50c6ce8a1a44e3f8a4,16,53),(0x69191ff805cc160648,18,22),(0x7233f4691fbf5dd7c0,18,29),(0x1cf7e8e8c793adda75c,18,34),(0xe61bb32316729f87c2,18,52),(0x614a10277993a26990,18,53),(0xd3c1e506bfb4e7fa40,18,55),(0x1e8e5f5dd882f6a8af0,19,35),(0x423bdb4f1bf0bd315c,19,52),(0x6268e16ec7abb44e00,20,35),(0x1fcbe4ac151442f9ed8,21,34),(0x88eac761b5d27f194c,21,44),(0x91d725f922fc482540,22,34),(0x3edd7247ad7cd3839e,22,44),(0x2653a137b93f1b0bd18,24,36),(0x1db9e6be0f53cfd530,24,43),(0xee67969de3850cb748,24,44),(0x162bf0fd826e226aac,24,54),(0x3c29739a961a8f0a58,25,25),(0x1388cbe70cc789d2d28,25,36),(0x456f31a1c5b74d3136,25,51),(0x3d9fc81f4e0ba8a1ce,25,55),(0x17d57b3d04401b442b4,26,34),(0x2e9efbcb544bfedcd2e,26,43),(0x14704a7b31e5df5fb68,26,44),(0x3dc03f8b8c20bf6c2c,26,56),(0x186d828f9b6b4a255b0,26,57),(0x3b25acd4c2025f0a7c,27,44),(0x50165d63cf935f6e048,29,35),(0x180e9293ac0df0a85c4,29,36),(0xa6c55341ef92a8b5aa,29,47),(0x7c91cfad71b4ec63d0,29,52),(0x175b0bb2856550f0d46,29,58),(0x73f67a8b75f13f3612,30,55),(0x25c911e3881f087745a,31,44),(0x601b659d1ed1f79bc6,31,52),(0x3bfa96bd14322810a4c,32,36),(0xd42da074fe7a7e276,32,55),(0xb03efd2fe4f5f6261e,32,57),(0x81d4931c2e4a727c7e,33,44),(0x220624d003bf46d77aa,33,52),(0x4630252d7eac403c48,34,38),(0x4db75c5bdeae89bbd0,34,40),(0x4002e1e243ca902a738,34,50),(0x467e668e6dea4840a6,35,39),(0x191db241d04529236e,36,38),(0xff48929757463a4660,36,48),(0x2af9ba98c9bec05ac8,38,54),(0x4b78c27090e8b5aba,38,57),(0x8f05b9d00a84d941f,39,43),(0x35fe98cf11dc08ae59,39,52),(0x24ce581971e40a192c,39,53),(0x98d592c05e98270f0,39,54),(0x29acf88928ae291ed9,39,55),(0x671d618cc87997e7e,40,57),(0x25ca8dfde6feb99c3a,41,52),(0xbd8b654e6f7f1e02d,42,52),(0x37598e2239cdaee320,42,55),(0xc25ee8dd0dc6bea247,43,43),(0x84b5602eee785f7442,43,54),(0x7b94877c0199a4eb89,47,47),(0xfcb1f68457c5f23b2b,47,48),(0x355da7b2406c2d528d9,48,48),(0x2e2dfefdc1cafc3c07d,49,49),(0x12a29c9d36310db9e7a,52,57),(0x17d175d18c5a20e12e4,53,54),(0x30afc3b3a571a46db1,55,55),(0xdc78e40439a52417f2,55,58),(0x1652ac0912f5af8b846,57,58)]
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
theorem conclusion : AffineWireTree.Solves t4304 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4304

namespace W113Vega13.C00.N4305
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4305
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4305.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x71c5a8bca0ab404414dda,0x110101000210,[.raw 2 0x35ddff7 12 0x13702023801350134012f08]⟩,⟨2,0x75a72f7999c26c765eb00,0x110201000110,[.raw 2 0x35fdfd7 12 0x13702013a0138012f020708]⟩,⟨2,0x8659c722e6fdafa4af660,0x1002100111000,[.raw 2 0x1fdf57f 25 0x13a02053705360a350a2c0a230221021f021b0216020e1415]⟩,⟨2,0x1b219b9295d53447b6f98,0x1001200111000,[.raw 2 0x1f7f57f 29 0x13a021e371e35372f012a0a240a22241f0c1b0a1a0c190a10020e7819]⟩,⟨2,0xb461598e435d5e8d7003c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x102fb626623fe0bdd474,0x110101000211,[.raw 2 0x35ddff5 14 0x1380137012f0601380135013406]⟩,⟨2,0x4e6e3c187f9392aca1c8,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b0205340a310f2c14240a230219061602150a0c1413]⟩,⟨2,0x2c0dbc88a3277e09f1c54,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13801350134022408012c02]⟩,⟨2,0x4eff6d39e6146d790101e,0x120101010001,[.raw 2 0x37dddfd 29 0x12f02143a0f391e371935233405300f2c012714230a1a06191a164619]⟩,⟨2,0x2ab1c005f1acef0c03e12,0x110101020001,[.raw 2 0x35ddffd 21 0x12f02053a0a3505340a2d052c061a021902100f11]⟩,⟨2,0x479835afc64fdc6b853ea,0x120101011000,[.raw 2 0x37ddd7f 28 0x1340219394b376435322f322e042a012932220a1d28196e16029317]⟩,⟨2,0x101918cb207a1aa196ede,0x110101021000,[.raw 2 0x35ddf7f 26 0x1340219394b376435642e042a012932220a1d5a1a3c19029315]⟩,⟨2,0x56f1df9a808c61faa286,0x1001010111201,[.raw 2 0x1f7757d 12 0x23801350134012f08013702]⟩,⟨2,0xd5086623183b794074ee,0x1001100211000,[.raw 2 0x1f5fd7f 35 0x13a0202c53702c53502f72f322c0d2a07290eba23642202f21f6e1a2819141007cf19]⟩,⟨2,0x212fe42c56860163f5832,0x1001010120111,[.raw 2 0x1f777d5 26 0x19394b376435642e042a012932220a1d5a1a3c19029315013402]⟩,⟨2,0x297572b1ba3d19e2b66,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013801350134022408]⟩,⟨2,0xdfa8aa3160bb9cd92610,0x101100211000,[.raw 2 0x375fd7f 27 0x13a012c012b0605370534053205300a240a2304190216040e0a13]⟩,⟨2,0x7cff2b8d389c9440399c,0x110011200111,[.raw 2 0x35f5fd5 35 0x2c53702c53502f72f322c0d2a07290eba23642202f21f6e1a2819141007cf19013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4305.length) := [(0x4a11c97b5d076dfd9d9ac,12,39),(0x503ad3e4e6e7419601ba,12,40),(0xd309738fc28d93f9ed798,13,14),(0x769d5e92007d2ae09c6d4,14,14),(0x364337252baa688f6df30,14,22),(0x2687a36c793855492836,14,39),(0x1dfddb6bfc3b2b7b75562,14,44),(0xf85b63f6fb950919ef08,16,24),(0x9a4dc3188c42795299a80,16,26),(0x41204d8d615e7592eff70,16,33),(0xa2221f6723c07c2f9152,16,52),(0x39e2576a03f209c5bb8da,17,58),(0x22e03ec2be89c578938c,18,22),(0x55120773f83f62abb03d8,18,26),(0xa8eaf4e546eb8bd88122c,18,46),(0x2549279606eb06252ce4,19,33),(0x13e35b08e545f1db1bc44,19,43),(0xaa5529ff8357ed343ba94,19,55),(0x1c15fe09a8e7cdddae90a,21,44),(0xbbff04b0b38e4c322f572,21,58),(0xe074ea488cf016adc48,22,22),(0x843a9021f498cebbd834,22,40),(0x66eb423c1d20d4266c2c,22,42),(0x7aff74dc3d813b546650c,22,56),(0x1ab397115d3e760ea4f9c,24,43),(0x25c2dcc93c09e5f0b8fb0,25,25),(0xa5d5cac6e8f4678ad98,25,29),(0x8153a64c2f85eebd19fc,25,39),(0x16969a21de996d813791a,25,41),(0x115d52ce1ffc614110a2,26,40),(0x1e2c98b78ef6b91299b074,26,43),(0x2312449b5605838b26b4,27,35),(0x1ce54947218aff5f1c208,27,43),(0xe5d4e5647f5d80f3e5b4,29,47),(0x21f1eac7978f84c2cbf64,29,55),(0x36e5e800488b23668e064,30,55),(0xb3d61e89d6e315f82dce,31,41),(0x38d2e7514083dc7a363f58,33,35),(0x28c929e897eb6a9ee58144,33,36),(0x13ecde65907097eaed3f56,33,52),(0x315f24cf88be80b0f45f4,33,58),(0x25c1e42ee3fb3496d9d24,35,38),(0x2f185dc1f547bdf54e5fa,35,39),(0x2f8fd87f7ea697440a236,35,41),(0x2a59d07d3225e1b9d2bf8,35,42),(0xab0d528b0724c0342ab32,36,38),(0x31299f572d1312d7383c6,38,43),(0x5cbfb4f62b2bfb87bf6a2,38,44),(0x71550035260857a46213,38,56),(0x53ce146466e881de43711,38,58),(0xdc80011816fba2cc7498,39,50),(0x1e40fbfb07b975ccccf39,39,52),(0x2034775784192126f5b38,39,55),(0x58f3aee957473a19189d,40,46),(0x1d680097c6cbc4c63c79a,40,50),(0x21025912a6538d876392d,40,52),(0x1e09f8cbdac265936abf8,40,53),(0xe3a3bc34c5cb136dfebc,40,57),(0xd8de21ada53c55794691,40,58),(0x978893e8a7f7404e066b,41,43),(0x157973c214c25ed28ac0b,41,50),(0x35b2ebdd41c267aa48207,41,52),(0x2c23490d76eab6709b239,41,54),(0x1be66286174108161ccd5,42,43),(0x1570042e37dd0621bb212,42,44),(0x33554faaaa9da878a82eb,42,48),(0x1d3ae34e2c8fbb3460ea7,42,53),(0x1d514056b1f3b7f112166,42,55),(0x28db41b9ae838d809b16,42,56),(0x2283458209dfe3969c1a,42,58),(0xc26e3e1f470bf5121a4cb,48,48)]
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
theorem conclusion : AffineWireTree.Solves t4305 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4305

namespace W113Vega13.C00.N4306
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4306
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4306.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xf76fd953e8d4aebb84a2,0x110102000110,[.raw 2 0x35dffd7 14 0x13702013901380134020c02070a]⟩,⟨2,0x6d9de05d66d4554712a8,0x110101000210,[.raw 2 0x35ddff7 14 0x137020138013501340132012c0a]⟩,⟨2,0x1569abf03db14d0f071a4,0x110101020001,[.raw 2 0x35ddffd 14 0x12f020138013501340133012c0a]⟩,⟨2,0x12378047726822db4d1aa,0x120101011000,[.raw 2 0x37ddd7f 30 0x134024b376435192f322e042a0129322432220a1d1e196e160a0d029319]⟩,⟨2,0x77dd335e9f4f19d239f4,0x110110201100,[.raw 2 0x35d7f5f 14 0x130020b0401390133012c020c08]⟩,⟨2,0x60d6e86f0cad1dd5a9a2,0x110112001110,[.raw 2 0x35d7f57 23 0x53505340a2d052c041f0219021802100f110139020c04]⟩,⟨2,0xae2249e8f91fca32ead4,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13801350134022408012c02]⟩,⟨2,0x11c55ec92991501c5324c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x98eae322919f5d2c878c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x415ab057947b19b39b6c,0x110101010002,[.raw 2 0x35dddff 6 0x12f02013802]⟩,⟨2,0x9f920b52a08687aea72a,0x110101020011,[.raw 2 0x35ddff5 14 0x133012f012c0601380135013406]⟩,⟨2,0x61bd0fc47dee2e2f078,0x10110201110,[.raw 2 0x3dd7f57 14 0x1330130012c060139020c020b06]⟩,⟨2,0x99299a9d0c43070b517a,0x1010110201110,[.raw 2 0x1dd7f57 25 0x534053305300a240219021602140210020e0f130139020b04]⟩,⟨2,0x80d305b230dfb2383ace,0x1110110201110,[.raw 2 0x15d7f57 22 0x12a01290128012701261421141a461001af11013902]⟩,⟨2,0x2ff2bac83936da75d922,0x1110112001110,[.raw 2 0x15d7f57 21 0x534052d021f021902180210020e0a0c0a11013902]⟩,⟨2,0x36dfcba013af6544a6ce,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013801350134022408]⟩,⟨2,0xeb3382713ea8ffeab8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x97824f6a08711d5591c0,0x101001210001,[.raw 2 0x377ddfd 25 0x139020b040534053305300a240219021602140210020e0f13]⟩,⟨2,0x35f248022ff6588f3c9c,0x101210001,[.raw 2 0x3fdddfd 20 0x139022404013801350134012d012c0222020c0e]⟩,⟨2,0xa5fb42289f662f1bcd80,0x1001210001,[.raw 2 0x3f7ddfd 22 0x13902012a01290128012701261421141a461001af11]⟩,⟨2,0x3e28d213cdbaff91da0,0x11011200011,[.raw 2 0x3d75ff5 37 0x1af3919371934019630642d01af2c0429012732240a1d461946160a1002c51b012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4306.length) := [(0x336199b803efa36ad8f6,12,40),(0x186d1f0d48e7637f0d6c,12,41),(0xa0cfdc33b72d44b10ca8,13,16),(0x15929f6fc5a72ae79ffc,13,36),(0x31d3d3f8d1e8a83d1aa28,13,56),(0x574df9417b8338d5544c,14,14),(0x28715191011411cce9420,14,16),(0x3208e059c7fb531bdac8,14,31),(0x289853bbd11bb8d0dd09a,14,44),(0x315adaa560c79162df4b2,14,54),(0x10d84987fe40598f4fb0a,14,56),(0x1a5fd31aa61f97de33878,16,22),(0x16bfb4433be385537d9b4,16,26),(0x3a7f38cd9f6e9cc85509a,16,43),(0x17b9a44f4940df3c2fe94,16,51),(0x4e96d0d2e2f43c95bb92c,16,52),(0x398a9651e147e84ceaa10,17,36),(0x9ab22ef89dcd174b7264,18,46),(0xa35139b0c65108ef7564,18,50),(0x496b6607e5e2d92bbafb4,19,43),(0x1c3865d6c2d2bc80b7364,20,48),(0x2427b8d1f34dc0bdf6622,20,52),(0x40d1304ad3ac12bd8f73c,22,36),(0x4e920ba95b45fa900c1e,22,42),(0x3332f9e7082df1ea7fd4c,22,54),(0xac480d1a8228d53e319e,22,55),(0x147dd263dcce90a268a64,23,34),(0x21811eef6503dc1fedfe8,23,57),(0x424b4481cbdeea5530aa,24,39),(0x8a2d89e2dbcebab2fa6e,24,57),(0xc9717daa7335a0e2f15c,25,25),(0x113c43a473c71e58eb91a,26,43),(0x170579e16955348947ce0,26,44),(0x126bceee00df6d9b065a8,26,54),(0x2290162c041c62bcf9eb4,26,56),(0x32cda5415835f365f794,28,54),(0x866c875d9b31b94971c8,29,36),(0x2285ae2853d3b8ceec22,29,48),(0x70a4308a27c853df84a6,29,52),(0x32f28f8a47fdff403c2c,29,55),(0x21b4918582b7ef6270ef8,31,34),(0x1eb66fffcf7c7abd49656,31,44),(0x5bb5f778c7851368fa3b2,31,52),(0x1108ad0a618a21fb67df2,31,55),(0x61a6476575cdb74c2570,32,54),(0x230821c0d4b174f12787c,33,52),(0x21d7ee218a8492dfe4b44,33,55),(0x16c6d8e2c07d50adce4c,34,38),(0x5328000da766d17723f8,34,39),(0xd4f6245b83f3203ff97fa,34,48),(0x58be6ff867ab4589c7c2,36,38),(0x1446d3107811fe473ed092,36,53),(0x83f27e10b38ce01d89fe2,36,57),(0xb27e001514949c031dd6,38,54),(0x258c3fdb4aaae3cb010b,39,46),(0x40a4e7f659c6cd57b370,39,53),(0x4ee30d9f54364a2790ac,39,55),(0x19eab6d60e2d1e3a04c7,40,55),(0xf2111f2a6958a6cce6fb,41,52),(0x4be271198720ccd7cdf,42,46),(0x13e02182b8f4a2effb08,42,52),(0xdd927a67a1e534333990,42,55),(0x822d06370a050ad43f9f,42,57),(0x29befb75ab6dd6b914d4a,43,43),(0xa68fab06a3f3b7bf8704,43,56),(0x1d7abbd5d1cb63039f961,46,46),(0x58be6d06a36d33a9b5991,46,48),(0x5ed4a82991672dd48e111,46,54),(0x4dfbfffbdb1d8f09a9cb9,48,48),(0xed69e0ac2da54d16acb5,49,49),(0xa626a062ab7311e0f6f46,54,57)]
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
theorem conclusion : AffineWireTree.Solves t4306 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4306

namespace W113Vega13.C00.N4308
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4308
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4308.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x132c31067be225fe142,0x110101020001,[.raw 2 0x35ddffd 12 0x12f0201370135012d020108]⟩,⟨2,0x905ff3f8834722c84a,0x110101020011,[.raw 2 0x35ddff5 12 0x12f02010401370135012d06]⟩,⟨2,0xa8dead49b985580850,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xcd50a3ba7ec99bfd6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xf478e6a9b6975e1be4,0x110102001110,[.raw 2 0x35dff57 23 0x12d02283832371935192f012a04201e190417040e5513]⟩,⟨2,0x3d438776e6b74d4d48,0x1000102111100,[.raw 2 0x1fdf55f 25 0x18c380537053541333c32053102263419020f018213012c02]⟩,⟨2,0x536377207c19c61c98,0x1000120111100,[.raw 2 0x1fdf55f 25 0xa380f37143505340a331e24041f0219021802101e15012c02]⟩,⟨2,0x10168f02f5c101422,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13302012c02]⟩,⟨2,0x2daeacd4af0e1c05fa,0x110101001210,[.raw 2 0x35ddf77 8 0x12d020135020004]⟩,⟨2,0x5e3a03de771a0406da,0x120101011000,[.raw 2 0x37ddd7f 19 0x1340205350a240a22021d04160215020e0f0f]⟩,⟨2,0x66b9519bf09ed95e6c,0x110101002100,[.raw 2 0x35ddfdf 8 0x138020137020104]⟩,⟨2,0x9d0d6e50c3ca1bf7cc,0x110100201100,[.raw 2 0x35dff5f 24 0x138022204012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4308.length) := [(0x3cea475b27dba64f13c,12,13),(0x102277fee2f28b2083c,12,15),(0x2167517df37d300f264,12,22),(0x2fb1d9f02c42182dbcc,12,33),(0x49713aee7b3b34f3e2,12,38),(0x600907c7881610d5ca,12,40),(0x17ba0c9eb30961585f8,13,36),(0x565468846fdd929a48,13,44),(0xa070d78af6f8ce7a94,13,54),(0x3a2d278254fccca1c0,14,14),(0x34ac227723f85c7ec,14,19),(0x1312de03cd639ec57c,14,22),(0x1eaee5f9fce413f0162,14,45),(0xe47980250dae1e6ada,14,56),(0x1112f5c00b70d71f2c,16,22),(0x14b1dfc9cadcea852f8,16,26),(0x22df9ecf5ff377662c,16,29),(0x2aac191cc2ea482bbe,16,51),(0x7965da735d0af0a37c,16,54),(0x454999a2d6132c3db4,18,29),(0x35e32dcd2c947c7ffc,19,22),(0x36834d59d514ac47f8,19,26),(0xff7c6a76830d3409c0,19,35),(0x18f6d04613d66fb02d2,19,45),(0x14f1df11a1377d6b8ee,19,51),(0x38560cdce7d8d7be9a,19,53),(0x1ab0ecb1190a244e510,20,36),(0xaade749073c2239dfc,20,44),(0x8e7e73a6d346146040,20,56),(0x412eeb0419de8909980,22,34),(0x9e53006769d814448,22,42),(0x3ad311bad8d08415858,22,56),(0x588dd4c370c96b24ee,23,44),(0x4935c7edcd76d977c,24,39),(0x3c4fae37919994beec,24,43),(0x8e87bc51d747ae93c0,25,25),(0x7982b97c3279ac1b28,25,29),(0x28be73eda726cc08434,25,36),(0x5589f7d7e3f370a5b8,25,49),(0x3c9e05074ae6ebb4d8,26,34),(0x4d741e8fcc18b4eebde,26,54),(0xc5a61cf0ee2bff1a5c,28,34),(0x348c87161c03062d7c,29,35),(0xcca2cf9d45cffb4dc,29,40),(0x1974fe6e2bba07d34a4,29,44),(0x10411f94484d87b2940,29,47),(0xe6a0546eeae3e3f56c,29,52),(0x35134758082be4d375c,29,56),(0x4d894cd328c148fb3dc,32,36),(0x854f81bfbdfeb4d9f1c,33,34),(0x165497bc50b50a1e306,33,44),(0x50515b3892711ba0d6c,33,56),(0xac16889a1367e34b2a,34,38),(0x615898810a9ed15cc8,34,40),(0x338e1c0ce998ed82fa,34,42),(0xfc970c2b37d230636e,36,38),(0x43feab75c68fb750fc,36,39),(0x591d8613b34fd727dd6,36,52),(0x57caef192d9d10bf6c,38,54),(0x24a8bb6f83edd83c8b,39,43),(0x3170cbb825e2443508,39,44),(0x3d9f52e5ab61dcba,39,52),(0x93248811fe5ba87fb3,39,53),(0x1c77f307876e9a0301,39,54),(0x8b8b20e0f2ba631f58,39,56),(0x1bf7de21350ba94815,40,44),(0xab3937af584abf374,40,52),(0x8a6eeaf3c4ce7f62da,40,56),(0x3cb10e818e96e0c188,41,44),(0x122b6024aa0f93f014,41,49),(0x43c1096f84ad55cd0,42,51),(0x61b9176620b5b752,42,56),(0x119e807deb4f6d0667a,43,43),(0xe41591efe3089a9937,43,51),(0x36e3d663a1a939b96d,43,54),(0x38c871f14bb1eaf7674,45,45),(0x1e82e5400d8b1c1239c,48,49),(0x2409696779f06f07940,49,49),(0x34fcd3824c871287353,52,54),(0x5c6f0d6155591f22c97,53,54)]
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
theorem conclusion : AffineWireTree.Solves t4308 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4308

namespace W113Vega13.C00.N4310
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4310
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4310.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x20aa6,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013702]⟩,⟨2,71245,0x110101001120,[.raw 2 0x35ddf5f 6 0x12d02013802]⟩,⟨2,86364,0x101201011001,[.raw 2 0x377dd7d 10 0x1360201390224022306]⟩,⟨2,0x1e043,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1370135012d022408012c02]⟩,⟨2,49577,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x25911,0x102101011001,[.raw 2 0x37ddd7d 8 0x136020139022304]⟩,⟨2,0x1970e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,42759,0x120101010001,[.raw 2 0x37dddfd 12 0x12f0201390137012d022308]⟩,⟨2,0x261d7,0x100100121100,[.raw 2 0x37df75f 17 0x12b0205390a34052e06190216020e0a0d]⟩,⟨2,57502,0x1010110200110,[.raw 2 0x1dd7fd7 12 0x13902240223060136022304]⟩,⟨2,21609,0x1021010101110,[.raw 2 0x1f77757 12 0x1390137012d022308012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4310.length) := [(1867,0,0),(6364,0,1),(4472,0,2),(4376,0,3),(5938,0,4),(6290,0,5),(5692,0,6),(4835,0,7),(5624,0,8),(4985,0,9),(4513,0,10),(3996,0,11),(4903,0,12),(2333,1,1),(5802,1,2),(6634,1,3),(4536,1,4),(3808,1,5),(5332,1,6),(6877,1,7),(4814,1,8),(4685,1,9),(4949,1,10),(7168,1,11),(6245,1,12),(1631,2,2),(5936,2,3),(6082,2,4),(5523,2,5),(4415,2,6),(5557,2,7),(4615,2,8),(6330,2,9),(5773,2,10),(4016,2,11),(4626,2,12),(1422,3,3),(4986,3,4),(5905,3,5),(7195,3,6),(4229,3,7),(5425,3,8),(4180,3,9),(4471,3,10),(5636,3,11),(4542,3,12),(0x16dc64,3,43),(0x133734,3,52),(2792,4,4),(5179,4,5),(5625,4,6),(5181,4,7),(5821,4,8),(4170,4,9),(3883,4,10),(5872,4,11),(6319,4,12),(2361,5,5),(4705,5,6),(5717,5,7),(5533,5,8),(5304,5,9),(5008,5,10),(5597,5,11),(5824,5,12),(1746,6,6),(5327,6,7),(3969,6,8),(5962,6,9),(6542,6,10),(5143,6,11),(5792,6,12),(1556,7,7),(4027,7,8),(5234,7,9),(6742,7,10),(5229,7,11),(4568,7,12),(2364,8,8),(6258,8,9),(6396,8,10),(4249,8,11),(4869,8,12),(2546,9,9),(5117,9,10),(5136,9,11),(4537,9,12),(2234,10,10),(5409,10,11),(4357,10,12),(2434,11,11),(5330,11,12),(0x81da8,11,45),(0x3148d,11,50),(2869,12,12),(0x90eeb,12,25),(0x47a5a,12,26),(0x1d9a79,12,54),(65215,14,54),(0x7e8c6,16,52),(0x5cc8a,18,47),(3226,18,52),(0x4e55c,18,53),(0x4dd8c,20,52),(0x3a2bd,22,43),(64052,23,52),(0x1b651,24,52),(0x1743c9,25,34),(0x6b0bd,25,36),(0x4db9e,25,44),(0x4b813,25,47),(0x9675e,25,49),(51817,25,57),(7919,26,39),(0x4bba4,29,52),(0x10b487,31,34),(0xd7db1,31,36),(0x2dc04,31,44),(33943,31,49),(0x48452,33,36),(0x17bfcf,34,45),(0xf6d52,34,48),(0x439837,34,50),(0x3ebd96,34,53),(0x19322f,35,36),(0x383ca,35,43),(0x3ffef,35,45),(0xb53f0,35,47),(0xf5b4c,35,57),(0x426fd0,36,45),(0x70d33,36,47),(0x163f0e,36,50),(0x33584e,36,52),(0x505bd4,36,53),(0xe05cb,36,54),(10802,39,45),(41071,39,50),(29645,39,53),(15328,39,54),(18853,40,52),(943,40,54),(55623,42,45),(0xb2a18,43,45),(0x6a384,43,48),(0x385db,43,50),(0x1a2ea2,43,54),(0xaf236,44,45),(8992,44,47),(0x79dc8,44,48),(0x2533d,44,50),(52847,44,53),(0x74d02,45,45),(0x17432e,45,49),(0x46cc0,46,52),(0x2a1d7,47,49),(0x589ce,47,54),(0x104b61,48,49),(0x74413,49,53),(70153,49,54),(0x6a10e,52,52),(0x147fb4,52,56),(53553,52,57),(0x32c16,53,54),(0xe2f98,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(484,![0,4,-1,2,3,-1,1,0,-3,-3,-2,4,4]),(676,![2,39,-10,15,25,-5,11,3,-30,-34,-23,35,40]),(658,![32,-40,14,33,-13,-26,-14,32,7,1,-4,22,19]),(85,![24,-2,28,-11,-5,-3,-5,-40,-15,-5,24,17,3]),(268,![4,6,-31,35,20,-1,-40,-8,-28,24,30,-17,4]),(540,![40,-13,-37,-33,19,-6,23,10,-26,28,-12,24,-28]),(644,![16,-33,-6,-9,40,21,-13,-27,22,-8,-31,-20,26])]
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
theorem conclusion : AffineWireTree.Solves t4310 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4310

namespace W113Vega13.C00.N4312
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4312
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4312.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x22c70ce617c709fed3b0f8,0x110101020001,[.raw 2 0x35ddffd 12 0x12f02013801370135022d08]⟩,⟨2,0x10fa1d089eddc96833b8e4,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1370135012d022408012c02]⟩,⟨2,0x9b2ebf52aee645dabda56,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb75ffe402c36177539270,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x21758b7e428abdbe1d1d7c,0x120101011000,[.raw 2 0x37ddd7f 19 0x1340205350a240a22021d04160215020e0f0f]⟩,⟨2,0xc5ee4f3ebeffb558fa078,0x110101020011,[.raw 2 0x35ddff5 14 0x138012f012d0601370135012d06]⟩,⟨2,0x3a99f08fdba17a5815d84,0x110102001110,[.raw 2 0x35dff57 23 0x12d0205390537053505310530052f04190217040e1413]⟩,⟨2,0x109829927b5439d719c9a0,0x110101001210,[.raw 2 0x35ddf77 8 0x12d020135020004]⟩,⟨2,0x9529ca66a7de8ad579668,0x110101020110,[.raw 2 0x35ddfd7 12 0x1380135012f022d08013702]⟩,⟨2,0x68b82b4ba4cae51facede,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13002013a0138012d022308]⟩,⟨2,0x2725da841e7097274a2ce,0x1101201010011,[.raw 2 0x177ddf5 10 0x13a0138012d06013002]⟩,⟨2,0xa016f91227dedb2bd8a98,0x1001020111001,[.raw 2 0x1f7f57d 12 0x137020135012d012c022408]⟩,⟨2,0x1250d90fa2365f1fe02aca,0x1001010110021,[.raw 2 0x1f775fd 6 0x13802012d02]⟩,⟨2,0x42ebe3d68867a3d015c6e,0x1001010112001,[.raw 2 0x1f775fd 6 0x13702012d02]⟩,⟨2,0x1cd7be49e2543df0700fb0,0x1101201010001,[.raw 2 0x177ddfd 10 0x13a0201380130012d06]⟩,⟨2,0x17e68cf0e87fdc69bba6aa,0x10210101100,[.raw 2 0x3df775f 10 0x13002013a0138012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4312.length) := [(0xcd133e2af89020af0c844,13,57),(0x4c0ccaab65505a36eac044,13,58),(0x6daa7396b4607bd99e048,14,16),(0x2cf9fad4a37b04412603e0,14,22),(0x141b520651206a92da94,14,40),(0xcb6b9abbfddbfe9c2e32,14,42),(0xb3502144794b4bef2cee8,14,47),(0xc26ebb70715aac255eccc,14,58),(0xbbc739ed556e7b985a474,16,22),(0x23db0d3760318d9e5f630,16,26),(0x209cd1d6f9f0f2d0cc37e2,16,51),(0x15de315e0a78f46c9f26f0,16,57),(0x6bbb1c8948991d595aeec8,17,58),(0xa9f7e80fe0ab028fc9bb4,18,51),(0x1813157baa13e5f3ea1f8e,18,53),(0x14070f95985122e7b85016,18,58),(0x4e08e19ca57c521df612e,19,51),(0xc25a6a7c8113b5bcf7c0a,19,57),(0x2532b8e019c23387f0f9c4,21,44),(0x68d99a2f97a7ca39892c0,22,22),(0x7ee790ab7e4d3f437103e,22,52),(0x1c234d8b75b589dc6e1794,22,55),(0xcf31f7aa7889885c91ebca,22,58),(0x439799173de5535b3efdc0,23,53),(0x1dcc68ed66bd293bfab57c,24,43),(0x68aff477ba7d433fd9c44,24,55),(0x86280f3a4147a57426184,25,25),(0x258e428b4f0a1346d8bca4,25,34),(0x4aebaf2af9f6033a1896a,25,39),(0x345fbde10bdbfd233e3f88,25,43),(0xc9ebb96a408b285d4987e,25,44),(0x2c7a8554535a52f33a4750,25,49),(0x832482dfd31720f78e276,25,56),(0x152fee5d66af1527a10c6,26,39),(0x4097f3a66cea231275121a,26,43),(0x1a564703f32423b9e4dd4c,26,55),(0x5c00dea52170e3699e542a,26,57),(0x1cc14be32251aec5ed90a,27,44),(0x19f4d5d1b1907ea5485f8c,27,57),(0x2618a32646b059a7463e80,29,45),(0x4a04456cfd6c8c0fe5b252,29,49),(0x6dd2ab5f2f854452482f6,29,57),(0x19009679d83fd3478dc3ac,29,58),(0x2decf2b0cb981b13eb0f00,30,43),(0x7cfe9eed809c5e8645c90,30,44),(0x1767ecf9ded017152502c4,31,34),(0x347d52b2e6a05fa6af9094,31,35),(0x5fb8f5fe89accab2a2b0b4,31,44),(0x2efd0bc7971a61760351c8,32,36),(0x4b79820381c1a7372f9a,33,39),(0x3306f61a4ec6be050173d6,33,45),(0x3f99c54fcd7b9f299e8752,33,52),(0x18040e4b141a6ccd7a81d0,33,58),(0xfdf4f49a5a9f06a558c64,34,38),(0x18e217e7aac6072f1cdd14,36,38),(0x72a31535bde2fca9b0c5f,38,54),(0x295a2ef74980b71e6fa8d,39,43),(0x5b15f1b3c7961242f1617,39,44),(0xf57afa22656923ab3c79b,39,45),(0xccfdda3ff4964694141db,39,48),(0xee0fd8ccdc7af187e4c13,39,53),(0x1b341d3efa0475ee5e688,39,57),(0xb4637a302562513dff68f,40,52),(0x69406d02e171b9f91af2,41,45),(0x716ecac7c34b8e7946c7e,41,57),(0xad45126de5deac8504a33,42,45),(0x42823812a64bc38e47443,42,47),(0x1f60455a0c2a15a212e46,42,49),(0x6357d1c702702485ed529,42,53),(0xe473a9b2e90c4ef39f6e0,43,43),(0x47de582f0328a271bdf1ae,43,57),(0x3130e482d88c91bfdf21e3,46,58),(0x7aeeab07d6aab08083964e,48,48),(0x1f7de3061dcabea5e79951,50,58),(0x393cbe2d34531ffaa8fc2a,51,51),(0x473e4f56d5e67b4c863ed6,53,54)]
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
theorem conclusion : AffineWireTree.Solves t4312 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4312

namespace W113Vega13.C00.N4313
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4313.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x5bdf785e82492cabeb7233c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4605a4ab36d968b6dd0b7aa,0x110101020001,[.raw 2 0x35ddffd 12 0x12f02013801370135022d08]⟩,⟨2,0x8e7c336ffe94b47d42d5d58,0x120101010001,[.raw 2 0x37dddfd 10 0x12f02013a020c020906]⟩,⟨2,0x1b3358e5cb3b9b7345fa00a,0x110101020011,[.raw 2 0x35ddff5 25 0x53a05390533052f1424061d020e020d141101370135012d06]⟩,⟨2,0x430f9567234dc0d279824ce,0x1000120111100,[.raw 2 0x1fdf55f 25 0x53a053905370f35053405331e24041f0618140c1e15012c02]⟩,⟨2,0x18b0a56410691a24fcc927e,0x121101010001,[.raw 2 0x375ddfd 12 0x131012e012c06013a020c04]⟩,⟨2,0x5754443e2fd71447ee0f980,0x1001102110000,[.raw 2 0x1f5f5ff 17 0x13102053a05390534041f021a040e0f0d]⟩,⟨2,0x4658f83a0b4138fbe4d95a,0x1001101210000,[.raw 2 0x1f5ddff 29 0x13102233a23390f381e2e1e2c0f2b012a041f061a06160c10040e4b19]⟩,⟨2,0x1e50f6d3f33c907c11b8758,0x101101210001,[.raw 2 0x375ddfd 29 0xf3905370a360535053105300a2b012a081d021902181e17013a020c04]⟩,⟨2,0x254d234df85918ff855463a,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b020a3a053914311e2f192c012714240c19121602151e0c3717]⟩,⟨2,0x3deb15e3afc03fb02aa4388,0x110102001110,[.raw 2 0x35dff57 23 0x12d0205390537053505310530052f04190217040e1413]⟩,⟨2,0xf35821ca60c1645bd0564,0x1101101012001,[.raw 2 0x175ddfd 8 0x136020c04013a02]⟩,⟨2,0x307d0858a290e647ab923e,0x1001010121100,[.raw 2 0x1f7775f 25 0x1370135012d06053a05390533052f1424061d020e020d1411]⟩,⟨2,0xd937b38b22bbac90e4d4e0,0x110012001111,[.raw 2 0x35f7f55 17 0x53a05390534041f021a040e0f0d013102]⟩,⟨2,0x450497c24a525f467afdd48,0x1001020111001,[.raw 2 0x1f7f57d 12 0x137020135012d012c022408]⟩,⟨2,0x31d32d56b0b1dcf0e348ae0,0x1001010112001,[.raw 2 0x1f775fd 6 0x13702012d02]⟩,⟨2,0x1900e5e285ea79d2947f422,0x111021000011,[.raw 2 0x357dff5 25 0x12c02053a053905370f35053405331e24041f0618140c1e15]⟩,⟨2,0xd3ccee058dbce0505ecbdc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x41af525c816750f3e34344,0x1010010120110,[.raw 2 0x1df77d7 25 0x193a05380f350f330531142f0210040e040d0a0c1915013602]⟩,⟨2,0x15626f11b26a8eb014d18ae,0x1010012100110,[.raw 2 0x1df77d7 27 0x2d3a0a390535053405331e31052f28240219120e140c2317013602]⟩,⟨2,0x53526c4160db84ea7148406,0x10010201110,[.raw 2 0x3df7f57 23 0x13a0202933501af2f0b2a04292821461301dc1205d50f]⟩,⟨2,0x1393cdd3aeee33e58a3b5fa,0x110010201111,[.raw 2 0x35f7f55 29 0x233a23390f381e2e1e2c0f2b012a041f061a06160c10040e4b19013102]⟩,⟨2,0x76d9077eba3fb8904926cc,0x1010010201110,[.raw 2 0x1df7f57 29 0x13a020c040f3905370a360535053105300a2b012a081d021902181e17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4313.length) := [(0x12c87ea9fae3431f6894104,12,13),(0x565d65aa005bd79beedd424,13,36),(0x87b15b5d0d2581713ea8fc,13,54),(0x565e42ba69187ad1db257d4,14,14),(0x5643cf8786668ff4db5ac08,14,16),(0x5648f8b9bd2f7bbd352013c,14,18),(0x7ba00e82c6dbd4213163920,14,22),(0x10cb41c4fd904fd7f6c0708,14,31),(0x12f405a52b5e8c992d41a6de,14,44),(0x8d3733f52a4b3d5efaabdd4,14,54),(0x17d266ee47c4f75e65ca13c,15,57),(0xcc47dbe399997902099b6dc,16,51),(0x1d4ea41b930d6fbfa44057a,16,52),(0xeab8e829e3e0fad2228aec,17,57),(0x208bac9f4443e0f2b0eb0308,18,53),(0xe396710d878cf130df6845c,18,57),(0x34b31b401041dfcb76c5b4,19,25),(0xc88b9ede68da93c72d17348,19,43),(0x5a37284335d73b889ffab8c,20,48),(0xac645f0bbfadffe1aa82756,20,53),(0x14e508c0072cc60eb5cb338,20,57),(0x313071f0a0d8746e8d77c6,22,47),(0xcc3b2fd34a41a30ad16a520,22,52),(0x11f6a8204cc61b50092b96e,23,53),(0x1b8d265f8201508abfb1b30,24,25),(0x8badfc0bc97a82757dde634,24,57),(0x22c5da3c58ffc833db50b78,25,25),(0x468ea30e8399f8e2e570508,25,29),(0x2c7739b56a9d44a3e7c2abe,25,54),(0x52273290bc7937c0ceaec20,25,56),(0x2049cc9c36068d1fa195c24,26,36),(0xddc8372cf93636e6fa8686,27,44),(0xc3b06f664f56fb8dec1a7a,27,54),(0xa0951a05d91a10bd4aa40c2,29,47),(0x14a18fec1448c4e3b0a0306,29,52),(0xd13203f1aa93e8fad8d930c,29,57),(0x3e6b4338c2ffea7774b74ee,30,54),(0xa405ad75fbe9784bbecc35a,31,43),(0x68b6a5d8b229bb1667d20e8,31,44),(0x901b75f92e4366f237c1bc0,31,45),(0x98432f98b2de7da8a2606b4,33,36),(0x1cb9790111384f82716ae6e,33,45),(0xd3cb1eeb5ada14ef8a425e6,33,52),(0x23d1f6e86ebce21cdcfa5ec,34,38),(0x6740183477ec3b581b3f2be,36,38),(0x2aade91e46f1852196f5e68,36,41),(0x2984a7e7189e1695214333f,38,54),(0x1619b0ae5e021ee0b7dc3,39,39),(0x1f21da089571c5147aa2088,39,45),(0x12570e857736af30d300ef2,39,48),(0x1683bbe73d895b7d8cd9a6f,39,49),(0x42b7a9b227ced7cb844a5c,39,52),(0x7de907052a12f021216044,39,53),(0x42d8eaf7af42c559860c66,39,58),(0x125cb75c81591d46354407d,40,52),(0xa725e32547f4a3d3a7db8e,40,55),(0x61eaf1a65791cc7518af5a,41,51),(0x7603f4937521b3e5339140,41,52),(0xa837ea308ad58643252bb8,42,45),(0xc9e19a672c0da0ae8dde4b,42,49),(0x22d86545f46d92133f59dac,42,53),(0x479953a8f2086d8c6e9fc0,42,54),(0x23a4d43e4d31e57ea73ed74,42,58),(0xa72abe9bddcb364253bf58f,43,43),(0xa99592ba87be8f2690a6fae,43,51),(0x9d262029fab79e3030ab860,46,57),(0x1b13e6b47ddda8ff0267e0b,47,51),(0x2476efc944b0df3da99000eb,48,58),(0x17d71f57cf9bc5c2d9ed7032,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4313 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4313

namespace W113Vega13.C00.N4315
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4315
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4315.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x95ea2b76a4efb1b8,0x110210001111,[.raw 2 0x35f7f55 10 0x1370132012c06013102]⟩,⟨2,0x10737109f0d9e7b16,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1350224020306012c02]⟩,⟨2,0x1dc9da340c544c156,0x110210001110,[.raw 2 0x35f7f57 10 0x1370201320131012c06]⟩,⟨2,0x1572c44d82c095f04,0x110101001210,[.raw 2 0x35ddf77 10 0x12d0201350132012c06]⟩,⟨2,0x98b9cd6d54e978c,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201350203020106]⟩,⟨2,0xf688bd90c62d87a0,0x120101010001,[.raw 2 0x37dddfd 10 0x12f0201360209020306]⟩,⟨2,0xc48d5ccc0a57317a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa8edd94c67a4176c,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020a360531052f052d0a2c02190217041602120f13]⟩,⟨2,0x637c3322f5b69e2c,0x101101210000,[.raw 2 0x375ddff 16 0x131012c012b0601360132012c020308]⟩,⟨2,0x515b52b89e35b57a,0x101101210001,[.raw 2 0x375ddfd 14 0x1320131022c012b080136020304]⟩,⟨2,0x67304e7496627108,0x121101010001,[.raw 2 0x375ddfd 10 0x12f0209040136020304]⟩,⟨2,0x1253849dfcc4ec3be,0x110101021000,[.raw 2 0x35ddf7f 17 0x1340205360535052f021b061a02130f0d]⟩,⟨2,0x6de0d88859643282,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x1310201370132012c06]⟩,⟨2,0x4ac6f05a27f2bbb4,0x1001010121100,[.raw 2 0x1f7775f 10 0x135020304012f020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4315.length) := [(0x23e0c6633a1a1b38c,3,14),(0x7212eac11431bf2e,3,40),(0x6e30c155eb869ad80,13,36),(0x9a4b5db58b58918c,13,55),(0x2c69071dee6f3534,14,20),(0x52ae83d67c03a424,14,22),(0x14e9b9d7898330b98,14,29),(0x19ef1e30a37f944e,14,39),(0x46aad88fc0cb86d4,14,44),(0x101f9812212328e56,14,45),(0x76f96965511c96d0,14,49),(0x504d0e2052ce1be8,16,43),(0x4832956e88f3fece,16,46),(0x11618fdd9cef094c2,16,52),(0x795cf728ac7c5a04,16,54),(0x4b446f923537408c,17,18),(0x4a882f0ea17427e40,18,35),(0x6d3a1e6a6b486fdea,18,46),(0x297c0bfee353de292,18,49),(0x6056182603028e0d6,18,53),(0x3e1e3f89a3d3d7518,19,35),(0x1871ab2d1d30e8ba2,19,43),(0x5831a665400b128a,19,47),(0x46381804ff9aee86,20,48),(0x7ad19e340242077c,20,53),(0x24d99114b2147c18,22,40),(0x3382fc98f1cce498,22,53),(0x5c3aa28baabbd3d8,23,53),(0xae386d927471761c,24,45),(0x6d9115928414930a,24,48),(0x48c4482a11f0d684,24,52),(0x1ec536e8eec4bc7ee,25,44),(0x29969bdb356776916,25,47),(0x15ce76423dd7f385c,25,53),(0x3eea608c1c9415b32,25,55),(0x1cdbcd1c55f7f5936,26,44),(0x280125eae6ab84b04,26,54),(0x5230036f3019088b6,26,55),(0x3e62993ce1617544,27,48),(0x52de7efc3fdc6e780,29,35),(0x1d6c28b652bc8e3d8,29,43),(0x10a222eb68171749a,29,47),(0x4b8d10c0fbbe62dfe,29,52),(0x337f08b0594e9f872,31,43),(0x15ee2e1151620b35a,31,44),(0x20f873e1ddd3f8078,31,52),(0x79dc46d6d08e0d3e,31,53),(0x2a9e9ed46e91062f2,31,55),(0xd6886bcad5e6d028,32,36),(0x30f1dc15bdf8bcce4,33,36),(0x6f3d1502c45dadb2,34,50),(0x2d3a2ee6940c7c84,35,42),(0x75d9d405fd4e140,38,52),(0xc869e2a0a9c4021,39,50),(0x6ba5f0161ca8a99e,39,52),(0x32c4830a77088dac,40,45),(0x22c30558b6faa443,40,46),(0x419b963a4c99b7e7,40,50),(0x22f69eb11685e206,40,52),(0xd52c7f61e85087b,41,52),(0xecfa74a52fcf8112,42,45),(0x2122cf62551a68d,42,48),(0x9210f123fbbd4364,43,43),(0x9618c77d7aed81eaf,43,51),(0x5f1a79023c4d9cc42,43,55),(0xafdec8c3444200ea,45,48),(0x30b98b62ba82149f5,47,51),(0x906d616d28584a711,48,48),(0x228c2a04b9c5d2e9f,48,49),(0xa134497f2a0aa3656,49,49),(0xbd9c06d2cc6cc875,50,54),(0x1f955fae670209048,51,54),(0x8a2127d4311bab0b0,52,52),(0x71f4fc2e0c44bd13c,52,55),(0x708c98353354efd79,53,55),(0x1238169126c0a4b1d,54,54),(0x6c01fb3862752be48,54,55)]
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
theorem conclusion : AffineWireTree.Solves t4315 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4315

namespace W113Vega13.C00.N4316
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4316
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4316.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x862f384cd10,0x1000102111100,[.raw 2 0x1fdf55f 14 0x1370135012d022402030a012c02]⟩,⟨2,0x2587d5df9476,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1350224020306012c02]⟩,⟨2,0x1a9260557470,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x19c36df4458c,0x110110201110,[.raw 2 0x35d7f57 19 0x530052c052b021e021d021a04100f0f013702]⟩,⟨2,0x7fcb66bab40,0x110102001110,[.raw 2 0x35dff57 8 0x12d020137020704]⟩,⟨2,0x22ce635463c6,0x110101001210,[.raw 2 0x35ddf77 10 0x12d0201350132012c06]⟩,⟨2,0x4502f4807988,0x120101010001,[.raw 2 0x37dddfd 10 0x12f0201360209020306]⟩,⟨2,0x1682bad6bd74,0x110112000110,[.raw 2 0x35d7fd7 14 0x135012d012c0224080137020304]⟩,⟨2,0x1bdaf29a00d2,0x110112001110,[.raw 2 0x35d7f57 21 0x53505340a2d052c041f0219021802100f11013702]⟩,⟨2,0xb3b98ade22c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x11d92f19ba84,0x110121000011,[.raw 2 0x35ddff5 10 0x12c0224040135020304]⟩,⟨2,0x1686a7c1de24,0x121101010001,[.raw 2 0x375ddfd 10 0x12f0209040136020304]⟩,⟨2,0xac7c937f184,0x110110201100,[.raw 2 0x35d7f5f 10 0x130020b040137020104]⟩,⟨2,0x1c52f29c30d4,0x1001010121100,[.raw 2 0x1f7775f 10 0x135020304012f020104]⟩,⟨2,0x3359a2a8ff42,0x101101210001,[.raw 2 0x375ddfd 27 0xf3705310f2c142b0a240a22021d041b0217021219150136020304]⟩,⟨2,0x10f7e4e38172,0x101101210000,[.raw 2 0x375ddff 16 0x131012c012b0601360132012c020308]⟩,⟨2,0x3dcf4084a3e,0x1001012110001,[.raw 2 0x1f775fd 8 0x137020704012d02]⟩,⟨2,0x54b793ea38c,0x1021010101110,[.raw 2 0x1f77757 10 0x1360209020306012f02]⟩,⟨2,0x174abbd84f74,0x111012000011,[.raw 2 0x3577ff5 14 0x12c0201370135012d022402030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4316.length) := [(0x11856fba3bd6,3,40),(0x1d25749e6479e,3,46),(0x15f116e528f7a,3,52),(0x10c32497cc6fc,11,26),(0x26a18852e66c,12,13),(0x999c1475c4a8,12,26),(0x130d7a961931c,12,51),(0x1160cb4dbedf4,13,36),(0x1273bd7e5e1c,14,14),(0x613e5ce5e864,14,18),(0xb04af8796f8,14,22),(0x42cdb7e92ed4,14,29),(0x948227ff3a0,14,43),(0x42b6864816e,14,44),(0x26c6781a77e0,14,45),(0x3965ac971670,14,46),(0x3e309dfd9844,16,43),(0x740a44c60940,16,46),(0x7ddcbc27c966,16,52),(0x9a637ec03894,16,54),(0x13308e84f6774,17,36),(0xe6259577ea92,18,43),(0x3e03e1d45e4,18,46),(0x10110bb746c42,18,52),(0x695a650d272a,18,54),(0x16270a335a819,18,55),(0x43a3a52f6bb0,19,43),(0x48f0e6bb9714,20,48),(0x125b0b4abf32,20,54),(0x8c7cda1a3a77,20,55),(0x511a5dc5335c,21,44),(0x172525a598dc,22,22),(0x7aa5479c93e,22,44),(0x26860d6f5662,22,50),(0x3d6070bf09e,24,39),(0x3880ad5fb20,24,43),(0x18336c21bfda,24,45),(0xb87fe223f86e,24,48),(0x4c71176db9b8,24,52),(0xa30b342ec6,24,53),(0x39a41b0fa7eb,24,55),(0x516ad56a8ca8,25,29),(0x130305a5b93a,27,44),(0x19ea62d64d07,27,55),(0x10939c8cad206,29,43),(0x19cb0b9c906,29,44),(0x1f610d62a66e,29,47),(0x17b3413a1b3c8,29,52),(0x29f7f18de40c,29,54),(0xc345e119d4bd,29,55),(0x4dbb083e1762,31,43),(0x7f3311054006,31,44),(0x573d1f06b90a,31,46),(0x744e2df3e2ac,31,52),(0x12fff073d6b20,32,36),(0x68b1595350ca,33,43),(0x65406c9c9c,33,44),(0x150dbd74afce0,36,52),(0x12ed281688e8,36,53),(0x1745ba708eca6,36,54),(0x2365f6e9876ae,36,55),(0x15a38ac362ea,39,45),(0xecc0996d08,40,43),(0x7ed2d37ede2,42,43),(0x163d73626365,42,45),(0xb38fabf9c7e,43,46),(0xf7eb80b2f543,43,50),(0x2f57f7fdb2ad,44,44),(0x1ce6ea0ef0b3,44,55),(0x86c1533b4af2,46,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4316 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4316

namespace W113Vega13.C00.N4321
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4321
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4321.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xc520fb2c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xf0e4dee,0x110210000111,[.raw 2 0x35f7fd5 10 0x1360200040131020304]⟩,⟨2,0x1a90e1de,0x110201000110,[.raw 2 0x35fdfd7 28 0x13702413819361933282f03280a1d1e1a0619101804171e03018c17]⟩,⟨2,0x1b0c2c8,0x110201010001,[.raw 2 0x35fddfd 12 0x12f02013601340131040308]⟩,⟨2,0x18c402c6,0x110101010002,[.raw 2 0x35dddff 8 0x12f020134020304]⟩,⟨2,0x2aa2385c,0x120101010001,[.raw 2 0x37dddfd 10 0x12f0201350209020306]⟩,⟨2,0x468ae8c6,0x110201001110,[.raw 2 0x35fdf57 27 0x12d0219380a360f3405320531232f1e22021d08190e18060d3717]⟩,⟨2,0x2ce9f8d0,0x1001210100110,[.raw 2 0x1f777d7 14 0x13601340131020308012f020304]⟩,⟨2,0x336e99c,0x1001210101110,[.raw 2 0x1f77757 12 0x13601340131040308012f02]⟩,⟨2,0x2218297a,0x1001210110001,[.raw 2 0x1f775fd 27 0x19380a360f3405320531232f1e22021d08190e18060d3717012d02]⟩,⟨2,0x44a949a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xc3332a,0x121011000011,[.raw 2 0x3775ff5 12 0x12c0201350131012e020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4321.length) := [(0x743a6e60,2,53),(0x248bca62a,2,56),(0x128006d14,3,13),(0x3fce894,3,29),(0x322c074,3,31),(0x107fc58e8,3,33),(0x2ca4b78a,3,38),(0x150f60c,3,40),(0x104804be,3,41),(0x52188218,6,29),(0x5ee77e18,6,34),(0x171ad6638,6,53),(0xd161de5c,11,24),(0x1a9aa39e4,11,26),(0x18f27baf6,11,46),(0x1e25c3cd8,12,14),(0x1a1212544,12,46),(0x2d9c1cf8,13,13),(0x7a73448c,13,43),(0x106109af8,13,49),(0x5f8352ca,13,54),(0xa18f6a1e,14,44),(0x709f2228,14,54),(0x71c70e9a,14,56),(0x22afff90,16,24),(0x7079a7dc,20,55),(0x9f723004,22,35),(0x3b9f77d0,23,47),(0x1194c5a58,24,34),(0xe4ee0d2e,24,44),(0x5457be90,24,45),(0xbe8c29c2,24,49),(0x1334f5cd4,24,53),(0x25f1e102,24,54),(0x270b1cbba,24,56),(0x39c5f94,25,40),(0x99c439d6,25,43),(0xa753eeca,25,49),(0x53e6e756,25,54),(0x1e8c986c,26,35),(0x20b79cd6,26,43),(0x24a00f72,26,44),(0x48777a2,26,54),(0x33dabaa0,26,56),(0x1944e6d4,27,53),(0x38ad1fa0,29,32),(0x1944e6d4,29,43),(0x59e783e0,29,45),(0xd1d95a4,29,47),(0x2e329f00,31,44),(0x1e2e7e44,31,47),(0x4b4785a6,31,53),(0x1fb8b2b60,32,43),(0xc0573ef4,32,49),(0x3c0634a2,32,53),(0x14d9a1ae8,32,56),(0xbd6f80c,33,43),(0x5af9dcec,33,53),(0x50a110f8,33,54),(0x4cabb02f0,35,48),(0x1a73ca7dc,35,50),(0x1fd8a63f4,35,51),(0x3ebc35ac,35,52),(0x14d7b41e,39,55),(0x9ec63fb,40,47),(0x22ffe4242,43,55),(0x7e588224,44,44),(0x4d5c6244,45,48),(0xa46f1dce,45,53),(0x1548e707e,46,56),(0x1031cbb1a,47,47),(0x14015e54b,47,48),(0x8dc1e322,51,55),(0x9d84a65a,53,55)]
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
theorem conclusion : AffineWireTree.Solves t4321 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4321

namespace W113Vega13.C00.N4322
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4322
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4322.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,41279,0x110210000111,[.raw 2 0x35f7fd5 10 0x1360200040131020304]⟩,⟨2,59729,0x110210001111,[.raw 2 0x35f7f55 10 0x1360203020006013102]⟩,⟨2,0x22143,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x23b0e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,34358,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x1310201360203020006]⟩,⟨2,0x2fcef,0x110210000110,[.raw 2 0x35f7fd7 10 0x1360201310203020006]⟩,⟨2,60161,0x101101210000,[.raw 2 0x375ddff 14 0x131012c012b0601350203020006]⟩,⟨2,30642,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020a350531052f052d0a2c02190217041602120f13]⟩,⟨2,0x2bdda,0x120101010001,[.raw 2 0x37dddfd 10 0x12f0201350209020306]⟩,⟨2,76244,0x120101011001,[.raw 2 0x37ddd7d 10 0x12f0203040135020904]⟩,⟨2,11894,0x110101010002,[.raw 2 0x35dddff 8 0x12f020134020304]⟩,⟨2,7240,0x1001010100112,[.raw 2 0x1f777d7 8 0x13402012f020304]⟩,⟨2,5832,0x121101011001,[.raw 2 0x375dd7d 10 0x12f0209020306013502]⟩,⟨2,11347,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4322.length) := [(2916,0,0),(5587,0,1),(5884,0,2),(5960,0,3),(6025,0,4),(6232,0,5),(6088,0,6),(5944,0,7),(6149,0,8),(5954,0,9),(5755,0,10),(5554,0,11),(5901,0,12),(2638,1,1),(6153,1,2),(6005,1,3),(5692,1,4),(6747,1,5),(6069,1,6),(6307,1,7),(6274,1,8),(5835,1,9),(5582,1,10),(4995,1,11),(5660,1,12),(2861,2,2),(5964,2,3),(6059,2,4),(5499,2,5),(6082,2,6),(5716,2,7),(5816,2,8),(5984,2,9),(6133,2,10),(6382,2,11),(6199,2,12),(2960,3,3),(5895,3,4),(5918,3,5),(5959,3,6),(5934,3,7),(5946,3,8),(5928,3,9),(5959,3,10),(5967,3,11),(5901,3,12),(0x57f31,3,14),(19664,3,15),(0xa5d49,3,22),(0x64b56,3,28),(68989,3,38),(479,3,40),(0x19c590,3,43),(0x11af21,3,46),(0x5338b3,3,54),(2915,4,4),(6322,4,5),(5947,4,6),(6221,4,7),(5985,4,8),(6001,4,9),(5678,4,10),(5507,4,11),(5596,4,12),(2193,5,5),(6678,5,6),(5603,5,7),(5413,5,8),(6547,5,9),(6251,5,10),(7242,5,11),(5678,5,12),(2135,6,6),(5588,6,7),(6087,6,8),(4926,6,9),(6313,6,10),(5890,6,11),(7275,6,12),(2764,7,7),(5900,7,8),(5668,7,9),(6247,7,10),(6412,7,11),(6549,7,12),(2844,8,8),(6186,8,9),(6084,8,10),(6473,8,11),(5811,8,12),(2627,9,9),(6147,9,10),(5734,9,11),(6829,9,12),(0xcee32,9,45),(2842,10,10),(5471,10,11),(5408,10,12),(2276,11,11),(5551,11,12),(2194,12,12),(0x1387f3,12,51),(34852,14,29),(12470,18,24),(0x1a562,18,43),(0x414b7,18,49),(0x98c57,18,56),(0x1cfa7,24,35),(0x4f780,24,47),(0x58ae1,24,55),(78703,25,47),(0x4e5d4,25,48),(0x8baf1,25,54),(0x1d1e4,26,36),(0x4bbbb,26,44),(7877,29,40),(0x3fbbb,29,43),(0x43022,29,44),(0x47ee9,29,47),(0x1e8ba,31,44),(58164,31,54),(0x10b212,34,43),(80262,35,43),(0xa2666,35,45),(0x187b4a,35,46),(0x1e08cd,35,50),(0x114c27,35,51),(0x4efb4,35,55),(43869,36,43),(0x3b74d0,36,46),(79032,36,48),(0x2b80ed,36,56),(24625,39,45),(32982,39,48),(32035,39,49),(34969,39,50),(4040,39,51),(18311,40,50),(99240,43,43),(0x2e7b3,43,45),(0x5b04b,43,47),(0xf207a,43,49),(0x81dc3,43,51),(0x199c6,44,46),(0xbf693,44,48),(0x3509e,44,54),(0x1c1ee5,44,56),(0x2f787,45,52),(0xc55a2,45,54),(0x7ae77,48,48),(0x846ba,48,49),(0x3c90c,48,52),(0x63bef,48,54),(64991,49,55),(21314,51,53),(0x79d01,52,53),(0x462ed,52,54),(0x3e70a,52,55),(0x35c66,53,54),(0x43c8a,53,55),(0x128ab1,54,54),(0x43cc7,54,56),(0x1b37e,55,55),(0x8eb39,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(867,![5,32,-29,0,39,-8,-10,38,-2,-40,-14,-18,-27]),(270,![7,18,-9,0,12,-9,-33,-20,-4,-19,18,25,40]),(925,![26,28,40,0,-37,5,-37,27,-27,5,-5,18,-23]),(791,![6,18,-11,0,7,-40,27,-4,-14,21,5,31,-14])]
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
theorem conclusion : AffineWireTree.Solves t4322 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4322

namespace W113Vega13.C00.N4324
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4324
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4324.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x21ed7,0x110210001111,[.raw 2 0x35f7f55 12 0x1370136012d020008013102]⟩,⟨2,4562,0x110210000111,[.raw 2 0x35f7fd5 12 0x13602000401370131012d06]⟩,⟨2,0x29bf9,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,37626,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,9307,0x110101000112,[.raw 2 0x35ddfd7 10 0x134012f012d06013702]⟩,⟨2,0x1c058,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013702]⟩,⟨2,2601,0x1001010111002,[.raw 2 0x1f7757f 10 0x137020134012f012d06]⟩,⟨2,84441,0x110101011002,[.raw 2 0x35ddd7f 10 0x137012f012d06013402]⟩,⟨2,65575,0x120101010001,[.raw 2 0x37dddfd 12 0x12f0201370135012d020908]⟩,⟨2,34147,0x1001010112001,[.raw 2 0x1f775fd 6 0x13702012d02]⟩,⟨2,70892,0x1001210101110,[.raw 2 0x1f77757 14 0x237013601340131022d0a012f02]⟩,⟨2,21414,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020a350531052f052d0a2c02190217041602120f13]⟩,⟨2,28895,0x1001210110001,[.raw 2 0x1f775fd 25 0x23371e36143405321431142f021d0417021402122815012d02]⟩,⟨2,25023,0x1001201110000,[.raw 2 0x1f7d5ff 12 0x1310201370136012d020008]⟩,⟨2,0x18d16,0x101101210000,[.raw 2 0x375ddff 16 0x131012c012b0601370135012d020008]⟩,⟨2,9484,0x121101010001,[.raw 2 0x375ddfd 12 0x12f02090401370135012d06]⟩,⟨2,47948,0x110120000110,[.raw 2 0x35dffd7 8 0x136020137020604]⟩,⟨2,22162,0x1020010101110,[.raw 2 0x1ff7757 12 0x1370135012d06012f020904]⟩,⟨2,9524,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4324.length) := [(9856,0,0),(17910,0,1),(18785,0,2),(18795,0,3),(18153,0,4),(19331,0,5),(18329,0,6),(18815,0,7),(18771,0,8),(18551,0,9),(19632,0,10),(18494,0,11),(17673,0,12),(0x79657,0,54),(9418,1,1),(17665,1,2),(18853,1,3),(19401,1,4),(19133,1,5),(19403,1,6),(19429,1,7),(18967,1,8),(18477,1,9),(18994,1,10),(18190,1,11),(17703,1,12),(9434,2,2),(18840,2,3),(17846,2,4),(19226,2,5),(18796,2,6),(18544,2,7),(19136,2,8),(19168,2,9),(19695,2,10),(18159,2,11),(18536,2,12),(9365,3,3),(18800,3,4),(18793,3,5),(18789,3,6),(18702,3,7),(18768,3,8),(18882,3,9),(18635,3,10),(18941,3,11),(18610,3,12),(0x52fe48,3,53),(9920,4,4),(18807,4,5),(19261,4,6),(19462,4,7),(18760,4,8),(18264,4,9),(18507,4,10),(18471,4,11),(18156,4,12),(9148,5,5),(18547,5,6),(18516,5,7),(18683,5,8),(18488,5,9),(18783,5,10),(18995,5,11),(19644,5,12),(9490,6,6),(18850,6,7),(18715,6,8),(18910,6,9),(18129,6,10),(19153,6,11),(19320,6,12),(9489,7,7),(18562,7,8),(18432,7,9),(18381,7,10),(19005,7,11),(18696,7,12),(0x2012d,7,45),(9360,8,8),(19062,8,9),(18367,8,10),(19157,8,11),(19178,8,12),(9651,9,9),(19089,9,10),(18491,9,11),(20214,9,12),(8979,10,10),(19976,10,11),(18623,10,12),(8867,11,11),(18661,11,12),(8894,12,12),(0x7c90e,12,29),(0xf5273,12,49),(0xff2fd,12,53),(0x181430,12,55),(0x3e2c3,13,45),(41280,14,29),(0x2058d,14,34),(0x490d0,14,45),(0x36ad5,14,54),(0x2decc,14,55),(0x6e1d8,18,56),(98823,20,53),(44011,22,53),(14866,24,39),(26791,24,53),(0x41044,24,55),(335,25,45),(0x26658,25,47),(0x31233,25,54),(0x9ec6b,26,44),(0x1bb30,26,55),(40534,29,35),(62672,29,43),(50355,29,47),(89406,29,53),(0x688d6,31,45),(0x633d1,31,54),(0x8ab82,31,55),(0x2552b,33,44),(0x346cc,33,54),(0x1dce97,34,43),(0x1ce2c6,34,56),(0x173c6e,35,49),(0x4dd88,35,51),(0x79a99,35,54),(0x75c2c,36,43),(0x11852c,36,46),(0x1a0caa,36,56),(13573,39,46),(935,39,48),(6406,40,48),(0xb3153,43,45),(0x41443,43,49),(0x3e537,43,50),(0x86221,43,51),(66447,43,52),(0x46d89,44,46),(0x47bc3,44,54),(0x35907,44,56),(0x2143e,45,47),(0x2d024,45,53),(0x4e795,45,54),(0x8f60c,45,55),(0x1a67bc,45,56),(0x1ed4f8,46,55),(0x643fb,47,54),(0x2bd6e,48,48),(0x339e6,48,49),(0x7db40,49,56),(0xa04ff,50,53),(78483,51,53),(0x1a7379,52,53),(0xeb98f,53,54),(0x2f467,54,55),(0x11223c,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(247,![19,-32,28,0,-40,7,-15,-20,5,22,15,2,14]),(609,![24,34,30,-1,12,-24,-18,-11,-15,-6,-33,36,40]),(1413,![40,0,-1,-1,2,1,-17,3,-10,-28,14,3,-29]),(241,![5,4,-6,8,1,-18,3,2,7,-26,33,-28,40])]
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
theorem conclusion : AffineWireTree.Solves t4324 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4324

namespace W113Vega13.C00.N4325
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4325
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4325.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x8540a067a160ef2fc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xf719cc5c67501d50,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b020a380a350531052f142d052c0128021d0819061606152817]⟩,⟨2,0x11226c83947651f8,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13302012c02]⟩,⟨2,0xc68ab8274339d7e8,0x110210000111,[.raw 2 0x35f7fd5 25 0x1e383c3605341e2f1e2e012a0c1f0a1a5a1101370131012d06]⟩,⟨2,0x2752c129202420,0x110210001111,[.raw 2 0x35f7f55 26 0x373837373736502e1e2d01272a1f0a1d0a1a0a1001a015013102]⟩,⟨2,0xd107127beb73e57c,0x1001210111000,[.raw 2 0x1f7757f 16 0x23701360131012d080134012f012d06]⟩,⟨2,0xefb88fd78ccd5a4,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1edf1387f9d50fbe6,0x120101001110,[.raw 2 0x37ddf57 12 0x12d0201370135012f020908]⟩,⟨2,0x124848d2beb0f3586,0x110101001120,[.raw 2 0x35ddf5f 32 0x12d0278385a371e363c351e331e2f3c2b0129241d221a24190c18180d02a71b]⟩,⟨2,0x203f5d605b8a676e4,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013702]⟩,⟨2,0x131b21ac7a326b85c,0x1001010110021,[.raw 2 0x1f775fd 32 0x78385a371e363c351e331e2f3c2b0129241d221a24190c18180d02a71b012d02]⟩,⟨2,0x6fadf0a05685dfcc,0x1001210110001,[.raw 2 0x1f775fd 22 0x5a3819325a2f022901280a1b0a1a2e18018c11012d02]⟩,⟨2,0xc06ff1788bf5868,0x110101000012,[.raw 2 0x35ddff7 12 0x138012f012d060137020204]⟩,⟨2,0x35b61c8baaf0b7f0,0x110201000011,[.raw 2 0x35fdff5 26 0x138012f012d06012a01290128012701261421141a461801af11]⟩,⟨2,0x1855269a389ab317c,0x110201010001,[.raw 2 0x35fddfd 27 0x12f023c381933232d02270a1f051d051b0a1a1d18051405126e17]⟩,⟨2,0x1ff01555b04071aa0,0x110101011002,[.raw 2 0x35ddd7f 10 0x137012f012d06013402]⟩,⟨2,0x114ff62fc0987e7f4,0x120101010001,[.raw 2 0x37dddfd 12 0x12f0201370135012d020908]⟩,⟨2,0x1815901c12e0a4890,0x1001010101112,[.raw 2 0x1f77757 10 0x1370134012d06012f02]⟩,⟨2,0x96d00aceae6ef0c,0x1021010101110,[.raw 2 0x1f77757 12 0x1370135012d020908012f02]⟩,⟨2,0x1b695f0da01864cb8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x928d6002b8a22160,0x1001201110000,[.raw 2 0x1f7d5ff 26 0x13102373837373736502e1e2d01272a1f0a1d0a1a0a1001a015]⟩,⟨2,0x1c2b53ef5bb72204,0x1001201111000,[.raw 2 0x1f7d57f 25 0x1370131012d061e383c3605341e2f1e2e012a0c1f0a1a5a11]⟩,⟨2,0xefb88fd78ccd5a4,0x111011000021,[.raw 2 0x3575ffd 6 0x12c02013302]⟩,⟨2,0x10d505bec546e2f1c,0x1001010200111,[.raw 2 0x1f77fd5 16 0x13402023701360131012f022d02230c]⟩,⟨2,0x611e81691c2a1c10,0x1011010200011,[.raw 2 0x1d77ff5 10 0x138020a04012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4325.length) := [(0x11e3175c9278ab464,2,39),(0x149a08b639959b3d4,3,38),(0x3049b76bfa9233c,4,39),(0x16967f3cc0b51c4d8,4,40),(0x2feea5915a99b1848,13,13),(0x26669c432f5c9add8,13,18),(0x3d56abf714d6c4a0,13,23),(0x2cc5c5e6b2b5e2b38,13,24),(0x1d77c5fee212f46c0,13,31),(0x2275b049556a1288,13,40),(0x1a286f06c5145bce8,14,14),(0x221d0a62a9fb7f8e0,14,20),(0x100eb9e80a473d88,14,24),(0x64fc99ba1fc6208,14,31),(0x10dd8caffaee3e9d74,14,56),(0x47155cb2b23c53e8,16,24),(0x3031ae4a99912c0bc,16,46),(0x12fa8811c446097c,16,53),(0x3151e9541eeb6b9e8,18,24),(0x28a47f4f35dc0160,18,32),(0x5e8c3179cf2692ec4,18,46),(0x23ad11ba378be628,18,53),(0x2d6fbf8af35577580,21,48),(0x6e9ee0143afe50d08,22,55),(0x22ecbacf556f7ab08,23,44),(0x741220574376dcc0,23,47),(0xfa3d7361a5a68a58,23,53),(0x9059f79acfd45fc2,24,38),(0x5a96a98b8063ed0e,24,39),(0xa2ac6b508ded5ea4,24,40),(0x1e2156fc918ef5d932,24,56),(0x3ac8bc9ae919badd0,25,29),(0x5765ec7bc97e0856c,25,49),(0x3a5f8ae982c62b398,25,54),(0x6feca4fe9965e519c,25,56),(0x1221d6d6aa056a24f4,26,43),(0xb27364bbde23f3b40,26,53),(0x22747c099ddd09078,26,56),(0x756eb7396ad85f9c,28,47),(0x10b289a87345dcac,29,43),(0x37ef24e197ba22b8,29,44),(0xd8f202f7e20b17d0,29,54),(0x665ea83a59957684,30,53),(0x39034c9514be8d9c8,31,44),(0x129c99ed0d3989298,31,45),(0x91e24a41d133a7d78,31,46),(0x3c89100c3eba42b8c,31,53),(0x1e785c80f06eaaf28,32,32),(0x14b3df7a2c723c1818,32,43),(0x9250c10a6eb99cc08,32,48),(0xf0ca0abac8b3f3d34,32,49),(0x247a970ea5be69a124,32,56),(0x3f05c2c2214ac2a8,33,40),(0x7e1e97e4ab87eba0e,33,45),(0x2890caddd9c9a5f32,38,45),(0x12488f5e9f17f504c,38,47),(0x8dede1468eac57ce,39,45),(0xac70145dff17d98,39,47),(0x2dbdbb381209787e,39,53),(0x1c9a94b16411466,40,46),(0x4547459350c0eddc,40,47),(0xb37662486a372956,40,55),(0x50f3c9e13f38f6c9,41,45),(0x337b66ad5b0cf71f,42,45),(0xa0e7a8ac070fae6d4,48,48)]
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
theorem conclusion : AffineWireTree.Solves t4325 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4325

namespace W113Vega13.C00.N4327
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4327
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4327.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xa9eae2e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x5343501,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1dab905,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x474ddb6,0x111021000011,[.raw 2 0x357dff5 8 0x12c020137022404]⟩,⟨2,0x21b5b13,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020137020104]⟩,⟨2,0x448ae87,0x110101001210,[.raw 2 0x35ddf77 10 0x12d0201370134012f06]⟩,⟨2,0xd0595e3,0x120101010001,[.raw 2 0x37dddfd 10 0x12f0201350209020306]⟩,⟨2,0x995609a,0x110110200110,[.raw 2 0x35d7fd7 36 0x1fa3532344b3001e12c02c52b0329022701c824321d281b0a191418281003901b013602]⟩,⟨2,0x774a5b,0x1021010101110,[.raw 2 0x1f77757 10 0x1350209020306012f02]⟩,⟨2,0x119b52d,0x1001001211001,[.raw 2 0x1f7dd7d 36 0x1360201fa3532344b3001e12c02c52b0329022701c824321d281b0a191418281003901b]⟩,⟨2,0x1e8af45,0x110010201111,[.raw 2 0x35f7f55 14 0x1350132022c012b02030a013102]⟩,⟨2,0xa5c63e,0x101101210000,[.raw 2 0x375ddff 16 0x131012c012b0601350132012c020308]⟩,⟨2,0x31e8dc6,0x101101211000,[.raw 2 0x375dd7f 16 0x131012c012b02030801350132012c06]⟩,⟨2,0x13b4d2c,0x1010010201111,[.raw 2 0x1df7f55 16 0x1350132012c0203080131012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4327.length) := [(0x1f81b,0,0),(0x3ebd5,0,1),(0x3f326,0,2),(0x3fb53,0,3),(0x3f23f,0,4),(0x3fbc4,0,5),(0x3ee91,0,6),(0x3f6d4,0,7),(0x3f377,0,8),(0x3f831,0,9),(0x3ec99,0,10),(0x3e9fa,0,11),(0x3f20c,0,12),(0x1f8e1,1,1),(0x3fa81,1,2),(0x3f4e4,1,3),(0x3ecb4,1,4),(0x3f677,1,5),(0x3f612,1,6),(0x3ee27,1,7),(0x3f470,1,8),(0x3f59a,1,9),(0x3f0e4,1,10),(0x3ee31,1,11),(0x3f6a3,1,12),(0x1f75b,2,2),(0x3ee96,2,3),(0x3ef24,2,4),(0x3f18b,2,5),(0x3f477,2,6),(0x3f83a,2,7),(0x3f03f,2,8),(0x3f30c,2,9),(0x3f4cf,2,10),(0x3f36e,2,11),(0x3ee62,2,12),(0x1faca,3,3),(0x3f09f,3,4),(0x3f1f3,3,5),(0x3ee1a,3,6),(0x3fbf6,3,7),(0x3ed4e,3,8),(0x3f329,3,9),(0x3f672,3,10),(0x3f287,3,11),(0x3ecc0,3,12),(0x7ec9785e,3,43),(0xb4e3378d,3,47),(0x4328e221,3,52),(0x1fb95,4,4),(0x3f32d,4,5),(0x3f875,4,6),(0x3ee70,4,7),(0x3f60e,4,8),(0x3f742,4,9),(0x3eea6,4,10),(0x3f26b,4,11),(0x3f2f4,4,12),(0x1f65c,5,5),(0x3f21a,5,6),(0x3f3bf,5,7),(0x3ed79,5,8),(0x3f061,5,9),(0x3f783,5,10),(0x3f7e0,5,11),(0x3f238,5,12),(0x1f717,6,6),(0x3f05f,6,7),(0x3f200,6,8),(0x3ee09,6,9),(0x3f176,6,10),(0x3f92b,6,11),(0x3f6e6,6,12),(0x1f968,7,7),(0x3f2ab,7,8),(0x3f24a,7,9),(0x3f56d,7,10),(0x3edaa,7,11),(0x3f39c,7,12),(0x1fb2a,8,8),(0x3ec96,8,9),(0x3f75a,8,10),(0x3f845,8,11),(0x3f055,8,12),(0x1f843,9,9),(0x3f2ca,9,10),(0x3f84d,9,11),(0x3f606,9,12),(0x1f91b,10,10),(0x3ec07,10,11),(0x3f197,10,12),(0x1f725,11,11),(0x3f416,11,12),(0xeb71087d,11,45),(0x1f9b4,12,12),(0x3c3c1135,12,43),(0x4661a647,12,45),(0x44485840,12,53),(0x1c28d35,14,29),(0x3975bda0,14,34),(0x4330c85,14,44),(0xe5d5b90,14,45),(0x7bd9dd3,16,53),(0x96aed8c,18,43),(0xfe5691a,18,47),(0x14302c2c,18,53),(0x169d3c,18,54),(0x1ad9d87e,18,55),(0x20d813b,20,43),(0x41a81f6,20,48),(0x76e8853,24,45),(0xe5b502f,24,47),(0xd9901a5,24,54),(0x8d86d7,26,39),(0x55a5e479,29,36),(0x2d38f855,29,43),(0xfe4bdf3,29,47),(0x4ab190a,29,48),(0xd804f93,29,53),(0x833ca43,31,34),(0x6794fe85,34,43),(0xac17474,34,48),(0xc5c022f,34,53),(0x1fc4f630,34,55),(0xee4593e7,36,43),(0xb73c241e,36,45),(0x2f4df2c2,36,46),(0x9fcb24b9,36,47),(0x1265af58,36,48),(0x11dd890a7,36,53),(0xff723e31,36,54),(0x10acd227a,36,55),(0x1c4affb,39,45),(0x1a4de01,39,46),(0x2034c0,39,54),(0x37914e,40,52),(0xa1462a9,43,46),(0x9c044fb,43,47),(0x21a06d01,43,49),(0x817dc7c,43,50),(0x6425c1c8,44,45),(0x40689daa,44,47),(0xb4137be,44,49),(0x6af09b8,44,52),(0x3981413b,44,53),(0x18136c00,44,54),(0x7a5532c,45,46),(0x22dfc6c9,45,48),(0x263653e,45,52),(0x2ed1aaa9,46,53),(0x46c8a90,47,52),(0xfbff09,48,52),(0x19219668,52,53),(0x716cb4,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x14754f,![3,2,1,0,1,0,-3,-1,-3,-4,1,4,4]),(0x5ba95,![40,9,21,12,-6,-7,-32,12,-26,-13,9,17,4]),(0x218f1b,![36,6,-24,-13,10,-38,40,-18,-2,3,10,21,-3]),(0x71294,![19,-3,20,33,-26,6,-40,34,-8,-15,25,-10,-26]),(0xdb936,![9,27,16,0,-21,3,10,-5,-40,25,-11,17,-4]),(0x112a724,![2,3,-1,-1,2,-2,-4,2,-2,-3,2,4,-1]),(0xb3692,![16,29,-9,-13,23,-17,-40,20,-18,-34,15,39,-7]),(0x31093,![4,19,22,-32,-15,-1,21,-31,-40,25,-7,33,17]),(0xb9f6b,![33,-2,15,34,-20,10,-24,21,-40,14,8,-23,22]),(0x129436,![40,-29,-29,12,39,-6,9,-16,-8,17,-22,14,-3]),(0x7455f,![1,17,-23,3,32,-12,-23,16,13,-40,5,-9,13]),(0x40a21,![26,-9,40,25,-9,-11,-26,-10,-18,-17,23,7,19]),(0xa0d9e,![28,-21,-15,10,37,-10,20,-40,0,6,-22,12,16]),(0xd5493,![40,24,-21,-25,-5,-23,9,13,-31,6,19,25,-18])]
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
theorem conclusion : AffineWireTree.Solves t4327 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4327

namespace W113Vega13.C00.N4328
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4328.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x9ebfdc9e10ba2345c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x166ee38b1359ed4972,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1238a929956ab4a272,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b0201e13764367d356430192d0b280927321d01961964166415280d05d519]⟩,⟨2,0x935e4c2c8e4dbe1a4,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x16a8e17a179448436c,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x684fa269538531618,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013402]⟩,⟨2,0x7dfd2dfdb341297c,0x110110200110,[.raw 2 0x35d7fd7 28 0x1e3750351930372c692b01290a1d141b0a190c181410018217013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4328.length) := [(0x269f3bb424400aec8,2,36),(0x2b900b508f2e1799ac,2,55),(0x7d02c1cc6bc7e46498,3,25),(0x32117a3a1b4209d65c,3,26),(0x14ab24ab28ee31dde0,3,29),(0x374324a8c044cff458,3,32),(0x9182080fe6b02ec968,3,33),(0x177b632872117e4a888,3,44),(0xc159ef24b367d0ba02,3,47),(0x729255863a70413954,3,48),(0x6cf8403873f0ba64e4,4,55),(0x271dde8441e9cbd9f0,6,24),(0xf37c1e775f5ee4520,7,26),(0x9f39644674cebe854,12,45),(0x1a9a694f963d7bad4,13,48),(0x4f1c963f3c4eb4638,14,14),(0x1822daa4820861edf8,15,43),(0x632424dc61c6c834c,15,54),(0x11baffebe076013e2a,16,54),(0x2b1e7c3d77996fb7ec,18,45),(0xa6c7a7d3747c09b70,24,36),(0x25d2e029a43f581b8,24,39),(0x41f2098b0c3475264,24,40),(0xc57e3e23d2e4b6398,24,43),(0x4f4d081233fa8194dc,24,45),(0x72cea123471525578,24,47),(0x2fcaf83f7823ce4848,24,48),(0x98d920cd825a703b8,24,53),(0x932206b330145df94,24,55),(0x13612267cb2006f150,25,29),(0x2160ea515c343eda98,25,34),(0x39fed304823e6e30,25,40),(0x315a0046fbdc98b20,25,43),(0x2890374e3f9fc39c78,25,44),(0x14e287759556ae7434,25,48),(0x453d59234269c29570,25,49),(0xbcd9076daad73fe34,25,55),(0x99ae7716b210f93d8,26,36),(0x59061ed891fdc56e,26,40),(0x19595eb2cfb063f84,29,43),(0x2e96eaf49a852d1e04,29,48),(0xf39107b7c686c4270,31,53),(0xcc00c6b56da5ac9fc,32,54),(0x204cfa0844daa3c904,32,55),(0x7b49eb5d39dbf402,33,39),(0x1bd496e7825642b68,33,40),(0x230704693f85a0ced4,33,44),(0x7fac7c3e2703678354,33,55),(0x2717f99ded2d23aa78,34,45),(0x460990242d403394bc,34,47),(0x93e4d1ee7c8e1d0c06,35,48),(0x9a6f39079a81943548,35,51),(0x8d335f3e0088b3a2b8,36,46),(0x13b8a507d4cf3d67d7c,36,53),(0x2d5bb60dd33e11531,38,54),(0x86169e06616e3b248,39,45),(0x4b9a99bb9ab3e884e,39,46),(0x4b298d65990de22ad,39,47),(0xc96ab900de5fa6f,40,43),(0x2400646f5a5cd79d9,40,47),(0x7224d29437b91272,40,48),(0xd694bc07b9eec25b,41,43),(0x5ae8624cce3a4a6866,43,43),(0x1745add777c4bc610a,43,47),(0x11411bc5e7d1f04230,43,50),(0x42a424d1b70cc8ab36,43,51),(0x40823d6e76c94f84a5,44,48),(0x9aac83f4ac9192d08,44,51),(0xd274b492aed77c050,45,49),(0x5bb115d36fb0763c1e,45,52),(0x81720615a33915987a,45,53),(0x14cc2bb99202043b48,45,54),(0x3b5c23c428646835ec,47,55),(0x137199c8b0ebba161a,48,48),(0x2cde44d8b2d46c33ce,48,49),(0x5bfc831718db83a04f,48,53),(0x972a3a08654039c3e,50,53),(0x8275fcb1890d957c97,50,54),(0x3ba14290aedd817e1e,51,54),(0x519a8c3e6a3952650c,52,53),(0x1613443ca3f5cb7832,53,53),(0x7eca8bc630eecc60c2,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x371c58cf1bc8488,![3,14,-3,-40,8,-14,-9,18,14,-12,-4,22,-23]),(0x2c38e9aebee30420,![23,-15,30,-10,-40,15,11,-7,-2,12,-13,-8,-25])]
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
theorem conclusion : AffineWireTree.Solves t4328 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4328

namespace W113Vega13.C00.N4332
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4332
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4332.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2e266318e22738a1470,0x110101010002,[.raw 2 0x35dddff 8 0x12f020134020304]⟩,⟨2,0x16674dff4e163038270,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013402]⟩,⟨2,0x277dac5feb01ede89fa,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x63505c67c21dc2f932,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020a380f310f2f0a2d0f2c0a2306190a160210020d1915]⟩,⟨2,0x477437fc937a29efbc4,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x206216a9888a123b0c6,0x1000120101100,[.raw 2 0x1fdf75f 21 0x13802053705300a2c052b021d021a0219040d0f11]⟩,⟨2,0x2a632c490f682a3ddca,0x1001010101112,[.raw 2 0x1f77757 8 0x134020304012f02]⟩,⟨2,0x2b928621c5683fac90e,0x110101011200,[.raw 2 0x35ddd7f 6 0x13702013402]⟩,⟨2,0x13fad89d05674187c3a,0x1001010100112,[.raw 2 0x1f777d7 8 0x13402012f020304]⟩,⟨2,0x71b95b66277dbad934,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13802012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x28c668269b2ebf18054,0x111021000011,[.raw 2 0x357dff5 25 0x12c020f38053705330530052f052b021a02190218040d1415]⟩,⟨2,0x58da52d603792d3d8,0x1011011200011,[.raw 2 0x1d75ff5 25 0xa380f310f2f0a2d0f2c0a2306190a160210020d1915012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4332.length) := [(0x128fa95ebeacfc803d8,3,15),(0xbed940e1b023f81e960,3,26),(0x41ea260b0f6808352a,3,38),(0xd26d07f354b0af66ea,3,40),(0x3b9a6b01779a23d7f88,13,13),(0x69d1d4073b93f66ee4c,13,53),(0x1360edbe5e69b7f946c,14,14),(0xd7da03ac1cfba105fc,14,16),(0xeba6ddc271eccc5628,14,22),(0x157c7502078047b1864,14,25),(0x11a5fe136500d35dd8e,14,45),(0x13332c13838dddf3380,14,51),(0xc5f26dc4cebcc20300,14,52),(0x2700f1a151bf76f4dde,15,45),(0x2cecb230198b35bdbde,15,53),(0xd901890a11b2a428240,15,56),(0x164fd91f65a77d1fa84,16,26),(0x1066079e992ef3e2e46,16,46),(0x8475f56fccf470afaf0,16,55),(0xab32f0dd13976b6154,17,25),(0x2da5c8727aad2864ec,18,22),(0x15a0c91cea04183fd0c,18,26),(0x1cf4c03ace176ed60dc,18,46),(0x2111dcd3af9a65bf0e4,18,55),(0x7095c941fc6b8ea1a6,19,55),(0x1db02b547ea1f19db16,20,53),(0x5f20c7c3721b6f2d16,20,56),(0x1c11570394ca4a25306,21,44),(0x5dc523a5d835213db2e,21,56),(0x1bd62e0ecb69777f03c,22,22),(0x1808a266722386da4e,22,39),(0x69101d2533b99ef4dac,22,56),(0x396db1917feaa7d991c,24,25),(0x13c7429d92e8fd3e9e8,24,44),(0x4f92c21866077129e,24,53),(0xa2640fb4e470ba2168a,24,56),(0x17d22f4958eb19bc68c,25,26),(0x86e0ae3367e972ea,25,38),(0xc9e7deaaab841fa84,25,43),(0x29e01dee6b1c231c78,25,46),(0x97555fb53239a354ad6,25,55),(0xc1f21ff153e9cd3e3c,26,26),(0x16da50f9eed5062400f8,26,35),(0x1314bb8fd0159cfd1a,26,39),(0xa08ecc1e3b1ce26be6e,26,43),(0xa949ce21d5c059b5d6,26,45),(0x208e708c880fe17eb7e,26,54),(0x1d3b8236ef007b8407c,27,29),(0x2f2320fb4ccb63c3f2,27,45),(0x28622a89189b3a2da4,29,39),(0x245c0dda7914a6678,29,42),(0xa56ab1329c9894ec91a,29,43),(0xafbf3cbc3e820d936a8,29,48),(0xf83febbb84a82312176,29,49),(0x701b7b8b93ba2e7a33c,29,53),(0x10694bd29176435018,31,33),(0x9eac874358df3aa040,31,46),(0x94168a0f5b1f4b668,31,51),(0x44ffc160d9c6f6816e8,32,53),(0x1a4e7f1931f8a101d3e,33,44),(0x7dfb7f8f600696a66b4,33,45),(0x309b4652606149f2610,35,38),(0xa449015d6886e9ca4c,35,39),(0x38454dec1136e1a22c,35,40),(0x13cfa0a9183947643aa,35,41),(0x25fc527820b75d3eebe,35,42),(0x33d52c12faf7e81662,38,44),(0x14d6e8409dd9e0bc342,38,45),(0x5eb051ed0e8c1d1fdf,38,53),(0x1b80ecda06ffb7434d8,38,56),(0x57b798781304603489,39,46),(0x241a009a2de8811f7f,39,49),(0x7320500555c6b7abc9,40,47),(0x6b82e16daa412e1eb7,41,45),(0x78b763de7f72a3614b,41,56),(0xa222ea185768c54ffe,42,45),(0xe3044b34ec7138327,42,49),(0x888b888efcd9763345,42,52),(0x2fffee30c8e2aae00c0,48,49),(0x31722689ef46791c8c4,49,49)]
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
theorem conclusion : AffineWireTree.Solves t4332 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4332

namespace W113Vega13.C00.N4334
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4334
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4334.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xffbdccf6146b6b68,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020a310530052f052d0f2c0a240a2304190616140c1415]⟩,⟨2,0x1f2a980d990e8f9f8,0x20110101100,[.raw 2 0x3fd775f 8 0x130020138020c04]⟩,⟨2,0xe0bda2668833f526,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404012c02]⟩,⟨2,0x10db4d8b50843ec9c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x207794ba697d3f9c4,0x110101001210,[.raw 2 0x35ddf77 10 0x12d0201390134012f06]⟩,⟨2,0x4544ae5c5bbb406e,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013402]⟩,⟨2,0x14f2ec33126f321aa,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x1310201360132012c06]⟩,⟨2,0x1da6e063ff1ba735e,0x110101020001,[.raw 2 0x35ddffd 10 0x12f0201390133012c06]⟩,⟨2,0x6b4b0f08366ad988,0x110101010002,[.raw 2 0x35dddff 8 0x12f020134020304]⟩,⟨2,0xde7b9801811bf400,0x1020110101100,[.raw 2 0x1fd775f 8 0x130020c04013802]⟩,⟨2,0x4590aea5283c46b2,0x1001101210000,[.raw 2 0x1f5ddff 12 0x1310201360132012c022308]⟩,⟨2,0x3b3a833881f37ece,0x121001010011,[.raw 2 0x377ddf5 8 0x138020130020c04]⟩,⟨2,0x20ca9b4525a8fde8,0x110210001110,[.raw 2 0x35f7f57 23 0x1360205350a34053219310f2f021f0219041602121e13]⟩,⟨2,0x391360b0ceb6529c,0x1001010110201,[.raw 2 0x1f775fd 10 0x1390134012f06012d02]⟩,⟨2,0x6ff6ced2bc497efa,0x110210000111,[.raw 2 0x35f7fd5 12 0x1360134012f060131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4334.length) := [(0x2583fdd00a1af51cc,3,15),(0x426cd8ec362d6fcc,3,47),(0x1fa2b220a57b9967bc,12,12),(0x11bdaf8cc24fe91f0,14,22),(0xcbd4b5319f6dc934,14,29),(0x1a87d9d9ee5b7e3ac,14,34),(0xf9d44df80097d7c,14,39),(0x21814fea1b3a8b5ec,14,54),(0x27edf92728720fce6,16,43),(0x3b9f0a9335a6f002e,16,47),(0x3a5b069292f8fbaa4,16,57),(0x19a80f0d3faa67346,18,46),(0x2347116540071129c,18,48),(0x68f899716a1fedabc,18,57),(0x1b00921f7c26eb07c,19,43),(0x342e6d333ffc99518,19,48),(0x213e2b28748b1740a,22,49),(0x319ed1d71dfa92900,23,35),(0x1adfd25498c4c9544,24,35),(0xa8b48f544a699d40,25,25),(0x340cefb45373a8c40,25,35),(0x2869e568ca80dc6c4,25,43),(0x23cbd9490b45c64fa,25,44),(0x55ea0cbfcde4be776,25,54),(0x37df2f9e292ce5c6,29,48),(0x964cffa127a18e2e,29,53),(0x210a8f76605a95b14,31,45),(0x3aa1934de5eca13f8,32,53),(0x395f8d8968433fbc8,33,36),(0x2559e1d57be4ffaaa,34,43),(0xab445eb43d1bcefd0,34,47),(0xbfd6652c520243cc0,34,48),(0xd47664c215978a84e,34,50),(0x41cd6cc27e8384950,34,53),(0xcce58ee020a0b948c,35,36),(0x380e08a005e8c5fc,35,41),(0xa863088d203efba,35,42),(0xcb9ae900c19f4595a,35,48),(0x17e4220e9377021aa2,35,52),(0x1a7616b1a082652022,35,54),(0x26ef78491be62d35a,36,45),(0xaabdc56f880b6eec,36,46),(0x2be2f6f78372ca1a0,36,47),(0x13c8584f776faffd6,36,48),(0x472b33cab7fd11cd0,36,55),(0x792133a2e1a1cbeb4,36,56),(0x26b5fae5f4476b73,38,53),(0x4f6cad3e97b8c669,39,43),(0x614694bdd8614c03,39,45),(0x5f87139f16a91,39,49),(0x3007c0754fed70da,40,46),(0x5cfb3397b91dd8f,40,47),(0x1e693ecf712bbe8c,40,50),(0x7d15247fe776ccc0,42,45),(0x1ec84da24ac5a55dc,43,43),(0x9aedc0ba9ffd51a08,43,51),(0x6ecc3bada49de6d3c,43,52),(0x3c6d718ad5b002c20,43,53),(0x687b4d3bcaca216bd,43,54),(0x10c1117fd17e19a7a,44,47),(0x270ddac67cdb10431,44,50),(0x632056eb794672e45,44,55),(0x14ad4882ea185c131,45,45),(0x9531c629bd19da2b3,45,47),(0x8d393033bcd7fb4aa,45,48),(0x4b4c6ad62068067f0,45,49),(0x40e9453a6984aeb45,47,48),(0x103bad821a926226a4,48,48),(0x3eb914e91ed40823,48,49),(0x2ed0579b4af0d18c1,48,52),(0xfa4d2b4f1eb056cd9,49,49),(0x26d9476ecac71980,49,52),(0x493f1363420efde9a,52,52),(0x13216b2b1a64b393b,52,53),(0x3da14ad51e87348c9,52,57),(0xa9ade9697bf064138,53,56),(0x7ef31cfd60a969636,54,57)]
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
theorem conclusion : AffineWireTree.Solves t4334 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4334

namespace W113Vega13.C00.N4335
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4335
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4335.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x15fde69f973058d62cc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x27d8d29db53301abb418,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x18e741a9cbaaed23c91e,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b02643932313230192d032802273223321932161e151e0d01fa17]⟩,⟨2,0x161391194f08fab5696,0x110101011200,[.raw 2 0x35ddd7f 6 0x13702013402]⟩,⟨2,0x135427a514944ea12f36,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x214f831594ad0b9c77e,0x1020110101100,[.raw 2 0x1fd775f 8 0x130020c04013802]⟩,⟨2,0xf3de64eb590250b821c,0x110101010002,[.raw 2 0x35dddff 8 0x12f020134020304]⟩,⟨2,0xc7fc276d1bc7faf5488,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013402]⟩,⟨2,0x154544c2aae718773a6,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x1310201360132012c06]⟩,⟨2,0x93f2157235284373baa,0x121001010011,[.raw 2 0x377ddf5 8 0x138020130020c04]⟩,⟨2,0x2d54f080a3c2cf765e2,0x110210001111,[.raw 2 0x35f7f55 10 0x1360132012c06013102]⟩,⟨2,0x8127898fde807fe8da0,0x110210001110,[.raw 2 0x35f7f57 29 0x1360205390a3514340f322d31192f021d021904170416041504124619]⟩,⟨2,0x84d6e7a0ff124267d8,0x1001201111000,[.raw 2 0x1f7d57f 12 0x13102030401360134012f06]⟩,⟨2,0x175fe1d7015dd6e602c,0x1011011200011,[.raw 2 0x1d75ff5 28 0x643932313230192d032802273223321932161e151e0d01fa17012b02]⟩,⟨2,0xcc9dbee842adeb05a62,0x110210000111,[.raw 2 0x35f7fd5 12 0x1360134012f060131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4335.length) := [(0x7fd3524dc421a79bf2,2,39),(0x9cc34ad8184aac249130,3,13),(0x4e8a04c96be569e1b1c4,3,24),(0x4da83cc757a3df5ebea4,3,32),(0x3d7c260f474d8f6af014,3,33),(0x54c133e82d5e889e5e8,13,25),(0x2379cf22fc3bde0905b0,13,36),(0x2428fda46f176e05fae4,13,53),(0x42c6043f9754d80feb80,13,54),(0xc147eeb4eb99a94f548,14,14),(0x529817dd6ef6b46f1b8,14,50),(0x204b8f05d3de7bf84174,14,52),(0xe525e3e33a89c5b75a,15,53),(0x16745ed5e528b2a223ec,15,57),(0x18f98b9f29ea92b5152e,18,55),(0xb98fc7c4b181eb6e0d8,21,35),(0x242a3473b6365dcd5be6,21,48),(0x12b8cf9f2605ddd0a29e,21,57),(0x6d73ec468494f9c626,22,53),(0x12aa2bcdbfa2f012fe6,24,38),(0x70648b6a96718e0cd6,24,40),(0xdacb580b002467cd204,24,53),(0x11317cf8c8881a88836c,25,25),(0xea50c793bcb0ebcaaae,25,44),(0xda0e42728c77a9e91f6,25,46),(0x4e70c3df19f655bebc76,25,47),(0x2ae442774c3d210e7090,25,48),(0x4d865c6a471f9c944984,25,54),(0x259c11f08a92562cde04,25,56),(0xbb46f1814b84df9f7318,26,35),(0x62b05054ef102a6b2ec,26,44),(0x248c20d6327c04aa1694,26,57),(0x1ab38a9a8dfcc6ddf0b0,27,35),(0x28e5bd50e63cedc7722,28,48),(0x1d8659c56eb2c7339130,29,35),(0x14ee084cedbecf202df2,29,57),(0x5685dee3eb4c5c510c6,30,48),(0x12ac9b2a3c09a1eeac58,31,50),(0x31f98882f0d5fb2d75a,32,43),(0x34f1aa079bf7ccd908ae,32,57),(0x20c62881b5ad1427b480,33,54),(0x4114c05afa3e038cd866,33,57),(0x84af3d3d6f319249faa2,35,48),(0x77f7fda6fe9d9d67ce8a,35,49),(0x7f22c31a073476290032,35,50),(0x63808edcbeb4033f9204,35,51),(0x1fc56d6f2e297740037c,36,46),(0x2b1d1695234571d6619,38,53),(0x2a79adefc076096de99,39,45),(0x445f6a60c5e978f7f8,39,46),(0x40ee0f05a07919a33bf,39,48),(0x10a658941336c607815,39,49),(0x423ad172299a098608c,39,50),(0xba3e9ca8e1c7b3c60b6,39,55),(0x4a48fe8ec46664a450b,39,56),(0x4e670ab3ce88ef9022b,40,46),(0x1bb4c6a26460042cd15,40,50),(0x565418f7ac00da4b1fd,40,51),(0x4b8a92a7ab1797c26ef,40,55),(0x1e669b2da4ba2f95471,42,45),(0x36ebfa60f64cf3a94c,42,48),(0xd29f4a62d4203092064b,43,43),(0x1069d419a1a48c97914c,43,45),(0x28c41d47f5a77d256a3b,43,51),(0x163eef7a0e8f7fb9a204,44,48),(0xba726e8333917977bfed,45,52),(0x25fb9da9ef60518e321c,46,53),(0x7835f1a6240a6d66bb01,46,57),(0x2fb1af91b72afb5c9d33,47,54),(0x75e778b66addb2355c69,48,48),(0x585107316b5074b554f7,48,53),(0x1b9a25ea0e0f4cc40809,48,57),(0x7dbcaa98e626fdab19b2,49,49),(0x9e181944f5ea8e08e61,51,54),(0xa1067a107bdec39a44cb,53,56),(0x719e7c976311ca0fd36e,54,54),(0x1af4b413dfcf436f5184,56,57)]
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
theorem conclusion : AffineWireTree.Solves t4335 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4335

namespace W113Vega13.C00.N4336
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4336
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4336.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x360dc38b2aad4,0x100100211100,[.raw 2 0x37dfd5f 30 0x12b02643732313230642f7d2d032802273223321932161e151e0d01fa19]⟩,⟨2,0x1f84dcc637d600,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x31db717d0a928,0x110210001111,[.raw 2 0x35f7f55 25 0x6937693601822e01283e1f0a1d0a1b141a1410029d13013102]⟩,⟨2,0x304a4db5c3564,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013402]⟩,⟨2,0xfe53c9050bb0,0x110201000011,[.raw 2 0x35fdff5 26 0x137012f012d06012a01290128012701261421141a461801af11]⟩,⟨2,0x67a2e6f5df976,0x110201010001,[.raw 2 0x35fddfd 26 0x12f024137193532330f2d03270a1f0a1b0a1a1a180a14018c15]⟩,⟨2,0x1b6ec6aeefa2a,0x110101010002,[.raw 2 0x35dddff 8 0x12f020134020304]⟩,⟨2,0x43716ca862402,0x1001010101112,[.raw 2 0x1f77757 8 0x134020304012f02]⟩,⟨2,0x332d45d5462be,0x1001210101110,[.raw 2 0x1f77757 26 0x4137193532330f2d03270a1f0a1b0a1a1a180a14018c15012f02]⟩,⟨2,0x11fac96344b108,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020137020404]⟩,⟨2,0x5110806eb374,0x110201001110,[.raw 2 0x35fdf57 22 0x12d025a3719325a2f022901280a1b0a1a2e18018c11]⟩,⟨2,0x387b8591c6c94,0x1001210110001,[.raw 2 0x1f775fd 22 0x5a3719325a2f022901280a1b0a1a2e18018c11012d02]⟩,⟨2,0x4d4ee9259527c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x27da752697660,0x1001010200111,[.raw 2 0x1f77fd5 14 0x1340201360131012f022302030a]⟩,⟨2,0x26291a2be58c8,0x1011010200011,[.raw 2 0x1d77ff5 10 0x137020a04012b020604]⟩,⟨2,0x15628ec4c7914,0x1101001210011,[.raw 2 0x177ddf5 27 0xa370a350a330531052f052d052b1e230213040e040d1417013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4336.length) := [(0x8425018775eb8,2,39),(0x258e7cd44830,2,40),(0x21001df535cda0,3,22),(0xd1b0b7a34c5d0,3,38),(0x13819568aa0220,12,14),(0xb9c516a5b1658,13,13),(0xd532a006afa10,13,23),(0x153dab24db91c,13,45),(0x63a224e07a7f0,13,53),(0x1538f796a5a290,13,54),(0x65466b060fb28,14,14),(0x5d2d5ab2a0518,14,20),(0x16d5676a5e5e8,14,24),(0x513beb4b2ce0c,14,46),(0x2b379e7ba4ed0,14,50),(0xa834bcd5d75cc,14,54),(0x42a3a6693434d8,14,55),(0x2e3bf7e4397d8,15,26),(0x27da752697660,16,24),(0x9957c5a8188d0,16,26),(0xa63740c58dcc8,16,45),(0x315d827459468,16,46),(0x172a1c8c6e9a8,17,24),(0x375ed86db30e8,18,24),(0x81663046a88,18,32),(0x98affa5b95be8,18,46),(0x7252d7bde621c,21,47),(0x456caf88cd3e0,21,48),(0xf949377134dc8,22,48),(0x142574b8acd1c0,23,47),(0x643e20e26f54,23,48),(0x4168b4898ee02,24,39),(0x17be488f3a604,24,40),(0x6f3e0758b88,24,43),(0x47ee81dd686380,24,55),(0x7043a49a2cbd0,25,29),(0x118a91b816fd88,25,35),(0x103133afa2ca0,25,38),(0x1303f49c6843c,25,44),(0x1418209a94f610,25,48),(0xe640416faaaa0,25,49),(0x2a3ef8bc88bfe4,25,55),(0x80379aa22bdb4,26,35),(0x1985041892bb60,26,43),(0x1a19c463eef538,26,55),(0x42951be5134d8,29,45),(0x5e2822957d01c,29,47),(0xe9ac6336df590,31,45),(0x1ec6bfff663b50,31,46),(0x4d1e93ea78cef6,32,43),(0x22733a621e80de,32,48),(0x2770791ffbb8ca,32,49),(0x10a0000bcc9a,32,50),(0x629824dfbdb56,32,51),(0x58fd20bfc6121e,32,55),(0x9fed3db34d070,33,45),(0x376549f7a9609,38,47),(0x76998fa074a55,39,45),(0x33e5af68502e,39,46),(0x40137f062bb64,39,47),(0x3d5c014cb3aba,40,45),(0x21d205083984a,40,46),(0xacf42e68326d,40,47),(0x335b9a7f410c,40,48),(0x19458da0b8aa6,41,45),(0x53603506f34f,42,47),(0x175e5d6e7463a,43,49),(0x1690fec840b91a,46,50),(0x26f370a9b04274,48,48)]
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
theorem conclusion : AffineWireTree.Solves t4336 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4336

namespace W113Vega13.C00.N4340
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4340
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4340.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6e22be297e8,0x20110101100,[.raw 2 0x3fd775f 8 0x130020139020c04]⟩,⟨2,0x99012579b50,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x38a16eaf190,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1300201360133012c020b08]⟩,⟨2,0x450c1706c60,0x110102000110,[.raw 2 0x35dffd7 10 0x1380201360207020306]⟩,⟨2,0x6f6ad74813c,0x110101010002,[.raw 2 0x35dddff 8 0x12f020134020304]⟩,⟨2,0x3ca610e7d0,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013402]⟩,⟨2,0x40c87fc54f4,0x1121001010011,[.raw 2 0x177ddf5 8 0x139020c04013002]⟩,⟨2,0x6df0ffd61e0,0x110102001110,[.raw 2 0x35dff57 8 0x12d020136020704]⟩,⟨2,0x2bda3988af0,0x1101201010011,[.raw 2 0x177ddf5 12 0x1370133012c020c08013002]⟩,⟨2,0x50fdb81e74,0x1001012111001,[.raw 2 0x1f7757d 10 0x1360207020306013802]⟩,⟨2,0x18dc0cb8e34,0x1001001211001,[.raw 2 0x1f7dd7d 29 0x1360203040f3805340a300a2c0a2b0a241422021902180210040d1417]⟩,⟨2,0xe576df75f8,0x10210101100,[.raw 2 0x3df775f 12 0x1300201370133012c020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4340.length) := [(0x22dfe8234ef8,1,14),(0x3b1d572c8f94,1,43),(0x58ebef476ec,3,19),(0xde487666664,3,28),(0x295f680fe9c0,3,32),(0x4c4b6467abf0,4,53),(0xa5a79fe7ff8,12,13),(0x5c087ffda820,12,24),(0x2af5fdca3ed8,12,26),(0x6621eab589f8,12,46),(0x1571256eba80,13,36),(0x189b57b3d9bc,13,55),(0x5024464eba8,14,22),(0x1ef52754700,14,29),(0x668bc49fa90,14,44),(0x29d1d53890,16,24),(0x104eb7cf6c58,16,45),(0x93e33f336b0,16,46),(0xcde53b78c28,16,47),(0xe688b5ae964,20,54),(0x42e115382e6,22,45),(0x3ca49ee93908,24,34),(0x337c087e74,24,39),(0x1da0ac0f58d8,24,44),(0x1441eabfb5f4,24,45),(0xb1dfb44702c,24,53),(0xe7fecc8d58c,24,55),(0x148bf9566258,25,35),(0x5907fdeb60,25,39),(0x1e58de3646d8,25,43),(0x1d224440118,25,44),(0xfa59dc85b34,26,44),(0x14114ed99f68,31,34),(0x1915b054d3f8,31,35),(0x300f2374fd8,31,43),(0x11cbef27d5e0,31,44),(0x22b96056c20,31,46),(0x3dadcc26770,31,57),(0x7565ff11140,32,36),(0x15a2c9d9a40,32,53),(0x9e2fcbdf20,33,39),(0x2c5a8a567028,34,43),(0x45cc12c955bc,34,54),(0x4a78c27503ac,36,46),(0x6a8aa3876228,36,54),(0xee83824a8e,39,45),(0xb67ac8f510,39,47),(0x1e39b68f1ac,39,56),(0x4a058aeed110,43,43),(0x1bd6fb392cac,43,44),(0xd60669c91fd,43,45),(0x56c9b774adb0,43,48),(0x3d427e442a3e,43,52),(0x124a2a2ccd2a,44,46),(0x35e7cef32f46,44,54),(0x1efdb9633f82,45,46),(0xd97050654a6,45,50),(0x324de8bc770e,45,52),(0x270216819950,45,53),(0x349ccb824f91,45,55),(0x2f81fc06be38,46,53),(0x16679aca4b81,46,56),(0x5232241482c,47,52),(0x2db3f898e200,47,55),(0x53a3bdacdc6c,48,48),(0x45e79bf02cc4,48,54),(0x1bd6fb392cac,48,55),(0x2838a9a1054f,48,56),(0xa4e49c7771f,50,56),(0x4868bd5193ac,51,54),(0x161d29612770,52,54),(0x7eb957c1f31,53,54),(0xd269d1edebe,53,56),(0x91d2a3a8bc3d,54,55),(0xdbc6cbe1514,55,56),(0x254c5c7d7143,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4d6222be1a0,![2,1,4,0,0,-2,-3,-3,-1,1,1,0,1])]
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
theorem conclusion : AffineWireTree.Solves t4340 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4340

namespace W113Vega13.C00.N4341
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4341
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4341.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x14a9aede6866a91920,0x110201010011,[.raw 2 0x35fddf5 12 0x133012f012c060139020904]⟩,⟨2,0x1260176859e1211df78,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x26609b77f3301416a0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139020404012c02]⟩,⟨2,0x11a03f2b3985a5332fa,0x110101010002,[.raw 2 0x35dddff 8 0x12f020134020304]⟩,⟨2,0x52945f77b5eb5c5360,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013402]⟩,⟨2,0xdbc3aa06e7dcfc9a7c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x175fc170a0237b54e8a,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13902012c020404]⟩,⟨2,0x3a1b343e5b65c9649a,0x10210101100,[.raw 2 0x3df775f 12 0x1300201370133012c020c08]⟩,⟨2,0x5eca5a8da7f2cf7a9c,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1300201360133012c020b08]⟩,⟨2,0x77b7e56f09f25c1904,0x110101000210,[.raw 2 0x35ddff7 25 0x138020539053605350530052e0a23041a0218020e020d0f15]⟩,⟨2,0x339b3e02018aa0a094,0x110102000110,[.raw 2 0x35dffd7 25 0x138020a390a3605350530052c0220021a0219040d14030f15]⟩,⟨2,0xeb0d97b2149b4a642,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13902322c012902842328203e1d141a141614130a0d01cd13]⟩,⟨2,0x6f5eb03a22397ef9b0,0x1001010100112,[.raw 2 0x1f777d7 8 0x13402012f020304]⟩,⟨2,0x5fde05a12c91c121f6,0x1001010101112,[.raw 2 0x1f77757 8 0x134020304012f02]⟩,⟨2,0x25c9d40a15be8e423a,0x1101201010011,[.raw 2 0x177ddf5 12 0x1370133012c020c08013002]⟩,⟨2,0x939e2bd1f40d63db2e,0x110102001110,[.raw 2 0x35dff57 21 0x12d020a390a36052e0a2c022004190218020d0f11]⟩,⟨2,0x5677fe024a55ef9db6,0x110201001110,[.raw 2 0x35fdf57 23 0x12d020a390537052f0a22021d021902180216020d0a13]⟩,⟨2,0x14f84e00a130d1b396,0x110110201100,[.raw 2 0x35d7f5f 37 0x4b39193801af30322e01af2c01af2b03280226322332222810140e02de1901360133012c06]⟩,⟨2,0x2ec1bffd3f76217c86,0x1000102110100,[.raw 2 0x1fdf5df 14 0x13901380136020408012c020304]⟩,⟨2,0x2867c59408625c3562,0x1001010111201,[.raw 2 0x1f7757d 25 0x539053605350530052e0a23041a0218020e020d0f15013802]⟩,⟨2,0x1f3ce675532d492b0c,0x111012001011,[.raw 2 0x3577f75 14 0x12c020304013901380136020408]⟩,⟨2,0x3f8d4f14c895c751a8,0x1011011200011,[.raw 2 0x1d75ff5 27 0x5390a360a3105300a2f0a2d0f2c061908160410020d1917012b02]⟩,⟨2,0x3af1baa7fe0b6db65c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1ad51b3c429fc721ae,0x111011000021,[.raw 2 0x3575ffd 6 0x12c02013302]⟩,⟨2,0xf72fec5ce8c99d2e,0x110110001102,[.raw 2 0x35d7f5f 14 0x139012e012c0601360133012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4341.length) := [(0xb3067bbecf9c5daede,3,38),(0x4cfa1e80849b7dd124,3,40),(0xc1603529232053e524,13,13),(0xb07105e2567382e07c,13,16),(0x400e5f8a55de2505b4,13,18),(0x27824d0d2a8f0aaf45c,13,44),(0xfe26021e5c43423650,14,16),(0xd85317e8b2abf32f80,14,22),(0x16b1b4d8af7156d2038,14,26),(0x2c0487b7e9ce625ba2e,15,57),(0xd21e3131bff8495aec,16,26),(0x641ef63d5fb4d0546c,16,32),(0x17eed4b7490c0483446,16,46),(0x1438ddeb41105a03dc,18,24),(0x5195662bf2ca115908,18,26),(0x2beb9d1c803803f43a8,18,46),(0x10817cc059c3c9a58cc,19,24),(0x652d9c5d62394aeeec,19,32),(0x70e8fad927e24eb96a,19,43),(0x10ea55f821eed206a28,19,54),(0x4f788e08dd31b541d4,20,24),(0x5490e1952408ac2a78,20,48),(0x5f184017d69e0fa20a,20,54),(0x49096670d39b40464,21,53),(0x81d994e3974571640,22,26),(0x11abcd9aba1ff1c1e00,22,31),(0x5f74cd097c336e898,22,33),(0x27aec5f68020b4e5f0,23,54),(0x5fc28c3079df6bab86c,24,34),(0x402ed8000946d5dbbc,24,49),(0x126f30157a27b2469b8,24,54),(0x5078599ca84c4472d8,26,26),(0x968d7b7105d48985f74,26,35),(0xf56001f8fc10032ee,26,39),(0x17daa0591def6559bc4,26,43),(0x2b5e6f3d6d0d5b79ac,28,45),(0xcf3f92feaf2042aaac,29,32),(0x26fc2002f1a7fbcb478,29,48),(0x1899c82224c4e583a48,29,53),(0xeab61473db6b187e94,29,55),(0x5a8ebd44bbf9c8ef4c,30,35),(0x1f47ab78abbc8c89b14,30,43),(0x145b174dd93bc1b4adc,32,43),(0x47931f5f997addf3c,32,45),(0xed15f91eef93ad4c4e,32,51),(0x14baee16ac61c93e1ba,33,45),(0x521f0270bdea5a6afe,35,39),(0xa1d0cbe2f047c36e46,35,41),(0x8ab728221ab9a8ae6,35,42),(0x5c3eb6aee152ab7d71,38,44),(0x8289a4a0efcc4c4f78,38,57),(0x57778896b841e04fc3,39,45),(0xff461ac9da02e26ab,39,46),(0x367901fda0e9eb5a24,39,54),(0x184bad2c9e1f0bd1a2,39,56),(0x2dc7a6e22a488cc247,40,48),(0x2394caefde67c6f20b,41,44),(0x44f394947ba4e60622,41,45),(0x2565caa2992df79e2c,41,53),(0x628c01536118238304,41,54),(0x2ea68801803b3f07f0,41,57),(0x2c408aa2b0d10746e2,42,43),(0x24dd2338e446ee715d,42,48),(0x490c0361f30b780740,42,54),(0x7bbe46aa0ec7dffc13,42,56),(0x5d900995c61f02bca97,48,48)]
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
theorem conclusion : AffineWireTree.Solves t4341 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4341

namespace W113Vega13.C00.N4343
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4343.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2ce4ce0bb4264e0,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1300201360133012c020b08]⟩,⟨2,0x114ee10374b8689e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x153ac039f900f58a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5f4bf8c3122f26e,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b02053605310530052f052d0a2c0419041602100a0c0f15]⟩,⟨2,0xfafb11a1e196290,0x101201010011,[.raw 2 0x377ddf5 12 0x1370133012c060130020c04]⟩,⟨2,0x18d78d0885b7e3c2,0x110101001210,[.raw 2 0x35ddf77 10 0x12d0201390138013406]⟩,⟨2,0x3f5949e32ae18da,0x110101000112,[.raw 2 0x35ddfd7 10 0x134012f012d06013802]⟩,⟨2,0x238668f1a1893ed8,0x110101010002,[.raw 2 0x35dddff 10 0x12f0201380134012d06]⟩,⟨2,0xbda12309c2bf6a,0x110110201100,[.raw 2 0x35d7f5f 12 0x130020b0401360133012c06]⟩,⟨2,0x66ebdc510c290fe,0x101201010001,[.raw 2 0x377ddfd 25 0x1370205330a30052d0a240219021602140210020d0a0c1415]⟩,⟨2,0xcbd3a56c2d5c9fc,0x110110201110,[.raw 2 0x35d7f57 19 0x530052c052b021e021d021a04100f0f013602]⟩,⟨2,0x682f407ab94668e,0x110112001110,[.raw 2 0x35d7f57 8 0x12d020704013602]⟩,⟨2,0x12b5bcea65ae4ba4,0x10210101100,[.raw 2 0x3df775f 12 0x1300201370133012c020c08]⟩,⟨2,0x5ba2921d5ec4d4,0x1001010100112,[.raw 2 0x1f777d7 10 0x134020138012f012d06]⟩,⟨2,0x85c8d8d2068296,0x1001010110201,[.raw 2 0x1f775fd 10 0x1390138013406012d02]⟩,⟨2,0x71e9e2fcb86e52,0x1001010101112,[.raw 2 0x1f77757 10 0x1380134012d06012f02]⟩,⟨2,0x1aae44e8fbdf236,0x1011011200011,[.raw 2 0x1d75ff5 25 0x53605310530052f052d0a2c0419041602100a0c0f15012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4343.length) := [(0x2e9e9d6e61aa78a,3,38),(0xf4a97b398b5865e,3,39),(0x4513730500cddae,3,40),(0x52a856da3f9d81c,12,14),(0x2fcfb128b6fd1e7c,12,16),(0x4becbeb9d1ae6af0,12,22),(0xb1d760a473a49956,12,50),(0x6a405d272f684328,13,36),(0xfb5eb8d170c3028,13,44),(0x206712adee9a055c,14,22),(0x40878c0b8515574,14,29),(0x1374fa80bcf9cc88,14,34),(0x3c8e4f2b9e6c956,14,44),(0x43dbf314d4291494,14,45),(0x177ced197138f642,14,46),(0x4db7408fd47776cc,15,56),(0x3789874e3b6aa370,16,43),(0x6cda3720d6b2014,16,51),(0x633247945f8250fc,16,57),(0x2699d5b7a22bc650,17,56),(0x19f1d74fb54cae36,19,43),(0xcf89d379ab8f6fe,20,54),(0x38b23d3708b0d026,22,43),(0x105e61265d5c5cbc,22,53),(0x3efe539fc654e60,24,34),(0x640f12f3da31a2,24,39),(0x3a4f6ebf30909c68,24,44),(0xcda823c9c7474ca,24,54),(0x7522799964ca2c4,24,56),(0x2159d6233ad6ec38,25,34),(0x3e6e693160939b74,25,35),(0x57a363d4dd24c,25,39),(0x1310549b5136a006,25,44),(0x73d3c5aaeb9e778c,26,44),(0x132149ef73fbdd36,26,45),(0x563cb850d2fe886e,29,55),(0x5dfb3aa25465f394,31,35),(0x1fa136779beec1ea,31,43),(0x225ac86876d16bf8,31,45),(0x1610eb4f92a25f50,31,47),(0x1736edd3c99ee78c,32,36),(0x4549334381e0e18e,32,53),(0xbb833319bcaf148,32,55),(0xbcf2255ddaf3a72,33,45),(0x1154528c9e7c0b04,34,43),(0x34cc3238dde72b44,35,43),(0xa13e46a10c1f58aa,35,51),(0x565f3b6d7fba9766,35,52),(0xb1504d1eead6864,36,38),(0x75dd83b16039191a,36,47),(0xa8488acec64c83a6,36,54),(0xa6444d1593116648,36,57),(0xd03135d164d833,38,56),(0x4c1149abaa89afa,39,45),(0x89521936fc931c,39,51),(0x3a9a5f364a199ab,39,54),(0xe83b11c7805cd8c,39,57),(0x816d5c97341771,40,45),(0xab9b239d846868b,41,45),(0x40707ada1ba2397,42,45),(0x4405ce063e3d770d,43,43),(0x12364c727899377d,43,50),(0x95d481e097610049,43,51),(0x74a3c03c94b59303,43,52),(0x4a3e5b2074d24aa6,44,44),(0x254ed84438555d75,44,53),(0x8db146525d36699e,46,53),(0x3c43e0320ba0b912,47,48),(0xb42564c38b5cdc93,48,48),(0x3815637bf02cf057,48,49),(0x59f3b9bccff4719c,49,54),(0x9a70da05f0f9d9ff,51,54),(0x3e32d39ca0e0bb87,52,54),(0xf649cb508a04a6c8,54,55),(0x8d7517edaa93966e,55,57)]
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
theorem conclusion : AffineWireTree.Solves t4343 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4343

namespace W113Vega13.C00.N4344
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4344.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x33bf5846c471fd076,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x134e42a1ed8ccde0a,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b020539053605310530052f052d052c0219021602150210020d0f19]⟩,⟨2,0x44bbf333102fc60,0x10110201100,[.raw 2 0x3dd7f5f 27 0x130020f39143605330f2d192b1e23021d02190a13060e0a0d3217]⟩,⟨2,0xc0e8b6817d8d9c8a,0x10210101100,[.raw 2 0x3df775f 29 0x130020f392837193305310a2d0a24021d02130210060e080d140c2d19]⟩,⟨2,0xce05d49b44bd1266,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013802]⟩,⟨2,0xcb41fe54c7544b06,0x110102001110,[.raw 2 0x35dff57 8 0x12d020136020704]⟩,⟨2,0x13cd641c385901a84,0x110101010002,[.raw 2 0x35dddff 25 0x12f020a3905360534052d052b021f021a02180216020e1415]⟩,⟨2,0xfff09857a251f8a,0x110101011002,[.raw 2 0x35ddd7f 10 0x138012f012d06013402]⟩,⟨2,0x135280958339077aa,0x110201010001,[.raw 2 0x35fddfd 25 0x12f0219390a3414330a2d052c01270a24021d061b0e183715]⟩,⟨2,0xfe0173b328867b9a,0x1001010112001,[.raw 2 0x1f775fd 6 0x13802012d02]⟩,⟨2,0x5d93bbe2e9cddaba,0x110201001110,[.raw 2 0x35fdf57 23 0x12d020a390a340531142f052c0a240a220818020d1413]⟩,⟨2,0xa889c7bb98007014,0x1001210101110,[.raw 2 0x1f77757 25 0x19390a3414330a2d052c01270a24021d061b0e183715012f02]⟩,⟨2,0x5e8b06c9b86ed094,0x1001012110001,[.raw 2 0x1f775fd 8 0x136020704012d02]⟩,⟨2,0x798f2fa391e256c2,0x110110201100,[.raw 2 0x35d7f5f 23 0x130020b0405390f360a33052d0a23041d0419020e1911]⟩,⟨2,0x7bca27b41b1b032c,0x1101001210011,[.raw 2 0x177ddf5 27 0xf39143605330f2d192b1e23021d02190a13060e0a0d3217013002]⟩,⟨2,0x214153f13950ae8e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x226eab876d276bbe,0x1011011200011,[.raw 2 0x1d75ff5 29 0x539053605310530052f052d052c0219021602150210020d0f19012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4344.length) := [(0x14dce2574555b0638,4,39),(0x5ee29ada52bae6c44,12,33),(0xf80dcfed136aa5dc,13,13),(0x137e120c66c38d714,13,16),(0x275a94b7a640b6d0,13,24),(0x6b4085e6c1e2aabc4,13,36),(0x627604a3eb7813cd8,13,53),(0x649200a400c153b8,13,55),(0x5dd5f1239ffd9eb66,13,57),(0x1b0b93b15bf628164,14,14),(0x970838596facb610,14,16),(0x1300080aa3e81b178,14,20),(0x1ca823396c6bf624a,14,46),(0x179948cdf972fc728,14,55),(0x3e9d3e41afbbca5c8,14,57),(0xc28580ccb60f7318,16,24),(0x505c9ebda2551972,17,43),(0x318189db1c29e2e02,18,46),(0x2ac7b70ab1f026bfa,19,43),(0xfeabed65fb044468,19,54),(0x255914a44c6b3dfba,20,54),(0x2a3d987c3d64a46a,21,47),(0xf37d663a05ec371a,21,48),(0x2e87974251bf6078e,23,54),(0xd1d06b18271be6b0,24,29),(0x6f65f250342e8058c,24,34),(0x52ae505099e9306e,24,39),(0x49eb329f5601b4dc,24,40),(0x107b50eafe68cbe2,24,41),(0x1ffbd28bfa55721a,24,42),(0x52c2473bdfc4226fa,24,57),(0x141029fad6c9e004,25,25),(0xd2f833170e8ecf50,25,29),(0x22280df2ca95f49c0,25,35),(0x98efbc2a0523be8,25,39),(0x6beab3202d183b6,25,41),(0x8cb16aa63932f7a2,25,43),(0xe7a85718f1722fda,25,44),(0x3bb2c7e866bdf38f0,25,49),(0x27d1dd7954a750ac2,26,43),(0x313e6e7bd81e1770a,26,57),(0x19482b92cc5211740,27,47),(0x921b12eeddf05c8a,28,47),(0x124131a8e54f0bc9a,29,47),(0x4c769379353e41f8,29,54),(0x31b8bdc80defa4034,30,35),(0x9fa312bd9c30cde8,31,35),(0x4c769379353e41f8,31,44),(0xc79be3eff544b0ba,31,46),(0x1306fc9189bbeff3c,31,56),(0x54a1d125190436380,32,36),(0x359a476eaf09cc6bc,32,43),(0x14d30cc272b547c14,32,45),(0xf05f6ff8f7d0394,32,49),(0x2cb49d2e562c0d2bc,32,55),(0x5fc88645cf116d28e,32,57),(0x3c6533a5a941bf990,33,45),(0x10178c757af645a43,39,45),(0x166871ed7da98c37,39,48),(0x511561a04316347d,40,46),(0x3866560eecfa51b9,40,47),(0x3f1a9c5c9037573e,40,48),(0x96b9eedc5f594f2c,41,45),(0x53449faa35c7e365,41,54),(0x3c341d6fae6bb745,42,45),(0x9f84155b32fb8f8,42,47),(0x8333428f1dac7b,42,48),(0x5c2e56d0c5041fb,42,54),(0x6fc40e7ae06f7687e,43,43),(0x1309a5ff1f7f9441b,46,50),(0x62f86a724a8c3d4cd,48,48)]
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
theorem conclusion : AffineWireTree.Solves t4344 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4344

namespace W113Vega13.C00.N4346
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4346
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4346.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x4c4b781ed724d85f4,0x10110201100,[.raw 2 0x3dd7f5f 10 0x130020136020b020106]⟩,⟨2,0x36c63b85b32357db8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1dc6078f8f5631710,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b02053705360531192f0a2c01270a240a190c162313]⟩,⟨2,0x157e5bc4304f7a9dc,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404012c02]⟩,⟨2,0x19f7ded488cbd82a8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x6b98a679fe0451d38,0x120101010001,[.raw 2 0x37dddfd 8 0x12f020137020904]⟩,⟨2,0x1563ed251c6a7fd94,0x110101010002,[.raw 2 0x35dddff 10 0x12f0201370135013406]⟩,⟨2,0x120895eebb937d9a0,0x111021000011,[.raw 2 0x357dff5 8 0x12c020138022404]⟩,⟨2,0x29ac8cc94ec7374f4,0x1001012110001,[.raw 2 0x1f775fd 8 0x136020704012d02]⟩,⟨2,0x12b25b74b08f4ee38,0x1001101210000,[.raw 2 0x1f5ddff 12 0x131020137012c012b020008]⟩,⟨2,0xb7b6a436f6a35d88,0x110101001210,[.raw 2 0x35ddf77 10 0x12d0201380134012f06]⟩,⟨2,0x984662f65c523154,0x110102001110,[.raw 2 0x35dff57 8 0x12d020136020704]⟩,⟨2,0x1be519e35fa859d0,0x101101210000,[.raw 2 0x375ddff 12 0x131012c012b060137020004]⟩,⟨2,0xad15e3062a91cbec,0x101101211000,[.raw 2 0x375dd7f 18 0x13701350131012c012b0a01370134012f06]⟩,⟨2,0x1612b589d31840d68,0x110110201110,[.raw 2 0x35d7f57 19 0x530052c052b021e021d021a04100f0f013602]⟩,⟨2,0x1fad06334f7ea2524,0x110112001110,[.raw 2 0x35d7f57 8 0x12d020704013602]⟩,⟨2,0x4feec16435afde68,0x121101010001,[.raw 2 0x375ddfd 8 0x12f020904013702]⟩,⟨2,0xc6ef51dffd90917c,0x101101011002,[.raw 2 0x375dd7f 10 0x1350201370134012f06]⟩,⟨2,0x46bab3266e96806c,0x110010201111,[.raw 2 0x35f7f55 12 0x137012c012b020008013102]⟩,⟨2,0x3130ffcb37597b60,0x1021010101110,[.raw 2 0x1f77757 8 0x137020904012f02]⟩,⟨2,0x518e332796aa624c,0x1001010110201,[.raw 2 0x1f775fd 10 0x1380134012f06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4346.length) := [(0x8def3343370f81bc0,12,14),(0x16371c4c4b86c6060,13,25),(0x31741ab8c9020a8388,13,36),(0x247722a3183510e24,13,44),(0x68e66025afbe2f3e4,13,53),(0x57e876171c8143e40,14,22),(0x641691c3b3601e58,14,34),(0x1401c5c8b1f069b90,14,44),(0x3e2ac995ff3d2d76c,14,52),(0x12a4fe43ee99d0008,16,54),(0x1fc7075e4f5b241a70,16,56),(0x10e0b65a8265c86d94,19,43),(0x1e663145b762beab8,19,54),(0x52fc601409610ae50,20,45),(0x6612708cbd8c432a0,20,48),(0xeffd2b315ec9b7a8,20,55),(0x4af49a1cb86a8ee2c,23,54),(0x2278a6c8f5e8f6db8,23,55),(0x505feb4d57fcf8,24,39),(0x2c691c83cacaa46a8,24,48),(0x19e3143f8fffa59a94,24,54),(0x281fdff851ff16a50,24,55),(0x43099b1507f9e9e28,25,43),(0xcd419db63b7586efc,25,44),(0x325d803f99b969e7c,25,49),(0xb4acbe7c69e23ad84,25,54),(0x4bd6d92606ab9488,26,44),(0x2db8471c674e8152a,26,53),(0x5614cd22f040d52d8,27,45),(0x168abb6a6a785d0080,29,36),(0x19b46022e856bf68,29,39),(0x119f75a568dec50cc,29,43),(0x77d62b3f26838485c,31,43),(0x141bbfa17acd5e848,31,45),(0x4e87d1eca1686b848,31,55),(0x42950ce46e7fd528,32,53),(0xd1b530ff5fa296d48,33,53),(0x941d693b629a64c,34,56),(0x33eb69f1f18d9316d4,36,43),(0xf36340c6ff67cc8ec,36,49),(0x1ef1abb17124693144,36,54),(0x30d6413bdb30b849c8,36,55),(0xecb29aa3e0af56be4,36,56),(0x17324f317ebcecd29,38,53),(0xfd1c9322796f2a2c,39,45),(0x353357e5f1b20004,39,46),(0xbbf82db6b45bc00,39,52),(0x10e1807bcbf4dc4b8,40,46),(0x210526c29be96074,40,47),(0x314938ab4d99efac,40,51),(0x3fa39a8ae72c5d26,40,55),(0x8783503bd7d7059c,41,55),(0x1552ed1faad281794,42,45),(0x4e29ad8ca5aeb0076,43,43),(0xafbc5733390218dc6,43,50),(0xe26d2a767a45402d0,43,51),(0x492b8e4d32d154a7a,43,52),(0x1fec963a1bfa87148,44,44),(0x2bec9a7ded423cb1a2,44,56),(0x331dbe4f5acfdb230,45,45),(0x16a480ff4813180876,45,47),(0x1203b02b28af6b62,45,48),(0xca21e0bd092daf62,46,48),(0x6b8711907cb8d7b44,47,47),(0x1b4eafdc9debb3a644,48,48),(0x846422ea160645954,48,49),(0x1341a4299e07ca2872,49,49),(0x19f44ecae53cc6e7bc,50,55),(0xba709b5fa7fc9d5ce,52,54),(0x3171432a79ac0b85c,53,54),(0x12d1afa6a138491079,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4346 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4346

namespace W113Vega13.C00.N4347
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4347
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4347.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xc326b57ca5eb8c8e2a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1b921ec1e8ef0b8d04,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x9320faddda9beb7dfe,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b0201af3801af374b314b2c0b280427281d6e1946166e1504f115]⟩,⟨2,0x24e1949d00b349db18,0x10110201100,[.raw 2 0x3dd7f5f 10 0x130020136020b020106]⟩,⟨2,0x535087ef8d1587cb82,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0xa02a13ad378a22301e,0x110102001110,[.raw 2 0x35dff57 8 0x12d020136020704]⟩,⟨2,0x8db5c81e43c0e8ee42,0x120101010001,[.raw 2 0x37dddfd 8 0x12f020137020904]⟩,⟨2,0x22dcfff1c1390c0fe6,0x110110201100,[.raw 2 0x35d7f5f 10 0x130020b040136020104]⟩,⟨2,0x24e23a3e32a5b2edd0,0x110101010002,[.raw 2 0x35dddff 10 0x12f0201370135013406]⟩,⟨2,0x30e425a0a17bf0cb76,0x110101011002,[.raw 2 0x35ddd7f 10 0x1370135012f06013402]⟩,⟨2,0xe4178d2ddaac1625c,0x121011000011,[.raw 2 0x3775ff5 10 0x12c0201370131012e06]⟩,⟨2,0x8095bf2ecb09cece0,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13302012c02]⟩,⟨2,0x15f7bbaca9a6dbf01c,0x110100201110,[.raw 2 0x35dff57 10 0x12d0222040136020704]⟩,⟨2,0x12e468e9352121a4e2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2c58b42cca6a56372c,0x1001012110001,[.raw 2 0x1f775fd 8 0x136020704012d02]⟩,⟨2,0x111321c4c5a693a5b6,0x1101001210011,[.raw 2 0x177ddf5 10 0x136020b020106013002]⟩,⟨2,0xdaa94cfde59ed946c,0x1021010101110,[.raw 2 0x1f77757 8 0x137020904012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4347.length) := [(0x154207deba47e93b0a,2,39),(0x184c790a3556083d7f4,3,33),(0x26ae7be8b66bd69d8a,3,38),(0x42e8930e903e028c76,4,40),(0x67823dde91bbf92920,13,13),(0x4754c08276e5734cdc,13,16),(0x2fa34081e4e3e06f2f0,13,36),(0x44e821cec43644254,13,40),(0x2597ab0ab564c78b020,13,53),(0x128a760c3de317deab0,13,56),(0x3e076ed8223f9c1958,14,14),(0x8a1226822eaf619e64,14,22),(0x752519bbdced1da74,14,39),(0x4b00137bec39084d78,14,45),(0x6fba004e892d4cdcca,14,52),(0x8847a3a95bc37b57a0,14,53),(0xc4fe294cfbaca5b072,14,56),(0x836062b3e28d837b82,15,43),(0x3df32a6086a36fa280,15,55),(0x4240673abd10e84314,16,54),(0x1a4eb1ac8b7b750f09e,17,43),(0xc9305e149a0dd0ea8a,18,45),(0xf21c7fc31dc5695af2,18,46),(0x2cb9da3ca22077f32a,19,43),(0xa7e55f41068fd8b530,20,48),(0x195026f09836db90300,20,54),(0x4dd4a85f01f769c31e,21,55),(0x11ff6783e82be31eec6,22,45),(0x3b4d7dab46a017abe0,22,48),(0x1340fb157d6d743fa5c,23,35),(0x2398d6c7a7aeb6cbe,23,44),(0x303ad124877ac6737c,23,47),(0x17546fa3919f8a4c1e6,23,54),(0x4292e09f176de1ac1e,24,39),(0x1daf2ece9e2ea92968,24,40),(0x35c3a7259cc832c280,24,44),(0x2ec0bd5f4358eefce40,24,47),(0x830c004ffe85351502,24,56),(0x65b7ca1cf2ab060228,25,35),(0xd5d1fe8e9b4241c4c8,25,43),(0x1a91b032aa4640e19f0,25,44),(0x2b7679436186741f5e4,25,49),(0x3ad3474cedd868a0a2,25,56),(0x1bd8853f2fe1d26d15e,26,43),(0x134b24a6a0aea4b7dbe,26,55),(0x9b963b93006ae6f47c,28,48),(0x71efca61a462dc34c8,28,53),(0x23981d1f5102f54fac,29,31),(0x5254e762df295403a4,29,45),(0x2eaa2efafae51199e,31,44),(0x84a7de2b212d2d50b2,31,46),(0x10a0930b40911c0f28e,32,43),(0x440765a4f44d9152a02,32,56),(0x62e0983dc1dcb082a6,33,55),(0x92ecdc42c9bae58e22,33,56),(0x20ef126e2256ac94b,38,48),(0x372f95cc4264e468f,38,55),(0x1b0c93770404e500ad,39,44),(0x56c9f93871032fe290,39,45),(0x39fe206563f02ae449,39,46),(0xc982a54282a3bcd7a,39,54),(0x103b6c02e4896901c8,40,45),(0xcffbc56deb0f5262,40,46),(0xc7c82cc2a61cc5048,40,47),(0x23575fc9930841d50d,40,55),(0x7eceb3ee89dab1437,41,43),(0x19822e94e395b6c98,41,55),(0x11612fb9807c0c6fd5,42,45),(0xe3423a220f6e7b112,42,54),(0xad561023324d2a913,42,55),(0xf9880cb10d0a333a68,43,43),(0x531d82de46f2c415fc,44,53),(0x233a6f761e4fc371a51,46,53),(0x15157e920a87845a2a7,48,48)]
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
theorem conclusion : AffineWireTree.Solves t4347 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4347

namespace W113Vega13.C00.N4353
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4353
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4353.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x100c480f30e8a3fc23f0,0x120101010000,[.raw 2 0x37dddff 22 0x13702012a01290128012701261421141a461601af11]⟩,⟨2,0x9e639789e356e241a60,0x110101020000,[.raw 2 0x35ddfff 20 0x13702012a012901280127012614215a1a01af0f]⟩,⟨2,0x955e4a475f0a343354,0x110101020010,[.raw 2 0x35ddff7 23 0x13702010405342833233201260a231c1a04180a0c4b11]⟩,⟨2,0x12f7b1f5f9ed6abd8e5a,0x110102001110,[.raw 2 0x35dff57 23 0x12d0205372833233201260a231c1904180a0c0a064b13]⟩,⟨2,0x61c987635993fcedf4e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xcdfb98fc75187cd6790,0x1101201010011,[.raw 2 0x177ddf5 8 0x138020104013002]⟩,⟨2,0x5071fd0d5c520b12ec2,0x120101001110,[.raw 2 0x37ddf57 21 0x12d020a37053305320a22021902180416020d0a11]⟩,⟨2,0x3c6109c1391de4f7e42,0x1101201010001,[.raw 2 0x177ddfd 8 0x138020130020104]⟩,⟨2,0xff7b4c683d87204fa0,0x1101001210001,[.raw 2 0x177ddfd 10 0x1380223040130020104]⟩,⟨2,0x5b5927327835db656f2,0x10110201110,[.raw 2 0x3dd7f57 10 0x1300201040138022304]⟩,⟨2,0x284a496239dd209c356,0x1021010110001,[.raw 2 0x1f775fd 21 0xa37053305320a22021902180416020d0a11012d02]⟩,⟨2,0x1e42fd2d331b38e9522,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x2719861db096e3e006a,0x121011000011,[.raw 2 0x3775ff5 25 0x12c0223370f3205310a2d0a23041a04180a1602100a0c1915]⟩,⟨2,0x4d5339068b1e0fea180,0x1001010121101,[.raw 2 0x1f7775d 23 0x5342833233201260a231c1a04180a0c4b110137020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4353.length) := [(0x5ca928c358822868c7d0,1,14),(0x3407df77fadc36a8070,3,38),(0x12ee2879def754acfd0,3,40),(0x12ee2879def754acfd0,3,42),(0x8c7b73bc14b406d1c48,12,16),(0xf22385e1363b16761d8,13,43),(0x79ccde6315ec2b83d00,14,16),(0x787c1ac2e07a2928b8,14,19),(0x13c2206cc2db2ebf2992,14,44),(0x1b84ba1c7a76f04da1cc,14,56),(0x46a8616e9878190114c,16,26),(0x10c97be946abe0033d8,16,35),(0x2870e2deb01812b8a3e6,16,50),(0x7a5bd0a022274c731a4,17,29),(0x4fd5618f0b8bc90f732,17,43),(0x2f16523af5f2070c956,17,56),(0x130802bf7b6ce6cc9880,18,46),(0x1b84ba1c7a76f04da1cc,18,56),(0xe8ddd4d648baf842f04,19,25),(0x11ec2b0a2683cd83d434,19,56),(0x4651c5aad8c0b009590,20,50),(0xda94aa47b0946048006,20,51),(0x12d3642e7313166e5cc,20,53),(0x3f2c32ce439471efc1c,21,36),(0x36b3cc7077245af9f48,22,31),(0x481ebfed7c98ce03f00,22,36),(0x2e600b919d71ddc2fde,22,39),(0x2081fbf48fa9b13ec998,22,56),(0xca2708fa71db06326c,23,24),(0x1f2e04c74b039fbf7b04,23,51),(0x19f224c0d5b9c91e114,24,24),(0xcd4ebbf0a5338df4cc,24,25),(0x419e30b3b47a8c10d4,24,39),(0x1f3ac7930e34c43ddafe,24,49),(0x1b50d3bd339e1bf08360,24,51),(0x60747a7dbc322403630,25,25),(0x7a78fad3a0e602bbe40,25,29),(0x38f82020c8218513ab38,25,34),(0x11d6e97bfe6e914aa56,25,39),(0x101ad39b1bdc79a4c70,25,41),(0x10bafb823c03aba46c56,25,44),(0x4f9e91e00996ea9944,26,39),(0xb065944ac1cd253eefa,26,43),(0xdcc74bee60aae4921ac,26,44),(0x3864e5b5677759398ea4,26,56),(0xe4acc5c4cf0cdbd6f3c,27,45),(0xc991a9d6f59a267373e,27,51),(0x1cb12fdf01334d19400c,29,45),(0x14ab7c276575eaa6d208,29,50),(0x22037d68adb911e182cc,29,51),(0x1289f704d5349487d1ca,29,53),(0x14a370e3123c46d5ef8,29,54),(0x1569b18526685965e9fe,29,55),(0x3a2ed0cdc202310d693c,30,43),(0x11fb5123a781a1957a80,30,51),(0x7bb341ed870f37313e0,31,43),(0xd4c1e1d1d661c73fb8e,31,51),(0x23ad08b03cb5154c41b4,32,36),(0x499a9e1cc7d69f1004a,33,43),(0x4cba6e01348421c5f3a,33,51),(0xee0c182a9e8581f31a,33,56),(0x51f6b449774ca164702,35,39),(0x91b7200918a9455988e,36,38),(0x18bf46bca17d450e3eb,38,43),(0x119d6184d5da5f76454,38,51),(0x38febe79474c71fdf1f,39,45),(0x12d12e51a9b06d775f3,39,48),(0x357e8270b52a199262c,39,55),(0x41f6f826ef1d40b114e,40,55),(0x221a859648c00952a1b,41,51),(0x2ac31fe193a4dee6a72,41,55),(0xcef7894e6145ef4587d,43,43),(0x50a57dcd9e232a78da2,46,56),(0x12bd9830e3508593b94c,48,48),(0x14992fbaf691f152eadd,49,49),(0xa9ac06943a03b58208,49,55),(0x26244c63f89ccad3747b,50,56),(0x6b0d29edc16f36e2995,55,55)]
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
theorem conclusion : AffineWireTree.Solves t4353 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4353

namespace W113Vega13.C00.N4354
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4354
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4354.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x7845170bc028,0x110102001110,[.raw 2 0x35dff57 23 0x12d02053805372833233201261c19021802110a0c4613]⟩,⟨2,0x5e326993c09e,0x120101010001,[.raw 2 0x37dddfd 10 0x12f020138020c020906]⟩,⟨2,0x349a07bd9ea,0x110101020000,[.raw 2 0x35ddfff 20 0x13702012a012901280127012614215a1a01af0f]⟩,⟨2,0x1918ae68afe6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x19dab0eb3c72,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1fda9167a2be,0x101101210001,[.raw 2 0x375ddfd 27 0x5380a33053205310a2b021d021b0219021302120f150138020c04]⟩,⟨2,0x281d9d0fde68,0x121101010001,[.raw 2 0x375ddfd 19 0x1e3319320531052e0126161d3c0d0138020c04]⟩,⟨2,0xab6582ee3cc,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x13deba6999d8,0x110010201111,[.raw 2 0x35f7f55 10 0x138020b020006013102]⟩,⟨2,0x5cebf132cbe,0x10010201110,[.raw 2 0x3df7f57 19 0x13802283323320531012912130c11020f4b0f]⟩,⟨2,0x9e560cf6946,0x110010201110,[.raw 2 0x35f7f57 23 0x138020b040a330f321431021f021d0219021602131911]⟩,⟨2,0xd6759309dfe,0x1001010121101,[.raw 2 0x1f7775d 23 0x5342833233201260a231c1a04180a0c4b110137020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4354.length) := [(0x2362323ffd4c,1,14),(0x485b4bcbf374,3,13),(0xa807871ad254,3,14),(0x38a5c403c9a4,3,28),(0x96512dcd8524,3,29),(0x89c62bd65d0,3,33),(0xcf94bc02d7e,3,38),(0x8fbc3e70b82,3,40),(0x3c959cd95559e,3,46),(0xbe11e75f458,11,13),(0x1a988384c9c38,11,14),(0x145dcf3602810,11,26),(0x13472e69944e8,12,13),(0x265f55238c48,12,14),(0x99386de8cb70,12,19),(0x1338f769e1b34,12,26),(0x333a8b1f7c34,12,33),(0x28db03bcbe2e4,13,36),(0x487ae5615d66,13,43),(0xe3683b92246c,13,51),(0x174baab38ac0,14,26),(0x6b9c8a3f4a70,14,29),(0xad0247cc938,14,44),(0x6ea83f7976e6,14,45),(0x83435a0a375c,15,43),(0xba2366f6bf50,16,50),(0x203d67604bbc,16,53),(0x9d0741f3099a,16,56),(0x27129a2236d4,17,18),(0x3322c0cf2252,18,43),(0xb91981f01898,18,55),(0x30b854e9f59c,19,25),(0xd013dba3c3c,19,26),(0xe9d168eaa974,19,35),(0x3d4b9f3ce57e,19,43),(0x301c0c9ce386,19,50),(0xaff0bae7edec,19,55),(0x3621b1f93aa4,19,56),(0x2204874fc8a,20,39),(0x4cbfdbcbadd0,20,45),(0xb85563bf43f4,20,51),(0xec234eadef4,20,56),(0x25c176c04902,22,45),(0x3ff2da01a2b8,22,53),(0x17de89cadbc0,24,25),(0x50f4100967c,24,39),(0x1f2432c0842c,24,43),(0xcb14fe520f10,24,49),(0x3dfbffdfa258,24,55),(0x61a47375bc70,25,29),(0x134f6bd564764,25,36),(0xc17b9c499b28,25,44),(0x8c3d4f140ac8,26,29),(0x1b013511ce88,26,44),(0x1cd6156623dc,26,46),(0x81650ff62124,26,51),(0x1628b10f1514,28,51),(0xdb56e566183c,29,43),(0x1c33717084c2,29,45),(0x804fa4d6cf94,29,51),(0x5cffa04da3f8,29,52),(0x1619ff699e51e,29,55),(0xe3f704970bd2,31,43),(0x117fafd9b292,31,46),(0x67600896f0e4,33,43),(0x5e872649358e,33,51),(0x3c2cb1516c00,36,38),(0xb21fd7feb57e,36,54),(0x24a797f13f444,36,55),(0x1024f045eba,38,51),(0x172aa4ef930f,39,45),(0x868d75d0c39,39,51),(0x1067a14904c1,40,51),(0x2beaf32f1c91,43,43),(0x1281d4ccf4332,44,54),(0x16f6a305fa694,45,46),(0xbfdca07305d1,45,53),(0x1aef2314bb03,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4354 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4354

namespace W113Vega13.C00.N4357
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4357
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4357.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2a979ec9b54f63,0x110102001110,[.raw 2 0x35dff57 27 0x12d020a343733283205310530052b01260a23261904181e0c5f17]⟩,⟨2,0x573156a5b2f660,0x110101010002,[.raw 2 0x35dddff 6 0x12f02013702]⟩,⟨2,0xae02e8c5787a4,0x110101010200,[.raw 2 0x35dddff 6 0x13602013702]⟩,⟨2,0x1a30131a168114,0x110101000210,[.raw 2 0x35ddff7 21 0x1380205342833233201260a231c1a04180a0c4b11]⟩,⟨2,0xb654f9eb40e21,0x110102000110,[.raw 2 0x35dffd7 23 0x1380205340a3305320a230619021802170a0c1e031413]⟩,⟨2,0x3514260c3afa8c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1a7a9685adba50,0x10110201100,[.raw 2 0x3dd7f5f 10 0x1300201390223020106]⟩,⟨2,0x2013d5d5fb6dac,0x1101201010011,[.raw 2 0x177ddf5 8 0x139020104013002]⟩,⟨2,0x71771e6ac0238,0x110100200110,[.raw 2 0x35dffd7 25 0x13802220405340a3305320a230619021802170a0c1e031413]⟩,⟨2,0xc6fa657b4116c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x87875ab9aaeec,0x1101201010001,[.raw 2 0x177ddfd 8 0x139020130020104]⟩,⟨2,0x3583b97290f0,0x1001010101112,[.raw 2 0x1f77757 6 0x13702012f02]⟩,⟨2,0x11b48b754e2d80,0x10210101100,[.raw 2 0x3df775f 8 0x130020139020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4357.length) := [(0x1f2a636cc116a00,1,35),(0x39335ce19d4a4a,3,23),(0xad7ca3f7ad2846,3,26),(0x41804f33f913b8,3,33),(0x16da2ca809371d,3,38),(0xa7a11da79dee1,3,40),(0xd9c62286a6fd1,3,42),(0x58fe5125c94a0,13,25),(0x103cbb702cd1818,13,36),(0x1dd6a88b153100,13,44),(0x1a5b6e2e78c320,13,51),(0xa0bff01459f94c,13,55),(0x3228f1c4d8d0b8,13,57),(0xae2fdd266dc90,14,45),(0x2a972e9424e0bc,14,56),(0x777bfafabbd08,15,36),(0x3b9594ade51f38,16,35),(0x96659b2ea2100,16,47),(0x24d5eb7116acb8,17,45),(0x21e56d18bb5f44,17,57),(0xb6bf2c3a73fb4,21,45),(0xa20454e9c3451c,22,45),(0x45ed2af7ae68d4,22,55),(0xf13a92bf43e30,23,43),(0x265698da934570,24,29),(0x4109dfd2922c8,24,49),(0x7783c93957319c,24,51),(0x1568e5d54911e8,25,25),(0x38f89b66c15328,25,29),(0x7b02d6830216c4,25,43),(0xec17f4d39ddcb8,25,44),(0x10f342995040c8,26,29),(0x57278613566c20,26,34),(0x5f7d6b3856da08,26,43),(0x7bb138fc20d3f4,26,57),(0x28666ce4f4876c,27,45),(0x62b4169f88dac,28,43),(0x3c266165ed9c88,29,43),(0x10707f9eb2b15a7,29,45),(0x1b2a0c327de5a0,29,50),(0x15ce6366192bef0,29,51),(0x1a57bdfe6f52d8,29,54),(0x963e5852827f1,29,56),(0x8f806f377e8798,29,57),(0xb90369abcee1a0,30,43),(0x2085ba765d1854,30,51),(0x22a79bb2465484,31,43),(0x5dd10968c6edf0,31,51),(0xfa4c61ea8f1770,32,36),(0x2cb0348daf9f44,33,43),(0x60770a04c9dfac,33,45),(0x41b0f76b7bfc,33,57),(0x1aba59e589a1728,34,50),(0x1a96912bff85a44,34,54),(0x78dea9f5d84cc,35,39),(0x80aae7fb28884,35,44),(0x2d3c5d9ab445478,35,55),(0x317bad71d66c604,35,57),(0x3653bb85416fc,36,40),(0x1c80fb606d8f924,36,47),(0x2aab98fee8ffd60,36,49),(0x143e29719c27d1f,36,52),(0x171c79b7fcb9fd5,36,54),(0x6d7cc2b786204,39,47),(0x819cbf8dabe4f,39,52),(0xdd953c72bc809,39,54),(0x19cf604a0f02a6,43,43),(0x965a159f92cda4,44,52),(0x351d4a76cffda6,44,54),(0x19f9eb489c198dc,46,57),(0xdc6f687f182818,48,48),(0x17471e3b5c051c2,48,51),(0x1123e5239b63d8e,49,49),(0x7a0535e877c9c6,49,57),(0x62fdfee5eb6d16,50,57),(0x54361cfe14a0a,51,51),(0x14f42eefda4537e,53,55),(0x351d4a76cffda6,53,57),(0x3a52681a8f5a2,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t4357 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4357

namespace W113Vega13.C00.N4358
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4358
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4358.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xa456ad6c43100e76,0x120101010001,[.raw 2 0x37dddfd 10 0x12f020139020c020906]⟩,⟨2,0x4804f944a57dc63c,0x110102000110,[.raw 2 0x35dffd7 23 0x1380205340a3305320a230619021802170a0c1e031413]⟩,⟨2,0x1e5bd90f144b53f2,0x110102001110,[.raw 2 0x35dff57 25 0x12d02053905342d3323320531052b01261e190218140c4b15]⟩,⟨2,0x392f8a9809645b58,0x110101000210,[.raw 2 0x35ddff7 21 0x1380205342833233201260a231c1a04180a0c4b11]⟩,⟨2,0x185f87c672232fa8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1b195641390648b0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1e8a24eeaf753618,0x1001101210000,[.raw 2 0x1f5ddff 12 0x1310201390132012c020b08]⟩,⟨2,0x697bc4e349c0124,0x21010101110,[.raw 2 0x3f77757 10 0x139020904012f020c04]⟩,⟨2,0xbc5d76bff876ab2,0x101101210001,[.raw 2 0x375ddfd 33 0xf380f373733143214310f30552b012a161d041c041b1a1910126e1b0139020c04]⟩,⟨2,0x1033f412d98d1ae0,0x110100200110,[.raw 2 0x35dffd7 25 0x13802220405340a3305320a230619021802170a0c1e031413]⟩,⟨2,0x2086464a7f1e355a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x2c9de8e2ea5ede0,0x110010201110,[.raw 2 0x35f7f57 32 0x139020b041e380537413378327d31012a0a24181d18190a170c160c1201d219]⟩,⟨2,0x2dd238735779d538,0x10010201110,[.raw 2 0x3df7f57 19 0x1390228332332053101261c130211020f4b0f]⟩,⟨2,0x1b7dc934d980258,0x1020010101110,[.raw 2 0x1ff7757 19 0x139020c041e3319320531052e0126161d3c0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4358.length) := [(0x8c1204bac1b20ed4,3,33),(0x897e694cee3e79a,3,38),(0x49af50cd9d32c08e,3,40),(0x55a0e4d18fe68a2,3,41),(0x1ab0506cced3824c,3,42),(0xf5134b9d41d8f274,11,13),(0x21b60c53625dca2dc,11,14),(0x9b33912cee9ea400,11,26),(0x1211a5351ad06c3fc,12,18),(0x811264c96c790404,12,19),(0x1af6d6003f4f81ea4,12,26),(0x308030ce2610bd5c,12,29),(0x32f093e78aa5fa1f8,13,36),(0x6b7c2cebcdcbbc7c,13,44),(0x79608e2ff6cfe5fc,14,29),(0x31ce4e41bf19d9fe,14,45),(0x7d1ddc733398a7e2,14,53),(0x1effcc8849b06f6e,14,55),(0x434e95e794c726,15,43),(0x20c1e09f99f35870,16,24),(0x23b5fc638197f3a0,16,45),(0x8ac8652e62f00d7c,16,50),(0x10d6fc24e378704d6,16,57),(0x225e428d0bbb832c,18,25),(0x91635fd852d0622,18,49),(0xd1bf91c46f565b6,18,57),(0x12d144878f9fba548,19,43),(0xf51bfc8e2108364,19,52),(0x10b62ad366b973c0a,20,51),(0x13cd69ad60dccefc4,22,53),(0x6c25381c8a833158,22,55),(0x4ac214188aebaa28,23,51),(0x6f34065a2cdcddc,24,24),(0x2e1d7de0f270fd9c,24,29),(0x5e7dbda8db07b8cc,24,36),(0x7f703c79e132978,24,39),(0x973967e0581b1e28,24,43),(0x1b5a84e67f673184,24,51),(0x884f4dbd60c26ecc,24,55),(0x28195e63c9c23efc,25,25),(0xa243ac6e3581f648,25,29),(0x7a5d911eabe57634,25,36),(0x2d96f27b2388e0c8,26,29),(0xf57588cf82f1d060,26,51),(0x1623c2f2534f2c60,26,53),(0x25e9282fc192360a,27,43),(0x26b8da1e1e0bcebc,27,51),(0x4eeaf7cf2707fd5a,28,51),(0x6b7fec6d8ebf0cba,29,51),(0x1562872dac192e60c,29,52),(0xf1c8a540b9a3ee9a,29,57),(0x2748b5095857dba0,32,45),(0xfe334d2308ac4298,33,43),(0x828a861a268236fa,34,50),(0x949057c446b07c82,34,57),(0x31e0ad2790cb155c,36,38),(0xb50b46d178d4c7ee,36,47),(0x35d7922eef8559838,36,49),(0x52d7309dd7cbf558c,36,54),(0x1d7ab56e0dd5057be,36,57),(0x8294a14c6f545b2,38,51),(0x81d31e3f1a75f8,39,45),(0x137c47942d4e0960,39,49),(0x56338f54e635f6c,39,51),(0x18b5f8a6872c422f,39,56),(0xc45a75e1d616147,40,43),(0x7900be29a9578f1,41,43),(0xcb2650d7e8b2383,41,51),(0xef1a6b34e40e033,42,43),(0x5b773821ce40b48,42,51),(0xe8093eebd0853e6d,43,46),(0x3f653fe3a5e20d11,43,47),(0x1d77258d84aec2fe,43,54),(0x5d76c3639df10408,44,52),(0x100c17fbb2e3a66a1,45,45),(0x87d38532373fd799,49,49),(0x378f24ede058bb000,55,57),(0x69f05b89eca8a193,56,57)]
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
theorem conclusion : AffineWireTree.Solves t4358 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4358

namespace W113Vega13.C00.N4360
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4360
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4360.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xb7ebbf4b7b42766654,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013802]⟩,⟨2,0xac143d9445fe36c0ac,0x110102001110,[.raw 2 0x35dff57 21 0x12d020539053623331e3201260a231c1904184611]⟩,⟨2,0xd8d88597f7804b8b18,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xd0ef82da59d958e434,0x110101010002,[.raw 2 0x35dddff 6 0x12f02013702]⟩,⟨2,0x163ce9d799dc825e52,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xc0eb8e084c9219a1a,0x100100211100,[.raw 2 0x37dfd5f 42 0x12b0208cc3902ac3501e1334b3109e2301329292709e22303d61d08861904b01602c01501be0d1afa1b]⟩,⟨2,0x13ba5febfca0d382c,0x110100201110,[.raw 2 0x35dff57 23 0x12d0222040539053623331e3201260a231c1904184611]⟩,⟨2,0x98a83a86764d5fc494,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4360.length) := [(0x708936f94c44cde500,1,13),(0x8610e1b02b3b07078,1,32),(0xceafbc6c883e372b34,1,38),(0x8a56436fd79cfd139c4,1,54),(0x1848519c11676b667b0,13,36),(0xcba6db445acc7f43c4,13,55),(0x8246aa439e18b3e6ac,13,57),(0x1bce82257a1b3acb00,15,34),(0x3e770f6c5e50dd286,15,43),(0x6cf598d90b60552108,15,57),(0x869a75675923777c48,16,25),(0x11b5a63f58ff62fd2c,16,49),(0x708a942c1994dee3b0,16,56),(0x58292cb762e3e72f10,17,43),(0x7055aa5c99aa7b3750,20,43),(0x8efcb8ae535cf46670,20,48),(0x12462118e36bbbe04ec,20,51),(0x5d708de351cc215400,21,34),(0x58aa8518237e01ea40,21,45),(0x30cec3656296007f0,22,39),(0x3a869ea684a8b85bae,22,43),(0x12c740caff17a072dac,22,53),(0x14ae6e7ae9213023c58,22,55),(0x808ccb68fbec4b76b4,22,57),(0x22327653640e269198,24,24),(0xa150ec05932e39dd30,24,29),(0xa0797052896d8da710,24,46),(0x15f4219a0a3800763c4,24,48),(0x3146ab053644a58ca08,24,51),(0xeb74dcdb40490bf1c4,24,56),(0x114198eb0324d7dd630,25,29),(0x18dfe730df7f2c9d080,25,34),(0x3b45abe3761096825a0,26,34),(0x1065990304187e57c8,29,29),(0xee621b947ded9db1c0,29,31),(0x10f073b7ad02c8ba46a,29,43),(0xf4953db1813d69b274,29,44),(0x10f538a0fbf11e20108,29,45),(0xfa84ad13a7af8edff4,29,47),(0x4aeba231a958024f70,29,48),(0x2e608c96d7d7b5f9e90,29,51),(0xc5c2bc944187b98514,29,52),(0x235bd0645990ae7034,29,54),(0x98634d376b871b6890,31,34),(0x1341315557e5495ad28,31,51),(0x290a339ab6d415708b8,32,34),(0x300acc9f847cd1dcc20,32,36),(0x72085c0f7de75de60c,32,49),(0x11246d7919f09e42120,32,57),(0x145704f8971e53702f8,33,34),(0x3c52f98f61f3cb774,34,38),(0x845f3267a72a7364dd0,34,50),(0xb3d4ce2f6c74093168,34,54),(0x3a41e7e4281a804898,35,39),(0xb9727bc2cccbd08ee8,35,53),(0x6a3ab7289199ca6bab0,36,48),(0x1da2317c086bd52e444,36,49),(0x5a9bd8940448a6f4744,36,54),(0x25980f65c58af93fc1,38,43),(0x1f89e799cc1444f506,38,57),(0x1d024707746de20d8,39,45),(0x1f04f379edd3ebbb38,39,46),(0xae859e9e572c7c03e,39,48),(0x302fa980ce39a460b4,39,54),(0x187da1c2cc8f90d7f,42,43),(0x51054ac434534a32e,42,45),(0x26739eb9d83bd0e210e,43,46),(0x12a1ce3eee65e65ef2d,43,50),(0x1877dd671064202f805,43,53),(0x53e44f1f8a2722c4a84,45,45),(0x6692fe0ba0dd226d1c0,45,55),(0x148ba866de55ba96c6,46,55),(0x3d64a540d5b2f12caea,48,51),(0x3ee3937c375ded7469e,49,49),(0x52b8cb1865f6817f54,49,53),(0x35080c1fb65b771cc18,50,57),(0x27377aabbda45f53458,51,51),(0x18c95ee9f595a7d0c52,51,56),(0xcb6ccce8262c8ea40a,52,55),(0xa7a5bc32740701f88a,53,53),(0x19768477f5a359ef9f6,54,55),(0x34a10fb0f02e2393ee0,54,57),(0x21cac1288d92ca49d2a,56,57),(0x85bf2c53b5ae92a92c,57,57)]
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
theorem conclusion : AffineWireTree.Solves t4360 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4360

namespace W113Vega13.C00.N4362
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4362
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4362.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 3 → CachedRows.Data := ![⟨2,0x5c8aa,0x110101020001,[.raw 2 0x35ddffd 12 0x12f02013902380135012d08]⟩,⟨2,0x49fff,0x110101021001,[.raw 2 0x35ddf7d 14 0x138012f012d0601390138013506]⟩,⟨2,0x4d997,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4362.length) := [(41202,0,0),(80784,0,1),(80789,0,2),(80748,0,3),(82756,0,4),(80390,0,5),(80674,0,6),(81000,0,7),(80619,0,8),(80691,0,9),(80218,0,10),(81044,0,11),(80639,0,12),(0x16447e,0,44),(0x1a2983,0,56),(40485,1,1),(81394,1,2),(81173,1,3),(80681,1,4),(81059,1,5),(81194,1,6),(81227,1,7),(81196,1,8),(81030,1,9),(80946,1,10),(81300,1,11),(81152,1,12),(0x11e01e,1,44),(0x3efe95,1,55),(40773,2,2),(81380,2,3),(81014,2,4),(80891,2,5),(81342,2,6),(81513,2,7),(80769,2,8),(80861,2,9),(80542,2,10),(81929,2,11),(81161,2,12),(40614,3,3),(80780,3,4),(81034,3,5),(81230,3,6),(81309,3,7),(81063,3,8),(81035,3,9),(80863,3,10),(81450,3,11),(81167,3,12),(0x7b5595,3,34),(41409,4,4),(80386,4,5),(80774,4,6),(80887,4,7),(80375,4,8),(80343,4,9),(80087,4,10),(81238,4,11),(80633,4,12),(40641,5,5),(81030,5,6),(81057,5,7),(81525,5,8),(81508,5,9),(81536,5,10),(80681,5,11),(81169,5,12),(40610,6,6),(81332,6,7),(81095,6,8),(81082,6,9),(80887,6,10),(81437,6,11),(81169,6,12),(40615,7,7),(80736,7,8),(80720,7,9),(80771,7,10),(81692,7,11),(81170,7,12),(40572,8,8),(81236,8,9),(81800,8,10),(80623,8,11),(81160,8,12),(40601,9,9),(81752,9,10),(80583,9,11),(81178,9,12),(41038,10,10),(80062,10,11),(81160,10,12),(41183,11,11),(0xa4b43,11,12),(40588,12,12),(0xc2c4e,12,43),(0x4efe3e,12,50),(0x101efb,15,51),(18308,16,39),(0x47a4e,16,53),(87047,18,24),(0x64184,18,34),(17050,18,39),(95335,18,49),(0xf0019,18,53),(47647,18,56),(0x3ac8e,18,57),(0xf2bfc,18,58),(24544,19,25),(0x7cbd2,19,35),(48748,19,51),(0xa3e91,19,53),(0x6aba9,19,56),(0x12314f,19,57),(0x1b79a,20,58),(0x4f64e,22,36),(0x94345,22,43),(0x1b941,22,45),(0xccc1b,22,51),(0x27e45,22,53),(0x1ce69,24,43),(0x4e403,25,34),(0x85f09,25,51),(0xa3c4c,26,43),(0x91058,28,51),(0x604e3,28,53),(0x1a93c8,29,35),(0x287c5,29,47),(0x8025f,29,50),(0x15ac6d,29,51),(0xb0e32,29,53),(0x139eab,29,58),(69400,31,34),(0xe4646,31,53),(79005,32,51),(0x66979,33,53),(0x26d1ff,34,36),(0x280b82,34,45),(0x725a2f,34,50),(0x31664e,34,51),(0x24667a,34,58),(0x8fa66c,35,36),(0x4e133,35,43),(0xf410f,35,45),(0x38d760,35,51),(0x182dd2,35,53),(0x638d2,35,55),(0x1960bb,36,47),(0xfd757,36,48),(0x20007a,36,49),(0x231bb7,36,51),(0x548ac9,36,53),(0x15fa34,36,54),(0x24653d,36,56),(0x4b65df,36,57),(0x921236,36,58),(339,39,39),(53004,43,43),(79107,43,46),(6170,43,49),(0x23acdb,43,56),(0x1a1e60,43,57),(0x14d994,44,50),(0x28a4f,45,49),(0x207e6c,45,57),(0x1f4455,45,58),(0x6e2ec,46,58),(0x2c89c8,47,55),(92757,49,51),(0x1a8a27,50,58),(0x19dc87,51,58),(0xc3c66,55,56),(0x94516,56,56),(0x68c13,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1272,![39,0,0,2,-2,24,8,-38,-40,-40,21,-4,0]),(876,![12,6,24,10,20,-16,9,18,-18,-18,-36,40,0]),(1499,![19,-40,22,-9,-8,-6,-3,-5,22,-9,-11,-10,0])]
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
theorem conclusion : AffineWireTree.Solves t4362 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4362

namespace W113Vega13.C00.N4364
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4364
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4364.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x7a2e9,0x110101020001,[.raw 2 0x35ddffd 10 0x12f02013b0139013706]⟩,⟨2,0x29f41,0x110101021001,[.raw 2 0x35ddf7d 10 0x12f0203040139020c04]⟩,⟨2,39714,0x110102001110,[.raw 2 0x35dff57 28 0x12d020a3b053605355a334b3205300226142340190818021101a017]⟩,⟨2,0x2100b,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013802]⟩,⟨2,0x254ea,0x110101001210,[.raw 2 0x35ddf77 10 0x12d02013a0138013606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4364.length) := [(39944,0,0),(77868,0,1),(78635,0,2),(78126,0,3),(79684,0,4),(78138,0,5),(78261,0,6),(78292,0,7),(78321,0,8),(78135,0,9),(78063,0,10),(78316,0,11),(78293,0,12),(0x61cfe,0,51),(0x48f74,0,53),(0x306452,0,56),(39898,1,1),(78099,1,2),(79068,1,3),(78520,1,4),(78750,1,5),(78787,1,6),(78886,1,7),(78119,1,8),(78721,1,9),(78897,1,10),(78968,1,11),(78569,1,12),(0x84ab6,1,46),(0x8c0f6e,1,58),(39617,2,2),(78591,2,3),(78443,2,4),(78444,2,5),(78663,2,6),(78655,2,7),(78801,2,8),(78411,2,9),(78130,2,10),(78915,2,11),(78730,2,12),(39410,3,3),(78312,3,4),(78677,3,5),(78724,3,6),(78820,3,7),(78456,3,8),(78678,3,9),(78665,3,10),(78898,3,11),(78625,3,12),(39892,4,4),(78150,4,5),(78333,4,6),(78484,4,7),(78037,4,8),(78155,4,9),(78073,4,10),(78568,4,11),(78211,4,12),(39399,5,5),(78646,5,6),(78582,5,7),(78738,5,8),(78810,5,9),(78902,5,10),(78473,5,11),(78673,5,12),(39376,6,6),(78737,6,7),(78586,6,8),(78628,6,9),(78607,6,10),(78864,6,11),(78682,6,12),(39414,7,7),(78460,7,8),(78592,7,9),(78479,7,10),(78978,7,11),(78651,7,12),(39533,8,8),(78768,8,9),(78770,8,10),(78329,8,11),(78741,8,12),(39417,9,9),(78916,9,10),(78431,9,11),(78687,9,12),(0x133187,9,43),(39633,10,10),(78231,10,11),(78630,10,12),(39676,11,11),(78681,11,12),(0x2f700,11,34),(0x94629,11,55),(39351,12,12),(0x2d14e2,12,50),(56164,13,59),(0xc63d0,15,51),(13945,16,39),(0x26871,16,53),(41115,17,45),(26086,18,25),(0x5d426,18,35),(21215,18,39),(80580,18,49),(0xb67be,18,53),(0x40a32,18,57),(0xc64b5,18,59),(8841,19,48),(0x1382b5,19,57),(0x4a936,19,59),(58211,20,53),(0xd5354,21,51),(0x54da2,21,53),(0xeff39,22,43),(0x40549,22,51),(20414,22,53),(0x2c8b3,24,43),(0xbf90f,25,34),(0x34e02,25,51),(0x29dee,26,43),(0x4db89,28,51),(39194,28,53),(0x18e642,29,35),(0x60589,29,36),(0x9229c,29,45),(0x631be,29,47),(0x6cca1,29,50),(0x153a5c,29,51),(0xd69ec,29,59),(0x54b65,30,45),(0x24bc3,31,53),(0x92422,31,59),(0x289bb,32,53),(0x7a8fd,33,53),(0x6c4a9,34,35),(0x1eac5e,34,36),(0x35f096,34,45),(0xca472,34,47),(0x6665d6,34,50),(0x5d16c1,34,51),(0x644ee,34,55),(0x3925f4,34,59),(0x9a0950,35,36),(0x240150,35,44),(0x12b695,35,55),(0x3c21e,35,59),(0x3221c,36,45),(0x11fe78,36,47),(0x19dcc9,36,48),(0x1bf578,36,49),(0x19230b,36,51),(0x14ac30,36,53),(0x1b0cc3,36,54),(0x40ae3e,36,57),(0x5063b0,36,59),(249,39,39),(3293,40,51),(1006,42,59),(0x929e7,43,43),(91334,43,55),(0x1cc9cc,43,56),(0x161b6a,43,57),(0x1e5cc9,45,47),(0x4534c,45,48),(0x103628,45,57),(0x14d018,47,55),(0x121c25,50,51),(52334,50,55),(0x5fae5,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1e915,![4,0,0,0,0,2,1,-4,-4,-4,2,0,0]),(1246,![11,5,24,9,20,-16,9,17,-18,-18,-35,40,0]),(248,![16,-40,22,-13,-5,-4,-4,-8,18,-4,-12,-8,4])]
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
theorem conclusion : AffineWireTree.Solves t4364 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4364

namespace W113Vega13.C00.N4366
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4366
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4366.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x11749353ea83f26d9e,0x110101020001,[.raw 2 0x35ddffd 12 0x12f0201390138012d020c08]⟩,⟨2,0xa577cb203dcbd338,0x110101021001,[.raw 2 0x35ddf7d 12 0x138012f012d060139020c04]⟩,⟨2,0xd216e17fe9d20a094,0x120101010001,[.raw 2 0x37dddfd 8 0x12f02013c020904]⟩,⟨2,0xbf0b4c14588d9bf84,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013802]⟩,⟨2,0x83a8c9b06e5451006,0x110101000112,[.raw 2 0x35ddfd7 15 0x13b01370135022f012d020b013802]⟩,⟨2,0x18b0192c25423e8bc,0x110101001210,[.raw 2 0x35ddf77 10 0x12d02013a0138013606]⟩,⟨2,0x2dff9a929788bd62a,0x110102001110,[.raw 2 0x35dff57 25 0x12d02053c05342d3323320531052b01261e1902180a0c4b15]⟩,⟨2,0x4d7a296b94e2c8e,0x110101020110,[.raw 2 0x35ddfd7 29 0xa3c143919360f3505310f2d0a2b14240621061d0219060d3c19013802]⟩,⟨2,0x1d6878bfd2d3a7c66,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xb6ee49c6176427490,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3df2268533cecb0d0,0x1021010101110,[.raw 2 0x1f77757 8 0x13c020904012f02]⟩,⟨2,0x1b46c0d3d0cf8c67a,0x1001010121001,[.raw 2 0x1f7777d 29 0x138020a3c143919360f3505310f2d0a2b14240621061d0219060d3c19]⟩,⟨2,0x2b47d85a9aa4242ba,0x1001010111002,[.raw 2 0x1f7757f 15 0x13802013b01370135022f012d020b]⟩,⟨2,0x1996c655c9310cf62,0x110100201110,[.raw 2 0x35dff57 27 0x12d022204053c05342d3323320531052b01261e1902180a0c4b15]⟩,⟨2,0xfd047867b075e622,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x44388dcce3fbb8316,0x110010200111,[.raw 2 0x35f7fd5 16 0x13c013b012f020b0801380131012d06]⟩,⟨2,0x2b879ad4663eee9fe,0x101101210001,[.raw 2 0x375ddfd 40 0x4a63b4b3603db3301c83101c82f08812b162a03286e2002ca1d01dc196e1702ca120eba1b013c02]⟩,⟨2,0x3d906cc4932da4ca,0x110010201110,[.raw 2 0x35f7f57 36 0x13c012c012b06053b0535463301823201a531012a0a240c1f1a1d1a190e160e1201e619]⟩,⟨2,0x6e4bee2a33655c4a0,0x1020010101110,[.raw 2 0x1ff7757 17 0x13c021e3319320531052e0126161d3c0d]⟩,⟨2,0x245fa8a56bfd55060,0x1010010201110,[.raw 2 0x1df7f57 40 0x13c0204a63b4b3603db3301c83101c82f08812b162a03286e2002ca1d01dc196e1702ca120eba1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4366.length) := [(0x429b1217fe0993878,3,13),(0x233b1633c1f37a00e,3,38),(0xa46f305f6ddec3dc,3,40),(0x37d9dac4b6b93c5160,11,14),(0x76993ecfc15790c518,11,26),(0x1831abf9ca113373c0,12,26),(0x71946d4a9649ee55c,13,18),(0x122b312f8f7044cc4,13,25),(0x63d9794caff18b18bc,13,36),(0x19b27c652d60a93a36,13,44),(0xe7ef3b0766ac32fc4,14,29),(0x6a0bc022dc831206c,14,44),(0x186ce7141be1462c74,14,53),(0x4d3c02be1fcc81b4c,14,55),(0x11f3def9f7befc514,15,43),(0x21744caf9ab04e313a,16,54),(0xd55fa3637ceb112e8,16,60),(0x51dcd3bc4447a0966,17,43),(0x974652e202308b598,17,51),(0x5b3d29e52dffbae3a,17,56),(0xb046a6549344ee3e4,18,43),(0x2dec82224a0d17c44,18,52),(0x1259b593ed6ea9061c,18,56),(0x30a162695e4610f080,18,60),(0x1584be7b29e294e08,19,24),(0x660061786f95435d0,19,25),(0x1f889a128b2dcc13a4,19,43),(0xc10a4c01fb3854608,19,57),(0x2092b8e2cb785ce846,20,51),(0x1ac47994cc03ba5132,22,51),(0x146f0d3d4cb9162af0,22,53),(0x19eed5cbd752511368,22,60),(0x3a8d0271278a5db0c,24,29),(0x2d68f26ee0fc00a30,24,39),(0x5221dcdea1967c03a,24,43),(0x1721b3eeeffa5dc04e,24,59),(0x1c34fc2a087a49f34,25,29),(0xeb458e5e7d754197c,25,44),(0x1e8781d980af5571f8,26,53),(0x10895fe4cfca98ce5c,27,43),(0x17f6efc34d7723a3b2,28,43),(0x27a6868319920099c4,28,51),(0x62c60412b8d5b108,29,51),(0xeb0c6b95f80040b4,29,53),(0x2cbf2b8d7bd0017494,29,54),(0x2645e26e123aeb19d8,32,36),(0x25de66b08909a75be0,32,45),(0xeff134b5e9a204c4c,33,45),(0xd98555ee1d01a10b0,33,51),(0x12403adf2d0c9f81d4,33,53),(0x7744d0a7e9b531948e,34,50),(0x61941efaea7685deda,34,60),(0xbf455bfe760229392,36,38),(0x597749e7d42e836364,36,49),(0x4de312c12dd66c1da4,36,54),(0x838f95e2f17ecf7f46,36,60),(0x1219fd9d79debe90c,38,43),(0x127ea05bc2e50c75c,38,51),(0x5b555e411ecb3bc2a,38,56),(0x3ad311b7276b1da27,39,45),(0x1cca2050b35d61ca7,39,49),(0x6745ed6b6c5e9b3fe,39,53),(0xcb3b3d1f01b94588,39,59),(0x4ef53ed9c599f8b15,41,45),(0x284c1484928967926,41,51),(0x1a39aaca118a5ffc1,42,43),(0x1bea97031a2af001c,42,45),(0x1f03e8b9296888a94,42,51),(0x64d0db150429389fc,46,46),(0x43305e825182499c0b,49,49),(0x15f090883ae93628a9,57,59),(0x615b44fe520222c758,59,60)]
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
theorem conclusion : AffineWireTree.Solves t4366 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4366

namespace W113Vega13.C00.N4367
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4367
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4367.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x38230a1b84a54b15a8,0x110101020001,[.raw 2 0x35ddffd 12 0x12f0201390138012d020c08]⟩,⟨2,0x2327c8cbb7c6f2d1da,0x110101010002,[.raw 2 0x35dddff 6 0x12f02013702]⟩,⟨2,0x1b1ede28dd4b28b53a,0x110101011002,[.raw 2 0x35ddd7f 10 0x138012f012d06013a02]⟩,⟨2,0x2229f4b00343e1d484,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1a8c0e16d57fd72432,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x24959efff6c1f48e4a,0x110101001210,[.raw 2 0x35ddf77 10 0x12d02013a0138013606]⟩,⟨2,0xf813702d73827f01a,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b0205330531052f052d0419041602100a0f]⟩,⟨2,0x1ed06a2ee082d192fc,0x110101000112,[.raw 2 0x35ddfd7 15 0x13b01370135022f012d020b013802]⟩,⟨2,0xf6025b111702d9f48,0x110101020110,[.raw 2 0x35ddfd7 8 0x136020104013802]⟩,⟨2,0x1c23cd548c73f9378,0x110121000110,[.raw 2 0x35ddfd7 17 0x13901350133012d02240207020d013802]⟩,⟨2,0x1c784ceeea6138cf0,0x110101020100,[.raw 2 0x35ddfdf 8 0x136020138020104]⟩,⟨2,0x1527910aeead3377cc,0x101201010011,[.raw 2 0x377ddf5 10 0x13c0201040130020c04]⟩,⟨2,0xeb4c902c4bb814368,0x110101010200,[.raw 2 0x35dddff 6 0x13602013702]⟩,⟨2,0x2026406c3ee9f84ac4,0x110100201110,[.raw 2 0x35dff57 27 0x12d0222040a3437332832053101260a24142324190618140c5f15]⟩,⟨2,0x62a58460841905bc4,0x1001010211001,[.raw 2 0x1f77d7d 25 0x138020f3b14350a310a2f0a2d142314220220061e021d2315]⟩,⟨2,0x1a1d4370f5bb4aa90,0x1010121110,[.raw 2 0x3f77757 12 0x1390138012d06012f020c04]⟩,⟨2,0x63eea3aa1fb7597c2,0x1010110201,[.raw 2 0x3f775fd 12 0x13b0138013606012d020c04]⟩,⟨2,0xc537a8690a6584ee,0x1110101010200,[.raw 2 0x15dddff 12 0x136020c04013b0138012d06]⟩,⟨2,0x828b64b9e2586fd82,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x2f253140ef709aa7a2,0x10210101100,[.raw 2 0x3df775f 10 0x13002013c020c020106]⟩,⟨2,0x18a395082f2daf6df8,0x1010210101100,[.raw 2 0x1df775f 10 0x130020c04013c020104]⟩,⟨2,0x77fc73a07f259d0be,0x1010101112,[.raw 2 0x3f77757 12 0x13b0138012d06012f020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4367.length) := [(0x8f21e15c047c8463f8,11,26),(0x80809bdf9c375d0ac,13,44),(0x2836f88840a0e7d090,13,45),(0x923f9d1a2d696787a,13,51),(0x3d3a24760195c28546,13,55),(0x5714f9e9d1b03365e0,13,60),(0x359eff49ec802dfa74,14,22),(0xa861923ea1a343cd8,15,16),(0x50bd593766aa508124,15,36),(0x429c55d76ba82a41b0,16,35),(0x8f541a81392ca2152c,16,52),(0x759f39a65597fa98b2,16,54),(0x52cab58389cc0867c,17,43),(0x513a62334a9d4202c,18,26),(0x3e3f67f8d590d19b4e,18,43),(0x6669012610a5b64a7a,19,43),(0x7cf094f315ed97bbb8,20,51),(0x2dffd8698f48e5c3f0,20,53),(0xec8ee5ab6a1b90b40,22,43),(0x69d32d078df2713ae4,22,45),(0x463edc7b84536aabee,22,53),(0x1f6ed0b7c1652d07d4,22,55),(0xca3da93657e4172cc0,22,60),(0x2a329778978456b8f4,23,49),(0x14460f75c47161b8e4,23,51),(0x4acb1c02975eba9bc,24,39),(0x817ae8777e54ed5042,24,51),(0x1fa9a7aa053dd49f80,25,25),(0x1d7414a1a8a0198832,25,57),(0xc0d2619d3c70f0c94c,26,34),(0x3e49c23a1ff412e04,26,39),(0xebd94a7c2825f78e68,26,43),(0xdd55c254825947e8e,26,55),(0x1a94e6eb247716ab1c,26,56),(0x3e71d81d3bb6cb15a,27,51),(0x1e18c73b381734b18c,28,45),(0x6b7c2f92ad5ba57488,29,45),(0x5b0acbcb6641c0ee24,29,51),(0xb6b0d756a14d45278c,29,60),(0x946018b921559d046c,31,35),(0x89061880534618a404,31,51),(0xd2c204d8151aafe118,32,36),(0x105d8fa7fae67d8b64c,32,60),(0xb167ff7b8d69b64dac,33,45),(0xa2fb3ab9930db344c,33,53),(0x12d3e83b513ceff906,35,39),(0x6d02295e7a558b6ed0,35,55),(0x70277c00b22c82dd70,35,59),(0x33990bcc2552704a4c,36,38),(0x17b4b47d6ed50b1bf8,38,45),(0x77232d048e90493df,38,51),(0x11115b7fa2b6dacd82,38,56),(0xe2633347fa1f6062d,39,43),(0xc1aa427df7a30780f,39,45),(0x563c74e33a05ec1a3,39,52),(0x3c182eed61521a7dc,39,53),(0x6ae3f6358c9a7b2d9,39,54),(0x50d405a77baff5c29,39,57),(0x212955287863a7bb2,40,51),(0x13802be015478db93e,40,56),(0x190b06ebf21b2f3c7c,41,45),(0x49e4ecc6d0042b83c,41,51),(0x1e6d8c12abf55059d,42,43),(0xbed6c9acb3406fca3,42,53),(0x40c023ccf50cbb305d,43,58),(0x137caf764597c46b69b,48,48),(0xe284653801f982b04f,49,49),(0x196011d6669b6187c8e,54,60),(0x98eaf788d993616c66,57,59),(0x469cbcd24e443f4aa3,57,60)]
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
theorem conclusion : AffineWireTree.Solves t4367 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4367

namespace W113Vega13.C00.N4368
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4368.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x8f451bf127d455bb8d6a,0x110201010001,[.raw 2 0x35fddfd 21 0x12f020a360535052d052b021b0219041802140f11]⟩,⟨2,0x7e81409efdf09b2a890f6,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b021e361e350533192c01280a0e0c0d550f]⟩,⟨2,0x1f30aadcc976437ea75e8,0x100100211100,[.raw 2 0x37dfd5f 33 0x12b021e361e3519330f31143001a52f0a2d06271423021d50194616280a01d71b]⟩,⟨2,0x529a887c25c362bbd59f0,0x110101010002,[.raw 2 0x35dddff 8 0x12f020136020204]⟩,⟨2,0x49690c181cc90155af79a,0x110102001110,[.raw 2 0x35dff57 25 0x12d020a3437332832053101260a24142324190618140c5f15]⟩,⟨2,0x25c753a8869d6dee62e3a,0x1001210101110,[.raw 2 0x1f77757 21 0xa360535052d052b021b0219041802140f11012f02]⟩,⟨2,0x11a959dcdb7393d4a0b6a,0x1001010102011,[.raw 2 0x1f777f5 6 0x13602013402]⟩,⟨2,0x230a46914bd66f7b6f452,0x1001012110001,[.raw 2 0x1f775fd 25 0xa3437332832053101260a24142324190618140c5f15012d02]⟩,⟨2,0x7db08dee356bc8d52938,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x500ca5bfe3f109aa5da2,0x1211011000011,[.raw 2 0x1d75ff5 19 0x1e361e350533192c01280a0e0c0d550f012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4368.length) := [(0x39c2d1332724e98097a70,13,13),(0x50eecb4ac7b81f1759b8,13,18),(0xdfb64392d3516e106a30,13,19),(0x2ded3b93003a267d06618,13,24),(0x6e49bd8ad319e9a972bc,13,25),(0x3f31372f9d21595b552b8,13,31),(0xa7493dba41b6398a3d62c,13,54),(0x1d974423009173673e4d0,14,14),(0x7edd4cc47a3dbcedd62c,14,29),(0x58b4e82c152d65a9e022,14,39),(0x2f8a2b3bf811408ff498a,14,53),(0x3021f4b7ea870e01757ae,14,54),(0x1a270a9f3c57c6a1179e4,15,50),(0x8096e0a7c4a36a8ff238,15,54),(0x2b8983c3477b6974a8fc4,16,24),(0xc6c1eef9e4b7f3953f74,16,26),(0x2ce1577c1140146ed1f28,17,43),(0x48ea9b4f1535aacfaad2e,18,46),(0x93a63da12297e0fd736c0,18,52),(0xdf079611e23ae068e408,19,24),(0xe1051d1ede3e458015b8,19,35),(0x64dddd9f22615d9339ec,20,45),(0x5d382e4e43873fc8c57a8,20,51),(0x1d46006c503267740a7fc,20,53),(0x6f11fed3de0f3d0a72e60,21,48),(0x2248e210da2e9a5c529c4,21,49),(0x733ceb6a6bae7bd4fc92a,21,54),(0x3b0fff8e36c33c24921ac,22,45),(0x23480700aedb706429bea,22,50),(0x2b6e1bb085912e03b24e6,22,53),(0x139c14cc73a7902d3b722,22,54),(0x30bfd8efffeb0c4d47696,23,48),(0x3e0029da9036ad554c5c,24,29),(0x75f6e67ad45c1a919f04,24,39),(0x5a5d9d4610849f378f32,24,40),(0x6092c4d7ea491ec16da2,24,41),(0xbe979722c0eb59dbe14,24,42),(0x4c108043fb726492fb1f0,24,51),(0xc13b4c1bb5c083e4f800,25,29),(0xc31381e0c05f6db96704,25,35),(0x457bd6b17b1fa30b8f58,25,41),(0x79aa743f1520b71cf23c4,25,49),(0x17ee20fb7eef322b7150,25,51),(0x3a5ea71c8c3d5df0870c,26,39),(0x9e6636541952b793006e0,26,43),(0x60a1011f2b422b2bbf96,26,51),(0x1055ea956e45ecdcc3682a,26,54),(0x13ae2932c8ad6461cbfe4,27,51),(0x29da8a8edcb8a8c461b46,27,53),(0xec3f4cf4117c61321124,28,48),(0x353354b40bca11124f3c,29,29),(0x1a2f478bed8ee3bca058,29,39),(0x673ef931f40336844b0e,29,49),(0xa03c8a0ca3589d5cc562,29,51),(0x2a9b5f496c1bef41f705e,30,43),(0x6ab501a49d4b819ec9e9a,31,46),(0x2c7ad87c2864e321c055c,31,51),(0xaa3b2232acd83944458e8,32,43),(0xa40460083789436d016e4,32,48),(0x40279346e5f2f04330fa4,32,49),(0xa1017da956b8598a7fa,32,50),(0x1554584e4c2979d53410a,32,54),(0x47a319fc52b1f7045ab62,33,51),(0x9b9ef74add250c2056a6c,33,53),(0x333a18a715e46c260794,35,42),(0x3df9313f2157bee3abb4,36,38),(0x1952c7ecb27d7aeacbfb,38,43),(0x2111fcbebc9237f1b3e,38,45),(0xcb9f16a724836fc2dbb7,38,53),(0x24f51eb64060b63f20014,38,54),(0x11841f17c6d3e7d09208,39,45),(0x57f23a8848d0e4e0208a,39,46),(0x25d148d278fe32769bcd,39,48),(0x12f852242fc48a06a4456,39,52),(0x30f9108904f4cbe7de1,39,53),(0x185a3b4d5a051bd48fee5,40,47),(0xf374e6c215715be87549,41,43),(0xe306285b2a2104894790,41,49),(0x26f7da449c024a07d8db,41,51),(0x175784d57a701300b47a,42,48),(0x2a6dc511e6dc28089da4b,50,50)]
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
theorem conclusion : AffineWireTree.Solves t4368 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4368

namespace W113Vega13.C00.N4371
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4371
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4371.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xa0f3cb97b302e1856cf04,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x21e465ac5494c105329d26,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b02053705360533052c02190210040e020d1411]⟩,⟨2,0xbb0ea870f555c91d55e6c,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b02143605330a30052c1e23061d0e19081508140210020d3217]⟩,⟨2,0x12799ef705325e3158cd56,0x1001010112001,[.raw 2 0x1f775fd 8 0x135020c04012d02]⟩,⟨2,0x3b24ab3ef9d25daa65758,0x1001012110001,[.raw 2 0x1f775fd 32 0xf3619346433463214310530052b012628234a191018060f060e01b91b012d02]⟩,⟨2,0x18198cb769e186a5a4e0b2,0x110102001110,[.raw 2 0x35dff57 32 0x12d020f3619346433463214310530052b012628234a191018060f060e01b91b]⟩,⟨2,0x69b89247b547b15fceed2,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020135020c04]⟩,⟨2,0x718316cd26e8d45a7a57e,0x10110201100,[.raw 2 0x3dd7f5f 19 0x13002053705360a2b0a23021d0419040e0a0f]⟩,⟨2,0xb342fbb00b47b8c47bda,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x20b3b9e665a65aaf527e4,0x1101001210011,[.raw 2 0x177ddf5 19 0x53705360a2b0a23021d0419040e0a0f013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4371.length) := [(0x79149bb9eef431646656,2,42),(0x7da6fea437ecd93de87cc,13,13),(0xc65d51d99ae3be2921556,13,51),(0x1d19960a3077ff57dd3788,13,53),(0x1b3e02dedccbc281ae3c98,13,54),(0x137124161b173bbfdbff38,14,14),(0x826eca506370097c6740c,14,27),(0xeb9bb0c684516304a6a80,14,31),(0x67c81b2017fb8daaeafae,14,45),(0x7dce9d03541b5edfe674a,14,54),(0x29ecca0b753a90171cd11a,14,55),(0x331b0ce22415d055a56e4,15,43),(0x242efbdea38eeed014e2b2,15,55),(0x71452dc0b329d1c6bc374,16,24),(0xd5521054f77ee822bed1c,16,26),(0x348f21a194e4d4a04d179e,16,52),(0x1c4bfd0197c5f252afa196,17,43),(0x721a6ec4a48aa0f03b1bc,18,24),(0x195e91de13253527e976d2,18,46),(0x173156dd188620b59ca40,18,50),(0xffd877069ca15c75a0da,21,45),(0x24bbc592827b629fb2aeca,21,48),(0x17c885d2c8a9866b150f1c,21,55),(0x13f6392aa97009f4edb8c8,22,24),(0x192ba1b6a4b00db9a4486e,22,46),(0x709c91735ca0340bdf6ee,22,48),(0x4a4c63bf3c9bf10b42124,22,50),(0x1dd9233a36d7ecd0dcf44,23,51),(0x2470b41b47c6815349e390,24,34),(0x33c0fc93736f0e943ecde,24,42),(0x420e1966b71d59285c7bc,24,43),(0x650e94e36bccb62252a92,24,46),(0x58acf008182412f72a790e,24,51),(0x3fb32ff39bddca459fee72,24,53),(0x43efc8a3e3e6aeeee902b6,24,54),(0x2b73061f1a29dc2e15be7e,24,55),(0x269a9b937edd2132a1643c,25,34),(0x11f5f477cfdbe1942121b4,25,35),(0x299592aed95538d4acd08c,25,49),(0x2145cec03679f0d75b71e2,25,55),(0x740b3eaf9ba7d3652c3bc,26,29),(0x20e0aec505508d411d2150,26,34),(0x13fd08d6ef9bdf755b969c,26,43),(0x173dd6964d4cc35bb3f90a,26,51),(0x1d8019b953be07f82c70f4,26,54),(0x2d9b2caa4153cb830d182a,26,55),(0x3545026e6da6fb904019c,27,51),(0x83766e7ed25eb316d863a,28,47),(0x7f621363d1e9a35028148,29,29),(0x352f6aa80c57a1284566,29,49),(0x90022aa7d266b6620a5ee,29,52),(0x1c58328b5a4aeb39da09de,29,53),(0x15c99da31b79f230758776,30,43),(0x1c32c703914e1be2e1c750,31,51),(0x5a40a8fd9ac56552a6e60,32,36),(0x1dde3a8cf845ce91e733ce,32,45),(0x27214314a69d9c89271104,32,48),(0x1f126c509266b861468ed4,32,55),(0x45a87e88a4a423abffe30,33,51),(0xe9e58abdc56889291eb06,33,54),(0xd0449c4a2c756ca69866,35,41),(0x11d7d132c253abe2891de,36,38),(0xe25bb72953a90fc9963d,38,55),(0x1f9619c8fe45b58478d96,39,45),(0x4d9299a06b8dd71cb245,39,50),(0x24a91022bdf4aa80f310f,39,52),(0x636f66f13a5c9d80848e3,40,47),(0x23a2ad9129c459e4f733d,41,49),(0x14b865ff8fb62d20fc32b,42,43),(0x419a48a58ea2572e3473,42,45),(0x2a69f6de1aa14b593b44d,42,50),(0x3c9bf72c29f5355f68d134,43,43),(0x13ed8e91bf3dc7313e4a1,46,46),(0x1522107705a2f6bda771e4,46,54),(0x286040fa830036b9ae858,47,53),(0x1396724c13694fff59a018,48,48),(0x1497bd42e35de62aa64124,49,49),(0x651f744f1db1ede5bf389,50,55),(0x211a6b062bc820686ba67e,52,54),(0x70e467f190cc777a6eb7e0,52,55),(0x2550df6eb25c85f46e1bb,53,53),(0x33898111064d12c138169,54,54)]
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
theorem conclusion : AffineWireTree.Solves t4371 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4371

namespace W113Vega13.C00.N4374
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4374
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4374.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x960f2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,61017,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,91806,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020135020c04]⟩,⟨2,0x37401,0x110102001110,[.raw 2 0x35dff57 28 0x12d020a3705360535373337320a3102260a2330190418020d018217]⟩,⟨2,6230,0x110100201100,[.raw 2 0x35dff5f 24 0x139022204012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4374.length) := [(8179,0,0),(14794,0,1),(15141,0,2),(15760,0,3),(16131,0,4),(15243,0,5),(15443,0,6),(16740,0,7),(15694,0,8),(15667,0,9),(17060,0,10),(15732,0,11),(15774,0,12),(8626,1,1),(16041,1,2),(16112,1,3),(16140,1,4),(16621,1,5),(16492,1,6),(14764,1,7),(15756,1,8),(15754,1,9),(14840,1,10),(16083,1,11),(15928,1,12),(0x9dc83,1,14),(0x15cd89,1,20),(0x302c4,1,29),(0x4359e1,1,47),(0xbe903,1,49),(0x20498f,1,51),(0x53e34,1,54),(0x27b471,1,55),(7702,2,2),(16099,2,3),(16232,2,4),(16092,2,5),(16032,2,6),(15888,2,7),(15640,2,8),(15662,2,9),(16118,2,10),(15893,2,11),(15992,2,12),(0x8f2c2,2,20),(7889,3,3),(15611,3,4),(15981,3,5),(15939,3,6),(15593,3,7),(15936,3,8),(15956,3,9),(15400,3,10),(15912,3,11),(15869,3,12),(7738,4,4),(15816,4,5),(15932,4,6),(15415,4,7),(16055,4,8),(16017,4,9),(15233,4,10),(16032,4,11),(15711,4,12),(0x2336c5,4,20),(0x319311,4,56),(8143,5,5),(16189,5,6),(15241,5,7),(15874,5,8),(15855,5,9),(15186,5,10),(16010,5,11),(15887,5,12),(8045,6,6),(15300,6,7),(15835,6,8),(15847,6,9),(15221,6,10),(15948,6,11),(15874,6,12),(0x261310,6,36),(8328,7,7),(15958,7,8),(15964,7,9),(16489,7,10),(15592,7,11),(15782,7,12),(7862,8,8),(15750,8,9),(16068,8,10),(15745,8,11),(15876,8,12),(7884,9,9),(16095,9,10),(15778,9,11),(15870,9,12),(8010,10,10),(15677,10,11),(15747,10,12),(0x19826,10,29),(59265,10,56),(7843,11,11),(15810,11,12),(7924,12,12),(0x25bba8,12,54),(0x2460f,13,29),(7691,14,20),(0x19ccd,16,24),(0x5feab,16,46),(17540,17,36),(31291,20,24),(57078,20,25),(0x79953,20,26),(0x45fdc,20,43),(0x5244a,20,45),(0x5e5d6,20,55),(0x36baa,21,36),(54666,22,29),(0x12ea60,22,57),(0x83794,24,34),(18819,24,39),(0x13e619,24,44),(0x307c8,24,49),(59935,24,51),(0xe9be2,24,54),(36212,25,29),(0x1df921,25,34),(0xac36f,25,36),(0x7c87d,25,48),(33476,25,56),(0x18c82a,26,34),(0x795e0,26,56),(0x3d194,27,57),(363,28,29),(0x48c7d,29,35),(5796,29,39),(8529,29,41),(0x2c76a,29,44),(50276,29,49),(0x483ed,29,53),(0x89677,29,54),(0x6b167,31,57),(0x1d5c5a,33,34),(0x45d79,33,56),(0x3f35d3,34,43),(0xf7a79,34,46),(0x5d3f21,34,48),(0x553e3,34,49),(0x246b58,34,50),(0x9f090,34,53),(0x4249d6,34,57),(0x74cf5,35,36),(52510,36,39),(0xcd1e5,36,53),(59569,39,46),(8606,42,45),(56165,42,57),(0x6596b,43,48),(0x17b035,43,49),(0x2f51b,43,53),(0x19d235,45,57),(0xdecc1,46,49),(0x81bad,46,51),(0x22f99a,48,49),(49301,48,53),(0x36cfb,48,56),(0x1b5816,48,57),(0x1440ea,49,49),(0x5a1a8,49,53),(0x79d74,50,56),(0x2c3252,52,56),(0x6a614,53,56),(0x13a205,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(647,![30,0,30,-20,-40,-10,-10,-5,19,19,-40,15,0]),(710,![37,3,40,-10,-20,-2,-2,-21,8,8,-23,-23,-14]),(2931,![30,-40,-6,-8,-8,-22,-19,31,2,2,28,-7,-2])]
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
theorem conclusion : AffineWireTree.Solves t4374 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4374

namespace W113Vega13.C00.N4376
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4376
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4376.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x135d1f5602c43f32fa,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xdc0b4fd33f2adcb26,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4164844160df5e7b2,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b02053a0f360a3305301423061d0e1902160815061404102d17]⟩,⟨2,0x1da614f655f73f680,0x110102001110,[.raw 2 0x35dff57 28 0x12d020a3705360535373337320a3102260a2330190418020d018217]⟩,⟨2,0x4251463f77402b1f8,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020135020c04]⟩,⟨2,0x14ae4600d6b7ecfb8e,0x110101021000,[.raw 2 0x35ddf7f 8 0x13a020139020204]⟩,⟨2,0x94fc18988cb86971c,0x110101001120,[.raw 2 0x35ddf5f 6 0x12d02013902]⟩,⟨2,0x3437a3f761d8f6d9c,0x1001010112001,[.raw 2 0x1f775fd 8 0x135020c04012d02]⟩,⟨2,0xb15d9268fb052552,0x1001010110021,[.raw 2 0x1f775fd 6 0x13902012d02]⟩,⟨2,0x46810655294aa75d0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x4677c3f6740379c6c,0x110010201111,[.raw 2 0x35f7f55 27 0x5380a370535052c052b0a230a2202210416041014011417013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4376.length) := [(0x6055a6afde97e808,1,38),(0x4abebcdb626bc43f0,1,39),(0x60d59ed567b133d42,2,39),(0x761b712e9d726ca5f2,2,56),(0x435b70898ccb75d0,13,16),(0xa04a670af7a3b7870,13,29),(0x22409e3029e81ae9e,13,44),(0x961d62da21e21a1e0,13,54),(0xc07ed763aa87b017e,13,57),(0x20b12c755c82f1cc8,14,14),(0x61d439521af806cc8,14,20),(0x640ba1ba7bdeb32d8,14,29),(0x8511cee5b23a43d86,14,51),(0x83823751ca60a9ff6,14,56),(0x106de12971040c45c4,15,54),(0xc135b44b065f0b76e,15,56),(0x921371081d7c586b6,16,24),(0x17d8956e3fb84f8fd0,16,26),(0x1fb8a913602cc357a0,16,58),(0x7fe30c0c8da539428,17,20),(0xb2cbd92c2771cf75c,17,34),(0x68a8e6d411de1d2ce,19,24),(0x171250cc68489aad84,19,43),(0x2e273d8d27b3b6d14,20,22),(0x1494d3c5dfca51ee,20,38),(0x1805b9c02b1962a1a2,20,46),(0x41e48d804d1128d88,20,54),(0xb2b84898aff64d31c,20,55),(0x1951a8209f331cd742,20,58),(0x1b638207aa3712ced0,21,36),(0x4c48c17fd40afe9e8,21,54),(0xdfd0d8a6f4ad4f902,21,56),(0x9415b4e9b35d81462,22,24),(0xbc3f47b9739ed3b30,22,54),(0x1a87985b25ce380b6,24,26),(0x9f44ea4eebc92e17,24,39),(0x1902dd76f2f108e46,24,42),(0x83c5ddecedac48d1,24,43),(0x31c11420916f12233e,24,44),(0x295015c76986727059,24,53),(0x16b2fdb648244bcad7,24,56),(0x52415490cd732529c,25,29),(0x42c23f8a93417c3410,25,36),(0x1496f787d70b7082a0,26,43),(0x373aa4ff36ee1dea8,26,51),(0x298fd21b84a2bba9e,26,54),(0x1aa1bb8fecb1dcb680,29,31),(0xf12f7a162ba9831c2,29,44),(0x169b1840c8086256bc,29,45),(0x3b4b0221cce614cd48,29,53),(0x162367b210fb9e3cc,29,56),(0x449269c565701ee70,29,58),(0x64262ec6b02fb2f9d0,32,34),(0x2be7c48daf9e5568c0,32,36),(0xdf7daac6cedd3c99e,32,49),(0x48e050ef393137b9f4,33,34),(0x1a6948162db1ffd686,34,50),(0x2112443ca5d62aa0a,36,39),(0x35e08b67879703e8a,36,42),(0x39461bcdaea305e5,38,57),(0x3a7bbf8732ec790bf,39,45),(0x4c62c446f54803dca,39,46),(0x18fa0ba9e39c6018d,39,48),(0x64d1906696198282,39,52),(0x220d8ebf548988238,39,55),(0x37c541854bd610c53,40,57),(0x3534ac23ecd377192,41,45),(0x3ddd397ae5f69d89f,42,45),(0x8d2504a122a5693f,42,48),(0x719193769851b440,42,55),(0x26ceb98bbdc5f474c9,43,50),(0x230450f3ec6d263e85,44,55),(0x3b77c79e4ed0afba3f,46,54),(0x5f5de5be788e4df16c,46,56),(0x3c4ebbd7e9066a8129,48,48),(0x1453c492efe4913b36,48,53),(0x6a24186b9e5138f377,49,49),(0x532b9852df2743da8,51,55),(0x30c232187cba4dbc90,52,54),(0x35a284d866748df369,55,56),(0x9c4429661f2689ff70,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4376 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4376

namespace W113Vega13.C00.N4377
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4377
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4377.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x43c0d2aa5c2817714e938,0x110101011200,[.raw 2 0x35ddd7f 6 0x13402013a02]⟩,⟨2,0xa791a814e0a5a426db6b8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x146bfb233f8610f23752,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x74194e34ea52796befaa6,0x110101010002,[.raw 2 0x35dddff 8 0x12f02013a020304]⟩,⟨2,0x3b98302a3ee5ab937b52a,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b02143605330a30052c1e23061d0e19081508140210020d3217]⟩,⟨2,0x32c2b3ad7369b7cb65dd6,0x110102001110,[.raw 2 0x35dff57 28 0x12d020a3705360535373337320a3102260a2330190418020d018217]⟩,⟨2,0xb573cb9e3341a6d85370,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020135020c04]⟩,⟨2,0x382e410b8d7de2bfe2e18,0x100101011002,[.raw 2 0x37ddd7f 8 0x13802013a020a04]⟩,⟨2,0x548d1930e5296f21d046,0x1001010110021,[.raw 2 0x1f775fd 6 0x13902012d02]⟩,⟨2,0x1f0d6b37decb2324de60,0x1001010112001,[.raw 2 0x1f775fd 8 0x135020c04012d02]⟩,⟨2,0xfb25e5263a156e8f7eca,0x1001010210011,[.raw 2 0x1f77df5 32 0x1390219382336233323312330462d462b012a0127462314200a160e15019b1b]⟩,⟨2,0x360ead2ceba88cf4f715a,0x1001010110012,[.raw 2 0x1f775f7 10 0x1390201330132012d06]⟩,⟨2,0x23576be70c07b03b8b3c2,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x175e1cb8911508676f198,0x1001010101112,[.raw 2 0x1f77757 8 0x13a020304012f02]⟩,⟨2,0xf60fa668a837136674c2,0x1011011200011,[.raw 2 0x1d75ff5 27 0x143605330a30052c1e23061d0e19081508140210020d3217012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4377.length) := [(0x261621f6fe70fad5f7d48,13,13),(0xbdf9d7e9478b12c09848,13,16),(0x5404869cb7725356202ac,13,20),(0x4eb0d795064d21eb902dc,13,29),(0x8484d3d143acd7ec84ae,13,39),(0x3565b29b6226bdbbaf128,13,44),(0x5c7f100cf4b736e957ec6,13,54),(0x1f95df38654d04081df3ea,13,56),(0xfbdcda23e13ac420c68a4,13,57),(0x74ba64f716c28742a6d00,14,14),(0x29c468b2581f58b8e423c,14,16),(0x44be4fe60a005c30012f0,14,20),(0x31262bc004edffe82f2b0,15,54),(0xde3fd4f25b24261a64c9e,15,56),(0x94d50811aa411f603af4,16,16),(0x33dc83cc6aa677631b368,16,26),(0x4896f18adb8e318369fd0,16,43),(0x69429a381f109141ed0a0,19,43),(0x4c54f30f7ec5aeed52fb0,20,35),(0x1a982773120b0f4f3381a,20,55),(0x220d5ad89b35d8da5b180,21,49),(0x1668d69e866183e2709f8,22,22),(0x2fbb0533fcbe0779145b4,24,29),(0x10e4c5dfbbf89c893178e,24,39),(0x5b07d8e2d63a37971eaa,24,40),(0x1529423368325fa6ea00,24,41),(0x725dba9b8c9d08aa6ebec,24,44),(0xc2b11ae3a4ae4099680ca,24,54),(0xe0e12cad7381a40954d8c,24,56),(0x2b7a0ae401f3667371274,25,29),(0x5225f6e5cb10f37ffa520,25,49),(0xd50955df0e9e9b583e4cc,26,34),(0x6abc8808fdd8c6d5593c,26,39),(0xe22c2ffa96716304766f8,26,43),(0x79874f167951de96dcee6,26,53),(0x253552516d0f7cb3a4bb4,27,29),(0xaf223423f7d07bd19d32,27,51),(0x20cce6e740db141b8410a,28,43),(0x4aa86d2ded04d445570,29,30),(0x33068e0b0879e0376d38c,29,31),(0x398cf07e59db704f0ace,29,38),(0x1098338c39175c2e84c8,29,39),(0x143d15775511ac68af984,29,45),(0x10609df95f5d743824ab64,29,56),(0x69b5587ab42cb1eb21e6,30,48),(0x37dba875a02f44ba6cb4c,31,51),(0x629a949c2508ba3fcc740,32,48),(0xbea682cc5180d28dfa654,32,49),(0x26de888b00f710de1b26a,33,43),(0x108c34f4363b02e46339ae,33,54),(0x74292ba73b2e6fc2d91b4,33,56),(0x312f996f30dc6a0d69abc,34,38),(0xec172db1e0a3417cb5ca,36,38),(0xdb0e7102808f97fe0fce,36,41),(0xf1e098c460ad862b8ba7,38,56),(0x135008bccd460b1a3b1f8,38,57),(0xb9cfa517bb14dd31cfb,39,43),(0x13af47c392cde16cdb296,39,45),(0x10d21ccc3a3f350f6d4e6,39,46),(0x2f14dfc88378429cfce1,39,48),(0x378eb9d75d97123640742,39,52),(0x53f82d8590f0435d337e,39,55),(0xf7439abc1fb6843009f7,41,45),(0x2b8dba2b535b8365bc94,41,47),(0x14c3843f7de60ffdf4b20,41,48),(0x1e0d8e2e3a69cb7d71acd,41,49),(0x475a42a9ccfe9b27cc26,42,45),(0x4f70b1cd58e3d2fab966,42,48),(0x15b774132a4a42af229e57,43,43),(0x17a74471f18437f371a8c,46,54),(0x5e05d0db878d9581946fb,46,56),(0xba7d93f41b72d97d565d1,48,48),(0x3b96738125e7d1fd71522,49,49),(0x3769105f68eaacb530ea1,51,55),(0x194fa625ea1c144e3c0891,52,56),(0x10cbe1d224d30963f492b,53,53),(0x2c16abca0a6d4465f323f,54,55)]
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
theorem conclusion : AffineWireTree.Solves t4377 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4377

namespace W113Vega13.C00.N4378
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4378
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4378.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x75015fdade6245aca33e26,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x402d29d038b92e2a0790ca,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x6f11bf38b621f4ab9560f0,0x100100211100,[.raw 2 0x37dfd5f 37 0x12b0202c53804d83602c53002932c09290b2764235a2001821d03cc1901c8166e150b9119]⟩,⟨2,0xd18d7b1afe146ef62c2c3a,0x110102001110,[.raw 2 0x35dff57 30 0x12d023c3705360535053305323c3102280a23141a1c190418020d018219]⟩,⟨2,0x136cfbd04684596d8599012,0x120101010001,[.raw 2 0x37dddfd 8 0x12f020138020304]⟩,⟨2,0x2d56535f1bce0007b550aa,0x1110100201100,[.raw 2 0x15dff5f 33 0x1380136012b060f380a372d350a30232d192b02210220021e0a1d081b2e195a19]⟩,⟨2,0x5bd65fc8400b27b3f6277a,0x1001010112001,[.raw 2 0x1f775fd 8 0x135020c04012d02]⟩,⟨2,0x2290059f701b4c2524fd7a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x13511fb86dcacd02bdb2fa,0x110010201111,[.raw 2 0x35f7f55 27 0xf3705360a35052c0a2b0a230a2202210416041028011917013102]⟩,⟨2,0x35f2d5531e55ef4782a482,0x1001010211011,[.raw 2 0x1f77d75 16 0x135020c02010601370131012d022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4378.length) := [(0xad5e0fc9f56b055f9ed72,1,38),(0xb3869d0ec406f0852c271c,13,19),(0x9bc7f757ea8ebbaec3a78,13,27),(0xd3e7a64f6f41b4f41fa3f4,13,29),(0x814305a6f379b019140f94,13,31),(0x145fc25b15195cbb1d31048,13,36),(0x7169f1c1e9ddde07606404,13,51),(0xf909f264964eba0ba9338c,13,54),(0x685107c9f3cb0109c3da30,14,14),(0x4ceb769c791ffdaba63564,14,24),(0x34fc312941949909790d48,14,26),(0x2b09f555a9cf69d0f4445c,14,44),(0x3a7c407ac6bde6ba8b1c8e,14,54),(0x152d037f5b4e6a605e555d6,15,43),(0x5f59bb85080ad8f831ac62,15,54),(0x2379c789736e9718214d94,16,24),(0x1198fd2db9bcef6729edc8,16,26),(0x6b67b90500708c630fc35e,16,52),(0xb9a88f9f5535755a67350e,16,55),(0xae433ddb0baff7475ed58,17,29),(0x35c849db40cebdc309ab74,17,34),(0x1a58d9744782c80dab4554a,17,43),(0x3312445906b4081ee47faa,17,54),(0x2e095b898f86d9050f116a,18,43),(0x5112869df8eb0690628f9c,18,56),(0x534597889ff68c47b072dc,19,24),(0x1f57cddc799c34e985b66e,19,43),(0x48e233ff6241857f697c22,19,56),(0x731e115900b16e03256c4,20,43),(0x12cf25a2b8eb34accdda5a,20,53),(0x11f0b37a1881913156dfe2,20,55),(0x3c93dfbbad4bb83c58bc00,22,22),(0xa3fb36083055fb6c1d5f1c,22,54),(0x2c457890bda3c35d267742,23,56),(0x2f7a0ee10706dcd41d8f0,24,24),(0x6442342c89ea8f6c33e77c,24,29),(0x21294768554dc454fbca36,24,39),(0x141eae03871204dafb2a4,24,41),(0x318ad7f295c15c06d0e04,24,42),(0x182ca50d32772ea3a8fa9f4,24,51),(0x271e8bef8db4bfe4f6c960,25,25),(0x7e753ebb3243153d37c48,25,29),(0x3fe78d3e707ded120f5dbc,25,36),(0x2361ce80213c94b0e4e66,25,41),(0x5ee3d1466212ac26b97412,25,47),(0x2da54880885cbae51aa6dc,25,48),(0xef83f6dd614ce5c8f088dc,25,49),(0x7f5da1e77eab073abb9f0,26,29),(0x108bd4d35e8c223c32094c4,26,34),(0x21f418123490eaac18704,26,39),(0xa2e871d2551c0f2ecf5af2,26,43),(0x6c1316fdd465a90344e06,26,51),(0x1585db4a9fa47b1844dd414,26,54),(0x131ac54803f07e4d6ccf4e2,27,53),(0xf928628b9404870ce716ac,29,43),(0x17edc633bc684e90dcff3b8,29,52),(0x5cabdd290513a5bce02610,29,53),(0x13e29ed520bcb4c4927c1e8,29,55),(0xe52e922f39653775b7fa2c,32,36),(0xab09ce93011f67aca02f08,32,45),(0x227bb94293be7e87854944,32,49),(0x5115472d37997433c3a62e,32,54),(0x1509bd5d80db9080cfe5404,33,43),(0x41faae09c8336df4e6b1ce,36,38),(0x2b2efdbe2545d9808f6c24,38,53),(0x2751a25c582fb16a064319,38,54),(0x5fb83e1a203978eb2f6d26,39,45),(0x1aec57b045a150c496a987,39,46),(0x43feb454d72d843d676d5,39,50),(0x1a08344dcc80464002e154,39,55),(0x2a2dd9d80f18a454a4274b,39,56),(0xbac913904f39ec2d08712,41,43),(0x2397f9a2e07d862c094468,41,49),(0xe297b6494efc0726c1f8c,41,53),(0x425bb16257768c7881585b,42,45),(0xf001f5eff81831d4e9928,42,53),(0x25df1f70aefd9e9ac0f1d7,42,56),(0xa54d4384f253654865d228,48,48),(0x19855b2b1e9e17112b14f52,48,49),(0x4f2f2cbf58244bba70fa39,48,53),(0x1fa3995422f73e8874bd1e5,49,49),(0x303cd68db1fb64279d910b2,52,54)]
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
theorem conclusion : AffineWireTree.Solves t4378 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4378

namespace W113Vega13.C00.N4381
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4381
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4381.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xae0c7fac0f9d04cf623c4,0x110101020001,[.raw 2 0x35ddffd 10 0x12f020136020c020306]⟩,⟨2,0x6416eed673dc78b8d3c90,0x120101011000,[.raw 2 0x37ddd7f 19 0x1370205360531052f0a240a220616040e0f0f]⟩,⟨2,0x418a92a72c804e3c127b8,0x110102001110,[.raw 2 0x35dff57 29 0x12d020a372d33283205310530052b01260a2322190418040e0a0c5519]⟩,⟨2,0x78d7902a8f95fdfeb5b08,0x110101001210,[.raw 2 0x35ddf77 12 0x12d02013601330132020c08]⟩,⟨2,0xe5c42bed84b5c3d590a0,0x1110101020001,[.raw 2 0x15ddffd 10 0x12f020c040136020304]⟩,⟨2,0x193c79666d4711cbaa28c,0x1110101021000,[.raw 2 0x15ddf7f 10 0x137020c040136020004]⟩,⟨2,0x61eb3257e714897e8388,0x1110101001210,[.raw 2 0x15ddf77 12 0x12d020c0401360133013206]⟩,⟨2,0x5dbfc8a00196ad1d19508,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x41d27c0c60748706ceff0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x149415d01465eb0d9e8f8,0x10110201100,[.raw 2 0x3dd7f5f 10 0x1300201380223020c06]⟩,⟨2,0x70fb27fec3b2911fb2b74,0x101201010011,[.raw 2 0x377ddf5 8 0x138020130020c04]⟩,⟨2,0x1cfb2c519e6c67c4932d4,0x1010211001,[.raw 2 0x3f77d7d 23 0x1350201360431012f062d082406230822020e060c0613]⟩,⟨2,0x5df0f5fac16ec14efcb0,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b0205330531052f052d0419041602100a0f]⟩,⟨2,0x24380243bd302211b071c,0x1010110201100,[.raw 2 0x1dd7f5f 10 0x130020c040138022304]⟩,⟨2,0x16d0fe74a27b9bc5eb47c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x2adc7ef2ed69047835a4c,0x10210101100,[.raw 2 0x3df775f 8 0x130020138020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4381.length) := [(0x3759bff6ba5a493f86b20,3,13),(0x1e61ceb032f857cbba0e30,3,14),(0x330986e3f1804cf7799c,12,39),(0x657a74f57438041ed730c,13,45),(0x46c0327dbfcf27297394c,13,51),(0x5ba5bd8cd7dcf0c474544,13,56),(0x7effd13a2686e0127f2e0,14,16),(0x760d3055541aee639b680,14,18),(0x1cd3007effaec67029618,14,22),(0x42ce43ec40348dbfd8ee8,14,31),(0x1b5dc1593b52c0e274a8,16,24),(0x462517f46b7e68c175ec8,16,25),(0xcbf3d05519fcacdc8fb30,16,43),(0xa149b9b5101587ffaffbc,16,50),(0x2dab73e5f237770637fa8,17,18),(0x34ea9bc40b604ddede258,17,45),(0x531be4109fc54babde4d0,18,26),(0x3263441be533e0210e0,18,29),(0x66bb6368a643d6e897a08,18,43),(0xeb8dcf3d301333159b6ec,18,46),(0x8c5ee3b0dc97ab025a7e8,18,54),(0xd91af61e4485f42d0100,18,55),(0x7ffaf03de07c4af85ad90,19,25),(0x96cccbbe9e9493e3f4540,19,35),(0x1f3497fa641cfaa33ac3c,19,45),(0xb402f9b831384178d8a4,19,49),(0x17550816aae98fd692dfc6,20,51),(0xe9f4c461c506a3e1aba12,21,51),(0x2172317e14dc503c5ebd0,22,24),(0x3b4f4254bae4cb1bacbf0,22,49),(0xd96172e55e09fc9edda54,22,50),(0xb6e1183bd5be69b0e7b4,22,51),(0x1c853e11cb1a82b76619b0,23,34),(0x24f58949a976b970b3e7a,23,51),(0x5a992da664342c9c0680,24,24),(0xc58c626266b7e3a3e590,24,39),(0x466e3e8d79b6c637ac1f8,24,53),(0x44cb5bced19ab14c1630,25,39),(0x515bf2038b3ec0eada314,25,44),(0xd3a2235cbe0909a0a0ea8,25,56),(0x1777afb70ba70249b2bee0,26,43),(0x1129d598886cfc9f42597a,26,51),(0x1b14dca48baaed6d949db8,26,56),(0x12b01c341270745864b6a0,27,51),(0x792259da375b1227832e8,27,55),(0xebd94c91c6a05291b71e4,28,43),(0x3765cf6ad646eb9bbb3fc0,29,45),(0x82735be47835713fd07ac,29,49),(0x1ead453df2b2ff46675e3c,29,50),(0x2636b658d637e94f65a934,29,51),(0xab64cd11ecb67bfafc4,29,53),(0xc57a343abe60e2a83fe68,29,56),(0x5d62d199d408c55847754,30,43),(0x11a3ae838bffa07bbf36a8,31,35),(0x301245446e17937597e64,31,54),(0x3417701c65153e1aafcdf0,32,36),(0x2b130cda7cb5ec1a69948,32,43),(0x61f26b86de0c4dca3507c,32,45),(0x33551d6206fa6a54c2868,33,51),(0x1c403dfb1238f0a6a6bf4,35,42),(0x5d256a2acc138be92c260,36,38),(0xea952004f8ab18cf8a8,38,45),(0xb85ac87ed59d288560c9,38,51),(0x5acd71a0618c6b0911c,38,53),(0x45670770f258d461a6b8,39,43),(0x3a882c8fc8c1735ac6b20,39,45),(0x258b991205d75e26c5108,39,50),(0x21bffce59fabbf11f8dec,39,54),(0x2a30628dca9740fe4254,39,55),(0x4e9cb2d99c2b3e6c96a84,40,55),(0x1528c3cb6abf15854e68d,41,51),(0x250d39e20705f685b5226,42,45),(0xe2ed072c8058b728f44e,42,49),(0xf1176040d96de9e0b80a4,48,48),(0x23c536672a40f1beb6931e,49,49),(0x23caa8c0e93a336fa0efb0,54,56)]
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
theorem conclusion : AffineWireTree.Solves t4381 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4381

namespace W113Vega13.C00.N4382
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4382
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4382.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2d0455e04c28f5cc,0x110102001110,[.raw 2 0x35dff57 21 0x12d02053823331e32052f01261c19021802114611]⟩,⟨2,0x3b266c82ea0092b8,0x110101001210,[.raw 2 0x35ddf77 12 0x12d02013601330132020c08]⟩,⟨2,0x103f64bd14241c84,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020135020c04]⟩,⟨2,0x6f73c8083ee8bbe4,0x110101020001,[.raw 2 0x35ddffd 10 0x12f020136020c020306]⟩,⟨2,0x21d71a0f021daf0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xd1cd6435d98f148,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x28b3f1eeb5031610,0x1000120111100,[.raw 2 0x1fdf55f 21 0x5380537052b1424021a02190418020e0f11012c02]⟩,⟨2,0x2f1db62265a6eafe,0x120101010001,[.raw 2 0x37dddfd 10 0x12f0201380209020106]⟩,⟨2,0x76bf6fc54282af0,0x1001101210000,[.raw 2 0x1f5ddff 14 0x131020138012c012b020102000a]⟩,⟨2,0x1446973e8f32f422,0x110121001001,[.raw 2 0x35ddf7d 12 0x13302240203060136020c04]⟩,⟨2,0x9aad71142e42570,0x1020111001,[.raw 2 0x3f7f57d 14 0x1350201360133012d0224040c0a]⟩,⟨2,0xbd7900df69a9660,0x1010121001,[.raw 2 0x3f7777d 12 0x135020136012f012d040c08]⟩,⟨2,0x96e4c828d9d388,0x1001010121001,[.raw 2 0x1f7777d 14 0x135020c040136012f012d020c08]⟩,⟨2,0x26e2b867aaabe554,0x101101210001,[.raw 2 0x375ddfd 29 0x193523330a3219310a2d3c2b022a06210e1d0e190a1255170138020104]⟩,⟨2,0x1e6644a103ee9400,0x110010201110,[.raw 2 0x35f7f57 27 0x138012c012b0201080a330f321431021f021d0219021602131911]⟩,⟨2,0xd23a30deef31e2,0x110010201111,[.raw 2 0x35f7f55 14 0x138012c012b020102000a013102]⟩,⟨2,0x44f9e04f8290cad6,0x1020010101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x14cf56fcf6dc8d0a,0x1021010101110,[.raw 2 0x1f77757 10 0x1380209020106012f02]⟩,⟨2,0x882ecfd493e0eb6,0x1001010120101,[.raw 2 0x1f777dd 14 0x13601330132020c080137020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4382.length) := [(0x118f8da4f5a8e515c,11,26),(0xd35e6f5790c9a52,12,40),(0x283101e031f30fdc,13,18),(0x1efa9cc632183f34,13,31),(0x45037dd7c28d8a28,13,36),(0x13fae93c78996cec,14,14),(0x3deaee287760a19c,14,16),(0x42f365aa7280bcd8,14,18),(0x1ddc8da5bbf95aa8,14,22),(0x5efef4ad1972a50c,14,26),(0x2d7e0e07d535bcd4,14,29),(0x7cfde21e6e0125c2,14,44),(0x2456deb137b5391a,14,45),(0x1e3a6ef907f60c4c,16,26),(0x8b2e6b2b83f46dec,16,43),(0x128f454592d7ba90,16,45),(0xb086a1388978fb8c,16,56),(0x35c84c4602043a54,17,18),(0x19916c2ac81b654,17,29),(0x6a433da7320d16fe,18,43),(0x9ffbd8055ef8915c,18,55),(0x118a934c206814a56,18,56),(0x2229436e8548a2b0,19,24),(0x64db418fdc46a234,19,25),(0x4e71e295f8ac37ae,19,43),(0x77f95816e75d0c6,19,51),(0x392c20c314e68a7c,19,54),(0x2d26c0caa940c890,20,25),(0x1b360da981981406,20,43),(0x34b4089cccf0382c,20,49),(0x37cd79dae548906,20,54),(0xb669bcafe768b2c0,20,56),(0x632d366cddcf3a6c,21,51),(0x2197a33670fe4518,22,43),(0x288a73edb882ea34,22,51),(0x2250e40c37468ada,22,56),(0x26c62ba5d0d41244,24,24),(0x22f415196a229ec4,24,29),(0x97a01bd6c813b0a,24,39),(0x458b53bde627f4e8,24,49),(0x9fc7e5b33cfc1312,24,53),(0xac6308bb4e230e4,25,29),(0xab90f2f8b85c52e8,25,36),(0x1179db79c1e3f210e,26,43),(0x1d83cd120e7a2ab8,26,46),(0x560d337ef1131508,26,51),(0xf9ce839a67d261a,28,43),(0xcbee45b6fee91974,28,51),(0x6ce2ed8432a27d3c,29,43),(0xc7c3fafb80d74922,29,45),(0x6f283f83553b326,29,51),(0xf9601340024b63ec,29,55),(0x2250e40c37468ada,29,56),(0x1fbe32c261d7f396,31,43),(0xafc7f4a30a10d2e4,31,55),(0x10680a25582b17108,32,36),(0x17c1b969efa50e7e,32,45),(0x9082dbf5ce8e86fa,33,43),(0x4f607c0fdbc659f0,36,38),(0x2ae11d34091e3820,36,54),(0xdfc95328464ab9f,38,45),(0x916acfc00956d71,38,51),(0x10ab7be035f810c7,39,43),(0x1351e998c2339976,39,45),(0x48df2c1a8c0f876,39,51),(0xcd4898198a2adfc,40,43),(0x13531623ad1b47df,41,51),(0x19df48c1e8d2a38,42,43),(0x219edfcb04e8569a,42,45),(0x8713b4a4e5e72f73,46,46),(0x3769c85fdea566d8,46,55),(0x1b5bbdb2ce321afd,50,56)]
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
theorem conclusion : AffineWireTree.Solves t4382 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4382

namespace W113Vega13.C00.N4384
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4384.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x4579ca4c7ba89819a0e,0x110101010002,[.raw 2 0x35dddff 8 0x12f020137020304]⟩,⟨2,0x31e777cb9f2ebcc89b8,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013702]⟩,⟨2,0x7f992f7fa5827724e2a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x28ae55715c8fd885c1a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xc137711fcd8f463bc74,0x110101020001,[.raw 2 0x35ddffd 10 0x12f020136020c020306]⟩,⟨2,0xe138a91afd638b9238,0x1110101020001,[.raw 2 0x15ddffd 10 0x12f020c040136020304]⟩,⟨2,0x2ff6254977da8927f00,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b0205330531052f052d0419041602100a0f]⟩,⟨2,0x3272214a66340d81542,0x110101020110,[.raw 2 0x35ddfd7 14 0x136012f012d020c080135020c04]⟩,⟨2,0x2284b3d61b61ae5d50,0x110102001110,[.raw 2 0x35dff57 27 0x12d020a343733283205310530052b01260a23261904181e0c5f17]⟩,⟨2,0x27a921768f867f21c54,0x1110101002110,[.raw 2 0x15ddfd7 8 0x12d020c04013502]⟩,⟨2,0x2238ff7345764760084,0x110101011200,[.raw 2 0x35ddd7f 6 0x13402013702]⟩,⟨2,0x3515bfc7cbce3fd9544,0x101201010011,[.raw 2 0x377ddf5 10 0x1380201040130020c04]⟩,⟨2,0x5951e03807df456e3b4,0x110101001210,[.raw 2 0x35ddf77 12 0x12d02013601330132020c08]⟩,⟨2,0x187c1276ec5604faa4c,0x1010112001,[.raw 2 0x3f775fd 8 0x13502012d020c04]⟩,⟨2,0x3cdd2461e46ad2543f6,0x110100201110,[.raw 2 0x35dff57 29 0x12d0222040a343733283205310530052b01260a23261904181e0c5f17]⟩,⟨2,0x336d4fe1a0ddab803c,0x1001010121001,[.raw 2 0x1f7777d 14 0x135020c040136012f012d020c08]⟩,⟨2,0xee53f89ef40caca71c,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1300201380223020c020108]⟩,⟨2,0xdd2f2923d50109aec4,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x9f556652006e6c58708,0x10210101100,[.raw 2 0x3df775f 10 0x130020138020c020106]⟩,⟨2,0x10fc59c36cf18333e62,0x1010210101100,[.raw 2 0x1df775f 10 0x130020c040138020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4384.length) := [(0xc223851f53d9e0d39d0,3,13),(0x7d5c1fe4aeb579de6fa,3,38),(0x676c2ee0a4de55d94d4,11,26),(0x64d42741f7caaecbb84,12,14),(0x4aff0056143f6b4d9d4c,12,22),(0x74aa49b1c8437954672,12,39),(0x80a3304c1b7e01cf6a,12,42),(0x2a6eff7d6bcd7f5b6fc,13,31),(0x16c5fc942e024918434,13,45),(0x1a95f67cbcaaaf46a9bc,13,56),(0x78e792aa1677c119bc8,14,22),(0x17f112d84dee73f30c2,14,55),(0x1ded9cd5b0cb872bc10,16,25),(0x21c3c9e9e2a633f8d45a,16,52),(0xb705fad6171a0580da8,17,56),(0x492fdd624c85c2c79c8,18,26),(0x98377879eadba0ab62,18,50),(0x8cdbab5b2f54ac9f570,18,52),(0x905a9791ff3796a7314,19,35),(0x12eef35cd7cc3908a03c,19,43),(0x3208483539271f39b2a,19,54),(0x5a17da254366d28812e,20,45),(0x1218a855d49d885ff366,20,51),(0x17ac4fe33222a06ce9a4,21,45),(0x99a50c1f796b3918b7c,22,45),(0x24cdb6abe7ecbef2be0c,22,56),(0x11e3f648349c94098d2,23,49),(0xbb53f2299430f2055e,23,51),(0x7dc0996e4a82dd9d58,24,49),(0xc83df153c6edfca8c58,24,51),(0x41fa4f117acc92206a8,25,25),(0xfa76468c17fd745d2,25,53),(0x10291d14dd99fde24f2,25,54),(0x26839afd426d8e06d6fc,26,43),(0x7fc3c8b0935b83823fa,26,53),(0xb33b724c17853746a7e,27,51),(0x103f2e69cccfbd6bfac,29,33),(0x188a7385c846dbea75aa,29,45),(0x12276875df60846f82,29,46),(0xca28cabcbb5921e546,29,50),(0xa0cf75b9db1c4b8d968,29,51),(0x11f61d4d62a601ba434e,29,56),(0x2a83fac092497fd2e1b8,31,35),(0x17b29a8d17f1b939b408,32,36),(0x16a7f309f6cfffcf00e,32,45),(0x27e193b4e7af960503a,32,53),(0x1c57611093b55913c374,32,56),(0x182f59252f7419d96c8c,33,45),(0x38c379916a8ac00c6d6,33,51),(0x2d2f098cdad0923ddf08,34,50),(0xd1880b2b44ff59e5fa,35,39),(0x27e99fc98bfca8ec4112,35,55),(0xae8304c0cba535e9b36,36,38),(0x618202127a2f54e803,38,45),(0x1ee826c1218fa5039e0,38,51),(0x117b2b99d52a645e21f,38,53),(0x32dfa3a4f9aed07ccb2,39,43),(0x1f096d11b341fcbf1e7,39,45),(0xa0798ed4754ed288e0,39,50),(0x1c2f5f227f323c146fd,39,52),(0x3619b43f69e5b6e2fc4,39,54),(0x7d4ce4a85223530c03,40,53),(0x2b9ddea109d3e16f1fa,41,45),(0x10d4d8957452714bf682,43,43),(0xef00aa8ecb9b0fd4045,47,47),(0x305a8743e8f026368e40,48,48),(0x195487b37af4447ec721,48,51),(0x334fa4ddc8a2dec3fe3e,49,49),(0x60e775038ddfadf169a,49,56),(0x23d385316df24f96a412,52,56),(0x14647b1cf07c10799955,53,53),(0x2a0757360786685603b0,54,55)]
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
theorem conclusion : AffineWireTree.Solves t4384 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4384

namespace W113Vega13.C00.N4385
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4385
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4385.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1e84095fd722bc02,0x110101020001,[.raw 2 0x35ddffd 10 0x12f020136020c020306]⟩,⟨2,0x209540ee79d413a8,0x120101010001,[.raw 2 0x37dddfd 8 0x12f020138020904]⟩,⟨2,0xf68fd0dea0233f2,0x110102001110,[.raw 2 0x35dff57 25 0x12d02053805342d3323320531052b01261e1902180a0c4b15]⟩,⟨2,0xc60fbe3f1081466,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020135020c04]⟩,⟨2,0x3a0a95c1fdd157a,0x110101001210,[.raw 2 0x35ddf77 12 0x12d02013601330132020c08]⟩,⟨2,0x1a267ed024c5e97a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4a09a59c7e74ca6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1b317ca14b84640,0x1101211000,[.raw 2 0x3f5dd7f 16 0x1350131012d0601380137012f020b08]⟩,⟨2,0x173f8ea5a738378,0x110101000112,[.raw 2 0x35ddfd7 12 0x137012f012d060135020c04]⟩,⟨2,0x3b500aa625424da,0x1010112001,[.raw 2 0x3f775fd 8 0x13502012d020c04]⟩,⟨2,0xbe5916669a5b12,0x1001010121001,[.raw 2 0x1f7777d 14 0x135020c040136012f012d020c08]⟩,⟨2,0x4706fd5ac7b9434,0x1001010111002,[.raw 2 0x1f7757f 12 0x135020c040137012f012d06]⟩,⟨2,0x35b62da762a0faa,0x1010110201,[.raw 2 0x3f775fd 12 0x1360133013206012d020c04]⟩,⟨2,0xa8360ebc54c948,0x1021010101110,[.raw 2 0x1f77757 8 0x138020904012f02]⟩,⟨2,0x6fe5ad264c13022,0x110010201111,[.raw 2 0x35f7f55 12 0x138012c012b020008013102]⟩,⟨2,0x26e29519e4d8afe,0x101101210001,[.raw 2 0x375ddfd 27 0x193523330a3219310a2d3c2b022a06210e1d0e190a125517013802]⟩,⟨2,0x11fdc3908fb5182,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1e9706a358a45ce,0x1110010201110,[.raw 2 0x15f7f57 16 0x138020b04013701350131012f012d0a]⟩,⟨2,0xeb1d68cccdd64b0,0x1010010201110,[.raw 2 0x1df7f57 27 0x13802193523330a3219310a2d3c2b022a06210e1d0e190a125517]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4385.length) := [(0x12db7cdab04cf98c,3,14),(0x333d7525777eb238,11,14),(0x758a6220a19d0980,11,26),(0xa40cc034dfb99738,12,14),(0x12905248a17ea228,12,17),(0x8be0e26c83b9ba88,12,18),(0x2ce279cc5d9e0f04,12,22),(0x69b02ba164984964,12,26),(0x494f00996613734,13,13),(0xd7317074505b00c,13,18),(0xe7dcd26404c3ce54,13,36),(0x2d550f708093a094,13,44),(0xc1e1c580a7fa000,14,29),(0x20e0fb0804a42b5e,14,44),(0x414948193d4508f2,14,45),(0x10f0fa5ca65793f2,14,55),(0x1f53421531ee444a,15,45),(0x252646a6ec19e90,16,24),(0xc9171bc5b99621e,16,43),(0x24dcb6669dd3cba4,16,45),(0x2c2bbc590eb77692,16,52),(0x51c7b12fc054eba,17,51),(0xbfb304bd9bdb99a,17,53),(0x2e0f7fab10491772,18,43),(0xf9836b4fbdbec44,18,49),(0x3e15d780cd4073aa,18,52),(0x2428c0adf79f2c9a,18,56),(0x937261e1d61f794,19,25),(0x21ef09b40652ef84,19,43),(0x28b43b2b3897cf9a,19,54),(0x2477231bc5dfae2c,20,51),(0x3118f666d3f560d4,21,45),(0x481ee69ddb4610ce,22,51),(0x29ca36a6f8d9d40a,22,56),(0x4da68e81d8dec3e,24,39),(0xd694b2cc09d130,24,53),(0xda25867a72f0a0a,24,55),(0x2838b9a234f24dc,25,25),(0x702fc7e473c6ae4,25,29),(0x18387907efe7c2c6,25,53),(0x2e3259e330c2f420,26,43),(0x309979be08f3c532,26,51),(0x234f8b94d51f89e4,27,43),(0x2545c1de500db9c4,28,43),(0x3d3759b34f39af6e,28,51),(0xc7e362b749ef20e,29,51),(0x45b4915cc6058d64,29,52),(0x1e0df0daa468fd58,29,56),(0x165605f280b590e8,30,45),(0x3f9cf4b8c250a338,32,36),(0x2531bf3990e217e4,32,45),(0x297ab06749f9ad8,33,51),(0xbe5e5fcb8ba1478e,34,50),(0x10da57987e076d956,34,56),(0x14be8d1a714d4c20,36,38),(0xed5462cd4a125a72,36,49),(0x2d99cb977544284e,36,54),(0x13f9026fcd6ee657c,36,56),(0x35809ce502e10b2,38,51),(0x651de62471209be,38,53),(0x4cb5ac9b87704c8,39,45),(0x44e5336a92274ac,39,49),(0x31f19daab1fdd0a,39,55),(0x22f595037e97548,40,43),(0x1746a2836149d4c,40,51),(0x3dbe05c5e9f5337,41,51),(0x12b908915820a22,42,43),(0x775fd5cd71686d7a,45,56),(0x556e50f94a0094ae,49,49),(0x6a14d11bd739026d,50,53),(0x14293c069d0712e2,50,56),(0x36df078a1331edf8,54,55),(0x50d46cfa7569dc44,55,56)]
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
theorem conclusion : AffineWireTree.Solves t4385 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4385

namespace W113Vega13.C00.N4386
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4386
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4386.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x5c3775d57633a286f8,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f0203040134020204]⟩,⟨2,0xd3127a8f13cd28f5a2,0x110201010001,[.raw 2 0x35fddfd 21 0x12f023734372d01270a1f0a1a20180a140a136911]⟩,⟨2,0xc0f6bca64fc4ee262a,0x110201000011,[.raw 2 0x35fdff5 26 0x134012f012d06012a01290128012701261421141a461801af11]⟩,⟨2,0x28db53b5aeb8f3a5da8,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b021e3405331e2d01280a0e0c0d0a0c3c0f]⟩,⟨2,0x1e3a911d6e5cdd8480,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b0219340f331431143001912f232d052714233e193e16060d1e0c01af19]⟩,⟨2,0x2ca7f632acb25a08,0x1001210110001,[.raw 2 0x1f775fd 22 0x5a345a2f192e012a02290a1a2e180a17018c11012d02]⟩,⟨2,0x142a189eb694d8937a6,0x210101001110,[.raw 2 0x3dddf57 27 0x12d0255343733283205315f2b01260a230418020f240d140c5f17]⟩,⟨2,0xc3353e8fa1eab79b90,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020134020404]⟩,⟨2,0x420a9f0ad34c16cc3e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x956a9ca161f8b49aa4,0x1001010210011,[.raw 2 0x1f77df5 29 0x1340204040f341933193205310530052f1e2d052b012714230c203217]⟩,⟨2,0x60ba36a272387fd2a0,0x1001210101100,[.raw 2 0x1f7775f 29 0x3c343733283205310530462d052b01270a232a181e0c5f17012f020104]⟩,⟨2,0x76d53e2ef1943eadf2,0x1211011000011,[.raw 2 0x1d75ff5 19 0x1e3405331e2d01280a0e0c0d0a0c3c0f012b02]⟩,⟨2,0x8d09fdaf9a6719d7c8,0x1001011200011,[.raw 2 0x1f75ff5 10 0x134020604012b020a04]⟩,⟨2,0x1bacaac4f6f1186a08,0x1001210101110,[.raw 2 0x1f77757 21 0x3734372d01270a1f0a1a20180a140a136911012f02]⟩,⟨2,0x1b45845e37900839a4,0x1001201110000,[.raw 2 0x1f7d5ff 21 0x131020f3405300a2e0a2d052b041f0218040d0f11]⟩,⟨2,0x511e4f49396a9a83fe,0x1001010101112,[.raw 2 0x1f77757 25 0x2d34233323322d2d01270a231a1a0418020e0a034b15012f02]⟩,⟨2,0x192c8c45c416c319d6,0x1100100211100,[.raw 2 0x17dfd5f 27 0x12b020c040a340f331930142d1423081d021c0e19041602152815]⟩,⟨2,0x33ffb486cd42b2ce96,0x1011010200011,[.raw 2 0x1d77ff5 10 0x134020a04012b020604]⟩,⟨2,0x234dc15f4def596eaa,0x1210110001,[.raw 2 0x3f775fd 25 0xa3405330530052f052b0221021d021904180a13012d020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4386.length) := [(0x419e13e02751366df60,3,13),(0xc0710998acde6bd3ac,3,22),(0x864d98754d20e8cf98,3,38),(0x7e9d2ddaefd7dcbcc,3,40),(0x169961c474ba5da5bb0,10,31),(0x5ccfb37d3af709c8d0,12,14),(0xe06cb7a79fd825e958,12,17),(0x1b0478c004104b230c,12,22),(0x228fb1e6836e8580504,12,33),(0x8ae1d41c1d0943624,12,38),(0x8a5f4bad366fb2aa60,13,13),(0x422a5e5ab0410808d8,13,18),(0x95c6731200529a9f0,13,23),(0x2a07dbaa0151f9d490,13,31),(0x181af4fdca711d719c,13,40),(0xa89b45ef8e6c497658,14,14),(0x6919ed9cdd61e36308,14,16),(0x46c173aa7ea2101368,14,20),(0x87ff762139392b8cc,14,24),(0x48d57bddb485e8e05c,14,29),(0xe429809ddd5b43890,14,39),(0x605933d1d701af3c842,14,52),(0x1817470b3cd1ebf17d6,15,46),(0x6e4091c72099a91dcc,16,24),(0xa562bc908417480634,16,26),(0x60279092627430420c,17,46),(0xe8fcdcdbc2756cf8f0,18,24),(0x10906b54b3b787d540,18,32),(0x1c9df954d961015ed50,18,46),(0x887974619471a8e6ce,20,51),(0x1a2198458cc5e65cd8,21,51),(0x15f34b2fae6b430022c,22,48),(0x136c0fcdaf126c4a508,22,50),(0x339d4a89186c9388ef2,23,47),(0xf42057a7dd56456562,23,51),(0x3cd4e4c397aff3ab8e,24,38),(0x475518092df2f35a5a,24,39),(0x19e3b68c161468f518,24,40),(0x15f1b78fb54a679fcb2,24,51),(0x909b80982f59b87adec,24,52),(0x132b89075b5857d33e0,25,29),(0x254c116aa3326e536c0,25,49),(0xd33f76854b03fe116,25,51),(0x55b3ca017b5f714991e,25,52),(0x1bf6d37c73d2365ec02,26,43),(0x283356b6010422f288e,26,52),(0x84f107ea7c7792ed32,27,47),(0x15911b57ed431d633a0,27,51),(0x3171d0c0020b47fe3c,28,48),(0x731ca03b54d6800fac,29,45),(0x6a48d164c1c95ce7d8,29,47),(0xa1a82c93d1f75af2e8,29,51),(0x1394b2f54745a799370,30,35),(0xf0bbf68b8429cc9bec,31,46),(0x485138db0f212babf0,32,32),(0x66f1e75c3b7a2ef703c,32,43),(0x33d0bc70216860f7f56,32,48),(0x4f7690fdf486af6014c,32,49),(0x922520d561ad46fe990,32,52),(0x1df0eb96728eaff5af0,33,51),(0x3cf96b81e5724457ca,35,40),(0x33337614a25d05e376,38,45),(0x46139cbb43b87b06fd,39,45),(0x430366e822838f01e8,39,47),(0x1faecc65e2bea4db4c,40,45),(0x1a98a763c9d714b7b6,40,46),(0x31f545c96cf776da5,40,48),(0x23498fbd00daf43be5,41,45),(0x29df7431cad03f5738,42,45),(0x703b7d50dd6e3154f,42,47),(0x1d0818079bba49acc18,48,48)]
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
theorem conclusion : AffineWireTree.Solves t4386 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4386

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve4386 : AffineWireTree.Solves t4386 goal := N4386.conclusion
theorem solve4385 : AffineWireTree.Solves t4385 goal := N4385.conclusion
theorem solve4384 : AffineWireTree.Solves t4384 goal := N4384.conclusion
theorem solve4383 : AffineWireTree.Solves t4383 goal := AffineWireTree.combine t4383 l4383 goal solve4384 solve4385
theorem solve4382 : AffineWireTree.Solves t4382 goal := N4382.conclusion
theorem solve4381 : AffineWireTree.Solves t4381 goal := N4381.conclusion
theorem solve4380 : AffineWireTree.Solves t4380 goal := AffineWireTree.combine t4380 l4380 goal solve4381 solve4382
theorem solve4379 : AffineWireTree.Solves t4379 goal := AffineWireTree.combine t4379 l4379 goal solve4380 solve4383
theorem solve4378 : AffineWireTree.Solves t4378 goal := N4378.conclusion
theorem solve4377 : AffineWireTree.Solves t4377 goal := N4377.conclusion
theorem solve4376 : AffineWireTree.Solves t4376 goal := N4376.conclusion
theorem solve4375 : AffineWireTree.Solves t4375 goal := AffineWireTree.combine t4375 l4375 goal solve4376 solve4377
theorem solve4374 : AffineWireTree.Solves t4374 goal := N4374.conclusion
theorem solve4373 : AffineWireTree.Solves t4373 goal := AffineWireTree.combine t4373 l4373 goal solve4374 solve4375
theorem solve4372 : AffineWireTree.Solves t4372 goal := AffineWireTree.combine t4372 l4372 goal solve4373 solve4378
theorem solve4371 : AffineWireTree.Solves t4371 goal := N4371.conclusion
theorem solve4370 : AffineWireTree.Solves t4370 goal := AffineWireTree.combine t4370 l4370 goal solve4371 solve4372
theorem solve4369 : AffineWireTree.Solves t4369 goal := AffineWireTree.combine t4369 l4369 goal solve4370 solve4379
theorem solve4368 : AffineWireTree.Solves t4368 goal := N4368.conclusion
theorem solve4367 : AffineWireTree.Solves t4367 goal := N4367.conclusion
theorem solve4366 : AffineWireTree.Solves t4366 goal := N4366.conclusion
theorem solve4365 : AffineWireTree.Solves t4365 goal := AffineWireTree.combine t4365 l4365 goal solve4366 solve4367
theorem solve4364 : AffineWireTree.Solves t4364 goal := N4364.conclusion
theorem solve4363 : AffineWireTree.Solves t4363 goal := AffineWireTree.combine t4363 l4363 goal solve4364 solve4365
theorem solve4362 : AffineWireTree.Solves t4362 goal := N4362.conclusion
theorem solve4361 : AffineWireTree.Solves t4361 goal := AffineWireTree.combine t4361 l4361 goal solve4362 solve4363
theorem solve4360 : AffineWireTree.Solves t4360 goal := N4360.conclusion
theorem solve4359 : AffineWireTree.Solves t4359 goal := AffineWireTree.combine t4359 l4359 goal solve4360 solve4361
theorem solve4358 : AffineWireTree.Solves t4358 goal := N4358.conclusion
theorem solve4357 : AffineWireTree.Solves t4357 goal := N4357.conclusion
theorem solve4356 : AffineWireTree.Solves t4356 goal := AffineWireTree.combine t4356 l4356 goal solve4357 solve4358
theorem solve4355 : AffineWireTree.Solves t4355 goal := AffineWireTree.combine t4355 l4355 goal solve4356 solve4359
theorem solve4354 : AffineWireTree.Solves t4354 goal := N4354.conclusion
theorem solve4353 : AffineWireTree.Solves t4353 goal := N4353.conclusion
theorem solve4352 : AffineWireTree.Solves t4352 goal := AffineWireTree.combine t4352 l4352 goal solve4353 solve4354
theorem solve4351 : AffineWireTree.Solves t4351 goal := AffineWireTree.combine t4351 l4351 goal solve4352 solve4355
theorem solve4350 : AffineWireTree.Solves t4350 goal := AffineWireTree.combine t4350 l4350 goal solve4351 solve4368
theorem solve4349 : AffineWireTree.Solves t4349 goal := AffineWireTree.combine t4349 l4349 goal solve4350 solve4369
theorem solve4348 : AffineWireTree.Solves t4348 goal := AffineWireTree.combine t4348 l4348 goal solve4349 solve4386
theorem solve4347 : AffineWireTree.Solves t4347 goal := N4347.conclusion
theorem solve4346 : AffineWireTree.Solves t4346 goal := N4346.conclusion
theorem solve4345 : AffineWireTree.Solves t4345 goal := AffineWireTree.combine t4345 l4345 goal solve4346 solve4347
theorem solve4344 : AffineWireTree.Solves t4344 goal := N4344.conclusion
theorem solve4343 : AffineWireTree.Solves t4343 goal := N4343.conclusion
theorem solve4342 : AffineWireTree.Solves t4342 goal := AffineWireTree.combine t4342 l4342 goal solve4343 solve4344
theorem solve4341 : AffineWireTree.Solves t4341 goal := N4341.conclusion
theorem solve4340 : AffineWireTree.Solves t4340 goal := N4340.conclusion
theorem solve4339 : AffineWireTree.Solves t4339 goal := AffineWireTree.combine t4339 l4339 goal solve4340 solve4341
theorem solve4338 : AffineWireTree.Solves t4338 goal := AffineWireTree.combine t4338 l4338 goal solve4339 solve4342
theorem solve4337 : AffineWireTree.Solves t4337 goal := AffineWireTree.combine t4337 l4337 goal solve4338 solve4345
theorem solve4336 : AffineWireTree.Solves t4336 goal := N4336.conclusion
theorem solve4335 : AffineWireTree.Solves t4335 goal := N4335.conclusion
theorem solve4334 : AffineWireTree.Solves t4334 goal := N4334.conclusion
theorem solve4333 : AffineWireTree.Solves t4333 goal := AffineWireTree.combine t4333 l4333 goal solve4334 solve4335
theorem solve4332 : AffineWireTree.Solves t4332 goal := N4332.conclusion
theorem solve4331 : AffineWireTree.Solves t4331 goal := AffineWireTree.combine t4331 l4331 goal solve4332 solve4333
theorem solve4330 : AffineWireTree.Solves t4330 goal := AffineWireTree.combine t4330 l4330 goal solve4331 solve4336
theorem solve4329 : AffineWireTree.Solves t4329 goal := AffineWireTree.combine t4329 l4329 goal solve4330 solve4337
theorem solve4328 : AffineWireTree.Solves t4328 goal := N4328.conclusion
theorem solve4327 : AffineWireTree.Solves t4327 goal := N4327.conclusion
theorem solve4326 : AffineWireTree.Solves t4326 goal := AffineWireTree.combine t4326 l4326 goal solve4327 solve4328
theorem solve4325 : AffineWireTree.Solves t4325 goal := N4325.conclusion
theorem solve4324 : AffineWireTree.Solves t4324 goal := N4324.conclusion
theorem solve4323 : AffineWireTree.Solves t4323 goal := AffineWireTree.combine t4323 l4323 goal solve4324 solve4325
theorem solve4322 : AffineWireTree.Solves t4322 goal := N4322.conclusion
theorem solve4321 : AffineWireTree.Solves t4321 goal := N4321.conclusion
theorem solve4320 : AffineWireTree.Solves t4320 goal := AffineWireTree.combine t4320 l4320 goal solve4321 solve4322
theorem solve4319 : AffineWireTree.Solves t4319 goal := AffineWireTree.combine t4319 l4319 goal solve4320 solve4323
theorem solve4318 : AffineWireTree.Solves t4318 goal := AffineWireTree.combine t4318 l4318 goal solve4319 solve4326
theorem solve4317 : AffineWireTree.Solves t4317 goal := AffineWireTree.combine t4317 l4317 goal solve4318 solve4329
theorem solve4316 : AffineWireTree.Solves t4316 goal := N4316.conclusion
theorem solve4315 : AffineWireTree.Solves t4315 goal := N4315.conclusion
theorem solve4314 : AffineWireTree.Solves t4314 goal := AffineWireTree.combine t4314 l4314 goal solve4315 solve4316
theorem solve4313 : AffineWireTree.Solves t4313 goal := N4313.conclusion
theorem solve4312 : AffineWireTree.Solves t4312 goal := N4312.conclusion
theorem solve4311 : AffineWireTree.Solves t4311 goal := AffineWireTree.combine t4311 l4311 goal solve4312 solve4313
theorem solve4310 : AffineWireTree.Solves t4310 goal := N4310.conclusion
theorem solve4309 : AffineWireTree.Solves t4309 goal := AffineWireTree.combine t4309 l4309 goal solve4310 solve4311
theorem solve4308 : AffineWireTree.Solves t4308 goal := N4308.conclusion
theorem solve4307 : AffineWireTree.Solves t4307 goal := AffineWireTree.combine t4307 l4307 goal solve4308 solve4309
theorem solve4306 : AffineWireTree.Solves t4306 goal := N4306.conclusion
theorem solve4305 : AffineWireTree.Solves t4305 goal := N4305.conclusion
theorem solve4304 : AffineWireTree.Solves t4304 goal := N4304.conclusion
theorem solve4303 : AffineWireTree.Solves t4303 goal := AffineWireTree.combine t4303 l4303 goal solve4304 solve4305
theorem solve4302 : AffineWireTree.Solves t4302 goal := AffineWireTree.combine t4302 l4302 goal solve4303 solve4306
theorem solve4301 : AffineWireTree.Solves t4301 goal := N4301.conclusion
theorem solve4300 : AffineWireTree.Solves t4300 goal := AffineWireTree.combine t4300 l4300 goal solve4301 solve4302
theorem solve4299 : AffineWireTree.Solves t4299 goal := AffineWireTree.combine t4299 l4299 goal solve4300 solve4307
theorem solve4298 : AffineWireTree.Solves t4298 goal := AffineWireTree.combine t4298 l4298 goal solve4299 solve4314
theorem solve4297 : AffineWireTree.Solves t4297 goal := N4297.conclusion
theorem solve4296 : AffineWireTree.Solves t4296 goal := N4296.conclusion
theorem solve4295 : AffineWireTree.Solves t4295 goal := AffineWireTree.combine t4295 l4295 goal solve4296 solve4297
theorem solve4294 : AffineWireTree.Solves t4294 goal := N4294.conclusion
theorem solve4293 : AffineWireTree.Solves t4293 goal := AffineWireTree.combine t4293 l4293 goal solve4294 solve4295
theorem solve4292 : AffineWireTree.Solves t4292 goal := N4292.conclusion
theorem solve4291 : AffineWireTree.Solves t4291 goal := N4291.conclusion
theorem solve4290 : AffineWireTree.Solves t4290 goal := N4290.conclusion
theorem solve4289 : AffineWireTree.Solves t4289 goal := AffineWireTree.combine t4289 l4289 goal solve4290 solve4291
theorem solve4288 : AffineWireTree.Solves t4288 goal := AffineWireTree.combine t4288 l4288 goal solve4289 solve4292
theorem solve4287 : AffineWireTree.Solves t4287 goal := AffineWireTree.combine t4287 l4287 goal solve4288 solve4293
theorem solve4286 : AffineWireTree.Solves t4286 goal := AffineWireTree.combine t4286 l4286 goal solve4287 solve4298
theorem solve4285 : AffineWireTree.Solves t4285 goal := AffineWireTree.combine t4285 l4285 goal solve4286 solve4317
theorem solve4284 : AffineWireTree.Solves t4284 goal := AffineWireTree.combine t4284 l4284 goal solve4285 solve4348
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
    have v3091 : Valid t3091 x := by
      refine push_valid 38 t3090 ⟨l3090, false⟩ x v3090 ?_
      change 0 ≤ evalLinear l3090 x
      rw [e3090]
      exact hpos 3357 (by decide)
    have e3091 : evalLinear l3091 x = signedMass w 4782 := eval_mask w 4782 l3091 (by decide +kernel)
    have v3941 : Valid t3941 x := by
      refine push_valid 38 t3091 ⟨negLinear l3091, true⟩ x v3091 ?_
      change 0 < evalLinear (negLinear l3091) x
      rw [evalLinear_neg, e3091]
      exact neg_pos.mpr (hneg 4782 (by decide))
    have e3941 : evalLinear l3941 x = signedMass w 6739 := eval_mask w 6739 l3941 (by decide +kernel)
    have v4187 : Valid t4187 x := by
      refine push_valid 38 t3941 ⟨negLinear l3941, true⟩ x v3941 ?_
      change 0 < evalLinear (negLinear l3941) x
      rw [evalLinear_neg, e3941]
      exact neg_pos.mpr (hneg 6739 (by decide))
    have e4187 : evalLinear l4187 x = signedMass w 3215 := eval_mask w 3215 l4187 (by decide +kernel)
    have v4283 : Valid t4283 x := by
      refine push_valid 38 t4187 ⟨negLinear l4187, true⟩ x v4187 ?_
      change 0 < evalLinear (negLinear l4187) x
      rw [evalLinear_neg, e4187]
      exact neg_pos.mpr (hneg 3215 (by decide))
    have e4283 : evalLinear l4283 x = signedMass w 4413 := eval_mask w 4413 l4283 (by decide +kernel)
    have v4284 : Valid t4284 x := by
      refine push_valid 38 t4283 ⟨l4283, false⟩ x v4283 ?_
      change 0 ≤ evalLinear l4283 x
      rw [e4283]
      exact hpos 4413 (by decide)
    exact solve4284 x (fun j => hw.nonneg _) (weights_mass w hw) v4284
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := W113Vega13.PhysicalCase.solution
