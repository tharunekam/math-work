import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
def t3 := AffineClosure.positive t2 l2
def l3 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,-1]
def t4 := AffineClosure.positive t3 l3
def l4 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t5 := AffineClosure.positive t4 l4
def l5 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t185 := AffineClosure.negative t5 l5
def l185 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t186 := AffineClosure.positive t185 l185
def l186 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t187 := AffineClosure.positive t186 l186
def l187 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t188 := AffineClosure.positive t187 l187
def l188 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,1,1,1,-1]
def t189 := AffineClosure.positive t188 l188
def l189 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t190 := AffineClosure.positive t189 l189
def l190 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t191 := AffineClosure.positive t190 l190
def t192 := AffineClosure.negative t190 l190
def l192 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t193 := AffineClosure.positive t192 l192
def t194 := AffineClosure.negative t192 l192
def t195 := AffineClosure.negative t189 l189
def l195 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t196 := AffineClosure.positive t195 l195
def t197 := AffineClosure.negative t195 l195
def t198 := AffineClosure.negative t188 l188
def l198 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t199 := AffineClosure.positive t198 l198
def l199 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t200 := AffineClosure.positive t199 l199
def t201 := AffineClosure.negative t199 l199
def l201 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t202 := AffineClosure.positive t201 l201
def l202 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t203 := AffineClosure.positive t202 l202
def t204 := AffineClosure.negative t202 l202
def t205 := AffineClosure.negative t201 l201
def t206 := AffineClosure.negative t198 l198
def t207 := AffineClosure.negative t187 l187
def l207 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t208 := AffineClosure.positive t207 l207
def l208 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,-1,-1,1]
def t209 := AffineClosure.positive t208 l208
def l209 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t210 := AffineClosure.positive t209 l209
def l210 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t211 := AffineClosure.positive t210 l210
def l211 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t212 := AffineClosure.positive t211 l211
def t213 := AffineClosure.negative t211 l211
def l213 : Linear 13 := ![-1,-1,-1,-1,1,1,1,1,-1,1,-1,-1,1]
def t214 := AffineClosure.positive t213 l213
def t215 := AffineClosure.negative t213 l213
def l215 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t216 := AffineClosure.positive t215 l215
def t217 := AffineClosure.negative t215 l215
def t218 := AffineClosure.negative t210 l210
def t219 := AffineClosure.negative t209 l209
def l219 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t220 := AffineClosure.positive t219 l219
def t221 := AffineClosure.negative t219 l219
def t222 := AffineClosure.negative t208 l208
def l222 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t223 := AffineClosure.positive t222 l222
def t224 := AffineClosure.negative t222 l222
def t225 := AffineClosure.negative t207 l207
def l225 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t226 := AffineClosure.positive t225 l225
def l226 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t227 := AffineClosure.positive t226 l226
def t228 := AffineClosure.negative t226 l226
def t229 := AffineClosure.negative t225 l225
def l229 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t230 := AffineClosure.positive t229 l229
def t231 := AffineClosure.negative t229 l229
end W113Vega13.C00

namespace W113Vega13.C00.N191
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t191.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x30595116b89f1d83eb2,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13602052f052d021f021e021d0219020e0a0f]⟩,⟨2,0x1f13a78ca96f794ddd0,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020704]⟩,⟨2,0x1d21fa3cb2662a2880e,0x120101011000,[.raw 2 0x37ddd7f 17 0x13202052f0a22021b04160215020d0f0d]⟩,⟨2,0x2d3affb4602611e9bec,0x110101021000,[.raw 2 0x35ddf7f 22 0x13202412f01293c230a221a1b321a02190e0d018211]⟩,⟨2,0x57b3d55a626842c380,0x1000210111100,[.raw 2 0x1ff755f 8 0x12c020704013402]⟩,⟨2,0x114c283660facbdc642,0x1001210110001,[.raw 2 0x1f775fd 23 0xf360a2f192d05250a22041d0c190218020e1913013102]⟩,⟨2,0x2ed27f7561cb8bce2d0,0x1001100211000,[.raw 2 0x1f5fd7f 21 0x13602052f052d1423021f021e021d0219020e0a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t191.length) := [(0x703df3f01dd4a19918,3,13),(0x485fde1111f3151c,3,16),(0x13e5f343b5c08ee38c,11,22),(0x9bec1f75b0d411b47cc,11,24),(0x84a3d1209078b7dfb30,11,26),(0xa15c176ff057b8b0a38,13,35),(0x335719d8943ecf94f2,13,39),(0x5db94e65b203bf87844,13,51),(0x7269f0a11029828b270,13,53),(0x538812a51f088cc4634,13,54),(0xd215266f5b555b571c,14,14),(0x6f202bc141df6245f0,14,22),(0x90b75c4f742d9d61c28,14,35),(0x33a205455f1592ce80,14,39),(0xe5aa95cfdfea933e3c,16,22),(0xa5b336df83f509faec,16,25),(0x200a47a672abc541b8c,16,26),(0x2969aa02aed974aed8,16,31),(0x1242c7f57eaef2ebb68,16,49),(0x397c7fe146e74b9c636,16,50),(0x1ddb39914d287175314,17,47),(0x1987b6ce77e86b2de78,18,34),(0x9f7f66b3f1a62295210,18,35),(0x45792561ec3fd4d0084,18,47),(0x4f2d17d8c829bba2610,19,35),(0x16730d4767931ba686c,19,43),(0x126da7fdabe148f0e38,20,35),(0x167954d74476c44d180,22,53),(0x13e88cefddd8d14c1d4,23,34),(0x39f5e55af2d36b35894,23,35),(0x12de69606b505bcc598,23,47),(0x2ee1576cedf96cf0498,24,25),(0x61a0f442830f95ff83c,24,35),(0x2e83ff51d624bc9240,24,39),(0x1f15e3d4b92d429ed5c,24,43),(0xe145326c0639ba308c,25,25),(0x1afaf5e41b690fc44f0,25,26),(0x71d10a8701b9dc4cab0,25,27),(0x103c58d4c9fcd5a1520,25,31),(0x137dfb86e481722d5e0,25,33),(0x46230d3811d5abf140,25,41),(0xbe968c43bad7d94d62,25,47),(0xcb29789eecc05ad479c,26,34),(0x8e8de02cdb104977fc0,26,53),(0x1ae3e1962a1378feaa8,27,27),(0x3687ec44736077e35d2,27,43),(0x3e82fccd16a2fac885e,27,45),(0x4670c75d53119e57286,27,52),(0x183af8403cace150d6a,28,45),(0x213573cb4225cf32f6,29,39),(0x5698e6482a042fd28d6,29,43),(0x251e147f7c3812fe180,29,52),(0x1c7f9848b093e560278,30,31),(0xe6927137fb91a25f94,30,36),(0xd6952913685e2b4a16,30,43),(0x1e809bd584b5d105e3a,30,52),(0x7a3d10aaefd1aa9a824,31,34),(0x1404bc373911f6d69b40,31,36),(0x83854866d60e0fc62c2,31,43),(0x23857980f839d829fba,31,50),(0x2015494d46c6396c40,32,50),(0x9ba4df8c91f946164bc,33,35),(0x81cdf4d37694d3bd424,33,50),(0x110868345b4d054f9f8,34,39),(0x24604a27c2c8301e190,35,39),(0x1b0a00c7f74780668ba,35,41),(0x294b8875ca52b4015ce,35,53),(0xc4bd645ab29280f53,38,45),(0x28272724b7ddc81cc2,39,45),(0xac8cd3e4af50c24e84,39,47),(0xa15a98ec9a64918a97,39,50),(0x6e8c021b60bad36bce,40,45),(0x20c8ec8e6abe44c2e5,40,50),(0x25207e2636dfb9e0d3,40,54),(0x1825abce589ba48651,41,43),(0x14a8420d4b2a632e186,41,50),(0x2fded2d447ef684670,42,50),(0x19da9e8f26c30ca321,43,43),(0x52e8ce3ee9deb21a9a,44,47),(0x45837fa15acba0fdc22,44,53),(0x75c76f8438ca3d0b99d,47,48),(0x9518a73824d6271153,47,49),(0x3f1a28794501a1d56a0,47,53),(0xced9abca95382ba164,50,53),(0x683dcfea1c98fed670e,54,54)]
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
theorem conclusion : AffineWireTree.Solves t191 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N191

namespace W113Vega13.C00.N193
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t193.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1cef01bf9e282c3880,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013602]⟩,⟨2,0x5fad2216e7a13d23f8,0x110201000110,[.raw 2 0x35fdfd7 21 0x13702053505340532052d0a220419041802160a11]⟩,⟨2,0xcb802443aa4d91c728,0x110101000210,[.raw 2 0x35ddff7 25 0x1370205330532052f052d0a23021a021902180216020e0a15]⟩,⟨2,0x6510854c8268dbf498,0x110101021000,[.raw 2 0x35ddf7f 22 0x13202412f01293c230a221a1b321a02190e0d018211]⟩,⟨2,0x6940250c18f9efa62c,0x120101011000,[.raw 2 0x37ddd7f 17 0x13202052f0a22021b04160215020d0f0d]⟩,⟨2,0xbe7f3376bbaf53f86a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,0x15f2910673c5c0d4aa,0x111201000011,[.raw 2 0x357dff5 19 0x1340205360532052d0a2c0419041802100f0f]⟩,⟨2,0x21d207018e537e1476,0x1001210111001,[.raw 2 0x1f7757d 21 0x53505340532052d0a220419041802160a11013702]⟩,⟨2,0x324144f05cfafa19be,0x111211000011,[.raw 2 0x3575ff5 8 0x134020704012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t193.length) := [(0x34edf672368829ec964,3,13),(0x6daaf938da578a82a8,11,26),(0x662a3d4eb0808aba40,13,22),(0x528d6e122c801617e8,13,44),(0x1e65279b0a5489a5482,13,53),(0x6cfbdb9be63869ee94,14,16),(0xb169111f9f10da88e,14,39),(0x2ed715496d19995aee,15,50),(0x7fd6cf6348ba3d1f44,16,26),(0x5bb193a96d3479c7a8c,16,35),(0x7f37e90e0ece0426d6,16,43),(0xa8b9f7fee2b7a5c672,16,49),(0x32f6b9a045391d34e8,16,54),(0x1697ca83c9f3f75a350,17,34),(0x10261101d06f76076bc,20,35),(0xae888b8bde3a67ab62,20,45),(0x202624ce0ca6cc019ec,20,50),(0x58c2600ea0609562aa,20,51),(0xe6ea53f5c6ac230008,21,34),(0xfa97dd745962c25fc,21,39),(0x15d4e3ace07ccb2a3b6,21,52),(0xe588dc675ec5b22524,22,34),(0x2d090f0f299c349a,22,39),(0x2f01ba1958612499458,23,34),(0xc82e1f4ed9a96d97d6,23,45),(0x546f151c81ad2e73d0,23,50),(0x54b262737997e8ee1c,24,24),(0x793eea0edb58753fc,24,34),(0xd862a68f3e3d4f806,24,39),(0x4a106db3c5a82ecb0,24,40),(0xa6866fc0ffb3f529ca,24,45),(0x898b67745cfe5009b4,25,25),(0x51e58a7424fd8b9144,25,27),(0x3c04ed6a4f69fa9ab4,25,37),(0x12a053c4bae2072d94,25,38),(0x10044e4c8e0e13d63c,25,42),(0x87e4193a7cee416574,25,54),(0x2de3f49433c6079b96,25,55),(0x42d83ae8ea48391205c,26,34),(0xef7686bc6cb86304ba,26,51),(0x6370349407afeee88e,26,53),(0x170b4297a1433963f00,27,34),(0x86eb4c8dfe54d52ba,27,39),(0x1ea9aa4e48280addc8,27,45),(0xd036f2eff038baadc,28,52),(0x13c89ffa517e01737c0,29,35),(0x954cfc49c262baf1c,29,39),(0xca08f7af1f94aa55e0,29,43),(0xdaa392ff9b6e41982e,29,51),(0x27fc83eae3cf739114,29,53),(0x17149d569835e829bdc,30,50),(0xe8f9f026fa19183b80,30,55),(0xde4cefcad87c6f0f14,31,34),(0xc54fa69653385ded4a,32,47),(0xec21df4471a5de2648,32,50),(0x16a6058a11b3bd01396,32,53),(0x19146cec63be0ffa0c,33,34),(0x517213f9aa58e26a16,34,38),(0x8c461c6cdcd25d1668,35,52),(0x2378a57eb66698b87c,35,53),(0xbf55690e726ea614a,38,47),(0x4b579bc27e0c579e6,38,50),(0xed67c8962c613d751,38,52),(0x137d66c82d1c34441f,38,53),(0x464fa75b1f80c5340,39,46),(0x23713a10530748817,39,50),(0x5d82eae7df03febec,39,51),(0x8fbace3ee9db6f564,39,54),(0x1ebba5cc8a0ce5cd,39,55),(0xda57b1e8613eac893,40,45),(0x53cb8d38ea1910093,40,47),(0xe909e3893eee04cd0,40,52),(0x3edf6329cd782382a5,41,50),(0x232ced0c671532d6c7,42,45),(0x12a1e6f36454882484,42,52),(0xf1fdc0632e4df02db1,43,53),(0x22787b3f8d5dd1b1753,45,45),(0x32233f844f9ebd185f,46,53),(0x66cee613f25aede28f,47,50),(0x18952479e3690fe05d6,48,52),(0x1e0b6f45b242426157,51,51),(0x4156c15b60dbd9285d0,52,54),(0x764315016511f91f5,53,55)]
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
theorem conclusion : AffineWireTree.Solves t193 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N193

namespace W113Vega13.C00.N194
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t194
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t194.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1dcdc51ca0017b23d4df2,0x110101000112,[.raw 2 0x35ddfd7 25 0x193605351e3405330a311e2f0a230221041f04162d15013702]⟩,⟨2,0xb87a1778a594f04adb6b8,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013702]⟩,⟨2,0xbe02bd089ead659bd3f1c,0x110101021000,[.raw 2 0x35ddf7f 22 0x13202412f01293c230a221a1b321a02190e0d018211]⟩,⟨2,0x36be2afc1eced9110f516,0x120101011000,[.raw 2 0x37ddd7f 17 0x13202052f0a22021b04160215020d0f0d]⟩,⟨2,0x12533b2f8c3569cb5a7014,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,0x2978edab9da05f649afa,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013602]⟩,⟨2,0x4137ba8cd61b18ed15ff6,0x111211000011,[.raw 2 0x3575ff5 8 0x134020704012c02]⟩,⟨2,0x3ca159310ebee8e583a6e,0x1001100111002,[.raw 2 0x1f5f57f 10 0x1370134012c06013602]⟩,⟨2,0x1c22ecd297b4d37d13fd8,0x110101020100,[.raw 2 0x35ddfdf 14 0x1360132012f0209080137020104]⟩,⟨2,0x5338aa9837817c6e08fb2,0x110101001210,[.raw 2 0x35ddf77 12 0x1310201370136012f020908]⟩,⟨2,0x68c8bd0c44c3c29915784,0x1001010111002,[.raw 2 0x1f7757f 25 0x13702193605351e3405330a311e2f0a230221041f04162d15]⟩,⟨2,0x21d2dda52cd436cd7bd28,0x1001010211001,[.raw 2 0x1f77d7d 26 0x13702193632347d3101af2f042a012702ac233c1e321d02ac13]⟩,⟨2,0x1cb7b9d4c16534f51eed4,0x111101000012,[.raw 2 0x355dff7 10 0x1340201370136012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t194.length) := [(0x141cf3a0609f472e8b6868,11,26),(0x965cc57f63c9e33690464,13,22),(0x2aeb8ed182ac7145bb8b20,13,35),(0x33e95136343facaeec18,13,39),(0x2397ca5019b182fcd1b4a4,13,49),(0x30ab76b4448c12b0168e84,13,53),(0x1950c6c3057346f1066b8,14,14),(0x71f13e913de67c9168ed8,14,16),(0x3afdbacea539e99d809a8,16,26),(0x5e2398f26bdc4d20c67024,16,35),(0x2838738e4e39572b88ede,16,48),(0x1637d36076388ed78742ae,16,49),(0xc9e5c387f6d1e34c53b80,16,50),(0x697c3b8093288240c6eb0,16,51),(0x10927b7d7f678e5b0501ba,19,43),(0xceff52fcb2925e19b446c,20,35),(0x27cc4ad5c3abf1f133ba,20,39),(0xc1911770d9a1880729b40,20,43),(0x84858d4f54e5f49a4448e,20,45),(0x250bae79aa3855eda51cce,20,50),(0x98e34d51956c0807d2754,20,55),(0x10f05fed3a435d6f51e1e8,22,34),(0x1367c6b400c39d6e14b2a,22,39),(0x37422b1d2077017c786794,23,34),(0x7d5c44532ede9f18ae48,23,43),(0xdc90a20cb450f237a8822,23,50),(0x9b724e68f6cb67db8cd0,24,39),(0x5ed0e34c29ee611de36b6,24,43),(0x93e4b1364a9725ba269ae,24,45),(0x815a92e2afab57342666e,24,55),(0x14d152c9dea5a3980c1f30,25,27),(0x2f3966fb0104cee2d5e4,25,38),(0x144085c8033a43521c1d6,25,39),(0xb2216e0680b7f64bcdf6,25,41),(0x4b11b43c690b92d551c,25,42),(0x13448d8d9fefa722f3aea,25,54),(0x3e580362b56d9bcab57ea0,26,34),(0x121304e36f251ac44f3d98,26,43),(0x9f2de5486fe9547bbaa9e,26,53),(0x19d017e2197566be9a316,27,39),(0x113e5fc1c4eb3c3db7463a,27,45),(0x221e96276d473d1d0e7470,27,52),(0x319b7a6a1c28337ed585c,29,35),(0x4a1e0ea7c48a7bc329714,29,53),(0x2e707fa4e4c837983263c,30,36),(0x1b72cc543aeeee92c8ba,30,39),(0x13c040ff2f25b2b13c5a06,30,47),(0x17f405fa1204accdbfa648,30,50),(0x943a50ecea850faccb3bc,30,52),(0x50c07da7b32af21d8c68,31,39),(0x53b26497647711fb8ee78,31,47),(0x20d7bcee8a9d48ac8d2a,32,47),(0x1d17b21fa92248c846fbbc,32,50),(0x1d6c7652c23f29db484e88,32,52),(0xb6d6b53db3afcedea5e9c,32,53),(0xe33dd25be6f61538feb30,33,34),(0x153d91fda2bbc1dca0ba3e,33,47),(0x89d5f7030a111bcd963f8,33,50),(0x6ed347a5be6904dc0a48c,34,38),(0x27b57c0931d397ed6819be,35,53),(0x19f0fd4bac225c7ae956,38,39),(0x44200c53169b646b6a9a1,38,47),(0x25c67b631e3200f3dd90a,38,52),(0x13982214b5cb5bd6decca,38,53),(0x11468145154e558d58,39,40),(0xe1c9679a5d72d9a06f43,39,46),(0x5ca3f94539a7d3d7b3b2,39,50),(0x367b39a49f4bbe3b196a3,39,54),(0xe20fcdfea07f79792833,40,50),(0x394c7d651f4ba0d2888fb,40,55),(0x2b8952389412fff8a8,41,49),(0x1fb0dfa9a6d77b39e871a,41,50),(0x1d8ac0ab72720d5744fb8,42,52),(0x114447e6073227146c5f,42,54),(0x926f83d4e545ef5a43f65,43,53),(0x464c1c8f3889ee6954352d,45,45),(0x1456814d6ad60598123f96,46,53),(0x10da0b5b4d3051e2fbd396,50,50),(0x19f926ede15b29ace2588a,52,54)]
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
theorem conclusion : AffineWireTree.Solves t194 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N194

namespace W113Vega13.C00.N196
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t196.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x108966d3449a72294d8fc,0x110101000210,[.raw 2 0x35ddff7 25 0x1360205330532052f052d0a23021a021902180216020e0a15]⟩,⟨2,0xf2904c3caaccbe54ac4e,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c022d3519330f320f2d142b0a230421081f021d021c0e191e0d5019]⟩,⟨2,0xe70305aa55c2abf88d2,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c021e35143305320a2d0a2b0a2302210220061f021d0819140e3719]⟩,⟨2,0x434f99e092ad7d59a78e,0x101201011001,[.raw 2 0x377dd7d 10 0x1330201350224020c06]⟩,⟨2,0x15a4b253b838c3e2dae6,0x120101011000,[.raw 2 0x37ddd7f 39 0x1320204bf3508fe2f04bf2d0e2a332903c223322001e61d02981a07ca1601e61502f20e1bf719]⟩,⟨2,0x4afdd019c53e8bf6c7a2,0x110101021000,[.raw 2 0x35ddf7f 28 0x132021435372f142d142b02290620081d061b381a1019160e019117]⟩,⟨2,0x415e9d054fc71d595f6c,0x102101011001,[.raw 2 0x37ddd7d 8 0x133020135020c04]⟩,⟨2,0x744d50d14c712019b3d0,0x10110200110,[.raw 2 0x3dd7fd7 12 0x13502240401330223020c06]⟩,⟨2,0x544263338262ba51cc6,0x1101001211001,[.raw 2 0x177dd7d 12 0x1330223020c060135022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t196.length) := [(0x31bffc22d433f3e374ed8,3,13),(0x33361aefcb6417d0a81c,11,22),(0xc29ea1ef48d5ced5d344,11,23),(0x1bff0cb187655eef82730,11,25),(0xa6b36f4f6e555c6dbf44,11,26),(0x61af391af1691ae11390,13,25),(0xfbebd62c485786dc0df0,14,16),(0x6aa351ccf06eecddb3a0,14,18),(0x16821262c0c5e7b7e438,14,22),(0x28b507faa1b884710f2,14,40),(0x3516c57e8bec502c96b2,14,52),(0x4a8c17b0ae59da8301cc,16,24),(0x8c129e77c693927f0958,16,26),(0x590645a66b861ddf0e918,16,35),(0xd43712b2f9ecb03508fa,16,45),(0xdca5063ce9474235de90,16,50),(0xaf91d3f37a84eaf1549e,17,47),(0x6b1395fdc02bb53831d8,18,47),(0x21831b68a928dd3ee8470,18,51),(0x1b581052a235ab5cf7d04,19,35),(0x11aa569f13ab0a0298676,19,45),(0x79a86b581ffe658eae04,20,45),(0x1bb742b57c7be394900f2,20,50),(0x64395607cd3ee388456,21,39),(0x2275aee64580f87227d22,21,47),(0x9cf72e3706c49b54ce4a,21,52),(0x1f611303daf617c820c4,22,24),(0xce9ac080f3a5af48460a,22,53),(0x7c4a33d5e8a10d15d94,23,39),(0x4017c23ba6a7cdc37596,23,45),(0x13a917a07e05a61b447e6,23,53),(0x26c4e45a7ac548463f7c,24,24),(0x2a1eb172f2c0e8a42f6e0,24,34),(0x1ab7d5158a3c8cf4daca,24,44),(0x45435c0504ed31c890bc,25,25),(0x141204d2386414aebceec,25,35),(0xa80c81cc43874e8e414,25,39),(0x10e0807a8e12d676b676,25,41),(0xf582885188cc6f138f4,25,42),(0xd848ca8bb0fe30b6fca4,25,52),(0x206c247c4809e91fc6ebc,26,34),(0x3f90506422f7c89c2fe0,26,45),(0x9486fc11a09e26252cc0,28,45),(0x426aea168b6d7a29038a,29,50),(0x1358f9eabb5a8aef4a750,30,50),(0x14c4a8a693f93ae4e8b14,31,34),(0x5c80e1b985d1beadea10,31,43),(0x1c05ac24ca329ceb7126,31,50),(0x1049469725e49b58c669e,31,54),(0x12e87b26c8e10b6cfd548,32,36),(0x5e1b6b1a57bcb3b16d24,32,47),(0x5dc5c4992150eca06d44,32,52),(0x1a2d4e0f52f3486fdec4,33,50),(0x2d60e795454b386a1322,35,39),(0x398a71827a12bf3e019e,35,41),(0x296e71188cd94aaacce26,35,52),(0x87fd3002dcc441946fb6,36,53),(0x1631ccc569c251969518a,36,54),(0x12577bf71788a6fcf1de,38,52),(0x3e7f688ed1e5471be,39,39),(0x13a91be53eab3a333e7f,39,47),(0xa790b6631fc7acd6e30,39,50),(0x4cfd47d99203e083f40,39,53),(0x2cb5af4baff6722b536d,39,54),(0x27f2bdac011833661a31,40,45),(0x10435005b9222bf029b8,40,47),(0x157b9f582d50e40e5228,40,51),(0x971839fc63ffca3b682,40,54),(0x3b71c141cdd588be1cd,41,45),(0x6662efcf18414d74dcf2,41,50),(0x6e249fd515341ce5ca0,41,51),(0x18d21e980f828d3ae533,42,45),(0x1043fedcd31e4f1c136f,42,47),(0x3c7d4295486d721b82d,42,50),(0x182c4473a259a14adb90,42,51),(0xdf66e5309f21d891e6f,42,52),(0x1a92bb4a3ee38e54e47c,42,54),(0x38647c489c6bc79dc9c6a,43,44),(0x1ef7167255ecd331da31e,43,51),(0x150fc196cfeb19e6a5ab8,50,54),(0x304c0b646e8b444c8ced,51,51),(0x35d159014294f7b5e595d,52,53)]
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
theorem conclusion : AffineWireTree.Solves t196 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N196

namespace W113Vega13.C00.N197
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t197
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t197.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x9cccce98e6cf514243e2,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013602]⟩,⟨2,0x1230dad53a313512e1c00,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c021e35143305320a2d0a2b0a2302210220061f021d0819140e3719]⟩,⟨2,0x1af16969291aaf2fbfef2,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c022d3519330f320f2d142b0a230421081f021d021c0e191e0d5019]⟩,⟨2,0x10f2148b3b467f2a442dc,0x110101001210,[.raw 2 0x35ddf77 25 0x1310219360f350a33192f0a2d052b0221022006190a0e1e15]⟩,⟨2,0x2fa346dec50d925bc5b8,0x110101021000,[.raw 2 0x35ddf7f 28 0x132021435372f142d142b02290620081d061b381a1019160e019117]⟩,⟨2,0x63111dc488f653cf1e98,0x120101011000,[.raw 2 0x37ddd7f 39 0x1320204bf3508fe2f04bf2d0e2a332903c223322001e61d02981a07ca1601e61502f20e1bf719]⟩,⟨2,0x6f359a06934add3ef250,0x110101020110,[.raw 2 0x35ddfd7 23 0x53505320a310a2f052b0221021b0219040d0f13013602]⟩,⟨2,0x9bf6ea39e96d729c8684,0x102101011001,[.raw 2 0x37ddd7d 8 0x133020135020c04]⟩,⟨2,0x579b3c1031952880e0f2,0x101201011001,[.raw 2 0x377dd7d 10 0x1330201350224020c06]⟩,⟨2,0x9f9770ea836cd1ccba88,0x1001010211001,[.raw 2 0x1f77d7d 33 0x136021935193419327d31642f192b042a012901c8230a1f141e141d0a1901c81b]⟩,⟨2,0x540b8380c22a2364a9ce,0x1101001211001,[.raw 2 0x177dd7d 12 0x1330223020c060135022404]⟩,⟨2,0xc2f43231ac9b476d3f9e,0x10110200110,[.raw 2 0x3dd7fd7 12 0x13502240401330223020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t197.length) := [(0xa5e95d59c3e371a79162,6,39),(0x7060f49dbdc7849919f8,11,18),(0x1661a729ef2762e8a102c,11,25),(0x2d92e7951bb117589d0c,11,26),(0x205c975b80ca3208bca30,12,14),(0x833d11ea7681ad6ee260,13,25),(0x205c975b80ca3208bca30,13,35),(0x24202e6d1979ada7bf30c,13,36),(0x42f642d0fc884bee5a1a2,13,49),(0x26a8139e4482cdcf43de8,13,54),(0x1ff932a276579b8b32068,14,16),(0x17ca9431e25c9412d3058,14,18),(0x113991a571a1f5ec05ec0,14,22),(0xaaf5b87467518196fa0c,14,44),(0x343cf17c450ff9a7529c,14,49),(0xb4f49cb98f48ed658fe0,16,26),(0xb324e0c694116a82dba8,16,31),(0x83812a584e774cb35ebbc,16,35),(0x3f48c26630fef1ebdca10,16,50),(0x9d4059f7a41bfc2c06a,17,47),(0x379cd2cc4350ef37ff766,18,43),(0x13dce0dfd242f4c4e0554,18,45),(0x18864710fff20f751a1e,19,50),(0x1da4df062d38068a57d9e,20,45),(0x22a516a55a26ffb79dc72,20,47),(0x462bf46d68d4927457ef0,20,50),(0x25084c7e3bc0c41fe6820,20,53),(0x7bfbcc39797acdea9edc,21,47),(0xc6185aa9862909baf838,21,52),(0x251cd50a3d9cdfba0be6,22,45),(0x1b4b6de3e3ca7a8f1e2ba,22,47),(0x14f7757cae26cab67633c,22,53),(0x61c5491c21c3af66c922,23,43),(0x1f2785f20eeec5df73b2,23,45),(0x7af2851fa219692d4902,23,47),(0x46ff83192f275f102564,23,50),(0x36ccd0dfc8a9a0991a8,23,53),(0x481353b8a92a84172a180,24,34),(0x6fefd9e099d2aa418be8,24,35),(0xc9674845765e2a8b7582,24,54),(0x52e8f1b405253e49c6,25,39),(0xd1808b8f5c520dbe6f2,25,41),(0x3e0677e0953f4a778c50,25,42),(0x17ee78b074f78e608c5d4,25,50),(0x13995f62444371bd18e28,25,52),(0x66ea11d90a4f73d88ec24,26,34),(0x38b0b6e1536de65b83c,26,43),(0xae89fc32982fdac21fc8,26,47),(0x513d7dfb788472c8cfdd8,27,52),(0xfad656ea32a62a7ded92,28,47),(0x31125f15fd69b23e9724c,29,35),(0x1f2c2ed6c3f6e4b94f85e,30,50),(0x21f92245acf145cfabd2,31,39),(0x36e8dbe397ff92a815dc2,31,43),(0x2969a048316e467ad3d98,32,36),(0xe47f8b78c6659e5deb42,32,47),(0x2a15bbc69cae72e063bcc,32,52),(0x2f3d7a777623df99d5b80,33,47),(0x2aef664103b4c365e603a,33,50),(0x7a6aea6a540e2abe7bcc,35,39),(0x846faf0b62c97ae61a68,35,41),(0xf4fabe092a74e5c3e5826,36,53),(0x5085e4b2f481565ad022,38,47),(0x2644c36f564f404f5b77,38,52),(0xbd0568209c9b1c06c3,39,39),(0x654991fd148ec591b53,39,45),(0x5ef0b14eb37f06ff8eeb,39,47),(0x1ff5b806dcd2765f371a,39,50),(0x2ce638d6589636950ba9,39,51),(0x6c94228a60a56ccb7e22,39,53),(0x21c39e020caced462590,40,45),(0x7de71af05fbac5be35ed,40,51),(0x5474aaae1b8ff76465fd,40,54),(0x9c903b78430ff7557a4b,41,50),(0x33a6eb6950a53141dda3,42,45),(0x249dd6436a2e218f6cfc,42,47),(0x8b34eb9734aed97607dd4,43,44),(0x2f01a5e26106eb7e6afdd,43,51),(0x301f114ea28d1df5c2c49,45,45),(0x1b0668912695d23447f35,52,53)]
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
theorem conclusion : AffineWireTree.Solves t197 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N197

namespace W113Vega13.C00.N200
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t200.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x8071c50082cbc6ae53f4,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13602052f052d021f021e021d0219020e0a0f]⟩,⟨2,0x1a2e29713ca23d6b928,0x110101021000,[.raw 2 0x35ddf7f 22 0x13202412f01293c230a221a1b321a02190e0d018211]⟩,⟨2,0x8cc4f439355c8a823692,0x120101011000,[.raw 2 0x37ddd7f 17 0x13202052f0a22021b04160215020d0f0d]⟩,⟨2,0x734c108c9c29ce6d1af0,0x1000010121100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,0x9ce49e5058139b879b74,0x1001100211000,[.raw 2 0x1f5fd7f 21 0x13602052f052d1423021f021e021d0219020e0a11]⟩,⟨2,0x30319420517d8d2da948,0x1001210110001,[.raw 2 0x1f775fd 23 0xf360a2f192d05250a22041d0c190218020e1913013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t200.length) := [(0xb7151ea04a7ba549b834,1,16),(0x1c576973b7e84dd2cd26,11,38),(0x8f7e1b285c869e4ec14,13,22),(0x351fd78034cfdc1429490,13,35),(0xad15f3eb9d7b140265a0,13,51),(0x1036e31f38f452aad18da,13,53),(0xd779cd7af10397e5225e,13,54),(0x26f8bf72b27176e8d258,14,14),(0x1cf008a0c4813f6d5cf0,14,22),(0x61d8aaf75ae3577e508c,14,35),(0xadc8e5e0e7aa150a384,14,39),(0x163cf1a74eba53df5d66,14,52),(0x2ac5fc8200f2fa799048,15,25),(0x2ebff3cacdac075e16a8,16,22),(0xe5b997daffac5510810,16,25),(0x489b3a654ce0e3635940,16,26),(0x999517d43ef42563fbe6,16,50),(0x31905362b240b9427984,17,35),(0x61dc53ae2f4a1ee03c9c,17,47),(0x97f42971a7f9cd1f84d4,18,34),(0x20e4ce2798b96051d0da,18,47),(0xd009de58643dba8957c,19,25),(0x3b2a935fdaa516808d94,19,29),(0x47c1a94a2a3bc957838,19,34),(0x107f20378f11e77e3b7e8,19,35),(0x75306262251608a568da,19,50),(0xbe23511e02d2a8ce77e,19,54),(0xaa843a25655a965a6f88,20,35),(0x1259ec2ddff08a4fe15c0,22,34),(0x6d13e58a5837759ba6f4,22,53),(0x32cc366bf578aacaabc,23,34),(0x1ab5c78336e63ff7c843c,23,35),(0x671b3fbb118b50a2b2e0,23,47),(0x2cdd58d40220fb60c1d8,24,25),(0x14014125f916946f12e14,24,35),(0x13cda7cec0a8577e1d7e,24,52),(0x142f62815116f84139f8,25,26),(0x7901d8bcb02718228c24,25,27),(0x446107ce7cfe7941cd8,25,30),(0x44cb943afaa822fd13a4,25,31),(0xdf5d4ca147baa273364,25,33),(0x3d4acb0e3285026c76a,25,41),(0x7f769b95b8abb5261d6,25,42),(0x4beca76b62d33f5989e8,26,34),(0x10b8f415408f3d055e3c8,26,35),(0x82bfe63db1774da8591c,26,52),(0x116f2d9aba9f8233c9d26,26,53),(0x5c0589087a112949d20,27,27),(0x2f90d04605d3a9aba38,27,39),(0x3895671d6c840c392e9e,27,45),(0xf316de15e79e7ba4164a,29,49),(0x175ad2a229b876354d070,30,36),(0x7fb1b60ae5842d1a4e4,30,43),(0x5211d8c47363c937045a,30,50),(0x6ac898766195906b1920,31,31),(0x2a3b438357cee6be1de14,31,36),(0x1245f88ef0fdc525c703e,31,43),(0xd04aecff5e3157c6d5b0,31,52),(0xa52ccc6a5f9e3fbe0ab4,33,34),(0x2e60d871c4710d2a643d4,33,35),(0x4c5c318f27f3a6a4ae72,33,47),(0x118bb8fc91afa48a3308c,33,50),(0x6040af53a7c56ba106d6,33,53),(0x29e08c3b1cb52dd369ba,34,39),(0x3de10802e06884e57cba,35,39),(0x3fad7236882525bc3870,35,42),(0x32d845d95c5533ac445,37,39),(0x17609b8a3ec52d6e1bd4,38,52),(0x15234136124fe9e0c126,39,47),(0xba163bbfd4cb7501121,39,50),(0xc9456e2b1894bc87c73,39,52),(0xb63f9df51348f673862,40,45),(0x145f8335b3777f42b527,41,50),(0xe48d702fdf6fb53237c,41,51),(0x8f1f0746cfe61f5b4fb,41,54),(0x121f640bf3163b234dbd,42,45),(0x984dfb9e8c46c2d721,42,50),(0x11076d68dd71096828961,43,43),(0x58930730a9eac5878430,45,45),(0x3cf97a64a8f37a1f569f,47,48),(0x1223243cf9177bca7f9f8,47,51),(0x6ef14e8b6126d2909a36,50,53),(0x3ad7841f2624e638e0f5,52,52),(0x100272941bf1d8ceb0199,52,53),(0x3ae74c057a0f829801,53,53),(0x13b5a7291ce351cce713c,53,54)]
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
theorem conclusion : AffineWireTree.Solves t200 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N200

namespace W113Vega13.C00.N203
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t203.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x19f8d20dc63d14a83b68414,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,0x163c8ff78be64cecbabc6d4,0x110101021000,[.raw 2 0x35ddf7f 22 0x13202412f01293c230a221a1b321a02190e0d018211]⟩,⟨2,0x1ebfd6f7e6993df18c42e9e,0x120101011000,[.raw 2 0x37ddd7f 17 0x13202052f0a22021b04160215020d0f0d]⟩,⟨2,0xc1c0d00fd93d6abf3c3d24,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13702013602]⟩,⟨2,0xd2e76f01f43371be0526d8,0x110101020011,[.raw 2 0x35ddff5 23 0x53805360532052f041d0219021602100a110134020904]⟩,⟨2,0x93b2d3aac01a01d7777ad6,0x100101011002,[.raw 2 0x37ddd7f 17 0x13802052f0a22021b04160215020d0f0d]⟩,⟨2,0xb807a15e9ac1452fbf0f96,0x1000010121100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,0x23963ccde78dde24fc4450,0x100201011001,[.raw 2 0x37fdd7d 25 0x138020536142f05250a230a22021d061b02191014040d2815]⟩,⟨2,0x73aab37f796643166fbcda,0x1011010120110,[.raw 2 0x1d777d7 23 0x5360f34052f1423081d02180614020e020d0f13013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t203.length) := [(0x93939f9858cc254852fdf4,9,40),(0xbd14a198ea69187c4cba90,13,22),(0x65b6205d0a05aece66de94,13,25),(0x2d22e4c1115a3927c807be,13,39),(0x11b40fa140a4f8a17b2da2,13,44),(0x1e713009e231d9b085ba940,13,52),(0x29a4cda3fba70a51a47e15c,13,53),(0x3c1003228edd1fb65cf478,14,14),(0x88d7d859f3c93a30768ef4,14,22),(0x6da6b4cd8007d71eff02d0,14,25),(0x494a281e8892ee904b97850,14,35),(0x17a58c17fa489158a0c408,14,39),(0x132bd5c9473e0b3a06c068,14,42),(0x7b38a8bd1d73d5c62865d0,15,25),(0x30744bc0eafc59fbfbf232,15,56),(0x1c3a84443304ea1a7d6a9b8,16,26),(0x4541591646ef362cff6430,16,30),(0x24d38ceb19ec0bb23f7d44c,16,49),(0x22e073623b5ce155cd57a42,17,47),(0xaf8991f617bd703879eeee,17,55),(0x7536134c470eeb60897fcc,18,29),(0x5a1e326dd161a9af53475c,18,55),(0xfadcfbfd198b1766e40c48,19,25),(0x21f6698650a2d2d42b10b1c,19,35),(0xe91b8219aeccbea58181e0,20,34),(0x383716a710bf51143e64424,20,35),(0x6fae85a3b4d4ecfe78bb6e,20,45),(0x2c3915411e20218d53e2094,20,50),(0x2279d004f46f576f5d7f6e,22,39),(0x8fa4e4e830d08c4d81f6,22,40),(0x6448abb704959ae295aac,22,42),(0x4d2f14be72d65fc3fc95930,23,34),(0x1cc97c45a1dc687ee4fc598,23,54),(0x4c9e19c3b10f1bc2fd2f30,24,24),(0x291860958d59a98ec8ceb5c,24,25),(0x491922f40bb36caf4cbf04,24,27),(0x20981bd92fc24eb0efb714,24,39),(0xc889586efb662d2addb238,24,45),(0x101a6e2d30ff414aef8c160,25,25),(0x50446ec2235897ca304b90,25,26),(0x1a706161dd40e3998d2a6b8,25,27),(0x23e606967aac87a947d610,25,42),(0x1876f06f97f3a500c6a07da,25,47),(0x2a0fc14883e962b6ce3c012,26,43),(0x42cbeaa9c22d95abff6eeb4,26,55),(0x41f835700bef4f36700a49e,26,56),(0x3e8478427fa39b02bc3e1c,27,39),(0xf3c4e5fbecca89b5386d0,27,42),(0x1ba255826bd0c81a4581bc4,27,45),(0x1572d9dc3c1e535cd22fa4c,27,47),(0xeab071358e804e8d53fd4a,28,47),(0xe7259f96ecf568242f963c,29,29),(0x34cc8ec38480c649d83dae,29,39),(0x18d871f5462e9fb09922e50,29,56),(0x2151c7970035ae2e678b81c,30,47),(0x249a2ee18f6de2a3935b456,31,43),(0x129d4c017ef071cacf2501c,31,54),(0x225f349e6b2137f65dc1fe0,33,34),(0x1ef939c88e172255ef917fe,33,50),(0x25ff7683730b9c2bef50082,33,56),(0xc880b203f0c7f9f23ed344,34,39),(0xc6ec290f8eb54088fc0d48,34,40),(0x1e33c8e0335968fd3de13e,35,39),(0x68b96fa39529aa4d38f270,35,41),(0x7847995faebf55c488f0fe,35,42),(0x2da5421410431c6b4a7231e,35,53),(0x6f3b3830e31cae9a75676,38,39),(0x6784a07dd5ed9cceb6d4fe,38,47),(0x1d27358a2c63c84e718cf2,38,50),(0x441f7cd19fdfc59b1594d2,38,52),(0xf3079f1b59b0b85d671de1,38,56),(0x15ca4669f9355b8234eaf8,39,45),(0x2a6c26a3d9bbeba8fa6402,39,46),(0x1b11f6db2186899ef614e9,40,45),(0x68badd8cebe31ef0d65544,41,49),(0xf9438576e55b7ed444f642,41,50),(0x3de33c6997da7c60847171,41,56),(0x10183c82b1e3b8cf734f3,42,42),(0x4a315a666ac383030aa3c,42,45),(0x8d715a53644578bed5b69,42,54),(0xd22f0234216c1c553d4361,43,53),(0x83f95d4c47d988a0ef05ad,45,45),(0x23b83568b8544697fb66d8b,55,55)]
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
theorem conclusion : AffineWireTree.Solves t203 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N203

namespace W113Vega13.C00.N204
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t204
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t204.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x4194104f3a4ca8963c,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1380133012c06013602]⟩,⟨2,0x5c7c4af9dd97a02552,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201380136013306]⟩,⟨2,0x6c76564e76c0f3b538,0x110101021000,[.raw 2 0x35ddf7f 22 0x13202412f01293c230a221a1b321a02190e0d018211]⟩,⟨2,0xb7d4cb875947306832,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13702013602]⟩,⟨2,0x41884cf61e5af6b0f0,0x110101020011,[.raw 2 0x35ddff5 29 0xa3605350a32052f0a240a22061d021902160a01141501380134013306]⟩,⟨2,0x4d4c4376e988f83ebc,0x120101011001,[.raw 2 0x37ddd7d 8 0x132020004013802]⟩,⟨2,0x8f730214a2f398ce70,0x102101011001,[.raw 2 0x37ddd7d 6 0x13302013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t204.length) := [(0x39c18b8b7abdfee2060,1,1),(0x762aa7d84bbe8997fe,1,43),(0x20b3c0b372207b90028,1,49),(0x229377063fe34c91fee,1,52),(0x7ea34442121b5b27c50,1,53),(0x22e7e5face0bc3e5b68,3,54),(0x486fbd7e0a75d025032,9,47),(0x2467e6e1559d577e93e,13,51),(0xe90d1e6dee69442f20,13,53),(0x514037e2417c2cf62f8,14,35),(0x24e28e781f5442c8528,16,50),(0x29c33a38a6d4fa89aa,17,47),(0x612148aba17d3db39c,18,35),(0x25ab37ba73c685eec,19,25),(0x1173e36f8a65b844162,19,50),(0xe65dcb9c30d519a354,20,25),(0xdb50c84ecb2af2b35c,20,34),(0x883080cebb213da0ec,20,43),(0x1b825c4f4da54096ff6,20,50),(0x11f912b8bcf66e80a00,21,47),(0x11231d21bb3f4c4ab78,22,34),(0x12d14be5e794da77418,22,35),(0x539ac5a729e34dfd6,22,47),(0x320557c05e7a3b1fdc,22,54),(0x1e0f13a0d7aaed6bc82,22,55),(0x97933fbc9d4865a9c,23,25),(0x1952ff9210eee369876,23,50),(0x4d8cf0fc292f3431ac,24,25),(0x4c5b0d38c44df2e3c,24,39),(0x735ec2410f8ea36dee,24,43),(0x19aa1d196a3e942b98,25,25),(0x9557f68cf3d499742c,25,26),(0x385d551d853a8dff64,25,28),(0x3a9a86f96366b76438,25,30),(0xc6b1c790596bb422e,25,41),(0x185be4901ff03a82ca,25,42),(0x209daa2d42dc99c1086,25,43),(0x5179d6fbe675f23fc4,25,48),(0x1e577ee0205258c8448,26,34),(0x1492e63af36654fb60,26,43),(0xae5dae88e9725abbe,27,39),(0xecc424a0432ce4dcb2,27,51),(0xbcc00ae2ea941a4c78,28,47),(0xdaaded49ffa431da58,28,50),(0x27374ff7db7cbbfab90,29,35),(0x7485c19424b6a8bd00,29,36),(0x45f70f7798e100170,29,39),(0xb91437d2bdf69fb4c4,29,50),(0x7046d0b48094287b7e,29,53),(0x29ac31a655db69a326c,30,34),(0xa163a69a624cd05620,30,50),(0x17258b1fbf858010dc2,31,43),(0x1f0e30a08828f198da,31,45),(0x43129518cb80a8ef90,33,50),(0x174200cacaae90c4152,34,46),(0x2484dea8080c1d47f84,34,49),(0x25e73783aa7001e8a6,35,40),(0x101d679cebb95c6e95a,35,47),(0x164c51f3acf1a25d8ca,35,53),(0x649afe9fa116989e4c4,35,55),(0x944872d0d020077bd78,36,43),(0xbb69c7c2f0fcee2ad28,36,54),(0x532a217161b82790,37,39),(0x23e74b878631aca9ff5,37,51),(0xeaf38974da01c0644,38,47),(0x582066864edd97d6,39,39),(0x19fb56499725d35cd6,39,45),(0x127d0e06ea1e8c102,39,51),(0x1f658e8e0127425ebd,39,56),(0xfbac57b0758b2098e,41,50),(0x9c1758e0fa70bb5e6,41,51),(0xc94239e2a6a0a4d29b,43,43),(0x8037ac3684d0d7e5309,43,51),(0xc259726754f98db81b,43,52),(0x4d014c291a01f133038,44,55),(0xc6d2bb35a1ffe52e29,45,45),(0x3351d51c7fed18f8b,46,47),(0x1411a7d09bfbae1a8f9,46,50),(0x2794dd5260bad12148e,47,48),(0x197aa78ffb0a4562d39,47,56),(0x11f2a63c7c16c0a38fb,49,54),(0x18e4408a7e35eef76a1,51,55),(0x1944c8b375c8fb2fd5a,52,52),(0x45acd314214a49df7b7,52,53),(0x2acf0e735a4601661c6,55,55)]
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
theorem conclusion : AffineWireTree.Solves t204 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N204

namespace W113Vega13.C00.N205
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t205
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t205.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x34d91c19e11a2dde,0x110101021000,[.raw 2 0x35ddf7f 22 0x13202412f01293c230a221a1b321a02190e0d018211]⟩,⟨2,0x87f11ffad731a2c0,0x110101020011,[.raw 2 0x35ddff5 27 0xa3705360a350a32052f142202210a1d041904101e150134020904]⟩,⟨2,0x988062331a536c0e,0x100100121100,[.raw 2 0x37df75f 27 0x12b020a3705350f32052f041d0619041806160214020e060d1917]⟩,⟨2,0x869a8d8d50663532,0x101101211000,[.raw 2 0x375dd7f 10 0x1300201370222020c06]⟩,⟨2,0x257869dc4a7e344c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013602]⟩,⟨2,0xee1b89286b6ea498,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,0x169e636f84642eb74,0x1100100111200,[.raw 2 0x17df57f 10 0x12c020b040137020904]⟩,⟨2,0x16840a91543cd735e,0x101101011002,[.raw 2 0x375dd7f 10 0x1330201370222020c06]⟩,⟨2,0x5c263b6333cbac6,0x1101102111000,[.raw 2 0x175f57f 27 0xf3305320530052f0f2c01270a230a2202190412060d1e17013702]⟩,⟨2,0xa90c636b8763ffae,0x101102011001,[.raw 2 0x375fd7d 36 0x133020386372335373401fa32373102e32f112703862364192a1642154810400d04f11b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t205.length) := [(0x7c0338e79d59d75c8,1,16),(0x1c010de49dccf5b1c,3,54),(0x139cdb665eb59f9d8,13,34),(0xcae4c0b849d05fe4,13,35),(0x1766a03492331794,13,39),(0x46116e71dc835cd86,13,53),(0x4165459eaf1c42ee,13,55),(0x3305ef5e180a298f8,14,35),(0xeb07bc47b51c3ca,14,39),(0x273216065875eb6c,15,25),(0x5b4ecfaf1a2d100c,16,25),(0x36623bb3386a9b3a0,16,43),(0x4537fa0d292798740,16,50),(0xf04b1620019f920,16,52),(0x3d5df9e5d2cb3692,16,55),(0x174808bd36d1983be,17,47),(0xaf2d7286b1691644,19,25),(0x1b151928665e0234c,19,55),(0x107556d8d88e2a94c,20,25),(0x399ff678d46937ee8,20,34),(0x39c0d6d34dc9ad78,20,50),(0x16231a4bac74c44a4,21,47),(0x4c4f33f87f9af3930,22,35),(0x143b841a5b3cf4634,22,47),(0x26af1af6f15d8eed2,23,50),(0xdf6f2638406976b4,24,25),(0x1a9b3b688aaa0314,24,39),(0x21e4a2d312d69c1a2,24,43),(0x2a7b59fe633f82dc,24,45),(0x78a71d8b2bca7ce2,24,47),(0x1f932ca5a0ae726e0,24,50),(0x5d76c2934be40c6c,24,55),(0xfe2e77d98f4ae404,25,26),(0x657c588e05a1499c,25,28),(0x47e94f3f819dc9c0,25,32),(0x1d939c0e98870b24,25,33),(0xe9a8d07e52f8524,25,38),(0x271a59ebfe756b0a,25,41),(0x17e3b0bfd37e7f6,25,42),(0x26d3f2dd75b8077b2,25,43),(0x3613a524c9c92da7c,26,34),(0x1ba32683a36bd6b6a,26,50),(0x15415a9be8df99dbc,26,53),(0x92bf6f8f786bfe8,27,39),(0x18f190914afdb157a,27,51),(0x33d68dbff517d6088,29,34),(0x2fcac53e2fa773378,29,35),(0x9ba39e68ed8619e,29,39),(0x21a03684eb1baa374,29,47),(0x279a58a2755af2b48,29,50),(0x31de9b5228546ef9e,29,53),(0x32135b92695a2700,30,50),(0x2c8e0e45f2b09f144,30,51),(0x2db9bad08ad795248,31,43),(0x2e1e352cd34cd8eb4,33,34),(0x41b4df7ee1d3c630e,33,50),(0xc7362b793d7a3462,34,38),(0x6744652a689cc446,34,41),(0xb59d36475d2c40d1c,35,47),(0xddf9100c5113db38c,36,43),(0x4001dd370292b37f,37,39),(0x4339a3df628aebf9,38,47),(0x55f883580bc7b7f,39,47),(0x47ae00b87dda9b3f,39,50),(0x29cba7c480996c18,39,51),(0x7340594b8b2ce069,39,55),(0x2716900846eaf152,40,50),(0x6350e70b4a825c4e,41,50),(0x133dfdcbb398819,41,51),(0x684bc725bcb4941d,41,55),(0xb3dda201ac0a5ee2,42,55),(0x2ce7f2b1320cfb931,43,49),(0x4c000de2df745d288,43,53),(0x7accbbe14127e8ba,44,54),(0x15ad52b062f8f9648,45,45),(0x3836758b72aae7eaa,45,52),(0x70756b3ea8fc74f1a,47,48),(0x4f9d64a325ff801a,48,48),(0xfcd68588caf9fab8,48,50),(0x5be3994e54e689e8d,48,51),(0x15ad52b062f8f9648,52,52),(0x89f3106ce3d6ee557,52,53)]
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
theorem conclusion : AffineWireTree.Solves t205 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N205

namespace W113Vega13.C00.N206
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t206.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x118ca4069a6e180,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c02143505340f33052d052b0a230220061f041d04190e0e2817]⟩,⟨2,0x1f16f38f9b5a420,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c022d3519330f320f2d142b0a230421081f021d021c0e191e0d5019]⟩,⟨2,0x1760cf57eca2e00,0x110101001210,[.raw 2 0x35ddf77 33 0x1310241352834693301822f412d01283c230a22081a1c1910161a0e0e0d01821b]⟩,⟨2,0x144410ccea657a0,0x102101011001,[.raw 2 0x37ddd7d 8 0x133020135020c04]⟩,⟨2,0xcdb8d532dbaf40,0x120101011001,[.raw 2 0x37ddd7d 10 0x1320200040135020c04]⟩,⟨2,0x154d99e0abf680,0x10210100110,[.raw 2 0x3df77d7 10 0x1350224040133020c04]⟩,⟨2,0x1e1d5334118c360,0x10110200110,[.raw 2 0x3dd7fd7 12 0x13502240401330223020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t206.length) := [(0xb2998df2cb2ea20,0,34),(0x1005b970e16e82c0,3,11),(0x8cdd4a27edac25a,3,45),(0x4abe7422580f800,11,22),(0x1ccc198b3a9cc080,11,35),(0x4e8565f946b26a0,11,52),(0x44214ff9698940,12,25),(0xa9dc8ee4161bb60,12,45),(0x1ac5a421800327a0,12,52),(0x36074a8fdd98540,13,35),(0x17349884b4b8c00,14,18),(0xeb17b7c25ef9c00,14,36),(0x3b5b9eed6c340,14,40),(0xd0eebd77215706,16,50),(0x11fe37ab3413200,18,25),(0x2f93b2398c66f40,18,45),(0x244166fa0c9ec82,18,47),(0xfc2e87ec9519c0,18,51),(0x46c3a64a7259854,20,50),(0x10da61e4a40a3e0,20,53),(0x7ba994cd51a80,21,39),(0x82ce1cc2de420,21,42),(0x14af4e078594360,22,34),(0x1e41f437fd78940,22,45),(0x70611e31bc82996,22,47),(0x66a5300ba4a1900,22,53),(0x234b995f4444c5e,23,47),(0x1a281239a9fc85a,23,50),(0xc3973a5eed0000,23,51),(0x20da1b4587afb80,24,50),(0x51947214c31b00,25,25),(0x6323693ba13fc60,25,34),(0xad8dc46d7283600,25,36),(0xed5002b31f5b1e,25,50),(0x3cd071ac08f900,29,29),(0x41e13037d04a5a0,29,34),(0x5f25f18a5d44a80,29,36),(0x29c63b7cf8ee75a,29,50),(0xd56999bb536e40,29,53),(0x3e73ce249801d0,30,50),(0x27d2580e9c21780,31,36),(0x4f30a79539910,31,39),(0x2663fa7fd36f90a,31,50),(0xb0af15205bd7af0,34,45),(0x11839b619f32dad0,34,51),(0x2441e77131dcc900,34,52),(0x3311ac27a9a264a0,35,36),(0x11fad8f02968b60,35,39),(0x38c03f2ff32c00,35,41),(0x106cd045b976edd6,35,47),(0x1002e5205ed59c80,35,51),(0x16eeb84a94dff290,36,43),(0x115fdc9a19c54440,36,45),(0x12c816f2c01f1716,36,47),(0x287d6a820d761782,36,50),(0x12e7f503646ffc0,36,51),(0x28099e8f5d397d50,36,53),(0xe97a21f2b9118,39,45),(0x3b87d265bedd77,39,47),(0x4b3fc02103f5b8,39,49),(0xcee3dd0447eb38,39,51),(0x180a0768131ff0,39,52),(0x26943e61ca9ba8,39,53),(0x8213774e2d4eb0,40,51),(0x2b39087317ad10,40,53),(0x659c5304e63a35,41,50),(0x3d6e9e4d88580,42,42),(0x55eb9fa08fd00,42,49),(0x24f238374fc3c0,42,53),(0x223ea7672d0411d,43,50),(0xedf53801dbc8200,43,51),(0x61e9f3fe6f19723,44,45),(0x3b6bc6a3f6d540,45,45),(0x328355da0cb51c0,45,49),(0x5e4213afe6cdba0,45,51),(0xd553de24b1668e,46,47),(0x17fc771a1425cb,46,50),(0xc2fe603832ccb5f,47,47),(0x53b0346c11f2eee,47,48),(0xecaa4946a67a7ce,47,49),(0xd7d12809cefdaf3,47,51),(0x2673a20f8744241,47,53),(0x4f8aebebdda0660,51,51),(0x170b2d0899c6840,52,52),(0x43891d33d4fe690,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t206 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N206

namespace W113Vega13.C00.N212
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t212.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x74333681bbad030,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c0205380532052d052b0a23021d0419020e020d0a090a15]⟩,⟨2,0x28c1500c02bad08,0x100100121100,[.raw 2 0x37df75f 29 0x12b020a3823320f2f052d061d021a0e19021802170a160a0e040d2319]⟩,⟨2,0x29905988cba2a04,0x101101211000,[.raw 2 0x375dd7f 8 0x130020133020004]⟩,⟨2,0x21193c111681cf4,0x110101021000,[.raw 2 0x35ddf7f 22 0x13202412f01293c230a221a1b321a02190e0d018211]⟩,⟨2,0x2c9996bd0669c44,0x1010010200111,[.raw 2 0x1df7fd5 8 0x133020004013002]⟩,⟨2,0x2a3da7a67ffe118,0x120101011001,[.raw 2 0x37ddd7d 10 0x1320200040133020904]⟩,⟨2,0x17669aadfe855aa,0x101101211001,[.raw 2 0x375dd7d 8 0x130020004013302]⟩,⟨2,0x16bdd93135a8d10,0x1001010120111,[.raw 2 0x1f777d5 22 0x412f01293c230a221a1b321a02190e0d018211013202]⟩,⟨2,0x25deaebf81258a4,0x20110001110,[.raw 2 0x3fd7f57 27 0x1380214321e2f012846230a1d021c021a061606120e0e020d2d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t212.length) := [(0x1395d3dd6413e156,0,47),(0x53a6ec96d0012176,2,53),(0x3889faf36f4a5d38,3,13),(0x15a96e89fc858064,3,14),(0x50c2af8b6c9d3f9a,3,43),(0x155b1f93faea5e2a,3,55),(0xcdb5d297ab749de,6,53),(0x18d85c92ab60c12,9,52),(0x11ec4c2a111d40cc,11,14),(0x498b424328b7548,13,25),(0x486697f1ce0e5cc,14,35),(0x8735ca3c4f922,14,39),(0x15378a1e728d813e,14,43),(0x15906c991e672a90,14,52),(0x239b0a8d4548c8c,15,25),(0x774f7e261b00baa,16,45),(0x2136f42a9ce427e,18,45),(0x6f07950bf1add04,19,25),(0x190cef91fab9b76,19,45),(0x23a123d4842cc04,20,35),(0x399c96a360d0028,21,47),(0x19a45b1ece5e8458,22,35),(0x1e79a3a61b2a056,22,47),(0x1558b23ad1dfe978,22,56),(0x11bc7f742349cb24,23,35),(0x647bac19c2e28d4,23,47),(0x1077c215f945cf28,24,35),(0x1d5e4d702fd2b48,25,26),(0x8906594a9202998,25,27),(0x23070edcfdc78c8,25,29),(0x461721d0298e98,25,33),(0xc1ba58997fdd8,25,41),(0xa2012ff24cccfc6,25,43),(0x25b87aeb1cce8a0,25,45),(0x674bde6fd92a352,25,55),(0x2e70d652fbb5d92,26,43),(0x10004dbdd8cbbef4,26,52),(0x1fbe20912fab96e,26,56),(0xbf770954b6cc84e,27,53),(0x52ddb609c556dfa,27,54),(0x17b19b4ce279200,28,47),(0x23070edcfdc78c8,29,29),(0x1694e070a12f3620,29,35),(0x13c0caa4288cb336,29,45),(0x51a818d04395ab2,29,50),(0x6d8615c58be9016,29,52),(0x44c31f376df40f8,29,54),(0x1856e1d7f3f913e,29,56),(0x523c04e64efc090,31,43),(0x4f08a1974228802,31,45),(0xb029b2f19cad29e,31,50),(0xf0cb3268452976,31,56),(0x9e5442564583eac,33,35),(0x33c65b50613e880,33,45),(0x1447e493b984584,33,53),(0x390d16d22a6c58,33,56),(0x19e1f89224534e,35,40),(0x1eb1c1816d22020,35,42),(0x1299bdb0272026aa,35,52),(0x688dea7c6553ee,40,45),(0x1a27c9063f78667,41,50),(0x8bafa95fc2e531,41,56),(0x56f434937e7135,42,50),(0x13bf9906d091d302,43,43),(0x34e59b8c87903ce6,43,44),(0x63e9abe791a5349,43,50),(0x16dd68d67cb5638c,43,55),(0x249c8ffe3439fbb,45,50),(0x2c810c30f21c7aa,45,56),(0x98ff5620b1e338,46,47),(0xd91a143aa013019,46,52),(0x28aff04d7e4fdbb3,47,49),(0x7e8b4c12378685e,48,48),(0x208e359e930ae6b7,48,50),(0xa70f01a0259d382,48,53),(0x96850460f489e48,48,54),(0x520e2424ab95188,49,53),(0xa0bbf8c6c8c1fa4,50,52),(0x364adc7dcd3d3e9,51,56),(0x98efdd6dbd85ed0,52,56),(0x1cc43c5862e8765,53,54),(0x13bb5210a99160e2,54,54),(0x12e336b9d64065c,56,56)]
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
theorem conclusion : AffineWireTree.Solves t212 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N212

namespace W113Vega13.C00.N214
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t214
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t214.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x10467feadb280be2c4b26c,0x110102000110,[.raw 2 0x35dffd7 10 0x1360201390203020006]⟩,⟨2,0x137f8ad6d7aed41b794e0,0x120101011001,[.raw 2 0x37ddd7d 10 0x1320200040133020904]⟩,⟨2,0xaeb14621db7e3cb6b8528,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02053905370532052d0a23041d021a0219020e0a13]⟩,⟨2,0x443df21fde14b7309c20c,0x120101011000,[.raw 2 0x37ddd7f 17 0x13202052f0a22021b04160215020d0f0d]⟩,⟨2,0x8979210d4dd11d7566aa2,0x110101021000,[.raw 2 0x35ddf7f 29 0x132023c383c337d2f1e2e1e2b012946224a1b01861a1a19260d02f217]⟩,⟨2,0xb97a877b7bda774b258,0x101101211000,[.raw 2 0x375dd7f 8 0x130020133020004]⟩,⟨2,0x29f2a6fc942fab6a8dec0,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b0205390536053505340532052d0a23021d041904160a15]⟩,⟨2,0x8b4112e8dc2cfdf98fd68,0x110120001110,[.raw 2 0x35dff57 8 0x137020139020004]⟩,⟨2,0x17153fe1c30e416ccae46,0x1021010100110,[.raw 2 0x1f777d7 10 0x1330209040132020004]⟩,⟨2,0x4f643fee39a27639fedf4,0x101101211001,[.raw 2 0x375dd7d 8 0x130020004013302]⟩,⟨2,0x1fe3145634a3c5b653086,0x1001210101100,[.raw 2 0x1f7775f 21 0x13502053405330532052d052b0221041d04190f11]⟩,⟨2,0xf7a59d707d25dadf955c,0x1001010120111,[.raw 2 0x1f777d5 29 0x3c383c337d2f1e2e1e2b012946224a1b01861a1a19260d02f217013202]⟩,⟨2,0x91708effac23a960dce,0x1021010100111,[.raw 2 0x1f777d5 17 0x52f0a22021b04160215020d0f0d013202]⟩,⟨2,0x20f61150f0bfaabefa9e6,0x1020010100110,[.raw 2 0x1ff77d7 10 0x1330201320209020006]⟩,⟨2,0x339e3548156dfc2068e7c,0x1010010200111,[.raw 2 0x1df7fd5 8 0x133020004013002]⟩,⟨2,0x1ea5d8d47050d1850f76,0x1001012110001,[.raw 2 0x1f775fd 8 0x139020004013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t214.length) := [(0x37a652c5625fe664c3daa4,3,13),(0x4dba71202ab5d423bc464,3,40),(0x9cd7c0264f383a7d5f4c,3,41),(0x301633e4c2952339b56d24,11,26),(0x631e3e847f2ead45144bc,13,25),(0x471fb91269b57adcdc82c,14,16),(0xba3719e0c22c99fe503fc,14,19),(0xc5576a7646ed7751157c,14,39),(0x119a9d21f70f1266b724bc,14,52),(0x11b96cb218d418d2955864,14,55),(0x10b45b93603fca113965aa,15,49),(0x9570f54a5e9ca60a7462a,15,55),(0x5ba668ec98e1a9a76219c,16,26),(0x14dc167787aa67bc23056c,16,43),(0x229bf17215f1a6d669fe46,17,43),(0x73abb93f52f5a39c84e36,17,47),(0x19ddefdb0f542c46c5d30,17,55),(0x2dbd9a0cded7c5345d790,19,57),(0xb06aacdef355d8d5ae8a0,20,35),(0x1450868a89772cd73d40b2,20,57),(0xa8bfcbdf4dcd634e8b9ee,21,47),(0x10d9bba8298a8aa2b169ba,21,54),(0x43b2f36689565f098e600,22,22),(0xab85b8fa048163c98a7c,22,39),(0x140197ae52f7587c8a20,22,40),(0x916a7a0223397e2ec0662,22,51),(0x8d75b1e708bec36a97e0,23,29),(0x1ac2d916bae9e7a685b8bc,23,34),(0xc920a3679f3871fc88c1c,23,35),(0x1b40d61c301c9be351c5c4,23,45),(0x20c78962b5f9acccfe87cc,23,57),(0x8224d426cda92853bab78,25,25),(0x10f69891c0ec9ff3abe178,25,56),(0x1c9f962f4c0bed5af30e0,25,57),(0x1d890d5adf33aba09142,26,39),(0xd76c5d63497ecd0bbca0c,26,52),(0x3d33503454c99a953bb12,26,55),(0xf6b3a1eee951cfc6a68a8,27,54),(0x84618c808b7d116a6578,28,29),(0x2e2bc39b6e530a5780b3e,28,50),(0x906b157b0060e409e472,28,53),(0x7337cd3bd390878e6088c,29,31),(0xf66b262146332cd2ce8,29,39),(0xab71369b44407194e97a,29,40),(0x7a4ee6371f0d47ac5f2c,29,42),(0x8742dad65c953de169352,29,48),(0x4007af9ce4c4066fb1424,29,57),(0x1362c2ea63a47c990cbf84,31,34),(0x1635d9c865f10b36baef6,31,43),(0x88662dbcf40108639b66,31,45),(0x6b306a0a543f14fcd4cec,31,47),(0x119a9d21f70f1266b724bc,32,52),(0xc54a19f9733073cf46514,32,54),(0x52107ddafba75abd220e4,33,43),(0x10eed9812492c1328d0324,33,45),(0x60ea7957fd9ba9b3914fc,35,41),(0x3e8ada136ec2b8dccd91,38,50),(0x778e8bf3bdce1e4a9220,38,52),(0x63221fc7486614a3fb9,38,53),(0x1ecea2233371b2596933,38,54),(0x1b906b20061ffd8e84d26,39,45),(0xf2b01783db07feed457a,39,50),(0x1b7e9fbd3c7afc7cd0cab,39,57),(0x17a79aea0929d8d967d26,40,45),(0xbc245e745e2bad999617,40,50),(0x14896b9e1852f66e1a415,41,45),(0x4934e9fa0369b9bd00da7,41,50),(0x8fcd52be255aa2e1f97,41,57),(0xdd7bd5432d8f4094a6a0,42,45),(0x3c0b2aa83d0c6dd595af,42,47),(0x29c616e052d1d36c66224,42,53),(0x263026cfef0860c92913,42,57),(0x1e6407925c99ad7f49daf6,43,55),(0x1c1c789de93c7fcb49f0ab,46,53),(0x16269a79a369e0d226140,47,47),(0xeeee9de411f931be547e9,47,54)]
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
theorem conclusion : AffineWireTree.Solves t214 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N214

namespace W113Vega13.C00.N216
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t216.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x36ff1c2385bce51d6a23e04,0x110102000110,[.raw 2 0x35dffd7 21 0x13602053a053805350a32052d021a061902160a11]⟩,⟨2,0x5e524ea60ce46630e72499a,0x110100201100,[.raw 2 0x35dff5f 24 0x13a022204012a01290128012701261421141a461901af11]⟩,⟨2,0x183ee37fff867d2437e5e5c,0x1000100110200,[.raw 2 0x1fdf5ff 25 0x12f020a3a0537052d0a23021d021a0419020e0a090a030a15]⟩,⟨2,0xbcf438187b3a8003f956c4,0x100100211100,[.raw 2 0x37dfd5f 34 0x12b0202933a3234019633192d032a0928032732220a1e501d01d21901821603db19]⟩,⟨2,0x62b5c68134fdfe6bcabdb6,0x101101211000,[.raw 2 0x375dd7f 8 0x130020133020004]⟩,⟨2,0x4c070e6876db7b03787cc,0x110101021000,[.raw 2 0x35ddf7f 29 0x132023c383c337d2f1e2e1e2b012946224a1b01861a1a19260d02f217]⟩,⟨2,0x1f600b029b349a2c227ae14,0x120101011000,[.raw 2 0x37ddd7f 17 0x13202052f0a22021b04160215020d0f0d]⟩,⟨2,0x23293f5b14b0c2a3771a1e2,0x120101001100,[.raw 2 0x37ddf5f 29 0x13a021e330a32052f052d012814220e1d0a1a061902180616040d2d19]⟩,⟨2,0x19da2ac748faa66cd0ea0f8,0x1001210101100,[.raw 2 0x1f7775f 21 0x13502053405330532052d052b0221041d04190f11]⟩,⟨2,0x1999039f8c104853a961774,0x110201011000,[.raw 2 0x35fdd7f 25 0x132021439053714350a2f052d012a041d041a0c1902182315]⟩,⟨2,0x59bda03ef76f9dc0807aee,0x110201010011,[.raw 2 0x35fddf5 21 0x53405330532052d052b0221041d04190f11013502]⟩,⟨2,0xc47b0e206d0ab72c4ec9aa,0x1010010201110,[.raw 2 0x1df7f57 23 0x1330203040a3a05380535052d052b0a22041d06190a11]⟩,⟨2,0x1c5053663f5c24970e185fc,0x210110001110,[.raw 2 0x3dd7f57 6 0x13702013802]⟩,⟨2,0x57c887bcd3e76e5fa57d80,0x101101210001,[.raw 2 0x375ddfd 23 0xa3a05380535052d052b0a22041d06190a110133020304]⟩,⟨2,0xeee79bf38070d5e48816e,0x111011021011,[.raw 2 0x3575f75 25 0x5370a32052d0a23021d021a0419020e0a090a030a15012f02]⟩,⟨2,0x1b4172b9fd37d21da0934ec,0x1020010100110,[.raw 2 0x1ff77d7 23 0x13302053a05380a32052d041d021a021702160a090f13]⟩,⟨2,0x293fef84346c983cd44034,0x1001110201100,[.raw 2 0x1f57f5f 23 0x13502053405330532052d052b1e230221041d04190f13]⟩,⟨2,0x8c960d975a9737d6a3eb62,0x1001012111001,[.raw 2 0x1f7757d 21 0x53a053805350a32052d021a061902160a11013602]⟩,⟨2,0x25e220c18b008497141edc,0x1011011200011,[.raw 2 0x1d75ff5 34 0x2933a3234019633192d032a0928032732220a1e501d01d21901821603db19012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t216.length) := [(0xe9d7244fa83a2d28867988,13,13),(0x1b7a92f48206c3b45d795b0,13,16),(0x10e9cf6ad08a8a45295a93c,13,18),(0x25e2162f46d5002be83d90,13,26),(0x4e4079cba5d7cfa4a5754c,14,14),(0xc44987b1e0772ef0b039fc,14,16),(0x1d78b94a5ebffa0c997578,14,17),(0x19d35e1bcf028ecd631758c,14,18),(0x752d9cdf74d4131bb4d890,14,22),(0x4df7c9fdd40ada3061095c,14,39),(0x13c22b658e838d716f78ab4,14,57),(0x34147cda7f18a73e3dfeb8c,15,43),(0x62f49bcdcf8d35aedaa7f76,15,57),(0x46ea0080fd57bcfae0b31b0,16,26),(0x2684b927db66befe1808482,16,45),(0x116aed726a154ce8434a62c,17,29),(0x2af8d9f28841d81decdf204,17,43),(0x1f54fbe17e08c10ac3733d6,17,47),(0x14e9a8184f27b943ca5da32,17,56),(0x205e9c487d68c8f3cc42536,18,56),(0x2eb8a0bb3c8a6384bd8bab0,19,43),(0x1288658dfd9bb08dd479c68,20,22),(0x37333937ea15f21586a884,21,52),(0xc9db2068fba928c2262e9c,21,54),(0x80de46715e35606b113c0,22,22),(0x3716cd2586b7a38d7ae6,22,39),(0x13aafdc56951d961a94718,22,40),(0x3b490e677d9bca61148a7a,22,42),(0x524f310b3bb917876f36ee4,23,25),(0x3f367db11ce5bd08cb93138,24,25),(0x1ec1da16e91dcb108915530,24,26),(0x395d030d9505352f3965a8,24,39),(0x30c3b0b44432cf800edd512,24,56),(0x3adde36f413870a946e1628,25,25),(0xaee1889a14d90654e1e9ee,25,41),(0x2fb98df26ac41d8339f7fae,25,47),(0xee795be2913040b0863a2,26,41),(0x44189eafabf4a2cb9e37732,26,45),(0x125fb43ad14ad379685db56,26,47),(0x2bfca59c3388c9dcefdbd96,26,52),(0x2748c716fd542a75bfa8d00,27,27),(0xad1de5d383a51f7447d6,27,42),(0xf3a1e5cfd1b79c5817dcd8,28,29),(0x3f98678ea0ed0faa5e47dd2,28,45),(0xbcc561d798bf384419e2c,29,39),(0x1fc06d7eb3c894b58a2504a,29,56),(0x24970af0c59cc247fc16eac,30,47),(0x30c3b0b44432cf800edd512,32,52),(0x3d0bbc4dec0a0b3ff42aff2,33,43),(0x4de66242f513daaf6ddbbee,33,45),(0x283d988549d8471fa26f622,33,47),(0xf93810333296b24bf3f886,33,57),(0x171b53d2d6ce89c9e96a820,34,40),(0x1bf213da3b22dc36f3c3554,35,39),(0x50119ac7efc5af5e6c06d8,35,41),(0x2638482ea5e557400ab5c0,38,43),(0xadfb3dd74d6b3b9d29f18a,38,47),(0xbc57a4f16d21514cd5f724,38,50),(0xe4d5a02b755451970cf4cf,38,53),(0xffa992b3995ef54fb21867,38,55),(0x81ed914704df1b82184038,38,57),(0x14b3209ab2e4963ab18df3,38,58),(0x8c3042367b70dbb1519d3a,39,45),(0x65893cc564790823df6fd4,39,51),(0x7dc07f12a5fd1f7121fd96,40,45),(0xc1e366aff19afbf6c2f96c,40,50),(0x1635e9a774325b76e780b5a,40,53),(0x24e1bfcb59a4621dd34942,40,55),(0xda293a24b8878320b8010,41,47),(0x2f682013bbceb3a05d5e045,41,58),(0xdd1a70dc034e2bd99df30a,42,47),(0x3cdaf7d61074434169999a,42,57),(0x479200f73daa538c59838e,42,58)]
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
theorem conclusion : AffineWireTree.Solves t216 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N216

namespace W113Vega13.C00.N217
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t217.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x562f9b554f0440c44,0x110201000110,[.raw 2 0x35fdfd7 27 0x13602233a05390f351432052f0f2d021d02180817041604122d17]⟩,⟨2,0xf02b60d42c2ae900,0x101101211000,[.raw 2 0x375dd7f 8 0x130020133020004]⟩,⟨2,0x1d1bb4d246d9ed1b8,0x1000100120100,[.raw 2 0x1fdf7df 25 0x12f0205370a32052d0a23021d021a0419020e0a090a030a15]⟩,⟨2,0x30f0b64da19e0eb0e,0x120101011000,[.raw 2 0x37ddd7f 33 0x1320201963a32384b33322f642e192d042a0126141d1e1b6e160a15280e03a91b]⟩,⟨2,0x326f015e663a03c90,0x110101021000,[.raw 2 0x35ddf7f 21 0x132020a3a053805330a2f0220061b0a1a020d1e11]⟩,⟨2,0x2b0475dc696af384a,0x1001210111000,[.raw 2 0x1f7757f 12 0x13a01350132060136020004]⟩,⟨2,0x254b063414330b12,0x120101011001,[.raw 2 0x37ddd7d 10 0x1320200040133020904]⟩,⟨2,0x169d3de9ffcbc0e12,0x1010010200111,[.raw 2 0x1df7fd5 8 0x133020004013002]⟩,⟨2,0x707bbfeaf766e692,0x1001210111001,[.raw 2 0x1f7757d 27 0x233a05390f351432052f0f2d021d02180817041604122d17013602]⟩,⟨2,0x2eaed6c0bbda747b0,0x210110001110,[.raw 2 0x3dd7f57 6 0x13702013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t217.length) := [(0x89f07f94fc399f5c8,2,52),(0x1eb3ba1172b0ba1330,3,13),(0x1153a038df87d2420,6,29),(0x1fe31e8ed2e4f8eb40,6,34),(0x3994e336a606ebeee,6,52),(0x1bcd4b3f0a8d87fb44,11,26),(0x1a46094c693af4b2e,13,48),(0xb0fbab0d66f80973a,13,50),(0x3fb971a1246653d54,13,53),(0xda16ba41ca16f14a,13,56),(0x3271695ffb748dcc,14,25),(0x531e56b1b6028b2e,14,39),(0x15852856481e3e376,14,43),(0x53869c5a4d1349c6a,14,52),(0x6ba6354fd47681f1a,14,55),(0x13efe24a46eafb2528,14,58),(0xaab8b35d3ae794188,16,35),(0x14817b5ea9679ce5c,16,50),(0x1c349c2fd2a90c59c,17,34),(0x19bdc4d19ca55bb76,17,47),(0x6d343184487673800,17,56),(0x1cdefc68c94324884,18,35),(0x69feaa3f180d6b34c,18,47),(0x12075c291b8d67da8,18,56),(0x21543c09919389b54,19,35),(0x472ef83a2ee9b791a,19,50),(0x1311d81b9849b538e,19,56),(0x401343ebea66b3e9c,20,35),(0x1766d079f1cca24dc,21,29),(0x7356a8518954153a0,21,34),(0x461bbb284c68c10da,21,52),(0x9908fa218dac3690,22,22),(0x71321322e8d6806cc,22,45),(0x6f38e265c14169f8,23,29),(0xa45564f6be487b898,23,34),(0x3ff4442b0f5b065f0,23,45),(0x5221a7f2fcf83eb58,24,53),(0x221a601a3bcefba84,25,25),(0x1a005a47305737dc,25,39),(0x252ffd74960b2c78,25,42),(0x20894c26bb9c61282,25,54),(0x135bd650f5a278ee6,25,55),(0x1373383366e6e6e8,26,34),(0x79cbaf81a4e7d4d98,26,47),(0x1f544624a780ab012,26,51),(0x781a38fd94bb305c,26,55),(0xb70f60cead6bc6c,27,53),(0x33123728d3a726302,27,54),(0x2a3b202ef814d817e,28,45),(0xa380509ccf5a7fe14,29,35),(0x41f730d410ca79216,29,53),(0x8e4654440edd8353c,29,54),(0x7821bd1944c99ba0e,29,56),(0x9362f106241f24aa,31,45),(0x7f192be341cf3440,32,52),(0x716814cf156f28e78,33,34),(0xa56d92ac1e2dd4b32,33,50),(0x425d94ab7fc02c2f2,33,56),(0x5dda2eb2dc62ef3e6,34,49),(0x186a874470e617d0e,35,39),(0x74ee333c4fcb738a,35,41),(0xe47e0aad61c83684a,35,52),(0xfde3ef5837e00112,38,53),(0x29377384e4b81315,39,45),(0x5ff062d1eb889251,39,50),(0x80f1ef88023ba9c9,40,45),(0xb86f8e4764e051d4,40,50),(0xf8bde33e47279825,40,53),(0x1192f6a2561a1ff92,41,50),(0x832c385c001acfe,41,53),(0x6caef0d18d8e92,42,45),(0x2cc669672ddb42456,43,43),(0x12e5aec330eb7879d7,43,55),(0x1ec40fc1c8fa4d6d5,44,57),(0x86968d6003fb0877d,45,52),(0x10311fabc859231f80,47,49),(0x788d84c875a35a5ac,47,57),(0xae84372d192c5b9aa,49,51),(0x14a1823b38b35264fd,49,55),(0xd4fb25ac930540881,54,54),(0x7d259ecd7f30e8247,57,57)]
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
theorem conclusion : AffineWireTree.Solves t217 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N217

namespace W113Vega13.C00.N218
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t218
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t218.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x4958e66ad71d77fe87e2,0x110102001110,[.raw 2 0x35dff57 23 0x13102193705360f32192d0525142312190818040e2d13]⟩,⟨2,0x4bfc6150b6469773db5e,0x120101000110,[.raw 2 0x37ddfd7 21 0x1360205370a32052d0a22021902180416020d0a11]⟩,⟨2,0x68e25d102ce41766a8c4,0x110102000110,[.raw 2 0x35dffd7 25 0x13602053705350a32052d0a23021a04190217020e0a030f15]⟩,⟨2,0x215e2ad7faac0d8c4048,0x120101011000,[.raw 2 0x37ddd7f 26 0x1320223372333232f192e022a46221c1b0a1a3416180d01be15]⟩,⟨2,0x48ac98bf5b8f69ae5438,0x110101021000,[.raw 2 0x35ddf7f 22 0x13202412f01293c230a221a1b321a02190e0d018211]⟩,⟨2,0x9ed2d2cca4e00c394e1c,0x110110201100,[.raw 2 0x35d7f5f 12 0x1330130012d060137020104]⟩,⟨2,0x63f950fe105c14218982,0x121101010001,[.raw 2 0x375ddfd 25 0x193705360f32192d05251423121d0818040e2d130133020304]⟩,⟨2,0x4f2da20e8e1f8d6db970,0x100100211100,[.raw 2 0x37dfd5f 30 0x12b02463714360f342d333732552d04270a22141d041c3c192216018219]⟩,⟨2,0x4bf3d78e368aad6475a8,0x1001210101100,[.raw 2 0x1f7775f 21 0x13502053405330532052d052b0221041d04190f11]⟩,⟨2,0x382d41d5e7bd552a949c,0x101101210001,[.raw 2 0x375ddfd 27 0xf370a3605350a300f2d052b0a22041d06190a0b14150133020304]⟩,⟨2,0x39fd3051743ba7074486,0x120101011001,[.raw 2 0x37ddd7d 23 0xf37053419320a2d0a22041f021d041a19110133020904]⟩,⟨2,0x8e450d9e7c02441ee32,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013702]⟩,⟨2,0x2e7ea936106d1378cf5e,0x110100200110,[.raw 2 0x35dffd7 27 0x136022204053705350a32052d0a23021a04190217020e0a030f15]⟩,⟨2,0xc7f5c160d49bc1c21c,0x110110200110,[.raw 2 0x35d7fd7 12 0x13602220207060137020304]⟩,⟨2,0x3be19604503110cd3edc,0x1001010111201,[.raw 2 0x1f7757d 21 0x23370532232d01260a231a1a0418020e4611013602]⟩,⟨2,0x78801c5829e15e55574,0x1001012110001,[.raw 2 0x1f775fd 23 0x193705360f32192d0525142312190818040e2d13013102]⟩,⟨2,0xc821a65860f2ef8c222,0x110102011000,[.raw 2 0x35dfd7f 21 0x13202053705360535052b021f04190216020e0a11]⟩,⟨2,0xba2c33242ad6ade50e6,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x137020131020704]⟩,⟨2,0x14261226f5cdde997dd8,0x1001110201100,[.raw 2 0x1f57f5f 23 0x13502053405330532052d052b1e230221041d04190f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t218.length) := [(0x88dc97872d9b7e6f158c,3,13),(0xfc588d0edbd066ec316,3,40),(0xc35f2a5ad80f8496f8fc,11,17),(0x74e983f983dbb5c26c44,11,26),(0x1176922bf701c7e67fac,11,33),(0x2d6066b0dc766c4a7400,13,17),(0x7e62df43b9b5a07f50e4,13,26),(0x74492be4814a49e5870,13,43),(0x1f71bb679e0e13693343c,13,45),(0x94b9bff9c12f484fc0b8,13,49),(0x38745a4ecc4412a87320,14,16),(0xce25c9139a513f6aa1c,14,18),(0xa9fba0ce2b00123378d4,14,19),(0x737b41be0153fe3b503c,14,29),(0x22e1d0a366c9191701f8,14,31),(0x1ab9c6505291b36ac16,14,39),(0x6a6fae04c1775d1980a2,14,45),(0x808cf2ed3867a9e68412,14,52),(0xb5c9a3268da1a66f7dbc,15,45),(0x49c44f7fac5b7dbca70c,16,26),(0xb88996327353c64b588c,16,35),(0xdeb8468833add59f2d48,16,43),(0x55491b92f36d152ed73c,16,44),(0xc24b0e92698c9373ab6c,17,43),(0x39277f5e9381f7fa648c,18,24),(0xc66a25b50a8b912331c8,19,43),(0x38ee247f96644bf48a2e,19,45),(0x51cb6112f598e20c41e2,20,51),(0xfc98ed15993b2eecc5a2,21,53),(0xa36e388a93b7f057c75c,22,45),(0xc009c9ebc36ecf5705e,22,51),(0x183e3babfdf4ea4c49b8,22,53),(0x1c33e1cb47937b52c2e,24,39),(0xd6897a062594f7671de8,24,48),(0x16c66593de5f6534a8e5a,24,55),(0xa12fc66998c4d16e37e8,25,25),(0x18cb477fa443e5645528,25,29),(0x31178f3022d09c90e38,25,42),(0x20e545d16baaa2db04c0c,25,55),(0x1fcf581ad86a7c4bafe,26,39),(0x171ce7c497d3626e354a,26,52),(0x143be07107d90ede36c8,27,29),(0x3b52481321ff3e694d60,27,54),(0x38fd96d4dabf77f3dfa0,28,45),(0x2b672c7dd3a6c5184404,29,31),(0x6f15ac8144da95fe24c,29,32),(0x14d088517cf918cdc3e2c,29,35),(0x707cf1fa8f36a679f36,29,38),(0x80ec48d681de069d7b08,29,48),(0x11df73cf7e3d837b81f12,29,55),(0xde98a728341b6f411864,31,35),(0xf596a187c5d471eb6132,31,51),(0x77f78af7651b4163b5a6,31,55),(0xc8ccd7ec2a3ec80c7f5c,32,45),(0xd5de0c7eabb3bc5da5ec,32,52),(0x1be8bfbe917d38c65006,32,54),(0x1e07ec30c1d33a739d82a,33,43),(0x1b44303b7fe5839f67c34,33,50),(0x2071b19239fb2d0ef212,35,41),(0xd484fac37931c48b047,38,45),(0x1965fa5e2580e8921344,38,53),(0x3123b0694530719960c9,39,50),(0x478a27d0f57fcfa96d3e,39,51),(0x3c051ff4f5701437152,39,55),(0x17e7a98e96070e100aa8,40,50),(0x1f662392955e1ab07f5e,40,53),(0x54a137c91fd9817bfc7a,41,50),(0x30eec1505d066af67f30,41,55),(0xe6a703270736bb600b1,42,45),(0x1831c4196463d0a838d7,42,54),(0xe7762ec75471c9b5b1b9,43,43),(0x24bb0be9db636993792cd,44,52)]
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
theorem conclusion : AffineWireTree.Solves t218 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N218

namespace W113Vega13.C00.N220
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t220
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t220.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x7bc21bee447c743f8a95a,0x1001200111000,[.raw 2 0x1f7f57f 31 0x137020f330532192f0f2d0f2b012a04201e1f061d0a1b0c19020e080d5a1b]⟩,⟨2,0x30e78e2e18c3f38a729e6,0x1001010112001,[.raw 2 0x1f775fd 6 0x13602013102]⟩,⟨2,0x74bedab5e9cd88981169c,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013602]⟩,⟨2,0x35c25d7b8dd9c3d705acc,0x1001010121001,[.raw 2 0x1f7777d 25 0x1360205330a320531052f052b021d021b021a0219020e0a15]⟩,⟨2,0xa00341f474e9e2c0f85bc,0x1001100211000,[.raw 2 0x1f5fd7f 31 0x1370219330532052f192d192b012a78230820161f0a1d021b14190a0e501b]⟩,⟨2,0x734a540a3b1d90def2e84,0x110101021000,[.raw 2 0x35ddf7f 22 0x13202412f01293c230a221a1b321a02190e0d018211]⟩,⟨2,0x5373516a3fd426d7e8d84,0x120101011000,[.raw 2 0x37ddd7f 29 0x13202233623330a2f192e022a14220e1d041b0a1a121604150e0e7319]⟩,⟨2,0xe6052d9fdb2a29172c48,0x110101020110,[.raw 2 0x35ddfd7 25 0x5330a320531052f052b021d021b021a0219020e0a15013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t220.length) := [(0x103e53eac998065b5dd9f0,3,16),(0xf2ff5f995c54d69e2eaec,11,26),(0x70b1e0e36a8403e44f8b8,13,14),(0x3f7229516c1cb2d77c4e0,13,17),(0x492a16d901ad262087f20,13,18),(0x1ea578f0ea37acef17d40,13,22),(0x20e175da312ea53ac7e0c,13,26),(0xdae069f6ac8050f5b2680,13,35),(0x458a237540dbbc685c5f4,13,49),(0x6fa651070513cfa4c24c,14,17),(0x4dee86553003b53696168,14,19),(0x65b59f2360ef19b9af978,14,22),(0x564fd734cef49c1b8d40,14,25),(0x246b96a5064cae45c4da8,14,26),(0x18904bc657fdcb84290d0,14,28),(0x177d06a786c42dc760f40,14,29),(0x30f7bdd79aeeda255cd4,14,32),(0x17ae49ecd1708edd47a4,14,39),(0xfa762766ef62c89d11aa0,14,55),(0x165aab6160c1e81cc81f0,16,26),(0x48d157fcdd0965bee645a,16,49),(0xc755a7986332f3836d726,17,43),(0x1f62ffdae987bf597c6,17,47),(0x83693a7b6943dcc8a0e20,17,51),(0xbb23180ef7e4175346f7c,18,51),(0x12d2242ea242d2ca5ef60,19,35),(0x402a2cdb6d1872c699b20,20,35),(0x7736aaf1fdf500987a676,22,51),(0xc8aba6e584bdc5874a52,22,55),(0x4fbbdca35ae12e34922dc,23,25),(0xc755a7986332f3836d726,23,43),(0xd7c79a0405638644e120,23,47),(0xf43c45fef5e2d1331f3f8,24,35),(0x130e5a058e6f05612c396,24,54),(0x9258cd2dbb24daf46eb8c,25,27),(0xcbe47dfe065d5a954f30,25,31),(0x55ad55b879ad26007c430,25,33),(0x37b90515f1753dd4417e,25,38),(0x141ddedfcf80300e77c,25,39),(0xd61461910f3f075e8ac6,25,41),(0x7981068779a26df6cb2,25,42),(0x8b99a084b938d36421cd6,25,52),(0x2a0313afed7861dbad0564,26,43),(0x58436452a998ce8fea586,26,51),(0xe667e34a3e017dd82c242,26,52),(0x5107d9200abfbe84ed2d8,27,27),(0xc9311370fddd2848f49a,27,42),(0xa6885959f0a92fdfa75b8,27,43),(0x2e3f8d7369a3e7bafd930,28,43),(0xbd40c29afeaebff472f20,28,47),(0x2bde5f6b804df94794b40,29,31),(0x4c2e4f6c86ed308c03b44,29,32),(0x89ebae3a5b48695653ba8,29,35),(0xc1e428324447ec2bc7494,31,31),(0x11570e8bb7dd57165bf64e,31,43),(0x232486840cda55a1f1e50c,31,51),(0x44a2daa64a0e6d3b67b92,31,52),(0x957c9797117dfa1aae1a2,32,52),(0xf2e66970ea8572a754a2c,33,35),(0x12d3dbb7aa61b13c18c144,33,43),(0x9899011304571504ff2c,33,49),(0x285fb5856211f16ee9d540,33,50),(0x416d4c8361ac0994dafbe,33,52),(0x3eb81cc9180a88371d6a,35,38),(0x7b8c7e68c33fbd45b4d30,35,39),(0x504d52a8456938571fcee,35,41),(0x845d5483aafffd6d3528,38,43),(0x2002bc5cf9cd7b8304176,39,47),(0x3f7d7e62dc74503b1313a,39,50),(0xc2bc78df56c015fd7993,39,51),(0x3cd5508850ea2a077bce9,40,45),(0x584c2483a5ef01127e14,40,50),(0x182ff5d49abc0cfe28fa9,40,55),(0x9da2bde156b131056c43,41,48),(0x18283fe2051eb853864fc,41,49),(0x34b34d3484256cfa44979,41,50),(0x1110ff7fc4c4308994a23,41,53),(0xa167dc20e01756b15b21,42,43),(0xb3a66696c390206b46d2,42,48),(0xacfb0b8362bb09190795,42,50),(0x214f2684c67986dbaaff6,47,48),(0xe3a6694ccf4d44bac41e7,49,51),(0x47c29cc36a56163134a68,49,52),(0x1e35ec77a98beb9ea957af,54,54)]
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
theorem conclusion : AffineWireTree.Solves t220 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N220

namespace W113Vega13.C00.N221
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t221
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t221.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x27799e79e94ca94bff1c,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013602]⟩,⟨2,0x3a35255a28488236902a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020137020904]⟩,⟨2,0xc0f065d0ce87fb07e92,0x110101020110,[.raw 2 0x35ddfd7 31 0xf370a330a3219310f2f0a2b02200a1d021a04190618020e040d231b013602]⟩,⟨2,0x89076d0b2c8f7ba95ac,0x101101211000,[.raw 2 0x375dd7f 25 0x130020f3705360a340a330a2f052e052d0a22041906161e15]⟩,⟨2,0xbe24b1b673989349580,0x110101021000,[.raw 2 0x35ddf7f 22 0x13202412f01293c230a221a1b321a02190e0d018211]⟩,⟨2,0xd7e595167a60ed3b952,0x110101001210,[.raw 2 0x35ddf77 12 0x1310201370136012f020908]⟩,⟨2,0xcf9da2ed7152f2ed8fa,0x121101011001,[.raw 2 0x375dd7d 10 0x1320209020006013302]⟩,⟨2,0xe161410a8ef07e74ff4,0x101101211001,[.raw 2 0x375dd7d 8 0x130020004013302]⟩,⟨2,0x3a03f1bc7f5ec35ae0,0x1001010121001,[.raw 2 0x1f7777d 31 0x136020f370a330a3219310f2f0a2b02200a1d021a04190618020e040d231b]⟩,⟨2,0x711420f0755b785f78c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13602013102]⟩,⟨2,0xcaaabc6a90f2b59482e,0x1001210101100,[.raw 2 0x1f7775f 21 0x13502053405330532052d052b0221041d04190f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t221.length) := [(0x2236900f12da881657d4,11,14),(0x742587c03b162322945c,11,26),(0x3f02f49beace3e95d69c,13,35),(0x4994eb96642ad9673810,13,44),(0x4e7b07d4a7c159203a7e,13,49),(0x16e5223af4b711349ec6,13,52),(0x4f09caff694a4df0a86a,13,54),(0x2a76a702ffafd510dcc,14,39),(0x62fbbdc7a1f16a22f6d2,14,52),(0x919307b18c0ea041ce5e,14,54),(0x12a1aa146c135fee2d42,15,43),(0x8d22de17459642b0abe4,16,35),(0x28ae98346938edb0b962,16,43),(0x26816aaaec92ae06b54,16,47),(0x2b5f630f7a39cf7f2f8a,16,50),(0xe0124ddeb816990bd4c,17,43),(0x1664084e79d02f236c6c,18,29),(0x2a2977eaa76058c06d8e,18,43),(0x5be83e475535fd9cc500,19,50),(0x1784895fce6310b5112c,20,47),(0x3a83d8846b2926b3a314,20,50),(0x37e573e38f2f48b9f1c4,21,29),(0x4e1ea98212e8fc8bfde0,21,34),(0x16ed4b449a06334b532c,21,53),(0x5307619cdb61f75ad38,22,45),(0x3916199e37b63bd85146,22,51),(0x18e2262805dbce439510,22,53),(0x3160acf699e42ad6ccb0,23,34),(0x445e7f673d705068970a,23,43),(0x678fd90862b00fc082ee,23,50),(0x107b2c87519997621d5a,23,51),(0x3b1d7973d8788a4e04c8,24,34),(0x79ea971605c4491d72,24,39),(0x80cb9628369a7277440,25,25),(0xac43afa5d8f1d667714,25,27),(0x13372fc226e38c00f6b8,25,31),(0xb30b788c72295ae7e50,25,36),(0x1f0453e0ff17db9ea72,25,39),(0x606f7525dbe96f898fa,25,42),(0x1c2b0c81a0c4ab834290,25,47),(0x5150b7da05b8976db422,26,43),(0x22fa99f9f6bc450df68e,26,47),(0x347a2bca3be69cc45c80,26,51),(0x4318654fca4a887ff758,26,52),(0x861897fb89b1b732b2,27,42),(0x813573367ae25729ddc,27,48),(0x15d83422d5689983ffba,27,53),(0x216fe8796daea1a4f6b8,29,35),(0x1ae0151cc482fc5cbb04,29,49),(0x48ba94e61de8d5b9f334,29,55),(0x1df1670c4a7b515cc828,30,50),(0x48c39f6a8d322693d54,30,53),(0x54ae1664d3f36ca1f02,31,51),(0x17a8c8c15d88a0690ef8,31,55),(0x45b1357f9db1feb931b6,32,52),(0x7292a388034e012f0fac,33,43),(0x2a70003c7d1c781f480a,33,50),(0x332f11d4c4753d602b0,34,38),(0x5f40da4897e5727ddea,35,41),(0x6766f10911ccd2a15ae4,35,52),(0x40c389eb4b87c7e5fe7,38,53),(0x7670a8014333f8252b5,39,49),(0xe2c40bca7f4bc226c3b,39,55),(0x3c0b77032af3bd77243,40,47),(0x6698d48e904ba33cff5,40,53),(0x1d106bc51f430e6de1a,41,47),(0xbd5a1e4de253bab5846,41,50),(0x624fa496dcab9d094c6,42,45),(0x6dfaef68decb2eaa8d6,42,48),(0x4501b1cadecdd64faab,42,53),(0x2499026ac6e3fb13bb1,42,55),(0x1b0398698b7f9e587a63,44,50),(0x87fe949e485e84fa013d,44,51),(0x83b33e3b2706237d1fa3,45,45),(0x305b63589cefcef2cd1f,45,46),(0x3a10fb2b9607d66272e,46,53),(0x120159141cba62f79bd4b,49,51),(0x93f31e4d660be5f2b5ee,50,50),(0x34244bcddb17efd1e0d0,51,53),(0xbed9341e90dbb483c50f,52,55),(0x158f2da5e81464cee7985,54,54)]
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
theorem conclusion : AffineWireTree.Solves t221 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N221

namespace W113Vega13.C00.N223
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t223
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t223.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x66b2b,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c02053605320a23021d021b02190218020d0a11]⟩,⟨2,3425,0x101101211000,[.raw 2 0x375dd7f 31 0x130023236643519347d3301af2f4b2d032a022832231e1f3219501602c519]⟩,⟨2,77911,0x101101211001,[.raw 2 0x375dd7d 8 0x130020004013302]⟩,⟨2,0x21d6c,0x121101011001,[.raw 2 0x375dd7d 10 0x1320209020006013302]⟩,⟨2,0x273de,0x110010001211,[.raw 2 0x35f7f75 10 0x13602012f0209020606]⟩,⟨2,0x30813,0x1010010200111,[.raw 2 0x1df7fd5 31 0x3236643519347d3301af2f4b2d032a022832231e1f3219501602c519013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t223.length) := [(7389,0,0),(14397,0,1),(14239,0,2),(14809,0,3),(14675,0,4),(14607,0,5),(14006,0,6),(14564,0,7),(14167,0,8),(14578,0,9),(14945,0,10),(14499,0,11),(14318,0,12),(0x2773f,0,25),(7134,1,1),(14930,1,2),(14682,1,3),(14308,1,4),(14384,1,5),(14995,1,6),(14213,1,7),(14294,1,8),(14241,1,9),(13866,1,10),(15096,1,11),(15039,1,12),(7228,2,2),(14003,2,3),(14423,2,4),(14483,2,5),(14627,2,6),(14797,2,7),(15291,2,8),(14706,2,9),(14750,2,10),(13895,2,11),(14122,2,12),(7221,3,3),(14845,3,4),(14695,3,5),(13885,3,6),(14742,3,7),(14398,3,8),(14744,3,9),(15194,3,10),(0x8690bb,3,11),(14061,3,12),(0xf24c9,3,14),(0x14ce89,3,24),(0x3a03a,3,27),(0xe1120,3,54),(7278,4,4),(14557,4,5),(14283,4,6),(14443,4,7),(14131,4,8),(14502,4,9),(14583,4,10),(14751,4,11),(14569,4,12),(7270,5,5),(14367,5,6),(14445,5,7),(14270,5,8),(14471,5,9),(14593,5,10),(14637,5,11),(14532,5,12),(7411,6,6),(14876,6,7),(15726,6,8),(14732,6,9),(14677,6,10),(13655,6,11),(14011,6,12),(1407,6,39),(7100,7,7),(14049,7,8),(14254,7,9),(13895,7,10),(15123,7,11),(15060,7,12),(0x8ab61,7,49),(7215,8,8),(14119,8,9),(13021,8,10),(15402,8,11),(15543,8,12),(7164,9,9),(14024,9,10),(14984,9,11),(14939,9,12),(6832,10,10),(15869,10,11),(15594,10,12),(6595,11,11),(13326,11,12),(6719,12,12),(0x47471,14,34),(0x1a4a1,14,52),(0x363a7,16,25),(54870,16,50),(45222,18,48),(0x37a8f,18,50),(27619,19,25),(0x33fda,19,47),(3629,20,50),(0x3f943,22,47),(0x855b2,22,51),(0x50eb2,22,54),(26516,23,43),(0x22e0c,23,48),(0x3bf31,23,50),(0x87278,23,51),(0xb078d,24,35),(0x7fe8e,24,36),(0x58858,24,49),(0x3a22d,25,26),(0x307af,25,29),(0x52c6a,25,34),(0x9b32c,25,36),(31438,25,40),(1162,25,41),(0x1f16a,25,43),(0x2189f,25,52),(0x1f81b,25,53),(0x298ce,25,54),(0x6eca2,26,50),(0x1a039,27,34),(0x14d28d,27,36),(0x22273,27,52),(0x22ad8,28,50),(0x1e97b,29,35),(0x3faba,29,50),(37779,30,47),(85824,34,35),(0x280a85,34,45),(0x4d505,34,50),(0x21e839,34,53),(0x230726,34,54),(61509,35,39),(0xd9c79,35,47),(0x1b302f,35,52),(0x4da82,35,54),(74628,36,43),(0x2a09a4,36,50),(0xede45,36,51),(0x1c5ccc,36,54),(7664,39,45),(9199,39,46),(89985,39,47),(38574,39,48),(58677,39,49),(17994,39,53),(14217,43,52),(0x247bb8,44,47),(71737,44,51),(0x1cbe65,44,54),(0x6a982,45,48),(0x19beb,45,49),(0xae94b,46,54),(0x750a0,47,47),(0x16235b,47,48),(0xaafb0,47,49),(0x78f13,47,52),(0x9b98f,48,48),(0x39db5,48,50),(0xfe679,49,51),(0xe69fe,50,50),(0x126210,50,54),(0x13baea,52,53),(0x2308d8,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(41257,![0,2,-2,-2,0,0,-2,2,3,2,4,-4,-4]),(469,![4,-18,16,15,-4,-2,20,-19,-32,-15,-38,40,36]),(140,![25,-12,-20,23,17,10,-38,-3,-40,0,26,8,-5])]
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
theorem conclusion : AffineWireTree.Solves t223 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N223

namespace W113Vega13.C00.N224
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t224.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x1236e34d,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201350209020706]⟩,⟨2,0xcbced5b,0x120101010001,[.raw 2 0x37dddfd 14 0x1360135012d0601330209020306]⟩,⟨2,0xd66fa38,0x101101211000,[.raw 2 0x375dd7f 28 0x13002323505344b33372f372d012a0a230a1f161920160812018717]⟩,⟨2,0xc15f5a4,0x110210001111,[.raw 2 0x35f7f55 8 0x12d020104013602]⟩,⟨2,0x2e2bccf,0x110101021000,[.raw 2 0x35ddf7f 22 0x13202412f01293c230a221a1b321a02190e0d018211]⟩,⟨2,0x474cad,0x121101010001,[.raw 2 0x375ddfd 14 0x1360135012d0209080133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t224.length) := [(0xce3bf,0,0),(0x19c6ed,0,1),(0x19c5a9,0,2),(0x19c956,0,3),(0x19c826,0,4),(0x19c512,0,5),(0x19c693,0,6),(0x19c65d,0,7),(0x19c5a4,0,8),(0x19c540,0,9),(0x19c45b,0,10),(0x19c837,0,11),(0x19c689,0,12),(0x1dffe16,0,39),(0xce5c0,1,1),(0x19c545,1,2),(0x19cf68,1,3),(0x19c461,1,4),(0x19c1d3,1,5),(0x19c0a2,1,6),(0x19c948,1,7),(0x19c784,1,8),(0x19c0cf,1,9),(0x19cba1,1,10),(0x19ca7b,1,11),(0x19c41a,1,12),(0x4559252b,1,25),(0x1ddfad338,1,45),(0x50230739,1,53),(0xce40f,2,2),(0x19c339,2,3),(0x19c3fe,2,4),(0x19c7eb,2,5),(0x19c5ca,2,6),(0x19c56b,2,7),(0x19c3f7,2,8),(0x19c6c4,2,9),(0x19c8c8,2,10),(0x19c20a,2,11),(0x19c8ad,2,12),(0xce4f7,3,3),(0x19cb33,3,4),(0x19c7e8,3,5),(0x19c4fb,3,6),(0xe9a347e8,3,7),(0x19bf61,3,8),(0x19c5ba,3,9),(0x19bf43,3,10),(0x16a43a115,3,11),(0x19caaa,3,12),(0x1ddc86e,3,39),(0x49d999b6,3,45),(0xb25e700b,3,51),(0x78c30961,3,53),(0xce504,4,4),(0x19c40a,4,5),(0x19c804,4,6),(0x19c6e2,4,7),(0x19c9bc,4,8),(0x19c50a,4,9),(0x19c371,4,10),(0x19caa3,4,11),(0x19c1e9,4,12),(0xce0ed,5,5),(0x19c6d9,5,6),(0x19c645,5,7),(0x19cc0c,5,8),(0x19c4a8,5,9),(0x19ca0b,5,10),(0x19cb35,5,11),(0x19c27f,5,12),(0xce4c6,6,6),(0x19c5b6,6,7),(0x19c93c,6,8),(0x19c7a2,6,9),(0x19c494,6,10),(0x19c642,6,11),(0x19c343,6,12),(0xce3cf,7,7),(0x19c633,7,8),(0x19c57e,7,9),(0x19c567,7,10),(0x19c6ad,7,11),(0x19c5f5,7,12),(0x2b859d89,7,25),(0x1f115a6f,7,36),(0x58ed5cf8,7,45),(0x1df67e89,7,52),(0xce218,8,8),(0x19cb39,8,9),(0x19bf6f,8,10),(0x19c28d,8,11),(0x19c7e5,8,12),(0xce3a1,9,9),(0x19c85c,9,10),(0x19c944,9,11),(0x19c2ad,9,12),(0x6a9aa707,9,25),(0x5d70ac7f,9,50),(0xce335,10,10),(0x19c026,10,11),(0x19ce2c,10,12),(0xce1fb,11,11),(0x19c754,11,12),(0x43a6c092,11,49),(0xce259,12,12),(0x117e6022,14,36),(0x292d630f,14,48),(0x57349ef,14,50),(0x784264f,14,52),(0x8a1e847,17,43),(0x149a6db,17,50),(0xa0a04cf,18,43),(0x628bc1c,18,50),(0x94e98fd,23,50),(0x72f88ca,24,25),(0x86f43f,24,31),(0x6d116e43,24,35),(0x29f32e59,24,36),(0x1fb15663,24,47),(0x13cfb089,24,49),(0x1512d683,24,50),(0x285f9850,24,52),(0x673d0bc,25,29),(0x14875f9,25,39),(0x252df902,25,43),(0xf4b1592,25,48),(0x460d32e,25,51),(0x3b5bc147,25,53),(0x10840401,27,36),(0x2b83732,27,47),(0xa2be237,27,50),(0xf184d4,29,35),(0x1045403,29,39),(0xf0055d4,29,43),(0x4a41b07,29,49),(0x5053188,29,50),(0x7391566,29,51),(0xb296bcf,29,53),(0x64ac62d,31,34),(0xa1b34da,31,51),(0xf8fa44d,33,43),(0xbe2f0c4d,34,35),(0x4329ca35,34,45),(0x2340601c,34,49),(0x15ce431c,34,53),(0xb9b5791a,35,52),(0x3a714c06,36,53),(0x1d7802b,39,44),(0x5b4cfa9,39,49),(0x1ae18a4,39,54),(0x1bd5f0f8,43,43),(0x169a6e7f,43,44),(0x1b08d47f,43,48),(0x1acf8d07,43,49),(0x2c556689,43,53),(0x16cfa40e,43,54),(0x1e72d00c,45,45),(0x5659c7c9,45,50),(0x5643ee5,45,51),(0x38fcd224,47,49),(0x77087347,48,50),(0x5bac3026,50,53),(0x2a6cda2e,50,54),(0xb65504ea,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x98f7c,![3,13,-16,-7,-6,23,-15,8,22,3,21,-28,-40]),(0x6f09c,![7,40,-19,33,5,-2,-25,7,-10,-3,-3,21,2]),(64418,![6,-40,-15,34,-7,20,-16,2,-36,5,30,-21,17]),(0x517e8b4,![2,-3,-2,2,4,-2,1,2,1,-3,-1,0,-2]),(0x115c47,![3,-40,10,0,-2,-4,11,-20,-16,13,-2,9,23]),(0x67233,![17,14,1,40,15,-17,-3,4,-26,-24,-12,7,18]),(0x1ba9de1,![4,-2,-3,1,-1,3,-2,4,-3,2,2,1,-2]),(0x92531,![9,-13,-20,6,33,3,23,2,19,10,-40,19,-24]),(81706,![1,33,-10,-34,17,38,6,-2,-40,24,-40,-34,33])]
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
theorem conclusion : AffineWireTree.Solves t224 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N224

namespace W113Vega13.C00.N227
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t227
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t227.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x43571,0x110101000210,[.raw 2 0x35ddff7 23 0x1350205340532052f052d021a021902160212020e0a13]⟩,⟨2,58748,0x101101211000,[.raw 2 0x375dd7f 8 0x130020133020004]⟩,⟨2,0x3eb54,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020a34052d0a23021f021e061d0219080d1911]⟩,⟨2,32650,0x1000100111200,[.raw 2 0x1fdf57f 17 0x12c0205340a23021f021d021b040e0f0d]⟩,⟨2,38605,0x120101011001,[.raw 2 0x37ddd7d 10 0x1320200040133020904]⟩,⟨2,0x1e1d9,0x1010010200110,[.raw 2 0x1df7fd7 8 0x133020130020004]⟩,⟨2,2063,0x101101211001,[.raw 2 0x375dd7d 8 0x130020004013302]⟩,⟨2,0x2a240,0x121101011001,[.raw 2 0x375dd7d 10 0x1320209020006013302]⟩,⟨2,39296,0x1020010100110,[.raw 2 0x1ff77d7 10 0x1330201320209020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t227.length) := [(6578,0,0),(12923,0,1),(13141,0,2),(13009,0,3),(12972,0,4),(13256,0,5),(13159,0,6),(12904,0,7),(13265,0,8),(13419,0,9),(13237,0,10),(12946,0,11),(13059,0,12),(511,0,39),(4775,0,40),(0xbdbc0,0,47),(6402,1,1),(13088,1,2),(13145,1,3),(12988,1,4),(13025,1,5),(13174,1,6),(13471,1,7),(13522,1,8),(13516,1,9),(13210,1,10),(12734,1,11),(12760,1,12),(6486,2,2),(12808,2,3),(12805,2,4),(13420,2,5),(13431,2,6),(13274,2,7),(13249,2,8),(13070,2,9),(13184,2,10),(13165,2,11),(13064,2,12),(6338,3,3),(12526,3,4),(13896,3,5),(13640,3,6),(13350,3,7),(13091,3,8),(12622,3,9),(13303,3,10),(0x36acea,3,11),(13083,3,12),(3782,3,40),(0x344ff9,3,47),(0x55ee35,3,54),(5944,4,4),(14434,4,5),(13814,4,6),(12578,4,7),(12871,4,8),(12533,4,9),(14056,4,10),(13078,4,11),(13270,4,12),(5907,5,5),(12323,5,6),(13662,5,7),(13418,5,8),(13963,5,9),(12335,5,10),(12878,5,11),(12951,5,12),(6276,6,6),(13015,6,7),(13103,6,8),(13720,6,9),(13024,6,10),(12891,6,11),(13188,6,12),(6115,7,7),(12360,7,8),(12383,7,9),(14364,7,10),(13034,7,11),(13667,7,12),(6258,8,8),(12642,8,9),(13753,8,10),(13419,8,11),(13672,8,12),(6073,9,9),(13182,9,10),(14107,9,11),(13562,9,12),(5764,10,10),(13683,10,11),(12656,10,12),(6161,11,11),(12915,11,12),(0x1212f5,11,18),(0x1d336,11,22),(0x36a7a,11,23),(0x4d0bb0,11,36),(6337,12,12),(0x28ef0,12,14),(38214,12,22),(0x182756,12,35),(0x167f59,12,51),(0x30e6d,14,18),(33603,14,29),(0x58a1f,14,34),(0x9f102,14,36),(0x77e45,14,54),(0x3927c,18,25),(0x1a511,18,35),(67314,18,45),(57873,18,48),(0xf6ab0,18,50),(0x9c54d,18,52),(0x22985,19,25),(0x3bcbc,22,34),(54947,22,54),(49791,23,47),(0x2362e,24,45),(0x27374,25,29),(0xadde1,25,34),(0x727e6,25,36),(15050,25,39),(12312,25,41),(15061,25,42),(0xc6fb2,25,50),(0x854ff,25,54),(0x5e5ed,26,34),(0x35f27,29,35),(0x82193,29,45),(0x13731b,29,50),(0x7d73f,29,52),(11124,31,40),(0xe2376,34,44),(0x1f7cc5,34,45),(56138,34,47),(0x2f162,34,52),(0x195ad8,35,36),(7426,35,39),(34100,35,40),(0x2e7bc8,35,54),(0x1bd8f7,36,45),(0x1a5f4b,36,47),(0x19adbb,36,50),(0xf4f76,36,52),(0x271c9f,36,53),(20517,39,43),(18527,39,45),(59183,39,50),(22159,39,52),(51550,39,53),(5278,40,43),(26093,40,45),(8862,40,52),(48039,42,53),(0xce456,44,47),(0x1693ac,45,47),(0x95113,45,48),(27295,45,50),(0xf7e5b,45,54),(0x16e513,47,48),(0x9dcbd,47,49),(0x5a753,47,52),(0x1d604d,50,54),(0x483a6,52,54),(0x49dcd,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(499,![19,39,17,23,34,-22,-22,-27,-40,-33,-12,39,36]),(23,![5,4,-8,-16,-3,13,22,25,11,-26,-40,32,-9]),(582,![3,-7,5,17,39,-40,-19,29,19,30,-35,-8,-14]),(1431,![31,-7,2,-29,0,-2,13,-38,5,40,-15,17,6])]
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
theorem conclusion : AffineWireTree.Solves t227 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N227

namespace W113Vega13.C00.N228
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t228
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t228.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1afbffb5b03f6fec74a,0x110102000110,[.raw 2 0x35dffd7 33 0x135027d36643464327d2d642c042801270196230182193c17460e04d80303db19]⟩,⟨2,0xc8f45183472094880de,0x110101000210,[.raw 2 0x35ddff7 22 0x135027d3619347d2d192c01280426641a0a0e029311]⟩,⟨2,0x2a55d0c0ae66f59517a,0x110110200110,[.raw 2 0x35d7fd7 12 0x13502220207060136020304]⟩,⟨2,0x15c0d6ad6fce22864eb6,0x110110201100,[.raw 2 0x35d7f5f 12 0x1330130012d060136020104]⟩,⟨2,0x7abd5f35f61c7cd519a,0x101101211000,[.raw 2 0x375dd7f 8 0x130020133020004]⟩,⟨2,0x4129fc12f8421d0fb28,0x120101011001,[.raw 2 0x37ddd7d 10 0x1320200040133020904]⟩,⟨2,0x5d567a1086b27e84738,0x120101000110,[.raw 2 0x37ddfd7 21 0x1350205360a32052d0a22021902180416020d0a11]⟩,⟨2,0xef27a4422f34b64dc02,0x1000100111200,[.raw 2 0x1fdf57f 17 0x12c0205340a23021f021d021b040e0f0d]⟩,⟨2,0x11ebee322e9df59e61ac,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020a34052d0a23021f021e061d0219080d1911]⟩,⟨2,0x781b8c9112e2130a0a0,0x110101021000,[.raw 2 0x35ddf7f 27 0x132020a3405330f2f052d052b012a0221041d101a0419060d2d17]⟩,⟨2,0x94d07ba6f1c8ebfcc0a,0x110101000201,[.raw 2 0x35ddffd 14 0x1360135012d060134020c020106]⟩,⟨2,0x1efc96ca673af17c90d8,0x121101010001,[.raw 2 0x375ddfd 28 0x7d3619341932192f7d2d012801270326641d0a0e01fa150133020304]⟩,⟨2,0xa4dbf49b810daefad4,0x110112000110,[.raw 2 0x35d7fd7 10 0x1350207040136020304]⟩,⟨2,0x1260ea746cf010c7382,0x110110001102,[.raw 2 0x35d7f5f 8 0x12d020136020104]⟩,⟨2,0xe7961b789da3c1dd10c,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013602]⟩,⟨2,0x56aa23989893198b306,0x1010010200110,[.raw 2 0x1df7fd7 23 0x1330205360a30052d052b021f021d0219021602120f13]⟩,⟨2,0x275bdbf3a63aecc25ea,0x1021010100110,[.raw 2 0x1f777d7 10 0x1330209040132020004]⟩,⟨2,0x35c7f48f0e3f5069fe,0x1001012110001,[.raw 2 0x1f775fd 26 0x7d3619341932192f7d2d01280127032664190a0e01fa15013102]⟩,⟨2,0xf21a57792ac6ce69ee,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x1360205340a22021f021e021d04100f0d]⟩,⟨2,0x2219b44cf33f6f0432e,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x136020131020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t228.length) := [(0x2ca19cf9ed5ad4a469d4,3,13),(0x8901cef23f6c60756e,3,38),(0x489cd663a19f44a4cce4,11,33),(0x3b9f1b8dccc73a3e358,13,18),(0x90edfca3c4353175630,13,26),(0x1b4f3ed9a404f775380c,13,45),(0xa510b8fccf245e4ccda,13,49),(0xc717129bc6cf1f15648,13,50),(0xf70dacbb01950a598a4,14,16),(0x1f151dc7a74975627b34,14,18),(0x6e936f6fc5016cab7ac,14,26),(0x6537285c818a8bf20b8,14,44),(0x17755d057d89d7bc3464,16,16),(0x8649e7d5c2b96ca93a0,16,26),(0x1783a034c48d2584ac10,16,43),(0x2e47b41b24417a4b353c,16,49),(0xfff086ace7740d98c0,16,51),(0x13817b128ee5b94998b4,17,29),(0x64e3364384cc06168c8,17,43),(0x1a1e337a80c5ec49c230,17,44),(0x3b22257c544a1e9cae58,18,43),(0x284cf0f529e993414f86,18,50),(0x289095d3bb6bb826d0e8,18,52),(0x176e6d8709ebaa769c0,19,50),(0x2ccba0ca127af4a7168,19,52),(0x1f1f7084f1569243b62a,19,54),(0x15c801ff9ef37fdf6d12,20,52),(0x4b68a1c6a1571fbc064,20,53),(0x144ee8c6ae3e7dc179fc,22,25),(0x1607ff43ca225905ea0,22,39),(0x6b99ddfa66823895253c,22,45),(0x16152b17ed9b4c0ff850,23,52),(0xd5271f62155a3a94ac,24,43),(0x6537285c818a8bf20b8,24,47),(0x2e86eef226d4dc9b7328,24,50),(0x2b858c79f61f48803968,24,52),(0x161d9ce1bebb7ca9e2c0,24,53),(0x84b474627c59bb26b0,24,54),(0x11d3656db52f976ace38,25,25),(0xe82874e667080e973c,25,42),(0x1677dbb13d88f5aa6820,26,43),(0x153cb88ea8d9a2bb1404,26,47),(0xb37aa445fc048c224ac,27,29),(0x1c4423a6274e4fa7ca8,27,50),(0x32d327682b5c0e942bba,27,53),(0x27b8358f90ee656abc4,29,29),(0x950933c50721a16110,29,38),(0x2013f5d99220c3ef9862,29,50),(0x3d09a6d63f60b24caf66,29,52),(0xc69f814e1b1cb213d4c,29,54),(0x1379a07774bb4a29f7c,31,39),(0x2c5bff67e681fb06773e,31,50),(0x4bf7c281c6c28b15332,31,53),(0x7978fb7be171cc384850,32,36),(0x407aecba0552679e81e6,32,45),(0xab45762bfe6e1497f9a,33,43),(0x13cfc3021ca75b33bf54,33,50),(0x2f98790eefc8e5144e5,38,45),(0xe5b3052223b5fd3001,38,50),(0x1817c39d39da36935a,39,39),(0x23edcc2178a60133ac6,39,45),(0xfed1616ea6c56c3d71,39,49),(0x58af31530528a39feef,39,50),(0x57d207e6cff3467c86d,39,51),(0x542b4959bf5ba2fdfb8,39,52),(0x4ad833875be17c7db5d,39,53),(0xd2db5b2d50d38613b8c,39,54),(0xaafbae1dc2b400f3b94,41,50),(0x4cabd7209886c2fbfdc,41,54),(0x3649cc005a1e7e9679c0,43,44)]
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
theorem conclusion : AffineWireTree.Solves t228 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N228

namespace W113Vega13.C00.N230
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t230
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t230.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3ffab032080e7ef84880,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013502]⟩,⟨2,0x607574dcdef2c041e06,0x101101211000,[.raw 2 0x375dd7f 8 0x130020133020004]⟩,⟨2,0x4302a8e5084572171964,0x110010001211,[.raw 2 0x35f7f75 10 0x13602012f0209020606]⟩,⟨2,0x1b7574f2fec3f95d044e,0x120101011001,[.raw 2 0x37ddd7d 10 0x1320200040133020904]⟩,⟨2,0x57812efe54ed05461642,0x1000100121100,[.raw 2 0x1fdf75f 35 0x12c0203f43603f43432320129092832235a205a1e02a21d6e1b01c81903860d0bdc19]⟩,⟨2,0x5e6f140fea4745a15b4,0x1020010100110,[.raw 2 0x1ff77d7 10 0x1330201320209020006]⟩,⟨2,0x2454b4e1641a32e34e9a,0x1001010121100,[.raw 2 0x1f7775f 31 0x134020c0437361933373205311e2f012a32240821201d16190a120a006919]⟩,⟨2,0x23723f2cad92277e82c8,0x101101211001,[.raw 2 0x375dd7d 8 0x130020004013302]⟩,⟨2,0xc8b2dccf30d6fa13ea,0x121101011001,[.raw 2 0x375dd7d 10 0x1320209020006013302]⟩,⟨2,0xac86e774e0069bf3b8a,0x1010010200111,[.raw 2 0x1df7fd5 8 0x133020004013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t230.length) := [(0x71e59799165395a1432,6,39),(0x246a34498a6113343f68,9,39),(0x26690f86b233bbf2027d8,11,18),(0xfa33465d30fc6a0b24d0,11,22),(0xb9ab4fecd7adfdd058b6,11,44),(0x379864f1ff388507f8f94,11,49),(0x10b7743ed88253a09b504,12,51),(0x159984f2c3fad566df54,13,25),(0x3ab5d1739f60d54b3fec,13,49),(0x1c13c3d48eb802e3dfa8,14,19),(0x4011e859433fbcb5a914,14,34),(0x6c77a125b8a4d561ea4,14,39),(0xc62546ec5a7384172a5c,14,53),(0x14c5d90363ec037eb2d8,14,54),(0x36b55e25b25e8df766ac,16,25),(0x30f13313abd4257c7b90,16,47),(0x1610c2f3ae9bbcb3d6b86,16,50),(0x5e28fbfc89caaef27042,16,54),(0x4cfb9fa3dd20e14a15b2,17,47),(0x522edec24a4d77a26454,18,47),(0x39b6d336d8c43a86cfaa,18,51),(0x531269b0027c575c975c,18,54),(0x305e619e6ff4fcd5f83c,19,25),(0x6ee538be2ab791708280,19,35),(0x5e8e0760e9f683b59d62,19,50),(0x172a3db355413a9d0686,19,51),(0x8562c91e1ee8b803ed16,19,54),(0x7411c417c65bbac42b4,20,25),(0xeef17abde519b6a5e14,20,50),(0x2d66420c0cc483d23116,20,51),(0x4ad785f32a8c9670ede0,20,52),(0x9dc576a17e5b2b65bf0,21,39),(0x37f3abf5c8fb19f0e308,22,34),(0x48ed9b84b41afe52534,22,41),(0x6a81d2e0fd0d639eb4b2,22,47),(0x528d1a63760a1ab59cc4,22,51),(0x10be10871d5210a0a4e9e,22,54),(0x2bff9c24aab4998d3a2,23,39),(0xa1eb962b697f039fe21a,23,50),(0xfdf44352a3c3623a0f0,23,52),(0xa6782d276902577ffc5c,24,34),(0x197bf50d6d7588305d9c,24,35),(0x4a26c48da126d39ddba,24,48),(0x1f27c5a9d429a9a58a18,24,50),(0x48c82339c90a094ca398,25,29),(0xfdd8f4b1ee95d54f54c,25,31),(0x22b0b879f318cdf33c6,25,39),(0x20357f97a16dc2ac980,25,40),(0x1858e7a726ad63f4a04,25,41),(0xe69ff39c6379a6d911e8,26,47),(0x1294d6a0550a8c35602e,26,54),(0x1ea1ded8771bcf186a6c,27,34),(0xa35bfc0a997fa34d38,27,39),(0x54103f15b9933455c28,28,29),(0x260c2393c22a9e109ef0,29,29),(0xdee438569a6d03df1d28,29,35),(0x63f01d1f8191ba864c6,29,40),(0x5c1ef8306a5c36597ca,29,42),(0x48f0127d52564304b6cc,29,50),(0x3064ff6162d1d594ea80,30,36),(0x5686f9131f4833dd516,31,50),(0x17f828a36ce7250aea42,32,47),(0x6abb9216000c607bec3e,33,47),(0x93a33c84bec773440510,33,50),(0x41794a7690317ff4729a,33,54),(0xd19a67dc25fc5a52396,34,42),(0x42556d03ec2f4f8542e2,36,42),(0x416776f45e5a4aab8f7c4,36,52),(0x1fbf9569228e62e63381,39,47),(0x1e63503b170f9efb7058,39,49),(0x1520843d407741f1e2a4,39,52),(0x1fb301f9a8b5603192fa,40,53),(0x1114ccbd292d5f7ece7f,41,49),(0xcb7770bb36b06810e5a,42,53),(0xcad488eb48a2eb106a4,44,50),(0x21c51ab58778618446cc,45,45),(0x24b3ac8fae948635f100,45,52),(0x5016626f940fabe31359,48,48),(0x1a211006d4497bfaa4f2,50,50),(0x8c798ce22a8c6b89754b,51,53),(0x1f7d45faec339c002f532,52,53),(0x48c1fbbebadbe067e242,54,54)]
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
theorem conclusion : AffineWireTree.Solves t230 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N230

namespace W113Vega13.C00.N231
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t231.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2204e,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013502]⟩,⟨2,0x38142,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020a34052d0a23021f021e061d0219080d1911]⟩,⟨2,0x21063,0x1000100111200,[.raw 2 0x1fdf57f 17 0x12c0205340a23021f021d021b040e0f0d]⟩,⟨2,5265,0x101101211000,[.raw 2 0x375dd7f 8 0x130020133020004]⟩,⟨2,0x1a47d,0x101101211001,[.raw 2 0x375dd7d 8 0x130020004013302]⟩,⟨2,67723,0x120101011001,[.raw 2 0x37ddd7d 10 0x1320200040133020904]⟩,⟨2,0x18bc0,0x121101011001,[.raw 2 0x375dd7d 27 0x536053505340a320531052d041d02160212020e0a000f17013302]⟩,⟨2,0x342f4,0x110210001111,[.raw 2 0x35f7f55 8 0x12d020104013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t231.length) := [(9930,0,0),(18175,0,1),(19675,0,2),(20146,0,3),(19926,0,4),(19959,0,5),(18963,0,6),(19375,0,7),(19564,0,8),(20526,0,9),(18490,0,10),(0x875943,0,11),(18991,0,12),(9849,1,1),(19500,1,2),(18561,1,3),(17267,1,4),(19342,1,5),(21074,1,6),(20114,1,7),(19279,1,8),(18683,1,9),(21035,1,10),(19634,1,11),(20950,1,12),(0x1e58c6,1,45),(0x102712,1,50),(0xf572b,1,51),(9561,2,2),(18899,2,3),(19188,2,4),(19525,2,5),(20034,2,6),(19307,2,7),(19323,2,8),(19204,2,9),(19696,2,10),(20006,2,11),(19941,2,12),(9353,3,3),(19811,3,4),(19749,3,5),(19758,3,6),(18728,3,7),(19389,3,8),(20202,3,9),(19259,3,10),(0x10f66c9,3,11),(19770,3,12),(0xf193c,3,45),(0x18bc7,3,47),(0x38a289,3,50),(0x4cd85d,3,51),(0x1e0739,3,52),(10634,4,4),(20441,4,5),(18474,4,6),(18392,4,7),(18857,4,8),(20921,4,9),(18190,4,10),(19623,4,11),(19868,4,12),(9681,5,5),(18742,5,6),(19088,5,7),(19829,5,8),(20196,5,9),(18883,5,10),(19156,5,11),(18634,5,12),(9750,6,6),(20448,6,7),(19914,6,8),(18416,6,9),(20466,6,10),(18706,6,11),(18837,6,12),(9882,7,7),(19722,7,8),(18949,7,9),(20284,7,10),(19738,7,11),(19659,7,12),(9551,8,8),(19055,8,9),(19561,8,10),(20137,8,11),(20039,8,12),(9971,9,9),(18155,9,10),(20019,9,11),(19189,9,12),(10211,10,10),(19219,10,11),(19949,10,12),(9420,11,11),(18213,11,12),(0x55870,11,18),(0xec215,11,29),(0x96555,11,36),(0x33fc49,11,49),(9249,12,12),(0x67bfb,12,25),(0x2e2fb,12,50),(0xb1c8d,14,34),(0x907e3,14,36),(0x1a845,14,53),(91320,16,51),(73358,18,25),(55042,18,29),(63285,18,45),(0x3b933,18,47),(0x531c0,18,50),(0x59e7d,18,52),(29450,19,25),(32381,20,50),(23045,22,34),(2706,22,39),(0x69103,23,50),(0x66d58,24,50),(0x33f3b,25,29),(0x10fd66,25,34),(0x87c61,25,36),(6133,25,39),(0x2b14d,25,45),(0x25c12,25,49),(74951,26,34),(70099,29,31),(0x1e187b,29,35),(0x14a699,29,36),(12579,29,39),(0x1a72a,29,48),(0x450bc,29,49),(0xcb18c,29,50),(6921,31,34),(7273,33,39),(0xdd248,34,35),(0x28aa3e,34,45),(0x3eb5b,34,51),(0xaf123,34,52),(0x4386df,35,36),(0x25e61,35,39),(0x13fd9d,35,47),(0x19987e,35,53),(0x10248b,36,43),(0x30c0e1,36,45),(0x26e92a,36,50),(0x2cde70,36,51),(0x2e7315,36,52),(54974,39,47),(76139,39,49),(17840,39,50),(7859,39,51),(45969,39,52),(0x87e2c,43,47),(0xe6770,44,47),(8224,44,52),(0x5f18d,45,50),(0x5da95,45,53),(0xb7463,47,48),(0x15ba2c,47,49),(0x46234,50,53),(0x2895a,51,53),(0xb69bd,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(558,![0,36,17,24,4,-23,-2,19,26,-1,-21,-21,-40]),(53,![36,-39,-5,12,33,14,-24,-18,6,40,-39,14,-25]),(0x22d65,![2,3,-1,1,2,0,0,0,-2,-4,-1,2,1]),(390,![17,30,-11,8,18,5,-5,3,-17,-40,-9,15,6]),(1143,![1,-23,-16,-20,-16,13,40,-4,-15,0,-10,32,40]),(2558,![5,23,6,-3,-40,-14,26,25,18,-13,9,7,-17]),(930,![40,11,-24,-39,24,-18,12,-28,22,20,-3,12,-26])]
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
theorem conclusion : AffineWireTree.Solves t231 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N231

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve231 : AffineWireTree.Solves t231 goal := N231.conclusion
theorem solve230 : AffineWireTree.Solves t230 goal := N230.conclusion
theorem solve229 : AffineWireTree.Solves t229 goal := AffineWireTree.combine t229 l229 goal solve230 solve231
theorem solve228 : AffineWireTree.Solves t228 goal := N228.conclusion
theorem solve227 : AffineWireTree.Solves t227 goal := N227.conclusion
theorem solve226 : AffineWireTree.Solves t226 goal := AffineWireTree.combine t226 l226 goal solve227 solve228
theorem solve225 : AffineWireTree.Solves t225 goal := AffineWireTree.combine t225 l225 goal solve226 solve229
theorem solve224 : AffineWireTree.Solves t224 goal := N224.conclusion
theorem solve223 : AffineWireTree.Solves t223 goal := N223.conclusion
theorem solve222 : AffineWireTree.Solves t222 goal := AffineWireTree.combine t222 l222 goal solve223 solve224
theorem solve221 : AffineWireTree.Solves t221 goal := N221.conclusion
theorem solve220 : AffineWireTree.Solves t220 goal := N220.conclusion
theorem solve219 : AffineWireTree.Solves t219 goal := AffineWireTree.combine t219 l219 goal solve220 solve221
theorem solve218 : AffineWireTree.Solves t218 goal := N218.conclusion
theorem solve217 : AffineWireTree.Solves t217 goal := N217.conclusion
theorem solve216 : AffineWireTree.Solves t216 goal := N216.conclusion
theorem solve215 : AffineWireTree.Solves t215 goal := AffineWireTree.combine t215 l215 goal solve216 solve217
theorem solve214 : AffineWireTree.Solves t214 goal := N214.conclusion
theorem solve213 : AffineWireTree.Solves t213 goal := AffineWireTree.combine t213 l213 goal solve214 solve215
theorem solve212 : AffineWireTree.Solves t212 goal := N212.conclusion
theorem solve211 : AffineWireTree.Solves t211 goal := AffineWireTree.combine t211 l211 goal solve212 solve213
theorem solve210 : AffineWireTree.Solves t210 goal := AffineWireTree.combine t210 l210 goal solve211 solve218
theorem solve209 : AffineWireTree.Solves t209 goal := AffineWireTree.combine t209 l209 goal solve210 solve219
theorem solve208 : AffineWireTree.Solves t208 goal := AffineWireTree.combine t208 l208 goal solve209 solve222
theorem solve207 : AffineWireTree.Solves t207 goal := AffineWireTree.combine t207 l207 goal solve208 solve225
theorem solve206 : AffineWireTree.Solves t206 goal := N206.conclusion
theorem solve205 : AffineWireTree.Solves t205 goal := N205.conclusion
theorem solve204 : AffineWireTree.Solves t204 goal := N204.conclusion
theorem solve203 : AffineWireTree.Solves t203 goal := N203.conclusion
theorem solve202 : AffineWireTree.Solves t202 goal := AffineWireTree.combine t202 l202 goal solve203 solve204
theorem solve201 : AffineWireTree.Solves t201 goal := AffineWireTree.combine t201 l201 goal solve202 solve205
theorem solve200 : AffineWireTree.Solves t200 goal := N200.conclusion
theorem solve199 : AffineWireTree.Solves t199 goal := AffineWireTree.combine t199 l199 goal solve200 solve201
theorem solve198 : AffineWireTree.Solves t198 goal := AffineWireTree.combine t198 l198 goal solve199 solve206
theorem solve197 : AffineWireTree.Solves t197 goal := N197.conclusion
theorem solve196 : AffineWireTree.Solves t196 goal := N196.conclusion
theorem solve195 : AffineWireTree.Solves t195 goal := AffineWireTree.combine t195 l195 goal solve196 solve197
theorem solve194 : AffineWireTree.Solves t194 goal := N194.conclusion
theorem solve193 : AffineWireTree.Solves t193 goal := N193.conclusion
theorem solve192 : AffineWireTree.Solves t192 goal := AffineWireTree.combine t192 l192 goal solve193 solve194
theorem solve191 : AffineWireTree.Solves t191 goal := N191.conclusion
theorem solve190 : AffineWireTree.Solves t190 goal := AffineWireTree.combine t190 l190 goal solve191 solve192
theorem solve189 : AffineWireTree.Solves t189 goal := AffineWireTree.combine t189 l189 goal solve190 solve195
theorem solve188 : AffineWireTree.Solves t188 goal := AffineWireTree.combine t188 l188 goal solve189 solve198
theorem solve187 : AffineWireTree.Solves t187 goal := AffineWireTree.combine t187 l187 goal solve188 solve207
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
    have v3 : Valid t3 x := by
      refine push_valid 38 t2 ⟨l2, false⟩ x v2 ?_
      change 0 ≤ evalLinear l2 x
      rw [e2]
      exact hpos 3469 (by decide)
    have e3 : evalLinear l3 x = signedMass w 1340 := eval_mask w 1340 l3 (by decide +kernel)
    have v4 : Valid t4 x := by
      refine push_valid 38 t3 ⟨l3, false⟩ x v3 ?_
      change 0 ≤ evalLinear l3 x
      rw [e3]
      exact hpos 1340 (by decide)
    have e4 : evalLinear l4 x = signedMass w 4404 := eval_mask w 4404 l4 (by decide +kernel)
    have v5 : Valid t5 x := by
      refine push_valid 38 t4 ⟨l4, false⟩ x v4 ?_
      change 0 ≤ evalLinear l4 x
      rw [e4]
      exact hpos 4404 (by decide)
    have e5 : evalLinear l5 x = signedMass w 5255 := eval_mask w 5255 l5 (by decide +kernel)
    have v185 : Valid t185 x := by
      refine push_valid 38 t5 ⟨negLinear l5, true⟩ x v5 ?_
      change 0 < evalLinear (negLinear l5) x
      rw [evalLinear_neg, e5]
      exact neg_pos.mpr (hneg 5255 (by decide))
    have e185 : evalLinear l185 x = signedMass w 3406 := eval_mask w 3406 l185 (by decide +kernel)
    have v186 : Valid t186 x := by
      refine push_valid 38 t185 ⟨l185, false⟩ x v185 ?_
      change 0 ≤ evalLinear l185 x
      rw [e185]
      exact hpos 3406 (by decide)
    have e186 : evalLinear l186 x = signedMass w 3416 := eval_mask w 3416 l186 (by decide +kernel)
    have v187 : Valid t187 x := by
      refine push_valid 38 t186 ⟨l186, false⟩ x v186 ?_
      change 0 ≤ evalLinear l186 x
      rw [e186]
      exact hpos 3416 (by decide)
    exact solve187 x (fun j => hw.nonneg _) (weights_mass w hw) v187
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
