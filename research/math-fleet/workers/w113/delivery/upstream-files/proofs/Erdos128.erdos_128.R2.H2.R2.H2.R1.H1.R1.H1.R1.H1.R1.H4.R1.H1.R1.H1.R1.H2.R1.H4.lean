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
def t483 := AffineClosure.negative t185 l185
def l483 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1047 := AffineClosure.negative t483 l483
def l1047 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t1048 := AffineClosure.positive t1047 l1047
def l1048 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,1,1,1,-1]
def t1049 := AffineClosure.positive t1048 l1048
def l1049 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1050 := AffineClosure.positive t1049 l1049
def l1050 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,-1]
def t1051 := AffineClosure.positive t1050 l1050
def l1051 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t1052 := AffineClosure.positive t1051 l1051
def l1052 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t1053 := AffineClosure.positive t1052 l1052
def t1054 := AffineClosure.negative t1052 l1052
def t1055 := AffineClosure.negative t1051 l1051
def l1055 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t1056 := AffineClosure.positive t1055 l1055
def t1057 := AffineClosure.negative t1055 l1055
def t1058 := AffineClosure.negative t1050 l1050
def t1059 := AffineClosure.negative t1049 l1049
def t1060 := AffineClosure.negative t1048 l1048
def l1060 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t1061 := AffineClosure.positive t1060 l1060
def t1062 := AffineClosure.negative t1060 l1060
def t1063 := AffineClosure.negative t1047 l1047
def l1063 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1064 := AffineClosure.positive t1063 l1063
def l1064 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1065 := AffineClosure.positive t1064 l1064
def t1066 := AffineClosure.negative t1064 l1064
def t1067 := AffineClosure.negative t1063 l1063
def l1067 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1068 := AffineClosure.positive t1067 l1067
def l1068 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1069 := AffineClosure.positive t1068 l1068
def l1069 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t1070 := AffineClosure.positive t1069 l1069
def l1070 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1071 := AffineClosure.positive t1070 l1070
def t1072 := AffineClosure.negative t1070 l1070
def t1073 := AffineClosure.negative t1069 l1069
def t1074 := AffineClosure.negative t1068 l1068
def l1074 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1075 := AffineClosure.positive t1074 l1074
def t1076 := AffineClosure.negative t1074 l1074
def l1076 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t1077 := AffineClosure.positive t1076 l1076
def t1078 := AffineClosure.negative t1076 l1076
def t1079 := AffineClosure.negative t1067 l1067
def l1079 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t1080 := AffineClosure.positive t1079 l1079
def t1081 := AffineClosure.negative t1079 l1079
end W113Vega13.C00

namespace W113Vega13.C00.N1053
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1053
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1053.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x35931caaf97ecc258e255d4,0x110101020110,[.raw 2 0x35ddfd7 33 0x1a532642f412c0327322114204c1d0a1a0a1914180a10140d0289190131020304]⟩,⟨2,0x24fe5a9b6eb44ac6cee319a,0x110121000110,[.raw 2 0x35ddfd7 27 0x1af32322f022903276424281f1e1d0a1b1e1801fa130131020304]⟩,⟨2,0x1a920e4f2425f21a2f215ea,0x210010001111,[.raw 2 0x3df7f55 10 0x1350201370131013006]⟩,⟨2,0x17813f00a6f7579be78458e,0x120010001111,[.raw 2 0x37f7f55 32 0x1350203db3801c83401c82f02de2c0b280b27032602ca1d01be191e1504a615]⟩,⟨2,0x1bff0b4595d3c0e99f7136c,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1370135013106013002]⟩,⟨2,0x4af2dcab06ab967aeef7bee,0x120101010001,[.raw 2 0x37dddfd 10 0x1330201380209020106]⟩,⟨2,0x4e507dedad1b1e27287d07e,0x1020010101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x388dea95ed4951629eb318,0x110101020100,[.raw 2 0x35ddfdf 29 0xa340f330f320a2f052c0220021d021a0218020d191501310203020106]⟩,⟨2,0x1da5b80a2ea5de92df6557c,0x1001010120100,[.raw 2 0x1f777df 16 0x1320131012c02090801330203020106]⟩,⟨2,0x9447d51173701e1bf2eeca,0x1001010120110,[.raw 2 0x1f777d7 16 0x1320131012c020902010a0133020304]⟩,⟨2,0x71b6e4b656f58f7d2c0a3e,0x1001010121110,[.raw 2 0x1f77757 16 0x1320131012c0209020302010c013302]⟩,⟨2,0xb43cbf8bcbbae843ab2f86,0x1010010201110,[.raw 2 0x1df7f57 31 0x1380201040f360a3405330531052f052b0a23081d0619021504120a001919]⟩,⟨2,0x6f6cbe16921faf1d0e11a2,0x1010010201100,[.raw 2 0x1df7f5f 23 0x138020a360530052b0221061d04190216021504131413]⟩,⟨2,0x2de8636bb878a66b72dc7a4,0x101101210001,[.raw 2 0x375ddfd 31 0xf360a3405330531052f052b0a23081d0619021504120a0019190138020104]⟩,⟨2,0x88148e5940ab1a23742324,0x110011000211,[.raw 2 0x35f5ff5 10 0x132020004012c020904]⟩,⟨2,0x2dfa3a366ab820326a99d0e,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x131026e3203276e2408211e1f081e161d1e18080d01dc0301cd15]⟩,⟨2,0x3172de00723392b9b1358a6,0x1000100210100,[.raw 2 0x1fdfddf 31 0x12f021e38143637350a3402271423021f141d0e1c1e19021606121e03411b]⟩,⟨2,0x8ca16cbeae3cd23499a656,0x1021101110000,[.raw 2 0x1f5d5ff 32 0x3db3801c83401c82f02de2c0b280b27032602ca1d01be191e1504a615013502]⟩,⟨2,0x8b0ddf15de62c474897dfa,0x100110201100,[.raw 2 0x37d7f5f 25 0x1360214380537052c0a2302210c1d08190416021202111415]⟩,⟨2,0x8d9698caa5a320da735a8e,0x1010010101200,[.raw 2 0x1df777f 19 0x138020536053505340a2c041d0419020e050f]⟩,⟨2,0xae904138e3a14d7a62f146,0x100110101200,[.raw 2 0x37d777f 19 0x136020538053505340a2c041d0419020e050f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1053.length) := [(0xdbca6a94a3f7c76dd4feb0,3,40),(0x341450647b4ffc22aa8762c,13,14),(0x3443942980d0c7b50fdb0c,13,18),(0x84060690a13daa0008cf0,13,21),(0x2aaa227654a4624a68b18c,13,25),(0x3e9c626b05785b0945b0ac,14,14),(0xb3c86794bcb00a1bfeb144,14,26),(0x2984c6cd93bf9444f8d0b26,14,53),(0x6bbc69cb81579edba8a36e8,15,44),(0x86b15c600dd2bfd5ac7898,15,53),(0x14fcf2071a2f9d75e68c76e,16,55),(0x21cd4cffd57a2b238ed907c,17,19),(0xfde2e5bcce10a494183c6a,17,43),(0x11fcd6d1776fc44cb6b7ad8,17,53),(0x8eba9087e5693f900ee75c,17,55),(0x5239e41bd08d87dad6ad37c,18,18),(0x13e7161360ce4df4a3de196,18,43),(0x5513c72eff90013cba2e59a,18,50),(0x39d65a3f302b9953bdd598,19,19),(0x70a04247ac4a0524cc5ebaa,19,50),(0x4a862fb263eda76fd8fa9bc,19,55),(0x83065c6044e2b33f622f0a4,20,50),(0x1d4280c600e5051cea4f3f6,20,56),(0x2edd18ac66b9e12b999a078,21,24),(0x3c138620e2589e99a67bbaa,21,49),(0xc094e09620777e2642884,22,24),(0x11d82c138b79f7853550694,22,39),(0x47c5ea59a98eae4d10b2418,23,29),(0x5336638c8b3f8037c0d5d88,23,49),(0x3279a2c93bffa595b3d7b9e,23,50),(0x2126902d05de9e3e39d52ec,23,56),(0xe03b32d21da46f60679884,25,25),(0xeb68986ab0ff2e25bb722e,25,39),(0xb41f5bf9f5f5a82801cbb2,25,40),(0x2ffc6fc8f5a9775c2fc51e,25,41),(0x2c44ee0b551aac146209216,26,47),(0x3281d23ee3741c0e65f211e,26,49),(0x4727390fbc653932d36dae8,27,29),(0x9f048358d9c3c07ab8d85c,27,54),(0x3531205c4621581e3e40b74,29,29),(0x6d518aeef204bd81d739c24,29,32),(0x1def75c8420f4c80e07882,29,38),(0x7a58df602b36fecf4ec0e,29,40),(0x5bf7729facd2b3b7ac43556,29,52),(0x97aabd8cd1703c6773c15a,31,39),(0x48f3ece1fde394b554efaa,31,40),(0x1842a4da2a922a21f1be3ec,32,44),(0x11609f745ba5cd8ee5b856c8,33,50),(0x1c17502f3d7b81945fcbb2a,33,55),(0x11d62586d0be1986c8fda6c,36,38),(0xfd46daf1c8f89499911fda,38,44),(0x58bb6b638c7a9f990c678c,38,53),(0x10e3c5b3648a9c4d5386783,38,54),(0x9190703b88ed06eb4b1e9,39,39),(0xc04a93d6557f30826bc991,39,46),(0x204eaf5e64d1c2316019eb3,39,47),(0xfe6d223ae808f662d07312,39,50),(0x226487dc501d20b75e1fc9b,39,52),(0x6c575ecccfa0012ea3e06,39,54),(0x1a75ea66489f0e863d9638,40,50),(0x492f38f88ecfa0677aec4c,40,51),(0x142989b7ee1223d9eae4284,40,52),(0x12cb635fa48b7246f0c48e,40,53),(0xc6fedf6f48679b3d37d1c7,40,56),(0x211cad8d23acf11653444a,41,47),(0x50f9fbce3970a7bc8f4152,41,52),(0x1998d6abecf48ca647268a0,42,44),(0x80fc8ae1183a01429b1ec1,42,49),(0x22d15d4b5aa43a6a83f595b,42,50),(0x129693dfccf1af23e9d7671,42,53),(0x1497950d8f322b5e9ae65d,42,54)]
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
theorem conclusion : AffineWireTree.Solves t1053 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1053

namespace W113Vega13.C00.N1054
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1054
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1054.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4db5fc9fce0ae,0x110121000110,[.raw 2 0x35ddfd7 27 0x1af32322f022903276424281f1e1d0a1b1e1801fa130131020304]⟩,⟨2,0x165929e311212,0x110121001110,[.raw 2 0x35ddf57 27 0x6e3203276e2408211e1f081e161d1e18080d01dc0301cd15013102]⟩,⟨2,0x8b8e05c261fbe,0x110101020001,[.raw 2 0x35ddffd 16 0x1330201320131012c0209020302010c]⟩,⟨2,0x7fb26cbf21812,0x110101021001,[.raw 2 0x35ddf7d 16 0x13302030401320131012c020902010a]⟩,⟨2,0x2286ac0667790,0x1001010121110,[.raw 2 0x1f77757 16 0x1320131012c0209020302010c013302]⟩,⟨2,0x6866b16a86ce0,0x201101111000,[.raw 2 0x3f5d57f 10 0x1300201370135013106]⟩,⟨2,0x31d9060c0a5c0,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c0205350532021d021c02190218020d0a0f]⟩,⟨2,0x36169d7839840,0x1201101110000,[.raw 2 0x1f5d5ff 10 0x1370131013006013502]⟩,⟨2,0x32b440802590,0x210010001111,[.raw 2 0x3df7f55 10 0x1350201370131013006]⟩,⟨2,0xaebb188895e0,0x1010100121100,[.raw 2 0x1ddf75f 14 0x12c020a04013801320131020308]⟩,⟨2,0xd29b1c8c7a00,0x1010010121100,[.raw 2 0x1df775f 14 0x1320131012c020a02030a013802]⟩,⟨2,0x90a8f50f3ae0,0x10100121100,[.raw 2 0x3ddf75f 14 0x12e02013801320131020c02030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1054.length) := [(0x5d7d41bd9a0a7c,3,13),(0x21b283cb8d1c4c,3,16),(0x34959561fde998,3,36),(0x146bb9b3bea01e4,3,54),(0x37fde7f7d4a0ac,3,55),(0x523f657e77df56,3,56),(0x138a4cf166fb44,12,50),(0x7a8e7a85625210,12,55),(0x11b8dde085060,13,25),(0xcca8dff7aef5e,13,44),(0x4c8941a4dcf80,14,55),(0x1a4d4f9da6cda,17,47),(0x10ce6916d924e0,18,29),(0xe7e490a715ea0,18,35),(0x14b9b9f124a526,18,44),(0x60c6d696abd80,18,47),(0x190341692c7420,18,49),(0xc0bbbd7be910,18,50),(0x5771e919e990,18,53),(0x5771e919e990,20,54),(0x514057194ed20,22,35),(0xd0771141c2b88,22,47),(0x1ed886f4671390,22,48),(0xb67cb3400a4c0,22,50),(0x1abb72b749700,22,55),(0x1a2882fb1cf0a0,23,50),(0xb840ffd081e40,25,29),(0x28f408afc24c0,25,39),(0x132eeea6601270,25,43),(0x1e322536fb058a,25,44),(0x9fa7570c7fcba,25,47),(0x350418f2b6d250,25,49),(0x6db837d770c30,25,50),(0x2399205035a0c,26,47),(0x20d0d77a8dab60,29,36),(0xad2fee9b7b80,29,39),(0xa7147e8a34de0,29,48),(0x25b2ed91e10990,29,54),(0x6e3d9d5e07baa,32,47),(0x7853da25a3ea0,33,47),(0x17b9bd02be0f60,34,35),(0xb67b1fd4e27ae0,34,36),(0x5feaa93fe05c30,34,52),(0x4ca37ac2c3aa0,34,54),(0x298cc56266cf0,35,39),(0x34c513d7fd3d80,35,49),(0x994fac0097370,35,52),(0x4f52223db3a7d0,35,53),(0x3e17960ee6b910,35,56),(0x976e583edbb90,36,39),(0x18f40282bdd12,36,44),(0x3ed67b9cd1d5d0,36,50),(0x42e7602871437,39,47),(0x49c8468f4f870,39,48),(0x54db3f14b1c0,39,50),(0x45bd084afec68,39,51),(0x52cfde95abae0,39,52),(0x32418c9310ed0,39,54),(0x4b1e9ca40e88,39,55),(0x15e18be80d028,39,56),(0x585a370df4d872,44,44),(0xc1f5100d31c48a,44,54),(0x946cfcbd571e1a,44,56),(0x362ea3d1bc8610,46,51),(0x1e0f79a09bc129,47,52),(0x14b4926f80f488,48,52),(0x1c94e8e081f798,48,56),(0x197f82e3769b9e,49,50),(0x6463b4a321fa0,49,52),(0xa1c3aa9f6c25f0,49,54),(0x38d38fe6b38c88,49,55),(0x4bac30bf303418,49,56),(0x8a4d7fd5862b58,50,54),(0x626fb00f30c38e,50,55),(0xc4669a17995ca0,50,56),(0x6cf388e6ac8828,51,51),(0x173e5dd88600c0,51,52),(0x2d9038c9da10c8,53,54),(0x36e8d2e1536b68,53,55),(0x4b43fad8062798,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t1054 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1054

namespace W113Vega13.C00.N1056
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1056
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1056.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1ba9e881c3f6c56b53474,0x201101011001,[.raw 2 0x3f5dd7d 10 0x1380201320222020c06]⟩,⟨2,0x441b8ba89a716971b0868,0x110101020001,[.raw 2 0x35ddffd 16 0x1330201370132012c020c020902010c]⟩,⟨2,0x44c233749119a79cb2f14,0x1210010100110,[.raw 2 0x1df77d7 10 0x1320222020c06013802]⟩,⟨2,0x209d2342bdac262c1ff9c,0x1001101110200,[.raw 2 0x1f5d5ff 33 0x2c53403db2f022703262821321d0a1b01a019281814174615461104f119013502]⟩,⟨2,0x5a25e8efcc503b4385f4,0x1101110200,[.raw 2 0x3f5d5ff 27 0xa3719340532192f052b021f021e041d0a19021614150135020c04]⟩,⟨2,0x11844381a0cfd4c248ff0,0x110101020110,[.raw 2 0x35ddfd7 33 0x1a532642f412c0327322114204c1d0a1a0a1914180a10140d0289190137020c04]⟩,⟨2,0x2796c4a1a0f7b5860104c,0x110121000110,[.raw 2 0x35ddfd7 27 0x1af32322f022903276424281f1e1d0a1b1e1801fa130137020c04]⟩,⟨2,0x9838dbc43543fb8fc4fc,0x110101021110,[.raw 2 0x35ddf57 21 0xa3205300a2c0421021d0214020d0a030f11013102]⟩,⟨2,0x6cde69efff373fe492a4,0x110121001110,[.raw 2 0x35ddf57 27 0x6e3203276e2408211e1f081e161d1e18080d01dc0301cd15013102]⟩,⟨2,0x73e0b366aaeb20b64f34,0x210010100110,[.raw 2 0x3df77d7 10 0x1320222040138020c04]⟩,⟨2,0x316c82d1d7a3368d12fe4,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020a3705320220021e041d021b021a080d1911]⟩,⟨2,0x2602c6576aa400fedc38,0x1001010121110,[.raw 2 0x1f77757 16 0x1370132012c020c020902010c013302]⟩,⟨2,0x29fe7e4156d33b52a754,0x110101201100,[.raw 2 0x35ddf5f 12 0x13402240223060131020104]⟩,⟨2,0x12e2c851fc26ecae0a3fc,0x101101021001,[.raw 2 0x375df7d 25 0x1380205370f320f2f0f2e052c041904160410080d0a011915]⟩,⟨2,0x12a84fca5688854fb178c,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x131026e3203276e2408211e1f081e161d1e18080d01dc0301cd15]⟩,⟨2,0x15734b64b183102707a4,0x110121000100,[.raw 2 0x35ddfdf 16 0x134013201310224080137020c020106]⟩,⟨2,0x1790885cfb78b0f6d80d8,0x1001010121100,[.raw 2 0x1f7775f 16 0x1370132012c020c02090a0133020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1056.length) := [(0x388ea1ba6e6e02906210,13,18),(0x2a4f0502512b9a239e2b8,13,19),(0xf72bb3a099ced7ba6438,13,22),(0x544a1d18586aec7316ca0,13,25),(0x4b45427defe64f0bdad0,13,35),(0x37da40e8e2e30260f0be,13,39),(0x7997ceeaf0cc3c97047ac,13,44),(0x4ccafe8223029102ea834,13,53),(0x67864376d4d425e597c0,14,22),(0x215ab6ba040ea0b3c8160,14,35),(0x598bb904dfe89235586,14,39),(0x5570429e313fd0ea5fcd0,14,53),(0x193bdb4afe85a9b9ad108,16,16),(0xa192aec36e2b7b254160,16,25),(0xab6b9bf1c043a8ab9a4f0,16,53),(0x62b0113978dca5cf94a48,18,53),(0xa192aec36e2b7b254160,19,19),(0x575c40447ad7e5a388748,19,35),(0xdd4d2a590b02b01b9ec,19,39),(0xf458d333a728f4652e5d0,19,44),(0x13ba42c7ab6557eeedc18,19,47),(0xafe0c21077d6b66614db0,19,50),(0x181d771ba68fd86362b80,20,25),(0x191a6e88e332246256ec,20,39),(0xb5076509dd5cf6e654f90,20,50),(0x8680855c5f64415cee0a8,20,51),(0x1204cbc60f25345c3f044,21,53),(0x4bf1dc1c025375599768,22,40),(0x73b603ea00e8432dfa354,22,45),(0x5b3cf1b3269ce2a5db9d8,22,49),(0x2ac2f73e7bac66df754e0,23,29),(0xde4369ffa4f6396dbf4a,23,39),(0x23281b05df36b13d515fc,23,47),(0x59ded9f817787fbd18060,23,55),(0x709b2b93040eb0e15aab8,24,35),(0x2702d070a8e78147b5ea,24,39),(0x305497b5d966838f8625c,24,44),(0x5d1d8bc37864cf15e96e8,24,55),(0x4881c1aaf7f5a6357a508,25,29),(0xf14f7cb06bba0cb77d2,25,39),(0xa79d00b8fe6879f6301bc,25,49),(0x1dd68249bb4b733189ce,26,39),(0x1ce3257d2b3cee6eb6938,26,44),(0xaa5a691cba2a0d4df5950,26,47),(0x5a41c1ec1b4437034e00,27,39),(0x4f306df7ed8418832ee8,27,47),(0x2011dfa652bd975899fe0,29,29),(0xab925466c41abd04bb820,29,51),(0x11aa451094099ad7ae12f0,29,52),(0x4b77dbf014013a8c46cd8,29,56),(0x1af87bf99fa98cb16d154,30,47),(0xf69476e999ce27c473470,31,47),(0x11e1818ad6a674a5a34f08,31,50),(0x4482bc17c3ad2bc90298,33,39),(0x31ee5d36535717c06a0f0,33,50),(0x1eaff3968b3427010eea8,33,53),(0x1fc967b54f8039665466c,35,42),(0x50a983411b5be48033bf4,35,54),(0x4cc94d3e2b16cc97b774,36,40),(0x60ea0f2c836dd2142f68,36,41),(0x1d6e2923698f43be82a5b4,36,46),(0xa07a41be68d702cf3d0,38,39),(0x23b7156998d416bd07a4a,38,47),(0x72d13e72ffe65991385,39,39),(0x63e3d058e7342bf40f3,39,41),(0x1ad40237315d0f39f782e,40,50),(0x1eb8a01fe0d9cd5fa1ec2,40,51),(0x5c2d3151eb4d625d4ea2,40,55),(0x10dfea50555dfb2eea8,41,47),(0xf89235177b21e40d2d9e,41,50),(0x13ce3ec7b0bcf5dd31230,42,47),(0x2aacd35ad96ee2407f92,42,50),(0x3f1d4c445708fc1a8d898,46,54),(0x52b45ff19560c2bb6fbe0,51,51),(0x22a84bddaca10a416dab4,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1056 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1056

namespace W113Vega13.C00.N1057
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1057
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1057.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x7b5a368c6fa7713fbefe,0x21010101110,[.raw 2 0x3f77757 14 0x138013701340201080133020c04]⟩,⟨2,0x2604d577907430f9f1c6,0x110101020001,[.raw 2 0x35ddffd 16 0x1330201370132012c020c020902010c]⟩,⟨2,0x52c7687896ec27ff74ca2,0x120101010001,[.raw 2 0x37dddfd 10 0x1330201380209020306]⟩,⟨2,0x4f5fa85ccf9a0bf32ee6,0x120101011001,[.raw 2 0x37ddd7d 10 0x1330203040138020904]⟩,⟨2,0xeb011ba95b016a961b8,0x1120101010001,[.raw 2 0x17dddfd 14 0x133020c04013801370134020108]⟩,⟨2,0x402850ce43d52288ceb8,0x110121000110,[.raw 2 0x35ddfd7 27 0x1af32322f022903276424281f1e1d0a1b1e1801fa130137020c04]⟩,⟨2,0x4035dc3ed659b93a2b02,0x110101020110,[.raw 2 0x35ddfd7 33 0x1a532642f412c0327322114204c1d0a1a0a1914180a10140d0289190137020c04]⟩,⟨2,0x12d481374e5f678d3a330,0x110101021110,[.raw 2 0x35ddf57 21 0xa3205300a2c0421021d0214020d0a030f11013102]⟩,⟨2,0x313ff92c7bf28673fa1aa,0x110010001211,[.raw 2 0x35f7f75 33 0x1350202c53403db2f022703262821321d0a1b01a019281814174615461104f119]⟩,⟨2,0x3202438674ebbf050a1c2,0x1020010100110,[.raw 2 0x1ff77d7 34 0x13802783701d23455331e2d5a2c05282621541d0c1718161812300d01e60303c21b]⟩,⟨2,0xa243d6849db74e0d0ca2,0x1010010200110,[.raw 2 0x1df7fd7 19 0x1380205370530052b021f021d021504120f0f]⟩,⟨2,0x1403b7a5385d359151a2e,0x1010010201110,[.raw 2 0x1df7f57 33 0x1380203042d37143619340f3314321e2f142b022a14230421161d101916125f1b]⟩,⟨2,0x191b11234301172d4286,0x1001010120110,[.raw 2 0x1f777d7 16 0x1320131012c020902010a0133020304]⟩,⟨2,0x13169bba7ca82325a1710,0x1110121000110,[.raw 2 0x15ddfd7 25 0xa32142f01271424081f021d0218020e080d140c2315013702]⟩,⟨2,0x2b4d59d542079739cd48,0x1021010101100,[.raw 2 0x1f7775f 14 0x13801370134020c080133020104]⟩,⟨2,0x1a88c092604c585bc8a36,0x101101210001,[.raw 2 0x375ddfd 33 0x2d37143619340f3314321e2f142b022a14230421161d101916125f1b0138020304]⟩,⟨2,0x15509c07d7387ce4d70c6,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c020a3705340f3214230221021d021c0a1b041a0a0e3215]⟩,⟨2,0xa4c4d3889489be1f0eee,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c0209040132020004]⟩,⟨2,0xff54d5d0806f17ce23b6,0x1001010120100,[.raw 2 0x1f777df 16 0x1320131012c02090801330203020106]⟩,⟨2,0x105236bd4dcd28f2dd05e,0x1001010121100,[.raw 2 0x1f7775f 16 0x1370132012c020c02090a0133020104]⟩,⟨2,0x3e7a21f6dd5c9aa1311e,0x110011000211,[.raw 2 0x35f5ff5 10 0x132020004012c020904]⟩,⟨2,0x3db59fb4360eeb264410e,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x131026e3203276e2408211e1f081e161d1e18080d01dc0301cd15]⟩,⟨2,0xe35d54fb54edd4e81d92,0x1010121110,[.raw 2 0x3f77757 16 0x1370132012c020902010a0133020c04]⟩,⟨2,0x148e40a6b867e8ad1e7d6,0x1000100210100,[.raw 2 0x1fdfddf 29 0x12f020a3723350a3302271423021f041d0a1c0e19021602120a032d19]⟩,⟨2,0x87ab728f528dce19137c,0x100110201100,[.raw 2 0x37d7f5f 25 0x13602053805340533052c0a23041d041902160a0c0a030a15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1057.length) := [(0x190b79e7c7566bd2b3876,3,40),(0x296b434a45ce0c27b9780,3,42),(0xa8f3430eddc460222a40,12,33),(0x52265d3483c5a603403c4,13,18),(0xf2931e0e4a165282d22c,13,19),(0x61e8e8884c1ba230c1e8,13,21),(0x2a77f2303324d121ee368,13,25),(0x7b9801b97cb3eb716fe8,13,31),(0xbabf1144c61f59f4f678,13,33),(0x353c9701edc64f0010000,14,19),(0x19049ea4ae489602ce258,14,22),(0xa13c892260fc47ebec0,14,39),(0xa49b7863fd6bb6a54c0d6,14,53),(0x3f7ac795e2b38d5f22e94,15,44),(0x1fcacde60d3049f505fc6,16,53),(0xb3c365e0712a54f9939c,16,56),(0x1993b6561f741827169a4,17,18),(0x65bb08740769142dfd7ec,17,54),(0x127aec607dad262441dd0,18,18),(0x1601e3b7d2b9771c624f8,18,19),(0x3a37249aaf7a7aab18d6e,18,43),(0x125be0d084ff2067631c0,18,50),(0x968e1a620fe5b9959ec9c,19,47),(0xa31f87aef37a4b5ef391a,19,50),(0xc65ede94f027c3d30236,20,39),(0x5a7796a6f8e8f8523d716,20,50),(0x6ec841ab9a26c9fa9884,21,39),(0x2b3048cc0fa0824927632,21,49),(0x77ca8e9128695f5c0d714,22,49),(0x3feacf171c3848b9d0ee6,22,53),(0xbda2c967df0a1104222,22,56),(0x1bb878a33e7aa30cce1dc,23,29),(0x4a23e1bd0482be530e9c0,23,50),(0x22399f35b86402f0b66bc,24,25),(0x5a8edabf545ff942aeccc,24,55),(0x43de8c2b1d80294533dc,25,25),(0x6d3b599f2bcc85c528a6,25,39),(0x292e90e3a09189d610ea,25,40),(0x7a73f240807146e27bf16,25,49),(0x99ace40e57e722fc005f4,26,47),(0x262b2a8a859fa84458fe,27,39),(0x30d0b4f65c6cb1d45fb9e,27,55),(0x2b23369631ab5a78da38e,28,54),(0x43dc5551ae6e139f93904,29,29),(0x979806adfa1e2eafeda,29,39),(0x2e25fac93ff40dcb164e,29,40),(0x5ad7e602ac1575b85810,30,47),(0x4b0211c0c41014ce5614,30,51),(0x7203b9f5af78974f937a4,33,50),(0x4763bbc85b1d1533f1c8,35,40),(0x1612cede8660b1822bdf4,36,38),(0x75779584184d1fadba48,36,40),(0x80b6cc398a79115d4c31,38,47),(0xa16e74d1131f57d2b501,38,52),(0x29417ee3c7b354de7d4,39,39),(0xe05afbc3486d1b72f4bd,39,47),(0xd3d7c8a2cef63fc82af,39,50),(0x2db78bbf50d97a5037bc,39,52),(0x8f2b55f302667c1361a7,40,50),(0x45ccf0284b1e04fad140,40,52),(0xfae607b7cc43bde46b6e,40,55),(0x142f6acb3930309a968e0,41,47),(0x726c3b831e20befd0300,41,52),(0x11da0751eb75d03f0e91,42,44),(0x1bd35b7942d23cc22c781,42,50),(0x49b0996c61633481274a,42,54),(0x6170955aa395fbaa2b15,42,55)]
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
theorem conclusion : AffineWireTree.Solves t1057 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1057

namespace W113Vega13.C00.N1058
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1058
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1058.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,92191,0x110101020001,[.raw 2 0x35ddffd 16 0x1330201320131012c0209020302010c]⟩,⟨2,0x187f9,0x110101021001,[.raw 2 0x35ddf7d 16 0x13302030401320131012c020902010a]⟩,⟨2,0x1abb3,0x110010001211,[.raw 2 0x35f7f75 33 0x1350202c53403db2f022703262821321d0a1b01a019281814174615461104f119]⟩,⟨2,0x35cd9,0x110121001110,[.raw 2 0x35ddf57 27 0x6e3203276e2408211e1f081e161d1e18080d01dc0301cd15013102]⟩,⟨2,0x21e27,0x1001101110200,[.raw 2 0x1f5d5ff 33 0x2c53403db2f022703262821321d0a1b01a019281814174615461104f119013502]⟩,⟨2,95360,0x1001010121110,[.raw 2 0x1f77757 16 0x1320131012c0209020302010c013302]⟩,⟨2,31476,0x120010101110,[.raw 2 0x37f7757 16 0x1320222020306013601340131022408]⟩,⟨2,87712,0x110101020011,[.raw 2 0x35ddff5 16 0x13302010401320131012c020902030a]⟩,⟨2,1363,0x1001020111001,[.raw 2 0x1f7f57d 27 0x13102030401af32322f022903276424281f1e1d0a1b1e1801fa13]⟩,⟨2,91623,0x1000110120100,[.raw 2 0x1fd77df 28 0x37323731692f01293c24141f0a1920180a0f01a01301360135013006]⟩,⟨2,31270,0x120110101100,[.raw 2 0x37d775f 16 0x134013201310224022202030c013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1058.length) := [(8619,0,0),(17459,0,1),(18161,0,2),(17363,0,3),(18721,0,4),(17887,0,5),(18725,0,6),(16823,0,7),(19431,0,8),(18155,0,9),(17991,0,10),(17607,0,11),(18795,0,12),(9083,1,1),(19180,1,2),(18109,1,3),(18828,1,4),(17070,1,5),(18258,1,6),(16290,1,7),(19044,1,8),(18410,1,9),(17398,1,10),(19328,1,11),(18184,1,12),(0x1ac12,1,19),(0x4b8a4,1,25),(1939,1,39),(0x3a3c06,1,47),(0x188a66,1,49),(0x35086f,1,50),(8618,2,2),(17711,2,3),(18022,2,4),(19065,2,5),(18510,2,6),(19721,2,7),(17136,2,8),(18066,2,9),(17106,2,10),(17253,2,11),(19358,2,12),(8610,3,3),(18584,3,4),(18475,3,5),(18882,3,6),(18042,3,7),(18614,3,8),(18050,3,9),(17539,3,10),(16985,3,11),(19468,3,12),(0x1c0e35,3,18),(0x423bc0,3,36),(0x1d06f9,3,49),(8845,4,4),(18108,4,5),(17802,4,6),(18768,4,7),(17356,4,8),(18280,4,9),(17940,4,10),(18970,4,11),(17586,4,12),(9328,5,5),(17028,5,6),(17984,5,7),(18075,5,8),(17521,5,9),(18062,5,10),(17797,5,11),(18157,5,12),(8942,6,6),(17468,6,7),(18156,6,8),(18476,6,9),(18980,6,10),(19662,6,11),(16502,6,12),(11210,6,39),(8055,7,7),(19620,7,8),(17634,7,9),(18092,7,10),(17817,7,11),(18479,7,12),(8452,8,8),(18367,8,9),(18868,8,10),(18508,8,11),(17056,8,12),(9191,9,9),(18220,9,10),(18532,9,11),(17868,9,12),(9855,10,10),(16828,10,11),(17898,10,12),(8890,11,11),(19593,11,12),(0x1096ab,11,47),(8514,12,12),(31632,12,39),(0xd6cf6,16,52),(7710,18,20),(0x234d2,18,29),(0x14c8e2,18,34),(0x85632,18,44),(0xb8084,18,50),(0x7e7ff,18,54),(0x1a99f,19,29),(7258,19,39),(0x253f4,19,50),(0x3dfb9,19,53),(7199,21,39),(31240,21,47),(0x43a20,22,49),(0x53169,22,50),(0x2d4c9,25,29),(7889,25,39),(0x4e217,25,43),(0x2ab0e,25,44),(0x3b4f0,25,48),(0x12c3c0,25,49),(0x10c11f,25,50),(33432,26,39),(0xb2de4,26,47),(0x1b78e7,29,35),(0x231a0,29,50),(0x1f222,29,52),(0x5ab5d,29,54),(12531,30,39),(0x5035e,30,47),(3150,32,39),(21553,33,39),(0x27258,33,47),(0x707734,34,36),(0x8eb08,34,52),(0xf352c,34,53),(0x46d3f,35,36),(64690,35,39),(0x25e8b,35,47),(0x344803,35,49),(0x84bed,35,51),(0x259b2c,35,53),(20832,36,40),(0xf2a3f,36,46),(0x164f94,36,48),(0x504267,36,50),(0x36a161,36,51),(0xce09d,36,54),(36300,39,50),(0x2c507,43,47),(0xe7817,44,48),(0x2ad921,44,49),(0x134083,44,50),(0x9fa81,47,52),(0x15ff20,47,53),(0x2218fd,48,52),(0x169e35,49,52),(53427,49,54),(0x1a160c,50,52),(0x17dfc5,51,52),(0x7b877,51,54),(0x1e2dfe,53,53),(0x11d0aa,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68161,![2,0,-2,0,-1,2,0,-3,-2,-2,3,3,4]),(1092,![3,-28,-12,-2,-11,8,-1,7,8,-6,40,-28,-14]),(133,![3,25,-40,-23,2,15,29,33,-12,4,-11,-32,29]),(1583,![33,22,-8,25,-24,4,-17,40,-39,3,11,23,-31]),(1450,![9,24,-27,-9,1,-40,40,-21,18,25,27,22,-24])]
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
theorem conclusion : AffineWireTree.Solves t1058 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1058

namespace W113Vega13.C00.N1059
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1059
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1059.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,11298,0x110101021001,[.raw 2 0x35ddf7d 16 0x13302030401320131012c020902010a]⟩,⟨2,0x40d5b,0x110101020001,[.raw 2 0x35ddffd 16 0x1330201320131012c0209020302010c]⟩,⟨2,25853,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c0205340532052d0a23021d021b021a0219020e0f13]⟩,⟨2,78092,0x1000100110200,[.raw 2 0x1fdf5ff 29 0x12f020a340a3205300a2d0a23021f041d041a04190216040e1e031919]⟩,⟨2,13733,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c021e32053101280c1d0a1a0a031e0d]⟩,⟨2,88474,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1350201320203020006]⟩,⟨2,68265,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1350203040132020004]⟩,⟨2,0x1e12d,0x110010201110,[.raw 2 0x35f7f57 12 0x13202220203060135020004]⟩,⟨2,0x1b806,0x110121000110,[.raw 2 0x35ddfd7 27 0x1af32322f022903276424281f1e1d0a1b1e1801fa130131020304]⟩,⟨2,45922,0x1001101210001,[.raw 2 0x1f5ddfd 12 0x13502000401320222020306]⟩,⟨2,44904,0x1001010121110,[.raw 2 0x1f77757 16 0x1320131012c0209020302010c013302]⟩,⟨2,39605,0x110101020011,[.raw 2 0x35ddff5 16 0x13302010401320131012c020902030a]⟩,⟨2,82464,0x110210001111,[.raw 2 0x35f7f55 8 0x12d020104013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1059.length) := [(4667,0,0),(9166,0,1),(9184,0,2),(9229,0,3),(9601,0,4),(9088,0,5),(9725,0,6),(9409,0,7),(8868,0,8),(10281,0,9),(8625,0,10),(9144,0,11),(8228,0,12),(3989,1,1),(9028,1,2),(9270,1,3),(8949,1,4),(9088,1,5),(9601,1,6),(9659,1,7),(9874,1,8),(8309,1,9),(9743,1,10),(8918,1,11),(9698,1,12),(82251,1,39),(0x1662d8,1,43),(0x2d5e30,1,49),(0x29a5e8,1,50),(4654,2,2),(9328,2,3),(8897,2,4),(9353,2,5),(8953,2,6),(9137,2,7),(9766,2,8),(8204,2,9),(9861,2,10),(9358,2,11),(10334,2,12),(4629,3,3),(9195,3,4),(9265,3,5),(9296,3,6),(9288,3,7),(9254,3,8),(9249,3,9),(9304,3,10),(9284,3,11),(9259,3,12),(0x58219,3,13),(0x7663d,3,16),(0x4b134,3,18),(0xa61ef,3,19),(0x5e8cf,3,31),(0x27eed5,3,36),(83028,3,43),(0x296b5e,3,45),(4535,4,4),(9083,4,5),(9356,4,6),(9188,4,7),(9411,4,8),(8910,4,9),(9792,4,10),(9446,4,11),(9717,4,12),(4666,5,5),(9179,5,6),(9394,5,7),(9556,5,8),(8792,5,9),(9453,5,10),(9113,5,11),(9531,5,12),(4669,6,6),(8936,6,7),(8803,6,8),(9956,6,9),(9310,6,10),(9660,6,11),(9173,6,12),(4480,7,7),(9295,7,8),(9073,7,9),(9614,7,10),(9485,7,11),(9799,7,12),(4693,8,8),(9061,8,9),(8841,8,10),(8994,8,11),(9116,8,12),(0x7c09c,8,50),(4775,9,9),(10250,9,10),(9833,9,11),(9736,9,12),(4007,10,10),(8765,10,11),(7847,10,12),(4555,11,11),(8518,11,12),(22967,11,22),(0x13bc43,11,35),(0x72baf,11,52),(3979,12,12),(0x257cc,12,35),(0x1131fe,12,43),(0x96a2b,16,50),(77376,18,29),(0x6c4ba,18,34),(0x5f31e,18,44),(0x22a44,18,46),(0x35f7c,18,53),(0x9ceaf,19,50),(582,20,36),(0x310db,20,43),(38370,20,45),(635,20,48),(92452,22,45),(35141,22,48),(0x268ea,22,50),(5928,25,39),(13502,25,49),(0xd7df6,29,34),(0xa7e67,29,35),(0x10e4b3,29,36),(6487,29,39),(0x212e7,29,45),(0x9484b,29,50),(0x8f540,29,51),(73658,29,52),(0x3eb66,31,49),(0x7f3e9,31,50),(0xcb8c0,34,36),(53408,34,39),(0x20624a,34,45),(1136,34,52),(2822,35,39),(0x187b2,35,45),(0x26b496,35,49),(0xfb53c,35,52),(0x298d0a,36,46),(0x2ee64,36,49),(0x118757,36,50),(0xfd4e7,36,53),(10529,39,43),(22569,39,46),(9681,39,47),(48939,39,52),(39621,39,53),(2873,42,50),(0x109d1a,43,44),(0x52573,43,50),(0xa3329,44,48),(0xaa719,44,49),(0x109764,44,50),(88418,45,46),(0x10c0e4,45,50),(0xefaaa,47,49),(0x908fb,50,52),(0x127eb1,51,52),(91923,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(276,![10,16,22,0,4,-7,-10,-34,-28,11,-8,40,39]),(0x203de,![1,-2,-2,0,-1,1,0,-1,-1,-2,4,0,1]),(775,![20,-18,-21,0,-15,-6,1,-10,10,-25,37,15,40]),(2178,![9,40,4,0,5,6,-20,-22,-14,11,1,19,15]),(880,![26,-12,-25,0,1,-13,24,-5,-21,40,7,16,-16])]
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
theorem conclusion : AffineWireTree.Solves t1059 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1059

namespace W113Vega13.C00.N1061
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1061
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1061.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4eaef,0x110101020001,[.raw 2 0x35ddffd 14 0x1330201340132012c040902030a]⟩,⟨2,8980,0x1001100111200,[.raw 2 0x1f5f57f 27 0x12c0209040a3505340a32052d052b0a23021f021d0212040e1915]⟩,⟨2,0x192e7,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c020a350a3205310f30052d052b041d021b021a0416080e1e17]⟩,⟨2,28243,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c021e32053101280c1d0a1a0a031e0d]⟩,⟨2,70060,0x1001010121110,[.raw 2 0x1f77757 14 0x1340132012c040902030a013302]⟩,⟨2,0x1b098,0x101102111000,[.raw 2 0x375f57f 8 0x130020135020c04]⟩,⟨2,67874,0x101101211000,[.raw 2 0x375dd7f 10 0x1300201350222020c06]⟩,⟨2,57900,0x1101100111200,[.raw 2 0x175f57f 10 0x12c020b020906013502]⟩,⟨2,11241,0x1101102111000,[.raw 2 0x175f57f 8 0x130020c04013502]⟩,⟨2,0x1fb1d,0x110121001110,[.raw 2 0x35ddf57 32 0x6434058a320428152703c224502101aa1f01821d01aa1808cc0308b315013102]⟩,⟨2,89708,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1350222020c06013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1061.length) := [(2762,0,0),(1909,0,1),(1565,0,2),(2822,0,3),(4183,0,4),(3591,0,5),(2705,0,6),(2478,0,7),(3677,0,8),(3162,0,9),(3416,0,10),(3326,0,11),(3508,0,12),(1228,1,1),(4217,1,2),(3298,1,3),(3000,1,4),(2825,1,5),(4312,1,6),(2660,1,7),(3233,1,8),(2684,1,9),(3801,1,10),(3533,1,11),(1502,1,12),(0xeba84,1,49),(2436,2,2),(3404,2,3),(3274,2,4),(2521,2,5),(4118,2,6),(3385,2,7),(2194,2,8),(2491,2,9),(2644,2,10),(3727,2,11),(2818,2,12),(1693,3,3),(2883,3,4),(3339,3,5),(3345,3,6),(3365,3,7),(3380,3,8),(3367,3,9),(3335,3,10),(3336,3,11),(3276,3,12),(0x392858,3,18),(0xf7170,3,29),(0xd27837,3,36),(81356,3,39),(0x1eaa79,3,43),(0x6e8c45,3,45),(0x1b61a4,3,49),(0x297f58,3,50),(0x815d8,3,51),(0x259d68,3,52),(2302,4,4),(2574,4,5),(3040,4,6),(2735,4,7),(2928,4,8),(2905,4,9),(2949,4,10),(2669,4,11),(2185,4,12),(1926,5,5),(2794,5,6),(3452,5,7),(4015,5,8),(3802,5,9),(3788,5,10),(2967,5,11),(3709,5,12),(1580,6,6),(3575,6,7),(2781,6,8),(3132,6,9),(2985,6,10),(3125,6,11),(3551,6,12),(1581,7,7),(3668,7,8),(3473,7,9),(3687,7,10),(3068,7,11),(2363,7,12),(1869,8,8),(4001,8,9),(3044,8,10),(3270,8,11),(4238,8,12),(2002,9,9),(3451,9,10),(2901,9,11),(3003,9,12),(0x2a6819,9,52),(1389,10,10),(3720,10,11),(4843,10,12),(1767,11,11),(3798,11,12),(1484,12,12),(0x437d1,12,43),(0x53307,12,53),(87493,13,36),(49717,14,52),(0x523eb,16,36),(72701,16,53),(0x5a1a5,18,29),(28485,18,39),(10828,18,40),(0xea0d3,18,44),(0x84515,18,49),(0x13f4dc,18,50),(0x18dd9,18,52),(7370,22,52),(66,23,43),(25168,24,39),(0x3e685,24,43),(0x4f7bf,24,47),(8568,25,39),(0x4334c,29,35),(0x14c916,29,36),(51110,29,39),(0x5a785,29,44),(0x2d734,29,45),(53981,29,48),(0x9555b,29,50),(0xcb29c,29,51),(0x4775a,29,53),(33039,31,39),(0x82b5a,31,47),(10215,31,49),(41051,31,52),(0x330e27,34,36),(0x83d1a,35,45),(1462,36,40),(0x330a5d,36,44),(0x3837aa,36,49),(0x64fb61,36,50),(0x1a7871,36,51),(951,39,39),(94971,39,44),(22513,39,48),(0x1bc54,39,50),(54734,39,53),(0x6319a,43,44),(35278,43,49),(0x2d6a6,44,45),(0x104c82,44,48),(30250,44,50),(0xfafc6,44,52),(37336,45,46),(0x1a0c4f,45,50),(0x1944d,45,51),(0x3b944,45,52),(0x2f4df,45,53),(54100,47,48),(0xecee5,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(691,![27,-24,-18,-7,-25,14,-10,-11,11,-15,40,6,21]),(55143,![1,2,4,0,0,-4,0,0,-1,-4,1,-1,2]),(295,![5,18,36,1,-4,-40,4,3,-14,-39,14,-5,24]),(1436,![6,-40,-19,-1,-10,3,12,0,21,0,23,-11,-5]),(18430,![1,0,0,0,0,-1,3,-3,-1,-4,0,4,4]),(1925,![16,-29,2,-2,-21,-1,-6,-20,24,-5,40,-5,-15]),(53650,![1,3,4,-1,-2,-2,-2,1,-3,-2,2,-2,1]),(2231,![1,4,1,0,0,0,-3,1,-1,1,-1,-1,3]),(562,![14,40,7,0,-3,-1,-29,13,-7,11,-12,-10,30]),(217,![37,-11,20,0,-24,-23,-3,-32,8,-39,40,30,40]),(72,![29,-23,-40,0,-10,28,-21,-3,31,28,11,-5,8])]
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
theorem conclusion : AffineWireTree.Solves t1061 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1061

namespace W113Vega13.C00.N1062
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1062
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1062.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x26b00,0x110101020001,[.raw 2 0x35ddffd 23 0x1330205350a32052c021d021a0219021802160a030a13]⟩,⟨2,98756,0x110101021001,[.raw 2 0x35ddf7d 23 0x13302030405350a32052f021d021a0219021802160a11]⟩,⟨2,0x20c28,0x1001010121110,[.raw 2 0x1f77757 23 0x5350a32052c021d021a0219021802160a030a13013302]⟩,⟨2,0x36978,0x1201100111000,[.raw 2 0x1f5f57f 8 0x135020132020004]⟩,⟨2,0x27e39,0x110121000110,[.raw 2 0x35ddfd7 27 0x1af32322f022903276424281f1e1d0a1b1e1801fa130131020304]⟩,⟨2,75489,0x110121001110,[.raw 2 0x35ddf57 32 0x6434058a320428152703c224502101aa1f01821d01aa1808cc0308b315013102]⟩,⟨2,49773,0x110101020011,[.raw 2 0x35ddff5 31 0x5340533053214240a230221081d0a0c0a03191301320131012c020902030a]⟩,⟨2,96340,0x1201100111001,[.raw 2 0x1f5f57d 8 0x135020004013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1062.length) := [(6117,0,0),(13296,0,1),(12809,0,2),(13129,0,3),(12237,0,4),(13588,0,5),(13246,0,6),(13208,0,7),(13017,0,8),(13301,0,9),(12881,0,10),(12732,0,11),(13427,0,12),(5198,1,1),(13933,1,2),(12867,1,3),(12523,1,4),(11550,1,5),(11460,1,6),(13240,1,7),(14443,1,8),(21785,1,9),(14573,1,10),(13760,1,11),(10637,1,12),(13814,1,24),(5818,2,2),(12788,2,3),(13388,2,4),(13966,2,5),(14222,2,6),(12985,2,7),(12604,2,8),(13270,2,9),(11756,2,10),(11799,2,11),(13414,2,12),(6427,3,3),(13162,3,4),(12851,3,5),(12884,3,6),(12801,3,7),(12875,3,8),(12882,3,9),(12866,3,10),(12880,3,11),(12841,3,12),(0x5be91,3,16),(0xbfc7f,3,18),(0x227c2,3,39),(34331,3,40),(0x354586,3,45),(0x4781d3,3,51),(0x2e209a,3,52),(6120,4,4),(12827,4,5),(12644,4,6),(13355,4,7),(13481,4,8),(12992,4,9),(13276,4,10),(13211,4,11),(12596,4,12),(5858,5,5),(11703,5,6),(12551,5,7),(13245,5,8),(12251,5,9),(14161,5,10),(13886,5,11),(12165,5,12),(5495,6,6),(13143,6,7),(13558,6,8),(12528,6,9),(14161,6,10),(13972,6,11),(11416,6,12),(0x13cfb4,6,53),(6105,7,7),(12399,7,8),(12867,7,9),(12859,7,10),(13144,7,11),(13555,7,12),(5817,8,8),(13165,8,9),(11938,8,10),(12691,8,11),(14437,8,12),(6381,9,9),(13406,9,10),(13139,9,11),(12486,9,12),(0x2d03f4,9,52),(0x50bbb,9,53),(5815,10,10),(11903,10,11),(14264,10,12),(6045,11,11),(13245,11,12),(5283,12,12),(0x3310e2,12,35),(0x24a1a,14,35),(43261,14,53),(1218,16,39),(0x461b2,16,44),(88632,18,20),(0x2cefc,18,29),(0x2a3ba,18,44),(0x4de4e,18,46),(0xacbb7,18,50),(91121,18,52),(0x82874,18,53),(2284,20,47),(0x70798,21,53),(15810,22,24),(33252,22,50),(0x31aff,24,34),(0x5ebce,24,35),(28515,24,39),(66579,24,43),(0x3a682,24,47),(42697,26,47),(0x28106,27,47),(0x8ca3a,29,35),(99948,29,36),(70271,29,39),(0x54234,29,45),(0x29f20,29,47),(0x2335b,29,48),(28042,29,49),(0x4beab,29,50),(0x158a5f,29,51),(0x23cc3,30,44),(0x4037b,31,35),(0x9bb25,31,44),(0x17da13,31,50),(186,32,39),(31993,33,47),(0x4c030,34,45),(0x104e7b,34,50),(0x83c2b,35,53),(0x1d2c8e,36,44),(0x6de41,36,46),(0x49838a,36,50),(1874,39,39),(7904,39,45),(781,39,46),(47721,39,48),(48816,39,50),(28013,39,51),(18035,39,53),(5592,40,43),(27618,40,44),(2806,40,53),(0x1dd3a,43,44),(54694,43,49),(0x1939f,44,50),(0x123d71,44,53),(0x33249,45,50),(0x8b61d,45,53),(0xa9b0a,47,48),(0x373be,48,52),(81149,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(20357,![2,0,0,0,-1,-1,1,-3,-1,-2,3,2,4]),(381,![12,-40,32,0,-5,-34,-35,7,13,-22,26,25,-33]),(1736,![21,-31,-13,0,-22,19,10,-17,12,-18,40,-2,6]),(7,![8,12,-5,0,3,2,14,-16,-17,22,2,-17,40]),(87584,![1,-4,-3,0,-2,0,3,0,3,-3,2,0,2]),(459,![6,22,-12,0,8,7,33,-13,-24,1,-16,-13,40]),(1212,![3,-40,-17,0,-12,8,13,9,35,-12,20,-11,-33]),(215,![10,-21,21,0,-7,-25,-7,-35,0,-4,40,23,18])]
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
theorem conclusion : AffineWireTree.Solves t1062 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1062

namespace W113Vega13.C00.N1065
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1065
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1065.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x42a65bef0246b0,0x1001010101120,[.raw 2 0x1f7775f 25 0x1330205350a340532052f14240a23081d02190a0c0a011915]⟩,⟨2,0x1867fcb3ca3678,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013402]⟩,⟨2,0xf19e6f5a9ed68,0x1001010120110,[.raw 2 0x1f777d7 35 0x1fa3301b432463101b42f232e232b03290326481d4a1a0e190e181c0d02e81b013402]⟩,⟨2,0x1bbb6689aebfb4,0x1001101110200,[.raw 2 0x1f5d5ff 10 0x12f0209020606013502]⟩,⟨2,0x3dc4d368b62a2c,0x110101021001,[.raw 2 0x35ddf7d 35 0x1340201fa3301b432463101b42f232e232b03290326481d4a1a0e190e181c0d02e81b]⟩,⟨2,0x345e70a5c13ae0,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c0205350532021d021c02190218020d0a0f]⟩,⟨2,0x2fd6687cc5f1bc,0x110010001211,[.raw 2 0x35f7f75 10 0x13502012f0209020606]⟩,⟨2,0x2c8de4ccc79ad4,0x110121001110,[.raw 2 0x35ddf57 23 0x14341e3201270a240a1f021d0a18140328013713013102]⟩,⟨2,0xa12504d8ca1c8,0x110101021110,[.raw 2 0x35ddf57 21 0xa3205300a2c0421021d0214020d0a030f11013102]⟩,⟨2,0x24a6520cbe76f8,0x110101010021,[.raw 2 0x35dddfd 25 0x5350a340532052f14240a23081d02190a0c0a011915013302]⟩,⟨2,0x7943f2d71b418,0x111011020011,[.raw 2 0x3575ff5 19 0x5350532021d021c02190218020d0a0f012c02]⟩,⟨2,0x22b747a0999b70,0x1000120101110,[.raw 2 0x1fdf757 14 0x133022404013401320131020908]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1065.length) := [(0x27bf2b841c80fcc,3,49),(0x581ea7f9327f338,6,36),(0x19ac12a2982dd4,6,39),(0x3753f57dda5b48,6,40),(0x10cb097e63ed6e0,6,50),(0x97bf505be55af8,9,18),(0xe4d56629f56dea8,9,36),(0x1413185f7621650,12,14),(0xe1af1dd369d458,12,29),(0x3d303380310cc7c,12,50),(0x43f79a82f14948,13,18),(0x497005fff17c00,13,51),(0x4ee977b57b4318,14,16),(0xd06e715ca87b8,14,18),(0x94a308468408,14,29),(0x461050f933a018,14,34),(0x168626493ed0378,14,35),(0x2e2eab1983720c,16,44),(0x486481517c3b8c,16,51),(0x9ecd9d770a6bf0,18,29),(0x194f887fbab1500,18,35),(0x13c9c3165ff4694,18,44),(0x8ced5f24cd45f8,18,50),(0x1474df70caee6d0,18,51),(0x2a440eef33cc0c,18,53),(0x32e787b87d7e40,19,47),(0x10d11120792b20,19,50),(0x142f00d4ae5bb0,22,49),(0x3d7c08ee168800,23,29),(0x2a440eef33cc0c,23,48),(0x68995c3bfef2b0,24,36),(0x59d5466964cac4,24,48),(0x219c712c505328,25,29),(0xfc8307ced93e14,25,47),(0x10172f762736cd8,25,49),(0x1811d3971cccd20,25,50),(0xe59b42b91deac,28,49),(0x5e927c69cf3080,29,29),(0x5e7983542c6f0,29,47),(0x205c8f318e7c58,29,49),(0x2ee39401070e958,29,50),(0x5be5ebc6b005c4,30,47),(0x2d00943422d9cc,31,47),(0x18bb17e50f078ac,31,50),(0xdcf643d46787ac,33,47),(0x1494ab248cb068,33,50),(0x11dcfa3bd39bb70,34,45),(0x22245edecb8c240,35,35),(0xad612f8de05d0,35,39),(0x3ab9842eea910,35,40),(0x3fa866bef77a10c,35,45),(0x448d5dcad776a8,35,53),(0x9e36bd94b69e88,36,44),(0x3dddf9b9cccd514,36,45),(0x150e627012bac4,36,46),(0x937addaeaa56a0,36,47),(0x2018a9572e9c,39,39),(0xb48c17dc54a9e,39,45),(0x2260f234cd8c60,39,46),(0x159d0d126334dc,39,48),(0x572f5bb153dde,39,50),(0x3a28b0d2d4b80,39,51),(0x282d55d5397094,40,52),(0x2fcc360ba37842,43,44),(0x10f4e7b22aed647,43,47),(0x2e269702d031e2,43,52),(0x19266fb0ee52de3,44,44),(0x461bafd5d59f940,44,50),(0x19b02ab27e13324,46,49),(0x319483906c4245,47,48),(0x26fcdd442169012,47,52),(0x8e4a015c816db7,47,53),(0x2c8aed17edfad08,49,51),(0xb05f78e9d019ee,50,50),(0x33475dfd087ad04,50,51),(0xfc1addad607e8d,51,51),(0x96bb0e3145295,52,52),(0x2ab86570f72fa48,52,53),(0xcbbeafda6b7e92,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1065 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1065

namespace W113Vega13.C00.N1066
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1066
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1066.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x503d2a1cf9ffafb2e,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013402]⟩,⟨2,0xb94f797b12e37ac4,0x1001012100110,[.raw 2 0x1f777d7 12 0x13501330132020008013402]⟩,⟨2,0x3391e3dde6730d9a0,0x1001210100110,[.raw 2 0x1f777d7 30 0x4b3502f73332327d317d2f4b2d022a032702ac24501d1e1b02ac17013402]⟩,⟨2,0x167640d1061ac3378a,0x1001010101210,[.raw 2 0x1f77777 14 0x1330201340132012f020902000a]⟩,⟨2,0xccf214dee03119ebe,0x1001020101110,[.raw 2 0x1f7f757 27 0x1330255345f322d31192f322d022914240e1d06190a180e177817]⟩,⟨2,0x10fd6c4e4f25beab7a,0x110101021001,[.raw 2 0x35ddf7d 35 0x1340201fa3301b432463101b42f232e232b03290326481d4a1a0e190e181c0d02e81b]⟩,⟨2,0xcfc28444efb6f4c4,0x110102011001,[.raw 2 0x35dfd7d 12 0x13402013501330132020008]⟩,⟨2,0x15bca9f63c59ea4ac2,0x110121010001,[.raw 2 0x35dddfd 27 0x55345f322d31192f322d022914240e1d06190a180e177817013302]⟩,⟨2,0x98dc73e370978e4b4,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c021e32053101280c1d0a1a0a031e0d]⟩,⟨2,0x1532d0faaf83120cce,0x110210001111,[.raw 2 0x35f7f55 8 0x12d020104013502]⟩,⟨2,0xf108a808fbd7cc546,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1350201320203020006]⟩,⟨2,0xf058744af444a468a,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1350203040132020004]⟩,⟨2,0x1be39ecb637cbcc6,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13502012d020104]⟩,⟨2,0x3cf116fc7b71abcde,0x1001010120100,[.raw 2 0x1f777df 14 0x1320131012c0209080134020104]⟩,⟨2,0x8fdd5333125ca3204,0x110010201110,[.raw 2 0x35f7f57 12 0x13202220203060135020004]⟩,⟨2,0x623fad51de6edc680,0x1001010120001,[.raw 2 0x1f777fd 21 0x131020a3205300a2c0421021d0214020d0a030f11]⟩,⟨2,0x87048a796306d4d5a,0x110121000110,[.raw 2 0x35ddfd7 27 0x1af32322f022903276424281f1e1d0a1b1e1801fa130131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1066.length) := [(0x7ca0aa922950e4e50c,11,13),(0xd14057664193dbd40,11,14),(0x22b6426ebb6aeba118,11,22),(0x23b0ca69549f9aacbc,12,14),(0x311a843d69040e3c90,13,35),(0xaa6444d53833c08a2,13,43),(0xdde91acdfca6c17fc,13,44),(0x4df34eb7c1fc9a04b0,13,51),(0x1b4fe4ccf9ff53e9ac,14,16),(0x7a5bd49473cf2a200,14,19),(0x83081bcbe631df6a8,14,52),(0x58cdf9bd573c7f92c,16,22),(0x12eb92ee119b52dbd8,16,29),(0x2ef5dcd49258e005ae,16,44),(0x13fdb474afcda7a2a8,16,45),(0xbf75a4030ee2be7da,16,51),(0x55892a8d23c7de946,17,49),(0xc172411bf7d4f8430,18,29),(0x7fd1663421cb809b60,18,35),(0x670bf2a2a3d8a4cd5e,18,44),(0x3a755f4d534acceda0,18,47),(0x39559e2ef2b0231a90,19,29),(0xa7ae933f52bec594c,19,44),(0xf32bc457807d378f0,19,47),(0x370b37c1b55019fffa,19,50),(0x4e99f68d3ad4086b66,21,49),(0x488a55df952f5b9fe2,23,50),(0x105711396c6a5a50cc,24,34),(0xced649f9f7f61c8a2c,24,36),(0x232ce68913db07a9dc,24,50),(0x100fc42755963c7f3c,25,29),(0x5763b2ee571740af9a,25,45),(0x4e12197c276d95bdcc,25,47),(0x6fb16e4d18d3bf6116,25,49),(0xedbf8a37a0bf4deca,26,49),(0x16978ad16b3cc23f4c,27,36),(0x1caa4f5024c82ba784,28,49),(0x46286dbb3a5420df4,29,30),(0xa97f2f67ccd7b1f5c,29,31),(0x83a3d5178b05b738c,29,35),(0x5e6a7b63da5b0ff536,29,50),(0x19a0883412e235b2ac,30,45),(0x1f262939c47a2a4ea,30,49),(0x728d304211b777615a,31,50),(0x36a88741cae8b7ac40,32,47),(0x543585187aae40a024,33,36),(0x45529ee33b5ef96894,33,47),(0x5d96ce1ce2a22d3192,33,49),(0xa888dd5d1f1607db9e,33,50),(0xbe49a05391b7856778,33,52),(0x183962dcd1d8308b8,34,38),(0x3c15db87fc34cea88,34,39),(0x1c957b9e6f5aaacde66,34,45),(0x1a7f5040b4c3955d6a,35,39),(0x960818e553f91ebb3c,35,47),(0x4b612f05f34a9e4f48,36,46),(0x4246041b8378714,39,39),(0x531fce43fa7ac7e2b,39,45),(0x4639e20692c9c8225,39,46),(0x28f57fab9e649f7a,39,48),(0x11093300774f20fad0,39,53),(0x1718c65273c4967cb,40,48),(0x155a5a153a7f2eeb4d,40,52),(0x3d3e4361fc6aeb717,40,53),(0xbe5d390e8994b3bf,41,50),(0x683f20ed16ab86d6e,42,50),(0x96ced6e88c58d0e44,42,52),(0x1b6a3de31018291d40,43,43),(0x46468aec82d5fc5452,43,44),(0x173fccd24028f62431,45,48),(0xd1d869aec0b0b32d4,47,47),(0x4c4b4d9ee6e7a45fbd,47,50),(0xff995275a2d7d6c1e,48,48),(0x4ad90baffc6eae0656,48,49),(0x18cdca597da2de851c,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1066 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1066

namespace W113Vega13.C00.N1071
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1071
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1071.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x3ab40cc507f64aa4,0x1000100111200,[.raw 2 0x1fdf57f 14 0x12c02013701350132013101300a]⟩,⟨2,0x182f2f600405fd218,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020604]⟩,⟨2,0x852b650c8a6e1e9c,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013502]⟩,⟨2,0x13f1e3d7348ccaf84,0x1001101110200,[.raw 2 0x1f5d5ff 12 0x1350130012f020608013602]⟩,⟨2,0x12884163b36911952,0x1000200110100,[.raw 2 0x1fff5df 19 0x12f020a380a320531061d021602121403050f]⟩,⟨2,0x8e8b3e5f53aa26f2,0x1000200111100,[.raw 2 0x1fff55f 19 0x12c020a380a320531061d021602120a03050f]⟩,⟨2,0x456196a5217703162,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x62e1ea23143e0542,0x110101200110,[.raw 2 0x35ddfd7 32 0x1fa3802933701af3202f72f042a0b27078423501e01fa1d058a130131020304]⟩,⟨2,0x12aac61ed1571d102,0x110121000110,[.raw 2 0x35ddfd7 23 0xa383c32192f01290127141f0e1d0a1855110131020304]⟩,⟨2,0x88f2852bbec82f8a,0x110101001112,[.raw 2 0x35ddf57 6 0x13702013102]⟩,⟨2,0x5e75987db35f0222,0x110101021110,[.raw 2 0x35ddf57 21 0xa3205300a2c0421021d0214020d0a030f11013102]⟩,⟨2,0x1672b963a4315ac42,0x101101211000,[.raw 2 0x375dd7f 10 0x1300201350224022306]⟩,⟨2,0xb0e915d174029db2,0x110010001211,[.raw 2 0x35f7f75 12 0x1360201350130012f020608]⟩,⟨2,0x6522860830b1f7e,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013502]⟩,⟨2,0x1140fdf3d26443d00,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x131026e3203276e2408211e1f081e161d1e18080d01dc0301cd15]⟩,⟨2,0x3ea74f0b52072046,0x1001020111001,[.raw 2 0x1f7f57d 23 0x1310203040a383c32192f01290127141f0e1d0a185511]⟩,⟨2,0x83a973fb01e8b70a,0x1001010120001,[.raw 2 0x1f777fd 21 0x131020a3205300a2c0421021d0214020d0a030f11]⟩,⟨2,0x432341a7f2f3ef7e,0x1001010110002,[.raw 2 0x1f775ff 6 0x13102013702]⟩,⟨2,0x874c08b8c75799d4,0x1000120101100,[.raw 2 0x1fdf75f 19 0x1380205360532021d021c02190218020d0a0f]⟩,⟨2,0xe01c5efc3a29c972,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1350224022306013002]⟩,⟨2,0x8159c4bc200c2d0a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13502013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1071.length) := [(0x1d93b11495cfbf2da,2,39),(0x54417d0925fd85ae0,3,15),(0xc342697c81abd9d0,3,17),(0xefebefae12e21e7c,3,18),(0x228460f34bf064d8,3,38),(0x99fabcc4bdac9d6a,3,42),(0x18b055cd612898730,6,39),(0xc5f9a03c1a05cc00,6,40),(0x11ec2eb29f31c403d8,13,35),(0x45024abae16cfd616,13,44),(0x1ee32b9af460dd046,14,44),(0x344e823bcd3ac714e,15,44),(0x54ae7bbf52648c5e2,16,44),(0x5ba62d40d9a6d501c,16,54),(0xce1b6a613f9d9690,16,55),(0x1bbd5b5e07b1f890,17,18),(0x7c2229ca060fed6d2,17,44),(0x3f84f589154bbd0,18,18),(0x131cbbcfdc2faff0c,18,44),(0x4d97a7cf4b1d108a0,18,50),(0x429929f92c26eb126,19,44),(0x13f0677a32ce261858,20,35),(0x412cac3c910a6fad0,20,56),(0x55ea6818b355b8c58,21,29),(0x59e30c10359371f8,21,47),(0x77ce4969be0066f46,21,56),(0x215451f6e6dc83b04,22,46),(0x273cfc2b97f86871a,22,47),(0x7aba0cb7c083790b2,22,53),(0x53484de91f0024698,23,35),(0x105880ac61a48a1b0,23,56),(0x171ebb3d45202b320,24,35),(0x1c69fd160cca81306,24,56),(0x33ae8c7aba3a7230,25,25),(0x6218bebdab4bb910,25,29),(0x3d0ec46518300542a,25,46),(0x2a10a0a899fff6668,25,52),(0x14dbc3ee288cf98ce,25,56),(0x78494e3369a9a67d8,26,35),(0x1cefaf256c7d47e60,27,29),(0x134889eb28c18e624,29,29),(0x1acda4536d011db14,29,32),(0x6bf44b8dabf638adc,29,46),(0xb5959951d1a61f3b6,29,48),(0xb1d8fcfbdd539bdc0,29,55),(0x12a93bd1168c0713c,30,46),(0x22364f21907a2c91a,31,46),(0x98d5f47e53f3294f4,31,56),(0x519831ace1daf470c,33,35),(0x6b16672cad656bae4,34,46),(0x19c431a5a042054c,38,56),(0x4a63786a56c9688c,39,47),(0x9e63b03ea8142bd2,39,48),(0xbb04797192e12b8e,39,50),(0xa0673d565832e45,39,52),(0x4b3f5696876ac81e,39,53),(0x236cb1d4e79919c2,39,55),(0x4267bcd02c5795c2,40,48),(0x5d09e1c5b65d3e59,40,49),(0x46414846c3e68f5e,40,51),(0x45445a5c23973bd3,40,54),(0xa570fdc81737a27b,40,56),(0x1b8e5005070fdf21,41,46),(0x8a252b8c02529a2,42,46),(0xa674662352b7f58c,42,50),(0x26e8891c7c13d8e6b,43,44),(0x89112b65dcd1908e7,46,46),(0x74df354b1c1ddb4d0,46,56),(0x7079f640de5796d23,48,48),(0x8b63b2ca5a96163c,53,53),(0xf255ea7f373dbe5c4,54,55)]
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
theorem conclusion : AffineWireTree.Solves t1071 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1071

namespace W113Vega13.C00.N1072
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1072.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x69abc595994a36a9ee5c,0x1001010100120,[.raw 2 0x1f777df 10 0x1340201380224020306]⟩,⟨2,0x67a0a42b65a5e1640fcc,0x110010001211,[.raw 2 0x35f7f75 12 0x1360201350130012f020608]⟩,⟨2,0x3087a80f6fc891ab52cc,0x110101011201,[.raw 2 0x35ddd7d 12 0x138012d012c020608013402]⟩,⟨2,0x1cbe541d308b5f624518,0x110121000110,[.raw 2 0x35ddfd7 27 0x1af32322f022903276424281f1e1d0a1b1e1801fa130131020304]⟩,⟨2,0xc7bcbc2739593f4a3e2,0x1001101110200,[.raw 2 0x1f5d5ff 12 0x1350130012f020608013602]⟩,⟨2,0x1a4fea0271cb8499454,0x110101021110,[.raw 2 0x35ddf57 21 0xa3205300a2c0421021d0214020d0a030f11013102]⟩,⟨2,0x4efe6a5e54eace3d5bca,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020604]⟩,⟨2,0x34c1eddb6a6d412f821a,0x1000110121100,[.raw 2 0x1fd775f 21 0x53605320a2c0a24021904180217020f1411013802]⟩,⟨2,0x1c45bf7c90e6adcfe652,0x1000110100120,[.raw 2 0x1fd77df 10 0x1340224040138020304]⟩,⟨2,0x16717554531187c4a656,0x1000110101120,[.raw 2 0x1fd775f 8 0x133022404013802]⟩,⟨2,0x3231f502eb075b2ce940,0x110101010021,[.raw 2 0x35dddfd 8 0x138022404013302]⟩,⟨2,0x9f0da8e8c399c64c2f4,0x110101011021,[.raw 2 0x35ddd7d 10 0x1380224020306013402]⟩,⟨2,0x7330de55baf721a910e,0x1000110120100,[.raw 2 0x1fd77df 26 0x37323731692f01293c24141f0a1920180a0f01a0130138020304]⟩,⟨2,0x1ab3a1b8008d867578b4,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013502]⟩,⟨2,0x61e4b66c2589a33ad2da,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x131026e3203276e2408211e1f081e161d1e18080d01dc0301cd15]⟩,⟨2,0x36f91ee3ab69647454c,0x1001010120001,[.raw 2 0x1f777fd 21 0x131020a3205300a2c0421021d0214020d0a030f11]⟩,⟨2,0x2a744038f608d3534a8,0x101101211000,[.raw 2 0x375dd7f 10 0x1300201350224022306]⟩,⟨2,0xd1259fbb671d70063ec,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1350224022306013002]⟩,⟨2,0x5a45be3dd7814f7ccda,0x1011011000211,[.raw 2 0x1d75ff5 8 0x135020604012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1072.length) := [(0xec8e1c3a3874751b6e00,3,18),(0x4324c34ebb63093e6af4,3,40),(0x232a2172c46c3b07ad02,6,39),(0x32eaadf74b57847bf7e4,6,40),(0x41a5735be5cb4e5a8902,9,40),(0xebb5a4616bd26796335c,12,14),(0xde369a891db07636be56,12,56),(0xcefbb7df758eba3c032c,13,18),(0x151eadda8cf2614e4b722,13,44),(0xae1970c2920af82b2eac,13,56),(0x2ee15c9d870fb9a0c1a34,14,36),(0x9a4ce9580965533aa800,14,54),(0x1054544d239f8784a7f6,15,44),(0x3ed07091f1313368d208,16,45),(0x390dfd8a29b6b6bf7de4,17,44),(0x74970bb9ae03784dfe7c,18,29),(0xf186a9644daf1ddb6f28,18,44),(0x7739a4ff8e2a13148bbc,18,50),(0x4bb059bccfb0152d37f8,18,54),(0x5c8d245683afbab7332c,19,44),(0x7f08392487eb22bf2140,19,50),(0x293c369e74677d76bb6c,20,47),(0xb269cc9388106fdac84,21,39),(0x263ae795466c7cbb8c6e,21,50),(0x42ab06d37460bd36decc,22,53),(0x1521679916011fb7a3a0,22,54),(0x1792caf244ab6b0e2cb70,23,36),(0x6b2901e79c6d13acc76e,23,46),(0x46a05b44845145e30ca0,23,50),(0xd45d041214064bfb14ec,24,35),(0x8806f086ec2550b811c8,24,36),(0x2f7c59c77c78f968980c,25,45),(0x9647f91dc27ef67f8956,25,47),(0x14af2b95ffd15b49cc380,25,49),(0x6d139c84d406bddff9be,25,50),(0x40548e5c0ebc41326b2c,26,44),(0x10a0bd59b6ef300fe2ca4,27,36),(0xbf9ae590b0f1d27c9dea,28,47),(0x298e2c7ca7b801e03514,28,50),(0x58519915d57ca28f3ec8,29,29),(0xd85684ad0142504956c,29,47),(0x907c42d935dc56ef34f4,30,47),(0x79aa074110982025f280,32,36),(0x26f1f3bd381873ba11ba,33,47),(0x100a3d429fe02076795da,33,50),(0xcdb1f47432b853c8ffe,35,39),(0x7745a4ef234d69de4e4,35,40),(0x2557f90f58c6467d031b6,35,49),(0x3f810bfbdbaf1bbe556e,35,51),(0x5249a31b827083b99d672,35,53),(0x4247fa074e206261344,36,45),(0x526601d343ae799803c50,36,46),(0xd850fa32ab321c6478,38,47),(0x5a033eb7eae92b0458,39,39),(0x1eacc08bab08ea77331,39,45),(0x183063b28a0faad06269,39,46),(0x6a7300326c4acf8174d,39,47),(0x11f43863d1fdd9f284f4,39,48),(0x30abd44223b69012b642,39,52),(0xf2009d797cc0e84097f,40,45),(0x37328ee5b43807ee0a0,40,46),(0x37328ee5b43807ee0a0,40,48),(0x95b96f8f6769ff46960,40,50),(0xdd390320036a9454151,40,51),(0xbb5d102bc1a5d857172,40,55),(0x5f555bd682e660bcb39,41,47),(0x65c685c34a341e831a9,42,50),(0x51efcb7a7362d8ebeef62,43,44),(0x1da18bde37d4b497b1ce8,46,49),(0x16baa0b624cbd1c512b06,48,48),(0xaf99d04b8892d6546e1d,49,49),(0xbc3fb6a4d15e2e8af038,54,54),(0xb1706882f67a3b993fcc,54,56)]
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
theorem conclusion : AffineWireTree.Solves t1072 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1072

namespace W113Vega13.C00.N1073
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1073
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1073.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x7aba7d6e991ebb9eefa0,0x1201101110000,[.raw 2 0x1f5d5ff 24 0x4b374b324b2f022803271e1d14132812141101c813013602]⟩,⟨2,0xb0bdb0925928c8202762,0x210010001111,[.raw 2 0x3df7f55 24 0x136024b374b324b2f022803271e1d14132812141101c813]⟩,⟨2,0xaa3dc29da8f8f64df54,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1350224022306013002]⟩,⟨2,0x2a53875027e9af28e40,0x1201100110001,[.raw 2 0x1f5f5fd 36 0x1af3701c8363235193401af2f192d032a022732246422501d0182120293190132020304]⟩,⟨2,0x1cafa3dfdac03a8b8d62,0x1001121110000,[.raw 2 0x1f5d5ff 26 0x32374b324b2f0129032701261e1d0a190a183c1701af15013602]⟩,⟨2,0x516dc41c5cd3c2a3a88a,0x1001100110201,[.raw 2 0x1f5f5fd 14 0x1350130012f0200080132020304]⟩,⟨2,0x4b87a414ef078594f220,0x1001020110001,[.raw 2 0x1f7f5fd 21 0x1310219370532052c012708210c1f021d0a031e11]⟩,⟨2,0x51ac5e535523616a7898,0x1001020111001,[.raw 2 0x1f7f57d 24 0x13102030419377d324b2f022903273c1f1e1d141801c811]⟩,⟨2,0x8749c66a8ee679d4ae72,0x100101110200,[.raw 2 0x37dd5ff 14 0x1320130012f0200080135020304]⟩,⟨2,0x42584abd432c7f401802,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13502013002]⟩,⟨2,0x70714ee20ef915ef84e2,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013502]⟩,⟨2,0x4115a02336256f59bd86,0x110121000110,[.raw 2 0x35ddfd7 24 0x19377d324b2f022903273c1f1e1d141801c8110131020304]⟩,⟨2,0x54fff87990be9146bc0,0x110120000111,[.raw 2 0x35dffd5 31 0x19370196367d347d2f7d2d012a04293224321f3c1d02931501370206020306]⟩,⟨2,0x400336727f93107d8dfe,0x110101020110,[.raw 2 0x35ddfd7 34 0x413701913201912f05275c211020421d081a081910180810100d02a2190131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1073.length) := [(0x15bbd1f3e373cb2e895c,3,38),(0x1cb7edcf0bdc67e48a50,3,40),(0x8dfdf6b5e401da73f818,3,42),(0xf148eed510dfafab542,6,39),(0x23d48a772c5a35ffa4cf8,12,14),(0x6b24dd342514f40454,12,19),(0x296d8a4925c2c527d31f0,13,35),(0x1c9ccada61dd1c90a132,13,44),(0xcc9ffbb88e7e6a0ba0c,13,51),(0xc9e4adaf020a598d84e0,13,54),(0x1f3dcad14969e097bddc,14,29),(0x1b81f675d759b48cbb03c,15,44),(0xa9fe310542fcb21fddaa,16,54),(0x594cb2b98b1bb04f8dc,17,39),(0x8e46c7bd25b0ffdfc534,17,44),(0x16fb5f5287f8c66410d46,17,50),(0x8c5226979083f4730460,18,18),(0x65fc185f3dab5dc97df2,18,29),(0x841cb2b6bb7fdd8e760,18,39),(0x3c7917cccd714dc2b066,18,50),(0x1444d5d9f66c41ff8a988,19,29),(0x473821dc66d23d7d89c30,19,44),(0x5d2807bbc0c3104e780c,19,50),(0x455bafa9737ba68a60dc8,20,35),(0x15444505c171f39ffdec0,20,46),(0x9702860beb95f8e4639e,21,29),(0x15944222817beabf36c08,21,36),(0x74a4f4bceb9871799f0,21,39),(0x153956798484bcc98807e,21,47),(0xd4ce91fb94cb779abf6,21,52),(0x56918440b68e511d51f8,21,55),(0x23eb1c596128c5fa7f70,22,36),(0x14d8a2128b5b5aea102ac,22,47),(0x7be1d6e12446aa0aeaf8,22,52),(0xd3499d8713dc208590ec,22,53),(0x409c88a312fbaf4db34,23,40),(0x18a98eef1d7a2fe29a72e,23,55),(0x14e5336f09b73cc0e9e58,24,35),(0x54e0cf61981d87549446,25,29),(0x1b5889858de7d6c2,25,40),(0xc875d6ae4600683bd112,25,47),(0x22269ee0fc96e1202c4e,25,55),(0xe2d4032c3da391a72598,26,29),(0xb0e0555fe8fe8fcf1f94,26,35),(0x2229ddb030541ea56c0d0,26,55),(0x1a59605dcd148d8ae8898,27,36),(0x1602fae1e11b7a4ae97d0,28,36),(0x353c8d60041b0a1d2008,28,44),(0x14fd07b2fb39f1c68580e,28,55),(0x1bbbb3532d0b3b2be2a,29,30),(0xf4918aecd3ce6f4d66d2,29,32),(0xd502e4cdffc816bb8104,29,33),(0x1744f0dbfbf760292510,29,38),(0xe4e70c52d0975f29512,29,40),(0x288eee31ad1f9abfaea6,29,42),(0x2c352cd006a1eefebbd20,30,36),(0x9fa5b1d3e62c09c9cd68,31,31),(0x230627223e399bcff6d4c,31,36),(0x7b0936820f08819e9ae,31,39),(0x79ea39f680aa44b7a4fe,31,46),(0xcdccc7562df650d48bf4,33,50),(0x2c0a8ad036c888a3e26c8,33,55),(0x39d4ef6359b6adb0f7a6,38,44),(0x3bcff32a907a085fd6,39,39),(0x89f8abaab466c1bb5e3,39,47),(0x292bc07f40fa1eee2b4d,39,48),(0x1fbabb4273c5a32cceb9,39,50),(0x1b7a7e151e7f77fdb897,39,52),(0xad071e73ca1d0eda5c5,40,51),(0xc871c5913c832db5cd8,40,55),(0x109cc966981e84520da1,41,55),(0x2d51dc25c4c3463b08b8,42,50),(0x37deec756bbada1cc004,42,53),(0x5037dd7d8653e95017e7,42,55),(0x2a2c913d3e5320b653d7b,43,44),(0xdb29dc0b46027f3144a8,45,46),(0x3337f0a738e60d1dd9f2,46,46),(0x3cbc0bc043452205c444,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1073 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1073

namespace W113Vega13.C00.N1075
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1075
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1075.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x19af1c2beafea763b8,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13602012d020104]⟩,⟨2,0x7e6abe2936e5450d34,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1360201320203020006]⟩,⟨2,0x1f2356e4962b94d09c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1360203040132020004]⟩,⟨2,0x3178e455036ec16f04,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013502]⟩,⟨2,0x2ee58eb1a2261d1aa4,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013502]⟩,⟨2,0x2d4d8e58418ed4a9bc,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1350224022306013002]⟩,⟨2,0x642fb806260744990,0x1001010121001,[.raw 2 0x1f7777d 36 0x131020304413702b63202b62f0827018e212420018e1d121a121924181210240d04ab19]⟩,⟨2,0x59a370ff1a36d74534,0x1001020110001,[.raw 2 0x1f7f5fd 28 0x1310201e13701e13201290e2701c8246421018c1f281d321804bf13]⟩,⟨2,0x2f487cbb34840d0164,0x1001010121000,[.raw 2 0x1f7777f 30 0x137026432643101af2f072a032901d2211e20281d1e1b1e1a1e0d048d17]⟩,⟨2,0x210263bf1859b7e134,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13502013002]⟩,⟨2,0x16e49f3a92041ece44,0x110101020110,[.raw 2 0x35ddfd7 36 0x413702b63202b62f0827018e212420018e1d121a121924181210240d04ab190131020304]⟩,⟨2,0x153b27947e03517770,0x110121001110,[.raw 2 0x35ddf57 28 0x1e13701e13201290e2701c8246421018c1f281d321804bf13013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1075.length) := [(0x49a69fde133d022538,12,26),(0x101125279eb9517e00,13,18),(0x1659ad357127d02d32,13,29),(0x167b76793224a321608,13,35),(0x2324e5a0f5dc4079c8,13,43),(0x7991948f56eec9fe40,13,44),(0xa5f78e08c9b1bd6f0,13,51),(0x66004d5d6ad61895e8,14,14),(0x481fac76739c32041c,14,29),(0x21a7b1484a211b2086,15,29),(0xea9eb99cb3d48bf2a0,15,44),(0x52ab1ec28804f5094,15,55),(0xf0f271fb542e0fcd8,16,22),(0x361451f4baae66e7ea,16,29),(0x1baeb6917a3a293a94,16,44),(0x3fa2d651e1c980c2d4,16,51),(0x6fad6780240b9f5d60,17,47),(0x2bfd49b0520d571368,17,50),(0x3acb12d9907c7e5208,18,18),(0x83154299702ea244d8,18,43),(0xf66c5446ec372773c,18,47),(0x9eb03274d79c882d30,18,50),(0x13a052498bf1fe21194,18,55),(0x17ea5de245e1fdad540,19,44),(0x1aa9e3054702556324,19,47),(0x2ee0d4f0d1068a438c8,20,35),(0xce2603044228f99910,20,36),(0x2e4401d367ea95e490,21,29),(0x83884a9f9aef898390,21,47),(0x218d9e140d7eaf6c38,21,52),(0x7f2604cd031422d060,22,36),(0x13c39c22739066e9804,22,47),(0x12dd5d04957fd217a28,22,53),(0xdef87abe4c4b181390,23,36),(0x40b2b727bbb9994cf0,23,45),(0x106b11e6748c6d917f8,24,35),(0x91330e0dbcfaf65418,24,50),(0x551f767b474b2e44f8,25,29),(0xe393acc4b68307cb0,25,52),(0x62dece3a1647693bb4,26,29),(0x1d9a8bfc286e5b692a8,26,55),(0x3c54d92108ac646320,27,50),(0x55eed02b440fe03038,28,36),(0x336e1b849b1c24c32c,29,32),(0xb61bcdb5dd998cf7b0,29,33),(0x165dcfb1780d7a7130a,29,35),(0xccf98e5cd30fd095d,29,40),(0x15b2ecb05ea604099f,29,42),(0x8e7f9bf0dab0349088,30,36),(0x5fe26a142ea480eb64,30,45),(0x12fe41f5f5baebd608,30,52),(0x2d536e5f6ebb7bbea0,31,31),(0x292fe0a468d547f74,31,39),(0x654546ec18efb3b628,31,45),(0x4eacc0aacfd6e99410,32,47),(0x602cba040e98518078,32,52),(0x6859d29a0aee1e4bf0,32,55),(0x724d5698527ff4a350,33,43),(0x102499aa299e3d27c4,33,51),(0x47e8e85fa7c761843c,33,55),(0x622b92ca75d2398a4,35,39),(0x1ef1bee82bb05136648,35,53),(0x27fa29faadebf15a88,36,42),(0x5c3438c76ac8ff27a,38,52),(0x2f4f4a67decdfeac4,38,55),(0x1ef15e85f43f33ff4,39,45),(0x19529a1b64b1381da,39,46),(0x160d9f68169729dfa0,39,48),(0x521db4e2738f61986,39,50),(0x446406a0ed4a07e22,39,52),(0x1e6167bf4631f1f422,40,55),(0x5731d092ac6324ed6,41,47),(0x1e82498e79685b996,41,52),(0xa37c83fbb69d10a4a,41,55),(0xce0b3d643d86f5ca,42,47),(0x68582f461361d03aa,42,52),(0x2e2f1390c64732766e,42,55),(0xc964c37f2b86916126,45,46),(0x938d9343d34bcfd638,46,46),(0xa1bec9e3554fff4058,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1075 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1075

namespace W113Vega13.C00.N1077
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1077
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1077.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x23a21,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c021e32053101280c1d0a1a0a031e0d]⟩,⟨2,33162,0x1000100110200,[.raw 2 0x1fdf5ff 14 0x12f02013501320130020302000a]⟩,⟨2,0x20f64,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c02013501320130020008]⟩,⟨2,15452,0x110210001111,[.raw 2 0x35f7f55 8 0x12d020104013602]⟩,⟨2,0x4d7e4,0x1010010201110,[.raw 2 0x1df7f57 10 0x1380201370131013006]⟩,⟨2,57216,0x110010200110,[.raw 2 0x35f7fd7 12 0x13202220401360203020006]⟩,⟨2,82464,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1360201320203020006]⟩,⟨2,6174,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x1310214386e32143003276e240821261f161d1e18080d01b40301cd17]⟩,⟨2,3253,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020137020304]⟩,⟨2,90337,0x110101000112,[.raw 2 0x35ddfd7 8 0x137020131020304]⟩,⟨2,8846,0x110101001112,[.raw 2 0x35ddf57 8 0x137020304013102]⟩,⟨2,24526,0x110121000110,[.raw 2 0x35ddfd7 27 0x1af32322f022903276424281f1e1d0a1b1e1801fa130131020304]⟩,⟨2,11441,0x110121001110,[.raw 2 0x35ddf57 29 0x14386e32143003276e240821261f161d1e18080d01b40301cd17013102]⟩,⟨2,40993,0x101101210001,[.raw 2 0x375ddfd 10 0x1370131013006013802]⟩,⟨2,6926,0x110012000111,[.raw 2 0x35f7fd5 10 0x1320200040136020304]⟩,⟨2,10508,0x110012001111,[.raw 2 0x35f7f55 10 0x1320203020006013602]⟩,⟨2,10326,0x111011000211,[.raw 2 0x3575ff5 12 0x13501320130020008012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1077.length) := [(6941,0,0),(12721,0,1),(12833,0,2),(12876,0,3),(12800,0,4),(12840,0,5),(11918,0,6),(13218,0,7),(13239,0,8),(13294,0,9),(12846,0,10),(12826,0,11),(12891,0,12),(6542,1,1),(12950,1,2),(12855,1,3),(13083,1,4),(12931,1,5),(12907,1,6),(12733,1,7),(12688,1,8),(12723,1,9),(13181,1,10),(12787,1,11),(13058,1,12),(6288,2,2),(12893,2,3),(12933,2,4),(12941,2,5),(13391,2,6),(13471,2,7),(12580,2,8),(12895,2,9),(12775,2,10),(13113,2,11),(12754,2,12),(6476,3,3),(12856,3,4),(12914,3,5),(12952,3,6),(12926,3,7),(12975,3,8),(12924,3,9),(12996,3,10),(12972,3,11),(12917,3,12),(0x6bc24,3,15),(0xb3903,3,37),(26279,3,41),(0x23a4cf,3,46),(0x49c304,3,56),(6615,4,4),(12946,4,5),(12600,4,6),(12522,4,7),(12659,4,8),(12752,4,9),(13270,4,10),(12660,4,11),(13131,4,12),(6447,5,5),(13008,5,6),(12870,5,7),(12854,5,8),(12851,5,9),(12912,5,10),(12928,5,11),(12867,5,12),(6934,6,6),(12240,6,7),(13281,6,8),(12738,6,9),(12500,6,10),(12966,6,11),(13031,6,12),(6124,7,7),(13824,7,8),(13163,7,9),(12952,7,10),(12772,7,11),(13095,7,12),(6445,8,8),(13160,8,9),(12381,8,10),(13269,8,11),(12495,8,12),(6533,9,9),(12652,9,10),(13020,9,11),(12734,9,12),(6814,10,10),(12754,10,11),(13027,10,12),(6476,11,11),(12951,11,12),(6398,12,12),(96908,12,31),(0x1958f4,12,43),(0x71a7a,18,43),(52258,24,46),(14081,25,39),(3588,25,40),(99448,29,29),(0x1740e6,29,36),(0x36465,29,45),(0xb2fed,29,46),(0x789d3,29,47),(0x3a367,29,49),(0x1bc344,29,50),(0x15e04e,29,51),(0xc4c8b,29,56),(18157,31,39),(0x361ba,31,45),(0x5cad9,33,36),(0x1913a3,34,50),(0x197234,35,45),(0x2f934e,35,47),(0x2b2b99,35,51),(0x13dd4e,35,54),(0x1b0bd4,36,36),(0x3ace87,36,44),(0x23d7d8,36,46),(0x806a4,36,47),(0x40b973,36,49),(0x317b9e,36,50),(0x1b9967,36,53),(0xf9bbd,36,56),(10618,39,46),(64505,39,50),(2459,39,51),(31383,40,46),(6703,40,49),(51723,40,51),(0xd3b48,43,45),(65268,43,50),(0xefa74,43,52),(0xb8c13,43,54),(0x31b82,44,44),(0x10f1ae,44,46),(0x46ff2,44,47),(0x2eb35d,44,50),(0x261d69,44,51),(0x699bc,44,54),(0x29ada,44,56),(0x186cb8,45,46),(0x38732,45,48),(0x11b20c,45,50),(0x11b471,45,51),(0xbf690,45,55),(0x99c3a,46,51),(0x1ab01,46,54),(0x1ab80,47,48),(0x181b52,47,51),(0x160d68,49,56),(0x97e9a,50,51),(0x8e466,50,52),(0x6f88a,50,55),(0x3c6158,50,56),(0x1d7743,51,53),(0x2bd95b,51,56),(0x6dd6c,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(77510,![2,2,1,0,1,-2,0,-1,-2,-1,-3,4,4]),(2482,![0,15,-6,0,26,0,-29,-9,-29,-15,40,-14,10]),(393,![40,-9,-5,0,-5,-4,-37,18,12,15,0,0,-5]),(1677,![5,4,-24,0,8,-1,17,40,-30,-3,-6,10,-14])]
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
theorem conclusion : AffineWireTree.Solves t1077 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1077

namespace W113Vega13.C00.N1078
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1078
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1078.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xb11c9d1916dec504356e,0x1010210100110,[.raw 2 0x1df77d7 25 0x5360a320531052f1424021d0416021402100f130138020304]⟩,⟨2,0x39f12b02a5c6dd5af0f08,0x1002010100110,[.raw 2 0x1ff77d7 10 0x134020138020a020306]⟩,⟨2,0x1a7f69ea516fcb2c769c,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1340205380537052e0128282432230621021d041c14032815]⟩,⟨2,0x8234cd1c32d6ab8f1b0a,0x110101210001,[.raw 2 0x35dddfd 30 0xf3837370a3228310a2f0f2e0328782401962302210c20161d7819013302]⟩,⟨2,0x8710778d6d04c1f4f78e,0x110101010201,[.raw 2 0x35dddfd 29 0x193805370f3514320f2f052e052d0a2c012814230a2102152319013302]⟩,⟨2,0x168d0b8ec11d85e7017a,0x110101011201,[.raw 2 0x35ddd7d 31 0x32380a37283523320a2e0f2d322c02283223162102201e064603501b013402]⟩,⟨2,0xb9420c15271c4bfb2c18,0x100100110200,[.raw 2 0x37df5ff 19 0x1380132012f012b0222020b01350206020306]⟩,⟨2,0x226ca424d01853b9c97e6,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1360201320203020006]⟩,⟨2,0xdbe555138ccfa71a148,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1360203040132020004]⟩,⟨2,0x8e07847b042b3ec0b7f2,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13602012d020104]⟩,⟨2,0xf8440177a0a834908d68,0x1000100120100,[.raw 2 0x1fdf7df 17 0x12f021e32053101280c1d0a1a46031e0d]⟩,⟨2,0x39f4b3ec4e29accf12ce2,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x131026e3203276e2408211e1f081e161d1e18080d01dc0301cd15]⟩,⟨2,0xe996c730d1581470d9e,0x1010010100112,[.raw 2 0x1df77d7 12 0x13502240223060138020304]⟩,⟨2,0x16473ca9f9a6316c40638,0x1010010101112,[.raw 2 0x1df7757 12 0x13502240223020308013802]⟩,⟨2,0x6127bce57480bb2337ba,0x210010101110,[.raw 2 0x3df7757 12 0x13202220203060138020c04]⟩,⟨2,0x163fd66c3f4818b030fdc,0x110101200110,[.raw 2 0x35ddfd7 31 0x19370536053405320a2f052e052b012714243223041e081d2d190131020304]⟩,⟨2,0xb11130b97a331131eb36,0x112101010001,[.raw 2 0x35dddfd 8 0x138020a04013302]⟩,⟨2,0x9c78ef2c847cc9b6cc9e,0x201101010001,[.raw 2 0x3f5ddfd 12 0x1380201320222020c020308]⟩,⟨2,0xa30bb7ec202acc53a204,0x201101011001,[.raw 2 0x3f5dd7d 12 0x13802030401320222020c06]⟩,⟨2,0x9329a840350fba494b30,0x101201010001,[.raw 2 0x377ddfd 23 0x138020532052c142402190216041402100a0a0a031413]⟩,⟨2,0x3d437059d383fb196354,0x101101011002,[.raw 2 0x375dd7f 12 0x13802030401350224022306]⟩,⟨2,0xccdb7aa8a79dfe17132a,0x102101010001,[.raw 2 0x37dddfd 8 0x138020133020a04]⟩,⟨2,0x2c2f0f4460650b911ae8,0x1201101010001,[.raw 2 0x1f5ddfd 12 0x138020c0401320222020306]⟩,⟨2,0x3f0b1a7506d233fb1338,0x1100110200,[.raw 2 0x3f5f5ff 16 0x1380134012e060132020c0203020008]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1078.length) := [(0x23045142b6ca8f2efe2e6,3,39),(0x63eaf1d0188e58705a70,13,13),(0x1e7a6eb3d220ec804c1ec,13,14),(0x2fef76204fc569858ed0,13,18),(0x2d92891f040ab35ee5820,13,19),(0xb2bd6a3b731bbfea3058,13,26),(0x14cc16d29019bdf68875c,13,33),(0x132995ce3c8a11c3c8046,13,43),(0xec33ebd4e502aed6cb2c,14,18),(0x38f429dd842d5a6c552ec,14,35),(0x88fd6d36bf943184bf462,15,44),(0x1b765e3afb161c2416270,16,31),(0x104e85f910b62e5595768,16,44),(0x53fdeb90cacadd13b8f2,16,50),(0x1538b9bb29c8c429deeca,19,44),(0x76e770e5f38c5ce9ebbce,19,47),(0x1b1e4d797d0a96da9990a,19,50),(0x506f64f36e63318656c6,19,56),(0x93a540333d1429a567c74,20,50),(0x40049654b4615f6735fd2,20,54),(0x195574b87d8207629bfdc,22,49),(0x3c5fe7670e0bd0a9b61ec,22,51),(0x3afda0057d7b2c4ed090c,22,53),(0x19f25cee54474d25a4780,24,25),(0x49506b349518e0148a774,24,35),(0xb3e2fb908cd4da38f9a,24,52),(0x1e2d2bc542705503909c,25,40),(0xb16e4d12a583cfe16c5c,25,49),(0x3ce8ee3b97a68a5d0922,26,44),(0x76ec271a64b5b5f1515fc,26,47),(0x3f05705717ddfca73ff48,26,49),(0x184ee3d0f936ee793b98,27,50),(0x1fe45b1b4b9c9910a5ae,28,40),(0x45e0a6e3d5453ef156436,28,54),(0x1b092c635868e2d30b36c,29,29),(0x10cadee40d7f44dbf508c,29,31),(0x869a1a78e8083f668bc2,29,40),(0x134a4ea02ae57f46da260,30,36),(0xb7878f64392c47ac0bc,30,40),(0x4b87f251e6e3fc92d9fbe,30,45),(0x3cdd582354354cafde4c,31,31),(0x419f62e156a8a7d14478,31,36),(0x3faf7de493c8194a768,31,40),(0x3dc369169026f1c07d02,31,45),(0x3d8a9e87712249cde3d26,31,50),(0x1f429089559ba210426c0,32,47),(0x4d5dfb7ae205a8de57a2c,33,50),(0x865589cb245493e80ae8,34,38),(0x2319bf90f973af77b704,34,40),(0x1a3d67b0a2c2943a97588,35,38),(0x189d802d32b32ce9ef074,36,38),(0x289d536f63123115bde4,36,39),(0x7a7819a102955c422d53,38,49),(0x794a6cd8f1ce629d8164,38,52),(0x79d1a0e876a266e9a44,39,46),(0x26918c04203c5cb6ea4e,39,50),(0xd628b4ac286bbc2ab2c2,39,54),(0x6dd872901d772b274b7,40,40),(0x7040f760ac1249062546,40,45),(0x5c7318b4bce12a92cc36,41,44),(0x961cdd4c553a9d47fef,41,47),(0xa78136c8d688051b8fb4,41,50),(0x5831aefe80d221ff7106,41,56),(0xc9f8af7e6d4f1a0e8d01,42,44),(0x3adb009d49dc778874a2,42,47),(0xfb4f104682d0c3bee2a,42,49),(0x17adf8b774371aac62510,42,50)]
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
theorem conclusion : AffineWireTree.Solves t1078 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1078

namespace W113Vega13.C00.N1080
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1080
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1080.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,29013,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c0209040132020004]⟩,⟨2,0x4ddc2,0x1001010200110,[.raw 2 0x1f77fd7 10 0x134020135020a020006]⟩,⟨2,11977,0x110101211001,[.raw 2 0x35ddd7d 10 0x135020a020006013402]⟩,⟨2,0x39dca,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c0205360f3205310530052d061d021c041a0217060d1915]⟩,⟨2,19756,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201320209020006]⟩,⟨2,95931,0x1101101210001,[.raw 2 0x175ddfd 32 0x193501fa3101fa2f012a09285a200a1d5a1b01b41301c812640e07cf17013602]⟩,⟨2,37180,0x100101211000,[.raw 2 0x37ddd7f 32 0x1350201af3601af3101af2f01e12e102a0929461d5a1a01e61601a00e07cf15]⟩,⟨2,0x2b8c8,0x110121001110,[.raw 2 0x35ddf57 27 0x14353232142c01270a241a1f0a1d0a180814080d3c035f17013102]⟩,⟨2,71851,0x10010201110,[.raw 2 0x3df7f57 32 0x13602193501fa3101fa2f012a09285a200a1d5a1b01b41301c812640e07cf17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1080.length) := [(21988,0,0),(44978,0,1),(44077,0,2),(44341,0,3),(44940,0,4),(43782,0,5),(43499,0,6),(44947,0,7),(44386,0,8),(44503,0,9),(43782,0,10),(44737,0,11),(44344,0,12),(10090,0,40),(0x36f26,0,47),(22340,1,1),(44874,1,2),(44401,1,3),(44018,1,4),(44419,1,5),(45021,1,6),(43896,1,7),(44382,1,8),(43963,1,9),(44706,1,10),(44001,1,11),(44591,1,12),(22107,2,2),(44429,2,3),(44831,2,4),(44013,2,5),(43586,2,6),(44693,2,7),(44273,2,8),(44475,2,9),(44370,2,10),(44543,2,11),(0x4f4010,2,12),(22198,3,3),(44361,3,4),(44392,3,5),(44406,3,6),(44408,3,7),(44387,3,8),(44374,3,9),(44367,3,10),(44358,3,11),(0xcbe5ce,3,12),(0x26032,3,13),(0xb5391,3,16),(35254,3,29),(0x554fe,3,34),(0x2173e,3,39),(39231,3,40),(0x11c82c,3,43),(0x475990,3,49),(21918,4,4),(44748,4,5),(45439,4,6),(43645,4,7),(44395,4,8),(44180,4,9),(44570,4,10),(44309,4,11),(44589,4,12),(22058,5,5),(43815,5,6),(44952,5,7),(44467,5,8),(44579,5,9),(43751,5,10),(44986,5,11),(44259,5,12),(21217,6,6),(45636,6,7),(44357,6,8),(44844,6,9),(44203,6,10),(44226,6,11),(0x326485,6,12),(52218,6,39),(13507,6,40),(0x151c20,6,45),(0x553652,6,53),(21932,7,7),(44611,7,8),(44195,7,9),(44694,7,10),(43963,7,11),(44460,7,12),(22285,8,8),(44371,8,9),(44400,8,10),(43973,8,11),(44143,8,12),(22176,9,9),(44209,9,10),(44658,9,11),(0x4482b3,9,12),(0xa73215,9,36),(6185,9,39),(0x1ad4be,9,53),(21450,10,10),(45857,10,11),(44623,10,12),(21705,11,11),(44318,11,12),(22240,12,12),(0xc400b,12,14),(0x9a681,12,33),(0x16c390,12,46),(0x442aa2,12,49),(0x37d075,12,50),(78025,14,29),(74241,14,36),(0x2796d,14,53),(0x20bf0,14,54),(90595,17,53),(4663,18,40),(0x4ff55,18,45),(0x99f27,18,47),(0x2f7b1,22,45),(0x50a66,22,47),(0x2133b,23,29),(495,23,49),(11619,23,54),(0x2793f,24,29),(0xc6956,24,54),(40933,25,49),(11468,28,40),(0x65a20,28,45),(31436,29,29),(14277,29,39),(11840,29,45),(0x41305,29,50),(0x3ade1,29,51),(0x9990c,29,53),(0x96c91,31,45),(0x1bb3b,31,47),(96642,32,45),(0x232f7c,34,50),(0xcf748,35,47),(0x8089c,36,45),(0x39c1c1,36,47),(0xef575,36,49),(0x680bf6,36,50),(2401,38,53),(3630,39,46),(33812,39,50),(22265,40,49),(11711,40,53),(0x1e7304,44,45),(0x135760,44,47),(85623,44,49),(0x35108,44,51),(0x26375,44,52),(0x19139e,44,53),(0x114383,45,53),(0x4eb75,47,51),(12467,47,53),(0x6e5fe,49,49),(9886,49,54),(47501,50,54),(0xe40cc,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(500,![24,-16,17,0,-24,20,40,-27,0,-7,21,-17,5]),(262,![5,13,-14,0,-10,0,20,29,39,-9,-24,-40,-20]),(1420,![2,2,-7,0,11,8,-26,5,-7,11,40,-37,-9]),(596,![1,4,2,0,0,-2,0,-1,-1,-2,0,-1,1]),(1124,![11,40,22,0,0,-20,-5,-8,-7,-20,1,-10,14])]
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
theorem conclusion : AffineWireTree.Solves t1080 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1080

namespace W113Vega13.C00.N1081
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1081
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1081.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,94228,0x110101211001,[.raw 2 0x35ddd7d 10 0x135020a020006013402]⟩,⟨2,0x19c08,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201320209020006]⟩,⟨2,83343,0x1001010200110,[.raw 2 0x1f77fd7 10 0x134020135020a020006]⟩,⟨2,0x24066,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c021e32053101280c1d0a1a0a031e0d]⟩,⟨2,0x22331,0x1001010100210,[.raw 2 0x1f777f7 14 0x1340201360132012e020302000a]⟩,⟨2,0x2003f,0x1001010101210,[.raw 2 0x1f77777 12 0x1330201360132012e020008]⟩,⟨2,24731,0x100101211000,[.raw 2 0x37ddd7f 24 0x1350223322331232f2d2e052a0e1d121a3c16120d01c313]⟩,⟨2,15556,0x100101211001,[.raw 2 0x37ddd7d 10 0x1350200040134020a04]⟩,⟨2,37562,0x110101021110,[.raw 2 0x35ddf57 28 0x193519333c32192e3c2c02272821181d0a18140d4603018717013102]⟩,⟨2,41612,0x110121001110,[.raw 2 0x35ddf57 27 0x14353232142c01270a241a1f0a1d0a180814080d3c035f17013102]⟩,⟨2,70109,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x1310214353232142c01270a241a1f0a1d0a180814080d3c035f17]⟩,⟨2,0x1a83d,0x1201101010001,[.raw 2 0x1f5ddfd 10 0x1360201320222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1081.length) := [(16182,0,0),(29458,0,1),(30820,0,2),(0x169725,0,3),(31206,0,4),(30199,0,5),(30168,0,6),(28968,0,7),(29062,0,8),(29254,0,9),(30681,0,10),(30389,0,11),(30591,0,12),(0x503cb8,0,36),(78159,0,40),(0x22f35,0,44),(15360,1,1),(29820,1,2),(30281,1,3),(30108,1,4),(30182,1,5),(30378,1,6),(30838,1,7),(30969,1,8),(30812,1,9),(30023,1,10),(30215,1,11),(29905,1,12),(15262,2,2),(30345,2,3),(30094,2,4),(30445,2,5),(30690,2,6),(29688,2,7),(29968,2,8),(30068,2,9),(30879,2,10),(30783,2,11),(30662,2,12),(15197,3,3),(30007,3,4),(30394,3,5),(30321,3,6),(30415,3,7),(30362,3,8),(30368,3,9),(30380,3,10),(0x13589a,3,11),(0x18a3695,3,12),(0x6cc36,3,13),(0x425dee,3,34),(0x45b9ab,3,35),(0x681c03,3,36),(0x337587,3,45),(0x1c5bd,3,49),(15640,4,4),(29953,4,5),(29962,4,6),(29972,4,7),(30012,4,8),(29866,4,9),(29971,4,10),(29979,4,11),(29929,4,12),(15220,5,5),(30369,5,6),(30280,5,7),(30184,5,8),(30319,5,9),(30471,5,10),(30409,5,11),(30548,5,12),(15190,6,6),(30050,6,7),(30124,6,8),(30070,6,9),(30499,6,10),(30435,6,11),(30451,6,12),(0xc5018,6,36),(15710,7,7),(31111,7,8),(31098,7,9),(29705,7,10),(29889,7,11),(29980,7,12),(15566,8,8),(30764,8,9),(29792,8,10),(29966,8,11),(29794,8,12),(15430,9,9),(29881,9,10),(29979,9,11),(30123,9,12),(15399,10,10),(30636,10,11),(30726,10,12),(70163,10,45),(15269,11,11),(30574,11,12),(15406,12,12),(73842,12,23),(0x2a2049,12,29),(0x3c3c1d,12,44),(16320,12,45),(0xb3f24,12,46),(0x7eec1c,12,49),(0x708a92,12,50),(0x34b47c,12,54),(20155,13,53),(10573,14,50),(0x1ced3,18,47),(0x6125c,18,50),(8642,21,40),(27239,21,50),(0x1a65c,22,23),(9539,22,40),(0xc861e,22,47),(0x47985,22,50),(0x36548,23,34),(91401,23,35),(0x487bc,23,53),(95628,24,53),(23514,28,40),(0x35fca,28,50),(0x84edd,29,35),(1468,29,40),(64919,29,47),(0x22698,29,49),(0x1ac9b,32,53),(94768,33,53),(0x316cd,34,44),(0x50005,34,45),(58868,34,54),(0x14bf2e,35,36),(28209,35,40),(0x23c1f5,35,44),(0x1cfc18,35,45),(0x350bee,35,50),(0xdc78d,35,54),(0x477ee,36,44),(0x1cdf5e,36,45),(0x62716e,36,46),(0xa836e,36,49),(0x9f4195,36,50),(0x751b86,36,54),(1482,39,39),(16262,40,46),(22900,40,52),(0xbf6aa,44,44),(0x599e2,44,45),(80059,45,45),(0x6adc7,45,50),(81070,45,53),(0x17585f,46,53),(54579,47,47),(0x6e6c5,47,51),(0xda210,47,52),(0x9d5f4,49,49),(0x154980,49,53),(0xb92f6,50,53),(0x4531f,53,53),(0x19fe43,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1336,![40,-23,23,0,0,6,10,-36,-31,-24,25,17,20]),(7546,![0,2,0,0,4,-2,-2,0,-3,-1,-2,1,1]),(408,![4,-6,2,0,-24,15,-15,29,-38,39,-3,-12,40])]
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
theorem conclusion : AffineWireTree.Solves t1081 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1081

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve1081 : AffineWireTree.Solves t1081 goal := N1081.conclusion
theorem solve1080 : AffineWireTree.Solves t1080 goal := N1080.conclusion
theorem solve1079 : AffineWireTree.Solves t1079 goal := AffineWireTree.combine t1079 l1079 goal solve1080 solve1081
theorem solve1078 : AffineWireTree.Solves t1078 goal := N1078.conclusion
theorem solve1077 : AffineWireTree.Solves t1077 goal := N1077.conclusion
theorem solve1076 : AffineWireTree.Solves t1076 goal := AffineWireTree.combine t1076 l1076 goal solve1077 solve1078
theorem solve1075 : AffineWireTree.Solves t1075 goal := N1075.conclusion
theorem solve1074 : AffineWireTree.Solves t1074 goal := AffineWireTree.combine t1074 l1074 goal solve1075 solve1076
theorem solve1073 : AffineWireTree.Solves t1073 goal := N1073.conclusion
theorem solve1072 : AffineWireTree.Solves t1072 goal := N1072.conclusion
theorem solve1071 : AffineWireTree.Solves t1071 goal := N1071.conclusion
theorem solve1070 : AffineWireTree.Solves t1070 goal := AffineWireTree.combine t1070 l1070 goal solve1071 solve1072
theorem solve1069 : AffineWireTree.Solves t1069 goal := AffineWireTree.combine t1069 l1069 goal solve1070 solve1073
theorem solve1068 : AffineWireTree.Solves t1068 goal := AffineWireTree.combine t1068 l1068 goal solve1069 solve1074
theorem solve1067 : AffineWireTree.Solves t1067 goal := AffineWireTree.combine t1067 l1067 goal solve1068 solve1079
theorem solve1066 : AffineWireTree.Solves t1066 goal := N1066.conclusion
theorem solve1065 : AffineWireTree.Solves t1065 goal := N1065.conclusion
theorem solve1064 : AffineWireTree.Solves t1064 goal := AffineWireTree.combine t1064 l1064 goal solve1065 solve1066
theorem solve1063 : AffineWireTree.Solves t1063 goal := AffineWireTree.combine t1063 l1063 goal solve1064 solve1067
theorem solve1062 : AffineWireTree.Solves t1062 goal := N1062.conclusion
theorem solve1061 : AffineWireTree.Solves t1061 goal := N1061.conclusion
theorem solve1060 : AffineWireTree.Solves t1060 goal := AffineWireTree.combine t1060 l1060 goal solve1061 solve1062
theorem solve1059 : AffineWireTree.Solves t1059 goal := N1059.conclusion
theorem solve1058 : AffineWireTree.Solves t1058 goal := N1058.conclusion
theorem solve1057 : AffineWireTree.Solves t1057 goal := N1057.conclusion
theorem solve1056 : AffineWireTree.Solves t1056 goal := N1056.conclusion
theorem solve1055 : AffineWireTree.Solves t1055 goal := AffineWireTree.combine t1055 l1055 goal solve1056 solve1057
theorem solve1054 : AffineWireTree.Solves t1054 goal := N1054.conclusion
theorem solve1053 : AffineWireTree.Solves t1053 goal := N1053.conclusion
theorem solve1052 : AffineWireTree.Solves t1052 goal := AffineWireTree.combine t1052 l1052 goal solve1053 solve1054
theorem solve1051 : AffineWireTree.Solves t1051 goal := AffineWireTree.combine t1051 l1051 goal solve1052 solve1055
theorem solve1050 : AffineWireTree.Solves t1050 goal := AffineWireTree.combine t1050 l1050 goal solve1051 solve1058
theorem solve1049 : AffineWireTree.Solves t1049 goal := AffineWireTree.combine t1049 l1049 goal solve1050 solve1059
theorem solve1048 : AffineWireTree.Solves t1048 goal := AffineWireTree.combine t1048 l1048 goal solve1049 solve1060
theorem solve1047 : AffineWireTree.Solves t1047 goal := AffineWireTree.combine t1047 l1047 goal solve1048 solve1063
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
    have v483 : Valid t483 x := by
      refine push_valid 38 t185 ⟨negLinear l185, true⟩ x v185 ?_
      change 0 < evalLinear (negLinear l185) x
      rw [evalLinear_neg, e185]
      exact neg_pos.mpr (hneg 3406 (by decide))
    have e483 : evalLinear l483 x = signedMass w 4921 := eval_mask w 4921 l483 (by decide +kernel)
    have v1047 : Valid t1047 x := by
      refine push_valid 38 t483 ⟨negLinear l483, true⟩ x v483 ?_
      change 0 < evalLinear (negLinear l483) x
      rw [evalLinear_neg, e483]
      exact neg_pos.mpr (hneg 4921 (by decide))
    exact solve1047 x (fun j => hw.nonneg _) (weights_mass w hw) v1047
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H4 := W113Vega13.PhysicalCase.solution
