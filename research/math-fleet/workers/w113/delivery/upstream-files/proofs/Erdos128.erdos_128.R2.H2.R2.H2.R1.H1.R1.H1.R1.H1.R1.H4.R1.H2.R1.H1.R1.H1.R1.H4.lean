import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
def t3092 := AffineClosure.positive t3091 l3091
def l3092 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t3093 := AffineClosure.positive t3092 l3092
def l3093 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t3605 := AffineClosure.negative t3093 l3093
def l3605 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3627 := AffineClosure.negative t3605 l3605
def l3627 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3628 := AffineClosure.positive t3627 l3627
def l3628 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,-1,1,1]
def t3629 := AffineClosure.positive t3628 l3628
def l3629 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3630 := AffineClosure.positive t3629 l3629
def t3631 := AffineClosure.negative t3629 l3629
def l3631 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t3632 := AffineClosure.positive t3631 l3631
def t3633 := AffineClosure.negative t3631 l3631
def t3634 := AffineClosure.negative t3628 l3628
def l3634 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3635 := AffineClosure.positive t3634 l3634
def t3636 := AffineClosure.negative t3634 l3634
def l3636 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t3637 := AffineClosure.positive t3636 l3636
def l3637 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,1,-1,1]
def t3638 := AffineClosure.positive t3637 l3637
def l3638 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3639 := AffineClosure.positive t3638 l3638
def l3639 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t3640 := AffineClosure.positive t3639 l3639
def l3640 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3641 := AffineClosure.positive t3640 l3640
def l3641 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t3642 := AffineClosure.positive t3641 l3641
def l3642 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,1]
def t3643 := AffineClosure.positive t3642 l3642
def t3644 := AffineClosure.negative t3642 l3642
def l3644 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t3645 := AffineClosure.positive t3644 l3644
def l3645 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t3646 := AffineClosure.positive t3645 l3645
def t3647 := AffineClosure.negative t3645 l3645
def t3648 := AffineClosure.negative t3644 l3644
def t3649 := AffineClosure.negative t3641 l3641
def l3649 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t3650 := AffineClosure.positive t3649 l3649
def l3650 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t3651 := AffineClosure.positive t3650 l3650
def l3651 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t3652 := AffineClosure.positive t3651 l3651
def l3652 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t3653 := AffineClosure.positive t3652 l3652
def t3654 := AffineClosure.negative t3652 l3652
def l3654 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1]
def t3655 := AffineClosure.positive t3654 l3654
def t3656 := AffineClosure.negative t3654 l3654
def l3656 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3657 := AffineClosure.positive t3656 l3656
def l3657 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t3658 := AffineClosure.positive t3657 l3657
def t3659 := AffineClosure.negative t3657 l3657
def t3660 := AffineClosure.negative t3656 l3656
def t3661 := AffineClosure.negative t3651 l3651
def t3662 := AffineClosure.negative t3650 l3650
def t3663 := AffineClosure.negative t3649 l3649
def t3664 := AffineClosure.negative t3640 l3640
def l3664 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,1]
def t3665 := AffineClosure.positive t3664 l3664
def l3665 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,-1]
def t3666 := AffineClosure.positive t3665 l3665
def t3667 := AffineClosure.negative t3665 l3665
def l3667 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3668 := AffineClosure.positive t3667 l3667
def t3669 := AffineClosure.negative t3667 l3667
def t3670 := AffineClosure.negative t3664 l3664
def t3671 := AffineClosure.negative t3639 l3639
def l3671 : Linear 13 := ![1,1,1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3672 := AffineClosure.positive t3671 l3671
def l3672 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3673 := AffineClosure.positive t3672 l3672
def l3673 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3674 := AffineClosure.positive t3673 l3673
def t3675 := AffineClosure.negative t3673 l3673
def t3676 := AffineClosure.negative t3672 l3672
def l3676 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3677 := AffineClosure.positive t3676 l3676
def t3678 := AffineClosure.negative t3676 l3676
def t3679 := AffineClosure.negative t3671 l3671
def t3680 := AffineClosure.negative t3638 l3638
def l3680 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3681 := AffineClosure.positive t3680 l3680
def l3681 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3682 := AffineClosure.positive t3681 l3681
def t3683 := AffineClosure.negative t3681 l3681
def t3684 := AffineClosure.negative t3680 l3680
def l3684 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t3685 := AffineClosure.positive t3684 l3684
def l3685 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t3686 := AffineClosure.positive t3685 l3685
def l3686 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3687 := AffineClosure.positive t3686 l3686
def l3687 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t3688 := AffineClosure.positive t3687 l3687
def l3688 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t3689 := AffineClosure.positive t3688 l3688
def l3689 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3690 := AffineClosure.positive t3689 l3689
def l3690 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3691 := AffineClosure.positive t3690 l3690
def t3692 := AffineClosure.negative t3690 l3690
def t3693 := AffineClosure.negative t3689 l3689
def t3694 := AffineClosure.negative t3688 l3688
def l3694 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3695 := AffineClosure.positive t3694 l3694
def l3695 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3696 := AffineClosure.positive t3695 l3695
def t3697 := AffineClosure.negative t3695 l3695
def t3698 := AffineClosure.negative t3694 l3694
def t3699 := AffineClosure.negative t3687 l3687
def l3699 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3700 := AffineClosure.positive t3699 l3699
def t3701 := AffineClosure.negative t3699 l3699
def t3702 := AffineClosure.negative t3686 l3686
def t3703 := AffineClosure.negative t3685 l3685
def t3704 := AffineClosure.negative t3684 l3684
def l3704 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3705 := AffineClosure.positive t3704 l3704
def t3706 := AffineClosure.negative t3704 l3704
def t3707 := AffineClosure.negative t3637 l3637
def l3707 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3708 := AffineClosure.positive t3707 l3707
def t3709 := AffineClosure.negative t3707 l3707
def t3710 := AffineClosure.negative t3636 l3636
def l3710 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3711 := AffineClosure.positive t3710 l3710
def t3712 := AffineClosure.negative t3710 l3710
def l3712 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3713 := AffineClosure.positive t3712 l3712
def t3714 := AffineClosure.negative t3712 l3712
def l3714 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t3715 := AffineClosure.positive t3714 l3714
def l3715 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3716 := AffineClosure.positive t3715 l3715
def t3717 := AffineClosure.negative t3715 l3715
def l3717 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t3718 := AffineClosure.positive t3717 l3717
def l3718 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3719 := AffineClosure.positive t3718 l3718
def t3720 := AffineClosure.negative t3718 l3718
def t3721 := AffineClosure.negative t3717 l3717
def l3721 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3722 := AffineClosure.positive t3721 l3721
def t3723 := AffineClosure.negative t3721 l3721
def l3723 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t3724 := AffineClosure.positive t3723 l3723
def l3724 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t3725 := AffineClosure.positive t3724 l3724
def l3725 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3726 := AffineClosure.positive t3725 l3725
def t3727 := AffineClosure.negative t3725 l3725
def t3728 := AffineClosure.negative t3724 l3724
def t3729 := AffineClosure.negative t3723 l3723
def l3729 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3730 := AffineClosure.positive t3729 l3729
def l3730 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t3731 := AffineClosure.positive t3730 l3730
def t3732 := AffineClosure.negative t3730 l3730
def t3733 := AffineClosure.negative t3729 l3729
def t3734 := AffineClosure.negative t3714 l3714
def l3734 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t3735 := AffineClosure.positive t3734 l3734
def t3736 := AffineClosure.negative t3734 l3734
def l3736 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t3737 := AffineClosure.positive t3736 l3736
def t3738 := AffineClosure.negative t3736 l3736
def t3739 := AffineClosure.negative t3627 l3627
def l3739 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,-1,1]
def t3740 := AffineClosure.positive t3739 l3739
def l3740 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t3741 := AffineClosure.positive t3740 l3740
def t3742 := AffineClosure.negative t3740 l3740
def t3743 := AffineClosure.negative t3739 l3739
end W113Vega13.C00

namespace W113Vega13.C00.N3630
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3630
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3630.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x704c0c56ffaed72738,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x71ee252b94d39fdd00,0x1200100111100,[.raw 2 0x1fdf55f 19 0xf3405300a2b022102190218040d140f012c02]⟩,⟨2,0x264a7b92709bf66670,0x110101010021,[.raw 2 0x35dddfd 12 0x1350130012c022408012f02]⟩,⟨2,0x3622465f895ce59488,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,0x1d27732ad77248d784,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x363753a25669fd01d8,0x1001010101120,[.raw 2 0x1f7775f 12 0x12f0201350130012c022408]⟩,⟨2,0x59a5a8a7cb5fe09fe0,0x201001010011,[.raw 2 0x3f7ddf5 12 0x1350201340130012c020708]⟩,⟨2,0x753b0ed6f849b51f8c,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x9ca2090ff3b67f40c,0x1010110101120,[.raw 2 0x1dd775f 12 0x130012f012c022408013502]⟩,⟨2,0x2c8de2aa3789713a98,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3630.length) := [(0x18745916923563c1b20,3,13),(0x7e569a5a0a55e08174,10,24),(0x239d3bd77e419b1f408,12,13),(0xf87d2300a676a11ec,12,40),(0x446541806da1ac99a8,13,46),(0x68455b615a8f42ac80,13,50),(0x63e9e3972c0c21540,14,14),(0x2e97dce26b657ff7a0,14,44),(0xe3a214499fd23c4dc,15,52),(0x535d1e76514b39f95e,16,48),(0xc249719f967db7812c,16,51),(0x80a3f8c7efc268c27e,18,48),(0x31b43b7fecc01ad08,20,21),(0x80e91c6522db7e11cc,20,49),(0x6650c5e879ce38f000,21,24),(0x5bc924a642d718aa68,21,29),(0xb3b69bc57700534c90,21,34),(0x52a9062be8b1585008,21,47),(0xfa89fc0a5b17d5040,22,46),(0x28d2d161b9090baa90,22,49),(0x13a8818074e169e202c,22,51),(0xc579dd3c495ac0a10,23,36),(0x2bba111b25bf0f40a0,23,49),(0x7cd3abb9e9a3bf4710,24,29),(0x137062632e769a5d1a0,24,35),(0x11f4b4eeac355aef1b0,24,36),(0x2446254906f66bbdc,24,42),(0x2ceb347f4af65af1916,24,44),(0x14ce41180bf418c96cc,24,49),(0x1244ee99cdd8a50942c,24,52),(0x172d84de08b7b2c6e0,25,25),(0x13cdcc59399db448f8,25,32),(0x1f0951d9c10f3875b0,25,36),(0xd49fabadcae6fe8100,25,45),(0x5b6eac582961a08fee,25,48),(0x93bda0cb66145482b4,25,52),(0x13abdf4990724d3a312,26,48),(0x9c20e7bf83a50eda34,26,49),(0x2294a2b61f07e17feb4,26,52),(0x10ab1c7c789ea0e1fa8,27,36),(0x212a44e2185563cf10,29,29),(0x35d8d23939179ee880,29,32),(0x405c752392bbd4bac4,29,49),(0xe527811b8b43e4ac00,29,53),(0x13cb4eabff0d57e8520,31,36),(0x64ca449b78cc44ef4,31,51),(0x19902e3a74c347d7e8,32,32),(0x13953b0068189e60ec0,32,34),(0x50c70fa4119c9de3a0,32,35),(0x2d77cee04356ac06618,32,36),(0x20e999d99a7f6a5d8,32,39),(0x90773cbf7e1a6824cc,32,52),(0x5fdf738df46a204140,33,36),(0x21b3d367655f0b9c0b0,35,45),(0x1e30efc88026f064de0,35,47),(0x370179b254a0f26ed74,35,50),(0xdc59c525ec28769b08,35,53),(0x33beca73103000ad8c,36,38),(0xbffdc56fdfc03ad20,36,41),(0x53113d386e950bff8,36,42),(0x204f080b872bde3a66,39,45),(0x121de3567b62553f9b,39,48),(0x12fa7a6d340b071dd8,39,50),(0x16fae93bbd1a5f02fe,40,46),(0xf9d5548b117ada88d,40,48),(0x15a511348a8ae4a5b8,40,49),(0x9468a0b4fafacbdf6,40,50),(0xb85aac8bb8b87be42,40,53),(0x2c9450fca04fe779f,41,48),(0x6e3682df028a0a1fe,41,49),(0x6d87f8cff0ee67458,41,50),(0x5d6ed384af6680cb0,41,53),(0x374483a1d2beed6282,43,52),(0x470745236aade1671a,44,45),(0xe6c85b86541f5ebf64,44,46),(0x516cb4ac5d2840ab1c8,44,51),(0x38bd50f7eaa7f6e3068,44,53),(0x1afad074b1afd53a82c,45,45),(0x9dc3c2db1ee62fbb0b,48,48),(0x10d24bf415c7978ed9a,48,52),(0x4fddd380ba49171602,51,52),(0x1664bff7a49bf573cd6,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3630 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3630

namespace W113Vega13.C00.N3632
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3632
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3632.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x591d4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2eb40,0x1200100111100,[.raw 2 0x1fdf55f 19 0xf3405300a2b022102190218040d140f012c02]⟩,⟨2,0x51d4c,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,50352,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,11688,0x1010110201100,[.raw 2 0x1dd7f5f 21 0x1350205340531052d052b0a23041d0419020e0a11]⟩,⟨2,46472,0x1200100101100,[.raw 2 0x1fdf75f 21 0x134020a330a31052f0220021e061d0218080d1911]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3632.length) := [(18056,0,0),(35421,0,1),(35596,0,2),(34629,0,3),(34500,0,4),(34903,0,5),(34262,0,6),(35249,0,7),(34746,0,8),(35350,0,9),(35358,0,10),(35094,0,11),(35189,0,12),(18157,1,1),(35545,1,2),(34352,1,3),(34595,1,4),(35740,1,5),(34769,1,6),(34932,1,7),(34741,1,8),(35345,1,9),(34689,1,10),(34613,1,11),(34752,1,12),(17885,2,2),(34785,2,3),(34974,2,4),(35596,2,5),(34408,2,6),(34660,2,7),(35346,2,8),(34583,2,9),(35529,2,10),(34609,2,11),(34496,2,12),(0x10b0d4,2,29),(0x5b4527,2,52),(0x1f535a,2,53),(18221,3,3),(36293,3,4),(34301,3,5),(35097,3,6),(34687,3,7),(35278,3,8),(34749,3,9),(35566,3,10),(35868,3,11),(36007,3,12),(18111,4,4),(34636,4,5),(35178,4,6),(34648,4,7),(35528,4,8),(34439,4,9),(35677,4,10),(35511,4,11),(35546,4,12),(18134,5,5),(35395,5,6),(35196,5,7),(35741,5,8),(34460,5,9),(35114,5,10),(33926,5,11),(33606,5,12),(18087,6,6),(35253,6,7),(35074,6,8),(35622,6,9),(34352,6,10),(35298,6,11),(35283,6,12),(17507,7,7),(34401,7,8),(36370,7,9),(34280,7,10),(35740,7,11),(35878,7,12),(17900,8,8),(34407,8,9),(35513,8,10),(34887,8,11),(34625,8,12),(18031,9,9),(34457,9,10),(35265,9,11),(35476,9,12),(17945,10,10),(35258,10,11),(35156,10,12),(17853,11,11),(35880,11,12),(18111,12,12),(0xbe090,12,46),(610,13,33),(0x1a9b1,13,36),(0x1ea13,13,45),(0x2123c,13,46),(0x4f8a4,13,48),(35001,14,36),(0x2209c,14,45),(8877,16,45),(0x33c07,20,45),(84317,20,46),(64079,20,51),(0x441f3,20,54),(0x350f2,22,24),(63613,24,25),(0x49c27,24,29),(0x1b7f0,24,35),(0x17d28b,24,44),(0xf5842,24,49),(51801,24,50),(0xbc84e,24,52),(0xe0ee4,24,53),(0x88577,25,43),(33271,25,45),(635,25,46),(62448,25,48),(11265,25,49),(13826,27,29),(23364,29,30),(19616,29,31),(0x3d5da,29,32),(0x3418a,29,33),(21549,29,38),(0x18d4b,29,43),(0xa187d,29,45),(0xf757c,29,49),(9397,29,51),(0x37abd,29,54),(0x22d370,32,36),(0x499f0,32,47),(0x4fe05,32,49),(0x46351,32,52),(40443,35,43),(0x3552f8,35,45),(0x33ac97,35,48),(0x1b5f2f,35,49),(0x18327c,36,46),(18469,38,49),(43131,39,45),(0xe4044,43,47),(0x147546,43,48),(8051,43,49),(0x1f625,43,50),(0x1060a8,43,52),(3368,44,45),(0x1f827c,44,46),(0x109ff3,44,51),(0x33275,45,45),(0x617e3,45,47),(0x222ee0,45,51),(0xc5072,46,49),(0xcb0fe,46,50),(0xb0142,46,52),(0x12d088,46,53),(0xc46bf,47,48),(0xd758d,47,51),(0xce63a,48,49),(0x68645,48,50),(93489,48,52),(0xd8c04,49,49),(0x1f285b,49,51),(0x1d8ad5,49,52),(0x3aa73,51,52),(0xd083c,52,54),(0x16cf3d,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16586,![3,-1,2,-2,-4,1,0,0,3,2,0,-3,-2]),(362,![4,40,15,-4,4,12,-18,-20,-12,0,-7,-8,0]),(13025,![1,2,2,-4,-3,4,0,-1,1,-1,0,-3,-4]),(829,![7,17,18,-36,-25,40,-3,-5,11,-8,-3,-30,-40]),(2457,![40,2,18,-5,-11,-17,-39,1,-9,-1,21,4,6]),(285,![2,-1,-3,5,-4,-23,13,40,10,-17,13,-14,-17]),(184,![11,14,-15,-24,-30,-8,13,31,-29,40,-31,5,12])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3632 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3632

namespace W113Vega13.C00.N3633
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3633
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3633.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3a5bd937812ebc1a,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d0223360f341430052b1424041d081a16190418020d3715]⟩,⟨2,0x149a9ede3b98bf0e,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x25897c9bfc63e20a,0x1200100111100,[.raw 2 0x1fdf55f 19 0xf3405300a2b022102190218040d140f012c02]⟩,⟨2,0x471733dec880e4ac,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x27ec7df286fcb344,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,0x27d455fb68618b6c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0xb6e559d92304108,0x1001010110021,[.raw 2 0x1f775fd 25 0x23360f341430052b1424041d081a16190418020d3715012d02]⟩,⟨2,0xfe11b51ac9faf6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3633.length) := [(0x2f9452ff802986244,2,52),(0x3029f3efd7b0a4298,2,54),(0x931ae094935896c8,12,13),(0xb2ac9cd47d11ee70,12,14),(0x2410970a04bb3e3f6,12,46),(0xbb8d3b1bf00bfdc,13,26),(0x1567b853bb465ba6,13,46),(0x136ef015e6847c7c,13,47),(0x2c4615488f62ff5c,13,48),(0x4dc2cfa5d12d4a22,13,50),(0x215f564b790cf670,14,25),(0xabf2097abcafff8,14,33),(0x23f59d03e96f7de2,14,47),(0x107674819e6516cf8,14,54),(0x2bfc4ef919235396,15,45),(0x10f98247343976f2,16,48),(0x1429dac35349519a,17,48),(0x18ee52a091aaa7e0,17,52),(0x2fce41bb694644de,18,48),(0x29bcdb3350f0f4c,19,29),(0x2d4816c85e38740a,19,48),(0x3fafb80182f9440,20,45),(0x5963a3e674f1023c,21,24),(0x101dab3dadb5359c,21,32),(0x2ecff2c5387a85d4,21,36),(0x6299ad8769020572,21,51),(0x7740dbab50bf434,21,53),(0x7cc81f8475dbd57c,23,46),(0x1693184f1dec81f4,24,28),(0xd21aead06a3ddac,24,31),(0xae2a8f2aed464f30,24,36),(0x52bfcc1bd51a732,24,42),(0x1ec73cfc4b7e32bc,24,45),(0x7ac87a8339702c34,24,49),(0x6857be2f8f9e6c9e,24,52),(0xb353aae927040de,24,53),(0x91d9de4196597988,24,54),(0x3984a7dc882ddf8c,25,29),(0x1087a9ed6c13f5ccc,25,35),(0x73d0f1f823ebed6,25,43),(0x145192dcbe2001f0,26,29),(0x317cfcc7e8fe28be,26,48),(0x7f7f4f780d9d2f0,27,36),(0x18af7bd69c189046,27,45),(0x1a1dc3a12bd13cc,27,51),(0x98d1567a6e4082c,28,29),(0x72f3258a13c3a90,29,29),(0xa4a9df13dfff188,29,30),(0x5b0b59fc11e26454,29,32),(0x1019a3f616f4e50,29,33),(0xd75a4644470b70,29,38),(0xbbedf77cfef46,29,39),(0x8939b42690dd70,29,41),(0x7be414879a6fb80a,31,45),(0x133fa67a57b6647a4,32,36),(0x23062e7d9f08caa4,32,47),(0x984182f248980962,32,48),(0x26173edb09ff124c,32,49),(0x38313b5e55963f90,32,52),(0x4944872f34358e96,32,54),(0x328f3bd3e0bac078,33,45),(0x3f9754a54b5436cc,33,52),(0x9ca08eba3aba8c70,33,54),(0x2cc137555a9d3aa26,35,43),(0x5b87f16c1472ecbe,35,47),(0xbe8a4ca9d5002e62,35,48),(0xf7d83b5dbb24d842,36,51),(0x9cbf748ccdbc1a8,38,45),(0x3fa0189f736fa80,38,49),(0x8921ea745129535,39,45),(0x4974c039a4eeb81,40,46),(0x80550ed0bd99be8,40,50),(0xf00e8d53b55f56,42,49),(0x288cb126d6bb4212,43,43),(0x10166322a265d1868,43,47),(0x69a5b9f64ca9fae5,46,46),(0xd72b9223f714144f,46,54),(0x1b631a6b20face166,47,48),(0xa19dde26bb705201,48,48),(0x71ab0aa5a126b8d0,49,53),(0x11c312e2e544ded84,49,54),(0x4635df09e7dba569,50,50),(0x6586e7b1161283e2,50,52),(0xf7280b1fc86d221c,51,53)]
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
theorem conclusion : AffineWireTree.Solves t3633 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3633

namespace W113Vega13.C00.N3635
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3635
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3635.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1c510,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3b1d3,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x19143,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,92017,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x287d6,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x334a7,0x110101012001,[.raw 2 0x35dddfd 8 0x135020004012f02]⟩,⟨2,71211,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020135020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3635.length) := [(3605,0,0),(5110,0,1),(5230,0,2),(5450,0,3),(6220,0,4),(6010,0,5),(5926,0,6),(6555,0,7),(5912,0,8),(5877,0,9),(5283,0,10),(5926,0,11),(5399,0,12),(0xb64b3,0,43),(0x52bf7c,0,53),(2663,1,1),(5793,1,2),(6001,1,3),(5452,1,4),(6105,1,5),(6798,1,6),(5310,1,7),(6483,1,8),(6488,1,9),(6245,1,10),(4906,1,11),(5495,1,12),(2555,2,2),(6416,2,3),(6683,2,4),(6906,2,5),(5354,2,6),(5589,2,7),(5792,2,8),(5810,2,9),(5184,2,10),(5370,2,11),(6644,2,12),(0x2e2525,2,34),(0x15dfe3,2,44),(0x721b1,2,53),(3152,3,3),(5525,3,4),(6071,3,5),(5239,3,6),(6145,3,7),(5642,3,8),(5674,3,9),(6038,3,10),(5572,3,11),(6245,3,12),(0x4fb38,3,53),(2450,4,4),(5335,4,5),(6481,4,6),(5960,4,7),(6148,4,8),(6140,4,9),(6523,4,10),(5832,4,11),(5120,4,12),(3266,5,5),(4530,5,6),(6290,5,7),(5076,5,8),(5087,5,9),(6253,5,10),(6073,5,11),(6618,5,12),(3399,6,6),(5094,6,7),(6010,6,8),(6014,6,9),(5892,6,10),(7141,6,11),(5418,6,12),(0x1f5205,6,36),(44635,6,53),(3659,7,7),(5727,7,8),(5737,7,9),(5167,7,10),(5175,7,11),(5619,7,12),(2914,8,8),(5811,8,9),(5847,8,10),(6611,8,11),(5613,8,12),(2905,9,9),(5848,9,10),(6600,9,11),(5613,9,12),(2813,10,10),(5825,10,11),(6880,10,12),(2721,11,11),(5011,11,12),(0x8c23c,11,46),(3224,12,12),(0x341c9,12,18),(0x1bb25,12,29),(0xea98c,12,45),(0x185303,12,46),(37149,12,50),(0x94e3c,12,53),(0x3095f,13,47),(48891,14,29),(0x62b04,14,47),(0x30b99,15,36),(0x24e6b,16,47),(0x36b20,18,25),(43659,18,29),(79957,18,43),(0x641cc,18,48),(46738,19,36),(0xbb23d,21,36),(0x71dc3,24,34),(0x1965f,24,35),(0x7b3ff,24,44),(40930,24,45),(69425,24,47),(18478,25,29),(0x1ff1f,25,45),(0x72211,26,34),(0x487fb,27,36),(0xa33bf,29,35),(51391,29,36),(0x67176,29,44),(0x92cd5,29,47),(89655,29,51),(62547,30,36),(13767,33,53),(0x1d7877,34,43),(0x35ef1,34,46),(47496,34,47),(0x87915,34,48),(0x820e9,34,49),(0x42f83e,34,50),(0x10465f,35,46),(0x3ffeda,36,43),(0x13d339,36,46),(0x117aee,36,48),(0x67e7f,36,51),(0x3b0b5b,36,52),(6117,39,48),(1229,41,45),(51200,42,45),(9628,42,46),(6629,42,48),(58837,43,43),(0xf6a61,43,45),(0xa0309,43,47),(65959,43,49),(0x1b2f0c,44,46),(0x9f07f,44,51),(0xafefa,44,52),(0x103d2c,45,53),(0x5cbbc,46,53),(0xf779f,47,47),(0x15175a,47,48),(0x2e73b,47,51),(0x215ea9,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(254,![4,-40,12,-4,-28,25,21,-7,14,14,16,-31,-19]),(52358,![4,-1,-1,2,1,1,0,-3,-1,-1,0,0,3]),(86,![20,-27,21,22,-7,-25,-26,40,-17,-17,24,5,-11]),(20696,![3,-4,0,-2,-1,4,2,-3,0,0,1,-1,1]),(13,![25,-38,-4,-17,-8,40,18,-28,2,2,10,-5,7]),(880,![19,-18,-20,19,31,-15,-9,-1,0,0,-17,4,40]),(187,![40,-17,-8,-11,4,-6,-6,37,-1,-1,-19,5,-39]),(1814,![1,-9,20,16,-15,29,-40,27,-16,-16,5,-22,16]),(0x26bc7,![4,-3,1,-1,0,1,0,-1,0,0,0,1,0]),(1022,![9,14,40,-6,-30,-20,-16,21,-12,-12,24,13,-18]),(353,![39,18,-40,-26,6,-36,20,30,-6,-6,16,-11,21]),(473,![8,-6,-16,-1,13,12,-15,16,-8,-8,-2,-10,-40])]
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
theorem conclusion : AffineWireTree.Solves t3635 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3635

namespace W113Vega13.C00.N3643
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3643
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3643.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xa5fe3bde87213a32756ce,0x1100100111200,[.raw 2 0x17df57f 10 0x12b020c040139020604]⟩,⟨2,0x339b4157296ee4b6e984ee,0x100100121100,[.raw 2 0x37df75f 21 0x12b020a3c053705340a24021f02190218040d1411]⟩,⟨2,0x11a09575099afe7250ea3e,0x1100100121100,[.raw 2 0x17df75f 8 0x12b020c04013402]⟩,⟨2,0x73437ced326bb4e8f162e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x90a1b4f3df85c9669e8ae,0x1110010000211,[.raw 2 0x15f7ff5 12 0x13b0201390132012b020608]⟩,⟨2,0x1280469ca1a21574bc74be,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201380132012b06]⟩,⟨2,0x28a295e7af9b619b6d73a,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020f3c053b14361931052f052b0a220413060d2313]⟩,⟨2,0x384ff1d1baa94d4a4348cc,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x2c850cadc56799f57b8f00,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7ed2c48826254c4f93106,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13b020132012c012b06]⟩,⟨2,0x421f6e9f06c564a5d206de,0x1001010101120,[.raw 2 0x1f7775f 12 0x12f02013c012c012b022408]⟩,⟨2,0xef1e20d4225d73f304ab8,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,0xf30856b64421e7cd40be,0x1011011020011,[.raw 2 0x1d75ff5 21 0xa3c053705340a24021f02190218040d1411012b02]⟩,⟨2,0x292447dae3791e9e24e62c,0x110010002111,[.raw 2 0x35f7fd5 10 0x13b0131012d06013202]⟩,⟨2,0xc8b52f16e346be422186e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x272656dc8d8a860517a520,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13b02013202]⟩,⟨2,0x154b3f8b9450146aa68ed2,0x110101010021,[.raw 2 0x35dddfd 12 0x13c012c012b022408012f02]⟩,⟨2,0x1dcf51d608bbd0123e6e2,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13202013b02]⟩,⟨2,0x1b9639c8cc667cb50f4016,0x201101111000,[.raw 2 0x3f5d57f 10 0x132012c012b06013b02]⟩,⟨2,0x585c0af4e238d442ce0ad0,0x1020110101100,[.raw 2 0x1fd775f 12 0x137022404013c012c012b06]⟩,⟨2,0xbee0247ea55e97f03664,0x102101111000,[.raw 2 0x37dd57f 10 0x132012c012b06013802]⟩,⟨2,0x110e6df24871bfefaed2c,0x1100101111200,[.raw 2 0x17dd57f 10 0x12b020c020606013902]⟩,⟨2,0x303dd39d826282f0a822b6,0x1001010110021,[.raw 2 0x1f775fd 23 0xf3c053b14361931052f052b0a220413060d2313012d02]⟩,⟨2,0x15153e34d31dd24ab8d182,0x121001010011,[.raw 2 0x377ddf5 12 0x13c012c012b060137022404]⟩,⟨2,0x67a20ba3e9552827502f2,0x1011211000011,[.raw 2 0x1d75ff5 12 0x1380132012c022408012b02]⟩,⟨2,0x16b4d680c8527628321394,0x1011011200011,[.raw 2 0x1d75ff5 27 0x143c0f370f360a320531232c32241e230216041504122817012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3643.length) := [(0x1828186dbf8700a2227bee,0,40),(0x1f76893fa70fd034dac51c,13,18),(0xae57637207ec465cd0b714,13,57),(0xb93c8171b6129c150b2710,13,60),(0x2a5d04c65cc041117b7e3a,14,44),(0x2bef08593af9d03f8331f8,15,36),(0x14438c197b568c8e873b49a,16,51),(0x7f741e1c335821826392d4,17,34),(0x49b16ba9098e083e912e9c,18,24),(0x1f974e19d83c3b476092c,18,38),(0x95f8607b9e0333d1c2ea,18,55),(0x3133a6b415df208c1c1c84,18,59),(0xa5909d91105c6f740db140,20,36),(0x4b7ad3c56e813c0d218a34,20,49),(0x8374324845010087abec18,21,36),(0x861cc0dd454ae8b09cf9ae,21,49),(0xb871285832faf1d33eeab6,21,54),(0xdbd8b5628598cd1a673b44,22,35),(0x7871bd5f2e678261290484,22,36),(0x780276483944306c57fdc,22,45),(0x7de2ff87f5160dc863328c,22,49),(0x95fa8bb99ed6fe9520cbb6,22,54),(0x6bfbb49ff1a33e5bb1fa0e,22,55),(0x23ece9d4621046a159a118,22,58),(0x43e83bd2c794a0e629d92,23,54),(0x15dbb7a56f0ef53cab72de,23,55),(0x2123eab30ef23b02cf7bebc,24,34),(0x12b6ded0fdae0b923c1ba68,24,35),(0x5ebc8a3db1eb68fb463068,25,60),(0x6cdd3f42276c80a457d76,27,45),(0x46ea93f58f6b3d7087984,28,49),(0x42dbe50f6efbe831117858,29,29),(0x3ff69b59bb356f3f6bd6ca,29,43),(0xb727865809cd9ca1c8eca4,29,51),(0x69a58f560bd3067a849d66,29,57),(0x421ecefa5d4ffe80770082,30,45),(0x5c2a6eff7086683d0748ce,30,57),(0x8922c6da1bbee9e35b0884,31,60),(0x285bf5040870c7474cd8e4,32,48),(0x370aab8fd074d969b6f012,32,49),(0x2bec53546d730f133d3a0c,32,55),(0x5031fd918269d4daf5dbd6,33,45),(0x1189419ab472644d9aa16a,33,49),(0x2f091c9498a9933d7acf4,35,38),(0x282b9a6ace1d80cc83b3a,35,39),(0x833a8645ddee9cf16db26,35,40),(0xf28efd1fa8f409014d106,36,38),(0x3a12d20c7b6ff7053545c8,36,40),(0x290c51d238ae4fd66f2ff7,39,50),(0x1392ab518ceba1ca360516,39,51),(0xd14c7341f4ccd608c2aeb,39,55),(0x660c21cd5b57561a35fbb,39,60),(0x1877a73fe8b60d87429d2b,40,49),(0x738b8ff5904fc450a90e5,40,51),(0x32ce4a04e83e630f2991d,40,55),(0x9f5ac0b8329419fc7cdcb,40,57),(0x18a731646ef1b7b38bce19,40,60),(0xa24ddc3e71e1cdb3492d3,41,49),(0x15424c417d6b1dbbb76055,42,45),(0xc5d94afcef8c3ab84251,42,50),(0x3700e778d255c4ad2325a8,43,43),(0x127aeac99bf54d5da1699f,43,48),(0x117a30db414823e6dab56d9,44,57),(0xa68a54786e5b5aa2fc633,48,49),(0x122170884d19b12aa0a232d,48,54),(0x1f8a56dead8fabfa307ac27,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3643 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3643

namespace W113Vega13.C00.N3646
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3646
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3646.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x7fe0bfc,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13b020132012c012b06]⟩,⟨2,0x2e09aa,0x1110010000211,[.raw 2 0x15f7ff5 12 0x13b02013901330232012b08]⟩,⟨2,0xaf45983,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13b02013202]⟩,⟨2,0xafc3f4b,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩,⟨2,0x3e1bb02,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201380133013206]⟩,⟨2,0x83bc6ce,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x46b3ee1,0x110010002111,[.raw 2 0x35f7fd5 10 0x13b0131012d06013202]⟩,⟨2,0x533559,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0xca22581,0x1000210100110,[.raw 2 0x1ff77d7 10 0x136020132012e012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3646.length) := [(0x7afa9,0,0),(0xf6426,0,1),(0xf675c,0,2),(0xf65ae,0,3),(0xf5de0,0,4),(0xf662d,0,5),(0xf65a8,0,6),(0xf6749,0,7),(0xf677a,0,8),(0xf65bb,0,9),(0xf5e74,0,10),(0xf5d44,0,11),(0xf6617,0,12),(0x7b325,1,1),(0xf6276,1,2),(0xf66fa,1,3),(0xf65c2,1,4),(0xf62b5,1,5),(0xf6406,1,6),(0xf64af,1,7),(0xf6342,1,8),(0xf63e9,1,9),(0xf61c8,1,10),(0xf653a,1,11),(0xf6525,1,12),(0x7b0c4,2,2),(0xf6304,2,3),(0xf6961,2,4),(0xf62f6,2,5),(0xf6284,2,6),(0xf6004,2,7),(0xf60f7,2,8),(0xf636d,2,9),(0xf6815,2,10),(0xf6a8b,2,11),(0xf6214,2,12),(0x7b235,3,3),(0xf62a9,3,4),(0xf61ea,3,5),(0xf6412,3,6),(0xf66f6,3,7),(0xf64e7,3,8),(0xf62bf,3,9),(0xf6495,3,10),(0xf6173,3,11),(0xf64ac,3,12),(0x7af86,4,4),(0xf660a,4,5),(0xf6419,4,6),(0xf65ee,4,7),(0xf6595,4,8),(0xf6629,4,9),(0xf5d86,4,10),(0xf60c0,4,11),(0xf6644,4,12),(0x7b1cc,5,5),(0xf636d,5,6),(0xf624a,5,7),(0xf62b4,5,8),(0xf6344,5,9),(0xf679c,5,10),(0xf6654,5,11),(0xf6270,5,12),(0x7b261,6,6),(0xf651d,6,7),(0xf647f,6,8),(0xf62c2,6,9),(0xf6638,6,10),(0xf61b8,6,11),(0xf6345,6,12),(0x7b284,7,7),(0xf6439,7,8),(0xf624d,7,9),(0xf6622,7,10),(0xf633e,7,11),(0xf6394,7,12),(0x7b202,8,8),(0xf6271,8,9),(0xf67a0,8,10),(0xf63a2,8,11),(0xf62f1,8,12),(0x7b1c9,9,9),(0xf65bd,9,10),(0xf6765,9,11),(0xf637b,9,12),(0x7afdd,10,10),(0xf5c98,10,11),(0xf64f0,10,12),(0x7b360,11,11),(0xf66f6,11,12),(0x7b20f,12,12),(0x5be55a1,13,36),(0xaff6632,13,54),(0x1290c2f7,13,61),(0xe6e53b,14,45),(0x102260ab,24,34),(0x86e3141,24,35),(0x2035e521,24,54),(0x102e19b0,24,61),(0x23c5faeb,25,61),(0x270ff11,29,32),(0x1ce0ef05,29,35),(0x2ae2a753,29,36),(0x1b09ca67,29,43),(0x12be62a7,29,45),(0x117c3829,29,49),(0x5cfd41e5,29,57),(0x7590b5d,29,59),(0x34770484,29,62),(0x975c316,32,36),(0x6291bd5,32,45),(0x1090a108,33,61),(0x5ccd480,34,45),(0x14e49b4c,34,46),(0x1baf4194,34,49),(0x4409d8,34,52),(0x17571f012,35,36),(0x7a2d397,35,48),(0x228854a7,35,49),(0x7cc55552,35,50),(0x9cf505c3,35,55),(0x3db8f203,35,60),(0x13c238f5e,36,36),(0x28dca57,36,40),(0xd57903da,36,44),(0x7d022eb2,36,49),(0xf88a817c,36,50),(0x6528c66e,36,61),(0x2f82c9a,37,45),(0xbda84a,38,57),(0x1fa25ed,39,45),(0xfb7abb,39,57),(0x611a942,40,57),(0xc38e04,42,45),(0x10f982e7,43,44),(0x762922e0,43,45),(0x7bbd708,43,50),(0xffb6878,43,54),(0x10dff597,43,55),(0x2a44ccc,43,57),(0x1819834a,44,45),(0x106bd9c9,44,49),(0x2da0f903,44,57),(0x3e4f5656,45,55),(0x1beac1f2,45,57),(0x5c849372,45,59),(0x15db4e8e,45,60),(0xed773a6,46,60),(0x2e900dec,48,50),(0x44d161de,48,60),(0x18f87cce,49,54),(0x2e27e4d3,49,55),(0x1280af42,49,59),(0x131f5753,49,60),(0x558824b,49,61),(0x4285a56b,50,57),(0x4ce42e4b,50,62),(0xa9f75707,54,59),(0x31fc5d2c,54,62),(0xfe1d742,55,57),(0x34b7ffbe,55,62),(0x951402af,57,60),(0xa4d5fbf1,57,61),(0x107165bf,59,59),(0x7b7526da,59,61),(0x84035706,60,62),(0x6c3d3e4e,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x8598e,![6,-40,10,-10,-17,13,-1,-11,9,3,22,-4,-8]),(0x58ce3,![15,2,-21,20,-8,-6,17,21,15,-11,13,-40,-4]),(0xf52e4,![38,-2,-34,2,39,-16,-3,-15,-16,-14,40,29,-15]),(0x2686e,![19,35,-5,39,-12,-31,-22,24,4,4,-38,32,40]),(0x265c05,![21,-30,2,3,14,-5,-15,-15,-10,-10,18,40,2]),(0xe3347,![12,26,13,-40,-9,-15,-18,12,-8,-8,19,1,1])]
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
theorem conclusion : AffineWireTree.Solves t3646 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3646

namespace W113Vega13.C00.N3647
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3647
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3647.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xebd5648765cfbae63eed2,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x6777c0acc449abccc5fb8,0x112010000111,[.raw 2 0x35f7fd5 25 0x233e19391e2b0220021d041b041a0216020f0e0e4615013202]⟩,⟨2,0x721b310013a7c7234d5fa,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13b02013202]⟩,⟨2,0xb0df481eff3187820eb78,0x1110010000211,[.raw 2 0x15f7ff5 12 0x13b02013901330232012b08]⟩,⟨2,0x160d88cb62e0a946e01838,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x44693fdc1a0e0d19f18bc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2fd3ad4f6c5ad69249a2e,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩,⟨2,0xdc8a73880d51de9a363dc,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201380133013206]⟩,⟨2,0xbf241d7faa628001d45fe,0x1100100111200,[.raw 2 0x17df57f 12 0x12b020c0401390133013206]⟩,⟨2,0x1ec0dbf9facda31e814a74,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020a3e053605310530052b021d021a0619140c1413]⟩,⟨2,0x37e5c0ca34bef1b5465ac,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,0xaa399affdc90a823e6f92,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x464d44b49deb00a99d3c,0x100200111100,[.raw 2 0x37ff55f 12 0x12b0201380132012c022408]⟩,⟨2,0x35b1130bde0cb6d4df1f4,0x12010000111,[.raw 2 0x3df7fd5 29 0x13902143e0f3c05363c32142d192b052514230a1206110e0d1e0c5019]⟩,⟨2,0x569099813768121804b2e,0x11011000211,[.raw 2 0x3d75ff5 12 0x1390133013206012b020c04]⟩,⟨2,0x6f13a719556a65409fa00,0x1002101111000,[.raw 2 0x1fdd57f 25 0x13202233e19391e2b0220021d041b041a0216020f0e0e4615]⟩,⟨2,0x9f73452992519b4bad2a,0x1001201111000,[.raw 2 0x1f7d57f 22 0x132023c3e55361e33552e01290a240a1f0c1b019111]⟩,⟨2,0x1420667b3d47ad4d6dcee,0x1011010200011,[.raw 2 0x1d77ff5 18 0x13e01380132022402230a01330132012b06]⟩,⟨2,0x92c898c7c870689781d66,0x1011011020011,[.raw 2 0x1d75ff5 8 0x134020c04012b02]⟩,⟨2,0xabdaa8ce8c81613658ee,0x102101111000,[.raw 2 0x37dd57f 10 0x132012c012b06013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3647.length) := [(0x8215eb159d2b758118134,13,18),(0x86ce39ebd0e732399fb02,13,59),(0x18aa93173d2677c4dcd7e8,14,59),(0x608c143bb18c4fcb065df2,14,62),(0xfd3f465224146cee1e438,15,48),(0x1428fe1eb824de59b93e8c,16,33),(0x22ebd50cd66bff413978e4,16,46),(0x6085fb2f5f93c3e82f674,16,48),(0x2db9fa6326ae08b576ab6a,17,43),(0x13d121181f71b985322e48,17,50),(0x3133fbd4c34ce28a77986,18,45),(0x160227e9f2083e649b69e8,18,50),(0x67407f0b184666602667c,18,58),(0xe36cb37715be2a99bcf6c,19,45),(0x25219b317dc63d5dc89bfe,20,51),(0x9a6eb189f6f0124491924,20,57),(0x1cbffb5dcfb98b3ed6594c,21,36),(0x1f48b442b2d13679caf3a4,21,54),(0x286286562c1f87dbcef0c,21,61),(0x3222d82bceff8b8172ebe,21,62),(0x1103a4e94fdb12e750377e,22,49),(0x3694fe6e1fa213050f4918,23,45),(0x1903d7f34feae5ec4cadf2,24,47),(0x7c2dcdd2a04d46bba9fda,24,53),(0x838f6853b06b263ac774,25,25),(0xaf554476e35ab921a5d30,25,29),(0x38505661a6ce9551b0d1a,25,41),(0xb713010058568e1bdedb8,25,52),(0x1639fa51437003da0ad3c2,25,61),(0x4d3ba890050e2b75fb93e6,26,48),(0x1299fba37e7f0beedf9894,26,59),(0xfcdea7f9ac0de2683585e,26,61),(0x48db51aa82b554563fc8cc,26,62),(0x105f9fd75108b078b4bf4a,28,49),(0x10679863eb59040701e0fc,29,32),(0x149afb13d21531aa66add4,29,33),(0x3c491b09c84848b2ae85c0,30,36),(0x2190d39294389dbd7496e6,30,48),(0x3ffd7e0b3d3cc8d6432c7e,30,57),(0x234026036c22cb3907b78,31,36),(0x20c3734202ff797f5e31e0,31,45),(0x41bb004df6e7b7d403868,32,32),(0x1353af247e18c0687d018,32,41),(0xc93c6001ddc02281ccfa2,32,54),(0x2c5716500bd2bab0ad3620,32,61),(0x334e1b7b53ca9cdcde2268,33,45),(0x5619060f9066c23a72d670,33,62),(0x15ea9612ae0be7514512c,35,38),(0x210cc14c0d659a8e35ce8,35,41),(0x77bdbce86c8974095bd12,36,38),(0x173eff4543e84a7d2237cc,36,40),(0x252fed1e503431509928,36,42),(0x42bd54c1b4860be8dbd1a,38,45),(0xe11a1213c4074dec5213,38,54),(0xa320ffd5bc65bde6bed0b,38,62),(0x5282b596a670f54dfe068,39,45),(0x7ae484a086faf32e76218,39,50),(0x2113ec079b851a0d73711,39,57),(0x89444cc75b1330c0191,40,40),(0x648c21cb5f549f0cd447b,40,46),(0x2686b06b735a7258faaff,40,49),(0x977ba4977f6ec012aa488,40,50),(0x1eb7e2b64260b00b9eb33,40,51),(0x1465b2eba3e43ed5f516d,40,52),(0xa2f6ae97c724c84bb350e,40,57),(0x33e505b87ee4fcac43a7f,41,45),(0x3575d100c9e4acb58e8ac,41,49),(0x27941d23aea8a6fbd698f,42,45),(0x60bdd72cd6c2b736ec134,42,57),(0x64d5197442ef74246a80aa,43,43),(0x40da309b714ee8ced16088,57,60),(0x197d4ffa607c478fc86006,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3647 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3647

namespace W113Vega13.C00.N3648
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3648
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3648.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2a52e06bafc1726e91d4,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201380133013206]⟩,⟨2,0x499d29b9dba25f29c522,0x1100100121100,[.raw 2 0x17df75f 10 0x13b0132012b06013402]⟩,⟨2,0x1bc52dc1da76ff06f668,0x100100121100,[.raw 2 0x37df75f 10 0x12b02013b0134013206]⟩,⟨2,0x47ac15a3ce592a78705e,0x110101002110,[.raw 2 0x35ddfd7 10 0x12d02013b0132013106]⟩,⟨2,0x35dd9c6fd01983af1acc,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013b0132012c06]⟩,⟨2,0x1b9e1e7e561db726af38,0x1001010112001,[.raw 2 0x1f775fd 10 0x13b0132013106012d02]⟩,⟨2,0xe31301c658b99ca0a84,0x1001010101210,[.raw 2 0x1f77777 10 0x12f02013d0133013006]⟩,⟨2,0x250c3a6ef2e7f066ca9e,0x1002010101110,[.raw 2 0x1ff7757 8 0x12f02013d020a04]⟩,⟨2,0x59bc823a3c76bd2cab8,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13b020132012c012b06]⟩,⟨2,0xdb757663d66a2785742,0x1110010000211,[.raw 2 0x15f7ff5 12 0x13b02013901330232012b08]⟩,⟨2,0x1f5975470c58fe3a09ac,0x1110010000112,[.raw 2 0x15f7fd7 21 0x13b02013d013902320131012d0224022302000211]⟩,⟨2,0x4a0475bf36708089710,0x110010002111,[.raw 2 0x35f7fd5 10 0x13b0131012d06013202]⟩,⟨2,0x3989b7c88efed26cffba,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13b02013202]⟩,⟨2,0x141781a43ee10d89c108,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x57831ca48cca65eba76,0x1101111200,[.raw 2 0x3f5d57f 12 0x13901330232012b08013b02]⟩,⟨2,0x338a604e32d9a4f26610,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x1370224040a3d053b0531052f0a2d052b1e23041d041902131415]⟩,⟨2,0x37e3c5fd9c082cfe3748,0x1010210101100,[.raw 2 0x1df775f 10 0x137022404013d020104]⟩,⟨2,0x545152fb1cf55451fa9c,0x110101010201,[.raw 2 0x35dddfd 10 0x13d0133013006012f02]⟩,⟨2,0x95cb6833f96e2c8b482,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c02013b0132012b06]⟩,⟨2,0x1a6581ee976d456579d2,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1380133013206012b02]⟩,⟨2,0xd498b4da8d422e6557a,0x11021010011,[.raw 2 0x3d7ddf5 10 0x13402013c013b013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3648.length) := [(0x1619aa33da2825ee1c9c,13,49),(0x43fb0cea43ff9602962,13,58),(0x54f58b1b30340ceb2344,13,61),(0x34171d2a3354ce2a0a4c,16,51),(0x113e97e41c734ed4487be,16,57),(0x85300278e036c13332f0,16,61),(0x6c888156d2c56674e8e,18,59),(0x6315749dad19f5dff2a4,18,61),(0x1821693e660156d260d8,19,45),(0x59acab3d515efc15962c,21,36),(0x4969d7561b55adc0ced0,21,54),(0x2117fe269d6f334f23f18,24,34),(0x16da7f74e35f1a137148,24,35),(0x791fe7e21e0d68138dfe,24,47),(0x20ef1b7650f7e5eb36e0,25,29),(0x98e1fc9a6670fdbbbda4,25,35),(0x637494606eecb8f45f98,25,36),(0x3157b717b4a004c660e,25,41),(0x4ca9df18c627d24dc8e,25,50),(0x60f63ecaf6a080374588,26,45),(0x1e042babc49c1c02210c,27,35),(0x42b0055860f1f5b4fab0,29,32),(0x3e3ca133d5544c217880,29,33),(0x7da34597fb7b67929b18,29,49),(0x48c570d21270717c65a6,29,52),(0x103254287de4ca39b4b16,29,61),(0x11028c9ec55b14f8bb94c,30,45),(0x5c6367383f412e8eb90e,31,48),(0x2405de171cd5d03f0a0c0,32,36),(0x37bfc633a27a1894406e,32,54),(0x6862974918a4592aa816,32,57),(0x1837b1bcc065a149ee538,33,35),(0xc869b1f7275a5d83b08e,33,45),(0x6a0527e4e1c969775980,33,59),(0x216c293ba6b1ebec6cbe2,34,51),(0x970947828e51cfd0038a,35,61),(0x2a69b86259cd7ebfbea0,36,40),(0x492571292887a7b5a6ff2,36,52),(0x21fe9029c85a89dd6210,38,45),(0x30ffc97b6b2fcd71ed6,38,49),(0xaa5c5571790efd7aeae,38,59),(0x39f17ddb4f17aebcb59,39,45),(0xdff94af8c36e0912386,39,50),(0xbb8a453001d17046e03,39,57),(0x2175e031792d163387c1,40,48),(0x371a209e9f5629900fee,40,49),(0x1ec544891199d27b45ab,40,50),(0x3882d0a785876486141b,40,51),(0xb0219348f807c8e7f47,40,52),(0x62cd248799e58478ff9,40,56),(0x5853505a60c12b253e8,40,61),(0x22de893c320fb400d5f9,41,45),(0xb3309157bee65c1bd99,41,49),(0x5a3c2563cb04cd1c0d8,41,57),(0x29bb849de7003f2a98bc7,43,43),(0xd0e03120ea9d25b434ca,43,47),(0x342adf9090070c288951d,44,57),(0xbf91bd40bb655b2cd311,46,59),(0x2d142296a6bac73ed47e,47,47),(0x30c7ae7ac26dacf728dc,47,54),(0x18b21d2750ae1e451eb06,48,49),(0x144cbe376dac6c086b267,48,54),(0x51d7869516b5faea629c,48,60),(0x8a3770e6885358c8938d,49,52),(0x67392f14e3d1f456b0d8,49,57),(0x324f8290b91c7f61ea10,54,55),(0xe45dd373e7256bf2fa1f,55,55),(0x7da91a26128e74295f05,55,60),(0x124096c4fe3054862a717,56,60),(0x15bfeda852a261aeca010,58,58),(0x4060a09c781b5c071043,58,59)]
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
theorem conclusion : AffineWireTree.Solves t3648 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3648

namespace W113Vega13.C00.N3653
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3653
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3653.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1a120e1e680edc25ca84cc,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩,⟨2,0x13540eb69ee7f44fbe2b20,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201380133013206]⟩,⟨2,0x16e885cc4162cf0e0b17fe,0x1100100111200,[.raw 2 0x17df57f 12 0x12b020c0401390133013206]⟩,⟨2,0x3c59ee4c81ffe9c1761450,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13a02013b02]⟩,⟨2,0x9422d650af56715e40c32,0x1112010000111,[.raw 2 0x15f7fd5 8 0x138020b04013b02]⟩,⟨2,0x1f91a473aef61e781f608e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x71f012cbf4c944c7c6d4e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x8c8c938198ee96e7e052,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380132012b06012c02]⟩,⟨2,0xb132c5fd8fa3e38986892,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x9b539490d2a6776b453bc,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,0x7bc4a2391136ccda89980,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0xc6e2a3ccbcd3be40d148c,0x1012010000111,[.raw 2 0x1df7fd5 13 0x13802013f013b012b01250209]⟩,⟨2,0xd389f653f6da05926fd56,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13b02013a02]⟩,⟨2,0x2bae7f101a8964fae46e30,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x1370224040a3f053e0a36052c052b2823061d021902121913]⟩,⟨2,0x3a1d539b9607daf034756,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x566cb284326f7ff23a8e,0x1102101111000,[.raw 2 0x17dd57f 15 0x13f0132012b0125020c020b013902]⟩,⟨2,0xdb614f2517cc68f638ebe,0x101001210011,[.raw 2 0x377ddf5 25 0xa3f053e0a36052c052b2823061d0219021219130137022404]⟩,⟨2,0x196fe26aebb46128acff0,0x1011011020011,[.raw 2 0x1d75ff5 8 0x134020c04012b02]⟩,⟨2,0x67418d5d095fe63a53e56,0x11021010011,[.raw 2 0x3d7ddf5 6 0x13402013d02]⟩,⟨2,0x3fd8e72d0e03aa7d33170,0x1010010101210,[.raw 2 0x1df7777 6 0x13c02013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3653.length) := [(0x2263add7e91d3610def708,13,63),(0x151dbba2a3d1866224d21a,14,56),(0x303821e623c2e30c151cf6,16,46),(0xa0a5d6a12be2f79781af0e,16,48),(0x63065430339aac4904dd4e,16,51),(0x78394a41e83f8c8770e634,16,57),(0x1e0d81abd6f653d21ec0b6,17,54),(0x7924cf4e5e6b1c301b4532,19,54),(0xe0d61856b697e66f0c559c,19,63),(0x1f62c04ffc8e5886f9eb28,21,54),(0x25b2299555a8d1348f290c,22,36),(0xf9d7e7bd6367dd2906d44,22,49),(0x2ad9466beb3dcf4c9f86ca,22,54),(0x7b0171fb51e2598e32d74,22,57),(0x4fa264caa47cd83c1b89e,23,60),(0xc22879b507501546168ab0,24,35),(0x3434486600cf112ff36656,24,60),(0x34eb997342a51ac9bee9cc,24,63),(0x39ada79cf249cc78370be,25,40),(0x26124dafa10343e568c768,25,58),(0x496a9674325674226a360e,25,60),(0xc5f74dd71aed9f6611d00,26,54),(0x30c515f85d95bd40b9fc68,27,57),(0x145d26e7cd3c3115a99184,29,32),(0x69a82428043d43ecfa2948,29,46),(0x4f4974c659e9bf96ee07f6,29,49),(0x4b92f214ebd0304a0802ac,29,51),(0x52b4ddb316f5daf6e256a0,30,36),(0x113287a54aeb276ee466c8,30,45),(0x7151c6957774e612370a24,30,57),(0xf1c286190cdbf7e07b682,31,45),(0x1f41572319b40d23c907b0,31,58),(0x2a01de81ff21d09aa21530,31,60),(0x3c422d4e52b071c1921c8a,31,63),(0x7a3dc21b6d777fff3ef40,32,34),(0x45cb3aad26d86ecdb1b492,32,45),(0xa0990f7fafeea94f9d4f8,32,59),(0x53df524e7e290c3414dc1c,33,34),(0x1ca6e972b7dc97838b5e4c,33,36),(0x4c15465a93eabb8110b14e,33,60),(0x16b3904c404c25b24e50be,36,40),(0x21ecb4dafd0153e3a26ed0,36,41),(0x81dc9b380bc49d494be81,38,45),(0x138bc58a7b2a3b3a1fb2bb,38,59),(0x3544a006c482a58c473d8,39,57),(0x6377583448d0839a34659,39,59),(0x14001804df2e578badd29,39,62),(0xdfc3874a507418149407d,40,48),(0xc50dd09c073e6a06a64a5,40,49),(0x375cd7398d62d7d68d43a,40,51),(0x2a4c1f9dfcaf617380d68,40,52),(0xdb1cec45c135277c67cc1,40,57),(0x3f095b3c53aefc807fe56,40,59),(0x57cd5c30240ecdad2ebf3,40,63),(0x8c1df1ebf125d46487d00,41,57),(0x644155504b402918c1f91,41,59),(0x9a26110f1f78008a67d1a,41,63),(0xb4769cd560675764c41dc0,43,43),(0x6519978959a9edf0fa7e0,43,48),(0x1b65ab514bd8a3b8c9b866,44,51),(0x74492dddd7c5bf4f8848a,44,57),(0xe902a6b38c7daec767ffb8,48,49),(0xa59af9c3dd5d84c1492cfb,48,54),(0x1419e2e6188ca9a7312c1a,49,52),(0x5517c374a95e6f2cf98cef,49,60),(0x1d1e2ecfb0dbae75220242,50,50),(0x5ce223b68fb663c93b1dc,51,58),(0x13cb007b6726366b017d7f,54,60),(0x7172f0d79743f943e0eff1,57,57),(0x7eb6d823f906b50f068c72,58,58),(0xe45eb15a446ec51b4e6b0e,58,63),(0x1bfa96d4c7161aacd63023,61,63)]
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
theorem conclusion : AffineWireTree.Solves t3653 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3653

namespace W113Vega13.C00.N3655
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3655
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3655.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x6bdf9cf,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0xc7fc1c9,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13a02013b02]⟩,⟨2,0x1853fc7,0x1112010000111,[.raw 2 0x15f7fd5 8 0x138020b04013b02]⟩,⟨2,0x2aea1ae,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩,⟨2,0xa934fd,0x1100100121100,[.raw 2 0x17df75f 8 0x12b020c04013402]⟩,⟨2,0xd35ecf,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2cd8a47,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x8b6c79c,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x432fa5a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x88ad3ed,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x34943,0x10010200110,[.raw 2 0x3df7fd7 22 0x14002012a032801271421141a0a1332120a1101af11]⟩,⟨2,0x6a5e774,0x10010201110,[.raw 2 0x3df7f57 24 0x140013c0131012d02090540053f053e02130612020d0f0d]⟩,⟨2,0x1bd422d,0x20010100110,[.raw 2 0x3ff77d7 12 0x140020132012e012c020c08]⟩,⟨2,0x1f5715e,0x1100120101100,[.raw 2 0x17df75f 6 0x13d02013402]⟩,⟨2,0xe94b8,0x10010100210,[.raw 2 0x3df77f7 10 0x14002013e013a013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3655.length) := [(17230,0,0),(34357,0,1),(34461,0,2),(34438,0,3),(34043,0,4),(34298,0,5),(34577,0,6),(34706,0,7),(34753,0,8),(34721,0,9),(34564,0,10),(34086,0,11),(34534,0,12),(0x28d8a61,0,47),(0x4e20d722,0,58),(0xb1ed95b9,0,61),(17347,1,1),(34054,1,2),(34481,1,3),(34454,1,4),(34607,1,5),(34886,1,6),(34613,1,7),(34226,1,8),(34168,1,9),(34385,1,10),(34653,1,11),(34441,1,12),(17674,2,2),(34435,2,3),(34450,2,4),(34304,2,5),(33492,2,6),(33845,2,7),(34912,2,8),(34875,2,9),(34343,2,10),(34289,2,11),(34401,2,12),(0x42b2567a,2,45),(0x6289ee79,2,64),(17228,3,3),(34485,3,4),(34461,3,5),(34443,3,6),(34426,3,7),(34375,3,8),(34388,3,9),(34470,3,10),(34480,3,11),(34422,3,12),(17554,4,4),(34954,4,5),(34134,4,6),(33981,4,7),(33923,4,8),(34014,4,9),(34275,4,10),(35167,4,11),(34509,4,12),(17380,5,5),(34411,5,6),(34149,5,7),(33946,5,8),(34009,5,9),(34220,5,10),(35130,5,11),(34407,5,12),(17816,6,6),(35265,6,7),(34168,6,8),(34206,6,9),(34589,6,10),(34289,6,11),(34435,6,12),(17572,7,7),(34562,7,8),(34567,7,9),(34626,7,10),(33984,7,11),(34434,7,12),(17531,8,8),(35034,8,9),(34695,8,10),(33731,8,11),(34462,8,12),(17521,9,9),(34681,9,10),(33809,9,11),(34441,9,12),(17371,10,10),(34020,10,11),(34470,10,12),(17679,11,11),(34484,11,12),(17196,12,12),(0xdf2ef1e,12,31),(0x3126e48b,13,36),(0x177e0d20,13,49),(0x3372691c,13,50),(0x38310d9b,13,56),(0x3ad98ccb,13,57),(0xa1feb8,13,60),(0x13d84c42,14,58),(0xd23bdec,15,36),(0xa8786da,15,45),(0x8288f35,15,64),(0x2791022,16,25),(0x1fd3b33,19,58),(0x7a1b087,24,35),(0x1417c309,24,45),(0x4f7548b,24,57),(0x2bddfe4,25,29),(0x18797c,25,39),(0xb77ff26,25,58),(0xba00987,25,61),(0x12d17eca,26,64),(0xcac506b,27,45),(0x14ab6e94,29,33),(0x619310b,29,45),(0x1ece50d,29,49),(0x583fb837,29,51),(0x21366c7c,31,64),(0xbdcb6b2,32,64),(0x87b42e,33,39),(0x72389b,33,47),(0x2a857861,33,58),(0x997d5ac,33,61),(0x104b2608,33,64),(0x132dc3,36,38),(0x3ffd48d,36,40),(0x3012ab,36,41),(0x5c6dc099,36,48),(0x12ba54bb,36,63),(0xbda6e7,38,45),(0x2d33051,39,57),(0x354a572,40,49),(0x2e42824,40,57),(0x1e56d85,40,59),(0x2d22928,45,48),(0x3e0848e0,45,55),(0x11464de,45,63),(0x6ba7c68,46,47),(0x4802cc6a,46,49),(0x55d2d73,46,54),(0xa4a29d0,46,60),(0x5a3947a,47,51),(0x848b628,47,57),(0xb4a0e8b,48,49),(0x184631b1,49,52),(0x72d3246c,49,56),(0x20e055d7,49,57),(0x34a57238,49,63),(0x9a35ce2,51,58),(0x229568e0,51,60),(0x280c9e49,52,60),(0x903b1ebb,54,56),(0xfecb005,57,59),(0x1d1b062a,57,61),(0x2c6a7339,58,58),(0xc95cc99,58,63),(0xa61d33f,60,64),(0x9fa1e9,63,64),(0x26be2aa3,64,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x8f025,![16,-13,26,-4,-40,-22,-9,12,37,33,-3,-34,0]),(0x14585f,![8,11,-31,0,-17,-9,40,32,-1,-1,10,-17,0]),(0x4c6cc,![12,-17,17,0,-9,-28,-18,0,30,30,32,-40,0])]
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
theorem conclusion : AffineWireTree.Solves t3655 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3655

namespace W113Vega13.C00.N3658
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3658
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3658.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x6f06aa1934cb8,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13a02013b02]⟩,⟨2,0x397e8ead815b2,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1420140013306013b02]⟩,⟨2,0x2f8f7a11c0c2,0x1110010001211,[.raw 2 0x15f7f75 10 0x13a020142013e013b06]⟩,⟨2,0xb87b8b93a8220,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x58a3ffcaea13e,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x2e95d4096d9f6,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201420140013406]⟩,⟨2,0x3a3e209e25b98,0x110101002110,[.raw 2 0x35ddfd7 10 0x12d0201420140013106]⟩,⟨2,0x7ca6ea5671462,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1420140012b06012c02]⟩,⟨2,0x9ded1cf648e92,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201420140012b06]⟩,⟨2,0x3050714646180,0x1010010200110,[.raw 2 0x1df7fd7 19 0x14202053e0a31052d021e021c02130412140f]⟩,⟨2,0x383a0bf9b7544,0x10010102110,[.raw 2 0x3df77d7 10 0x1420131012d06014002]⟩,⟨2,0x39294427c162e,0x1020010100110,[.raw 2 0x1ff77d7 31 0x142020f4137400a3b19390f370f340f31192e282d02281423101d081c7d1b]⟩,⟨2,0x1dbb31f77b96,0x1101101012001,[.raw 2 0x175ddfd 10 0x1400201420131012d06]⟩,⟨2,0x12242f7091e58,0x1101101010201,[.raw 2 0x175ddfd 14 0x1420140013e0601420131012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3658.length) := [(0x3bc140f60be99a,0,61),(0x1e904c6e401c94,13,36),(0x185d0855bbe662,13,57),(0x7db7a0dd2a946,13,58),(0x10f7a32290b320,15,36),(0x463f6168dd6ae,15,58),(0x10720a72bb33da,16,57),(0x133d46998089fc,20,36),(0x1805c3e3427ba,20,45),(0xa786d8c90bec,21,66),(0x6a59f753e844,22,36),(0x7f3c8310a44ee,23,49),(0x32591a0fbfe1e,24,49),(0x2cb31994f18460,24,57),(0x2a4dc5b4f9e3e4,24,66),(0x17ac1539312fd8,25,29),(0x12b4fef6ebf2c,25,39),(0xc1449294664c,25,40),(0x12cbe14a232530,25,54),(0x1d830472dd6ec4,25,58),(0x707ced9500ddc,25,66),(0x1189d358c3d2c0,26,58),(0x8910b095cef24,27,36),(0x6b10b6442ae88,27,45),(0x2859372819dd0,28,45),(0x11570b885f020c,29,33),(0xce7d06fcfb3ca,29,45),(0xdc5055ec933e0,29,49),(0x94d3dfbc3c866,29,57),(0x3047c66d0ff2ac,29,65),(0xd83634a1833d0,31,36),(0x14a085756c881a,31,45),(0x1a1212006591c,31,49),(0x1fc95ae752898,31,58),(0x8216671260f88,31,66),(0x89e1b6914b222,33,45),(0x88d8b39ba447e,33,49),(0xc4f91036fbf0e,33,54),(0x23e9b96e7c6c64,33,58),(0x17685789608442,33,61),(0x35a19103e64234,33,66),(0x7f02e7d3c70dc,34,46),(0x78d195d7637b0,35,54),(0x70629217e683a,36,40),(0x10228979490a4,36,41),(0x1ce0641a543118,36,52),(0x87ce22cf826de0,36,57),(0x51bcd4f57ed14,38,45),(0x1f4adc6f0095,38,66),(0x2943d0ac97317,40,49),(0x31828b485f55,40,59),(0x1fb4d6f7c06,40,65),(0x24650da75da483,43,43),(0xd6207f5bd15fc,43,57),(0x11d44350236890b,44,57),(0x2afd258bc96f75,44,64),(0x303846e1210be8,44,65),(0x26446fd2fe301f,45,57),(0x14f8324c557f90,46,61),(0x24c81097c5668,48,49),(0x59fe63a2502301,49,52),(0xe9a259e0532fc,49,56),(0xe4aa5a747d8fd,49,57),(0x2122ae4294e6fa,49,63),(0x2f9ae34f49a334,49,65),(0x32ea9de59b3cf,51,54),(0x34fe0b8f552378,51,66),(0x14195377d3a01b,54,57),(0x81041ef8a9f32,56,61),(0xe8ac6a183dac3,57,57),(0x420928d4bb565a,57,61),(0xe4c0108ddc8a,58,58),(0x938ca3e7c32c,59,59),(0x3cd1f3283407e,60,60),(0xba9620182f9f2,63,66),(0x202f9973056c5,64,64),(0x372e2b06db1fff,66,66)]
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
theorem conclusion : AffineWireTree.Solves t3658 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3658

namespace W113Vega13.C00.N3659
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3659
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3659.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x43629e7172874030,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x200174f0dc62e0,0x1100100111200,[.raw 2 0x17df57f 10 0x12b020c040139020604]⟩,⟨2,0x5e34bb5aa607c146,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩,⟨2,0x839a91cfe4baed3c,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13a02013b02]⟩,⟨2,0x8ff4dbacbe360a2,0x1112010000111,[.raw 2 0x15f7fd5 8 0x138020b04013b02]⟩,⟨2,0x4d34753f39f840e6,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013b02]⟩,⟨2,0x3d6c54bdcf9f0fc8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1ee15517b0b4554,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4954acdc6c69e9e6,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x932b48683566748,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,0x2b517bd38ccb7902,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x29f1c937dba0f998,0x1010210100100,[.raw 2 0x1df77df 8 0x13f020142020104]⟩,⟨2,0x2714297b647dc156,0x1010110200100,[.raw 2 0x1dd7fdf 25 0x13f020542053a0531052f0a2d052b1423041d041902120f15]⟩,⟨2,0x5cc8a29d60d7989a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x544a1fd7256487be,0x1010010201110,[.raw 2 0x1df7f57 25 0x13c0219420f3f053e0a36052c052b2823061d021902121915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3659.length) := [(0x1f9f7c0206b9d3c0,0,61),(0x2562321a660f4f8a,13,49),(0x152766705d9f7d1b2,13,57),(0xbbbe1d20c45fff9c,13,60),(0x96f89976df61b974,14,66),(0xe55f290747c96384,15,45),(0x9ab87f1a8a27f744,16,25),(0x75c90502c85aa7e0,16,33),(0x424a9e15257a92b0,16,45),(0x24b63ffaa9f71c096,16,57),(0x46671ef93a8d5ee6,17,45),(0x35faa0fcf7c8d140,19,58),(0x8ae7fc373dce7212,21,54),(0x13f50ae0e405671a,22,54),(0x16e7a8f31a5fbbbc,24,35),(0xd2c756a0538ae63c,25,29),(0x5292f99510ac8c,25,40),(0x106319858d04c03b6,25,58),(0x424f7a5834ef34cc,29,33),(0x3b59f841ec53e9de,29,49),(0x971755a58e6ba3a4,29,51),(0x82f8ad3094732042,29,57),(0x2073e29f19c0492ec,29,65),(0x3e4fcadb19d780dc,30,57),(0x1ff19f88d5af66b2,31,57),(0x1523e1635898bc16a,32,45),(0x890255c1fb156a28,32,49),(0xba48d8df0b345118,33,58),(0x3e80b54f5ae5a7c70,34,46),(0x192a41be5e4f0d6ba,34,65),(0x51cd88465be7e3914,35,47),(0x7c54c6fd4ed2ff08,35,54),(0x204e6ec8399493f8,35,61),(0x11c5209509d80c288,35,66),(0xc718ee5d0f64c5e,36,39),(0x4c349f9e95c4d0b6,36,40),(0x2443f1131f5f4200,36,41),(0x1adac139103a0d004,36,44),(0x2246f197eefdc142e,36,60),(0x49ef6f9d17366282,36,63),(0x18c28b8763f14499,39,45),(0x350dc0b476e48c2,39,57),(0x36bca58a7b0a3847,40,49),(0x11562b94cccdbf55,40,57),(0x31f49f199192a40,42,45),(0x2cab8c141c08d1393,43,43),(0x1f035b3b474aafba,44,56),(0x46512f6120c1cf94a,44,57),(0x2b72b6de70d634d99,44,59),(0x149bba87663e096d7,44,65),(0x1cc051159492395e3,45,46),(0x1e8b1dcdd6a14abc,45,48),(0x1b9add6f218027b6,47,56),(0x390b510af2b069670,48,49),(0x2680c45857c91ae43,48,54),(0x9077421f2f8895f3,48,60),(0x6f7ccf444c27e0ba,48,61),(0x1147452010928f281,49,52),(0x1167646d1dc10827c,49,57),(0x17be2b00737fad432,49,63),(0x3f0f2aeee2ed0356,49,65),(0xf8dacb4ffdaf6193,50,61),(0x15730ef89cb154f46,51,63),(0x2bff56fab0a6aca6b,52,60),(0x1ceda64ab5ad3dc58,53,54),(0x479da11a0a6d7473,53,58),(0x79a2c1434bbe5d4a,54,58),(0x14c81f3d051534091,54,60),(0x235d0b83b805d6ae8,55,59),(0x4895c4e2376f38e33,56,61),(0x2d27a7ece7f6223fe,57,57),(0x30110c27642c71a61,58,58),(0x9c03aaffd80eca5e,59,63),(0x3b9796eb5bdb4c40,60,60),(0x1d5bc2929a8ea1c38,60,63),(0x2f0520eb219683354,60,65),(0x295d6c94f6e73e2cc,63,65)]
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
theorem conclusion : AffineWireTree.Solves t3659 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3659

namespace W113Vega13.C00.N3660
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3660
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3660.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xc25f6e1a60c6ab56b93de,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x6b00eda537afd75437552,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380132012b06012c02]⟩,⟨2,0x1444e26c4a3e5696e168a,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩,⟨2,0x233e317ea289d1be5d152,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201380133013206]⟩,⟨2,0x1f614b4614c96a43a2ff6,0x1100100121100,[.raw 2 0x17df75f 8 0x12b020c04013402]⟩,⟨2,0x79731510a303de6e6ddf2,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13a02013b02]⟩,⟨2,0x13e96328e67a94e9f6958,0x110011000211,[.raw 2 0x35f5ff5 10 0x1330201380132012b06]⟩,⟨2,0x530448be35c6d08186a00,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x198ec40ecd1269f36c40e,0x1001010110021,[.raw 2 0x1f775fd 23 0xa41053605310530052b021d021a0219040d1413012d02]⟩,⟨2,0x28a3bd29e94494e807cb6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x7b93a9e550bbe05bc6ace,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020a41053605310530052b021d021a0219040d1413]⟩,⟨2,0x1ac90ed9fd81a9d0757b2,0x110201001110,[.raw 2 0x35fdf57 34 0x12d0201e1410a40693f413e0a31732e1e2b062801a0242c1d3a194e180c0d02de1b]⟩,⟨2,0x239a0e3159c4d2d192d9a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x466e47c85663c259d8660,0x1001210110001,[.raw 2 0x1f775fd 34 0x1e1410a40693f413e0a31732e1e2b062801a0242c1d3a194e180c0d02de1b012d02]⟩,⟨2,0x3edc9ac282921e528e45c,0x11011000211,[.raw 2 0x3d75ff5 12 0x1390133013206012b020c04]⟩,⟨2,0xb83b83e54aa7e2be36f0,0x1011011020011,[.raw 2 0x1d75ff5 8 0x134020c04012b02]⟩,⟨2,0x6ef1df8f9bcf7d5a03da,0x1201111000,[.raw 2 0x3f7d57f 31 0x13b020a4105400f3f0a3d2d3a4b362d2e01280a24021f141d100e040d641b]⟩,⟨2,0x4e24adc1b1012ed8c0ea2,0x100200111100,[.raw 2 0x37ff55f 12 0x12b0201380132012c022408]⟩,⟨2,0x10520c4c6377d2355afca,0x1001201111000,[.raw 2 0x1f7d57f 10 0x132020136012e012c06]⟩,⟨2,0x2f1fda8c2fc0664d54cc8,0x1112011000011,[.raw 2 0x15f5ff5 12 0x12c020c0401390132012b06]⟩,⟨2,0x3803b2f5bb8926981c8f0,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13f0131012d0605410540052d0a2b1423041d0419020e140c0f13]⟩,⟨2,0xaba083535c33b9dd57a2,0x1010110200100,[.raw 2 0x1dd7fdf 31 0x13f0205410f40053a0f31052f1e2d052c0f2b3223081d021a08190212231b]⟩,⟨2,0x235d3c4a7fa85fbd574f6,0x1101001210011,[.raw 2 0x177ddf5 27 0x5410540052d0a2b1423041d0419020e140c0f13013f0131012d06]⟩,⟨2,0x3992d55eb8f38353e9f14,0x1001010100021,[.raw 2 0x1f777fd 21 0x1410205340530142d0a2b022102190218040d1411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3660.length) := [(0x5fa7f5163ff8eaf583ad4,13,13),(0x327a16a632de45a0cc188,13,14),(0xd2d2d1fd84e605a21df82,13,58),(0x2e46d494900db98b5c2c2,14,57),(0x123186a1f90fb682c51220,14,65),(0x10cb8b1f62ddc8d04d22a8,15,48),(0x3351fb8167feebefa1696,15,60),(0x8dcbe9a853ae9db05c518,16,33),(0xd1504086464e70fa1d98c,16,46),(0xde088b40de093a82da212,17,45),(0x175e02b484641ea493620,17,54),(0x805d89a55356ae66a738e,18,64),(0x360cee8d396c4a9fea92c,19,43),(0xd1ca0f2d2e46587d3d6e4,21,65),(0x82ebc025148b058b42f40,22,24),(0xdd83271a44e2e18075dd8,22,36),(0x345f40f7edc491b9db49c,22,58),(0xc1f634e917539e538b456,23,48),(0xb157f22dc827756d00892,24,48),(0xe4dabfaddad157af04c82,24,65),(0x13925431febc44397123a4,25,29),(0xb25d0bc2bd60751a00ba,25,45),(0x11e4adf70d9f6e2edbe054,25,60),(0x24e27d1ed242e4caf55840,25,65),(0x468b61de2c4752273975c,26,45),(0x678c4b0b07c698de5e4e0,26,46),(0x5549c708809fd3d282e3a,26,48),(0x86634997b7fb0b91b4e36,26,58),(0x2133e709d06fbdc1442b86,26,65),(0xd01236791201b90f0bf68,27,57),(0xd42c37b5c1fba2b70c60c,29,33),(0x178edbbc71a1618aeb8a6,29,49),(0x7eb67136281c0d0faea3c,29,51),(0x1899b28dd15fd3dee88c,29,64),(0x1546fbdc33c76cd148b03a,30,48),(0x1be95c957abbac401caa56,31,57),(0x80945af4902aed361e5e4,31,58),(0x72d736328d43b7b37dfde,31,60),(0xed1e2234b21c27883e41e,32,59),(0xfbce6dc3bdb834c8e371e,33,45),(0x41ec12dfe58236e2ada88,33,58),(0x7bbf12db2cf98f4b2d364,33,60),(0x11b8118765b52e829b4f50,33,65),(0x6254d57872f9e7fbf1b6,36,39),(0x459b3c074fe8134d5232e,36,40),(0x125cc9c780535e6cc6df4,36,42),(0xe84fea2a3fc1dc4b7b30,38,45),(0x136160fb9e69e6f7a4c95,38,57),(0x3c82b0939c8209c841c68,38,59),(0x5544076cf6aa25bc74190,38,65),(0x144caf62b1c497f011507,39,45),(0x17919774f6b57e0ece0eb,39,57),(0x56b8928c1de13c06c6ac,39,59),(0xa6856d01b376c1cfd925,39,62),(0x10309fb667147f66f1732,40,46),(0x4f111f7af41d2b7c8025,40,49),(0xd15724f497fe97dbf63f,40,51),(0x47e545cc02e1630f795a0,40,52),(0x1d386c9254fb2f9fd2e37,40,57),(0x10472ad81f6ef2fb9f50d,41,45),(0x1af4deba7f6c1ec49cd1c,41,49),(0x864ba04275e4d8e40015,41,59),(0xdbcf31b94b49b4e97faa,42,45),(0xc87dd82f0b1280e2ed02,42,54),(0x1067ced2fb05e6096a86a0,43,43),(0x79721f6acbdc812c4a1b6,48,49),(0x3bbcf6ca8018f07a2f720,57,57),(0x281fb83ce95e7e1e46b64b,64,64)]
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
theorem conclusion : AffineWireTree.Solves t3660 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3660

namespace W113Vega13.C00.N3661
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3661
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3661.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x67b54b1aa2acd09cdb6820fc,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x2e55d145d6238bf881455cbe,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380132012b06012c02]⟩,⟨2,0x4e32ebc370f03af646bc227c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x502792d72497ae3fda264614,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13a02013b02]⟩,⟨2,0x132e5251fd3b0c429d6a4262,0x100100211100,[.raw 2 0x37dfd5f 34 0x12b0204d83e7d2c082a0e2803271e1f01be1d018c1932171e1603ae1550120c8e19]⟩,⟨2,0x50490d37b0373ffacab1be60,0x1012010000111,[.raw 2 0x1df7fd5 23 0x13802053e053d143b0f2c0f2b021d02120411020d1e13]⟩,⟨2,0x328ee509572379f00d86046a,0x1100100111200,[.raw 2 0x17df57f 12 0x12b020c0401390133013206]⟩,⟨2,0x145506792469124599ef470c,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1380132012b06013302]⟩,⟨2,0xa8b7964cab7533a52a42fa6,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x49c3d1c6b88e2fb473263a38,0x100200111100,[.raw 2 0x37ff55f 12 0x12b0201380132012c022408]⟩,⟨2,0x620d6acc76c9f8c69f95736,0x1112011000011,[.raw 2 0x15f5ff5 12 0x12c020c0401390132012b06]⟩,⟨2,0x8f1513119ca69d490cc9fe6,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,0x47839ebddda966c1bdcf5186,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d02053e0a3805360a310a2b021d04190213020d0a0c1415]⟩,⟨2,0xe7ff7888fb197379332df0,0x11211000011,[.raw 2 0x3d75ff5 14 0x1390132012c022408012b020c04]⟩,⟨2,0x113e3f4afeac156fcfc7ffd2,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x23b2de58d9b2bd5a33ac294,0x1001010110021,[.raw 2 0x1f775fd 25 0x53e0a3805360a310a2b021d04190213020d0a0c1415012d02]⟩,⟨2,0x30c8e37b2a5eabff2833612,0x11021010011,[.raw 2 0x3d7ddf5 6 0x13402013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3661.length) := [(0x20458fefeff5cddaa6a32d10,6,40),(0x1ac2ad956c8741fd06d384a8,13,14),(0xe2e09627477183d7bc32260,13,18),(0x20bfbe2c7db7f53d11208e8,13,22),(0x38e0c20ef77fb95068036ec4,13,29),(0x612ef43e119bb4e0662f2d9c,14,14),(0x79c04d5531b1294717e61e,14,39),(0x503c13e9cb0fdd0d870ffc9a,15,46),(0x8aed1deab195442c2f0f5db8,16,33),(0x1eea4ec6a454f5ff48935daa,16,46),(0xf43d104f7879d0447648878,17,17),(0x12cd23497712e0dee12573f4,17,18),(0x3b3006816d480d67b7213610,17,19),(0x692c39640491a6a98ac4e08,17,39),(0xfcf686ef0133aaf9dde26e,18,38),(0xaa595efc0347490f8156a012,18,50),(0x374d3af6d2453ec362d05c96,20,43),(0x2f8accd3a7868f90f84d39e6,20,51),(0xb5d907f0a98b99ce87c25c8e,21,54),(0xcad7eefa0b96deae5a4e1504,21,62),(0x2f04c51bf48f971e3dbd3900,22,46),(0x74a7b6a58433810ce1e24d26,22,57),(0x9cead8b09629bc9a3d0a663e,23,62),(0x11483f0e0e2b264020cffd0,25,40),(0xc82eaae8825f8c6f48ff44c,25,41),(0x77f695ae89e794026d426094,25,62),(0x6d06d82606c25065887dc98,26,26),(0x1c1a175ba369cbb01523ea78,26,29),(0xcf1b49a725bb22171b7fe566,26,46),(0x602f533730f4608be7ac84c0,26,54),(0xa7680dd4ecb1e9a0cbf35f3e,26,56),(0x34c28addf574513c691efc06,26,58),(0xe961f8c429ed30b9b4dc31ba,26,62),(0x16e6f1baa764d95b97aebb2c,28,29),(0xd367c95964629370c8177f4,29,30),(0x39e3be2199a2d464b9fc75c,29,31),(0x2ac11ab1ca4eb452a00eac90,29,33),(0x52711a32b06a18a0c2477600,30,46),(0x7b6655ff531e4e05447bed06,30,48),(0x419e45109b860a3b90d20672,30,54),(0x9fca662c45de63756db819d0,30,57),(0x365e60a9480c2fe42a991250,31,31),(0x1de5cf023f0a8bea7b0855d8,31,33),(0x47d727a315e9d209dea402ba,31,56),(0x512286407959bda5d125eec2,32,59),(0xabb714d1cb9add4f17d186e,33,41),(0xceb71677f0cef61ad1bea7ec,33,62),(0xf010b0eab8e282db1a85966,36,38),(0x9dca69cd61829ad3432f596,36,40),(0x34ee2c664cb618f55923c31c,36,42),(0x72d97a6c80e0247437eb014,38,45),(0x19273b6bcc0ed99106a9ffcd,38,54),(0x2c781a44fb7ed5657bf419ef,38,57),(0x152efd874aa9c40f3f90069e,38,59),(0x2068183ebde6e848f33e5055,38,62),(0xd160ab9c50139d18ad3ddbf,39,43),(0x456fa8dc36eadcc08768f9e,39,45),(0x34566ccb129332572cc2c1,40,40),(0x181b8fec958612051d29da24,40,46),(0x8158be950ffbbb085d491dd,40,52),(0x4084d9f123dd89015b2b931,40,56),(0x3edc4a0e01f37410cea4a5e,40,57),(0x12d9db86723853dc23de67fe,40,59),(0x6d3a2a4c9a67d3341591883,41,46),(0x14558d192cb0fffa9c6e7678,41,49),(0x21aabcee0e6fce28dbff533,41,51),(0x4a4266a2ba0c5aeea8f3d47,41,57),(0x264d0b6c1647146d9e3d9b5,41,59),(0x851247420353983f7eb783b,41,62),(0x1f78a726f6f10ed70352c01,42,48),(0x6f71112b34a03e3842a478b,42,51),(0x4a5957402cdee9a70276195,42,52),(0x2594c1dbc92e7b30682b32cb,42,57),(0xbfc405e111614fa6d57ad3d,42,59),(0xb7ce56d6d59eca914e599e3,42,62)]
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
theorem conclusion : AffineWireTree.Solves t3661 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3661

namespace W113Vega13.C00.N3662
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3662
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3662.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xb3e9610f0f6cb8cc21af2,0x1100100111200,[.raw 2 0x17df57f 12 0x12b020c04013b0138013306]⟩,⟨2,0x2c3518aace1eafb85528c2,0x1100100121100,[.raw 2 0x17df75f 8 0x12b020c04013402]⟩,⟨2,0x46e11e552aa4efa0cd6f6,0x11011000211,[.raw 2 0x3d75ff5 12 0x13b0138013306012b020c04]⟩,⟨2,0x7dce204f5708536dd46ac,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13b02013a02]⟩,⟨2,0x5ef47401585ed9ce8666e,0x1112010000111,[.raw 2 0x15f7fd5 8 0x138020b04013b02]⟩,⟨2,0x9a79901fc0243eef12b50,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x14c58c3e41472347b1f910,0x1102111000,[.raw 2 0x3f5f57f 8 0x13b020133020c04]⟩,⟨2,0x15745f6f47f1bedf54d4a,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,0xc74aa58bdee7be7173924,0x1012010000111,[.raw 2 0x1df7fd5 10 0x138020132012c012b06]⟩,⟨2,0x432179fa5fd2a1bc7b7f8c,0x1020110101100,[.raw 2 0x1fd775f 10 0x137022404013d020b04]⟩,⟨2,0x1e55521c0268a5a3e31306,0x1112011000011,[.raw 2 0x15f5ff5 12 0x12c020c04013b0138012b06]⟩,⟨2,0x18f849ac004709e1ae2ee8,0x1110010001121,[.raw 2 0x15f7f5d 14 0x13a02013d01360132012c012b0a]⟩,⟨2,0xbbb8d3656e2933abbf34c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x21efa2c3b2314432180408,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13a02013b02]⟩,⟨2,0xc268e4e00b19ff1a74150,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b020f3d053c0f370a36142c1e240a230219021506120a0c1917]⟩,⟨2,0xea1706e17e158b89f8eae,0x1002101111000,[.raw 2 0x1fdd57f 10 0x132020138012c012b06]⟩,⟨2,0x1ff38998291b0e301c08a8,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f02013d0224020b06]⟩,⟨2,0x1b3b67a832b48ea8ef249a,0x100200111100,[.raw 2 0x37ff55f 12 0x12b0201380132012c022408]⟩,⟨2,0x1fca9f3597fdd2125c1a1e,0x1001010110021,[.raw 2 0x1f775fd 14 0x13d01360131020c020b0a012d02]⟩,⟨2,0x1cc8cf68ed1c5055c3792,0x11211000011,[.raw 2 0x3d75ff5 14 0x13b0138012c022408012b020c04]⟩,⟨2,0x1442034594e807085c236a,0x121001010011,[.raw 2 0x377ddf5 10 0x13d020b040137022404]⟩,⟨2,0x111b5bc73fe2e21b9ab722,0x110101010021,[.raw 2 0x35dddfd 10 0x13d0224020b06012f02]⟩,⟨2,0x1414cf2dda0a7f7737aa06,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x1042f099c681bf445ebb6a,0x110210000111,[.raw 2 0x35f7fd5 10 0x136012e012c06013202]⟩,⟨2,0x474ecf62bf6982933b34e,0x1101110020,[.raw 2 0x3f5d5ff 14 0x13d01360132012c012b0a013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3662.length) := [(0x190ee0f33c2712a8b88b38,0,40),(0xee73086c34cc88f0fbc88,13,18),(0x996df67cd34daa0493a8ce,13,61),(0x767f45dd4f370ecb8f1410,14,44),(0x2ff36732a8e7b8b69ae838,15,49),(0x10713ec1dbbd04625104b0,16,46),(0xce7b54982667b8f468d2e8,16,51),(0x31d9e1731cdc931017af78,17,54),(0x28be6f6a03ffd00d9c1c3c,18,24),(0x285970cb541c75067a4082,20,43),(0x474f96e2b47e2cea74f766,20,54),(0xa58170aa309daab0801f22,21,54),(0x22ba243bd7a7bebea2cafe,21,55),(0x35b25e13a67ee342abb36,21,60),(0x4102d582b08bf83df24f50,22,49),(0x7418f98ee5a0c75f3ea6ee,22,60),(0xee2cc32c4d263e64cb4a,23,54),(0x82385d56a10793de9c3540,23,60),(0x570908989cfa820c4a5e44,24,34),(0x1288e37713d7128afe484a0,24,35),(0xfb3b1de4548fe87d944fc,25,56),(0x608d3eb5be0703ae26e20c,27,61),(0x1d31817464458d6ef0f912,28,49),(0x32b88d450200ed65d08c44,29,29),(0xdd136f97d769f7f60d8c4,29,31),(0x95af39a2e0e575ce580972,29,43),(0x905a3cf11461862f5c2e7c,29,51),(0x6ee84c57324f7741eadcf8,30,36),(0x464a77ff5722736b0d2612,30,46),(0x59ad25b9b054a8948c848a,30,57),(0x1810bd90246634a9937608,31,61),(0x10b3080d10415c6122a7c,32,39),(0x25f581859e5115052bce8e,32,45),(0x13aa3ccb85f44b75093340,32,55),(0x9c62903ae1b8b15316724,32,59),(0x1d05957a10ede6327ba1bc,33,36),(0x150d92ec48cb6c483224,35,38),(0xec30ba72494e12ef60718,35,39),(0x46fe68d0cc1fdb41550ea,35,40),(0x3cfc40d4696b27c6227c,36,38),(0x1211396621c99d4edafc0,36,39),(0x2138af079d745270560e10,36,40),(0x1540187d906d965b53d914,36,41),(0x35dc939e21e9669f79720,38,45),(0x1f0b98c5928c2841e57f1,38,54),(0x1a24edabd81fd86b9dc57,38,61),(0x997afbed3c39a65142f66,39,45),(0xa1f476a714563c7760da,39,51),(0xf59c457c5c6edec4055ec,39,59),(0x22da9689d782c6e5e1e70,39,61),(0x5beded314a2c67fb4818e,40,51),(0x9dc5234b855eb3dc5bf79,40,55),(0x5a918dac6d09e60dfe57e,40,57),(0x1524053df4ae39d92015ff,40,59),(0x97b26f5bfb8b4391b2a2,40,60),(0xc4b802c49e11896c8e47c,40,61),(0x16f86886b0006e547ce1ff,41,49),(0x2ae301ea97bacf75a5f85,41,54),(0x63ef75eedb5bbbfe54dc1,41,57),(0x99db23005d722fafdedfa,41,61),(0x5d164f78379e6d3f69d5a,42,45),(0x3a6b60aeadc4c03acd6aa,42,54),(0xf24c8af761e8480e65555b,44,57),(0x5e1362943217c789f66230,48,49),(0xf72b806e1a4bb6c5f01c68,48,54),(0x1529eb97bf5ad3ae3a79778,58,58),(0x170034f2b5df5dd8602b1a,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3662 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3662

namespace W113Vega13.C00.N3663
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3663
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3663.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x3229084676625a91df0,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩,⟨2,0xc518b2961c3898c5f2,0x1100100121100,[.raw 2 0x17df75f 8 0x12b020c04013402]⟩,⟨2,0x4d024dc274e074936a,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0xefbf4c26f13b41c072,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,0x1a1ff0db7ab40eff7ca,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1f940f196845794a46,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x458d087c4bff6a84c2,0x2101111000,[.raw 2 0x3fdd57f 8 0x13b020138020b04]⟩,⟨2,0x1d3ce2242bbc3d5e880,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13b02013a02]⟩,⟨2,0x1116daadc77f31d1264,0x1002010101110,[.raw 2 0x1ff7757 8 0x12f02013c020a04]⟩,⟨2,0x450028c5b43d470db0,0x1001010101210,[.raw 2 0x1f77777 10 0x12f02013c0133013006]⟩,⟨2,0xf778dc3d0cea7df48a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x1b82cf425b3680b0d32,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13a02013b02]⟩,⟨2,0x548335e872fbe901ec,0x1112010000111,[.raw 2 0x15f7fd5 8 0x138020b04013b02]⟩,⟨2,0x75ae73702c4730bf5e,0x1110010001112,[.raw 2 0x15f7f57 14 0x13a02013c013b0138022402230a]⟩,⟨2,0xabc148678d265a410,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380132012b06012c02]⟩,⟨2,0x3f3d1c7e6a6583ead4,0x1002101111000,[.raw 2 0x1fdd57f 10 0x132020138012c012b06]⟩,⟨2,0x14b552df984176f3fe,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x203f229e8de71932604,0x1010110201100,[.raw 2 0x1dd7f5f 29 0x137022404193c0a3a053605310a2f0f2d0a2b46230a1d081902132817]⟩,⟨2,0x128464f0409a3368f70,0x1010210101100,[.raw 2 0x1df775f 10 0x137022404013c020104]⟩,⟨2,0x175ffea52fcc70730f8,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x1d257888470c0e8443c,0x110101010201,[.raw 2 0x35dddfd 10 0x13c0133013006012f02]⟩,⟨2,0x147be392b742ba6f32a,0x1011011000211,[.raw 2 0x1d75ff5 8 0x138020604012b02]⟩,⟨2,0xa2688b5d5ef915edd4,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201380132012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3663.length) := [(0x3475535b117d7dc1e80,12,17),(0x3e6aa2c6a2119c6db16,13,45),(0x1e8a823f535a33aedf8,13,49),(0x4dc0f6a414e9124af74,13,58),(0x69b52ec5518c5b20b2e,13,59),(0x17a23a6ff1dadf865a0,15,57),(0xedf139a1d3a0cb6e6c,16,33),(0x1c27e2adbe036c40270,16,46),(0x2ddaf71a077778edad8,16,48),(0x5d54a15ed85b126021e,16,57),(0x1c07bc6176ffda5b8be,18,60),(0x3367592805c145fe24,19,60),(0x5a5467ef68e62068004,21,36),(0x766425244559bd4f030,24,34),(0xb54afa0c683054e18b8,24,35),(0x36cfcbc1fda8abc626,24,55),(0x4053ce7d929b0e53060,25,29),(0x10484e991d916752c00,25,35),(0x2ad77b14684594ab8,25,40),(0x1be33bb9d5c118a5b06,25,58),(0x1b1e0356ca9fd3bb784,29,33),(0x42ce953c212665df2e8,29,43),(0x221ea25feb25a6d616a,29,45),(0x1dc3b058a8f2341923a,29,52),(0x3b832aad602be25c9fe,29,60),(0x1d6a842eec15fb4e448,30,57),(0x72b634cc9f45adcdcf0,31,36),(0xdec56783ae6b34a68a0,32,36),(0xa7451e4cffb89e9960c,32,45),(0x279dc01404fc1eefc00,32,57),(0x4e83f6d214c41ae82e0,33,34),(0x436578cf4c2e44e7af4,33,35),(0x2adacc6e6c1ed5c60de,33,45),(0x20a91b2e28715ad32938,34,51),(0x49a0ccadb55bbadf158,35,60),(0xd90318885cdb77ca62,36,40),(0x163a27e7fbd4dd4b2680,36,48),(0x2525e09c6f1174c659aa,36,52),(0xb204de07b21b562991,38,45),(0x3088d9a9678201447d,39,45),(0x7844c1add250241523,39,59),(0x28705320b2ce824dc0,39,60),(0x8f917d761a2b559d3a,40,48),(0xdcdc6927d4312f515c,40,49),(0x42cd5d8358575b884e,40,51),(0x835ae2a412f7c2e713,40,52),(0x2e012d04bb613e775d,40,59),(0x13de509f384081248e80,43,43),(0xb1834e167c4f6fd951f,43,47),(0x22de0c3ad0b70a4cbec,43,48),(0xd614738104dda3cddb0,43,56),(0x7a6986d40a34109eb6e,44,48),(0xacbb4ed6e490794d91e,44,52),(0x18c6661e0e38b7668846,44,57),(0x11f13311b5d2d990304,45,45),(0x775a2acc29bb561bf3b,45,54),(0x4a32aef32b9e773c8a6,47,47),(0x112e561a08a7f73f4182,47,54),(0x18d916cf9ee4e9593c7f,48,49),(0xe429d6f14b7d6ee3ae5,48,54),(0x95992889b522baefe7,49,57),(0x1f8034fdffb7ac1d1e7,51,57),(0x17489690b3ef627302d,54,56),(0x3303bcc573cb0bdd4cf,54,58),(0x44493e9f75b985aef31,55,55),(0xb6aba182336c50f1ef2,55,57),(0x1144197c4cc782f092a0,55,59),(0x5124982abc9ab51ef6,57,57),(0x170fb7e36669a044a0ca,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3663 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3663

namespace W113Vega13.C00.N3666
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3666
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3666.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x2d25c1d7f78f41a15971b16e,0x1002010101110,[.raw 2 0x1ff7757 12 0x12f02013a012e012c020c08]⟩,⟨2,0x725ff1a0786b111e9ea3b4,0x1100100120100,[.raw 2 0x17df7df 8 0x13b020134020304]⟩,⟨2,0x255faf12d0bcdde17cba038c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x9c4a3f353d3d9f583c20ee,0x1100100210100,[.raw 2 0x17dfddf 18 0x13b02013801320131012d012c022402230e]⟩,⟨2,0x2c2f74e0e400d0418105a270,0x120101100,[.raw 2 0x3fdf75f 22 0x13c02012a01290128012701261421141a460d01af11]⟩,⟨2,0xe4cb5179c995b37fb742fac,0x210101100,[.raw 2 0x3ff775f 23 0x13c0219381936193001270a21161d1412140d0a0c5013]⟩,⟨2,0x106b96ad7020605dd8e98752,0x1000210101100,[.raw 2 0x1ff775f 24 0x13c020c04012a01290128012701261421461d141a01af11]⟩,⟨2,0xc305d6f1107b2c66979b3f6,0x110201100,[.raw 2 0x3fd7f5f 29 0x13c026430322d012a02de231220281d26163a1314120a0e4e0d02a717]⟩,⟨2,0x3686858974a3751f299941ec,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13c020c04012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x17406e94e3acd07d531ec2a6,0x110101010201,[.raw 2 0x35dddfd 12 0x13a0133012e020c08012f02]⟩,⟨2,0x5bef4c359c6aba854202214,0x1020111001,[.raw 2 0x3f7f57d 32 0x131024b3c193b193a7d36193001af2d0127042602ac24460e5a0d320c02c519]⟩,⟨2,0x7de6c2b09a54127b1b738ce,0x1010110201,[.raw 2 0x3f775fd 27 0xa3c0f3b053a143914310a2e042008190211060e1e15012d020c04]⟩,⟨2,0x3befcf49c347beea90a5b34,0x1001010110201,[.raw 2 0x1f775fd 25 0xa3c0f3b053a0a380a370a31142e0c190211060e1e15012d02]⟩,⟨2,0x20c6375c2290d87910554a08,0x1001012110001,[.raw 2 0x1f775fd 12 0x13a01330131040c08012d02]⟩,⟨2,0x547be4e3925a9e3ad1bc8b0,0x110210001111,[.raw 2 0x35f7f55 14 0x12f012e012c022408013a020c04]⟩,⟨2,0x6b4b7e1fa4ac2fd0be21412,0x1110101200110,[.raw 2 0x15ddfd7 37 0x1af3b4b3a4b364b3003f42d092a062901962404a6231e1d28150a0d058a0c04bf1b013102]⟩,⟨2,0x4b7f555721ca319d53113ac,0x1110101020110,[.raw 2 0x15ddfd7 25 0x53c0a3b053a053805300f2d02210219060d0a0c0f15013102]⟩,⟨2,0xb4fc97a46978396c2a67da,0x112010000111,[.raw 2 0x35f7fd5 10 0x138012c012b06013202]⟩,⟨2,0xf3ef211682ef916b1b8b37b,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a020133020c020306]⟩,⟨2,0x18dd59baddba16827d1e6799,0x1102111000,[.raw 2 0x3f5f57f 15 0x13a01320131012d02090133020c04]⟩,⟨2,0x3c40f898e410c74f990fdf3,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a020c040133020304]⟩,⟨2,0x63ec1a9e9cf2b142b93e3f5,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x31ffc315b082740d6fabd46,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x4adce5a8c642ebb9c6d8f42,0x1112101000110,[.raw 2 0x15ddfd7 23 0x53c053b053a0537052f0a2d061d040e1e0c0f13013102]⟩,⟨2,0xa85727f8bee58a3815b3a,0x1011011020011,[.raw 2 0x1d75ff5 8 0x134020c04012b02]⟩,⟨2,0x1011556c9ffc33e1ae4bcce,0x12010000111,[.raw 2 0x3df7fd5 8 0x139020132020b04]⟩,⟨2,0x16a11d36ddbb65738f5f5f48,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13802012b020604]⟩,⟨2,0x399da9447dd707c377ede84,0x111021010011,[.raw 2 0x357ddf5 27 0xa3405310a2c0a2b0220021e021d021b021a0a0d2315013c020c04]⟩,⟨2,0x3fb3a6bfb636cc914b4f5f2,0x1102101111000,[.raw 2 0x17dd57f 8 0x132020b04013902]⟩,⟨2,0xae25120b31902d04d6282ac,0x112101010001,[.raw 2 0x35dddfd 12 0x13a012e012c020c08012f02]⟩,⟨2,0x41bfa28ec7c66c39f93237e,0x1011211000011,[.raw 2 0x1d75ff5 12 0x1380132012c022408012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3666.length) := [(0xbbb1380edf7bbf547c854a4,3,38),(0x2a63359e3f00e3b2a3915a7a,12,38),(0x2493509ec37be87e6bc63b7c,13,13),(0x7bfaf5a2cbcf2f4fb767c1dc,13,14),(0x24b9cb5aad6aedac2700e654,13,18),(0x12add4b6bfbb6d8c76db26d0,16,33),(0xd9220b51e87f4f4b2d89c8c,17,19),(0x26d6e709a7001d6d8874e48,18,32),(0x1ab89d050e0cc822bb023c8,18,38),(0x2889b0eed7898446b626bab8,18,48),(0xa4bab43eaae6481507af120,19,48),(0xe73fa0f9e302d388c71d5e4,19,58),(0x2d48717bb7a709389a66138e,19,59),(0xfa2d269400bdacdd606c3b4,20,35),(0x49cd19b9e65ac1e028b5e82,20,59),(0xa716ff8e8d0bdfd0025f1f8,21,60),(0x38bce2f6d40ff963cd9e60,22,22),(0x72f02a53138e462b66bc8a4,22,26),(0x2583975f913ee542f8cb116,22,51),(0xe9df3c53db0315b28aac,23,25),(0x1431a26a0695acca5c8455578,24,35),(0x8dfc8eb3dcba2740088dd6e,24,59),(0x2d8799ee76eeee6a67ae736,25,40),(0x2ac4e9d5a9c53bba07290ee4,26,26),(0x45259d3db7c41eeacfed3d6c,26,35),(0x2c58481fa1fa3393ac0dd76,26,47),(0xd3238f4495f09d799b640ec,26,59),(0x11bb906aab21fcb235090410,29,29),(0x3563e9a7f7c1be7dacefa0c0,29,32),(0xee5f55886c4722ea180a34,29,39),(0x679b9175f87c7b1e00a6cc,29,40),(0x42aadc0eb528fad401ef9738,29,58),(0x1daaf4e52f93d1c1c86d60e8,31,51),(0x4069703a405bf2d6a94cf26c,32,33),(0x8e5c02b1359603d3ea1bfe0,32,36),(0x8fa6ab2f1faaecd573a10de,34,38),(0x32aac58a06ba12d2f36c2dae,35,38),(0x2ed4065962055f9632f64770,35,41),(0x6d27a99f9a5a4c681cd0626,36,40),(0x2498ab34b513f3645c14932,36,42),(0x675f17e8441a7ab718444bb,38,45),(0x1cefc6eb774be995f3d130d6,38,60),(0x62f115433867e46a2ba63fd,39,45),(0x4c9ee33254e69c6e6d607a2,39,47),(0x41822e808e237b1d7da56e2,39,57),(0x5da4067136740aa9ba8df6c,39,58),(0x763d37875643c4654afdd01,39,59),(0x51007377ed1b5b5e93f72,40,40),(0x9c5f5e4b2e9e981f93cb53,40,46),(0x11fc6cc6422ad61fc08bc59,40,48),(0xb1152dbeb90f870da8e561f,40,49),(0x1330ef9745b76f8a0a134a77,41,46),(0x14515d3be76d3c32010a943,41,50),(0x13ef93b641215e32e0df6765,41,58),(0x231828bd58bbe14edd58c2b,42,45),(0x2b42f2c3d8127c6c54b3c9e,42,46),(0x280c4a4d1c6a582a6579682,42,48),(0xd52e038beb833cfb781acc7,42,57),(0x2e16577f25043af5871f5b7,42,60),(0x9ab77081813bc572524430f,48,48),(0x10723fca6797c8424f65cb11,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3666 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3666

namespace W113Vega13.C00.N3668
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3668
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3668.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 41 → CachedRows.Data := ![⟨2,0x3a535bda5ba6a35770686ba,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201380133013206]⟩,⟨2,0x2a1780725dda3b950db52ca,0x1100100121100,[.raw 2 0x17df75f 8 0x13b020304013402]⟩,⟨2,0x4e9ef34b83bf35d59b87aba,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x146b71476e94edddf6e1ea2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13b020304012c02]⟩,⟨2,0x1fc86aefd16d51328de9a3e,0x1001010110021,[.raw 2 0x1f775fd 23 0xa3d0f360f3105300a22021d02190216040d1913012d02]⟩,⟨2,0x599f862eb2878e52793baa,0x1002100111100,[.raw 2 0x1fdf55f 17 0x13b013a01380232022f022e030d012c02]⟩,⟨2,0x13d50ba96774cabf5f96b9a,0x1001010121001,[.raw 2 0x1f7777d 12 0x131020c04013b0134012d06]⟩,⟨2,0x57974bc60f0fa168b41902e,0x1102111000,[.raw 2 0x3f5f57f 15 0x13a01320131012d02090133020c04]⟩,⟨2,0x3b5d6d98078efc086a8a85e,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13a020136012e012c020c02030a]⟩,⟨2,0x11eec1be10bb3099d6c2d38,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13a020138020b020306]⟩,⟨2,0x542e59f170406ea11fe3910,0x110102001110,[.raw 2 0x35dff57 12 0x12d02013a01330131040c08]⟩,⟨2,0x25d4ece0bf10d888e707d0,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0xd4cd14433278322148c094,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020a3d0f360f3105300a22021d02190216040d1913]⟩,⟨2,0x7d1cb436e5b9b06a402a1c,0x2101111000,[.raw 2 0x3fdd57f 15 0x13a01320131012d02090138020b04]⟩,⟨2,0x4075ef54bde685bcce0938,0x110201001110,[.raw 2 0x35fdf57 25 0x12d02053d0f3b053a143819361431052e0128061d06172815]⟩,⟨2,0x40dad74b614c1b04ca41884,0x1110100201110,[.raw 2 0x15dff57 16 0x12d0222020c06013a01330131020c08]⟩,⟨2,0x15f3d0b7c331e487e133862,0x1112010000111,[.raw 2 0x15f7fd5 15 0x138020b04013a01320131012d0209]⟩,⟨2,0x396189301613b8f94651a8,0x1110210001111,[.raw 2 0x15f7f55 14 0x136012e012c020c02030a013a02]⟩,⟨2,0x32f43a18660910db83df938,0x1011011200011,[.raw 2 0x1d75ff5 14 0x1380132012c022402230a012b02]⟩,⟨2,0x7e9300337151f8c166f578,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02013b020304]⟩,⟨2,0x46db95d73e4e23abdb204da,0x1001010201110,[.raw 2 0x1f77f57 29 0x12f020a3d053b0f3a0a39053805330a2e0a2d012832243223021d1919]⟩,⟨2,0x2a3a027f93629a9e2c6773e,0x110210001111,[.raw 2 0x35f7f55 14 0x136012e012c020308013a020c04]⟩,⟨2,0x1383add1e131a5223e4fb00,0x100200111100,[.raw 2 0x37ff55f 12 0x12b0201380132012c022408]⟩,⟨2,0x20e5d500693fc305ad47818,0x210110101100,[.raw 2 0x3dd775f 12 0x137012c012b022408013d02]⟩,⟨2,0x2f44f1400865e2307bc7a3a,0x1010110201100,[.raw 2 0x1dd7f5f 31 0x1370224040a3d053a053905330a310a2d052c0a2b1e23021d021906131e19]⟩,⟨2,0x1c4910178106ce641fa7758,0x1010110102100,[.raw 2 0x1dd77df 12 0x137022404013d0131012d06]⟩,⟨2,0xae369a35e9c6a6fb1881ec,0x1010110120100,[.raw 2 0x1dd77df 16 0x13b01370134022408013d0131012d06]⟩,⟨2,0x1f1146894c5cdc1403002c2,0x1101001020011,[.raw 2 0x177dff5 12 0x13d0201370134012b022408]⟩,⟨2,0x6bb4985b7a29ad721eead4e,0x1101001010021,[.raw 2 0x177ddfd 29 0x13d020a3a0a3905370a360a3414310530192d1e240a23021608102319]⟩,⟨2,0x17948d8b0548b9df9d86a4c,0x2101001010011,[.raw 2 0x377ddf5 8 0x13d020137022404]⟩,⟨2,0xadb3474b92fb528eb0c9b0,0x1101002010011,[.raw 2 0x177fdf5 19 0x13d02013a0237023301320131012d0424020f]⟩,⟨2,0x22daec4e09058397f8c3364,0x101201010011,[.raw 2 0x377ddf5 33 0xf3d053a053905360531052d052c052b0a24021f041d02180212141b0137022404]⟩,⟨2,0x2427d66adffbd906b9660a0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x37891cd0644bc2da9c033ec,0x1001010101210,[.raw 2 0x1f77777 12 0x12f02013a0133012e020c08]⟩,⟨2,0x2ffb9dd27d3d3364750cd42,0x100101111200,[.raw 2 0x37dd57f 10 0x1330132012b06013802]⟩,⟨2,0x21e095485bf08408ee7d58c,0x1110010201111,[.raw 2 0x15f7f55 27 0xa3d0f330a310a2e0a241e23021f061602120a101e0c2317013a02]⟩,⟨2,0x336bed65fcd3ab6965d59ae,0x1002010101110,[.raw 2 0x1ff7757 25 0x12f020a3d053b0f3a0a39053805330a2e0a2d0128021d1915]⟩,⟨2,0x102a20bb62d42953003d900,0x11011020011,[.raw 2 0x3d75ff5 8 0x13402013b020304]⟩,⟨2,0x6c48684c770f3f4852cfd8,0x1011011020011,[.raw 2 0x1d75ff5 8 0x134020c04012b02]⟩,⟨2,0x3dab66c5360ed033a5e4ee,0x110011000211,[.raw 2 0x35f5ff5 17 0x13302013b013a01380232022f022e030d]⟩,⟨2,0x43ac83e4cf458c63ee5366,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1380201330132012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3668.length) := [(0x4e3ec870a9d58923f145600,13,14),(0x71846600e7b0be8406c1280,13,57),(0xf9fb61f9cb53b8bac7dfdf8,13,61),(0x2cbb2adccac9929b3d81206,15,46),(0xc10e81e47805572dbaa022e,16,46),(0xd50e9ab36552adec80a8a02,16,48),(0x199d9af3a338ef66c80dc600,16,51),(0x7a1d7b0eb75fcdc29935054,18,48),(0x38f07744c936035ec1cb3e2,18,58),(0xcbe954b9deccdc301125c46,19,61),(0xd0bd82893b229fc6d3135a6,21,57),(0x1265df78d8432d24129c5d0,22,24),(0x12d0a855c1d54903e2255fa6,22,54),(0x108d012eae3fa333665a61c4,22,57),(0x3ac4fe69c385a4d3230f97d0,24,35),(0x702c564b018a5d65fd13422,24,54),(0x273e3e1b968653556976352,26,49),(0x69d78d296f0b603417454fc,26,54),(0x4231e4a52f9bc4d2c22b002,26,59),(0x1c2e63adfad2aed2dbb8a2,28,49),(0x132bf96aab6d5c7b6e8a25b2,29,51),(0x705b4843f2da18fa97e5bda,30,46),(0x7680fe529a3ef0161b3361a,30,57),(0x15249a727c822e8859964916,31,51),(0xba2beee88061d251c2d62c8,33,46),(0x406dd72a945aa9480a67fce,36,38),(0x66589620526e80a56a933e0,36,40),(0x598ec07cb9717a83838f0ee,36,42),(0xd47f75204ee6c77dc4793f,38,45),(0xedcccb5f384f81240af7c7,38,49),(0x16ff01013c63db3de0ae671,39,45),(0x181c04fb4a88d79ca548997,39,55),(0x107b7d6f05ae9c6e550ab53,39,57),(0xf1e4c585b0d57ef644d4aa,39,58),(0x1c91ef9d729fd9b26d0b5bd,40,45),(0x3fd809a7f4173fa264e083f,40,48),(0x6afdf9408ca912de90643d6,40,49),(0x13c2949f4ddde3433d2fedd,40,51),(0x23cd6933ca34e964e45b1de,40,52),(0x1310e3be0bb599943d7499d,40,58),(0x2cf9cc431e9140127dd76ef,41,57),(0x1b0e3e3243b801d51b48f26,41,61),(0x105c158a76400f443cc961e,42,45),(0x18b1fb2ae5b6a662b3fc67,42,48),(0x1d17bee3f6067ac585ba4aa,42,49),(0x30396e3a75acf8237c3279,42,54),(0x1398e130d3f769f09b6a36a,42,58),(0x22cedc46925225e68a1ed1f3,43,43),(0x7dd8e1cecd5369aae4be6e7,44,51),(0x2d9554a6561e94be2438500,48,54),(0x3e215601474af18a6e680758,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3668 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3668

namespace W113Vega13.C00.N3669
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3669
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3669.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x3a6335578c4ed158ccb1e90,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201380133013206]⟩,⟨2,0x2dc8d493489d6753428690c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13b020304012c02]⟩,⟨2,0x46b372cd6e60bd70ed0936,0x2100111100,[.raw 2 0x3fdf55f 12 0x13a012f012e06012c020c04]⟩,⟨2,0x7deac7f492580bb4aafd9c,0x1002100111100,[.raw 2 0x1fdf55f 17 0x13b013a01380232022f022e030d012c02]⟩,⟨2,0xfa26bf413dca6c3667d834,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d02013c0136013106]⟩,⟨2,0xf622dee26411a183473762,0x110102001110,[.raw 2 0x35dff57 12 0x12d02013a01330131040c08]⟩,⟨2,0x239be52415903df0371ac1e,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0xadb9790935385e87c3c962,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,0x422b50d3ad3403de0ff0dc2,0x1001010110021,[.raw 2 0x1f775fd 10 0x13c0136013106012d02]⟩,⟨2,0xbab44930f86519d5300276,0x1201110000,[.raw 2 0x3f7d5ff 14 0x13a020136012e012c020c02030a]⟩,⟨2,0x218347c8991ba2cab2ad4a,0x2101111000,[.raw 2 0x3fdd57f 15 0x13a01320131012d02090138020b04]⟩,⟨2,0x546b58bafac4ec4b97dd64,0x110100201110,[.raw 2 0x35dff57 14 0x12d022204013a01330131040c08]⟩,⟨2,0x8707155297a4efb69cf03e,0x1112010000111,[.raw 2 0x15f7fd5 15 0x138020b04013a01320131012d0209]⟩,⟨2,0x17a047b1f93005d97afa22c,0x1110100201110,[.raw 2 0x15dff57 16 0x12d0222020c06013a01330131020c08]⟩,⟨2,0x299b4e4da5db28c8e8b625a,0x1102111000,[.raw 2 0x3f5f57f 15 0x13a01320131012d02090133020c04]⟩,⟨2,0x2919093d9a4d3be0d4a9a2c,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a020c040133020304]⟩,⟨2,0x2a4db8cb72b3ec7c5bb4f36,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x2529bd3b013d2c114bcaa8e,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02013b020304]⟩,⟨2,0x20334c93d8e74aaaea09b52,0x1011011020011,[.raw 2 0x1d75ff5 8 0x134020c04012b02]⟩,⟨2,0x799edaff17ec4394fe00f0,0x1112011000011,[.raw 2 0x15f5ff5 12 0x12c020c04013a012f012e06]⟩,⟨2,0xdcad704f214a42b4e8d046,0x1001010201110,[.raw 2 0x1f77f57 16 0x12f02013a012e012c02240223020c0c]⟩,⟨2,0x34e938138ec37c6289d9c54,0x110101010201,[.raw 2 0x35dddfd 12 0x13a0133012e020c08012f02]⟩,⟨2,0x27de6b3c433ec1f453b472a,0x1002010101110,[.raw 2 0x1ff7757 12 0x12f02013a012e012c020c08]⟩,⟨2,0xd2b6a98d5b50dcf8cdc234,0x1001010101210,[.raw 2 0x1f77777 12 0x12f02013a0133012e020c08]⟩,⟨2,0x17d4e3fab0b8d2aacc4dad6,0x110210001111,[.raw 2 0x35f7f55 14 0x136012e012c020308013a020c04]⟩,⟨2,0x1ab5b44a6adb844bdea092e,0x1110010201111,[.raw 2 0x15f7f55 12 0x1330222020c020308013a02]⟩,⟨2,0xa366c63368e7991a3c01672,0x20110101100,[.raw 2 0x3fd775f 6 0x13d02013c02]⟩,⟨2,0x1656b22148f3d5aa88ad0a2,0x112101010001,[.raw 2 0x35dddfd 12 0x13a012e012c020c08012f02]⟩,⟨2,0x92b7f7bec4f6e22bf4038a,0x1121001010011,[.raw 2 0x177ddf5 6 0x13c02013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3669.length) := [(0xb5a085699673b97aa413f38,3,13),(0x189e457acd568c69d871764,13,29),(0x6ff5d82d176b60bb4322220,13,46),(0xc6136aeab602a986e8661a6,13,56),(0xbaa4209d91a4dd68a45d5d2,13,60),(0x5ec679e308fc59e7e9eb52,16,46),(0x6455910a0864e9bd545a33a,16,48),(0x37b35bc40d0192feee7b932,16,51),(0x288bfd264077f225c6ed248,18,32),(0x583a79a839b2196c5f558e,18,38),(0xf98c3ae650450002d7192f0,18,48),(0x7170b70e24b22cec4e5568c,19,59),(0x23c597b3ec7586648ea4c58,20,59),(0x57f4ec5b824bd9bf0cb48cc,21,36),(0x8d4d6fa98b01b43e452072,21,49),(0x2a9d3075b7a213a796b2624,21,54),(0x1ae0bac1d15df8972d80250,21,61),(0x29a384a8292286a972cc464,22,24),(0xb5ad6d13b0728518cea848,22,43),(0x5d176f2db8f8e98f34a161a,22,61),(0x7a21b01f0e7c70986996218,24,34),(0x3a680243f7a212228a20e108,24,35),(0xf4fa7ebe86ae41606ede7c,24,60),(0x75a0af5e4cf3c6013f0eb4e,26,49),(0x9b7254435f909c4b51a028e,26,59),(0x1a9dbca42291817577e618,29,33),(0xde14fbeb987a636b52c25ec,29,51),(0xaa9da655cba3100e3227b7e,30,57),(0x20c7ff2d4d9f222f33d5abc,31,46),(0x23d61aa3c7270308040c318,32,34),(0x2b48c55a9730bbb9736771b0,32,36),(0x1d12265d2b49a0c32a32720,32,49),(0xeccc0ae58ced933cc3b810c,33,36),(0x16239e3f3897077a4a3f0e,33,40),(0xfe202faff65766ff6d4892,33,45),(0xbd7ee539d88617236bdd71a,33,46),(0xa4592a801a2140736b5f3e,35,40),(0x3a6caaba2e7a1fb034acb5f8,35,61),(0x23526435406fca55fd51c4e,36,40),(0x6be959bbc560b5f6c75856,36,41),(0xc7dcef2612243b81f03ace,38,45),(0x179660303e48956478c14d8,39,45),(0x23b770428772ad2d09af35,39,57),(0x37cfbe83f0a9fa4bedafba,40,46),(0x4d845c0fc6e481ec739392,40,48),(0x21f1a98f991eee5823239b7,40,49),(0x47b9762f1a7a0817eba1fe,40,51),(0xd92b6a3cbd2a8514d503f4,40,58),(0xad31942c1a8bd09ebee794,41,49),(0x67a7df85875f68449d6d37,42,49),(0x5e3613c7a713a99fc1c771,42,57),(0x3d6633a7b1c15f3dddc2bc,42,58),(0xd22e4fcb13eb625827d597e,43,43),(0x2675c84782262169b357477e,44,51),(0xb04c10614389d1014933e30,47,47),(0x14bab2b6f0a728d1f028bd09,48,54),(0x117cc3cf72ef09b25343872,49,49),(0xae894bcdb8a1ca185134019,51,57),(0x47705277da37e79225fc557,54,54),(0x579de697f85be730f0878b8,54,57),(0x173dd11279612cbb6d6771a,57,57),(0x23fa6e0f6efa0225034ec283,58,58),(0x1473e916cffcc25647db826a,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3669 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3669

namespace W113Vega13.C00.N3670
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3670
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3670.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x50f4e40,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x81aa6a7,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩,⟨2,0x1b4d22b,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x781bb3,0x1102111000,[.raw 2 0x3f5f57f 15 0x13a01320131012d02090133020c04]⟩,⟨2,0x1c5e2e,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,0x4060e36,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a020c040133020304]⟩,⟨2,0xa9f0fa,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x2f94f9d,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13a020138020b020306]⟩,⟨2,0x1481905,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13a0201380224020b020308]⟩,⟨2,0x2641bfb,0x110210001111,[.raw 2 0x35f7f55 14 0x136012e012c020308013a020c04]⟩,⟨2,0xdbad8c,0x110100201110,[.raw 2 0x35dff57 14 0x12d022204013a01330131040c08]⟩,⟨2,0x16a5491,0x11011020011,[.raw 2 0x3d75ff5 8 0x13402012b020c04]⟩,⟨2,0x3c8abf,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x9ec23e6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2d5673c,0x112101010001,[.raw 2 0x35dddfd 12 0x13a012e012c020c08012f02]⟩,⟨2,0x57d834e,0x1002010101110,[.raw 2 0x1ff7757 12 0x12f02013a012e012c020c08]⟩,⟨2,0x548e113,0x1110010201111,[.raw 2 0x15f7f55 12 0x1330222020c020308013a02]⟩,⟨2,0x11454b9,0x1001010101210,[.raw 2 0x1f77777 12 0x12f02013a0133012e020c08]⟩,⟨2,0x2470985,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x36c2aa1,0x110101010201,[.raw 2 0x35dddfd 12 0x13a0133012e020c08012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3670.length) := [(77193,0,0),(0x260a1,0,1),(0x26064,0,2),(0x25ca6,0,3),(0x25a41,0,4),(0x25ce3,0,5),(0x25dc8,0,6),(0x25e38,0,7),(0x25ddb,0,8),(0x25db1,0,9),(0x25cdf,0,10),(0x25cd6,0,11),(0x25cf1,0,12),(77470,1,1),(0x25aae,1,2),(0x26028,1,3),(0x26396,1,4),(0x25cc4,1,5),(0x25b3f,1,6),(0x25e11,1,7),(0x25c63,1,8),(0x25c68,1,9),(0x25cbb,1,10),(0x26080,1,11),(0x25e34,1,12),(76723,2,2),(0x25b6e,2,3),(0x26263,2,4),(0x25d76,2,5),(0x25f7d,2,6),(0x25cb1,2,7),(0x25e9c,2,8),(0x25ea3,2,9),(0x25ca7,2,10),(0x25df0,2,11),(0x25dc1,2,12),(76694,3,3),(0x25c5f,3,4),(0x25b16,3,5),(0x26171,3,6),(0x25e53,3,7),(0x25ffc,3,8),(0x25fdf,3,9),(0x25acb,3,10),(0x25d0c,3,11),(0x25cdb,3,12),(76952,4,4),(0x25b38,4,5),(0x25d29,4,6),(0x25f7f,4,7),(0x25d57,4,8),(0x25d95,4,9),(0x25c0a,4,10),(0x25db7,4,11),(0x25cec,4,12),(77529,5,5),(0x25f6f,5,6),(0x25d12,5,7),(0x25e86,5,8),(0x25e6b,5,9),(0x25dd4,5,10),(0x25c31,5,11),(0x25d38,5,12),(77188,6,6),(0x25ce0,6,7),(0x25bf4,6,8),(0x25c47,6,9),(0x25f9e,6,10),(0x25d47,6,11),(0x25deb,6,12),(77546,7,7),(0x25d2c,7,8),(0x25d14,7,9),(0x25d06,7,10),(0x25e6f,7,11),(0x25dad,7,12),(77374,8,8),(0x25cbc,8,9),(0x25eb3,8,10),(0x25d8e,8,11),(0x25dca,8,12),(77381,9,9),(0x25ec7,9,10),(0x25d98,9,11),(0x25db9,9,12),(77485,10,10),(0x25bf1,10,11),(0x25d1d,10,12),(0x9e43b294,10,36),(77622,11,11),(0x25d5c,11,12),(0x64e58885,12,12),(0x3f33a3d1,12,13),(0x3da04a66,12,46),(0x2128d6cd,12,47),(0x96da81b,12,49),(0x21bbc7f0,12,56),(0xadb4928,13,29),(0x1a5c863e,13,34),(0x98ff85b,13,44),(0x2a640d42,13,59),(0xa107f66,14,59),(0x103dca63,15,36),(0x3423de5,15,59),(0x3c9e26b,16,25),(0x42ce94b,16,48),(0xa947ca2,16,56),(0xb981c6b,16,57),(0x5a8a766,18,48),(0x17b5fe5a,24,34),(0x12ab8633,24,59),(0xa1761ef,25,34),(0x11969c50,25,44),(0x8a3217b,29,35),(0x217bba9f,29,36),(0x106f5212,29,51),(0x5e04c1e,32,36),(0x548d657,33,36),(0x77b3efc1,34,51),(0xcd9ed765,35,46),(0x292df54e,35,49),(0x1caf01c4,35,54),(0x589325,35,56),(0x1e98d707,35,57),(0x35f0905,36,40),(0x24d0cb5,36,41),(0xba690924,36,46),(0x44cc156c,36,48),(0x20c9ad30,36,49),(0x56c37ce6,36,52),(0x64516571,36,59),(0x8feda4,40,57),(0x35a19629,43,45),(0x4812c4e0,43,48),(0xc68edd9,43,56),(0xdfef73,43,57),(0x5e8806e0,44,46),(0x272c63b5,44,48),(0x133830ce,44,57),(0x2875e5f8,44,59),(0x1f00bdfe,45,45),(0xb13e037,45,46),(0x4036e95e,45,51),(0x3338212,45,57),(0x2370decd,48,49),(0x1f79680e,48,54),(0xe70e9f9,49,56),(0x97c1082,49,58),(0xc711f4e,49,59),(0x1e180aa3,51,54),(0x1ca0c07e,51,59),(0x1270db6a,54,54),(0x1ffdd38c,54,59),(0x3f59fcfb,55,59),(0x1d9a5b74,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16696,![8,40,-2,2,29,-29,-14,19,-5,-5,-25,30,2]),(0x3a35f2,![1,-1,3,2,-2,-1,-4,3,-1,-1,2,0,0]),(0xf22e884,![1,-1,-1,2,1,-1,1,-1,0,0,1,1,-4]),(0x16f023,![28,15,16,-8,11,-40,-23,26,-6,-6,-11,36,3]),(0xbf572,![7,1,-35,-40,14,-12,27,1,16,16,-18,-1,-2]),(0x7eeeb,![25,-32,-28,23,40,11,-11,-8,-7,-7,8,9,7])]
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
theorem conclusion : AffineWireTree.Solves t3670 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3670

namespace W113Vega13.C00.N3674
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3674
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3674.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x5816eaf04696,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x53bdefc08c4fc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x557404dad783c,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x67b6ef5a4517e,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩,⟨2,0x90792572fa3b2,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013c02]⟩,⟨2,0xf9c18581ab3a,0x1001010100112,[.raw 2 0x1f777d7 6 0x13502013c02]⟩,⟨2,0x27d8e6e1d19bc,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,0x1ab8adb3b7ee0,0x110101012001,[.raw 2 0x35dddfd 6 0x13c02012f02]⟩,⟨2,0x4cb213c00da1e,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x38f45750c7d8a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0xdc396464acee,0x112010000111,[.raw 2 0x35f7fd5 10 0x138012c012b06013202]⟩,⟨2,0x1c3902854236c,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380132012b06012c02]⟩,⟨2,0x49b714fa85db2,0x110010002111,[.raw 2 0x35f7fd5 6 0x13b02013202]⟩,⟨2,0x2533e77761c1e,0x1012010000111,[.raw 2 0x1df7fd5 10 0x138020132012c012b06]⟩,⟨2,0xf1ceb302f4b6,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201380132012b06]⟩,⟨2,0x2359d57db87d2,0x101001010211,[.raw 2 0x377ddf5 8 0x13a020137022404]⟩,⟨2,0x442a4a24d5cec,0x1010110101200,[.raw 2 0x1dd777f 8 0x137022404013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3674.length) := [(0x534bf4a5a11ea2,11,56),(0x577e825d4cdc,13,29),(0x12fa6224b31d14,13,47),(0x3272c39c36132,13,49),(0x2723127434d98,13,54),(0x6b1426ab4af14,13,56),(0xefe9ea8569e98,13,57),(0xa8a91754e3edc,13,59),(0x11440db424448,14,54),(0x1868d5617208,15,49),(0x2d58b3e102a7e,15,60),(0xeb6bae7a96fac,16,56),(0xb0f79c60f3c64,21,55),(0x19d9e24c1eaa24,22,54),(0x4381046ff2f90,24,29),(0x31cf209a4602b0,24,34),(0xfe9ca19fa7b98,24,57),(0x200820c13ed5c,25,29),(0x3192ebc765be,25,39),(0x7556908b8fe84,25,44),(0x111f18f6f4f4e,25,59),(0xe65e8e31aa48,29,29),(0x1899ea2b51cd0,29,44),(0x6acb0ae9355dc,29,47),(0x5fe3f32c46fec,29,49),(0xbc2e3df91037a,29,50),(0x110992227c260c,29,52),(0x12b0204525832,29,56),(0x6f9e3bc540614,29,58),(0x1305a6d0b42abe,31,54),(0x587e2153c5620,32,45),(0x287861fae3ba5a,32,54),(0x53c54e2aa1536,32,60),(0x86afb3571f20c,33,54),(0x14fdce16b5d8fc,33,59),(0x575637c399667a,34,58),(0x1a015468a5b0f4,35,55),(0x9f1b3489806ec0,35,60),(0x318cf09dd754c,38,45),(0x198f869de6ebe,38,49),(0xb99724046a0,38,54),(0x396697bff679,39,45),(0x1022b25648498,40,49),(0x79484594cf38,40,54),(0x2e7238e4f78c4,40,60),(0x1c1e4c0bdc3575,43,45),(0x44b0ee4aa2449,43,47),(0x185cadca7e39dd,43,56),(0x2ca872854bddc3,44,45),(0x180e2e0557ae5f,44,52),(0x2b1f477785977a,44,56),(0xbba9caeee34e9,44,58),(0x131d254bd3c246,44,60),(0x1638144eaac15b,45,45),(0x1d0c34f31963f,46,57),(0xd6da94d80b7e2,46,59),(0x362d04b9abedea,47,47),(0x145859b74138c2,48,55),(0x284d0803382bc1,48,57),(0xc91cc3819ee19,48,59),(0x13d094c8de697b,49,49),(0x2b026ce666f965,49,54),(0x3034aaa5421931,49,55),(0x1d84dd17e12d0f,49,60),(0x4102403c3fd44,50,55),(0xe3b48607d667a,52,54),(0x18442fcc6a01f,54,59),(0x939605122a891,55,60),(0x131e994fd44152,56,57),(0x12e0add937f927,56,59),(0x265148ec356a09,57,57),(0x442e833302dbf3,57,58),(0x1d6d1303a7c821,58,59),(0x19e243382771d6,59,60),(0x3287bd2f37b887,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3674 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3674

namespace W113Vega13.C00.N3675
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3675
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3675.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xbf51e25726b631714,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1f0ed6940636f2e724,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x27964eb82b524dd2e0,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x1476ba93d379184430,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩,⟨2,0x113092e4a3f89d92ec,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,0xc42a70ffb2cc78414,0x1001010200110,[.raw 2 0x1f77fd7 29 0x13c0205320531052e0a2d01282824322304210220041d021c14002819]⟩,⟨2,0xdc9292f30c6e4340,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x4678af445a67766d0,0x110101011201,[.raw 2 0x35ddd7d 8 0x12e020604013c02]⟩,⟨2,0xbbec17558c6f33fa0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13c0132012e06012c02]⟩,⟨2,0x1724a7a5c9a6f89074,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x21488bab407fabbdb4,0x110010002111,[.raw 2 0x35f7fd5 6 0x13b02013202]⟩,⟨2,0xe57d4d72f6148f78c,0x112010000111,[.raw 2 0x35f7fd5 10 0x13c012e012c06013202]⟩,⟨2,0x2f5d29d8e698706590,0x1001010100210,[.raw 2 0x1f777f7 8 0x13c02012e020604]⟩,⟨2,0x25945c0a4210a8808,0x1012010000111,[.raw 2 0x1df7fd5 10 0x138020132012c012b06]⟩,⟨2,0x232225883d5dbb74bc,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x168f7254eeb81b05fc,0x101001010211,[.raw 2 0x377ddf5 8 0x13a020137022404]⟩,⟨2,0x1c09dbcc79f257a4c8,0x1010110101200,[.raw 2 0x1dd777f 8 0x137022404013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3675.length) := [(0x1829fa81bbf8c61980,3,13),(0xd4600eb31fb25d389c,11,56),(0x4ef38832f277ed4f74,13,56),(0x92d552cdb5278cadd8,13,57),(0x164699a4ac98cef254,13,59),(0x677ea216e2961f3e8,14,56),(0x757df690e8d7cf1e2c,16,56),(0x18a376da7c086c226c,20,49),(0x30d2eab8e4994a0608,21,36),(0xf931971988c3406b8,23,29),(0xf034dad9d829551dc0,24,34),(0x17fcb76a0243c755a8,24,35),(0x210e0de365087379bc,24,49),(0x1a95a725d9dab5c904,24,60),(0x2ee4d13a4e697fd90,25,40),(0x3ef89fa16125d39bbe,25,45),(0x27f48259ea67a1d318,26,57),(0x14fcb0c8e04b95a11c,26,59),(0xde1433bf01efcf80,29,29),(0x23771772a844fb638,29,36),(0x5f9b4f5c5b71812284,29,46),(0x58e02ef0fcb93fc898,29,50),(0x7b4bd52fe4670635ac,29,52),(0x6033f5c63678c3f574,29,58),(0x63d666841d03e58d38,30,36),(0x651c2d60c2b29cde,30,45),(0x7043139d44444f618,31,36),(0x15f42b9549a37e6bea0,32,36),(0x15d3467d04a8212df8,32,55),(0x2f389cdff6f4768520,33,57),(0xe445f691c4f9b28c40,33,59),(0xf3b09b6617ec78e768,34,46),(0x863a1e8dbd6a900800,34,51),(0x14786cc30f4bb1559d8,34,58),(0x7f5ca5c187feb80b4,35,38),(0x57a88164d7e9fc21f8,35,55),(0x91d2410a18f8890d8,36,42),(0x127022180e4014b1be,38,45),(0x4a398d3b992a64986,38,49),(0xe148b2d1d968c34fb,39,45),(0x2a97708310f03e0eb,39,48),(0x217fea29f8e46422,39,50),(0x2bb9b48dc0747a2a5,40,48),(0x161ddcfa26febe0bac,40,49),(0xd10a036d04cb59e78,40,56),(0x499d7bfb3b5618d01,41,45),(0xa058434621cf4988,42,56),(0x2afce7cf1bc560c7db,43,45),(0x8d5dc5207a4b5839a0,43,48),(0x4014a4fedb54ef87ec,43,56),(0x7ba8c938c62a97f13c,44,52),(0xb082f9bfa3e667e13a,44,58),(0x7e42c33bd7ca386f32,45,52),(0xb3bec0c86c76db8105,45,54),(0x3615cff3b8b7e24215,45,60),(0x19de59cbb27a4d11fde,46,57),(0x94fb84fca62f5bdbe,46,59),(0x32c000b4f07fb8a228,47,60),(0x6f8e9f123ae5ae4a64,48,49),(0x860830c9cd465511c,48,55),(0x66c36f66da69206892,48,57),(0x6eacd41e68ccb6c333,48,60),(0x719ad987ee99f9b8de,49,52),(0x10a8b680fd90c7b8fd8,49,54),(0xcbcbae2b1392deb4c8,50,57),(0x131c448ac2acdff2916,50,60),(0x70ee5ff0c72ae41b54,51,54),(0x9128bd047f52578ed6,54,56),(0xef305382ad83158da4,56,59),(0x73856472588445f9dc,56,60),(0xcfe2d24022afa13d98,57,57),(0xe37e737b03fb93dc1c,57,58),(0xbcaf4397a2ab42d41c,58,59),(0x10918ef9a591a205588,58,60),(0x3021de7ef9e6dde4e4,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3675 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3675

namespace W113Vega13.C00.N3677
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3677
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3677.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xaf7f1e66f33e43ec8,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013c013b012c06]⟩,⟨2,0x8081a817cf63dbfcc,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13c013b012b06012c02]⟩,⟨2,0x108a4d889c115b7b88,0x100100121100,[.raw 2 0x37df75f 10 0x12b02013c013b013406]⟩,⟨2,0x6e9b8d35b6622862c,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x79354bb3481496f0,0x1001012110001,[.raw 2 0x1f775fd 12 0x13c023b0133013108012d02]⟩,⟨2,0x42555fb753a5d9834,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380132012b06012c02]⟩,⟨2,0xb4f8ce63fa5649f34,0x1110010002111,[.raw 2 0x15f7fd5 10 0x13c02013b0131012d06]⟩,⟨2,0x9fb08d75cc5fbb118,0x1112010000111,[.raw 2 0x15f7fd5 12 0x138020b04013b0131012d06]⟩,⟨2,0x3bb3a086210e6699c,0x1101112000,[.raw 2 0x3f5d5ff 10 0x13b0131012d06013c02]⟩,⟨2,0x10430acec116af00,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0xedd0b9ee486b78c2c,0x110101002110,[.raw 2 0x35ddfd7 10 0x12d02013c013b013106]⟩,⟨2,0x1096143f8fc0f090d8,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f02013b012e012c06]⟩,⟨2,0x5c7043c22818752dc,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13c013b012c06012b02]⟩,⟨2,0x6115f38a188f2ebc4,0x2110010001111,[.raw 2 0x35f7f55 6 0x13c02013b02]⟩,⟨2,0x94fa88b14b1011234,0x110101010201,[.raw 2 0x35dddfd 10 0x13b0133012e06012f02]⟩,⟨2,0x34710b53ad9d19b8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x638431271b3cec74,0x112101010001,[.raw 2 0x35dddfd 10 0x13b012e012c06012f02]⟩,⟨2,0x2a7095d678379692c,0x1011011000211,[.raw 2 0x1d75ff5 8 0x138020604012b02]⟩,⟨2,0x6f591c98277fc4cdc,0x1010110101200,[.raw 2 0x1dd777f 8 0x137022404013a02]⟩,⟨2,0x57270ea28d4d4b3f0,0x101001010211,[.raw 2 0x377ddf5 8 0x13a020137022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3677.length) := [(0x234c8e1cc9f4f8a60,13,29),(0x1b97aa95b0dbc87150,13,49),(0x1e097014d2045f251c,13,60),(0x10cec3cc36855c3214,14,56),(0x69e7c57e222c2d5e4,15,45),(0x17b89cf043e15d23d4,15,49),(0x657e4d508995ba7ca,16,49),(0x36d1520cf0011ab0,16,58),(0x1f58b1c5b0ddae60,21,36),(0x598c93a37c6e6a0d8,22,36),(0x12266ee1013e6084e4,22,54),(0x8c84bf20e7018abb8,24,34),(0xafddf7f331831f08,24,35),(0x9da478c83c995edcc,24,57),(0x85d27980385f8be8,25,40),(0x15403ea373e9f77030,28,36),(0xb84d557fc735f5bb8,29,43),(0xa5239b5230fc84434,29,46),(0x114cc556c02e91894,29,49),(0x194d4812623e23918,29,51),(0x356cc970cfd14820c4,29,52),(0x13be4ac8f7402e7300,29,58),(0x2695356930ad4f5c8,30,45),(0x175e982d03192173a0,31,36),(0x3d6865d0a786ebefd8,32,36),(0x92d3ec05e14aefb12,32,45),(0x1e2aba02d6751b1d44,33,44),(0x235796255b7885724e,33,57),(0x4385326702c30532,33,60),(0x1d83ac6fb5549867174,34,46),(0x19b7d7dd3422caaa10c,34,51),(0x31e5d09627443c0020,34,58),(0x83d5ff398ec45c2034,34,59),(0x4c0b7bfe73f9e80528,35,55),(0xa76dc024c977173d8,36,40),(0x3b1b08c9128356f4,36,41),(0x5e05e7fbed6de4f230,36,51),(0x1312f29ddb9b51ee290,36,52),(0x362a5625c72fbc5e6,38,45),(0x4c9d508b1686d838,38,56),(0x579ab21d5d96a5c27,39,45),(0xa5f5f755ee8325179,39,56),(0x4b16b27978b2b0c2b,39,59),(0x27332b440a918c3ec,40,49),(0x91818c02c7a2957c28,43,45),(0x5691a7d73d24c62e1a,43,47),(0x310c2d15cd53385586,43,54),(0x3c83e3681ae1e1692,44,46),(0x8601bb9246bc09e9ca,44,52),(0x1047e8c608516245f2,44,58),(0x461c48751260afc75a,44,59),(0xc278d91f2d2fa2fa72,45,51),(0xb76a2b92ac0801c577,45,55),(0x22ef1c3c08aad9383f,45,60),(0x1c7bf07e1449d7c8e6,46,57),(0x1c6d233d95f6695dfe,46,60),(0x71e18de09e5e0656da,47,54),(0x212a2217e74f9e3845,48,49),(0x924ba4f9fcc7e70c2a,48,54),(0x2399c51a9b7d9b4082,48,55),(0x3b3012cd2890911a46,48,57),(0x135197c69fbe27588d9,49,55),(0x32a555866dad11ef71,49,59),(0x407a081b407e901572,50,57),(0x1876416864d1f10bbc,51,56),(0x1e509979babf16773a,53,54),(0x4078f953ec4fc3162,54,58),(0x256d24301a3fef0e4e,56,57),(0x4f69d551f8c88b70ee,56,60),(0x3d0371e2a752e4e812,57,58),(0x36fd6af7808a2dd420,58,60),(0x51c7d821c96055ece4,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3677 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3677

namespace W113Vega13.C00.N3678
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3678
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3678.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2a629,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,2349,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1adee,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩,⟨2,0x1a199,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x1c109,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f02013b012e012c06]⟩,⟨2,53043,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,86356,0x1110010201111,[.raw 2 0x15f7f55 12 0x1330222020c020308013c02]⟩,⟨2,32961,0x1112010000111,[.raw 2 0x15f7fd5 15 0x138020b04013c01320131012d0209]⟩,⟨2,17860,0x1001010101210,[.raw 2 0x1f77777 10 0x12f02013b0133012e06]⟩,⟨2,71651,0x1010110101200,[.raw 2 0x1dd777f 8 0x137022404013a02]⟩,⟨2,67190,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,97370,0x110101010201,[.raw 2 0x35dddfd 10 0x13b0133012e06012f02]⟩,⟨2,25014,0x112101010001,[.raw 2 0x35dddfd 10 0x13b012e012c06012f02]⟩,⟨2,40678,0x1011011000211,[.raw 2 0x1d75ff5 8 0x138020604012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3678.length) := [(1577,0,0),(1226,0,1),(1281,0,2),(2010,0,3),(4186,0,4),(2684,0,5),(734,0,6),(2006,0,7),(2211,0,8),(2233,0,9),(1656,0,10),(2049,0,11),(1672,0,12),(1867,1,1),(1902,1,2),(1889,1,3),(1200,1,4),(1161,1,5),(3440,1,6),(2660,1,7),(2267,1,8),(2156,1,9),(2132,1,10),(3065,1,11),(2594,1,12),(2251,2,2),(3798,2,3),(765,2,4),(2577,2,5),(1536,2,6),(1242,2,7),(1741,2,8),(1664,2,9),(3216,2,10),(2186,2,11),(2780,2,12),(1968,3,3),(2144,3,4),(2031,3,5),(1065,3,6),(1065,3,7),(1694,3,8),(1738,3,9),(3223,3,10),(2879,3,11),(2571,3,12),(0x26c80,3,54),(0x41932,3,57),(2127,4,4),(1253,4,5),(1345,4,6),(2102,4,7),(2221,4,8),(2247,4,9),(2808,4,10),(2607,4,11),(1410,4,12),(1469,5,5),(1995,5,6),(2766,5,7),(2001,5,8),(2017,5,9),(2387,5,10),(775,5,11),(3008,5,12),(2081,6,6),(2061,6,7),(2628,6,8),(2628,6,9),(1352,6,10),(2341,6,11),(1211,6,12),(1930,7,7),(2241,7,8),(2202,7,9),(556,7,10),(1631,7,11),(3536,7,12),(1150,8,8),(2336,8,9),(2011,8,10),(2064,8,11),(1653,8,12),(1166,9,9),(2030,9,10),(2094,9,11),(1644,9,12),(1210,10,10),(2871,10,11),(1362,10,12),(1850,11,11),(1965,11,12),(0x51128,11,36),(2465,12,12),(0x20443,12,13),(0x84143,12,45),(22863,13,18),(0x3315c,13,36),(0x2e8a9,13,49),(0x4defb,13,56),(3272,15,36),(0x7176c,15,45),(86939,15,49),(0x580e2,16,56),(62915,16,58),(0x2cf86,18,48),(26747,18,51),(61239,22,36),(0xa550f,24,34),(89334,24,35),(51213,24,54),(4455,25,40),(0x32517,25,44),(8250,25,57),(0x26472,26,36),(52070,26,57),(0x2e62b,28,36),(0x4866d,29,51),(0x5868c,29,57),(0x108c73,32,36),(0x35298,33,36),(64236,33,57),(0xc9c14,34,36),(0x5dab0,34,46),(33347,34,48),(0x163824,34,51),(0x2d1ce,34,58),(0x42c38,35,45),(0x1edb64,35,46),(0x392ed,35,49),(0x6a9b6,35,60),(0x220a8c,36,46),(0x8f0c5,36,49),(0x2a34c,36,51),(0x1ae4c7,36,52),(0x19875,43,45),(0x1e847d,44,46),(14877,44,51),(0x1238c4,44,52),(0x2cb28,44,58),(0x36685,45,46),(69470,45,48),(0xbcedb,45,51),(0x9ec7c,45,54),(0xec7e9,45,55),(0x25fc9,45,60),(0xfc7bc,48,49),(0xb153c,48,54),(0x9c14e,48,57),(52497,49,51),(0x3516a,49,54),(0x164d6c,49,55),(0xeaf58,49,57),(56964,49,60),(0x3c36f,50,57),(30141,55,56),(0x33b71,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(220,![36,-6,-8,10,-8,-40,14,12,-5,-5,39,12,15]),(430,![30,25,1,10,33,-32,-23,-5,-10,-10,-14,40,27]),(1508,![11,-2,-40,-12,20,-25,27,-4,13,13,18,-4,-10]),(444,![18,21,-27,0,19,-40,3,24,0,0,-2,35,16]),(951,![12,-12,26,33,-7,1,-26,4,-14,-14,17,7,40]),(726,![31,-32,-5,16,37,-13,-16,-31,3,3,27,8,-40]),(597,![38,-32,-32,-26,31,33,-38,40,0,0,-33,-39,19]),(357,![32,17,-21,3,40,-33,-13,-10,-7,-7,16,31,8]),(519,![8,0,5,23,-30,-8,7,38,-15,-15,1,21,40]),(677,![8,1,-33,-24,-8,-10,40,14,7,7,-1,-5,-4]),(49,![38,-30,-27,-14,28,32,-40,39,-3,-3,-29,-35,19])]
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
theorem conclusion : AffineWireTree.Solves t3678 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3678

namespace W113Vega13.C00.N3679
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3679
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3679.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xdfef732d2fe1ed4ca4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x348718f30bd778d0dc,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b02053a0539052c021d0219021604150f0f]⟩,⟨2,0x14b2c56cac951917f00,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0xee6d45854bfe2e434,0x110210000111,[.raw 2 0x35f7fd5 10 0x136012e012c06013202]⟩,⟨2,0xc32865ce864b9023a4,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380132012b06012c02]⟩,⟨2,0x134e8463b0fed64f14,0x1100100121100,[.raw 2 0x17df75f 8 0x12b020c04013402]⟩,⟨2,0xb238ab335ded9a6f8c,0x100200111100,[.raw 2 0x37ff55f 12 0x12b0201380132012c022408]⟩,⟨2,0xa05e23b58da676d638,0x1001010200111,[.raw 2 0x1f77fd5 23 0x13502143a14390f310a2d14230e20021e0a1d040d3713]⟩,⟨2,0xc7e09d7b9dd77059c,0x11010002111,[.raw 2 0x3d77fd5 10 0x1380131012d06013902]⟩,⟨2,0x5d17289d04569f376c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x16d6f03c26820ad184,0x112010000111,[.raw 2 0x35f7fd5 10 0x138012c012b06013202]⟩,⟨2,0x4fc033e954a396690c,0x1012010000111,[.raw 2 0x1df7fd5 10 0x138020132012c012b06]⟩,⟨2,0x23fea97b7e03831c4c,0x110011000211,[.raw 2 0x35f5ff5 10 0x1330201380132012b06]⟩,⟨2,0x2a72fb26fc73a646b4,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201380132012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3679.length) := [(0xeca37fd3d2db9d30e8,13,13),(0x156b6c8efc37514030c,13,45),(0x113691229d2511ef974,13,57),(0x1245db8c49c14de636c,14,45),(0x31678f2681a5904258,14,47),(0x2e4604105498e46fcc,14,56),(0xf9c5f8afc1bf253958,14,58),(0x1a3514e0095f6c4d1c,15,43),(0xbfd964b48917d16084,15,49),(0xdb4442ce6658c78450,16,33),(0xf5714d20aae4177a28,16,46),(0x304d336a93afc2d4708,16,56),(0x10cdb628a965f1067bc,17,45),(0x9491ff7a14c2149930,17,54),(0x111b558834331e70ca8,17,57),(0x39516d15484e6d11c0,18,24),(0x121fdd323b628ba4014,18,46),(0x10f3f15698eb2b38558,18,50),(0x121caea389d051daa8,19,33),(0x43f3a2fde728949c64,19,45),(0x30ae46b0e5c93fe1a4,19,50),(0x1418c69e2e51ea09be0,21,54),(0x73438a82a48c36ce30,22,25),(0x33e25b6b8f0a788c68,22,33),(0x5bf066371085490208,22,46),(0x1810f2f24c3bf22a48,22,48),(0x16b9e34d852f972ea98,22,56),(0x7834e1bd6b4dc0e3d8,23,29),(0x183573b9b0d70dd5038,23,58),(0x460b723e933f9712e0,24,29),(0x263248d5cfc15b9cbb8,24,34),(0x131139ebdb96ae3a060,24,43),(0x8ebae82ddc561b6808,24,53),(0x2601ac2b92195c1cb18,24,58),(0x20b10521746a4cddcc,25,25),(0x1055a0d1cfdd5fe00,25,28),(0xd6d8020ce98200d278,25,29),(0x53f10d18deb97fa088,25,30),(0x176a60749323c504d08,25,35),(0x1d69e85d744c47c4f34,25,45),(0x2ce44f493ce1094f7c4,25,58),(0xd460943ade730da88,26,35),(0xd027d30f5f8ed2b0cc,26,43),(0xb7307ca40808b555cc,26,47),(0x679c87a0a93dca2b60,26,54),(0x1d02d584964c9a3a24,26,58),(0x11ea6d19d5e84ad0bb0,29,32),(0xf2501aae2de5943c,29,38),(0x3c2c4383050778c7c0,29,50),(0x9a40150f0ed606627c,29,51),(0x133fc59be24a8746614,29,52),(0x9f5cb0562cd7dc6a70,31,46),(0x1aba53678b95efca620,31,54),(0xccd9c663465b8fe2d4,31,56),(0x3119f9549c3a4844540,32,35),(0x3fb8cb726fbf43091d4,32,45),(0x58feb19b29d972f284,32,49),(0x262370e236615f593ec,32,54),(0x45bce7a0db6d55fbee0,32,58),(0x1caa357bb835ee2594,33,33),(0x8a3f9b07be60e52bb8,33,35),(0xeb8971ec5dedc5dad6,33,45),(0xe7de3b9309d34c5870,33,58),(0xde525ed1cb270390,38,43),(0x20e7b689c5debd047e,38,58),(0xff528a0fbdcb0cf50,39,43),(0x39ea2bcf63e6e03d05,39,45),(0x3181ce2b7c6d0fa3ac,40,46),(0x2d065fd8b5d4cfcef4,40,49),(0x1b0f7a428db2293bf4,40,56),(0x89f18f6ebc6405bf8,41,49),(0x5b74b4a0d694e0d4c,42,56),(0x108b30fe4d4ec3d4f10,44,52),(0x3aa51dbb1b1dc3914b,46,46),(0x9e7b0a7a7337880c4a,46,49),(0x1a912e188d66fabaff0,47,48),(0x18ee2f97446858516da,48,49),(0x5796f61a335f97ba58,51,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3679 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3679

namespace W113Vega13.C00.N3682
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3682
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3682.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1e1ae,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,51307,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,66733,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53705360535052e0a22021d02160415020d1413013802]⟩,⟨2,50113,0x110010002111,[.raw 2 0x35f7fd5 10 0x13a0139013106013202]⟩,⟨2,0x221ff,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x211fc,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,74358,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020c04013a02]⟩,⟨2,92103,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩,⟨2,18570,0x1001010200111,[.raw 2 0x1f77fd5 10 0x1350201380130012c06]⟩,⟨2,88716,0x1110010002110,[.raw 2 0x15f7fd7 10 0x13902013a0132013106]⟩,⟨2,0x1db61,0x110101211000,[.raw 2 0x35ddd7f 10 0x1380130012c06013502]⟩,⟨2,37642,0x1011010201100,[.raw 2 0x1d77f5f 25 0x137020f3a05390f3805360531052e0a22021d061902131415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3682.length) := [(3809,0,0),(5796,0,1),(6221,0,2),(6885,0,3),(6099,0,4),(4938,0,5),(4819,0,6),(5944,0,7),(7449,0,8),(6995,0,9),(5812,0,10),(7022,0,11),(7709,0,12),(3166,1,1),(6233,1,2),(6149,1,3),(6331,1,4),(6650,1,5),(6695,1,6),(6268,1,7),(5997,1,8),(6027,1,9),(6344,1,10),(6050,1,11),(5793,1,12),(3089,2,2),(6114,2,3),(6330,2,4),(6501,2,5),(6377,2,6),(6252,2,7),(6306,2,8),(6217,2,9),(6116,2,10),(6056,2,11),(6111,2,12),(3136,3,3),(6300,3,4),(5897,3,5),(5761,3,6),(6122,3,7),(6817,3,8),(6536,3,9),(5932,3,10),(6366,3,11),(6783,3,12),(3094,4,4),(6260,4,5),(6353,4,6),(6303,4,7),(6038,4,8),(6186,4,9),(6407,4,10),(6329,4,11),(6172,4,12),(3638,5,5),(7460,5,6),(6521,5,7),(5071,5,8),(5578,5,9),(6821,5,10),(5747,5,11),(4990,5,12),(3855,6,6),(6540,6,7),(4971,6,8),(5489,6,9),(6831,6,10),(5637,6,11),(4753,6,12),(3184,7,7),(6019,7,8),(6114,7,9),(6341,7,10),(6087,7,11),(5943,7,12),(3572,8,8),(6847,8,9),(5973,8,10),(6945,8,11),(7522,8,12),(3318,9,9),(6005,9,10),(6605,9,11),(7015,9,12),(3145,10,10),(5878,10,11),(5654,10,12),(3228,11,11),(6900,11,12),(3910,12,12),(33503,13,45),(0x48ba1,13,49),(0x39a2c,14,29),(0xdc929,14,36),(0x667e1,14,49),(0x4d4ef,18,48),(42249,21,54),(0x1a019,22,48),(0x31a35,22,49),(40591,22,54),(16696,24,29),(0xb8ea5,24,34),(0x3da41,24,36),(84815,24,56),(0x3a57b,25,29),(0x1ee0c,25,36),(0x22018,25,54),(48585,25,57),(0x5b4df,26,57),(84092,29,33),(0xc3186,29,45),(6435,29,49),(0x33a93,29,50),(0x3ee27,29,51),(0x3389e,29,52),(0x41a8f,29,58),(0x2156b,32,45),(0x2f96f0,34,46),(0xd4e3d,34,49),(0x26bc4f,34,50),(0x12d27b,34,52),(0x9edf4,35,45),(0xc04ec,35,54),(0x185f91,36,46),(0x15744b,36,48),(0x242405,36,49),(0x12d138,36,50),(0x145c48,36,51),(0x2b8962,36,52),(43759,38,45),(46616,40,45),(3167,40,50),(0x7be83,43,45),(0xc5a9a,44,46),(0x6539b,44,48),(0x614b2,44,49),(0x777aa,44,52),(0x1335e7,45,51),(0x138430,45,54),(0x134bcd,45,57),(8763,46,49),(6492,46,50),(0x347c8,46,56),(0x8df67,48,54),(0x8390c,48,55),(0xb9c32,48,56),(0xc55a6,48,57),(0x338ae,49,49),(39050,49,52),(0x1fdae,49,54),(71376,49,55),(44411,50,56),(0x7d50c,51,54),(0x31fe3,51,55),(0x132d89,52,55),(0xd3646,52,57),(0xed2fd,53,54),(0x16dced,53,57),(0x362cc,54,54),(0xa238f,54,58),(0x59cc1,55,58),(0x608f3,57,57),(0x153911,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(76482,![0,3,1,-1,2,2,-2,-4,-3,0,-2,2,1]),(389,![39,-11,-3,14,-3,-34,-39,-8,33,20,-14,18,40]),(35553,![4,1,-2,1,1,0,0,2,-3,-3,2,-2,3]),(1100,![36,14,32,-22,-25,8,-36,17,-3,11,7,-21,-40]),(29280,![1,4,-3,-2,1,-4,1,1,0,0,0,2,-3]),(391,![21,-7,-35,-34,28,30,10,-3,34,6,-40,-35,-5])]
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
theorem conclusion : AffineWireTree.Solves t3682 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3682

namespace W113Vega13.C00.N3683
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3683.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,28020,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x31f01,0x100101211000,[.raw 2 0x37ddd7f 23 0x13802053705360535052e0a22021d02160415020d1413]⟩,⟨2,0x2e7be,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,19683,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,6619,0x1001020111000,[.raw 2 0x1f7f57f 28 0x13a0232367833192e012a022901265a241421141f261b0a17028917]⟩,⟨2,0x22c7f,0x1001010121000,[.raw 2 0x1f7777f 19 0x13a020536052e02210220021d0219020e0a0f]⟩,⟨2,0x1d185,0x1001010200111,[.raw 2 0x1f77fd5 10 0x1350201380130012c06]⟩,⟨2,2556,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53705360535052e0a22021d02160415020d1413013802]⟩,⟨2,0x2e185,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,35092,0x110101211000,[.raw 2 0x35ddd7f 10 0x1380130012c06013502]⟩,⟨2,62645,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d02053a0539053605350531052e0a22041d06190a0c1415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3683.length) := [(2332,0,0),(4041,0,1),(2446,0,2),(3821,0,3),(2945,0,4),(2649,0,5),(2226,0,6),(2159,0,7),(2751,0,8),(2518,0,9),(1935,0,10),(2224,0,11),(3629,0,12),(2196,1,1),(2735,1,2),(4378,1,3),(3082,1,4),(2336,1,5),(2429,1,6),(1446,1,7),(1802,1,8),(2177,1,9),(2480,1,10),(3217,1,11),(3834,1,12),(1449,2,2),(3019,2,3),(2808,2,4),(2521,2,5),(2905,2,6),(2644,2,7),(2360,2,8),(2594,2,9),(3085,2,10),(3272,2,11),(2704,2,12),(1271,3,3),(2533,3,4),(3184,3,5),(2232,3,6),(1979,3,7),(2678,3,8),(3108,3,9),(1902,3,10),(2099,3,11),(3565,3,12),(1472,4,4),(3291,4,5),(2607,4,6),(2127,4,7),(3136,4,8),(2929,4,9),(2392,4,10),(2241,4,11),(3203,4,12),(1504,5,5),(2880,5,6),(2185,5,7),(3102,5,8),(2528,5,9),(2834,5,10),(2683,5,11),(3029,5,12),(1439,6,6),(3088,6,7),(2863,6,8),(2964,6,9),(2925,6,10),(2760,6,11),(2452,6,12),(2414,7,7),(2941,7,8),(2999,7,9),(3318,7,10),(3035,7,11),(1348,7,12),(1863,8,8),(2684,8,9),(2659,8,10),(2168,8,11),(2620,8,12),(1271,9,9),(3126,9,10),(3091,9,11),(2546,9,12),(1487,10,10),(2941,10,11),(2284,10,12),(0x6361c,10,54),(1559,11,11),(2535,11,12),(0x2e6b4,11,58),(1906,12,12),(0xb0736,12,18),(0x21d83d,12,36),(0x1c230d,12,45),(0xcfcb9,12,46),(0x1c919,13,29),(0x1953b,13,58),(0xedf91,14,36),(34770,14,45),(0x28de2,14,57),(0x222cd,14,58),(80989,17,29),(0x77b55,18,58),(50948,21,29),(0x734bf,21,58),(29578,22,22),(91549,22,29),(0x428e1,22,46),(0x5c648,22,49),(0xa925b,22,54),(0x26860,23,29),(0x1367f7,24,36),(0x5c6cf,24,57),(44021,25,29),(0x43bdb,25,36),(0x210b1,25,55),(0x49974,25,58),(0x1fedd,26,29),(88342,26,57),(42795,29,31),(43840,29,33),(47204,29,35),(0x51aa6,29,50),(0x45cd9,29,57),(52286,31,57),(0x2b16c,32,45),(0x92ead,33,36),(0x4c7f6d,34,46),(0x42fb5e,34,50),(0x173f42,34,52),(0x105683,34,54),(0x1e39e,35,45),(0xb7ba8,35,46),(0x1ee8ac,35,54),(0x8e0ea,35,58),(0xb79a5,36,36),(0x1e0835,36,50),(0x99727,36,52),(0x118e87,36,54),(0xeeb82,37,45),(96505,37,58),(18721,38,58),(6020,40,58),(0x47381,43,45),(0x13a1e8,43,56),(0x174769,44,46),(0x4f284,44,52),(15509,44,54),(0x8550b,45,46),(88824,45,48),(0x3a42b,46,54),(0xaf30a,46,57),(0x137afd,47,57),(0xb7deb,48,55),(0x63caf,49,49),(0x1500f5,49,54),(0x958c2,49,55),(0x48556,49,57),(0x9a984,51,54),(0x1e019,52,55),(0x6054d,52,57),(0x76008,53,57),(97197,54,55),(0x99309,54,57),(0x333dd,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(677,![35,40,-1,26,9,3,-12,-37,-8,-7,-17,-7,31]),(811,![40,2,-13,8,-13,-18,-8,39,6,0,-10,-11,-12]),(130,![7,-27,-15,-1,19,20,1,-10,40,-2,-11,-29,6]),(3663,![0,24,15,-40,-18,16,-8,2,5,22,-16,-18,1])]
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
theorem conclusion : AffineWireTree.Solves t3683 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3683

namespace W113Vega13.C00.N3691
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3691
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3691.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xe24dbbdab208bb4b52b0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x918099c083e34982dda4,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13f01360131020c08012c02]⟩,⟨2,0x66e0c7154f074decd5ba,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x9b1d0c2430ad87d32cb0,0x110101011002,[.raw 2 0x35ddd7f 6 0x14002013502]⟩,⟨2,0xcb3a05f3ae5d83b2e72,0x1100100121100,[.raw 2 0x17df75f 8 0x12b020c04013402]⟩,⟨2,0xd43485c6ecbc4e0c1210,0x1010110201100,[.raw 2 0x1dd7f5f 23 0x137022404053e0a380a35052b1423061d0219020e1411]⟩,⟨2,0x2fad0b3d859e46e146ca,0x110101012001,[.raw 2 0x35dddfd 6 0x14002012f02]⟩,⟨2,0x119522f5271026e0b6ba,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,0x5e43e644833a816cf146,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02014002]⟩,⟨2,0x1d13582fe43fb9d25512,0x100101211000,[.raw 2 0x37ddd7f 23 0x13802053705360535052e0a22021d02160415020d1413]⟩,⟨2,0x45a48b4d464de5c60492,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x5e289e3357c79ae3bac8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x17957e8896d9a25b12be,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013f01360131020c08]⟩,⟨2,0x204c70bf8acae3d28bc4,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13d02013802]⟩,⟨2,0x2f5c7b7f13baddd5840c,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53705360535052e0a22021d02160415020d1413013802]⟩,⟨2,0x45ef1ae4627da5589228,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x19e804b60c411b61d27e,0x110010201110,[.raw 2 0x35f7f57 10 0x13a020b040139020c04]⟩,⟨2,0x110a930b7b116ae61612,0x1110010201110,[.raw 2 0x15f7f57 10 0x13a020c020b06013902]⟩,⟨2,0x36c6606b0ca34985fea,0x101001012011,[.raw 2 0x377ddf5 8 0x13e020137022404]⟩,⟨2,0x12e66ffde09b67d1c962,0x1011011200011,[.raw 2 0x1d75ff5 12 0x13a0139012c040c08012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3691.length) := [(0x32aa7d779969303b28ec,12,24),(0x2e8d1fbc3009e3914de7c,12,26),(0x14ee61c04b8c29aa390,13,49),(0x19d357d94076d78d91458,13,54),(0x14977868d1db7df15673a,13,61),(0x310dd974008fdd14ab514,13,62),(0xa4632a885867f09c348,14,14),(0x1e19d9a33cf25713fe04e,14,44),(0x10d316e3a47f45d967c84,16,48),(0x325c9f086915f80bcb8,16,58),(0x904a004108014ff441a,16,59),(0x14765a5de08caa2affe4,16,61),(0xb8d154b283466e776040,16,62),(0x17f001d2037c7d07df7ac,18,43),(0x8f40a1592faae1222d34,18,48),(0x1ae590a9af562ba02651e,18,62),(0xcfe1565aff129a9b8a2,19,62),(0x166aea5f0cfacc62bbfc0,20,58),(0xd0118b4fbccb85dcb46c,22,46),(0x1287c5ce2bb2b57d7442,22,55),(0x46665078a23e6e03a932c,24,34),(0x14d9362d4f04a7a66faac,24,58),(0x70672e78ab8801bef196,24,62),(0x206f3e60e50ca001805e0,26,54),(0x4d9d13cc7a08e646c640,29,31),(0x3a8197e489a754f15e826,29,45),(0x326a99a5b1c1f6ac50116,29,49),(0x6813e817edf5391190e8,29,50),(0x29089f16e042de4e0be32,29,54),(0x11cde2fff044118cf2f8c,31,46),(0x1e0f32cbc627959b9d018,31,58),(0x8ca6f71d72a718703602,32,45),(0x3e24989e0b43d9f426f78,32,54),(0x113527ea8308eb72382c4,33,54),(0x388ee9de299e26b80b3e8,34,59),(0x39dbbe6523b9680537126,35,43),(0x221c3fee00560834c53b,38,45),(0x13ba2e1cd3f033566bf6,38,54),(0xaa953ebfeab6024f43e,39,45),(0x14d65bf4e77e9c9d492b,40,46),(0x2089beb9858fe792ae2c,40,48),(0x2d5e06ed9a317ef250ea,40,49),(0x4aa24a93713dc064354,40,52),(0x235d6e051c5f74c5e3f4,40,63),(0x29716dffb076884df0b9,40,64),(0x15fb27c56ba01e71a9b0,41,49),(0x144c686b9ca35137c673,42,55),(0xf50b4b842bb01e4f83bc,43,43),(0x15d4ae088101c001cb2e3,43,60),(0x3b163566738c636b2ca54,43,62),(0x253fe7625f53ea8af7d56,44,51),(0x1218af361eddbeb525a82,44,57),(0x37849cecbd43bceff8c6c,46,58),(0x17cafe6435db99df067f,46,64),(0x4523e14895cb2f4c02de,47,47),(0x1f3166c1d4032be947c1f,47,62),(0x1b2a945ac4ffaafc898,48,49),(0x27c019e73b0029d61d3a2,48,62),(0x396b0a0d4ebbbd463358a,48,64),(0x3dd81e8ee598a642697b,49,49),(0x1de3c35e9bf1b2bcafbf7,49,58),(0x1d8bda1e1aa296df03555,50,50),(0xf6d15f62078fec48dac4,52,64),(0x19cb31137a4003ea2e4a1,55,58),(0x11cd7fc1e3495dede53ab,56,59),(0x5f17388c44e88671fca7,56,63),(0x21252d26e3375fe3ffb75,57,57),(0xa5def8e18ec19536feb7,58,58),(0x1b61b0d0da8d6ce176458,60,60),(0x3c8735c5954678d22cb1,62,62),(0x4fa934711c33200407ab4,63,64),(0x3a50c43fc54c049922e0,64,64)]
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
theorem conclusion : AffineWireTree.Solves t3691 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3691

namespace W113Vega13.C00.N3692
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3692
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3692.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x5595ce9e2b43538bade,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩,⟨2,0x1f10f22feaea1e48466a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x29b3397d5f558aa43a76,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x4cdfd987afd1f2ab053a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7385aa65a4cfb9583fe,0x1100100121100,[.raw 2 0x17df75f 8 0x12b020c04013402]⟩,⟨2,0x6be415831d2c3fc489c,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020c04013c02]⟩,⟨2,0x748639f472573869456,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,0x16e701c9e644bea17072,0x110101011201,[.raw 2 0x35ddd7d 32 0x323f193e0a3d0a3c323b193923335a2e02280621061f0615060e01a51b014002]⟩,⟨2,0x5e036c73a3a56730386,0x110101211001,[.raw 2 0x35ddd7d 27 0xf3c053a143805300a2e01280a230221021d041904161e17014002]⟩,⟨2,0x102bb8b69a1d875d71d2,0x112101011001,[.raw 2 0x35ddd7d 10 0x132012e012c06014002]⟩,⟨2,0x1c389855ff3d2e31b0e,0x112010000111,[.raw 2 0x35f7fd5 10 0x140012e012c06013202]⟩,⟨2,0x28b0ae4995298c88d520,0x1001010100210,[.raw 2 0x1f777f7 32 0x14002323f193e0a3d0a3c323b193923335a2e02280621061f0615060e01a51b]⟩,⟨2,0x27bb28ba34fa3fb88c72,0x1001010100120,[.raw 2 0x1f777df 25 0x140022d3e053d0f3c143a1430052d01285024061d060d3715]⟩,⟨2,0x3286c9c62a9bb7b1b85e,0x1010110102100,[.raw 2 0x1dd77df 8 0x137022404013e02]⟩,⟨2,0x2b1c4cda9f09efd3943a,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13f01360131020c08012c02]⟩,⟨2,0x1cfc33357f922ae240e0,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x2f03540ac655e761af4,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013a0139012c040c08]⟩,⟨2,0x1348ddc84c440a14e452,0x1011011200011,[.raw 2 0x1d75ff5 12 0x13a0139012c040c08012b02]⟩,⟨2,0x9caf757831f6177e204,0x1211010000111,[.raw 2 0x1d77fd5 12 0x140012e012c020c08013802]⟩,⟨2,0x82d0280367bb1c914ba,0x110210000111,[.raw 2 0x35f7fd5 10 0x136012e012c06013202]⟩,⟨2,0xaef06279a1da2f3ef28,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13d02013802]⟩,⟨2,0x14a0b6ef2ece61cd7606,0x101001210011,[.raw 2 0x377ddf5 27 0x5400a3e05390533052c0a2b1e23041d021904131e150137022404]⟩,⟨2,0x10c40778311f219ccea,0x101001012011,[.raw 2 0x377ddf5 8 0x13e020137022404]⟩,⟨2,0x100bc0886b1d2a8c95fa,0x1110010201110,[.raw 2 0x15f7f57 10 0x13a020c020b06013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3692.length) := [(0x9af4b94c8cfaf97228bc,12,13),(0x155589594cd6631a3819c,12,24),(0x104a59b807ad37feaae2c,12,26),(0xf466236c788216e07daa,12,62),(0xa7312b897e0eed3c861c,13,36),(0x707d615fe8938c0334f2,13,61),(0xfdb5201dc34664ae543e,13,62),(0x81c964faf8124d6c6026,14,44),(0x9650b99a7b8fe3494236,16,46),(0x189fcde9ebc73bc0c804,16,59),(0x807aae4924f863752baa,16,62),(0x81364a51017eb42fa5e4,17,56),(0x49edfadfbb160c8c68c,18,43),(0x4339a12f729006e7b872,18,62),(0x17a406e6d413f840f086,19,62),(0x4ae6d00189b5f88cc4,22,46),(0x1fbf955df50398b537a,22,64),(0x17d8af475e1705376bccc,24,34),(0xe0c3d639b64695448b02,24,58),(0x280c52a9e87b45cdc7c2,24,62),(0x224da6fad22f97c8141e,25,46),(0x5682e7d3b2f5ce4c96c,26,54),(0xb4b06dcc37ea06de6620,29,45),(0x8afb06ab44854bf21bd6,29,49),(0x34da4bbeb96cb472fa58,29,50),(0x3646b0ea6e389a69209a,31,46),(0x26b73b8d079c4df5a61c,31,58),(0xbe9c590193dc17493404,32,36),(0x157ddcfd1afa7e771b058,33,36),(0x91e33c0bcfc5a6e59a4,33,54),(0x935ab8b6557042264f7a,34,49),(0x9b94662d6801f1755a34,34,59),(0x1bc2de53d6a3d76e189e,36,38),(0x2be1c9d4ed7c6f396cde0,36,52),(0xec87454c1c359d10f0,39,45),(0x4f7094626778f46b5d6,39,58),(0xc71066516c3587c969e,39,64),(0x36775b1a16853280e94,40,46),(0x114b57592c1301399278,40,48),(0xd4df4d9a76da7358db6,40,49),(0x82452e6a70938d4131f,40,63),(0x9e1991609c991cffb3b,42,64),(0x57ca54e9b00bec761cc3,43,43),(0xc953783a1029b4a0e417,43,53),(0x29f4448917f8ec2c3c0e,43,60),(0xce62f72b7e4adf61c0a4,44,51),(0x15fe93b1b74960e783b4c,44,52),(0x6185e5ac33b4ed41ebba,44,63),(0x311363067a2970f96561,45,45),(0x8537538922d97e9741ea,45,58),(0x57c2c2ddfc17dbd5001b,45,63),(0x9efb06b3ab5f535d2e21,46,51),(0x4abbcca5e56550fd95ee,46,56),(0x19f3c53969e05d21394c,46,58),(0x71b6d0861e29703f1d62,48,56),(0x1029207d58df2207b125f,48,62),(0x6e4cb88a901b0ce2f797,49,49),(0x488da67a5d8142694b24,49,57),(0x87a8a89aaf0163145497,50,50),(0x7f27f2cb76c8bc74e38c,51,60),(0x51f3cca144408a438592,54,57),(0xde79d1747420d25a75c,56,57),(0x7e479568898efc8cd85d,57,57),(0x6ebb18ec0421cd2666a1,58,58),(0x1c3939353ca3334e378f,58,61),(0x2968b556266e057d5d39,61,61),(0x4e04cb6358a3cd511c47,62,62),(0x1335ffff49699cf9bed7,64,64)]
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
theorem conclusion : AffineWireTree.Solves t3692 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3692

namespace W113Vega13.C00.N3693
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3693
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3693.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x127d8ba374d60031c69c0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x606bab881529cc06b9e35e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x35fcea788bafb126a50a5a,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013f013b0130022c08]⟩,⟨2,0xac0c3658c7eaa3df80bea,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩,⟨2,0x14ceb629a0d6ca00a0996,0x1011011200011,[.raw 2 0x1d75ff5 12 0x13f013b0130022c08012b02]⟩,⟨2,0x6750d8a9dceae01e4e0c4,0x1001010110021,[.raw 2 0x1f775fd 23 0xa3f053605310530052b021d021a0219040d1413012d02]⟩,⟨2,0x1e02f57e491e88d9ff52cc,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020c04013c02]⟩,⟨2,0x17c713292a8b93173155c8,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,0x2e068dc2c470d3b9f70514,0x1010110201100,[.raw 2 0x1dd7f5f 29 0x137022404053f233e053905380536232b012a5023101d0c19040e4b17]⟩,⟨2,0xf702e6cc20da88690a58a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1c7d9aabf71657d695a0c0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2bfbe72c2dfd15f6af38d8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x1485734da4fee8c15c8f58,0x1011010200111,[.raw 2 0x1d77fd5 27 0x53f0f3a0f3728350f300f2e0129061d04160615060e4617013802]⟩,⟨2,0x18eae7548c61db0d409e94,0x101001012011,[.raw 2 0x377ddf5 8 0x13e020137022404]⟩,⟨2,0x4b98233e222666e6e3e2c,0x100101012011,[.raw 2 0x37dddf5 8 0x13e022404013702]⟩,⟨2,0x4e862afcb150d816e0466,0x1001010200111,[.raw 2 0x1f77fd5 10 0x1350201380130012c06]⟩,⟨2,0x3d5221e4d29fe4ba7c7db6,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020a3f053605310530052b021d021a0219040d1413]⟩,⟨2,0x324f6d3a5f8562d858824,0x110010200111,[.raw 2 0x35f7fd5 8 0x133022204013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3693.length) := [(0xae21539535e7eb3aca030,13,13),(0x8dd7a11d313c71094eed1c,13,36),(0x93d9cb1e20828315105710,13,61),(0x360f8d51f6d8dbbb04912a,13,62),(0x20a0ea4a203c8b06b6c4e4,14,14),(0xaa4d82e4fd4c6cd78eda8,14,24),(0x208a1b826758d2a7d81044,14,54),(0x879b6d49c7b51703d7f354,16,46),(0x403542f979fa6296ade21e,16,59),(0x4aca0352e768198805d636,16,62),(0x1e637cac63da0c702e058a,17,62),(0x20c506c6e1ae49944fd99c,18,62),(0xbbdb48dda67d4eeeeb6a08,19,62),(0x1cf602280e2865c8329924,20,46),(0xe034476984d13c843dc02,20,58),(0x14309cfa1166845e0c752c,21,29),(0x64bfff329107910d09948e,21,58),(0x581401f0ed6923597f61ec,21,63),(0x2d515b5be08824e8a76286,22,46),(0x2c543b0a9c22b056bb9a96,22,54),(0x1cdd81f08e9367594df5e0,23,55),(0x1473069340dc62cd4c7d6c,24,29),(0x15b2e74940553b2fc8027a8,24,35),(0x4f835501daed995832c74,24,40),(0x2293f1ae4946875b921012,24,44),(0xd612241ef26198ef3395a2,24,45),(0xdf1dd8d6617a87adf678be,24,55),(0x5b6557dce40399473ddef8,24,60),(0x155f38d3aef206ae80fb566,24,63),(0x1e49730b95234040260e2,25,48),(0xd230ff92e12cb3d3622aca,25,63),(0x29aaddbc060f2d0b41cfe2,26,46),(0x12f7109df1d61010bd68a2,26,63),(0x3d80396c352b51fd3bbf6c,27,29),(0x907e35dd82175d0a094ca,27,44),(0x364e3ce20494a096f6b13e,27,45),(0x2537c0497d8917850fb2f2,27,46),(0x29f68500938be57399764,29,33),(0x78b45760672b564191992a,29,52),(0xc8b2a7a4cd10cc6df19fa2,29,59),(0x7b9ce456e2f72e86cb1096,31,45),(0x5644b642d420dd96050bde,31,46),(0x4c1b8094e9019fec847288,31,55),(0x5803d81a9aa76ee20feb82,31,61),(0x24bc02a0945455778a8002,32,54),(0x5c27daabc2cc9182531f6c,32,56),(0x1347492a6d77e172717ddc,32,58),(0x40290d500999fa43bc3f2,32,63),(0x1b80da7750157aaee66226,33,58),(0xe73fd89f15fd9f959fdfe8,33,63),(0x11feea3ffea524d0e2abbc,36,38),(0x63230cfd564362906f568,36,39),(0x6955350f1dab0e0cb9e0e,38,45),(0xf2b0b3edcce1e300d2212,38,63),(0x3cb8af78a3d4930077f76,39,45),(0xd6c07205393465112cc9,39,46),(0x20fbde03888b704438b42,39,59),(0x11591eb0356da85ee52e4,39,62),(0xcbcb57230bd810c2ddac3,40,46),(0x173c0daee3b91bdc99c187,40,52),(0x358fea86c4078de8cd194,40,59),(0x1b1a3d5ae58f5fcba7b62,41,46),(0x52265d1e348b23806e797,41,58),(0x2f144197fe4a8dfb4e70e,42,46),(0x10bb84b0cebdb0ab0cc5b2,42,54),(0x1364f1e8438801d7c615767,43,43),(0xec32fc0fd82432cd455eb6,48,48),(0x12906ef919f642f780c9515,48,56),(0x8b6e43082046d4fbec6bdf,50,50),(0x9b175286b55499ca70fa4f,52,58),(0x76e5601cf39888ebc9f0b1,56,59),(0x662c3333d74273e35ab0ad,57,57),(0x18d2b0740b2a95e1d703fe,57,58),(0xcbecd90621ba35274d4ccc,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3693 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3693

namespace W113Vega13.C00.N3696
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3696
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3696.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x8e17eef,0x110010002111,[.raw 2 0x35f7fd5 6 0x13f02013202]⟩,⟨2,0x4dfc19a,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x9e04a06,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x2bfba65,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩,⟨2,0x8fe76ba,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x86b03e2,0x1000120111100,[.raw 2 0x1fdf55f 12 0x14001360131020c08012c02]⟩,⟨2,0xbf7539a,0x1010010201110,[.raw 2 0x1df7f57 23 0x13a020c04053e14390f2c142b02130412020e020d1e11]⟩,⟨2,0x4c139d,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x150a19b,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1090f3c,0x101101210001,[.raw 2 0x375ddfd 23 0x53e14390f2c142b02130412020e020d1e11013a020c04]⟩,⟨2,0x132f261,0x111201011001,[.raw 2 0x357dd7d 10 0x132012e012c06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3696.length) := [(0x39878,0,0),(0x7338f,0,1),(0x7331a,0,2),(0x730e5,0,3),(0x72e74,0,4),(0x72d33,0,5),(0x72e5d,0,6),(0x730bd,0,7),(0x73149,0,8),(0x72d41,0,9),(0x733bc,0,10),(0x730d0,0,11),(0x73051,0,12),(0x397ed,1,1),(0x7315d,1,2),(0x73112,1,3),(0x72dab,1,4),(0x72d28,1,5),(0x72fd2,1,6),(0x73276,1,7),(0x72ff0,1,8),(0x72fec,1,9),(0x73297,1,10),(0x73151,1,11),(0x72d16,1,12),(0x398b5,2,2),(0x72e21,2,3),(0x72cfa,2,4),(0x72f73,2,5),(0x72e8f,2,6),(0x731bd,2,7),(0x72a7b,2,8),(0x73389,2,9),(0x7318a,2,10),(0x73586,2,11),(0x72d29,2,12),(0x396e6,3,3),(0x72bd1,3,4),(0x7301a,3,5),(0x73492,3,6),(0x73488,3,7),(0x72be8,3,8),(0x73210,3,9),(0x7315d,3,10),(0x730a9,3,11),(0x72caa,3,12),(0x395fb,4,4),(0x73321,4,5),(0x73653,4,6),(0x7339b,4,7),(0x72f41,4,8),(0x735d1,4,9),(0x72c7e,4,10),(0x72ea6,4,11),(0x72c45,4,12),(0x399f2,5,5),(0x7308e,5,6),(0x72d32,5,7),(0x732fa,5,8),(0x73306,5,9),(0x72bcb,5,10),(0x72ea7,5,11),(0x73226,5,12),(0x39839,6,6),(0x72da4,6,7),(0x73486,6,8),(0x72ace,6,9),(0x730d9,6,10),(0x72b37,6,11),(0x734ec,6,12),(0x3977d,7,7),(0x734b6,7,8),(0x72916,7,9),(0x73447,7,10),(0x72d2b,7,11),(0x7333e,7,12),(0x395a8,8,8),(0x732ac,8,9),(0x72ebb,8,10),(0x72ed1,8,11),(0x72d70,8,12),(0x397bb,9,9),(0x72bf9,9,10),(0x7336d,9,11),(0x737b4,9,12),(0x39a00,10,10),(0x731ea,10,11),(0x72eff,10,12),(0x39af9,11,11),(0x72f5f,11,12),(0x394c4,12,12),(0x2c5c2eca,12,43),(0x4b56e319,12,46),(0x465c772a,12,52),(0xb8afd4a,12,64),(0x13979b3c,13,58),(0x2f206e46,13,61),(0x1672cbc,14,29),(0x1218ce1f,14,45),(0x2149d503,14,54),(0x1246e0fc,16,46),(0x38f3f28,22,24),(0x1605274a,24,58),(0x192a815c,24,61),(0x19262af,25,55),(0x8ae087,25,62),(0x156d8180,25,63),(0x1742cb0f,29,46),(0x1c43e94a,29,51),(0x65571f0,29,52),(0xef8675f,29,54),(0x32a51b0f,29,58),(0x210a9458,29,59),(0x11414e72,29,64),(0x16c8e041,34,64),(0x15ad310b,35,54),(0x51204d62,36,52),(0xf633ec,39,46),(0x44f50e,39,58),(0x134ab37,39,59),(0xab3223,40,46),(0xcc5492a,43,54),(0x11e7d86f,44,61),(0x9b9353e,45,52),(0x153ecf86,45,58),(0x2e21cd26,45,62),(0x34ae3405,46,47),(0x6528b3bf,46,56),(0xec884c1,46,63),(0xe695562,47,58),(0x62db5b9,47,59),(0x201f9bc4,47,60),(0x5456cd50,48,54),(0x6c9367d,49,53),(0x74a7d78,49,60),(0x57655937,49,62),(0x236594de,51,54),(0x16456d93,51,63),(0x1ad64f99,52,56),(0x22e6a289,52,62),(0x1de96ad6,53,56),(0x2356f805,53,63),(0x32beefeb,54,54),(0x3b70a1cf,54,58),(0xe6b28fd,54,60),(0x1cc19983,54,64),(0x7865ee3,55,57),(0x5112bf00,55,58),(0x440085c1,55,59),(0x2519afad,55,60),(0xeb9791d,56,58),(0x81560bd6,56,59),(0x132026c9,56,61),(0x4d659547,57,63),(0x96f7a5ee,58,63),(0x55cc6de5,59,62),(0x671c22da,59,63),(0x10999960,60,63),(0x1ee5c21d,61,62),(0x732a604,61,63),(0x1bcad39f,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5b795,![5,23,-17,4,40,8,-18,-8,-23,-32,9,-1,33]),(0x3d1c2,![6,6,-36,-2,-6,-6,39,37,-5,-23,20,-40,-16]),(95180,![27,-12,-11,-15,-11,2,10,26,-19,-9,-40,29,15]),(0x494826f,![4,-3,0,-1,2,-1,-3,0,4,-2,0,0,-2]),(0x3f9d73,![26,21,24,15,-25,-40,-9,10,-21,-16,39,30,-9]),(0x42aa9dc,![1,-3,3,-2,-4,-1,0,-1,2,2,-1,4,-1]),(0x44b8e,![8,1,-34,-27,-28,6,39,40,-36,21,8,-12,-39]),(0x136161,![34,-40,-13,24,27,-7,-17,-5,0,19,11,-5,-28]),(0x84998,![39,5,-22,-39,17,-3,-14,18,15,-7,-40,4,20]),(0x3d1c2,![36,32,27,-4,-23,-35,-38,26,-4,-31,40,15,-23])]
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
theorem conclusion : AffineWireTree.Solves t3696 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3696

namespace W113Vega13.C00.N3697
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3697
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3697.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5ae622d9bfc6ec4a97640e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x612fdd9d5ed96d2489550,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b022340053e053c053b0f3405320530192d012814230815040d2d19]⟩,⟨2,0x19d09bb108e8f0c8a3b394,0x110010002111,[.raw 2 0x35f7fd5 6 0x13f02013202]⟩,⟨2,0x13f547c5eef943a6b11564,0x110010001112,[.raw 2 0x35f7f57 8 0x13f020139020c04]⟩,⟨2,0x96171b599992ee64a5216,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x9d815eb32e5c020dcbc9e,0x110201001110,[.raw 2 0x35fdf57 27 0x12d0246400f3e2d391e2e0f2b01284624021d1a18040e140d6417]⟩,⟨2,0x23e6050481c8d9f162a380,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020a40053605310530052b021d021a0219040d1413]⟩,⟨2,0x1153d64aa8ecabc2ff577e,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020c04013c02]⟩,⟨2,0x3a7b7bfe52b0327e8cb5c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x159b3d4c9794acb04d328a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x92631d397b34596cbf772,0x1001210110001,[.raw 2 0x1f775fd 27 0x46400f3e2d391e2e0f2b01284624021d1a18040e140d6417012d02]⟩,⟨2,0x7fdd49a86d3426ccb1f38,0x11011020011,[.raw 2 0x3d75ff5 8 0x13402012b020c04]⟩,⟨2,0x61d60343026bf45e333da,0x1011010201100,[.raw 2 0x1d77f5f 28 0x137024140413c4138412b022914240a231621041d1a19020d018217]⟩,⟨2,0x1a6a5117ac35248b523716,0x1011011200011,[.raw 2 0x1d75ff5 29 0x2340053e053c053b0f3405320530192d012814230815040d2d19012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3697.length) := [(0x1135fde8acb5e72e7752f4,12,13),(0x1edbc7ce7a1fc05e077544,13,13),(0x5612f1aa3d2ab5bd1f2b8,13,36),(0x3fc2cd97ad7ad75830ef02,13,50),(0xa10c3b53bf2089b4ad1aba,13,61),(0x6824c239d69a4db421eac,14,29),(0x14ccd8a5a070df3df7c064,14,64),(0x198aecffc75327f0233840,15,46),(0x148c5c6f03a047f96ca31c,15,48),(0x58694420dc94f5066bfc90,16,46),(0x1701299c509a29f140022a,16,59),(0x8b46cfaf1d9bca0c428c,17,29),(0x366657ea222db7a801139e,17,43),(0x3dbffe696ab03fdbfb388,21,29),(0xa8c9ce92e5f8062616d76,21,58),(0x159ca549a2c90394fa9732,21,62),(0x25ec3c9ea28b6f900bdb80,22,46),(0x2c9ba7e360e97df7004a98,22,54),(0x16421b4a2a76bea631ec96,23,62),(0x14f6e2aa5805a108fa04,24,39),(0x12c9c1dd7d01c2ff53366,24,40),(0x1bfa87f90ad0afd942eb4,24,42),(0x2adb34c1480f3c4ab346ae,24,44),(0x87b0ed24c85e7e4bede7f8,24,55),(0x64c470e9f1922dc23c2c68,25,29),(0x93280bea417955b98fef0,25,48),(0x7b847ae26a5e3666fe0d7c,25,58),(0x3c8c5716daac3007678186,25,62),(0x2e9e460056405392f6bfb4,25,64),(0xc0f7780ab700f3bb0e69a4,26,64),(0x112d17d877f7469c4e18f0,27,29),(0x4ed69f8ab02d5a91a2dce4,27,45),(0x27a71eec988602d53acc78,27,62),(0x4d72ea176d8b8ef82a58e0,27,64),(0x1bd2aa2d70c72034a95338,29,31),(0xcb6526d86fef7654e9340,29,32),(0x327c02b37e9dcbe36393ec,29,33),(0x319a3fa855f46d691bc2c,29,38),(0x1e620b6582ba81c52f5880,29,51),(0xd27e6bd948ac52e121524,31,44),(0xab66d32ef72ccb17373ec4,31,61),(0x1ef7cdd8ebd60b4a0f5f1c,31,62),(0x15c9d3a2cdd250b034c7c6,31,63),(0x1847dbc41187028b2d7f8c,32,48),(0x5412a64e8e6681862bbe68,32,49),(0x428ff551b142312757228,32,56),(0x3a38e74b94930c7c169012,32,58),(0x64df9f77b47925377d01c8,33,58),(0x1f98f1e51e5fec8a12f15e,33,64),(0x62842ec2055e7cafcdff2,36,40),(0x64cabaf565fc248cac3f8,36,41),(0x18c07b8b63fd0a340fb291,38,45),(0x354d6b649c08e00ab590a,38,49),(0x363a6d6ca948e509bdaad,38,50),(0x1dd1d4d2f57745f75ab77f,38,64),(0x229e2a3354e1ceb9fa514,39,45),(0x66f3be27f01057e7d8380,39,46),(0x1808a7ab24e5b4f29c4cb,39,52),(0x5bd4c4e33b02e1cce89ee,39,59),(0x7dd9c469e7a1f63f80e1d,40,46),(0x6649fe7c7605f9d95b057,40,49),(0xf4531b0cbb6bc1bfd6200,40,52),(0x902ea5be869f7775eccee,40,59),(0x200abe07c5a3f26dd5eee,41,54),(0x44cdbe46cff983cf4e889,42,45),(0x6cdf16b79aeeea14484c,42,49),(0xb2bec8000a6f4684c8fc5c,43,43),(0x23fec07fa74dde9237a29e,43,48),(0x1afda54a8350f4330c455,48,48),(0x918a13260528c8c6d79283,48,56),(0x250ed4275b7d2256caceb3,48,58),(0x401247e366284f36c8300c,50,56),(0x602af9b2dfa41ff27c551f,52,62),(0x1f7ab97fb2f2ade418a5b4,54,58),(0x219547606a27bf14cd9cae,57,58),(0xd2da0faa03448c6952d862,58,58),(0x5412473a7867502307ce26,61,63),(0x1711c16724fc291ba4c4e9,62,62)]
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
theorem conclusion : AffineWireTree.Solves t3697 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3697

namespace W113Vega13.C00.N3698
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3698
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3698.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x246cb0e4475fb444,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1531e84a873b0e20,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x16c15f6289d5181c,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩,⟨2,0x546f6548968c268,0x100100111200,[.raw 2 0x37df57f 10 0x12b02013f013d013306]⟩,⟨2,0x717d1bd3f518ec6,0x110210001111,[.raw 2 0x35f7f55 12 0x12f012e012c022408013f02]⟩,⟨2,0x11fadcbc390fc36e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x16c9e15f49703d0,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,0x7260f395fa34990,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13f012f012e06012c02]⟩,⟨2,0x1f79910c57c2c7d0,0x110010201111,[.raw 2 0x35f7f55 10 0x13a020b020006013f02]⟩,⟨2,0x211240a9ca3528a8,0x1102111000,[.raw 2 0x3f5f57f 12 0x13f0131012d060133020c04]⟩,⟨2,0x1c251199f9a64fc,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x210f02827abbb356,0x110101010201,[.raw 2 0x35dddfd 10 0x13f0133012e06012f02]⟩,⟨2,0x1e7e0d5ff118f944,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f02013f012e012c06]⟩,⟨2,0x11960dfd80a27cb0,0x112101010001,[.raw 2 0x35dddfd 10 0x13f012e012c06012f02]⟩,⟨2,0x54c37650431d330,0x1010010201110,[.raw 2 0x1df7f57 23 0x13a020c04053e14390f2c142b02130412020e020d1e11]⟩,⟨2,0x47d96112651873c,0x1011011020011,[.raw 2 0x1d75ff5 8 0x134020c04012b02]⟩,⟨2,0x68a1a414bc3134c,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c02013f012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3698.length) := [(0x15b813d48e3dcfb80,0,46),(0xb639026d1442ad60,12,13),(0x54cfa8cdb5b566ac,12,24),(0x17d6f7199364ceb2,12,59),(0x1e0668a0720a0df8,13,29),(0x185521c12f3153a74,13,36),(0x54d4927262bc9b62,13,44),(0xa67c3181da6d80c,13,49),(0x692ccc8d29accd30,13,61),(0x31fabc66a8ea6a76,14,45),(0x3552de6c27ab23dc,15,36),(0xbd16b866b48c80c8,16,46),(0x2617f795dec74f08,16,59),(0x3f699b241d114ff6,18,46),(0x41bf8ce37fd22be8,18,58),(0x8deac8ee0ef26be,18,63),(0xa9804c14135dcd0,19,46),(0x20a6d47ef589c384,20,58),(0x1a6f2424b39e7e8a,22,58),(0x4536df0366179188,23,56),(0x2c316c41cd9bf0a4,24,45),(0x2b67e1f2dddf4df6,24,47),(0x1567dbd4705a9eb4,24,56),(0x2220ff5ae14c968,25,34),(0x173174176d6fa2a8,29,29),(0x3ab3f453a476ac34,29,43),(0x2ae9ddc9d38b08d2,29,49),(0x2ae208f07b671d2c,29,51),(0x22d7a09301336ede,31,58),(0x7d901aab27e7c20,31,62),(0x6c74ec5b5ad825b0,33,36),(0x2cdb9c2e3d79aabc,33,56),(0xedac79f4e72c63c,34,51),(0x4736e049c57ebea0,34,52),(0x47ebcdf80d0e40c8,34,59),(0x1d0d21b3a7b6740ce,35,46),(0xb90fb4770ee301e,36,40),(0x17396fad8b40c10c8,36,46),(0x34045e8baeb73817a,36,52),(0x11a30d3327d59eba,36,59),(0x23acf646314bccb8,36,62),(0x8f9df1b3332cece,39,58),(0x75d7eefed09595,40,49),(0x28445aea67d852c,40,63),(0x9e94f5d7ebe857e6,43,44),(0x4db5d2596db04ce3,43,45),(0x60d48098151f558c,43,47),(0xb6c270bc340a22cb,43,54),(0x9a5e3027b615e27e,44,46),(0xa854578520b228e9,44,51),(0x13129be2afe5b3383,44,52),(0x71c176cb9463185c,45,45),(0xf71c52f72e4555bf,45,62),(0xc6f11c0272008e37,46,51),(0x4f4892bbd4200d36,46,56),(0xee0efea0a25f545d,48,49),(0x10d7a661c74d4fdd5,48,56),(0x806269fe62cd3081,49,49),(0x6a548194032668b2,49,52),(0x633f3ccb7ecd5ca2,49,58),(0x1011e76810340bd5,49,63),(0x607c01d975f9aad3,50,56),(0x41f2037fe9a0996b,50,62),(0x48ecbdee4732a261,51,54),(0xb40a3b62ef57963e,54,54),(0xa19843fd3c63f256,54,58),(0x2933fae0f00b4ea,55,55),(0xeb574f1c776c62f6,56,57),(0x1ca84c9e282a713c,56,59),(0x13d301883df692ee2,57,62),(0x3afa052374a46425,58,61),(0x295610a25f0f6b3f,58,62),(0xf1e74bda5195b8f6,61,62),(0x3fb23fb2ec9d7378,62,62),(0x5a2e9e24357640be,63,63)]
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
theorem conclusion : AffineWireTree.Solves t3698 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3698

namespace W113Vega13.C00.N3700
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3700
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3700.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xc4d83f5cd00146a,0x110101012001,[.raw 2 0x35dddfd 6 0x13e02012f02]⟩,⟨2,0x10de28098fe3a512,0x110101011002,[.raw 2 0x35ddd7f 6 0x13e02013502]⟩,⟨2,0xe6a311097e93c8c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0xda2f74424b73288,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x19c94c9036bd54,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020c04013c02]⟩,⟨2,0xa4b5ad08bf7b01c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x141eeff1edc8a3f0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x879d70ff056842c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1120fa24f642da4c,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013e02]⟩,⟨2,0x34a0420b2d62130,0x1001210100110,[.raw 2 0x1f777d7 8 0x136020904013e02]⟩,⟨2,0x175b8ee311a128e,0x110010200111,[.raw 2 0x35f7fd5 8 0x133022204013202]⟩,⟨2,0x83cf44458bb1f78,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩,⟨2,0x4c8cffefc8fb638,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x2a4487a7edc0c84,0x1101101210001,[.raw 2 0x175ddfd 32 0x3c3d193923351930192e022a041d0a1806132c120a0e140d140c01a01b013a02]⟩,⟨2,0x7aae6bc75261916,0x10010201110,[.raw 2 0x3df7f57 32 0x13a023c3d193923351930192e022a041d0a1806132c120a0e140d140c01a01b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3700.length) := [(0x3c0b79327847a228,12,13),(0x1fe1afe9f2579288,12,17),(0x1305cef70e297484,12,18),(0x3a445b8a4c8fc40,12,24),(0x19e1710d721a3088,12,26),(0xd1d23c9779e790c,13,29),(0x7ac2e496b4e5142,13,45),(0x78750b8a9311ef2e,13,47),(0x5ed70285fc26ea2,13,62),(0x469f1c33b830f82a,14,44),(0x1b2c41e1e6e2ef0e,14,54),(0x18a1ed136ca052d6,14,60),(0x12a1720319097788,14,61),(0x1dcc37bf7d6d7ab8,16,24),(0x58b932ea8dfd9a0,16,45),(0x2307ef297940f102,16,46),(0xb8ddd452b0f8124,16,59),(0x1ba11e466a6f143c,18,46),(0x282082952db4e79e,18,48),(0x2baa1f8dc1864d60,18,61),(0x18d5824d517ea572,21,54),(0x158b429e1c80cc2e,21,61),(0x1ce35ae858425252,22,46),(0x49273f31519450fc,22,55),(0x1b6c3ab38e9634e,22,61),(0x71416428d699ab8,24,29),(0x203b9fb4446ca90,24,34),(0x3b1292ada0772878,24,44),(0x25c4c52f881f98c2,24,49),(0x5ae0c8a109f657c,25,29),(0x1189e49c085ca304,25,46),(0xa6b399d0ea63bc8,26,61),(0x201dc3138b99f67a,27,61),(0x4595229bc3703ef4,29,45),(0x36ca70da57c30ffc,29,47),(0x265ee67a2f63675c,29,49),(0xfee137aa1009740,31,46),(0x218760285845ab8,31,54),(0x1af701e44dd6a1ec,31,61),(0x11ad1e5b6625992,32,54),(0x3215c9ad5628465e,33,54),(0x6d3b6c7490de5fc,33,61),(0x35a9c88cee0cb69c,34,49),(0x3b634a56003febe0,34,59),(0x68c198fba94ac0a,38,54),(0x4766f87ff2143f5,38,62),(0x5147e331e22b887,39,45),(0x40d09f4eb5ebb1f,40,62),(0x6d4df623671e69,42,46),(0x16670c1184864b,42,61),(0x2118bb97b751ddbe,43,43),(0x7d5542ddc13bcbe4,43,47),(0x18606ae9751280f8,44,46),(0x57e6a8816b219e8a,44,51),(0xc6ae33c444d0119e,44,52),(0xf6ae15b4727f102,44,59),(0xf661d4b756ecf14,45,45),(0x3871f764e02dc2a6,45,55),(0x6a11e9b3965611f2,45,58),(0xfab7af45033a179a,46,51),(0xb2603246cbc9f75,46,61),(0xb9d9ab4b9489057,47,47),(0x4cd385bc2944c231,48,56),(0x114335e230fcda8b,48,62),(0x126d842495fc8551,49,49),(0x23905f10b17af326,49,55),(0x1514589ba00d97c5,49,58),(0xcde4939bee5775d,50,55),(0xf2cf29f384cf733,51,54),(0xa0bf97b16486114b,52,54),(0x93e8a6ea584183b1,52,62),(0x9fc54ba9e4cb9ad7,54,58),(0x1d4d118d1b9e60dc,55,55),(0x5a647accdfb41294,55,57),(0x9b67014d87a8777,55,58),(0x7b98803a6027cb38,57,61),(0xc27ef25d6ab6d74d,62,62)]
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
theorem conclusion : AffineWireTree.Solves t3700 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3700

namespace W113Vega13.C00.N3701
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3701
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3701.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4765306d64e40cd8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x12369c5af961a07d0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13e0132012e06012c02]⟩,⟨2,0x4717d3ca914e8cf6c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x12dfb578cdbc0bf5e,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x1d077a11417cee9b6,0x110101011201,[.raw 2 0x35ddd7d 10 0x1330132012e06013e02]⟩,⟨2,0x5ecc61e9d163b2fc,0x112101011001,[.raw 2 0x35ddd7d 10 0x132012e012c06013e02]⟩,⟨2,0x3830f3b8c99b50b46,0x1002010100110,[.raw 2 0x1ff77d7 10 0x13e020132012e012c06]⟩,⟨2,0xc2726b3275af35c6,0x1001010200110,[.raw 2 0x1f77fd7 29 0x13e020a3d0f3c233a0a3905300a2e0328282446231221061d0c125a19]⟩,⟨2,0x1c1de68cf2ecc7608,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x295d546c39edd1e50,0x110210000111,[.raw 2 0x35f7fd5 10 0x136012e012c06013202]⟩,⟨2,0x7deee35b80e0308c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0xd5f711216d788bb6,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c02013e0132012e06]⟩,⟨2,0x164c278445ff5d832,0x1101101210001,[.raw 2 0x175ddfd 31 0x53e193d0f390a350a300f2e012a041804131412040e0a0d0a0c4b1b013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3701.length) := [(0x16950a3a99bd82f108,3,13),(0x6d287b22f982b4960,3,29),(0x6a69ca208576a2db8,12,13),(0xd89b739a358291430,12,26),(0xa07f153ce0046b4e,12,38),(0x102285f68800cf9f8,12,39),(0x1c3ced9f5edd5d206,12,40),(0x36d313c64f155e98,13,13),(0x353a868cb95d7e12c,13,29),(0x1bebd530520e7a3b0,13,49),(0x9456df4110e10254,14,14),(0x533a6e787d1e5f04,14,60),(0x4a77cb827471591a,15,49),(0x96ededfc78a9bb50,16,24),(0x97ca9362a79090886,16,46),(0x38ab6a8eff2aaee32,16,49),(0xd587e7cf15f5e0ea,16,58),(0x35c1acd7e1ac3cfd2,18,46),(0x18b19b818b960d58,18,48),(0x4da0657fd508fa54,18,58),(0x632b207cf090a736c,18,61),(0xd8c2ea624127df06,19,46),(0x75709495a4b790f8,20,45),(0x3cfe544d9b5a1d72c,20,58),(0xcf81104a99783058,21,36),(0xe920e94cf68b4ce6a,22,46),(0x11f921d3b52f84abe,22,55),(0xc075270fb9b98a0e,22,61),(0x1246ac7f6f0f863e0,24,29),(0x1121f62df8b6ad8f8,24,34),(0xa56a695f309131b88,24,36),(0x7f62bf192756f036,24,47),(0x1395df47997d4b0fa,24,54),(0x12a63078f77099556,24,56),(0x8b12a4bdee5b0029a,24,58),(0x915284eb0482c43ee,25,46),(0x409e5088008052ef8,26,36),(0x540447d41edea2974,27,36),(0xa04971bdb897f834,27,61),(0x24cda8eba16b5dec4,28,61),(0x1e7df03d17175a1c0,29,49),(0x4e4f67ef84a2291aa,29,56),(0x808c64be61c13569e,31,46),(0x8dfe333bcbfe327ce,31,61),(0x92b524526162eeb88,33,36),(0x1334dd005192b5b8a6,34,59),(0xaffce3c755e1a228,36,38),(0x18fb545e5bf8faaf8,36,51),(0x327e449eac73495ae4,36,52),(0x7cd0deeb8d302f0f,39,45),(0x477d339ee8a57290,39,58),(0x4e031d87967c86d9,40,48),(0x3a3edb8bc9a3d37f,40,49),(0x1a43cef34fe700f8,41,46),(0x4ec1d1263e1faea5,42,61),(0x7e0a04df7f0dcb51d,43,56),(0x95305190495ea8468,44,46),(0xfba5a62ac34fc7da0,44,51),(0x1d43e63799c8bbbd55,44,52),(0x2b32ab4e7e558ba2b,45,45),(0x23d83094b5129299f,45,48),(0x57f737e902276bd07,45,62),(0x191fa213f1d187dff,46,51),(0xda8b4203d4ccbfd9f,46,61),(0x15d79f2f83617ece3,47,47),(0x3816a943571524e53,47,50),(0x1618e2f756fd34e9b6,48,56),(0xad9492b38ad90e258,49,49),(0x28c6c7a69a0ad973b,49,61),(0x897ac3d774f32f0d7,50,50),(0x3a75a571a98b45df7,50,55),(0x3feb960c5d2447375,50,56),(0x13ce72cd89d66edf8e,51,54),(0x7f5579acae5047366,54,58),(0x5b5f7e2854fb12019,54,62),(0x6af4be426519b3a04,55,55),(0x1a67ccfb3bad7bab73,55,57),(0x139af473ea5ab6c77b,57,61),(0x11915176ae463142aa,62,62)]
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
theorem conclusion : AffineWireTree.Solves t3701 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3701

namespace W113Vega13.C00.N3702
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3702
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3702.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x788e8a55e040484076,0x1001010200111,[.raw 2 0x1f77fd5 8 0x135020138020a04]⟩,⟨2,0x1c687e552efc1d90038,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x114b9f93a182638834c,0x1102111000,[.raw 2 0x3f5f57f 12 0x13c0139012d060133020c04]⟩,⟨2,0x3743a4077915bd8cbf4,0x110101211000,[.raw 2 0x35ddd7f 8 0x138020a04013502]⟩,⟨2,0x57f0fe73be08fd546c,0x120111100,[.raw 2 0x3fdf55f 18 0x23c013901360133012e012d0c012c020c04]⟩,⟨2,0x20dad4c92039c50161e,0x1000120111100,[.raw 2 0x1fdf55f 25 0xf3c0a3b0a3605330a2e0a24021f02190418020f1e15012c02]⟩,⟨2,0x4c4f547fe94aa5d4cee,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2b9a0cbe979fb09546a,0x100101211000,[.raw 2 0x37ddd7f 23 0x13802053705360535052e0a22021d02160415020d1413]⟩,⟨2,0x39d75edd5438bb0ab4,0x1110010201110,[.raw 2 0x15f7f57 10 0x13a020c020b06013902]⟩,⟨2,0x16bb4fe6c0ab1ed9910,0x110010201110,[.raw 2 0x35f7f57 10 0x13a020b040139020c04]⟩,⟨2,0x28209528420de9eaaca,0x1001010121000,[.raw 2 0x1f7777f 19 0x13c020536052e02210220021d0219020e0a0f]⟩,⟨2,0x1f4a6bec6cda2db9dc2,0x1001010112000,[.raw 2 0x1f775ff 8 0x13c02012d020004]⟩,⟨2,0x1523a8f09faadf0c0ec,0x110210001110,[.raw 2 0x35f7f57 16 0x13c0136012e012d012c0a0139020c04]⟩,⟨2,0x411e70c62b122e53e04,0x10010201110,[.raw 2 0x3df7f57 25 0x13a02053c0a390538052b0a240a22021d0212060e140c0f15]⟩,⟨2,0x1d2b24e13461dd79190,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x45146148f9d85ce708,0x1110012000111,[.raw 2 0x15f7fd5 12 0x133020c04013c0139012d06]⟩,⟨2,0x1c4f32949f3ba8b5b6,0x110101200111,[.raw 2 0x35ddfd5 25 0xf390a350a2e192d022a322450230a220a21041d3c15013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3702.length) := [(0x142737a0488dbb863a4,13,29),(0x56bd5eb26817dc10640,13,45),(0x116ba97041a44ca7d6ea,14,44),(0x5784f7e75ef98afcd5c,14,45),(0x2fea1e07d0c186f7488,14,55),(0xe600786bed425c53ae6,15,45),(0x126b81ba4a38ee3339e,16,46),(0x38c28fcbd08cdad91dc,18,43),(0x7567c4dd40a8246b332,18,59),(0x20d35751417eafab34a,18,60),(0xf3e467e5a514c75158,19,29),(0x9de963e9d3991cba424,19,46),(0x88741f014169812b720,20,58),(0x3b6285864c572e3cc,21,36),(0x4d8c4400ae3d196833a,21,54),(0x6dec2320fe8d80c4932,21,60),(0x1750df15339a436dae26,22,46),(0x8de947baa47a9e1ed48,22,54),(0x19e4238e9e598490066,22,58),(0x24f1550ba7b85c50270,22,60),(0x190a24135f44cef7eb4,23,46),(0x43f48988512b312d9a4,24,34),(0x219443aef2547e26792,24,55),(0x1c1f4b79467c9b80174,25,29),(0x7e101bc3ab8a8336da4,25,36),(0x4e83193addfcc9f24a8,25,46),(0x54b931ac7dc5bcb4712,25,54),(0x51566558c85b27e2b8,26,29),(0xd4112bea4fec1993c46,26,54),(0x10bd54dd2222c90aae70,26,60),(0x3419e95a1ea56a8cebe,28,60),(0x23dba114b36c0db1864,29,33),(0x85a2786f7b24697cf74,29,35),(0x659a05f1aec434f8c02,29,54),(0xa1db10b6d50482109be,29,58),(0x2a0cc050821a42e72ea,30,46),(0x16fe4f1d07a2ccf1b894,31,36),(0x39674b865649866ffde,31,46),(0x9f859bee52ef3d8a82,31,55),(0x3868637ded2d001e7fc,31,58),(0x43a5957f603b2f8fd40,32,36),(0x8c468691fce18e7b2de,32,45),(0x2c0b3509086596b5cec,32,60),(0x4c09f06a1d77747911c,33,34),(0x2483fffc9ab8f04a496,33,46),(0x33d993a9be1f293b532,34,59),(0x1e6e2b2bf1fba3f490ba,35,50),(0x15f995824de021e9c16,36,38),(0x433b2305ef562f1c06,36,40),(0xa673757080458c6a3c,36,41),(0x5ebe70ebcf0c21477f4,36,52),(0x839aa976d5ec347f92,38,45),(0x410c6cc3150990eb74,39,46),(0x1383c8afb7f256bb20,39,55),(0x153dc40deae768c76ad,40,46),(0x5cecc49c3c5bcf0f25,40,51),(0x851f54c9c8345032dc,40,57),(0x58860d7a27a4506a9f,40,59),(0x23d3209d7065cd52565,40,60),(0x2405dcdc8fae3659ac1,41,45),(0xc492a42c3d43a7bea2,41,46),(0x3099ec89cfc0e692692,41,60),(0xaa7a04352058228022,42,54),(0x1b4b86fb1ef5835b064,42,57),(0xd3001e736552723f7a,42,60),(0x16920f25abb5f687ceba,43,43),(0x32bd93f4e8295068dcd,48,59),(0x7fb21a00cc2ebea22be,49,58),(0x1e48729c2d58a340b25,52,58),(0x61a4ca10e20b22931ca,54,54),(0x5653de667d7c4c0020,55,55),(0x49bdbdc726aec80cac4,56,56),(0x71cf851374e0cb64a0a,56,57),(0xcef5d54d556d2aaa24c,57,57),(0x154b2b271d1a91864a27,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3702 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3702

namespace W113Vega13.C00.N3703
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3703
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3703.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x67d299b59ed13425d89acca,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x16a948f5948d0e65fabf892,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x23340dffaaf1619bd854b84,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x163d1688354f0e1852c635e,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013a0139012c040c08]⟩,⟨2,0xf172ad80343b44ee64e39c,0x1001120111000,[.raw 2 0x1f5f57f 23 0xf3b053a05380f32053114240818020d140c1913013302]⟩,⟨2,0x124487d8b3da616365db144,0x110021000111,[.raw 2 0x35fdfd5 23 0x133020f3b053a05380f32053114240818020d140c1913]⟩,⟨2,0x216d93b96fe539073d12dde,0x112010000111,[.raw 2 0x35f7fd5 8 0x13b020204013202]⟩,⟨2,0x494fac031e8ef15f6f481bc,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020a3b053605310530052b021d021a0619140c1413]⟩,⟨2,0x2f3b0f4e5f41ca79ece1c68,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x59050ddafb127cd8708298,0x11010200111,[.raw 2 0x3d77fd5 25 0xa3b0a3a05390a35052e0220021d0218041514130138020c04]⟩,⟨2,0x5dc7d1867c90069c5de27c,0x1011010200111,[.raw 2 0x1d77fd5 17 0x1e3b05351e30012a0a1a0c153c0d013802]⟩,⟨2,0xb248a1df7df702ee327778,0x110101211000,[.raw 2 0x35ddd7f 10 0x1380130012c06013502]⟩,⟨2,0x9803490b39fdfa4c36826a,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x77d66d5eb52fe777e85584,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x5aa20af38211504fa0a968,0x110101210001,[.raw 2 0x35dddfd 16 0x13b0139013801330130020c0c012f02]⟩,⟨2,0x17228db953c2cf05aa68ed8,0x1001010201110,[.raw 2 0x1f77f57 16 0x12f02013b0139013801330130020c0c]⟩,⟨2,0xa267f94dc64401661b052e,0x110100211000,[.raw 2 0x35dfd7f 12 0x13b01380130060135020604]⟩,⟨2,0x10f1041cd36f19d2bf7c6c2,0x1011011200011,[.raw 2 0x1d75ff5 12 0x13a0139012c040c08012b02]⟩,⟨2,0x1a19813c8316dce365f4dac,0x100101211000,[.raw 2 0x37ddd7f 17 0x138021e3b05351e30012a0a1a0c153c0d]⟩,⟨2,0x9f1d0d8b45f4f75810b4aa,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3703.length) := [(0xbc263b18a9dba364c3843b4,12,13),(0xc06aaa8469b73c23e44b34c,12,17),(0x2cdf4be894813153b8c25cc,13,25),(0x37cd02487ac4f2e7de03b14,13,33),(0x1139dc4bf8167676a28adac,13,56),(0x93e953d50131b163c5fa92,14,45),(0x14ff5211a4ae6c612bb8dbca,14,59),(0xbcd983d2b623461c509fa0a,16,46),(0xd51bfb580ce775303fa56e,17,56),(0x19a0871904de54ff8565af6,19,43),(0x250072c64be60e1f224ff30,21,36),(0xe83b6310ab3696669a59a72,21,54),(0x5bb0d6e993fc7b6b2b38710,21,58),(0x8caf43e78131384bd3e53a,21,59),(0x1e7e163600bcfc24e4c4ad0,22,24),(0xc34213689e2cfa799068406,22,46),(0x8c7c2bf961f61e03a3c5c24,23,36),(0x28cb9cbc4acd64ce102d2,24,42),(0x3ad44ecbc5e835d3d8365ec,24,54),(0x1ebb202a586f9987d7b121c,24,55),(0x166fe61feec9f423fc6320fa,24,59),(0x1292043d76924944776434,25,25),(0x46c85f88787833a8816d134,25,29),(0x381986ae3b155d994db5066,25,48),(0x2303976ccd87a6ab46b70ee,26,47),(0x8c8faeea1186ff357fba3ae,26,48),(0x645c45a336a399cbc9281b0,26,54),(0x10b41e1198c0134e76532f8,26,58),(0x7d28e94bab79025bc67fd86,26,59),(0xc447e1e591d39b4b50df226,27,45),(0x4423608e93d87af25cdb92,28,48),(0x26d0b20730ba01601b427ee,29,56),(0x3f2fa84175d17ea6fbe7d90,30,48),(0x296a8abfc6538c544ffc1c,31,31),(0x901ff9534c58d663852d97c,31,36),(0x2733beaa4a8e7a31c9372,31,45),(0xa4852fb17b68e685ef5d84,31,46),(0x167e0a548700b199b2edcc4,32,48),(0x24dddc03794a957ed77c970,32,54),(0x813a808ab3ada6e55dd888,32,56),(0x332a5968ea5474c62f8778,32,58),(0x568b9860816fdd530c22c96,32,59),(0xf934bec69d007e6442c974a,33,45),(0x4835d8b1bf32447b6ca6420,33,48),(0xcdcc80547700cf0e590aef6,33,59),(0x26b3297b164cafca821c600,36,38),(0x86e67c896edd6f4635874d,38,45),(0x50210d567262d20295d95d,38,54),(0x1fec1f8680f6ea20a21384,38,57),(0x3f9ee3d22c87abe4f9aed8,38,59),(0x7bd5d065ffe7fa51624653,39,45),(0xa3a3c88a5e21f196d8090a,39,50),(0x20d9fdb2484f19fde170b41,40,46),(0xb17ad5ae2b2a4adae77a0c,40,50),(0x16ab9d6c0d88907518d6573,40,52),(0x40d8c57ae038699bd89e2a,40,55),(0x7adf16ca44737f3ffc0c77,40,57),(0x9134d12b8772a60c226936,41,45),(0x724dc37d18ab5fa546ee6,41,48),(0x4612c3dfaa3bfd166a92c5,41,52),(0x600bf38d5118cb8e7822a5,41,58),(0x2c443a1bf04737750abab9,42,45),(0xba4c755616301ba6a1f0d1,42,46),(0x22f6a9e73cc4e9b281b4d966,43,43),(0x5a7ddc240d9ef1f477141f3,48,56),(0x1bf8fbc807bad84cff9542e,49,58),(0x13f52649dac5c4793c2cd187,51,59),(0x467e0c374261a444c22644c,52,54),(0xe8bf8284694afc2b0799eca,52,59),(0xfa6ab1d7a6621ad5e1febbd,57,57),(0xaa00372251075bc15fd1230,57,58),(0xa34a9e6b7a86d63a383dedb,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3703 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3703

namespace W113Vega13.C00.N3705
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3705
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3705.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x86a792e92eb7642e8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1d4c8a258772fbaa0,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩,⟨2,0x64df2eaeb08818724,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x725a42c38b65a62d2,0x1000120101100,[.raw 2 0x1fdf75f 25 0x13b020a3405310a2c0a2b0220021e021d021b021a0a0d2315]⟩,⟨2,0x4750634053a887f2e,0x1000110201100,[.raw 2 0x1fd7f5f 25 0x13b02322c012902842328203e1d141a141614130a0d01cd13]⟩,⟨2,0x156d714ce8860d494,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,0x7ddf89425dad94166,0x110101211000,[.raw 2 0x35ddd7f 10 0x1380130012c06013502]⟩,⟨2,0x28697633d61aabd3c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x25cd9b826129e646,0x110100201110,[.raw 2 0x35dff57 14 0x12d022204013b013a0134022308]⟩,⟨2,0x51ab9c778d38a1df0,0x1001012110001,[.raw 2 0x1f775fd 12 0x13b013a0134022308012d02]⟩,⟨2,0x4b42bf0938ba02d8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x33bd567fbc601b6e8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1521e2876c55ff614,0x110102001110,[.raw 2 0x35dff57 12 0x12d02013b013a0134022308]⟩,⟨2,0x35012b1d24e4ca36a,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x348035fc93235b4ac,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53705360535052e0a22021d02160415020d1413013802]⟩,⟨2,0x1ebd409f2c9114568,0x110010200111,[.raw 2 0x35f7fd5 8 0x133022204013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3705.length) := [(0x3b45db2903c489f358,2,29),(0x171bab138fd21b0370,3,13),(0x44079f3e6a194585c4,12,13),(0x1d0404fb64bb9bd28,13,13),(0x441810093c295ed4,13,14),(0x6acb6933bc3a1a9cc,13,35),(0x9ded3e392e266be0c,13,58),(0xf288c9da70d0e3c68,15,35),(0xdc8b5ee389b654278,16,46),(0x79b5884227d598944,17,56),(0xe5a43ef99e58f408,18,24),(0x63c36912d7ce016a0,18,43),(0x3f54c00b6cc607ade,18,48),(0xc14317fbaee486ee2,19,47),(0x69e2904aaf8980a42,19,48),(0x7e9f3a58fbedbd53e,19,49),(0x11aac0e0a17c00a0b6,21,59),(0xd8bd95e9a58cf0b8,22,24),(0x3af789a37f8d6e50c,22,43),(0x1130e7a827591909a4,22,46),(0xa54d875f117865bae,22,47),(0x79bb02d153db6e43c,22,48),(0x9e6429bbf1a600cbe,22,52),(0x4eb2a62556a9ca46e,22,59),(0x6373d24cb5750674,23,49),(0x3b626581e06d62354,23,59),(0x2aabc3a0a6c8843c68,24,35),(0x3c7b2ca3511bff53e,24,49),(0x27c80c174b4068bb38,24,59),(0x9dfd8d1bbf8a7d9cc,25,35),(0x14072a668f23812d2,25,43),(0xa2913bc737b86802,25,48),(0xb675ba87cb40058f0,26,34),(0x7e3b35252c0b0f1f4,26,46),(0x128a2f38650001fd06,26,47),(0x46cd1237023cedcc4,29,32),(0xa5835175ef7476170,29,35),(0x18d121055f49c2f660,29,45),(0xb514a6d886f0904fa,29,47),(0x5f25ab5d6c912aef0,29,49),(0x1f4a5fc0ff5163bbec,29,57),(0xb6d8ee85e002fda3e,31,46),(0xee34ef39220aed94,31,49),(0xb84ee28e56375e50,31,55),(0x8d39ff653eadcdb0,32,45),(0x12473db9523bbafa8a,32,56),(0x18b69342abe64b0244,33,34),(0xce9953dcd7552c78e,33,45),(0x4db4c46d1a91dad6,33,48),(0x2883f93dd825ff970,35,38),(0x52a2925ff8b44cba,35,41),(0x11a24117ccf7a67a4,35,48),(0x30fd947e0897797cb0,35,52),(0x2a2a9871673ad7c06c,35,54),(0x5828b2458af2aa47e,36,55),(0x2b43e635c48c405bd,38,45),(0x6f4f30f002e194a4,39,45),(0x755635f3eedd2adc,40,46),(0x15efb15b53b0d1298,40,49),(0x96679e29428a4343,40,52),(0x160d9fb49b08dd762,40,55),(0x146b82f91961f13c,40,59),(0x11e7d2121229e42c8,41,49),(0x329658c1c17c86e1,41,55),(0xb86558a7a33f4f15,42,45),(0xf0039e919f5cbdd2,42,59),(0x578439f4e970d5520,43,50),(0x2422de61a16832f96b,44,52),(0xdbb0e8f7124f1e635,47,53),(0x1c5fd04bf0b249ef09,48,56),(0x176fda3f6316aa3709,48,57),(0x291ca8b7954ff73d5e,49,58),(0x492215fe15aa63a94,50,58),(0x1ee6c32eede9a8720c,54,57),(0x1aab87dce932a660b2,58,58),(0x3ea495c12404abdc6,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3705 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3705

namespace W113Vega13.C00.N3706
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3706
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3706.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x107c812c814a,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,0x1de7821a60ca,0x1001010110021,[.raw 2 0x1f775fd 12 0x13b01360131020c08012d02]⟩,⟨2,0x41d6d5f90a08,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x4c13dac77672,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4e7f83a9008,0x110101211000,[.raw 2 0x35ddd7f 10 0x1380130012c06013502]⟩,⟨2,0x2deae1a89204,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f02013b022404]⟩,⟨2,0x495f2ded7d28,0x1020110101100,[.raw 2 0x1fd775f 8 0x137022404013b02]⟩,⟨2,0x41340ab6c9f0,0x110101010021,[.raw 2 0x35dddfd 8 0x13b022404012f02]⟩,⟨2,0x1443387b2e2a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x17c8f52cc05e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1f1cdb62d0c4,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53705360535052e0a22021d02160415020d1413013802]⟩,⟨2,0x186399431b86,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩,⟨2,0x1932994747ce,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3706.length) := [(0x6ab69ae7198e,0,43),(0x22c4bd0e034be,0,54),(0x2e5c1a5de4154,0,55),(0x15396e735b8d14,3,12),(0x4c89012e88ea,3,49),(0xdce825c0eace4,12,12),(0x104090015c10c,12,47),(0x733cbd2a649aa,12,49),(0x891422cba646,13,58),(0x44da0d8d4894,16,45),(0x2587794ce84a,16,51),(0x3f6818e9d1fc,18,48),(0x2fa6cfcff74c,18,49),(0x3a733cb1542e,18,54),(0x13ea26b22720,18,56),(0x146c9deeddf6,22,48),(0x95951c8ccb10,22,49),(0x96e9e0a1f2a,22,54),(0x1305f33fbc034,24,34),(0x26f710d8de95c,24,35),(0x18880dde90c04,24,36),(0xa580744fa660,24,44),(0x74c4a4bd12ca,29,52),(0x3e4ca6296db0,29,57),(0x4af79bee0858,29,58),(0xfdbf41734818,32,36),(0x258c683ed78f4,34,48),(0x3c472dd641a,34,49),(0x6f38751c1872,34,51),(0xa85751235ffe,35,45),(0x2daa463b47794,35,47),(0x8f7e3e2b8a76,35,48),(0x1816a37dce2d0,35,54),(0xa0dec3e27960,35,55),(0x24b1fe1a1bd52,36,43),(0x182e8cf38a3ba,36,45),(0x309b7a3e07920,36,48),(0x4e73992f2cb2,36,51),(0x4056efab6686e,36,52),(0xd4a89ab258a0,36,54),(0x301b95b1dd8,36,55),(0xdc1565c38a,38,58),(0x53caf6c63bc,40,49),(0x61fa158aa8f1,43,45),(0xbd719c933d9f,43,56),(0x163eb7c04b6f,43,57),(0xc7f9b943dac0,43,58),(0x5c4fd1d78a89,44,46),(0x587ce76766c,44,48),(0x16735ce174b4f,44,51),(0x14c4a54072a10,44,52),(0x92da06cd372d,45,45),(0x8566d0a1681b,45,54),(0xf778c0c2c79e,45,55),(0x163eb7c04b6f,46,46),(0xbd49a0892d74,46,49),(0x13c561e13f914,46,51),(0xbf473f91ec4a,46,56),(0x62e9a16df446,46,59),(0xbe2376496ee0,47,56),(0x377979300c2b,48,49),(0x53669b900d3a,48,57),(0xa17b0ec15806,48,58),(0xd67d64c8643d,49,49),(0x961b7a7440c4,49,56),(0xc6be09175857,49,59),(0xd84969ea5b01,50,55),(0x141b1e63f56ad,50,56),(0x9bbbcd8a2756,53,54),(0x639fab79cb66,53,56),(0x181919f18331f,54,55),(0x49d6ab76b69d,54,57),(0xb1fceb6fcaa3,54,58),(0x10ceab8a9c8be,55,55),(0x104da5359a8f7,55,56),(0x77075773a1ba,55,57),(0x8de2da696b67,56,56),(0x163161260b008,56,57),(0x44b08239e64a,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3706 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3706

namespace W113Vega13.C00.N3708
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3708
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3708.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3cf62,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,44917,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2ef50,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x194b8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,39542,0x1010110121100,[.raw 2 0x1dd775f 8 0x130020704013802]⟩,⟨2,18269,0x1010110101120,[.raw 2 0x1dd775f 10 0x12f0224020a06013802]⟩,⟨2,0x1f5dd,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020137020a04]⟩,⟨2,49508,0x110101010021,[.raw 2 0x35dddfd 8 0x137020a04012f02]⟩,⟨2,46654,0x101001020011,[.raw 2 0x377dff5 8 0x138020130020704]⟩,⟨2,0x18cd1,0x101001010021,[.raw 2 0x377ddfd 10 0x13802012f0224020a06]⟩,⟨2,4115,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,13791,0x110010200111,[.raw 2 0x35f7fd5 8 0x133022204013202]⟩,⟨2,6969,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,532,0x1011011020011,[.raw 2 0x1d75ff5 8 0x134020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3708.length) := [(6075,0,0),(12638,0,1),(12216,0,2),(12007,0,3),(12429,0,4),(13006,0,5),(12714,0,6),(12180,0,7),(12579,0,8),(12474,0,9),(11946,0,10),(12059,0,11),(12417,0,12),(0x22164a,0,54),(6226,1,1),(12626,1,2),(12255,1,3),(12551,1,4),(12732,1,5),(12106,1,6),(12152,1,7),(12105,1,8),(12102,1,9),(12240,1,10),(12845,1,11),(12269,1,12),(5801,2,2),(12649,2,3),(12230,2,4),(12280,2,5),(13220,2,6),(12636,2,7),(13007,2,8),(13106,2,9),(12324,2,10),(11592,2,11),(13027,2,12),(6743,3,3),(11735,3,4),(13059,3,5),(12767,3,6),(12405,3,7),(12204,3,8),(12297,3,9),(11643,3,10),(12993,3,11),(12920,3,12),(6491,4,4),(12708,4,5),(12407,4,6),(11986,4,7),(12427,4,8),(12238,4,9),(12173,4,10),(12455,4,11),(12249,4,12),(5895,5,5),(12125,5,6),(12284,5,7),(11997,5,8),(12344,5,9),(12600,5,10),(12898,5,11),(13083,5,12),(5860,6,6),(12620,6,7),(11985,6,8),(12036,6,9),(12954,6,10),(13195,6,11),(12097,6,12),(0x4ad5d,6,34),(78388,6,40),(0xd9ef8,6,44),(6503,7,7),(12885,7,8),(12752,7,9),(12894,7,10),(11876,7,11),(12033,7,12),(6259,8,8),(12393,8,9),(13319,8,10),(12435,8,11),(11774,8,12),(6081,9,9),(12784,9,10),(12660,9,11),(11725,9,12),(6259,10,10),(11433,10,11),(11707,10,12),(0x3edd3,10,49),(6212,11,11),(13583,11,12),(0x1266a3,12,12),(8646,13,46),(70950,16,36),(0x370ae,16,49),(44032,16,50),(0xacff5,18,48),(0x4d13c,18,49),(65630,18,54),(18947,19,49),(0x45269,21,45),(85703,21,49),(3953,22,24),(5628,22,38),(60268,22,43),(0x4b054,22,49),(63111,22,54),(56599,24,34),(0xc3e9d,24,35),(0x27e23e,24,36),(0x41c32,24,44),(46673,28,49),(48923,28,54),(0x31ab1,29,55),(29565,29,56),(0x1c3b0,30,49),(0x1adb3,32,45),(89798,32,56),(0x310b3,34,48),(0x164181,34,50),(0xab7d6,35,45),(0x47e5d8,35,46),(0x175208,35,49),(0x27e738,35,50),(0x4d9701,35,54),(0xc8e8e,36,36),(22508,36,43),(0xe5ae3,36,44),(0x39da3a,36,45),(0x33d2a7,36,46),(0x176f17,36,49),(0xc3cf1,36,55),(34791,39,48),(7063,39,50),(52749,40,48),(13490,40,49),(6433,40,50),(956,40,54),(17850,40,55),(66246,40,56),(22142,42,45),(13771,42,54),(0x1ae5b,43,45),(0xc9653,44,46),(20423,44,48),(0xff7c1,44,51),(0x4efbd,45,46),(0x3fd46,45,48),(0xce2fe,45,54),(0x47c0d,45,55),(90108,48,49),(39713,48,56),(0x925ff,49,50),(19493,50,56),(0xc1fae,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(504,![20,-16,40,11,-2,-18,-38,12,-21,-21,29,34,-25]),(25943,![0,1,0,4,-1,2,0,-2,-2,-1,-3,3,4]),(626,![3,-6,4,-40,7,-18,-5,20,22,10,34,-32,-36]),(689,![22,17,-24,17,15,-40,-1,1,-4,15,21,-8,29]),(667,![10,3,-39,-24,20,-7,32,-3,29,-11,-40,8,-6]),(64699,![2,0,-2,2,1,-3,1,2,-1,-1,1,1,4]),(1755,![24,-3,2,-40,7,-23,-18,27,7,-8,18,1,-20]),(555,![12,25,-31,-36,40,7,2,-37,-6,-8,-25,1,12])]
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
theorem conclusion : AffineWireTree.Solves t3708 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3708

namespace W113Vega13.C00.N3709
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3709
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3709.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3e2c3,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x21662,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x22a13,0x1010210101100,[.raw 2 0x1df775f 8 0x138020137020904]⟩,⟨2,73814,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1fe8a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020137020a04]⟩,⟨2,0x1a220,0x110101010021,[.raw 2 0x35dddfd 8 0x137020a04012f02]⟩,⟨2,76141,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,61346,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,17657,0x110010200111,[.raw 2 0x35f7fd5 8 0x133022204013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3709.length) := [(1455,0,0),(3171,0,1),(3051,0,2),(4465,0,3),(3734,0,4),(3586,0,5),(3247,0,6),(2529,0,7),(3016,0,8),(3519,0,9),(2905,0,10),(3513,0,11),(4685,0,12),(96798,0,43),(2288,1,1),(2848,1,2),(4420,1,3),(3011,1,4),(3375,1,5),(3834,1,6),(3660,1,7),(3149,1,8),(3088,1,9),(2442,1,10),(2434,1,11),(4216,1,12),(1942,2,2),(2984,2,3),(2977,2,4),(3613,2,5),(3079,2,6),(3092,2,7),(2938,2,8),(3602,2,9),(3556,2,10),(3694,2,11),(2538,2,12),(0x10ed4a,2,44),(0xd9bf1,2,56),(1629,3,3),(3689,3,4),(1369,3,5),(2635,3,6),(4508,3,7),(3158,3,8),(2850,3,9),(4096,3,10),(2734,3,11),(4032,3,12),(1804,4,4),(2720,4,5),(3092,4,6),(3421,4,7),(3505,4,8),(3059,4,9),(3535,4,10),(3309,4,11),(4047,4,12),(1253,5,5),(3325,5,6),(4449,5,7),(3887,5,8),(3231,5,9),(4345,5,10),(2645,5,11),(897,5,12),(1816,6,6),(3645,6,7),(3790,6,8),(2973,6,9),(3006,6,10),(2606,6,11),(2739,6,12),(0x2db3f7,6,34),(1182,7,7),(2786,7,8),(3380,7,9),(2008,7,10),(3414,7,11),(4394,7,12),(2143,8,8),(2746,8,9),(2467,8,10),(2875,8,11),(2776,8,12),(1716,9,9),(3630,9,10),(3844,9,11),(3176,9,12),(1354,10,10),(4502,10,11),(4408,10,12),(2052,11,11),(3176,11,12),(0x2cdd9,12,12),(0xe7bde,12,47),(60454,13,46),(5675,14,45),(0x26a24,16,46),(54044,18,35),(25085,18,43),(61644,18,49),(0x3586e,21,45),(13486,21,55),(3796,22,24),(0x7257b,22,43),(35190,24,29),(0x6ae91,24,34),(0xdf8e7,24,35),(5973,24,40),(0x4b8fc,24,44),(0xcad64,24,55),(0x10d136,24,56),(84256,25,56),(0x18a28,29,45),(63602,29,49),(27085,29,51),(0x8ae65,29,55),(0x88ca4,32,45),(0x20f3e,32,49),(0xc7164,32,55),(0x3164a,34,45),(0xabbd9,34,49),(0x1d173,34,50),(93892,35,45),(0x2ba9b2,35,46),(0x18b43d,35,47),(0x1db0b7,35,49),(0x138203,35,50),(0x1e0905,35,54),(0x8cc2e,36,48),(0x15ac27,36,49),(0x63609,36,52),(0x307df,36,55),(8669,39,48),(49624,40,48),(3340,42,45),(4876,42,49),(4205,42,55),(0x24979,43,46),(0x26980,44,46),(0x8a316,44,51),(0xcb592,44,52),(78795,45,46),(99124,45,49),(0xa5076,45,54),(0xea00e,45,56),(0x29913,46,54),(0x895da,46,55),(0x4bbd7,48,49),(0x2bcca,48,50),(0x6b529,48,54),(77872,48,56),(0xb04e5,49,50),(0x68b30,49,56),(0xeb4a6,51,56),(11026,52,56),(0x5499d,54,55),(0x2185d,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(650,![6,33,-12,-25,-20,-13,19,16,-30,40,-1,-8,4]),(349,![13,14,-16,40,-1,-19,-1,20,-8,-18,-12,14,36]),(84754,![1,-1,-1,-1,1,-4,0,2,1,1,4,-1,0]),(62,![10,-6,-8,-12,9,-40,-5,19,14,10,38,-13,1]),(682,![16,40,26,-35,-29,-1,-17,26,-15,-23,-4,-7,-2]),(283,![23,19,-4,37,8,-35,-11,14,-4,-11,6,-10,40]),(48,![10,7,28,-8,-22,0,-21,14,-40,7,12,22,-5]),(645,![11,11,-7,38,-16,-9,8,18,-7,-8,-8,-3,40]),(1394,![36,8,6,-18,-9,-39,-15,40,-12,-8,28,6,-19]),(25993,![1,2,-2,2,0,-2,1,2,-1,0,0,-1,4]),(611,![11,23,-16,19,-3,-17,6,19,-13,3,2,-9,40]),(112,![10,-40,-7,-1,25,-29,-16,-8,-1,20,40,25,16]),(491,![24,20,4,-8,-8,-31,-5,24,-7,-9,21,0,-40])]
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
theorem conclusion : AffineWireTree.Solves t3709 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3709

namespace W113Vega13.C00.N3711
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3711.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x26d60,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,85489,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,32738,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,12067,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,97814,0x110101012001,[.raw 2 0x35dddfd 8 0x136022404012f02]⟩,⟨2,58322,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020136022404]⟩,⟨2,22830,0x110101010021,[.raw 2 0x35dddfd 12 0x1370130012c022408012f02]⟩,⟨2,43878,0x101001020011,[.raw 2 0x377dff5 8 0x137020130020704]⟩,⟨2,0x19f0c,0x101001010021,[.raw 2 0x377ddfd 12 0x137020130012f012c022408]⟩,⟨2,0x20aeb,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,80967,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,41399,0x1010110101120,[.raw 2 0x1dd775f 12 0x130012f012c022408013702]⟩,⟨2,24728,0x1010110121100,[.raw 2 0x1dd775f 8 0x130020704013702]⟩,⟨2,0x188e2,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3711.length) := [(7962,0,0),(17206,0,1),(16487,0,2),(16363,0,3),(16259,0,4),(16601,0,5),(16862,0,6),(15655,0,7),(16410,0,8),(16381,0,9),(16200,0,10),(16499,0,11),(16591,0,12),(7438,1,1),(15059,1,2),(17747,1,3),(17525,1,4),(16455,1,5),(15596,1,6),(17783,1,7),(16983,1,8),(16964,1,9),(16602,1,10),(15091,1,11),(15971,1,12),(7821,2,2),(16984,2,3),(17290,2,4),(17174,2,5),(16860,2,6),(16092,2,7),(16457,2,8),(16453,2,9),(15903,2,10),(16530,2,11),(16372,2,12),(0x1c21fd,2,36),(0x159469,2,44),(7763,3,3),(15550,3,4),(15168,3,5),(16922,3,6),(16406,3,7),(16413,3,8),(16429,3,9),(17069,3,10),(17040,3,11),(16534,3,12),(7782,4,4),(15738,4,5),(16738,4,6),(16218,4,7),(16234,4,8),(16200,4,9),(16807,4,10),(17124,4,11),(16578,4,12),(7571,5,5),(17432,5,6),(16478,5,7),(16191,5,8),(16193,5,9),(17149,5,10),(18018,5,11),(16450,5,12),(7372,6,6),(17254,6,7),(16250,6,8),(16211,6,9),(16216,6,10),(15629,6,11),(16278,6,12),(6195,6,39),(0x5029d,6,44),(7660,7,7),(16586,7,8),(16630,7,9),(16089,7,10),(16340,7,11),(16716,7,12),(8257,8,8),(16553,8,9),(16572,8,10),(16114,8,11),(16456,8,12),(8296,9,9),(16565,9,10),(16119,9,11),(16434,9,12),(7969,10,10),(15649,10,11),(16505,10,12),(0x616aa,10,49),(8089,11,11),(16404,11,12),(0x11675e,12,12),(3681,13,46),(87838,14,54),(10885,15,53),(0x62dd0,18,35),(94885,18,36),(0xbf486,18,48),(8515,21,39),(0x1efbc,23,36),(0x7ab6d,24,34),(0x4b72b,24,35),(0x48c09,24,44),(0x329e5,24,45),(88706,24,54),(26651,24,55),(0x51054,27,36),(39709,27,45),(0x5eeca,28,36),(0x27f76,29,45),(0x2d6de,29,49),(0x5f2f1,29,51),(61254,29,55),(0x54bd3,31,36),(0x14fa73,32,36),(0x1c23f,32,45),(54297,33,36),(0x10ca89,34,47),(0x1ac94,34,48),(0x30bd9,34,49),(0x16d553,34,50),(0xf35d9,34,51),(0x93ac4,35,43),(0x270001,35,46),(0x63065,35,50),(77140,36,40),(0xcfed0,36,43),(0x1412f5,36,46),(0x4c7db,36,54),(0x15dc5e,36,55),(0x72610,37,49),(0x4139f,37,55),(6938,38,53),(35618,39,45),(46214,39,48),(13482,39,49),(9618,39,50),(3461,40,49),(43254,40,50),(52325,40,55),(14515,42,45),(12402,42,49),(1245,42,55),(86869,43,43),(0x22647,43,45),(0x2d3cc,43,47),(0x8964f,43,53),(0x6c68b,44,45),(0xb7201,44,51),(0x1f1cc,45,49),(0x20489,46,49),(0x4538a,46,54),(0x1a507,48,49),(0xb56ab,50,55),(57961,52,54),(0x47943,54,54),(0x137b2b,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(78873,![1,1,-1,4,1,-2,-1,1,-2,-2,-2,3,4]),(245,![1,39,-26,16,-4,-27,-7,16,20,20,14,-40,-2]),(0x206c3,![3,-2,1,-1,-1,-3,-1,4,0,0,3,1,-1]),(153,![25,-24,12,-13,-7,-30,-13,40,-1,-1,26,12,-8]),(672,![3,-22,-33,6,15,-18,40,-7,9,9,3,13,-4]),(1342,![11,-40,-18,29,26,30,-27,16,3,3,-12,-27,-6])]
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
theorem conclusion : AffineWireTree.Solves t3711 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3711

namespace W113Vega13.C00.N3713
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3713
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3713.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2ebd1eeee921c3736,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x175c0c3856e71c684,0x110010002110,[.raw 2 0x35f7fd7 8 0x138020132020004]⟩,⟨2,0x39d59fc84dbd933f2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4344b719f9513c9b0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1bba269ca22e47624,0x110010002111,[.raw 2 0x35f7fd5 8 0x138020004013202]⟩,⟨2,0x517483bb67d65dae4,0x110101011002,[.raw 2 0x35ddd7f 8 0x136022404013502]⟩,⟨2,0x289a0d270dc860260,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020136022404]⟩,⟨2,0x264b715ffc2b420c,0x110101012001,[.raw 2 0x35dddfd 8 0x136022404012f02]⟩,⟨2,0x4743530aea8c73908,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x1b2be42914fb7840a,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3713.length) := [(0x1169c58c97fad8dba,2,42),(0x4c4846da1db5d53b34,12,12),(0xafa24e92eb6472190,12,18),(0x6a809e5829dec2e68,12,19),(0x77b6130cee00f8cdc,12,25),(0x639c960e2567126d4,12,26),(0x9be22f4ee40d96d64,12,33),(0x3e7e2c7d7a4c3f2dc,12,50),(0x3c01530a1a03b44d0,13,50),(0x291a9e42370c99f9a,13,53),(0x2e40c3f1dbfe006c,14,29),(0x9ed72d99d132697da,14,53),(0x16c1d41f7e9ea6e2b0,14,56),(0x29f53daa9e1fe37bc,17,29),(0x18d64f7b30058e9c0,18,29),(0xd0183d44f71049698,18,48),(0x71ea04e63a8fe3cb8,18,54),(0x5feeb5aa226288f2,21,42),(0x66c8833d12efb227c,22,56),(0x71c093851365d5aac,23,36),(0xafc43fbcb36ddc00,24,25),(0x273a5cec7bbd2f1a6,24,29),(0x15d04f0f75c03f56e0,24,34),(0x7c917c32b9a0f8158,24,36),(0x88b75bdccc520e83e,24,44),(0x2e741aaac063d3bd6,24,49),(0xce48780f0a072484c,24,56),(0x22cf411ffea0fbc64,25,25),(0x559a776750d76001a,25,29),(0x377d03b883c952d38,25,34),(0x4921fcb9a6ce0fca8,25,36),(0x6dd6e8abfb5c0d468,25,53),(0x242cde5ad54e8756e,26,29),(0xac6487575a49b2d8e,26,56),(0x21db337fddb74fe80,29,29),(0x2b45fed1c5fe31e02,29,31),(0xb6bfac71d4335e749,29,45),(0x4cb30e3b658e1b804,29,47),(0x82c6fd17a4af9a8c8,29,54),(0x5b4defabe01e5a657,29,56),(0x141aa85419fb9a0c00,32,36),(0x5430e5ab3ab7174b4,32,45),(0x84b7e25d7b063e1fe,32,53),(0xa3f8ed0b5d4b23f08,33,34),(0x1d4cc01bfe6fbd02f0,33,36),(0x183970e3903d6dae5c,33,56),(0x2dfc1b0fc3570ea50,34,46),(0x7e88d102824bcff0a,34,48),(0x22b03e5cafb613c7d8,35,43),(0x46a80a81b72d3d6bc,35,46),(0x1dd3057a0393e9290e,35,48),(0x1da8bf83ff1337b70,36,38),(0x7faf8ebd0511d056,36,40),(0x19242a8dca9fd6464c,36,46),(0x289f0e4e3c6b4b4f8,36,49),(0x2e44b34af3424e3a1c,36,52),(0x1d4751e49928627efe,37,45),(0x18ef222b0c9cad83c,38,50),(0x6425670b4a1d369e,38,53),(0x1dec03433899f31b9,40,46),(0x7c3355a4bd89589d,40,49),(0x244b67f114e409cc,40,50),(0x14deb00e50fda802,40,54),(0x41a13c16d5606717,41,46),(0xb55aeb500528dfc8,42,46),(0x4546cb05e3bf767a,42,52),(0x6cf93bc7bb0b5a74,42,53),(0x2e79f2eff4bc50b0e,43,43),(0x19cc340cdcdddb2a41,43,45),(0x77ad23a564dda3356,43,50),(0x260481538d4e772a79,43,53),(0x1e389b6f235c6fb86a,44,52),(0x3c585da4071896ced,45,56),(0x1bed3c5f1aadede93e,47,48),(0x2afef80b541136726,48,50),(0x5dd14c09e27d6cb8a,49,49),(0x3792404fb5176b483,49,55),(0x4ce4641a807b02acf,50,54),(0x61fdef33c43cb2dcb,50,56),(0xa534a93f7cb8bacf,51,53),(0x12ff3f65417d0f0bcf,52,55),(0xa9ceafe85d1b7619f,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3713 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3713

namespace W113Vega13.C00.N3716
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3716
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3716.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2c4c4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1ae04,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1a2b9,0x2110010001110,[.raw 2 0x35f7f57 6 0x13a02013802]⟩,⟨2,0x30068,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,81270,0x110101011002,[.raw 2 0x35ddd7f 8 0x136022404013502]⟩,⟨2,0x1d44d,0x110101012001,[.raw 2 0x35dddfd 8 0x136022404012f02]⟩,⟨2,46703,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201390138012c020c08]⟩,⟨2,13761,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩,⟨2,0x1c251,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020136022404]⟩,⟨2,27668,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3716.length) := [(19241,0,0),(40032,0,1),(39090,0,2),(39344,0,3),(39713,0,4),(39593,0,5),(39232,0,6),(40030,0,7),(39736,0,8),(40333,0,9),(39123,0,10),(38628,0,11),(39918,0,12),(18864,1,1),(39318,1,2),(40898,1,3),(39775,1,4),(39817,1,5),(39628,1,6),(38956,1,7),(38854,1,8),(38881,1,9),(39947,1,10),(39746,1,11),(39688,1,12),(18977,2,2),(40008,2,3),(40279,2,4),(38330,2,5),(39643,2,6),(40490,2,7),(40052,2,8),(39823,2,9),(39343,2,10),(39336,2,11),(40418,2,12),(0x8fba0,2,34),(0x154a1a,2,36),(0x36eaf,2,44),(19084,3,3),(39011,3,4),(39260,3,5),(39395,3,6),(39618,3,7),(39866,3,8),(39663,3,9),(39221,3,10),(39576,3,11),(38976,3,12),(19509,4,4),(39964,4,5),(39425,4,6),(39051,4,7),(39264,4,8),(39321,4,9),(39496,4,10),(39575,4,11),(38965,4,12),(18982,5,5),(39785,5,6),(40333,5,7),(40283,5,8),(39441,5,9),(39365,5,10),(39920,5,11),(39905,5,12),(19682,6,6),(39420,6,7),(39421,6,8),(39675,6,9),(39400,6,10),(39213,6,11),(39450,6,12),(19284,7,7),(38841,7,8),(38956,7,9),(39743,7,10),(39762,7,11),(38876,7,12),(19474,8,8),(39218,8,9),(39694,8,10),(39471,8,11),(39229,8,12),(19369,9,9),(39777,9,10),(40180,9,11),(39114,9,12),(19655,10,10),(39285,10,11),(39571,10,12),(19334,11,11),(39830,11,12),(19407,12,12),(0x43d1b,13,47),(0x2a770,14,58),(0x3d3f3,18,43),(0x9c4f3,18,48),(96929,22,43),(26861,22,58),(0xfa236,24,34),(0x7546d,24,36),(0x37e15,24,44),(0x1ea42,24,49),(1092,24,53),(0x25dc7,24,57),(0x6383a,24,58),(38153,25,34),(0x228d1,25,36),(0x45487,25,44),(92190,25,49),(0x25c05,25,55),(0x2a325,25,56),(36592,29,45),(0x8f72e,29,47),(98174,29,49),(0x7a304,29,50),(67338,29,51),(0x4e5b4,29,54),(0x33c1b,29,58),(0xa354a,32,36),(23412,32,45),(0x4308e,33,36),(31098,33,37),(46634,34,48),(0xdd3ba,35,46),(0xc318e,36,43),(0x1630e5,36,46),(0x160457,36,48),(0x3bd24e,36,52),(0xe22f8,36,54),(0x1c54ca,36,56),(51550,36,57),(0x14d367,37,45),(0x30b26,37,46),(2348,38,45),(8263,38,47),(3208,38,49),(32896,38,53),(3420,39,46),(5753,41,47),(12005,42,46),(5734,42,51),(0xd2f01,43,45),(0x689d6,43,46),(0x28d7a,43,49),(0x2d83f,43,54),(0x554c2,43,57),(0x258631,44,46),(0x16341d,44,52),(0x27c5d,45,55),(0x150a65,45,58),(0x5889d,46,57),(0x96193,46,58),(0x4967d,48,49),(0xa00e5,48,58),(0x417e4,49,50),(61953,49,57),(0x211c3,51,53),(0x93048,51,57),(0x706f4,52,58),(0x55b56,53,57),(0x1100eb,53,58),(0x308f2,54,54),(0xafa8e,55,57),(26087,57,57),(0x2344f,57,58),(0x311fa,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(62373,![1,-3,2,-1,-4,-2,2,3,2,2,4,-3,-2]),(435,![25,-23,40,7,-18,34,-1,-37,-26,-23,12,13,-24]),(2568,![11,-40,-24,36,16,-10,7,2,-5,-11,9,7,16]),(2203,![34,11,-4,-21,-3,-40,14,1,15,-27,5,39,-14])]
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
theorem conclusion : AffineWireTree.Solves t3716 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3716

namespace W113Vega13.C00.N3719
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3719
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3719.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x53b209440726c49f2fa6d7e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x77432aa85aa04740e3878a4,0x1000120101100,[.raw 2 0x1fdf75f 25 0x13c020a3405310a2c0a2b0220021e021d021b021a0a0d2315]⟩,⟨2,0x75ab4ebbe753ddb3c013174,0x1000210101100,[.raw 2 0x1ff775f 22 0x13c02012a01290128012701261421461d141a01af11]⟩,⟨2,0xbe85dab9305ef40f40ba80a,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13c02012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x22c82b674d1a5f0d1a3ba36,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020136022404]⟩,⟨2,0x9ea9a8ec40bedd20b1c5ddc,0x1110010000121,[.raw 2 0x15f7fdd 23 0x13b02053c05390a320531052f0a2d052b061d04190f13]⟩,⟨2,0x2a9fbf0c7d119dfcc7c86a,0x1000120111100,[.raw 2 0x1fdf55f 21 0x143c053405300a2b022102190218040d1411012c02]⟩,⟨2,0x8e64deb3d1ce7e59b9122fc,0x110101011002,[.raw 2 0x35ddd7f 8 0x136022404013502]⟩,⟨2,0x7e2fbac40808ef3eeddd50,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x7545aecd0ceeecc6cb81b12,0x100200111100,[.raw 2 0x37ff55f 19 0x12b020f3c05390536061d0219020e0a0c050f]⟩,⟨2,0x1863cffb3fc15cf58547110,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x887cae9f46be692328b9db8,0x110201001110,[.raw 2 0x35fdf57 23 0x12d020f3c053b053a053805310a22041d0218040d0f13]⟩,⟨2,0x2f4b9255441f5a2748c7ea4,0x1001010111002,[.raw 2 0x1f7757f 12 0x131020c04013b013a012d06]⟩,⟨2,0x32542f6b09d3e82eac8fb8,0x100120101100,[.raw 2 0x37df75f 12 0x13c012c012b060134020c04]⟩,⟨2,0x4acf88f6cb04e9c32e06672,0x1001010201110,[.raw 2 0x1f77f57 23 0x12f020f3c053b053a05360a2414230220061d020d0a13]⟩,⟨2,0x23df099f043f9e6180aa572,0x1001010100112,[.raw 2 0x1f777d7 8 0x135020136022404]⟩,⟨2,0x4bd535b36fd5bd67a4439e,0x111001210011,[.raw 2 0x357ddf5 27 0x12a02b62314200a1e481d0a1c141a0a160a13140d01cd15013c02]⟩,⟨2,0x6491bf27a7026a6e24d790,0x110101210001,[.raw 2 0x35dddfd 23 0xf3c053b053a05360a2414230220061d020d0a13012f02]⟩,⟨2,0x1021f180dfb418e28c61f7a,0x11021010011,[.raw 2 0x3d7ddf5 8 0x13402013c020b04]⟩,⟨2,0x2693be0813e432f217e6ea6,0x1001210110001,[.raw 2 0x1f775fd 23 0xf3c053b053a053805310a22041d0218040d0f13012d02]⟩,⟨2,0x2c27e3f4d3a6f12fc1b70c8,0x1011011200011,[.raw 2 0x1d75ff5 12 0x1390138012c020c08012b02]⟩,⟨2,0xc456d74e5edfd7c267c68a,0x101101211000,[.raw 2 0x375dd7f 14 0x132012c012b06013b0139013806]⟩,⟨2,0x3034d43b4d164e98a0e46e2,0x1011211000011,[.raw 2 0x1d75ff5 19 0xf3c05390536061d0219020e0a0c050f012b02]⟩,⟨2,0x5a8de6654c8b1fb6df0e9ae,0x10020101110,[.raw 2 0x3dff757 19 0x139020f3c0536052b041d0219020e020d050f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3719.length) := [(0x1efee1e2146eee50a52210c,2,40),(0x8e15e08a61c783fb314061c,13,14),(0x8fd53d86635cd0add093a0c,13,25),(0x665faa7f70232527fdd3dd8,13,26),(0x2208514b1681efe5ce4a9cc,14,19),(0x165e93bbb6ece4ff6ad996,14,41),(0xa249c98fa594bfb7456436,14,42),(0xd61e894db9d344d0f3f78d4,14,44),(0xdc45a328ceddebf6ba1ed88,14,59),(0x70f396a89db74d586c88468,17,19),(0xf7bed3c88b0a08d0f9982e,17,43),(0x631d4314f17e3ad19b5dbc0,18,24),(0x10a2a5de1507c64dceca9a0,19,24),(0x26cadcc2a5344acb4530690,20,25),(0x7ede30d8c7f0912a71c3ff4,21,25),(0xe9611b0bed1f33fe98aa7a,21,60),(0x3993b9f09f98093b561514,22,24),(0x1ff78bc0a3d39eebe4aa100,22,25),(0x7774072c07e4628ebff20ec,22,26),(0x1bbe3d0fcdb56f7fb8ce8b4,23,48),(0x10619305085b1626ad75eb6,23,57),(0x170097235175f72cf1d38df4,24,35),(0xc5f1279927dde42530d5f0e,24,57),(0x15691ffa5d32a67a0d6714e,25,41),(0xcc8a461958f3374d222f40,26,35),(0x11812ca69b4f44274c9bb6a,26,54),(0x74f1a03026262f7d80d1aa0,26,59),(0xa92da381497516b9b43dd58,27,29),(0x26a16fb55a189359d62f1c,27,54),(0x11f25926422e20ff891962a,27,57),(0x5405fef9e1e0aa2c5d78912,28,43),(0x50f7b4ea7d8cbee69de2d58,29,29),(0xfb4ba77a4cb6ef64a47ee04,29,32),(0x1c68badc0a570a8499b80c8,29,39),(0x94040b01743f744a8796fb6,30,48),(0xfa53e7be3bd12f53646c28,31,33),(0x337ad7b7e3263403392ecb8,31,45),(0x10da3ece05695faa14eb39d8,31,48),(0xb34996d18283b96d608238c,31,54),(0x116b6a05b7fa6a81e8295040,31,57),(0x41f4331c35647340440e30,31,59),(0x32f26f12ce975f9ae630820,33,54),(0x623d9fa21007efa87675cda,35,38),(0x11d2079dcd98c158d0c943a,38,43),(0x27bf96b38f18f11c44ac0e6,38,45),(0x44de040d7a91cd334391d0a,38,47),(0xed788de02087aca25a43ff,38,53),(0x836b5c34cfc53a95136016,38,57),(0x1a23c67fdd8c1063b9b7843,38,58),(0x443c3ccaec379d4c978557f,38,60),(0xb9df99da6ecf45089ca9cf,39,45),(0x1a258ab6a9092c258df4747,39,52),(0x34a836b7bcde0968934bd69,39,59),(0x2a9a2dfa9afe6492b8bf721,40,46),(0x7e812c59e818c7695cdabb,40,48),(0x25081754e422c8909e6e4af,40,52),(0x5ce3d264358395806acd13a,40,54),(0x13382c4690c9b5298a2478,40,59),(0x682a9d84c53a007936dcb31,40,60),(0xce2a51ffb414b9e2e68f1b,41,45),(0xefbbe8fd714d6d6698e1b,41,52),(0x66c8c0ba195481c06ae7076,41,54),(0x2301d400de65e1eef439659,41,58),(0x367ef29ffa6b24d833feab4,41,60),(0x1a41786531f6bde91c7f10,42,51),(0x35cc1ac0336f2f31616b78d,42,57),(0x3477f745881335aca9a6b1b,42,58),(0x2a942cf7ed7fbadef71ca25,42,60)]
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
theorem conclusion : AffineWireTree.Solves t3719 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3719

namespace W113Vega13.C00.N3720
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3720
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3720.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x122d2d2d66945fe39eb7,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0xc7c9e8a46eb4b8a1356,0x110010002111,[.raw 2 0x35f7fd5 10 0x13b0131012d06013202]⟩,⟨2,0xd183e25b97c668986c3,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13b02013202]⟩,⟨2,0x7dbbb4ae2f510329b18,0x110010001112,[.raw 2 0x35f7f57 10 0x13b0131012d06013802]⟩,⟨2,0x27397b5c8596e1865a2c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x23a68d9e9216d2f9f3fe,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x8b49b81e6555613c2a0,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201390138012c020c08]⟩,⟨2,0x5bfb1d45f9d822150f5,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xf0edaa684232ae7bb3,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x31758da9e1ec647f18ae,0x1020110101100,[.raw 2 0x1fd775f 6 0x13702013c02]⟩,⟨2,0x1115152e99d4c73a9d6,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x7e8c48add901941c6b0,0x110101011002,[.raw 2 0x35ddd7f 8 0x136022404013502]⟩,⟨2,0x129102526344f534f004,0x1001101112000,[.raw 2 0x1f5d5ff 10 0x13202013b0131012d06]⟩,⟨2,0x80db15ed471c5eac47e,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020136022404]⟩,⟨2,0xf88e5141b787db2fc4,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f02013c022404]⟩,⟨2,0x1529b429799ebf1addc4,0x110101010021,[.raw 2 0x35dddfd 8 0x13c022404012f02]⟩,⟨2,0x81f3e7f00fc852ec0e6,0x110101012001,[.raw 2 0x35dddfd 8 0x136022404012f02]⟩,⟨2,0xcb5e1537a2ae5fdc226,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,0x29e9162edf6bf98f3f6,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩,⟨2,0xb3b234178b3ea847b30,0x1011011200011,[.raw 2 0x1d75ff5 12 0x1390138012c020c08012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3720.length) := [(0x123fd341cd607b992536,2,39),(0x57331442e0a5f4d777c,12,40),(0x80571138b2264796ef74,13,45),(0x9751c4751b393ef2b60,13,49),(0x1406fbb33855ceeea446,13,54),(0x3339536194002d047c6a,14,44),(0x36d1d19b78656c376b9d,14,59),(0x498e3ae7f8a883c5fbfb,15,59),(0x18f0b213c6941afaea30,16,59),(0x1f45fd97493522292986,18,48),(0x96d6246ffee0b83d934,18,54),(0x36e92d875a93a12eeb8,20,25),(0x4953b67d81c04dfd1528,21,36),(0x44d847bd44922d3076a6,21,57),(0x7b8853108ad93c79cc16,22,43),(0x264a7aaba84eca4e237c,22,49),(0x1168bd2e2edb53c94b0,22,57),(0x483658fc2475f1d5b678,22,59),(0x28294af692491629a4d8,24,29),(0x979816ad2cc011f809c,24,34),(0xcc876005d04601d61510,24,35),(0x1f044921e36eefc6bf0,24,40),(0x2b1f8913520ca87ff45c,24,44),(0x10f9a8530e58316d3dd0,24,58),(0x38d156a0c9f3be59dd4,25,29),(0x2183e7aee7d7ef7e8084,25,36),(0xffce07d13e8db8068,25,40),(0xff9ce3525d8d52528fe,25,52),(0x1fb3182b2c8c91989274,25,55),(0x5eb0df4364aefe01c6ee,26,59),(0x193825acbba8be0a797c,29,33),(0x1b965ff93b00e1aee836,29,43),(0x344e7cefbee7ee3fa30c,29,45),(0xeaf118d16d0eb4122c2,29,49),(0x8f9a42ee9d244c6b20d8,29,51),(0x35af8fbd431bd3ad19a2,29,52),(0xc967080464061043064,29,54),(0x2a877240ce6009ae47d6,29,58),(0x25bde6e33b9c580919a0,31,54),(0x6b72ce6f92791df43734,31,57),(0x2482216ffeabd12d63fc,31,59),(0x1474df308213ed2ab5838,32,36),(0x3eac5e40bdc8fe54c932,32,45),(0x52c260271f4dddb2b678,33,36),(0x11e51ac305f5c28b9786,33,44),(0x8afbb39b85cbf92e5704,35,47),(0x86ae194324d8e123ff4,36,40),(0x30c376eaa765e15f3a40,36,48),(0xcf7217ff68ebf54f5026,37,58),(0x80a6c5af38276b1c511,38,47),(0x5012058a2dfa8027af,38,58),(0xae6771c56fc3057400e,39,45),(0x6f5ad771dd233da65d5,39,47),(0xb606ebfc9d37ba0d490,39,48),(0x3ce7f534402ecaf0fab,39,54),(0x48649b98a50484c6451,39,58),(0x47ab00522c5e309233e,40,46),(0x6c6b25512d445729fd9,40,49),(0x5eeea4774a618e8d526,40,54),(0x369c7efeda6c4c8322c,40,56),(0x793dc2768f227ffecbe,40,59),(0x4302f2bd2db9c9bcfc2,41,45),(0x2bd728a089134cea9d0,42,57),(0x15229629ea884b42b0cb4,43,43),(0x14c7f1c2ba8c27b1aef,43,48),(0x13d43164e5af1f1203fe,44,52),(0xc4805b8bcfb1781fec96,48,49),(0x1ddfb916edaddf632552,49,49),(0x7067cf216cbe9e44d04e,49,52),(0x55d07041d17f80f6ec9,53,57),(0x7c86a5c2d67bec45dc92,55,55),(0x14a13fcea62a4c519ec5,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t3720 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3720

namespace W113Vega13.C00.N3722
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3722
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3722.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x68507a1c680e850414,0x110101012001,[.raw 2 0x35dddfd 8 0x136022404012f02]⟩,⟨2,0xe6cb82ebd61782cd0,0x110101011002,[.raw 2 0x35ddd7f 8 0x136022404013502]⟩,⟨2,0x351da2952c29f0b9b0,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013c0137012c06]⟩,⟨2,0x5694da5811872c7c64,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13c0137012b06012c02]⟩,⟨2,0x23a06189852ed964d0,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c02013c0137012b06]⟩,⟨2,0x22756a6dc60e8a5f34,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x114b0929232d3618fa,0x1110012000111,[.raw 2 0x15f7fd5 10 0x13c0137013306013b02]⟩,⟨2,0x57e1486f32781f659c,0x10110101120,[.raw 2 0x3dd775f 21 0x53a0f390a24021f021d0218021402101411013c02]⟩,⟨2,0x3b6430a9f42251618,0x210110101100,[.raw 2 0x3dd775f 10 0x137012c012b06013c02]⟩,⟨2,0x8bce95609d3a7cd78,0x2010110101100,[.raw 2 0x3dd775f 6 0x13702013c02]⟩,⟨2,0xa783e1b50e4de9ce,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x13702193c053b0f3a0f390533142c142b1e23021d021a06132d17]⟩,⟨2,0x1970549260d212749a,0x101001012011,[.raw 2 0x377ddf5 10 0x13c0131012d06013702]⟩,⟨2,0x3e11b594867b836d04,0x2101001010011,[.raw 2 0x377ddf5 6 0x13c02013702]⟩,⟨2,0x5b5dbe539796397e7c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x323f00a7e53c3bcea6,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013c013901380137012c0a]⟩,⟨2,0x1771dae159641486c8,0x1102111000,[.raw 2 0x3f5f57f 10 0x13b02013c0137013306]⟩,⟨2,0x17bc91360fa6935974,0x1001010112001,[.raw 2 0x1f775fd 10 0x13c0137013106012d02]⟩,⟨2,0x4084b4868b752f85f0,0x110101002110,[.raw 2 0x35ddfd7 10 0x12d02013c0137013106]⟩,⟨2,0x1c9440c6ece51b241a,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020136022404]⟩,⟨2,0xb9fd5b94655a8782e,0x1110010200111,[.raw 2 0x15f7fd5 12 0x13c01370133022208013b02]⟩,⟨2,0x21b3bdabfc6a533044,0x1110010201110,[.raw 2 0x15f7f57 12 0x13c01390137020b08013a02]⟩,⟨2,0x106eea90c62acf4648,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13c013901380137012c0a012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3722.length) := [(0x1851494efb6b40b3f8,13,47),(0x37fe5263aaaff4a2ea,13,49),(0x4a8cea0ed3029ea804,14,14),(0x896cd3c30475ce0064,14,29),(0x11e21173195c387b9a,14,46),(0xf2d6c3b080310ffd8,15,36),(0xcb91aa08f57a23d720,15,47),(0x15cc351f296559a1ea,15,60),(0x54596194544eb07c82,16,57),(0x75501df7d37f26121c,17,60),(0x8c572d9657e676b82c,18,43),(0x1a42888804974429fde,18,48),(0x1071ef74c7b32a27232,18,57),(0x125fccb9d97a18fafaa,20,57),(0xa5c8a8d08615da10c8,21,36),(0x258976a143565b9fc8,22,24),(0x1ecb33221afff535ee0,24,34),(0x44e1339e09172b2b6,24,42),(0x16636765dd83e205368,24,44),(0x1fbdad4cedac8449e8,24,55),(0x9ef80c952ee82ccc16,24,57),(0x1d2c29e07fbf5005a4,25,46),(0x177022c3ada81e86a6,27,51),(0x43c2a382cadb059874,29,31),(0xa2ea9fe2c1906efdb8,29,45),(0x323d46d891dded3980,29,47),(0x424f4c763fad05c71a,29,51),(0xbe4d24b1ec8b8d465e,29,57),(0xba29be3d4bceb8674,31,36),(0x6e520453b9215a2bd2,31,57),(0x28692bbd8ca1972039c,32,36),(0x7321e6f13212144f5e,32,45),(0x22583962ae5aefdd8ec,33,36),(0xe8c7f1f1aa2317fe82,34,47),(0x16227c81df92d85644,36,38),(0x3f49b68339a3dd26d8,36,40),(0x13086e777623002070,36,41),(0x13477caec7a2785503d,37,59),(0x8503d3aee71edc4d,38,45),(0x275933fafe30edb8b,38,60),(0x8ca8df025a23a6ea2,39,45),(0x8e5530d651cb71f9a,39,57),(0xddfe629974299f34,39,58),(0xd574ed1b5337583b8,39,60),(0x3f05c5176994e458c6,40,46),(0xc2d6b89f7b661e3f6,40,48),(0x1fc5ff6782f87290b2,40,49),(0x12d4bd7c1217b3c50,40,58),(0x1b16e20b057c7082af,40,59),(0x2dec74cc71019b1f1e,40,60),(0xaea5ebd3656bbfb0b,41,45),(0x681eb7f503b271572,41,49),(0x57e86c81e95b17805,42,58),(0x6209ed2aeabaed5aa,42,59),(0x298cf8aa4468021e4d0,43,43),(0x247c7cb4adb76ae2111,43,45),(0x248cf2363bf550b5c4c,43,53),(0x87e732d16a18788f4d,43,60),(0x599ce2d35f245389188,44,51),(0x25b856572514354f98,44,52),(0x2a12a7481cb6f72494,44,58),(0x22aa8cbea1baccea074,44,59),(0x28dd48ba3d345e5a4b9,46,51),(0x136ff7389e4c35da926,46,57),(0x1f097b743350d2f22dd,47,48),(0x5833440812d132c524,48,55),(0x1ffee1e8d79c756e6b8,55,55),(0x184c57de8d07aad09d8,58,58),(0x1a36c0eda494b4d5ea2,59,59),(0x28f0314c508769e278e,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3722 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3722

namespace W113Vega13.C00.N3726
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3726
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3726.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3f8db,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x189c9,0x110010002111,[.raw 2 0x35f7fd5 6 0x13f02013202]⟩,⟨2,98142,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x23447,0x110010001112,[.raw 2 0x35f7f57 6 0x13f02013802]⟩,⟨2,40756,0x1110012000111,[.raw 2 0x15f7fd5 8 0x133020c04013b02]⟩,⟨2,23393,0x1102111000,[.raw 2 0x3f5f57f 8 0x13b020133020c04]⟩,⟨2,0x34153,0x110101012001,[.raw 2 0x35dddfd 8 0x136022404012f02]⟩,⟨2,22965,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,6438,0x1011011200011,[.raw 2 0x1d75ff5 25 0xf3d053805360a32142c142402190416021502121915012b02]⟩,⟨2,89396,0x1010010201110,[.raw 2 0x1df7f57 14 0x13f013d0132060138012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3726.length) := [(2449,0,0),(5404,0,1),(6427,0,2),(5739,0,3),(4369,0,4),(5693,0,5),(5337,0,6),(5311,0,7),(6079,0,8),(6049,0,9),(4787,0,10),(5661,0,11),(4862,0,12),(3308,1,1),(4505,1,2),(5893,1,3),(6905,1,4),(5155,1,5),(5061,1,6),(5493,1,7),(5085,1,8),(5117,1,9),(5503,1,10),(5281,1,11),(5678,1,12),(2649,2,2),(4156,2,3),(6020,2,4),(5684,2,5),(5960,2,6),(4937,2,7),(4692,2,8),(4729,2,9),(6054,2,10),(5936,2,11),(6048,2,12),(2923,3,3),(6496,3,4),(4962,3,5),(5516,3,6),(6099,3,7),(5220,3,8),(5189,3,9),(6242,3,10),(4956,3,11),(5944,3,12),(0x20dd6,3,61),(2949,4,4),(5740,4,5),(4464,4,6),(4998,4,7),(5601,4,8),(5559,4,9),(4254,4,10),(5818,4,11),(5001,4,12),(0x20b862,4,36),(2858,5,5),(5514,5,6),(5033,5,7),(5156,5,8),(5131,5,9),(5466,5,10),(5812,5,11),(5638,5,12),(2809,6,6),(5668,6,7),(5871,6,8),(5885,6,9),(5346,6,10),(5336,6,11),(5181,6,12),(3212,7,7),(5954,7,8),(5943,7,9),(5908,7,10),(4732,7,11),(5461,7,12),(2665,8,8),(5341,8,9),(6299,8,10),(5057,8,11),(5839,8,12),(2658,9,9),(6301,9,10),(5061,9,11),(5832,9,12),(2469,10,10),(5154,10,11),(4887,10,12),(3004,11,11),(5499,11,12),(2558,12,12),(0x2f9d07,12,54),(0x2ede7,12,63),(0x2dcd5,13,29),(0x72c60,13,36),(0x12b104,13,47),(0x9ac64,14,36),(0x6bbb4,14,45),(0x2df4a,14,61),(0x2121f,16,62),(68340,18,24),(52749,18,61),(0x2a15f,20,63),(0x9939e,22,43),(0x86454,22,61),(33224,22,63),(0x277d4,24,34),(0xb795d,24,36),(52389,24,44),(0x1e95b,24,45),(0xe78d1,24,47),(0x1fd7a,24,59),(0x3e7af,24,61),(0x22b0f8,25,36),(0x59a62,25,54),(0x3b103,26,36),(15316,26,54),(0x125898,29,36),(3649,29,38),(0x34812,29,43),(0x21a83,29,45),(0x4c4e6,29,47),(59213,29,57),(0x45920,29,59),(3285,31,61),(0xb74b6,34,43),(0x117bef,35,46),(0x3bc2e8,36,43),(0x21d71f,36,46),(0x4338e,36,52),(0xb94f3,36,54),(0x53da53,36,61),(0x22e9f4,36,62),(27242,39,45),(7061,39,53),(32807,39,58),(54682,40,46),(8253,40,49),(10260,40,58),(16047,40,59),(59624,40,62),(4660,42,45),(0xf289d,43,45),(0x632fe,43,46),(0x137030,43,47),(0x1eb1b3,43,50),(0x3bfe9,43,59),(0x254291,44,46),(0x1b189b,44,52),(0x8b5ff,44,58),(0x38697,44,62),(0x36b9f,45,45),(0x135059,45,60),(47590,45,61),(0xbeb4a,45,63),(0xa57e6,46,63),(0xf1fb1,47,54),(0x272a52,47,61),(0x1b950,47,63),(0x436d1,49,54),(0x13ded3,50,61),(0xd1977,54,62),(0x52fee,55,63),(0x409a7,56,61),(0x33283,59,60),(0x53d3d,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(7,![14,-40,20,-26,-35,7,19,-4,5,5,7,6,-2]),(1767,![1,2,25,-21,23,19,-12,-40,-20,-20,-23,31,0]),(367,![38,-16,-40,-30,38,-10,17,3,-27,-27,40,-4,28]),(1032,![2,-17,-14,-16,15,28,-17,12,0,0,-10,-25,-40])]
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
theorem conclusion : AffineWireTree.Solves t3726 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3726

namespace W113Vega13.C00.N3727
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3727
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3727.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x751deac7caec78,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x18f2ac50c1aeb46,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3e97b9d098ac80,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x17bd37fe498a94a,0x1102111000,[.raw 2 0x3f5f57f 8 0x13b020133020c04]⟩,⟨2,0x76b8854f78c890,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13f020133020304]⟩,⟨2,0x1899810602f6fea,0x110210001111,[.raw 2 0x35f7f55 12 0x12f012e012c022408013f02]⟩,⟨2,0x5d94adda616efa,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020f3d053805360a32142c142402190416021502121915]⟩,⟨2,0x45ba8129ecab06,0x110010201111,[.raw 2 0x35f7f55 10 0x139020b020006013f02]⟩,⟨2,0x129cbb4f3c5c208,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13f012f012e06012c02]⟩,⟨2,0x31b4e15c32aa4e,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x10e17313b4157c2,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x10f65d6e9687a82,0x112101010001,[.raw 2 0x35dddfd 10 0x13f012e012c06012f02]⟩,⟨2,0x159b50d73c60daa,0x110101012001,[.raw 2 0x35dddfd 8 0x136022404012f02]⟩,⟨2,0x52c04d8ff84f24,0x120101011001,[.raw 2 0x37ddd7d 25 0x136022404053f0f3d053c05360a2f0a22041d0218040e1413]⟩,⟨2,0x4e24f27d19cca,0x1011011200011,[.raw 2 0x1d75ff5 25 0xf3d053805360a32142c142402190416021502121915012b02]⟩,⟨2,0x1de0d226b19076,0x121101010001,[.raw 2 0x375ddfd 12 0x13f012e012c06013d020304]⟩,⟨2,0xefbc949fe26e82,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c02013f012f012e06]⟩,⟨2,0xe704183ae21c46,0x1020010101110,[.raw 2 0x1ff7757 12 0x13d020304013f012e012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3727.length) := [(0x79f4cc4122d0950,3,13),(0x152496883cc98a94,11,46),(0x4e288aca4d9aa4c,12,13),(0x18cfb66de838028,12,26),(0x20a569ababa5ac,13,13),(0x18cf8671bf79dc8,13,29),(0x255d7429b5aeb98,13,36),(0x246fe9535979d04,13,47),(0x273357ff7966460,13,49),(0x930b1686bb59cf8,15,36),(0x12abe60d97df594,16,25),(0x46fc39f9c12d84c,16,49),(0x203fcdb99bffee2,16,61),(0x2e41d856ea4d5c4,16,62),(0x99ef33c92128d0,17,45),(0x20a569ababa5ac,18,24),(0x9ab57d31642e3ca,18,43),(0xad34719bd424522,18,54),(0xa3b9a133c69fc60,18,61),(0x5ac316470a0472e,18,63),(0x7da8ab13b795fa,19,43),(0x15eb9395330da9a,20,54),(0x208fca15d81f7c6,22,43),(0xdc25dd683f2e18,22,61),(0x355c0a3e8c8e236,24,45),(0xf389ee792618e0,24,47),(0x41d8980e59ffcf2,24,49),(0x29ff3ea359f9a9c,27,36),(0x20404b6fa4079f8,28,36),(0x55047cef7c3d440,29,36),(0x9d877bee67ab3a0,29,43),(0xa18edb0635e5906,29,44),(0x22ca336ad51350,29,45),(0xcb08d26b7d1614,29,49),(0x609299a73c74c1e,29,51),(0xdc589ded8ec608,29,54),(0x3abc333c27ee7f4,29,57),(0x20c0cbb6d37770e,31,54),(0x1545f119b7bffa50,33,36),(0x469ac56046b9b34,34,61),(0x9e6e6b904c907d6,34,62),(0x13407a750ce31332,35,46),(0x1ac664a365a30b8,35,60),(0x28b008747034dc,36,38),(0x940d7158e11f3a,36,40),(0x2524d97bbca6b2,36,41),(0x1ac429a8caa79150,36,43),(0x8a171ea599028c4,36,49),(0x43bf6d9731ea79,38,45),(0x5c50290a96f2d3,39,45),(0x41a2666679ba4e,39,46),(0x6795ca35567e79,39,61),(0x465a2f7f3b3c4,40,45),(0x2196366f523cef,40,46),(0x2a70d0f3d60f88,40,49),(0xf32d4368c9285,40,54),(0x34affd9ad10acb9,43,45),(0x1ac3461cec5e6dc5,43,47),(0x4a45b3e0f54a5,43,50),(0x13cf7f610b2ce29,43,63),(0x4038b52729b72d6,44,46),(0x852d17d0ce09da3,44,51),(0xf986c3b6193629,44,52),(0x4e8b02db15646c3,44,61),(0x3d084a0bb657e44,45,63),(0x8f6ebb041be73a,47,47),(0x8734d2b28fed67c,47,61),(0x7da7a496a442aef,49,49),(0x12f411aaa91e232,53,61),(0x16a2fe58452bb6f,58,60),(0x574553bde541a12,59,59),(0x22fbc3e7a7f100b,59,63),(0x7ed68392ebbd1cb,60,60),(0xaba8d43656a7976,63,63)]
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
theorem conclusion : AffineWireTree.Solves t3727 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3727

namespace W113Vega13.C00.N3728
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3728
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3728.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2e72696e96d3635af2967f6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1a30e982be0f6ee25493ee8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x741bd5652fed0ba6cedc1a,0x1112010000111,[.raw 2 0x15f7fd5 21 0xa3e053d052f0a2e02180213060e0a0c1411013b02]⟩,⟨2,0xf364ab9afc1bbef4d66f40,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020f3d053805360a32142c142402190416021502121915]⟩,⟨2,0x1220283e2e36a657bc9f922,0x110201001110,[.raw 2 0x35fdf57 25 0x12d020f3e053d14380a31052b1e240618020e020d0a0c1915]⟩,⟨2,0x17f23be9918cf853dec9680,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0xe303ff4152469be593aaca,0x120101001110,[.raw 2 0x37ddf57 27 0x12d020f3e1e3d143819360a31052b1e240618020e020d0a0c1917]⟩,⟨2,0x732c96df01e4f426cbe578,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,0x89e1e9812d50ca720611e8,0x2101111000,[.raw 2 0x3fdd57f 21 0x13b020a3e053d052f0a2e02180213060e0a0c1411]⟩,⟨2,0xe07299a07c56f2ceb6ca2,0x1102111000,[.raw 2 0x3f5f57f 8 0x13b020133020c04]⟩,⟨2,0x94e172bab7e1ece39e8672,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x4c843e5532b7131de0e3e4,0x110101011002,[.raw 2 0x35ddd7f 8 0x136022404013502]⟩,⟨2,0xf47042d20a0d8cc4fb3582,0x120101011001,[.raw 2 0x37ddd7d 23 0x136022404053e0f3d053b021d021802160211020e0f11]⟩,⟨2,0xe8d38a50101601644f4a02,0x110101012001,[.raw 2 0x35dddfd 8 0x136022404012f02]⟩,⟨2,0x8b33ebe3f24de6d30582ee,0x1021010110001,[.raw 2 0x1f775fd 27 0xf3e1e3d143819360a31052b1e240618020e020d0a0c1917012d02]⟩,⟨2,0xdc7abdad35455ecbad636e,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020136022404]⟩,⟨2,0xf90ab23e1162038bd2a7c,0x1001010200111,[.raw 2 0x1f77fd5 14 0x13502013d013b01360224020b0a]⟩,⟨2,0x1375787938145357992f37c,0x11011200011,[.raw 2 0x3d75ff5 12 0x1390138012c06012b020c04]⟩,⟨2,0x6fe27f580418a91bcb1e2e,0x110101211000,[.raw 2 0x35ddd7f 14 0x13d013b01360224020b0a013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3728.length) := [(0xa9c84f7d09de8716ca534dc,12,13),(0xf693674fa3889057c5ac56,12,38),(0xd672c381dea141b3edda88,13,18),(0xadc8b323785e870408852c,13,31),(0x1908eb598300e43b5345300,13,45),(0xb7881e8fae62c8b375e934,14,14),(0x117663a0c18daecd79d694,14,16),(0xcf3e14a3aed45c37a29a68,14,24),(0x89b10c617995463d92d610,14,31),(0x245755e61a17b90ccee652,14,42),(0x30ce2399399f58709ac683e,14,62),(0x4304f894be0d7aac0b56bda,16,46),(0x602c7bcddd6b55f83757c2,16,54),(0x944cf426aa9763b058b61c,17,29),(0x5fbb948b5f7c46c53ba9e30,17,43),(0x69da8ca192c4df79ab01e4,17,61),(0x13706b031c690da4e99f570,18,24),(0x2de6de6b7d112139e329cae,18,48),(0xb34bdfead0c8ecea65abf4,21,36),(0x32480255c6ebe1da13d7498,21,61),(0xf32c3537008be8ee4f0f5c,22,24),(0x6cea15673890254b3cf066,22,43),(0x18a14c121936ef251a04970,23,25),(0x12a581f0ea49d7796d26210,23,61),(0x2d767d87465f80e02611a2,24,40),(0x3c72fde09418358bf53a2,24,42),(0x34d92e7c6c8c04777998e76,24,47),(0x2fdc1a4204f9504141945f0,24,53),(0x1a3f4b394ce811bab3c401c,24,62),(0x49c7b2413eb089c2de94dbc,25,29),(0x22d3d6b2be942f7fd5916c,25,36),(0x25414c6a0792ee9fd92ca64,25,48),(0x8aab04e1d38706e83fa1b8,25,56),(0x30261a2e912f7a38b04bb78,26,43),(0x50345f53d20597be679b6a,26,46),(0x47832877a8259f314240682,26,61),(0xbbb19b23c724dfcd750cf7c,26,62),(0x11ada7944683eaf5f590830,27,62),(0xadfe86a2fd3780bbaaf32,29,39),(0x73306ce2e23270113ee381a,29,45),(0x6e5fbc252889859866c62e2,29,51),(0x1902f64dd0d26ac032a0766,29,59),(0x5468166f1e7a64aa2cac088,30,61),(0x52fe582a9de7c4d451e7a88,31,36),(0x33ad4e2939f79a6ba0f1cf4,31,46),(0x15a0b4a277efd235eeace66,31,51),(0x26779f555cc7bbba696c78c,31,52),(0x32cca76f083c7fc592909d4,31,61),(0x1dabc5aff8ccba6808ec2b4,31,62),(0x15444244cb42b6c75273668,32,61),(0xa409fbc80ba1be5153dec6,33,62),(0x275d99a6f69752843201746,36,38),(0x6d8f80f385dc3805a18270,36,40),(0x7a718fb62af2a467a23fd1,38,47),(0x3757616da68a3e2b088444,38,50),(0x1249b92b3e529794f83f8b8,38,62),(0x78fff19a13facf8b5d32cf,39,45),(0x4fcca18e7087b2edcba7ed,39,59),(0xc3255a9874281d06ae269e,40,46),(0x3b2d188e1e6a96bc972cec,40,52),(0x8246a6fd1a79288c907ce7,40,54),(0xa0c2b6cda4f8d34f89b7c0,40,58),(0xca1a1e807e1ed19bbcca4,40,59),(0x17ce3c593abc223bdec11c,41,54),(0x417b8d8205df2843a7e6e5,41,59),(0x17a51b88cfe4846e70f2b7,42,51),(0x17ce3c593abc223bdec11c,42,58),(0xc23861fa2b69b7a9c7c11,42,61),(0x9c53fac64db55d6d1305f8b,43,43),(0x2779e601b81fed3bced4ca3,46,49),(0x4258b0adeca6f418a99202f,58,60),(0x189d8a44cfe9703938044ff,59,59),(0x3c55f9613caa17ca64b291b,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3728 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3728

namespace W113Vega13.C00.N3731
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3731
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3731.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x502d8d1f9e4bea4a4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x248047e8f44bf2b98,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x24d625041c5820de8,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x3bc85e6cd6ad741ee,0x110101012001,[.raw 2 0x35dddfd 8 0x136022404012f02]⟩,⟨2,0x1a5ac2cbfbd212a7e,0x110101011002,[.raw 2 0x35ddd7f 8 0x136022404013502]⟩,⟨2,0x9ec81b32f7776f2c,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201390138012c020c08]⟩,⟨2,0xed255c6f4c91cebc,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x82efd518d82039f2e,0x10110201100,[.raw 2 0x3dd7f5f 21 0x13c02053f052b1423021d02190413020e140c1411]⟩,⟨2,0x9550351e96db5202,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x129f9b532811a4dc2,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020136022404]⟩,⟨2,0x117f8f61d8465e48,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩,⟨2,0x20d739e33481414a4,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,0x3451f00d6c44e4f20,0x1102111000,[.raw 2 0x3f5f57f 8 0x13b020133020c04]⟩,⟨2,0x11e38dc4d0298d448,0x110010201110,[.raw 2 0x35f7f57 8 0x139020b04013802]⟩,⟨2,0x625cd9db8f0ed57e,0x110101011200,[.raw 2 0x35ddd7f 6 0x13e02013502]⟩,⟨2,0xed48c67fc165d616,0x1011011200011,[.raw 2 0x1d75ff5 12 0x1390138012c020c08012b02]⟩,⟨2,0x100a0e056fe39dcc,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1330222020c06013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3731.length) := [(0x2c211c94afabb7cb8c,12,24),(0x269c564b69820460,12,26),(0x108c15f9588bbbb1a8,12,33),(0xa47663809d21d9536,12,63),(0x115732c1fbc90c4b2c,13,36),(0xb964c293814f95d90,13,47),(0x8d0efb70e432b3852,13,61),(0xed6126ad6d82e8fd6,13,63),(0x46b2e1e3037910960,14,14),(0x576a811c00492bb0,14,29),(0xf686307195ccaf38,14,53),(0xd01cdfdb68bd203e,14,60),(0x11ee46f1de5b4abec,16,47),(0x297923bd2a7d045da,16,57),(0xf1795e791d7c2858,18,25),(0x299e918bffa01664,18,36),(0x5f820f1d6c503fd02,18,43),(0xea6d72628f6dd9ce,18,63),(0x1f45d929e0d41e10a,19,43),(0x5ac69fc2c3f4944d0,19,63),(0x55d4917e9de78cf68,20,57),(0x20db6222a23a52ef60,24,34),(0x16cc3ed56d55df1efc,24,35),(0x45e8eba9e7ed2df0,24,39),(0x946bd99def8888fd2,24,44),(0x50476409c1244142a,24,57),(0x25cbf0ab73c0ef42c,25,34),(0x99dc28d540e4bb884,25,36),(0x208fb31579c2ea0f6,25,43),(0x2f921a2ebec8bf5b8,25,61),(0x8537eb344417d155a,29,45),(0xa2dd875c63672a33a,29,47),(0x6fc5fbf25bb4faa6c,29,51),(0x1669ff7e26580bf1e,29,54),(0x344d472a593aa8fee,29,60),(0x2405df77e845469200,32,36),(0x31ddb7b081eb8cb92,32,45),(0x11f92f843dbafff5f8,33,36),(0x8450797c02a979cf4,34,47),(0x51a5f22de92bc5ae0,35,43),(0x62dd672b164800470,35,58),(0x55249c039c6bd7142,35,63),(0x2446a03a5bc01d910e,36,48),(0x2216939967f5268db6,36,54),(0xbd6fb3407cecf3db,39,45),(0xfeb96ab2498c6660,39,48),(0x6208a177ff5b1764,39,57),(0x72f6372c7f1e6b1b,39,62),(0x6f27492934a3baaf,40,46),(0xed4ab9ff9b58c5f,40,48),(0x280d5f80bfe0f97d,40,62),(0x4cf37d6950e44e28,42,58),(0x1fdca3e67cab80cbeb,43,43),(0x13e29ad900dabda4a8,43,45),(0x13108fa5bc1c802114,43,47),(0x16a39f7257566d700d,43,50),(0x239e3a47be65092d53,43,53),(0x20a7f01c7a6620903,43,58),(0x1c7d38de4d767a9422,43,63),(0x655a11ac4a9aca276,44,51),(0x2561cbbc377977f302,44,62),(0x10e799964c47697e11,46,54),(0x1b8af32c87527960c2,46,55),(0x39aff3befca883536,47,57),(0xacb1658cfdd971f39,48,55),(0x1948aef7c1a0faf4f0,48,61),(0x1790edcf51ad937619,49,54),(0x10ec8f4269ddd42d06,50,50),(0x3c666eb5bf35ce9a8,52,60),(0x1d40e033daf98065d3,54,60),(0xb83e2a3166d1a5a6b,57,57),(0x8d67bddcb8e31a6a4,57,60),(0xc7414eda84df65676,58,58),(0x594509c90d4ece0fa,59,59),(0x1f39a533ad414343e,63,63)]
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
theorem conclusion : AffineWireTree.Solves t3731 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3731

namespace W113Vega13.C00.N3732
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3732
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3732.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x18f9d,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,75717,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x23e7e,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x2267c,0x110101012001,[.raw 2 0x35dddfd 8 0x136022404012f02]⟩,⟨2,0x1f0e9,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,69442,0x1010210100100,[.raw 2 0x1df77df 8 0x13f02013d020104]⟩,⟨2,17649,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,51672,0x1002010101110,[.raw 2 0x1ff7757 21 0x12f020f3f0a3d053a0a36052b061d020e020d1911]⟩,⟨2,15014,0x1010110200100,[.raw 2 0x1dd7fdf 10 0x13f02013d0223020106]⟩,⟨2,17595,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1330222020c06013b02]⟩,⟨2,36870,0x1110010201110,[.raw 2 0x15f7f57 10 0x139020c020b06013a02]⟩,⟨2,24160,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x18aaf,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,14445,0x112101010001,[.raw 2 0x35dddfd 21 0xf3f0a3d053a0a36052b061d020e020d1911012f02]⟩,⟨2,32021,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩,⟨2,2197,0x1010010201110,[.raw 2 0x1df7f57 23 0x139020c04053f143a0f2c142b02130412020e020d1e11]⟩,⟨2,24675,0x1020010101110,[.raw 2 0x1ff7757 23 0x139020c040f3f0a3d053a0a36052b061d020e020d1911]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3732.length) := [(3459,0,0),(3849,0,1),(4587,0,2),(5004,0,3),(5004,0,4),(4522,0,5),(5843,0,6),(5167,0,7),(5379,0,8),(4797,0,9),(7307,0,10),(5093,0,11),(5724,0,12),(3417,1,1),(5752,1,2),(5211,1,3),(5169,1,4),(5131,1,5),(4896,1,6),(5944,1,7),(4874,1,8),(5992,1,9),(4518,1,10),(5340,1,11),(5509,1,12),(3140,2,2),(6033,2,3),(5059,2,4),(6072,2,5),(4244,2,6),(5031,2,7),(4460,2,8),(5389,2,9),(4893,2,10),(5485,2,11),(5090,2,12),(0x7bdd2,2,36),(3144,3,3),(5330,3,4),(5629,3,5),(4561,3,6),(5050,3,7),(5215,3,8),(5244,3,9),(4730,3,10),(5620,3,11),(4657,3,12),(2691,4,4),(4993,4,5),(6046,4,6),(4673,4,7),(6004,4,8),(5238,4,9),(5379,4,10),(5451,4,11),(5250,4,12),(3167,5,5),(5426,5,6),(4476,5,7),(5633,5,8),(5159,5,9),(4463,5,10),(5427,5,11),(4609,5,12),(2983,6,6),(5217,6,7),(5775,6,8),(5082,6,9),(4861,6,10),(4951,6,11),(5668,6,12),(3088,7,7),(4866,7,8),(5637,7,9),(6435,7,10),(4963,7,11),(5513,7,12),(2922,8,8),(5098,8,9),(4935,8,10),(4905,8,11),(5627,8,12),(2787,9,9),(5013,9,10),(5287,9,11),(5318,9,12),(2892,10,10),(5386,10,11),(5120,10,12),(2734,11,11),(5504,11,12),(3596,12,12),(0xe9f13,12,45),(0x125239,12,57),(0x8a5a3,12,59),(54999,13,36),(0x48695,13,47),(4188,18,63),(0x67f71,22,43),(0x3e2e3,24,34),(0x39b54,24,44),(0x248fa,24,54),(3461,25,29),(0x98b85,25,34),(23651,25,61),(0x4f4f1,29,36),(4728,29,43),(0x1e312,29,47),(0xa497c,29,51),(20319,29,59),(0x18ae5,29,61),(0x8cb75,32,36),(0x3ec5d,34,59),(0x1dc0c5,34,62),(0x4414e,35,45),(0x19cdb8,35,46),(0x48c35,35,61),(0x617dc,35,63),(6030,36,38),(0x24e07c,36,43),(0xd0357,36,46),(19320,36,51),(0x1ba238,36,52),(0xac4b3,36,54),(0x79c9f,36,57),(0x1e0c90,36,62),(0x21fd5b,36,63),(16607,39,46),(15378,39,48),(0x4f3f2,43,45),(60025,43,53),(0xb1afa,43,58),(0xe3f9c,44,46),(0x2b6dd,44,51),(0xfc753,44,52),(0x24c40,44,62),(93004,44,63),(0x19968,45,45),(0xb99b5,45,51),(0x57a19,45,57),(0x2132b,47,54),(0xa417f,47,57),(0x1a49c8,47,63),(0x44e71,48,61),(0xa1158,49,63),(0x27c8a,50,59),(0x5196f,53,63),(0x7e4df,54,59),(29250,54,61),(0x3f240,57,61),(0x227cd,57,63),(0x48200,59,61),(64496,59,63),(0x27ad4,60,63),(86423,61,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(104,![40,-18,27,-18,-14,-24,-11,28,-4,-4,-6,24,-12]),(16,![11,3,2,6,17,24,-21,-2,-5,-5,-40,2,4]),(1001,![40,-36,4,18,-1,-3,-28,17,-12,-12,23,-4,-14]),(2403,![1,2,-9,-31,-21,-20,31,12,4,4,32,-4,-40]),(1317,![12,5,-16,-23,-10,3,-1,29,0,0,5,-27,40]),(5480,![3,-3,4,-2,-2,2,0,-2,-1,-2,-1,3,-1]),(124,![33,-29,40,-20,-21,24,-3,-20,-10,-16,-14,26,-6]),(1175,![1,29,33,-7,-26,-35,-30,40,-33,15,16,20,5]),(1119,![21,-23,-7,23,24,13,-40,18,-17,-7,-3,-16,18]),(1335,![40,-21,-21,-23,3,-36,22,7,9,-6,28,6,27])]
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
theorem conclusion : AffineWireTree.Solves t3732 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3732

namespace W113Vega13.C00.N3733
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3733
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3733.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x37f789b239d8cd695328,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x24709273406c5b214f2a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x31d062ca216264497544,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b02233e19371436142d05250a240420041d0a190815040d2d17]⟩,⟨2,0x244387222a0e93b6bd8e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x816f3f921cdabe36d42,0x110100211100,[.raw 2 0x35dfd5f 31 0xa3c0a390f361430282b1e2206200a1d0210060f060e4b17013e0133013206]⟩,⟨2,0x267a2005b6f6c241476a,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x1075d7e3493137f62bce,0x110101001120,[.raw 2 0x35ddf5f 27 0x12d022d3e0a390a300a2e142b0a24061d041a0c1906180c0d4117]⟩,⟨2,0x1e40f2bc814b16430ba4,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,0xda5e56fee8c12389ece,0x11011200011,[.raw 2 0x3d75ff5 29 0xa3e0f3a19390a360532142c05251424021d021906152817012b020c04]⟩,⟨2,0x2c962f38ed14d50f8dec,0x10110201100,[.raw 2 0x3dd7f5f 25 0x13c02053e0536052d0a2b0a23021d04190213020e140c0f15]⟩,⟨2,0x34094f16e2b9ff7d04e,0x1010110201100,[.raw 2 0x1dd7f5f 23 0x137020a3e05360533052d0a2b0a23041d041902110f13]⟩,⟨2,0x92f9bc13ea17710fac,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x25bb513017bf7a1774f8,0x110101012001,[.raw 2 0x35dddfd 8 0x136022404012f02]⟩,⟨2,0x36abaa615a5760726f76,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x16fc962c9210f07b9aca,0x110101011002,[.raw 2 0x35ddd7f 8 0x136022404013502]⟩,⟨2,0xfb14e30dfb295afdf5c,0x1102111000,[.raw 2 0x3f5f57f 8 0x13b020133020c04]⟩,⟨2,0x1b52fd3fdaf9b00e5dca,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020136022404]⟩,⟨2,0x1e10094b6d53c8c40d56,0x1001010110021,[.raw 2 0x1f775fd 27 0x2d3e0a390a300a2e142b0a24061d041a0c1906180c0d4117012d02]⟩,⟨2,0x1094efb3f1951fa214c,0x1010110021,[.raw 2 0x3f775fd 12 0x13e0134012b06012d020c04]⟩,⟨2,0xe996e70564cef84f28,0x1100100121100,[.raw 2 0x17df75f 8 0x12b020c04013402]⟩,⟨2,0x19b259a1e9fd1e4aa5a,0x11011010021,[.raw 2 0x3d75dfd 12 0x13402013e012d012b020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3733.length) := [(0x1374fceb5a4d93025118,13,13),(0xb460b8fe827b001006c,13,24),(0x3552bfb77874f40b5030,13,26),(0x4037d5d7fef3c69bf1c,13,31),(0x394b698daf55e89dae2c,13,45),(0x2945ccaf41d4b5f155fc,13,47),(0xabf55add2f3641a72a80,13,61),(0x33e665b3d45f78a7565c,14,14),(0x1dbbdc7de4abe17470b8,14,24),(0x24ebe94b399fa9bc6fc0,14,27),(0x3829eb2d0e6e705137c,14,31),(0x7796a6a4d3df16de3758,14,60),(0x2713d348a043271c65b8,14,62),(0x4ecdff1d6866ea8d97ba,15,48),(0x5232660875dd193d5fbc,16,24),(0x25e570ea94c79ba0d6d0,16,33),(0x91c12ca06ca418eb7348,17,43),(0xe14fe51a6efe5831208,17,48),(0x92da474bb537bdbddf8,18,48),(0x211ca5972155f065a22,20,51),(0xa5c74a1357f600587618,21,36),(0x763120e3383d5948ba,21,60),(0x1816cab69045cc0ed3e0,22,24),(0xa976af562ffd0085be4,22,46),(0x6a0deacdd8c48300aaae,23,48),(0x1032a8c073bd7ef0c93c,24,29),(0x99823bd79c88864bfa8,24,39),(0x104f8a7a18506d844b23a,24,54),(0x1559121ce3a0a995e6892,24,62),(0x5b2bf270a1df33438768,25,29),(0x16466888ee18d5316b0,25,41),(0x4db98495a7178a95c18e,25,62),(0x16192aaa4e79bf7d2aea,26,43),(0x113d064b0cb9827c06572,26,62),(0x299c83b588a4d063e354,29,31),(0x17c92cb650cda19853ea,29,45),(0x3de6ae24fb44b3e5b128,29,47),(0x20150f0cb3bbc3973a5a,29,51),(0x3c0dbebb86f0610b76,29,57),(0xb6ec4293dd6fd0e7eae,29,59),(0x98fc6a7fdaac94497a0,30,48),(0x7e1c266f528130e47026,31,46),(0x434ba5f7d33563b53ab8,31,54),(0x22261d1d1d732e137450,32,48),(0x77f78e1d98399d81789e,32,59),(0x4f28bf01e072ad19e8e2,32,62),(0x6f7903d9a3bb597be8c2,33,45),(0x10f5173649ee99fe7084,33,62),(0xf5f6560a0ec9a1dc4a4,36,38),(0x160c1eaa5d0436b38408,36,40),(0x20c5194a3830c001e268,38,62),(0x1b879c08a4561c5234f3,39,45),(0x7a54115464fa142c0a1,39,52),(0xe758cf093f1fe5eac83,40,46),(0x8ff8c37cbb539af4618,40,52),(0xb71110d3ab018fba65e,40,54),(0x6f3ee844e12614d5645,41,45),(0x1bb90a0547a4ee24515,41,54),(0x274ed58a5bdba951b6a,42,57),(0x1f5c87b3695c0c438f28e,43,43),(0x451be0df9645330d7d3b,43,48),(0x4c7e7148268e8e1c5102,46,49),(0x5f9ca7b649153c08e2ed,50,50),(0x86e9f65b7d0b8b7b01a7,51,60),(0x36e47c738cb53d43dbab,51,62),(0xf4e84be70ffbf098ee34,52,60),(0x3bebdd74103bd89391b0,56,59),(0xa23caba37b3e3854e474,57,57),(0x61d677663d37cf045f7e,58,58),(0x8b3df8b8c166061b09f1,58,59),(0xf40db5925f1661de4eb6,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3733 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3733

namespace W113Vega13.C00.N3735
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3735
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3735.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x6a3dfc3,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x3a95bf9,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xd1f40e6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xbc8bfd9,0x110101012001,[.raw 2 0x35dddfd 8 0x136022404012f02]⟩,⟨2,0x63a57e5,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020136022404]⟩,⟨2,0x472711d,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x972b0a0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x44613e3,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3735.length) := [(0xcebb4,0,0),(0x19c60e,0,1),(0x19cd3b,0,2),(0x19ccc6,0,3),(0x19d2ec,0,4),(0x19d0f2,0,5),(0x19cd1a,0,6),(0x19d226,0,7),(0x19cf4b,0,8),(0x19cf53,0,9),(0x19c86f,0,10),(0x19ced0,0,11),(0x19cb04,0,12),(0x4fedfeb0,0,58),(0xceba8,1,1),(0x19ce05,1,2),(0x19d1ea,1,3),(0x19cdd6,1,4),(0x19ce7e,1,5),(0x19cb56,1,6),(0x19ce26,1,7),(0x19ce5d,1,8),(0x19ce7d,1,9),(0x19d1c5,1,10),(0x19ccc2,1,11),(0x19d81e,1,12),(0xceb0c,2,2),(0x19d327,2,3),(0x19c9ad,2,4),(0x19cc96,2,5),(0x19cf4b,2,6),(0x19cdbd,2,7),(0x19cac2,2,8),(0x19cabb,2,9),(0x19d5ce,2,10),(0x19d0b9,2,11),(0x19d233,2,12),(0xfe069790,2,34),(0xce6d2,3,3),(0x19caf0,3,4),(0x19ca69,3,5),(0x19d060,3,6),(0x19ce50,3,7),(0x19ce8d,3,8),(0x19cea6,3,9),(0x19d201,3,10),(0x19d2fa,3,11),(0x19ce8e,3,12),(0xce945,4,4),(0x19cc01,4,5),(0x19ce15,4,6),(0x19d344,4,7),(0x19d14d,4,8),(0x19d145,4,9),(0x19c9ed,4,10),(0x19d076,4,11),(0x19cb18,4,12),(0xce63a,5,5),(0x19d8df,5,6),(0x19ca3c,5,7),(0x19d192,5,8),(0x19d18e,5,9),(0x19d2f0,5,10),(0x19d07b,5,11),(0x19c484,5,12),(0xce714,6,6),(0x19cd7f,6,7),(0x19d067,6,8),(0x19d046,6,9),(0x19cc36,6,10),(0x19c783,6,11),(0x19cb7b,6,12),(0xce59f,7,7),(0x19cbc8,7,8),(0x19cbbf,7,9),(0x19d0e5,7,10),(0x19d518,7,11),(0x19d6d8,7,12),(0xce7a9,8,8),(0x19cf6f,8,9),(0x19cf05,8,10),(0x19cc86,8,11),(0x19cf18,8,12),(0xce7aa,9,9),(0x19cef5,9,10),(0x19cc7c,9,11),(0x19cefb,9,12),(0xce648,10,10),(0x19cbb3,10,11),(0x19ce89,10,12),(0xce634,11,11),(0x19d360,11,12),(0xce952,12,12),(0xd648c47,12,58),(0x1137d82e,13,45),(0xa07b561,13,47),(0x3d9b5dc,18,43),(0x44e28bb,18,58),(0x111d2802,22,43),(0x37f73e5f,24,34),(0x165b1f22,24,35),(0x8b04131,24,45),(0x511b018,24,47),(0x8bb39e7,25,34),(0x57006cd,25,36),(0x4889e8c,25,49),(0x5bce2b3,26,58),(0x3e26ec77,29,35),(0x65b305a,29,36),(0x5b668a0,29,44),(0x16a3f666,29,47),(0xea7776b,29,49),(0x1844ce81,29,57),(0x5e307cb0,32,36),(0xc0c1416,33,36),(0x2a80b87,33,58),(0x57776096,34,36),(0x7e0c4626,34,47),(0x43489d81,34,48),(0x14f30ac,34,49),(0x866a98a7,34,50),(0x24b03139,34,57),(0x2ae4aa68,35,36),(0x33708fc6,35,43),(0x49cc81ab,35,46),(0x16614380,35,48),(0x8b22d085,35,49),(0x5620cbe2,35,57),(0xa83652c4,36,46),(0x47dd2ccd,36,48),(0x449f16b9,36,51),(0xa12fe940,36,52),(0x3d03ed0,36,53),(0x540ede91,36,56),(0x1295befd,37,45),(0x526aa0,38,45),(0x5a1fa3,39,48),(0x143fa5e,39,52),(0xa7d8e2,41,45),(0xe68080,41,47),(0x4cc4a2c8,43,45),(0x7c4ca08,43,46),(0x4ce0752,43,48),(0x1150b87,43,54),(0x6852ab9,43,55),(0x182226c3,43,56),(0x228dd2a,43,58),(0x569d1d20,44,46),(0x5b8b3c78,44,48),(0x21719dd3,44,51),(0x552ed791,44,52),(0x11d4a366,44,53),(0x6322d21,46,57),(0x1bd5b839,46,58),(0x3f193628,47,48),(0x2da876aa,48,49),(0xbc84c22,49,57),(0x536528a5,50,58),(0x26babebb,52,57),(0x14962aae,53,58),(0x3b28b4b,54,58),(0x2c8f169a,56,58),(0x1d0b1c21,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4101d,![38,-40,31,-1,-15,-12,-10,18,-11,-11,7,13,7]),(0xd59a7,![8,-29,-24,18,17,20,9,-40,-14,-14,35,-14,36]),(0x130013,![37,-18,-40,-23,35,1,0,6,10,10,-27,1,-14]),(0x45f61,![10,13,-4,-23,-4,-39,38,-30,1,1,26,40,-13]),(0x9ef98,![1,-15,-15,-4,-11,40,39,-38,13,13,14,-33,-32]),(0xa6852,![40,-36,10,-20,-5,-4,-6,-3,-7,-7,26,14,-2]),(0x7f030,![8,10,-25,6,-17,-38,22,40,5,5,24,-13,-26]),(0x1312f0,![21,-28,-40,8,33,12,-14,23,7,7,-26,-23,10]),(0x52ced,![5,17,-35,14,40,29,14,-39,-19,-19,-4,-19,9]),(0xe0555,![23,-40,10,-4,5,16,10,-11,-5,-5,-1,6,-34]),(0x3972292,![1,-1,0,4,1,-2,-3,2,-2,-2,2,1,1])]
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
theorem conclusion : AffineWireTree.Solves t3735 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3735

namespace W113Vega13.C00.N3737
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3737
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3737.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4829fcecd66867e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x686b9dc2c39a4c2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x56a0d5f07347ae8,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x21edaf37696c11e,0x110101011002,[.raw 2 0x35ddd7f 8 0x136022404013502]⟩,⟨2,0x3ac229a533b12b6,0x110101012001,[.raw 2 0x35dddfd 8 0x136022404012f02]⟩,⟨2,0x782b4a861272de,0x112101010001,[.raw 2 0x35dddfd 10 0x13b0139013406012f02]⟩,⟨2,0x38daba6c5edb2aa,0x110100201100,[.raw 2 0x35dff5f 22 0x13b02012a01290128012701261421141a461901af11]⟩,⟨2,0x2cd8dc210c8030,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,0x65be69a541618c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,0x356bdd189e092ca,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,0x108b44ab7ad217c,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020136022404]⟩,⟨2,0x1cdb4154be13d28,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3737.length) := [(0x4b36ad92b5cf9c4e,2,59),(0x5a989b82fa07268,3,13),(0x9f436fbfe5568a4,12,46),(0x1278f096c37d168c,12,48),(0x603c6a33bd0b8c2,13,45),(0x1021415d780511c4,13,46),(0x10ef9207cc17d89a,13,47),(0x5d20537eb8d8ec,13,57),(0x1666ee13205aaac,14,44),(0xa1adb8eee4526da,14,45),(0x2d26d79e1a8cf8,15,36),(0x52ffaedaa9a0692,15,57),(0xad9a36895e02fce,16,45),(0xd514c8afa30fefa,16,46),(0x44eabf82583f4b6,18,48),(0x41afb844b0d3d8,22,43),(0x41d90d58ff83e02,22,51),(0x4e05ee52c273788,23,36),(0x4cec0af56bc4f4,24,29),(0x1221d9497bb1e370,24,36),(0x25fd4375aca17358,24,44),(0x1210b2287c4c0382,24,47),(0x20fa9705e9e4844,24,49),(0xf550260728da322,24,59),(0x18cd187788c24e0,25,25),(0xcd7afda77cc4300,25,36),(0xadb0c351e6c42de,25,43),(0x4c1bb11a571aa6a,25,48),(0x650d1bd8a08baea,25,50),(0xf5357d52bbec8e,26,43),(0x12a77e8362c5ae,29,38),(0x831f539936cafec,29,43),(0x8dc5e2cd1621786,29,45),(0x17e60ce0c35d96ee,29,50),(0xc6d1ba207ff8e88,29,51),(0x17b43e7addc587a,29,58),(0x3b54ca60b4abd604,32,36),(0x328adefc5b0f8e,32,57),(0xf100a4dc590757c,32,59),(0x1b287bf2e4488d34,33,36),(0x3d5909f8064099a,33,43),(0x320d6c63c44ca81e,35,45),(0x2ec79a27a31c01c,36,38),(0xe5fdab93dcea90,36,40),(0x171181c88da67264,36,46),(0xd815370650d9258,36,49),(0x2ad186348f8a2c26,36,52),(0x8aef8d878b24ac,38,47),(0x87e0e86a6c11ea,38,57),(0x30bbeab5e66f4f,40,46),(0xff76ccb514fab6,40,54),(0x2935d824cfbadc,40,57),(0x3b997228229652c1,43,47),(0x9b9ea6628729999,43,49),(0x18d3e4e9ae69a7d0,43,50),(0x37140adb6eed2ec6,44,45),(0x75bb9d43591b85d,44,46),(0x2e734b13cbaa94ae,44,52),(0x1c9b13df8eaa9ccf,45,45),(0x82ea750ac1cf153,45,47),(0x14ed3f50a16fe8b0,46,49),(0x199c6d216f1e63ed,46,57),(0x1c32381461dc5bc6,46,59),(0x36b1843bad83540a,47,48),(0xf1f1c4bc7186c32,48,49),(0x17f35a0550b7c6bc,48,50),(0x1343ce362ae7c310,48,59),(0x43dbd7624860f21,49,49),(0x89c9b7d91e52a82,49,52),(0xdd4402e82e042d7,50,50),(0xf8dc60336ebd4cf,51,57),(0x10f3f47dd4a5cfad,51,58),(0x28c8533b6d94178,52,57),(0xaf948984cc0d38a,54,54),(0x2983f32b2d97da8,54,57),(0x12ed267ef294e9df,54,59),(0xdf56a6cc05d36db,55,55),(0x4697c73bc254d87,56,59),(0x243ed0e9fab6b35,58,58),(0x1b45eeef8858da69,58,59)]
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
theorem conclusion : AffineWireTree.Solves t3737 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3737

namespace W113Vega13.C00.N3738
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3738
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3738.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,75611,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020c04]⟩,⟨2,0x1c07f,0x110101012001,[.raw 2 0x35dddfd 8 0x136022404012f02]⟩,⟨2,11795,0x110101011002,[.raw 2 0x35ddd7f 8 0x136022404013502]⟩,⟨2,0x2ca0a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,66155,0x1001010110021,[.raw 2 0x1f775fd 8 0x13b022204012d02]⟩,⟨2,35193,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x3156c,0x1010120101100,[.raw 2 0x1ddf75f 10 0x13702013b012c012b06]⟩,⟨2,20475,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d02013b022204]⟩,⟨2,0x18bbe,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13202013302]⟩,⟨2,51832,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302013202]⟩,⟨2,3978,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0137012b06]⟩,⟨2,44087,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,70335,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020136022404]⟩,⟨2,19528,0x110010200111,[.raw 2 0x35f7fd5 8 0x133022204013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3738.length) := [(6477,0,0),(12661,0,1),(13335,0,2),(12869,0,3),(12738,0,4),(13908,0,5),(13163,0,6),(13381,0,7),(13367,0,8),(13726,0,9),(13315,0,10),(12790,0,11),(12495,0,12),(6116,1,1),(12996,1,2),(12400,1,3),(12509,1,4),(13759,1,5),(13992,1,6),(13192,1,7),(14198,1,8),(13825,1,9),(13702,1,10),(12577,1,11),(12524,1,12),(6811,2,2),(13162,2,3),(13009,2,4),(13849,2,5),(12563,2,6),(13452,2,7),(12712,2,8),(13508,2,9),(13020,2,10),(13013,2,11),(12504,2,12),(6309,3,3),(12645,3,4),(13929,3,5),(13535,3,6),(13274,3,7),(13742,3,8),(13790,3,9),(13488,3,10),(12659,3,11),(12396,3,12),(6313,4,4),(13679,4,5),(13814,4,6),(13177,4,7),(13946,4,8),(13691,4,9),(13599,4,10),(12750,4,11),(12681,4,12),(6766,5,5),(11648,5,6),(13525,5,7),(11722,5,8),(13030,5,9),(12505,5,10),(13506,5,11),(12977,5,12),(7051,6,6),(12693,6,7),(13686,6,8),(12339,6,9),(13322,6,10),(13801,6,11),(14781,6,12),(6700,7,7),(12777,7,8),(13337,7,9),(13024,7,10),(13141,7,11),(12882,7,12),(6633,8,8),(12242,8,9),(13147,8,10),(13926,8,11),(14721,8,12),(6422,9,9),(12714,9,10),(13599,9,11),(13491,9,12),(6550,10,10),(13549,10,11),(13930,10,12),(6389,11,11),(12779,11,12),(6649,12,12),(0x8aab9,12,47),(0x1c305,13,47),(0x39246,13,49),(0x24c6d,13,57),(75314,15,45),(8815,16,49),(38757,18,43),(0x14b101,24,34),(0xbdd34,24,36),(0x33afc,24,44),(0xb64f3,29,35),(0xbdafc,29,45),(97468,29,49),(66522,29,55),(0x1ec7d,29,58),(0xcb2f1,32,36),(0x1d8d6,32,49),(0x84314,34,45),(0xe73dd,34,59),(0x1e474e,35,43),(0x24784,35,46),(0x1e91c,35,47),(0x593cd,35,48),(0x1286f1,35,49),(0x7ef44,35,50),(0xbb21d,35,57),(0xac05f,35,59),(0x172b2e,36,36),(0x807ef,36,45),(0xb4d58,36,46),(0x20c45a,36,48),(0x2658d6,36,49),(0x18fa9b,36,54),(0x164f60,36,56),(64853,36,58),(2711,36,59),(0x1e8d3,37,45),(12727,38,47),(16310,39,46),(2496,39,59),(15154,40,49),(0x15a1b6,43,45),(0x1df97,43,47),(0x97942,43,50),(0x12d55c,43,53),(0x627ca,43,54),(0x5cfa1,43,57),(0x62977,43,58),(0x105070,44,46),(0x2dbc2,44,51),(0x59809,44,55),(0xc4a43,44,58),(0x1ba1d0,44,59),(0xbeebd,45,51),(0x1e8238,45,55),(0x4568b,45,57),(94338,46,51),(0x51565,46,55),(0x88914,47,47),(0xafdf0,47,48),(0x76f4c,47,50),(0x4d71b,47,59),(0x18132d,48,49),(0x1045eb,48,57),(0x1f223,49,50),(0x58afd,49,54),(0x76567,50,50),(0x5069e,54,54),(0xb0ea1,54,57),(0x9622f,55,58),(0x8c79d,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(33419,![2,4,1,3,3,-3,-3,0,-3,-3,-2,3,4]),(259,![21,40,5,32,30,-30,-26,-2,-35,-29,-19,27,35]),(56223,![3,-4,1,0,-1,-2,0,2,0,-1,1,2,0]),(23652,![2,3,-3,-1,0,-2,1,4,0,-1,0,-2,-3]),(48554,![3,-2,0,-4,3,3,0,-2,2,-4,-4,0,0]),(906,![11,-5,22,5,-4,32,-40,14,-31,13,-13,-6,-31])]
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
theorem conclusion : AffineWireTree.Solves t3738 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3738

namespace W113Vega13.C00.N3741
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3741
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3741.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x20d7725c079a716e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xcb9a7896dc85f06,0x1002100111000,[.raw 2 0x1fdf57f 21 0x1330205350531052d052c052b021d0215060e0f11]⟩,⟨2,0x86615b277f92aae,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020c04012c02]⟩,⟨2,0xbbdc4e886a5b68a,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,0x80f3cbd3cbb8ca,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x6e6906a28f8e066,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x27b9d7b1b48fcb6,0x112011000111,[.raw 2 0x35f5fd5 21 0x5350531052d052c052b021d0215060e0f11013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3741.length) := [(0x19626963817ae454,0,24),(0x8af03e079ff9c9e,2,42),(0x96c5897abdce0ce8,3,12),(0x65a5e9c35ba09f88,3,13),(0x61f7e09d47343cc,3,26),(0x4b7c9c672c62b72,12,45),(0xb23204e829de320,13,13),(0x1f3b79afc516bd24,13,36),(0x267c79d8d71f46a,13,52),(0x16d1665ed9279780,14,14),(0x492fea5939f91ec,14,22),(0xe3d471562581ba,14,44),(0x1a74e359ce5016e,14,49),(0x1c3c68af38cf263e,15,45),(0x3315522284b183c,15,49),(0x1f285447a3b09092,15,51),(0x8b0e4b81b39bea,16,46),(0x79fcae8ca17d1ce,17,45),(0x5ae0acd39edca5a,17,51),(0x161632c54c554d6,18,46),(0x434af419b770b5e,18,49),(0x372c5d8f1ed8cb6,19,51),(0x133090286dfe8210,20,35),(0x13e5659a10a80a,21,42),(0x2eb666385659ad0,22,24),(0x4f1c5e6353f4c7e,22,46),(0xf22616cd65bd9e,22,47),(0x29e3ca313143a0a,22,52),(0x99c46853600aecc,22,53),(0x37f20fc3f721652,23,49),(0x348d1c9f6b57fe2,23,51),(0x51903244501dad8c,24,35),(0x7726d9664b774380,24,36),(0x1f90efba62ccdaa,24,46),(0x2fbdecdd5a6baa14,24,49),(0x6b70f21a638212c4,24,51),(0x1ce7d05ba1c3b910,25,35),(0x36dc3a147318defc,25,36),(0x2834ff7d8ddc8554,25,45),(0xebc6535f7c4d9e,25,49),(0x49519f45b70ce5ea,25,51),(0x7f4032cf4bc131f0,26,35),(0x4711139b0f20c0e0,26,36),(0x6cadfc5d6b8906e,26,45),(0x1b0ed294ec4efe30,26,46),(0x4436bd2a0bafa24,29,29),(0x5225973970ba29f4,29,35),(0x342892ace114dc0,29,43),(0x104539197750068,29,52),(0x980b8dc7134f680,32,34),(0x814b67d0a15f82a4,32,35),(0x774038f349001cc0,32,36),(0xc39db4ac5bf82,32,42),(0x12cc3a341d162cbc,32,44),(0x18e57af5c70befba,32,45),(0x1712217690374e6a,32,51),(0x731155f433583cc8,33,36),(0x6291052d95062f14,33,51),(0x548367c6a939d64,34,43),(0x8d780a6796e94e,34,48),(0x7ff7df5f315a8f6,34,52),(0x7fc639069e6851e,34,53),(0x424f75e4a768426c,35,53),(0x443f32a00b22f464,36,48),(0x33c52c8688bfe6c0,36,53),(0x27d93b0d9c64a81,40,46),(0xdc8f47cfb6ad68,42,43),(0x9400060971ce3c,42,46),(0x20463a3155b9fb,42,49),(0x3719f11b70de6d9,42,51),(0x63216041aba8d64,42,53),(0x1636ea63d9cdc764,43,45),(0x34c9a65f0d6658fd,44,48),(0x5fced650e6703cb2,44,52),(0x619e1cbea5c3fe9e,44,53),(0x49fb3990277ec369,45,45),(0x2b742a1d16b4e356,45,47),(0x254e471d7e124895,45,48),(0x4bd462cda9d7a542,45,53),(0x421e5ab819ba536,46,47),(0x1a985b9b535219fb,46,49),(0x98387da8c03da15,47,47),(0x2d3dfa99212d5d5f,48,51),(0x691ee233c15838b,49,52)]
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
theorem conclusion : AffineWireTree.Solves t3741 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3741

namespace W113Vega13.C00.N3742
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3742
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3742.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x39ee1d3c9f3af5720,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b020135020704]⟩,⟨2,0xdf07dae8a604b99c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020204012c02]⟩,⟨2,0x6eb709243b167f88,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020133020204]⟩,⟨2,0x15c66214f8f380af6,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,0x2479a25be3632754c,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,0x154ecbaf438d349c0,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13302012c020204]⟩,⟨2,0x115f0ac1209aab76a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x135020704012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3742.length) := [(0x113d299c0e7bc027c,2,16),(0x2b7c52bdb8cde2624,2,20),(0x2009ef38aaa1f0425c,2,34),(0x4c80729dc935be2ae,2,47),(0x36aae6ad5d3c61ff8,2,51),(0x1206a278af97401d0,4,16),(0x160f282dcc1250914c,4,44),(0xb953c0ad910b6e3bc,4,53),(0x12d4eeb6615d3cdbc4,12,46),(0x67edca17144e8384,13,13),(0xccaeee27645d581c,13,14),(0x3cca5924dc295f52,13,45),(0x815e9bda95c1868a,13,53),(0x16be0b9059506f9f0,14,24),(0x7e1af72dcc19cafa,14,45),(0x3682245e7ed23a30e,14,46),(0x290dbbcf52008f6ba,14,47),(0x1fba86cf8658e17d0,14,52),(0xdf4ee4a2cd121f5a,15,48),(0x183265507900aa5f4,16,45),(0x5cd6eeb2a689d6b0,17,36),(0x6d7aa956fd4c3b98,20,32),(0x10c3d1b0f21962dfc,21,24),(0xe60673a5bc74e308,22,24),(0x1beb0211acaf664f24,24,36),(0x10589dd04180f76a,24,40),(0x1591b6e6a7a98f30,24,42),(0xaa0fc24516012d090,24,49),(0x89ff694001e781256,24,51),(0x8847384d1500fbcec,24,53),(0x17a3220143eea98a8,25,29),(0x7d7e7db18bc146334,25,34),(0x694560cc0a6f166ac,25,35),(0x601cd1e07457b22c8,25,45),(0x72122dbf92fc7ed0,25,48),(0x35c65b4a39b656964,25,49),(0x95f8d01b83d12079a,25,51),(0x51f80321ca5e6f102,25,53),(0x38de7c98eefc2e384,26,36),(0x2fabce5a0d03b7130,29,32),(0x689edaeb596a84364,29,36),(0x1c6d84bf4065dd216,29,45),(0x193d7b52cb6862234,29,49),(0x366ca2442415887c6,31,48),(0xc7eda02cd1d8f988,32,34),(0x5565726b7fa61ddf8,32,35),(0x121330635d210f8e80,32,36),(0x2f53ed976c3c3db16,32,45),(0x23439d1b4fe6c4bb2,32,48),(0x8fe2dd4d90006184,32,49),(0x4fb020e6a48793b88,32,51),(0x6763df3b89e79c48,33,34),(0x29787fef57ccfe940,33,35),(0xbef83539d631b222c,33,36),(0xcee79f351ce231d0,33,43),(0x53436a946ea3d29e0,35,43),(0xf7653b38278c0765a,35,45),(0x9086604872057e86a,35,48),(0x55d0bfc87885e1e36,36,43),(0x86db1658862ddcb70,36,48),(0x45aa2f402253c73f6,36,52),(0x266675b2b8442139,38,49),(0x15f3003b041ed48d,39,45),(0x2c598fecaa4d8f1f,41,49),(0x175cd2ebcbeb0499,42,46),(0x6c3ddd56e0d80a83d,43,43),(0x6b8573cf49163939e,43,45),(0x8acb3efceff018a93,43,47),(0xbc4634968f483b989,43,48),(0xbfe479a06f9a19131,43,49),(0x2275ca60556c7461f,45,45),(0xf8879c051eace8d0e,46,49),(0x1232687926e7d78e6a,46,51),(0x128d0cac77947b2af5,46,53),(0x9665ef589ae3deebe,47,48),(0x6fe9b579ad4a3181e,48,49),(0x87a311c8b5e7cc6d,49,49),(0xcfbb96f09ad21e07,49,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1c4e8fb5c61c46798,![0,2,-4,2,1,-2,0,0,0,0,2,0,3]),(0x297792acc0166cf00,![4,-1,-1,-1,0,0,-2,3,-1,-1,1,0,-1]),(0x77384a2300ce50,![37,-37,-6,14,-18,-14,10,-22,9,9,-40,32,33]),(0x3a31369a50d080f4,![2,-2,4,0,-1,3,0,-1,-1,-1,0,-2,-2])]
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
theorem conclusion : AffineWireTree.Solves t3742 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3742

namespace W113Vega13.C00.N3743
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3743
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3743.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x2ad28,0x1002100111100,[.raw 2 0x1fdf55f 8 0x133020204012c02]⟩,⟨2,0x54f0b,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x46b9f,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020131020c04]⟩,⟨2,72310,0x1001010112001,[.raw 2 0x1f775fd 8 0x131020c04012d02]⟩,⟨2,35163,0x1002100111000,[.raw 2 0x1fdf57f 21 0x1330205340531052d021d021b0219040e0a020f11]⟩,⟨2,79517,0x112011000111,[.raw 2 0x35f5fd5 21 0x5340531052d021d021b0219040e0a020f11013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3743.length) := [(1831,0,0),(3132,0,1),(2453,0,2),(3143,0,3),(3975,0,4),(3154,0,5),(2087,0,6),(2795,0,7),(2159,0,8),(2515,0,9),(3150,0,10),(2828,0,11),(2981,0,12),(0x187c97,0,24),(0x11f6b4,0,43),(0x434a6,0,46),(0x1ff141,0,48),(785,1,1),(3526,1,2),(2428,1,3),(1984,1,4),(3163,1,5),(4367,1,6),(3110,1,7),(3480,1,8),(3092,1,9),(2514,1,10),(2842,1,11),(2822,1,12),(1229,2,2),(3394,2,3),(2846,2,4),(2583,2,5),(2823,2,6),(3033,2,7),(2785,2,8),(2709,2,9),(3147,2,10),(3000,2,11),(3484,2,12),(0xcd226,2,34),(0x1f9dbe,2,35),(0x3f7abb,2,36),(85596,2,42),(0x240a4f,2,52),(1240,3,3),(2902,3,4),(3173,3,5),(2961,3,6),(2753,3,7),(3192,3,8),(3188,3,9),(2649,3,10),(2824,3,11),(2300,3,12),(0x9613e,3,48),(1893,4,4),(3325,4,5),(2617,4,6),(2712,4,7),(2555,4,8),(2881,4,9),(2830,4,10),(2859,4,11),(2592,4,12),(0x22fc2,4,51),(0x17df33,4,52),(1504,5,5),(2736,5,6),(2969,5,7),(2474,5,8),(2506,5,9),(3115,5,10),(2872,5,11),(3280,5,12),(1296,6,6),(3041,6,7),(2883,6,8),(2617,6,9),(3131,6,10),(2807,6,11),(3227,6,12),(0x12c15e,6,29),(0x175fc8,6,36),(1464,7,7),(2993,7,8),(2880,7,9),(2855,7,10),(2848,7,11),(2868,7,12),(1550,8,8),(3027,8,9),(3030,8,10),(3072,8,11),(3181,8,12),(1613,9,9),(2987,9,10),(3125,9,11),(2955,9,12),(1376,10,10),(2834,10,11),(2675,10,12),(1467,11,11),(2696,11,12),(1228,12,12),(0x35f33,12,13),(0x87b94,12,25),(0xa0eb3,12,45),(90592,12,48),(0x27983,13,13),(23311,13,36),(0x60b58,13,45),(66352,14,26),(0x50582,14,45),(0xb9c94,14,46),(0x20ed3,14,47),(0x1ca48,14,48),(0x2b495,14,49),(23905,17,36),(40767,18,52),(4046,19,52),(9965,21,43),(34697,21,52),(76529,22,24),(0x3261e,22,43),(0x91837,24,35),(0x1334a5,24,36),(6662,24,42),(0x15283b,24,51),(0x54587,24,52),(0x72fbe,25,29),(0x5c693,25,34),(0x7e8ed,25,35),(0x93cf3,25,36),(0xc52ab,25,45),(0x18c950,25,51),(0x897ff,25,52),(40887,29,32),(0x4fc18,29,45),(3720,29,49),(0x381c2,29,52),(0x95297,32,34),(0x1abd9a,32,36),(0x58372,32,44),(95931,32,45),(0x11cca7,32,51),(0x2d3aa,32,52),(0x9bfe5,33,36),(8984,33,51),(0xe214a,34,46),(0x11ce9c,35,43),(0x24aabf,35,45),(0x3b29e,35,48),(74328,36,43),(0x2b82f6,36,46),(0x15bf08,36,49),(11429,42,46),(0x28e36,43,43),(0x24dd15,43,45),(0x2375d,43,49),(0x1d31da,44,46),(0x7df9a,44,48),(0x183586,45,45),(0x2269cb,45,48),(0x5f74a,46,46),(0x468e0b,46,51),(0x21445,46,52),(0xa95dd,47,48),(0x45cca,48,52),(0x73105,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(53482,![1,-3,-3,3,0,-2,3,1,-1,-1,1,1,4]),(26,![5,-34,-26,33,-4,-18,29,13,-8,-5,8,13,40]),(181,![16,-40,20,-18,-12,12,26,-1,13,9,-13,-3,-16]),(39709,![1,1,4,2,-1,0,-1,-2,-2,1,-4,1,3]),(2414,![40,-18,-10,3,40,14,-22,-7,-23,-8,3,-2,-7]),(871,![12,20,7,-14,-7,27,27,11,-15,-40,3,-19,19])]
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
theorem conclusion : AffineWireTree.Solves t3743 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3743

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve3743 : AffineWireTree.Solves t3743 goal := N3743.conclusion
theorem solve3742 : AffineWireTree.Solves t3742 goal := N3742.conclusion
theorem solve3741 : AffineWireTree.Solves t3741 goal := N3741.conclusion
theorem solve3740 : AffineWireTree.Solves t3740 goal := AffineWireTree.combine t3740 l3740 goal solve3741 solve3742
theorem solve3739 : AffineWireTree.Solves t3739 goal := AffineWireTree.combine t3739 l3739 goal solve3740 solve3743
theorem solve3738 : AffineWireTree.Solves t3738 goal := N3738.conclusion
theorem solve3737 : AffineWireTree.Solves t3737 goal := N3737.conclusion
theorem solve3736 : AffineWireTree.Solves t3736 goal := AffineWireTree.combine t3736 l3736 goal solve3737 solve3738
theorem solve3735 : AffineWireTree.Solves t3735 goal := N3735.conclusion
theorem solve3734 : AffineWireTree.Solves t3734 goal := AffineWireTree.combine t3734 l3734 goal solve3735 solve3736
theorem solve3733 : AffineWireTree.Solves t3733 goal := N3733.conclusion
theorem solve3732 : AffineWireTree.Solves t3732 goal := N3732.conclusion
theorem solve3731 : AffineWireTree.Solves t3731 goal := N3731.conclusion
theorem solve3730 : AffineWireTree.Solves t3730 goal := AffineWireTree.combine t3730 l3730 goal solve3731 solve3732
theorem solve3729 : AffineWireTree.Solves t3729 goal := AffineWireTree.combine t3729 l3729 goal solve3730 solve3733
theorem solve3728 : AffineWireTree.Solves t3728 goal := N3728.conclusion
theorem solve3727 : AffineWireTree.Solves t3727 goal := N3727.conclusion
theorem solve3726 : AffineWireTree.Solves t3726 goal := N3726.conclusion
theorem solve3725 : AffineWireTree.Solves t3725 goal := AffineWireTree.combine t3725 l3725 goal solve3726 solve3727
theorem solve3724 : AffineWireTree.Solves t3724 goal := AffineWireTree.combine t3724 l3724 goal solve3725 solve3728
theorem solve3723 : AffineWireTree.Solves t3723 goal := AffineWireTree.combine t3723 l3723 goal solve3724 solve3729
theorem solve3722 : AffineWireTree.Solves t3722 goal := N3722.conclusion
theorem solve3721 : AffineWireTree.Solves t3721 goal := AffineWireTree.combine t3721 l3721 goal solve3722 solve3723
theorem solve3720 : AffineWireTree.Solves t3720 goal := N3720.conclusion
theorem solve3719 : AffineWireTree.Solves t3719 goal := N3719.conclusion
theorem solve3718 : AffineWireTree.Solves t3718 goal := AffineWireTree.combine t3718 l3718 goal solve3719 solve3720
theorem solve3717 : AffineWireTree.Solves t3717 goal := AffineWireTree.combine t3717 l3717 goal solve3718 solve3721
theorem solve3716 : AffineWireTree.Solves t3716 goal := N3716.conclusion
theorem solve3715 : AffineWireTree.Solves t3715 goal := AffineWireTree.combine t3715 l3715 goal solve3716 solve3717
theorem solve3714 : AffineWireTree.Solves t3714 goal := AffineWireTree.combine t3714 l3714 goal solve3715 solve3734
theorem solve3713 : AffineWireTree.Solves t3713 goal := N3713.conclusion
theorem solve3712 : AffineWireTree.Solves t3712 goal := AffineWireTree.combine t3712 l3712 goal solve3713 solve3714
theorem solve3711 : AffineWireTree.Solves t3711 goal := N3711.conclusion
theorem solve3710 : AffineWireTree.Solves t3710 goal := AffineWireTree.combine t3710 l3710 goal solve3711 solve3712
theorem solve3709 : AffineWireTree.Solves t3709 goal := N3709.conclusion
theorem solve3708 : AffineWireTree.Solves t3708 goal := N3708.conclusion
theorem solve3707 : AffineWireTree.Solves t3707 goal := AffineWireTree.combine t3707 l3707 goal solve3708 solve3709
theorem solve3706 : AffineWireTree.Solves t3706 goal := N3706.conclusion
theorem solve3705 : AffineWireTree.Solves t3705 goal := N3705.conclusion
theorem solve3704 : AffineWireTree.Solves t3704 goal := AffineWireTree.combine t3704 l3704 goal solve3705 solve3706
theorem solve3703 : AffineWireTree.Solves t3703 goal := N3703.conclusion
theorem solve3702 : AffineWireTree.Solves t3702 goal := N3702.conclusion
theorem solve3701 : AffineWireTree.Solves t3701 goal := N3701.conclusion
theorem solve3700 : AffineWireTree.Solves t3700 goal := N3700.conclusion
theorem solve3699 : AffineWireTree.Solves t3699 goal := AffineWireTree.combine t3699 l3699 goal solve3700 solve3701
theorem solve3698 : AffineWireTree.Solves t3698 goal := N3698.conclusion
theorem solve3697 : AffineWireTree.Solves t3697 goal := N3697.conclusion
theorem solve3696 : AffineWireTree.Solves t3696 goal := N3696.conclusion
theorem solve3695 : AffineWireTree.Solves t3695 goal := AffineWireTree.combine t3695 l3695 goal solve3696 solve3697
theorem solve3694 : AffineWireTree.Solves t3694 goal := AffineWireTree.combine t3694 l3694 goal solve3695 solve3698
theorem solve3693 : AffineWireTree.Solves t3693 goal := N3693.conclusion
theorem solve3692 : AffineWireTree.Solves t3692 goal := N3692.conclusion
theorem solve3691 : AffineWireTree.Solves t3691 goal := N3691.conclusion
theorem solve3690 : AffineWireTree.Solves t3690 goal := AffineWireTree.combine t3690 l3690 goal solve3691 solve3692
theorem solve3689 : AffineWireTree.Solves t3689 goal := AffineWireTree.combine t3689 l3689 goal solve3690 solve3693
theorem solve3688 : AffineWireTree.Solves t3688 goal := AffineWireTree.combine t3688 l3688 goal solve3689 solve3694
theorem solve3687 : AffineWireTree.Solves t3687 goal := AffineWireTree.combine t3687 l3687 goal solve3688 solve3699
theorem solve3686 : AffineWireTree.Solves t3686 goal := AffineWireTree.combine t3686 l3686 goal solve3687 solve3702
theorem solve3685 : AffineWireTree.Solves t3685 goal := AffineWireTree.combine t3685 l3685 goal solve3686 solve3703
theorem solve3684 : AffineWireTree.Solves t3684 goal := AffineWireTree.combine t3684 l3684 goal solve3685 solve3704
theorem solve3683 : AffineWireTree.Solves t3683 goal := N3683.conclusion
theorem solve3682 : AffineWireTree.Solves t3682 goal := N3682.conclusion
theorem solve3681 : AffineWireTree.Solves t3681 goal := AffineWireTree.combine t3681 l3681 goal solve3682 solve3683
theorem solve3680 : AffineWireTree.Solves t3680 goal := AffineWireTree.combine t3680 l3680 goal solve3681 solve3684
theorem solve3679 : AffineWireTree.Solves t3679 goal := N3679.conclusion
theorem solve3678 : AffineWireTree.Solves t3678 goal := N3678.conclusion
theorem solve3677 : AffineWireTree.Solves t3677 goal := N3677.conclusion
theorem solve3676 : AffineWireTree.Solves t3676 goal := AffineWireTree.combine t3676 l3676 goal solve3677 solve3678
theorem solve3675 : AffineWireTree.Solves t3675 goal := N3675.conclusion
theorem solve3674 : AffineWireTree.Solves t3674 goal := N3674.conclusion
theorem solve3673 : AffineWireTree.Solves t3673 goal := AffineWireTree.combine t3673 l3673 goal solve3674 solve3675
theorem solve3672 : AffineWireTree.Solves t3672 goal := AffineWireTree.combine t3672 l3672 goal solve3673 solve3676
theorem solve3671 : AffineWireTree.Solves t3671 goal := AffineWireTree.combine t3671 l3671 goal solve3672 solve3679
theorem solve3670 : AffineWireTree.Solves t3670 goal := N3670.conclusion
theorem solve3669 : AffineWireTree.Solves t3669 goal := N3669.conclusion
theorem solve3668 : AffineWireTree.Solves t3668 goal := N3668.conclusion
theorem solve3667 : AffineWireTree.Solves t3667 goal := AffineWireTree.combine t3667 l3667 goal solve3668 solve3669
theorem solve3666 : AffineWireTree.Solves t3666 goal := N3666.conclusion
theorem solve3665 : AffineWireTree.Solves t3665 goal := AffineWireTree.combine t3665 l3665 goal solve3666 solve3667
theorem solve3664 : AffineWireTree.Solves t3664 goal := AffineWireTree.combine t3664 l3664 goal solve3665 solve3670
theorem solve3663 : AffineWireTree.Solves t3663 goal := N3663.conclusion
theorem solve3662 : AffineWireTree.Solves t3662 goal := N3662.conclusion
theorem solve3661 : AffineWireTree.Solves t3661 goal := N3661.conclusion
theorem solve3660 : AffineWireTree.Solves t3660 goal := N3660.conclusion
theorem solve3659 : AffineWireTree.Solves t3659 goal := N3659.conclusion
theorem solve3658 : AffineWireTree.Solves t3658 goal := N3658.conclusion
theorem solve3657 : AffineWireTree.Solves t3657 goal := AffineWireTree.combine t3657 l3657 goal solve3658 solve3659
theorem solve3656 : AffineWireTree.Solves t3656 goal := AffineWireTree.combine t3656 l3656 goal solve3657 solve3660
theorem solve3655 : AffineWireTree.Solves t3655 goal := N3655.conclusion
theorem solve3654 : AffineWireTree.Solves t3654 goal := AffineWireTree.combine t3654 l3654 goal solve3655 solve3656
theorem solve3653 : AffineWireTree.Solves t3653 goal := N3653.conclusion
theorem solve3652 : AffineWireTree.Solves t3652 goal := AffineWireTree.combine t3652 l3652 goal solve3653 solve3654
theorem solve3651 : AffineWireTree.Solves t3651 goal := AffineWireTree.combine t3651 l3651 goal solve3652 solve3661
theorem solve3650 : AffineWireTree.Solves t3650 goal := AffineWireTree.combine t3650 l3650 goal solve3651 solve3662
theorem solve3649 : AffineWireTree.Solves t3649 goal := AffineWireTree.combine t3649 l3649 goal solve3650 solve3663
theorem solve3648 : AffineWireTree.Solves t3648 goal := N3648.conclusion
theorem solve3647 : AffineWireTree.Solves t3647 goal := N3647.conclusion
theorem solve3646 : AffineWireTree.Solves t3646 goal := N3646.conclusion
theorem solve3645 : AffineWireTree.Solves t3645 goal := AffineWireTree.combine t3645 l3645 goal solve3646 solve3647
theorem solve3644 : AffineWireTree.Solves t3644 goal := AffineWireTree.combine t3644 l3644 goal solve3645 solve3648
theorem solve3643 : AffineWireTree.Solves t3643 goal := N3643.conclusion
theorem solve3642 : AffineWireTree.Solves t3642 goal := AffineWireTree.combine t3642 l3642 goal solve3643 solve3644
theorem solve3641 : AffineWireTree.Solves t3641 goal := AffineWireTree.combine t3641 l3641 goal solve3642 solve3649
theorem solve3640 : AffineWireTree.Solves t3640 goal := AffineWireTree.combine t3640 l3640 goal solve3641 solve3664
theorem solve3639 : AffineWireTree.Solves t3639 goal := AffineWireTree.combine t3639 l3639 goal solve3640 solve3671
theorem solve3638 : AffineWireTree.Solves t3638 goal := AffineWireTree.combine t3638 l3638 goal solve3639 solve3680
theorem solve3637 : AffineWireTree.Solves t3637 goal := AffineWireTree.combine t3637 l3637 goal solve3638 solve3707
theorem solve3636 : AffineWireTree.Solves t3636 goal := AffineWireTree.combine t3636 l3636 goal solve3637 solve3710
theorem solve3635 : AffineWireTree.Solves t3635 goal := N3635.conclusion
theorem solve3634 : AffineWireTree.Solves t3634 goal := AffineWireTree.combine t3634 l3634 goal solve3635 solve3636
theorem solve3633 : AffineWireTree.Solves t3633 goal := N3633.conclusion
theorem solve3632 : AffineWireTree.Solves t3632 goal := N3632.conclusion
theorem solve3631 : AffineWireTree.Solves t3631 goal := AffineWireTree.combine t3631 l3631 goal solve3632 solve3633
theorem solve3630 : AffineWireTree.Solves t3630 goal := N3630.conclusion
theorem solve3629 : AffineWireTree.Solves t3629 goal := AffineWireTree.combine t3629 l3629 goal solve3630 solve3631
theorem solve3628 : AffineWireTree.Solves t3628 goal := AffineWireTree.combine t3628 l3628 goal solve3629 solve3634
theorem solve3627 : AffineWireTree.Solves t3627 goal := AffineWireTree.combine t3627 l3627 goal solve3628 solve3739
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
    have v3092 : Valid t3092 x := by
      refine push_valid 38 t3091 ⟨l3091, false⟩ x v3091 ?_
      change 0 ≤ evalLinear l3091 x
      rw [e3091]
      exact hpos 4782 (by decide)
    have e3092 : evalLinear l3092 x = signedMass w 5436 := eval_mask w 5436 l3092 (by decide +kernel)
    have v3093 : Valid t3093 x := by
      refine push_valid 38 t3092 ⟨l3092, false⟩ x v3092 ?_
      change 0 ≤ evalLinear l3092 x
      rw [e3092]
      exact hpos 5436 (by decide)
    have e3093 : evalLinear l3093 x = signedMass w 7494 := eval_mask w 7494 l3093 (by decide +kernel)
    have v3605 : Valid t3605 x := by
      refine push_valid 38 t3093 ⟨negLinear l3093, true⟩ x v3093 ?_
      change 0 < evalLinear (negLinear l3093) x
      rw [evalLinear_neg, e3093]
      exact neg_pos.mpr (hneg 7494 (by decide))
    have e3605 : evalLinear l3605 x = signedMass w 3207 := eval_mask w 3207 l3605 (by decide +kernel)
    have v3627 : Valid t3627 x := by
      refine push_valid 38 t3605 ⟨negLinear l3605, true⟩ x v3605 ?_
      change 0 < evalLinear (negLinear l3605) x
      rw [evalLinear_neg, e3605]
      exact neg_pos.mpr (hneg 3207 (by decide))
    exact solve3627 x (fun j => hw.nonneg _) (weights_mass w hw) v3627
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := W113Vega13.PhysicalCase.solution
