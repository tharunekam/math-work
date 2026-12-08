import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
def t0 := roots 4 true
def l0 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2 := AffineClosure.positive t1 l1
def l2 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t3 := AffineClosure.positive t2 l2
def l3 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t4 := AffineClosure.positive t3 l3
def l4 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5 := AffineClosure.positive t4 l4
def l5 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6 := AffineClosure.positive t5 l5
def l6 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t52 := AffineClosure.negative t6 l6
def l52 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t53 := AffineClosure.positive t52 l52
def l53 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t54 := AffineClosure.positive t53 l53
def l54 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,-1]
def t55 := AffineClosure.positive t54 l54
def l55 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,1,-1]
def t56 := AffineClosure.positive t55 l55
def l56 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t57 := AffineClosure.positive t56 l56
def t58 := AffineClosure.negative t56 l56
def l58 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t59 := AffineClosure.positive t58 l58
def t60 := AffineClosure.negative t58 l58
def l60 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t61 := AffineClosure.positive t60 l60
def t62 := AffineClosure.negative t60 l60
def l62 : Linear 13 := ![-1,1,1,1,-1,1,-1,-1,1,-1,-1,1,-1]
def t63 := AffineClosure.positive t62 l62
def l63 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t64 := AffineClosure.positive t63 l63
def l64 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t65 := AffineClosure.positive t64 l64
def t66 := AffineClosure.negative t64 l64
def t67 := AffineClosure.negative t63 l63
def t68 := AffineClosure.negative t62 l62
def t69 := AffineClosure.negative t55 l55
def l69 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t70 := AffineClosure.positive t69 l69
def t71 := AffineClosure.negative t69 l69
def t72 := AffineClosure.negative t54 l54
def l72 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t73 := AffineClosure.positive t72 l72
def l73 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,-1,1,-1,1,1,1]
def t74 := AffineClosure.positive t73 l73
def t75 := AffineClosure.negative t73 l73
def t76 := AffineClosure.negative t72 l72
def l76 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t77 := AffineClosure.positive t76 l76
def t78 := AffineClosure.negative t76 l76
def l78 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t79 := AffineClosure.positive t78 l78
def t80 := AffineClosure.negative t78 l78
def t81 := AffineClosure.negative t53 l53
def l81 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t82 := AffineClosure.positive t81 l81
def l82 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,-1]
def t83 := AffineClosure.positive t82 l82
def l83 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t84 := AffineClosure.positive t83 l83
def l84 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t85 := AffineClosure.positive t84 l84
def l85 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t86 := AffineClosure.positive t85 l85
def t87 := AffineClosure.negative t85 l85
def t88 := AffineClosure.negative t84 l84
def l88 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t89 := AffineClosure.positive t88 l88
def t90 := AffineClosure.negative t88 l88
def t91 := AffineClosure.negative t83 l83
def t92 := AffineClosure.negative t82 l82
def l92 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t93 := AffineClosure.positive t92 l92
def t94 := AffineClosure.negative t92 l92
def t95 := AffineClosure.negative t81 l81
def l95 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t96 := AffineClosure.positive t95 l95
def l96 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t97 := AffineClosure.positive t96 l96
def l97 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t98 := AffineClosure.positive t97 l97
def t99 := AffineClosure.negative t97 l97
def t100 := AffineClosure.negative t96 l96
def l100 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t101 := AffineClosure.positive t100 l100
def t102 := AffineClosure.negative t100 l100
def t103 := AffineClosure.negative t95 l95
def l103 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t104 := AffineClosure.positive t103 l103
def l104 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t105 := AffineClosure.positive t104 l104
def l105 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,1,1]
def t106 := AffineClosure.positive t105 l105
def t107 := AffineClosure.negative t105 l105
def t108 := AffineClosure.negative t104 l104
def t109 := AffineClosure.negative t103 l103
def l109 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,-1,-1,1]
def t110 := AffineClosure.positive t109 l109
def t111 := AffineClosure.negative t109 l109
def l111 : Linear 13 := ![-1,-1,1,1,-1,1,1,-1,1,-1,1,-1,-1]
def t112 := AffineClosure.positive t111 l111
def l112 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t113 := AffineClosure.positive t112 l112
def l113 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t114 := AffineClosure.positive t113 l113
def t115 := AffineClosure.negative t113 l113
def t116 := AffineClosure.negative t112 l112
def l116 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t117 := AffineClosure.positive t116 l116
def t118 := AffineClosure.negative t116 l116
def t119 := AffineClosure.negative t111 l111
def l119 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t120 := AffineClosure.positive t119 l119
def l120 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t121 := AffineClosure.positive t120 l120
def t122 := AffineClosure.negative t120 l120
def t123 := AffineClosure.negative t119 l119
def l123 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t124 := AffineClosure.positive t123 l123
def t125 := AffineClosure.negative t123 l123
def t126 := AffineClosure.negative t52 l52
def l126 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t127 := AffineClosure.positive t126 l126
def l127 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t128 := AffineClosure.positive t127 l127
def t129 := AffineClosure.negative t127 l127
def l129 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t130 := AffineClosure.positive t129 l129
def l130 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,1,-1,-1,1,-1]
def t131 := AffineClosure.positive t130 l130
def l131 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t132 := AffineClosure.positive t131 l131
def t133 := AffineClosure.negative t131 l131
def t134 := AffineClosure.negative t130 l130
def t135 := AffineClosure.negative t129 l129
def l135 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,-1,-1,-1,1]
def t136 := AffineClosure.positive t135 l135
def t137 := AffineClosure.negative t135 l135
def l137 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t138 := AffineClosure.positive t137 l137
def t139 := AffineClosure.negative t137 l137
def t140 := AffineClosure.negative t126 l126
def l140 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t141 := AffineClosure.positive t140 l140
def l141 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t142 := AffineClosure.positive t141 l141
def l142 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t143 := AffineClosure.positive t142 l142
def l143 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t144 := AffineClosure.positive t143 l143
def t145 := AffineClosure.negative t143 l143
def t146 := AffineClosure.negative t142 l142
def t147 := AffineClosure.negative t141 l141
def t148 := AffineClosure.negative t140 l140
def l148 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t149 := AffineClosure.positive t148 l148
def t150 := AffineClosure.negative t148 l148
end W113Vega13.C04

namespace W113Vega13.C04.N57
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t57.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x5377527a021af204b050338,0x1000210101100,[.raw 2 0x1ff775f 24 0x137020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0xccc2d1a7d61a49ce8fbaee0,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13702482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x57bb78b6691f92756095604,0x110100121100,[.raw 2 0x35df75f 8 0x135020b04013302]⟩,⟨2,0x3c2196607190d6747b6d4a8,0x10100121100,[.raw 2 0x3ddf75f 8 0x135020133020b04]⟩,⟨2,0x1f2fd8252a5e7489d901ca,0x1012010101110,[.raw 2 0x1df7757 19 0x1931192e012b01273223320a3203320f013402]⟩,⟨2,0x5a31544dc9ffbae588e7980,0x110120101100,[.raw 2 0x35df75f 6 0x13602013302]⟩,⟨2,0x8043c2000982f1d0bf5d93c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0xbc601d1a327543227f70126,0x1000210100110,[.raw 2 0x1ff77d7 15 0x1937012b012919070134020a020306]⟩,⟨2,0x4ac33907e94d504078b0ae8,0x1010010100112,[.raw 2 0x1df77d7 12 0x13102240223060134020304]⟩,⟨2,0x4c093c42bea461901af2038,0x10100111200,[.raw 2 0x3ddf57f 36 0x135020196370196343233062b012732230a1f0a1a28190a12780e02ac0b01c80302c51b]⟩,⟨2,0x1ac4159ac9c3197279960ca,0x100101110200,[.raw 2 0x37dd5ff 35 0x7d3702ac34192f01962d062b012601fa2346203c1e1419280d320b02c5190131020304]⟩,⟨2,0x131d6d3b7d9d3cdef17a980,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x355ab2b311d195a9460b64a,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013702]⟩,⟨2,0x32152b29c8c1c8b7b9c7c30,0x1101110200,[.raw 2 0x3f5d5ff 29 0x32377d350196344b331931032b0327192501962332066415012f020304]⟩,⟨2,0xde121e02128ebe81529dfa,0x1011010001112,[.raw 2 0x1d77f57 12 0x13102030401340224022306]⟩,⟨2,0x727c5f97400d1825b8df2e,0x101001110002,[.raw 2 0x377d5ff 12 0x13402230401310224020306]⟩,⟨2,0x19ac1ae359b85a7212ef3d0,0x1101011000211,[.raw 2 0x1775ff5 36 0x196370196343233062b012732230a1f0a1a28190a12780e02ac0b01c80302c51b013502]⟩,⟨2,0x3b20e7fc19b4737384c3518,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013602]⟩,⟨2,0x31f351551b030c17cf17976,0x100101110002,[.raw 2 0x37dd5ff 12 0x13402240223060131020304]⟩,⟨2,0x9f0d854d1d676060c3b472,0x1101011020011,[.raw 2 0x1775ff5 8 0x133020b04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t57.length) := [(0x6f653a8adc13e5449afb7b8,3,26),(0x18a3db18d2d84abac201f54,3,41),(0x2ad3bd498d46f32b8145f46,3,42),(0x58e7ac7b170604a3c325d78,13,13),(0x2b308c8f1a0ef53cf5a678,13,14),(0x128277f5b8da31f65e9a6c0,13,31),(0x8027390f17744c2eba211a,13,43),(0x533b3f56f42a13ffabeb8dc,14,14),(0x8ccd30e2539e9785cce2ce,14,39),(0x1f23906552cddea1e9c2656,14,43),(0x56bd84d3c59f174e3e9ec8a,14,54),(0x64cd3795be42983c6749d4,15,43),(0x462324e0a5b2d8e17286e68,15,55),(0x1b98fbcc1cc582da08544d4,16,31),(0x3710d63c0929a02628cbeb4,16,43),(0xc1b3cc59dfe5cbac2f81eb2,16,55),(0x6bc260ed276fd9063860948,17,55),(0x23eecb2868ba46ae32973b0,18,18),(0x5788f2176816c96a9bbe630,18,26),(0x203b4137872dc6907d008e0,18,31),(0xa90df472060cd3393075a04,19,52),(0xc75d30b7acc7cc061de814,20,35),(0x2920f908786fccfb969d34,21,43),(0x44fe757e47edc72114d2c12,21,54),(0x149b2e091d47ad1b859aecc,22,22),(0x4bae717dfcd34cadea21108,22,27),(0x38f348e3507f74113be5d24,22,31),(0x19b09f2084e95166701426a,22,54),(0x1a0ae1df499ae63a3edad8a,23,43),(0x3a8257bf686284839d92e84,24,32),(0x36108a30d776b9526d65d27c,24,35),(0xd2687a0abb51dfcaf67896,24,44),(0xa4e4a3ab959b0b35c6fc54c,24,53),(0x11d7f48ccc2c4e86cb12af8,25,43),(0x16ce4825456413f61e74d3c,25,46),(0x3700daedb195031f4dac5ba0,25,51),(0xa65b0c0e9f24768f71f8c76,26,44),(0x4c0bbba28403a10d105a90,26,47),(0x6526136778c163ff86dee5c,26,55),(0x37d12725575d9a3f5459cbc,27,29),(0xc2f786c599d5fcd08fc7e06,27,53),(0x29a59a65a15c5dbc9a78880,28,52),(0x18773eb545b530393f397f98,29,29),(0xac9d68a466089db526f7320,29,32),(0x940d8da33df404a45f8b08,30,44),(0x151ef203d51df7533b4d7b8,31,32),(0x277f0ea1ab4f631b04ab58,31,33),(0x3596c75b0b99e8e32f1ec0,31,39),(0x7ccbbae13f4d90d95b71b60,32,33),(0xcffafc6f3b54723c526cc92,32,52),(0x205b2795337dbf00e3f30bd8,33,35),(0x53014abd010057e908e0988,33,52),(0x90fd589f259966d349ff1fe,33,54),(0x3217173f72c758b4364058e,35,38),(0xc7e0fcc1c1a055f69bf0436,35,41),(0x3fdf2184169aeb67c13743a,35,42),(0x2074fd4719ed76e95f1ae0a,38,53),(0x24eabeba45c5c3d88481605,38,55),(0x916c5312cf140fdc6d101,39,39),(0x490d274a6391ffd4f3a6f,39,43),(0x2545e94df35efc3eedc6f0d,39,51),(0x249f6124444207364496c20,39,52),(0x31e679c0247b639ccd6be21,41,52),(0xb2f500ab88140a51f102dfd,41,55),(0x1c12fe02984f451d317494b,42,52),(0x1c8becbbd3091412dd87150,42,53),(0x28a90987d95be08556f9c,42,54),(0xf364a3ecd443cccac1ade,43,43),(0x29294c885bcae0b1ac89d9b,43,45),(0x1cc0d3d7c0a2a597d1dade,43,55),(0x1d0e67dbde04c85404e39fe1,47,47),(0x1840371b7807b71dc183d1c1,49,54)]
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
theorem conclusion : AffineWireTree.Solves t57 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N57

namespace W113Vega13.C04.N59
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t59.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x471ba,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,93695,0x110100121100,[.raw 2 0x35df75f 8 0x135020b04013302]⟩,⟨2,0x24031,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201370136013306]⟩,⟨2,0x1b3ca,0x100101111200,[.raw 2 0x37dd57f 19 0x193819361934012b012632243223190f013102]⟩,⟨2,24961,0x1000110121100,[.raw 2 0x1fd775f 10 0x1360133012c06013702]⟩,⟨2,8919,0x1101011020011,[.raw 2 0x1775ff5 8 0x133020b04013502]⟩,⟨2,46516,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,31474,0x1012010101110,[.raw 2 0x1df7757 21 0x193819361931192e012b01273223320a3211013402]⟩,⟨2,76659,0x101201010001,[.raw 2 0x377ddfd 23 0x13402193819361931192e012b012764243223320a3213]⟩,⟨2,17236,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x1c838642d032b042a0429192801fa230a1d141c1e1902ac15013602]⟩,⟨2,0x24ac9,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t59.length) := [(1723,0,0),(3373,0,1),(3341,0,2),(3467,0,3),(3426,0,4),(3413,0,5),(3430,0,6),(3382,0,7),(3383,0,8),(3356,0,9),(3448,0,10),(3438,0,11),(3360,0,12),(1593,1,1),(3280,1,2),(3382,1,3),(3521,1,4),(3516,1,5),(3545,1,6),(3367,1,7),(3534,1,8),(3271,1,9),(3377,1,10),(3577,1,11),(3409,1,12),(0xbd2f7,1,56),(1735,2,2),(3390,2,3),(3464,2,4),(3502,2,5),(3489,2,6),(3346,2,7),(3533,2,8),(3215,2,9),(3372,2,10),(3490,2,11),(3412,2,12),(1713,3,3),(3396,3,4),(3434,3,5),(3411,3,6),(3514,3,7),(3395,3,8),(3423,3,9),(3370,3,10),(3354,3,11),(3462,3,12),(23969,3,39),(0x44d49,3,45),(0x9e3be,3,47),(0x34add3,3,53),(1682,4,4),(3392,4,5),(3386,4,6),(3409,4,7),(3381,4,8),(3350,4,9),(3312,4,10),(3360,4,11),(3361,4,12),(1719,5,5),(3459,5,6),(3326,5,7),(3322,5,8),(3333,5,9),(3413,5,10),(3405,5,11),(3342,5,12),(1700,6,6),(3284,6,7),(3294,6,8),(3215,6,9),(3376,6,10),(3430,6,11),(3296,6,12),(0x3508d,6,29),(0x27cb21,6,36),(1712,7,7),(3386,7,8),(3598,7,9),(3631,7,10),(3375,7,11),(3452,7,12),(0x31ea1e,7,36),(90855,7,39),(1668,8,8),(3485,8,9),(3410,8,10),(3310,8,11),(3368,8,12),(1866,9,9),(3500,9,10),(3326,9,11),(3566,9,12),(1640,10,10),(3310,10,11),(3515,10,12),(0x14913c,10,35),(6647,10,43),(1675,11,11),(3349,11,12),(0x7615a,11,53),(0x3581e9,11,56),(1716,12,12),(9808,12,43),(77431,13,35),(0x42e6e,13,40),(95764,16,40),(0x5cbbc,16,52),(36161,16,53),(0x19cd4,16,56),(1351,18,43),(0x3922a,21,46),(12814,22,43),(0x25291,23,46),(47295,25,35),(0x31195,25,56),(0x38dd1,26,56),(37334,29,31),(25803,29,32),(50664,29,35),(0x82e7b,29,52),(61279,29,54),(1665,30,39),(0x4ee72,30,56),(0x48ca6,31,34),(4961,31,39),(1474,32,39),(18281,32,43),(0x55064,32,52),(0x2bccc7,34,54),(0x9cea6,34,56),(0xa30f6,35,37),(2280,35,41),(0xc3961,35,45),(0x78776,35,46),(0xb1467,35,49),(0x8301b,35,51),(0x1ac792,35,52),(0x1181b9,35,53),(0xa194b,36,40),(15103,36,43),(0x71157,36,48),(0x1363ec,36,51),(0xdefcc,36,52),(0x1adf94,36,53),(46901,37,43),(3380,39,43),(9767,39,52),(36648,39,53),(70315,39,54),(0xc0176,40,46),(63235,43,45),(99235,43,47),(21195,43,56),(0x97eec,44,45),(0x97577,44,47),(0x584d9,45,46),(0x3c398,45,48),(0x24c21,45,54),(90658,46,56),(0xa5a3e,47,49),(0x41496,47,52),(0x22a33b,47,54),(45061,52,52),(0x171bd2,53,54),(0xa75de,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(96183,![1,3,-4,-1,-1,3,0,0,2,1,1,-2,-3]),(45695,![3,0,2,1,-4,2,-3,-3,0,2,-2,2,0]),(232,![6,-5,-6,-14,-14,14,12,35,7,-2,-40,-8,18]),(914,![8,14,9,0,1,18,27,-18,-13,-40,-13,11,-17])]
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
theorem conclusion : AffineWireTree.Solves t59 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N59

namespace W113Vega13.C04.N61
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t61.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 35 → CachedRows.Data := ![⟨2,0x4c1ecfa95c21d9b3661306,0x110210000110,[.raw 2 0x35f7fd7 12 0x13901380133060128020c04]⟩,⟨2,0x11aecdc80967ec78c33cfb3c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x2b47cb6474af838ba4d9e16,0x100100111200,[.raw 2 0x37df57f 18 0x139013601340133012c02230c0131020604]⟩,⟨2,0x1d75f6f02639119e88d7296,0x1110200001110,[.raw 2 0x15fff57 12 0x139020c0401380133012806]⟩,⟨2,0x6820a95581aab6a5ca47ce,0x110201000111,[.raw 2 0x35fdfd5 16 0x139013401310224022302060c012e02]⟩,⟨2,0x63439e68738d4e9b89e20a0,0x100100121100,[.raw 2 0x37df75f 18 0x139013601340133012c02230c0133020a04]⟩,⟨2,0x1be920129203059a8a71362,0x110100121100,[.raw 2 0x35df75f 19 0x143914351434012b28230a1c120f410f013302]⟩,⟨2,0x13969b500d9fbc164bbdb63a,0x110100001120,[.raw 2 0x35dff5f 24 0x1390203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x27830a58787de047819612a,0x100101110200,[.raw 2 0x37dd5ff 17 0x1934012b012632243223190b0131020304]⟩,⟨2,0x6d8151e4a4608726e6385f4,0x100100120100,[.raw 2 0x37df7df 20 0x139013801340133012c02230c0133020a020306]⟩,⟨2,0x49ecddfa0f7bd8991c1b76,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201370136013306]⟩,⟨2,0x67347753dfd7272ab3e95ca,0x1000100111200,[.raw 2 0x1fdf57f 33 0x12c026439323819370196347d33019631012b1928022704260390233c1f01c819]⟩,⟨2,0x1201509d8308d5170d789462,0x210100001110,[.raw 2 0x3ddff57 31 0x1390201963432337d2f192e01270426322402de231419281701960b01e117]⟩,⟨2,0x1b1ceaa66d1901979b6121e,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907012f02]⟩,⟨2,0x10ecaea663f12f352398718,0x1110010200110,[.raw 2 0x15f7fd7 29 0x7d3932387d2f192e322d03270226322401fa232819140d01c817012802]⟩,⟨2,0x22b0d54b6d3791e37e1b3b4,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x203e864425aa14649e2575a,0x1201111001,[.raw 2 0x3f7d57d 39 0x1280205a33902de3803f4334b324b3103db2f01af2e02932d10270426322503f4245a0d07e81b]⟩,⟨2,0x1c7bf597700f1abcd50cade,0x1011010000211,[.raw 2 0x1d77ff5 17 0x131021934012b0126322432233203190d]⟩,⟨2,0x304e3ceb5dfedd7f5eceb3a,0x1000100110200,[.raw 2 0x1fdf5ff 34 0x12d026439193719367d3464337d31193019280227032602de233c1f01c80301af1b]⟩,⟨2,0x2f50aff255978f9305fdf0c,0x210110101100,[.raw 2 0x3dd775f 12 0x13602013901330132022308]⟩,⟨2,0x1b3ecd5dcd3e4fe26bea942,0x110120100100,[.raw 2 0x35df7df 8 0x138020133020304]⟩,⟨2,0xcaaaf6509eae7bbe8f1544,0x1211110001,[.raw 2 0x3f755fd 12 0x13801330128060139020c04]⟩,⟨2,0xce1c6e313bf1c42f6999c72,0x10100121100,[.raw 2 0x3ddf75f 8 0x135020133020b04]⟩,⟨2,0x58cdbaa987dd21d126b3caa,0x1011010000112,[.raw 2 0x1d77fd7 12 0x13102013402240223020308]⟩,⟨2,0x29a09f8d4d1f4f87de71a5c,0x1011010001112,[.raw 2 0x1d77f57 12 0x13102030401340224022306]⟩,⟨2,0x2e11d91d6af8e0bfb871262,0x1001010111200,[.raw 2 0x1f7757f 16 0x130020139013401310224022302060c]⟩,⟨2,0x2217c8927692c24ab86a690,0x101201010001,[.raw 2 0x377ddfd 25 0x13402053914351433052f052e012732240a23081604102815]⟩,⟨2,0xd0b8869872fcd2d2131fec,0x100101110002,[.raw 2 0x37dd5ff 12 0x13402240223060131020304]⟩,⟨2,0x362ca4de3aad11122f88872,0x100101111002,[.raw 2 0x37dd57f 12 0x13402240223020308013102]⟩,⟨2,0x1ce7915637517806542c28,0x1210000101110,[.raw 2 0x1dff757 14 0x1390223020c0601360134013306]⟩,⟨2,0x5ce84392d9b8c7d3b33afa,0x1001011111020,[.raw 2 0x1f7557f 22 0x1390133012e022302060a013901340131022402230a]⟩,⟨2,0x1ca4dcf2be6a8d1dc139776,0x201001010011,[.raw 2 0x3f7ddf5 14 0x139013401330223080136020c04]⟩,⟨2,0x2f1b7ee95525d6b93d5b8e2,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x13901330132022308013602]⟩,⟨2,0xacffc2cb310f13233e86232,0x1101011020011,[.raw 2 0x1775ff5 8 0x133020b04013502]⟩,⟨2,0x3d2a9bf1ff4378b9cf731ce,0x1001001211011,[.raw 2 0x1f7dd75 14 0x139013301280223020c0a013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t61.length) := [(0xf4caaa840fe9635729b42,13,43),(0x2bcce0797e1c5f831c47e0,14,14),(0x13771297ab5922049820240,14,43),(0x34aecbc0037caa45ef929874,15,44),(0xcc8aebc6f0b5521461cef4,16,52),(0xadb6bda771397c5ec7f9440,18,18),(0xf9da43ee778bb5386251f72,19,52),(0x447690ca10e31726fe97784,20,21),(0x1a108a4c4095922ff4b37d6e,20,56),(0x99bcec7b29da4a5957d8258,21,56),(0x4477c8bf0445a3d3844efb4,22,22),(0x4a60a94fc30e2cefe65d23c,22,23),(0x650727772a484e48e42431c,22,24),(0x357a8ecd570bdc585ef9f4,22,38),(0x41360e6777d0ff5570149b0,24,32),(0xaa89690f97765c2318f882a,24,45),(0x4c9afe881e696516209f006,24,53),(0x14664ca374bd5aa28e49e97c,25,25),(0x1286d4e87ae50ea36727a612,26,47),(0x46d7b3aa6d286ec66808d2c,28,31),(0x7a821b51b5d93ab4d1d49f4,28,32),(0x17b7d612738cbe5c745746d4,28,53),(0xa686339f309c2256316c4aa,30,57),(0x7bd8d04bf04ec4c125c93b4,31,32),(0x171ac897743230588809c92,31,42),(0x14ad67f120d295b8a347d1dc,31,47),(0x119494e21896b30de9fee82e,31,56),(0xda03a7a89a743ff94b29c18,31,57),(0x203d0b3984b6779598d8b8,32,43),(0x1b045f84620df8b76c62d36c,32,53),(0x5f1d260d4ec1ca3d8e0f658,33,47),(0x18ff6647cb48577fb7c1d7bc,33,57),(0x14357786cbe38b8f8522a3c,35,39),(0xcc0d851eecbc7f92ccaaf72,35,41),(0x16397c68ca92d881d0aba916,35,43),(0x17cd2f68f142c41c604a8fc,36,38),(0x23f76a9ab54397c41598e97,38,40),(0x1ba4ff502f05bae5a33a47,38,44),(0x13bb0d34e92ba52838d590f,38,54),(0x1996dfd125b21b47add4af5,38,56),(0x1430c48ce3215dff7eb99df,38,57),(0x5db48aecd85367fe886cb,39,39),(0x58a6e1d3f6877a0fdc8ffc,39,43),(0x3b8fc39965ada4c8c1e801b,39,51),(0x224d100cb62419398936a82,39,52),(0xd6bb90a46ecfdaea007be,41,49),(0x329d5aa5248ccd76a0dd855,41,51),(0x5ea65bc2455b656762c4886,41,52),(0x76b18af1727e01e994fd1a,41,53),(0xffa973cf7b08fd47468aec,42,49),(0x38950c3dbca0a7537ac785a,42,53),(0x922f766185e5bd838d5f63,42,56),(0x5c081c0be441ee4e0b8a459,43,45),(0x3ea8066364f86289e544ef1,43,47),(0x7887c5c1f32c07efe3e26c1,43,50),(0xd6ecbe1ca5cb4e5aa61d56,43,57),(0xa39e6a3fa8af5559e3f146,53,53)]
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
theorem conclusion : AffineWireTree.Solves t61 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N61

namespace W113Vega13.C04.N65
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t65.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5c0157f11cbfe43e956,0x100100121100,[.raw 2 0x37df75f 16 0x13c0134012c022302030a0133020a04]⟩,⟨2,0xc14b4cb7d19ce1643ea,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x31c0e773c76e327c766,0x100100111200,[.raw 2 0x37df57f 16 0x13c0134012c022302030a0131020604]⟩,⟨2,0x56a03cd7df48f4f06e,0x100101111200,[.raw 2 0x37dd57f 17 0x1934012b0126322432233203190d013102]⟩,⟨2,0x7001e95ae57c4b2a512,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c02053c2d3b143719340531143005280127041b08163c15]⟩,⟨2,0x31f2dda75caed1dfb3e,0x110210000110,[.raw 2 0x35f7fd7 8 0x13c020128020c04]⟩,⟨2,0xd8f08a4109afae7038,0x110120001110,[.raw 2 0x35dff57 8 0x13c020304013902]⟩,⟨2,0x8be51919c4d6f10d1c,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x29d961fd57c6c2aff62,0x110100101120,[.raw 2 0x35df75f 8 0x13a020a04013302]⟩,⟨2,0x676ff87716c8b6bb44,0x1010210101110,[.raw 2 0x1df7757 21 0x1931192e012b012764243223320a32033211013402]⟩,⟨2,0x5da41f72dda664701fc,0x1012010101110,[.raw 2 0x1df7757 19 0x1931192e012b01273223320a3203320f013402]⟩,⟨2,0x36cc3c529504f72bf60,0x1001021110001,[.raw 2 0x1f7d5fd 8 0x13902013c020304]⟩,⟨2,0x26ef4f95d58993b35e6,0x1001201111001,[.raw 2 0x1f7d57d 8 0x128020c04013c02]⟩,⟨2,0x1b038c24830bdd155c4,0x101201010001,[.raw 2 0x377ddfd 21 0x134021931192e012b012764243223320a32033211]⟩,⟨2,0x4ea2e66f677d5d8a9b6,0x111001020011,[.raw 2 0x357dff5 10 0x13702013b012e012c06]⟩,⟨2,0x6ab751c386300030,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t65.length) := [(0x4a660b95f9cf00157ec4,3,15),(0x125db56ac22fce6ecd14,3,17),(0x4f6d85c5f7768bd9612c,3,22),(0x19d11b16d01200884100,3,29),(0x308e6e31991115015234,3,32),(0x17da51f892a19ab6f7e,3,38),(0x32d2e87eaa826f90372,3,43),(0x2ee05e57c14543004f9c,3,44),(0x34b31c2021574427b6c8,3,47),(0x7221cdf825d8ee09556,12,43),(0x4a91d9a2bf9d1c5787d6,12,52),(0x346c599baf1019de800,18,44),(0x164ecd43843da60ead2,22,46),(0x68afe1aa4e5936b7ab6,22,49),(0x9bd34cd87904b9e4f7c,23,36),(0x5af0dbbbb88f5e58960,23,49),(0x24f185cfeec897b5e4a,25,46),(0xf2871f89dadc4da42a4,25,51),(0x10b8621b350dc78cb158,25,53),(0x249ff0cfe4aba733c9c,29,29),(0x4b55747ad49dc7f1058,29,53),(0x7144e5d122226784760,29,55),(0x145953420dea23711e2,29,58),(0x6e374bd9950890813f0,31,53),(0x535105025737bd888a4,31,56),(0xc9ff02adf6b0db1d34,35,38),(0xfb25dfef3db44ac50,35,39),(0x15ec597dadc9a4db408,35,43),(0x52f51dbcd27df650452e,35,44),(0x1a095190bb416b3aab34,35,45),(0x1ec47a922edc213a7a98,35,49),(0x1c53d0cb67d19d4c0828,35,52),(0x8afc91e0f4be4b0bab64,35,53),(0x11c91a8a14d42fe76f2,35,60),(0x137ce5ef16cfddb8190,36,38),(0x2a89828485c4df436720,36,46),(0x7256bb30536f3d5fdde,36,51),(0x2711c41f18f5eb60c370,36,52),(0x4a2865b8885212e2e956,36,53),(0x15f781d1ab92e0969496,36,56),(0xc618a26e893e29cba9e,36,60),(0x887b95a5ba04d52157,37,43),(0x972fcbfbd9c9e88f8,38,59),(0xc025cf2f1ffe54119c,39,40),(0x3adce314f2a3283809,39,43),(0x5dd4db9e9065a34aa5,39,44),(0x11b33cebfa4b2d63ee2,39,49),(0x2dd3b2081b66be64b8c,39,54),(0x262db8a30310e67e04,39,56),(0x188fc8a704819a83129,39,57),(0x13794dc80f4f2d5b4cf,39,59),(0x68a878ca998920d91,43,46),(0x4b3c73122cd39e77e20,43,47),(0x96aea29923f9f65d85,43,55),(0x757dcfb6e5cfe11a2a,43,58),(0x1f19d207b4b1b9799b0,43,60),(0x34ea719218f28b953fad,44,44),(0x30a4ada9699a13580875,44,47),(0x263f3d6dae078b1e374,44,58),(0x445759ab6f24b68c8acb,45,48),(0x333504c7915fc8070c68,45,52),(0xb70719fa9e37498a902,45,58),(0x78b9ce122daabbb9491,45,59),(0x2cb81077c38f73f518f,46,49),(0xf8766e6a53e96552eaa,47,47),(0x15eed9d87d609ef0342f,47,52),(0x31746a5790bd4b053f51,47,59),(0x23df8ef126a916f1f310,49,54),(0x11e336159951817d58f5,49,57),(0x705a683479459b8d713,52,55),(0x330a1ca453c2db581de0,52,58),(0x5c2a0aacd293292c827,53,53),(0xa08269d24f058d0942a,53,55),(0x68a24972fab2ba628d63,53,60),(0xe0752baeeca97169400,55,58),(0x2dc47de2828f5d9218c,59,59)]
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
theorem conclusion : AffineWireTree.Solves t65 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N65

namespace W113Vega13.C04.N66
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t66.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3e8ba96e8ffc053fd4a0,0x1000110121100,[.raw 2 0x1fd775f 10 0x13b012e012c06013702]⟩,⟨2,0x2b3a27b6bf280058a400,0x111001020011,[.raw 2 0x357dff5 10 0x13702013b012e012c06]⟩,⟨2,0x896b05f7f20f3a27fc80,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013602]⟩,⟨2,0x41eab37fdbe83a3035a0,0x110100121100,[.raw 2 0x35df75f 10 0x1370136012c06013302]⟩,⟨2,0x9fbb6a578b9ed5a77c0,0x110100120100,[.raw 2 0x35df7df 12 0x1380137012c060133020304]⟩,⟨2,0x301fe16f0da5eafc9f20,0x1000100120100,[.raw 2 0x1fdf7df 12 0x12d02013b0137012e020308]⟩,⟨2,0x4de669aca122bd549b80,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c02013b0137012e06]⟩,⟨2,0x2fdfae7f55ba2475280,0x1000100111200,[.raw 2 0x1fdf57f 32 0x12c0202933b7d37193601963432316430192e012b19280627141b281602de19]⟩,⟨2,0x8d7312255577f393dc0,0x110100101120,[.raw 2 0x35df75f 8 0x13a020a04013302]⟩,⟨2,0x13a867b34671d9727820,0x1001100111200,[.raw 2 0x1f5f57f 31 0x643c643a3237193532347d31192e01962c02270326141d281801fa19013b02]⟩,⟨2,0x2a54f65ff793b63cc00,0x100101111200,[.raw 2 0x37dd57f 17 0x1934012b0126322432233203190d013102]⟩,⟨2,0xa88fcb51ff040f99a080,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x1488628c4a5793c21c60,0x1110010000211,[.raw 2 0x15f7ff5 11 0x12f02012b192801261907]⟩,⟨2,0x182c393716108c3c2280,0x110110200110,[.raw 2 0x35d7fd7 11 0x1936012b01291907013c02]⟩,⟨2,0xa2945760434d9f21b00,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x6501628fa17e7f511d80,0x1001001211001,[.raw 2 0x1f7dd7d 11 0x13c021936012b01291907]⟩,⟨2,0x2ed3d405ce018251ab20,0x1012010101110,[.raw 2 0x1df7757 19 0x1931192e012b01273223320a3203320f013402]⟩,⟨2,0x809ae85c043d78c98460,0x101201010001,[.raw 2 0x377ddfd 21 0x134021931192e012b012764243223320a32033211]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t66.length) := [(0x1376c34874b0954b56180,3,14),(0x2adc6bdd6749679a73980,3,15),(0x3294c5261cce76280,3,38),(0x7d376d3a416ac53ca816,12,43),(0xa4c152ad656e9b4a94a,13,43),(0xaf73f7dbd5fe8880d000,13,60),(0x1166100ab0913b3dc74c,14,43),(0x803edc60308ae53bc120,15,60),(0x9b8b91c276485d546b80,16,53),(0x50cfa0126fba54e58d40,17,60),(0x7a15af3fbd1e393a01e0,18,52),(0x7b930fda5c94651e0060,18,60),(0x280c9f63029906c0df40,20,35),(0x29be49912081ad46c140,20,56),(0xaf66a8921d5e9f9b5200,23,51),(0x6bd4354bbdc432a40540,24,36),(0x1859e900a7418ca040a80,25,36),(0x18a499d8cddf2ac2acc0,25,46),(0x8d61575f8408d7235500,25,51),(0x78aadc646adefb7e5280,26,60),(0x3e5984b0f486ca798e80,29,29),(0x295088b3752d1ddc9900,29,35),(0x36784c1d2ee11640c,29,43),(0x21692ecd1a318da81c40,29,52),(0xcf56bdcb14568146fe60,29,55),(0x704c326c90578d03c5c0,30,53),(0xb418db8f831a2edb6380,32,36),(0x31b3ad37f6dc42e3b80,32,43),(0x7363a442424f23458680,32,47),(0x616694ef4bbcb1ea7620,32,52),(0x61ebc6521eaddc949260,32,53),(0x19bb63e682fa52c6314,33,43),(0x1c9bf8c99297f623e1a0,33,60),(0x2b52358fd712583a47e0,35,39),(0x15ea2536323a309a32040,35,49),(0xecaea4802b6c4df1d6a0,35,50),(0x144cfdd9870f54f03b60,36,38),(0x294261da59047c1895bc,36,43),(0xfd5072347ca450c21a80,36,48),(0xaae87536600c6fa73d0,38,49),(0x2dadeb190b838d9dc0e,39,43),(0x2ffc7d7ac3530a5d9360,39,46),(0x13712c19ac0daf0ceb70,39,53),(0x9e6005bd9437c48eec0,39,54),(0x8578594577828af0610,39,56),(0x2917c2a58214e6960160,39,59),(0xbe7d87c18c7ea3a2ec0,41,52),(0x431dc25beb1a2b84c3,42,43),(0x1ce7337f971278850880,42,52),(0x2b1f5d6422af14a4bf77,43,45),(0x9ba7a954281b8409e9e,43,47),(0x10fc11632f7d0c57a50,43,50),(0x21559e3ada63adeec43e,43,60),(0x5699ed0f9127891850e0,44,44),(0x364d1a1307053ed2af140,44,47),(0x14bd651e0cc05273f5e0,44,59),(0x4846554077c63cb37b820,45,48),(0x30a970f1c977ab14fdba0,45,52),(0x3406b8fce475b5d9250b0,45,54),(0x34d3f821f368b63fcf840,47,47),(0x19612f592d82a59e6e540,47,52),(0x1c5373e3ebff9abbe8e50,47,54),(0x8547034327cb53a59930,47,58),(0x1dc881f4435fe3b115a60,48,49),(0x23e96fb16f38941d23aa0,49,56),(0xa16a4542c45d097f2f60,49,59),(0x2174f6f73d6cac171c560,50,60),(0x108839d0ff12744576520,51,51),(0x1079e64d8dfb97330750,51,60),(0x20a5f635ba3750c7b990,53,58),(0x3119a2b8620211df31970,57,60),(0x138c79a5ef07e9eb38ff0,58,58),(0x117b71f67129b6b8cb1c0,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t66 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N66

namespace W113Vega13.C04.N67
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t67.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x9216c8c575c3739e89774,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201370136013306]⟩,⟨2,0xa5fa4a65f40678d085586,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0xbc11f90791db9da116b4,0x1000100120100,[.raw 2 0x1fdf7df 12 0x12d02013701360133020308]⟩,⟨2,0x857ea94a79c7a8337b3e4,0x110100120100,[.raw 2 0x35df7df 32 0x143b4138413714351434142f2d2d012b28221020021c0a0f0182190133020304]⟩,⟨2,0x5185a600ea6819c0be85c,0x110100121100,[.raw 2 0x35df75f 27 0x53b0a3a0a3705360f35053405300a2f0420021c040f2317013302]⟩,⟨2,0x4a3127fedf0ab183f5bca,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12f02013b020604]⟩,⟨2,0x11b5cedb3daa08e2db1048,0x1001200111000,[.raw 2 0x1f7f57f 32 0x13b0201963901963801962d062b062a0529322101f01f0a1d321b3c0d05d517]⟩,⟨2,0x40912841f94c217b2ef86,0x2001100111000,[.raw 2 0x3f5f57f 8 0x13b02012f020604]⟩,⟨2,0x223e2af551e0c29738e34,0x1001100211000,[.raw 2 0x1f5fd7f 38 0x13b0206873806a02f1f2b102a11fc2302c02004ec1f0a1e02c01c0a1a04f61901a00e12ae19]⟩,⟨2,0x3ec5e04c44771952f6ba0,0x100101110200,[.raw 2 0x37dd5ff 17 0x1934012b012632243223190b0131020304]⟩,⟨2,0x2ef057b1c39f0c9f76142,0x1000110121100,[.raw 2 0x1fd775f 8 0x130022404013702]⟩,⟨2,0x4abc60e7607a4540f00d2,0x110100101120,[.raw 2 0x35df75f 8 0x13a020a04013302]⟩,⟨2,0x12a8977ed0ac7e17d9d76,0x1011010001211,[.raw 2 0x1d77f75 17 0x1310203041934012b012632243223190b]⟩,⟨2,0x30d313e20a4ea1051de18,0x1101110200,[.raw 2 0x3f5d5ff 17 0x193919351934012b0127190b012f020304]⟩,⟨2,0xe2edf0d470ce2e47ecd6,0x1001010121100,[.raw 2 0x1f7775f 8 0x130020137022404]⟩,⟨2,0xe1dcb79f4e6340d125c4,0x110211000111,[.raw 2 0x35f5fd5 32 0x1963901963801962d062b062a0529322101f01f0a1d321b3c0d05d517013b02]⟩,⟨2,0x2b78f949b3d6d1bb8fbc,0x1011010000112,[.raw 2 0x1d77fd7 12 0x13102013402240223020308]⟩,⟨2,0x44eb8674c79cc9a652954,0x1012010100110,[.raw 2 0x1df77d7 23 0x193b193819331931012b01273223320a32110134020304]⟩,⟨2,0x5a81ff92d43f1c790907a,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013602]⟩,⟨2,0x3d74c4480ddf1336b2116,0x1001011010021,[.raw 2 0x1f75dfd 8 0x13302013a020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t67.length) := [(0xbdd24ae015bf06c2b26c0,3,16),(0x34e5de048683c49c90e4f4,3,18),(0x27cc245c2eb7437481a120,3,19),(0x6c600b99a0e4cf29ecba,13,43),(0x22c8a96c7097707ddf1190,14,35),(0x4de3f5ae66dc8e272f1a,14,43),(0xb4551a72d16b1763d068,16,53),(0xa7a4d9fdb3fd5dd47658,18,43),(0x5fa5235a886b757b77760,18,47),(0xffb389a1b49db7af946,19,43),(0x9d991dd378014be89a544,20,35),(0xe7f32a512e19e4ab2b8b6,20,53),(0x76809d7899c38fb24132,21,43),(0x2306d77ffa9c9f59c12f8,21,46),(0x7b1017697abb05369d0d0,21,56),(0x18d158632ec57459e6e102,22,47),(0x12ed89aa26f317e3ae1f84,22,54),(0x221c89a31579fc9ee78318,23,35),(0x2683e25241c666cfa68b10,24,35),(0x643a5985b917e1328ae,24,59),(0x1782e5d685fe41e5a0dd70,25,25),(0x20d9401ea5f3875dd1dea0,25,31),(0x20ca0a76e287b47a1d275c,25,59),(0xd79e7afe9dd5491fcfac8,26,36),(0x4d49030ef7b8063f965ee,26,47),(0x2a52e3c83215ab80e76b56,26,59),(0x786c810e6ceba70c683e6,28,53),(0x2f392cd94a6c57b37746,29,43),(0x3a68fd626f5ab8bdaaa8a,29,52),(0x671bfa2682442d7c4c0a4,29,55),(0x190897f85f75e099554d02,30,53),(0xcaee6bbff56eb5ae0fafc,31,31),(0x505a5e273bb58fe19fca30,31,36),(0x147ed3bce417d5e919e28e,31,53),(0x2d16bcd4c0de0b4808199e,31,56),(0x1a9c88215b074d88a2ace0,31,58),(0x299f8167d490eaf10d310,32,32),(0x12ef1b31aad4686bed526,32,43),(0x513f861737e806fa94d3c,32,44),(0xaf7fd4719ea7bd2843ec6,32,45),(0xb160e98b1939616906db6,32,47),(0x14ffbcb03add068ac10276,32,52),(0x2d742a337e55e7ea6402bc,33,35),(0xa2fb124fa591b9e6c9360,33,47),(0x8f5d8fb7c8a3d66bedf52,35,42),(0x453543d40fe329d8c68e00,36,40),(0x197724544e0f2dcc9645,38,59),(0x1ba96c5e0fe86d1609d8,39,43),(0x18d6d0ffd265ce0b0de95,39,48),(0x12aecfe020299d6d3238c,39,51),(0x1106f74354bb93c93ce3c,39,52),(0x698dc1555e8a67a5d8c8,39,56),(0x68537acfea7df1cb9e5a8,41,52),(0x34311e1fc5ac29885a200,41,53),(0x34690396bc772930cc90,42,43),(0x7b629833128143583957,42,52),(0x94caefec3a1a82d15476,42,53),(0x542f0a1abb974b34bc6e,42,54),(0x2af870f7d0e8fe45cae2a,42,56),(0x70291fb432eecf02ac935,42,59),(0x1b0c122a5b8691e39e001,43,45),(0x282a8feeafebddf3079b1,43,47),(0xa5fd281a39de19cb1404,43,55),(0x2869e680ec16ec91d642e4,44,44),(0x15bf24a24e609004c0eec1,44,58),(0x68bb6adf933bd781883c2c,45,48),(0x20006959d3aff18183b335,45,52),(0x2719459e21d733af01838a,47,47),(0xf15c248294cef289f2498,47,48),(0x3f320bef88e47eb98c38e7,49,56),(0x119a026e8cbe71cf31b6d3,53,53),(0x266b293927a883cc65bf9e,53,56)]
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
theorem conclusion : AffineWireTree.Solves t67 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N67

namespace W113Vega13.C04.N68
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t68.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x154e155,0x110100120100,[.raw 2 0x35df7df 17 0x13801370135012d020b020b0133020304]⟩,⟨2,0x4b8f30a,0x110100121100,[.raw 2 0x35df75f 8 0x135020b04013302]⟩,⟨2,0x10ce3c76,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x3ce3c24,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013702]⟩,⟨2,0x2130937,0x100101110200,[.raw 2 0x37dd5ff 17 0x1934012b012632243223190b0131020304]⟩,⟨2,0x3d8bacb,0x100101111200,[.raw 2 0x37dd57f 17 0x1934012b0126322432233203190d013102]⟩,⟨2,0x5c93fe2,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x2934df3,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020704]⟩,⟨2,0x25cb8ed,0x101201010001,[.raw 2 0x377ddfd 25 0x13402193a1935012b012764240a190a160a14141032036415]⟩,⟨2,0x7bcd0d,0x1012010100110,[.raw 2 0x1df77d7 15 0x193a012b0127322219090134020304]⟩,⟨2,0x513541b,0x1010210101110,[.raw 2 0x1df7757 25 0x193a1935012b012764240a190a160a14141032036415013402]⟩,⟨2,0x190b6a0,0x1012010101110,[.raw 2 0x1df7757 19 0x1931192e012b01273223320a3203320f013402]⟩,⟨2,0x90c96ae,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013602]⟩,⟨2,0x1f03ce,0x1001021011011,[.raw 2 0x1f7dd75 8 0x133020304013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t68.length) := [(0x5b066,0,0),(0xb6044,0,1),(0xb629e,0,2),(0xb6130,0,3),(0xb617b,0,4),(0xb5e36,0,5),(0xb621c,0,6),(0xb6162,0,7),(0xb60ba,0,8),(0xb6063,0,9),(0xb6220,0,10),(0xb61f3,0,11),(0xb6237,0,12),(0x5adda,1,1),(0xb6764,1,2),(0xb60cd,1,3),(0xb6211,1,4),(0xb5ad8,1,5),(0xb60d2,1,6),(0xb61c6,1,7),(0xb5e50,1,8),(0xb5f07,1,9),(0xb6686,1,10),(0xb6469,1,11),(0xb635d,1,12),(0x5add2,2,2),(0xb60fd,2,3),(0xb5f87,2,4),(0xb65f0,2,5),(0xb6222,2,6),(0xb61da,2,7),(0xb62e2,2,8),(0xb629b,2,9),(0xb5d64,2,10),(0xb5da7,2,11),(0xb5feb,2,12),(0x5b08f,3,3),(0xb612d,3,4),(0xb611e,3,5),(0xb6123,3,6),(0xb6131,3,7),(0xb6117,3,8),(0xb6127,3,9),(0xb6122,3,10),(0xb612e,3,11),(0xb612d,3,12),(0x6ad33ec3,3,16),(0x3a7837f,3,18),(0xaf5f6d8,3,19),(0xe52abe5,3,28),(0x46139d9b,3,34),(0x1328b55e,3,37),(0x3186abb5,3,45),(0x5aff1,4,4),(0xb631d,4,5),(0xb6017,4,6),(0xb6163,4,7),(0xb61e7,4,8),(0xb61ea,4,9),(0xb5fdd,4,10),(0xb6120,4,11),(0xb60bc,4,12),(0x5b0cb,5,5),(0xb5da8,5,6),(0xb5ce6,5,7),(0xb6082,5,8),(0xb60e9,5,9),(0xb60e0,5,10),(0xb64db,5,11),(0xb60cd,5,12),(0x5b0da,6,6),(0xb6358,6,7),(0xb5ffa,6,8),(0xb60e1,6,9),(0xb6514,6,10),(0xb61b3,6,11),(0xb60c1,6,12),(0x5b14a,7,7),(0xb6070,7,8),(0xb6065,7,9),(0xb6296,7,10),(0xb60ef,7,11),(0xb629f,7,12),(0x1d91c8df,7,45),(0x5b044,8,8),(0xb60b7,8,9),(0xb6224,8,10),(0xb6249,8,11),(0xb6105,8,12),(0x5b024,9,9),(0xb610b,9,10),(0xb61d6,9,11),(0xb61f0,9,12),(0x5aff1,10,10),(0xb5f43,10,11),(0xb60d9,10,12),(0x48b92117,10,54),(0x5aedb,11,11),(0xb5ed2,11,12),(0x5b09c,12,12),(0xb4c7344,12,43),(0xc33e1946,12,52),(0x58d94e29,12,54),(0x11b13ee5,13,40),(0x3b99ac1,13,44),(0x1b4ec1,13,45),(0xbb8708e,13,58),(0x132bee0,15,43),(0x1fc7f09,16,43),(0x80f4b2b,16,58),(0xedfac9a,20,35),(0xf19ecd,21,43),(0x105849a7,22,46),(0x22303,24,43),(0x13785f1,31,47),(0x9a16ce6,31,53),(0x19e9054,32,36),(0x4a4263b0,35,36),(0x19668f9,35,39),(0xe1252a9,35,40),(0xde834e,35,43),(0x96addf3c,35,44),(0x5a0a779f,35,46),(0x1156d637,35,49),(0x3eec0692,35,52),(0xb26c0830,35,58),(0x34a3ec7,36,39),(0x501b7433,36,40),(0xe7016b4,36,45),(0x856824f9,36,46),(0x5e6c113e,36,52),(0x5ff32a16,36,53),(0x4147f8e5,36,56),(0x7075d4b5,36,58),(0x3e7141,39,43),(0x3acc849,39,46),(0x9599e6,39,47),(0x1f51727,39,52),(0xfb280e,39,53),(0x14039ad,39,54),(0x135ad0e,39,56),(0x313dae1,39,58),(0x39a5c47c,40,46),(0x18ee745,43,45),(0x42e300d,43,47),(0xc3de3b,43,56),(0xcf0ecd,43,57),(0x1d30360,43,58),(0x59a02c4c,44,46),(0x4776f7bd,44,47),(0x269f6e76,44,54),(0x176600eb,45,52),(0x6e5742f0,46,58),(0x103bd469,47,54),(0x3fe8c670,47,58),(0x168c27e9,49,54),(0x1c46f83c,52,53),(0x2aea8c42,52,55),(0x1b24932,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x14b08d,![2,-19,16,0,-6,-16,-27,-2,-6,17,40,18,-32]),(0x22308,![2,29,-29,0,-5,21,-7,32,20,5,-34,-40,5]),(0xb44f4,![7,40,-37,0,-13,22,9,3,14,14,-23,-12,-10]),(51764,![8,-1,2,0,9,-4,-7,11,-4,-4,-28,-19,40]),(0x2a8b4a,![4,1,5,0,-40,19,-26,31,-4,-4,12,15,12]),(0x145f70,![16,20,-8,0,-7,-40,30,30,-6,-6,28,-9,6]),(0x28277,![16,24,-23,0,0,23,-2,15,3,3,0,-40,-17]),(0xb5412,![9,-11,15,0,-33,8,-40,39,-8,-8,37,6,4]),(0x363a51,![6,3,1,0,2,-10,-1,15,-5,-5,-17,-14,40])]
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
theorem conclusion : AffineWireTree.Solves t68 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N68

namespace W113Vega13.C04.N70
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t70.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1e82d,0x1001010211001,[.raw 2 0x1f77d7d 17 0x137021934012b012732243223320a190d]⟩,⟨2,0x1caa7,0x110100121100,[.raw 2 0x35df75f 8 0x135020b04013302]⟩,⟨2,0x1a837,0x1002010101110,[.raw 2 0x1ff7757 13 0x1937012b012719070134020a04]⟩,⟨2,0x38707,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,43542,0x1101001020011,[.raw 2 0x177dff5 10 0x136020b040135020704]⟩,⟨2,59065,0x100101111200,[.raw 2 0x37dd57f 17 0x1934012b0126322432233203190d013102]⟩,⟨2,86953,0x1101011020011,[.raw 2 0x1775ff5 8 0x133020b04013502]⟩,⟨2,71510,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,16766,0x1010210101110,[.raw 2 0x1df7757 15 0x1937012b01273224320a190b013402]⟩,⟨2,42146,0x101201010001,[.raw 2 0x377ddfd 15 0x134021937012b01273224320a190b]⟩,⟨2,97855,0x1001001020011,[.raw 2 0x1f7dff5 10 0x136020135020b020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t70.length) := [(16281,0,0),(32377,0,1),(32825,0,2),(33190,0,3),(32931,0,4),(33117,0,5),(32376,0,6),(33256,0,7),(33036,0,8),(32678,0,9),(32673,0,10),(32403,0,11),(33256,0,12),(16435,1,1),(32580,1,2),(33261,1,3),(32804,1,4),(32946,1,5),(32655,1,6),(32583,1,7),(32909,1,8),(33179,1,9),(33152,1,10),(32524,1,11),(32917,1,12),(16485,2,2),(32585,2,3),(32646,2,4),(33023,2,5),(32806,2,6),(33165,2,7),(33004,2,8),(32556,2,9),(32388,2,10),(32879,2,11),(32826,2,12),(16364,3,3),(32825,3,4),(32372,3,5),(32771,3,6),(32578,3,7),(32399,3,8),(33229,3,9),(33223,3,10),(32594,3,11),(32719,3,12),(0x252ba6,3,35),(0x384696,3,36),(0x59056,3,45),(16448,4,4),(32740,4,5),(32743,4,6),(32779,4,7),(32703,4,8),(32897,4,9),(32986,4,10),(32662,4,11),(32821,4,12),(16266,5,5),(33132,5,6),(32685,5,7),(32595,5,8),(32566,5,9),(32580,5,10),(33281,5,11),(32544,5,12),(16576,6,6),(32444,6,7),(33129,6,8),(32696,6,9),(32863,6,10),(33095,6,11),(32432,6,12),(0x3cf52,6,34),(65019,6,43),(16809,7,7),(32694,7,8),(32390,7,9),(32071,7,10),(32763,7,11),(33258,7,12),(0x75424,7,22),(0x227b4,7,39),(26150,7,45),(0x4b174,7,54),(16329,8,8),(32583,8,9),(32595,8,10),(33296,8,11),(32545,8,12),(16599,9,9),(33323,9,10),(32561,9,11),(32882,9,12),(16748,10,10),(32674,10,11),(32681,10,12),(16503,11,11),(32449,11,12),(16570,12,12),(6521,13,22),(87759,13,31),(7743,13,39),(0x1c683,13,40),(0x6f3bc,13,52),(3699,14,43),(89646,16,53),(8414,18,43),(9829,21,46),(23211,21,47),(0x793db,22,46),(73510,23,47),(0x1f559,25,54),(28924,29,31),(4268,29,39),(0x64e05,29,52),(0x20b3d,29,54),(0x1a1ac,31,36),(3593,31,43),(0x1d18f,31,45),(0x923f6,31,46),(0x56abd,31,47),(16095,32,43),(16211,32,52),(0x94b22,32,53),(13211,34,38),(0x8a944,34,45),(0x32861,34,49),(0x1d3fd,34,53),(0x15f4f9,34,54),(12463,35,38),(32687,35,43),(0x2e9f5,35,46),(0xa7ec6,35,49),(0x2c450d,35,52),(0xe6ee2,35,53),(48481,36,38),(32995,36,48),(0x4f999,36,49),(0x3044cd,36,52),(0x63ff6,36,54),(0x8fe04,36,55),(12107,37,39),(5294,39,43),(4341,39,45),(2014,39,46),(27698,39,52),(49858,39,53),(0xb680f,40,46),(25246,41,54),(33818,43,44),(0x1eba5,43,47),(18410,43,52),(90472,43,54),(0x199fe2,45,46),(0x7f732,45,47),(79249,45,55),(33732,46,52),(0x1ad8f1,46,54),(0xc1adf,47,49),(0x142f99,47,53),(0x54298,47,54),(0x83758,47,55),(0xd0db0,52,53),(0x46bfa,52,54),(0x44946,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(784,![11,5,-15,-40,-18,18,4,22,18,22,17,-33,-22]),(840,![5,38,-36,23,-4,9,40,5,9,-22,-30,-20,11]),(321,![12,-21,21,-22,-6,9,-3,37,9,-30,-40,10,8]),(43,![25,5,-7,18,7,-19,-39,32,-21,15,1,-36,40]),(1066,![40,25,2,-26,-3,-33,14,-5,-30,0,-2,20,-11])]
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
theorem conclusion : AffineWireTree.Solves t70 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N70

namespace W113Vega13.C04.N71
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t71.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x1513b766111af55c118,0x1001010110021,[.raw 2 0x1f775fd 10 0x1330222040137020304]⟩,⟨2,0x49c968f67d97a5b978,0x1001010110201,[.raw 2 0x1f775fd 29 0x5350f340a3105300a2f052d1e23021f02190418021714170137020304]⟩,⟨2,0x69c10080fc6f28dbac,0x1001010111021,[.raw 2 0x1f7757d 10 0x1330222020306013702]⟩,⟨2,0x9fa5636c9a45e1fd8,0x1001210111001,[.raw 2 0x1f7757d 10 0x12f012e012806013702]⟩,⟨2,0x34e0c1d6cbaa696f65c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0xb6e8f8bfcb1dbccb54,0x1210010000111,[.raw 2 0x1df7fd5 14 0x12f0201370134012e022302030a]⟩,⟨2,0x1cdc4b325466831fb8,0x1210010001111,[.raw 2 0x1df7f55 14 0x12f02030401370134012e022308]⟩,⟨2,0xb2820d08c6b9d82d98,0x1000100110200,[.raw 2 0x1fdf5ff 16 0x12d020137013401310223020704030c]⟩,⟨2,0x81297cf2f75d5a593c,0x1001011020011,[.raw 2 0x1f75ff5 8 0x133020135020b04]⟩,⟨2,0x9c5653f3aec6330374,0x102101110000,[.raw 2 0x37dd5ff 14 0x1370134012e0223080131020304]⟩,⟨2,0x908f43b6c22122dcd0,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907012f02]⟩,⟨2,0x141b1f93bf25cf6db0,0x1001010111200,[.raw 2 0x1f7757f 10 0x130020137012f012806]⟩,⟨2,0x874a17c33411285f4,0x110101000120,[.raw 2 0x35ddfdf 10 0x1370201330222020306]⟩,⟨2,0x9debd75dfc75d218f2,0x102101010001,[.raw 2 0x37dddfd 19 0x134021931192e012b01273223320a3203320f]⟩,⟨2,0x11011616bc7cde0b0bc,0x101201010001,[.raw 2 0x377ddfd 21 0x134021931192e012b012764243223320a32033211]⟩,⟨2,0xa9248fbd311b80496,0x101101010002,[.raw 2 0x375ddff 12 0x13402013102240223020308]⟩,⟨2,0xd37fc4420bd2436114,0x1110010200110,[.raw 2 0x15f7fd7 12 0x137012f012e022308012802]⟩,⟨2,0x1cee5a06967b5d70884,0x110100121100,[.raw 2 0x35df75f 8 0x135020b04013302]⟩,⟨2,0xaaec2d91af91f2c64,0x1012010100110,[.raw 2 0x1df77d7 14 0x1370131012e0223080134020304]⟩,⟨2,0x33b46b62caeb0b6744,0x110110101120,[.raw 2 0x35d775f 12 0x13702220207020308013602]⟩,⟨2,0xc143aa8eea8819eec8,0x1101001020011,[.raw 2 0x177dff5 10 0x136020b040135020704]⟩,⟨2,0x633e2a3aa685c74ac0,0x1011010200110,[.raw 2 0x1d77fd7 18 0x1370131012e022308013402240223020308]⟩,⟨2,0xcdfec159128b4094a0,0x1001001010021,[.raw 2 0x1f7ddfd 12 0x13602013702220207020308]⟩,⟨2,0x168a1b62710bcede788,0x1001001020011,[.raw 2 0x1f7dff5 10 0x136020135020b020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t71.length) := [(0x3833c1f5a7f74b2dba0,3,13),(0x4f714b49b26b3ad7430,3,18),(0xf0a63efc2c63b18d98c,3,44),(0x17345df8ebb8658c63c8,3,54),(0x4026156b7efd6aeeae8,7,21),(0x314e9bdcd105e2d5e10,7,22),(0x88f6bf753c1392674f8,7,23),(0x485c53768d65b32ce4c,7,37),(0x16a339edb2b598b1fbc,7,39),(0x29086f63a8a1ee1abebc,7,49),(0xefcb3f5b1eee3528bc,10,43),(0x101cd60287e51d5cd66,12,43),(0x258456c4e2625a26020,13,22),(0x757dc45040c970c413a,13,52),(0x81906c3c61512f3b0,18,43),(0x2f6686d92bf8ab193b4,18,46),(0x3f1417c857fd6387bc2,18,52),(0x1303af7fdc14e3cb510,19,52),(0x41d092513f1329465c,21,46),(0x17f4b7791767bbab604,22,53),(0x623ccc2cf60e0896b64,23,46),(0x821865f09c17b7ccbf8,24,35),(0x52f1f0cd40de8762b98,25,35),(0xcb7d52583e8afe5058,25,36),(0x17bf1c4eb9ea26c356c,25,54),(0x73bfa377c1fbf1d5fb8,26,35),(0x6570192a3b6f8157810,29,35),(0x2d2425cc175c9671af0,29,49),(0x3e4fd086ce262888818,29,52),(0x8ecfddaac17970506e4,32,52),(0xa1d59e6028cb74e1bfc,34,53),(0x19db59abe19b9ca2d3c0,34,54),(0x11906573a0bf3fcb60,35,43),(0x13f900ef68975a386e5c,35,45),(0x5f2e27798303dbaff24,35,53),(0xbf41ac882c132c6ac24,35,54),(0x19535c6aaf0b26080cc8,36,36),(0x2d2210a95fc8361dbe8,36,46),(0x11e65e29cdb46d22f410,36,51),(0x4e991e6702bd9328fa8,36,54),(0x441f118fed995af02e,37,43),(0x11b3066fdede00ee28,38,49),(0x1360cd783d76ca8c1ee,38,53),(0xd03d9195555fc77e,39,39),(0xb002623dad6631fac,39,43),(0xacbfd08487e0cd33c,39,55),(0x9b57f126a78c47433d8,40,46),(0xbc04b13d7d1075848c,43,44),(0x8a62ed301bf44ce3fa,43,47),(0x18282e5788537ee63a,43,49),(0x85231c0b1b020b5c3d,43,50),(0xc42a324a4675080706,43,54),(0x4f9887e507c16418e2,43,55),(0x1c55efb13697a18bc900,44,47),(0x1689de1344da84471050,45,46),(0xb4464a494eb97859a24,45,52),(0x150e3880e460d7942a0c,46,54),(0x9d6373ed28efc647afe,47,47),(0x8b4124b7d98fc36f79a,47,48),(0xc4a1819adeda5769ddc,47,52),(0x787ce5d8258858773bc,47,53),(0x42fb2441639b8da6f6,47,54),(0x269b4b0c0b3effe242,48,49),(0xcba99a3faad24ebdea,48,53),(0x11075032b8a439ea15ec,51,54),(0x6f59800d302b7082399,52,54),(0x42458e2c0041008f326,53,53)]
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
theorem conclusion : AffineWireTree.Solves t71 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N71

namespace W113Vega13.C04.N74
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t74.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xefbc485,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020135020a04]⟩,⟨2,0x6651c0a,0x1001010210001,[.raw 2 0x1f77dfd 29 0x136020537012b0528022732243c2308210220021f041d061c14033719]⟩,⟨2,0x18ccfba,0x1001010200110,[.raw 2 0x1f77fd7 19 0x1936012b01271907013402240223020a02030a]⟩,⟨2,0x5c0821d,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x311815e,0x1001010201110,[.raw 2 0x1f77f57 19 0x1936012b012732031909013402240223020a08]⟩,⟨2,0x17abd3d,0x1001010120001,[.raw 2 0x1f777fd 28 0x13602192e0b2b0127052601fa2414213c20321d3c0d03f40302ac15]⟩,⟨2,0x700ca15,0x1002010100110,[.raw 2 0x1ff77d7 15 0x1936012b012719070134020a020306]⟩,⟨2,0x2570ae9,0x1002010101110,[.raw 2 0x1ff7757 15 0x1936012b0127320319090134020a04]⟩,⟨2,0x40151a2,0x110101021110,[.raw 2 0x35ddf57 28 0x192e0b2b0127052601fa2414213c20321d3c0d03f40302ac15013602]⟩,⟨2,0x238cba8,0x101201010001,[.raw 2 0x377ddfd 21 0x134021931192e012b012764243223320a32033211]⟩,⟨2,0x12e00aa,0x112101010001,[.raw 2 0x35dddfd 15 0x134020a041936012b012732031909]⟩,⟨2,0x3c899a,0x111201010001,[.raw 2 0x357ddfd 17 0x134020a041936012b012732243203190b]⟩,⟨2,0x1a5c5d1,0x111201011001,[.raw 2 0x357dd7d 17 0x134020a0203061936012b012732241909]⟩,⟨2,0x2ecc832,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x43f33dd,0x2110100101100,[.raw 2 0x35df75f 8 0x137020304013302]⟩,⟨2,0x921a95,0x100101110200,[.raw 2 0x37dd5ff 40 0x6d23606b93507843406b92d252b022a05bc200a1f02d41e1e190a120a111e0f0def1b0131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t74.length) := [(0x8963a,0,0),(0x1125fc,0,1),(0x11230b,0,2),(0x1122de,0,3),(0x112515,0,4),(0x111b41,0,5),(0x112620,0,6),(0x112315,0,7),(0x1120d4,0,8),(0x112472,0,9),(0x11211d,0,10),(0x11235f,0,11),(0x11214e,0,12),(0x8914a,1,1),(0x111b0d,1,2),(0x112554,1,3),(0x1126e3,1,4),(0x1124a3,1,5),(0x112596,1,6),(0x1125d9,1,7),(0x1121ac,1,8),(0x112418,1,9),(0x1125e7,1,10),(0x1125b9,1,11),(0x112720,1,12),(0x8917b,2,2),(0x11255c,2,3),(0x1121a5,2,4),(0x112568,2,5),(0x1126a2,2,6),(0x1127ab,2,7),(0x112628,2,8),(0x11250b,2,9),(0x112591,2,10),(0x11232d,2,11),(0x1124e6,2,12),(0x89182,3,3),(0x112315,3,4),(0x1122f5,3,5),(0x1122f5,3,6),(0x1122f9,3,7),(0x112306,3,8),(0x1122c6,3,9),(0x1122e6,3,10),(0x1122f6,3,11),(0x1122ee,3,12),(0x8ca48a1,3,13),(0x438da5b9,3,15),(0x125322a6,3,24),(0xcfd0201,3,25),(0x1fee8f8,3,26),(0x1b9a9d4e,3,30),(0x8912b,4,4),(0x112702,4,5),(0x1120c9,4,6),(0x1124d1,4,7),(0x1120af,4,8),(0x112118,4,9),(0x1123f0,4,10),(0x1122f6,4,11),(0x1124a2,4,12),(0x89209,5,5),(0x11266b,5,6),(0x111f89,5,7),(0x112678,5,8),(0x112379,5,9),(0x1123e5,5,10),(0x1120e5,5,11),(0x11249d,5,12),(0x89336,6,6),(0x112afe,6,7),(0x111e95,6,8),(0x111f0c,6,9),(0x112523,6,10),(0x111cb5,6,11),(0x1125e9,6,12),(0x2b783f21,6,35),(0x3023f260,6,46),(0xd4fc11b,6,47),(0x31a3862f,6,53),(0x892e2,7,7),(0x1122a6,7,8),(0x112209,7,9),(0x1123f5,7,10),(0x111d07,7,11),(0x112443,7,12),(0x2ab036ec,7,55),(0x892e4,8,8),(0x112348,8,9),(0x112295,8,10),(0x1124df,8,11),(0x1120c1,8,12),(0x89228,9,9),(0x112169,9,10),(0x112649,9,11),(0x1120e3,9,12),(0x89308,10,10),(0x112030,10,11),(0x1125ee,10,12),(0x4f80ccba,10,36),(0x89563,11,11),(0x111fc2,11,12),(0x893bd,12,12),(0x60e7b31,20,44),(0xff64f7,22,38),(0x72ab20,22,45),(0x23f69cb8,24,36),(0xe452605,29,32),(0xd65e2b,29,52),(0x1f342449,31,35),(0x2395f8c7,31,36),(0x2f9c89,31,39),(0xfd60e4f,31,55),(0x170ad56c,32,36),(0xc98632,32,39),(0x1b3a0052,32,53),(0x12a51ece,32,55),(0x7d4eb93,34,44),(0x564f596,35,38),(0x2c48cd02,35,44),(0x44c98456,35,45),(0x3a830eb0,35,49),(0x289cc657,35,52),(0x8212ee9,35,53),(0x7f434f9,36,38),(0x5a1bb65,36,43),(0xbe76f444,36,44),(0x2c68a0ca,36,49),(0x5811a84d,36,52),(0x14e359,38,39),(0xe8885,38,43),(0x116eaf4,38,55),(0x350d48,39,43),(0xb81382,39,45),(0x1526d56,39,47),(0x12b211f,39,48),(0x29dafc,39,49),(0x7b18a8,39,51),(0x48dd8,39,52),(0x33e296f0,40,46),(0x155e5f,43,43),(0x2515fcd,43,44),(0x4e6874,43,45),(0x1e558f2,43,47),(0x16bef6b,43,49),(0x500c7,43,51),(0x14f4df4,43,53),(0x8670020,44,46),(0xba06f25,44,54),(0x2016cc86,45,54),(0x2457abcc,46,52),(0x15296af8,46,55),(0x10fe98cc,47,49),(0x248a68af,49,53),(0x2c61a7b2,51,53),(0x4ac4615,52,53),(0x1769b727,52,55),(0x245f7b07,53,54),(0x3c09b2a,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3e646,![26,-32,30,0,-31,7,7,40,-5,-9,1,-24,-7]),(15685,![14,-18,2,0,-18,-5,-35,-11,16,18,-30,35,-40]),(0x9d074,![40,-4,7,0,5,-14,-11,-16,-35,-14,0,21,28]),(0x64cb1,![30,-24,13,0,-40,31,-27,40,-14,-13,-1,-3,-9]),(0x6aa98,![15,-12,5,0,-12,-21,-39,-32,7,17,5,40,-2]),(0x5cfde,![0,15,1,0,-4,-22,-10,16,37,-14,40,-12,-29]),(0xbb712,![40,26,-6,0,1,-31,11,10,-24,-1,-7,2,-2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t74 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N74

namespace W113Vega13.C04.N75
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t75.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,12653,0x1001010200110,[.raw 2 0x1f77fd7 19 0x1936012b01271907013402240223020a02030a]⟩,⟨2,0x1c9ea,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x23ae3,0x1002010100110,[.raw 2 0x1ff77d7 15 0x1936012b012719070134020a020306]⟩,⟨2,35141,0x1002010101110,[.raw 2 0x1ff7757 15 0x1936012b0127320319090134020a04]⟩,⟨2,40806,0x1010210101110,[.raw 2 0x1df7757 21 0x1931192e012b012764243223320a32033211013402]⟩,⟨2,55173,0x1100100120100,[.raw 2 0x17df7df 10 0x12d020b040137020a04]⟩,⟨2,0x326c5,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020135020a04]⟩,⟨2,0x1985d,0x1001010120001,[.raw 2 0x1f777fd 32 0x136021937192c0d2b0127072602ac2414214620461d0a10460d04d80302f719]⟩,⟨2,33255,0x100101111200,[.raw 2 0x37dd57f 32 0x1437053628354b3414305f2c012b46232220081f181e0212280b018c1b013102]⟩,⟨2,58228,0x101201010001,[.raw 2 0x377ddfd 21 0x134021931192e012b012764243223320a32033211]⟩,⟨2,47853,0x111201010001,[.raw 2 0x357ddfd 17 0x134020a041936012b012732243203190b]⟩,⟨2,59781,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,12881,0x1110100120100,[.raw 2 0x15df7df 10 0x12d020b020a06013702]⟩,⟨2,69780,0x1001010210001,[.raw 2 0x1f77dfd 26 0x136021935042b042701962464230a210a201e1c320a32037d15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t75.length) := [(3306,0,0),(4688,0,1),(3951,0,2),(4610,0,3),(6149,0,4),(4857,0,5),(4605,0,6),(6497,0,7),(5712,0,8),(5559,0,9),(5379,0,10),(3991,0,11),(5294,0,12),(2847,1,1),(4907,1,2),(5450,1,3),(5217,1,4),(4751,1,5),(5533,1,6),(4781,1,7),(5258,1,8),(6349,1,9),(4623,1,10),(5537,1,11),(6034,1,12),(2925,2,2),(5682,2,3),(4752,2,4),(4880,2,5),(5308,2,6),(3528,2,7),(5686,2,8),(6365,2,9),(4966,2,10),(6894,2,11),(4535,2,12),(2987,3,3),(5041,3,4),(5588,3,5),(5499,3,6),(4437,3,7),(5196,3,8),(4870,3,9),(5297,3,10),(5583,3,11),(4616,3,12),(0x77f43,3,13),(0x24e1e,3,32),(3049,4,4),(5270,4,5),(5248,4,6),(6396,4,7),(4540,4,8),(4427,4,9),(5244,4,10),(4062,4,11),(6051,4,12),(2980,5,5),(5762,5,6),(4972,5,7),(5492,5,8),(5009,5,9),(5684,5,10),(5426,5,11),(4739,5,12),(2777,6,6),(5180,6,7),(5284,6,8),(4669,6,9),(5848,6,10),(4930,6,11),(4905,6,12),(0xaacc2,6,46),(39851,6,53),(2785,7,7),(5875,7,8),(5910,7,9),(4694,7,10),(4380,7,11),(5087,7,12),(0x54a5a,7,45),(2490,8,8),(4020,8,9),(5327,8,10),(5282,8,11),(5530,8,12),(2322,9,9),(4686,9,10),(4599,9,11),(6041,9,12),(2629,10,10),(6034,10,11),(5119,10,12),(0x1d828f,10,36),(0x11ba57,10,55),(3102,11,11),(4151,11,12),(2368,12,12),(0x1280b1,12,55),(0x1d2b6,13,36),(32852,13,44),(0x65124,14,45),(0x20cd7,14,53),(30810,16,45),(8627,17,45),(24417,22,38),(51885,22,47),(0x25741,22,55),(21274,23,35),(0x1cf4a,27,45),(0x23176,29,32),(0x299f5,29,55),(22847,31,39),(0x20e15,31,45),(0xcc9f5,32,36),(0x3e7b5,32,44),(0x933f3,32,53),(0xa68e6,34,55),(0x24acf,35,38),(970,35,39),(0x1338c3,35,44),(0x1ddb6c,35,49),(0xa0881,35,53),(50757,35,54),(0x67342,35,55),(22833,36,38),(0x2bfff9,36,44),(0xa7daa,36,47),(0x1576a6,36,48),(0x1c14c,36,52),(0x255e5,36,54),(0x238938,36,55),(1211,38,39),(155,38,43),(10232,38,53),(1527,39,39),(665,39,43),(2910,39,44),(0x18b42,39,45),(55574,39,47),(75740,39,55),(0xb4603,40,46),(16610,42,45),(46881,43,44),(1408,43,45),(21093,43,47),(3267,43,49),(0x15587d,44,46),(21308,44,53),(0x6e24a,45,45),(96440,45,53),(0x68803,47,49),(0x109c46,49,53),(0x3b518,51,53),(0x27076,52,53),(0x11d790,53,55),(0x561df,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(143,![20,-18,-40,0,30,26,26,13,-7,-10,2,-17,8]),(514,![19,32,5,0,10,-19,-17,15,-34,20,-40,-38,29]),(613,![26,-17,32,-3,-40,6,-31,34,-2,-17,0,-5,-10]),(122,![6,-3,26,2,-6,-11,-1,-33,-27,-5,-21,40,3]),(6689,![0,1,-2,0,4,-2,-1,-4,1,1,1,1,-2]),(305,![14,-20,-7,-10,6,12,31,-29,-32,1,-39,40,10]),(804,![0,40,38,9,-5,-17,-10,-23,-30,-19,1,-1,11]),(1386,![40,6,-14,-24,15,-24,-13,16,-3,-4,-14,-14,18]),(871,![11,20,40,0,-33,2,-14,29,-30,-33,-3,-11,21]),(392,![40,-16,-12,0,17,-17,6,-11,-19,-7,-32,24,35]),(110,![5,6,1,40,8,-4,2,-8,18,-31,-1,1,-10])]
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
theorem conclusion : AffineWireTree.Solves t75 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N75

namespace W113Vega13.C04.N77
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t77.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xc691b60912debeddad20,0x1001010110021,[.raw 2 0x1f775fd 8 0x133022204013602]⟩,⟨2,0x133fd5d37c59321d0c8ac,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x67925d372bef6cf022cc,0x1210010000111,[.raw 2 0x1df7fd5 12 0x12f0201360134012e022308]⟩,⟨2,0x514b7eee34f9032b17dc,0x2111011000011,[.raw 2 0x3575ff5 8 0x135020a04012c02]⟩,⟨2,0x26a34c460d4d89bd1844,0x1012010101110,[.raw 2 0x1df7757 19 0x1931192e012b01273223320a3203320f013402]⟩,⟨2,0x18c6fe2b8056a0035c84,0x1210010101110,[.raw 2 0x1df7757 12 0x136012f012e022308013402]⟩,⟨2,0xb0310bbe2a41e98ca360,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020135020a04]⟩,⟨2,0x30a901aae51a7baf4690,0x110201001110,[.raw 2 0x35fdf57 14 0x1360201340131012e022402230a]⟩,⟨2,0x427372768ae4fca048c,0x1001010111200,[.raw 2 0x1f7757f 14 0x13002013601340131022402230a]⟩,⟨2,0x1313d22e26dc30c65d18,0x100101111200,[.raw 2 0x37dd57f 25 0x1e351e34192e1e2c012b322318200a1f021e021a3c15013102]⟩,⟨2,0xa7513f0a20b4a9311a6c,0x101201010001,[.raw 2 0x377ddfd 21 0x134021931192e012b012764243223320a32033211]⟩,⟨2,0xf35b324dfa2344f2978,0x102101010001,[.raw 2 0x37dddfd 19 0x134021931192e012b01273223320a3203320f]⟩,⟨2,0x399f455e2821f507ed4,0x1011010001211,[.raw 2 0x1d77f75 29 0x13102030419353c340530052f372d012b322316200e1e021928075517]⟩,⟨2,0xd2ea82d6fb7b7fa65be0,0x1001001010021,[.raw 2 0x1f7ddfd 10 0x1370201360222020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t77.length) := [(0x10a6d7ee10b89aff6c8f0,3,3),(0x106e9d6346ccda9ad31f0,3,18),(0x1ef662f9d46c056fcbd50,3,22),(0x88506e931e196d6f7e60,3,26),(0x234fb6bffcdeaeb713350,3,29),(0xc1af8f08bb6e4331d078,3,47),(0x107771d21c2e0bf4b235c,3,55),(0xd8efe97fe543ba93f0fc4,4,55),(0x203200d24f3325d77dc428,7,10),(0x806b151d664d9dd869d0,7,22),(0x311243d053aa0b71cf2e8,7,36),(0x86fa5310845e01c5ee3c0,7,37),(0xe926d1dc0999eb13e33a4,7,49),(0xa5bbb9d679153d815bc4,7,55),(0x2ab5c6f76b5e452e88f28,10,29),(0x25508e9d8c5d1af923060,10,31),(0x8560059d0c756394c010,12,43),(0x340e4148c33bf042d8038,13,35),(0x2c9d78f7ccce5802aa584,13,40),(0x1c86e749941d6553d3890,13,49),(0x5d077b45830a4969deac,13,55),(0x5d0380c726ceff95f338,16,52),(0xf1ba0fdec3107c626048,18,35),(0x130d5dc79f4f0b38841e4,18,52),(0x4c62a43b66198a0ed330,21,35),(0xffd4c6d1c5f2a04c8210,22,35),(0xbfc6123d8e6c2cf100c,22,43),(0x1de1228bcb07b1ea46138,22,46),(0x48e1de5a49342c750064,22,53),(0xb2e448d747c705e33ed0,23,35),(0x1af79c27e12429868c13c,23,46),(0xe91f230d4889b50d0168,24,35),(0xdc24f0abc900aebea08,24,53),(0x177119b8d42114f5d8270,26,35),(0x104a730536f0426cf8860,26,47),(0x98d316e2c79b8dd9b3bc,28,52),(0xbc161e247e6ff995e050,29,35),(0x1e6b7597d4f1be1375740,29,52),(0xa2d61b206a4ec2985a00,31,36),(0x56bad4fec61b6867fb4,31,39),(0x2ba0ed363e98a53c6e5c,31,47),(0x14fe652e8aeabf3a6915c,31,53),(0xab32020499f8804a8f20,31,54),(0x2cbb26f01dce9ee675498,32,34),(0x80e4a81c13432d25078,34,38),(0x17dbff4aef6381ee29698,34,44),(0x506e139882e0a308a8bc8,34,52),(0xdd281f5844031a836c4,35,38),(0x90bbd38ebbd4f7d2882c,35,41),(0x38ae24b8d46dcb18af980,35,55),(0x77c4973383f128314a788,36,36),(0x86785f7f0d20bd1b9a748,36,46),(0x45587cc17c2f2e0d6f8c0,36,51),(0x2df975ea1e908d92105d,37,43),(0xb200c68bdbd3a7f1aca,38,49),(0x190b62a278251eaf1e,39,39),(0x1533de6530ab164742a,39,43),(0x3a75c784289c8123a397a,40,46),(0x3123a1d98ed09404ea57,43,45),(0xee22ff22dfdb195e99,43,47),(0x212a771767f35c6b01f2,43,49),(0x154bfffc981aeb35dbd4,43,53),(0x23f3065ec6f4190d57d2,43,54),(0xa780c16364df37c8d25,43,55),(0x2b68387ee21af15b09864,44,46),(0x65b9f8c1e297526a781fc,44,47),(0x26703fd6099e6db5f35e4,44,53),(0x52dddceb3c8a9ec0ade2,45,45),(0x5be7dbdbdbf5eca11abb6,45,46),(0x5b13eb2673ce0d525c3ba,46,55),(0x34c28512602e983dd152c,47,47),(0xe6866f4a9ffcf6d111c6,47,48),(0x2c034e3abce351bf4a8a8,47,52),(0x4522929c3726c21cb5c02,47,55),(0x153e242466b57373b45c,48,55),(0x10600d89d6f829dee46d6,51,55),(0x65c86c655c0948702d3e8,52,55),(0x5d367d69645d75e911ee,53,53)]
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
theorem conclusion : AffineWireTree.Solves t77 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N77

namespace W113Vega13.C04.N79
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t79.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x6125cbc,0x110201001110,[.raw 2 0x35fdf57 14 0x1360201340131012e022402230a]⟩,⟨2,0x7c0fb12,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x606cc1f,0x1210010000111,[.raw 2 0x1df7fd5 12 0x12f0201360134012e022308]⟩,⟨2,0x8bbc1b3,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020135020a04]⟩,⟨2,0x2253c07,0x1010210101110,[.raw 2 0x1df7757 21 0x1931192e012b012764243223320a32033211013402]⟩,⟨2,0x246fe01,0x1012010101110,[.raw 2 0x1df7757 19 0x1931192e012b01273223320a3203320f013402]⟩,⟨2,0x421c13f,0x1001010110021,[.raw 2 0x1f775fd 8 0x133022204013602]⟩,⟨2,0x688b5d,0x1001010110201,[.raw 2 0x1f775fd 23 0x1370134013301310130012f012d012802230213013602]⟩,⟨2,0x77a2596,0x110120101100,[.raw 2 0x35df75f 6 0x13702013302]⟩,⟨2,0x13c2911,0x102101010001,[.raw 2 0x37dddfd 19 0x134021931192e012b01273223320a3203320f]⟩,⟨2,0x5727d38,0x101201010001,[.raw 2 0x377ddfd 21 0x134021931192e012b012764243223320a32033211]⟩,⟨2,0x37af093,0x100101111200,[.raw 2 0x37dd57f 29 0x53732352d342d2e2d2c022b50232a20121f021a021902126419013102]⟩,⟨2,0x46aa14a,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t79.length) := [(0x6eaad,0,0),(0xdcee4,0,1),(0xdcb12,0,2),(0xdd17e,0,3),(0xdd873,0,4),(0xdd037,0,5),(0xdd60a,0,6),(0xdcc37,0,7),(0xdcfd7,0,8),(0xdd251,0,9),(0xdd05d,0,10),(0xdd022,0,11),(0xdd22d,0,12),(0x6e9ba,1,1),(0xdd222,1,2),(0xdd14a,1,3),(0xdcf51,1,4),(0xdcfdf,1,5),(0xdd2a2,1,6),(0xdd245,1,7),(0xdd21f,1,8),(0xdcf97,1,9),(0xdd049,1,10),(0xdcfd8,1,11),(0xdd349,1,12),(0x6ebfe,2,2),(0xdd137,2,3),(0xdc789,2,4),(0xdcfcb,2,5),(0xdcbb6,2,6),(0xdd65f,2,7),(0xdd505,2,8),(0xdcdb9,2,9),(0xdd3b3,2,10),(0xdd502,2,11),(0xdd13d,2,12),(0x6e863,3,3),(0xdd167,3,4),(0xdd0b3,3,5),(0xdd0c5,3,6),(0xdd0b0,3,7),(0xdd0ab,3,8),(0xdd0db,3,9),(0xdd0e3,3,10),(0xdd0a4,3,11),(0xdd0ae,3,12),(0x12a5fa92,3,16),(0x23fd16e9,3,29),(0x9369c03,3,34),(0x17b409e9,3,37),(0xf017380c,3,47),(0x3a3144fc,3,50),(0x594e4880,3,54),(0x6eedd,4,4),(0xdd2a4,4,5),(0xdd9f1,4,6),(0xdc76c,4,7),(0xdca8c,4,8),(0xdd5ea,4,9),(0xdcc94,4,10),(0xdcdc1,4,11),(0xdd1da,4,12),(0x6e7a8,5,5),(0xdd205,5,6),(0xdd02c,5,7),(0xdd41a,5,8),(0xdd19c,5,9),(0xdd242,5,10),(0xdd0b7,5,11),(0xdcf7e,5,12),(0x6ebdf,6,6),(0xdca33,6,7),(0xdcad7,6,8),(0xdd435,6,9),(0xdcbdb,6,10),(0xdcc60,6,11),(0xdd1eb,6,12),(0x1894e503,6,46),(0x6edf4,7,7),(0xdd6e6,7,8),(0xdcc5a,7,9),(0xdd4b6,7,10),(0xdd09b,7,11),(0xdd1a2,7,12),(0x6e7a9,8,8),(0xdcfa4,8,9),(0xdd204,8,10),(0xdd12d,8,11),(0xdd072,8,12),(0x6ea2f,9,9),(0xdcfae,9,10),(0xdd037,9,11),(0xdcef6,9,12),(0x6e9c4,10,10),(0xdd28b,10,11),(0xdcf8a,10,12),(0xebfb842,10,43),(0x3812b2a3,10,48),(0x698711e,10,51),(0x4e168b1b,10,52),(0x59e9931e,10,55),(0xbbcfa8f1,10,56),(0x6eaae,11,11),(0xdcecd,11,12),(0x59ce8223,11,44),(0x6e98d,12,12),(0x4ba83580,12,52),(0x492bdcd,13,49),(0x5aea687,15,44),(0x9ee98f,21,46),(0x2670b2,22,43),(0x5c35bcc,22,46),(0xbc7e64,22,47),(0x75303d1,22,48),(0xf43779,22,51),(0x1bb288a,24,45),(0x3b80aec,29,32),(0x10f5de31,29,52),(0x2dab5dc8,32,34),(0x82ceafd,32,53),(0x233359e3,34,52),(0x92ba2f0,34,55),(0x2698f64d,34,56),(0x2f7fe080,35,36),(0x2eaa6cf,35,43),(0x85e75fc4,35,46),(0x6570489,35,47),(0x34df6bf2,35,49),(0x4b3f5167,35,51),(0xe5ea558,35,52),(0x3ed231,36,38),(0x5b3e2d6b,36,45),(0x26cac5a3,36,46),(0x1251373,36,52),(0x330f9b91,36,55),(0x8698b,39,43),(0x2dded3fa,40,46),(0x4c2c032,43,45),(0x12bbe65,43,49),(0x411c675,43,53),(0x516441d,43,54),(0x9a0cf79,44,45),(0x4d867b7b,44,46),(0xfa8b554,44,47),(0x11c0a046,44,53),(0x24220c3,44,54),(0x21f363f5,44,55),(0xcd1666c,45,45),(0x2d4a272,45,52),(0x393c26e8,45,53),(0x4893064,45,55),(0x18519928,45,56),(0x638e2198,46,49),(0x19ac0cd6,46,54),(0x3bec8413,47,49),(0x8d07ad5,49,53),(0x13629f7f,49,55),(0xe9bff24,52,54),(0x580a02b8,53,56),(0x2898c,54,54),(0x3c0cee08,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa9d2a,![31,15,-21,0,40,-7,30,-25,-24,-7,-14,-20,21]),(0x7d216,![6,-18,6,0,11,-12,-4,-40,2,6,4,38,-16]),(0x1c6c322,![2,-2,1,0,-1,1,-4,-1,1,0,-1,3,-3]),(0x7da30,![10,-32,-40,2,39,2,19,-28,24,24,28,4,-27]),(0xcf0c3,![12,-20,8,0,-20,13,-26,-18,-2,20,-34,40,-24]),(0x5834d7,![1,0,-3,0,4,1,4,-4,-3,3,-3,-2,0]),(0x89e1d,![11,0,-26,0,40,7,37,-38,-25,28,-29,-15,-3]),(0x676f9,![7,20,11,0,-16,24,-10,19,-40,-3,-21,-17,15])]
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
theorem conclusion : AffineWireTree.Solves t79 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N79

namespace W113Vega13.C04.N80
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t80.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x7088c4f17bc552ebeda6,0x1001010110021,[.raw 2 0x1f775fd 8 0x133022204013602]⟩,⟨2,0x8dd806a670de68db6e72,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020135020a04]⟩,⟨2,0x538c32a1911000c31eaa,0x1000100111200,[.raw 2 0x1fdf57f 16 0x12c020137013601340133013102230c]⟩,⟨2,0x4bc147e59ece3ee5a480,0x1001010111200,[.raw 2 0x1f7757f 14 0x13002013601340131022402230a]⟩,⟨2,0x3aa9851c3457cbf630b0,0x110101001120,[.raw 2 0x35ddf5f 8 0x136020133022204]⟩,⟨2,0x7231f5c87126a34eed8,0x1000100110200,[.raw 2 0x1fdf5ff 18 0x12d0201370136013401330131022302030e]⟩,⟨2,0x1d1719568aeae5de5be4,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0xa5a2f2c7234ac4a9648,0x2010100111100,[.raw 2 0x3ddf55f 8 0x12c020a04013502]⟩,⟨2,0x22762c69e9a8ff8fe308,0x110211001110,[.raw 2 0x35f5f57 18 0x1370136013306013801340131022402230a]⟩,⟨2,0x528922c876014e6a55e,0x1110010000211,[.raw 2 0x15f7ff5 11 0x12f02012b192801261907]⟩,⟨2,0x3164bcff4139fc57265e,0x1210010000111,[.raw 2 0x1df7fd5 12 0x12f0201360134012e022308]⟩,⟨2,0x2906c0d5907940d784a2,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12f020138020604]⟩,⟨2,0x52d72efb8d578f2a9766,0x110100101120,[.raw 2 0x35df75f 8 0x136022204013302]⟩,⟨2,0x1af35324a2b762055932,0x1001200110001,[.raw 2 0x1f7f5fd 18 0x13801340131022402230a01370136013306]⟩,⟨2,0x1f205d618ab2dd318da,0x1001200111000,[.raw 2 0x1f7f57f 23 0x1380205370f2f0f2d05250420101f041d081b08193213]⟩,⟨2,0x2c3bad8a6ba0ebc7c1fc,0x100101111200,[.raw 2 0x37dd57f 29 0x53732352d342d2e2d2c022b50232a20121f021a021902126419013102]⟩,⟨2,0x63245fc381d971e610a,0x1011010201110,[.raw 2 0x1d77f57 23 0x1931192e012b01273223320a3203320f01340224022306]⟩,⟨2,0x24f16661505d1fac5292,0x1012010000111,[.raw 2 0x1df7fd5 12 0x1310201360134012e022308]⟩,⟨2,0x6fb28add656be22833c,0x1011010000211,[.raw 2 0x1d77ff5 29 0x13102053732352d342d2e2d2c022b50232a20121f021a021902126419]⟩,⟨2,0x21ed12ab2a5333272da6,0x1011010001112,[.raw 2 0x1d77f57 12 0x13102030401340224022306]⟩,⟨2,0xca8a0070fd6f920940,0x100211000111,[.raw 2 0x37f5fd5 36 0x5bc3705bc3505ee3405a32d202b022a04ce1f02ac190a170a121e0f0bc3170138020a04]⟩,⟨2,0x1a400d55d6f2a99ca8e4,0x1001001210011,[.raw 2 0x1f7ddf5 18 0x1380136013401330131022404230e013702]⟩,⟨2,0x64429c35fd736afad1c,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013702]⟩,⟨2,0x35f5cda2c3329ac6c466,0x1201001010011,[.raw 2 0x1f7ddf5 16 0x138013601340133012f02230c013702]⟩,⟨2,0x5271929e027537b4dd6,0x100101210001,[.raw 2 0x37dddfd 23 0x13402240223061931192e012b01273223320a3203320f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t80.length) := [(0x1316bfb471815ba3bc3ec,3,18),(0x43637fb8e0ac6217dd0,7,21),(0x628898b8913fcaad7be0,13,13),(0x398dc5f23c7bb6042f48,13,22),(0x6e316fb58bae518b9570,13,35),(0x17c62407832b1d560bbfa,14,53),(0x88c9281c75211b7a4de,15,47),(0x2122791c2338f7c9519a,16,52),(0x1195dc534b8fff4746b60,17,56),(0x8d1f279db0f611d274ca,18,47),(0xebf3880f3310b7c6c9c,18,52),(0x1e596301e7264a832244,19,35),(0x22585323eff226594e90a,20,55),(0x8a749503947558acb6c,21,25),(0xde8ee46cff72a81c1ea,21,43),(0xb0802e91e8cadf10430a,21,46),(0x9796588cf380e943a37a,21,51),(0x4c26b5f0e1e6b4a6e4ec,22,31),(0x116798f02530085568a06,22,49),(0x131f620471e47e0c474e,22,55),(0xcf0cbdd55f67cc309dd4,24,36),(0x22aaff07ff556b572558,24,45),(0x1437f51ece6d68954d28,25,25),(0x59bc6d8e049a9293bbb8,25,56),(0x1f76c942a0a25f5ee2584,26,35),(0x1460dc928e653cc30fc76,26,47),(0x2e92ca092046be6836250,26,56),(0x150a580da5785070b672,27,56),(0x2117d3af7f6cf23f1e8,28,28),(0x44a7e0837784ea135fec,28,35),(0x4b5367fa65ee9e96edf0,28,52),(0x6617129ee9ab71106d2,29,40),(0x314734d94b5da8dbdbac,29,52),(0x354f277980b09dce6da2,30,40),(0x595df5ca15d38b74d470,31,31),(0x9f35aa74d5e720337954,31,32),(0xc60f6d8c85fa074d8242,31,54),(0x6accfd86f411801de59c,31,55),(0x10649f0a9848b60085448,32,34),(0x149e07fe5d835b557ea00,33,47),(0x26503be58166fc9dc2ba4,33,56),(0x3e21fe406823ca3dc382,35,38),(0xb9bb519aba28a7a1d1a,35,39),(0x3f4be9688dce1ed8db4e,35,41),(0x1512be360ac0198e3410,35,43),(0xf059423a2831bb6a488,36,38),(0xb87b8adc887ef9090f0,36,43),(0x1229e86ec5e9ddf2f97a,37,43),(0x65392a18f618e59de24,38,47),(0x7d3951402a2d18d46c7,38,49),(0x20e307f3ffd9145b2f2e,38,56),(0xc4a164de677e63d453,39,43),(0x5104c288614ce2ba25d,39,49),(0xefd884b9a7bcd72207c,39,52),(0x2a854b12ea8a0066de92,40,41),(0x14079cb21f941c57e18c,41,45),(0x77bb56fc41b88b36158,41,56),(0x1deb94355221869573,42,43),(0x5af38aa29488c1a0c9e,42,55),(0x9937fbcd00e2f80fbd8,43,45),(0x7217f2ae6ddd9eb2f29,43,49),(0x1f49ef19b16332c14dec,43,53),(0x1f49ef19b16332c14dec,43,54),(0xfc72570fed40d23cc18,43,56),(0x1ac4efbbfe0fb2aa9cf4,45,46),(0x1527e894df78e06835e70,47,47),(0x18c9bdc557e7951415e6b,52,56)]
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
theorem conclusion : AffineWireTree.Solves t80 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N80

namespace W113Vega13.C04.N86
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t86.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xa4e7d10356bae6df9d4c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x13a2921af3cab70239fe6,0x1000010201110,[.raw 2 0x1ff7f57 25 0x1390201e1350b2a0229022614215a205a1d6e1c141a03f413]⟩,⟨2,0x3d452349037c2f8afb22,0x1000010101120,[.raw 2 0x1ff775f 24 0x139020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0xe2e061aa0fdaaefa75fe,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020604]⟩,⟨2,0x8341b1af263fd3c22d2e,0x1001010120001,[.raw 2 0x1f777fd 23 0x135021939192c012b01260a200a1f141d0a0d32033213]⟩,⟨2,0x2f5b18bcea0ded85f88c,0x1001010121001,[.raw 2 0x1f7777d 25 0x1350203040d2b0129072602ac240a213c203c1d3c0d02c511]⟩,⟨2,0x4d356ff4c15b10a89788,0x1001010210001,[.raw 2 0x1f77dfd 31 0x1350201fa396438192f052b042a062732245a20281f321d641c1e1002de19]⟩,⟨2,0x1c5a82fc4e2d2b1b5444,0x111011000211,[.raw 2 0x3575ff5 8 0x136020604012c02]⟩,⟨2,0x5be95f00d2ae1e2a7f30,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907012f02]⟩,⟨2,0xca150be19155355652a,0x111101010021,[.raw 2 0x355ddfd 24 0x329012702261e21661d0a1b141a0a160a12029813013902]⟩,⟨2,0x4ebc9f51261bbb00dbd0,0x1001001020011,[.raw 2 0x1f7dff5 21 0x13802053905360535052e0420021f021d020f0a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t86.length) := [(0xf439f2752ee5ad6a1410,3,18),(0x34d491ce6908d9838cb8,7,39),(0x22ef666d64721301dedc,10,43),(0xac71c88f69e2ec8bac22,13,40),(0x31bda2b8530d20ce8cb4c,13,44),(0x107e95293ea831450172a,13,49),(0x16f3d19c11a33cdb33e74,13,56),(0x41351a544c7917ff6d80,14,14),(0x2a5db1dc759a332fb80,14,31),(0x8f5bd5f81d198cbcfbc0,14,47),(0x2946a92670a339242016,14,50),(0x1a5eebd6a4b015ed87a80,15,44),(0x1be35341b4f539c98a70a,15,57),(0xc78e58907fbbf62ae128,18,47),(0xd9b1d29221d7cb9debc,18,57),(0x1eb98eeaabf2cb99533e,20,53),(0xd9e72bcf0dbc99d3e58,21,31),(0x1dcb1da3349c3d4fc06,21,38),(0xdea2a96d79dfdb2bf714,21,46),(0x24d0ac2d75761475730c,22,31),(0x60e77cd82970b5c0ab6,22,38),(0x1d2eda806a1f43d55872,22,47),(0x7085dce92f1a5946b086,22,53),(0x87b81663b990536ee8c4,22,57),(0x4dbdfe63a837f8501e14,23,31),(0x425d04cd8eeab2cb5938,23,36),(0x14252152a47e03048cf42,23,46),(0x6449380ee4d4ba179ec8,23,51),(0xf39487a68955a4abede0,23,53),(0x6415628adc139ee0dd60,23,56),(0x4a1851b950a6a54badc,24,45),(0x8e823df2ce08c1f66c4a,24,53),(0x603c0e83c69a8a162294,24,56),(0x99c6554bc13947905478,25,56),(0x69598e492f025009f59e,26,56),(0x41c34819384f4ed1509c,26,57),(0x3d912f00d4430edc6364,27,37),(0x338c3f728b951890d788,28,31),(0x40f4851f71de9525ca00,28,38),(0xdaa202e593c68df60764,28,50),(0x7710a136eda75d50e54,29,32),(0xa1669c755ac796c854f6,29,45),(0x88bfb85b391a9c94a83a,30,45),(0xccf2ed0fd07ade4606f4,30,49),(0x2cd51dac348fa1750ad6,30,56),(0x48a1ef362bddb26a47a0,31,31),(0xd881507a7f409a07b1d6,31,37),(0x1d0e36b9452a41e1c6cac,31,49),(0xfe8317ef6e576546d2,32,47),(0xc972ca9843877563b2f0,32,49),(0x878089651bf89cdd4422,32,50),(0x1b14967bc11b8caccdddc,33,44),(0x6556d4c0f863acaaf50,35,38),(0x3dc276cf056ee9371006,35,39),(0x1d2a6f481ae93b5b5782,36,43),(0x150198ab85950029bd17,37,38),(0x209f09cdcbaeaa587e8,38,39),(0x134e154daf5630395e5f,38,40),(0x43ad8886695eb82d7c,38,42),(0x13332cfaf16732cf25ad,38,45),(0xdce15bfb7221052e0b4,38,57),(0x638883a3d13cf264443,39,43),(0x3f44df7df06ba61b7400,39,51),(0x5d8cac487340dc19879,39,54),(0x1786dc411f447fc532e6,39,57),(0x7e31d5c00322b9de9b1a,40,46),(0x6e5a8edf12c6200b5dd,42,53),(0x10e52d03479627244921,42,54),(0x44cfa560f6188070bb2a,43,44),(0x4b8f1390f83b6d5517a,43,45),(0x9efa6aebb9a6d92763f,43,47),(0x1926aa91857e77f06edb,43,50),(0x387591a0fc5e19625922,43,56),(0x2a6207fb449c182543118,44,48),(0x16cbc7d7c39d0b62a78a0,45,46),(0x895f3e86ed2ecfc7a89b,45,48),(0x23338020cfa6b832611e0,47,48),(0x10788cbcc842c67bd2c48,47,54),(0x32e081187afda024741e1,49,53),(0x1a9eebb283607bdd5d5c7,49,54)]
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
theorem conclusion : AffineWireTree.Solves t86 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N86

namespace W113Vega13.C04.N87
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t87.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xf70dace,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020604]⟩,⟨2,0x8669012,0x1002010100110,[.raw 2 0x1ff77d7 13 0x1935012b012719070139020304]⟩,⟨2,0x4d9094,0x1002010101110,[.raw 2 0x1ff7757 13 0x1935012b012732031909013902]⟩,⟨2,0x2e15351,0x1001010120001,[.raw 2 0x1f777fd 28 0x13502192e0b2b0127052601fa2414213c20321d3c0d03f40302ac15]⟩,⟨2,0xa07e589,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x1a2f906,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907012f02]⟩,⟨2,0xa19d7a5,0x1001010210001,[.raw 2 0x1f77dfd 23 0x135021938022b0227322432230a200a1f141c0a104b13]⟩,⟨2,0x3f8ef44,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x6645bc0,0x1000210101110,[.raw 2 0x1ff7757 15 0x1935012b012732243203190b013902]⟩,⟨2,0x727a04,0x110101201110,[.raw 2 0x35ddf57 23 0x1938022b0227322432230a200a1f141c0a104b13013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t87.length) := [(0x3841e,0,0),(0x700e1,0,1),(0x6fc9e,0,2),(0x70037,0,3),(0x70479,0,4),(0x6ffd2,0,5),(0x701bb,0,6),(0x7001f,0,7),(0x6ff65,0,8),(0x70129,0,9),(0x70147,0,10),(0x701b9,0,11),(0x70056,0,12),(0x38243,1,1),(0x6ffc2,1,2),(0x700eb,1,3),(0x6fd3e,1,4),(0x6ff30,1,5),(0x70528,1,6),(0x702cc,1,7),(0x700bf,1,8),(0x704dc,1,9),(0x704a4,1,10),(0x70499,1,11),(0x6fe11,1,12),(0x38230,2,2),(0x70369,2,3),(0x7016f,2,4),(0x7044f,2,5),(0x6ff73,2,6),(0x700f6,2,7),(0x702f2,2,8),(0x6ffb5,2,9),(0x6ffae,2,10),(0x6ff46,2,11),(0x70488,2,12),(0x38145,3,3),(0x702e2,3,4),(0x7023e,3,5),(0x6fe92,3,6),(0x701ab,3,7),(0x702ce,3,8),(0x6ff05,3,9),(0x6ff1d,3,10),(0x1433a5cf4,3,11),(0x70345,3,12),(0x231a87b7,3,13),(0x6100641f,3,36),(0x69161903,3,45),(0x328d0b53,3,46),(0xa0951df4,3,52),(0x2fa56d82,3,55),(0x38478,4,4),(0x704bb,4,5),(0x6fb30,4,6),(0x6fe95,4,7),(0x70242,4,8),(0x6fb54,4,9),(0x6fb6a,4,10),(0x6fabc,4,11),(0x706fb,4,12),(0x381b7,5,5),(0x6fd66,5,6),(0x7005f,5,7),(0x7026a,5,8),(0x6fe45,5,9),(0x6fe44,5,10),(0x6fd95,5,11),(0x7040a,5,12),(0x382d3,6,6),(0x70490,6,7),(0x701bf,6,8),(0x70628,6,9),(0x705b0,6,10),(0x706d0,6,11),(0x6fc2d,6,12),(0x380be,7,7),(0x6fffc,7,8),(0x7041c,7,9),(0x70444,7,10),(0x70456,7,11),(0x6ff63,7,12),(0x2c24702b,7,22),(0x5b23593,7,34),(0xb062585,7,39),(0x65e8234d,7,45),(0x28432ce4,7,52),(0x3fb6fdb9,7,56),(0x380a3,8,8),(0x7005c,8,9),(0x70111,8,10),(0x700fe,8,11),(0x7022d,8,12),(0x38333,9,9),(0x705e6,9,10),(0x706b4,9,11),(0x6fd01,9,12),(0x382b6,10,10),(0x7063e,10,11),(0x6fd33,10,12),(0x38406,11,11),(0x6fc06,11,12),(0x1f40fe,11,22),(0x2707e51,11,28),(0x788a6ff,11,40),(0x2c079419,11,44),(0x22d731fc,11,56),(0x38277,12,12),(0x1038ea3,13,18),(0x1dcb94e,13,22),(0x96df53,13,39),(0x2eb105d4,13,44),(0x7abbada,13,56),(0x131253,18,43),(0x77f1d,22,43),(0x7d3e52a,22,46),(0x74eaa0f,28,46),(0x763049,31,39),(0x6789864,31,47),(0xc94cfed,31,52),(0x141cc280,32,36),(0x102ecac,32,39),(0x7c1b9c3,32,44),(0x9b51871,32,45),(0x93675f,32,56),(0x1c16c791,34,35),(0x82d3fa1,34,38),(0x11fb0cd,34,43),(0x364e9de8,35,44),(0x226f032f,35,45),(0x5480b377,35,46),(0x4bf74b1b,35,49),(0x31d9c566,35,50),(0x1f11a528,35,53),(0x25b42fa8,35,57),(0x4a2ea93,36,38),(0x167a6d5,36,43),(0x34941f95,36,46),(0x3b685ba9,36,48),(0x31d97998,36,51),(0xcae1038,36,56),(0x20b512,38,39),(0x4a2527,38,52),(0x1de72c1,38,56),(0x71877b,39,43),(0x978dd,39,52),(0x24be732,39,53),(0x243852,39,54),(0x580acdb8,40,46),(0x7747cba,40,47),(0x264551a,40,52),(0x5ea65be,43,44),(0xb2d2ea,43,45),(0x6e7b6ed,43,47),(0x1987c3,43,52),(0x1b812c3,43,53),(0x2ea04a8,43,56),(0x393d47e2,44,46),(0x1ec5a588,46,56),(0x599bedf0,47,53),(0x9286f88,48,52),(0x5426e92,50,52),(0xc283756,51,52),(0x22ecb18d,51,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x53a71,![32,-1,-14,4,18,-18,-11,9,40,-29,-16,-10,-13]),(0xb33d8,![0,36,-15,0,-40,-21,25,20,-2,26,25,18,-22]),(0x93ad1,![14,1,5,-24,-28,-4,17,40,-6,-2,-14,-12,29]),(0x29f1a,![31,7,-26,16,16,-5,-21,22,40,-28,-20,-30,-17]),(0x24e026,![9,-12,11,2,-25,-1,-1,40,-23,13,-5,-5,35]),(0xbc345,![32,11,-9,-25,-3,-28,-31,34,40,-11,-15,-14,-17]),(0x13f933,![7,10,-14,-21,-29,-17,30,9,-5,27,25,40,-27])]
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
theorem conclusion : AffineWireTree.Solves t87 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N87

namespace W113Vega13.C04.N89
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t89.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x99012f2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020604]⟩,⟨2,0x6d7d70b,0x1001010120001,[.raw 2 0x1f777fd 33 0x1350201c839019638192e092b04260196243c20141f321d0a100a0f280d01fa19]⟩,⟨2,0x7f8b64,0x1001010121001,[.raw 2 0x1f7777d 27 0x13901380135060d2b0129072602ac240a213c203c1d3c0d02c511]⟩,⟨2,0x1657ef97,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x1257e82,0x1001010210001,[.raw 2 0x1f77dfd 25 0x135021934022b0227322432230a200a1f0a1d0a1c0a124b15]⟩,⟨2,0x4b14ddc,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907012f02]⟩,⟨2,0x462f194,0x2010010101110,[.raw 2 0x3df7757 6 0x13402013202]⟩,⟨2,0xa21a715,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13702013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t89.length) := [(0xb615e,0,0),(0x16bdaa,0,1),(0x16b875,0,2),(0x16bea9,0,3),(0x16b626,0,4),(0x16b217,0,5),(0x16b933,0,6),(0x16c351,0,7),(0x16b7e9,0,8),(0x16b9cf,0,9),(0x16c401,0,10),(0x16b834,0,11),(0x16b217,0,12),(0xb5cd8,1,1),(0x16b8ef,1,2),(0x16bbed,1,3),(0x16ba64,1,4),(0x16b35f,1,5),(0x16bc9b,1,6),(0x16bd97,1,7),(0x16b6e7,1,8),(0x16ba59,1,9),(0x16c189,1,10),(0x16bb1e,1,11),(0x16b611,1,12),(0xb5e7b,2,2),(0x16b78a,2,3),(0x16ba8d,2,4),(0x16b85c,2,5),(0x16b808,2,6),(0x16b910,2,7),(0x16b616,2,8),(0x16b9c0,2,9),(0x16b75c,2,10),(0x16bb0f,2,11),(0x16beba,2,12),(0xb5ec2,3,3),(0x16b7f3,3,4),(0x16b84c,3,5),(0x16bae2,3,6),(0x16bae4,3,7),(0x16bc6c,3,8),(0x16b82a,3,9),(0x16bc8c,3,10),(0x16ba13,3,11),(0x16b392,3,12),(0xb5d7d,4,4),(0x16bf85,4,5),(0x16b7ab,4,6),(0x16b2d1,4,7),(0x16bf11,4,8),(0x16b5ff,4,9),(0x16b039,4,10),(0x16b82c,4,11),(0x16bc0f,4,12),(0xb5ea3,5,5),(0x16bca0,5,6),(0x16b8de,5,7),(0x16bb76,5,8),(0x16b9a4,5,9),(0x16b8d0,5,10),(0x16b5d9,5,11),(0x16bdf6,5,12),(0xb5e9a,6,6),(0x16b29a,6,7),(0x16be68,6,8),(0x16b92a,6,9),(0x16b7d6,6,10),(0x16bde1,6,11),(0x16b492,6,12),(0xb617a,7,7),(0x16b4c8,7,8),(0x16bd32,7,9),(0x16bbd4,7,10),(0x16b841,7,11),(0x16b84a,7,12),(0x97d70d,7,39),(0x661d0b65,7,45),(0xb5fe9,8,8),(0x16b68e,8,9),(0x16bb92,8,10),(0x16b8f5,8,11),(0x16b3ca,8,12),(0xb5f4e,9,9),(0x16bad8,9,10),(0x16bad7,9,11),(0x16bbe4,9,12),(0xb5d0a,10,10),(0x16bdad,10,11),(0x16b2ee,10,12),(0xa168227,10,43),(0x117dcc537,10,56),(0xb5f36,11,11),(0x16b827,11,12),(0x62277e23,11,45),(0xb62d6,12,12),(0x3b50406,12,43),(0x307d962,13,28),(0x3f030a57,13,40),(0x5959612,13,45),(0x1a1d61f1,13,49),(0xe7986f4,13,57),(0x6cdecde,16,40),(0xf588fcf,16,57),(0x23eb480,18,29),(0x72ca3cf,18,57),(0x52b2563,19,57),(0x20cc260,21,46),(0xf67c0f5,24,52),(0x8f3e281,25,57),(0x1418a82,28,29),(0xf7b52b,28,43),(0x144985cd,28,46),(0x479e599,28,55),(0x2eb17a5,28,57),(0x831ad10,29,32),(0x3d49660,29,35),(0x1e3829f,29,40),(0x31d8ccf,29,56),(0x10b1440,31,39),(0x53a4984,32,46),(0x12d4b3c3,32,56),(0x799734e,32,57),(0x273d1b,35,38),(0x12b96284,35,46),(0x51ba85f,35,49),(0xab0931,35,50),(0x44ce6521,35,56),(0x4547eb58,36,40),(0x1d5fa81,36,43),(0xde5ceb7,36,46),(0x1ce8cae2,36,53),(0xad41e1e,36,54),(0x50bb128b,36,56),(0xa4314e,36,57),(0x8ab754a,37,57),(0x18368ba,38,52),(0x111250c,39,40),(0x50e16c,39,43),(0x520c34,39,46),(0x36e65bb,39,51),(0x3543b0c,39,53),(0xee1288,39,54),(0x3e390556,40,46),(0x205e045,40,52),(0x1c93c0d,42,56),(0x2c68127,43,45),(0x458bd38,43,47),(0x835673,43,49),(0x1c4d9ee,43,50),(0xf0a787,43,56),(0x26e76f9d,44,57),(0x2cddc5a0,45,46),(0x2353440c,45,51),(0x7a5df68,45,57),(0xca05281,46,57),(0x146830af,47,56),(0x45fa6d6d,49,51),(0x24d396cb,49,55),(0x1418d804,52,54),(0x1c00d2a,52,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x25d164f,![1,1,-2,0,-1,0,2,3,2,-1,1,-4,-1]),(0x62633,![26,5,-9,-1,-19,-14,-11,40,18,-6,-9,-15,17]),(35811,![26,4,3,21,16,-9,-10,-24,32,-40,-14,2,-28]),(0x3be5a,![29,37,33,17,-35,-36,-9,2,-40,4,27,36,-21]),(0xb6488,![39,0,-18,0,-17,-3,-23,40,1,15,2,-9,-1]),(0x8dc9c,![25,-11,24,-1,21,-8,-40,-14,-1,-29,-30,5,11]),(0x199b23,![12,-8,10,1,14,-5,-29,34,-11,-28,-1,-40,26]),(0x7ba66,![30,11,-27,30,-16,5,8,29,14,2,22,-18,-40]),(0x9e4e4,![11,32,40,25,-9,-18,-17,-30,-3,-32,-4,4,-21]),(0x29d66,![26,27,-4,0,-30,24,-23,-21,15,1,-40,15,-12]),(0x6c41d,![16,5,27,-9,-14,-19,-40,39,-28,1,-13,-12,36]),(0x6857c,![40,27,-11,10,-25,-36,12,25,4,0,38,11,-33]),(82926,![8,-9,-15,32,6,18,-6,28,21,-20,-9,-40,-8])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t89 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N89

namespace W113Vega13.C04.N90
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t90.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3163d,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020604]⟩,⟨2,23060,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d0201360206020306]⟩,⟨2,42385,0x1001010120001,[.raw 2 0x1f777fd 28 0x13502192e0b2b0127052601fa2414213c20321d3c0d03f40302ac15]⟩,⟨2,28353,0x1001010121001,[.raw 2 0x1f7777d 25 0x1350203040d2b0129072602ac240a213c203c1d3c0d02c511]⟩,⟨2,0x457b6,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x1f02b,0x1010010201110,[.raw 2 0x1df7f57 10 0x1340201390137012806]⟩,⟨2,64005,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1390137013406012802]⟩,⟨2,15720,0x210110101100,[.raw 2 0x3dd775f 6 0x13802013702]⟩,⟨2,47301,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907012f02]⟩,⟨2,21516,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x2317c,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13702013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t90.length) := [(1359,0,0),(3044,0,1),(2638,0,2),(2867,0,3),(2794,0,4),(2885,0,5),(3072,0,6),(3393,0,7),(3498,0,8),(2609,0,9),(3173,0,10),(2158,0,11),(2422,0,12),(1596,1,1),(2988,1,2),(2867,1,3),(2192,1,4),(3301,1,5),(2750,1,6),(2355,1,7),(2708,1,8),(3147,1,9),(2741,1,10),(3574,1,11),(2120,1,12),(1135,2,2),(2810,2,3),(3863,2,4),(2450,2,5),(2985,2,6),(3282,2,7),(2855,2,8),(2780,2,9),(3494,2,10),(1817,2,11),(3155,2,12),(1421,3,3),(2868,3,4),(2910,3,5),(2894,3,6),(2842,3,7),(2881,3,8),(2942,3,9),(0xf917b,3,10),(2850,3,11),(2909,3,12),(0xab127,3,29),(0x1b0fe7,3,36),(12984,3,41),(0x20d4aa,3,44),(0x16c134,3,45),(0x39d39,3,47),(0x36283b,3,52),(0x1a947,3,53),(1702,4,4),(2526,4,5),(2346,4,6),(2278,4,7),(2303,4,8),(2496,4,9),(2363,4,10),(3786,4,11),(3859,4,12),(1497,5,5),(3092,5,6),(2970,5,7),(2818,5,8),(3333,5,9),(3103,5,10),(2690,5,11),(2621,5,12),(1483,6,6),(2962,6,7),(3217,6,8),(2772,6,9),(2479,6,10),(3066,6,11),(2621,6,12),(0xfef3d,6,46),(0x1b151,6,57),(1630,7,7),(3043,7,8),(2520,7,9),(0x26c92b,7,10),(3250,7,11),(3021,7,12),(0x12d3a9,7,40),(0xa677a,7,49),(0x278857,7,52),(1442,8,8),(3216,8,9),(2050,8,10),(3151,8,11),(3098,8,12),(1430,9,9),(3131,9,10),(3032,9,11),(2035,9,12),(1223,10,10),(4083,10,11),(3150,10,12),(0x27899,10,43),(0x2b9a8f,10,56),(668,11,11),(2535,11,12),(0x43cca,11,40),(1759,12,12),(0x1f66a,12,43),(0x7066c,13,40),(83320,13,44),(0x3910c,13,49),(81046,18,46),(40170,18,51),(65156,22,51),(4794,24,52),(9478,28,43),(20541,29,32),(31969,29,35),(52582,29,36),(6754,29,39),(84112,30,40),(40916,31,31),(12850,31,39),(6851,31,47),(0x317d3,32,36),(12870,32,39),(111,32,43),(736,35,38),(33982,35,39),(0x9c9b8,35,45),(0x68cef,35,49),(0xb0283,35,50),(0x56d64,36,40),(30842,36,43),(0x128c3f,36,53),(0x90e13,36,54),(8130,39,40),(5904,39,43),(29761,39,51),(35763,39,53),(950,39,54),(2088,39,55),(20945,39,57),(0xc3f76,40,46),(0x4a983,40,56),(57218,43,45),(0x19a7f,43,47),(5886,43,52),(0x9ce48,44,51),(0x34e44,44,53),(0xb2410,44,55),(0x1019d1,45,46),(0xe6d2c,45,51),(0x2c62f,46,52),(0x3ccdd,47,49),(92432,48,52),(0xbc33f,49,51),(0x37e84,49,57),(0x4ac1f,52,53),(0x1ac05,52,54),(0x48278,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(702,![17,-13,24,0,-21,5,-6,-15,-13,2,-29,40,8]),(636,![21,-20,1,0,-17,-5,16,40,23,-16,-20,-15,11]),(498,![9,26,-15,0,-40,15,12,4,6,22,1,2,-34]),(50035,![1,1,-2,0,-1,0,1,4,3,-2,1,-4,-1]),(22243,![3,-1,2,0,-3,0,-4,2,0,1,-3,1,-1]),(46168,![0,3,2,0,-3,-2,2,-1,0,1,1,2,-4]),(4447,![15,20,-22,0,-10,-16,20,13,-24,40,-6,-7,23]),(926,![11,-7,-7,0,12,-9,18,-21,25,8,-40,-2,-11])]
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
theorem conclusion : AffineWireTree.Solves t90 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N90

namespace W113Vega13.C04.N91
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t91
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t91.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x9d62b5742445b102a72,0x10210101100,[.raw 2 0x3df775f 21 0x137020f331432012b081d021708120810020d2811]⟩,⟨2,0xaabd771e5f929d26312,0x10120101100,[.raw 2 0x3ddf75f 8 0x137020133020b04]⟩,⟨2,0x4579306501ca018649a,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13702072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0xfcd306be046f78833d4,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x500bc00d9787030a3c0,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d0201360206020306]⟩,⟨2,0xdead8b621aa8065db0e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020604]⟩,⟨2,0x4fcc6d05e12bcab2c9e,0x1001010120001,[.raw 2 0x1f777fd 28 0x13502192e0b2b0127052601fa2414213c20321d3c0d03f40302ac15]⟩,⟨2,0x393c46383053bdc721a,0x1001010121001,[.raw 2 0x1f7777d 25 0x1350203040d2b0129072602ac240a213c203c1d3c0d02c511]⟩,⟨2,0x1c6105545c549042ca8,0x1101201010011,[.raw 2 0x177ddf5 21 0xf331432012b081d021708120810020d2811013702]⟩,⟨2,0x165a7e02a0c75220764,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907012f02]⟩,⟨2,0x3193ae85fa20666b3da,0x1101021010011,[.raw 2 0x177ddf5 8 0x133020b04013702]⟩,⟨2,0x25a20cc43df8192f5ca,0x2010010101110,[.raw 2 0x3df7757 6 0x13402013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t91.length) := [(0x463fe807adfc6a1f4bb0,3,20),(0x2e83522e7da6f87457d0,3,29),(0x4c9b5ea8ed8f7b735004,3,33),(0x4c1e6f797a1c380086c,3,41),(0x31e461f5a2ae5f84274,6,39),(0xa42a197d6bf83df760,10,38),(0x74726e5fdc044665f294,11,18),(0x1180a88b41fb7c949880,11,21),(0x4537dd0ea0f56bb27e64,11,28),(0xb40c43b12faaf5cdefe4,11,35),(0x2cf7b1d2e8bbc63767c,11,43),(0xe3442ba6ce6247b8b06,13,44),(0x1228f4d82b4d53521268,13,50),(0x19c3c6faa84a14751ac,15,44),(0x2690b6c449e7951592,16,43),(0xb71ee4ad8208ceb44e4,16,55),(0x14b1e1288c4bebf6304,18,25),(0xdb17c22ac06b15c618,18,29),(0x98b799cc481e3cd8a0,18,35),(0x2945bf6fd427a2f452e,18,43),(0x136bb701d5dfc39454ac,18,53),(0xadf7c6b15c5a9425ee,19,43),(0x30959f099c6ccf355d8,21,31),(0xe684449101ddbf848f2,21,50),(0x750626b92ece6bed9cc,22,31),(0x602167ea5d18e56606,22,46),(0x15013c4e55cf3d12f0c2,22,50),(0x15d212115ec5b588b3ca,22,51),(0x2538a6e19921382f2ce4,25,35),(0xfbc9ba6733c07f47134,25,40),(0x8376bc387fce9ae0218,28,36),(0x7010efabb1243e4f256,28,50),(0xec18b0629c722c86828,29,29),(0x25f8b619868ce46d548,29,32),(0x30e5f822f3d8937d32,29,39),(0x800c32a77c695a35178,29,40),(0x20447cbc9a7cbf19d56,29,43),(0x11dc2f6835bb72af4572,29,44),(0x265375cf393107761cce,29,55),(0xd524e6723b8def8ab54,30,35),(0x26f4134f3b3643f321cc,31,35),(0x15e2265f607c39deba,31,39),(0x486504fc2e7e85c52c,31,42),(0x3c4cd42610785acb49c,31,52),(0x2d6762407396249f884,31,55),(0xfb1593de3043dd42d4,32,43),(0x719e8688caba1db877e,32,44),(0x3df91d918ed8ac60db6,32,47),(0x1a96d3e340b755db744a,32,50),(0x1da2258f3d4f58aa7a04,33,44),(0x475c96078e2bf57a94,34,43),(0xa0ba1fd167378c72b6,35,39),(0x7853d973bed3ba3d3b8,35,43),(0x9ac8fb89191b2053abf0,35,46),(0x156e9b0e8f91807eb6c4,35,50),(0x600b88574ba1466c0592,36,40),(0x6b8317cd3502f1ad2d,38,49),(0x1a363cb986eaa9e8673,38,52),(0x9576999bd190158fb,39,39),(0x46e742f444ae346b05d,39,40),(0x472831287a7580078b,39,43),(0x2c1a8d2991f0320188b,39,54),(0x1332ff7cd98dda6673e,39,55),(0x51fa7f1d774cd6cd7840,40,46),(0x4e806c037df14a28d,41,43),(0x8484b9d47f7495c73,42,43),(0x491d692e3e81ad0457c,43,45),(0x87aa744bbc8eaedfb10,43,47),(0x4260feec8e47b7fec92,44,44),(0x72740c52507719b6e146,45,46),(0x79173e50ac7328d8c40,45,48),(0x286f4241b8164beb327,45,53),(0x4be0874998480e7c1aa,46,52),(0x31389876fcfbe3303144,47,55),(0x602e211aa87034698d97,48,52),(0x1a76dd82e4497137c7d4,49,51),(0x2cc6139c8c5fe3eb522c,49,54),(0x1e84b7814b82f8746ad3,51,52),(0x2ea080522605da8d5539,54,55),(0x57423251a37eb73811b0,55,55)]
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
theorem conclusion : AffineWireTree.Solves t91 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N91

namespace W113Vega13.C04.N93
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t93.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2d20bd3b3fe4f9c8,0x1001010101120,[.raw 2 0x1f7775f 26 0x1935012b01273203190905370536052f0a240a23021f081d0f0f]⟩,⟨2,0xaa872e4cef79e90,0x1001010100120,[.raw 2 0x1f777df 26 0x1935012b012719070a370f360a2f0a230a22061f0e1d28031911]⟩,⟨2,0xb03f2691ecadb30,0x1001010200110,[.raw 2 0x1f77fd7 30 0x1935012b0127190705370f3605350a2f0a230a220220061f041d081c1915]⟩,⟨2,0xa0cf090eadc4038,0x1110010000211,[.raw 2 0x15f7ff5 11 0x12f02012b192801261907]⟩,⟨2,0xb65b7a193c30bc4,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12f020136020904]⟩,⟨2,0xbd0dc428dccbd42,0x1001010121100,[.raw 2 0x1f7775f 19 0x1300205370536052f0a240a23021f081d0f0f]⟩,⟨2,0x1c942f13f38a1614,0x1001010210001,[.raw 2 0x1f77dfd 34 0x13502039036323403902f222b012a122714210a2001b41e02d41c0a130a12079d19]⟩,⟨2,0x3d86ba99f458ffe,0x1000010121100,[.raw 2 0x1ff775f 24 0x137020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x1e94ae577d1a334,0x110101011021,[.raw 2 0x35ddd7d 26 0xa370f360a2f0a230a22061f0e1d280319111935012b01271907]⟩,⟨2,0xa8898235491f9fe,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t93.length) := [(0x343e62a0ebeba62,3,39),(0x119f2f10428c5fe1a,3,46),(0x253586d2fa894b78e,3,47),(0x19fdc534114df1382,3,54),(0xf367116f94d98954,7,49),(0x2d537829c2d252dc,9,13),(0x66aeac3bd6c4bb2e,9,47),(0x3969595965b80492,11,48),(0xa5197f399ad17ec,13,35),(0x400850beaecd400,13,43),(0x449581b7ce9822a4,13,49),(0x1db505126e811a66,13,50),(0x3b3e2ed93cca6c2e,14,53),(0x2351b965510f21a4,14,54),(0x1d14a566d0879f2,16,43),(0x5d5a55e5c30df28,18,46),(0x2f5411a15973aaac,18,53),(0x233dbb0578862c7c,18,55),(0x6299f525d9902e,22,39),(0x5d5a55e5c30df28,22,46),(0x4302a74887e73616,22,53),(0x2e51cc905ff93936,22,55),(0x5fb9196f6a6cba4,23,53),(0x2dff8c0162219b8,24,36),(0x38210859a64d042,24,39),(0x1beb626a1adc9ae,24,43),(0x16f18037d81bb014,24,47),(0x5f150f50254a321c,24,53),(0x79be558ce460dfa2,24,54),(0x18e5bb014ad0d694,26,53),(0x13a957f7e2808024,27,53),(0x29f88de3d801b1e,28,39),(0x1133db0213905724,28,47),(0xf8e9b1be984135c,29,29),(0x408d9bc93ef83b0,29,38),(0x1c1eb8834daad12e,29,45),(0x2747e35f8cfbfc6e,29,50),(0x73ea5b794b4f532,30,39),(0x663eaea7075829e0,30,49),(0x5c3121f08b23b2f4,30,50),(0xf75b5659d5fdad8,31,31),(0x9270fc12a333bd4,31,49),(0x2052b9e4f04c893c,31,54),(0xadd3dc6c886a948a,31,55),(0x88779ac548c673cc,32,55),(0xc58b05e2b8da293c,34,55),(0x5044cb5ec785652,35,38),(0x138c3e2acd497bba,35,39),(0x20fbe9c13785fc1a,35,46),(0x34a59d7e15418dee,35,50),(0x18c6423d0f8698384,35,55),(0xbbea6d5a50a4cf4,36,38),(0x8dbcd1bccb319b48,36,49),(0xa45ad52cc6f9,38,43),(0x5947f6f782f387e,38,47),(0x6005a6c13678173,38,54),(0x2bc62a10dd30cf5,39,40),(0x2d7a32c0febdb7,39,43),(0x2dc2f94fd50f889,39,46),(0x57966b94b8b0e77,39,48),(0x21b9bb2f699b9c2,39,53),(0x1327bb37634359a,39,55),(0x6705f04404fc9207,40,46),(0xc692f01ff231329,40,54),(0x390a7ba7b5f451,43,43),(0x17cd39e90818433,43,44),(0xf96c4d91101a81,43,45),(0x10b93162556f3f3,43,46),(0x551e0a723d1c4f3,43,47),(0x90fa924a4abd06c,43,54),(0x12bae6063d0fb26,43,55),(0x452200d2430f2f21,44,55),(0xb1f077edb6f1086a,47,49),(0x114529e81fb483aae,47,50),(0x359c146ff0a98f94,48,53),(0x7447d14658aa4c6e,49,54),(0xd6a9f7da9d017eb2,50,54),(0x820e4861b7e2ffe9,51,54),(0x3c7e16a55d3c9e4c,53,53),(0xab1abaca710ad6d,55,55)]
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
theorem conclusion : AffineWireTree.Solves t93 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N93

namespace W113Vega13.C04.N94
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t94.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x18f6750c231bde1b0,0x1000200110100,[.raw 2 0x1fff5df 10 0x12d0201370207020306]⟩,⟨2,0x887a3f5cf91faf34,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020137020704]⟩,⟨2,0x18a28b7c6c6bea570,0x1001010200110,[.raw 2 0x1f77fd7 30 0x1935012b012719070f360a350a2f0a230a220420061f041d061c0a031915]⟩,⟨2,0x8aaa4bf46fced3b4,0x1001010201110,[.raw 2 0x1f77f57 30 0x1935012b0127320319090a3705360f35052f0a240a230620021f021d0f13]⟩,⟨2,0x8234e9ee547830c8,0x1110010000211,[.raw 2 0x15f7ff5 11 0x12f02012b192801261907]⟩,⟨2,0x6a18539a4d273464,0x1001010120001,[.raw 2 0x1f777fd 31 0x135027d36322e112b072628214620321f641d14101e0f460d03f40303db19]⟩,⟨2,0x77f4bf8204351314,0x1001010210001,[.raw 2 0x1f77dfd 33 0x1350203903703c234122b012a0227142101aa2001b41e141c0a1301aa12079d17]⟩,⟨2,0x75a0f0a02eecc220,0x2001010110001,[.raw 2 0x3f775fd 17 0x1350219371936192f012b01263203190d]⟩,⟨2,0x4ba63be0c3f07568,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907012f02]⟩,⟨2,0x11b674ca9f61b38,0x2010010101110,[.raw 2 0x3df7757 6 0x13402013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t94.length) := [(0x81c39ed6986de09f0,3,13),(0x365772bc6ee7046d8,3,15),(0x30cb51572f81abe0,3,29),(0x69057555fdbe8340,3,38),(0xf0e7f5bb37e42f20,3,39),(0x3150d293611f5f60,3,41),(0xbedb142e493da344,3,43),(0x2fd1390cf922eeb8,11,29),(0x1c1dcfabae8c9f5c,11,39),(0x42d550783a5a58,11,43),(0x1f4a86f1b3cdc64b8,11,44),(0x1bad167c9908a878,11,50),(0x9ef119cfd8225d38,13,29),(0x596fdb031341db28,13,35),(0xec635ebec44d350,13,39),(0x425d7f0ccf983c80,13,43),(0x32eb04e58127fb80,13,52),(0x426fc107b4b7fff1e,13,53),(0x20f43831bf190e02c,13,54),(0x191ddf4f99ca5b1c0,13,55),(0x25db7b4d0a8cf7bc4,14,47),(0x415da19c1807f6418,14,54),(0x9fee0f6e82184c8,16,38),(0x5e5a84510007ed90,16,48),(0x18482c9eeb048c94,16,50),(0x29bae88a67f151634,16,53),(0x206ba754ca774c5a8,17,47),(0x18c92fdb5bf64bea8,17,54),(0x16746f43cea8df570,20,53),(0x2768e47927ffe62c,20,54),(0xb419d268a76e43c0,22,46),(0xa09ef8a10c80b8b8,22,47),(0x117fee97ee41a5b94,22,54),(0x13803d4c357287842,23,53),(0x1d019646a5a3b83dc,24,54),(0x37acdf4f35b520,25,39),(0xf4d7b6f7f8677ec8,25,46),(0x1b0edd638663f27fc,25,55),(0x1c7a68f92744b2638,28,46),(0x7663ab263c902918,29,29),(0x22d93993af27920,29,35),(0x2f533b3deaafdcc4,29,39),(0x191610ff2d2911a18,29,46),(0x2e116c5ef500ca8,30,38),(0x2d3cea5155ded384,30,39),(0x1e4bf4580922716b0,30,49),(0x16057a3fc66911d00,31,31),(0xac9634ce14e35a8,31,38),(0x1c175f50a0a21380,31,39),(0x19b43dccab72c06c,31,49),(0x27a46fd161acdeba0,31,53),(0xff92788731a791f8,31,55),(0x1a28d44b8cd54e24,34,39),(0x2f5f1fb4fd2babdfc,34,50),(0xc9ed42013d606174,35,38),(0xa2c791f90622758,35,43),(0x5bcaa1b1020668d40,35,47),(0x2de1945f5e74e7858,35,50),(0x6070edb23f525b42,37,38),(0x6c48fe18dde070,38,52),(0x8b26d1762eb6c010,38,54),(0x9a7ebcd57facb342,38,55),(0xfb96fb258b5385c,39,43),(0x3123ab352b2a9bd4,39,46),(0xbda61b56d6ab4f8a,39,53),(0x6bb45c389079da8,43,43),(0x7778c3010f3a684e,43,46),(0x3bb74755724e16d0,43,47),(0x5899bee6a20c7f85,43,53),(0xaaa4c8e4a4624048,43,54),(0x6fe50f686f989b1c,43,55),(0x7e13a99ca2164c762,44,47),(0xa296387b696529f52,44,54),(0x56607a03054dac540,45,47),(0x1ca3e51cda5aad15a,46,46),(0x4dfa843cc1d5f9d62,47,49),(0x133471baabc3b91c6,48,52),(0x5bcb8b05d8caa2a2,49,54),(0x65bfb2b40d43bd9c,50,53),(0x2a1125da6f4599a8,51,51),(0x77eb278b79ed13e2f,51,53),(0x3878cc69f21f821ec,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t94 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N94

namespace W113Vega13.C04.N98
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t98.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x20246,0x1001010112001,[.raw 2 0x1f775fd 6 0x13702013502]⟩,⟨2,0x22f59,0x1001010110021,[.raw 2 0x1f775fd 11 0x1937012b01291907013502]⟩,⟨2,0x18ec7,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13602052f0a240220021f041b02190f0d]⟩,⟨2,0x1c3eb,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12f020136020604]⟩,⟨2,23729,0x1110010000211,[.raw 2 0x15f7ff5 11 0x12f02012b192801261907]⟩,⟨2,0x3858a,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,19065,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x13602052f0a241e230220021f041b02190f0f]⟩,⟨2,6606,0x110110101120,[.raw 2 0x35d775f 10 0x1350222020706013802]⟩,⟨2,0x373a5,0x1001001010021,[.raw 2 0x1f7ddfd 10 0x1380201350222020706]⟩,⟨2,969,0x2010010101110,[.raw 2 0x3df7757 6 0x13402013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t98.length) := [(8200,0,0),(16547,0,1),(16502,0,2),(16566,0,3),(16373,0,4),(16400,0,5),(16344,0,6),(16324,0,7),(16404,0,8),(16352,0,9),(16486,0,10),(16530,0,11),(16368,0,12),(8299,1,1),(16348,1,2),(16580,1,3),(16246,1,4),(16358,1,5),(16313,1,6),(16387,1,7),(16374,1,8),(16501,1,9),(16511,1,10),(16621,1,11),(16419,1,12),(8166,2,2),(16231,2,3),(16424,2,4),(16352,2,5),(16597,2,6),(16558,2,7),(16357,2,8),(16500,2,9),(16315,2,10),(16383,2,11),(16546,2,12),(8814,3,3),(16400,3,4),(16209,3,5),(16237,3,6),(15966,3,7),(16214,3,8),(16262,3,9),(16517,3,10),(17139,3,11),(16568,3,12),(8368,4,4),(16303,4,5),(16781,4,6),(16380,4,7),(16272,4,8),(16299,4,9),(16061,4,10),(16295,4,11),(16668,4,12),(8323,5,5),(16147,5,6),(16565,5,7),(16627,5,8),(16569,5,9),(16705,5,10),(16303,5,11),(16217,5,12),(8545,6,6),(16389,6,7),(16150,6,8),(16132,6,9),(15790,6,10),(16206,6,11),(16733,6,12),(8277,7,7),(16567,7,8),(16440,7,9),(16439,7,10),(16123,7,11),(16272,7,12),(0x27d82,7,14),(0xf43d8,7,21),(0x31c6e,7,37),(13760,7,39),(0x3db972,7,40),(0x80f79,7,45),(0x443f52,7,49),(0x174e11,7,53),(8316,8,8),(16569,8,9),(16708,8,10),(16298,8,11),(16207,8,12),(8256,9,9),(16668,9,10),(16348,9,11),(16196,9,12),(0x58963a,9,35),(8524,10,10),(0x1bcf8,10,11),(16049,10,12),(8457,11,11),(16419,11,12),(54420,11,32),(0x151e64,11,35),(0x2904a,11,49),(8305,12,12),(2843,12,43),(41505,13,28),(38948,13,32),(0xaa114,13,40),(0x1b061,13,45),(0x7bc80,13,49),(0x403a7,13,50),(55567,13,56),(31544,14,43),(0x92613,14,46),(0x73bb1,14,47),(43801,18,54),(0x581e5,23,54),(0xe9931,24,35),(0x84291,24,54),(0x65661,26,54),(47002,28,29),(0x39c9c,28,47),(27549,29,32),(0x16f6de,29,35),(0x341f1,29,45),(0x40fab,29,49),(0x7728c,29,50),(0x5cdd0,29,56),(7589,31,54),(15550,32,37),(13180,32,43),(0x5ace2,32,47),(0x9139e,32,56),(48112,34,35),(0x2a1d83,35,35),(0xa1d2d,35,37),(15655,35,38),(11392,35,41),(0xb25df,35,45),(0x149c8c,35,48),(0x10ca2e,35,55),(0x771b3,36,48),(0x33af7,36,49),(0xf77f4,36,55),(60293,37,43),(1657,39,52),(0xd3237,40,46),(17205,42,54),(30798,43,45),(0x1f82e,43,47),(2773,43,49),(3847,43,52),(74434,43,53),(55539,43,54),(0x1d1c2,43,56),(0x1918c,45,45),(0x6a8fa,45,46),(0x4ea4e,45,48),(0x41c1f,45,49),(0x59da9,45,55),(0xa2548,46,49),(0x49931,47,47),(72406,47,49),(0xa19f5,47,50),(0x22e4a3,47,55),(0x122c09,50,54),(0x3b57d,52,55),(0x6083c,53,55),(0x337cf1,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(69154,![0,4,-4,1,-3,2,2,2,2,-3,-2,-2,0]),(149,![5,7,-2,40,5,-15,7,-17,-15,-11,-9,24,12]),(985,![5,11,-8,21,-22,13,-40,-4,13,13,37,19,-19])]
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
theorem conclusion : AffineWireTree.Solves t98 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N98

namespace W113Vega13.C04.N99
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t99.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1d6872760905ba639c0,0x1001010110021,[.raw 2 0x1f775fd 11 0x1937012b01291907013502]⟩,⟨2,0x2c6fb7eb5996bd7cce4,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0xdd8a9c659ba454b258,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12f020136020604]⟩,⟨2,0x1d87a6e6ee596d33f80,0x2001100111000,[.raw 2 0x3f5f57f 8 0x13602012f020604]⟩,⟨2,0x18107433ab61d0d56d0,0x1001200111000,[.raw 2 0x1f7f57f 23 0x1360205380f2f0f2d05250420101f041d081b08193213]⟩,⟨2,0x987134b1606917ef1c,0x1001010121001,[.raw 2 0x1f7777d 23 0x137020d2b0129072602ac240a213c203c1d3c0d02c511]⟩,⟨2,0x1d8068663ce797705e4,0x110100121100,[.raw 2 0x35df75f 23 0x143814371436142f012b1020081d021c020f2d13013302]⟩,⟨2,0x8a4de1a6ad6c8b5ba8,0x110101002110,[.raw 2 0x35ddfd7 6 0x13502013702]⟩,⟨2,0x667cbd937b771016e4,0x110101001120,[.raw 2 0x35ddf5f 11 0x135021937012b01291907]⟩,⟨2,0x16200792fad5029e50,0x110100101120,[.raw 2 0x35df75f 8 0x135022204013302]⟩,⟨2,0x1799ff99b85c2e54974,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013802]⟩,⟨2,0x5a9fb8a9232c331444,0x1001011020011,[.raw 2 0x1f75ff5 23 0x13302143814371436142f012b1020081d021c020f2d13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t99.length) := [(0xc24c59f4be4032ba98,3,32),(0x27471c417526cabdd80,11,14),(0x140db5f7868a7eb1220,11,32),(0xef63c75050630291e8,13,14),(0x127b5db3b5ddcdfbec8,13,35),(0x5ad8bb19bcf078f3ab0,13,40),(0x25a6c136eddadb6d18,13,43),(0xc117635270da776948c,13,49),(0x7b4492c3f7cf3145ccc,13,50),(0x15f285905271dc650a4,13,53),(0x9772266815d9f0539c,14,43),(0x214a68f789552b5316c,14,47),(0xac954fadc04ac4f4b0,17,54),(0x1669ba8e4a5a732098,18,43),(0x4945cb0499df2bfaac,18,55),(0x8e4561cd014d0a6f6,19,43),(0x1bc08ae6224a2a16128,19,55),(0x1e85de24b218ba8ec84,21,55),(0x2c110b60758ce27ffc0,21,56),(0x171780c83954147fba,22,43),(0x439fe1ee2113f4fe7b8,24,45),(0x29377aac0b6b18919e0,25,25),(0x3e2538c68f89339dbbc,25,40),(0x1174e5358d3187181a0,25,52),(0x3c7006038a9d83e4a28,26,35),(0x97f37cd6d23b97f1b9c,26,54),(0x75efe4e39b1ca5d954,27,45),(0x1a95812be78e8a24e98,28,29),(0x14cf2d7c816d25105a8,28,32),(0x2efc11bb6f1c012da1c,28,47),(0x1c3d7c056009d40e2b8,28,56),(0x1c70b1ff28231d59898,29,32),(0x942970026a703cda150,29,35),(0x4fdfc1837e73fdf93a,29,43),(0xc1ab2e41a168dd110c,29,45),(0x255946ddea62242aa44,29,49),(0x2e138866c20c3227764,29,50),(0x2b18137ecc6c12488d0,29,56),(0x734de255c25eeace6d0,31,36),(0x353a15cde6d5902cac,31,51),(0x345e4d7cc9b72a29d80,31,52),(0x2cc415341dc1efdcd1c,31,53),(0x10e9c2a22f495ef9548,32,32),(0x50a975df603f5f4a92,32,43),(0xb4d2e89690db72cf25c,32,47),(0x1acc0d8f4c1ea652640,32,48),(0x2c861b6c33d3c918190,32,50),(0x4c4be335698a158947c,32,55),(0x1f0637e78fd25a27e38,32,56),(0x15ab1789d45ddd4fd50,33,54),(0x162b1e3d15530118cbc,33,55),(0x2301ba1f70c46f774dc,35,38),(0x7061e8eddd2a0c00c,35,39),(0x37ceb13da10cc11dec,35,41),(0x104806b3aba153e0c1a,35,43),(0x3b5a5223a607e0be70,38,49),(0x75ae8a3d801e193a54,38,54),(0x31fd0bf2414dd8d4a,39,43),(0xb5655d978da9c0b24fa,40,46),(0x56e80cefa94d5d327aa,40,51),(0x3422044ff2b6e20fb,42,43),(0x635c3b6d060a00819c,42,54),(0x422e17a7c11bb2e768,42,56),(0x62a52a12655beb7049,43,45),(0x199126434ddf173613e,43,47),(0x3e6d72816dbce4bb72,43,52),(0x96eb12ec0d843fa628c,44,53),(0x574784b2174e17ac5b0,45,49),(0xa9ec9912d072682eaac,45,54),(0xb39ee40efebfcf39b6,45,55),(0x6d19288832773aa4680,47,50),(0x1170bc7c7fd57bc421c,47,53),(0x2d0c61575c38964ba95c,47,55),(0x1f7cf648e4cfefa61d4e,49,56),(0x2bf332b4c78df19f1f8,50,54),(0x5c778273661d3f4487c,51,52),(0x45fb78784cab6a65b28,52,55),(0x228c9cb0f1a8765977e,53,53),(0x4e64080eb07723c1c1e,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t99 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N99

namespace W113Vega13.C04.N101
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t101.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x330f6,0x1001010111200,[.raw 2 0x1f7757f 10 0x130020137012f012806]⟩,⟨2,68998,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x3e8bc,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12f020136020604]⟩,⟨2,70567,0x110211000110,[.raw 2 0x35f5fd7 12 0x1370207040136012f012806]⟩,⟨2,86531,0x1001200111001,[.raw 2 0x1f7f57d 12 0x136012f0128060137020704]⟩,⟨2,16708,0x1001210111001,[.raw 2 0x1f7757d 10 0x12f012e012806013702]⟩,⟨2,87745,0x1001010110021,[.raw 2 0x1f775fd 8 0x133022204013502]⟩,⟨2,24321,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x13602052f0a241e230220021f041b02190f0f]⟩,⟨2,93709,0x1001011010021,[.raw 2 0x1f75dfd 8 0x133020135022204]⟩,⟨2,86091,0x110100101120,[.raw 2 0x35df75f 8 0x135022204013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t101.length) := [(1897,0,0),(4581,0,1),(6308,0,2),(4582,0,3),(4556,0,4),(4249,0,5),(5082,0,6),(4652,0,7),(4273,0,8),(4557,0,9),(3262,0,10),(4399,0,11),(4475,0,12),(0x35c835,0,54),(1464,1,1),(4787,1,2),(4087,1,3),(5611,1,4),(4690,1,5),(5243,1,6),(4857,1,7),(4732,1,8),(5058,1,9),(4019,1,10),(4930,1,11),(4104,1,12),(1242,2,2),(4799,2,3),(5218,2,4),(4467,2,5),(4066,2,6),(3638,2,7),(4489,2,8),(4529,2,9),(5552,2,10),(5417,2,11),(5111,2,12),(1746,3,3),(5229,3,4),(4376,3,5),(5104,3,6),(0x1452f3,3,7),(4376,3,8),(5223,3,9),(4129,3,10),(4570,3,11),(4514,3,12),(0x4e88b,3,15),(0x679461,3,36),(95787,3,46),(0x3b5ec,3,47),(0x1a688,3,52),(0x1da661,3,55),(2005,4,4),(4194,4,5),(3632,4,6),(3290,4,7),(4165,4,8),(4230,4,9),(4392,4,10),(6363,4,11),(5135,4,12),(0x1b66b8,4,35),(2519,5,5),(4909,5,6),(5660,5,7),(5002,5,8),(4569,5,9),(4937,5,10),(3095,5,11),(4296,5,12),(2280,6,6),(4290,6,7),(4907,6,8),(4085,6,9),(4436,6,10),(4761,6,11),(5013,6,12),(2635,7,7),(5654,7,8),(4039,7,9),(5532,7,10),(4125,7,11),(4333,7,12),(0x32ac41,7,35),(0x560994,7,49),(0x4e1d8,7,53),(2501,8,8),(4549,8,9),(4929,8,10),(3085,8,11),(4278,8,12),(2056,9,9),(4825,9,10),(5296,9,11),(5010,9,12),(0x37e37b,9,35),(2423,10,10),(4375,10,11),(4187,10,12),(2083,11,11),(5044,11,12),(0x2f933,11,35),(77098,11,45),(0xaa61f,11,49),(0x491b9,11,52),(0x937ff,11,55),(2173,12,12),(0x2fa2a,13,35),(0x71125,13,40),(1948,13,43),(0x44700,13,49),(0x18d23,13,50),(0x28313,13,56),(8505,14,36),(4577,14,43),(29654,14,47),(92583,17,54),(5733,18,54),(99287,23,54),(0x1e80b,24,35),(0x18a21,24,54),(0x1051e2,26,35),(0xb65b2,26,54),(0x1f4ed,27,54),(0x23260,28,35),(0xd3678,28,47),(0x22a67,29,35),(0x31a33,29,56),(4975,32,39),(37234,32,46),(0x2142d,32,47),(69570,32,56),(0x247da,33,35),(0x29aec,33,54),(13826,34,38),(9795,34,39),(0x4dada,34,52),(0x21d5ba,34,55),(0xaef30,35,48),(0x8a567,35,50),(15830,37,43),(1887,38,43),(12662,38,46),(972,39,43),(0x8f9ae,40,54),(70546,43,47),(16167,43,51),(4808,43,52),(40449,43,55),(0x21efb,45,51),(0xc6f2c,46,49),(0x17686d,47,47),(0x2addd,47,48),(0x9802d,47,49),(0x3c58f,47,50),(0x56171,48,52),(74732,48,55),(0xbbf7b,50,54),(0x1e0d59,54,56),(0x2c4f7,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(662,![32,-6,-40,-20,6,6,7,-16,6,4,6,21,1]),(329,![2,1,0,0,4,-3,-1,-4,-3,2,0,3,2]),(1214,![17,7,-2,5,40,-35,-9,-36,-35,17,1,31,17]),(21754,![2,-1,-1,-4,1,0,0,0,0,1,0,-1,0]),(30,![13,10,-12,-2,40,-25,1,-10,-25,10,21,-23,1]),(165,![25,19,-6,4,-7,-6,20,-18,-6,-15,-40,-8,20]),(750,![5,11,-12,40,-10,2,-3,-2,2,-12,18,2,-3]),(599,![13,-12,-16,-5,29,-15,-11,-2,-15,40,32,18,-12]),(1089,![15,22,2,-11,30,-30,18,0,-30,8,-27,-40,22]),(159,![36,39,-40,21,-17,-4,-22,-31,-4,-18,10,17,32])]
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
theorem conclusion : AffineWireTree.Solves t101 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N101

namespace W113Vega13.C04.N102
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t102.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2eb2b,0x1000200110100,[.raw 2 0x1fff5df 10 0x12d0201380209020706]⟩,⟨2,0x37d4f,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12f020136020604]⟩,⟨2,0x29240,0x1001010111200,[.raw 2 0x1f7757f 10 0x130020137012f012806]⟩,⟨2,69809,0x110201000110,[.raw 2 0x35fdfd7 10 0x13702012f012e012806]⟩,⟨2,61761,0x110211000110,[.raw 2 0x35f5fd7 12 0x1370207040136012f012806]⟩,⟨2,55201,0x1001210111001,[.raw 2 0x1f7757d 10 0x12f012e012806013702]⟩,⟨2,19145,0x1001010110021,[.raw 2 0x1f775fd 8 0x133022204013502]⟩,⟨2,27075,0x1001010111021,[.raw 2 0x1f7757d 12 0x13801330130022208013702]⟩,⟨2,8061,0x2001100111000,[.raw 2 0x3f5f57f 8 0x13602012f020604]⟩,⟨2,56179,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13602052f0a240220021f041b02190f0d]⟩,⟨2,75080,0x1001011010021,[.raw 2 0x1f75dfd 8 0x133020135022204]⟩,⟨2,39214,0x110100101120,[.raw 2 0x35df75f 8 0x135022204013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t102.length) := [(1715,0,0),(3029,0,1),(3205,0,2),(3128,0,3),(3512,0,4),(3063,0,5),(2900,0,6),(2900,0,7),(3008,0,8),(3323,0,9),(3178,0,10),(3466,0,11),(3288,0,12),(0x1326ec,0,54),(1588,1,1),(3228,1,2),(3049,1,3),(2999,1,4),(3293,1,5),(3283,1,6),(3069,1,7),(3340,1,8),(3116,1,9),(3121,1,10),(3251,1,11),(3231,1,12),(1527,2,2),(3633,2,3),(3293,2,4),(2962,2,5),(3459,2,6),(3431,2,7),(2993,2,8),(3238,2,9),(3273,2,10),(3047,2,11),(3311,2,12),(1082,3,3),(3094,3,4),(3371,3,5),(2950,3,6),(2188,3,7),(3344,3,8),(2671,3,9),(2732,3,10),(3670,3,11),(3466,3,12),(0x7be12,3,55),(1845,4,4),(2895,4,5),(3056,4,6),(2568,4,7),(2882,4,8),(2967,4,9),(3026,4,10),(3576,4,11),(3590,4,12),(0x1e98f2,4,35),(1690,5,5),(3253,5,6),(3819,5,7),(3383,5,8),(3417,5,9),(3395,5,10),(2845,5,11),(2820,5,12),(1837,6,6),(2888,6,7),(3242,6,8),(2417,6,9),(2742,6,10),(2892,6,11),(3594,6,12),(1382,7,7),(3794,7,8),(3057,7,9),(2968,7,10),(3452,7,11),(2948,7,12),(0xbb07a,7,31),(0xf4c88,7,44),(0x444270,7,49),(0x1bd035,7,56),(1694,8,8),(3436,8,9),(3364,8,10),(2808,8,11),(2799,8,12),(1908,9,9),(3487,9,10),(3737,9,11),(2607,9,12),(1627,10,10),(3496,10,11),(2890,10,12),(1629,11,11),(2986,11,12),(0x4b67a,11,49),(0x3be0e,11,52),(0x6713d,11,55),(87923,11,56),(1864,12,12),(0x26958,13,29),(0xb90f4,13,35),(3026,13,43),(0x2d8dc,13,48),(0x187b4,13,49),(0x1cf35,14,45),(0x35ed0,15,35),(0x36b1c,17,35),(0x295e0,18,35),(0x3c44d,19,35),(0x533c1,20,35),(0x78e3c,24,35),(11918,25,40),(0xf094e,26,35),(0x22f0c,27,35),(47393,27,56),(0x7f160,28,47),(27863,29,29),(84075,29,50),(0x18b3d,29,56),(0x38a79,31,55),(0x1cea6,31,56),(12258,32,37),(50578,32,46),(0x22f6e,32,47),(84116,32,54),(0x6f22a,32,56),(0x859de,33,35),(0x3d5ae,33,47),(0xa1040,33,54),(0x23556,34,37),(87324,34,38),(47750,34,39),(0x1ca5d3,34,56),(0x63179,35,49),(0x1a81bb,36,56),(12009,37,43),(0x42bbf,37,45),(260,39,43),(3549,39,45),(13401,39,55),(0x1134cc,40,46),(1085,42,45),(30802,43,47),(5710,43,52),(24336,43,54),(63198,43,55),(23009,43,56),(0x446e8,44,46),(12925,44,47),(79343,45,47),(0x4d8da,45,49),(0x152880,45,54),(0x1890f7,46,48),(0x8306d,46,49),(0x1b613e,47,47),(0xa7b03,47,48),(0x25051,47,49),(0x179848,47,54),(0x19043f,48,54),(0x1a451c,48,55),(0xc1dc7,50,54),(91958,51,51),(0x12d841,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(972,![4,2,10,12,25,-23,28,-23,-23,-40,-22,-9,39]),(23788,![3,-1,0,1,4,-3,-4,-3,-3,3,1,4,0]),(50,![31,-7,3,6,37,-28,-38,-25,-28,31,14,40,0]),(680,![5,6,-15,40,11,-13,11,33,-13,13,13,-19,-4])]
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
theorem conclusion : AffineWireTree.Solves t102 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N102

namespace W113Vega13.C04.N106
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t106.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1252858f,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,0x4da4169,0x2010010000111,[.raw 2 0x3df7fd5 12 0x1370201350132012e022308]⟩,⟨2,0xda84096,0x1010010000112,[.raw 2 0x1df7fd7 8 0x137020128020b04]⟩,⟨2,0x29b073a,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0xbd2f435,0x1001010110021,[.raw 2 0x1f775fd 8 0x133022204013502]⟩,⟨2,0x29d07e,0x110101001120,[.raw 2 0x35ddf5f 8 0x135020133022204]⟩,⟨2,0x82df684,0x110110101120,[.raw 2 0x35d775f 12 0x1360135012e022208013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t106.length) := [(0x78a73,0,0),(0xf17b1,0,1),(0xf1900,0,2),(0xf17c3,0,3),(0xf1582,0,4),(0xf15ad,0,5),(0xf14a6,0,6),(0xf16d0,0,7),(0xf17b2,0,8),(0xf1639,0,9),(0xf1759,0,10),(0xf184a,0,11),(0xf1720,0,12),(0x78b46,1,1),(0xf1617,1,2),(0xf1660,1,3),(0xf175b,1,4),(0xf16ce,1,5),(0xf1701,1,6),(0xf1667,1,7),(0xf169f,1,8),(0xf16dc,1,9),(0xf16b4,1,10),(0xf1645,1,11),(0xf1623,1,12),(0x78a90,2,2),(0xf16cd,2,3),(0xf1782,2,4),(0xf173f,2,5),(0xf1844,2,6),(0xf16f0,2,7),(0xf1606,2,8),(0xf1699,2,9),(0xf16a7,2,10),(0xf1524,2,11),(0xf157e,2,12),(0x78e01,3,3),(0xf13c3,3,4),(0xf168e,3,5),(0xf16ff,3,6),(0xf196f,3,7),(0xf190a,3,8),(0xf158d,3,9),(0xf1966,3,10),(0x141947d6d,3,11),(0xf145d,3,12),(0x960a4da,3,16),(0x13ad0efe,3,29),(0xb39d1233,3,36),(0x37789dfe,3,37),(0x2d85913c,3,47),(0x292fd704,3,50),(0x6c47270d,3,56),(0x78a18,4,4),(0xf18e4,4,5),(0xf17d0,4,6),(0xf17a0,4,7),(0xf1789,4,8),(0xf164d,4,9),(0xf1607,4,10),(0xf14d0,4,11),(0xf15d4,4,12),(0x78a59,5,5),(0xf14a8,5,6),(0xf14f6,5,7),(0xf1633,5,8),(0xf178d,5,9),(0xf168b,5,10),(0xf1966,5,11),(0xf18eb,5,12),(0xb6a8484c,5,46),(0x789f6,6,6),(0xf1539,6,7),(0xf174d,6,8),(0xf176f,6,9),(0xf16f6,6,10),(0xf19e5,6,11),(0xf189b,6,12),(0x78b43,7,7),(0xf1712,7,8),(0xf16c3,7,9),(0xf17af,7,10),(0xf18de,7,11),(0xf1766,7,12),(0xe71a251e,7,35),(0x4e78786b,7,45),(0x78aac,8,8),(0xf16ce,8,9),(0xf16e9,8,10),(0xf16d0,8,11),(0xf174d,8,12),(0x78b76,9,9),(0xf1648,9,10),(0xf1611,9,11),(0xf16c5,9,12),(0x1b90aec,9,39),(0x78bd4,10,10),(0xf16b7,10,11),(0xf1611,10,12),(0x789ba,11,11),(0xf14ac,11,12),(0xb35c64,11,18),(0x78ae9,12,12),(0x19a3374,13,34),(0xfab81a7,13,40),(0x2336162e,15,34),(0x2604e54,18,29),(0x55723e,18,43),(0x18719060,18,46),(0x1d775f54,18,54),(0x7823b4e,18,57),(0x77c95be,21,46),(0x344690d,23,46),(0x63d7498,24,35),(0x1308fc1e,24,46),(0x53f8d99,24,53),(0x1832559,25,34),(0x71dd939,25,46),(0x1d714768,26,46),(0x8c30003,27,46),(0x14321ee,28,43),(0x1b249f05,28,46),(0x14b36aa7,28,54),(0x25d8eb5d,29,34),(0x1f2a0f2,29,35),(0x32244,29,39),(0x1a18d40b,29,40),(0x41531a2,29,44),(0x1c11ac47,29,55),(0x623378e,29,56),(0x39028d3,31,35),(0x155f87fc,32,34),(0x5842996,32,46),(0x88e28e66,34,35),(0xfed30a,34,41),(0x27dd910,34,43),(0x3e4a483,34,49),(0x26d91b21,34,52),(0x598d403c,34,54),(0x1462af40,34,55),(0x8aa2e353,35,40),(0x41a59e25,35,46),(0x36cafefe,35,50),(0x2e51884b,35,55),(0x4f95127c,35,57),(0x2f4468f,36,43),(0x7c99753,36,54),(0x1493b9,37,43),(0x11bd8c4,39,40),(0x328099,39,43),(0xed90f6,39,48),(0x8fd6f14,39,54),(0x29faa5b,40,46),(0x1c5d455e,40,52),(0x15b30b8f,40,55),(0xd43792,43,45),(0x837b0d,43,53),(0x3f80739,43,55),(0xd3caa9,43,56),(0x2862d4ec,44,57),(0x1e2e1b81,45,46),(0x4cd1b13,45,57),(0x382d55b6,47,56),(0x3d6209bb,48,52),(0x42bcdfc6,48,53),(0x8f1efd8a,48,55),(0x342adbd,51,55),(0xc834f218,54,55),(0x39bb872,55,57),(0x3e37174e,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x418d85,![4,-3,4,40,-23,-3,-4,19,21,-9,22,6,-17]),(0x851db3b,![1,-1,0,0,4,-1,-1,-1,2,-4,1,-2,-2]),(0x507b6,![15,-5,-14,-4,-35,35,35,28,14,-10,4,-40,-33]),(0x163d1f,![19,2,-15,-11,28,5,22,-10,-40,3,-21,-21,11])]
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
theorem conclusion : AffineWireTree.Solves t106 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N106

namespace W113Vega13.C04.N107
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t107.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x237b6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,25188,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d0201360209020306]⟩,⟨2,0x27c89,0x1010010000112,[.raw 2 0x1df7fd7 8 0x137020128020b04]⟩,⟨2,31889,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x18ced,0x2010010000111,[.raw 2 0x3df7fd5 12 0x1370201350132012e022308]⟩,⟨2,65306,0x1001010110021,[.raw 2 0x1f775fd 8 0x133022204013502]⟩,⟨2,51890,0x1001010111200,[.raw 2 0x1f7757f 31 0x1300201fa397d3601962f7d2d062b012a3c203c1f0a1d3c1201c80b03a917]⟩,⟨2,4106,0x101101111200,[.raw 2 0x375d57f 13 0x12b19280126320b1909013702]⟩,⟨2,53690,0x110101001120,[.raw 2 0x35ddf5f 8 0x135020133022204]⟩,⟨2,0x20977,0x1000200111100,[.raw 2 0x1fff55f 12 0x12c0201390136012e020b08]⟩,⟨2,0x1f302,0x1001001010021,[.raw 2 0x1f7ddfd 12 0x1380201360135012e022208]⟩,⟨2,96790,0x110110101120,[.raw 2 0x35d775f 12 0x1360135012e022208013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t107.length) := [(1980,0,0),(2632,0,1),(2539,0,2),(0x589bb,0,3),(3898,0,4),(3643,0,5),(3801,0,6),(3568,0,7),(3760,0,8),(4085,0,9),(3722,0,10),(3891,0,11),(3911,0,12),(1291,1,1),(3335,1,2),(4064,1,3),(3208,1,4),(4161,1,5),(4101,1,6),(4300,1,7),(4138,1,8),(4019,1,9),(4168,1,10),(4055,1,11),(3947,1,12),(2009,2,2),(3893,2,3),(3167,2,4),(3939,2,5),(3848,2,6),(4027,2,7),(3910,2,8),(3744,2,9),(3935,2,10),(3816,2,11),(3760,2,12),(8202,3,3),(3617,3,4),(3388,3,5),(3333,3,6),(0x216800,3,7),(3388,3,8),(3368,3,9),(3367,3,10),(3368,3,11),(3375,3,12),(0x103a97,3,28),(0x80aea,3,31),(0x6d76d,3,34),(0x266dc6,3,36),(0x1f22e0,3,47),(0xade23,3,54),(0x2766a,3,55),(1642,4,4),(3681,4,5),(3835,4,6),(3878,4,7),(3780,4,8),(3789,4,9),(3758,4,10),(3765,4,11),(3425,4,12),(0xe97ec,4,55),(1652,5,5),(3269,5,6),(3155,5,7),(3258,5,8),(3549,5,9),(3307,5,10),(3334,5,11),(3541,5,12),(1660,6,6),(3195,6,7),(3297,6,8),(3517,6,9),(3337,6,10),(3356,6,11),(3380,6,12),(1405,7,7),(3128,7,8),(3499,7,9),(3064,7,10),(3343,7,11),(3713,7,12),(71027,7,35),(0x194f1e,7,57),(1637,8,8),(3483,8,9),(3328,8,10),(3359,8,11),(3498,8,12),(1388,9,9),(3221,9,10),(3370,9,11),(3406,9,12),(1528,10,10),(3359,10,11),(3671,10,12),(1672,11,11),(3376,11,12),(0xa693c,11,18),(0x7b3ee,11,24),(0x4722e6,11,35),(0x242925,11,47),(1569,12,12),(0x41c45,13,40),(15704,13,48),(33747,13,50),(0x2c14c,13,56),(0x518f7,16,48),(16088,18,43),(83367,18,54),(0x26cc0,24,35),(14532,24,39),(0x5df98,27,35),(87794,28,34),(0xde983,28,46),(91505,28,57),(0x31487,29,35),(0xbbb10,31,34),(45819,31,39),(54106,32,46),(29751,32,57),(0x35e0d,34,34),(0x12dc47,34,35),(0x388d41,34,36),(0xcfcbd,34,37),(0xde370,34,47),(0x1e20db,34,53),(0xbe22e,34,55),(0x36d75c,34,57),(0x726822,35,35),(0x21dfb,35,37),(94438,35,43),(0x66d558,35,46),(0x2282b0,35,48),(0x22e56d,35,50),(0x115d68,36,48),(20485,37,43),(0x45310,37,54),(462,38,43),(968,39,43),(16219,39,54),(0x60e4a,40,46),(0x9cf41,40,53),(739,43,45),(0x187c7,43,46),(39449,43,55),(27017,44,47),(7262,44,55),(0x1ad74f,46,46),(0x14bb4c,46,48),(0x1fe778,46,50),(47938,47,47),(0xb2bf4,47,48),(0x6d314,48,52),(0x17ce10,48,55),(9397,48,56),(0x657b8,48,57),(0x79ada,54,55),(0x18a586,54,57),(0x1a569,55,55),(6739,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1572,![22,3,-10,0,34,-2,-1,-10,-5,-40,-17,-3,15]),(157,![20,2,-17,0,40,-19,-20,-4,-23,34,35,-8,-17]),(44845,![3,-2,-2,0,-1,2,1,4,1,-2,2,0,-2]),(1150,![28,-18,-18,0,-7,18,10,40,15,-19,20,0,-25])]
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
theorem conclusion : AffineWireTree.Solves t107 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N107

namespace W113Vega13.C04.N108
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t108.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,86470,0x2010010000111,[.raw 2 0x3df7fd5 12 0x1370201350132012e022308]⟩,⟨2,0x35cd1,0x1010010000112,[.raw 2 0x1df7fd7 8 0x137020128020b04]⟩,⟨2,54735,0x1010010000211,[.raw 2 0x1df7ff5 13 0x13702012b19280126320b1909]⟩,⟨2,0x1e7d2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,0x44ced,0x110120101100,[.raw 2 0x35df75f 6 0x13802013302]⟩,⟨2,28826,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013602]⟩,⟨2,0x1d63d,0x110101001120,[.raw 2 0x35ddf5f 8 0x135020133022204]⟩,⟨2,11612,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x12d0209040136020304]⟩,⟨2,34793,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013802]⟩,⟨2,36095,0x1001010110021,[.raw 2 0x1f775fd 8 0x133022204013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t108.length) := [(17174,0,0),(33077,0,1),(33077,0,2),(34084,0,3),(34335,0,4),(34017,0,5),(34110,0,6),(34161,0,7),(34103,0,8),(34196,0,9),(34175,0,10),(34081,0,11),(34030,0,12),(17091,1,1),(34288,1,2),(34166,1,3),(33082,1,4),(34234,1,5),(34049,1,6),(34080,1,7),(34084,1,8),(34073,1,9),(33990,1,10),(34116,1,11),(34225,1,12),(17202,2,2),(34117,2,3),(33138,2,4),(34207,2,5),(34017,2,6),(34014,2,7),(34065,2,8),(33979,2,9),(33934,2,10),(34038,2,11),(34112,2,12),(16880,3,3),(34048,3,4),(33787,3,5),(33778,3,6),(33759,3,7),(33779,3,8),(33785,3,9),(33772,3,10),(33818,3,11),(33792,3,12),(0x59f04,3,13),(0x6f41d,3,16),(0x23f35,3,29),(0x998af,3,31),(0x14705d,3,47),(0x9fb47,3,51),(0x9e556,3,52),(0x1ae9f1,3,53),(17266,4,4),(34008,4,5),(34187,4,6),(34130,4,7),(34112,4,8),(33919,4,9),(34166,4,10),(33868,4,11),(33907,4,12),(0xe2bcb,4,55),(16831,5,5),(33779,5,6),(33779,5,7),(33777,5,8),(33901,5,9),(33856,5,10),(33782,5,11),(33691,5,12),(16933,6,6),(33807,6,7),(33787,6,8),(33778,6,9),(33861,6,10),(33745,6,11),(33756,6,12),(16879,7,7),(33781,7,8),(33699,7,9),(33792,7,10),(33808,7,11),(33794,7,12),(0x87832,7,53),(86168,7,55),(16897,8,8),(33813,8,9),(33832,8,10),(33804,8,11),(33756,8,12),(16840,9,9),(33625,9,10),(34023,9,11),(34032,9,12),(16903,10,10),(33790,10,11),(33841,10,12),(0x1e609,10,43),(0x121a16,10,56),(16980,11,11),(33891,11,12),(0x28dc84,11,44),(16893,12,12),(21136,12,43),(8768,13,24),(575,13,48),(0x2e1ee,13,49),(0x2430a,14,46),(0x6e67b,17,46),(98709,21,46),(0x285a8,23,46),(39339,24,29),(2668,24,39),(0x1bad9,24,46),(0x63558,24,55),(82988,25,40),(48879,25,46),(0x1a929,26,46),(74545,26,55),(47996,28,31),(0x44cc2,28,46),(0x18c29,29,29),(0x29c25,29,31),(0x4f392,29,40),(7624,29,43),(0x368ae,29,48),(70274,29,49),(9631,29,51),(0x449b5,29,53),(0x3fed0,29,55),(7413,31,39),(0x1c6dd,31,44),(4733,31,53),(0x34cf5,31,55),(0x569ee,32,46),(0x6cc5a,34,50),(0x3d325b,34,56),(0x7aab6,35,40),(70610,35,43),(0x10d856,35,50),(0x4236d0,35,51),(0x9b34d,36,40),(0x40412,36,44),(3471,39,43),(13370,39,48),(76679,39,54),(11504,39,56),(0x283df,40,46),(0x16d4e2,40,52),(55220,43,44),(29250,43,45),(34422,43,52),(4403,43,55),(0x9a060,45,51),(0xa7fb9,46,48),(0x23a6d,48,52),(0x92236,48,53),(0xf7cdc,48,55),(0x18ccc4,50,53),(0xeaf07,50,56),(0x3ceca,51,52),(0x22df64,53,56),(0x173f32,54,55),(0x578d3,55,55),(0x45eda,55,56),(0xa47f5,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(792,![0,11,1,4,-40,2,-15,-6,-2,30,-17,35,26]),(62160,![1,1,-2,-1,-4,2,3,2,2,0,-1,-3,-2]),(501,![14,-6,-7,-4,1,19,-1,-12,2,-40,-22,9,20]),(17294,![1,-1,-1,1,-1,-3,0,1,4,-1,2,1,1])]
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
theorem conclusion : AffineWireTree.Solves t108 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N108

namespace W113Vega13.C04.N110
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t110.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x74b8ee81dea49fadc120,0x1210010000111,[.raw 2 0x1df7fd5 6 0x12f02013702]⟩,⟨2,0x32c39e507939817ada1e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013702]⟩,⟨2,0x793108f98552ac0e2c44,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x8679c333e5f4d484b2b8,0x1000010200110,[.raw 2 0x1ff7fd7 27 0x13802012a0329012703261e210a1f01881c1e1a0a160a1202d415]⟩,⟨2,0x252a85d6e08ed121d1d4,0x1000010100120,[.raw 2 0x1ff77df 29 0x13802322e032728210a1f561d141c141a0a160a12140d029803028917]⟩,⟨2,0x32b062d20991b358c6ac,0x1000010101120,[.raw 2 0x1ff775f 26 0x1380203040329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x3310055cdb673cecbcc8,0x110101001120,[.raw 2 0x35ddf5f 8 0x135020133022204]⟩,⟨2,0x1e0798b3e9535f0109e2,0x111011000211,[.raw 2 0x3575ff5 10 0x1370136013106012c02]⟩,⟨2,0x59fa03a249c135c473ce,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201370136013106]⟩,⟨2,0x14a7f62f0661430a9c86,0x111101011021,[.raw 2 0x355dd7d 29 0x322e032728210a1f561d141c141a0a160a12140d029803028917013802]⟩,⟨2,0x1b5b14630b999bcc696e,0x1001120111000,[.raw 2 0x1f5f57f 6 0x12e02013602]⟩,⟨2,0x1f09e12e205357ef59ae,0x1001011010021,[.raw 2 0x1f75dfd 8 0x133020135022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t110.length) := [(0x50e158541064aa0a1bf0,3,17),(0x2ceb26a9cae4d3d194128,3,18),(0x13e44edbe9392998e3fec,3,31),(0x7a802001c20432a70d0e,4,45),(0x523c34f4a44f5346b84ee,7,52),(0x18e7e99212b7aba714390,10,31),(0x176f2257ec632c1c09d6,10,40),(0x35a5f0dc70ea9d0ddf56c,10,54),(0x477c231fd24988ed3154,12,54),(0x11ea6aae8a80e9b7e42ca,13,40),(0x91581a92f282bb24c80,13,43),(0x17300d2474c7b39ca3b4c,13,44),(0x76881d052b58fd5b3fcc,13,49),(0xfd97279a8ff70615c536,13,51),(0x2318043cec3d024cc3de,13,54),(0x2abe988671df274b5b88,14,14),(0x28db0654827863dacac0,14,47),(0x75f4b1c134c1bcbde2ec,14,50),(0x12495baf20e751dcd4b2e,15,44),(0x47cea1be6d5a1ec2d1a,15,45),(0x1cf95ec36d37097606746,18,56),(0xc9032eedfc2a2ecb0fa,19,56),(0x488206de7664e132c154,22,49),(0x1572e1f0c9795a35c5bca,22,56),(0x6d3a8ff0550a091ed3a0,23,46),(0x7ac0f7d5f15268670ca4,24,29),(0x78082a7ad8f77b7e4e8,24,38),(0x5fc054068c1e9cb73d8,24,46),(0xe6666210d9b74bc7d0c0,24,52),(0x96aa793f6dc7f2696c6c,24,53),(0xac9062f9bdaf03456a1e,25,56),(0xa3297d0693c0f602f710,26,47),(0x1d5c35e93f941e40ec2a,27,49),(0x3f65fc35a64e4dbc60d8,28,28),(0xc6aa6eefa66c4b736d0,29,29),(0x1834e1d92e462cb4b54c,29,45),(0xb9d7ec978ac9bb61f4a6,29,54),(0x231dbcbf53ea3fcc6cf0,30,49),(0x186aeeb1fecf19dd828b4,31,36),(0x829760220de55a4d59e2,31,46),(0x48426879dd45083ab8ac,31,52),(0x1d480626482db012b9cc,31,53),(0x5db57eee15af8082a242,32,46),(0x1cc9fc99a3d5ce0e654,33,46),(0xa285b71a823aeb129966,33,47),(0x330362c91dcd27a3fd4e,34,38),(0x176f2257ec632c1c09d6,34,49),(0xe4b02f1b13a6aa27ed10,36,36),(0xe9b1fbad21183c4409ca,36,51),(0x45fcd067a79780864446,37,40),(0x4412474be45490711dfaf,37,54),(0x3b9baab8c597ac7ee4d,38,40),(0xff11e08beabe2f65af,38,43),(0x23a5dc79a659d0ba929,38,49),(0x422c8016c60412bfb62,38,55),(0x4af9fb3d0d43787a6ac,39,49),(0x1f8ac9593746ce3690b83,40,46),(0x41126c40cf74b42183,43,43),(0xec9c8b41d7c20f0cb6b,43,46),(0x1141a37f5fc4b386f103,43,47),(0x23e9afbed89174e5bcd,43,48),(0xdfe395f8bd46f5f4609,43,50),(0x3a16e87720674ede2b47,43,53),(0x2dddb10112c9700ec86a,43,56),(0x3c4f737524c0827b90a9,44,48),(0x16f4fa7da00a8bbc2b12b,44,51),(0x1e528c5146a0eca75eb09,45,46),(0x1ab33a1ff06bdde1cb708,45,56),(0x582b4c4daa43e8fd2b39e,46,49),(0x12af40544bbb30d9711b7,46,51),(0xc20488b199fd4403dbfd,47,47),(0x138f68acb9dda4eb29a3d,47,48),(0x14d1e1376035e93a7d209,47,51),(0x19293edf638dd159843a6,48,52),(0xf8b16f3557ac6400440e,48,53),(0x3befc820f93639ca2227a,49,54),(0x23be118fe924c47698aa,50,50),(0x1a18a1831da2ddb0a2a7b,50,55),(0x8b198ac469614fa3f60c,51,51),(0x260cfb613b787bcb9bd09,52,54)]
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
theorem conclusion : AffineWireTree.Solves t110 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N110

namespace W113Vega13.C04.N114
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t114.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x579c135246e4f1cd35568,0x10120101100,[.raw 2 0x3ddf75f 8 0x13b020133020b04]⟩,⟨2,0x43aab021b48e579c1508,0x10110101200,[.raw 2 0x3dd777f 25 0x13b020f320530012b0a2302210220021a0412040e040d1915]⟩,⟨2,0x57aa489fbed3c3f2b058,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,0x2de78fccc33a43bfe7a96,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d0201360209020306]⟩,⟨2,0x17227ef7eb53f4f9b0cec,0x110210101100,[.raw 2 0x35f775f 12 0x13b020b04013a0135013306]⟩,⟨2,0x154241ad08b5cf35efe62,0x1110020000111,[.raw 2 0x15fffd5 10 0x12f02013b0137013306]⟩,⟨2,0x19736f69de77de1ad1da8,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x3d67ce937c84b2b269de4,0x1210010000111,[.raw 2 0x1df7fd5 6 0x12f02013702]⟩,⟨2,0x6e59597d1a008c7c1830,0x1010010200111,[.raw 2 0x1df7fd5 28 0x323b323a323919347d2f012b012932230a211e190a16019617013702]⟩,⟨2,0x162d30044a098fd4adac8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013702]⟩,⟨2,0x1d222995b87d51366689e,0x1010010201110,[.raw 2 0x1df7f57 10 0x13402013a0137013606]⟩,⟨2,0x2c94bf7b192fd1ad3fb74,0x1001010110201,[.raw 2 0x1f775fd 10 0x13a0136013006013502]⟩,⟨2,0xb064625e871f71c8f6f2,0x1101201010011,[.raw 2 0x177ddf5 21 0xf331432012b081d021708120810020d2811013b02]⟩,⟨2,0x53596af2b429e30808ce,0x110102001110,[.raw 2 0x35dff57 12 0x13502013b01330132022308]⟩,⟨2,0x207e22420df42cf936a6c,0x110201001110,[.raw 2 0x35fdf57 10 0x13502013a0136012e06]⟩,⟨2,0xb53618650855d8ae7ca8,0x110102101100,[.raw 2 0x35df75f 8 0x139020b04013302]⟩,⟨2,0x1004b57e463cfb6da9180,0x1101021010011,[.raw 2 0x177ddf5 8 0x133020b04013b02]⟩,⟨2,0x62f785a172c396eefbc6,0x1001010111200,[.raw 2 0x1f7757f 10 0x13002013a0136013506]⟩,⟨2,0x34b54f461cfe49da2c2e,0x10112001110,[.raw 2 0x3dd7f57 12 0x13b01350133060132022304]⟩,⟨2,0x1b9b3ec88092fb90e19c6,0x102101111000,[.raw 2 0x37dd57f 6 0x13702013102]⟩,⟨2,0x15e1bea1b265a9a2cc86,0x101101211000,[.raw 2 0x375dd7f 28 0x13702323b323a323919347d2f012b012932230a211e190a16019617]⟩,⟨2,0x674d036e7a289b8dfdd8,0x1101001010211,[.raw 2 0x177ddf5 25 0xf320530012b0a2302210220021a0412040e040d1915013b02]⟩,⟨2,0x8d1f892560701883a1fa,0x110100201110,[.raw 2 0x35dff57 14 0x135022204013b01330132022308]⟩,⟨2,0x45700aadeffef25cfd6,0x1101200110001,[.raw 2 0x177f5fd 12 0x132022204013b0135013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t114.length) := [(0x29f59e62e4088fb658360,3,20),(0xd1855e973191ff25f368,3,22),(0x2acd9c34805aaa451520,3,39),(0x6b66aec16fdb672553a6,3,42),(0x8ff55fff092e4974ed81c,11,18),(0x223b9e43bbdf761fd7440,13,13),(0x81d1d828b108dc0ca512,13,43),(0xff0879c5d06cbbb80d7fc,13,48),(0x520fc992ae5079340b13e,13,51),(0x103d8d7b2b681903d4d0,14,39),(0x13b24669ed74d77ffad6e,14,47),(0x28479ad3cac3e96a2d6a2,14,49),(0x62c8cb7d45e32bfc9415e,15,44),(0x21992baa16fc4d4eb225c,15,48),(0x3882e9e8735153f9f859e,16,50),(0x100482cf8080dd21b35ce8,18,55),(0x3e159eb5a88678f260f8,20,59),(0x8ddafbd16b57a0d236562,21,51),(0x10a6c70e634cad79bb4118,22,46),(0x165994f6a89b318101be8,22,47),(0x4dcc9be06971442c0a6e0,24,34),(0x24614ae4c5103198d3c08,24,35),(0x718e4dd55f9054c2f21f0,24,44),(0x16df9af66342b19733f42,24,48),(0x5c857b108048eafe7c9fa,24,58),(0x36a762af8f02df50b1c4,25,25),(0x63eaf33d070c7e33c12c,25,35),(0x23f38f899265a2bfeb796,25,50),(0x6c649f51fb6d157022f14,25,58),(0x4518a6562375d55c9d858,26,34),(0x37883f69a72863f5e6c08,26,35),(0x5c1ae66ab020eb50bfcd2,26,47),(0x28ab6de55771504e61920,27,35),(0x65b3083e5cd4438818c3e,27,59),(0x3343c988a16b7117c8c8,28,43),(0x35603ccbd01eb499f8284,28,46),(0x36f509c0b3900afc4b6a4,29,32),(0xc18b907cf07c91a3499a,29,43),(0x839dd3ea632b4089a34c,29,54),(0xc103d23b92e68a9abb64a,29,56),(0xbb21345c5e144eecce11a,29,59),(0x19449b7eb99113f62f9a0,31,47),(0xf0d7c0e63248976733a74,31,52),(0x20c0b6258afa9c2403f36,31,57),(0x2bf96d891dacce04020ea,31,58),(0x214cf83b29d8f6675b2c,32,43),(0x5ebe1dd0c0bff5326ee5c,32,46),(0x1c31b156ef18b1cacf4c,33,44),(0xa57a468b05eea8894791a,33,47),(0x29fd11ddd73803af8600a,35,43),(0x4f09324c93e88550795,38,43),(0xe05ded99eed59df80dd6,38,59),(0x24ddeec1bccb741a277f,39,43),(0x159e6bf16bdc761c8125e,39,54),(0x41bf773fd72c11aa5696,39,55),(0x828c6b06e3e53bab1186,39,59),(0x15c328c7fbcc6956b5bf2,43,44),(0x109005b0873f1ad23d455,43,45),(0xe6fb8dd3d23edb10a285,43,52),(0xc1768bd617bd3b004fec,43,55),(0x26120be57682713be4a7e,44,44),(0x81431c43a1384878d0af7,45,51),(0x1eb3940e08f6a145ccc298,46,57),(0x4338560f4f65d5a171315,48,48),(0xbcb84e2d7e5f1bb8f971b,49,49),(0x12428ed16386ad8ca555e,50,52),(0xb17ad963f1ad94c3146fc,51,58),(0x1212d2fbe87a38c98027b9,59,59)]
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
theorem conclusion : AffineWireTree.Solves t114 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N114

namespace W113Vega13.C04.N115
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t115.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2c7c2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,0x2512c,0x1210010000111,[.raw 2 0x1df7fd5 6 0x12f02013702]⟩,⟨2,0x206c5,0x2110010000111,[.raw 2 0x35f7fd5 10 0x12f02013b0139012e06]⟩,⟨2,18243,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,63921,0x1001010110201,[.raw 2 0x1f775fd 10 0x13a0136013006013502]⟩,⟨2,6059,0x110101001120,[.raw 2 0x35ddf5f 8 0x135020133022204]⟩,⟨2,66992,0x110201001110,[.raw 2 0x35fdf57 10 0x13502013a0136012e06]⟩,⟨2,85348,0x1010010201110,[.raw 2 0x1df7f57 10 0x13402013a0137013606]⟩,⟨2,28159,0x1001010111200,[.raw 2 0x1f7757f 10 0x13002013a0136013506]⟩,⟨2,30987,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13b0139012e06013602]⟩,⟨2,0x18751,0x110100101120,[.raw 2 0x35df75f 8 0x135022204013302]⟩,⟨2,0x2087f,0x2101001010011,[.raw 2 0x377ddf5 10 0x13b020139012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t115.length) := [(1044,0,0),(1107,0,1),(920,0,2),(1487,0,3),(2264,0,4),(2019,0,5),(2113,0,6),(1219,0,7),(2011,0,8),(1888,0,9),(1361,0,10),(1759,0,11),(1494,0,12),(0xa954e,0,46),(945,1,1),(2111,1,2),(2000,1,3),(1327,1,4),(1648,1,5),(1710,1,6),(1896,1,7),(1724,1,8),(2025,1,9),(2074,1,10),(1976,1,11),(1937,1,12),(973,2,2),(2048,2,3),(560,2,4),(2028,2,5),(2020,2,6),(2311,2,7),(2011,2,8),(1640,2,9),(1985,2,10),(1787,2,11),(1989,2,12),(583,3,3),(1882,3,4),(1843,3,5),(1933,3,6),(954,3,7),(1765,3,8),(1555,3,9),(1375,3,10),(1315,3,11),(1030,3,12),(62836,3,30),(0x3d857,3,32),(0xba35d,3,34),(0x24f48,3,35),(0xbec2f,3,37),(41097,3,38),(17155,3,45),(0x2ca303,3,52),(0x23a7f,3,54),(0x74d9c,3,57),(779,4,4),(2386,4,5),(2250,4,6),(2030,4,7),(2270,4,8),(784,4,9),(891,4,10),(2003,4,11),(2257,4,12),(0x253a4,4,46),(630,5,5),(1166,5,6),(1673,5,7),(1316,5,8),(1816,5,9),(1863,5,10),(1841,5,11),(1907,5,12),(529,6,6),(2044,6,7),(1313,6,8),(1615,6,9),(2149,6,10),(1755,6,11),(2001,6,12),(195,7,7),(1532,7,8),(2456,7,9),(1262,7,10),(1624,7,11),(723,7,12),(0x107a6f,7,47),(0xc923f,7,49),(0x1d353f,7,57),(0x116a81,7,58),(660,8,8),(1789,8,9),(1590,8,10),(2000,8,11),(1908,8,12),(1321,9,9),(2921,9,10),(543,9,11),(979,9,12),(0x633ed,9,35),(645,10,10),(1804,10,11),(1171,10,12),(29403,10,43),(443,11,11),(1283,11,12),(8971,11,43),(0x44c93,11,51),(503,12,12),(7661,12,43),(24855,13,31),(0x1a85d,13,46),(23047,18,46),(0x1902f,21,46),(67415,23,46),(0x188f1,24,29),(0x1ad80,25,46),(0x22dfa,29,31),(0x68cfd,29,35),(0x1ba04,29,47),(0x50441,32,34),(0x2d61c,34,34),(0x200e5,34,47),(0x502db,34,48),(0x2c19d6,34,52),(0x81646,34,54),(0xc00ca,34,57),(0x21ac0,35,40),(31217,35,43),(12727,35,49),(0x2a8452,35,50),(0x19e37,35,56),(0x8b63f,36,48),(0x1f704,36,56),(23294,37,43),(0x741e6,37,54),(1544,38,43),(2160,39,43),(47425,39,54),(0x43fb1,40,55),(22205,43,45),(33794,43,52),(27530,43,57),(35338,43,59),(0x6df3a,45,46),(22541,45,48),(0x2808c,45,55),(0x140fc3,46,48),(0xe8153,46,49),(0x4213c,46,50),(0x1188bf,46,57),(0x759a4,46,58),(0xad708,47,49),(0xbe73a,47,51),(0x7df5c,48,52),(55288,48,53),(0xd63dc,52,54),(0x4bd86,55,55),(0x683f3,55,58),(60512,55,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(12710,![1,2,-2,0,-4,2,2,1,1,0,-3,1,0]),(439,![5,16,-15,0,-40,17,18,7,10,4,-28,7,4]),(932,![16,2,-3,3,28,-5,-5,-14,-3,-37,-40,26,24]),(0x4a1e1,![1,0,-1,-2,1,0,2,1,-4,2,-1,-2,2]),(768,![27,17,-19,-2,-30,4,4,5,2,40,-11,-2,-6]),(694,![1,-2,11,0,21,-12,-2,-31,-17,21,-37,40,12]),(87489,![1,-2,0,1,0,2,-2,0,1,0,3,4,-3]),(635,![26,-5,-9,28,3,-15,-24,38,-11,-6,9,20,40])]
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
theorem conclusion : AffineWireTree.Solves t115 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N115

namespace W113Vega13.C04.N117
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t117.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x58cb5,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x1e039,0x1210010000111,[.raw 2 0x1df7fd5 6 0x12f02013702]⟩,⟨2,20175,0x201101111000,[.raw 2 0x3f5d57f 6 0x13702012f02]⟩,⟨2,0x4eb85,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,1624,0x111011000211,[.raw 2 0x3575ff5 8 0x136020904012c02]⟩,⟨2,78186,0x110100101120,[.raw 2 0x35df75f 8 0x135022204013302]⟩,⟨2,90940,0x2010010101110,[.raw 2 0x3df7757 6 0x13402013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t117.length) := [(2380,0,0),(3343,0,1),(2015,0,2),(2856,0,3),(2899,0,4),(2874,0,5),(3602,0,6),(1022,0,7),(1648,0,8),(2599,0,9),(1078,0,10),(2453,0,11),(3191,0,12),(1064,1,1),(2358,1,2),(2207,1,3),(3358,1,4),(2521,1,5),(2541,1,6),(2633,1,7),(2295,1,8),(2412,1,9),(2409,1,10),(2020,1,11),(2542,1,12),(1669,2,2),(2412,2,3),(2162,2,4),(1776,2,5),(1768,2,6),(4615,2,7),(2185,2,8),(2496,2,9),(3593,2,10),(2080,2,11),(2990,2,12),(602,3,3),(1909,3,4),(3295,3,5),(3144,3,6),(2919,3,7),(2870,3,8),(2873,3,9),(2788,3,10),(1487,3,11),(2710,3,12),(0x202f3,3,29),(0x5ebeef,3,34),(0x10a85b,3,55),(0x168253,3,58),(663,4,4),(3053,4,5),(3439,4,6),(2679,4,7),(3639,4,8),(3050,4,9),(3441,4,10),(1426,4,11),(1240,4,12),(1409,5,5),(2579,5,6),(2079,5,7),(3238,5,8),(2785,5,9),(2908,5,10),(3465,5,11),(2152,5,12),(1707,6,6),(1917,6,7),(1994,6,8),(2733,6,9),(1878,6,10),(2355,6,11),(3198,6,12),(1461,7,7),(893,7,8),(2038,7,9),(1218,7,10),(3515,7,11),(4719,7,12),(0x2aa38d,7,36),(0x84fd9,7,47),(2138,8,8),(2687,8,9),(2894,8,10),(4513,8,11),(905,8,12),(1210,9,9),(2195,9,10),(2890,9,11),(2772,9,12),(800,10,10),(4317,10,11),(2501,10,12),(0x9ed09,10,46),(1018,11,11),(1294,11,12),(2482,12,12),(0x1fff8,12,43),(12597,16,43),(0xc0ac4,22,46),(3738,24,39),(90350,24,47),(0x47fe7,25,46),(18039,25,50),(0x48762,29,31),(0xd4423,29,34),(0x4ccc6,29,40),(30146,29,43),(0xc75f3,29,46),(67541,29,56),(0x4e3a0,29,57),(0x25a8f,29,58),(20134,31,39),(88812,31,47),(0x1e4cce,34,34),(69427,34,38),(32128,34,39),(0x976fa,34,44),(95704,34,49),(54001,34,52),(0x48167,34,56),(0x208be0,34,57),(0x12bc51,34,58),(20515,35,43),(0xd6290,35,50),(0x1638aa,36,40),(0x45b21,36,49),(0x86811,36,50),(0x5f61c,36,54),(0x13bb6e,36,56),(0x216542,36,59),(54656,37,43),(28284,39,40),(2904,39,43),(51349,39,56),(5224,39,59),(0x16b43e,40,47),(0x113d89,40,52),(34861,43,45),(87677,43,47),(24495,43,52),(0xd7ef1,44,46),(0x23d06,45,46),(0x25680,45,51),(0x26af3,45,59),(0x5df5e,46,47),(0x17fb20,46,51),(0x4eeef,46,52),(0x1e1150,46,57),(0x1e1703,46,59),(0x163fbb,47,49),(92394,47,57),(0xdfae3,47,59),(0x1e6d85,49,58),(0x2f520,50,52),(0x13c455,50,58),(0x2e4669,52,54),(0x10eaf2,52,59),(0x97dad,53,54),(0x18d88,53,55),(0x1df623,53,59),(0x20378b,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(378,![15,-4,-12,-23,-39,12,11,34,21,9,28,-40,-12]),(285,![40,10,-20,8,13,6,8,1,-15,-16,-17,-19,13]),(517,![8,7,-16,40,0,-5,-11,12,21,-8,18,15,-14]),(1470,![18,6,-6,-5,13,-15,29,0,-40,7,-21,-36,30]),(2507,![3,-5,-2,-15,-40,12,11,18,3,20,3,0,11]),(33903,![4,0,-2,-4,1,-1,-2,2,3,-3,1,-1,2]),(259,![2,12,-30,9,11,-25,6,18,0,28,40,-6,-17]),(1001,![8,-17,-13,0,-17,3,3,28,10,2,40,-6,-11]),(1219,![40,-8,-11,3,-16,11,11,0,-11,3,-15,-3,24]),(101,![13,2,-5,-36,28,-6,-6,4,-6,-19,5,-40,3]),(18816,![2,0,-4,1,3,1,1,-4,3,1,0,1,-4]),(1073,![24,-2,-39,6,26,13,13,-40,29,8,3,7,-38])]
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
theorem conclusion : AffineWireTree.Solves t117 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N117

namespace W113Vega13.C04.N118
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t118.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x34790,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x2010c,0x1210010000111,[.raw 2 0x1df7fd5 6 0x12f02013702]⟩,⟨2,0x27012,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02013b0136013006]⟩,⟨2,0x20154,0x1110010200110,[.raw 2 0x15f7fd7 16 0x13b013a012f012e012d02230c012802]⟩,⟨2,71669,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c02013b0136012e06]⟩,⟨2,27109,0x111011000211,[.raw 2 0x3575ff5 10 0x13b0136013006012c02]⟩,⟨2,62730,0x110201000110,[.raw 2 0x35fdfd7 14 0x13b013a012d06012f012e012806]⟩,⟨2,57529,0x110101000210,[.raw 2 0x35ddff7 14 0x13b013a012d060130012f012806]⟩,⟨2,22789,0x1001010111201,[.raw 2 0x1f7757d 14 0x130012f012806013b013a012d06]⟩,⟨2,31869,0x110100121100,[.raw 2 0x35df75f 12 0x13a0138012d022208013302]⟩,⟨2,47137,0x2010010101110,[.raw 2 0x3df7757 6 0x13402013202]⟩,⟨2,41726,0x110100101120,[.raw 2 0x35df75f 8 0x135022204013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t118.length) := [(9846,0,0),(21265,0,1),(22084,0,2),(20397,0,3),(21086,0,4),(19857,0,5),(19667,0,6),(20051,0,7),(20577,0,8),(20807,0,9),(20690,0,10),(20996,0,11),(20048,0,12),(0x44df8,0,46),(0x1dc383,0,47),(0x2269c,0,52),(10062,1,1),(20829,1,2),(19908,1,3),(21601,1,4),(20008,1,5),(19770,1,6),(20916,1,7),(20862,1,8),(20600,1,9),(21091,1,10),(20009,1,11),(19491,1,12),(9705,2,2),(20679,2,3),(20120,2,4),(21211,2,5),(21485,2,6),(20669,2,7),(20053,2,8),(19967,2,9),(19832,2,10),(20018,2,11),(21284,2,12),(10131,3,3),(20523,3,4),(20592,3,5),(20458,3,6),(21330,3,7),(21200,3,8),(20956,3,9),(21365,3,10),(20241,3,11),(20039,3,12),(0x5b0b6,3,35),(0x32a12,3,45),(10138,4,4),(21045,4,5),(21283,4,6),(21589,4,7),(20465,4,8),(19219,4,9),(20730,4,10),(19184,4,11),(20406,4,12),(0xa749a,4,46),(10092,5,5),(19952,5,6),(20300,5,7),(20960,5,8),(21456,5,9),(21002,5,10),(21411,5,11),(20395,5,12),(9806,6,6),(20290,6,7),(21154,6,8),(21704,6,9),(21240,6,10),(21505,6,11),(20063,6,12),(9764,7,7),(20270,7,8),(20760,7,9),(20141,7,10),(21921,7,11),(21239,7,12),(0x3e87bb,7,52),(0x38408,7,57),(10140,8,8),(20460,8,9),(20139,8,10),(21119,8,11),(21473,8,12),(10345,9,9),(20209,9,10),(20603,9,11),(21531,9,12),(9988,10,10),(21184,10,11),(21614,10,12),(0xa34cb,10,34),(9731,11,11),(20424,11,12),(9853,12,12),(0x1ac2f,12,43),(0x4af82,13,36),(11039,13,43),(0x50581,15,58),(0x61c5a,20,58),(0x60844,24,58),(0x7742d,24,59),(39808,29,29),(0x234fe,29,36),(6057,29,57),(0xcfeda,29,58),(28228,31,57),(35378,31,58),(0x5072f4,34,34),(0x46b6ce,34,45),(0xff783,34,46),(0xc001e,34,49),(0xa0be0,34,53),(0x450b3d,34,56),(0x417593,34,58),(0x37e7b1,34,59),(0x76483,35,35),(0x1db32,35,43),(0x10d4e9,36,45),(44599,36,46),(0x9cf58,36,49),(0x7f667,36,56),(4954,37,43),(402,38,43),(2184,39,43),(0x263024,40,46),(710,40,52),(0x4b666,40,59),(77850,43,45),(85785,43,47),(8883,43,50),(1919,43,57),(60644,43,58),(65031,43,59),(0x9fb27,44,44),(0x1e2ad,44,45),(0xa858e,44,46),(0x559f0,44,47),(0xc54f9,44,58),(0x19052d,45,46),(0x7c2f2,45,56),(0x247e00,46,49),(0x18d653,46,54),(0x13b241,47,48),(0x6b9a7,47,49),(0x7d3c1,47,51),(0x16e302,47,54),(0x1e6d0,47,57),(0x5ce17,47,58),(0xb50b5,48,52),(93079,48,59),(0x3c2bb,49,59),(0x281e1,50,57),(0x40ed4,51,51),(0x6d5a7,52,54),(0x2e8b1,53,58),(0x12ecf7,54,57),(0x2086c3,54,59),(0x1278b4,56,58),(0xfae5c,56,59),(0x8ea56,57,58),(0x22f30,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(859,![8,11,-15,4,40,-8,-7,9,-2,-28,8,-11,-11]),(600,![7,-23,2,-24,-20,5,1,40,22,4,29,-38,-30]),(484,![25,18,-35,10,-31,28,40,13,-13,-27,-17,-22,25])]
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
theorem conclusion : AffineWireTree.Solves t118 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N118

namespace W113Vega13.C04.N121
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t121.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x6f9dfa967a0b22431cc9ba8,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x457d2e18115a92a6297e870,0x1210010000111,[.raw 2 0x1df7fd5 6 0x12f02013702]⟩,⟨2,0x64c4c4833ff890699f67744,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013702]⟩,⟨2,0x430f9fb24690be767dbcf60,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c02013b01380133022308]⟩,⟨2,0x5671ba00003229cc0b34778,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,0x1d0a2a076a9c72d247ff820,0x1110010200110,[.raw 2 0x15f7fd7 21 0x13b013901350134012f012d012504230311012802]⟩,⟨2,0x2f26ad72d34f66d6d5aa284,0x1010010201110,[.raw 2 0x1df7f57 12 0x13402013b01320128022308]⟩,⟨2,0x1cf0a60b6d6d5e25606928,0x100101111200,[.raw 2 0x37dd57f 10 0x1370136012c06013102]⟩,⟨2,0x11838652b9654fe3df1a0c8,0x110101001120,[.raw 2 0x35ddf5f 17 0x13502053a05391422021d06190218140d]⟩,⟨2,0xd934f1efc339bc2f6f7f60,0x110210000110,[.raw 2 0x35f7fd7 8 0x13b020128020c04]⟩,⟨2,0x30879fcc2787826eca865e0,0x110100121100,[.raw 2 0x35df75f 12 0x13b0138012c022308013302]⟩,⟨2,0x410158551cbf1e762a6b988,0x210110001110,[.raw 2 0x3dd7f57 10 0x13b0203040132022304]⟩,⟨2,0xeefe2c85277cbbd3180790,0x1001010110021,[.raw 2 0x1f775fd 17 0x53a05391422021d06190218140d013502]⟩,⟨2,0x4f08bb6fbdfa6c9d5b9e98,0x111011000211,[.raw 2 0x3575ff5 8 0x136020904012c02]⟩,⟨2,0x1d8cf03ca57c7048a8c9734,0x101101210001,[.raw 2 0x375ddfd 12 0x13b01320128022308013402]⟩,⟨2,0x428127368abc405f9148c1c,0x1001011020011,[.raw 2 0x1f75ff5 12 0x13302013b0138012c022308]⟩,⟨2,0x78741e070024be79787008,0x1000010120110,[.raw 2 0x1ff77d7 12 0x13b0133012c022308013802]⟩,⟨2,0x18d4e5f0a132325fe72252c,0x110100101120,[.raw 2 0x35df75f 8 0x135022204013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t121.length) := [(0x830b0e2fc8277fb0c6da6bc,12,43),(0x40c909a1a74949e1005008e,13,58),(0xa37421c34fade09f9aa52c,14,39),(0x62befffd970d27462945812,15,58),(0x1ee78eac02121f55bc790208,17,35),(0xb91a250296f238b47b34a70,18,45),(0x151f52004de7a26e396816e4,18,50),(0xe6af41cf2bb5ddb3d7c663c,18,55),(0x2a95b5d44f9a9fd774c0420,19,35),(0x50c8f88def553b93b2e9550,20,35),(0x1757f9987d6f370d151c5060,20,59),(0x964988af015b13f1e50217a,21,58),(0x12370d1b7c8f162067ff1e6c,21,59),(0x170f7c185d6832835b6c8cfc,22,35),(0x1fcc9976c6f59cce27fef06,22,58),(0x358f907527641cd62a31524,23,46),(0x8f3b4f7747b1f350b1963e0,25,25),(0x840db6ec64a61b0874e95fc,25,46),(0x23a0e3daf76b7fe98513f158,26,58),(0xac2cd05dd0f2cf52d0801a2,27,58),(0x8ca21c19352c6dc172f6d8,28,28),(0x6565ff291596ce6d5dd6edc,28,35),(0xa3b5d70116b38c983323380,28,40),(0x17d51e270b2393e2d3fd1ee8,29,35),(0xca357322247ef2d209d7f1c,29,40),(0x1132c9a614b57cbfd1e680bc,29,48),(0x389bb82d07048697ec661c8,29,51),(0xb4ea42ebc9ccf5c21b6a558,29,54),(0x616887275e6c5c235102db4,29,56),(0x104984bccc229425ce9c8a58,29,59),(0xb525cc22519c408dba4ca0,31,45),(0x1487668f306f71d2e7a0e1c,31,46),(0xd55547cece0057d83f01d86,31,58),(0x61f9857fd04241332c6c2f0,32,34),(0x67c60480f6497a6ea8831ec,32,45),(0xcaf5b83444f576d8b97939c,32,56),(0xf2cfa336dcdc6a77965950,32,58),(0xfc3c1dc58d0f3f5d3deafdc,32,59),(0x946a016c9bf2e9dd38e5f9c,33,35),(0x1b2abd04f82a15a9f16b7bc,33,59),(0x1d9d6c73865b40428a83db8,34,38),(0xc0d31840a3f43842c3c120,35,42),(0x9caae87a316c7bfbb9dbaa,35,43),(0x21dfd86567b6226aced06ba6,37,40),(0x1a286316764604f4b6ddd92,37,43),(0xf7815bc8784ccd0f86a0,38,43),(0xbbd38d91f66d18dcc2a788,38,46),(0xc77e499900ddec74bf32aa,38,48),(0x36c63af5dbb388156a0eaf5,38,58),(0x106ae93552e7359d2ec07d6,38,59),(0x1e1d588a0f4b218ad3bbb00,39,40),(0x75048eed6d49f869faeb8,39,43),(0x2a350243462f280c2570972,39,48),(0x129309f7014bc2c19857322,39,50),(0x27e1d0142008d65d13670d6,39,54),(0x8f6219a7656d5771d91036,39,55),(0x19b72b0ab0cde89effbb6,39,57),(0x1c20e212f7334565fa6b9746,40,46),(0x16e4e7caa8821c70471285f2,40,52),(0x197d3e20de0d8041fd0a587,41,58),(0xe99aacc3666c67b3ef26e8,41,59),(0x499e3a4ffad9d289270748,43,44),(0x1b439e772dd36b621783f0e,43,45),(0x5adbb31432e3f33488ce3a,43,47),(0x199f4d8e007277bd85d4d5c,43,53),(0x152d73ea1c4ecab005b641e,43,55),(0x16cadcceeeb7d04ccfa823a,43,57),(0x10afbba02e565395a9598e30,44,45),(0x3902d1f2f178cab59a79980e,45,48),(0x23411d184f659a6767b67a9e,45,54),(0x134b17c2cfd2eb3a74b40e4,45,57),(0x16df6ed533431d8d87bcda58,48,52),(0x9128188acc6e693ad3108d8,50,57),(0xc46668feaae6df9c6deb966,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t121 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N121

namespace W113Vega13.C04.N122
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t122.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xf0cf483,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,0xad75c7b,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0xed55098,0x1210010000111,[.raw 2 0x1df7fd5 6 0x12f02013702]⟩,⟨2,0x7d99798,0x1001010110021,[.raw 2 0x1f775fd 17 0x53a05391422021d06190218140d013502]⟩,⟨2,0x14d4a5f,0x111011000211,[.raw 2 0x3575ff5 8 0x136020904012c02]⟩,⟨2,0x15b5950,0x1001011010021,[.raw 2 0x1f75dfd 8 0x133020135022204]⟩,⟨2,0x31f0ae5,0x2010010101110,[.raw 2 0x3df7757 6 0x13402013202]⟩,⟨2,0x53fe23d,0x110100101120,[.raw 2 0x35df75f 8 0x135022204013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t122.length) := [(0x86cd5,0,0),(0x10dca3,0,1),(0x10dd5d,0,2),(0x10dc49,0,3),(0x10db4f,0,4),(0x10d9a6,0,5),(0x10dae9,0,6),(0x10da11,0,7),(0x10dba8,0,8),(0x10db48,0,9),(0x10db23,0,10),(0x10db10,0,11),(0x10daf5,0,12),(0x86c3d,1,1),(0x10d7f2,1,2),(0x10dc8c,1,3),(0x10db72,1,4),(0x10da6d,1,5),(0x10db36,1,6),(0x10ddd6,1,7),(0x10dfe7,1,8),(0x10dd2d,1,9),(0x10dbe4,1,10),(0x10dd3f,1,11),(0x10db62,1,12),(0x86b77,2,2),(0x10da0a,2,3),(0x10d977,2,4),(0x10dc98,2,5),(0x10dedd,2,6),(0x10e07c,2,7),(0x10dc60,2,8),(0x10de44,2,9),(0x10d97e,2,10),(0x10dba7,2,11),(0x10de6d,2,12),(0x86e96,3,3),(0x10d9f7,3,4),(0x10dfe4,3,5),(0x10da3f,3,6),(0x10da3a,3,7),(0x10db7c,3,8),(0x10da9a,3,9),(0x10e14c,3,10),(0x10d791,3,11),(0x10d6c7,3,12),(0xc3cd5bc,3,45),(0x86c7f,4,4),(0x10dadc,4,5),(0x10dd98,4,6),(0x10e039,4,7),(0x10da47,4,8),(0x10dd95,4,9),(0x10db92,4,10),(0x10dbcd,4,11),(0x10dd0f,4,12),(0x86edd,5,5),(0x10da08,5,6),(0x10d820,5,7),(0x10df0a,5,8),(0x10d906,5,9),(0x10df8a,5,10),(0x10db77,5,11),(0x10d618,5,12),(0x86cb5,6,6),(0x10d8a2,6,7),(0x10da28,6,8),(0x10d96e,6,9),(0x10da8a,6,10),(0x10da15,6,11),(0x10dc07,6,12),(0x86a75,7,7),(0x10d9e1,7,8),(0x10d6fc,7,9),(0x10d6c8,7,10),(0x10dd99,7,11),(0x10db79,7,12),(0x9bff1143,7,34),(0xa3995f37,7,45),(0xfbf786a,7,58),(0x165feeb1,7,59),(0x86a21,8,8),(0x10db2c,8,9),(0x10df98,8,10),(0x10d83d,8,11),(0x10d953,8,12),(0x86c9e,9,9),(0x10d901,9,10),(0x10dbda,9,11),(0x10db3a,9,12),(0x87196,10,10),(0x10d96b,10,11),(0x10d2c0,10,12),(0x86c4d,11,11),(0x10df9b,11,12),(0x8709a,12,12),(0xe35159c,13,58),(0x198d8,24,39),(0x3df13fa0,24,52),(0xd8b0269,24,53),(0x80aa6c1,25,35),(0x5e539fc,25,46),(0x88c2199,25,57),(0x1a5ad5b6,28,46),(0x2c517ef,29,31),(0x3852c5,29,34),(0x1ffbb556,29,35),(0x8d4c2fc,29,40),(0xfa8f42,29,43),(0x1e01710e,29,46),(0x281acbe1,29,54),(0x1e3b83c1,29,55),(0x5dc5211,29,57),(0xd6a1576,32,34),(0xa82e3c,32,45),(0x248e6d07,34,36),(0x11038be3,34,52),(0x5ff15efa,34,53),(0x17fd3463,34,54),(0x97304f4d,34,55),(0x162705f6,34,57),(0x34b42c3,35,37),(0x5803c5,35,41),(0x687f5be6,35,45),(0x1121018,35,46),(0x1a4a8cc5,35,58),(0x487558dc,36,58),(0x31e70ca7,36,59),(0x6f2c0f2,37,43),(0x32a80ab,37,48),(0x2ff81c0d,37,54),(0x180b5e2,39,40),(0x22cb125,39,48),(0x4c299f6,39,54),(0x221b227,39,58),(0x503fa3f,40,46),(0x4f471b8f,40,52),(0x17b34e6,40,53),(0x313d8736,40,57),(0x16a5ef1,43,45),(0x1bca7fc,43,47),(0xe80b6e,43,53),(0xc0c2b3,43,57),(0x12b03e1,43,58),(0x5d37d9c8,45,46),(0x2ce8eae,45,52),(0x40251ade,45,57),(0x9301029,45,58),(0x1f728c56,46,49),(0x3bccbcb8,46,54),(0x25e79569,46,57),(0x221438a4,46,59),(0x2382679d,49,57),(0x1b189d4,50,54),(0x28b20112,50,55),(0x13022d26,51,58),(0xfae8677,52,57),(0x3c091f69,52,58),(0x9471f642,54,58),(0x15206cc9,55,58),(0x5be3bc8c,57,58),(0x324c3ce5,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(29192,![4,-4,0,-8,40,1,-20,-11,2,-30,12,-8,-10]),(0xac507,![1,-8,12,-25,16,-14,30,-10,-19,-9,-40,-25,32]),(0x210529,![21,-13,-23,-31,-1,10,-11,40,-4,6,14,-10,18]),(0xc7fca,![3,38,20,-23,-10,1,-23,0,-40,-6,-2,20,-2]),(0x2bc7f,![10,11,-7,-10,8,-40,-8,2,22,10,-9,16,0]),(0x494ce,![22,-1,-32,-6,-32,15,40,31,-11,10,-17,16,22]),(82415,![6,-11,-17,12,2,-8,18,-15,40,-2,-3,15,-21]),(0x1ef644,![7,-2,8,-14,40,2,-12,-27,-4,-31,-9,-25,2]),(0x1cdaf8,![7,-8,-11,8,3,34,15,-4,-40,5,3,0,2]),(0x1166fe,![5,-11,-16,31,0,13,11,-21,31,-3,35,-19,-40]),(0x3d0a4,![5,-13,4,21,24,-15,-40,-14,32,-12,19,40,-27]),(0x1212fe,![15,-23,-40,5,-13,15,3,36,26,26,20,-3,-3])]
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
theorem conclusion : AffineWireTree.Solves t122 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N122

namespace W113Vega13.C04.N124
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t124.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2354e,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x2d70e,0x1210010000111,[.raw 2 0x1df7fd5 6 0x12f02013702]⟩,⟨2,0x2f70e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,72388,0x1001010110021,[.raw 2 0x1f775fd 8 0x133022204013502]⟩,⟨2,68638,0x1110010200110,[.raw 2 0x15f7fd7 10 0x13a0134012f06012802]⟩,⟨2,57986,0x1010010201110,[.raw 2 0x1df7f57 15 0x13402013a0136013201280222020b]⟩,⟨2,79077,0x110101001120,[.raw 2 0x35ddf5f 8 0x135020133022204]⟩,⟨2,23022,0x111011000211,[.raw 2 0x3575ff5 8 0x136020904012c02]⟩,⟨2,28312,0x101101210001,[.raw 2 0x375ddfd 15 0x13a0136013201280222020b013402]⟩,⟨2,0x23806,0x1001001010021,[.raw 2 0x1f7ddfd 12 0x13b0201360135012e022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t124.length) := [(9172,0,0),(18670,0,1),(18967,0,2),(18856,0,3),(18438,0,4),(18522,0,5),(18720,0,6),(18557,0,7),(19043,0,8),(18809,0,9),(18649,0,10),(18770,0,11),(18511,0,12),(9334,1,1),(18723,1,2),(18694,1,3),(18686,1,4),(18654,1,5),(18718,1,6),(18693,1,7),(18723,1,8),(18651,1,9),(18675,1,10),(18684,1,11),(18737,1,12),(9212,2,2),(18569,2,3),(18875,2,4),(18856,2,5),(18693,2,6),(18812,2,7),(18423,2,8),(18672,2,9),(18764,2,10),(18703,2,11),(18766,2,12),(9304,3,3),(18844,3,4),(18787,3,5),(18710,3,6),(18779,3,7),(18544,3,8),(18575,3,9),(18745,3,10),(18588,3,11),(18815,3,12),(4542,3,39),(0x17884d,3,49),(0x26d884,3,53),(0x9bb5f,3,54),(8939,4,4),(18654,4,5),(18664,4,6),(18611,4,7),(18857,4,8),(19303,4,9),(18353,4,10),(19400,4,11),(18635,4,12),(9314,5,5),(18740,5,6),(18632,5,7),(18860,5,8),(18661,5,9),(18660,5,10),(18612,5,11),(18692,5,12),(9296,6,6),(18705,6,7),(18607,6,8),(18757,6,9),(18662,6,10),(18732,6,11),(18697,6,12),(9317,7,7),(18821,7,8),(18748,7,9),(18662,7,10),(18735,7,11),(18646,7,12),(0x45140,7,37),(0x5dbd0,7,47),(0x291dea,7,49),(0x1e8f2d,7,52),(0x19efee,7,59),(9182,8,8),(18718,8,9),(18712,8,10),(18709,8,11),(18811,8,12),(8965,9,9),(18940,9,10),(17961,9,11),(18872,9,12),(9248,10,10),(19015,10,11),(18738,10,12),(0xc5039,10,34),(34062,10,43),(8948,11,11),(18763,11,12),(9256,12,12),(10973,12,43),(0x2c9b7,12,46),(0x2a5f4,13,40),(53424,18,46),(44674,18,57),(0x2d1f2,22,46),(0x3125f,22,57),(0x25639,23,46),(0x279b8,24,52),(0x720db,28,46),(14824,28,57),(0x2e011,29,35),(0x2074d,29,56),(0x18cf9,31,47),(76882,31,52),(342,32,46),(0x2d6e26,34,35),(70319,34,37),(54298,34,38),(0x6001c,34,52),(0x2053da,34,53),(0x1691ba,34,54),(0xcecee,35,45),(0xa31a7,35,46),(0x667d9,35,49),(0x16f845,35,59),(0xb6d09,36,48),(95852,36,49),(0x5b01e,36,54),(0xe4801,36,57),(0x2e884,37,40),(70018,37,43),(0x1d95f,37,48),(0x10a8e1,37,54),(657,39,40),(490,39,48),(16360,39,49),(32565,39,54),(0x1a6d7,40,58),(29730,40,59),(32272,43,45),(56835,43,47),(13260,43,52),(44320,43,53),(32937,43,59),(0xde324,44,57),(0x131316,45,46),(20092,45,48),(0x651d7,45,57),(0x2b9f3,45,59),(50364,46,47),(0x29de2,47,57),(0x8373a,48,52),(0x78dcf,48,59),(0xa63d9,49,52),(17243,49,53),(0x4f449,49,54),(0xae58b,49,57),(0x40bca,51,59),(0x91d08,54,56),(0x22358,54,59),(53960,56,58),(0xc59b6,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(517,![9,4,-10,-6,40,3,1,4,-6,-25,23,-31,-8]),(8948,![4,2,-4,0,-4,2,3,4,2,-3,-3,-1,0]),(36822,![1,0,1,2,2,-1,0,-2,-2,-4,-4,1,3]),(64579,![0,0,2,-2,-1,-2,-2,4,-1,-1,1,-1,4]),(1271,![13,-5,-1,-10,21,-4,6,4,-3,-40,3,-32,21]),(69549,![2,1,-3,0,-4,0,2,4,4,0,2,-2,-1]),(1287,![39,5,-32,-17,2,19,-8,15,-40,9,-1,21,14])]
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
theorem conclusion : AffineWireTree.Solves t124 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N124

namespace W113Vega13.C04.N125
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t125.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x28dc2,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x27db6,0x1210010000111,[.raw 2 0x1df7fd5 6 0x12f02013702]⟩,⟨2,14764,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013a02]⟩,⟨2,70445,0x1010010201110,[.raw 2 0x1df7f57 15 0x13402013a0136013201280222020b]⟩,⟨2,0x2db96,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,84358,0x1110010200110,[.raw 2 0x15f7fd7 10 0x13a0134012f06012802]⟩,⟨2,0x20e29,0x110120101100,[.raw 2 0x35df75f 6 0x13b02013302]⟩,⟨2,95405,0x110101001120,[.raw 2 0x35ddf5f 8 0x135020133022204]⟩,⟨2,9748,0x1001010110021,[.raw 2 0x1f775fd 8 0x133022204013502]⟩,⟨2,17540,0x201101110000,[.raw 2 0x3f5d5ff 8 0x13a02012f020304]⟩,⟨2,5779,0x100101111200,[.raw 2 0x37dd57f 10 0x1370136012c06013102]⟩,⟨2,49364,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t125.length) := [(4812,0,0),(9535,0,1),(9449,0,2),(10375,0,3),(10501,0,4),(9731,0,5),(9195,0,6),(9307,0,7),(9296,0,8),(10288,0,9),(10011,0,10),(10206,0,11),(9683,0,12),(4792,1,1),(9984,1,2),(9974,1,3),(9248,1,4),(9906,1,5),(10204,1,6),(10100,1,7),(9713,1,8),(9237,1,9),(9344,1,10),(9783,1,11),(10486,1,12),(4838,2,2),(9397,2,3),(8582,2,4),(10350,2,5),(10148,2,6),(10418,2,7),(10359,2,8),(9831,2,9),(10060,2,10),(9203,2,11),(9480,2,12),(5297,3,3),(9082,3,4),(10014,3,5),(10129,3,6),(10605,3,7),(9249,3,8),(9739,3,9),(9990,3,10),(9151,3,11),(9961,3,12),(0x97fe1,3,29),(0xb0789,3,34),(31047,3,39),(0x13311c,3,45),(0x17e87f,3,47),(0x3d177,3,50),(4501,4,4),(10756,4,5),(10936,4,6),(9994,4,7),(10021,4,8),(10099,4,9),(9018,4,10),(9335,4,11),(9662,4,12),(4503,5,5),(9482,5,6),(9110,5,7),(8913,5,8),(9209,5,9),(9176,5,10),(10113,5,11),(10342,5,12),(4470,6,6),(8526,6,7),(8865,6,8),(9941,6,9),(9616,6,10),(10371,6,11),(9494,6,12),(4713,7,7),(9361,7,8),(10281,7,9),(10362,7,10),(10387,7,11),(9588,7,12),(0xb3720,7,45),(0x358bb9,7,49),(5170,8,8),(9966,8,9),(10191,8,10),(10228,8,11),(9361,8,12),(4382,9,9),(9675,9,10),(9460,9,11),(10313,9,12),(4913,10,10),(10069,10,11),(10166,10,12),(37403,10,43),(0x469b8,10,59),(4406,11,11),(9323,11,12),(4411,12,12),(0x3a33c,12,43),(0x5c7d8,12,54),(0x285e6,13,40),(69742,13,49),(0x6554a,24,52),(14033,29,43),(7251,29,53),(0x63807,29,54),(0x2ab7d,29,59),(0x39135,31,52),(13266,32,36),(0x4570b,32,46),(0x9b35c,34,53),(0x2154d1,34,59),(72782,35,43),(0xbad12,35,45),(92626,35,46),(0xb10be,35,57),(0xdab64,36,44),(0x2424a,36,45),(0x659eb,36,48),(0xe1aca,36,51),(0x65e93,36,54),(0x7ec31,36,56),(22194,37,43),(47759,37,54),(5241,39,40),(1020,39,43),(10338,39,44),(4700,39,48),(13971,39,49),(19040,39,54),(816,39,56),(0xeba03,40,46),(0x2f967,40,50),(41187,43,45),(9126,43,47),(4232,43,50),(66434,43,53),(8880,44,47),(0x693d5,44,52),(0x66565,44,57),(0x96d0b,45,46),(0x23f34,45,48),(0x944b1,45,57),(0x5b309,45,59),(0x1c92c,46,49),(22145,46,53),(0x5b97e,46,54),(0xa4005,46,56),(0x3147a,47,47),(0x21ae8,47,59),(0x18d84,48,52),(0x2e387,49,52),(0xc455d,49,57),(0x13f677,49,59),(0x1f4f65,51,52),(0x3d849,52,52),(0xca40a,52,54),(0x128078,53,56),(0x5daa0,53,57),(0x2cfea8,53,59),(0x6467e,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(820,![1,4,-9,-2,40,-3,-4,10,0,-26,31,-32,-10]),(712,![25,-8,-26,-20,-36,25,40,33,20,-9,-6,-32,-2]),(711,![12,-24,14,2,10,-27,10,11,4,-35,-19,8,40]),(43,![6,14,-14,3,23,26,26,-27,-40,-10,-35,-7,4]),(1441,![9,34,14,-25,-8,-40,14,3,-23,20,7,-20,13]),(1910,![8,4,-4,40,-10,3,-3,19,-20,5,11,-3,12])]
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
theorem conclusion : AffineWireTree.Solves t125 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N125

namespace W113Vega13.C04.N128
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t128.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x3aeed,0x10210101100,[.raw 2 0x3df775f 23 0x135022332012b081d0619021702120810020d1e032813]⟩,⟨2,0x1e9e8,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13502072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x2d000,0x110100201100,[.raw 2 0x35dff5f 24 0x1330203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x3ca51,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,93182,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907012f02]⟩,⟨2,0x1a31d,0x1000010121100,[.raw 2 0x1ff775f 24 0x134020329012702261e21661d0a1b141a0a160a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t128.length) := [(26846,0,0),(51592,0,1),(50956,0,2),(51182,0,3),(50711,0,4),(51773,0,5),(50520,0,6),(51277,0,7),(51390,0,8),(49654,0,9),(50691,0,10),(51331,0,11),(51311,0,12),(0xca226,0,51),(25620,1,1),(51164,1,2),(51283,1,3),(50985,1,4),(51725,1,5),(50960,1,6),(51101,1,7),(51440,1,8),(51456,1,9),(50929,1,10),(51217,1,11),(51597,1,12),(25620,2,2),(51289,2,3),(51929,2,4),(51079,2,5),(51578,2,6),(51267,2,7),(51420,2,8),(50825,2,9),(51329,2,10),(51267,2,11),(50947,2,12),(25667,3,3),(51197,3,4),(51304,3,5),(51318,3,6),(51344,3,7),(51306,3,8),(51303,3,9),(51290,3,10),(51267,3,11),(51273,3,12),(0x113875,3,13),(0xfcd82,3,15),(0x7ff12,3,16),(0x3b47f,3,17),(0x5a035,3,19),(0x4b559,3,20),(0x6666d,3,26),(0x2062d,3,27),(0x147305,3,29),(0x25224,3,30),(0x51410,3,31),(0x65582,3,33),(25979,4,4),(49848,4,5),(51123,4,6),(51578,4,7),(50613,4,8),(51627,4,9),(52630,4,10),(51628,4,11),(51132,4,12),(26322,5,5),(50899,5,6),(51002,5,7),(51549,5,8),(51788,5,9),(50194,5,10),(51040,5,11),(51906,5,12),(25533,6,6),(0x22de9d,6,7),(50928,6,8),(52644,6,9),(51867,6,10),(51379,6,11),(51707,6,12),(0x9a948,6,31),(21016,6,43),(0x15c7a5,6,46),(25714,7,7),(51245,7,8),(51050,7,9),(51512,7,10),(51304,7,11),(51102,7,12),(3065,7,39),(0xda847,7,49),(25663,8,8),(51692,8,9),(51091,8,10),(51165,8,11),(51631,8,12),(25802,9,9),(50729,9,10),(51011,9,11),(50824,9,12),(33591,9,29),(15208,9,38),(291,9,39),(26015,10,10),(51396,10,11),(50548,10,12),(61987,10,43),(25646,11,11),(51054,11,12),(0xe6595,11,49),(0x1c6f07,11,51),(25523,12,12),(0x1fc6ee,12,50),(32585,13,43),(0x130905,13,50),(0x1a23e3,13,53),(2658,14,39),(26217,14,43),(0x1b505,14,52),(0x1d5fb,14,53),(3564,15,43),(42688,16,43),(15970,17,43),(14430,18,43),(3331,19,43),(0x2bada,21,52),(42218,22,52),(2199,23,39),(0x60e83,25,40),(7014,25,43),(0x1b778,29,29),(25269,29,49),(0x1ca09,29,50),(0xd197d,29,51),(0x21549,30,40),(0xe4a24,31,35),(0xae793,31,44),(0x6240f,31,49),(0x5236f,31,51),(44075,31,52),(13231,35,39),(0x31538,35,43),(0x5d8a99,35,46),(0x4dc605,35,50),(0x1acad6,35,52),(0xd00ad,36,40),(0xfbac8,36,50),(19853,39,40),(3537,39,49),(58882,39,50),(73121,39,53),(0xa34b4,40,46),(0x1e02a,40,51),(21460,43,44),(71971,43,45),(0x1f6af4,44,46),(0x23758b,44,50),(0x9f161,47,52),(0xeb097,47,53),(9557,49,52),(0x51f99,50,50),(0x1403e4,50,51),(0x1137c9,51,51),(0x99578,51,52),(0x187959,51,53),(0x27163c,52,53),(0xe552a,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1066,![40,10,-11,0,-31,34,-15,-6,10,-12,-30,-5,12]),(448,![12,-10,17,0,-21,-12,-37,4,-17,40,21,6,27]),(86,![40,-7,5,0,18,-25,-17,9,-7,-38,18,7,-9]),(13658,![0,0,0,0,0,2,1,-1,-4,0,0,3,0]),(3451,![1,3,1,0,-3,20,12,-6,-40,-5,5,30,-3])]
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
theorem conclusion : AffineWireTree.Solves t128 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N128

namespace W113Vega13.C04.N132
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t132.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xf5f11c378da0af00ac8,0x2000110101100,[.raw 2 0x3fd775f 8 0x138020135020a04]⟩,⟨2,0x288e439756c964d3d54,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013502]⟩,⟨2,0xb5524763b9c61ea1ddc,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020135020704]⟩,⟨2,0xc7d881f2387d8a98a8,0x1001010200110,[.raw 2 0x1f77fd7 15 0x1936012b012719070137020a020306]⟩,⟨2,0x7e7c84e534259ab742c,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13802482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x6ce23d4a3db46ed6290,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x3dbfa4f4c5e245a8fa0,0x1001010121001,[.raw 2 0x1f7777d 25 0x1360203040d2b0129072602ac240a213c203c1d3c0d02c511]⟩,⟨2,0x4e414ed8de65e47f884,0x1001010201110,[.raw 2 0x1f77f57 15 0x1936012b0127320319090137020a04]⟩,⟨2,0x4867210cd195895d110,0x110101020110,[.raw 2 0x35ddfd7 25 0xd2b0129072602ac240a213c203c1d3c0d02c5110136020304]⟩,⟨2,0x384dfb8133eecec8a48,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907012f02]⟩,⟨2,0x166978c70d9c5128e00,0x2101001010011,[.raw 2 0x377ddf5 8 0x135020138020a04]⟩,⟨2,0x1f7989cd06c5491b738,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x135020133020704]⟩,⟨2,0x2493a880814eadde9a0,0x110200101100,[.raw 2 0x35ff75f 32 0x1330203db381932162b02290a210a1f01be1d0a1801dc170a1401d20d04a617]⟩,⟨2,0x1e5b698a41bee2fbe50,0x100101210001,[.raw 2 0x37dddfd 19 0x137021931192e012b01273223320a3203320f]⟩,⟨2,0x24c7dd50d8cf25603c8,0x100101110002,[.raw 2 0x37dd5ff 8 0x137020131020304]⟩,⟨2,0x13f2752b192731de900,0x110101210001,[.raw 2 0x35dddfd 15 0x137020a041936012b012732031909]⟩,⟨2,0x31f73244f4121fcc680,0x1011010001211,[.raw 2 0x1d77f75 13 0x1310203041937012b01261907]⟩,⟨2,0x9fe6a97ad880dced40,0x1011010001112,[.raw 2 0x1d77f57 8 0x131020304013702]⟩,⟨2,0xdf2d1cff245ccb15fc,0x1101211001,[.raw 2 0x3f5dd7d 23 0x12802193819346433192f022b0129012714191e0d4b13]⟩,⟨2,0x138109ac4bc41f144f0,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013802]⟩,⟨2,0x25290cf63bca2db4c74,0x1000010211100,[.raw 2 0x1ff7d5f 17 0x1340205380a33041d0419020e0a03050d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t132.length) := [(0x4ef2d356be2358dfa34,3,38),(0xbdaa698d67f19f1826a,13,13),(0x1856dd02a8eb5323fa88,13,14),(0xeee6446da96d62b8cd,13,43),(0x2ed2a30c812ae5b693,13,53),(0xcfefdf2197548cd618,14,31),(0x34b39f58f45cd4583f8,14,33),(0x77c4ac7ccea37e2c14,14,41),(0x16c9ebf940849c8c8d0,15,32),(0x130901a018cb13d766a8,15,51),(0xc4e4e299d952593740,16,43),(0xa4b82a7da0aab3901ec,16,52),(0x77e2ae4f9ded38d7c0,17,43),(0x2845adaaa532de7bd8c,17,44),(0x116110df13b005c5956,18,18),(0xd97a980c3acae300f0,18,24),(0x6b2684e725bbc7db578,18,33),(0x34cf14ddbc40edba0f,18,43),(0x9cda48fa7acdbb2bb38,18,50),(0x3f8b786e60c23b1e301,18,53),(0x5dc3fb4a2502255ee8,19,43),(0x74eeb960856be5f740,20,28),(0xcec019fce30cf920,20,32),(0x74271374c007d2daa08,20,35),(0x6724e092242493d1198,21,24),(0x8e441e5a67047e50c0,21,27),(0x234524b7583e29b3818,21,29),(0x28da76f2d79fed5f0d8,21,31),(0x205a3345d23de9d5ab0,22,27),(0x6d83e707cf93ed12788,22,31),(0xf72f29aeb312347050,22,43),(0x12ae5d0814225191778,23,23),(0x1104d1fa082f06b9eb4,25,38),(0x563bf6926c9abaf9ec,25,39),(0x17ba88e58cc503e9b930,26,52),(0x7c5cce1d3b28852a3fc,27,51),(0x2eb8b2d0279955be098,28,29),(0x3cd3506352db54e5740,29,32),(0xcc173261a65ccd5b5c,29,38),(0xaa2fe88b03a698dcb0,29,39),(0x1d8df048612d504ea94,29,43),(0x1669f7150d85cdc9e40,31,31),(0xa20b1c6d9cf856377f8,31,32),(0x1ef4c866db2d97e3fe8,31,33),(0x2845adaaa532de7bd8c,31,56),(0xda8d1cc8c0bdd3b168,32,33),(0xfc7a33a89f8d8b8c80,32,38),(0x22d555ec2ec9ea2e28,32,43),(0x51084747fb9aee0f4c0,33,33),(0xc266bd8e2022758908,33,43),(0x54834e34c4c877c7cf4,33,51),(0x94753398dac389452b0,33,52),(0x163040d6018e1be28a8,36,38),(0x66150270a406bde41a,38,40),(0x102756579a9fd4a7d16,38,44),(0xd1506b4bc6640cb440,38,51),(0x8c23cae8c34b426c4,39,39),(0xcaec19540c80cd0f12,39,40),(0x2b143dd54a15f128a8,39,43),(0x111ccd04940b9156f42,39,46),(0x1b63e979fa0b1c14a56,39,52),(0x71b76ca33ac028c9d86,40,41),(0xd3f17a10e6aad58ee,41,43),(0x355762f59a27820e474,41,51),(0x3d6d394bb0f91df82e,41,52),(0x214809668515b2d772,42,43),(0x28531f82bdb6fa087be,42,51),(0x2a6bd14d4d6f9efe5a,42,52),(0x1b039cb2d4e8406e666,42,56),(0x23a78fcac98c91ff070,43,45)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t132 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N132

namespace W113Vega13.C04.N133
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t133.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x3478af4f3b6ce116ab8862,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020704]⟩,⟨2,0x176751ba28a73e64f1ea3a,0x1001010101120,[.raw 2 0x1f7775f 15 0x1936012b0127320319090138022404]⟩,⟨2,0x1971650b67c8f0fa01ae66,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907012f02]⟩,⟨2,0x1492685cd2a934e1c97ba8,0x1000110101120,[.raw 2 0x1fd775f 15 0x1936012b012732243203190b013802]⟩,⟨2,0x7f53ae534fdf035232222,0x1000110121100,[.raw 2 0x1fd775f 19 0x1434142e142d012b081f0a170a0f410f013802]⟩,⟨2,0x34e2997320f2c6b10fde12,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x19116440b9d39164677c6,0x1001010121100,[.raw 2 0x1f7775f 8 0x130020138022404]⟩,⟨2,0x188a82566e510f7c943aec,0x1001010120001,[.raw 2 0x1f777fd 23 0x136021934192c012b01270a200a1f141d0a0d32033213]⟩,⟨2,0x311b816db6e8df29629e2,0x110101021110,[.raw 2 0x35ddf57 23 0x1934192c012b01270a200a1f141d0a0d32033213013602]⟩,⟨2,0x901ce57fff9491fb8ee20,0x1001010120100,[.raw 2 0x1f777df 15 0x1936012b0126190701380224020306]⟩,⟨2,0x139937f7af0bfe54c50186,0x110100200110,[.raw 2 0x35dffd7 15 0x1933012b0129190701360206020306]⟩,⟨2,0x7540cc7369a82e1655e5a,0x110101200110,[.raw 2 0x35ddfd7 27 0x19373233022b022732240a200a1d0a190a150a0d4b150136020304]⟩,⟨2,0xf9f7cf4673df1bc3fa5ac,0x1001011210001,[.raw 2 0x1f75dfd 21 0x1360206042833012b081d021c08190a1028032d0f]⟩,⟨2,0xf59249b413d0c1c2712de,0x110101020110,[.raw 2 0x35ddfd7 25 0xd2b0129072602ac240a213c203c1d3c0d02c5110136020304]⟩,⟨2,0x12e67353be10170cabcb90,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x135020133020704]⟩,⟨2,0x966890f020613b9ef7040,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020135020704]⟩,⟨2,0x570cd183ed6357ceaeaee,0x110100101200,[.raw 2 0x35df77f 23 0x1330219364b34062b01260a211e1d3217280e0a0d7d13]⟩,⟨2,0x1830a5ce31d3e9811485b6,0x110101010021,[.raw 2 0x35dddfd 15 0x1380224041936012b012732031909]⟩,⟨2,0x7d4ab246ea0d7d8c60ece,0x100101210001,[.raw 2 0x37dddfd 19 0x137021931192e012b01273223320a3203320f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t133.length) := [(0xc5b09f4014df499075e8,3,33),(0x1145ca082a2026b2abf346,6,38),(0xec1a512017f4d4cb34308,7,39),(0x8cbd541d14c3f315a5d6,10,38),(0xe1b1865d77c5d350b38ca,10,43),(0x2c9c1e3877f60f52d34124,12,43),(0x320c3a6c66ac5d4543824,13,43),(0x2bcf4e64167c39fc3be216,13,49),(0x317460bc00f539ae99bc4a,14,44),(0x47124f69afb0285f5678e6,14,47),(0x96123a4bd8d72692658e56,15,51),(0x8380e74b22763fc4ad7068,16,51),(0x1361e2c56a0ef681824d4,17,44),(0x1d9ec107ae0c65fd860c5c,17,52),(0x3b246b0f5662a60fc63e12,18,44),(0x1286f8e47e0452d8c34226,18,50),(0x3296db20a8350f791583f0,18,52),(0x248c5acfceb2f32d3670fe,20,52),(0x11e886b464b586cc6e2ccc,21,31),(0x2708e7728c32806234399e,21,46),(0xd7f4721d1a2b8d690ac4c,22,31),(0x1ab82b991ef1980cfc39dc,22,47),(0x2cdfdaec9491aaca453fc0,22,50),(0x4d4b9efb15a07fb4474858,22,52),(0x8b2f34c3139ff8cd1dee4,23,23),(0x4a2f2c38dbe5e11ca4def2,23,52),(0x222c1d5a2dbd6f10f0ede6,23,54),(0xb8b71c2c5101f713f3be0,24,25),(0xc20c04f971848a69a8e9c,24,35),(0x1f866e51dfaf9f2342b906,24,51),(0xfdfb2fc481279ba909282,25,45),(0x3a5657576bbc2cd7be7358,25,46),(0x1ab82b991ef1980cfc39dc,25,49),(0x65f765fdbfcd449cb6830,26,36),(0xc37f8ea8aed42a6b8f87a,26,45),(0x43c84ae70420f02fa1ca34,26,51),(0x221fbe36da2d7c4d97e714,27,36),(0x30ce640540523513565f48,27,45),(0x1ce59dc6b3b3574482dd7c,27,51),(0x18ff4cd7dabda21c53e6c8,28,36),(0x3e089aa205f1780f0a99f0,29,29),(0x439a2a32f8c74437f45878,29,32),(0x2606913890393a3f200ec,30,49),(0x54495384a50090e6e779c,31,31),(0xcbdcf14b06f2f5c00cb508,31,36),(0xe3e8c432ddee5cf64be9a,31,44),(0xa83762d55ae26d372194,32,43),(0x2480808abc6b8803f876a0,32,50),(0x41af30e6595d34e0da1474,33,44),(0x2472be8c1fc2414d921376,33,53),(0x58422c507dd531df0157e,35,39),(0xd4da67b37b4319991ae3c,35,43),(0x1e97269628419d6f0f8564,36,38),(0x172c1f52809262e7ea1ab6,36,43),(0x8864fdcbe68f1b25c70e8,38,45),(0xd11edd5be36bf5863f43,39,39),(0x1580de695c3633c4f9990e,39,40),(0xd2d8b15ddf6474bad09a,39,43),(0xa87e6e5c5f9019e19f03d,39,49),(0x80ec95685541640f92d86,39,51),(0x78f2ff4959ea1a734e710,39,52),(0x49375e054e5e3388c1ca9,39,54),(0x1ad22a9650e8477f1305f3,39,56),(0x3ba35d59a87c5bce8bbf7,40,41),(0x253341be67b7fb2f8050,40,46),(0x188bb3dd5c9ae7f90a58d,42,54),(0x7b19194b59117e930368,43,43),(0x6f6a77a6a917b1b5b650b,43,45),(0x95edd192e309c4d4b9424,43,47),(0x126125fbeb261338c0b8e9,43,51),(0x686c8b281ca7b2444145e,43,52),(0x7e3e70796f1e008bd17166,44,52),(0xa3c0905b9f3be5f170b310,53,53)]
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
theorem conclusion : AffineWireTree.Solves t133 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N133

namespace W113Vega13.C04.N134
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t134.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x20391ebabe11190dc4c4f8,0x1001010120001,[.raw 2 0x1f777fd 29 0x136021937193501af34012b06273224322114200a1f501d320301c817]⟩,⟨2,0x90a8d2d5040ecae5ad198,0x2010110101100,[.raw 2 0x3dd775f 14 0x13701360133022402060a013502]⟩,⟨2,0x27fb3ba0759032f9d90ab8,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020135020704]⟩,⟨2,0xd746388c3639a27fce468,0x2110100001110,[.raw 2 0x35dff57 14 0x137013501330224080136020604]⟩,⟨2,0x12e18b600e89838853f3d0,0x2110101001110,[.raw 2 0x35ddf57 14 0x13701350133022402060a013602]⟩,⟨2,0x1f966626db734cf6e5cf48,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0xdb37219fde5b32f4f06d8,0x1110010200110,[.raw 2 0x15f7fd7 23 0x193619346433192f022b0227322414191e0d4b13012802]⟩,⟨2,0x88a345b7e52a366238f0,0x1001010121001,[.raw 2 0x1f7777d 25 0x1360203040d2b0129072602ac240a213c203c1d3c0d02c511]⟩,⟨2,0x1178389bd69fd6ceb97f20,0x110200101100,[.raw 2 0x35ff75f 19 0x1330205370532052e052d041f021d04190a0f]⟩,⟨2,0x9e098cad362a8d8859710,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907012f02]⟩,⟨2,0x4026e241606a6e5b47198,0x2101001010011,[.raw 2 0x377ddf5 14 0x13502013701360133022402060a]⟩,⟨2,0x10745733d49d776965d918,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x135020133020704]⟩,⟨2,0x27fea82df3dd48c2cea80,0x110101020110,[.raw 2 0x35ddfd7 25 0xd2b0129072602ac240a213c203c1d3c0d02c5110136020304]⟩,⟨2,0x916b292dbd6268695e048,0x2011010001110,[.raw 2 0x3d77f57 10 0x1370201320224022306]⟩,⟨2,0x5e7c96ee144be11586f68,0x1000010121100,[.raw 2 0x1ff775f 24 0x134020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x5ed774cb51d9279d1b100,0x1000010111200,[.raw 2 0x1ff757f 27 0x13402193719331932022b022a19280a210a1d0a1c0a1b0a0e6417]⟩,⟨2,0x58d093867e80d261f06d8,0x1001211010011,[.raw 2 0x1f75df5 19 0x5370532052e052d041f021d04190a0f013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t134.length) := [(0xfc1f942e138248b01ea60,6,39),(0xe205ee9f8ab7c1db17240,6,41),(0x32089138a3da83f80a5e20,7,21),(0x5a6217c19c2d810bad49e,13,43),(0x2f89310bb4ba43bab6ceb8,13,50),(0x1668d86413d041f65d84c8,13,55),(0xed5cc749e03c689e44cd0,14,29),(0x5b8022bb5f4bd42a0f060,14,54),(0x55a5285d05026911f94050,14,55),(0x13cf4c73d73af23f851f10,15,31),(0x1693c93372284d7bdd73b8,15,44),(0x4044193d311f80bd8ef5a8,15,51),(0x48c990f31cbab9194ee8d8,15,55),(0x7acabbbbfb1ff4cf21150,16,31),(0x38719d62e397c07b6c82a,16,43),(0x3ebe3429ee58e22234598,16,44),(0x35daba722553585c36bfe0,16,50),(0x517dbef66e83213c72b6d0,16,51),(0x38b63998b162f93b40f6c8,17,53),(0x1775931ec1a1e8634e730,18,43),(0xe4628456aa7fe695f29b8,18,50),(0x2e4c64604292baf428550,18,52),(0x1ad99bcea972c8ae97c38,18,53),(0x140a088164c5b761870b50,19,50),(0x231a8d6c761cec484720d0,21,31),(0x5ad2c9241620ae11db932,21,43),(0x599aeceb505cde941f96f8,21,46),(0x3d917d121d9b088d72c20,22,29),(0xe303dc357933ffe07b300,22,31),(0xa8f60953a38d5265f76e,22,43),(0x18190a217f25c5fed66350,22,46),(0x108fd4c78fc507062fe8a8,22,50),(0x36c18e882c734fd1d51db0,22,52),(0x228e36206ef1cdfa58f1f8,22,55),(0xfc3532ce97d452ed58c70,23,23),(0x2c7990a43d24ef33679be8,23,45),(0x313788313d74954437c7d0,24,44),(0xa8ba53328fb064222f58,24,45),(0x15ed99c77b608e4d738630,26,50),(0x2852401c476f55726a26d8,26,52),(0x87b93ab1d7372d44ecc90,28,29),(0x124849fe5e611ccc31c130,28,51),(0xac25bb4f4c53d0bc1770,29,29),(0x1454245d18c9d771dec050,29,32),(0x13df40bf7536608e8d6c50,29,33),(0x1ea7d48e945a1e1f7a288,29,39),(0x2696a80b7fd380ab8f96d0,29,51),(0x2a3e0cb753a9eacc78aa10,29,55),(0x341fe36b5393023547f4d0,30,51),(0x2534617b245e4e4c0bc90,31,31),(0x1349235952dcd3c2704ce0,31,33),(0x103e7f54820342bdf541f8,31,45),(0x2ec0870e1cf5d8202d1998,31,47),(0x1a0055d001680fabaf4100,32,32),(0xd3022b8ab823d4211916,32,43),(0x10917530789eac9801b4b0,33,33),(0x5fbb30286864a85799ce20,33,50),(0x216db7782689cc4f60b438,33,51),(0x4995af60651bbdcf90f90,33,52),(0x593a7015085f869fad5088,33,55),(0xe143c1244abf04635955c,35,43),(0x47f7466b1821c21539c90,36,38),(0x17a6b9e73ac556d4b7658,36,39),(0x3ef3498bfcfa31e412088,36,41),(0x2a128d9e795f88a1f448c,38,55),(0x77478abd858c86471ad74,39,40),(0x6ab0188c0b4f623b532f,39,43),(0x304fd93edf784f8c229b8,39,51),(0x30884305840342548ee5,41,43),(0x811392d4f58bea11a1bfc,41,55),(0xa818b8f8d657eb404839c,43,45),(0x57aaa7e01b9b9a5b087d7,43,47),(0xd386d82b6d62af98980a5,43,51),(0x7d26b8edf0354309a15d8,43,53),(0x2f5518426a8271d8bc666c,47,50)]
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
theorem conclusion : AffineWireTree.Solves t134 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N134

namespace W113Vega13.C04.N136
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t136.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x12d5cf5260a59890f594,0x210100101100,[.raw 2 0x3ddf75f 8 0x133020135020704]⟩,⟨2,0xffad34e5a160c93bf40,0x210110101100,[.raw 2 0x3dd775f 8 0x133020704013502]⟩,⟨2,0x597466d40c05fd38c79c,0x110100201100,[.raw 2 0x35dff5f 24 0x1330203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x26cd4468b4928651e2bc,0x1001010121100,[.raw 2 0x1f7775f 17 0x13002053714240a23021f061d020d0f0d]⟩,⟨2,0xc79ff11307ef343a8d78,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x250a14f30d27d0734f88,0x1000010121100,[.raw 2 0x1ff775f 24 0x134020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x59abdb79737bf5e21b90,0x1001110121000,[.raw 2 0x1f5777f 25 0x12e020f370534052f0a230220041f081d021b0219020e0f15]⟩,⟨2,0x2c5bd4f558d06918a580,0x1001000111200,[.raw 2 0x1f7f57f 19 0x137020904052f0a240220021f041b02190f0d]⟩,⟨2,0x22faeb7f7327288dfe28,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x135020133020704]⟩,⟨2,0x92309616bdfaf5f7dfdc,0x110100101200,[.raw 2 0x35df77f 21 0x133021934012b02210a1d021902180a170c0e1e11]⟩,⟨2,0x3dbf3d389bbdc6418cb8,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x11ab0db223b4fb590664,0x110101020011,[.raw 2 0x35ddff5 17 0x53714240a23021f061d020d0f0d013002]⟩,⟨2,0x3e027c375bb219e80b00,0x1000000121100,[.raw 2 0x1fff75f 28 0x137023c34232e0229141f0a1e2c1d0a1c181b0a1a0618140d018717]⟩,⟨2,0x2a33750acf45aba7fd6c,0x1001110211000,[.raw 2 0x1f57d7f 17 0x12e0205370a33021f021d0419020e050d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t136.length) := [(0x2debdff564b8c3889dc8,3,15),(0x8389237d7185695ad1c0,3,26),(0xcda11c8be7bfdead438,3,32),(0x36bef5c5121f802e0fa10,3,33),(0x6c1d3c29ba1a17091444,3,41),(0x54c14871531bfedfdf94,7,39),(0x9e06f9c1c021c79d56fc,11,49),(0x42f6f8b778bbd5b57180,13,24),(0x108dea9073d61039ba1ec,13,49),(0x1a4415d917e68e43ff5b0,13,55),(0x6ca7e8c7c2a44be1c018,14,14),(0xf391880f682110b943b0,15,55),(0x5cb48e31e2b5ad722a38,16,31),(0x269456a30ee0c25857a6c,16,40),(0x56e1b394bc216093e568,17,55),(0x53e1eb6e1064abeb1450,18,29),(0x4e5f268c209b88c44cb8,18,53),(0x1c3bd3b81ca520f01e0bc,18,55),(0x11d03c17e80f4b776cbc,19,51),(0x640e5ef96c4c70f61000,19,54),(0x75eed9930da1e730080,19,55),(0x35eb25a700fa09d61590,20,31),(0x76b421cc95453789d8e,21,43),(0x50116a29d8e7bd9ad274,21,46),(0x562d0df71ecf0e55fc4c,21,50),(0x10fde55bb31b9cb76140,22,31),(0x30ad0b13ba19ec80e28,22,43),(0x1c5ac07ffb51e4dfc940,22,50),(0xb8cb38d6f10e95c92010,23,25),(0x1d4996e61a9fd2f063b8,23,31),(0x12b24058970a0e768a8f8,23,36),(0x1509a596ee0211e66311c,24,51),(0x1b1124fce232dcdf19874,24,55),(0x4e431b23c2713dd26388,25,36),(0x366a50865eaa8421cf0,25,39),(0x25a8f5e3bcf85a12a9050,25,40),(0x60f03e19d1b65b64474,25,43),(0x17891910978652d759800,25,46),(0x74a11c924d8ac9944b3c,25,49),(0x56eebc590782fe614dcc,25,50),(0x2cf0e49999b4e01e2254,26,49),(0x7738d85a36ed67d490a4,26,55),(0x1dfeb2ef1d31db269b0,27,39),(0x5f93c12bce836bb03644,27,49),(0x2c7827f8f438dc5b88e8,27,55),(0x409a433c835a8a916654,28,51),(0x914b4791f36845347068,29,29),(0xb44325bbe20d01fff4,29,42),(0xb5815a3826930408bf24,29,51),(0x6c97a7d1a94bf9f0046c,29,53),(0x484ec08cda5d878bda78,29,54),(0x24c0269d63166e0bb61c,30,46),(0x516fd08cd4b180782484,30,49),(0x5dfc2f944d65038c5ab8,31,31),(0x122d371401a2586bce8,31,33),(0x273d23edbf6207f38aad8,31,55),(0x4cfb9f363b97ce341ed4,32,54),(0x6697d8f06566433a1c50,33,54),(0xcb9780ccc189d0b8584,35,43),(0x2255e67c80038a96e8240,36,36),(0x40c7853800f8495cfaa,38,49),(0x2923244458408a833c5,39,43),(0x66290d1ad1d65ec9b2c,39,46),(0xa306be0b537cd75f198,39,50),(0x1b753602c9d696c1190c,39,52),(0x2d309df0f20e1095186,41,43),(0xcd7de84aed41a835e34,41,49),(0xdc60d161421ba524982,41,54),(0xcb9f0770053981817f,42,43),(0x5005c2ff2441b398af4,42,51),(0x539e7a461e6811b587,43,43),(0x375f6d4dbb0374025cd1,43,47),(0x10bc62417b2536b0ff21,43,53),(0x62ba8158e0c1721bceb9,43,55),(0xafad98ffb9dccefb98ce,47,50),(0x3d7da80a87ab41bf4c710,49,52),(0xa96920ac4fde6dea5990,50,53),(0xd2a8ec6e203c79048a6,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t136 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N136

namespace W113Vega13.C04.N138
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t138.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x228498adcd1fb16d1c22,0x2001100111000,[.raw 2 0x3f5f57f 8 0x13802012f020604]⟩,⟨2,0xfb7333c366d5d8bfa1a,0x1001200111000,[.raw 2 0x1f7f57f 19 0x138020537052f052d0220041f021b02190f0f]⟩,⟨2,0x155bdcb4815e09640358,0x110100201100,[.raw 2 0x35dff5f 24 0x1330203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x2b25d10d4a23e9d1b9b6,0x210100101100,[.raw 2 0x3ddf75f 10 0x1330201370135013406]⟩,⟨2,0xf5df846eb7cbb39dc6,0x2001101111000,[.raw 2 0x3f5d57f 8 0x138020604012f02]⟩,⟨2,0x194a87940a1bfa89c1b0,0x110100101200,[.raw 2 0x35df77f 21 0x133021934012b02210a1d021902180a170c0e1e11]⟩,⟨2,0x122dabe39b53328480a6,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x2ce1e81bbf3925bddb4,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12f020138020604]⟩,⟨2,0x18d91efc16f39198cca6,0x1000200110100,[.raw 2 0x1fff5df 8 0x12d020137020304]⟩,⟨2,0x4d4334f76ca324c2ccc,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x138020533052f0a230220021f021b04190a0f]⟩,⟨2,0x990aa7000cf7b7ebf76,0x1001011010211,[.raw 2 0x1f75df5 21 0x1934012b02210a1d021902180a170c0e1e11013302]⟩,⟨2,0x15749ff8b6958665ea6,0x1001011210011,[.raw 2 0x1f75df5 24 0x3290127022614210a1f1e1a66190a150a12029813013302]⟩,⟨2,0x373580761544e82ecb6,0x1201011010011,[.raw 2 0x1f75df5 10 0x1370135013406013302]⟩,⟨2,0x5af9876c84b1972a36c,0x110011200111,[.raw 2 0x35f5fd5 19 0x533052f0a230220021f021b04190a0f013802]⟩,⟨2,0x5a894a1d0475522ac62,0x1000020111100,[.raw 2 0x1fff55f 6 0x13402013702]⟩,⟨2,0x6d05cadc81065b0c4e8,0x1000010121100,[.raw 2 0x1ff775f 24 0x134020329012702261e21661d0a1b141a0a160a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t138.length) := [(0xb08e54b35ee012404870,3,33),(0x4c3929e573f520256520,13,14),(0x4d5a565ad19f21bc30,13,38),(0x174191541c7c003ae00e,13,45),(0xc967dfca926dac5cdb8,14,14),(0x4360cb99e857366d84c,14,35),(0x19e38367384e886ff8,14,39),(0xb72005b5b5d0605c386,14,53),(0xca6f1aae24aac1c4cc8,15,31),(0x23b3d00ee7c34d2c2d2a,15,56),(0x1b8caaf704f44b4f5c8e,16,52),(0x3ebad9ef1d7ec23eb18,17,54),(0x4a038a2a5e8424f342c,18,22),(0x21dd803a46d9f659b98,18,43),(0x311842f36657cb4768f6,18,44),(0x1d59d9c3d700e45dcd2c,18,52),(0x16999d1f37f0917df494,18,53),(0x17bece6c49238a92afa6,19,40),(0x4e721cb73d58afa53622,20,52),(0x6d97c7288bf486f3f6,21,43),(0x15a6b1656f37f396545c,22,31),(0x17bece6c49238a92afa6,22,40),(0x1b472d446358d33b002,22,43),(0x128f624502b10599ca94,22,50),(0x43b066029263e8fbcad0,23,25),(0x1bcb03fa17c72368d80,25,27),(0xaee0cccab516245959e,25,40),(0x59c6cf68b85efb77716,25,43),(0x65bd6a21d114eda4146,26,40),(0xa8572f6af00d3bf4092,26,44),(0x31cc1d0be202da86166e,26,49),(0x139e492f85b0c84630e2,26,56),(0x729a4073ea151a5def0,27,30),(0x4665a2841cdf4394e,27,39),(0x94d9bbbfb36b7afcee4,27,51),(0x2cb69dd6ccc749fb72e8,28,31),(0x26ad2cc8925238450de0,29,29),(0x86b3fb7e54c1db48d4,29,30),(0xdf067a27eb67a6f164,29,39),(0x3b94dd0b5a7cad3fec,29,41),(0x872c98cd5ce9258d7e0,30,31),(0x18a23da57e9a85d4af94,30,40),(0x21d42289b666313b2780,31,31),(0x16d0fffcb7371686c48,31,33),(0x8bac41dde5c2a066440,31,41),(0x2d7cb6768df2e97beee,31,43),(0x1e88e0ae63a6c5ad9e62,32,53),(0xbf00a5cf88d2156f66c,33,33),(0x458f50bce6e1f59dd50,33,47),(0x89a431d3f35a7284fcf8,33,52),(0x2f61c05f2092c6abd5fe,33,56),(0xcf97574ce3d9791e04,35,39),(0x26560dcf78307e90f4e,35,42),(0x55654633f43aad0cb,38,39),(0x44f2acbb2e3321ffce0,38,49),(0x2af5650eafeff8dae0e,38,56),(0x66f30f699454b3d8675,39,40),(0x6abe0f603444ae2c39,39,43),(0x1459b032d904e50aa6e,39,45),(0x11a818da8eacac59837,39,49),(0x38637da02377accc019,39,51),(0x226f3fdc931b72d8922,39,52),(0x661c311f2b03bd8a007,40,41),(0x5bc39511ef2566fce36,40,42),(0x390acc94aff656b08c,41,43),(0x5054e2fdd38654863fb,41,49),(0xcaa0a531eae148373a,41,51),(0x117fb93e58186edc606a,41,56),(0x7a8be7654c3c61f4c4,42,43),(0xbfcfabf0aa36f212aa7,42,51),(0x7326b7ef8238e0b475d,42,52),(0x2ee3cbedf9457e1526e,42,56),(0x6dca380f328d67da97a,43,47),(0x606edc8a3495377e86,43,51),(0x3c3dd430f18e54e7ea2,43,54),(0x12cfced707ccc0b49d13,53,53)]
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
theorem conclusion : AffineWireTree.Solves t138 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N138

namespace W113Vega13.C04.N139
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t139
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t139.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x13427a0002984a,0x210100101100,[.raw 2 0x3ddf75f 10 0x1330201370135013406]⟩,⟨2,0xcc1613c41490a,0x110100201100,[.raw 2 0x35dff5f 24 0x1330203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x2b45e50ec771f8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020138020904]⟩,⟨2,0xcc1aa23f3ca78,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12d0201380209020306]⟩,⟨2,0x4221882a5de240,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0xa4e6e6e9e3650,0x1001120111000,[.raw 2 0x1f5f57f 6 0x12e02013802]⟩,⟨2,0x23394f25bf330,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907012f02]⟩,⟨2,0xc5b12432f34d0,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x1350201370134013306]⟩,⟨2,0x1f2ac4ad23c81c,0x110100101200,[.raw 2 0x35df77f 21 0x133021934012b02210a1d021902180a170c0e1e11]⟩,⟨2,0xaa9e30a0b080,0x1000200110100,[.raw 2 0x1fff5df 8 0x12d020137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t139.length) := [(0xa8976da38760d0,3,13),(0xd673944875ad10,3,18),(0xf860e1fc9d930,3,20),(0x3e8c9fab39e70,3,22),(0x7b1a67fe1a49a0,3,33),(0x61f698cc253128,3,44),(0x19917105063ed60,10,46),(0x8d99fd32428b80,11,49),(0x195d3f8fd2a68c,12,43),(0x178c27a02c950,13,43),(0x338dca0a67abc0,13,44),(0x3ca72e34ca3280,13,49),(0x8c0399fe26b10,13,50),(0x41941a2a4bbda0,13,52),(0xb7cc6562d010,14,39),(0x2f6522723bdca0,14,49),(0xc98a1c93e33420,16,40),(0x3c08d3515de1c,16,43),(0x2dbdce4e5e1200,16,52),(0x23d5be8a20aa20,20,31),(0x4775d30d795020,20,46),(0xe92f5d34dc000,20,52),(0xfae762be56e10,21,46),(0x2fa06cdd7f660,22,43),(0x42459d8823e8a0,23,25),(0x44b867b3dc830,23,46),(0x7e93683bcc960,24,36),(0x189ee199387520,25,31),(0x43fe23d6984db0,25,40),(0x1c51ff7073b580,25,49),(0xb01e8bbcbbff0,26,49),(0x6b2c42eff1c88,27,49),(0x2036e651530ae6,27,51),(0x25385b12262760,29,29),(0xee280f19c70530,29,36),(0x362709496d6370,29,40),(0x46dee0e8d241c0,29,44),(0x46419f0f42d6b0,29,46),(0x780cccae82302,29,51),(0x19ab5d53f0bac0,29,52),(0x2b571780223cf0,29,54),(0xa77133439b0070,31,36),(0x30d10d96c678e8,31,49),(0x2d182dcc69a4d0,31,51),(0x2e02308c291ac0,32,46),(0x1ce88da116ff10,33,46),(0x43fba1a8676cde,33,51),(0xc1b8d38c0bec0,35,43),(0x7710e284e6f570,35,50),(0x52160f19d8ade8,36,40),(0xd80a8b2330bbf0,36,48),(0x1c1b9044ed31a70,36,52),(0x6b6d918f2cab38,36,56),(0x6e523fe4191a,39,43),(0x60b628ffec16,41,43),(0x1bcad7a488600,41,51),(0x29394f71f7c60,42,51),(0x9433b0266ef02,43,45),(0x37ed458eeb87c,43,46),(0x354f73aaa8b9a,43,47),(0x43a75b380d1a0,43,51),(0x1aa761533f824,43,52),(0x88adb7bc9e188,43,53),(0x9653eb03072be0,44,46),(0x115d16040ddf3c8,44,52),(0x2c4a478a110ad8,44,53),(0x1532b7212a67f8,45,46),(0x38209fd92f6e90,45,47),(0x4e9ea63db889d8,45,52),(0x37098baafabfb0,47,51),(0x710278fec5ab44,48,49),(0xd72025b8902808,48,54),(0x4181329437c164,49,52),(0x2fafd7847461d0,49,53),(0x28e76724eb4f38,49,55),(0xbd662f5e2827e0,49,56),(0x767cd61d95a790,50,53),(0x33974ee20d8355,51,51),(0x10bbef8c789351,51,56),(0x5af810481847b8,53,54),(0x2526b45f752218,54,55),(0x1d98a6bc44ed618,54,56)]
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
theorem conclusion : AffineWireTree.Solves t139 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N139

namespace W113Vega13.C04.N144
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t144.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x62d94176f025814ac,0x1000210101100,[.raw 2 0x1ff775f 24 0x138020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x78cf889eb26bdbcc6,0x110100201100,[.raw 2 0x35dff5f 24 0x1330203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x15cc8d40460ee4c74,0x1000200110100,[.raw 2 0x1fff5df 10 0x12d0201340207020306]⟩,⟨2,0x3e1e48c134eb1ea6,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020704]⟩,⟨2,0x51a139cd93927650a,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13802482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x25d41dff5c7261ee6,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0xaf51fadc5d09fa20,0x1110210000110,[.raw 2 0x15f7fd7 23 0x4b384b3632341933192f4b2d012b0127320d7d13012802]⟩,⟨2,0x31d4b531b8dd5e5a,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907012f02]⟩,⟨2,0xaee6f3cf21ee201c,0x1001211010011,[.raw 2 0x1f75df5 32 0x3db381932162b02290a210a1f01be1d0a1801dc170a1401d20d04a617013302]⟩,⟨2,0x42fb71e8d38c7a6e0,0x110200101100,[.raw 2 0x35ff75f 32 0x1330203db381932162b02290a210a1f01be1d0a1801dc170a1401d20d04a617]⟩,⟨2,0x136d4dfbeca292884,0x1101211001,[.raw 2 0x3f5dd7d 28 0x1280202ac3802ac33192f0d2b0729012602de230a1001b40d02de13]⟩,⟨2,0xa517e6a931e1c66,0x210010101110,[.raw 2 0x3df7757 8 0x136022304013202]⟩,⟨2,0x2e6ea2d830166b54,0x1001000111200,[.raw 2 0x1f7f57f 17 0x13502052f0a240220021f041b02190f0d]⟩,⟨2,0x12cf54223552a4b52,0x1001000211100,[.raw 2 0x1f7fd5f 19 0x1350205340f330a24021f0619020d0a070a0f]⟩,⟨2,0x182f56b5c15f1213c,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t144.length) := [(0x167596d9b1cf6f5a04,3,26),(0x1f5e5c39e7a1c2898,3,38),(0x1d95e4553dc9a386,10,38),(0xb01a91719802b50,13,13),(0x10f221b88695598b4,13,14),(0x1098ebd22f0ab8e2,13,43),(0x132195bfc4ad63fa0,14,14),(0x2f9dc53c60ce2e02e,14,47),(0x350e722ae5a67e9fc,15,31),(0xfe78ad600470963c6,15,53),(0x2012571ee9af635ec,15,56),(0x29f16de456e8782d8,16,31),(0x1fab6293d39d6baee,16,53),(0x197a9954ba7de09f2,17,53),(0x44c2bf7b791b248c,18,18),(0x2acb855b07b771bfc,18,33),(0x79aae5a80af176f8,18,40),(0x2c7f8f23962bb37c,19,43),(0x5f68a93f07633c030,19,53),(0xb326b2b74df29018,20,32),(0x44fc80b3e1cfadc88,20,35),(0x8892e00593079fa6,20,51),(0x63df826f2ee0e6b60,21,48),(0xabe6deb4aec3db5e,21,50),(0xac16d996016b2fb8,22,23),(0x1f2a4d35f14ae788,22,26),(0x2e3597c191cad5bd8,22,31),(0x79aae5a80af176f8,22,40),(0x36d4c4f30a33b49a,22,43),(0x1018a6c4e96502de00,23,25),(0x7209f69c5ce57f818,23,35),(0x404fb186b43344840,23,40),(0x1ab8f94c5f158448,23,43),(0x3ff021ed1995e8b0,24,32),(0x16e5dfaf1cc0735c4,24,51),(0x1422559190eecc546,25,43),(0x16af4d7428f13c004,25,49),(0x1e4b4387f50d43c4c,25,50),(0x133afc4059e82d90c,26,31),(0x2b48c0e02534e3f8,26,33),(0x15e61653761a1e32,26,43),(0x3feb8a5db2716b71a,26,53),(0xfe6f1ada2fabe248,26,56),(0x32b13effe67db00,27,43),(0xf3ddb6d346fd9185c,28,29),(0x5081abdb790fbff7c,28,31),(0x18d212c456fe3e3b6,28,40),(0x72464699145d67e8,29,29),(0x125ebf9170cac7c8e,29,43),(0x17ae2f3181130f978,29,51),(0x78123f37ef7cfc8d8,31,33),(0x77e582b28d927dde,31,38),(0x4e1c97cc3f89f680,31,41),(0x4f62d8c1339dc4d2,31,42),(0x71c55aa0351ad792,31,43),(0x107a63874f261e60,32,33),(0xe57b47ad4676164,32,39),(0x34ac5e0122aae23d0,32,50),(0x178b511d02874688,32,54),(0x6c2cfc5da594c5634,33,35),(0x320e7f9c61d261d6,33,43),(0x94afefc208f76b73c,33,53),(0x260567c4836b752d8,35,50),(0x207cf143a7cf7ae1,38,49),(0x43c9504a4172a34c,38,51),(0x607e7242c2bc9d7c,39,40),(0x96057158c86d334,39,43),(0x1190b6dfbbd728a2,39,53),(0x21666d89fedce619,39,55),(0xb470d780f2c8044a,40,42),(0xa68d1611654d97e,41,43),(0xb37d606c58d317fa,41,51),(0x8240d2766714a2e,42,43),(0x1054a677682c7cb8e,42,53),(0x3ac7555c2d186718,42,56),(0x157e475faeac0ad62,47,47)]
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
theorem conclusion : AffineWireTree.Solves t144 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N144

namespace W113Vega13.C04.N145
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t145.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x3b37b,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020704]⟩,⟨2,0x3dc25,0x110100201100,[.raw 2 0x35dff5f 24 0x1330203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x4fe5b,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,96143,0x1000110121100,[.raw 2 0x1fd775f 8 0x130022404013802]⟩,⟨2,48806,0x1201001110001,[.raw 2 0x1f7d5fd 8 0x132022304013602]⟩,⟨2,32272,0x111001020011,[.raw 2 0x357dff5 8 0x138020130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t145.length) := [(6177,0,0),(13661,0,1),(12568,0,2),(13242,0,3),(14017,0,4),(12947,0,5),(12480,0,6),(13268,0,7),(13393,0,8),(13332,0,9),(13176,0,10),(12730,0,11),(11949,0,12),(0x150cb0,0,36),(13855,0,39),(0x1d5a6f,0,51),(6657,1,1),(13833,1,2),(12405,1,3),(11922,1,4),(13052,1,5),(13547,1,6),(12775,1,7),(12972,1,8),(13063,1,9),(13281,1,10),(13557,1,11),(13834,1,12),(6546,2,2),(12404,2,3),(12615,2,4),(13333,2,5),(12916,2,6),(14028,2,7),(13381,2,8),(13478,2,9),(13568,2,10),(12960,2,11),(12557,2,12),(6737,3,3),(13418,3,4),(13222,3,5),(13248,3,6),(13166,3,7),(13227,3,8),(13221,3,9),(13214,3,10),(0x2e42d8,3,11),(13240,3,12),(0xc226b,3,31),(0x3360bc,3,35),(0x5b6647,3,40),(0x1e12b0,3,45),(0x1b7b87,3,47),(0x34d339,3,54),(0x126a3d,3,55),(0x22f648,3,56),(6690,4,4),(13020,4,5),(13545,4,6),(12315,4,7),(13047,4,8),(13024,4,9),(12957,4,10),(13551,4,11),(13922,4,12),(6597,5,5),(13057,5,6),(13313,5,7),(12948,5,8),(12905,5,9),(12862,5,10),(12845,5,11),(13148,5,12),(6338,6,6),(13420,6,7),(13197,6,8),(13138,6,9),(13108,6,10),(12752,6,11),(12349,6,12),(0x2d07d,6,46),(0xa4ce4,6,47),(0x208c27,6,54),(6517,7,7),(12632,7,8),(12677,7,9),(12592,7,10),(12966,7,11),(14053,7,12),(0x353035,7,36),(0x32047f,7,49),(6429,8,8),(12857,8,9),(12878,8,10),(13175,8,11),(13419,8,12),(6392,9,9),(12852,9,10),(13120,9,11),(13320,9,12),(6458,10,10),(0x3b8e4,10,11),(13225,10,12),(0x4aa19,10,35),(0x24d24,10,46),(0x193086,10,54),(6497,11,11),(12417,11,12),(0x198caa,11,36),(5821,12,12),(0x1d96cd,12,40),(70839,12,43),(0x96579,13,40),(3350,13,43),(10815,14,43),(5405,15,43),(18003,19,43),(5521,20,43),(1016,22,43),(0x29053,23,45),(0x2dbd2,23,49),(0x54eb7,23,53),(15295,24,43),(0x1074cf,25,40),(6277,25,43),(0x205d2,25,52),(7834,28,51),(0xdf115,29,51),(0x31051,29,52),(0xe30cd,31,36),(31661,31,39),(0xc2025,31,44),(0x5f70c,31,49),(0x6a34a,31,51),(70066,33,51),(0x1ae655,35,36),(59487,35,39),(0xe9c33,35,44),(52721,35,46),(0xc8acd,35,49),(0x1c02ee,36,40),(47950,36,43),(29920,36,54),(0x2bca70,36,55),(23404,39,40),(7774,39,45),(485,39,50),(88514,39,53),(19541,39,55),(1451,39,56),(0x14cab7,40,46),(0xcab71,40,51),(0x9dcdc,40,52),(420,42,43),(17757,43,45),(35743,43,47),(0xcacca,44,55),(0xbabd4,45,53),(0x49ce4,47,49),(0x1c31b8,47,53),(70146,49,50),(0x5390c,49,55),(0x92f04,50,51),(0x1db505,51,51),(69162,51,53),(0x87c7d,51,54),(0x1834d6,51,55),(0x95f62,51,56),(0x5b0c6,52,54),(0x2220b,52,56),(0xc845c,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(702,![29,-19,22,-1,-23,-2,19,-25,-13,-12,-10,13,40]),(1731,![18,11,-13,2,22,-25,-3,-40,4,2,9,18,-15])]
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
theorem conclusion : AffineWireTree.Solves t145 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N145

namespace W113Vega13.C04.N146
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t146
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t146.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x34e8e1d15a0b194deb55e,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020704]⟩,⟨2,0x5b5b0f33a30c1f45135a8,0x110100201100,[.raw 2 0x35dff5f 24 0x1330203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x247a89bc668d22bdde432,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x5a6b0ac0919f57d25208,0x1000210111100,[.raw 2 0x1ff755f 8 0x130022404013402]⟩,⟨2,0x93704eda942b6b600632,0x1110010000211,[.raw 2 0x15f7ff5 11 0x12f02012b192801261907]⟩,⟨2,0x419c47aec55b0a103854,0x1002010111100,[.raw 2 0x1ff755f 6 0x13002013402]⟩,⟨2,0x13d021f1d4ef98ce893f0,0x1001000112100,[.raw 2 0x1f7f5df 8 0x135020137020704]⟩,⟨2,0xe889c61ebca0558fa52,0x1001010110120,[.raw 2 0x1f775df 11 0x1930012b01291907013702]⟩,⟨2,0xbff08a470fd07166c442,0x1001000111200,[.raw 2 0x1f7f57f 17 0x13502052f0a240220021f041b02190f0d]⟩,⟨2,0x194d97290c44e25e7dd9e,0x110110001120,[.raw 2 0x35d7f5f 30 0x136025a375a352d2d012b2823101d021c361912150a1308120a0d01b419]⟩,⟨2,0xaa9d1a18bddc422c1f4e,0x1000100210100,[.raw 2 0x1fdfddf 14 0x12d02013701340130022302070a]⟩,⟨2,0xfafe5ecfac0db85ff40c,0x1001011210011,[.raw 2 0x1f75df5 24 0x3290127022614210a1f1e1a66190a150a12029813013302]⟩,⟨2,0xbaad294039010eac5156,0x1001001110021,[.raw 2 0x1f7d5fd 30 0x5a375a352d2d012b2823101d021c361912150a1308120a0d01b419013602]⟩,⟨2,0x88c610a58f559ed2c5d4,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012f02]⟩,⟨2,0x224248acb472b42c67c8,0x210110001110,[.raw 2 0x3dd7f57 8 0x136020132022304]⟩,⟨2,0xb19bd75f73cb172e8256,0x112101000011,[.raw 2 0x35ddff5 6 0x13402013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t146.length) := [(0xebe8b63bbc7f82f0d3a24,7,20),(0x7413617fbaa9823b07f0a,13,40),(0x15c4f51ea0761667100a4,14,14),(0x54c2379242002858c4c4,14,43),(0x439e9dab35f9cb43f11e4,14,47),(0x1ab5c63dfb24970e6790,15,23),(0x29a7b1240f1736e5cf128,15,51),(0x6651cb2759184cd19a328,15,53),(0xca04402124740ca6f60d8,15,55),(0x43721012b24dde996df7e,16,51),(0x95bc8ed277fcea7512ac4,16,53),(0x10e79e13d180590cdbfc2,17,51),(0x39c23a00b7cbb921fbb0a,17,53),(0x279afa786ed83a2481512,17,55),(0x419353cdefbec0ad4ac,18,45),(0x16a0c889f5e3eeb84b0c,18,49),(0x8c88c2a5be6de076cf552,18,53),(0x507045562084bc8c178a,19,50),(0xe066d461c0cab926ff3a,20,48),(0x84fae73c8bd50326372c,20,54),(0x232ed3571f1461af23cc4,21,48),(0x39cf7ccc2aa0cdd3cc7e,21,50),(0x53c8b271408babde90c4,22,54),(0x171443ba397693b315124,23,24),(0x97708cf5ff40a8528aa00,23,25),(0x40c6fbb6e2ac254e3a374,23,31),(0x39477b3e1cdf30b7e1a,23,43),(0x1604939833581d0bcb698,23,44),(0x48491ccffd3b16c9b2f3e,23,45),(0x33b00eff04b7e344059c6,25,40),(0xf5e26dc4f671837576ea,25,43),(0x1000b832ce0197a2b1e0e,26,49),(0x62a19264bd58b588a7b94,26,55),(0xc85a3827b575811349a10,27,51),(0x44543746dfc201fd3f392,27,55),(0x1797fd1094ed8ce0ae2ac,28,46),(0x8326a79bdf7d815a958,28,50),(0x3ce7d1e90727b35ea216e,28,51),(0x2142c4e9353c5b81ca1f6,28,52),(0x12cf91223c1d28d281440,29,35),(0x17d32f7a698d6ee02a3b6,29,46),(0x2917900598e4f6322b620,29,51),(0x4e15c81d9aee5a714fd3c,29,52),(0x131a8957f4cc26fe94134,30,49),(0xf80fbd46faa640217a30,31,31),(0xd0f61b882b6f16c484e,31,38),(0x45b4646971c454f864dc,31,39),(0x32870d0a935f1724b32,31,45),(0x6061c211c713a66483aba,31,47),(0xb81c1752ec7ebe02ac2a,31,49),(0x4b28ae245a2b57b33a5a8,31,55),(0x260b5a6c2d5cc6df618,32,39),(0x16e3f95d81ca4738bd980,32,46),(0x4c5710194188d08142de,32,50),(0x1d2bb2494a3bd49fa7236,33,46),(0xd55bfaf38b04720c52c0,33,51),(0x4bac24e58215ef78cc270,33,55),(0x16348e4d650e49f13500,35,43),(0x2e8d1ca0a89dc4169b4,38,38),(0x4cc482ef4d747aee3ee,38,51),(0x5c234987b63ebeb26efd,38,54),(0xbd530a9ebdeb1fc2dab7,39,40),(0x97d1e174088ceef1e64,39,43),(0x861e3cb1a746cd5b3404,39,45),(0x90be650b4404648973a,41,50),(0x397b3265ad6467155304,43,45),(0x1c59f80e634b1bebd7aa,43,47),(0x350fdc2a48b5e5805ea6,43,50),(0xd27cc3f6add0db15ef,43,53),(0x2c6fa1a48993d1c082a0,43,55),(0x52ca0869938fbb67e653f,44,44),(0xc62f3fa5f8bdb5b35c6e8,44,47),(0xacabfe7ec29700ef4a257,45,47),(0x863494faa42d062741fc,45,48),(0xa3f05182d75ce1b13ae,47,50),(0x12dd3573d70bd3e4d808f9,48,49)]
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
theorem conclusion : AffineWireTree.Solves t146 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N146

namespace W113Vega13.C04.N147
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t147
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t147.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x31234,0x110100201100,[.raw 2 0x35dff5f 24 0x1330203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x1cad9,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,10028,0x1110010000211,[.raw 2 0x15f7ff5 11 0x12f02012b192801261907]⟩,⟨2,79904,0x110110200110,[.raw 2 0x35d7fd7 15 0x1933012b0129320719090136020304]⟩,⟨2,97156,0x110110201110,[.raw 2 0x35d7f57 33 0x1873301822e052b028422341f3a1e041d021b061a0410020f340d029819013602]⟩,⟨2,59322,0x1001210111000,[.raw 2 0x1f7757f 28 0x12e0201963602ac3401962f01962d062b012a0a213c20781f03db13]⟩,⟨2,55214,0x1000200110100,[.raw 2 0x1fff5df 10 0x12d0201340207020306]⟩,⟨2,0x3afae,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020134020704]⟩,⟨2,0x1894d,0x1001011210011,[.raw 2 0x1f75df5 24 0x3290127022614210a1f1e1a66190a150a12029813013302]⟩,⟨2,31036,0x110100201110,[.raw 2 0x35dff57 21 0x2833012b081d021c08190a1028032d0f0136020704]⟩,⟨2,6341,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t147.length) := [(5493,0,0),(12602,0,1),(12653,0,2),(12047,0,3),(12161,0,4),(12171,0,5),(11648,0,6),(13518,0,7),(12150,0,8),(11620,0,9),(11909,0,10),(11833,0,11),(12126,0,12),(5803,1,1),(9889,1,2),(12201,1,3),(12729,1,4),(12449,1,5),(12138,1,6),(11638,1,7),(13528,1,8),(13360,1,9),(12299,1,10),(12929,1,11),(12204,1,12),(5766,2,2),(12227,2,3),(11948,2,4),(12954,2,5),(13211,2,6),(13335,2,7),(11725,2,8),(12017,2,9),(12840,2,10),(12220,2,11),(13075,2,12),(6131,3,3),(0x629da7,3,4),(12105,3,5),(12099,3,6),(0x5d3dd0,3,7),(12142,3,8),(12104,3,9),(12140,3,10),(12136,3,11),(12066,3,12),(0xb47be,3,15),(0x4ef29,3,24),(0x1e2ae,3,26),(0xbb708,3,31),(0x1ac760,3,46),(0x196b4b,3,47),(0xa71d9,3,48),(0xad8a2,3,50),(6140,4,4),(11814,4,5),(11995,4,6),(11607,4,7),(12257,4,8),(12471,4,9),(12124,4,10),(12330,4,11),(11687,4,12),(5990,5,5),(12239,5,6),(11963,5,7),(11609,5,8),(11833,5,9),(12138,5,10),(11928,5,11),(11891,5,12),(5959,6,6),(12840,6,7),(11734,6,8),(11374,6,9),(11757,6,10),(11489,6,11),(12648,6,12),(5287,7,7),(10927,7,8),(11661,7,9),(12273,7,10),(11853,7,11),(12400,7,12),(0x204ab1,7,36),(0x53f436,7,49),(0x69471,7,52),(6371,8,8),(12868,8,9),(12035,8,10),(12587,8,11),(11168,8,12),(6229,9,9),(11613,9,10),(12137,9,11),(11726,9,12),(5878,10,10),(11714,10,11),(12591,10,12),(0x205eb,10,46),(7299,10,47),(6024,11,11),(12109,11,12),(0x8dc73,11,49),(5739,12,12),(0x33fcb,12,43),(0xd3ffe,13,36),(0x4cf58,13,49),(0x1e47c5,13,51),(27596,15,36),(47766,15,49),(70,21,43),(2173,22,43),(0x255be,23,54),(14984,24,36),(0x37443,25,50),(53161,25,53),(1764,29,39),(0x3e989,29,47),(88997,29,51),(0x95268,29,52),(0xac00e,31,35),(0x70106,31,36),(8518,31,39),(1876,31,43),(0x76114,31,51),(0xb6622,31,52),(0x3a8a0,31,54),(0x26988,33,52),(86455,35,43),(2588,35,46),(30482,36,38),(56634,36,43),(0x154327,36,46),(0x1ff0cb,36,51),(1060,38,49),(12404,38,51),(27051,39,40),(629,39,43),(12258,39,47),(50505,39,48),(19962,39,51),(26423,39,53),(1304,42,43),(145,43,43),(47232,43,47),(73790,43,51),(27034,43,52),(8779,43,54),(0xbe39a,44,46),(0x432e8,44,47),(0xa7cdd,46,47),(0x4cdcb,46,49),(0x21c10e,46,51),(0x2b74cc,46,54),(14873,47,49),(0x727eb,47,53),(0x3b94b,48,49),(0x1bc593,48,52),(0x13552f,49,51),(0x1b16e6,50,51),(3669,50,52),(0x83b91,50,54),(0x4d1be2,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1042,![3,1,-1,0,-3,4,0,0,0,0,-3,0,-2]),(122,![9,-40,38,0,-12,13,15,22,-34,-34,0,-22,35]),(0x1c914,![2,0,0,0,-3,4,1,2,0,0,-1,-4,-3]),(2456,![30,-25,21,0,-2,7,2,-30,-13,-17,-14,-18,40]),(428,![26,6,-7,0,-7,-11,17,-40,-9,17,15,16,-25])]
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
theorem conclusion : AffineWireTree.Solves t147 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N147

namespace W113Vega13.C04.N149
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t149.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0xc99f2ff,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x7ee7757,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d02013601340130020308]⟩,⟨2,0x273607d,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201360134013006]⟩,⟨2,0x8b8ec91,0x1000200110100,[.raw 2 0x1fff5df 12 0x12d02013501340130020308]⟩,⟨2,0x5f6ad72,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201350134013006]⟩,⟨2,0x1287ed9f,0x110100201100,[.raw 2 0x35dff5f 24 0x1330203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x367778a,0x110021000111,[.raw 2 0x35fdfd5 6 0x13602012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t149.length) := [(0x41ff8,0,0),(0x83d8c,0,1),(0x8401a,0,2),(0x83ec0,0,3),(0x83d89,0,4),(0x83f4e,0,5),(0x83f33,0,6),(0x83eb2,0,7),(0x83d4f,0,8),(0x83dd7,0,9),(0x83e82,0,10),(0x83f70,0,11),(0x8412a,0,12),(0x41fb8,1,1),(0x83deb,1,2),(0x83f38,1,3),(0x8402a,1,4),(0x83e37,1,5),(0x83f03,1,6),(0x84131,1,7),(0x8413c,1,8),(0x83cf0,1,9),(0x83f40,1,10),(0x83e6c,1,11),(0x83ec9,1,12),(0x41ffe,2,2),(0x83f38,2,3),(0x83d72,2,4),(0x83ffa,2,5),(0x83e71,2,6),(0x83de2,2,7),(0x83d65,2,8),(0x84093,2,9),(0x83e9f,2,10),(0x83e70,2,11),(0x83f25,2,12),(0x41f60,3,3),(0x83ebf,3,4),(0x83ec0,3,5),(0x83ec0,3,6),(0x83eb6,3,7),(0x83ec6,3,8),(0x83ed9,3,9),(0x83eba,3,10),(0x83ecf,3,11),(0x83ed0,3,12),(0x4a62665,3,17),(0x898c0c,3,21),(0x6a57f25,3,22),(0x11059c0a,3,26),(0x40ef0243,3,27),(0x3bc5e818,3,28),(0xf366ee1,3,30),(0xfb0d52,3,31),(0x21a5a6a9,3,33),(0x4204e,4,4),(0x83e86,4,5),(0x83f34,4,6),(0x83c0a,4,7),(0x83eb5,4,8),(0x842d9,4,9),(0x84000,4,10),(0x83f67,4,11),(0x83aa5,4,12),(0x41f4c,5,5),(0x83f33,5,6),(0x83df2,5,7),(0x83df5,5,8),(0x83e27,5,9),(0x83e7b,5,10),(0x83f62,5,11),(0x8409f,5,12),(0x41f67,6,6),(0x83d7b,6,7),(0x83e18,6,8),(0x840da,6,9),(0x83f2f,6,10),(0x83ec1,6,11),(0x83d99,6,12),(0x4206d,7,7),(0x84135,7,8),(0x840d3,7,9),(0x83ec9,7,10),(0x83f88,7,11),(0x83e2b,7,12),(0x9450e59f,7,49),(0x769e644,7,53),(0x420c7,8,8),(0x83f42,8,9),(0x83f48,8,10),(0x83ebb,8,11),(0x83d20,8,12),(0x14c9f0f,8,43),(0x41a8a,9,9),(0x83dd8,9,10),(0x83e7f,9,11),(0x843b4,9,12),(0x41f33,10,10),(0x83ef8,10,11),(0x83ec9,10,12),(0x8c033c07,10,46),(0x30edee3,10,50),(0xe470f6a,10,53),(0x41f1b,11,11),(0x83ed0,11,12),(0x633813c,11,44),(0x41efa,12,12),(0x39fc91de,12,23),(0x1e5edc5,12,24),(0x9967ce57,12,40),(0xb467bf2,12,43),(0x23940ab0,13,44),(0x19cd770,13,45),(0x1970edb5,14,51),(0x210618,15,43),(0xadedbfc,15,51),(0x63f7f0a,17,51),(0x106bc13,19,43),(0x5fc831,20,24),(0x89345b,20,43),(0xd424085,20,51),(0x65e5d4,21,43),(0x22180f0,23,25),(0x8bc0cd,23,39),(0xfb8f26,23,43),(0x1ba8d94,24,25),(0x955bcd,24,43),(0x97d9b36,25,31),(0x311096df,25,40),(0xc4ff901,27,51),(0x18ec37ba,28,51),(0x1b8601bc,29,51),(0x1c36ba97,29,52),(0x2b708453,29,53),(0xa12b58,30,43),(0x235a50b0,31,51),(0x1c0e0f,32,43),(0x1303db36,32,46),(0x546902c,32,52),(0x17d1d12f,33,51),(0xc9f11,35,39),(0x7e19eb0c,35,44),(0x481845,36,43),(0x3f13222,36,48),(0x10c87ee,38,51),(0x44643c,38,52),(0x47894c,38,53),(0xbe0701,39,47),(0x1a7d349,39,48),(0x58aecd,39,49),(0x38180e1,39,54),(0x78dd0492,40,46),(0x87c42dfb,40,53),(0x3ade7830,44,46),(0x36b6725d,44,47),(0x8f5c84c,45,45),(0xae4f485,45,46),(0x15f2c106,46,46),(0x4b6d621,47,49),(0x1916f9d2,48,49),(0x5073aeb8,48,52),(0x4b6d057f,48,53),(0x7fa45c4,49,50),(0x2d50ece1,49,54),(0x16d4363b,50,51),(0x39521c07,51,51),(0x40e719e4,52,54),(0x4fb6fd42,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x46ec2,![11,-2,1,0,4,4,0,16,9,-40,-10,-6,9]),(0x28567d2,![0,1,-2,0,4,-2,-3,0,2,0,1,0,-3]),(0x88553,![15,8,-7,0,-30,15,-19,14,-1,40,10,-13,-24]),(0xaba88,![5,-3,3,0,3,-14,3,-40,-6,28,3,13,4]),(0x3751d,![26,-10,12,0,-40,14,-12,18,-11,1,-6,-4,21]),(0x1160f6,![5,10,-11,0,-16,4,-5,-14,-1,40,-4,8,-23]),(0x12cfc7,![9,-20,16,0,11,4,11,-40,-31,5,-3,4,13])]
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
theorem conclusion : AffineWireTree.Solves t149 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N149

namespace W113Vega13.C04.N150
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t150
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t150.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x9e930259ebbb503a7c,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12f020136020604]⟩,⟨2,0x8be4422eda801cfc50,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨2,0x68a5a09bdf56fb6230,0x2110011000111,[.raw 2 0x35f5fd5 8 0x12f020604013602]⟩,⟨2,0x1ef1a0cfd3a0d3cde4c,0x1000200110100,[.raw 2 0x1fff5df 12 0x12d02013501340130020308]⟩,⟨2,0x479c473ab5a5bbd0e68,0x110100201100,[.raw 2 0x35dff5f 24 0x1330203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x8192443b59721a4064,0x110211000111,[.raw 2 0x35f5fd5 21 0x5351e2f1e2d01290c20221f181b0c197811013602]⟩,⟨2,0x53a69dc63550bdaaa4,0x1110210000110,[.raw 2 0x15f7fd7 15 0x19361935192f012b0126190b012802]⟩,⟨2,0x1d6213271fbbe5292f0,0x1001020111100,[.raw 2 0x1f7f55f 6 0x13002013502]⟩,⟨2,0x225428215f03afcfc70,0x1001200111000,[.raw 2 0x1f7f57f 21 0x1360205351e2f1e2d01290c20221f181b0c197811]⟩,⟨2,0xbbb3c3266529baaddc,0x1000100210100,[.raw 2 0x1fdfddf 14 0x12d02013501340130022302030a]⟩,⟨2,0x83729e032212ff79d8,0x1001000110120,[.raw 2 0x1f7f5df 33 0x3c23601e13001e12d202b072a04a623281d321c140e018c0d05a3150135020304]⟩,⟨2,0x157b719fd8423b2b514,0x110200101100,[.raw 2 0x35ff75f 32 0x133025536783523321931232d0a2b01260e1f0e1d0e185a170414420d01e11b]⟩,⟨2,0x5f8cb7a8dbf8d20624,0x2001101111000,[.raw 2 0x3f5d57f 8 0x136020604012f02]⟩,⟨2,0x1744115fdaf546ece4,0x1002010111100,[.raw 2 0x1ff755f 6 0x13002013402]⟩,⟨2,0x15ac16bc61c6d299f4,0x1001211010011,[.raw 2 0x1f75df5 32 0x5536783523321931232d0a2b01260e1f0e1d0e185a170414420d01e11b013302]⟩,⟨2,0xff5155054ef4219140,0x1001011210011,[.raw 2 0x1f75df5 24 0x3290127022614210a1f1e1a66190a150a12029813013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t150.length) := [(0x11dedc65b1fa3fcb1948,3,15),(0x1e4e47d5e0950fa7760,3,19),(0x12dc3215a2d85450220,3,32),(0x1053d0c172aa90f1a588,3,33),(0x8ef7fe5bdeb81f5414,3,42),(0x1c0e4c2f08b25b49e38,11,49),(0x7e83dadf59a205b280,13,45),(0x1f0c20b52e5fb9f5148,13,50),(0x1628872dafb3d5dc0d8,13,54),(0x273afaff2bfeadd118,14,43),(0xb65dc7068e0a336fc4,14,50),(0x2bfa939a6086f9caa50,15,49),(0x37361bf81060a79d53c,15,51),(0x241a5600c7200a1ce4,16,43),(0x36bde7b70ac58f4a3b0,18,35),(0x19026c90861d298d24,18,43),(0x45229efe638814c1318,18,44),(0xdc22ef39a2077bf904,18,50),(0x237cd2f314527c110,21,43),(0x32a322fc4cbc790e6b0,21,48),(0x4d818010fd32263254,21,50),(0x120ef607b540ec86708,22,31),(0x1602408401bbf6a3a94,22,47),(0x3d033343989479e7d8,22,48),(0x34da14f88900fe73d8,22,50),(0x84f40627c90ace0bb28,23,25),(0x17cd25fb8847e65c884,23,40),(0x160b5bf76f67cb5b24,23,43),(0x1019f640c22ef89b308,24,49),(0x388bffec33702550c48,24,51),(0x8798640ab9c02162e74,24,53),(0x1d93ef06bf054af11c0,25,31),(0x38c96f40e43384c6450,25,40),(0x101b4612118204b334c,25,43),(0x4c7161c273d35846a10,25,49),(0x255ed0cf50209e53934,25,54),(0x4a109a0631bda6c3916,26,54),(0x35e547e0e9b00d3eb8,27,29),(0x85819225c750a247b34,27,51),(0x1133d31a903f3399784,27,53),(0x325cae001452452e34,28,50),(0x144824cd3c9f0903d08,28,54),(0xbb125d216d015e9fb0,29,29),(0x1bbb392c4d8fa06949c,29,51),(0x19f8e4cb85523a5e900,29,52),(0xd182991776ea1473e4,30,49),(0x23f0259ef1af8985d88,31,31),(0x2d93c2d4ebb2f62a60,31,32),(0x53017df72ef51197d20,31,35),(0x1c57493cf9c81ef080,31,43),(0x3ee302635a92801ae4c,31,53),(0x11c749c9b02f8e04ac4,32,44),(0x1c2015cde569be23370,32,47),(0x22d772f8812d88a4af0,32,54),(0x837b587b7f333820b8,33,35),(0x137f0bf9cbeaa84398,33,47),(0x60e1f441bb5dd8755c,33,51),(0x472c5db3b0dc41ca000,35,50),(0x15418cf3d7543cd62,38,43),(0x7762deba7211049ec,38,45),(0xbfdd5fa491395e29c,38,51),(0xcc5228f34a725265f,38,54),(0x47b7ff230c7ab9741a,39,40),(0x30815c104f20e0e20,39,43),(0x43256126ff96216ade,39,45),(0x2dbaf0543394b1e30c,40,46),(0xfe709d7d3849e3191e6,40,53),(0x1a8f88d56bf0d65ec,42,43),(0x2274e3aeeb5cbe456c,43,44),(0x963e4bf36c86513e0,43,45),(0x159e1956be38292eca,43,47),(0xaa6aa056a83521a5e8c,44,44),(0x6a27d4e47f0193b31a0,46,49),(0x7aaceca04fa16a05ca2,47,47),(0x155d1f7716f34f37ab47,48,54),(0x72a5f10582f9b405f24,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t150 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N150

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve150 : AffineWireTree.Solves t150 goal := N150.conclusion
theorem solve149 : AffineWireTree.Solves t149 goal := N149.conclusion
theorem solve148 : AffineWireTree.Solves t148 goal := AffineWireTree.combine t148 l148 goal solve149 solve150
theorem solve147 : AffineWireTree.Solves t147 goal := N147.conclusion
theorem solve146 : AffineWireTree.Solves t146 goal := N146.conclusion
theorem solve145 : AffineWireTree.Solves t145 goal := N145.conclusion
theorem solve144 : AffineWireTree.Solves t144 goal := N144.conclusion
theorem solve143 : AffineWireTree.Solves t143 goal := AffineWireTree.combine t143 l143 goal solve144 solve145
theorem solve142 : AffineWireTree.Solves t142 goal := AffineWireTree.combine t142 l142 goal solve143 solve146
theorem solve141 : AffineWireTree.Solves t141 goal := AffineWireTree.combine t141 l141 goal solve142 solve147
theorem solve140 : AffineWireTree.Solves t140 goal := AffineWireTree.combine t140 l140 goal solve141 solve148
theorem solve139 : AffineWireTree.Solves t139 goal := N139.conclusion
theorem solve138 : AffineWireTree.Solves t138 goal := N138.conclusion
theorem solve137 : AffineWireTree.Solves t137 goal := AffineWireTree.combine t137 l137 goal solve138 solve139
theorem solve136 : AffineWireTree.Solves t136 goal := N136.conclusion
theorem solve135 : AffineWireTree.Solves t135 goal := AffineWireTree.combine t135 l135 goal solve136 solve137
theorem solve134 : AffineWireTree.Solves t134 goal := N134.conclusion
theorem solve133 : AffineWireTree.Solves t133 goal := N133.conclusion
theorem solve132 : AffineWireTree.Solves t132 goal := N132.conclusion
theorem solve131 : AffineWireTree.Solves t131 goal := AffineWireTree.combine t131 l131 goal solve132 solve133
theorem solve130 : AffineWireTree.Solves t130 goal := AffineWireTree.combine t130 l130 goal solve131 solve134
theorem solve129 : AffineWireTree.Solves t129 goal := AffineWireTree.combine t129 l129 goal solve130 solve135
theorem solve128 : AffineWireTree.Solves t128 goal := N128.conclusion
theorem solve127 : AffineWireTree.Solves t127 goal := AffineWireTree.combine t127 l127 goal solve128 solve129
theorem solve126 : AffineWireTree.Solves t126 goal := AffineWireTree.combine t126 l126 goal solve127 solve140
theorem solve125 : AffineWireTree.Solves t125 goal := N125.conclusion
theorem solve124 : AffineWireTree.Solves t124 goal := N124.conclusion
theorem solve123 : AffineWireTree.Solves t123 goal := AffineWireTree.combine t123 l123 goal solve124 solve125
theorem solve122 : AffineWireTree.Solves t122 goal := N122.conclusion
theorem solve121 : AffineWireTree.Solves t121 goal := N121.conclusion
theorem solve120 : AffineWireTree.Solves t120 goal := AffineWireTree.combine t120 l120 goal solve121 solve122
theorem solve119 : AffineWireTree.Solves t119 goal := AffineWireTree.combine t119 l119 goal solve120 solve123
theorem solve118 : AffineWireTree.Solves t118 goal := N118.conclusion
theorem solve117 : AffineWireTree.Solves t117 goal := N117.conclusion
theorem solve116 : AffineWireTree.Solves t116 goal := AffineWireTree.combine t116 l116 goal solve117 solve118
theorem solve115 : AffineWireTree.Solves t115 goal := N115.conclusion
theorem solve114 : AffineWireTree.Solves t114 goal := N114.conclusion
theorem solve113 : AffineWireTree.Solves t113 goal := AffineWireTree.combine t113 l113 goal solve114 solve115
theorem solve112 : AffineWireTree.Solves t112 goal := AffineWireTree.combine t112 l112 goal solve113 solve116
theorem solve111 : AffineWireTree.Solves t111 goal := AffineWireTree.combine t111 l111 goal solve112 solve119
theorem solve110 : AffineWireTree.Solves t110 goal := N110.conclusion
theorem solve109 : AffineWireTree.Solves t109 goal := AffineWireTree.combine t109 l109 goal solve110 solve111
theorem solve108 : AffineWireTree.Solves t108 goal := N108.conclusion
theorem solve107 : AffineWireTree.Solves t107 goal := N107.conclusion
theorem solve106 : AffineWireTree.Solves t106 goal := N106.conclusion
theorem solve105 : AffineWireTree.Solves t105 goal := AffineWireTree.combine t105 l105 goal solve106 solve107
theorem solve104 : AffineWireTree.Solves t104 goal := AffineWireTree.combine t104 l104 goal solve105 solve108
theorem solve103 : AffineWireTree.Solves t103 goal := AffineWireTree.combine t103 l103 goal solve104 solve109
theorem solve102 : AffineWireTree.Solves t102 goal := N102.conclusion
theorem solve101 : AffineWireTree.Solves t101 goal := N101.conclusion
theorem solve100 : AffineWireTree.Solves t100 goal := AffineWireTree.combine t100 l100 goal solve101 solve102
theorem solve99 : AffineWireTree.Solves t99 goal := N99.conclusion
theorem solve98 : AffineWireTree.Solves t98 goal := N98.conclusion
theorem solve97 : AffineWireTree.Solves t97 goal := AffineWireTree.combine t97 l97 goal solve98 solve99
theorem solve96 : AffineWireTree.Solves t96 goal := AffineWireTree.combine t96 l96 goal solve97 solve100
theorem solve95 : AffineWireTree.Solves t95 goal := AffineWireTree.combine t95 l95 goal solve96 solve103
theorem solve94 : AffineWireTree.Solves t94 goal := N94.conclusion
theorem solve93 : AffineWireTree.Solves t93 goal := N93.conclusion
theorem solve92 : AffineWireTree.Solves t92 goal := AffineWireTree.combine t92 l92 goal solve93 solve94
theorem solve91 : AffineWireTree.Solves t91 goal := N91.conclusion
theorem solve90 : AffineWireTree.Solves t90 goal := N90.conclusion
theorem solve89 : AffineWireTree.Solves t89 goal := N89.conclusion
theorem solve88 : AffineWireTree.Solves t88 goal := AffineWireTree.combine t88 l88 goal solve89 solve90
theorem solve87 : AffineWireTree.Solves t87 goal := N87.conclusion
theorem solve86 : AffineWireTree.Solves t86 goal := N86.conclusion
theorem solve85 : AffineWireTree.Solves t85 goal := AffineWireTree.combine t85 l85 goal solve86 solve87
theorem solve84 : AffineWireTree.Solves t84 goal := AffineWireTree.combine t84 l84 goal solve85 solve88
theorem solve83 : AffineWireTree.Solves t83 goal := AffineWireTree.combine t83 l83 goal solve84 solve91
theorem solve82 : AffineWireTree.Solves t82 goal := AffineWireTree.combine t82 l82 goal solve83 solve92
theorem solve81 : AffineWireTree.Solves t81 goal := AffineWireTree.combine t81 l81 goal solve82 solve95
theorem solve80 : AffineWireTree.Solves t80 goal := N80.conclusion
theorem solve79 : AffineWireTree.Solves t79 goal := N79.conclusion
theorem solve78 : AffineWireTree.Solves t78 goal := AffineWireTree.combine t78 l78 goal solve79 solve80
theorem solve77 : AffineWireTree.Solves t77 goal := N77.conclusion
theorem solve76 : AffineWireTree.Solves t76 goal := AffineWireTree.combine t76 l76 goal solve77 solve78
theorem solve75 : AffineWireTree.Solves t75 goal := N75.conclusion
theorem solve74 : AffineWireTree.Solves t74 goal := N74.conclusion
theorem solve73 : AffineWireTree.Solves t73 goal := AffineWireTree.combine t73 l73 goal solve74 solve75
theorem solve72 : AffineWireTree.Solves t72 goal := AffineWireTree.combine t72 l72 goal solve73 solve76
theorem solve71 : AffineWireTree.Solves t71 goal := N71.conclusion
theorem solve70 : AffineWireTree.Solves t70 goal := N70.conclusion
theorem solve69 : AffineWireTree.Solves t69 goal := AffineWireTree.combine t69 l69 goal solve70 solve71
theorem solve68 : AffineWireTree.Solves t68 goal := N68.conclusion
theorem solve67 : AffineWireTree.Solves t67 goal := N67.conclusion
theorem solve66 : AffineWireTree.Solves t66 goal := N66.conclusion
theorem solve65 : AffineWireTree.Solves t65 goal := N65.conclusion
theorem solve64 : AffineWireTree.Solves t64 goal := AffineWireTree.combine t64 l64 goal solve65 solve66
theorem solve63 : AffineWireTree.Solves t63 goal := AffineWireTree.combine t63 l63 goal solve64 solve67
theorem solve62 : AffineWireTree.Solves t62 goal := AffineWireTree.combine t62 l62 goal solve63 solve68
theorem solve61 : AffineWireTree.Solves t61 goal := N61.conclusion
theorem solve60 : AffineWireTree.Solves t60 goal := AffineWireTree.combine t60 l60 goal solve61 solve62
theorem solve59 : AffineWireTree.Solves t59 goal := N59.conclusion
theorem solve58 : AffineWireTree.Solves t58 goal := AffineWireTree.combine t58 l58 goal solve59 solve60
theorem solve57 : AffineWireTree.Solves t57 goal := N57.conclusion
theorem solve56 : AffineWireTree.Solves t56 goal := AffineWireTree.combine t56 l56 goal solve57 solve58
theorem solve55 : AffineWireTree.Solves t55 goal := AffineWireTree.combine t55 l55 goal solve56 solve69
theorem solve54 : AffineWireTree.Solves t54 goal := AffineWireTree.combine t54 l54 goal solve55 solve72
theorem solve53 : AffineWireTree.Solves t53 goal := AffineWireTree.combine t53 l53 goal solve54 solve81
theorem solve52 : AffineWireTree.Solves t52 goal := AffineWireTree.combine t52 l52 goal solve53 solve126
end W113Vega13.C04

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C04 FlatVega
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 4 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = false
      rw [pair1]
      exact decide_eq_false (not_le.mpr h1)
    · change decide (11 / 50 ≤ pairMass w 2) = true
      rw [pair2]
      exact decide_eq_true h2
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
    have v0 : Valid t0 x := CanonicalCaseTable.valid 4 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 4412 := eval_mask w 4412 l0 (by decide +kernel)
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 4412 (by decide)
    have e1 : evalLinear l1 x = signedMass w 4404 := eval_mask w 4404 l1 (by decide +kernel)
    have v2 : Valid t2 x := by
      refine push_valid 38 t1 ⟨l1, false⟩ x v1 ?_
      change 0 ≤ evalLinear l1 x
      rw [e1]
      exact hpos 4404 (by decide)
    have e2 : evalLinear l2 x = signedMass w 5048 := eval_mask w 5048 l2 (by decide +kernel)
    have v3 : Valid t3 x := by
      refine push_valid 38 t2 ⟨l2, false⟩ x v2 ?_
      change 0 ≤ evalLinear l2 x
      rw [e2]
      exact hpos 5048 (by decide)
    have e3 : evalLinear l3 x = signedMass w 7303 := eval_mask w 7303 l3 (by decide +kernel)
    have v4 : Valid t4 x := by
      refine push_valid 38 t3 ⟨l3, false⟩ x v3 ?_
      change 0 ≤ evalLinear l3 x
      rw [e3]
      exact hpos 7303 (by decide)
    have e4 : evalLinear l4 x = signedMass w 4796 := eval_mask w 4796 l4 (by decide +kernel)
    have v5 : Valid t5 x := by
      refine push_valid 38 t4 ⟨l4, false⟩ x v4 ?_
      change 0 ≤ evalLinear l4 x
      rw [e4]
      exact hpos 4796 (by decide)
    have e5 : evalLinear l5 x = signedMass w 5767 := eval_mask w 5767 l5 (by decide +kernel)
    have v6 : Valid t6 x := by
      refine push_valid 38 t5 ⟨l5, false⟩ x v5 ?_
      change 0 ≤ evalLinear l5 x
      rw [e5]
      exact hpos 5767 (by decide)
    have e6 : evalLinear l6 x = signedMass w 1198 := eval_mask w 1198 l6 (by decide +kernel)
    have v52 : Valid t52 x := by
      refine push_valid 38 t6 ⟨negLinear l6, true⟩ x v6 ?_
      change 0 < evalLinear (negLinear l6) x
      rw [evalLinear_neg, e6]
      exact neg_pos.mpr (hneg 1198 (by decide))
    exact solve52 x (fun j => hw.nonneg _) (weights_mass w hw) v52
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := W113Vega13.PhysicalCase.solution
