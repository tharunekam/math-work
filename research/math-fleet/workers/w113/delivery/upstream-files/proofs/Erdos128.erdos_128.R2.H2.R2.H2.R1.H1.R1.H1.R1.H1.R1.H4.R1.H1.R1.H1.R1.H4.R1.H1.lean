import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
def t1082 := AffineClosure.negative t4 l4
def l1082 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t1400 := AffineClosure.negative t1082 l1082
def l1400 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t1401 := AffineClosure.positive t1400 l1400
def l1401 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1402 := AffineClosure.positive t1401 l1401
def l1402 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t1403 := AffineClosure.positive t1402 l1402
def l1403 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t1404 := AffineClosure.positive t1403 l1403
def l1404 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1405 := AffineClosure.positive t1404 l1404
def l1405 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t1406 := AffineClosure.positive t1405 l1405
def l1406 : Linear 13 := ![-1,1,1,-1,1,-1,-1,1,-1,1,1,1,-1]
def t1407 := AffineClosure.positive t1406 l1406
def t1408 := AffineClosure.negative t1406 l1406
def t1409 := AffineClosure.negative t1405 l1405
def l1409 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t1410 := AffineClosure.positive t1409 l1409
def l1410 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,1,1,1,-1]
def t1411 := AffineClosure.positive t1410 l1410
def t1412 := AffineClosure.negative t1410 l1410
def t1413 := AffineClosure.negative t1409 l1409
def t1414 := AffineClosure.negative t1404 l1404
def l1414 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1415 := AffineClosure.positive t1414 l1414
def t1416 := AffineClosure.negative t1414 l1414
def t1417 := AffineClosure.negative t1403 l1403
def l1417 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1418 := AffineClosure.positive t1417 l1417
def t1419 := AffineClosure.negative t1417 l1417
def l1419 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t1420 := AffineClosure.positive t1419 l1419
def l1420 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t1421 := AffineClosure.positive t1420 l1420
def l1421 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t1422 := AffineClosure.positive t1421 l1421
def l1422 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1423 := AffineClosure.positive t1422 l1422
def t1424 := AffineClosure.negative t1422 l1422
def t1425 := AffineClosure.negative t1421 l1421
def t1426 := AffineClosure.negative t1420 l1420
def t1427 := AffineClosure.negative t1419 l1419
def l1427 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t1428 := AffineClosure.positive t1427 l1427
def t1429 := AffineClosure.negative t1427 l1427
def t1430 := AffineClosure.negative t1402 l1402
def l1430 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1431 := AffineClosure.positive t1430 l1430
def l1431 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1432 := AffineClosure.positive t1431 l1431
def l1432 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1433 := AffineClosure.positive t1432 l1432
def t1434 := AffineClosure.negative t1432 l1432
def t1435 := AffineClosure.negative t1431 l1431
def l1435 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t1436 := AffineClosure.positive t1435 l1435
def l1436 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1437 := AffineClosure.positive t1436 l1436
def t1438 := AffineClosure.negative t1436 l1436
def t1439 := AffineClosure.negative t1435 l1435
def t1440 := AffineClosure.negative t1430 l1430
def l1440 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1441 := AffineClosure.positive t1440 l1440
def l1441 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t1442 := AffineClosure.positive t1441 l1441
def t1443 := AffineClosure.negative t1441 l1441
def l1443 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1444 := AffineClosure.positive t1443 l1443
def t1445 := AffineClosure.negative t1443 l1443
def l1445 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t1446 := AffineClosure.positive t1445 l1445
def l1446 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1447 := AffineClosure.positive t1446 l1446
def t1448 := AffineClosure.negative t1446 l1446
def t1449 := AffineClosure.negative t1445 l1445
def l1449 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1450 := AffineClosure.positive t1449 l1449
def l1450 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1451 := AffineClosure.positive t1450 l1450
def t1452 := AffineClosure.negative t1450 l1450
def t1453 := AffineClosure.negative t1449 l1449
def t1454 := AffineClosure.negative t1440 l1440
def l1454 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1455 := AffineClosure.positive t1454 l1454
def l1455 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1456 := AffineClosure.positive t1455 l1455
def l1456 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1457 := AffineClosure.positive t1456 l1456
def t1458 := AffineClosure.negative t1456 l1456
def t1459 := AffineClosure.negative t1455 l1455
def t1460 := AffineClosure.negative t1454 l1454
def t1461 := AffineClosure.negative t1401 l1401
def l1461 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t1462 := AffineClosure.positive t1461 l1461
def l1462 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1463 := AffineClosure.positive t1462 l1462
def l1463 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t1464 := AffineClosure.positive t1463 l1463
def t1465 := AffineClosure.negative t1463 l1463
def t1466 := AffineClosure.negative t1462 l1462
def t1467 := AffineClosure.negative t1461 l1461
def l1467 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t1468 := AffineClosure.positive t1467 l1467
def t1469 := AffineClosure.negative t1467 l1467
def l1469 : Linear 13 := ![-1,-1,-1,1,-1,1,-1,1,1,1,-1,-1,1]
def t1470 := AffineClosure.positive t1469 l1469
def t1471 := AffineClosure.negative t1469 l1469
end W113Vega13.C00

namespace W113Vega13.C00.N1407
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1407
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1407.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x35de27fdbc3febde,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c023c370a331932232f02280a210a1d18197811]⟩,⟨2,0x3ac063095686e90,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c0205370f3605320a2f0f2b0a23021c061b02190a0e3215]⟩,⟨2,0x184af9e8a863dde6,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020c04]⟩,⟨2,0x200297e96dac644a,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x1a82101a71dda520,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩,⟨2,0x409394ca737c35e,0x111011200011,[.raw 2 0x3575ff5 29 0x7d377d3204bf3002f72f0a2a022903281e1d141c02981904f115012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1407.length) := [(0x4c63c5a7f3998fe,3,39),(0x193bd79b77a5000c,13,47),(0x6bd0472deb042bc,13,48),(0xe50334c397f5238,14,22),(0x2569256c98abae24,14,35),(0x64d756308418370a,14,44),(0x42145a2ac1303922,14,48),(0x1b146d7f4a85622,15,48),(0xbd8d7ecbe06ee34,16,29),(0x4818e5cfe48f0c,16,51),(0x2032189f53a83e48,18,49),(0x42cdaed1e0bfbfa,18,55),(0x2293a6fab5f132f6,20,43),(0x1035752dec3c6fca,20,47),(0x12f36bf2267a4b0,20,48),(0xece3332c50dc926,21,48),(0x462ee8f596a160,22,23),(0x79124c2a9cb5428,22,25),(0x2d5d3e648e6b2e6,22,39),(0x38bd9929539c3a,22,42),(0x2a1276d9b5af7c82,22,44),(0x1b312a85ea5bd006,22,45),(0x4fc39e9f3faea2a,22,54),(0x2d6c01c921e5284,23,26),(0x174f4fc30681570c,24,26),(0x3b13a6cf56f7c284,24,34),(0x34829c4315af8cae,24,43),(0x3a3bca27be2f6d7e,24,46),(0x30fb377ffee79334,24,53),(0x223a5ab2a41f4a38,24,55),(0x2d1ae73f37137ee4,25,25),(0x18e794f0fcf11bc8,25,26),(0x2ad817fb30760d4,25,29),(0x3d121dcb75cc56d4,25,44),(0x2abff500e1083024,25,45),(0x3221fdc75ee853ba,25,46),(0x3ff93e5951794ace,25,52),(0x21e2aee32d76f566,25,53),(0x770ee306c37b0f2e,25,54),(0x11e1c92687a13802,26,44),(0x246cbdcf9505fccc,26,45),(0x6ca12e4dc46d5288,26,52),(0x31b2789e18f3f788,28,52),(0x5a93c3e88fec598,29,47),(0x4829bf400741d458,30,44),(0x33ccfb173dc619fc,30,52),(0x48eb033fa2f472c,30,53),(0x193ae1d58ad7772a,31,45),(0x2f2364ac8c97245e,32,44),(0x15529007a051f320,32,52),(0x15d6918d605eef96,32,53),(0x45ec5236f55a6d28,33,48),(0x2a7c4fc530e8b12e,33,52),(0xde13073614b462f0,34,46),(0xd0363884345288,35,42),(0xd3790c26ca8d1cc0,35,44),(0x88bc23c98ac9376,35,51),(0x188ea064618311,38,44),(0x206e093be18da9a,38,48),(0x1dfb652b682547c,39,44),(0xac63f6db76ef54d,39,54),(0x1761e5393057ebb,40,43),(0x29eb795b3e65c27,40,47),(0x1bc8eebad4a4654,40,52),(0x2841aad6563a27b,41,43),(0xa087dce3e3b2e35,41,47),(0x2425455207ed1e0,41,52),(0xed29d1305b098,42,47),(0x4dc8d97189e499dc,43,51),(0x47916dc0daa8b970,43,53),(0x9eea47d52f46ff7,45,45),(0x5135863ba36b2a38,45,46),(0x654fc946c3813638,45,54),(0xd89a21d58351c50,46,48),(0x82b79101156022a,46,52),(0x1887104eb5ef246a,47,51),(0x25e4eed74833b643,48,54),(0x18f5554cb1415166,48,55),(0x142717e4ba795f6c,51,53),(0x6f89d4373683541f,52,54),(0x71c4e1dc29145adc,52,55),(0x4e07350cb2fa4bf7,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1a0eed665afe2064,![0,1,1,3,0,-1,-1,-1,-4,0,0,2,3]),(0x23d815e39af4a8,![7,20,40,0,-36,1,14,-6,1,7,-36,1,1])]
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
theorem conclusion : AffineWireTree.Solves t1407 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1407

namespace W113Vega13.C00.N1408
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1408.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0xe85827193b234304c,0x1000100111200,[.raw 2 0x1fdf57f 19 0x12c020a36052f0a2b0a23041b040e020d190f]⟩,⟨2,0x514af8f21029f4868,0x100100111200,[.raw 2 0x37df57f 17 0x12b0205370f360a2c0214040e040d140d]⟩,⟨2,0x34784d90700e17378,0x100100211100,[.raw 2 0x37dfd5f 17 0x12b02053705360a3004190214040d0a0d]⟩,⟨2,0x4fafdd126278d9d08,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0xb4802f73c55ee63c,0x111011000211,[.raw 2 0x3575ff5 19 0xa36052f0a2b0a23041b040e020d190f012c02]⟩,⟨2,0x6f572727ac8fe328,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩,⟨2,0x2de369a5469f2a970,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1408.length) := [(0x384164be47ff1fceec,13,44),(0x18a8fd5715489dd898,13,47),(0x148e3ee25d33fe548,13,48),(0x40f79775ded72b2d0,14,14),(0x2d068ad0ce3e49034,14,43),(0x11d7e41415b769da80,14,47),(0xdea34cc18fd62fa0c,14,48),(0x2e8e7230bc048c0d0,15,47),(0x46371bd41d97eb4d4,17,55),(0x6633e07bfae4ada68,20,47),(0x126881be8e1bdf488,22,22),(0xb871798622594a28,22,26),(0x3ccf2a7870ada19e2,22,49),(0x5d75ef28a7fbf9dc4,23,53),(0x90103f270debd4680,24,25),(0x816668c45f91cba8,24,26),(0x1589cab24eb4df2a0,24,28),(0x81dae988c577f280,24,29),(0x15a344d6238a385c,24,30),(0x9f76017a590570c84,24,34),(0x1307c4566c647e7d3a,24,43),(0x37d11c8d2313b4b0c,24,45),(0x2dd03b72df8533a3e,24,46),(0x3276f7fc4f36951aa,24,52),(0x73fa40e7d7becc092,24,53),(0xa788df29d52596220,25,25),(0x361af96b7de2141b8,25,29),(0x894dff97f2ca4762c,25,45),(0x1acd8ebefdfc74c7fc,25,52),(0x111922b20f0db4e270,25,54),(0x312798b5e6017b1f4,25,55),(0x85393174470dc1c,26,39),(0xcb6f60d463c1115f4,26,44),(0x4aabfbe5941569f9c,26,45),(0x832afee91b5cd44a,26,49),(0x66bd720206559fe18,26,53),(0xc1b2489604fb734c4,26,55),(0x7e00d6f506bfcb2f8,27,45),(0x5c9f35afe7178c3f4,27,53),(0x1478ac465aeec4bd78,27,54),(0x2d11d769eb2ff6f6c,27,55),(0x2744e9143f27de2a4,28,45),(0x50f61d3e0a9c6f178,28,53),(0x12512a67fb7e7110b4,29,43),(0x164c492596a908a64,29,45),(0x15197b336ffff7bd8,29,47),(0x50f0afdfae7c82a18,29,52),(0x7aa5a994c5bc0b604,30,45),(0x879f98c24ed3e6bdc,30,53),(0x14ad28b7b83d32ba94,31,43),(0x34513c0baa5fb5294,31,48),(0x3d921a67e20a73530,31,53),(0x58024afa0319c7270,31,55),(0xa4592dbc81461d09c,32,53),(0x626a23eae8fcc6df0,32,55),(0x75989a9711c5a89d2,33,43),(0xbe11a6a5719b968b0,33,47),(0x6e94bab1bc8e23ce8,33,53),(0x5c7d1b0dba1398e34,33,55),(0x2252e8382ff1005c24,34,54),(0x625fca5e42cc2b0260,35,44),(0x2b117eef074761b4c8,36,46),(0x105efd6c25d3950ca,38,43),(0x62f1f7020ebf6f38,38,48),(0xbec5f9ab654360b0,38,55),(0xed7233c85899fd3b,39,43),(0x5d86fd487ab4ceb4,39,44),(0x30333f69bd1bd0ab8,39,54),(0x11425aad21f09d6da,40,46),(0x11d21a212557d8e30,40,47),(0x53b7b946a514c692,41,53),(0xa6329554ff6448c4,42,47),(0xb3c6c2c7bc111aefa,43,55),(0x4d3ea4104c8ef439c,44,44),(0x89e1cc6b07d8f007c,45,45),(0xeeaf65a456fd0b0c,45,47),(0x13a80c58323745b940,46,46),(0x7ef01845253ad97d4,46,51),(0x162bff594b6a3dc52,46,53),(0x2a39f6fb38913df70,47,51),(0x2b81d4cc8bda148a7,48,49),(0xd20f56a983108a5d2,50,55),(0xa78f35f14204c6864,51,51),(0xe251d9235d0d931ca,54,54),(0x325163f1d62b5c4e2a,54,55)]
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
theorem conclusion : AffineWireTree.Solves t1408 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1408

namespace W113Vega13.C00.N1411
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1411
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1411.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x63ca557c49b3aa9ea,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020704]⟩,⟨2,0x1b93d08a65a9db0178,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x9bcdf0c63ab563626,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x41473b8747090998e,0x210011000111,[.raw 2 0x3df5fd5 8 0x132020136020904]⟩,⟨2,0x7878d51b95c497b80,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩,⟨2,0x79b60e29b8e063eba,0x111001020011,[.raw 2 0x357dff5 8 0x13702012c020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1411.length) := [(0x169807abf1099a7476,12,43),(0x7ce5de9dd41883038,13,25),(0x2ec29fc2c794e2f086,13,44),(0x9049847162f300a98,13,48),(0x15f1fc242bb7fef992,13,52),(0x5446afa96e9c9b0038,14,35),(0x119d04ca11ceff18f8,14,48),(0x843f6f80dd696252a,16,56),(0xcb120dd2111051e62,17,44),(0x5358ec48270c87a6e,18,49),(0x12d6452d850048572a,20,43),(0x1de913a84a6e481cc,20,45),(0x770c412c94d3574e6,20,46),(0xa572764cb1080c046,20,55),(0x3cec60f163b597a88,22,22),(0x512b8f9d573b9d3f0,22,26),(0x4309550ca2d13e7c,22,27),(0x233a0474b27f5c32,22,39),(0xb87102b684ee600ee,22,47),(0x13d386b792287a8d90,22,49),(0x137154928c48c8d53a,22,50),(0xea67536b29413e67c,22,56),(0x29b8a312d2c0f744c,23,25),(0xefad676148c8b0582,23,47),(0xa2c96da2affc03254,24,26),(0xd7606893b30c2398,24,29),(0x270b83775bd57c7b9a,24,46),(0xd2ee8dd9ef8a6254,24,55),(0x312c1c37c342ba28c,25,25),(0x10a9c612e5f7a25dbc,25,26),(0x66747815c34b96bb4,25,31),(0xa39889c04dbe964,25,33),(0x45a4dc73310b8d7f72,25,46),(0xa7a4b92de1c252012,25,51),(0xe5dc923cceb79cd20,25,52),(0x9bbd08fd49f0a056,26,39),(0x5003b5990d1ffd0c,26,42),(0x32b502f6c0bd3983b6,26,52),(0xb6ae987334f9c77a,26,53),(0x1834ee25daede23c26,26,54),(0x494ccfef235e8a634,29,47),(0x1dfda517a4050dae04,29,48),(0x16457e0096dc292e88,29,52),(0x3e2ac66cfc606fe02,30,45),(0x79f93306a4c1d8c6c,30,52),(0xff7e9572c3f0e0494,31,34),(0x3447082b3f545190e,31,45),(0x35edbf689868b63a0e,32,52),(0xba6eb6bcf5db74338,34,46),(0x12cc4f87f31191590,35,39),(0x27aafebc8544fe892,35,40),(0x306d32e4431fd1e2c,35,42),(0xa740833c73bd178eb8,35,44),(0x4a4c33772cdda4013c,35,54),(0x6b27352829377acb,38,44),(0x3bf34caffa2769df,38,52),(0x1752014dd7cdbbb04,40,43),(0x16365de34add37e41,41,52),(0x24c129b4f2fc254f5,42,47),(0x80667cfd78d73267ff,43,44),(0x15d79659634f2faf0,43,52),(0x24f78efb36d7be7283,43,54),(0x13e3659eb6e36c1fe8,44,50),(0x27a2d6e2a5d8f609b2,45,45),(0x267777fe3450ca5268,45,46),(0xea120c50453980e94,45,53),(0x1d5adfc5df9700df18,46,46),(0x3d83d2f60c4e19a9d5,46,48),(0x1f797a34313e31a013,46,51),(0x1f238b8b9ef2abd115,46,53),(0x473e25606ab58f33a3,46,54),(0x2af63e733eabff6317,47,51),(0x1b95e3f6be733dd048,47,53),(0x23074bb7ce3a71083c,47,54),(0x6b92ee621f89a21a0,48,49),(0x46926d4751810470da,48,50),(0x3c165212fd5b43241,48,56),(0x2cfb7be1a8e3ba19bf,49,56),(0x3f0fd3dc3fa0d229fc,50,52),(0x13432b7798e419a98,50,53),(0x1b92fb5ee927484bb2,53,55),(0x25e228bf0b6d485540,54,55),(0x466e23d3476a38dfd,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x99d2383de938fd9e0,![0,1,1,-2,-2,2,1,1,4,2,-3,-1,-4])]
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
theorem conclusion : AffineWireTree.Solves t1411 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1411

namespace W113Vega13.C00.N1412
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1412
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1412.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1b5c14f69a98e972f88,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020704]⟩,⟨2,0x114c32e416a19a3c45a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x8920e5e2b13beaafb6,0x1000100211100,[.raw 2 0x1fdfd5f 21 0x12c0205380a300a2f05251423021d041b04191411]⟩,⟨2,0xcd7df9fb1d194ed40a,0x1201100111000,[.raw 2 0x1f5f57f 8 0x136020904013202]⟩,⟨2,0x327b6f315664c513712,0x110101001120,[.raw 2 0x35ddf5f 8 0x131020138020904]⟩,⟨2,0x89295721ed4e9e78a4,0x111011020011,[.raw 2 0x3575ff5 8 0x137020704012c02]⟩,⟨2,0x13627451e62400a3fee,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩,⟨2,0x105f0fde8763fc1ec68,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0xfbb14937b3613b3926,0x111001020011,[.raw 2 0x357dff5 8 0x13702012c020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1412.length) := [(0x17d71af1030c7731cc8,6,20),(0x16c633466c5223f36,6,39),(0x8f59868e702b7a24bc,13,14),(0x2490e79c8e84702c4,13,22),(0x2ccbfa0c830d962b7ac,13,35),(0x665fc55306777a9c2b2,13,44),(0x45b318c86a567493526,13,47),(0x1e56fe1515c23607b0c,13,51),(0x39f829e82115b69553e,13,55),(0x2f9dd61a5b0e0e723f8,14,22),(0x989c37b48e49c6629c,14,49),(0x75eed4c53dd48874a2e,14,54),(0x474515b3f3f17b49be,14,56),(0x57a4023e19339a29ae,16,44),(0x7303e8d00a953d63a8,17,48),(0x6910196316ff8d4c10,17,52),(0x11099ef8d763378cd4c,17,53),(0x27b8f9f1a9afbaaadb8,18,48),(0x22c7cc06d8c92ebc86c,20,35),(0x2b0cc557e9acc2cb2e8,20,46),(0x6395befe7e14e563310,20,47),(0x1f8fa4c7cf70ae9542,20,49),(0x2d4009fdcf62d5d27c,22,26),(0x318f41d224ec3f235d0,22,35),(0x2b0cc557e9acc2cb2e8,22,43),(0x6dd4d8f9fbcbfffd7a,22,44),(0x1a1765e31a0c936c4d8,22,50),(0x1ebae30ca4b6bee1b26,22,55),(0x2374f54d8800695f8,23,29),(0x1a103584211cdaa58c4,24,24),(0x6c6f4c584c0f4092f8,24,25),(0xf05f577c0abfe996c,24,27),(0x89fb259af06b199a8f2,24,48),(0x1ea783a103ab1608a68,25,25),(0x1882ccc99ed7df31e1c,25,27),(0x1bafe58c5d7f2bd1530,25,29),(0x2d1acca45a0db7a2e2c,25,51),(0x3f6370be95c8496dc80,26,44),(0x4617a186210204248e,26,48),(0x2dcd616ffd1836ae16a,26,54),(0x61dab4a735351f8404,26,56),(0x17a5b4b0d24d3e27228,27,27),(0xe3e9a5245e89031204,27,29),(0xcde4de49731f1ed01c,29,46),(0xc490d285f70c2ea584,29,47),(0x38e610b95bde18541f6,29,49),(0x2e82035e5a36d21d7d4,30,51),(0x2a8a51df9f966bfc422,31,45),(0x176a203ebcbcab783de,31,52),(0xbd11b3bc9694ed9864,32,45),(0x41e9089b2513e0d91ce,32,52),(0x1ed31fb5d715cb55544,32,53),(0x4fe4ac5dfaa84743ce6,32,54),(0x1d0709eb26f0f3b5e4,32,56),(0x1c480faaf5a64a0972c,33,45),(0x6439468a57945b51ada,33,48),(0x17e2fd83b0349ea47fa,33,52),(0x909c22fed08e4f88f0,35,41),(0xa980d1bbfa05bade10,35,42),(0x2f31a6dcc730988ce6e,35,56),(0x6333e2975860501ce,38,51),(0x3ddbf4ef9883799f9a,38,52),(0x3bf14db671999b6644,39,44),(0x545ec5cfe181ddad3,40,47),(0x14b3acb32c0c8e041c,40,50),(0x4741a81c9532d85375,40,51),(0x333d5f06a0f881384a,41,46),(0x19d07d62c108177ab4,41,47),(0x1820bf10046e1c1db5,42,46),(0x1ad4394378f420e116,42,48),(0x6ad589677038e10904,42,49),(0x2f094cbcd1f78f540a7,43,44),(0xd0d4faf457485caa0a,43,45),(0x35be6c7f7df11dc2319,43,52),(0x1e82501ec0a3251e305,43,53),(0x7c44fdca45488a877bb,44,55),(0x3481513d6af2d80fa30,45,46),(0x8e1a1b13044cd40818c,47,52),(0x1d0acc0f9bb1abe768e,47,53),(0x3bb4ea1d8da7eeba5d3,47,56),(0x18cf42f21e252fc6d06,50,56),(0x540a95670e1044be466,54,55),(0xd36b1c318d98307e1c,55,56)]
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
theorem conclusion : AffineWireTree.Solves t1412 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1412

namespace W113Vega13.C00.N1413
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1413
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1413.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xe228e34dbe508a8,0x1000200111100,[.raw 2 0x1fff55f 23 0x12c02193705320f2f05250a220c1d041b0219020d1e13]⟩,⟨2,0x2d03032938022900,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x4a80b9a45c039c4,0x111011000211,[.raw 2 0x3575ff5 8 0x132020904012c02]⟩,⟨2,0x1f9b5622437c9900,0x110201010001,[.raw 2 0x35fddfd 10 0x1330201370209020106]⟩,⟨2,0x5d80a04d2abb68,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0xd779bc151cdd6e8,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0xb828e8ce40c948c,0x210011000111,[.raw 2 0x3df5fd5 8 0x132020136020904]⟩,⟨2,0x9722ffe490032a8,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩,⟨2,0xa0c7a626f7fa990,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1413.length) := [(0xba65e9172d96b4c,3,26),(0xa47468870289cdc,9,39),(0xcc0a7553ab68252,13,26),(0x22b80280254d35a0,13,35),(0x725a5036cb05822c,13,44),(0x5fbe11bff254d300,13,52),(0xf8a3f3d77d1ab40,13,54),(0xf7506ab067be01c,13,55),(0x17dc39b4ae2d1f78,14,14),(0x393f6262aad97118,14,35),(0x286c53bcac5cc78,14,47),(0xebb77d252aa05d0,14,48),(0xad51f92bb2c63dc,14,54),(0x70bdf8c1c5bedbc,15,43),(0x3b7bd332c1af8038,16,35),(0x340737d0127dc94,16,43),(0x17d302030ba929f0,17,44),(0x5bced5c4cd723278,18,35),(0x1fd24a52b642d638,18,44),(0x119e97c1c361d704,18,50),(0x18ec19bbd56e724c,18,51),(0x110986d36ed9eb0c,19,49),(0x93bb90916373fd0,20,43),(0x93bb90916373fd0,22,46),(0x1762f57bcd7fe7d0,22,47),(0xfa7e26f91848b3c,22,50),(0x353c62bbb1c9882,23,26),(0x2708d63b163c4f2c,23,47),(0x121e5da57f2f10e0,24,25),(0xd4b1ebf6488758,24,30),(0x3473b4ed8a9fd150,24,43),(0x402e949ef00a1e68,24,53),(0x4dee9ba3f8f64f04,24,55),(0x153c05ee97a19748,25,25),(0x11422fba99756cb2,25,26),(0x32dad816051a25f0,25,29),(0x494dab41684405c,25,53),(0x15d8ba359d8e2af8,25,55),(0x224a1b112d33326,26,32),(0x302af8d8a56da66,26,33),(0x1039bb1146347b9e,26,46),(0x17e06078f64963c2,26,47),(0x2c422a67a15e2459,26,49),(0x2e6ef758849a001c,26,51),(0x44868793f2272e9,26,52),(0x2b8f94edd29230fa,26,54),(0x30d9597b710f98a0,27,29),(0x1305b2de692b6a98,27,47),(0x100e466018022678,27,55),(0x2068daea4bf51fd0,29,31),(0x371e9595940671dc,29,43),(0x126eded784c36f98,29,46),(0x8637aeac81689f8,29,47),(0x2ea89e02f2d1355c,29,48),(0x2b0b5edded958480,29,55),(0x35169e23cac0af30,30,55),(0x4735c483c09673ac,32,52),(0x11051e42d040eb28,32,53),(0x9f6e552ca52b0a68,33,35),(0x1e33054ae8c0bde8,33,43),(0x29dbbefb9edf48d8,33,47),(0x13b2548fab172960,33,52),(0x5530200247eb480,34,46),(0x396ad6c5081da50,35,40),(0xd708805ec73aa84,35,42),(0xf06395480808fe,38,55),(0x491022c2199abd2,39,49),(0x4631b48fa5cbda,40,47),(0x1fab75fdbcd0980,41,43),(0x2b63c5a2fc519d4,41,47),(0x41409ffd7886adc,42,46),(0x5ecf92ba407f756,42,47),(0x16deaa236a99d5c,42,49),(0xc87528abaa6718,42,50),(0x8afbff9feb187a7e,44,54),(0x9e126468111930a,45,45),(0x1d13bef16fdc2e2c,45,47),(0xb80000a39fa74da,46,53),(0x10e982ae775483288,46,55),(0x4e3898ee274418f0,49,53),(0x1e5ab46aaf222518e,50,55),(0x82847ed2c5a9e746,51,51),(0x22962edf978d9b32,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1413 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1413

namespace W113Vega13.C00.N1415
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1415
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1415.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x59f98,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x3675c,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x214dd,0x120101011000,[.raw 2 0x37ddd7f 21 0x136020535052c0a22021d021902160214020e0a11]⟩,⟨2,30878,0x110101021000,[.raw 2 0x35ddf7f 21 0x136020532052c0a22021d021a02190218020e0a11]⟩,⟨2,59976,0x111011002011,[.raw 2 0x3575ff5 6 0x12f02012c02]⟩,⟨2,0x2c388,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1415.length) := [(18236,0,0),(36252,0,1),(36240,0,2),(36440,0,3),(36481,0,4),(36331,0,5),(36126,0,6),(36499,0,7),(36315,0,8),(36343,0,9),(36499,0,10),(36171,0,11),(36332,0,12),(18321,1,1),(36905,1,2),(36039,1,3),(35955,1,4),(36462,1,5),(36840,1,6),(35978,1,7),(36181,1,8),(36489,1,9),(35943,1,10),(36755,1,11),(36457,1,12),(0x19a2ca,1,24),(0x248a61,1,44),(18713,2,2),(35734,2,3),(35523,2,4),(36604,2,5),(37296,2,6),(35658,2,7),(36000,2,8),(36591,2,9),(35558,2,10),(37088,2,11),(36605,2,12),(18346,3,3),(36849,3,4),(36189,3,5),(35866,3,6),(36663,3,7),(36551,3,8),(36183,3,9),(36723,3,10),(35961,3,11),(36188,3,12),(0x7ba9c,3,45),(18451,4,4),(36168,4,5),(35603,4,6),(36970,4,7),(36551,4,8),(36191,4,9),(37044,4,10),(35744,4,11),(36179,4,12),(18203,5,5),(36593,5,6),(36157,5,7),(36280,5,8),(36392,5,9),(36137,5,10),(36552,5,11),(36407,5,12),(18578,6,6),(35793,6,7),(36090,6,8),(36612,6,9),(35687,6,10),(37005,6,11),(36586,6,12),(18354,7,7),(36575,7,8),(36170,7,9),(36788,7,10),(35923,7,11),(36158,7,12),(48309,7,52),(18250,8,8),(36252,8,9),(36605,8,10),(36129,8,11),(36285,8,12),(18206,9,9),(36132,9,10),(36541,9,11),(36399,9,12),(0x5da66e,9,34),(0x1037bd,9,36),(0x20e3f,9,45),(0x73723,9,53),(18429,10,10),(35813,10,11),(36132,10,12),(18427,11,11),(36553,11,12),(0x11096d,11,46),(0x31bc8,11,48),(18210,12,12),(0xa1296,12,26),(0x2533c8,12,35),(0x146e74,12,43),(82438,12,46),(0xa27fb,12,47),(0x3d1ce,12,49),(0xa665c,12,53),(14369,13,48),(0x857e6,13,52),(0x6a5c6,14,48),(24220,14,53),(0x639b7,16,44),(0x28f8d,16,48),(40279,18,29),(16939,18,46),(0x47e9b,18,49),(10163,22,25),(0x1f867,22,36),(27317,22,39),(0x281c2,22,45),(25644,24,24),(61146,24,25),(0x2a92c,24,29),(0x897e4,24,34),(0x49685,24,43),(0x44881,24,45),(47490,24,46),(0x9032d,24,47),(0x36411,25,25),(33085,25,26),(0x2205f,25,27),(3917,25,29),(0xa03d2,25,34),(0xca061,25,44),(0x8f78e,25,52),(0x29a00,26,36),(0x4d9ad,26,52),(0x3d71e,27,52),(32217,29,39),(0x4248f,29,43),(0x12512e,29,52),(0x3093e,29,54),(0x2e9db,30,52),(0x2174c7,34,43),(0x21f6c7,34,44),(0xded8e,34,46),(0xc5264,34,47),(0x86fe6,34,49),(0x23c356,34,52),(0xfeff3,34,53),(0x85cf2,34,54),(0x2db925,35,52),(0xc89c6,36,46),(0x4709c,36,48),(10386,39,48),(33369,39,49),(8327,39,53),(21111,42,47),(5612,42,49),(36968,42,53),(0x4a067,43,44),(0x365d5,43,51),(0x3b6b3,43,52),(0x84bc4,44,45),(0x3b565,44,47),(0x35beed,44,54),(0x470d8,45,46),(23479,45,48),(0x10c218,45,52),(0xf3e63,47,52),(0x1fc1b,48,53),(0x2553b2,50,52),(0xb3712,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x22de2,![0,0,1,-2,-1,1,1,2,3,0,-1,-3,-4]),(605,![6,-21,-40,21,32,-10,-34,24,13,-10,28,-27,-10])]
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
theorem conclusion : AffineWireTree.Solves t1415 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1415

namespace W113Vega13.C00.N1416
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1416.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x93c6a282cf454f08,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x8c380e557260828c,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x42ecd7384eff573e,0x110101010002,[.raw 2 0x35dddff 10 0x133020136012f012c06]⟩,⟨2,0x361a1686990c2034,0x111011000211,[.raw 2 0x3575ff5 8 0x132020904012c02]⟩,⟨2,0x364561f081bf0816,0x110101011002,[.raw 2 0x35ddd7f 10 0x133012f012c06013602]⟩,⟨2,0x382514a126247046,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1416.length) := [(0x73b1f03e3a89e0fc,11,14),(0x6b5578b864813d90,11,22),(0x1cf6c2c94058cfc,12,13),(0x82e785572efa9fb8,12,14),(0x3f73f19d977a2d8a8,12,47),(0x2bce693c4fa290d8,13,43),(0x26ee9fd5230ae58fa,13,44),(0x6bbe1c82d2122064,13,48),(0x137723b527360f6f2,13,52),(0x330e8c1801cb6b3c,14,14),(0x49b2e642eb69ae68,14,35),(0x67b36e609e6b9062,14,48),(0x16793e83497da204,15,43),(0x35e41ce4c73c0f18,16,43),(0x1218db5adc5f77d8e,16,44),(0x4a04797b9774a614,16,47),(0x1955abc0e65404ea,16,48),(0x5ff949fe754dc51c,18,35),(0x66fd693d647e2f9c,18,43),(0x827c5fb92d7467b6,18,47),(0x7383eb499b6dacdc,18,49),(0x3152ace1323d90d4,20,43),(0x4c5d5b6810b9b11c,20,45),(0xfafea51bf847df2,21,53),(0x6e8e2eee4ab5694,22,39),(0x5e2b22f0370e25b2,22,47),(0x1e6986a5e526ddd0,22,54),(0x9a80603190b5c7e,23,53),(0x23becb14704f9d40,24,24),(0xe19ecf4a69da5df0,24,25),(0xcbdd84eb5a4338c4,24,29),(0x6096aae2c791bf6c,24,30),(0x10dd4073d5ab8500c,24,36),(0x2204fb12097336be,24,43),(0xeee758b03c2628f4,24,46),(0xf690fe53c239368,24,49),(0xad9c823fc69ec870,25,25),(0x8f8a8afccb416bb8,25,29),(0xdf1f9afc8ae3b518,25,49),(0x1a0ebebedc839e2c2,25,52),(0x1419b851a379b474a,25,53),(0x14c7a11682f2ccd7c,25,54),(0x19d64643c6d7a6a,27,53),(0x38a67d85d1a5d6ac,29,29),(0x27c43bb79eb61282,29,37),(0x115efdd9088c41d4,29,39),(0x1898e23dece5790,29,42),(0x10250b68a34458e86,29,43),(0x33e95cb36d3c5452,29,48),(0x1ea072fafb1bc9692,29,52),(0xc1b1dfdec9e77498,29,53),(0x7a0de2883caff9f4,29,54),(0x73d22ec88e39da7a,30,52),(0x1075808e04b9c7c52,32,52),(0x7b9025d549636f00,33,43),(0x8909f0961abbd1ac,33,52),(0x15cc6e19eea2168a,35,39),(0x49af785608c21a738,35,44),(0x2fea22120b11d354e,35,54),(0x259b879fd14d6f7dc,36,46),(0x8e502f31fdca9e4,39,46),(0x65d6f100804c7c1,39,48),(0x1cc41f37b724b11d,39,49),(0x277ff9006ca93eb,39,53),(0x4786c093d5efe2d,40,49),(0x6d74b1a01397724,41,48),(0x8fc6e789def1af8,41,52),(0x16839c65ceace96d,42,53),(0x34e87b8ca4b48ca81,43,44),(0xef69ae2760f50ed0,44,44),(0x822c1f289a7625c9,45,45),(0x198a2e29b1997314f,45,47),(0x25feeb6630a0664d,45,48),(0x2ae4c98fca73955f5,46,52),(0x86be4532eebefbd5,46,53),(0xe8a8869c82bf31e6,46,54),(0x33945156016057aa,47,47),(0xebea1e7f6812c019,47,54),(0xf53fe8a8479d27f5,48,48),(0x1a92954338e343f66,48,53),(0xdc4987ed65362995,49,53),(0x1ed7f94e56617f904,49,54),(0x20c7af245c58f7e52,50,52),(0x82d055cc24944c5d,50,54),(0x4711845a80f9c51a,52,53),(0x642bdfa67b7d91c3,53,54)]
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
theorem conclusion : AffineWireTree.Solves t1416 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1416

namespace W113Vega13.C00.N1418
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1418
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1418.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x35e68,0x110101001210,[.raw 2 0x35ddf77 8 0x131020134020004]⟩,⟨2,92489,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,52614,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020535052f0220021d02190218020d0a0f]⟩,⟨2,27194,0x111011000211,[.raw 2 0x3575ff5 8 0x132020904012c02]⟩,⟨2,63349,0x110101020011,[.raw 2 0x35ddff5 23 0x5350a330531052c041d041902100a030f110134020304]⟩,⟨2,0x25a20,0x110101020001,[.raw 2 0x35ddffd 10 0x1330201340203020106]⟩,⟨2,63969,0x110101021001,[.raw 2 0x35ddf7d 10 0x1330203040134020104]⟩,⟨2,0x280f1,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x27667,0x110010000211,[.raw 2 0x35f7ff5 10 0x13502012c0209020606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1418.length) := [(4609,0,0),(8886,0,1),(9067,0,2),(9225,0,3),(8929,0,4),(9633,0,5),(8737,0,6),(9368,0,7),(8694,0,8),(9512,0,9),(9034,0,10),(8922,0,11),(9087,0,12),(25219,0,13),(4400,1,1),(8698,1,2),(9042,1,3),(8827,1,4),(9739,1,5),(9377,1,6),(9020,1,7),(9258,1,8),(9112,1,9),(9332,1,10),(8772,1,11),(8843,1,12),(4441,2,2),(8966,2,3),(9073,2,4),(8833,2,5),(9131,2,6),(9522,2,7),(9620,2,8),(8974,2,9),(9254,2,10),(8908,2,11),(8787,2,12),(4521,3,3),(8953,3,4),(9129,3,5),(9092,3,6),(9398,3,7),(9183,3,8),(8890,3,9),(9172,3,10),(8868,3,11),(9045,3,12),(93898,3,53),(4505,4,4),(8866,4,5),(9085,4,6),(9645,4,7),(9502,4,8),(9355,4,9),(9111,4,10),(8847,4,11),(8910,4,12),(4975,5,5),(9334,5,6),(8359,5,7),(8102,5,8),(8258,5,9),(9369,5,10),(8876,5,11),(9523,5,12),(4711,6,6),(8317,6,7),(9059,6,8),(9329,6,9),(8955,6,10),(9363,6,11),(8958,6,12),(0x4190e,6,29),(0x24362,6,39),(0x1fe55,6,53),(4567,7,7),(8582,7,8),(9614,7,9),(8744,7,10),(9580,7,11),(9571,7,12),(4656,8,8),(9433,8,9),(8818,8,10),(9813,8,11),(9310,8,12),(4176,9,9),(9168,9,10),(8734,9,11),(9373,9,12),(0x2b55a,9,39),(0x183639,9,44),(0xc5c1b,9,53),(4391,10,10),(9394,10,11),(8987,10,12),(4385,11,11),(8781,11,12),(0x36e5e,11,44),(4273,12,12),(0x26abbd,12,48),(0x421ad,12,51),(86910,12,52),(0x510fe,13,18),(75658,13,22),(0x74bc3,13,45),(0x50225,13,49),(0x8a1cb,14,34),(0x4bb38,14,53),(29096,16,27),(68728,16,49),(0x5b341,18,35),(96528,18,43),(0x2a5ab,18,44),(0x46417,18,46),(2004,18,48),(53562,18,52),(59486,18,53),(63162,20,43),(0x5aac2,20,51),(13922,20,52),(4217,21,39),(2326,22,40),(0x3e7fd,22,43),(60173,22,48),(0x58feb,22,53),(0x32ffe,23,34),(0x3cc32,24,44),(0x230f2,24,47),(24501,25,39),(0x4c66b,25,53),(3053,27,39),(0xe3d90,29,35),(474,29,38),(41961,29,43),(23442,29,44),(0x402bc,29,47),(0x28cc2,29,49),(0x1a7de,29,50),(0x7bf20,29,51),(0x5defc,29,52),(0x3778e,34,49),(0x1f5f1c,35,36),(0xe2cf1,35,53),(0x14d122,36,46),(0x641be,36,47),(0xdd127,36,49),(0x299ff3,36,51),(0x377b87,36,52),(0x18e4d,39,44),(6577,39,46),(79645,39,49),(29362,40,49),(31429,42,47),(0x1c5fe4,43,44),(0xfe6d4,44,47),(0xe8df7,44,52),(0x138820,44,53),(0x88110,45,47),(0x1133c9,45,48),(0xf99f5,47,48),(0x3c223,47,51),(0xb8c2e,48,48),(0x8943e,48,51),(0x13d0c7,49,51),(0xc5b0d,49,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(792,![4,-25,-4,0,4,-20,4,-10,-7,-7,40,-5,33]),(348,![3,-16,-24,-15,-18,10,18,40,33,-24,16,-37,-21]),(242,![10,33,-12,-4,-14,40,27,-34,-26,-37,8,-11,10]),(720,![26,-14,-1,11,-9,28,-40,27,-36,5,5,-9,4]),(508,![9,-29,-23,6,-5,-11,7,12,24,-12,40,-24,13]),(1639,![14,27,-1,-5,3,-5,20,-17,-11,-40,2,-5,19]),(1105,![21,11,-18,8,19,5,-4,38,-22,20,-29,-40,25])]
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
theorem conclusion : AffineWireTree.Solves t1418 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1418

namespace W113Vega13.C00.N1423
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1423
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1423.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x14fc5a20de2c,0x110101000210,[.raw 2 0x35ddff7 25 0x1360205380f3405330a2f052d0a2c041a0219021602121415]⟩,⟨2,0x765347ae158,0x110101001210,[.raw 2 0x35ddf77 8 0x131020134020004]⟩,⟨2,0x205dcc142fe,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c02053805360a3405320a2f0a23021d041b021a020e1915]⟩,⟨2,0x83142e6145c,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c02053705340a320f2f052e0a2b061d04190218080d1e15]⟩,⟨2,0xf72a0b14ce4,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x10ed3d7d77e8,0x110101020001,[.raw 2 0x35ddffd 12 0x133020134012f012c020108]⟩,⟨2,0xaa4b5343b22,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0xb1a2d739a22,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1423.length) := [(0x3ca5323c2fd0,11,22),(0xa736c94d5d8,11,29),(0x8f9bede5f9de,11,44),(0x1a46ce6d626,11,54),(0x5a1b56bdab0c,12,13),(0x9d663eb44c94,12,35),(0x167e71064bf58,12,44),(0x35fea1897cec,12,46),(0x861a3ac4c536,12,47),(0xb574f00eefb4,12,48),(0x4b161ae3abe0,12,49),(0xff1d4e979a8,13,18),(0xe8abbb104,13,22),(0x70d3fc52ff8,13,29),(0x2655c96de332,13,45),(0xee1d2b14f50,13,54),(0x4a56536d620,14,22),(0x80f67912638,14,34),(0x19194bb2a4d0,16,47),(0x22598723fe1c,18,35),(0x1d2d95a9d83e,19,43),(0x1bf2f549e8e2,19,44),(0x1ee012c697f4,19,47),(0xea78b8bcf54,19,52),(0x1bb7675a9c6a,20,51),(0x21a145866fc,22,34),(0x41e2ec7ba0,22,43),(0x18ef69ad6c4c,22,48),(0x1b16d9a801a,22,52),(0x430b67cce1a0,24,34),(0xa790240a06c,25,25),(0x45236061f8,25,39),(0x196f99d99816,25,54),(0x191c055793a8,25,57),(0x414b589dc3b4,26,34),(0x20ac20762f4,26,44),(0xa7813eb5178,26,57),(0x6603a64c042c,29,35),(0x6f249a68ec,29,38),(0x140d2db9920,29,40),(0x1bc769f381c,29,43),(0x1bbe359467a4,29,47),(0x4aa7e282fee,29,48),(0x1aa51d10c412,29,51),(0x116c6aeb2d0e,29,52),(0x20565f1d335c,29,56),(0x15206693e90a,33,57),(0x40d2849d436e,34,44),(0x4393888324bc,34,49),(0x53e49d1e4d96,34,52),(0xc0d32234e3e,35,57),(0x1003ed053d62a,36,47),(0xc5e6a8668a0a,36,51),(0x36371343c18e,36,53),(0xdbc766c51b74,36,55),(0x669e070891a,37,54),(0x1f532c7d0c,39,51),(0x13e518d5159,39,53),(0x44502c72900,39,54),(0x5e549d4e1d3,40,48),(0x15fb850d17e,40,53),(0x1f82d0e4779,41,54),(0x1a4cc2f7034,42,52),(0x59cd47341c82,43,44),(0x490066388506,43,54),(0x44786191e3b2,43,57),(0x141edb4c7666,45,48),(0x199e13699536,45,51),(0x6b02608e4c48,45,52),(0x89cb4a586f2,47,47),(0x4031d8e06506,47,48),(0x65a0ad0fc1c6,47,57),(0x33032d8fcf33,48,48),(0x1247d648bc48,48,51),(0x494ca2ea3868,48,56),(0x14223187303b,49,57),(0x1ada0f16725,50,57),(0x3f1b6c1d1868,51,54),(0x1bb3160dbd55,52,54),(0xcfd2a8a6e73a,52,57),(0x32d02d811e58,53,53),(0x6d4128771cd1,54,54),(0x3813ff1d439,55,55),(0x7e49a5030da5,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1423 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1423

namespace W113Vega13.C00.N1424
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1424
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1424.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1b8b56f7c0d07a,0x110102000110,[.raw 2 0x35dffd7 12 0x136020139012f012c020708]⟩,⟨2,0x46b32b5cb588b6,0x110101000210,[.raw 2 0x35ddff7 21 0x13602053919381e34052f052d052c0128161a3c11]⟩,⟨2,0x576bf0b308790a,0x1000100111200,[.raw 2 0x1fdf57f 31 0x12c020f390538143623341e322d2f0f2b0220061d0e1b041a0616080e5f1b]⟩,⟨2,0x76ab16e8bd809c,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c02053705340a320f2f052e0a2b061d04190218080d1e15]⟩,⟨2,0x4ec4c427c3c532,0x110101020011,[.raw 2 0x35ddff5 12 0x1330201040134012f012c06]⟩,⟨2,0x4dcb1a9cd84432,0x10110201100,[.raw 2 0x3dd7f5f 10 0x137020139020b020106]⟩,⟨2,0x1051287b7bf5ec,0x110110201100,[.raw 2 0x35d7f5f 10 0x137020b040139020104]⟩,⟨2,0x8b3e766ed01448,0x110101020001,[.raw 2 0x35ddffd 12 0x133020134012f012c020108]⟩,⟨2,0xcb7b32a419c4e,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x3d686daff1ebf6,0x110110200110,[.raw 2 0x35d7fd7 14 0x13602220207060139012f012c06]⟩,⟨2,0x98e9a930b25a6,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013902]⟩,⟨2,0x579603229df198,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0x1001fea7ce4198,0x10110201110,[.raw 2 0x3dd7f57 10 0x1370201040139020b04]⟩,⟨2,0x362d1324701a90,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1424.length) := [(0xaca6a1e4e141bc,3,16),(0xef24d1da30b2e8,3,18),(0xc44b7f7c0957c0,11,26),(0x10482f08edde2b0,12,13),(0x193cdcc392e8de0,12,22),(0x3ee43efb873f2c,12,32),(0x662c3cab6990dec,12,35),(0x4f63f3b578961c,13,16),(0xa68c01bdd6aa8,13,20),(0x8e84ff89087f4c,13,29),(0x2566ab3d764ebac,13,36),(0x1166495ec836bcc,13,45),(0x9f68bf940d186,13,47),(0x468a9bea6e2b78,13,48),(0x4305ae789fb54a,14,48),(0x17282f92ddae720,16,49),(0xe31361660eb87a,17,44),(0x5e5da51f576216,18,44),(0x482394050b44ba,18,49),(0x3dc94bb3107074,18,57),(0x242483464635400,19,35),(0x10ac6921201f2f4,19,43),(0x34515992ebb402,19,47),(0xa7b26c8520ced8,19,52),(0x16d170cf03be37c,20,35),(0x100b3feda8cea86,20,47),(0xc4d613a3d928ce,20,48),(0x9beb33b4bef77a,20,52),(0xa655587ba99e1a,20,57),(0xabefd9b0144080,22,45),(0x13df8f722b7e2,22,47),(0x683ef8fe1af16e,23,47),(0x70b05d75b32024,24,48),(0x1476e46dd8ffbd0,26,43),(0x5ff9e62b340632,27,54),(0x96da91024e6ce,29,46),(0x1de51844f609686,29,48),(0x2890dd7c74f366,29,51),(0xf18963eb7198f8,29,53),(0x16af07bdc36f61e,29,54),(0xb0722f64cb7b7a,29,55),(0x1694fd524097d2,29,57),(0x1007a94938206ba,31,47),(0xd793cbf3c2044,31,49),(0x3469ea4018a308,31,54),(0x5df5e07cad0394,33,47),(0x66b37a16986b6,35,39),(0x18a4ef46397753e,35,45),(0xc20f9c5f070fb0c,36,46),(0xe60c9b60b420aa,36,52),(0x1badbbc02ee259,39,43),(0x1b3538e71063b7,39,44),(0x1fe60052a7ac5,39,48),(0x138c816bc426a1,39,52),(0x1b43baebb84436,39,54),(0x15d769710aa7ae,39,57),(0x117b5da8649850,40,48),(0xc6fc3f962ab22,40,51),(0x1b89e5ef27a1d0,40,53),(0x2b2437ad48c1be,41,47),(0x3786be8db1c04,42,47),(0x190d42481c3435,42,54),(0x112e26930f0a2c3,43,44),(0x65fbbd0b24a3e,45,46),(0x5348dadf29ee4b5,45,48),(0x21d745f21bca3a9,45,49),(0x3e12d29a28ac801,45,52),(0x122dd56f46a8c7b,45,57),(0xa5e8acc62874a2,48,49),(0x1478d7f09023097,48,51),(0xe0e75e3a8b34e8,49,49),(0x4e8395e2785e93,49,56),(0x8cd714d80256ce,51,51),(0xf0ab98b920055,51,55),(0x58d7bdb0dd511e,53,53),(0xf4959355218ec8,54,55),(0x1f9934ead1ca8fb,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1424 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1424

namespace W113Vega13.C00.N1425
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1425
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1425.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x6b8846bf4c4a661dbd6a,0x110101000120,[.raw 2 0x35ddfdf 12 0x136020138012f012c020008]⟩,⟨2,0xcf3cae90ed7168b80818,0x110101001210,[.raw 2 0x35ddf77 8 0x131020134020004]⟩,⟨2,0xb6175253124239a9d67e,0x110101001120,[.raw 2 0x35ddf5f 8 0x131020138020004]⟩,⟨2,0x5fb14d78c6b773643d5e,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0x1d1234855224d1570e96,0x110201000110,[.raw 2 0x35fdfd7 19 0x136020a380a2d052c021d0417021602120f0f]⟩,⟨2,0xedd5d1840c1b99a4bfe8,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020a370a3405320f2f0a2b0221061d0419080d1e13]⟩,⟨2,0x90b089fec0863040056a,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1380135012d06013202]⟩,⟨2,0xc9a89ff99c7da1e01970,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x3a7cb6e55d21125c5b78,0x1001010111021,[.raw 2 0x1f7757d 12 0x138012f012c020008013602]⟩,⟨2,0xad0be02d941e6e2dc66,0x1001010111201,[.raw 2 0x1f7757d 12 0x134012f012c020008013602]⟩,⟨2,0x151cc6f2439da01bfac6c,0x120101010001,[.raw 2 0x37dddfd 27 0x133020a380537053505340a310530052f052c0616020e020d1417]⟩,⟨2,0x1f1479c7237faef9d10a,0x110101020001,[.raw 2 0x35ddffd 19 0x133021e3805341e31052f052c0126161a3c0f]⟩,⟨2,0x8bd6b85f7b51eff9674e,0x1021010100110,[.raw 2 0x1f777d7 27 0xf3805370a3605350534053305300616040e14130133012f012c06]⟩,⟨2,0x34c3b9c17514e98911ba,0x1001010121110,[.raw 2 0x1f77757 19 0x1e3805341e31052f052c0126161a3c0f013302]⟩,⟨2,0x940457ed4597fffd4200,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013502]⟩,⟨2,0x6222bd4aaf3ca68fd8,0x1001010110021,[.raw 2 0x1f775fd 8 0x138020004013102]⟩,⟨2,0x4f13166fd1524cbc4d84,0x110210000110,[.raw 2 0x35f7fd7 12 0x1380136012d060135020004]⟩,⟨2,0x3d338722008d6ff5486e,0x110210000111,[.raw 2 0x35f7fd5 12 0x1380136012d020008013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1425.length) := [(0x1e55ac201b722fa914e00,11,22),(0x34d1cbb9740b5571c2264,11,33),(0x315640e4333edff39661c,12,17),(0x10002d5967cde7d6dbe18,12,22),(0x96dd03daeffa0718998c,12,26),(0x419bca3122f91939f13b4,12,32),(0x26a28419110439e65d7dc,12,33),(0x1aa7de0d831d2af3c460,13,13),(0xc8dda15fd6cba2f7ba24,13,18),(0x2bfa13ad507d0591d05de,13,44),(0xa11e28cfe0945fbafd42,13,47),(0x13092d63148a5539e414,14,14),(0xc45ad906a48da47d9fd0,14,16),(0x1be9e0ba834ef299a33a0,14,22),(0x3678a370ed2b428e7f88,14,47),(0x86a16d74e0d7175ca376,15,44),(0x3289f5fe3d3a40a67efe,15,45),(0xb7b479ce83876c49a080,15,48),(0x8c4e5b0c6cf02d365a70,16,43),(0x662f40eb46110366eef2,16,47),(0x431fa567e2d34aae660ca,17,48),(0xe6d06c9a4d4067d9b3c8,17,56),(0x432f54c5e6d504d518b0,18,22),(0x51caf671862564ab7025c,18,35),(0x3424e67a664e6ed27d6e,18,48),(0x110e4eed325d5e3267a0e,18,53),(0x205659d4d6ab54ae9dc4,19,35),(0x89bec61c76d02636eaaa,19,49),(0x4288f6bb612f3706894fe,19,52),(0x12b0ea22ac69ec8633172,20,48),(0x2eee209f74dafc613007c,21,56),(0x2ad769f28f4c82c9193bc,22,35),(0x2a9412f2f458607b5453c,22,48),(0x11b68e73ffa0c9a1719e6,23,54),(0xe57489290d18e9985f14,23,55),(0x15a2b9198138d6e8b0d2a,24,48),(0x32d694fc9db3a36a8634,25,25),(0x1daaaf400bff3f108329a,25,54),(0x112bb8ec46a32e3f17f28,26,44),(0x3320179dc21928b393da4,26,45),(0x3104c2ffb386b64722288,26,56),(0x13b73b7e26d216150c186,27,54),(0x11ccec724d1f079248cd6,27,56),(0x20722c899ac613f5b484,28,44),(0x15233a5f5e518a71189d4,29,35),(0x8b0f068311e2aba1b86,29,38),(0x11a799160db43e62424c,29,39),(0x28f8f21c4443972d40c64,29,43),(0x631d25f187f1bf424700,29,50),(0x4e48855417c9e8c1ca246,29,51),(0x2461107f735fd77a2c94,29,54),(0x23314c46fce6c2bcb7c6,31,47),(0x543660929dae138daa554,32,36),(0x18c54d2deb8036b5273ac,32,45),(0x184d28441bc442b87092,32,56),(0xef6dfe7ce680dee69bf4,33,43),(0x2d03c7c8c818e24d598e,33,49),(0xade42cd20e57b4c62e,33,56),(0x4b228a416f9218c67f61,38,45),(0x3585c040ae6317e7531c,38,56),(0xcac8d89e127563dfa6b,39,51),(0x79edf68e3ffda31922ab,39,54),(0x678d3e4974735961374,40,47),(0x5292a7d0a01b40da602,40,48),(0x28ea2c5437119da81b2c,40,53),(0x5d2c3f4f8440d9e49434,41,47),(0x1c308bfdadaeb778efa3,42,52),(0x74106156be54f7e2bde,42,55),(0x26d6869f3b563cbcbaadd,43,44),(0x7bb502c0bcc02509f254,45,45),(0x2eda4a9c7a1aa9b0e0c07,45,50),(0x30a8ff61cb8ebe4deb776,52,56),(0x476e9aea59b82e3ad540c,53,53),(0x402994457079f17697bcc,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1425 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1425

namespace W113Vega13.C00.N1426
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1426
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1426.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x353a20b950951bd76,0x110101000210,[.raw 2 0x35ddff7 12 0x136020134012f012c020008]⟩,⟨2,0x26043f5d4672b5ba52,0x110101001210,[.raw 2 0x35ddf77 8 0x131020134020004]⟩,⟨2,0x1ec36da034a445b20a,0x110101020001,[.raw 2 0x35ddffd 12 0x133020134012f012c020108]⟩,⟨2,0x367be9a9b4502a0588,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02053405320a2f052e052b041d0219040d0a071413]⟩,⟨2,0x10d168b0da46d7b450,0x110101000211,[.raw 2 0x35ddff5 12 0x1360200040134012f012c06]⟩,⟨2,0x651cec480f89b850c,0x110101020011,[.raw 2 0x35ddff5 12 0x1330201040134012f012c06]⟩,⟨2,0x4c547b90ba2d12440,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x5e25d2b99e67f7496,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0x925e847ce7e3cf618,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x137020130020704]⟩,⟨2,0x351fcfa504ddde162,0x1101001020011,[.raw 2 0x177dff5 8 0x13702012e020704]⟩,⟨2,0x3dee09b3e17287bc,0x1001010110201,[.raw 2 0x1f775fd 8 0x134020004013102]⟩,⟨2,0x5eb2e85adf2a6b460,0x1001010111201,[.raw 2 0x1f7757d 12 0x134012f012c020008013602]⟩,⟨2,0x9fd6888392b14e2d2,0x210110101100,[.raw 2 0x3dd775f 8 0x130020704013702]⟩,⟨2,0xab59a8c97c98d6a12,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013502]⟩,⟨2,0x114dfaee7180075598,0x10110121100,[.raw 2 0x3dd775f 8 0x12e020704013702]⟩,⟨2,0x55db03ae979881c92,0x210100101100,[.raw 2 0x3ddf75f 8 0x130020137020704]⟩,⟨2,0x73a499e21cab01a5c,0x110010200111,[.raw 2 0x35f7fd5 8 0x132022204013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1426.length) := [(0x1f09464ab48fa4b1d4,3,13),(0xb99900bfce3384c9c,13,22),(0x17f3a45d7cd3ef4acc,13,44),(0x11eabf391de5c9b682,13,51),(0xba9b697ceddd8bc60,13,53),(0x2b87bd4661e2af866,13,55),(0x533e9d9c76e6bf2bc,14,16),(0x17e87da2ffd3e45e0,14,34),(0x33dde0cf3a546d34ae,15,45),(0x1d8ce85d2a5783a268,15,55),(0x8cdc58830199ece05c,16,35),(0x1e1d85f918370bd4de,16,45),(0x18abca4fa99e77ec8e,16,50),(0x841b0ed84ca3abc22,16,52),(0x2cf158fcb540c48fba,17,44),(0x576b4937acd87a59a4,17,48),(0x17d5902d518023d9a4,18,44),(0x50235c8f77b17579ec,19,35),(0x1ba88855647f9823fa,19,52),(0xc6e140bbd0c9faa4,20,23),(0x9119aeb4e1df5fa58,20,35),(0x47497d932d702dee18,20,50),(0x3763a2e2c55aeff264,20,51),(0x6829007b42b23e5b6e,20,52),(0xac193b6973c410b24,20,53),(0x51748e63655d47d838,21,36),(0xbb344043af6fd6364,22,22),(0x4e1bdd27668486d90a,22,44),(0x2f69ec998247447cba,22,45),(0x3f4610b1c3780ac278,22,55),(0xc13237b8b42c94556,23,47),(0x286e810c22661968cc,23,54),(0x16322f0221c4fbaeb8,24,24),(0x6abd99a6e98cf5f78,24,25),(0x30eb57311bcb5cd04c,24,43),(0x11fd92867dcc63503e,24,48),(0x13ee5bf806de31f278,25,25),(0x1a5e30cf08ddc85d88,25,27),(0x7339c8b09d4827fb8,25,31),(0x531d6f1fd2ef165aa0,25,43),(0x183839c47ad3807590,26,43),(0xb9154e3cef086029c,26,45),(0xfad5c664de37e6c96,26,47),(0x3b13ef0287473e9536,26,48),(0x6a50a5599506917468,27,48),(0x134cc9f42624d5fe4,29,35),(0x1ecbaba6d9e61789c,29,40),(0x3168628c6db9045d30,29,53),(0x42a54125523047d512,31,47),(0x2277ccb01d95111f42,31,54),(0xf7030f296e8a02732c,32,36),(0x20a80cb29181306f3e,33,47),(0x410fca6a40d9017f80,33,48),(0x43c9b4feb78b867dc,34,52),(0x2646608a6ddc538f8,36,38),(0xc3bbce8bda9c4f2d0a,36,52),(0x37bf439629c8864ce,38,47),(0x1abe768eebb382ed3,39,44),(0x2f098253d80f55d49,39,46),(0xa2c063c0ccabd45f8,39,53),(0x755787da1834b2a97,40,46),(0x5f89c65b29d5c517e,40,47),(0x1e5a90ddac954b8f1,40,51),(0xb2ff653e2267c8d9a,41,47),(0x27a2477fd93a5d168,42,46),(0x5c5593812885c2afd,42,47),(0x28fc8d4fbfa69f732,42,54),(0x1c3deece4de520ade2,43,43),(0x3345cf0cc442dccf70,44,55),(0x3654e55e70a9ea31dc,45,46),(0x4b4b808ac83e36977f,45,52),(0x8c02b517d5878c6519,51,51),(0xd143d626a96f8c5160,54,54),(0x1111f927834ffa63905,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1426 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1426

namespace W113Vega13.C00.N1428
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1428
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1428.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2231e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,67273,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02053405320a2f052e052b041d0219040d0a071413]⟩,⟨2,0x3f501,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013602]⟩,⟨2,0x46030,0x110101020001,[.raw 2 0x35ddffd 12 0x133020134012f012c020108]⟩,⟨2,3970,0x110101020011,[.raw 2 0x35ddff5 12 0x1330201040134012f012c06]⟩,⟨2,0x1fb94,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,98122,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,14535,0x110010200111,[.raw 2 0x35f7fd5 8 0x132022204013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1428.length) := [(10545,0,0),(20636,0,1),(20866,0,2),(20948,0,3),(20680,0,4),(20391,0,5),(20243,0,6),(19675,0,7),(19845,0,8),(20250,0,9),(21338,0,10),(20939,0,11),(21724,0,12),(10242,1,1),(20344,1,2),(20567,1,3),(20625,1,4),(20588,1,5),(20711,1,6),(20464,1,7),(20473,1,8),(20377,1,9),(21056,1,10),(20515,1,11),(20870,1,12),(0x383767,1,35),(0x38ecec,1,43),(0x8ebe1,1,50),(10028,2,2),(20581,2,3),(20810,2,4),(20504,2,5),(20778,2,6),(20096,2,7),(20143,2,8),(20034,2,9),(21662,2,10),(20408,2,11),(21404,2,12),(10310,3,3),(20740,3,4),(20425,3,5),(20506,3,6),(20177,3,7),(20209,3,8),(20411,3,9),(20897,3,10),(20669,3,11),(21023,3,12),(15993,3,36),(0x7ac62,3,48),(0x5cf28,3,55),(10302,4,4),(20559,4,5),(20407,4,6),(20372,4,7),(20439,4,8),(20558,4,9),(20659,4,10),(20712,4,11),(20831,4,12),(10336,5,5),(20709,5,6),(21016,5,7),(20925,5,8),(20744,5,9),(20221,5,10),(20453,5,11),(20040,5,12),(10323,6,6),(21146,6,7),(21051,6,8),(21007,6,9),(19853,6,10),(20608,6,11),(19847,6,12),(10967,7,7),(21735,7,8),(20934,7,9),(19910,7,10),(19983,7,11),(19144,7,12),(10777,8,8),(20900,8,9),(19922,8,10),(20052,8,11),(19351,8,12),(10207,9,9),(20947,9,10),(20204,9,11),(20415,9,12),(71133,9,39),(9964,10,10),(21395,10,11),(20954,10,12),(0xc794b,10,48),(10326,11,11),(21435,11,12),(0x15a24a,11,44),(0x2a3cfb,11,54),(10993,12,12),(0x3469c,12,54),(30123,13,22),(0x309eb,13,36),(0x511d2,13,48),(0x99aa2,13,55),(0x277a6,14,47),(0x9d2a4,14,48),(34139,16,23),(67169,16,31),(7574,16,45),(17820,16,47),(0xdf432,16,49),(36890,19,49),(59031,20,43),(52747,20,45),(78089,20,47),(42089,20,50),(0x3c416,20,51),(0x30063,20,52),(0x6310a,24,43),(26699,24,45),(0x22519,24,47),(0x5d11e,24,48),(17967,25,39),(0xd4b36,25,49),(6690,26,39),(52816,27,47),(0x3f417,29,35),(0x45102,29,50),(0x3952f,29,51),(0x56340,29,53),(56125,34,39),(0x1b4dcf,34,50),(0x1155eb,34,54),(0xe307b,35,36),(7222,35,39),(0x37258,35,54),(0x182fb2,35,55),(0xcbc8c,36,47),(0x1d2d35,36,49),(0x4a5b1a,36,51),(0x5026df,36,52),(0x290abe,36,53),(355,39,39),(10299,39,43),(45312,39,47),(11975,39,52),(0x580c7,43,44),(49600,43,55),(0x40748,44,47),(0xfec24,44,54),(22102,45,45),(0x57410,45,47),(0xa5bc2,46,48),(0x852c1,46,55),(0x99bc1,47,49),(0x252486,47,51),(0x41253,47,52),(0x73407,47,55),(0x194193,48,48),(0x1c8cb2,48,51),(0x944a5,48,53),(0x4dc24,48,54),(0x7c430,48,55),(0x15bcc1,49,49),(0x1707d0,49,55),(65020,51,54),(0x3cb58,51,55),(0x1c6867,52,55),(0x7bc8a,53,53),(0x15288e,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(612,![26,4,14,11,6,-12,-15,-37,-32,-9,19,17,40]),(739,![10,14,32,5,-1,-6,-19,-1,-2,20,-40,19,-15])]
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
theorem conclusion : AffineWireTree.Solves t1428 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1428

namespace W113Vega13.C00.N1429
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1429
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1429.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x476f4,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c0205370a340a2f052d052b0220021f061d0419060d1915]⟩,⟨2,0x1c49a,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013602]⟩,⟨2,3174,0x111011000211,[.raw 2 0x3575ff5 8 0x132020904012c02]⟩,⟨2,29361,0x111011020011,[.raw 2 0x3575ff5 25 0x5370a340a2f052d052b0220021f061d0419060d1915012c02]⟩,⟨2,0x1df63,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0x1db7f,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013502]⟩,⟨2,2325,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,82118,0x1020010101110,[.raw 2 0x1ff7757 10 0x137020c040133020904]⟩,⟨2,94494,0x120101010001,[.raw 2 0x37dddfd 10 0x133020137020c020906]⟩,⟨2,24807,0x110101020001,[.raw 2 0x35ddffd 12 0x133020134012f012c020108]⟩,⟨2,43766,0x10010201110,[.raw 2 0x3df7f57 23 0x1370202933401af330b2a042828216e1301b41205d50f]⟩,⟨2,28751,0x121101010001,[.raw 2 0x375ddfd 10 0x1330209040137020c04]⟩,⟨2,10857,0x110010200111,[.raw 2 0x35f7fd5 8 0x132022204013502]⟩,⟨2,27435,0x1121101010001,[.raw 2 0x175ddfd 21 0x53605350a330530041d0218040e140c0f11013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1429.length) := [(1751,0,0),(3503,0,1),(3847,0,2),(3484,0,3),(3389,0,4),(3484,0,5),(3448,0,6),(3661,0,7),(3548,0,8),(3538,0,9),(3335,0,10),(3548,0,11),(3620,0,12),(1097,1,1),(4490,1,2),(3011,1,3),(2074,1,4),(3763,1,5),(3251,1,6),(3404,1,7),(3335,1,8),(4365,1,9),(3986,1,10),(4199,1,11),(3745,1,12),(23434,1,39),(0x9894c,1,51),(0x85a5d,1,55),(2212,2,2),(3331,2,3),(3810,2,4),(3007,2,5),(3277,2,6),(4070,2,7),(3468,2,8),(3180,2,9),(2750,2,10),(3447,2,11),(3329,2,12),(1743,3,3),(3309,3,4),(3726,3,5),(3552,3,6),(3301,3,7),(3527,3,8),(3743,3,9),(3867,3,10),(3642,3,11),(3582,3,12),(1221,4,4),(3945,4,5),(3423,4,6),(3184,4,7),(3410,4,8),(4244,4,9),(4106,4,10),(3977,4,11),(3871,4,12),(1783,5,5),(3666,5,6),(3445,5,7),(3591,5,8),(3339,5,9),(3577,5,10),(3332,5,11),(3470,5,12),(1794,6,6),(3357,6,7),(3536,6,8),(3638,6,9),(3773,6,10),(3572,6,11),(3538,6,12),(1827,7,7),(3422,7,8),(3674,7,9),(3462,7,10),(3715,7,11),(3531,7,12),(0x2ede4,7,29),(1759,8,8),(3618,8,9),(3655,8,10),(3588,8,11),(3521,8,12),(1542,9,9),(3243,9,10),(3212,9,11),(3405,9,12),(1821,10,10),(3235,10,11),(3427,10,12),(1663,11,11),(0x998aa,11,12),(0x12f0dc,11,44),(0xd49d4,11,45),(0x80b07,11,54),(0x331632,12,12),(0x8a0dc,12,44),(0x533f3,12,49),(0x1f890f,12,54),(38148,13,29),(0x403bb,13,47),(25457,13,54),(0x4d626,14,43),(0x207ae,16,25),(0x612f2,16,50),(0x249cd,16,54),(0x684ef,18,43),(61539,18,49),(0x1e43b,18,51),(16492,18,53),(65677,19,51),(0x34341,19,55),(0x23d0b,20,43),(7907,22,39),(16487,22,43),(0x5687d,24,36),(71910,25,29),(0x3a12a,25,34),(0x74ff0,25,36),(0x2910e,25,47),(96986,25,48),(0x2138f,25,54),(0x37fc8,29,36),(24122,29,39),(0xac8a4,29,43),(0x252b6,29,47),(80024,29,50),(0x9d840,29,51),(0x477ef,29,55),(0x18a37d,34,47),(0x80c8f,34,50),(0x14c255,34,52),(0x19934,35,39),(0x17a8dd,35,44),(0x39c0b,35,54),(0x1d7a4d,36,43),(0xe424e,36,47),(0x25915e,36,49),(0x321458,36,51),(0x2aa632,36,52),(0x134a1e,36,53),(0x23a812,36,55),(14031,39,44),(34359,39,48),(76992,39,49),(7867,39,55),(17876,41,47),(0xcfe80,43,44),(0x3318c,43,45),(0x1a6e3,43,53),(0x15dc68,44,48),(0x8fa97,45,45),(0x1c5a90,45,55),(0x1270da,47,51),(0x79253,47,53),(0x604c5,47,54),(0x143744,48,54),(0x78cd7,51,54),(0x110fbc,53,54),(0x638bd,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68809,![2,2,1,2,1,0,-1,-4,-4,-2,1,2,4]),(757,![9,14,40,-11,-9,-13,-11,16,-4,-1,-21,5,-2]),(282,![2,40,-15,10,35,-10,5,8,4,-22,-16,-16,-7]),(44206,![2,-1,-1,-3,3,-2,0,-1,1,0,-1,4,-2])]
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
theorem conclusion : AffineWireTree.Solves t1429 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1429

namespace W113Vega13.C00.N1433
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1433
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1433.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x556aec7ea1683ccfa,0x1000100211100,[.raw 2 0x1fdfd5f 24 0x12c0264364b30322f012a032701260a1d1e1c4619019613]⟩,⟨2,0x1d246103892a766282,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020536052f0220021d02190218020d0a0f]⟩,⟨2,0x2b1b11aabc96241882,0x110010000211,[.raw 2 0x35f7ff5 10 0x13602012c0209020606]⟩,⟨2,0xfc00f953d3612c72a,0x1001010101120,[.raw 2 0x1f7775f 27 0x133020a360a350f3405310a300a2c1e2402200e1d0c19020e2817]⟩,⟨2,0xc6e8ec2887f25110a,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013402]⟩,⟨2,0x33bf7ab81fde973d2,0x1001101111200,[.raw 2 0x1f5d57f 10 0x12c0209020606013602]⟩,⟨2,0x12e6d16d0ddb13ec66,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x78b94fcd05e8ccda2,0x110101012001,[.raw 2 0x35dddfd 6 0x13402013302]⟩,⟨2,0x1246114e336ee10704,0x110101010021,[.raw 2 0x35dddfd 27 0xa360a350f3405310a300a2c1e2402200e1d0c19020e2817013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1433.length) := [(0xab021f7e5ac4a205c,6,39),(0x294afa379b2a6d24f8,9,39),(0x13ea7272de637c5766,9,40),(0x21ee9fffe084e4cdd8,12,14),(0x81f24b6b4eb7fc8d8,13,29),(0x1cfb8a0fbecc497798,13,44),(0x174982cfcec70b3e72,13,49),(0xff18c8d92ad0220e6,13,52),(0x1e617bf1278be0fac,14,18),(0x1f9945bdcca3667f84,14,25),(0x2fa5950159b31f43d4,14,35),(0xb706c15e05fda86a,14,40),(0x1cd90084fec3bc3e0e,14,48),(0x121d51bb31d228608c,14,52),(0x14b96b2748d610faca,14,53),(0x466c3c69395eca464,17,18),(0x24ee4b893f01df3f4a,17,44),(0x18ff68252d366d5d86,17,49),(0x541d95012c544a21c,18,18),(0x9a6fe155a060f8588,18,29),(0x814dd645251fa2b0c8,18,35),(0x4271e1efc5f7f575e2,18,53),(0x259dfda5f279d3c408,18,54),(0x50b3396e667fb0860,20,25),(0x134a103368dbae5a,21,39),(0x136f3b9cf8605c68a0,21,48),(0x11027f8a920fc055e4,21,53),(0x9be34f1253d599ae8,21,54),(0xea8b42f3d30c619a4,22,25),(0xce2fb75f43bdb1df8,22,35),(0x182588b89fe3fb3040,22,43),(0x162c2d8ff39a6a715a,22,48),(0x3dba2240d582ee87fe,22,53),(0x6381a46c5b89eff9fe,22,54),(0x36d63cdcdccd876c18,23,25),(0xb65b1a66e1817af6,23,40),(0x6c12244bcfcc2a691e,23,46),(0x2508d833afa4935ac0,23,47),(0x1120fa8de1622e2da6,23,53),(0x3d330aeaee0c0d02e,23,54),(0x1c7feb2214856fd824,24,25),(0x7045a78efdcf0d354,24,29),(0x5005b682a3319bcdb0,24,36),(0x6135c76dba367c04,24,39),(0xa70ac3a611ceaac84,25,29),(0x4a61cf38599b11e74,25,31),(0x340bf9c5569d6aed00,25,49),(0x4aa42cab043d926a,25,53),(0x3498b42a91e6c88c4,27,29),(0x564a5053648a3c6e2c,27,36),(0x14be0689bb175261a8,29,29),(0x32adf66ce3d9d9eb02,29,43),(0x14f6bce25096b6efcc,29,54),(0x1a264882baedade7c,30,49),(0x121f26f2d6b512b94e,31,49),(0x848762b6ddd921bba,31,52),(0x140a29f6d9994688d4,32,36),(0x45c55c00813409f8,32,42),(0x3b69d832780f352bcc,32,44),(0x4b5dae24bbf6cf6de4,33,36),(0xdf008203e33bb2fa,35,42),(0x4eb47dd444aebc49c,36,38),(0x4415d1ec29c3ae25e,36,46),(0x58a29f4198fd8bdbd0,36,47),(0xcd51d8b837931d64f8,36,50),(0x41ae0c5b1e6d20c14,38,44),(0x5364ec634025c16fc,38,49),(0x8ece053653c6ff48a,39,46),(0x67eb6beb37349458c,40,52),(0x3a518e2fe4dca38d,41,47),(0x63bc64e9af8a7f64,42,46),(0x108d449bfbc26e730,42,52),(0x7f8e6d730412c0a50d,43,44),(0x3aa69885cf0e10acc5,44,47),(0x3ca57d5166e9b8eb41,44,53),(0x131fe1a61087c5f3a8,45,46),(0x41190c674f2b72dbaa,45,48),(0x31e49f9d5fb6a9d17f,45,52),(0x2573a7ac1e4bf53ba5,48,48),(0x6b3081fd9f37c17cc5,49,53),(0x39ba245c736fc8b8d6,51,51),(0x7d640fa73c9d4b33a5,52,54)]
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
theorem conclusion : AffineWireTree.Solves t1433 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1433

namespace W113Vega13.C00.N1434
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1434
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1434.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xc6a3f441099d23935c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x71ddc6dd4cbea776d8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013602]⟩,⟨2,0x8b64c772c9cbc6f6,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩,⟨2,0x615c0e7b1555030e06,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013402]⟩,⟨2,0x1c0b55e8caefedc39c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602013202]⟩,⟨2,0x4d912bb1208e6b430a,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0xb2b4b5df532309c54,0x110101012001,[.raw 2 0x35dddfd 6 0x13402013302]⟩,⟨2,0x68124e51b75de60fbc,0x110101010021,[.raw 2 0x35dddfd 21 0x535053405320530052c0a24061d04190f11013302]⟩,⟨2,0x8efcf84a408dfd934,0x110010200111,[.raw 2 0x35f7fd5 8 0x132022204013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1434.length) := [(0x378fea504a5a4577920,7,45),(0x19a8bfe39f444e0536,9,39),(0xc81d0b668796a3bcc,9,42),(0x9f24062a2a0a18d274,13,44),(0x1036c2f36e0278d5e4,14,14),(0x56307f7cc28aae5aa4,14,25),(0x792b74118ccf342c28,14,35),(0x318763eb6605c7d08,14,39),(0x12049976b1aa0a8dc02,14,48),(0xf3cbdd408f28b2ca7e,14,53),(0x3e9706c810a28eb668,17,48),(0xf7d98b77cf56ec130,17,53),(0x52ec89571420f79e74,18,29),(0x2657eb9281829853460,18,35),(0x7f073bdc37bf693e04,18,44),(0xcdcd3686737e8ade1a,18,52),(0x9245d475eb80140440,18,53),(0x37123d04b808e4076e,18,54),(0x1377964d000e3c11e0,19,43),(0x9bcea51653a59aa2da,20,47),(0x948a536af0a2b0584,21,53),(0x2a82c5e732989e5870,22,35),(0x3e658c99e9126e5c6,22,40),(0x1377964d000e3c11e0,22,43),(0x5f867fdc8cb51df5e,22,47),(0xc39a3871c9ffaa6474,22,48),(0x89196690a1ef15c9a,22,51),(0x6724362de56d1bcca8,23,25),(0x84db15e76f724145a8,24,25),(0x5970819e84618b16b6,24,29),(0x138c19330b76058634,24,34),(0x3117c8ecbecb1e09e60,24,36),(0xce49ee8f3b3f3c148,24,45),(0x10f68a1f06cdcb46492,24,48),(0x532be911c4f7bebbfe,24,51),(0x3f4e74b0b45baefb74,25,26),(0x10859056eb8ea633c0,25,29),(0x2cced631a8eed69558,25,31),(0x2f42508a008b97b198,25,33),(0x19348295075a71fc840,25,44),(0x1ceee6ae6f770c8d2a,25,45),(0xc3b4a7f673678398ba,26,53),(0x1628d9e913afb0e54a,29,29),(0x2e3eaadd5e092807a92,29,36),(0x1a62ed55b0d7a3f195,29,37),(0x6faf6f26bc7c28db1,29,39),(0x596578df5f7520d5,29,40),(0x3d378739a65060bb1,29,42),(0x14811f52f7b43d3da40,29,43),(0x4a73b2933d4cc76176,31,43),(0x8317e397bc349ea136,31,50),(0x229b698165fc41372c0,32,36),(0xe24a98ea884f1175f0,32,44),(0x3443cd2627707f7bc,32,49),(0x844a09045f3f6c765c,33,53),(0x12e54de5595d06fa9a,35,42),(0x542c68e0ca64c25b372,36,46),(0xfd5d5ae887d39639fe,36,47),(0x4e5e903d1dd40a51952,36,50),(0x1896b034d6642117ee,38,48),(0xb40ea3eb1d1a54b08,39,50),(0xbc8d5326b9f454e58,39,51),(0x19c559645acd342532,40,44),(0x1a53bfd7c9797be50b,40,52),(0x28f913db7dc56519,42,43),(0x111be0118c36ddbb67,42,47),(0x11070d8041be81df1c,42,50),(0x38c9fdc1ba3187e594a,43,44),(0x10b4f6543225778b6c1,43,45),(0xd4fffab0fe7eefba2,44,47),(0x39e64b479f17ec918c9,44,53),(0x1f8f8fbe0f2cb8f514,45,45),(0xb24cc477d664d4d0de,45,46),(0xb7dfdf76dc0c2af4,45,47),(0x1c48cc29a410094449f,45,50),(0x55f88d8cce11fd6685,47,48),(0xa15a600edd1f752a2b,48,48),(0xd671f7c69a901e06ae,48,51),(0x2e781417301c439d1,50,50),(0x9041b3c597d4888008,51,51),(0x12154dd0cf46dba94d4,52,52),(0xd22740a01b3bfd5dd7,52,53),(0x47fb7a2dfd18a13aa0,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1434 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1434

namespace W113Vega13.C00.N1437
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1437
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1437.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4a333,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x1e88a,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x33111,0x110210001110,[.raw 2 0x35f7f57 8 0x137020135020c04]⟩,⟨2,37837,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,13689,0x1110210001110,[.raw 2 0x15f7f57 8 0x137020c04013502]⟩,⟨2,79615,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013402]⟩,⟨2,0x32718,0x110101012001,[.raw 2 0x35dddfd 6 0x13402013302]⟩,⟨2,24085,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1437.length) := [(17536,0,0),(35541,0,1),(35352,0,2),(35817,0,3),(35924,0,4),(35451,0,5),(35623,0,6),(35745,0,7),(36338,0,8),(36735,0,9),(36056,0,10),(35780,0,11),(35917,0,12),(17849,1,1),(35683,1,2),(35904,1,3),(35899,1,4),(35657,1,5),(35754,1,6),(35056,1,7),(35656,1,8),(36476,1,9),(35705,1,10),(36609,1,11),(36486,1,12),(17790,2,2),(35613,2,3),(35730,2,4),(35763,2,5),(35549,2,6),(36199,2,7),(36300,2,8),(35999,2,9),(36040,2,10),(35328,2,11),(35321,2,12),(18196,3,3),(36165,3,4),(35223,3,5),(36202,3,6),(35908,3,7),(35804,3,8),(35804,3,9),(35719,3,10),(35683,3,11),(36338,3,12),(18014,4,4),(35455,4,5),(36103,4,6),(35441,4,7),(35548,4,8),(35985,4,9),(35662,4,10),(36204,4,11),(36471,4,12),(18105,5,5),(35268,5,6),(35838,5,7),(36079,5,8),(36017,5,9),(35972,5,10),(35777,5,11),(35148,5,12),(18025,6,6),(36492,6,7),(36205,6,8),(35700,6,9),(35897,6,10),(34909,6,11),(35740,6,12),(0x11b6dc,6,53),(17287,7,7),(35341,7,8),(36880,7,9),(35883,7,10),(36673,7,11),(36920,7,12),(17598,8,8),(35526,8,9),(35631,8,10),(36096,8,11),(36161,8,12),(16939,9,9),(35417,9,10),(34775,9,11),(34848,9,12),(17890,10,10),(35562,10,11),(35595,10,12),(17711,11,11),(34897,11,12),(0x389ee,11,47),(0x119cfd,11,52),(17738,12,12),(38848,12,14),(0x2bc4c5,12,35),(0x230f18,12,47),(0x3640fa,12,50),(0xfecf4,13,44),(0x262d8,13,49),(0x50aa9,13,51),(51671,14,47),(0x4f953,14,48),(44141,14,49),(0x5da17,18,35),(0x3fb84,18,46),(51994,18,53),(85686,18,54),(72722,20,43),(97471,20,48),(0x20969,21,48),(2979,22,39),(97934,22,45),(50590,22,50),(0x20101,24,48),(66302,25,44),(0xa03e3,25,45),(0x32473,25,47),(0x2275f,25,49),(0x116489,25,51),(38819,27,48),(0x39a01,29,35),(0x4dda4,29,36),(20900,29,39),(0x5b36c,29,43),(0x20c22,34,47),(0x1a3b2f,35,36),(31356,35,39),(0x45788,35,49),(0x2d1ae,35,51),(0x1f501,35,53),(0x38d39,36,45),(0xf9749,36,46),(0x1a2c75,36,47),(0x3dfae,36,50),(0x60aec3,36,54),(25473,38,51),(13859,39,46),(864,39,51),(52700,40,44),(8611,40,46),(70343,40,51),(88284,40,52),(13383,42,47),(0x189b68,43,44),(66473,43,46),(0x5b657,43,49),(0x47275,43,52),(0x52bbf,43,53),(0x1f640f,44,44),(0x16ac0e,44,51),(0xa66d5,45,47),(0x130d70,45,48),(0x7695f,45,49),(0x22017,45,50),(0x9f9a0,45,52),(0x2faa7,46,48),(0x4e199,47,48),(0x1406fb,47,54),(0x41b39,48,48),(0x6b6d8,48,50),(0x182237,48,51),(0x77e0a,48,54),(0x45d20,49,50),(0xa298e,50,52),(0xc7cbc,51,54),(0x42b86c,51,55),(94752,52,52),(99496,53,54),(0x9a35a,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(682,![4,-33,18,0,-18,2,33,11,5,9,17,-40,-6]),(627,![40,4,28,2,-9,17,19,-14,-36,-36,-14,10,10]),(1638,![9,21,-7,1,10,-2,-12,37,8,-40,-5,-30,-30]),(257,![5,9,-11,40,28,-39,28,9,0,-3,-7,-10,38])]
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
theorem conclusion : AffineWireTree.Solves t1437 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1437

namespace W113Vega13.C00.N1438
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1438
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1438.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x173e0765310517c8c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x6b887148f93e7610,0x1000100211100,[.raw 2 0x1fdfd5f 23 0x12c0205320a300a2f05250a230a22021d021b06191413]⟩,⟨2,0x9bd2ffa246f10f8a,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x178fcbf9785164f54,0x110102001110,[.raw 2 0x35dff57 8 0x131020137020704]⟩,⟨2,0x32071ae4f35ca00e,0x1001010201110,[.raw 2 0x1f77f57 36 0x13302019b372335018c34018c32019b30462e0f2d462b0b29462406210620141902d91b]⟩,⟨2,0x11159d1d3d9407d8,0x1001010101210,[.raw 2 0x1f77777 26 0x1330255376e362332552d232c012a012914210e1d0a1a01aa15]⟩,⟨2,0x5f0cf8c4e81aa0b2,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013402]⟩,⟨2,0x1227a31748be14980,0x110101012001,[.raw 2 0x35dddfd 6 0x13402013302]⟩,⟨2,0x2ce67b3e8509256e,0x110101210001,[.raw 2 0x35dddfd 36 0x19b372335018c34018c32019b30462e0f2d462b0b29462406210620141902d91b013302]⟩,⟨2,0x2d4521c9837b7d6,0x1001012110001,[.raw 2 0x1f775fd 8 0x137020704013102]⟩,⟨2,0x18de3b9d5f14a7a4c,0x110110201100,[.raw 2 0x35d7f5f 10 0x1300207040137020104]⟩,⟨2,0x43d7df025230a6ea,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1438.length) := [(0xaaf02a51c2f897f4,11,13),(0x1c8cc78fc49723e2c,11,14),(0x4f9abcdffe494189c,12,13),(0x20febf883bc4bc8c4,12,32),(0x4aebfb088ffff5fc,13,14),(0xab52a20fa22d8e64,13,18),(0x284fbfea7c25f2152,13,44),(0x2f6a06c9d75e31764,13,45),(0x600eafd2e15a48ee,13,48),(0x2a30b1e0cd05b973e,13,51),(0x648674366a9bf5a0,14,14),(0x3574b096e2fb67c94,14,48),(0x447374feeec355266,14,49),(0x1ba3895b9498799ac,15,47),(0x8e2a07bddd724466,15,51),(0x1e56fce6331d18512,16,45),(0x4c079b572e958444,16,47),(0x260aaca2388459e20,16,48),(0x3f103e25851221d00,16,51),(0x25efafcf9abaee2c0,16,54),(0x2f5b13c364333090,17,47),(0x2e62ce6ce1ba74f0a,17,48),(0x2ae3ed22b5a71e66,17,51),(0xb2db0c25cfd7636c,18,43),(0x12273fe617c3cf47e,18,49),(0xc987121254b9446a,18,52),(0xea0b613f5576b830,18,54),(0x226813493df65940,20,24),(0x8107bf94e6d25dac,20,54),(0x1ab788d9025653480,21,36),(0xb2db0c25cfd7636c,22,43),(0x2e62ce6ce1ba74f0a,22,45),(0x54a9b9638c2810de,22,54),(0x8d2c9f3c75e5283c,23,55),(0x37fe85c5708d600c,24,29),(0x1cb39b896b6408a8,24,39),(0xaee8121987570734,24,47),(0xb29b85db1c815f44,25,25),(0x3ae313fb320f0a186,26,44),(0xec3951bf9817d138,26,49),(0x7c7ecd8b02442124,27,29),(0x146b161f58ac6b6fc,28,45),(0x15e2f5f507de623c,29,39),(0x33c311705368f2e2a,29,43),(0x12d794a660f407c68,29,48),(0xdf41186d6edc60bc,29,50),(0x2ae1a96fc5e473292,29,51),(0x432776cf680bfa86,29,53),(0x10d1ff157ed71189e,29,54),(0x6653de0f00e28ec8,31,50),(0xbc199b28e420d57c,31,55),(0x753cff4e9ff62fa8,32,36),(0x1a549dbaaf7676cf4,32,45),(0xebd34c9376b6da62,32,52),(0x16d0abd8c2a2130d0,33,45),(0x2072ca688bc99381c,33,49),(0x2012a09f42cab2dc,35,44),(0x49734c1d9e016732,36,38),(0x7248759588f43d7e6,36,46),(0xa1ccdf6d8721be14a,36,50),(0x10caf4d5093b7db7d6,36,54),(0xb3873d560d70a99f6,36,55),(0x6bb24063f4e71b22,39,46),(0x1058cbc6ee8de3f1,39,47),(0x2ea5a5841064501a,39,48),(0x2e86fc40b43d5a21,39,51),(0x8a32254a86eba47,39,55),(0x11e61aebd9c17191,40,46),(0x434db6ac68c02900,40,52),(0x2056faf78917bc1b,40,54),(0x36094d1c36b5d68c,41,55),(0x460e9c820c436c2e,42,47),(0x437df1cf55fbe581,42,55),(0xe3578c895f9465a64,43,44),(0x1fb18e679403abded,43,49),(0x14cd20a29329baa2a,45,47),(0x93f48b15f7ac7e18f,45,48),(0x1b792aee69ef6ab38,47,54),(0x301ea128c61a47ba0,52,52),(0x15da54cfdda010968,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1438 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1438

namespace W113Vega13.C00.N1439
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1439
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1439.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x520aa0add11d83a324c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x22c2fe590c0c9733698,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x11035559605abee4ade,0x111011000211,[.raw 2 0x3575ff5 8 0x132020904012c02]⟩,⟨2,0xd7799371fa9d2ffd20,0x110101012001,[.raw 2 0x35dddfd 6 0x13402013302]⟩,⟨2,0x981396b5e32f1aae22,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩,⟨2,0x641939b7d44c80172e,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013002]⟩,⟨2,0x134ff3f9de085716e98,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1439.length) := [(0x7e3b3740796684dff8,9,39),(0x13d7ae18668f29f25f0a,13,44),(0xce0a963bd524ae70,13,49),(0x3e31e9c19105f9e876e,13,52),(0x2b01ef20b589f022d5a,13,54),(0x1321b84884cb13b5ffc,14,14),(0xc2719ab361ad25adc1c,14,35),(0x2ec8c14a09c0bbc503e,14,48),(0x2b5dd12737509475736,14,49),(0xee53a71a6181633d46,14,50),(0x180e900111ffa0160ee,14,52),(0xb1bb6fd69f43bacc0,16,43),(0x1d9f3d4e6fe09f220,18,47),(0xcf5aad250f2459ee0,18,50),(0x941c32882f631baa0,18,52),(0xca346dd68c4876d3c,23,25),(0x3bc6f5598d501527166,23,50),(0x1e3ace22af035e76bb0,24,24),(0x1d16633d413890d114,24,25),(0x129957e53f01b915b0c,24,29),(0x8c30906347388761028,24,36),(0x1167d4dc50dfbc3698,24,39),(0x4140cbc41a7353ceb60,24,46),(0x77375d886ee25e014ac,24,54),(0x15ae1a8718a2aa1c802,25,44),(0x29c2cbdfb68c1877d88,25,49),(0x3de985332520ed097c8,25,53),(0x714b40793610dcb0ab0,26,36),(0x2a9c357179966de471a,26,49),(0x7a22572f195bd826e56,26,54),(0x184481f9da5cf1806e6,27,53),(0x1f2b19ad2533905722,28,49),(0xfa55cef600e3c649a0,29,30),(0x4868f46a6d4f2724c4,29,39),(0x1770eb23ebf54f6f6,29,40),(0x42c1e1e11621bbe3700,29,43),(0x15cde45104be51c987e,29,45),(0x45198b1e387e629828a,29,47),(0x550f8e3cdd9598de54,29,48),(0xcd204c7d08fee9c24e,29,53),(0x439ae3f96f4c67ea40,30,45),(0x8301515d76a0850602,30,49),(0x158c36790daad03af3c,31,49),(0x226d754fbe6a21b2c48,31,53),(0x163b12ef63096372f9c,32,36),(0xd4a826923294635df60,32,44),(0xc405b6b2df778491b4,32,49),(0x4428e5802586e2c9dea,32,52),(0x4f7f69575e10489786a,32,54),(0x102daa8991a7177feb0,33,52),(0x356dbac471cc5e55b5e,33,54),(0xa744a5009ca2fded2a,35,40),(0x14544627ba03f06a5d2c,35,44),(0x660c39cd720788a95ee,36,43),(0x1b34187005880d0fee4e,36,46),(0xdc87b3f575dc73d024,36,53),(0x1b12c4d0988e33f21d,38,44),(0x664a02bbf0e7375ca7,38,48),(0x7f92d501b9157d84f,38,49),(0x21f524c2cefab77b23,38,54),(0x30ba0f4c43ec5f2956,39,43),(0x31d66e659b51985436,39,46),(0x318a30e024610b36f3,39,47),(0x3d20e83d109000f081,39,50),(0xa01f343b3e3a1053f4,39,51),(0x14075c03bc1a8553f8,39,53),(0x2f652ee3e63431d0,40,43),(0xa077fc4d29a828331b,40,47),(0x5db86d34f3f0161bd2,40,50),(0x2c19f97a3c4e99d542,40,52),(0x84511730dd0aecc7f0,42,47),(0x6ff39bfa1b2c9e3207,42,50),(0x14e79333b8d5dc97a8,42,53),(0x14c0d14cdd61a821e320,43,44),(0x816aa657db6e3458544,44,47),(0x1bc5497988e2952fe0,45,46),(0x6ed41256ada6ddef249,45,48),(0x792ae38302c7d08a624,45,50),(0x9cf0c2af1185c5f6c05,48,48),(0xeca7f583cf2ecc146bc,49,50),(0x78466acb8cedb151542,50,54),(0x1ff49f86bedc236d97c,52,52),(0x5380622502ff435d7d2,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1439 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1439

namespace W113Vega13.C00.N1442
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1442
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1442.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x9c35ec11a8c9076b0be,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020535052f0220021d02190218020d0a0f]⟩,⟨2,0x269f9018a637767d5e2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0xfc1e6b2245885dee4d4,0x110100001120,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0x872e0173f8cd19ca8a,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,0x93c342210af0d5f68de,0x110010000211,[.raw 2 0x35f7ff5 10 0x13502012c0209020606]⟩,⟨2,0x504d4730a216e50f06,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩,⟨2,0x32e08dd9d765bd03014,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x4242c48e49c4f7d9de,0x111011200011,[.raw 2 0x3575ff5 28 0x643519343230322f012a012803270a200a1d1e1c3c19019617012c02]⟩,⟨2,0xa989d41ac6ec642b22,0x1001011110021,[.raw 2 0x1f755fd 22 0x12a01290128012701261421141a461901af11013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1442.length) := [(0x2f070cfa5bc13dcb326,6,38),(0x77e15a70add9d9eccd6,9,39),(0x18d85b994f87a4a9bbc,9,40),(0x2fe79e688bc2abea9f8,12,32),(0x459a450a04f0b1fe1c0,13,13),(0x4da825928163b3bf7d4,13,14),(0x672379e9ee40ccfc118,13,18),(0x1e7aa15bba60015b138,13,29),(0x2b06476a613e350c95ec,13,35),(0x387aca232f7fb60c160,14,16),(0x33c73265a03122f86ac,14,18),(0x54097aa5dc1fb5a943c,14,22),(0xaf3c3da0c64d32d6884,14,25),(0x7bd0f909aa513c986a,14,39),(0x4bb7af49999ae915c6,14,40),(0x5411e5a746468e021a8,14,44),(0x41a8ff4e8cb8db44c7e,15,54),(0x35f0bc91aec2e6c98ac,16,48),(0xf759f0874f613efbdc,17,18),(0x3612313da9b753a0f1c,17,22),(0x1a2582aaee4e0730c6,17,39),(0xf2a0e6ee8f2d57180d8,17,54),(0x4c317a8317fec493304,18,18),(0x4481c434e9eb148e424,18,32),(0x2b6842573245de19dc4,18,35),(0x20f17343b553e484a6a,18,48),(0xff00646c16360bfb31a,18,53),(0x47cd11b264a87038f1c,18,54),(0x1c7572fcdd62189c0c94,19,35),(0x10f310492787d9dde970,20,47),(0x66b60cfea5bfaedce1a,20,53),(0x4bb7ccb95dad4581a4,21,24),(0x7f77f70d1e3ffa324c,21,25),(0x48f8ef2c9e91925b714,21,32),(0x5df444c2b819cc34f6a,21,43),(0x92a9988ff4c174b5c2c,21,50),(0x1053cfdd1bcc07d5c,22,26),(0x63d81acb2161e14ee4,22,33),(0x9ed4d0e3fa4acc924ca,22,44),(0x14babf866b6266fa1e48,22,53),(0x2faf77a6dea794270fc,23,27),(0x10b372ac6d1afb8b568,23,32),(0x69a71c4e1a42c48b3c,23,38),(0xb2fcef57693c9fddce8,23,53),(0x5f1997a0c06915fb500,24,29),(0x8ae50baee9fb43c1108,24,48),(0x8ca597cdfe2c9a22760,25,25),(0x1d16eac5acac3e014d4,25,29),(0x4343baf72eeb2cab840,25,32),(0x15be1edc734ea94be3c8,26,44),(0x13fbd163a0dc15b6531a,26,46),(0x44be4e2b69ac6424eb8,27,29),(0xacd544812d54a81d96c,28,44),(0x527d1d3744a6a091910,28,54),(0x1642cdfab0d81e93670,29,29),(0xa08ae030708f4183f4,29,31),(0x55de7c80d7c7b7872,29,38),(0xe024fd812ccb6c3fc0,29,40),(0x705c33ae7e32d14c4a6,29,43),(0x2b007154ffbc70d3cfc,29,53),(0x508c266d4ac88d63162,31,45),(0x171fdc798f46a0d7a16,31,46),(0xa696e8a9832f01580ce,31,48),(0xab4af01474fbe2c79e,32,44),(0x52c7795b84d90cc4ba4,32,49),(0x2b3e9b67bd60fa19c64,33,47),(0xbc0f578b8877621255a,33,53),(0x294de8a3ac4728b99000,33,54),(0x5c2d140ca20e3edd408,38,44),(0x1256c3bd76028a0545f,38,49),(0x635beabca96bab21d5,39,44),(0x1db9ee7c5ce0513dd30,39,46),(0x2e84d51672a326bda3,40,43),(0x14cb9796c00b99506db,40,44),(0x27111ebd060f72ade2b,40,46),(0x3d3e89e9fa877fa037f,40,47),(0x1f1535a3b83866efbaa,40,53),(0x29d8aedc4d953bc3e28,41,46),(0x9f4e413b3e91b66afe,42,43),(0x10383db7f212eaae4f2,42,53),(0xaa5ff2635ab3fcedfb,42,54),(0x88b1c4ab34688cb60ac,44,47),(0x5a7bc86b2eb2a29da6b,45,54)]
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
theorem conclusion : AffineWireTree.Solves t1442 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1442

namespace W113Vega13.C00.N1444
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1444
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1444.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1f2f077ff8c44124f0,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020535052f0220021d02190218020d0a0f]⟩,⟨2,0x13541d2661aee10bd2,0x110102001110,[.raw 2 0x35dff57 6 0x13102013602]⟩,⟨2,0x7e916c1476f700b6c,0x110101001210,[.raw 2 0x35ddf77 12 0x1310201360135012c020908]⟩,⟨2,0x1549e1cc3161fcd874,0x111011000211,[.raw 2 0x3575ff5 8 0x132020904012c02]⟩,⟨2,0xcb33dbc85428487b4,0x111011200011,[.raw 2 0x3575ff5 28 0x643519343230322f012a012803270a200a1d1e1c3c19019617012c02]⟩,⟨2,0x23a2e797bad4e56666,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13702012b0209020606]⟩,⟨2,0x10ec972cc12c585bb6,0x110100200110,[.raw 2 0x35dffd7 27 0x5350a3405311430052c0a24041d0419020d0f130136012f012c06]⟩,⟨2,0x271b3470ab6205e60a,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0xa1267d0d112d223c,0x1001010110201,[.raw 2 0x1f775fd 12 0x1360135012c020908013102]⟩,⟨2,0x362c086f6c85d0234,0x1000100110120,[.raw 2 0x1fdf5df 23 0x5350a3405310530142c0a24041d0419020d0f13012f02]⟩,⟨2,0xbfc83b3038646e60e,0x1001012110001,[.raw 2 0x1f775fd 6 0x13602013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1444.length) := [(0x134cb26a51cf54dd74,3,38),(0x27ca73c4283b1c2e0,9,16),(0x9a00c4a5873a1948a,9,39),(0xee00539da5d362adc,13,18),(0xe0ba41e671b0e7014,13,29),(0x2b8b8809634f109ac8,13,43),(0x4e5eb004392a0c2c80,13,44),(0xff080deb2f47bb504,13,49),(0x8d3a75968863eb2b38,14,36),(0x1dab2c7aabe0452b0c,14,55),(0x1e41f5f6913c13f0be,15,48),(0x151a390dbb1d3e2c1a,16,43),(0x5820337e55db050108,16,53),(0xfb9b2e11216b609e2,17,44),(0x7a92ede006b9cf26a0,17,49),(0x27987c79ceb1b34454,17,51),(0xb82aa197bb7c8c916,17,52),(0x3530af703843156688,17,55),(0xcfe9d8bf0e1e6b190,18,18),(0x3b77702e35097b7fc,18,49),(0x27d590bc9bb5941c40,18,53),(0x57e9ca2007abbb4e8,18,55),(0xc5266a5a71a44efcc,20,46),(0x1de1db266dcd52899c,20,47),(0x234572773a37077e16,20,53),(0x37a65223b66522ccb0,21,36),(0x3baa2639fc4f68abbe,21,52),(0x2f0dfcf411bd18a946,22,47),(0x9f90f9db8e6dcea7a,22,53),(0x2098afae955420654c,23,23),(0x270c4dc7e3f2f839c0,23,24),(0x1ada69911c406597d4,23,52),(0x83952b656beeb0fa8,24,24),(0xd0435b53c575e23d0,24,46),(0x108bbe0bd8a4573478,24,48),(0x5159794096a071a64c,24,52),(0x1484e6409ea29ab990,25,25),(0xf3c1293b182ef6880,25,29),(0x1ba7e5f037d6885038,26,29),(0xf974e33019fa24108,26,52),(0x639cd8a91a92c10eb0,26,55),(0x1feb876093741409c8,27,29),(0x28c94dea24dd24ee2a,27,47),(0x13f3c344c44a70d4ec,27,48),(0x39fde9e6e4cc801b0,27,52),(0x19ccc780faa71bd5d4,28,36),(0xaf4065a26afd88f38,29,30),(0xece8a5338b80ff108,29,31),(0x2235d651c685c12968,29,32),(0x300117a067e944f0a,29,38),(0xdc101b106cd9a7c2,29,40),(0x21f0f72fc79fd224cc,29,43),(0xa98abbc948a9bcb0,29,50),(0x1c7ceeb92f58e6f258,29,53),(0x18c3afdbadfa0d0a92,31,48),(0x4cff5f22c5f02d2592,31,55),(0x244095294086802156,32,51),(0x68ac1c04375689d88,32,52),(0x5e8c0e2089ac123410,33,47),(0x466b384ee6f2f56d9e,33,48),(0x20018d1a469e64eb52,33,52),(0xbe84ef140f93f57a0,33,55),(0x7018427500ac8989c,35,39),(0x1e8c76e3476e1e6bdae,36,46),(0x3fc8faaf1f3389d172,36,54),(0x34c5bcf576c26e61e,38,44),(0x985795854851d03c2,38,48),(0x5b916dcd572d8e6fa,39,43),(0x354b8a9e0a7b3cf62,39,49),(0x7086407cf92bb1f8b,39,54),(0x1b651dedfdcd87293,40,45),(0x11aeee61ab7e2d903,40,50),(0x84a9f4172f3e1acd6,40,53),(0x26cfb7a87c7892ba0,40,54),(0x18b695e30e55cc96b68,43,44),(0x71494ee9102cdcf666,43,51),(0x11b950313ed0dd0481,43,55),(0x7ae8f0cf259f92fb42,44,53),(0x13b191d232aaaeea51,45,48),(0x1581e3143a7375aaf8,45,55),(0x346a35160965d99bd7,46,46)]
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
theorem conclusion : AffineWireTree.Solves t1444 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1444

namespace W113Vega13.C00.N1447
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1447
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1447.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xb07ad7737fe0738111aa,0x210010000111,[.raw 2 0x3df7fd5 8 0x135020137020c04]⟩,⟨2,0xafc6a602d570c89462c6,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04013702]⟩,⟨2,0x34f1857b794268dfff16,0x110010000211,[.raw 2 0x35f7ff5 10 0x13502012c0209020606]⟩,⟨2,0xd0643618a7f0b72acf8c,0x110102000110,[.raw 2 0x35dffd7 10 0x138020136012f012c06]⟩,⟨2,0x17c79f1d00132dffdf58,0x110010001211,[.raw 2 0x35f7f75 16 0x135012f012c0601380136012c020908]⟩,⟨2,0xc1c686bc6424b5ceddf8,0x110102001110,[.raw 2 0x35dff57 6 0x13102013602]⟩,⟨2,0x140ecd5779dfe0ee742,0x1000200111100,[.raw 2 0x1fff55f 25 0x12c020a3805351e340a2f052d01280a24061f0c1d04172315]⟩,⟨2,0xe561e75ec57aca1f066a,0x1000100211100,[.raw 2 0x1fdfd5f 26 0x12c026435193419323230192f012804270a1d281c3c19019615]⟩,⟨2,0x2c9d797f86fb929f1ca8,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020535052f0220021d02190218020d0a0f]⟩,⟨2,0x7050408601a645229614,0x110100200110,[.raw 2 0x35dffd7 12 0x1380222040136012f012c06]⟩,⟨2,0xe4e63bf641134af4bcf2,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x3f21324f42996e2e655e,0x1001010111201,[.raw 2 0x1f7757d 14 0x1360135012f022c02090a013802]⟩,⟨2,0x2a8ae0e9cdfbda764976,0x1001012110001,[.raw 2 0x1f775fd 6 0x13602013102]⟩,⟨2,0x5c7dc30e8aac5631fe6e,0x201101111000,[.raw 2 0x3f5d57f 8 0x137020135020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1447.length) := [(0x3d7a9dcbaeb5708e3f8c,3,41),(0x85c59614fc74149c5e16,9,39),(0x447ae62fe8132982e688,13,44),(0x97e0573264d82ef7e80c,14,29),(0x54fa4c25dfdd882220548,14,36),(0x5d31df666a53794e524,14,39),(0x64afe5ed9aae4bcc8c6,14,40),(0x1fa219609d216e25ae1a4,14,52),(0x44a4c3b46e4c8ea2cdd96,14,57),(0x24edab68ed1df82826a1e,16,46),(0x2bb401e6ba78790fb828,16,53),(0x123aaf983d2ba45597c88,17,29),(0x2e11118b13c69e8f18bbc,17,48),(0x195e1da0e9df3f9a00b12,17,51),(0x4fc224a6c32038c4b2d0,17,52),(0x1b5f10fae7fd9eb21b3c,18,18),(0x5bcaa58c9bbb7a4b6958,18,44),(0x1982a36149b5733f8c878,18,57),(0x9b783f4e902cf130f494,19,35),(0x11d73d665be6364c04640,19,44),(0x155f8e8dc171d36eff18,20,24),(0x5e4757476eff0013f7e2,20,45),(0x1e6651cd284d6ad0f62ee,20,46),(0x1933920c2e9495398cc2c,20,47),(0x333464c0ff23a24061502,20,53),(0x2e34f5b19ba2cecbcd4f0,20,54),(0x8b6719d84fd1336594f4,21,23),(0x7d65eff110e0c72db52c,21,29),(0x181b7f79be2f23c6214e0,21,52),(0x65d8706679a579ec7694,22,24),(0x4cd036847da67f36a8a,22,40),(0xd37d597dc0ba99c6624e,22,43),(0x841ad20926fbbcce4d8,22,51),(0x157556dc80816200644b6,22,55),(0x23c71c1a90d17eeef3eee,22,57),(0x42d02d6ef998f8c8988c,23,23),(0x28d6ea1df2fb66fdd4f12,23,54),(0x2b7aaa076ac5b95b5a7c,24,24),(0x67f32ca2d71ba342bf06,24,46),(0x57637a3ca84407d98478,25,25),(0x12b2c06219e96749963ac,26,29),(0x1d63c96d97e20c1c41b4,26,44),(0x6c4524fd664700bc28ee,26,48),(0xdc29dc3afa126d475cb0,26,57),(0x25b430ce526eb06d7fdb6,27,56),(0x21b0aabcdaf7639aa90ec,28,29),(0xa2d832b558121b621cd4,28,48),(0x74aaa68f6ca745e07938,29,32),(0x1338bd32a0bfb50c6524,29,38),(0x14a3d4868002ba9b5a55a,29,54),(0x71c04a10f48c8b5bb532,31,45),(0x1042ab0274ff6e3276844,31,46),(0x36537e18bb955b36d8c4,31,53),(0x1e6826e87a7f4bc74dce,32,47),(0x92d64db5ffe69359ca4a,32,48),(0xc1807dba8cdce5bb83a6,32,49),(0x12edad5c3f0f60b69760c,32,51),(0x80c7ce86b39649646c26,32,57),(0xddee97f1141afd378d04,33,48),(0x2b17535641b1c9ab2e55a,33,57),(0x1c4a5bcfdb6231655e72,35,39),(0x3d13ac47e84b60ddc461,38,44),(0x17eba2231fa27eaec9c9,38,48),(0x30661e05114a38d7387,38,49),(0x3664974b8baf410f1efb,38,56),(0x3c0a0f46ba2e0272bb00,39,44),(0x30ce7d83bb52bb0dfec,39,46),(0x5a666a391a09d5790b,40,40),(0x29d2764c3db3774375b6,40,45),(0x2cdd96507370816cba1e,40,54),(0x1d18895da25eb01aa2a7,41,44),(0x58a234a0ebdec4cdc4f4,41,53),(0x1b1b4ecb99d787ffa14c,42,47),(0x14a8da6334012d9f9c48,43,49),(0x2af4b4129d2197da2e36c,45,45),(0x111c3602b7e25cf46edb,45,46),(0x758486f427e41f94ee40,46,47),(0x9b57d06c5a7fb9e4e1a7,48,55)]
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
theorem conclusion : AffineWireTree.Solves t1447 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1447

namespace W113Vega13.C00.N1448
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1448.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4c4bdbb1b352f9236,0x110101000210,[.raw 2 0x35ddff7 14 0x1380201360135012f022c02090a]⟩,⟨2,0x61308262f048e2234,0x110102000110,[.raw 2 0x35dffd7 10 0x138020136012f012c06]⟩,⟨2,0x92ffe88dd36d548c2,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x463c92166e443070e,0x110102001110,[.raw 2 0x35dff57 6 0x13102013602]⟩,⟨2,0x2320d491dea206dba,0x110101001210,[.raw 2 0x35ddf77 12 0x1310201360135012c020908]⟩,⟨2,0xba4ddd818b26518d6,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020535052f0220021d02190218020d0a0f]⟩,⟨2,0x666bb1302cfa90356,0x1000200111100,[.raw 2 0x1fff55f 25 0x12c020a3805351e340a2f052d01280a24061f0c1d04172315]⟩,⟨2,0x5f878ca4e6d652808,0x1000100211100,[.raw 2 0x1fdfd5f 21 0x12c0219396435192f0129042732231e1c1e197d11]⟩,⟨2,0x7f9c2af150471789c,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1340205390a30052f052c012814241e230821021d02191e15]⟩,⟨2,0x41209564b01f8dcb2,0x1001010110201,[.raw 2 0x1f775fd 12 0x1360135012c020908013102]⟩,⟨2,0xa6e62c3bff7ffa2c,0x1001010111201,[.raw 2 0x1f7757d 14 0x1360135012f022c02090a013802]⟩,⟨2,0xf571e00d5c5432b2,0x111012001011,[.raw 2 0x3577f75 10 0x12f0201380136012c06]⟩,⟨2,0x1b5d08d8061e69198,0x111211000011,[.raw 2 0x3575ff5 25 0xa3805351e340a2f052d01280a24061f0c1d04172315012c02]⟩,⟨2,0x201c041b31170b264,0x210010000111,[.raw 2 0x3df7fd5 8 0x135020137020c04]⟩,⟨2,0x7feb85b538bfcdb72,0x110100200110,[.raw 2 0x35dffd7 12 0x1380222040136012f012c06]⟩,⟨2,0xfa4287afe9fd56e30,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04013702]⟩,⟨2,0xd0f20a50156b7f186,0x110101210001,[.raw 2 0x35dddfd 32 0x643901af3801af354b3001af2c01290e2801c82328211e1d3c19029317013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1448.length) := [(0x2c7e189543b708ef0,3,38),(0x72552e427ffbcd958,3,40),(0x709cebe11cd552f108,12,13),(0x328b47714cd10bd8a,12,38),(0x10b845541db9a5a1c,13,13),(0x81dafde31114104,13,14),(0x16266f1ba4cf1ddb00,13,18),(0x19994a965120790c8,13,22),(0xe7fb9815ef7726fe0,13,53),(0x6373788ac99296be0,14,16),(0x33fc370e66128d8090,14,36),(0x18074b7934765a746,14,40),(0xcc961342fbd3a3466,14,56),(0x10fd2927ccaa02c5e4,15,53),(0x10622ea72171e8d34,16,44),(0xbd9fde34c036f1e02,16,46),(0x2552f1417d7d4b9e16,16,53),(0x4de981c3115c822fa,17,44),(0x3818eb4b71e1730d2c,17,48),(0x152f10d4fdeb628cc6,17,49),(0x11e07f316f32024f88,18,35),(0x2fb528e287359b08b4,18,44),(0xcb235db62da63058,18,55),(0x5af59e1fdf8cf0f94,20,24),(0x6d484634510de3db2,20,46),(0xb97adcfa414fb9b30,20,47),(0xa6e4aefdd9fd95ab4,20,53),(0x16a6885539eac488da,21,56),(0x79fa7c0fb3e846e0a,22,43),(0x1989d74aaac2405c9a,22,53),(0x1abd138d5f5660214,23,23),(0x43bf356c4fe8c5d44,23,25),(0x10578f5d821e9cb0e,23,57),(0x3d74c22f5c0da64c,24,24),(0x158cf2f7094ab75f68,24,51),(0x2df843250864755972,24,52),(0x610934dab28a5ebec,25,25),(0x29a17cac1cda30d44,25,29),(0x944f73170d188691e,25,52),(0xa7236ca23d65c9d2,25,57),(0x145ef460804ead1d4,26,29),(0x6e871ad4f33454756,26,44),(0x7ea24433a092ece2a,27,56),(0x29e5a93cb8017f58c,28,29),(0x6fb05dd8a946bcd00,29,32),(0x604aab7de44a172d4,29,35),(0x14a5a08ba1b4ad856,29,38),(0x168674cfd1a43469b0,29,46),(0x2026ddf4b767df33c8,29,47),(0xc268ad8f88c915e2c,29,52),(0x431d6dc0162ded52d4,29,53),(0x3e18fc8623128067ae,29,55),(0x14d3dbc42c24e7d0c8,29,57),(0x2cef3cc99d1433666,31,45),(0x1c60f1cc2d66ab8334,32,36),(0x13353f699a94d4aa9c,32,48),(0x1eb4a0193171819834,33,36),(0x115db4092bce01098e,33,53),(0x34f35017324970674,35,39),(0xacc1b53839666aabc,36,38),(0x3bc2dd332bc4f3649e,36,46),(0x3b4354f7e87e7c4dfe,36,50),(0x136b13571dde4c0ea2,36,57),(0x12bc60d02656dba77,38,49),(0x2d520f9f75b1fed89,39,46),(0x26c70c286a7ef63fe,39,47),(0x5d20927895fbdae25,40,45),(0x4dc86bf8ddb84b3c4,40,46),(0x1a62847c29c026dd5,40,47),(0x3f30daf80224cb110,40,53),(0x218a8aa32bb8cacca,40,54),(0x87079c6d7a51451aa,40,57),(0x1d6f2a2859e2cf0a,41,47),(0x12a89f1463c1fa97f,42,56),(0x1a1d88f95997e788d,45,46)]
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
theorem conclusion : AffineWireTree.Solves t1448 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1448

namespace W113Vega13.C00.N1451
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1451
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1451.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1e2343a06b352fe0418fa,0x110101001120,[.raw 2 0x35ddf5f 19 0x131020a3805350534052c041d041902100f0f]⟩,⟨2,0x45d5248348ae751f27ebe,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020535052f0220021d02190218020d0a0f]⟩,⟨2,0x18fa0513758a30a503fa4,0x100100111200,[.raw 2 0x37df57f 8 0x12b020139020604]⟩,⟨2,0x4e9954bdbcb933b0ccd6,0x1000200111100,[.raw 2 0x1fff55f 24 0x12c027d3a1935642f0329012801273c1d281b0a1901e113]⟩,⟨2,0x17a83a28df7fde76fd3fc,0x110101001210,[.raw 2 0x35ddf77 10 0x1310201390136012b06]⟩,⟨2,0x3ae95ba3c95dc7ddecc8,0x1001010110201,[.raw 2 0x1f775fd 10 0x1390136012b06013102]⟩,⟨2,0x2fc7d767feecc14a82828,0x110100200110,[.raw 2 0x35dffd7 25 0x5350a3405311430052c0a24041d0419020d0f130138020604]⟩,⟨2,0xaf15c4327e64e5f1b5ba,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013902]⟩,⟨2,0x206bf7c67380953fb20ea,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x5913d1f9661d5bf21233e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x14f401596f34f00309370,0x1001010110021,[.raw 2 0x1f775fd 19 0xa3805350534052c041d041902100f0f013102]⟩,⟨2,0x7f84977e9205989d1bd4,0x1001012110001,[.raw 2 0x1f775fd 6 0x13602013102]⟩,⟨2,0x1a6fecd61add0abef041e,0x210010000111,[.raw 2 0x3df7fd5 8 0x135020137020c04]⟩,⟨2,0xc85700612473b22b8576,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1390224022306013702]⟩,⟨2,0x279f8c07bd70a6968e512,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04013702]⟩,⟨2,0x6218f4c693efbb475522,0x102101111000,[.raw 2 0x37dd57f 6 0x13702013902]⟩,⟨2,0xb8083cab13add1fa454c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902013702]⟩,⟨2,0x1029b04f88f272abc4568,0x101101211000,[.raw 2 0x375dd7f 10 0x1370201390224022306]⟩,⟨2,0x2303d472da9355f4da062,0x111011200011,[.raw 2 0x3575ff5 26 0x64353230192f0128042732230a1d1e1c0a1b3c19019615012c02]⟩,⟨2,0x65c1b4cf9c56ff18def4,0x1000100110120,[.raw 2 0x1fdf5df 23 0x5350a3405310530142c0a24041d0419020d0f13012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1451.length) := [(0xb077d2c4b13ecf3cc012,6,39),(0x239721802c42d335ec114,13,14),(0x8f852cedf337303089e8,13,26),(0x805470f41efdd8fffdb8,13,33),(0x21e70c97efc8d02ecc088,13,44),(0x6d41ca128fa2ac34766d0,13,53),(0x2f05f3112d1b86edca86,14,39),(0x6b0a0c61496136fb69d42,14,49),(0xaf232ed48f47c85404712,15,44),(0x1828a0f6fd27f0142ae88,16,33),(0x2fa243a0fdade992d9958,16,35),(0xe4d9005ad74110bedca90,16,53),(0x1204f3f13ae4f9cbdee3c,17,18),(0x6fb328cebe0ea5644412e,17,44),(0x1dc91acf02e3a92ad9ce4,17,48),(0x12071ec6889cdf113ce6a,17,49),(0x8bfd624dfcbafbb1a2032,17,51),(0x23abb8096ec4c7f5bcc2e,19,49),(0x7f6e6f59fe4e70db6f838,20,46),(0x45cc77982d073417feeec,20,47),(0xc93eac6887fbce1aa5f1c,20,53),(0x251677ce06a847fa25258,21,25),(0x37e08f38ccfc3c96bb360,21,29),(0xe18aca5097bf0dae7b80,21,52),(0x7ed07ed71328bd46f69de,21,58),(0x2175f4fddcc1d8325de14,22,24),(0x1ef6ab0bc189545aa8d88,22,26),(0x5caec2a7a809386f62ba,22,46),(0x8d20cac38fd057a175a4,22,53),(0x355043c000762c4cdcbf4,22,57),(0x1419cd926a01b691f7a8,23,46),(0xb8e63551a74f6761a51dc,23,58),(0x3ec4d4c37d456fe484af0,24,25),(0x204f3c2b3aab640e0ff4,24,28),(0x74aa3f1afa2600223e89e,24,48),(0x1fc7266a88185e678552c,25,25),(0x991e2afb53bd94ccc2a4,25,27),(0x3e3ed517cd8bbdba28f60,25,46),(0x28daa87c88cfbabeb7a76,26,44),(0x362d1baa92d0d09905b7c,27,29),(0x3e1d111b2301143dbf034,27,46),(0x904e477c4f2ba6297a20a,27,58),(0x31f9c8fa7879736214f90,28,29),(0x3c8d48cf4f03b01e1b6cc,28,46),(0x17ecb19b226710440aaf8,29,29),(0x67dc22fdc836e8b797d28,29,32),(0x13d0ae1884a687809fadac,29,55),(0x3ac12041a2210e6bd80e6,30,46),(0xa2a80aaac988d9ffa10a,30,57),(0xccc766e0bad5f699e77a,31,57),(0x701185f1ba0e2fc1bfff6,33,47),(0x913eab8cfc5bb2de0fc16,33,48),(0x3f9d6dd95e0eb58b34c2a,33,53),(0x14261502c646a29bfb838,35,39),(0x22eb8e1b290c479aaa168,35,41),(0xa969a910f68317bb4d25,38,44),(0xc11867257cc359db0947,38,48),(0x45fee125ad791fea2e63,38,51),(0x1a65ff732d10e75b4638,38,52),(0x1a95617c2ae296306ce01,38,58),(0xd3a583da455cfae3def7,39,49),(0x26454b3da3dd26c395c0,40,45),(0x101eedda3f36d15d8c106,40,47),(0x109cc52791488c487c7c4,40,50),(0x2424d9a86614ff546f55,40,54),(0x7da3c0518cc5cd47266c,40,56),(0x549f579eb2b5d2fe0c5c,40,58),(0x2cc861227d19e2cec2a9,41,46),(0x8af594f322559d23a6f7,41,57),(0x6a049604c477187d24d1,42,47),(0x463b636fc27700c1607f,42,49),(0x6ac102391d6f0bf45f9a,42,57)]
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
theorem conclusion : AffineWireTree.Solves t1451 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1451

namespace W113Vega13.C00.N1452
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1452
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1452.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x613866486e5527dbe60,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020535052f0220021d02190218020d0a0f]⟩,⟨2,0x56a208255ffc9bb725a,0x110101001120,[.raw 2 0x35ddf5f 19 0x131020a3805350534052c041d041902100f0f]⟩,⟨2,0x4d65d3d6c1e656eddee,0x100100111200,[.raw 2 0x37df57f 8 0x12b020139020604]⟩,⟨2,0x334a98727347ec92f3d,0x1001010110201,[.raw 2 0x1f775fd 10 0x1390136012b06013102]⟩,⟨2,0x51c2072efe4dca3c39c,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13402013a01380130022402060a]⟩,⟨2,0x4c877af5fd4d262760e,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x394f71326209c8fd2d6,0x1000110101120,[.raw 2 0x1fd775f 8 0x133022404013a02]⟩,⟨2,0x368c5627297cc485d54,0x110101011201,[.raw 2 0x35ddd7d 12 0x13a012d012c020608013402]⟩,⟨2,0x6cd6314b02a32e6fc6e,0x210010000111,[.raw 2 0x3df7fd5 8 0x135020137020c04]⟩,⟨2,0x1188c62233b4403f0a2,0x110010000211,[.raw 2 0x35f7ff5 10 0x13502012c0209020606]⟩,⟨2,0x254911b2169aad1e443,0x1001012110001,[.raw 2 0x1f775fd 6 0x13602013102]⟩,⟨2,0x2f9fa7ffb6d39cdaeb0,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04013702]⟩,⟨2,0x2c0317b8cbb0d7f1f06,0x110100200110,[.raw 2 0x35dffd7 25 0x5350a3405311430052c0a24041d0419020d0f130138020604]⟩,⟨2,0x72a13fb3d555861a6e,0x110101200110,[.raw 2 0x35ddfd7 21 0x53405310a300a240220021d0419020e0a11013802]⟩,⟨2,0x2cda4eaed48663fedb8,0x111011200011,[.raw 2 0x3575ff5 26 0x64353230192f0128042732230a1d1e1c0a1b3c19019615012c02]⟩,⟨2,0x3daec6958e235a795fa,0x110101010021,[.raw 2 0x35dddfd 8 0x13a022404013302]⟩,⟨2,0x2313a7fe9e476c5c42a,0x111001020011,[.raw 2 0x357dff5 8 0x13a02012c020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1452.length) := [(0x38c333a357dc55b14f2,0,40),(0x1b3b729e98b7c321478,6,39),(0x60917bd6df8709b8704,13,14),(0xe09b75f7236c6671928,13,18),(0x1296db16189b8b3de8be,13,44),(0x179ea8e0c044af38611d,13,49),(0x22683fcaed4b1a53789c,13,53),(0x6fb2468d6a9d83fb2d0,13,58),(0x5169b30db290bda727,14,49),(0x6c50e8e769e5df3856,15,44),(0x26b9d156e3a5930a81e,15,53),(0x7d43af66879ca25e572,15,56),(0x991dea4005a31a2c91c,16,53),(0x7bcbb7e6e21e3d7dbda,16,57),(0x24e85f79482b68af31cb,17,44),(0x38f21b76c1e2c978a6b,17,47),(0x11565277b76743886376,17,48),(0x60dcf36425da915952a,17,51),(0x137b06c09ae7d7b9537,17,56),(0x21a8ce06968def39c0,18,38),(0x70a84dbc0e106b4e53c,18,47),(0xbdd86e552a4298c5279,18,49),(0x36b99b58f6293b885ce,18,58),(0x573ea50af60a4fa6db6,20,45),(0x6d8ee98663599a91a6e,20,47),(0x798afda051f6ed64568,20,53),(0x9ffcccb3d76f1643150,21,36),(0x6979f79d110ab2c621e,21,52),(0x63903628cab5630921e,22,48),(0x3bcc11378b6646d0560,22,53),(0x1f9c5045f3d45995d1c,23,23),(0x16aca290ccdc3150f0c,23,24),(0xe4dfc1d1e4135cf6fc,23,52),(0x16a342777149258fc16,24,48),(0x4b1e00146a9558a15a6,24,52),(0x307d9b1a5e3120d8be0,25,29),(0x5d4cb4708e01cbbe20,25,38),(0xc38d36743e3a649760c,25,52),(0x122a5bb9b9ce793ab92c,25,54),(0xfaef85ed7b8b8df60e8,25,57),(0x320862f008cbae96dec,26,44),(0x16a3e8c0093df96c06e4,27,36),(0x3e6f72e884f32c83e84,29,29),(0x4fe1dc10f385e676114,29,32),(0x9c6aac093da2ef0496,29,38),(0x10061e02b19138e69842,29,55),(0x34d6d9a9caf880681a,30,57),(0x5212ca8cd539bc5d5ca,31,45),(0x5fae97d8f223cf50974,31,46),(0x34041ca72c55b916ba70,32,36),(0x4d13953511ee9613837,33,49),(0x8db80bb714fb9fd1bf6,33,53),(0x163729750324767c86a,35,39),(0x1ec43866439cf628cfa,36,38),(0x43a9505f4e79362e7d,38,47),(0x22dbb80775a5bf3ff0a,38,48),(0x62495ebad1ec2f94d1,38,56),(0x162e4f9d1ba161c51e9,39,46),(0x39098a215187e7f1f0,39,47),(0x34fbb329aeb29972120,39,49),(0x1c9b637ba46b1a633e7,39,52),(0x1e48231c3e4721e82d2,39,57),(0x3a00010e3b55beef9,39,58),(0x50b5c8316c1e643388,40,45),(0xb3a7321b04f8d7f4ce,40,46),(0xf471f3f8527f6fc627,40,48),(0x2e349f954b9dbbf314c,40,49),(0x43b1cde083d6bdb2f19,40,54),(0x1967e7c1b51494fe721,40,57),(0x2e133a294c318a11c9,42,47),(0xe5cd68a6bfed810eaa,42,49),(0x18f818896abe2df11b0d,43,44),(0x66f989d54cff161d78c,45,45),(0x5af79ca81c6b9540ac4,45,46)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t1452 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1452

namespace W113Vega13.C00.N1453
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1453
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1453.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xc09417454ddc9d98c,0x210010000111,[.raw 2 0x3df7fd5 8 0x135020137020c04]⟩,⟨2,0x12180bd7a417c6b1f64,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020535052f0220021d02190218020d0a0f]⟩,⟨2,0x5d96602286eb88e56c,0x110101001120,[.raw 2 0x35ddf5f 19 0x131020a3805350534052c041d041902100f0f]⟩,⟨2,0x20cdd5df1e278d122c,0x1201101111000,[.raw 2 0x1f5d57f 8 0x137020c04013502]⟩,⟨2,0x698a06c1d35f1339c4,0x110101200110,[.raw 2 0x35ddfd7 21 0x53405310a300a240220021d0419020e0a11013802]⟩,⟨2,0x8d41394547dc8c03e0,0x110101211001,[.raw 2 0x35ddd7d 27 0x53905310a30052e01280a2414230621021d041914001e17013402]⟩,⟨2,0x50a0807d94a7a5bb64,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13402053905310a30052e01280a2414230621021d041914001e17]⟩,⟨2,0x456ecc750c303584c8,0x110100200110,[.raw 2 0x35dffd7 25 0x5350a3405311430052c0a24041d0419020d0f130138020604]⟩,⟨2,0xc7876cafef2a34f118,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04013702]⟩,⟨2,0x5f4fae02e200b8b6e4,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0xf91aaa2d7f5c89054,0x1001010110021,[.raw 2 0x1f775fd 19 0xa3805350534052c041d041902100f0f013102]⟩,⟨2,0x6436fe968b35d311c,0x111011200011,[.raw 2 0x3575ff5 26 0x6435193419323230192f012804270a1d281c3c19019615012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1453.length) := [(0xa016dba78dfab0aa0,9,39),(0x52f3ba167eae934dff8,12,14),(0x3fbcac389b228548c0,13,14),(0x85f4ee4afa3c447678,13,18),(0xd126487ceec007488,13,22),(0x7af7e0dabd76f80e0,13,26),(0x2dd75f7b976c7bca8,13,29),(0x2df530c4a00ad510c0,13,33),(0x92076d07afcda089a4,13,51),(0x1d008f04894cafe5908,13,53),(0x1a41341e719eb4ed18,14,16),(0x683eb554d3ff1d928,14,39),(0xd5a88a237c18103644,14,57),(0x12bda6f54045bf9de84,15,44),(0x1ff2448ea167eecdbe0,15,49),(0x102eb31bed5df09b78c,15,56),(0xa8c813d00997e04e8,16,47),(0x193b5072ebfdaccb6bc,16,49),(0x2735b5465c153a2cc00,16,53),(0x645e8fffe1ce8a79bc,17,44),(0x203c5cdef09030e4c98,17,48),(0x96fc1dcf3226c30414,17,57),(0x1c1c88bd5a24afc128,18,57),(0x53a49be723d28ee6dc,19,49),(0x4188f7aee38331ace0,20,24),(0x870c6b0ea8c5f20fdc,20,47),(0xb5930557adcf430120,20,53),(0x274b705634f36f200,21,52),(0x2600e131f83e76dc0,22,38),(0xc0c5ebb7f99e8df910,22,53),(0xb318a68c8c4b72c53c,22,57),(0x74fc1124b41614f764,24,48),(0x7c9b0f3f597752e7ac,24,51),(0x192447728ee597817ec,24,52),(0x1d0344869ceebe7f00,25,25),(0x192945fadcfd51f150,25,29),(0x1bc5a8857c53d246e54,25,52),(0x2e3c3e5a4cc04af2d0,26,29),(0x279b9fc6a5faac45f80,26,44),(0x56c0104bc5aa2b40fc,26,49),(0x36592591bdbe84a798,27,36),(0x1843f15b54f4285575c,28,48),(0x19149c5f5dabee84,28,57),(0x790420029ffbc38f30,29,29),(0xc4009e7ffe00797750,29,30),(0x8c95531dc2704506d0,29,32),(0x39b1449eec35a2fea0,29,33),(0x9604d0f42f691a234,29,38),(0xd5f047d72a180368e,29,40),(0xd62046edaef3efdabc,29,47),(0xdad92d2d4806766ef4,29,55),(0x566a1ae75256c313a4,29,57),(0x58e9c517d09f6567d0,31,46),(0x17fdbb4074a467034d0,32,36),(0x5da6e947b0ecb8bf6,33,40),(0x31da61da3ff029c73c,33,48),(0x9fd413c2280f6413ac,33,49),(0x1212ad829d01162400,33,57),(0x6d092b2a0233ba5d14,36,38),(0x89460126daca0439ad0,36,50),(0x9199de23c17dfaac334,36,54),(0x3b99cc1383e63950c,38,44),(0xe97867cecae901f66,38,51),(0x3331401f797b21f90e,39,46),(0xb8e9ec5f081e0a96e,39,47),(0x2688876f195ce979ae,39,49),(0xeba738087d96c60d8,39,52),(0xa6416b0db9852e9b0,39,54),(0x1865bcce06f2b7fe56,40,45),(0x1fc08948556c1c36b2,40,46),(0x1bb11046c31306d06b,40,47),(0x15ca4e9445e4e0ed35,40,50),(0x4201ca2d4f029cc1ba,40,54),(0xc65dd478c58e6aba6,40,56),(0x4cdf1e6da42ab5f0,41,49),(0x1a1f1adbdf15927aec,42,46),(0x110eaf697e5c31d9f0,42,49),(0xaedb741615e00642ca,43,44),(0x135943b93693e645226,45,45),(0x16190282e73f5194e04,45,46)]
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
theorem conclusion : AffineWireTree.Solves t1453 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1453

namespace W113Vega13.C00.N1457
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1457.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2e22b525c48f3ce08,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02053805320a2f052e052b041d0219040d0a071413]⟩,⟨2,0x30f18abde22b82634,0x1000210101100,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩,⟨2,0x123f5f5b0a4cf10a0,0x1000120110100,[.raw 2 0x1fdf5df 8 0x138022404012f02]⟩,⟨2,0x16550d77bb2208eac,0x1001010110201,[.raw 2 0x1f775fd 8 0x138020004013102]⟩,⟨2,0xf383ca217748b0e2,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0xf0dd60fd7875e55a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0xb2c8bbb79ebf4b14,0x1001010110200,[.raw 2 0x1f775ff 8 0x138020131020004]⟩,⟨2,0x17d8af13ec76b5dec,0x110101001210,[.raw 2 0x35ddf77 8 0x131020138020004]⟩,⟨2,0x1cfeb06df96a30670,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,0x634e8f1a9acaac4c,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013702]⟩,⟨2,0x17a351fac3b1ff1aa,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013502]⟩,⟨2,0x32a3563b2c1a0396,0x110010200111,[.raw 2 0x35f7fd5 8 0x132022204013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1457.length) := [(0x2e754d44397e024d6,3,40),(0x100e605285760dff4,13,18),(0x7037f7f0b2e4f37f0,13,35),(0x14238816f6e36b908,13,43),(0x1ac2094150046ae5c,13,44),(0xef9b0cd61988f08,14,14),(0x2c4ac23c07211fac,14,35),(0x2d4ab682b6ca18448,14,55),(0x467eab71f670d79d0,15,44),(0x35895b237bac8a47a,16,44),(0xcdf460a8af8c3bbc,16,45),(0x1063ba0a13d3dad76,16,47),(0x1730a5d81cf1b30be,16,50),(0x24dfde69e5e0acb62,16,56),(0x2dc73730da14adca,17,52),(0x478d3a0f55086670,18,18),(0x3f3d1dbe9928dbf8c,18,35),(0x410d2a6715e22d8f2,18,44),(0x1329f70a5ad858fc2,18,51),(0xe88ba4c5dd25fe7e,18,55),(0xc5a733401e693288,18,56),(0x9c9ee23379a01a200,20,35),(0x3bd5967aab79bd14,20,47),(0x344b30f46cf60f264,21,48),(0x1399aa7cc4ba01588,21,52),(0x1c5697adea8848ec,22,22),(0x276ba439f578a1f0c,22,45),(0x723d9cb33ea08a1e,22,55),(0x1b8a3ccb6c4095080,23,25),(0x1a778cd3e97ce9a40,23,48),(0x2b0f3ce9dbe3a76c8,23,52),(0x1885fe76b153217ec,23,54),(0x65be005cc433349ea,24,48),(0x9506240a14fa9a0c,25,25),(0x405c0174c2f26af8c,25,29),(0x2c87b9b9614848dd4,25,31),(0x6b1bd8fd44a0e32fa,25,46),(0x360d37dc2835f3db8,25,54),(0x13798787b54e745bc,26,26),(0x400309ad3f639a028,26,34),(0x832b03b40314f91dc,26,44),(0x148a04674c60531e,26,45),(0x13ce964838c6e4c18,26,51),(0x735973e303443ab4,26,55),(0x323e58285f78a711c,27,29),(0xdb5d7ea06e52281e,27,52),(0xcd1c635bb40e29a5c,27,54),(0x500147a520eba65a8,28,29),(0x6a04b9b330e2b974,29,29),(0x39f97c394fde9810,29,32),(0x9748f76806c45c0a2,29,43),(0xb6fd173fe93f84d3a,29,46),(0x26e651fb68d53082a,29,50),(0xb9a4056aa7dee80e,30,54),(0x398d22014ac3d8192,31,54),(0x1fd61085817a0e97a,32,44),(0x917f7248720ad5c62,32,54),(0xd03067e2aabe429dc,33,35),(0xa403a827c4a9e5c28,33,48),(0xbf12394df4b853100,34,46),(0x15a5170146856290dc,34,56),(0x1c489ae4efa425ad4,35,39),(0xe208e4035a88d8f4,35,40),(0xfc8e59d09aae093e,36,50),(0x452cd030797ec048,38,48),(0xa120c9f1715a6db,39,44),(0x56b7bf175e97bf5c,39,55),(0x78149bca8cb1e1fa,40,44),(0x20495e7a4aa48539,40,55),(0x2ce2165922e22dfe,40,56),(0x413129d7a7267be3,41,46),(0xb493e8b34f38209a,41,47),(0x1198600086628d00,42,47),(0x1488ccab040faa50f,43,55),(0x7bb1b2ef0b8e8b65f,45,45),(0x80e1853d58cf3c0e4,45,47),(0x1282dcd8a894af8741,46,54),(0x2cf13469f1969b0b6,47,55),(0x13b3f7bb87ea78667a,49,49),(0x287f27a87c028e9d6,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1457 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1457

namespace W113Vega13.C00.N1458
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1458
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1458.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x861f93fe17031f70ffa4,0x1000200111100,[.raw 2 0x1fff55f 23 0x12c02019636193419327d2f04290128461d281b01fa11]⟩,⟨2,0x90e241cc066717729ac8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0xbf07fed66c496abffdf2,0x1001010100120,[.raw 2 0x1f777df 19 0x134020f38052e052b022102190218040d0f0f]⟩,⟨2,0x32c26a7a6211f1e512e,0x1001010200110,[.raw 2 0x1f77fd7 31 0x134020a3805322330052e052c052b02280a230e210220021d10190a00371b]⟩,⟨2,0x792d5a259ef4ea449238,0x1000210101100,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩,⟨2,0x7fc3b2a4bc4021f0349c,0x111011200011,[.raw 2 0x3575ff5 28 0x193419320196307d2f0429012801c8230a1d281b3c1901fa15012c02]⟩,⟨2,0x1a277306e968706515f6,0x110011000211,[.raw 2 0x35f5ff5 10 0x1320201370135012b06]⟩,⟨2,0x8074a5e69ab50fa414ea,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013502]⟩,⟨2,0x4dd60ee1258fd3d882a4,0x110101011021,[.raw 2 0x35ddd7d 19 0xf38052e052b022102190218040d0f0f013402]⟩,⟨2,0xa3bcf1ece0ed41f83eea,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x659f8f54896c17dec5aa,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,0x3368a8bc58034721109c,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013002]⟩,⟨2,0x2ba7c3504933b940d612,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012b020604]⟩,⟨2,0x2c811c30053382527ae4,0x110101001021,[.raw 2 0x35ddf7d 19 0x138020f34052e052b022102190218040d0f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1458.length) := [(0x981cbbdd1870d409d484,13,14),(0x78ae175ac5a1f78b688,13,18),(0xf0c4204505d3ff92f2cc,13,43),(0x6e5ee0333aca5d5732b1e,13,44),(0xfb1394698941fa970040,13,45),(0x2e3db5de90d6f457030ee,13,47),(0x7517fa3f020b6afa9208,14,14),(0x344fa21b8d31f0b3f0f10,14,35),(0xa102478584eb52720e42,14,56),(0x45eb90e2feeede8ddd0a,15,43),(0x1524c04f3fd6250c7aa86,15,44),(0x6d0420ada304f8d01a1c,15,45),(0x80da6d7fc8dc6ac2f666,16,43),(0x51dbca6426d0a95210a0,16,55),(0xb6060a1c6684b43cf2a8,17,35),(0x2d4d8cc3ca14f4525eba,17,48),(0x6b0ea182d687724afb64,17,52),(0x1fd82c4f09ad1503d6a96,17,56),(0x368c900d99233e9cbf52,18,52),(0xd8290b1d5ca042550550,18,53),(0xa31b799271c8d2c973f4,20,47),(0x1eb0fd6d9f0750b563da8,21,52),(0x8d35c463718b1f4e0d70,21,54),(0x126327ad7af86a0bf9550,22,45),(0xd9fedc4267ceb52efb56,22,47),(0x534cb867635deb0fac3c,22,54),(0xdabfadcba9d6833ffe78,23,25),(0x211dac67d97a9f29b0b4,23,29),(0x13f9668dd092606b89c94,23,46),(0x3a77ce25aa919b2b8624,24,25),(0x239d086e8b12c1802ca8,24,34),(0x160b31a2647756e7d602e,24,43),(0x169ae1e9dd1ad634506a2,24,54),(0xf87c75100e72e74a8284,24,56),(0x822f34cdde399c13feb0,25,25),(0x185ae428c5c2b7358984,25,26),(0x7d1e21d733cc53cd2f34,25,29),(0xa4276fd97c488f52b6c4,25,55),(0x2d985aafc76ae2c91aa0,26,47),(0xdec7a7de0869c16d7cb0,26,51),(0x4979cde4d9b471f2a114,26,54),(0xb9880b1a68364e1439cc,26,56),(0x10a3b3b2201450e4e0748,27,29),(0x4981a593287c5ad604e,27,48),(0x960ef16b9bdc865f61f2,27,52),(0x29666d3ba277146590b5c,27,54),(0x462dab9952315fedaa0c,28,29),(0x79ef7e6c48bbce708514,29,29),(0x9b423fb23b1f80a14e4,29,30),(0x1c6be7895b1698e6eb21e,29,47),(0x126a9a27d0976febad0c8,30,46),(0x1346c38a1dc4a171356d2,30,55),(0x127a467e3250eb262cd4,31,45),(0x275c5d10225600a807ece,31,47),(0x1b783e8a4ce12a9516e1e,31,50),(0x74d18b0b119ad99f9a40,33,43),(0x19b62b3c633fa5130ae28,33,56),(0x11e7342b12abd2554460,35,38),(0x45a31c913e4182414a3a,35,42),(0x118a4e9f2386f42bc9b5,38,43),(0x6f48286bd7c8e3071c3,38,44),(0x10be6f7a6f61dc83a746,38,48),(0x20045c2a0aefb380fc25,38,56),(0x165a726a43a81aa5f737,39,53),(0x624ec4fe35b94cf348d,40,45),(0x12d20dc2dc78ecd59356,40,47),(0x11c5136126532f9107f,40,53),(0x23719243c2263ca19719,40,55),(0x1427b7008ff468fdc22,41,45),(0x1d0254e0aa3bb7c8feff,41,46),(0x4162c3ed9a653d8e146e,41,47),(0x1497036ec4008a1f796c,41,50),(0x2f770408946abb15dc0c,42,50),(0x166c378467849946b347,45,45),(0x1530130c9bada3233a1a5,45,46),(0x8a14172a0b203e553932,46,54),(0x11b648029bd3350a99154,48,53)]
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
theorem conclusion : AffineWireTree.Solves t1458 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1458

namespace W113Vega13.C00.N1459
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1459
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1459.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x42e3fb8461fc,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x15e8a4a69268,0x1000100211100,[.raw 2 0x1fdfd5f 25 0x12c027d347d320196307d2f042901280a1d281c3c1901fa13]⟩,⟨2,0xf934ddb4150,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13402053705310a30052e01280a2414230621021d041914001e17]⟩,⟨2,0x2aea4532180c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩,⟨2,0x238784ff6a4c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0x194c00616b08,0x110101211001,[.raw 2 0x35ddd7d 27 0x53705310a30052e01280a2414230621021d041914001e17013402]⟩,⟨2,0xcdf55e9f1f0,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x76978150c44,0x110101211000,[.raw 2 0x35ddd7f 10 0x137020a040134020004]⟩,⟨2,0x7f1d1f0e754,0x110010200111,[.raw 2 0x35f7fd5 8 0x132022204013502]⟩,⟨2,0xc6db804e310,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013502]⟩,⟨2,0x657d9b0fe04,0x1011010200110,[.raw 2 0x1d77fd7 10 0x134020a040137020004]⟩,⟨2,0xf67d2183188,0x1011010200111,[.raw 2 0x1d77fd5 21 0x534052d052c0a22021d02160415020d0f11013702]⟩,⟨2,0xabaffede378,0x100101211000,[.raw 2 0x37ddd7f 21 0x137020534052d052c0a22021d02160415020d0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1459.length) := [(0xc57723cb10a0,0,29),(0x15b7eec0948,0,40),(0x6a07ab20d3a8,0,53),(0x13cf033038930,3,26),(0xc5321257d58,13,13),(0xa6135eacfb58,13,35),(0x268e3a0dd6ff0,13,44),(0xed78eceae1f8,13,47),(0x8ff2087ca968,14,35),(0x3d30f8ff0eb8,16,44),(0x4ce8c9756f6c,16,47),(0x7db69e41a0,17,48),(0x18b0ddad844,17,54),(0x4eebd80c354c,17,55),(0x236978541820,19,46),(0x59ec73a08ca0,20,46),(0x63f6c10bc34c,22,44),(0x103a5767566e,22,46),(0x7091e0471d0,24,25),(0x14967209af840,24,36),(0x26227c595064,24,54),(0x73eeba61075c,24,55),(0x3061088ab230,25,25),(0x5af322b265a0,25,29),(0x31b360f2aa7c,25,45),(0x44b47ca24ff2,25,46),(0x942f3b0b0280,25,54),(0x6a2beeb3f1a8,26,34),(0x4e17621abe28,26,36),(0x388fe56af240,26,44),(0x16b2fe95d054,26,51),(0x68ac9e8a9e0,26,54),(0x4f39473869e8,27,47),(0x9bd725cd8,28,45),(0x3439dc78c450,28,48),(0x2c719c5b2858,29,29),(0xc2f0d4a2ef8,29,35),(0x3c23afdebaac,29,43),(0xd2a6f807fd06,29,46),(0x269b9e13427c,29,47),(0x1f0eb21a013c,29,48),(0xc97be127d2c0,29,50),(0x7586c5fc0fdc,29,52),(0x563f465c9410,29,55),(0x49ea76036cf4,31,46),(0x42b35665918,31,50),(0x240f5002e148,32,54),(0x24a596ff6e40,33,35),(0x607e6ceb2288,33,48),(0xe50acf0d128,33,55),(0xa430de56d8b8,34,43),(0x32ce73d33a5a,34,46),(0x23d0258a9ae4,35,40),(0x2d6fd89d9654c,35,44),(0x1a13fad9f2fec,36,43),(0x18e6c5b83a6d8,36,50),(0x34340f336c,38,45),(0xde198a1358,39,45),(0x19f7f8301b0,39,50),(0x65447d0867a,40,45),(0x112a0537119e,41,47),(0x1a3a7b18ce8,41,50),(0x26726ed3526,42,47),(0x4d885494ea10,43,54),(0x3619ba33338,44,44),(0x125c8a0aee522,44,55),(0x562f31c25c84,45,47),(0x59ef3dbdfd2c,45,52),(0x195d14153e95,46,46),(0x289869f65d18,46,48),(0x6a6b3eead58,46,52),(0x1ee8d9098cf4d,46,54),(0x48e192b73e84,49,55),(0x12d6d75c34fc2,50,50),(0x19a9fd2151874,50,54),(0xa5e7ca919012,51,51),(0x1689e5541a426,52,52),(0xbd164b6cde04,53,55),(0x679637b2e8c,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1459 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1459

namespace W113Vega13.C00.N1460
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1460
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1460.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xc3c1dfcc7c2a,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020136020704]⟩,⟨2,0x9614a222db22,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x2f4352d2824c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013202]⟩,⟨2,0xa428606136a0,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x475e92db9b02,0x1001010200110,[.raw 2 0x1f77fd7 14 0x1340201360135012d022402230a]⟩,⟨2,0x6df1960ad5a,0x1001010100210,[.raw 2 0x1f777f7 12 0x134020136012d012c020608]⟩,⟨2,0x293c3cc18272,0x1001010100120,[.raw 2 0x1f777df 12 0x134020136012f012c022408]⟩,⟨2,0x420d3501b8ca,0x110101011021,[.raw 2 0x35ddd7d 12 0x136012f012c022408013402]⟩,⟨2,0x308f44c5fb76,0x110101011201,[.raw 2 0x35ddd7d 12 0x136012d012c020608013402]⟩,⟨2,0x814aaa56d012,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013502]⟩,⟨2,0x18366b3fe46e,0x110210000111,[.raw 2 0x35f7fd5 12 0x1360134012d022408013502]⟩,⟨2,0x6e6f05c9c1e,0x1000210100110,[.raw 2 0x1ff77d7 12 0x13402240401360135012d06]⟩,⟨2,0x172f65ee5d18,0x110101010021,[.raw 2 0x35dddfd 8 0x136022404013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1460.length) := [(0x1181f00a73b2,0,38),(0x1c98f648842e,0,40),(0x2c3e328fbe7f4,3,16),(0x444c941be4030,7,45),(0x194f940515cf0,12,13),(0x14c277b2ee484,12,14),(0xd28dfbb59774,12,35),(0xdcf6fd88bb62,12,49),(0x2769239b63c8,13,18),(0x526047ee63964,13,44),(0xfbc5dcf6f132,13,47),(0x242a71b2a1a,13,51),(0x4aa56a300d9a,13,54),(0x30d0c3bc20e3c,14,35),(0x199f64b13b794,14,48),(0x15aa6cd8c7c5e,14,49),(0x38e82c745980,15,47),(0x10844385945b8,16,47),(0x58ce6d087ac0,16,54),(0x18a1b6411e5d0,18,35),(0x274506b197e4,18,43),(0x89cbdfb61158,18,49),(0x274506b197e4,22,43),(0x6286d9047974,22,48),(0x2231bd163e3c,23,25),(0x35ef23fec114,24,29),(0x3299b771072ac,24,36),(0x68417b224186,24,45),(0x1ec160cb58c6c,24,47),(0x14f69f08c7904,24,48),(0xda60a83034a8,25,25),(0x973608fc6cc,25,36),(0x757e04bcd3a4,25,49),(0x1250f995cb81c,25,53),(0xbf29322bd70a,26,47),(0x46e9fab64cd24,27,36),(0x26ef3e51b94,29,29),(0x42345c3536c,29,40),(0x2334bacaef42a,29,43),(0x3361348846ae,29,46),(0x1afc71d1152f2,29,47),(0x16ec34298984,33,36),(0xc6eb4717bdfe,33,47),(0xa4d76c2aa02ae,35,44),(0x9b91addec7e66,35,45),(0x3cc2820d6a3f4,35,48),(0x1a22d706e6e0,35,51),(0xa3d09dd92c894,36,43),(0x106359bc276d78,36,46),(0x7bf097e14fc50,36,50),(0x358a711bf912c,36,54),(0x113cb5e8e9c,38,45),(0x16b53b203822,38,48),(0x33364266e34,40,47),(0x222abff4668,40,48),(0xecb83a27cba,40,54),(0x16353f63865a,41,47),(0x63819d0c959a0,43,44),(0x178abba25aece,43,51),(0x19e7bf96a305a,43,53),(0x98afeee6f1c34,44,44),(0x24c627c31f74a,44,45),(0x243d14337ae88,44,47),(0x19de5c6564a14,44,50),(0x2e2bd2be5f3b2,44,51),(0x12685b233f32e,45,46),(0x29e441cf54b09,45,50),(0x1dad84ae1aa88,46,47),(0x395828ae4d19e,46,52),(0x3bb52ca29532a,46,53),(0x2865d8a859ecf,48,48),(0x1cde6ac3c007a,48,52),(0x39b2bc75bf383,48,53),(0x41600c6c45960,48,54),(0x74665ebda545,49,49),(0xb0d3aba45cb0,49,50),(0x428832ad128ae,50,52),(0x5b0030de88a2b,52,52),(0x1b008f29f9587,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1460 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1460

namespace W113Vega13.C00.N1464
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1464
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1464.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x66a50125fa,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201350207020106]⟩,⟨2,0x73b1a84474,0x1001200111000,[.raw 2 0x1f7f57f 19 0x1320205330a240a22041f021b0219020e0f0f]⟩,⟨2,0x1c1f701b04,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x7d033ba28,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x13202053305300a230a22041f0419020e0a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1464.length) := [(0x252392a396e,3,44),(0x145ac2be31c,12,26),(0x8380420bb8,13,47),(0x7685c140e8,13,50),(0xce3220028c,13,52),(0x18c3bdb884,14,22),(0x13c3951e68,14,26),(0x2d4b41f40c4,14,35),(0x8d1b45dafa,14,44),(0x18dc358cd0,16,26),(0x6e09e50bd8,16,35),(0x1dda63c9bc,16,47),(0x5b06629dee,16,52),(0x1065ff12f78,18,35),(0x8bf70ce26,18,52),(0x37b1e1aac,20,25),(0xf8f74fd8a,21,49),(0x18f7708f38,22,26),(0x55506ab468,22,35),(0x60a577aaa,22,47),(0x866f6f04aa,22,52),(0x1ea7970fa2,23,43),(0x21e7010228,24,25),(0x143f5ffa7a,24,44),(0x8e8c58fd3e,24,48),(0x37910b90be,24,50),(0x4488c94c0c,25,25),(0xfbf4b3bd0,25,27),(0x3c7a284634,25,29),(0x27aad78740,25,30),(0xa281620a04,25,31),(0x30bbab8074,25,34),(0x39315d81d4,25,36),(0x5996ad2d8a,25,43),(0x150d91046d8,25,46),(0x74d66bffc6,25,50),(0x1787a017d4c,26,35),(0x2347302e8c,26,44),(0x147f1b5a81c,26,50),(0x2e873c27dc,27,43),(0x4bdc1ed322,27,46),(0xbf97c67a8,27,48),(0x296f03eab0,29,34),(0x5d3d96acb8,29,43),(0x14b781f558,29,45),(0x43f1e220d6,29,46),(0xd65c7b2e0,29,48),(0xf00b853c6,29,50),(0x488614b760,30,43),(0x1293f27722,30,46),(0x4508d2c698,31,31),(0x9ec6cf1e70,31,43),(0x3d47d53250,31,45),(0x9c6e5fb774,31,46),(0x1900de3f6e,33,47),(0x28d7ede518,33,52),(0x29c9fd68420,34,34),(0xa31504c42e,34,46),(0x1d56554b2,35,39),(0xc41910a10,35,40),(0x17290f26ff8,35,44),(0x325db54f836,35,52),(0x1f425e49b46,36,43),(0x22687809d8c,36,46),(0x5d8c2c2dfd0,36,47),(0x2dd715ed6,39,46),(0x1ce755c379,39,50),(0x2873f4a5b,40,52),(0x466cd9320,41,43),(0xfba690e6,42,46),(0x75905a8ede,43,45),(0x35d81fd00ac,44,44),(0x71209b90c4,44,49),(0xf3144c4cb9,44,52),(0x267ea2186e,44,53),(0xa9dcb55217,45,46),(0x26e6a479d9,45,51),(0x3fea92bf1f,45,53),(0x1ad6d9d1991,46,48),(0x1816296d87e,48,49),(0x33cac4e55c,49,49),(0x73b557a47b,49,53),(0x5513c84642,50,51),(0x3abb587d3b8,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1464 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1464

namespace W113Vega13.C00.N1465
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1465
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1465.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 3 → CachedRows.Data := ![⟨2,0x6baf88380804d9788,0x1001200111000,[.raw 2 0x1f7f57f 19 0x1320205330a240a22041f021b0219020e0f0f]⟩,⟨2,0x7aa38b1eb42c69288,0x1000100211100,[.raw 2 0x1fdfd5f 15 0x12c020f30052f021b0619020d0a0b]⟩,⟨2,0x35d7c41c04026cbc4,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1465.length) := [(0x9e4db406edfd1ca38,0,44),(0x9139a03b6d16e1990,3,44),(0x4f8dbfc92fa68ed78,13,35),(0x189ba850a7cc8aa4a,13,50),(0x196ba25739b53386c4,14,35),(0x172ff7bf9392813534,14,50),(0xd2859d08dcc58195c,15,47),(0x200f0d334c5db7174,17,35),(0xa62aebd646e88137c,18,35),(0x86371a6c6640feac,20,43),(0x4238079800d1a57bc,22,35),(0x139b59a0aae8d7398,23,35),(0x1de805cd584f1f600,24,25),(0x3ba49317a523812b0,24,48),(0x457b2fa2fea04bc58,24,50),(0x51eb1302423ff24c0,25,25),(0x5b75480c66f09eea0,25,26),(0x7516ccfa5123e7df0,25,29),(0x3bf6af542bbbd56a8,25,31),(0x197db9f9a017a0f44,25,43),(0x8630905efd00afb4c,25,45),(0x177abc0079f9a3234,25,46),(0x759ce72a9b6853da4,25,47),(0xce74fbe0c25e17084,25,50),(0x6cfb5c14a54b4dd2c,25,52),(0x66d39c12ef7857674,25,53),(0xf0f6c0fc1c857a3f4,26,35),(0xd460c30a8415be2c,26,44),(0x506042424308c139c,26,45),(0xc396efb27093c668c,26,48),(0x12d0ef4ff0a6a5a3c0,26,50),(0x2e7570c84523c3a56,26,52),(0x4d41ae2e0ea382024,26,53),(0x1c845ff197a668904,27,46),(0x9888692c6290970dc,29,43),(0x16b99ed886e3a8d98,29,45),(0x399ae521da1c96e7a,29,46),(0x2815f92a3eeca1d10,29,48),(0x1a0c77e9ee58cb2cc,29,53),(0x1a8bc5cf5dc65b618,31,31),(0xe5b3e9ae808372fc,31,43),(0x430fd75821d2307ca,31,46),(0xfda1e1e9d973ef48,32,47),(0xf76f7a83aa0b0af44,33,47),(0xa7829cbda51851e4,33,49),(0x23ad515386ed55490e,34,52),(0x16cd40de56bf412ee,35,39),(0x596aae37e243d8d4,35,40),(0x459c35633e2c13f260,35,44),(0x10fb4f1b84fb0a5f0e,35,50),(0x113ff52a5a916f593a,35,52),(0x394b35aa34e0adbffa,36,43),(0x33b44418a92cd4d9a0,36,46),(0x2b642a0b9f79cafcf0,36,47),(0x662bdf726131df0d,39,43),(0x5948624087e276aa,41,43),(0xc1293ad7ad12f607,41,46),(0x9c5042297e7669f7,42,43),(0x7fc4b5f64e1f5375,42,46),(0xb62f74c672b0640c,42,47),(0xc3c20e51b0802ad48,43,45),(0x418001988286cb4e9,43,53),(0x1299e0a54be233f918,44,44),(0xc6ade5ef1f115b8d6,44,52),(0x331a38e6fd0603d7,45,46),(0x37679d650f07e3bfe,45,47),(0x8374f0cd93265312c,45,49),(0x289d323c4272f7c22,45,50),(0x2e1f17834d14acaf0,46,47),(0xa92c158cb11d39413,46,48),(0x1f33fee095a4cb7cf,46,53),(0x6325f392db4ac193c,47,51),(0x25ceb4884b15c12c8,48,51),(0x1633e9b6628f45c960,50,50),(0xb75a54ec35485608d,50,51),(0x279790d0301711feb5,50,52),(0xd3f2a47fd40666010,52,52),(0x52367a92c2b511914,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x220cd4f84c0b1948,![2,-1,1,-1,1,-1,-1,4,0,-4,0,1,-1]),(0x272d33d76e83d7f40,![0,1,1,0,0,0,2,2,0,-4,-1,0,0]),(0xdb74808f57598c80,![1,1,1,-1,-1,0,4,0,2,-2,-2,-1,-1]),(0x2f02d5f5f49178130,![0,0,0,2,2,-2,-1,-1,-3,-1,1,1,4]),(0x95a1990fcc631d0,![16,5,24,-13,-3,-8,12,23,-3,-40,2,-1,-6]),(0x3c6cbabe2b82918,![1,-40,-1,18,7,-16,-22,-4,29,-15,21,31,-30])]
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
theorem conclusion : AffineWireTree.Solves t1465 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1465

namespace W113Vega13.C00.N1466
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1466
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1466.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xacf3a,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201340133012f06]⟩,⟨2,89440,0x1002100111000,[.raw 2 0x1fdf57f 10 0x1320201340133012f06]⟩,⟨2,59450,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,49239,0x110101011200,[.raw 2 0x35ddd7f 8 0x133020304013402]⟩,⟨2,3954,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013002]⟩,⟨2,18880,0x112011000111,[.raw 2 0x35f5fd5 10 0x1340133012f06013202]⟩,⟨2,38504,0x110211000111,[.raw 2 0x35f5fd5 27 0x5340a330530052d0a24061f021d021b06190210020e1917013202]⟩,⟨2,32123,0x1001010101211,[.raw 2 0x1f77775 8 0x134020304013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1466.length) := [(9716,0,0),(19331,0,1),(19203,0,2),(19254,0,3),(19564,0,4),(19434,0,5),(19530,0,6),(47309,0,7),(19670,0,8),(19345,0,9),(19474,0,10),(19282,0,11),(19150,0,12),(0xb847d,0,36),(9745,1,1),(19414,1,2),(19511,1,3),(19375,1,4),(19347,1,5),(19243,1,6),(19382,1,7),(19214,1,8),(19337,1,9),(19421,1,10),(19553,1,11),(19697,1,12),(0x9e8ea,1,44),(0xcfa64,1,45),(10470,2,2),(20074,2,3),(18220,2,4),(19596,2,5),(19095,2,6),(19432,2,7),(18580,2,8),(20285,2,9),(18679,2,10),(19229,2,11),(19914,2,12),(9924,3,3),(18929,3,4),(19379,3,5),(19022,3,6),(19381,3,7),(18760,3,8),(19600,3,9),(19191,3,10),(19603,3,11),(20027,3,12),(0x5212a8,3,35),(0x7503c2,3,44),(10184,4,4),(19240,4,5),(19572,4,6),(19333,4,7),(19996,4,8),(18646,4,9),(19977,4,10),(19555,4,11),(19066,4,12),(9731,5,5),(19482,5,6),(19439,5,7),(19409,5,8),(19617,5,9),(19255,5,10),(19255,5,11),(19276,5,12),(9922,6,6),(19469,6,7),(19963,6,8),(19468,6,9),(19422,6,10),(19078,6,11),(18714,6,12),(9709,7,7),(19457,7,8),(19492,7,9),(19343,7,10),(19351,7,11),(19343,7,12),(10127,8,8),(19210,8,9),(19647,8,10),(19085,8,11),(18439,8,12),(10051,9,9),(18912,9,10),(19072,9,11),(19295,9,12),(0xbf42a,9,48),(0xafe15,9,49),(9876,10,10),(19590,10,11),(19345,10,12),(9896,11,11),(19965,11,12),(10311,12,12),(0xd1af6,12,47),(0x19a89a,13,35),(0x200f2a,13,44),(0x2a1e6,13,50),(0x19ab7,16,44),(0xe02da,16,47),(0x42abc,18,35),(85175,18,47),(70366,19,25),(0x21928,20,25),(0x19e79,20,47),(55033,23,43),(77266,24,43),(6513,24,45),(95139,24,46),(25585,24,48),(0x200eb,24,52),(920,25,25),(0x453f0,25,26),(0x46c03,25,27),(64238,25,29),(0x24b73a,25,36),(25492,25,49),(0xd1781,25,50),(0x526b8,25,52),(0x20b45,26,45),(0x44695,26,50),(0x22e8f,27,43),(0x24858,27,48),(0xbdf75,28,47),(67145,28,50),(66534,29,36),(74417,29,43),(0x6f852,29,47),(62390,29,50),(0x22948,31,43),(81863,31,46),(0x3a4de,31,47),(0x62d8a,31,52),(28259,33,36),(88,33,50),(0x4ab930,35,35),(0x5a5e17,35,44),(0x1b35c,35,49),(0x3a153f,35,51),(0x738806,36,43),(0x743eba,36,46),(0x2df3a7,36,47),(0x42e6ac,36,51),(0xab4d9,37,47),(20522,39,46),(57885,43,43),(0x28580,43,44),(0x3551c,43,45),(0x1ce22,43,46),(0x99bab,43,49),(0x3e9d70,43,50),(82796,43,51),(82889,45,45),(0xa04fb,45,46),(0x22f1c,46,48),(0x82307,46,49),(0x3a69c8,46,50),(0x12793d,47,48),(0x18982,47,49),(0x2f364c,48,51),(0x5980bb,48,52),(0x413a2,49,49),(0xbc805,49,51),(0xcd1e6,49,52),(0x1720e1,50,51),(0x50f31,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(759,![5,-12,21,-10,-20,12,23,5,20,31,-18,-30,-40]),(1163,![1,-4,0,1,0,0,4,-1,-1,-1,0,1,2]),(363,![8,-4,-40,-22,30,-3,15,0,29,-18,16,-3,-25])]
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
theorem conclusion : AffineWireTree.Solves t1466 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1466

namespace W113Vega13.C00.N1468
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1468
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1468.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2b2ae5ade1bc,0x1000200111100,[.raw 2 0x1fff55f 25 0x12c020a3405330532052f0a2d0525041d021b04190a071415]⟩,⟨2,0xc1090bfcbac,0x110101000120,[.raw 2 0x35ddfdf 21 0x134020a330532052e052b021f021a0219040d0f11]⟩,⟨2,0x760f7f71cb0,0x110201000111,[.raw 2 0x35fdfd5 10 0x1340200040132020704]⟩,⟨2,0xc1090bfcbac,0x1001210111000,[.raw 2 0x1f7757f 10 0x1320207040134020004]⟩,⟨2,0x139377af9bcc,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x2d6ead92744,0x1001010111021,[.raw 2 0x1f7757d 21 0xa330532052e052b021f021a0219040d0f11013402]⟩,⟨2,0x8fd2ee57726,0x110211000111,[.raw 2 0x35f5fd5 21 0x3734372d012a0a210a1f0a1b20190a0f6911013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1468.length) := [(0x1408b338599a4,2,45),(0x22aa97900fcae,2,51),(0x4844a3dee6eec,2,52),(0x760f2c6adc34,3,13),(0xc71a52709bce,3,44),(0x436e7fea1b8c,6,25),(0x43fe4791a62,6,40),(0x1a1aa9d97713e,6,51),(0x1d5d109f45054,7,35),(0x216610263828,9,25),(0x1d63ebdb8d66,10,46),(0x2b788bf9bf70,13,14),(0x2fba63285990,13,35),(0xd990d38804ee,13,44),(0x3bc527ef772,13,46),(0x44d56e716e8,14,14),(0x16804f3b468,14,18),(0xc0e1c3fe160,14,29),(0xadbc2f031620,14,35),(0x1963740cf94a,14,43),(0x3aef2a0de90,14,44),(0x41fffc35f212,14,45),(0x2d5e4b35bd7c,14,48),(0xa487b60e4fec,14,50),(0x2f7eb018cd5c,15,47),(0xbb12c65935a,16,47),(0x6289663f3f2,21,43),(0x2a9ba8c23d0,22,47),(0x1ee578f3872c,24,24),(0x1f07c32850e8,24,35),(0xc641c3bb618,24,45),(0x1271c0db51ac,24,48),(0x2a2134e127e,24,51),(0x8c088d2954c,25,25),(0x117ac3815e94,25,27),(0x135bf2c55214,25,29),(0x10ba34cb7cc2,25,43),(0x13fee5a211e,25,46),(0x25459ad6533a,25,47),(0x7100648e6e,25,52),(0x931b0a53e5f4,26,35),(0x24054a313fd0,26,45),(0xb8d63b4b9ea,26,47),(0x901b516cde0,29,32),(0x56803b9bb6aa,29,43),(0x50ac783235a0,29,46),(0x4b31956ddb4,31,44),(0x2a777e6f6286,31,45),(0x27d675914330,31,52),(0x19764caa28a,32,40),(0x43c4ac26534,32,45),(0x173274931418,32,50),(0x2245615c605c,32,52),(0x4e76859070,33,40),(0x43a0578fc5e2,33,47),(0x500b296d734,33,51),(0xa7138bb6864,33,52),(0x10514a9064f00,35,35),(0x33f0f029d187e,35,44),(0xa27ac56cfd76,35,45),(0xf631f59952e6,35,49),(0x6767720d6812,37,46),(0x7c93a89fb06,40,43),(0x34deb3fcab9,40,46),(0x42eee65dd46,41,47),(0x2b1eaf07d04d,43,45),(0x5d0360bdd4b6,43,48),(0x65f925b7e02e,43,50),(0x810d21c0ac01,43,51),(0x8e6d40139a70,43,52),(0x2ad4fd8a5e588,44,44),(0x45dc3422c85,44,45),(0x2a4dc9afe3bc,44,49),(0x4b0f8847c227,45,46),(0xcc4a4492963,45,52),(0x9501a419f65,46,47),(0x241e9d4b4346,46,50),(0x7f6cea086c32,46,51),(0x43ef6b75ae15,46,52),(0x7da81682bff4,47,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2ce08306ca8,![3,-1,0,1,-1,0,4,-1,1,-1,-1,-2,0]),(0x6320e1ddb0c,![4,3,-1,-2,2,0,-2,-1,0,-3,-1,-1,-2])]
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
theorem conclusion : AffineWireTree.Solves t1468 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1468

namespace W113Vega13.C00.N1470
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1470
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1470.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x35b9770,0x1000200111100,[.raw 2 0x1fff55f 17 0x12c020535052d021e041d0219020e0a0d]⟩,⟨2,0x6ffb4,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x1e13920,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x15ee638,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x6ffb4,0x1001210101000,[.raw 2 0x1f7777f 19 0x13502052e052b0a240221021d0219040e0a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1470.length) := [(0x647e7c0,0,24),(0xba72000,2,25),(0xcdcf5a8,2,53),(0x6d32a60,6,24),(0x74a5b8,6,25),(0x3a52dc,6,52),(0x2bc79c70,7,49),(0x8d652d8,9,14),(0x6d00dd0,9,25),(0x740950,13,13),(0x954f0,13,32),(0xe2056f8,13,35),(0x9f7fff4,13,44),(0xf3b358,13,46),(0x38be11c,13,49),(0x64413c0,13,50),(0x17d4b30,14,14),(0xca6c8,14,17),(81184,14,28),(0x444a8,14,29),(0x1a98c00,14,43),(0x534d668,14,44),(0x9265a1c,14,45),(0xd5799c,14,46),(0x4eaec38,14,48),(0x4d3c850,14,50),(0xba2a7a,19,47),(0x124d1f0,24,29),(0x278af30,24,35),(0xefc946,24,47),(0x86677ec,24,48),(0x3a3a34c,24,51),(0x3c12aac,24,53),(0x38c3d0,25,25),(0x2f6c988,25,27),(0x2060688,25,52),(0x4a92140,25,53),(0x5d5160,26,35),(0xf3eea0,29,33),(0x6cf87a2,29,43),(0x6cf87a2,29,46),(0xafd714,29,47),(0x8bfa10,31,35),(0xdf9c06,31,43),(0xdf9c06,31,46),(0xbeeec,32,48),(0xbaa2c,32,49),(0x3a0e1c,32,53),(0x7a3848,33,50),(0x3c88bd0,33,52),(0x237a7c68,35,35),(0x2bdd7ec8,35,44),(0x2dcf3e9c,35,49),(0x4a398,40,43),(0x4a398,40,46),(0x185ebc,41,43),(0x60f0da,41,47),(0x250d46,42,43),(0x3d6c02,42,46),(0x22e279,42,47),(0x653bbc2,43,45),(0x8d9eb00,43,48),(0x10356f5f,43,53),(0x28414b46,44,44),(0x147303ac,44,49),(0x5b09492,44,52),(0x653bbc2,45,46),(0x8bcdaf6,45,47),(0x143ff8e,45,49),(0x1d16a31,46,47),(0x8d9eb00,46,48),(0x10356f5f,46,53),(0x146cecb,47,48),(0x533d713,47,50),(0x120563bc,49,49),(0x577c4a,50,52),(0x715622c,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1470 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1470

namespace W113Vega13.C00.N1471
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1471
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1471.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x4ac0f1eb0f7c,0x1000100211100,[.raw 2 0x1fdfd5f 15 0x12c020f30052f021b0619020d0a0b]⟩,⟨2,0xecb159a5e0c,0x110101002110,[.raw 2 0x35ddfd7 6 0x13102013402]⟩,⟨2,0x8de899dafac,0x1001200111000,[.raw 2 0x1f7f57f 19 0x132020535052d1424021e041b0219020e140f]⟩,⟨2,0x1f463119f034,0x1001010112001,[.raw 2 0x1f775fd 6 0x13402013102]⟩,⟨2,0x283af18bf7d0,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0xd55ce22a1c0,0x110211000111,[.raw 2 0x35f5fd5 19 0x535052d1424021e041b0219020e140f013202]⟩,⟨2,0xa412e5d468,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1471.length) := [(0xb08a1c46ff8,3,13),(0x329b592b20d8,6,25),(0x2b19ff9418a0,7,27),(0x2b77f8bf551d0,7,49),(0x178036d8cd130,12,35),(0x21f54b53a770,13,14),(0x9facf844bb0,13,32),(0x13bc507e1254,13,44),(0x2efe8f2b99d8,13,45),(0x211bc17884c8,13,48),(0x27d9b031a9c8,13,49),(0x297a9e6e4258,13,50),(0x56c20b05309c,13,53),(0x1a646321ae60,14,14),(0x3920ce7d2850,14,35),(0x715dd246b580,14,48),(0x31c62233bfd4,14,50),(0x69519c10714,14,51),(0x30830346eaf4,14,52),(0x59d0cc3230b0,16,35),(0x11219ee28184,16,49),(0x212c3ae5cab8,18,47),(0x28e3f327380,21,24),(0xdb885d3f248,22,35),(0xefff1bc3e3c,22,45),(0x21a4dfd1a31c,22,47),(0x4cb3fdf8ff8,24,27),(0x1744c3c4c74,24,42),(0xa0cc7348f4f0,24,48),(0x27498c343058,24,50),(0x9aec58e12dac,24,51),(0x237b7621b800,25,25),(0x3f6f41176768,25,27),(0x889d0fcd600,25,31),(0x49be2d20f0a,25,46),(0x221ad264348,26,45),(0x19089c9bb928,27,27),(0x2a9a98160f78,27,45),(0x1cead0278c7e,27,46),(0x1ea163aadbec,27,48),(0x2c64c9e5750,29,32),(0x359e23d0fc18,29,43),(0x192bf89547fe,29,46),(0x4c93f755690,29,47),(0xa17702c9f70,29,48),(0x4cc4adbff4f0,29,50),(0xce8b5eeddd8,30,46),(0x58001402820,30,49),(0x88e7565853c4,35,44),(0x2683e6bab004,35,45),(0x399ab4c93adc,35,48),(0x234c6aa6fcd20,35,49),(0xdd05156bd760,35,50),(0x39a62bff0f18,35,51),(0xa0abcaacb860,36,43),(0xa5623be32c48,36,46),(0x2f5452cb2723,37,46),(0xb3fb48a82c6,38,50),(0x43e5458ce98,40,43),(0x259ad31f5fd,40,46),(0x149febda2b0,40,47),(0x36fb6d4993f,41,46),(0x108c55306870,41,47),(0x4bcdeacd104,42,43),(0x316c6e1e1976,43,48),(0x12a7f47512b0,43,49),(0xa86cf1729da2,44,47),(0xb0ee335709e,44,53),(0x46282984609c,45,45),(0x177248d4a379,45,46),(0x7e6e68937218,45,47),(0x26728676d724,45,53),(0x2860b6dc08d6,47,51),(0x6a494e23579c,48,48),(0xac47c4587858,48,53),(0x15e5cc0111a4e,49,49),(0x33d8f703ed9c,49,53),(0xf7a6cffb4d2,50,50),(0x7ee9e27baac0,50,52),(0xe1f7542030fe,50,53),(0xe5f2c026ceee,51,53),(0x62bef9e1af1c,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1471 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1471

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve1471 : AffineWireTree.Solves t1471 goal := N1471.conclusion
theorem solve1470 : AffineWireTree.Solves t1470 goal := N1470.conclusion
theorem solve1469 : AffineWireTree.Solves t1469 goal := AffineWireTree.combine t1469 l1469 goal solve1470 solve1471
theorem solve1468 : AffineWireTree.Solves t1468 goal := N1468.conclusion
theorem solve1467 : AffineWireTree.Solves t1467 goal := AffineWireTree.combine t1467 l1467 goal solve1468 solve1469
theorem solve1466 : AffineWireTree.Solves t1466 goal := N1466.conclusion
theorem solve1465 : AffineWireTree.Solves t1465 goal := N1465.conclusion
theorem solve1464 : AffineWireTree.Solves t1464 goal := N1464.conclusion
theorem solve1463 : AffineWireTree.Solves t1463 goal := AffineWireTree.combine t1463 l1463 goal solve1464 solve1465
theorem solve1462 : AffineWireTree.Solves t1462 goal := AffineWireTree.combine t1462 l1462 goal solve1463 solve1466
theorem solve1461 : AffineWireTree.Solves t1461 goal := AffineWireTree.combine t1461 l1461 goal solve1462 solve1467
theorem solve1460 : AffineWireTree.Solves t1460 goal := N1460.conclusion
theorem solve1459 : AffineWireTree.Solves t1459 goal := N1459.conclusion
theorem solve1458 : AffineWireTree.Solves t1458 goal := N1458.conclusion
theorem solve1457 : AffineWireTree.Solves t1457 goal := N1457.conclusion
theorem solve1456 : AffineWireTree.Solves t1456 goal := AffineWireTree.combine t1456 l1456 goal solve1457 solve1458
theorem solve1455 : AffineWireTree.Solves t1455 goal := AffineWireTree.combine t1455 l1455 goal solve1456 solve1459
theorem solve1454 : AffineWireTree.Solves t1454 goal := AffineWireTree.combine t1454 l1454 goal solve1455 solve1460
theorem solve1453 : AffineWireTree.Solves t1453 goal := N1453.conclusion
theorem solve1452 : AffineWireTree.Solves t1452 goal := N1452.conclusion
theorem solve1451 : AffineWireTree.Solves t1451 goal := N1451.conclusion
theorem solve1450 : AffineWireTree.Solves t1450 goal := AffineWireTree.combine t1450 l1450 goal solve1451 solve1452
theorem solve1449 : AffineWireTree.Solves t1449 goal := AffineWireTree.combine t1449 l1449 goal solve1450 solve1453
theorem solve1448 : AffineWireTree.Solves t1448 goal := N1448.conclusion
theorem solve1447 : AffineWireTree.Solves t1447 goal := N1447.conclusion
theorem solve1446 : AffineWireTree.Solves t1446 goal := AffineWireTree.combine t1446 l1446 goal solve1447 solve1448
theorem solve1445 : AffineWireTree.Solves t1445 goal := AffineWireTree.combine t1445 l1445 goal solve1446 solve1449
theorem solve1444 : AffineWireTree.Solves t1444 goal := N1444.conclusion
theorem solve1443 : AffineWireTree.Solves t1443 goal := AffineWireTree.combine t1443 l1443 goal solve1444 solve1445
theorem solve1442 : AffineWireTree.Solves t1442 goal := N1442.conclusion
theorem solve1441 : AffineWireTree.Solves t1441 goal := AffineWireTree.combine t1441 l1441 goal solve1442 solve1443
theorem solve1440 : AffineWireTree.Solves t1440 goal := AffineWireTree.combine t1440 l1440 goal solve1441 solve1454
theorem solve1439 : AffineWireTree.Solves t1439 goal := N1439.conclusion
theorem solve1438 : AffineWireTree.Solves t1438 goal := N1438.conclusion
theorem solve1437 : AffineWireTree.Solves t1437 goal := N1437.conclusion
theorem solve1436 : AffineWireTree.Solves t1436 goal := AffineWireTree.combine t1436 l1436 goal solve1437 solve1438
theorem solve1435 : AffineWireTree.Solves t1435 goal := AffineWireTree.combine t1435 l1435 goal solve1436 solve1439
theorem solve1434 : AffineWireTree.Solves t1434 goal := N1434.conclusion
theorem solve1433 : AffineWireTree.Solves t1433 goal := N1433.conclusion
theorem solve1432 : AffineWireTree.Solves t1432 goal := AffineWireTree.combine t1432 l1432 goal solve1433 solve1434
theorem solve1431 : AffineWireTree.Solves t1431 goal := AffineWireTree.combine t1431 l1431 goal solve1432 solve1435
theorem solve1430 : AffineWireTree.Solves t1430 goal := AffineWireTree.combine t1430 l1430 goal solve1431 solve1440
theorem solve1429 : AffineWireTree.Solves t1429 goal := N1429.conclusion
theorem solve1428 : AffineWireTree.Solves t1428 goal := N1428.conclusion
theorem solve1427 : AffineWireTree.Solves t1427 goal := AffineWireTree.combine t1427 l1427 goal solve1428 solve1429
theorem solve1426 : AffineWireTree.Solves t1426 goal := N1426.conclusion
theorem solve1425 : AffineWireTree.Solves t1425 goal := N1425.conclusion
theorem solve1424 : AffineWireTree.Solves t1424 goal := N1424.conclusion
theorem solve1423 : AffineWireTree.Solves t1423 goal := N1423.conclusion
theorem solve1422 : AffineWireTree.Solves t1422 goal := AffineWireTree.combine t1422 l1422 goal solve1423 solve1424
theorem solve1421 : AffineWireTree.Solves t1421 goal := AffineWireTree.combine t1421 l1421 goal solve1422 solve1425
theorem solve1420 : AffineWireTree.Solves t1420 goal := AffineWireTree.combine t1420 l1420 goal solve1421 solve1426
theorem solve1419 : AffineWireTree.Solves t1419 goal := AffineWireTree.combine t1419 l1419 goal solve1420 solve1427
theorem solve1418 : AffineWireTree.Solves t1418 goal := N1418.conclusion
theorem solve1417 : AffineWireTree.Solves t1417 goal := AffineWireTree.combine t1417 l1417 goal solve1418 solve1419
theorem solve1416 : AffineWireTree.Solves t1416 goal := N1416.conclusion
theorem solve1415 : AffineWireTree.Solves t1415 goal := N1415.conclusion
theorem solve1414 : AffineWireTree.Solves t1414 goal := AffineWireTree.combine t1414 l1414 goal solve1415 solve1416
theorem solve1413 : AffineWireTree.Solves t1413 goal := N1413.conclusion
theorem solve1412 : AffineWireTree.Solves t1412 goal := N1412.conclusion
theorem solve1411 : AffineWireTree.Solves t1411 goal := N1411.conclusion
theorem solve1410 : AffineWireTree.Solves t1410 goal := AffineWireTree.combine t1410 l1410 goal solve1411 solve1412
theorem solve1409 : AffineWireTree.Solves t1409 goal := AffineWireTree.combine t1409 l1409 goal solve1410 solve1413
theorem solve1408 : AffineWireTree.Solves t1408 goal := N1408.conclusion
theorem solve1407 : AffineWireTree.Solves t1407 goal := N1407.conclusion
theorem solve1406 : AffineWireTree.Solves t1406 goal := AffineWireTree.combine t1406 l1406 goal solve1407 solve1408
theorem solve1405 : AffineWireTree.Solves t1405 goal := AffineWireTree.combine t1405 l1405 goal solve1406 solve1409
theorem solve1404 : AffineWireTree.Solves t1404 goal := AffineWireTree.combine t1404 l1404 goal solve1405 solve1414
theorem solve1403 : AffineWireTree.Solves t1403 goal := AffineWireTree.combine t1403 l1403 goal solve1404 solve1417
theorem solve1402 : AffineWireTree.Solves t1402 goal := AffineWireTree.combine t1402 l1402 goal solve1403 solve1430
theorem solve1401 : AffineWireTree.Solves t1401 goal := AffineWireTree.combine t1401 l1401 goal solve1402 solve1461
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
    have v1082 : Valid t1082 x := by
      refine push_valid 38 t4 ⟨negLinear l4, true⟩ x v4 ?_
      change 0 < evalLinear (negLinear l4) x
      rw [evalLinear_neg, e4]
      exact neg_pos.mpr (hneg 4404 (by decide))
    have e1082 : evalLinear l1082 x = signedMass w 4819 := eval_mask w 4819 l1082 (by decide +kernel)
    have v1400 : Valid t1400 x := by
      refine push_valid 38 t1082 ⟨negLinear l1082, true⟩ x v1082 ?_
      change 0 < evalLinear (negLinear l1082) x
      rw [evalLinear_neg, e1082]
      exact neg_pos.mpr (hneg 4819 (by decide))
    have e1400 : evalLinear l1400 x = signedMass w 3406 := eval_mask w 3406 l1400 (by decide +kernel)
    have v1401 : Valid t1401 x := by
      refine push_valid 38 t1400 ⟨l1400, false⟩ x v1400 ?_
      change 0 ≤ evalLinear l1400 x
      rw [e1400]
      exact hpos 3406 (by decide)
    exact solve1401 x (fun j => hw.nonneg _) (weights_mass w hw) v1401
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
