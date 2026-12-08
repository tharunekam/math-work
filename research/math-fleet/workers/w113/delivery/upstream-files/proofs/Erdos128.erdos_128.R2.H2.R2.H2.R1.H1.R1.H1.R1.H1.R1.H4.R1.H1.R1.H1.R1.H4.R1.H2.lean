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
def t1472 := AffineClosure.negative t1400 l1400
def l1472 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1473 := AffineClosure.positive t1472 l1472
def l1473 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1474 := AffineClosure.positive t1473 l1473
def l1474 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,-1,1,-1,-1,1]
def t1475 := AffineClosure.positive t1474 l1474
def l1475 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1476 := AffineClosure.positive t1475 l1475
def t1477 := AffineClosure.negative t1475 l1475
def t1478 := AffineClosure.negative t1474 l1474
def t1479 := AffineClosure.negative t1473 l1473
def t1480 := AffineClosure.negative t1472 l1472
def l1480 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1481 := AffineClosure.positive t1480 l1480
def l1481 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,1,1,1,-1]
def t1482 := AffineClosure.positive t1481 l1481
def l1482 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1483 := AffineClosure.positive t1482 l1482
def t1484 := AffineClosure.negative t1482 l1482
def l1484 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t1485 := AffineClosure.positive t1484 l1484
def l1485 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1486 := AffineClosure.positive t1485 l1485
def l1486 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t1487 := AffineClosure.positive t1486 l1486
def l1487 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1488 := AffineClosure.positive t1487 l1487
def t1489 := AffineClosure.negative t1487 l1487
def t1490 := AffineClosure.negative t1486 l1486
def l1490 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1491 := AffineClosure.positive t1490 l1490
def l1491 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1492 := AffineClosure.positive t1491 l1491
def t1493 := AffineClosure.negative t1491 l1491
def t1494 := AffineClosure.negative t1490 l1490
def l1494 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1495 := AffineClosure.positive t1494 l1494
def t1496 := AffineClosure.negative t1494 l1494
def t1497 := AffineClosure.negative t1485 l1485
def l1497 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1498 := AffineClosure.positive t1497 l1497
def l1498 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1499 := AffineClosure.positive t1498 l1498
def t1500 := AffineClosure.negative t1498 l1498
def l1500 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1501 := AffineClosure.positive t1500 l1500
def t1502 := AffineClosure.negative t1500 l1500
def t1503 := AffineClosure.negative t1497 l1497
def t1504 := AffineClosure.negative t1484 l1484
def l1504 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t1505 := AffineClosure.positive t1504 l1504
def l1505 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t1506 := AffineClosure.positive t1505 l1505
def t1507 := AffineClosure.negative t1505 l1505
def l1507 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t1508 := AffineClosure.positive t1507 l1507
def l1508 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,1,-1]
def t1509 := AffineClosure.positive t1508 l1508
def t1510 := AffineClosure.negative t1508 l1508
def t1511 := AffineClosure.negative t1507 l1507
def t1512 := AffineClosure.negative t1504 l1504
def l1512 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t1513 := AffineClosure.positive t1512 l1512
def l1513 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1514 := AffineClosure.positive t1513 l1513
def t1515 := AffineClosure.negative t1513 l1513
def t1516 := AffineClosure.negative t1512 l1512
def t1517 := AffineClosure.negative t1481 l1481
def l1517 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,-1,-1,1,1,-1]
def t1518 := AffineClosure.positive t1517 l1517
def l1518 : Linear 13 := ![1,-1,-1,1,-1,-1,-1,1,1,-1,1,1,1]
def t1519 := AffineClosure.positive t1518 l1518
def l1519 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t1520 := AffineClosure.positive t1519 l1519
def l1520 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1521 := AffineClosure.positive t1520 l1520
def t1522 := AffineClosure.negative t1520 l1520
def l1522 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,-1,1]
def t1523 := AffineClosure.positive t1522 l1522
def l1523 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1524 := AffineClosure.positive t1523 l1523
def t1525 := AffineClosure.negative t1523 l1523
def t1526 := AffineClosure.negative t1522 l1522
def t1527 := AffineClosure.negative t1519 l1519
def l1527 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1528 := AffineClosure.positive t1527 l1527
def l1528 : Linear 13 := ![-1,-1,-1,1,-1,1,1,-1,1,1,-1,1,1]
def t1529 := AffineClosure.positive t1528 l1528
def t1530 := AffineClosure.negative t1528 l1528
def l1530 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1531 := AffineClosure.positive t1530 l1530
def t1532 := AffineClosure.negative t1530 l1530
def t1533 := AffineClosure.negative t1527 l1527
def t1534 := AffineClosure.negative t1518 l1518
def l1534 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,-1,-1,1,1]
def t1535 := AffineClosure.positive t1534 l1534
def l1535 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1536 := AffineClosure.positive t1535 l1535
def t1537 := AffineClosure.negative t1535 l1535
def t1538 := AffineClosure.negative t1534 l1534
def l1538 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1539 := AffineClosure.positive t1538 l1538
def t1540 := AffineClosure.negative t1538 l1538
def t1541 := AffineClosure.negative t1517 l1517
def l1541 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t1542 := AffineClosure.positive t1541 l1541
def l1542 : Linear 13 := ![1,-1,1,-1,-1,1,1,1,-1,1,-1,-1,1]
def t1543 := AffineClosure.positive t1542 l1542
def l1543 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1544 := AffineClosure.positive t1543 l1543
def l1544 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,-1]
def t1545 := AffineClosure.positive t1544 l1544
def l1545 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1546 := AffineClosure.positive t1545 l1545
def t1547 := AffineClosure.negative t1545 l1545
def t1548 := AffineClosure.negative t1544 l1544
def l1548 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t1549 := AffineClosure.positive t1548 l1548
def t1550 := AffineClosure.negative t1548 l1548
def l1550 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t1551 := AffineClosure.positive t1550 l1550
def t1552 := AffineClosure.negative t1550 l1550
def t1553 := AffineClosure.negative t1543 l1543
def l1553 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1554 := AffineClosure.positive t1553 l1553
def t1555 := AffineClosure.negative t1553 l1553
def t1556 := AffineClosure.negative t1542 l1542
def t1557 := AffineClosure.negative t1541 l1541
def l1557 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t1558 := AffineClosure.positive t1557 l1557
def l1558 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1559 := AffineClosure.positive t1558 l1558
def l1559 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t1560 := AffineClosure.positive t1559 l1559
def t1561 := AffineClosure.negative t1559 l1559
def l1561 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1562 := AffineClosure.positive t1561 l1561
def t1563 := AffineClosure.negative t1561 l1561
def t1564 := AffineClosure.negative t1558 l1558
def l1564 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1565 := AffineClosure.positive t1564 l1564
def t1566 := AffineClosure.negative t1564 l1564
def t1567 := AffineClosure.negative t1557 l1557
def t1568 := AffineClosure.negative t1480 l1480
def l1568 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t1569 := AffineClosure.positive t1568 l1568
def l1569 : Linear 13 := ![-1,-1,1,1,-1,1,1,1,-1,1,-1,-1,1]
def t1570 := AffineClosure.positive t1569 l1569
def l1570 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t1571 := AffineClosure.positive t1570 l1570
def l1571 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1572 := AffineClosure.positive t1571 l1571
def l1572 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1573 := AffineClosure.positive t1572 l1572
def t1574 := AffineClosure.negative t1572 l1572
def t1575 := AffineClosure.negative t1571 l1571
def t1576 := AffineClosure.negative t1570 l1570
def t1577 := AffineClosure.negative t1569 l1569
def t1578 := AffineClosure.negative t1568 l1568
def l1578 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t1579 := AffineClosure.positive t1578 l1578
def t1580 := AffineClosure.negative t1578 l1578
def l1580 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1581 := AffineClosure.positive t1580 l1580
def t1582 := AffineClosure.negative t1580 l1580
end W113Vega13.C00

namespace W113Vega13.C00.N1476
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1476
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1476.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4f584,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13202053505300a24041f021d0219020e0a0f]⟩,⟨2,0x51953,0x1000100211100,[.raw 2 0x1fdfd5f 15 0x12c020f30052f021b0619020d0a0b]⟩,⟨2,36538,0x110101201110,[.raw 2 0x35ddf57 10 0x1300206020106013102]⟩,⟨2,33547,0x1001020110100,[.raw 2 0x1f7f5df 8 0x13502012f022404]⟩,⟨2,99404,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201300206020106]⟩,⟨2,7234,0x1001010210011,[.raw 2 0x1f77df5 10 0x1310201040130020604]⟩,⟨2,0x24247,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,16079,0x110100201110,[.raw 2 0x35dff57 10 0x1300201040131020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1476.length) := [(23246,0,0),(45606,0,1),(46138,0,2),(45869,0,3),(45850,0,4),(45879,0,5),(45457,0,6),(46209,0,7),(45892,0,8),(46276,0,9),(45825,0,10),(46015,0,11),(45889,0,12),(0x31b4b,0,46),(23159,1,1),(45850,1,2),(46119,1,3),(46170,1,4),(45990,1,5),(46353,1,6),(45694,1,7),(45905,1,8),(45684,1,9),(46232,1,10),(46050,1,11),(46260,1,12),(0xf7977,1,25),(0x2ec40,1,30),(0x223847,1,48),(0x22f88,1,53),(23010,2,2),(45959,2,3),(45838,2,4),(45991,2,5),(45882,2,6),(46123,2,7),(46037,2,8),(46116,2,9),(45898,2,10),(45970,2,11),(45812,2,12),(23044,3,3),(46047,3,4),(45901,3,5),(45933,3,6),(45828,3,7),(45863,3,8),(45839,3,9),(46173,3,10),(46111,3,11),(46237,3,12),(0x55c19,3,35),(0x1632e8,3,44),(0xc6b89,3,49),(23111,4,4),(45866,4,5),(45897,4,6),(45793,4,7),(45770,4,8),(45787,4,9),(46205,4,10),(46117,4,11),(46415,4,12),(23076,5,5),(46249,5,6),(46104,5,7),(46228,5,8),(46081,5,9),(45819,5,10),(45815,5,11),(45670,5,12),(23420,6,6),(45931,6,7),(46353,6,8),(45887,6,9),(45924,6,10),(45738,6,11),(45643,6,12),(23104,7,7),(46198,7,8),(46259,7,9),(45689,7,10),(45811,7,11),(45553,7,12),(0x4f062,7,31),(23174,8,8),(46162,8,9),(45685,8,10),(45711,8,11),(45456,8,12),(23125,9,9),(45685,9,10),(45835,9,11),(45550,9,12),(23163,10,10),(46214,10,11),(46529,10,12),(23104,11,11),(46413,11,12),(23410,12,12),(0xfc2d1,12,43),(3094,13,29),(1530,13,33),(0x55d66,13,35),(0x25c83,13,48),(0xe3c49,13,50),(0x2084d,13,52),(0x1d5860,14,35),(0x46409,14,44),(0x52884,14,46),(55224,14,52),(0x614bb,15,47),(0x2b981,16,47),(0x2a937,16,52),(38072,19,46),(44115,21,43),(65576,22,43),(52175,22,46),(34671,22,50),(16937,22,53),(47376,24,35),(0x2acba,25,25),(0x2f08c,25,31),(0x42f5f,25,43),(0x82237,25,46),(0x6ce6d,25,49),(0x23393,25,53),(0x4f96c,26,50),(83473,29,29),(58299,29,30),(0x5c2fc,29,43),(0x19c04,29,46),(83711,29,48),(0x2eadd,29,50),(0x421ff,29,53),(90375,30,48),(0x1032dd,31,35),(0x77847,31,36),(7528,31,47),(22724,31,49),(27392,32,47),(82830,32,48),(0xa7ef2,33,47),(15851,35,38),(0x1111a5,35,43),(0x1b2eee,35,44),(0x581fd,35,45),(0x25394e,35,50),(0xc57f7,35,52),(0x4275e5,36,43),(0x8f888,36,45),(0x445224,36,46),(0xa3e4c,36,47),(15456,39,43),(9599,39,48),(31117,41,47),(25578,42,47),(28240,43,47),(0xee455,43,48),(38314,44,50),(0x59c45,46,47),(0x174b67,46,48),(0x4baed,46,50),(0xc9d58,47,48),(0x10fcfd,48,50),(0x1c7cc2,48,53),(0xf19a1,49,50),(0x8a654,50,50),(0x1c1adf,50,52),(0x30807,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1262,![9,-16,8,-13,-18,14,11,21,23,21,-26,-19,-40]),(1431,![30,-22,8,-2,-2,-10,-40,8,-12,11,-3,9,5]),(30575,![4,-4,-1,2,3,1,3,-1,-2,-3,0,0,-2]),(27517,![1,0,-2,-4,1,0,-1,-3,1,1,4,-1,-2])]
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
theorem conclusion : AffineWireTree.Solves t1476 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1476

namespace W113Vega13.C00.N1477
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1477
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1477.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3688ba4830c187930,0x1001010210001,[.raw 2 0x1f77dfd 23 0x13102053505340a30052c041e021d0219020e0a010f13]⟩,⟨2,0xbfe60cc364b6c12b4,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020135020204]⟩,⟨2,0x17a95b8df903bd2a20,0x1000100211100,[.raw 2 0x1fdfd5f 15 0x12c020f30052f021b0619020d0a0b]⟩,⟨2,0x93e282b25243f153a,0x110101001112,[.raw 2 0x35ddf57 8 0x135020204013102]⟩,⟨2,0xb9996ca58872fc5c8,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x9247ccc17692c2418,0x1001010112100,[.raw 2 0x1f775df 6 0x13302013502]⟩,⟨2,0x25e6dc6fcde3f4e68,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013002]⟩,⟨2,0xa45b8dcb1d3129f2,0x111011002011,[.raw 2 0x3575ff5 6 0x12f02012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1477.length) := [(0x8cb96a5d68310f970,13,13),(0xeedb815c83943a08,13,14),(0x19b75094eb863056c,13,22),(0x333682aa7c41819e8,13,29),(0x4611f570a749626c50,13,35),(0x16cec6d3620dc6e6e0,13,48),(0x2b5f6d07673dbc208e,13,50),(0x80535e71f312ddff0,13,52),(0x324eafc37a21114394,13,53),(0x7bdf71e75c7dfb514,14,14),(0xa7b6f6d2377e91f94,14,16),(0x70f6d0860e898c4a4,14,33),(0x5a6d207a07423a466,14,43),(0xe6115851d2b387f0,14,44),(0x3afe50bfa97b067d54,14,51),(0x104f8db516ac46798,15,47),(0x1f1f5063ee14bb938e,15,48),(0x24c4808b4d341f24a,15,52),(0x53a2b01254a26af8,16,22),(0xce319fa336710c8,16,26),(0x4b648249146db1574,16,47),(0x85230802bbee9216e,16,51),(0x831c68eeb16a765d0,16,52),(0x585f9e42ce987d0a0,19,43),(0xd116b82dd3960b6c,19,46),(0x250301f355791fee6,20,43),(0x18e51c7ed4dbe4a50,22,26),(0x264b30cc9be5fc64e,22,43),(0x13b399b50ea2bafe2,22,44),(0x3182d10ad74eaef00,22,51),(0x8b590b07c838cec4,23,25),(0x66325f5214ee711e0,23,27),(0x43cb0633855282f62,23,49),(0xcbef36253cc04da7c,24,25),(0x211b80322e89dc829a,24,47),(0x1c2239f9b2bd942ece,24,48),(0x28b79f8518da7a308,24,49),(0x33859837b2066b03a,24,50),(0x13cb7f0d57ec5fda30,25,25),(0x7891fc2f143642c8,25,27),(0x110a4d3ecb627a360,25,32),(0x13bed0c9f40fe5102,25,39),(0x1a247329273247ce6,25,48),(0x180284b3795b5cd74,25,50),(0xba93b28b52d8139fe,26,48),(0x1010c8681532887794,26,50),(0x4dc45e40f10c621c8,27,27),(0x114d4ccee009dd290,27,30),(0x1e986bc0bdeef81e8,27,31),(0x145246133779003aa,27,39),(0x4c4247b63def3971a,27,48),(0x303c7b2936d67810e,28,49),(0x47e8264f38974944c,29,29),(0x307c9c97d4b0b7be,29,40),(0x140520b18b11ece50,29,43),(0x34ca25e976ee0899e,29,46),(0x38410b14dd88f6cee,29,49),(0xc358fee8192da95b6,29,50),(0x13d18c6530224f7c10,30,48),(0xcf3c753428094b05a,30,50),(0x652e7cf057853fa0,31,39),(0x18301099211acefad6,31,53),(0x28c466d09a82bdf1aa,32,50),(0x2d536d00359dc66cac,33,53),(0x99d2ff10a1e98111,38,48),(0x561129cc40053244,38,52),(0x12e7b5adf009cfe84,38,53),(0x121b68720b796f660,39,43),(0x14805de3b11968eb9,39,46),(0x6aca891a9fec31cf,40,47),(0x1efb10bbff3369e1,41,43),(0x110edeca69ced0e8b,41,47),(0x7862a757d566687d,41,48),(0x1406c9e072b62a85,42,43),(0xec9795d4fa0578d6,42,46),(0x1f8904c73825be30e,42,47),(0x1811b142c524b5026e,43,50),(0x241cc8dc2e9af9ad0e,44,47),(0x1367ca42dcfe63c2df,45,47),(0x18bb60c00da53dab6a,46,50),(0x65b675a8793dce1ee,46,53),(0x1879a551e8b0cab1c0,49,49),(0x6ef36352b8a48729de,50,51),(0x84aaacd81e737aa738,51,53)]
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
theorem conclusion : AffineWireTree.Solves t1477 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1477

namespace W113Vega13.C00.N1478
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1478
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1478.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x5628f,0x1000200111100,[.raw 2 0x1fff55f 24 0x12c024b34322f0129012803271e1d321b0a19141701fa13]⟩,⟨2,44791,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x12c0219347d307d2f012a0329012601fa230a1d281b3c1901fa15]⟩,⟨2,0x50b87,0x1001200111000,[.raw 2 0x1f7f57f 19 0x132020534052c0220021f021b0219020e0a0f]⟩,⟨2,77029,0x1001020111100,[.raw 2 0x1f7f55f 8 0x133020134020604]⟩,⟨2,54927,0x110101201100,[.raw 2 0x35ddf5f 25 0x1300206040a3405330532052c0a23021d021a0419020e0f13]⟩,⟨2,52422,0x110211000111,[.raw 2 0x35f5fd5 19 0x534052c0220021f021b0219020e0a0f013202]⟩,⟨2,55564,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201300206020106]⟩,⟨2,12386,0x1001010210011,[.raw 2 0x1f77df5 25 0xa3405330532052c0a23021d021a0419020e0f130130020604]⟩,⟨2,19340,0x1001011210001,[.raw 2 0x1f75dfd 10 0x1310206040130020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1478.length) := [(26254,0,0),(54412,0,1),(52302,0,2),(54233,0,3),(53715,0,4),(54280,0,5),(55151,0,6),(54661,0,7),(55282,0,8),(53631,0,9),(54595,0,10),(52330,0,11),(54160,0,12),(0x69b43,0,43),(26747,1,1),(53443,1,2),(53886,1,3),(54293,1,4),(53711,1,5),(0x24f935,1,6),(53873,1,7),(53880,1,8),(53461,1,9),(53936,1,10),(53869,1,11),(54312,1,12),(0x3ac54,1,13),(0x8df5f,1,52),(26348,2,2),(55241,2,3),(53286,2,4),(54336,2,5),(54499,2,6),(54365,2,7),(54953,2,8),(52878,2,9),(55854,2,10),(53001,2,11),(54774,2,12),(0xd1a74,2,47),(0x2cacc6,2,52),(26945,3,3),(53425,3,4),(54244,3,5),(53910,3,6),(53556,3,7),(53588,3,8),(53579,3,9),(53200,3,10),(54785,3,11),(52879,3,12),(0x121017,3,13),(27005,4,4),(53832,4,5),(53948,4,6),(54365,4,7),(54249,4,8),(54734,4,9),(53622,4,10),(52921,4,11),(53824,4,12),(26934,5,5),(53601,5,6),(53722,5,7),(53435,5,8),(53403,5,9),(53628,5,10),(54606,5,11),(54131,5,12),(26503,6,6),(54163,6,7),(53169,6,8),(53976,6,9),(52091,6,10),(54458,6,11),(54120,6,12),(0x6abaf,6,25),(0x27e6e7,6,35),(17591,6,39),(0x3af59a,6,43),(0x4f1cb6,6,46),(0x1b4edc,6,50),(0xce66e,6,51),(26671,7,7),(53332,7,8),(53356,7,9),(53207,7,10),(54882,7,11),(53753,7,12),(26330,8,8),(53693,8,9),(52674,8,10),(55424,8,11),(53951,8,12),(26929,9,9),(55174,9,10),(53899,9,11),(54821,9,12),(26595,10,10),(55031,10,11),(52810,10,12),(26025,11,11),(53745,11,12),(26185,12,12),(0x29ad6,12,46),(51501,13,33),(0x12c297,13,35),(0xb2447,13,44),(0x92f94,13,50),(0x217c3e,14,35),(76900,14,44),(0x5131a,14,46),(79978,14,47),(0x5b7f0,14,50),(0x3afb4,15,47),(0x6a7c3,20,35),(0x3c6f9,21,43),(44324,21,46),(57186,22,44),(0x37562,24,35),(6501,24,48),(73890,25,27),(16621,25,28),(22853,25,29),(0x485d2,25,31),(6208,25,32),(0x23b808,25,35),(0x42586,25,45),(0x4d070,25,46),(0xa4cc9,25,48),(53427,25,49),(0xc424b,25,52),(54441,29,32),(55454,29,43),(6685,29,49),(0x14a90b,29,50),(0x42976,29,51),(36591,29,52),(0x62e22,31,46),(30790,31,47),(0x35c95,31,48),(0x18c7ac,33,35),(0x62b77,33,47),(0x254bd1,35,44),(0xe1b41,35,47),(0x8016e0,35,50),(0x34f75e,35,51),(0x60a026,36,47),(29804,39,44),(2540,39,46),(0x72798,43,47),(0x1dcad6,43,48),(0x2737b5,43,52),(0x75c12d,44,44),(0x10e203,44,47),(0x82644,44,50),(96178,45,47),(0x2d343,46,47),(0xfa069,46,48),(0xc9762,46,50),(0x322de3,46,52),(0x25012,47,52),(0x1df2d,49,50),(0xd239f,50,50),(0x2ca81c,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1028,![12,-16,-17,12,19,-14,0,-13,-17,-30,19,25,40]),(43778,![3,-4,0,0,0,0,0,1,0,0,1,-2,-1]),(120,![33,-40,2,-1,-3,2,4,8,5,2,8,-17,-8]),(464,![14,8,4,24,-12,14,27,18,11,-40,-40,5,0]),(51,![38,2,40,-18,7,-10,-25,-17,-34,10,-38,39,-15]),(2132,![5,4,-5,22,-12,-5,-40,25,-5,12,-14,-15,26]),(2845,![25,20,-40,-36,38,-19,22,8,3,17,-33,-23,17])]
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
theorem conclusion : AffineWireTree.Solves t1478 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1478

namespace W113Vega13.C00.N1479
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1479
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1479.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3b704b8c6ab40,0x1000200111100,[.raw 2 0x1fff55f 25 0x12c0201963319317d2f042901270a1d321b32183207029313]⟩,⟨2,0x10308244bb4cc,0x110101001112,[.raw 2 0x35ddf57 12 0x133012f012c020208013102]⟩,⟨2,0x29b41b5ea531e,0x1001010110002,[.raw 2 0x1f775ff 12 0x131020133012f012c020208]⟩,⟨2,0x14cd9429b5e6,0x1001210111000,[.raw 2 0x1f7757f 10 0x1320207040133020204]⟩,⟨2,0x1c0da5b1b275c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0xa95824432a3c,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x1025c8eda55c0,0x110211000111,[.raw 2 0x35f5fd5 23 0x533052e052b0a24021f021b0219040e0a070f13013202]⟩,⟨2,0x2641a438ef20,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013002]⟩,⟨2,0x15d62b69c4f42,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1479.length) := [(0x17afaba4b57a4,2,39),(0x37bd3b8f8c6f30,3,44),(0x642854a1c3c8,6,39),(0x366878f670618,13,14),(0x9ae57554f898,13,32),(0x23af86d54d944,13,33),(0xeaae2a1195572,13,44),(0xbf48351caba0,13,45),(0x222f37b28f602,13,47),(0x5c774eaf1f168,13,48),(0xf5ba27e6e5484,13,50),(0x5b127768c250,14,15),(0x1f85818e7e870,14,16),(0x8359ac8a4a80,14,18),(0x7df463440850,14,33),(0x21eae2f7928d8,14,35),(0xedb728cc2b1c,14,43),(0x6cb6bf4e0f9f2,14,44),(0xf06a32a48c50,14,45),(0x46d6039cbbd98,14,48),(0x261aaea6707d4,14,51),(0x10aefc4b6de938,15,35),(0xb90750e8b83e,15,44),(0x3b75b16d17604,15,47),(0x731f55cc2fb2,16,43),(0x2702c77165ce,16,46),(0x10958058a8b32,17,47),(0x53838b9d1824,18,43),(0x148602f59ba40,18,47),(0x148602f59ba40,20,47),(0x2c69ef8dd580,22,35),(0x53838b9d1824,22,43),(0x14e0d96a306d6,22,47),(0x10fa43ee05918,24,24),(0x64a2ca6b2bca,24,39),(0x2f5afc3fbb2b8,24,45),(0x6b8212c05f62,24,47),(0xdf88fb53d881c,24,48),(0x6de36007b9402,24,49),(0x2f5afc3fbb2b8,24,50),(0x19bd666d01558,25,25),(0x263e8f006ab54,25,29),(0x4b7e1095a950,25,39),(0x75f4f9e9d88d0,25,49),(0x9d985ed5e366,25,50),(0x29de4e74d7828,26,35),(0x13e3c3a8da1c,26,44),(0x2af49b2d7729e,29,43),(0x21e7793642d16,29,46),(0x90d95b4bd2e4,29,47),(0x204b91db4ab80,31,31),(0x1bc235b8a570,31,44),(0x1890fec3f058,32,48),(0x1f4c9a728d2e8,32,49),(0xad6e5c9a40520,32,50),(0x47127f139581c,32,51),(0x3c9167fe9976c,33,47),(0x117b9b4bf9f56,33,48),(0xc177de1e14448,35,35),(0x58d3df1bab0,35,38),(0xc20aa9703c802,35,44),(0x180299dad484,38,47),(0x37f938669912,39,43),(0x721027113fa8,39,46),(0x90e3be73989,40,43),(0x171c7448bbf,40,46),(0x471758c2844a,41,46),(0x55973955f029,41,47),(0x7bfbc16568f26,43,48),(0x835057ed3d694,43,50),(0x1a8a39cbba8336,43,51),(0x34816d103ba7d5,44,44),(0x67d062bb30100,45,46),(0x200fd4e8686e0,46,48),(0x3911578a39928,46,50),(0x151580e8818970,46,51)]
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
theorem conclusion : AffineWireTree.Solves t1479 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1479

namespace W113Vega13.C00.N1483
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1483
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1483.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x72b1389,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,0x18e2683e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x2e381e3,0x110100201110,[.raw 2 0x35dff57 12 0x13501320130060131020604]⟩,⟨2,0x19d070f,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020134022404]⟩,⟨2,0x312e934,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x7ea1a7f,0x110101201110,[.raw 2 0x35ddf57 12 0x13501320130020608013102]⟩,⟨2,0xc0fc194,0x110101001112,[.raw 2 0x35ddf57 8 0x134022404013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1483.length) := [(0x6c50d,0,0),(0xd8e1f,0,1),(0xd89ee,0,2),(0xd85d7,0,3),(0xd8554,0,4),(0xd86c7,0,5),(0xd8c93,0,6),(0xd8c6a,0,7),(0xd88a1,0,8),(0xd8bbc,0,9),(0xd8b58,0,10),(0xd8a34,0,11),(0xd8887,0,12),(0x6cc90,1,1),(0xd8885,1,2),(0xd827c,1,3),(0xd8a7f,1,4),(0xd82fc,1,5),(0xd8ac2,1,6),(0xd898b,1,7),(0xd8418,1,8),(0xd8ec7,1,9),(0xd88fb,1,10),(0xd875f,1,11),(0xd8ce8,1,12),(0x948f5d,1,39),(0x8d7ecfb,1,48),(0x450d6f95,1,52),(0x6c7a3,2,2),(0xd8c33,2,3),(0xd89aa,2,4),(0xd8795,2,5),(0xd8624,2,6),(0xd8620,2,7),(0xd8d61,2,8),(0xd81fe,2,9),(0xd8bca,2,10),(0xd8a8c,2,11),(0xd86e9,2,12),(0x11795ec6,2,48),(0x6c9c2,3,3),(0xd8cb1,3,4),(0xd8bfa,3,5),(0xd8563,3,6),(0xd8915,3,7),(0xd8d9a,3,8),(0xd8203,3,9),(0xd871f,3,10),(0xd87c3,3,11),(0xd8cb0,3,12),(0x6c3c3,4,4),(0xd8a87,4,5),(0xd8a31,4,6),(0xd8b46,4,7),(0xd8afe,4,8),(0xd8a71,4,9),(0xd8836,4,10),(0xd88c2,4,11),(0xd8cdb,4,12),(0x6c852,5,5),(0xd8605,5,6),(0xd869b,5,7),(0xd86a8,5,8),(0xd89bd,5,9),(0xd89c5,5,10),(0xd8b83,5,11),(0xd8ab9,5,12),(0x6c79d,6,6),(0xd8cda,6,7),(0xd8aaf,6,8),(0xd8dc6,6,9),(0xd8731,6,10),(0xd8741,6,11),(0xd8773,6,12),(0x7a09eb3,6,29),(0xa56086a,6,45),(0x6c83d,7,7),(0xd87ca,7,8),(0xd8a63,7,9),(0xd8666,7,10),(0xd8630,7,11),(0xd8b4f,7,12),(0x6cac2,8,8),(0xd8482,8,9),(0xd87ac,8,10),(0xd8708,8,11),(0xd8432,8,12),(0x6cafd,9,9),(0xd8787,9,10),(0xd87ed,9,11),(0xd89fa,9,12),(0x21cfcdc1,9,48),(0x6c6d2,10,10),(0xd8ca4,10,11),(0xd85e5,10,12),(0x6c699,11,11),(0xd8755,11,12),(0x6c8ff,12,12),(0x3e14df88,12,32),(0x34c3e555,12,35),(0x7f990e1,12,43),(0x111bcdc9,12,46),(0xc172e013,12,47),(0x42fe2225,12,50),(0x93f754,13,39),(0x395aab1e,13,44),(0x70898d,13,52),(0x141cea,13,53),(0x214cd677,14,44),(0x1808a798,14,47),(0x4559341,14,48),(0x27ab663,14,52),(0xa8fe59a,16,52),(0x23b5744,18,46),(0x1f2585a,20,35),(0x57ddf65,20,44),(0x10f7954,21,48),(0xbeda29,22,43),(0x9be37d,23,43),(0x13d0b301,24,44),(0x5d95019c,24,48),(0x62aee7d,25,48),(0x4299f09,27,48),(0xd6f4271,29,36),(0x14c6027,29,39),(0x100fefac,29,47),(0xe539b2e,29,48),(0x1408f554,29,51),(0x12496a6f,29,52),(0x510b0405,32,36),(0x4bfb2a,32,39),(0xfa6327b,32,53),(0xd860d6,33,39),(0x380e3136,35,53),(0x7512f12f,36,43),(0x477160f7,36,46),(0x41fadfa2,36,47),(0xaf861f13,36,50),(0x16f70b97,37,47),(0xb59a9a,38,47),(0xb3b536,38,48),(0x3558443,38,53),(0x13f1f2,39,39),(0x4e3922,39,46),(0x14113a,39,47),(0x1f3e568,39,48),(0x5d3cdcf,39,50),(0x316e67,39,51),(0x4394ff,39,52),(0x3a085410,43,51),(0x4e46614a,43,53),(0x44de086d,44,45),(0x11f96cb7,44,47),(0x9625faa,44,53),(0x5da23ea8,45,47),(0x451c6a5b,46,51),(0x5140a871,46,53),(0x3df802d,47,51),(0xc4e74041,48,50),(0x7add6270,48,52),(0x1092e922,50,51),(0x2b0db272,50,52),(0x127488a4,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2dfb917,![1,-1,0,-2,-2,1,2,2,3,1,-2,-2,-4]),(0x334b8ac,![1,2,4,2,0,-3,-2,-1,1,2,-2,-1,0]),(10212,![12,22,0,-40,-16,3,-4,-26,-19,33,30,17,-30]),(0x425280,![0,2,0,0,0,2,-1,-2,-4,-1,1,1,2]),(0xfdaa1,![2,24,3,-4,-1,17,-12,-23,-40,-11,9,15,23]),(0x1750e8,![10,25,9,-40,-17,0,-8,6,9,-8,3,-6,-19]),(0x160531,![4,40,23,6,1,-20,-20,-6,-10,-22,8,1,18]),(0x3da05,![2,-20,-4,32,1,11,-15,40,-25,-16,1,-18,17]),(0x10350b,![13,-30,21,-5,-15,-6,-2,1,4,-40,25,23,-31]),(0x6e594e,![0,3,4,1,0,-2,0,-3,-2,0,-1,2,3]),(0x53d03,![10,10,16,1,1,-30,16,1,40,-11,-4,-16,-22]),(0x21ce37,![25,40,-24,-37,-4,-26,31,32,-28,32,-7,-8,7])]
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
theorem conclusion : AffineWireTree.Solves t1483 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1483

namespace W113Vega13.C00.N1488
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1488.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x18d4e,0x110101001112,[.raw 2 0x35ddf57 8 0x134022404013102]⟩,⟨2,0x3f777,0x110101021110,[.raw 2 0x35ddf57 23 0x143905380a3605340f2c0220021d06190a060f13013102]⟩,⟨2,0x2e207,0x1000110121100,[.raw 2 0x1fd775f 21 0xa3905350f2c041902180217020f140f0136020104]⟩,⟨2,0x329ba,0x110120001110,[.raw 2 0x35dff57 28 0x139024b367d357d314b2c022801270226781932171415141103db17]⟩,⟨2,21779,0x110101021100,[.raw 2 0x35ddf5f 14 0x1390136012c0206080131020104]⟩,⟨2,0x2311e,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c0205390536053405320a23041b02190218020e1413]⟩,⟨2,76679,0x1001021110001,[.raw 2 0x1f7d5fd 28 0x4b367d357d314b2c022801270226781932171415141103db17013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1488.length) := [(11099,0,0),(21574,0,1),(21863,0,2),(22145,0,3),(22157,0,4),(21752,0,5),(21725,0,6),(21983,0,7),(21665,0,8),(21854,0,9),(21672,0,10),(22119,0,11),(22002,0,12),(11532,1,1),(22183,1,2),(20754,1,3),(22005,1,4),(22447,1,5),(21953,1,6),(21193,1,7),(22718,1,8),(21960,1,9),(22448,1,10),(20699,1,11),(21204,1,12),(0x62c635,1,35),(0x35883,1,54),(0x42d40f,1,56),(10890,2,2),(21641,2,3),(21840,2,4),(22056,2,5),(22174,2,6),(21814,2,7),(22283,2,8),(21881,2,9),(22317,2,10),(21224,2,11),(21613,2,12),(0x3074ad,2,48),(0x238b7a,2,56),(11527,3,3),(21772,3,4),(21405,3,5),(21878,3,6),(22617,3,7),(21042,3,8),(21876,3,9),(21232,3,10),(23236,3,11),(22718,3,12),(0xa418f,3,20),(0x23fd35,3,44),(0x447d3b,3,45),(0x1103c7,3,54),(11088,4,4),(21893,4,5),(21782,4,6),(21790,4,7),(21937,4,8),(21854,4,9),(21957,4,10),(21616,4,11),(21717,4,12),(11051,5,5),(21901,5,6),(21581,5,7),(22179,5,8),(21961,5,9),(22065,5,10),(21584,5,11),(21650,5,12),(10855,6,6),(21870,6,7),(21670,6,8),(22021,6,9),(21579,6,10),(22496,6,11),(22091,6,12),(11169,7,7),(21402,7,8),(21915,7,9),(21493,7,10),(22866,7,11),(22425,7,12),(10994,8,8),(22102,8,9),(21746,8,10),(21861,8,11),(21696,8,12),(10941,9,9),(22098,9,10),(21635,9,11),(21807,9,12),(10786,10,10),(22283,10,11),(21854,10,12),(83562,10,39),(10887,11,11),(22285,11,12),(0xf5005,11,44),(11138,12,12),(19837,12,39),(0x165f10,12,52),(0x5d9a1,13,44),(0x36c76,14,44),(0x23bbd,14,55),(0x23bcd,14,56),(8600,15,44),(63650,17,48),(0x4b65e,18,48),(0x7718f,18,54),(0x50c3f,18,57),(83787,19,48),(25770,20,39),(0x445af,20,43),(0x610ab,20,52),(0x9579f,20,53),(0x1bcfa,22,43),(0x8d91c,22,44),(0x36e9e,22,54),(0x7523b,24,44),(0x693f9,24,48),(0x31237,25,35),(0x47dfc,25,54),(3176,27,48),(76893,29,29),(0x65923,29,46),(0x38fbf,29,47),(0x875e1,29,48),(0x7951f,29,52),(0x59d61,29,56),(0x60d9d,29,57),(0x689a5,31,36),(0x1915e,32,48),(0x2aaa0,33,44),(0x2379a,33,48),(0x48133,35,35),(6015,35,39),(0x2009a7,35,56),(0x1bf76,36,39),(0x6cbac,36,46),(0x18e98,36,47),(0xb6e0a,36,52),(0x168cbf,36,53),(0x2f1fa9,36,54),(0xd9d97,36,57),(3107,38,44),(78,39,39),(0x1c237,39,47),(5848,39,49),(48232,39,55),(22596,39,57),(0x19193,40,44),(47825,42,57),(0x3c9ba,43,48),(65870,44,55),(0x24991f,44,57),(0x246f3,45,48),(0x2a0ca,45,57),(0x18f7c,46,56),(0x31e9bf,47,49),(0xb7b13,47,53),(0x2576ba,47,54),(0x82592,48,53),(29141,50,56),(0x1ea62,52,56),(0x1293e4,52,57),(0x151713,54,56),(0x11d91d,55,55),(58150,56,56),(0x1013de,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(562,![31,-21,40,-2,-31,-23,15,0,33,24,-35,-12,-16]),(635,![6,-13,-20,18,-3,0,21,14,20,-10,29,-40,-8]),(407,![9,-39,-12,40,-4,-15,3,25,-19,-4,-11,28,21])]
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
theorem conclusion : AffineWireTree.Solves t1488 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1488

namespace W113Vega13.C00.N1489
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1489
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1489.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,38701,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,6338,0x1000100211100,[.raw 2 0x1fdfd5f 29 0x12c02193764364b30642f032a012901270196221e1e0a1b461901e117]⟩,⟨2,0x35115,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040136020104]⟩,⟨2,4193,0x110110201110,[.raw 2 0x35d7f57 17 0x5370a22041e021d021802100f0d013902]⟩,⟨2,26544,0x110110201100,[.raw 2 0x35d7f5f 10 0x1300207040139020104]⟩,⟨2,0x3348a,0x110101001112,[.raw 2 0x35ddf57 8 0x134022404013102]⟩,⟨2,28173,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,6050,0x1001010210001,[.raw 2 0x1f77dfd 19 0x13102053805340a30052c041e021d04190f0f]⟩,⟨2,0x1df02,0x110010001112,[.raw 2 0x35f7f57 19 0x137020a390a24011d011b0118011401120a0f]⟩,⟨2,14175,0x111001020001,[.raw 2 0x357dffd 21 0x1360205370a2c0a24021e02190418020d14010f11]⟩,⟨2,0x1dba0,0x111001020011,[.raw 2 0x357dff5 10 0x136020104012c020704]⟩,⟨2,0x31cf0,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x1390205370a22041e021d021802100f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1489.length) := [(9575,0,0),(21907,0,1),(21923,0,2),(22157,0,3),(19317,0,4),(22131,0,5),(21569,0,6),(21558,0,7),(21963,0,8),(22469,0,9),(21845,0,10),(22136,0,11),(21261,0,12),(90176,1,1),(21155,1,2),(21161,1,3),(21882,1,4),(21113,1,5),(21186,1,6),(21226,1,7),(21140,1,8),(21032,1,9),(21226,1,10),(21155,1,11),(21273,1,12),(0x90b37,1,29),(10705,2,2),(21124,2,3),(21568,2,4),(21088,2,5),(21266,2,6),(21245,2,7),(21372,2,8),(21314,2,9),(21000,2,10),(21013,2,11),(21154,2,12),(10476,3,3),(21974,3,4),(21000,3,5),(21306,3,6),(21271,3,7),(21094,3,8),(20824,3,9),(21116,3,10),(20961,3,11),(21446,3,12),(52238,3,39),(10584,3,48),(0x10d20f,3,53),(0x3c73e,3,55),(10466,3,56),(9838,4,4),(22066,4,5),(21654,4,6),(21633,4,7),(21680,4,8),(22034,4,9),(21982,4,10),(22101,4,11),(21578,4,12),(10501,5,5),(21290,5,6),(21283,5,7),(21066,5,8),(20760,5,9),(21188,5,10),(21015,5,11),(21464,5,12),(10586,6,6),(21181,6,7),(21254,6,8),(21418,6,9),(21210,6,10),(21293,6,11),(21114,6,12),(0x2b002,6,48),(10615,7,7),(21265,7,8),(21325,7,9),(21221,7,10),(21272,7,11),(21217,7,12),(22310,7,39),(10662,8,8),(21230,8,9),(21026,8,10),(21019,8,11),(21174,8,12),(10363,9,9),(20990,9,10),(20771,9,11),(21464,9,12),(0x211e4,9,56),(10618,10,10),(21175,10,11),(21346,10,12),(10514,11,11),(21435,11,12),(0x9aacb,11,56),(10581,12,12),(0x27710,12,54),(12088,13,57),(0x1eb32,14,44),(93561,14,57),(123,15,56),(0x24ce4,16,55),(9815,18,46),(49117,18,56),(22756,20,43),(31938,20,52),(0x1bd99,20,54),(0x2bd8e,22,55),(27140,24,39),(0x19ecb,24,44),(0x39edb,24,48),(0x7c417,24,55),(24298,25,39),(0x26470,25,49),(92819,25,55),(0x29eff,26,44),(74307,26,55),(891,27,44),(0x6d6d4,29,35),(0x228de,29,46),(0x8fa7f,29,48),(0x6e4ad,29,52),(49927,29,54),(0x52bcc,29,56),(58145,30,55),(0x30670,31,48),(14336,33,48),(0x146f70,34,56),(0x6bd36,35,36),(0x1d421a,35,49),(82784,36,39),(0x6e4e4,36,46),(16500,36,47),(0x41c149,36,54),(94060,38,44),(32262,38,55),(2830,39,39),(54725,39,46),(51690,39,53),(0x20a55,39,55),(12000,39,56),(0xfdb36,43,44),(0x3d984,43,48),(0x31e59,43,56),(0x1300d0,44,45),(0xe0031,44,47),(0x3a198,44,52),(0x191597,44,55),(0x8c548,47,49),(0x2b978d,47,54),(0x1e3cc,47,56),(0x4dd61,48,54),(0x6fd0f,49,52),(0xd4387,49,54),(38313,49,57),(0x122a0a,52,56),(0x64dec,53,55),(0x1efb52,55,55),(0x226d3,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(224,![26,-8,40,-7,-26,-20,8,1,34,24,-29,-23,-21]),(95434,![1,-2,1,3,-1,-3,3,3,4,1,-2,-2,-4]),(54932,![1,-4,-1,3,0,-1,1,-1,-2,1,2,1,2]),(3357,![1,1,2,1,-1,0,-1,3,-3,4,-1,-4,2]),(1376,![40,-7,-3,-21,22,-22,9,4,-6,-33,-7,-20,15])]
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
theorem conclusion : AffineWireTree.Solves t1489 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1489

namespace W113Vega13.C00.N1492
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1492
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1492.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x22ff1615ba106e7900,0x1000110121110,[.raw 2 0x1fd7757 17 0x53a052c02210419021802100a0d013602]⟩,⟨2,0x819ac92d242b00c78,0x110101201110,[.raw 2 0x35ddf57 10 0x1300206020106013102]⟩,⟨2,0x2222520e162e2b84bc,0x110101001112,[.raw 2 0x35ddf57 8 0x134022404013102]⟩,⟨2,0xe0c3a1f905f4bb348,0x1000110121100,[.raw 2 0x1fd775f 21 0xa3a05350f2c041902180217020f140f0136020104]⟩,⟨2,0xe40c0eae775a88cc8,0x1001101111200,[.raw 2 0x1f5d57f 29 0xf361434372c0127061d021b06190a1804170215021132063719013902]⟩,⟨2,0x100531b62569a4b9c0,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0xa2d1d8c01cbeb7b40,0x110101021110,[.raw 2 0x35ddf57 14 0x13a0136012c020602010a013102]⟩,⟨2,0xbd11ae63a7003eb88,0x110101021100,[.raw 2 0x35ddf5f 14 0x13a0136012c0206080131020104]⟩,⟨2,0x16ba3a1671c0a078e8,0x110010000211,[.raw 2 0x35f7ff5 29 0x139020f361434372c0127061d021b06190a1804170215021132063719]⟩,⟨2,0x100f0f5af238934078,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13102013a020604]⟩,⟨2,0x6a6988de4b665964,0x111001020001,[.raw 2 0x357dffd 17 0x13602053a052c02210419021802100a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1492.length) := [(0x448ecabc084d62188,1,22),(0x3401765d707c478ba14,1,57),(0xd65401e9497ff9914,3,38),(0x162db1e9bd713f17c8,3,40),(0x4f4bf6c0a4a78570c0,6,20),(0x162900e6792ca243a30,6,29),(0x2a154565a9c9da17da8,12,35),(0x2d3ed2d909ca8fa870c,12,54),(0x222a8cc1f3503a3a174,12,55),(0x44193fe310350c0e20,14,47),(0xb5a23b7890800984,16,39),(0xd2fc6c2018a773909e,16,44),(0x1c7092ff118057d996,17,44),(0x70312597eec6be028,18,48),(0x16ff2c10fec80abc74,18,54),(0x41dacd5c15b5d42f40,19,57),(0x1c73e687c982a8224,20,39),(0x476517ec522161a48,20,52),(0x41dacd5c15b5d42f40,20,53),(0x133065159265a64f54,20,58),(0x70312597eec6be028,22,35),(0x1ed2d4d17f296e34ea,22,44),(0x1b757d8fc3ea20d6bc,22,54),(0x5d53760054905c7874,22,58),(0xb950d562feb54c670,23,48),(0x1ef3d1d616002d96c,24,39),(0x33595fdbc51b16564,24,47),(0x2dfec98b7e6f5f6224,24,48),(0x7980f08ec9c7cefa8,25,25),(0x346a908d32f9b9724,25,39),(0x2f15bee066b1b4b94,26,39),(0xa7132435912b040abc,26,44),(0x6f021407c6dc40f724,27,44),(0x29ba42d9c6fba128c8,29,29),(0xe52ad07837f26968,29,32),(0x3d9eb6187bdeed620,29,39),(0xaa8c02782e73e2a006,29,44),(0x303dbfcd3b1bff5fa4,29,48),(0x3ea5375e596422c9dc,29,51),(0x43f9e42df329eb460c,29,52),(0x4d6c434f3832a7768,29,54),(0xb572315deaeab2958,31,31),(0x53a5e0bad5755bee8,31,36),(0x46d6c5029bec5fafd8,31,56),(0x6af45ba8e12e62c410,31,58),(0x43c092abbdc607f14,32,39),(0x7f799d615d7a8fdfc,33,39),(0xd49be2f48c86528d2e,33,44),(0x27d7455996f97c33cc,36,46),(0x56b4b37d5dfd4b5cc0,36,52),(0x34c5b4190aa87ef3680,36,53),(0x53e787bf2b1931e478,36,56),(0x17550e645b3dd0571,38,44),(0xc4960a247e462bca,39,39),(0x8fd556892a675292,39,42),(0x3a61fc0dd6d2f7784,39,43),(0x168273d08d07098d02,39,44),(0x9e132c8b396dc2ac8,39,57),(0xdc2b91de5e14ea3e,40,47),(0x11a95ea3697ac2b14,40,54),(0x555cfb528a928899c,42,47),(0x996d83edd3ab073049,44,45),(0xb4bb512ca58abe8bec,45,48),(0x7a4af5b928e1e805e8,45,52),(0x8c3d6efdea786d832,46,56),(0x43da18385ab16e6c0,47,49),(0x553f490cc97dd76294,47,54),(0x12eeac4ca31c9d5e4a,48,48),(0x76a746cc7df0c3876a,48,51),(0x18d3d32c43c62a3d778,48,54),(0x330ea6dd69ea81b108,48,56),(0x51b89b3f57878fb6a,51,56),(0x607e3045939748182,52,52),(0x4714811d33e6bcb524,52,55),(0x8893b04e2a510c8ad2,52,57),(0x686cf524b053b2119e,52,58),(0x9b59a7835f683d1372,55,57),(0x5993eb7cbb78c277e6,56,56),(0x20a1b6c3bc9faac74a,56,58),(0x4e4f74029d1f40a3a,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1492 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1492

namespace W113Vega13.C00.N1493
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1493
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1493.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2efe1,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040136020104]⟩,⟨2,0x2e0cf,0x110101001112,[.raw 2 0x35ddf57 8 0x134022404013102]⟩,⟨2,60691,0x110101201110,[.raw 2 0x35ddf57 10 0x1300206020106013102]⟩,⟨2,0x1b940,0x1000110121110,[.raw 2 0x1fd7757 21 0x5370a2c0a24021e02190418020d14010f11013602]⟩,⟨2,0x2036e,0x110010000211,[.raw 2 0x35f7ff5 21 0x13902193a05340a2c01270821021d0c1814062311]⟩,⟨2,7090,0x110110200110,[.raw 2 0x35d7fd7 41 0x5ee39029338322e04d82c642b022a11291a2701961e01821d14191418141406a01b013a012f012c06]⟩,⟨2,56206,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020134022404]⟩,⟨2,41712,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x13a0219381937192b181e0c1d021c021b041a0a141810020f7317]⟩,⟨2,0x1c810,0x1001001211001,[.raw 2 0x1f7dd7d 41 0x13a012f012c0605ee39029338322e04d82c642b022a11291a2701961e01821d14191418141406a01b]⟩,⟨2,13332,0x111001020001,[.raw 2 0x357dffd 21 0x1360205370a2c0a24021e02190418020d14010f11]⟩,⟨2,78201,0x111001020011,[.raw 2 0x357dff5 10 0x136020104012c020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1493.length) := [(5456,0,0),(11582,0,1),(10634,0,2),(11402,0,3),(11920,0,4),(11990,0,5),(11019,0,6),(10993,0,7),(10621,0,8),(10810,0,9),(11958,0,10),(11942,0,11),(11733,0,12),(5294,1,1),(12076,1,2),(11372,1,3),(10894,1,4),(10482,1,5),(11805,1,6),(11059,1,7),(12497,1,8),(11656,1,9),(11446,1,10),(11212,1,11),(0x17f533,1,12),(0x16b254,1,29),(0x33e794,1,44),(0x31e7fe,1,54),(0x11100e,1,57),(4844,2,2),(11276,2,3),(12330,2,4),(12681,2,5),(10741,2,6),(10795,2,7),(9768,2,8),(10478,2,9),(12310,2,10),(12480,2,11),(12221,2,12),(5654,3,3),(11390,3,4),(11339,3,5),(11357,3,6),(11343,3,7),(11320,3,8),(11338,3,9),(11346,3,10),(11324,3,11),(11339,3,12),(54210,3,38),(0x225855,3,45),(5452,4,4),(10604,4,5),(11619,4,6),(11493,4,7),(12153,4,8),(11822,4,9),(10704,4,10),(10806,4,11),(10841,4,12),(5009,5,5),(12003,5,6),(11582,5,7),(12902,5,8),(12022,5,9),(10854,5,10),(10450,5,11),(10368,5,12),(5515,6,6),(11276,6,7),(10628,6,8),(11075,6,9),(11507,6,10),(11765,6,11),(11838,6,12),(0x2f940,6,29),(4849,7,7),(11419,7,8),(10989,7,9),(12291,7,10),(13029,7,11),(11100,7,12),(4755,8,8),(10651,8,9),(11801,8,10),(12077,8,11),(12605,8,12),(5420,9,9),(12084,9,10),(12050,9,11),(11745,9,12),(5012,10,10),(10292,10,11),(11263,10,12),(4690,11,11),(11075,11,12),(5255,12,12),(0x1fede8,12,35),(0x2da34,12,52),(0x2cc358,12,54),(0x173cd2,12,55),(0xa16ea,12,57),(0x109072,12,58),(4657,13,39),(47676,13,47),(0x64641,13,55),(0x969b4,13,58),(17220,14,39),(0x317d1,14,44),(0x34e1a,14,55),(0x89d23,15,44),(18336,16,39),(0x1c8c1,16,55),(0x51fee,16,57),(88697,17,44),(34754,18,46),(13088,20,39),(57473,20,43),(27597,20,48),(0x3e868,20,54),(0x308dd,20,57),(2662,21,39),(48533,21,47),(95596,24,36),(41732,24,39),(0x32dd4,24,44),(0x3971d,24,48),(0x2fe91,24,55),(84116,24,58),(28106,25,39),(0x3d390,25,57),(13328,26,39),(0xc229c,26,44),(0xa1e6d,26,57),(0x58108,27,44),(0x18e81,29,35),(0x196ef,29,46),(37275,29,48),(0x4b888,29,50),(0x3cdaa,29,52),(53782,29,54),(27924,30,39),(0x3deac,30,44),(0x57c41,31,44),(0x3d05f,31,55),(0x29908,31,57),(34789,33,39),(0x2b7c8,33,44),(0xb9e95,36,46),(0x124767,36,52),(0x216d04,36,53),(0x1f7ff1,36,54),(49657,39,57),(13257,44,55),(0x5711d,46,47),(0x62d58,46,49),(59076,46,56),(99338,47,53),(0xf2207,47,54),(0xb1542,47,58),(0xe3468,48,54),(0xcbf7b,49,58),(0xb4c4e,53,56),(0x2d7a7,54,58),(0x91866,55,55),(0x5b568,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(320,![26,-13,40,0,-26,-29,11,6,33,26,-37,-19,-19]),(426,![9,-20,28,0,-10,-32,17,25,33,10,-2,-40,-20]),(4164,![2,23,-3,0,2,13,-7,40,-23,4,-23,-30,21])]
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
theorem conclusion : AffineWireTree.Solves t1493 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1493

namespace W113Vega13.C00.N1495
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1495
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1495.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2ec12fc9959e7a20c,0x1000110121100,[.raw 2 0x1fd775f 21 0xa3a05350f2c041902180217020f140f0136020104]⟩,⟨2,0x1fdf0772bfcc92e78,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902013202]⟩,⟨2,0xd5a0d85c8c9e35e4,0x1000110121110,[.raw 2 0x1fd7757 17 0x53a052c02210419021802100a0d013602]⟩,⟨2,0x1041bbe2913d0fbcc,0x110101201110,[.raw 2 0x35ddf57 10 0x1300206020106013102]⟩,⟨2,0x1db32dc0c1ba98ab8,0x110101001112,[.raw 2 0x35ddf57 8 0x134022404013102]⟩,⟨2,0x2cc76de8c6bc5834,0x110120001110,[.raw 2 0x35dff57 26 0x13a020a3919363c353c31192c0226361914170a150a1201dc15]⟩,⟨2,0x129ad8817fb12cb90,0x110101021100,[.raw 2 0x35ddf5f 14 0x13a0136012c0206080131020104]⟩,⟨2,0x9daa7b8257dc7ee8,0x110101021110,[.raw 2 0x35ddf57 14 0x13a0136012c020602010a013102]⟩,⟨2,0x15f28cd37bf15cd48,0x110010002111,[.raw 2 0x35f7fd5 6 0x13702013902]⟩,⟨2,0xd8fceafd9dd6f888,0x110010001211,[.raw 2 0x35f7f75 25 0x1370205390a380f350534282c01270a1d06190218040e1415]⟩,⟨2,0x1919214cd703a1ee4,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13102013a020604]⟩,⟨2,0xc710f5f9f7611d94,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x9c6638851b720f48,0x111001020001,[.raw 2 0x357dffd 17 0x13602053a052c02210419021802100a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1495.length) := [(0x392d8de2be719b990,1,13),(0x6d5fe6c4bca741960,1,16),(0x387724e14d225b520,1,19),(0xc43daff0050b9d910,1,29),(0x4e188afcbaadf49150,12,35),(0x2e1048190ab200df3c,12,47),(0x4e7448bd6fe0f7bae8,12,54),(0xab15d068861e61780,12,55),(0x1cbba7147ad77f04,13,39),(0x48c627a84305678a,14,39),(0x31791957e43d6ad78,14,44),(0x272a7a76cfe4b76b4,14,52),(0x4a82ac8af13c60004,15,44),(0x1335442b3d812b9b4,15,48),(0x7542c338bba75b10,16,39),(0x10cc1e432d871b11e0,16,44),(0x3d6659cf26c7b2f74,16,55),(0x2fd6e4eab9f4d90b0,17,44),(0x19071de9281dd9320,19,55),(0xe893f8fa6b6ad124,20,52),(0x7fc2419093341a334,20,53),(0xd040df1ca156eec,20,56),(0x7fc2419093341a334,20,57),(0x23d424bd5a698ce4,20,58),(0x1ca0e75fc972708b0,22,35),(0x1090cbede9ecbbb8,22,54),(0xb86eb186005f7db4,22,55),(0x8c27944bc8e5165fc,22,58),(0x666c4b26dd0033410,24,44),(0x6455fb9f5ea49e90,25,25),(0x605c17671e5ded60,25,39),(0x7230f9a2540da1f18,26,44),(0x4ea37a3b92d2fdfb8,27,44),(0x713a5e29de26b8b4,28,48),(0x20d3cd79db63aa620,29,29),(0x53cd9f046c994928,29,33),(0x67d0de6ee1a06d300,29,35),(0x4a9bce5ddb4a266a,29,39),(0x60bddd9c0a19b22f8,29,44),(0xac311499ab4cf8d08,29,48),(0x7d1070c07b7a0c864,29,50),(0x1eb300dd86b008020,31,36),(0x4e1279d0e8cd8fd5c,31,53),(0x5809b9a60739d8ac,31,56),(0xcf3df55c6babb76bc,31,58),(0x24b06c728fa37558,33,48),(0x4cbf8229d0b814050,36,46),(0x52777cdd645958d4,36,52),(0x22855e3a2f70479d2c,36,53),(0x10837638fe816f15f4,36,56),(0x99c14a4c3fc08c04,38,48),(0xcd986c905cca275,39,39),(0xf0510114e3617,39,41),(0x2468196684182c8aa,39,44),(0x2f548fcc5336aaa,39,46),(0x14ce14bbf4e2c3f4d,39,50),(0x206dd6580f5923977,39,56),(0xb7359585d3d10642,39,58),(0x108dc2191b6461492,40,57),(0x3b3707f54eb4bbc2,42,52),(0x25d1c36583626602a,43,48),(0x287ef2476edb510ce,44,45),(0x7c0df10c9279a533c,44,55),(0x31e2d6d89fbebd9bc,45,57),(0x46e71c6ba5236ce66,47,48),(0xf910d812cc144d9c4,47,54),(0x1056f8610a73e2f714,48,51),(0x152ac2a62533b17294,48,52),(0x76a2c7c75fe13c41c,48,57),(0x3ed3e00df7b2a7184,48,58),(0x2be63cb523aec2b3a4,49,55),(0x19aa6a5f238c63f848,52,58),(0x64284831e168de7ba,53,56),(0xf7417594f5053d66,53,57),(0x782982b8793a76c38,53,58),(0x50cd5aca2e3edc334,54,57),(0x11aa67f96d6376686,55,55),(0x100df49d6dc9f5f668,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1495 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1495

namespace W113Vega13.C00.N1496
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1496.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x33ef8,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040136020104]⟩,⟨2,25865,0x1000110121110,[.raw 2 0x1fd7757 21 0x5370a2c0a24021e02190418020d14010f11013602]⟩,⟨2,0x241d9,0x110101001112,[.raw 2 0x35ddf57 8 0x134022404013102]⟩,⟨2,46193,0x110101201110,[.raw 2 0x35ddf57 10 0x1300206020106013102]⟩,⟨2,35788,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902013202]⟩,⟨2,35289,0x1000100211100,[.raw 2 0x1fdfd5f 24 0x12c027d38323401c82f082a0729039023321e1e1d03c211]⟩,⟨2,13293,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c024b384b34019632032702261e1d141b141a0a181e0e029315]⟩,⟨2,95144,0x111001020011,[.raw 2 0x357dff5 10 0x136020104012c020704]⟩,⟨2,15464,0x110110201100,[.raw 2 0x35d7f5f 26 0x6438193764304b2d0127042632241e1e1e10029313013a020104]⟩,⟨2,30448,0x110110201110,[.raw 2 0x35d7f57 27 0x19381937192b181e0c1d021c021b041a0a141810020f7317013a02]⟩,⟨2,35561,0x111001020001,[.raw 2 0x357dffd 21 0x1360205370a2c0a24021e02190418020d14010f11]⟩,⟨2,9046,0x110010001211,[.raw 2 0x35f7f75 25 0x13702053a05380f350534232c01270a1d06190418020e1415]⟩,⟨2,90087,0x110010002111,[.raw 2 0x35f7fd5 6 0x13702013902]⟩,⟨2,46095,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020134022404]⟩,⟨2,0x2752f,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x13a0219381937192b181e0c1d021c021b041a0a141810020f7317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1496.length) := [(2723,0,0),(4829,0,1),(5038,0,2),(5515,0,3),(5440,0,4),(4975,0,5),(5055,0,6),(5320,0,7),(4861,0,8),(5450,0,9),(5215,0,10),(4921,0,11),(5490,0,12),(0x1ff9a4,1,1),(4518,1,2),(5281,1,3),(5061,1,4),(5547,1,5),(5150,1,6),(6014,1,7),(6054,1,8),(4587,1,9),(5252,1,10),(5280,1,11),(0x24549a,1,12),(0x15e317,1,29),(2363,2,2),(5999,2,3),(5142,2,4),(5010,2,5),(5301,2,6),(5818,2,7),(5356,2,8),(5352,2,9),(5513,2,10),(4951,2,11),(5150,2,12),(2531,3,3),(4973,3,4),(5205,3,5),(4876,3,6),(5067,3,7),(3481,3,8),(6285,3,9),(5006,3,10),(4704,3,11),(6553,3,12),(0x7ab01,3,43),(0x11d5c5,3,45),(0x10a1e8,3,53),(0xcf8b6,3,56),(2697,4,4),(5315,4,5),(4883,4,6),(5334,4,7),(4853,4,8),(5254,4,9),(4937,4,10),(4949,4,11),(5202,4,12),(2372,5,5),(5732,5,6),(4478,5,7),(6383,5,8),(4445,5,9),(5486,5,10),(5812,5,11),(4580,5,12),(2413,6,6),(5681,6,7),(4754,6,8),(5341,6,9),(4934,6,10),(5000,6,11),(5169,6,12),(1878,7,7),(5290,7,8),(5114,7,9),(5373,7,10),(5623,7,11),(5768,7,12),(2929,8,8),(4123,8,9),(4406,8,10),(5610,8,11),(3814,8,12),(3142,9,9),(5655,9,10),(4735,9,11),(6512,9,12),(2500,10,10),(4944,10,11),(5667,10,12),(2654,11,11),(4415,11,12),(3248,12,12),(0x39a8e4,12,35),(0x6edab,12,52),(91640,12,58),(0x4fbe2,13,58),(0xd5467,14,55),(10114,15,39),(0x35f62,15,44),(0x205e8,15,55),(0xa18b6,16,55),(796,17,39),(22797,18,46),(0x2dd41,18,54),(6352,20,43),(61134,20,53),(18695,21,39),(0x30b2b,22,54),(0x3bc65,22,55),(3470,23,39),(16751,24,39),(0x38e21,24,48),(832,25,39),(0x4b05c,25,56),(6491,26,39),(0x8586d,26,44),(0x2fd2e,27,44),(0x4c96b,29,35),(44352,29,47),(0xf8cc9,29,48),(0x50b6f,29,50),(86423,29,52),(0x3751e,29,54),(93814,29,57),(8585,30,39),(0x2f975,30,44),(7781,32,39),(33361,35,39),(0x1c6dc,35,55),(90867,36,43),(0x127ff8,36,52),(0x2604b4,36,53),(0x26d2bf,36,54),(0xaf904,36,56),(38680,39,43),(17963,39,53),(50028,40,44),(13364,42,44),(0x154b56,43,44),(0xa9fa8,43,55),(0x75e2c,44,45),(0x642de,44,53),(0x266f9,44,56),(46136,45,46),(0x3f2e1,45,52),(0xa84ba,45,57),(0x1b05a,46,55),(0x1b2e7,46,56),(42451,47,52),(0x11befc,47,54),(0xe779a,49,58),(0x7c178,52,57),(0x911d6,53,56),(0xb007f,54,58),(0x1e961,55,55),(0xddd73,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(70184,![2,-1,4,-1,-2,-3,2,1,3,2,-3,-3,-2]),(332,![4,38,37,-40,-7,11,-8,-32,-26,5,-18,6,21]),(148,![9,-16,7,28,1,-17,1,2,-36,34,10,-16,40]),(0x21901,![0,1,0,1,1,-3,2,-4,2,-1,2,2,1]),(311,![1,12,3,15,10,-33,24,-40,22,-7,17,17,9])]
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
theorem conclusion : AffineWireTree.Solves t1496 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1496

namespace W113Vega13.C00.N1499
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1499
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1499.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xc7d1534f112e313499bf66,0x1001102111000,[.raw 2 0x1f5f57f 10 0x137012f012c06013202]⟩,⟨2,0x15e986cb0557da2acb57ffc,0x110101001112,[.raw 2 0x35ddf57 8 0x134022404013102]⟩,⟨2,0x5f1129349c6485cc7fcf26,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x137020132012f012c06]⟩,⟨2,0x13c18a3c1cf371213f948e,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,0x386966e55a066bef74c012,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020539053805320531052f021e041d021a020d0f13]⟩,⟨2,0x5844e655288e055439c054,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c020f3819360a3428320a2f01270a23021d121b0a1a020e5f17]⟩,⟨2,0x100b6058d071c6a09f375e2,0x110101020001,[.raw 2 0x35ddffd 14 0x1360224040138012f012c020108]⟩,⟨2,0x5b05b0f4178328f3b19862,0x110101020011,[.raw 2 0x35ddff5 14 0x13602240201060138012f012c06]⟩,⟨2,0x8bf1367fc3f6685e88f4,0x110101201100,[.raw 2 0x35ddf5f 33 0x373937373735373401b930372c032710201e1f2c190815081201e1190131020104]⟩,⟨2,0x447a85d8995ae952916a48,0x110101001211,[.raw 2 0x35ddf75 8 0x134022404013802]⟩,⟨2,0xed7093f90d2e4ee5e0a208,0x1020110101110,[.raw 2 0x1fd7757 21 0x5390532052c0a2402190216041402100f11013602]⟩,⟨2,0x975e58f8d61f5f349f0512,0x1001010121100,[.raw 2 0x1f7775f 14 0x138012f012c0601360224020106]⟩,⟨2,0x96bfd09baeafea18da1046,0x110210001111,[.raw 2 0x35f7f55 8 0x12d020104013702]⟩,⟨2,0x4134fa88ab2a89498a26bc,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020134022404]⟩,⟨2,0x482626bd2a3316d293600,0x1001010120001,[.raw 2 0x1f777fd 25 0x131022339193805340a320a2c01271221021d021846013c15]⟩,⟨2,0x13e5b229acb91ef626e724,0x121001010001,[.raw 2 0x377ddfd 21 0x1360205390532052c0a2402190216041402100f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1499.length) := [(0x28f8aa7b9b904036d611a60,1,13),(0x2238efe38da399eb475efe8,1,14),(0x67a9c72e69965870825594,3,24),(0x1e19da62d44bb2053c9a17c,11,26),(0x3c16201ed675f15006824f4,12,13),(0x1d9ecb1ba7719ac9d086a9c,12,16),(0xa4aad541773c4e3c963580,12,18),(0x306f5332a8696e783627b24,12,22),(0x10b47b396f299ea9e27122c,12,26),(0x33b2e5149e60c69c42b4c60,12,35),(0x1743ea45958c2526b60a6,13,39),(0x7bf8e6728b5b2e113c9b20,14,19),(0x295e28370300e18868b81a2,14,43),(0x1bea51031be1df218cedb04,14,47),(0x4818560900f2ce0a70e492,14,52),(0x16d86ddb098ffe702d54c,15,39),(0xec85203d32da2d3190ac,16,16),(0x39e028f24ca5c2dc4999b64,16,35),(0x6dec3ee293674f652efb6e,16,43),(0x3e28e3a0a1f794f7df5e83a,16,44),(0xea166b06dea8c1dae7f5e0,16,47),(0x1cec4bcdc090b6e58625ada,16,52),(0x31df3cdd914c3dd218fa45c,17,44),(0x6990895c82a132ccf18170,18,22),(0x6694b496400dbd863d2b60,18,48),(0x1441d1adc36c3f28c2958ec,18,49),(0x3e4c439c5f5aad9183d5610,18,57),(0x6a752cb279ec39d0591e234,19,35),(0x32f65345e97d0cafb80c10a,20,48),(0x3345d3af799d41fa9fa618c,20,53),(0x2456759c7bc79ee1038ee92,20,57),(0x7df48989e66a13fc0918c,21,39),(0xdc71dd533fb25e9c28bb14,22,44),(0x2ad580e5a95bf15f790cf7c,22,49),(0x32c8dac89e630bfc5663444,23,48),(0x138601fcf64dfc6f8cc4a3e,23,57),(0x24561acdafcd8bd1523234,24,39),(0x327e3fe18cdb9bd4c3a6d9c,24,43),(0x224e3056c75740832a5187a,24,47),(0x97c7f79302aca2d3fc8ad6,24,52),(0x6259d518278f7216810be4,25,29),(0x22eb9303cf21f8791a5448,25,39),(0x65f4d2743c06ca9f2ea6afa,25,49),(0x13467f872f9d483693343c,26,39),(0x41cd3e639a265ee3dcf8f8,26,44),(0x946dea5ae652d26fc85272,28,57),(0xcb5c505bef2bd8c7c10874,29,29),(0x71bbd16718e385e8cdd130,29,35),(0x403916f2670f711f91c00a6,29,48),(0x387d9a64751232b041ef780,29,50),(0xf14fddf2bf46704e97623e,29,52),(0x118192bfc092ad3f2e22e4a,29,55),(0x67ee738771a06d3c10c40a,29,57),(0x1ead5df3913fe3a209723f8,30,36),(0x249a973d4e4e1312e1a640,31,31),(0x14e1b221239dd26a3196908,31,53),(0x6add5403d173d99563c3e8,31,57),(0xa75e7c76ee844b34e7ba738,35,45),(0x7776d024363f98663eec974,36,46),(0x8e88906b4991d10253b2,39,41),(0x4b32c7740a6000e26c5c9,39,42),(0x1543688e6d5d7f044714f2,39,44),(0x1313455885b2721b9df281,39,49),(0x1c4081cdce3aa4fb48bca,39,56),(0x2eb7cc2c31812f2aa803f,40,47),(0x17774fdcb98f0d11e775fd,40,48),(0x3c17fe1da4ba3abe55c617,40,57),(0xabc712f29d629ab481575,42,48),(0x2654ad671a18dc306f8186,42,57),(0x293c75a82306f7d80e568fc,43,43),(0xbbabed3a0a06602668af9e,43,45),(0x785041b89282bea9083825,45,52),(0x2f3a72535a0fda427914562,45,53),(0x286aa80d887396f80a91b2b,47,53),(0x3bc14b0aa669a1dbaf03694,49,49),(0x3875a0a5c9603e7aec62d4a,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1499 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1499

namespace W113Vega13.C00.N1501
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1501
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1501.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x7e41bad1e38ddba8f7ce6,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02053805320a2f052e052b041d0219040d0a071413]⟩,⟨2,0xc66b765c9ced387a7e828,0x1000100211100,[.raw 2 0x1fdfd5f 31 0x12c0219391935643132307d2f032a0129012701c823281e321d141901fa19]⟩,⟨2,0xfa503c56f4d0769442834,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201300206020106]⟩,⟨2,0x52d9c1b84ecebd4011082,0x110101020001,[.raw 2 0x35ddffd 14 0x1360224040138012f012c020108]⟩,⟨2,0x5aff185726593c2ea9458,0x110101010002,[.raw 2 0x35dddff 12 0x1360224040139012f012c06]⟩,⟨2,0xa83a7a055f6abfddf82fe,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13a020130020704]⟩,⟨2,0x1a59fd3c4ce2a17b2fcb6,0x1001010211001,[.raw 2 0x1f77d7d 16 0x131012f012c06013701320130020108]⟩,⟨2,0x18ccf8be2047dd5092202,0x1001010110200,[.raw 2 0x1f775ff 8 0x138020134022404]⟩,⟨2,0x6ced1496af8bb12402524,0x1001010121110,[.raw 2 0x1f77757 14 0x138012f012c0201080136022404]⟩,⟨2,0x41dbb0bfce4af3ff2504,0x1101001020011,[.raw 2 0x177dff5 8 0x13a02012e020704]⟩,⟨2,0x1eeef784b48c1a72812c,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x137020132012f012c06]⟩,⟨2,0x141337f23e86fcf7a0914,0x110100201110,[.raw 2 0x35dff57 30 0x13002010432380a3719363c35192c022836191417041606150a1201d217]⟩,⟨2,0x2897e817fc7b3a0a9933c,0x1001010121100,[.raw 2 0x1f7775f 14 0x138012f012c0601360224020106]⟩,⟨2,0x4560441efefd63c34cc76,0x110101001211,[.raw 2 0x35ddf75 8 0x134022404013802]⟩,⟨2,0xb4a79d1df50e1b4950c60,0x110101001112,[.raw 2 0x35ddf57 8 0x134022404013102]⟩,⟨2,0x25157c68f06cffe4b95a8,0x110101201110,[.raw 2 0x35ddf57 10 0x1300206020106013102]⟩,⟨2,0x52218822dae8ba416d370,0x10110121100,[.raw 2 0x3dd775f 8 0x12e020704013a02]⟩,⟨2,0xaa0bc8d0fa2ac9690404,0x110101200110,[.raw 2 0x35ddfd7 16 0x137013201300201080131012f012c06]⟩,⟨2,0x26396c974a2c92b7474c2,0x210100101100,[.raw 2 0x3ddf75f 8 0x13002013a020704]⟩,⟨2,0x2602515d8bb6b2e5975e8,0x110012000111,[.raw 2 0x35f7fd5 10 0x132020137012f012c06]⟩,⟨2,0x999b92f5fff8a53fa78,0x1001010101112,[.raw 2 0x1f77757 12 0x139012f012c060136022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1501.length) := [(0x11c5cb4f4b246e5e8aa36c,1,39),(0xcf8e9d1d439180ea75b76,3,38),(0x1249c95ceb98c569ad2660,13,22),(0xb27391fdbeebe93186de6,13,44),(0xf0859fdc5e527d985b13a,13,48),(0x602d0296027598af65f82,13,55),(0x2850beaac4f9a37da63328,13,58),(0x309d9d8621bdab7b075c4,14,20),(0x1d9009d0928ad6737c03a,15,44),(0x2d98ccbab3953586bcff0,15,48),(0xd2fa1b69da2f31ed69e9e,16,52),(0x55153d2718da7b32bd4c4,16,58),(0xabb022768afad2af49ce4,17,44),(0xd9014bb0f0b5442820262,17,58),(0xb14d1be2b2504ff733abc,20,52),(0x114b2bffb4cc945fdd7834,20,53),(0x38de19496bbfdb12dccc,21,29),(0x3b8eb47308a0b9ee00940,21,47),(0x136ef3390f7bb25d66ed8,22,22),(0x2d879adb80d1abb447d014,22,44),(0x1a2dac8b0f26d255a808cc,22,45),(0x1921489612b5ffb85d9ba4,22,58),(0xaf2430f6287cbaf8517b8,23,54),(0xcf1f4b8de7ded2ceac0e,24,39),(0x451031c73cc496900cca8,25,25),(0x483f2a514d0ff38cdba,25,39),(0x6e0260ba2408c5731c804,25,47),(0x11cc3f7367fa7122c9bc34,25,48),(0x19b65c149a1382daefeeda,25,49),(0xbc984be013d4c3f63e390,26,48),(0x6565a190bfdc9791c4884,26,57),(0x4890d3d6e974f163f8c28,29,29),(0xf3b8e25f92b18b8009c4,29,39),(0xe1f5c9d1357e69424f272,29,46),(0x110d47d55cdcb0d3665a32,29,51),(0x359502f7b95ab496e380e,29,53),(0x283f2541e93a01cf464584,29,55),(0x108670855f5102c8d2422,30,39),(0x86d3795f67369299cdeb8,30,48),(0x103ec98378332dbdff97ae,30,57),(0x7142355b8ce31ab8fdb4c,31,31),(0x139b295121c510c4bc6170,31,47),(0x732570ed9f6aced39760a,31,48),(0x337893f51f408c29a41c4,31,53),(0x377cb9876b35f303faca58,32,36),(0x363bc96fe30accacf2f3c,32,58),(0x1d20f6a6e6a3d11d135fd4,33,48),(0xad155d01b8c9a174d9fc6,33,58),(0xa9ee39d09551984895d7a,36,38),(0x2ea32df8dec17ab7577db,38,47),(0x5e338de705eb47570e187,38,48),(0x2380ea6c86d95a64ff8dd,38,55),(0x68c87037cfdbb198540a,39,43),(0x29210f9cdff2824dd2841,39,46),(0x47bda774f6975e008b93a,39,50),(0xabc242f1854d9d887085,39,52),(0x367b16ee965c4a9e89106,39,55),(0x483b361d13d5e245b9a72,39,56),(0xd5597c666fa6fbdca257,40,47),(0x19c5a4b088d06689b66ed,40,49),(0x182796c883290ed03eb55,40,54),(0x22da751912af20c73a32e,41,47),(0x18272857c2cd6fda3af86,41,53),(0xd635e895f02e0c43b353,41,55),(0xb22a1ca45ab48e558111,42,46),(0x142189a8b18ceb023b4d7,42,47),(0x1a136ee6c4ff754b1b410a,43,43),(0x6271dc681aa3d41c4bd1c,43,57),(0x55999c9b8b919700dabc0,45,53),(0x319ec5b4a304b96b7f2774,56,57),(0x3b6a6e15b524b7322adc4d,58,58)]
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
theorem conclusion : AffineWireTree.Solves t1501 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1501

namespace W113Vega13.C00.N1502
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1502
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1502.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x5ff9ab67bd3cc8de4c,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c02053a0a3805320f2f052e0a2b021f061d0419080d1e15]⟩,⟨2,0x15d40e32b40f8d6bdc,0x1000100211100,[.raw 2 0x1fdfd5f 31 0x12c0219391935643132307d2f032a0129012701c823281e321d141901fa19]⟩,⟨2,0x38008e4ba0b7dd0fe4,0x1020110101100,[.raw 2 0x1fd775f 10 0x13a020c040136020104]⟩,⟨2,0x8cd627f42edddc6442,0x20110101100,[.raw 2 0x3fd775f 10 0x13a020136020c020106]⟩,⟨2,0x1d8610fa70df5862be,0x110101020001,[.raw 2 0x35ddffd 14 0x1360224040138012f012c020108]⟩,⟨2,0x109e786272372d67ec,0x1000102110100,[.raw 2 0x1fdf5df 10 0x1370132012c06012f02]⟩,⟨2,0x28762b86db4541656,0x1000120110100,[.raw 2 0x1fdf5df 8 0x138022404012f02]⟩,⟨2,0x25cf9bc816a2da4ea6,0x110101020011,[.raw 2 0x35ddff5 14 0x13602240201060138012f012c06]⟩,⟨2,0x10c6fdd5b732599b58,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x137020132012f012c06]⟩,⟨2,0xf8a06d12bb920659c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x137012f012c06013202]⟩,⟨2,0x1daef645ba17a4275a,0x1001010211001,[.raw 2 0x1f77d7d 16 0x131012f012c06013701320130020108]⟩,⟨2,0x4a3563b9f4de36d1b4,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020134022404]⟩,⟨2,0x19cc2dc9bbefa807f4,0x1001010121100,[.raw 2 0x1f7775f 14 0x138012f012c0601360224020106]⟩,⟨2,0xbeb81c67a3ee4b90,0x121001010011,[.raw 2 0x377ddf5 10 0x136020104013a020c04]⟩,⟨2,0x21d7284701fe930b80,0x110101001211,[.raw 2 0x35ddf75 8 0x134022404013802]⟩,⟨2,0x225df7a51d1629069e,0x110101001112,[.raw 2 0x35ddf57 8 0x134022404013102]⟩,⟨2,0x1fd8b5262ffdae35c,0x110101010002,[.raw 2 0x35dddff 12 0x1360224040139012f012c06]⟩,⟨2,0x25cba63c5533e198ce,0x110012000111,[.raw 2 0x35f7fd5 10 0x132020137012f012c06]⟩,⟨2,0x1a611602069384fb70,0x110210001111,[.raw 2 0x35f7f55 8 0x12d020104013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1502.length) := [(0x1328773a0bef4da6948,1,31),(0x152d6f52fa0c7112f8,3,38),(0x19e66273e1ebc35c294,12,13),(0xb7f14581872c2eef18,12,14),(0xd1b908265f7de26242,13,44),(0x6bf569f9cf4dd07d48,13,47),(0x231e052a25a73c1a6c,14,14),(0xc36759eadcdef456b6,14,44),(0xc8096f735a2c6cd5a,14,47),(0x6256faf4f31f528f9e,15,44),(0x1095860e7454e1e06ac,16,35),(0x45170424b90dd1cee6,16,44),(0xb9188290e9002b08ee,16,52),(0x20e988fb86120c06f12,17,44),(0xb51ad94ea9fb9c386,18,58),(0x5de2ab19f15d45e2,19,39),(0x16a35b29d53f73870c,19,43),(0xb51ad94ea9fb9c386,20,43),(0x6d6a894fa9976f54e,21,47),(0x456c3b314c7ebf5fac,22,44),(0x36e17bb2b117a0c76a,23,48),(0x1941b938b2080077e28,24,35),(0x102f3ea88fb21bfe8c,24,47),(0x1e521a7a91d098c89a6,24,48),(0x55ef39223379d7f4f4,25,25),(0x9b1b471fc9f2f3376,25,39),(0xb79fbbb1b31cf91e62,25,43),(0x8b1de5c34a483ad862,25,47),(0x459ca8e8ceefc68734,25,49),(0x33ce196259663bc26a,25,58),(0x47799f605ed9a38592,26,47),(0x467ec982bfdc5b91b0,29,29),(0x9d72e948be4f5170c,29,33),(0xa2cd620e4dcd39da0,29,39),(0x787ff4ba6f17039872,29,43),(0x3251b7a3522b4279ba,29,44),(0x46d0e356adddb518be,29,52),(0xc7affbe8dede00a0cc,29,54),(0x1675d14ffd549755c8,30,36),(0x1233f420268dfd4a72a,30,48),(0x96cc33c932db2befee,31,52),(0x5beabb59bd92930dc,32,39),(0x879372b6430107eb354,35,36),(0x7db94946e1268176c,35,39),(0x2893309455daab8dd54,35,45),(0x5a65511c87f3a5ca8a2,35,49),(0x333c8e746bffb17bce8,36,46),(0x3ba069d55a9b4c73b6,36,52),(0x381c642a160bb2e6062,36,58),(0x1ce21d1523901025d6,38,47),(0x6451180c2700abc8,39,39),(0xb94c8b3af0deaa85c,39,43),(0x17577e556678b6b351,39,50),(0x12bb03072c1071ca,39,52),(0x401ba23076d251bc2,39,55),(0x12f51f8e344ae19243,39,56),(0xfc795442e83724022,39,57),(0xf9d085bf017ef91fc,40,47),(0x349e22c5d71bb2b67,40,48),(0x830e8bcccd9cb355c,42,47),(0x42ac12359e7ac773c,43,48),(0x21bd448146b7717a08,43,55),(0x17138003e2ee31f6a12,43,57),(0xa2939fd6eea002a8a,45,52),(0x7e210ab1eaeee0889d,45,53),(0xa8600546c2275f4f40,48,51),(0x12e65af6e5c3218e8ea,48,55),(0x3cc3250bef064d48da,48,58),(0x3d6685182f97daa847,53,57),(0x18724183181cbd8ef3f,55,55),(0x187958c3bf18f9b48c3,55,58),(0x1c854b6ebcbdc4b8ccd,56,57),(0x19e9cd7a6ebf2193824,57,58)]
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
theorem conclusion : AffineWireTree.Solves t1502 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1502

namespace W113Vega13.C00.N1503
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1503
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1503.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x5d839622ae10a72ce9ee,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x6c3b1da5a8707e6102c2,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201360207020106]⟩,⟨2,0x93faeccd53d5cb941a04,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x12c0219327d3132307d2f042a012701c823281e321d141901fa15]⟩,⟨2,0x49bc784ca44f3c42a310,0x111001020011,[.raw 2 0x357dff5 10 0x136020104012c020704]⟩,⟨2,0x21ec048b8d92c5350b3c,0x110101001102,[.raw 2 0x35ddf5f 19 0x138013701350134012d012c020d0131020104]⟩,⟨2,0x76f237a962d5aecf03b0,0x110101001112,[.raw 2 0x35ddf57 21 0x23381e340532232c012a0a210a1f021b5a11013102]⟩,⟨2,0x5697eb63e0e6e47a1978,0x111001020001,[.raw 2 0x357dffd 10 0x13602012c0207020106]⟩,⟨2,0x2c084a0e8d3a8d70ada,0x110101201110,[.raw 2 0x35ddf57 27 0x5380534053214300f2c01270a230621041e041d08192317013102]⟩,⟨2,0x337d1500da19616a1524,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020a380537053505310a23021902150414020d0f13]⟩,⟨2,0x7236f64fdf22dc05924,0x111011020011,[.raw 2 0x3575ff5 10 0x1360207020106012c02]⟩,⟨2,0x616d9bfeb61d09a7bb6a,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x94bf29f99d394ff3bdd8,0x1001010210001,[.raw 2 0x1f77dfd 27 0x1310205380534053214300f2c01270a230621041e041d08192317]⟩,⟨2,0x7a624deed76c40c8b282,0x110101001012,[.raw 2 0x35ddf77 23 0x1380205350a31052c052b021d021a02180215020e0f13]⟩,⟨2,0x36ca43878243f215de96,0x111011200011,[.raw 2 0x3575ff5 27 0x19327d3132307d2f042a012701c823281e321d141901fa15012c02]⟩,⟨2,0x39873fdd803df6a617fa,0x110012001111,[.raw 2 0x35f7f55 10 0x132012f012c06013702]⟩,⟨2,0x20bbe2bf30fb880960e,0x110012000111,[.raw 2 0x35f7fd5 10 0x132020137012f012c06]⟩,⟨2,0xf83e57f61b753e96c68,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1503.length) := [(0x5afc654ef1a895e3cc0,3,13),(0xa276799722836f4f6df4,13,13),(0x8bbd7192e4b65776e57c,13,16),(0x2df0636cc915e689d1a3c,13,35),(0x3e1ec5cb6cd194838c444,13,44),(0xda9914d4837a7386e808,13,54),(0xb5c1e21c9fe5e3371de4,13,56),(0x20bbfc55a7c3f7ae2bbc,14,14),(0xf0f616d362069a56e634,14,35),(0x142026a0fe42b0a9e7a4,14,50),(0x18bf0f9fb25aa365558ba,14,52),(0x910c19bc7de74fafb842,15,48),(0xac15947a4fa45e995098,15,56),(0x2d027398cad24b69c2f00,16,35),(0xb130b40c120922fada9a,16,43),(0x82c95f39c10b68e40f6a,16,47),(0xbd2007f0b9298f94c8f0,16,52),(0x62e86997443c47491eac,16,53),(0x83d09d8b991704089db4,17,43),(0x424905b40042d0b28222,19,43),(0x13003ff3f15552937eb8,20,22),(0x1e486251ce3e3243810,20,25),(0xef99451093625981ebaa,20,47),(0xc619a33f9959d4bb1fd6,20,48),(0xad503f5c931f88cf6988,20,53),(0x4bc758debecb4c29ed4,22,22),(0x78a6e91aa9b4a146db24,24,24),(0x5332eb8b678587dbae2c,24,27),(0x17cfa0e651e3c72d28a8,24,29),(0x1cd661eae150235741aa,24,39),(0x68b7dc452217314986c4,24,43),(0xe15e42166a8a2ba00c0e,24,47),(0x3561ea379511d790598e,24,48),(0x93c2fc4f0256910e80bc,24,53),(0xa8f042e21a0ca845ccc4,25,25),(0x102a8c1603c7708d395a8,25,29),(0x121f9e34a45e045ac9c0,25,39),(0xfe8bb1158b1b9f7da1e,25,42),(0xfac4ae3f22bc86779512,25,49),(0x1403b3aca3f714b44f1ce,26,56),(0x31bd62b0d314a5349bb4,27,29),(0x39abe817c2190e356032,27,56),(0x7b531edf9bfb53e92318,29,29),(0x95a70f9c93a826c30618,29,30),(0x1ddcddbfbd4dfe3f96e2,29,39),(0x162e9de7a063c38faa0c,29,43),(0x4e944a8566884c033584,29,52),(0x29c400b383da26a76e8c,29,55),(0x28a304bf509833c1cd88a,29,56),(0xbb91c21783a2beb36f30,30,56),(0x14d902328363f508323dc,31,45),(0xb819ba787492f0a95374,31,56),(0x211dc407acdf5482cf310,33,48),(0xdfbcce133c898742b64,38,48),(0x1b8175d3afb37a498009,38,49),(0x72bf5dc3698e72b2b17e,38,56),(0x34470d3bfc60a2b511c,39,39),(0xd74488444f5163ee5a6,39,43),(0x743f218ba4f6092d45c9,39,44),(0x106469957294d5e23c81,39,46),(0x657b3817f0603170f13b,39,50),(0x14632b0fbd67cb4350f1,39,55),(0xeec36179d07538e76e7,40,47),(0x1549b051849f12f9b96f,40,54),(0xc013010a65b92cf111f,41,47),(0x2030568aec966e7c46ab,41,53),(0x6a0e6f8666d14dea69d,42,46),(0x4d62cbc3a97be77b353,42,50),(0x127b7b3298df6945dfe0,42,53),(0x452d56a885ae486cac85a,43,44),(0x67c1c686527213e8eace,44,52),(0x176909ba3b28211eae696,44,54),(0x18e5d683cf74f7589e768,46,49),(0x34069048f2ad360468f9f,46,55),(0x1e89b633f77c2bf832a8a,47,56)]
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
theorem conclusion : AffineWireTree.Solves t1503 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1503

namespace W113Vega13.C00.N1506
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1506
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1506.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,17202,0x1000200111100,[.raw 2 0x1fff55f 23 0x12c0214360f350f310a2f0a2d0127121d021902172313]⟩,⟨2,0x57143,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c020538053505320a23021d021b02180214020e0f13]⟩,⟨2,0x311fe,0x1000110201110,[.raw 2 0x1fd7f57 26 0x1360219384b3519344b31192e4b2c0228032701c8233c1d7d15]⟩,⟨2,38555,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,23695,0x111001210001,[.raw 2 0x357ddfd 26 0x19384b3519344b31192e4b2c0228032701c8233c1d7d15013602]⟩,⟨2,78220,0x110101201110,[.raw 2 0x35ddf57 31 0x14370a3405320f30052e052c012714240a230421021d061528012d1b013102]⟩,⟨2,0x37287,0x110101001112,[.raw 2 0x35ddf57 8 0x134022404013102]⟩,⟨2,58511,0x100101211000,[.raw 2 0x37ddd7f 21 0x1370205360531052e0a22021d02160215040e0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1506.length) := [(9710,0,0),(21440,0,1),(20318,0,2),(21270,0,3),(21372,0,4),(20725,0,5),(20143,0,6),(21615,0,7),(20620,0,8),(20512,0,9),(21445,0,10),(21286,0,11),(21120,0,12),(10080,1,1),(20850,1,2),(20372,1,3),(20140,1,4),(21473,1,5),(21217,1,6),(20489,1,7),(20876,1,8),(21236,1,9),(20211,1,10),(20358,1,11),(20556,1,12),(10143,2,2),(20910,2,3),(21502,2,4),(20665,2,5),(20443,2,6),(21281,2,7),(20947,2,8),(20865,2,9),(20997,2,10),(20626,2,11),(20232,2,12),(10646,3,3),(20836,3,4),(20397,3,5),(21063,3,6),(20487,3,7),(20487,3,8),(20693,3,9),(21185,3,10),(21022,3,11),(21464,3,12),(9814,4,4),(21057,4,5),(21600,4,6),(20282,4,7),(20907,4,8),(21363,4,9),(20555,4,10),(20635,4,11),(21223,4,12),(10407,5,5),(20392,5,6),(20750,5,7),(20632,5,8),(20210,5,9),(20606,5,10),(21055,5,11),(20671,5,12),(10118,6,6),(21325,6,7),(20779,6,8),(20544,6,9),(21250,6,10),(20921,6,11),(20632,6,12),(10062,7,7),(20739,7,8),(20820,7,9),(20460,7,10),(20800,7,11),(21007,7,12),(10465,8,8),(20701,8,9),(20647,8,10),(20796,8,11),(20568,8,12),(10167,9,9),(20991,9,10),(21149,9,11),(20873,9,12),(10482,10,10),(20767,10,11),(0x1871b3,10,12),(10201,11,11),(20699,11,12),(10425,12,12),(0x37f7c,12,22),(0xcf570,12,35),(0x479488,12,46),(0x1c2832,12,52),(0x487fb9,12,53),(0x15ea3b,12,56),(49355,13,22),(21938,13,39),(0xf918d,13,44),(0x1a754,13,47),(0x2b52c,13,56),(14020,16,39),(0x7a773,16,44),(0x2b036,16,56),(139,17,39),(4827,18,39),(15116,20,46),(0x636a8,20,48),(0x18ce7,20,55),(60791,22,24),(0x1b676,22,48),(5254,22,53),(6016,23,29),(0x3c9cc,23,48),(3703,24,39),(75920,24,44),(0xd5e1c,24,48),(0x53204,24,51),(5721,25,49),(0x5e8a5,27,48),(13394,29,29),(0x13ed5d,29,36),(13055,29,39),(0x2f0e9,29,46),(0x40e40,29,47),(0x72de7,29,51),(0x96e3f,29,52),(0x7ca69,29,53),(0x85fd1,29,55),(68365,29,56),(18035,31,39),(0x59f90,31,48),(0x54781,31,56),(19181,33,39),(0x1b6ec,36,39),(0x37f253,36,46),(0x5a4644,36,53),(0xc3afc,36,56),(9771,38,47),(12471,38,51),(1589,39,39),(6099,39,51),(6199,39,55),(64505,39,56),(16947,40,47),(0x14d697,44,45),(0x9f172,44,46),(0x22794f,44,55),(0x181838,44,56),(0x1cfb9,45,46),(0x1f15a,45,48),(0x3d47a,45,52),(0x112a63,45,56),(0x124861,46,48),(0x1ba0e,46,51),(0x3623a,47,48),(0xa2c2e,47,49),(0x2c0b4f,47,53),(0x617ad,48,51),(0x1e3fcd,48,52),(0x1b0140,48,53),(0x1cc626,49,51),(0x10744a,51,55),(0x7080f,51,56),(0xa8b80,53,54),(23789,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(9,![39,-39,24,-7,-40,11,36,-24,14,32,-20,-24,-6]),(442,![16,21,30,-20,-15,-13,8,-33,-19,-35,-9,33,40]),(818,![11,-21,1,40,8,-25,9,0,-8,8,31,3,27]),(990,![5,-32,23,-12,-11,-10,25,-3,34,40,-15,-34,-37]),(0x1c3be,![1,4,2,2,0,-3,-1,0,1,-1,1,-2,-1]),(1810,![12,40,24,20,-3,-28,-15,-1,14,-6,6,-16,-7])]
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
theorem conclusion : AffineWireTree.Solves t1506 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1506

namespace W113Vega13.C00.N1509
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1509
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1509.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x29109,0x1000100121100,[.raw 2 0x1fdf75f 30 0x12c02283a19372335322f412e052d0c1f1c1d081a12190c18340d01a019]⟩,⟨2,0x3904c,0x1000100111200,[.raw 2 0x1fdf57f 33 0x12c02783a783501d2345a321e2f3c2e01266a1b0a1a18191a181815480d04f11b]⟩,⟨2,30722,0x1201010100110,[.raw 2 0x1f777d7 8 0x13a020c04013302]⟩,⟨2,0x1c42f,0x110101001112,[.raw 2 0x35ddf57 13 0x1390136013401330209013102]⟩,⟨2,86300,0x210101011001,[.raw 2 0x3dddd7d 8 0x13302013a020c04]⟩,⟨2,43034,0x110101000112,[.raw 2 0x35ddfd7 10 0x139020131012f012c06]⟩,⟨2,0x1db10,0x110101201110,[.raw 2 0x35ddf57 27 0xa390a3705360530052e012714230621021d021902161e17013102]⟩,⟨2,0x202e2,0x1010110200100,[.raw 2 0x1dd7fdf 12 0x13802013701340131020108]⟩,⟨2,69009,0x100101211000,[.raw 2 0x37ddd7f 32 0x13702233a233923382331192e232c02290e1d0a1a34160e15140e040d01be1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1509.length) := [(3941,0,0),(7022,0,1),(7051,0,2),(6837,0,3),(7867,0,4),(6996,0,5),(7043,0,6),(6940,0,7),(6834,0,8),(7020,0,9),(6902,0,10),(6981,0,11),(7003,0,12),(3536,1,1),(7615,1,2),(6913,1,3),(6745,1,4),(6730,1,5),(8135,1,6),(6820,1,7),(7672,1,8),(6454,1,9),(7672,1,10),(7017,1,11),(0x48a083,1,12),(44836,1,39),(4025,2,2),(6858,2,3),(6753,2,4),(6809,2,5),(7622,2,6),(6573,2,7),(7838,2,8),(7002,2,9),(6939,2,10),(7246,2,11),(6722,2,12),(4129,3,3),(7199,3,4),(6679,3,5),(6980,3,6),(7775,3,7),(7452,3,8),(6984,3,9),(8035,3,10),(7074,3,11),(7542,3,12),(0xfd16d,3,44),(0x83e41,3,45),(0x3342a0,3,58),(4008,4,4),(6858,4,5),(7068,4,6),(7080,4,7),(6811,4,8),(6865,4,9),(7345,4,10),(6818,4,11),(7395,4,12),(3953,5,5),(7611,5,6),(7284,5,7),(6435,5,8),(7067,5,9),(7092,5,10),(7375,5,11),(8025,5,12),(3031,6,6),(7013,6,7),(7393,6,8),(8309,6,9),(6063,6,10),(7384,6,11),(5802,6,12),(0x180d51,6,48),(0x6af86,6,54),(4015,7,7),(6979,7,8),(7163,7,9),(7528,7,10),(7229,7,11),(7299,7,12),(4130,8,8),(6966,8,9),(7566,8,10),(6963,8,11),(6644,8,12),(0xfe449,8,55),(3110,9,9),(7984,9,10),(7121,9,11),(8530,9,12),(3546,10,10),(7211,10,11),(6301,10,12),(3636,11,11),(7642,11,12),(3243,12,12),(0x1e7b95,12,44),(0x2bd0f3,12,46),(0x2938ef,12,47),(0xd44e7,12,50),(0x15d32e,12,52),(0x12f283,12,55),(0x1886a6,12,58),(6044,13,48),(0x1af90,13,54),(0x51097,13,55),(16119,14,39),(0x3f6d6,14,44),(0x2e0e0,16,44),(29044,16,55),(0x32e14,18,58),(81,19,39),(60903,22,58),(24653,24,29),(0xbabbc,24,48),(83263,24,54),(0x4c905,24,55),(3494,25,39),(35007,25,45),(0x4c8df,29,29),(18563,29,39),(0x4256b,29,44),(0xf941d,29,46),(0x83924,29,52),(0x1214e8,29,53),(0x10c5de,29,54),(0xd075c,29,55),(0x544bc,29,58),(11171,31,39),(10948,33,39),(34027,33,55),(11690,35,39),(0x9822c,36,46),(0x166328,36,47),(0x2ce8f6,36,52),(0x259b0,36,55),(1297,39,39),(3386,39,47),(11661,39,52),(27987,39,55),(11412,39,57),(0x1229e1,44,44),(0x8c155,44,45),(0xc5349,44,54),(0xbceec,44,55),(0x84a40,45,52),(0x16a9ef,46,48),(0x295830,46,54),(0xb5d20,47,48),(0x472e9,47,58),(0x6088a,48,50),(0x9cf79,48,52),(0x1c8aeb,48,53),(0x5688e,48,58),(0x9872c,50,54),(0x6b5cc,51,55),(0x192aa1,53,54),(0x9140c,54,55),(0x1ad905,54,58),(0x7c1be,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3874,![1,-2,0,-1,-2,0,2,2,4,2,-1,-4,-3]),(55,![1,-26,-1,3,-8,-17,40,7,0,-39,32,-7,37]),(933,![10,21,22,6,-2,-17,14,-12,-20,-40,-13,38,28]),(1046,![0,22,15,-40,-4,23,-4,-33,-3,21,-33,5,-13]),(20,![1,-16,-24,2,5,29,-12,9,-40,14,-9,12,27]),(1507,![14,7,5,40,8,-8,-10,-19,-10,23,-5,8,-17]),(776,![15,-16,-40,-4,39,5,23,-6,8,-28,-26,13,-33]),(770,![6,-18,5,-8,-11,-17,0,16,40,2,6,-14,-29]),(73,![11,7,40,0,-8,-17,14,-28,4,-10,-14,13,-2]),(1075,![4,-12,1,-40,-16,21,23,20,-15,-17,-23,2,-3])]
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
theorem conclusion : AffineWireTree.Solves t1509 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1509

namespace W113Vega13.C00.N1510
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1510
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1510.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x721d6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x2de3d,0x1000210101110,[.raw 2 0x1ff7757 23 0x13602053a0537053505310530061d0218020e0a090f13]⟩,⟨2,0x3df88,0x110101001112,[.raw 2 0x35ddf57 13 0x1390136013401330209013102]⟩,⟨2,20241,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,35737,0x110101201110,[.raw 2 0x35ddf57 27 0xa390a3705360530052e012714230621021d021902161e17013102]⟩,⟨2,28779,0x100101211000,[.raw 2 0x37ddd7f 19 0x1370205380a22021d021a02160215020e0f0f]⟩,⟨2,6032,0x111201010001,[.raw 2 0x357ddfd 23 0x53a0537053505310530061d0218020e0a090f13013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1510.length) := [(35268,0,0),(67523,0,1),(67423,0,2),(67014,0,3),(69469,0,4),(66636,0,5),(66881,0,6),(67244,0,7),(66637,0,8),(66796,0,9),(66745,0,10),(67025,0,11),(66952,0,12),(34139,1,1),(67064,1,2),(67723,1,3),(68324,1,4),(67565,1,5),(67638,1,6),(67205,1,7),(68642,1,8),(67819,1,9),(67778,1,10),(67488,1,11),(67399,1,12),(34259,2,2),(67449,2,3),(66453,2,4),(68451,2,5),(68190,2,6),(68351,2,7),(66567,2,8),(67158,2,9),(67874,2,10),(67904,2,11),(68203,2,12),(33716,3,3),(66862,3,4),(68692,3,5),(68173,3,6),(67750,3,7),(67598,3,8),(67631,3,9),(68251,3,10),(67709,3,11),(67888,3,12),(27149,3,39),(0x28d137,3,47),(0xc8e1d,3,53),(0x20597,3,58),(34364,4,4),(67630,4,5),(67384,4,6),(66878,4,7),(67474,4,8),(67157,4,9),(67566,4,10),(66992,4,11),(66860,4,12),(33398,5,5),(67447,5,6),(68076,5,7),(68488,5,8),(68555,5,9),(67453,5,10),(68219,5,11),(68038,5,12),(33873,6,6),(67941,6,7),(68072,6,8),(68003,6,9),(67652,6,10),(68028,6,11),(67951,6,12),(34101,7,7),(67104,7,8),(67577,7,9),(67811,7,10),(67939,7,11),(68132,7,12),(0x820fc,7,55),(34454,8,8),(68019,8,9),(68418,8,10),(67570,8,11),(67490,8,12),(34003,9,9),(68321,9,10),(67741,9,11),(67819,9,12),(33852,10,10),(67924,10,11),(67885,10,12),(33920,11,11),(67971,11,12),(0xccae3,11,52),(34045,12,12),(0x9be7b2,12,35),(0x161617,12,46),(0x25f60c,12,47),(0x7c382,12,53),(0x12237f,13,44),(0x6e4c6,13,54),(59263,13,58),(12831,16,39),(0x22055,16,47),(1156,17,39),(85595,18,53),(0x78af4,20,54),(89793,22,47),(0x4f5af,24,29),(0x19258,24,47),(0x131709,24,48),(0x1a107,24,55),(37608,24,58),(0x9f6b0,25,48),(0x36d64,29,46),(0x13236e,29,48),(0x1160f1,29,52),(0x116fa3,29,53),(0x2b281,29,54),(0xef4e6,29,55),(0x667a0,29,58),(12594,30,55),(10898,31,39),(7028,32,39),(0x9f1f0,35,49),(155,38,39),(13182,38,54),(30706,38,55),(172,39,39),(18076,39,44),(6819,39,45),(69733,39,52),(33440,39,53),(54305,39,54),(31704,39,58),(26535,40,47),(0x196f2c,43,48),(0x2a408d,43,54),(0xf103d,43,58),(0x627e12,44,44),(0x19548c,44,45),(0x4932b7,44,47),(997,44,58),(0xde559,45,47),(0xaf005,45,52),(2661,45,54),(24792,45,58),(0x1340db,46,48),(0x10907d,46,49),(0x113996,46,54),(0x53282,46,55),(0xda0e8,46,58),(0xc1fc2,47,49),(0x16ce9f,47,53),(13615,47,54),(0x4fd04,48,48),(0x21980a,48,52),(0x375590,48,53),(0x29a2a,48,55),(0xc51fa,49,53),(0x14898b,49,55),(0x3ed03,49,56),(0x88db3,50,54),(0x67f09,52,54),(0x265791,53,54),(0x4c812,53,55),(0x10f181,53,58),(0xade79,55,55),(0x34adc,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(62114,![2,-3,1,-1,-3,0,3,1,4,3,-2,-4,-4]),(263,![7,3,-22,-26,-16,40,15,-7,-18,-18,18,-10,-3]),(1294,![9,37,21,-6,-10,-15,15,-3,11,-40,-11,-1,-9]),(2102,![12,-29,35,-1,-17,-2,1,22,-40,-13,-10,7,13])]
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
theorem conclusion : AffineWireTree.Solves t1510 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1510

namespace W113Vega13.C00.N1511
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1511
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1511.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x25fe33622b479cb2b7e,0x1000210101110,[.raw 2 0x1ff7757 36 0x1360201fa3901c83802f73501af34192d01c82c0428012702f21d32180a17501205bc19]⟩,⟨2,0x71a094baedccc249852,0x1001120111000,[.raw 2 0x1f5f57f 30 0x1fa391938019636192d042801273224501d3c180a170a1202f717013202]⟩,⟨2,0x6ae2ac504372bff0676,0x100101211000,[.raw 2 0x37ddd7f 19 0x1370205380a22021d021a02160215020e0f0f]⟩,⟨2,0x47127a4649962bcf09c,0x1000120101110,[.raw 2 0x1fdf757 24 0x1360201913901c335022802260a1e581d1e1a0a0d01dc11]⟩,⟨2,0x1a5831b7d7c01a430cc,0x1000100211100,[.raw 2 0x1fdfd5f 28 0x12c02193219310196307d2f0429012701c8230a1d281b3c1901fa15]⟩,⟨2,0x44f0bbc688a69b88932,0x1001010211000,[.raw 2 0x1f77d7f 23 0x13902053405321e30052c012a0a240821021d0c191e13]⟩,⟨2,0x56460906ab55be37c06,0x110101001112,[.raw 2 0x35ddf57 8 0x134022404013102]⟩,⟨2,0x7b03185b8bcc410f24,0x110101020111,[.raw 2 0x35ddfd5 17 0x538052b0421021d0219020e0a0d013902]⟩,⟨2,0x18feccb833031822ea8,0x110101200111,[.raw 2 0x35ddfd5 23 0x53405321e30052c012a0a240821021d0c191e13013902]⟩,⟨2,0x55cb9c6b7683028514,0x100101121000,[.raw 2 0x37dd77f 21 0x137020a390536053505320a2c061d0216020e0511]⟩,⟨2,0x58d6fb4555c09827fa,0x1010110200100,[.raw 2 0x1dd7fdf 12 0x13802013701340131020108]⟩,⟨2,0x3eb640fc518c3ea412,0x110100101200,[.raw 2 0x35df77f 21 0x130020a390a360a3505340a2c061d0219020e0511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1511.length) := [(0x1450737b2a8cf59ac590,1,13),(0xc4d6de7d3ddee93746c,1,14),(0x2d33d9a5f9b7ca323960,12,13),(0xbd7a77e6ced0ab7c434,12,26),(0x293d8a5a6dc0f90d660,12,33),(0x1af89c7f27435db7330,13,13),(0xfcfba39fbcbd175d98a,13,52),(0x73a000aff0fdbdcb280,13,55),(0x61ca36d1c9aebdabc38,13,57),(0x125a22c5e762b2f448f8,14,35),(0x17cb1e8b76327922e8a,14,43),(0x12957434cb9de32c716a,14,52),(0x8ed01f030da0ed4b722,14,55),(0x6b5cbf07b0cdc17703c,16,44),(0xed72def9263edf1a180,16,52),(0x4322a3c9cb6a58fa30,16,55),(0x3feccc81d17ef18defc,17,29),(0x3654debbe7cc71a8340,17,54),(0x11af76ac6e91968571c,18,25),(0x4bb030b8c581194b614,18,44),(0x7e605339c99d7c037ec,18,46),(0x837679f12601860c842,18,53),(0xe20857e31384cf49e66,18,55),(0x4eec6aca551d2ad2eda,19,55),(0xb688bb1318723ddfbd0,20,44),(0xafe9788a527742b0664,20,48),(0xce8e64dd8d64fd1009c,21,29),(0xf99661dd5700fef3b8,21,56),(0x3cae1395e3f3d81b280,22,22),(0xa1c662c8bb6b898028e,22,49),(0x577dc35d84ba5c1408c,22,53),(0xd84f858ecdb3c4f20e4,22,56),(0x196c35cbd195abb1fa,23,56),(0x96cff63b6f38c3488d8,24,29),(0xeab525c20a458ea5882,24,48),(0x1931b7c354763e3108c,24,52),(0x258ca3255d6482717a,25,39),(0x3e567b97289fc826434,25,53),(0xc6bdcd8237a32ac4048,25,56),(0xe759feb1e49810a4068,26,44),(0x978bad9f6c131979db6,26,57),(0x433a00d1d252584ecf6,27,48),(0x2f0b7017354ca067b40,28,29),(0x50f9d040e9d63e722a4,29,29),(0x3ce439cf17871b71050,29,32),(0x1ff2d3dad26bd28b9b2,29,39),(0xb42374b75fee1580d24,31,36),(0x1cf9f4a575213a00c04,31,45),(0x27c47e5922ecc3fb86,31,48),(0x6aac8dc4893ef800d28,31,51),(0xe4c696f0dc61887bb2,31,54),(0x3d1ae908b12e75a7e38,32,36),(0xbdd06d54c88b883fcd2,33,44),(0x1b54cb31be155edac160,33,48),(0x7d6377674ffcfef5dc4,33,54),(0x1eda2d836bcc094da54,38,44),(0x5728ede2d523d6cf79,38,48),(0x1e2822c21c700fecba,38,54),(0xbc02890bb0f3253152,38,57),(0x8ddd4b66030be2f27,39,39),(0xbd265b8fd07777dc0,39,42),(0x35ef151a07634ebab64,39,44),(0x60ffd17a0cf8947d244,39,53),(0x430e8ca48844fc70016,39,54),(0x83dc49e6c7f196e1f1,39,55),(0x37dccfc773803ca17d0,39,57),(0xf159eb571a0781a5d3,40,44),(0x166116309e2898bb7f2,40,48),(0x107b18eab00ee0ab69d,40,53),(0x10115034ee480c73585,40,55),(0x7ee12c6080a2ca99f9,40,57),(0x4015b02e137d2d2755,41,44),(0x14ef436c19e42a8b8e,41,48),(0x14422d8d834d5ab1044,41,57),(0x2f8c417337b05b60d7,42,53),(0x8adcf69d99519ccb1a,42,57),(0xbedfe7993a7112529e4,43,52),(0x42fed36f4c6dfee0f69,45,47),(0x8872564af4a13b13df4,51,51)]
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
theorem conclusion : AffineWireTree.Solves t1511 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1511

namespace W113Vega13.C00.N1514
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1514
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1514.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5167f7d4e48925d5e58,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x13b010068a226b2f84,0x1000200111100,[.raw 2 0x1fff55f 23 0x12c02019639193219317d2f04290127461d281b01fa11]⟩,⟨2,0x1b36cd48fb0efab23f6,0x1000100211100,[.raw 2 0x1fdfd5f 28 0x12c02193219310196307d2f0429012701c8230a1d281b3c1901fa15]⟩,⟨2,0x7421c025915fd30830,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c0205380535052f052b041d02190218020d0a11]⟩,⟨2,0x356fe644a74dac78ba6,0x110101001112,[.raw 2 0x35ddf57 8 0x134022404013102]⟩,⟨2,0x29159aca876e634301a,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0xa2bcb734af141561e8,0x1000110201100,[.raw 2 0x1fd7f5f 17 0x139021934022978230a20181d0a1a550d]⟩,⟨2,0x6e1759d059dcfa0c18,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,0x3a942ee808859c5504,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201300206020106]⟩,⟨2,0x14d043a36428fe61196,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020134022404]⟩,⟨2,0xe80b14a87996b7f3b6,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩,⟨2,0x539a6b770a5a28a96c,0x111011200011,[.raw 2 0x3575ff5 28 0x193219310196307d2f0429012701c8230a1d281b3c1901fa15012c02]⟩,⟨2,0x9301950d83fcac78,0x111211000011,[.raw 2 0x3575ff5 23 0x19639193219317d2f04290127461d281b01fa11012c02]⟩,⟨2,0x931e40d81ae65fe26a,0x1001010210011,[.raw 2 0x1f77df5 10 0x1310201040130020604]⟩,⟨2,0xb7b105909bb541b05e,0x1010010201110,[.raw 2 0x1df7f57 21 0x13802053905350530052b041d041902120a090a11]⟩,⟨2,0x31bd31c138e255feb8,0x111021010011,[.raw 2 0x357ddf5 21 0x5380535052f052b041d02190218020d0a11013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1514.length) := [(0xfe866e618d16be9da0,3,15),(0x20bf6de578de4714696,3,38),(0xf8e5ae792e3a4ec310,13,13),(0x10660c86a9d4ec9ff0,13,18),(0xb349dff8ec077854b4,13,35),(0x3d44200e3506a71ede2,13,43),(0x48d154743dbf54f40a4,13,44),(0x4b6d458381f3db9a4c,14,39),(0xdbcb0c6105a9096ee2,14,47),(0x1e3abaa038eb76302b6,15,47),(0x14558d677cdb83f0a34,15,52),(0x1dad0de7874da2d8d24,15,56),(0x259078e4c3b7955bab2,16,43),(0x687882741212b5f760a,16,44),(0x8a48c58c1f687840ffe,16,52),(0x5d04940a452d42b811e,16,53),(0x88150740273a76da95a,16,56),(0x16327a41d1fd18e22f2,18,43),(0x4517c8694008038ad66,19,43),(0xf102b66db5b652d936,19,52),(0x21e2f0ede15c77e5e82,20,43),(0x166be2f5eac37e72f10,20,52),(0x13e841806bc260183c,21,25),(0x8d64b091720a372890,22,24),(0x37ed8dc86defe287f8,22,26),(0x1d220590a6d638ab52e,22,47),(0x1fd8e20b5be12ca056,24,39),(0x6f0e916306d7161f4bc,24,48),(0x4eadb582f691d253784,24,54),(0x41e61abb203d97f96e4,25,25),(0x4d696ea7c1b98ea64e,25,39),(0x2730d298aa0bbe96b54,25,46),(0x1c7d2db0ff45c23620c,25,55),(0x32d0a2de7a52ebf68b4,26,48),(0x2af58e647c3111e0cdc,26,52),(0x133d6da3bc004b2dca8,26,55),(0xa886183346f1b7f310,27,29),(0x6ef8b4ed4d91fc923c,27,46),(0x4641cb16c8a7f991644,27,52),(0x27562ad2ca2f43ec632,27,57),(0xad3b4577eb95151c0c,28,29),(0x43547a9d34a57e11050,29,29),(0x40172df727fe6dc28fc,29,30),(0x2883a4ed592791e7ae0,29,32),(0x5da549b4797038eb02,29,39),(0x4d18b14c85e6cc1a346,29,43),(0x9251e59483d923d8836,29,46),(0x4f56393168aadf7f564,29,52),(0x1bfa8bcb0d2dc693094,30,46),(0x7f43c2e4c61c0a86f40,30,57),(0x15a7cb96f57bfd7330,31,44),(0xe29af0033aee39982,31,46),(0x7af723a0ebbc04bf1c,31,53),(0x2a5b64b929ed59634e8,31,57),(0xcadd0472ac5cd8129c,33,43),(0x1ee86e58768ab49aaaa,33,48),(0xd0115f4ad656412081a,33,52),(0x944304195ca43a86558,33,57),(0x87d649452b41b1a5f4,35,38),(0xc1f45bb7ab66a4bd80,35,41),(0xa95f070bb5465d2804,38,44),(0xe540501f5c64f43a07,38,48),(0x453b20ed9f675ef2a5,38,52),(0xd0d6faaac6d0405ddc,38,57),(0x252c40a4db061cebd,39,39),(0x39961b1b23ed7e0be6,39,53),(0x211c19293f35c8836a,40,44),(0x7c5c4bf930ca1069db,40,47),(0x1a91fa695ffc7249a,40,48),(0x1c20103e5c1c49425d,40,53),(0x1942f431f562660d62,41,44),(0x1db4ed6506f969fbf2,41,52),(0x60ab1e511cd32dfaf8,41,53),(0x80f89c93f733924648,41,57),(0x32a525efd3b01c9e42,42,47),(0x24e4581e08a9f0fd1a7,51,53)]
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
theorem conclusion : AffineWireTree.Solves t1514 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1514

namespace W113Vega13.C00.N1515
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1515
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1515.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x41715,0x1000110121100,[.raw 2 0x1fd775f 25 0x538053605350533052c052b0a2402190618020d1415013902]⟩,⟨2,87538,0x1000110101120,[.raw 2 0x1fd775f 6 0x13602013902]⟩,⟨2,55588,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020139020704]⟩,⟨2,82687,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020134022404]⟩,⟨2,0x40e62,0x110101001112,[.raw 2 0x35ddf57 8 0x134022404013102]⟩,⟨2,17063,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x1e101,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,89684,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩,⟨2,10424,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1515.length) := [(7275,0,0),(15040,0,1),(14850,0,2),(15015,0,3),(14905,0,4),(15213,0,5),(15011,0,6),(14870,0,7),(15033,0,8),(14884,0,9),(14974,0,10),(15006,0,11),(14893,0,12),(6724,1,1),(14986,1,2),(15105,1,3),(14467,1,4),(14993,1,5),(15055,1,6),(15508,1,7),(14478,1,8),(15279,1,9),(14964,1,10),(15252,1,11),(15609,1,12),(7030,2,2),(14783,2,3),(15089,2,4),(15703,2,5),(14961,2,6),(14996,2,7),(14650,2,8),(14771,2,9),(15170,2,10),(14888,2,11),(14897,2,12),(7432,3,3),(15046,3,4),(14982,3,5),(14888,3,6),(14875,3,7),(14926,3,8),(14853,3,9),(14945,3,10),(14853,3,11),(14838,3,12),(0x234397,3,47),(0x25f112,3,55),(7498,4,4),(14866,4,5),(14932,4,6),(14935,4,7),(14914,4,8),(15017,4,9),(14813,4,10),(15035,4,11),(15050,4,12),(7043,5,5),(14848,5,6),(14857,5,7),(15162,5,8),(15067,5,9),(14709,5,10),(14907,5,11),(14895,5,12),(7463,6,6),(14905,6,7),(14942,6,8),(14907,6,9),(14949,6,10),(14907,6,11),(14878,6,12),(68016,6,18),(0x54a756,6,36),(0x10a132,6,48),(7390,7,7),(15097,7,8),(14844,7,9),(14976,7,10),(14834,7,11),(14727,7,12),(7357,8,8),(14953,8,9),(14980,8,10),(14964,8,11),(15107,8,12),(7405,9,9),(15017,9,10),(14869,9,11),(14781,9,12),(7444,10,10),(14924,10,11),(14983,10,12),(7421,11,11),(14813,11,12),(7333,12,12),(0x14195d,12,35),(0x179639,12,43),(0x288e28,12,52),(0x11a70d,12,53),(0x3049ed,12,56),(0xb88bd,12,57),(0xa7a49,13,44),(0x73a7b,13,47),(23250,14,47),(57668,14,56),(700,16,39),(14758,17,39),(688,18,39),(70137,18,46),(478,19,39),(1347,20,39),(15218,22,39),(0x1c92b,23,36),(44584,23,54),(0x82aae,24,44),(0x824d6,24,47),(0x14188f,24,48),(0x8fa30,24,54),(7696,25,48),(51010,25,49),(2473,26,39),(4288,27,48),(34590,29,29),(0x9bfeb,29,48),(0xa729a,29,52),(63145,29,54),(0x8c263,31,48),(2444,32,39),(5615,33,39),(86078,33,44),(0x5c77b,33,48),(0x13f64d,35,49),(0xea5b0,35,55),(0x181319,36,52),(26858,39,44),(10112,39,52),(9406,39,54),(0x290553,43,44),(0x14ef7f,43,47),(89955,43,55),(0x6e650,43,56),(0xf3b74,44,45),(0x2266f,44,47),(0x4adc4,44,51),(54484,44,53),(0x27970,44,56),(0x138364,44,57),(0x9dcf8,46,48),(0x177c92,46,54),(0x1a028,47,48),(0x828da,47,52),(0x159533,47,53),(0x27407,48,50),(0xe52d0,48,52),(0xe881f,48,53),(66188,48,55),(0x44401,49,53),(0xa887f,49,56),(0x45562,51,51),(0x61a2b,51,52),(0x18180a,52,54),(0x64812,52,56),(0x26b56,53,53),(0x2657ac,53,54),(0x5ee40,53,55),(0x180300,54,54),(13924,54,55),(83600,55,56),(36882,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(85049,![0,2,0,0,1,0,-2,-1,-2,-1,-1,4,2]),(2367,![9,0,40,5,-6,-40,-2,-3,12,8,-11,1,0]),(1070,![6,-40,0,4,-7,1,2,13,-12,8,-1,7,16])]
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
theorem conclusion : AffineWireTree.Solves t1515 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1515

namespace W113Vega13.C00.N1516
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1516
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1516.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1a860,0x1000210101110,[.raw 2 0x1ff7757 37 0x1360202de3801c83701c8354b3419307d2e01c82c112801270726642302a21d0a1507b61b]⟩,⟨2,0x37de2,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c020a37193505340532052f0a2b01270a1d061a041902182317]⟩,⟨2,0x1d0d0,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,91816,0x1000200111100,[.raw 2 0x1fff55f 23 0x12c0214360f350f310a2f0a2d0127121d021902172313]⟩,⟨2,95921,0x110101011002,[.raw 2 0x35ddd7f 12 0x13302013801370136022308]⟩,⟨2,0x2cfac,0x110101001112,[.raw 2 0x35ddf57 8 0x134022404013102]⟩,⟨2,12286,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020134022404]⟩,⟨2,0x1b6c0,0x1001010100112,[.raw 2 0x1f777d7 12 0x13801370136022308013302]⟩,⟨2,23081,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,23874,0x1010210101110,[.raw 2 0x1df7757 8 0x136020a04013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1516.length) := [(19668,0,0),(39219,0,1),(39405,0,2),(39330,0,3),(39351,0,4),(39222,0,5),(39270,0,6),(39203,0,7),(39267,0,8),(39174,0,9),(39574,0,10),(39406,0,11),(39377,0,12),(19719,1,1),(39304,1,2),(39433,1,3),(39262,1,4),(39457,1,5),(39393,1,6),(39426,1,7),(39444,1,8),(39451,1,9),(39151,1,10),(39349,1,11),(39278,1,12),(85284,1,39),(19788,2,2),(39129,2,3),(39142,2,4),(39173,2,5),(39287,2,6),(39242,2,7),(39180,2,8),(39183,2,9),(39887,2,10),(39293,2,11),(39566,2,12),(19738,3,3),(39479,3,4),(39526,3,5),(39398,3,6),(39466,3,7),(39462,3,8),(39532,3,9),(38812,3,10),(39318,3,11),(39150,3,12),(0x119f87,3,13),(0xc0c35,3,29),(87049,3,39),(0x73bf70,3,44),(19783,4,4),(39343,4,5),(39313,4,6),(39312,4,7),(39392,4,8),(39325,4,9),(39063,4,10),(39419,4,11),(39166,4,12),(19763,5,5),(39432,5,6),(39471,5,7),(39513,5,8),(39546,5,9),(38834,5,10),(39370,5,11),(39157,5,12),(19692,6,6),(39407,6,7),(39423,6,8),(39430,6,9),(39146,6,10),(39330,6,11),(39279,6,12),(0x4bb7a,6,48),(19727,7,7),(39474,7,8),(39485,7,9),(39055,7,10),(39357,7,11),(39230,7,12),(19737,8,8),(39523,8,9),(38895,8,10),(39333,8,11),(39184,8,12),(19785,9,9),(38836,9,10),(39368,9,11),(39161,9,12),(20390,10,10),(39220,10,11),(39895,10,12),(19649,11,11),(39303,11,12),(19783,12,12),(0x27cae5,12,43),(0x25703,12,46),(0x5040e,12,52),(0x36b0bc,12,53),(0x57b69,13,44),(82631,13,52),(0x68a8c,13,54),(2567,16,39),(0x777ed,16,44),(0x2ef1d,16,52),(12261,19,39),(8295,20,39),(7497,21,39),(9503,22,39),(7428,23,39),(24546,24,25),(25954,24,35),(0x6cbce,24,36),(0x7a6ee,24,47),(0xc82f2,24,48),(0x28b2c,24,54),(0x24d10,25,25),(0x20b0e,25,44),(0x7716f,25,53),(0x1bf40,25,54),(0x40d71,25,56),(10422,26,39),(4983,29,43),(0x7a59e,29,44),(0x70cbe,29,48),(0x3fd56,29,53),(8488,30,39),(0x29569,30,56),(2532,31,39),(0x689f2,32,48),(1958,33,39),(0x2524e1,35,49),(0x7924b,35,54),(0x13d1f8,35,55),(96397,36,43),(0x222212,36,46),(0xef5e6,36,47),(0x48c94,36,56),(17845,39,54),(19054,40,44),(0x15f786,43,54),(0x177217,44,44),(84104,44,46),(0xe2a92,44,49),(0x351c1,44,54),(0xd8e85,45,47),(0x6d56c,46,48),(0xe219d,46,54),(0x1ed96d,46,56),(0xd65ea,47,48),(0x17c655,47,51),(0x3cd5a,47,53),(0x239da,47,55),(0xe706f,47,56),(0xfec4c,48,52),(0x23ce81,48,53),(0x2f560,48,56),(0xdb17d,50,54),(0x5d2aa,52,53),(0x63598,52,55),(0x1b78af,53,54),(50868,53,55),(0x267b5,53,56),(0x6e48d,54,55),(0xefcf4,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(87208,![0,2,0,0,1,-1,-1,-1,-1,-1,-1,4,2]),(31408,![2,-1,3,-2,-3,3,-1,-2,-4,3,-2,1,-1]),(99163,![2,4,4,-2,-2,-3,1,-1,2,-1,-2,-1,-1]),(427,![6,-6,15,-14,-8,-14,-5,-9,-12,-14,40,-2,15]),(93538,![1,4,1,4,0,1,-4,1,-2,0,0,-3,1])]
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
theorem conclusion : AffineWireTree.Solves t1516 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1516

namespace W113Vega13.C00.N1521
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1521
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1521.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,2275,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x53435,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,0x1ac20,0x110101021100,[.raw 2 0x35ddf5f 10 0x1380202040131020104]⟩,⟨2,0x4297c,0x110101021110,[.raw 2 0x35ddf57 10 0x1380202020106013102]⟩,⟨2,27215,0x110021000111,[.raw 2 0x35fdfd5 12 0x132020134012f012c020908]⟩,⟨2,36946,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩,⟨2,0x1c7ff,0x1001110120100,[.raw 2 0x1f577df 17 0x534052b021d04180215020e0a0d013702]⟩,⟨2,15667,0x1001010120111,[.raw 2 0x1f777d5 17 0x534052b021d041a0215020e0a0d013802]⟩,⟨2,77753,0x1021010100111,[.raw 2 0x1f777d5 17 0x534052b021d04160215020e0a0d013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1521.length) := [(4081,0,0),(6795,0,1),(6782,0,2),(6674,0,3),(7880,0,4),(7292,0,5),(7001,0,6),(7281,0,7),(7139,0,8),(6978,0,9),(6789,0,10),(6967,0,11),(6925,0,12),(4566,1,1),(8122,1,2),(7936,1,3),(7443,1,4),(6923,1,5),(0x343f8d,1,6),(5586,1,7),(7174,1,8),(7261,1,9),(7770,1,10),(7374,1,11),(7402,1,12),(0xeba44,1,14),(0x26712,1,31),(0xe421c,1,48),(0x21e8c5,1,50),(3784,2,2),(7852,2,3),(7254,2,4),(7180,2,5),(7404,2,6),(6368,2,7),(7069,2,8),(7434,2,9),(7660,2,10),(7387,2,11),(7477,2,12),(0x1ca359,2,48),(4027,3,3),(7543,3,4),(6651,3,5),(7324,3,6),(6459,3,7),(7256,3,8),(7326,3,9),(7494,3,10),(7406,3,11),(7400,3,12),(91538,3,14),(0x43b0b,3,22),(0x1f7835,3,29),(0x58369d,3,52),(0xbb0ca,3,55),(4364,4,4),(6546,4,5),(7001,4,6),(6169,4,7),(6981,4,8),(7010,4,9),(7057,4,10),(7061,4,11),(7037,4,12),(3811,5,5),(7253,5,6),(8071,5,7),(7497,5,8),(7314,5,9),(6981,5,10),(7229,5,11),(7139,5,12),(3737,6,6),(7059,6,7),(7226,6,8),(7005,6,9),(7525,6,10),(7216,6,11),(7328,6,12),(0x86a8a,6,29),(0x266120,6,52),(0x1bf447,6,54),(0xc7aba,6,55),(4546,7,7),(7340,7,8),(7485,7,9),(6930,7,10),(7260,7,11),(7252,7,12),(3553,8,8),(7411,8,9),(7350,8,10),(7268,8,11),(7322,8,12),(3944,9,9),(6955,9,10),(7427,9,11),(7233,9,12),(0x2f979,9,39),(0x96337,9,52),(0x1d8879,9,54),(3773,10,10),(7264,10,11),(7352,10,12),(3663,11,11),(7310,11,12),(3646,12,12),(0xe9405,13,44),(30384,14,19),(20265,14,39),(0x5e5c6,14,44),(0x4abaf,14,48),(0x5a1a8,14,55),(83147,18,25),(28533,18,26),(71462,18,35),(0x3fbbe,18,49),(0x496a3,18,53),(0xcf826,20,44),(37812,20,56),(17293,22,39),(0x49c89,22,43),(72,22,47),(90147,22,55),(0x3ed9d,22,56),(46930,24,29),(0x45083,24,44),(93581,24,48),(0x54575,25,43),(60076,25,54),(0x2e5dc,25,56),(24679,26,39),(0x34611,27,48),(0x1f29d,29,43),(0x22835,29,47),(0x49f9e,29,50),(0x86b93,29,53),(0x75b75,29,56),(0x1150ea,31,48),(34723,31,52),(0x735f8,31,55),(0x66494,33,48),(1072,39,39),(29037,39,46),(0x23379,39,50),(0x19092,39,53),(1700,39,55),(0x2a6d3a,43,44),(0xcb7e5,43,52),(0x5ea2d,43,54),(0x1d9717,44,47),(0x2ac2dc,44,48),(0x2317b,44,52),(0x1d552,44,53),(0x15df92,44,56),(88454,47,53),(0xc41ef,47,54),(0x2e318,48,50),(0x1574ca,48,56),(0x10add4,50,54),(50234,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(34964,![0,0,0,1,1,1,-2,-1,-2,2,-2,4,1]),(16644,![3,1,4,-2,-2,0,2,-3,-2,-4,0,1,4]),(2355,![3,10,29,-23,-8,-27,19,14,24,-40,-6,-8,-9]),(28,![5,9,9,-20,-2,19,-28,24,31,33,-40,5,-37]),(5695,![3,0,3,4,-1,-3,-4,2,-1,1,-1,1,3]),(2312,![2,40,16,5,6,0,1,-30,0,8,1,2,-3]),(7874,![1,1,0,-2,-1,0,2,0,0,-4,1,-1,0]),(2598,![9,10,5,-23,-15,-1,22,4,4,-40,11,-10,-1]),(1476,![15,-25,-18,-30,-22,27,-10,40,6,14,-19,-1,-9]),(0x24c3c,![2,-2,2,4,-2,0,-1,2,-4,-3,0,0,3])]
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
theorem conclusion : AffineWireTree.Solves t1521 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1521

namespace W113Vega13.C00.N1524
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1524
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1524.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2d5ee782c9c37456d4,0x110020001111,[.raw 2 0x35fff55 10 0x13a0201340209020606]⟩,⟨2,0x278bda36757327a04,0x1000200111100,[.raw 2 0x1fff55f 37 0x12c020196387d3606d2347d3009b02f132a0b27641f03c21d02fc1b64172814281311fc1b]⟩,⟨2,0x27fd86d38948a9fe56,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c021e3a05350532052f01260e1d0c190418020d2813]⟩,⟨2,0x47c1a2d41937cc04e,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,0x11bfdc2ec1b0ce7ab8,0x110021000111,[.raw 2 0x35fdfd5 12 0x132020134012f012c020908]⟩,⟨2,0x1d165d78bdbc4aa2b2,0x1001010100112,[.raw 2 0x1f777d7 6 0x13802013302]⟩,⟨2,0x21a1c9cce01bf34e36,0x110101011002,[.raw 2 0x35ddd7f 6 0x13302013802]⟩,⟨2,0x62c3f4593ab1dfb82,0x1001010201111,[.raw 2 0x1f77f55 33 0x138012f012c060196357d343233192e032a022728200a1e281d0a1c0a1302c517]⟩,⟨2,0x7256acdbcebda857e,0x110101201110,[.raw 2 0x35ddf57 10 0x1300206020106013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1524.length) := [(0x1cfe34b5dbb2b2b659e,3,49),(0x4f1713c40a18f13c44,9,22),(0x810383e603d43d5a92,9,54),(0x225735835a4945caf6,13,44),(0x324d3783e7bb9a0d66,13,55),(0x9e119315a87add706,14,39),(0x8d03d7b8a65acc106,14,44),(0x537a2413328347d46,14,48),(0x1326b5712dd051102c,14,54),(0x13732a9b9125d871918,14,55),(0x1643f310af40c20e74e,14,56),(0x2fe605fc5c9b4585c,14,58),(0x2fc2d66e38da5fa948,16,44),(0x41ba24709e2908ee2,17,39),(0x11c2862325d6691d0,17,48),(0x2012606ae8188af220,17,52),(0x30506e1d90762417c,18,29),(0x16b111807e77ae6646,18,48),(0x262d08a341dfed0c4a,18,53),(0x172d7fd7ee3fc927cc,19,29),(0x262104334a98787c9a,19,58),(0x2c288a8131c5cf038,20,23),(0x7356d56af4bc61f90c,20,47),(0x8b9db01e4efc5c268,20,48),(0x2bc1322c009945e252,21,48),(0x2e64534f3b7652addc,21,52),(0xdb66f3b4531568c2e,22,44),(0x97f35580d2bf65fa6,22,48),(0xe651aea750efc1ad8,22,49),(0x56641fd01eb541ccbe,22,52),(0x3fb96a45b4f32c550,23,29),(0x2322d0131bc2398cba,23,52),(0x4da246c55ca604a16,23,57),(0x126e3f368edbf12aec,24,29),(0x164153ab132747922,24,39),(0x2ee6f7526f9a9a84a4,24,44),(0x9e5c0466529d4df76,24,54),(0x2b21b2a242797024ae,24,56),(0x20f04b3ac8c9a5c50c,25,25),(0x458d5503a1d372bc76,25,46),(0x731f12f0be994516c,25,53),(0x1d6ee032592a3d5460,26,29),(0x39712b7d30c5b0d84,26,39),(0x5eced0e24be7f0b0a4,26,44),(0x44351c7f0a8849bf4a,26,52),(0x3a19c44a8d20c7744,27,29),(0x7d0d5a73b9b6dc1e,27,39),(0x80b2beb66d181b0b88,27,52),(0xc4a2714491d9bd3fc,28,29),(0x1b3afb21d8612e6d8,29,29),(0xab0c3c70340771058,29,30),(0x24cebb1b8276a2afb8,29,31),(0xec3199c8260f4bee,29,41),(0x1194d915410ae2a1fa,29,47),(0x29d239f2df66b02c3c,31,52),(0x29b66317a560fb95c2,31,57),(0xf7bf547ba9142b8a,32,39),(0x38ace05fa8d0739ca,33,39),(0x951eecce162bf4d566,36,53),(0x7e6c1ebc161c6acb9,38,44),(0x1abd18247f50189e,39,39),(0x4e7b1301790090d60,39,43),(0x11ca229462f012ebee,39,46),(0xcd77b135bb0f786ee,39,50),(0x223b8ba01b6b899b7,39,53),(0x1cf61faaf8f389d7c,39,56),(0x57fc11d98473f61d0,40,47),(0x64f7669647f118e7c7,43,44),(0x10dbd5af55130b45e5e,43,55),(0xade1548914909ed727,43,56),(0x16bfdd34861c1fd36d6,43,58),(0x404abf92253e2abde6,44,58),(0x89462af7c53e103f51,47,47),(0x34fd8ff9e2f9cc68e6,47,49),(0x494e3abb5f150ed998,47,54),(0x266245f650bf7bdc14,52,57),(0x4c21952d08c72bb786,53,54),(0x13031ba05c6a7148e63,53,56),(0x294be5351622e44847,54,54),(0x4ff7878fb0f3db9022,54,55),(0xf9edafd8a90440e999,56,56),(0x353c6195263f3eab48,58,58)]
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
theorem conclusion : AffineWireTree.Solves t1524 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1524

namespace W113Vega13.C00.N1525
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1525
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1525.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xb0dade7711554d13dfe,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,0x33aa54e4021028fc863a,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020f3505340a320f2f021f081d021b061a0618060d2315]⟩,⟨2,0x1a06258fd4391ac5056,0x1000200111100,[.raw 2 0x1fff55f 37 0x12c020196387d3606d2347d3009b02f132a0b27641f03c21d02fc1b64172814281311fc1b]⟩,⟨2,0x5ac5426e8b02791270a,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x12c0201af387d354b31193001c82f032a0229321e1e1d141c0a1902c517]⟩,⟨2,0xf674d0f7dbd6d817cea,0x1000120110100,[.raw 2 0x1fdf5df 25 0x5380f354b344b324b2c012a0c1d041a1e18060e7815012f02]⟩,⟨2,0x28ad18442d2aeeee048,0x1001120111000,[.raw 2 0x1f5f57f 12 0x134012f012c020908013202]⟩,⟨2,0xd7b228b0a9e99a02c06,0x101101211000,[.raw 2 0x375dd7f 31 0x13a012f012b060a390f38053705350f3405320a30052c041d0416020e1417]⟩,⟨2,0x29a6aaad13d8bf08646,0x110101201110,[.raw 2 0x35ddf57 29 0x193a1438193705321430052e052b01270421041f041e0a012819013102]⟩,⟨2,0x18fe46016901d50289da,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202013a012f012c06]⟩,⟨2,0x17f4bfe7b1b37a6caf0,0x1001010211001,[.raw 2 0x1f77d7d 16 0x131012f012c06013a01320130020108]⟩,⟨2,0xbf4c72f91bc3c384786,0x110101011002,[.raw 2 0x35ddd7f 6 0x13302013802]⟩,⟨2,0x118be27faffd80f17598,0x110012001111,[.raw 2 0x35f7f55 13 0x1390132012f012b0209013a02]⟩,⟨2,0x136cda096be69067fae8,0x110101211000,[.raw 2 0x35ddd7f 30 0x53a41370f353c340f330a2e0a2b03271220021e181c0217019119013802]⟩,⟨2,0x1c8ca5662204b6fee48,0x110110201100,[.raw 2 0x35d7f5f 31 0x5380f350534053114300a2f142d061e021b081804103217013a0138013706]⟩,⟨2,0x3028e9ca70198914184,0x1001010201111,[.raw 2 0x1f77f55 31 0x138012f012c06323a019635643432333230022a03293220141e281d02f715]⟩,⟨2,0xaf6468d0e0f3cfa60d0,0x110001021011,[.raw 2 0x35fdf75 25 0x1370205380f350f340f320f2c012a0c1d041a1e18060e3c15]⟩,⟨2,0x10155b6246d505622e5c,0x110110200100,[.raw 2 0x35d7fdf 33 0x53805350f340a321430052f021d021b0418020e1415013a01380137012f012c0a]⟩,⟨2,0x4bfa903052c30316cc2,0x1001001211011,[.raw 2 0x1f7dd75 33 0x13a01380137012f012c0a053805350f340a321430052f021d021b0418020e1415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1525.length) := [(0x1ec25d4568e709f51b94,1,31),(0xfd74b8b16a4e3bf3464,1,33),(0x5827e0405baa501812c,2,39),(0x33a2464b400da7f84a24,13,44),(0x63c4982f167fd66a0c1e,13,55),(0x69861ced5a26c7f9758,14,14),(0x3eb53d37beca394fb98,14,39),(0x1be8302f9daa9ab26ae2,14,54),(0x245086c605d5675ab50,15,48),(0xfbce00209299539a136,16,44),(0x28e12df305f1f1890f58,16,55),(0x41abf82bbe574e3e21a8,17,44),(0x74544af03415978336c,17,54),(0x13aa7618b837e61cddba,17,55),(0x11e2fdb71394150b6c04,18,29),(0xe8a895e0682b2f066d8,18,53),(0x4f207412deae5a75584,18,55),(0x2d9a85f8de5add3cce2e,19,43),(0xf63323a4fdbbc32e12a,19,44),(0x45afdf0465677deb03c,20,22),(0x5ff3f8a6b0ca5d88a420,20,47),(0x2e2a328aab57c1aaf4d6,20,48),(0x1265994b35684c0e0588,20,56),(0x2b697891b62b3773214a,21,56),(0x45d77f575f596162224,22,22),(0x6b5981d3644750a0cc4,22,48),(0x264400469bcaa19d3420,22,52),(0xedb70b6ca9f84080eb2,22,56),(0x10fbb8521f3c2b0c32c4,23,29),(0x35d18a0133be39f9f67e,23,52),(0x219e5fc56ca5b3dcfea,24,39),(0xe4a26e5e5362c8b7cbe,24,47),(0x2fe6bad1b0a3ae318cc4,24,48),(0xa059dc3e088d7f593d8,24,52),(0x1a4ce48f8ea603077fe8,24,54),(0x4505fb482b0d0324350,24,55),(0x1b6c74c549cee81a562c,25,25),(0x324e845314e6b984f078,25,29),(0xc239a35480b4f546bd0,25,31),(0x302247f3fcf165e3da,25,52),(0x4d5b4f38f9f7caec8636,26,44),(0x2f23c3a27b38def3d64e,26,52),(0x436726796cdc6cf3bb32,27,52),(0x187c91ca79106b82d7a6,28,48),(0x1db34180bd585f0ece34,29,29),(0xd6a1e7b9002f9dcafe4,29,30),(0x1186aada8e48d2d52228,29,31),(0x296a004095bf16c577c,29,39),(0x397934e7398a4e37a588,29,48),(0x3755de4340c5eca586aa,29,58),(0x4daa807548bf51725dc,30,31),(0x13c9f9a05285af9490a4,31,31),(0x4f6bde1b2c6efca8174e,31,46),(0x23e91a6871aa75a91796,31,50),(0x268363e5d535a4774f6e,31,52),(0x859afe11db811408108c,33,48),(0x11263d72ffb381b27d2c,33,55),(0x61b29a08d7138a02095,38,48),(0x1d0dff3f84f5a1d4acd,39,43),(0x8f1280ffce0b6a6cdd9,39,44),(0x6fe7f3d96809235f55f,39,50),(0xa107a9245380e6cb69d,39,53),(0x3a49e48c2f8c1f78e77,39,55),(0x1eefb18f0c3b42271ea,39,58),(0x62c62542d987c0489e7,40,47),(0x6e881e65dfa788381aa,40,55),(0x2699b19914286e1471b,42,48),(0xfd4050eca5c4cc0c3c82,46,52),(0x2421dbe1c85c99e15b9c,47,54),(0x33416b443a558ce37723,49,54),(0xac34483df00ab5a2983a,53,54),(0xa953d150057297d1d46c,53,58),(0x65954e5ed4d70132cb7,54,55),(0x69a2294a026c49e16ea0,58,58)]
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
theorem conclusion : AffineWireTree.Solves t1525 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1525

namespace W113Vega13.C00.N1526
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1526.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3135ea9ba788e147147c6,0x1201100111000,[.raw 2 0x1f5f57f 12 0x139012f012c020c08013202]⟩,⟨2,0x11d3aafff96eb181e497a8,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,0x5a1d0fc9d3abf76e10b7c,0x1001120111000,[.raw 2 0x1f5f57f 12 0x134012f012c020908013202]⟩,⟨2,0x24f31bbf02dbb9992b1c8,0x1000200111100,[.raw 2 0x1fff55f 36 0x12c027d397d3602de3404d82f0e2a01290527641f01f01d01c81b3219321732140ac61b]⟩,⟨2,0x151b8c0dedc18da53bf928,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020f3505340a320f2f021f081d021b061a0618060d2315]⟩,⟨2,0xde6a8bd9c83233408602,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x12c024b394b351932642f042a0129141f0a1e0a1c0a1a1e191e1601c819]⟩,⟨2,0xe04c1d853c0b45848904a,0x110021000111,[.raw 2 0x35fdfd5 12 0x132020134012f012c020908]⟩,⟨2,0xd421e6feb5baf136e751c,0x110101201110,[.raw 2 0x35ddf57 29 0x5390a380f3705320f30052e0f2c0127041f041d041914061919013102]⟩,⟨2,0x441ba1d60e86459f1cf10,0x1001110120100,[.raw 2 0x1f577df 29 0x5390a350f340f32052e0f2c012a0a1d041a02191c18080e3c19013702]⟩,⟨2,0xd87c92368a78a9db2979c,0x1001010100112,[.raw 2 0x1f777d7 6 0x13802013302]⟩,⟨2,0xc5a40b45e09ae4fe0b53a,0x1001010200111,[.raw 2 0x1f77fd5 29 0x1380205392d370a3528340a33052e052c02270e20021e101c02176419]⟩,⟨2,0x1f8b8ea282c5113cf732,0x101101210000,[.raw 2 0x375ddff 29 0x1390206040a37053605340a3205300f2c021f04190a16021502101e17]⟩,⟨2,0x1136d0d2613ec22ef405ee,0x110101011002,[.raw 2 0x35ddd7f 6 0x13302013802]⟩,⟨2,0x443a061b5f412531bc034,0x110001021011,[.raw 2 0x35fdf75 29 0x1370205390a350f340f32052e0f2c012a0a1d041a02191c18080e3c19]⟩,⟨2,0x6c64300941221591ef6d2,0x1010010201111,[.raw 2 0x1df7f55 29 0xa37053605340a3205300f2c021f04190a16021502101e170139020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1526.length) := [(0xa38ee4607c886e36df568,1,26),(0x2d6f07d15b953f01f99a42,2,39),(0xe5dca5ed66eae7590def9c,3,20),(0x6871cf2a24952261032814,13,44),(0x3a8265de8fc12e0933a7e6,13,47),(0x1aab6a23fe5f5ac35bf8ea,13,55),(0x1a838f981df0869dace84,13,57),(0x38d4cc51903ce32fce35a,14,39),(0x15be641482e250d2b19d54,14,54),(0xa93a371b747972954d9244,14,55),(0xa7f77af10268246cd00adc,14,56),(0xc89affee2d5366ff518e,14,57),(0x4a5598ba91317e2e7391ca,15,44),(0x6a679d7b579bcbc9c7006,16,44),(0x3e62485fa7ac2c4e51af6,17,52),(0xca6a3943f45ea16a2fe16,17,54),(0xe37610bcafb2dafe54fb6,17,55),(0xae286c5c785e4fc4d60bc,17,57),(0x1cdcbed160aecdc4fd4b72,18,53),(0xcc7b1d4595fa75f64d0a6,19,55),(0x3a37ac6efae4aefa3ec04,20,20),(0x16fcc83d1cd4c1c14d715e,20,47),(0x18a7ce0978e26cd9cd8e06,20,57),(0x350c5ebbf2b6afc1cadb7e,21,52),(0xfaa3ed8f7a0850a7a6888,22,22),(0x15df11aaae514f0d1a448,22,23),(0xd2b327128314b438d8a88,22,25),(0x4278df153b46b88adc36,22,52),(0x1671340ff469219f6074,23,29),(0x11c8cab3213cb43de5bf8,23,52),(0xb0eef5fd58b9caffd2486,23,57),(0xc3ece79c9d7f732a55934,24,25),(0x1354e53197cc2dea49200,24,39),(0x100dbb9cfa9abbc566b50c,24,47),(0x35d5161d841c4c73cac1c0,24,54),(0x21bc677a16431c63f4108,24,56),(0x153ab2a4af618ea7a8d714,24,57),(0x79614e3f2f1c93bdf20f8,25,25),(0x5f29b96c8eb106a4eda14,25,29),(0xa16598b9182785938a32,25,38),(0x11956743e3f9f85535614,25,39),(0x4919f88756ecb3008a74,25,40),(0x8a925bbbd14889563d440,25,53),(0x182945ce4815b60c13a14e,25,57),(0x4ed352331af8f629da96f4,26,44),(0x12a50e92d989f1eb400fd0,26,52),(0x2c8f8c4c84a6df1271cb70,26,55),(0x116fa1106b7d82d53b3166,26,56),(0x46421d832491624ca72258,26,57),(0x44d6561fe4be6bfd72deb6,27,52),(0xf03fefcd9ce51ffd46284,29,29),(0x30440bda6f8d7d16789d4,29,31),(0x23102c5b49fb82c40aacc,29,39),(0x414810abed50835084c306,29,47),(0x149c3cc68ce7235374f1a0,29,48),(0x1129595271aa33d0a1576a,29,53),(0xac520cb554c935c07f31c,31,31),(0x4e7f60724335fe5c1866e4,31,36),(0x309d3727a93b44285b03ba,31,48),(0xe0193d17fcee4c6b7e486,31,52),(0x563e360e2e3724c2b0774e,31,55),(0x1be0d79fe27c0ebfbefd5c,33,52),(0x1ff99e1b0d2506ed27661,38,57),(0x334e755f1665dd59728e,39,39),(0xdee85424b308774b5adc,39,44),(0x7c1274582445f4be6124c,39,50),(0x9b21892659ca7d42c1f07,39,53),(0x60aa9681feb9350dc19cb,39,55),(0x16208010fe8fc6ce5ceff,39,57),(0x431235d1101daf52c2e17,40,47),(0x76c97e5f4291b6847d1081,47,52),(0x8bc40e6b9a956e961d6844,47,54),(0x28a282629bac251ff76084,48,48),(0x11ba308e7e4a06b1c38817,49,54),(0xbcdd208d78843a61bf39a8,50,56),(0x58e46aa64ac309a49219a9,53,54),(0x3d99487d3f30a8ed3a0730,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1526 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1526

namespace W113Vega13.C00.N1529
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1529
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1529.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6958fff69cc813c26695c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,0x1099c03747817bd0fe048a,0x110101020011,[.raw 2 0x35ddff5 23 0x53605350532052c0a240221061d02190a011413013802]⟩,⟨2,0x11bdceca783ad051e6946c,0x1000100211100,[.raw 2 0x1fdfd5f 25 0x12c021435232f052b012a2822021e021c061b0a1902163715]⟩,⟨2,0x28f9500e45a2751f44748,0x1000120110100,[.raw 2 0x1fdf5df 25 0x5370f354b344b324b2c012a0c1d061a1c18060e7815012f02]⟩,⟨2,0x11d9e65206576cc5e7b644,0x1001010121100,[.raw 2 0x1f7775f 23 0x13802053605350532052c0a240221061d02190a011413]⟩,⟨2,0xcae2839af21867dc128fa,0x1001120110000,[.raw 2 0x1f5f5ff 25 0x5390f380a3719340531052f081d021423110132012f012c06]⟩,⟨2,0x71a19c21015642be831de,0x110201011001,[.raw 2 0x35fdd7d 8 0x133020137020104]⟩,⟨2,0xa5c7f59f78f1e40582b94,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201300206020106]⟩,⟨2,0x81cb1d968c8e5327306c,0x1001210100110,[.raw 2 0x1f777d7 8 0x137020104013302]⟩,⟨2,0x36e9c1e50f1979c97bdd4,0x110021000111,[.raw 2 0x35fdfd5 21 0x13202053905380f340f2f0a2c041d041802161411]⟩,⟨2,0x820d6552936afe1a1099e,0x110101201100,[.raw 2 0x35ddf5f 10 0x1300206040131020104]⟩,⟨2,0x10dbd7a9b3a4681e43722,0x110101201110,[.raw 2 0x35ddf57 10 0x1300206020106013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1529.length) := [(0xbd998844cf8f8d9c7cf44,1,39),(0x73c81cebe1751467314ec,3,41),(0x56a8c62570225190924c8,13,35),(0x15aba879399b9b8864f4c0,13,44),(0x278daca67a39458883e5ee,13,57),(0xd46a961b48ff2ebfd99d8,14,14),(0xa594c7e7adfa164a21030,14,22),(0x2febee81e1fb3c72a47f14,14,35),(0x9e90a5fa71e4aa871e2fa,14,50),(0x1dcb5456d6e52129f9caa,14,54),(0x10f890636974e1443af038,15,57),(0x68b2edc61eb9d5ab5013c,16,29),(0xcaeaccebe288b428ba84,17,52),(0x17758ecacb1dc17d65b4c,18,26),(0x2a74ef82a359809a1a60c,18,49),(0x2de0b734ce2ed154a70568,18,53),(0x23fd204d7e7e278ad73ac4,19,44),(0x968c470ad3f214f08d352,19,53),(0x49dcfbedd0fbc0c7827c0,20,25),(0x11c526aae1647c968e3a22,20,48),(0x29e651e0f4a1d8270c9e86,20,53),(0x1f068bed4ae3c92022ac,21,22),(0x931f4de29410fe7c83a4,21,25),(0x21ca712e0ef521dcae8f4,21,31),(0xd81f72b891c1f32159a98,21,52),(0x16fce42b6722a7c37491a,21,54),(0xeef806b81b68795b84ea8,22,29),(0x125cce9dc08c086eb84cac,22,33),(0xd6c584e66782e5ed229a,22,42),(0x10530bb019f53033d21d9c,22,54),(0x5478a3c98023bf028ad78,23,46),(0x3f7c95c0f8275b24cf3bc,23,49),(0x2adae0845591d1431ca50,23,53),(0x6115e2c8ec193d85d2dd0,23,55),(0xa77ca547da1f71fefbcfe,24,43),(0x8d81dd8553921ff1d265e,24,47),(0x19dee71f7dafb7a68be162,24,48),(0x2029ab7cb8b60246137c6,24,49),(0x36ed743e3c58e468d2732e,24,55),(0x65dcd8ae879246ab666a8,25,26),(0xed41cd47de502fc8b4e4,25,27),(0x1531b5e4583445a8f47264,25,29),(0x18bfb87a5cf12ba714c18,25,39),(0x11d9e15d6c47ffbaa2ff18,26,26),(0x40002bd760d23adb96f0a,26,49),(0x105768ddfc2b02a1305434,26,54),(0x1eb8b38e2600588d682f7a,26,57),(0xdda65fe9410f2e2b619dc,27,48),(0x10ec39120b9023a69dc81e,27,52),(0x28f7319edf993b5e822a78,27,57),(0x2a18e4bd4667026b0d2a34,29,29),(0xa107c6760b6dfa2c3e26c,29,44),(0x28e8f46289d48e9402d098,29,52),(0x11596bf152f3406840e48,31,31),(0x181fc696c14b46190bfa,31,39),(0x2441873ac2511c360cc00,31,47),(0x91a5ecf3a3d379647f68,31,48),(0x11c51e5f6ba10a6c29c43a,31,55),(0x22b2b73edfca2b1c2c9dc4,33,48),(0x24519917063a26b5dcf644,33,53),(0x1772b03f65641da1cd49a0,33,54),(0x132962c4e8722758668a62,33,57),(0x2a0bea230b1e99fa6f3e6,38,57),(0x209e8858638664241a49d,39,46),(0x2b42288450d815b1dd5e0,39,48),(0x1228dfa9b5f1bf344de90,39,50),(0x9f110caae77c12785027,40,47),(0x281b8992d34a68ee32ad9,41,44),(0x50e5ef96490a4d8ef6a71,42,47),(0x1b4181137bda64ddf4167,42,50),(0x50525da5fc53a8614d28d,42,53),(0x2f2460816d82f60e403beb,46,52),(0xc1e8ea8b140fa908d8b3,46,57),(0x1b1a4d72f958d153805851,47,52),(0x195d3aa4b36579a92b73e8,47,54),(0x491ef6047b4979b81cff3a,49,49),(0xea622ca64fd21778f6eb0,49,56),(0x14f54e32f2dac182e6fc5c,53,54),(0x19674b911fef351018c06b,54,56),(0x3cff7b8a1fdf18a3e29c6a,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1529 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1529

namespace W113Vega13.C00.N1531
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1531
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1531.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,81134,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,74544,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,68847,0x1001010121100,[.raw 2 0x1f7775f 23 0x13802053a05360a351e2406210a1d04190a0c0a012813]⟩,⟨2,33053,0x110020000111,[.raw 2 0x35fffd5 25 0x13a020a3705350a341e2f192c041d021904180a0c1e061415]⟩,⟨2,0x3e91b,0x110020001111,[.raw 2 0x35fff55 29 0x13a012f012c060a3705350a340a2f052c041d021904180a0c1e061415]⟩,⟨2,89013,0x1001101111200,[.raw 2 0x1f5d57f 10 0x12c0209020606013a02]⟩,⟨2,0x2677b,0x1001210100110,[.raw 2 0x1f777d7 8 0x137020104013302]⟩,⟨2,0x36b13,0x110101020011,[.raw 2 0x35ddff5 23 0x53a05360a351e2406210a1d04190a0c0a012813013802]⟩,⟨2,15544,0x110201011001,[.raw 2 0x35fdd7d 8 0x133020137020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1531.length) := [(12122,0,0),(23910,0,1),(24149,0,2),(24404,0,3),(24291,0,4),(24478,0,5),(24541,0,6),(24467,0,7),(24747,0,8),(24663,0,9),(24252,0,10),(24403,0,11),(24252,0,12),(0x2468b4,0,53),(12647,1,1),(24722,1,2),(24390,1,3),(24434,1,4),(24409,1,5),(24834,1,6),(23492,1,7),(24040,1,8),(24305,1,9),(24950,1,10),(24612,1,11),(24993,1,12),(0x2e2d0,1,14),(0x235e5,1,39),(12250,2,2),(24395,2,3),(24406,2,4),(24352,2,5),(24642,2,6),(23948,2,7),(24334,2,8),(24353,2,9),(24674,2,10),(24537,2,11),(24592,2,12),(90117,2,39),(12197,3,3),(24416,3,4),(24339,3,5),(24380,3,6),(24337,3,7),(24415,3,8),(24344,3,9),(24416,3,10),(24427,3,11),(24338,3,12),(0xcdb61,3,18),(0xb1b6aa,3,47),(0xb87296,3,53),(0xd663ac,3,55),(12128,4,4),(24537,4,5),(24252,4,6),(24595,4,7),(24232,4,8),(24524,4,9),(24222,4,10),(24342,4,11),(24582,4,12),(12145,5,5),(24484,5,6),(24095,5,7),(24490,5,8),(24243,5,9),(24629,5,10),(24415,5,11),(24222,5,12),(12296,6,6),(24487,6,7),(24278,6,8),(23827,6,9),(24946,6,10),(23564,6,11),(24348,6,12),(0x4d0bc,6,25),(0x24807d,6,36),(0x4c2b7,6,52),(0x2121e9,6,53),(11928,7,7),(25356,7,8),(24326,7,9),(24607,7,10),(25027,7,11),(23385,7,12),(12192,8,8),(24417,8,9),(24034,8,10),(23589,8,11),(24264,8,12),(12042,9,9),(24320,9,10),(24803,9,11),(23971,9,12),(0xaccea,9,25),(12360,10,10),(23350,10,11),(24967,10,12),(12432,11,11),(25035,11,12),(0x2e5d7,11,22),(12177,12,12),(0xa7eaa,12,22),(0x1550c6,12,35),(0x1dd5f,13,48),(0xf7667,14,35),(14694,14,39),(2773,17,25),(0x8d6cf,17,44),(7703,18,22),(64546,18,47),(0x290d4,18,53),(0x97552,18,58),(0x35f33,19,22),(4490,21,39),(0x61cc7,21,52),(23669,22,29),(17889,22,47),(2060,22,49),(36085,22,54),(27891,23,29),(0x58d0c,23,44),(0x10b898,24,44),(69669,25,25),(0x7c3f1,25,29),(65163,25,43),(0x97dc3,25,53),(0x40bb6,25,55),(0x9054b,25,56),(0x2b970,29,29),(20242,29,39),(2323,29,47),(0x6b518,29,48),(0xa9819,29,53),(0x60fd5,29,54),(0x5e611,29,55),(0x26735,30,44),(6982,33,39),(0x134b8e,35,54),(0x13b385,35,58),(114,39,39),(18308,39,44),(7255,39,50),(26552,39,57),(68015,39,58),(0xb519b,43,44),(0x1337b5,44,47),(66599,44,48),(0x703c3,44,51),(0x2ea11,44,53),(0xe438e,44,54),(63094,46,52),(0xe4107,47,51),(0x3a9ac,47,54),(0x393f6a,47,55),(0x1bdb1,48,52),(0x1e925a,48,53),(12619,48,56),(0x50851,48,57),(17259,48,58),(0x3863b,52,55),(0x2d49a7,53,55),(0x6d40c,54,58),(0x3617c8,55,55),(0xd5db2,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1636,![6,-13,-4,0,-6,4,23,11,20,-9,20,-40,-16]),(145,![13,-40,-16,0,2,-5,-20,25,17,11,-28,12,-24]),(1439,![4,-2,0,0,1,-1,0,-2,-1,0,1,0,2]),(2471,![19,15,13,0,-6,-2,-35,8,-6,-40,12,0,-21]),(2300,![7,11,6,0,-7,9,-8,40,-26,9,-22,-31,25])]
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
theorem conclusion : AffineWireTree.Solves t1531 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1531

namespace W113Vega13.C00.N1532
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1532
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1532.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x6a6927b4ce85efeda8,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,0x1c9f0fff3eeabda00a8,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12c025f392d3501a52f5f2b01290326261d1c1b0a1a26190818380d02ca19]⟩,⟨2,0x687d8976a79954c5a8,0x1001010121100,[.raw 2 0x1f7775f 23 0x13802053605350532052c0a240221061d02190a011413]⟩,⟨2,0x11432aecba0b2119f00,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013a02]⟩,⟨2,0x1586117a456afe89c50,0x110101020011,[.raw 2 0x35ddff5 23 0x53605350532052c0a240221061d02190a011413013802]⟩,⟨2,0xe132d83d4bb2e8ec78,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13a02013202]⟩,⟨2,0x2ee0c8fa32224f5e50,0x1001210100110,[.raw 2 0x1f777d7 8 0x137020104013302]⟩,⟨2,0x8c22289211a0226540,0x110101201100,[.raw 2 0x35ddf5f 10 0x1300206040131020104]⟩,⟨2,0x16d62102f5f73b94c8,0x110101201110,[.raw 2 0x35ddf57 10 0x1300206020106013102]⟩,⟨2,0x1e1726bebd8e85aa20,0x110010200111,[.raw 2 0x35f7fd5 8 0x132022204013a02]⟩,⟨2,0x171b167ab210222580,0x110201011001,[.raw 2 0x35fdd7d 8 0x133020137020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1532.length) := [(0x3eecae3abb2177f5970,1,1),(0x33750ff6c3ee10b42a0,1,14),(0x17d82d7cc631d5a5f70,1,19),(0x188f81baff83b3c08d0,1,22),(0x7614adb847def64cfa0,1,29),(0x990275cb509bcfac7e0,3,19),(0x10556b13682b8cc1e018,3,54),(0x1db196274e11caf5940,9,54),(0x3f9cf9240c77cf6c5a0,12,14),(0xfb48dee7490208fac90,12,35),(0x2739a31fff7d36d7b0,14,14),(0x85914ba85d9e1d750,14,39),(0x4361a3dd83790b720,14,53),(0x8a55cc84a09dfdd648,14,54),(0x1f923556fa3f0fda328,16,47),(0x17c791cf1a25c8e50,18,39),(0x1a7c5f9756ec79178f0,18,44),(0x1b53ab61947dd15800,19,22),(0x443f006ede9d6789d20,19,35),(0x21362262a424db6c0,19,39),(0x940c9691472173a768,19,47),(0x1ad56b4087545a05e20,19,53),(0x108e4a1e92f5caf85d0,20,25),(0x205abd207ef3e95b068,20,47),(0x4b81d8b1e1aafabba6,20,48),(0xcbdc7624c29d0806d0,21,48),(0x525eb25ca6f3436e80,21,53),(0xf5e5e4eabf2a848510,22,47),(0x11c617729a5a6c26850,22,53),(0x1551d587b1aaafe3650,22,54),(0x3a0d4261baffa43e9a0,23,47),(0x188711db9f49f35434e,24,48),(0x18b33069c9b5a22db00,25,29),(0x155901c2aa768dce960,25,46),(0x6892e63afaea001408,25,48),(0xa8016557aea7cfa0c8,25,52),(0x11efd8dfdb51c3f8a98,25,57),(0x6379b9467004bbd71b0,26,44),(0x1a0f07183e6c19ef7a2,27,48),(0xfb9471e3fda74ea850,29,29),(0x34e68c219c699d98320,29,36),(0x139c3a6d83c75c0360,29,39),(0x2b266c7be01b70f429a,29,48),(0x2d12e5fd351854a8268,29,53),(0x39ed7a845bfaff81a70,29,54),(0x1f6cdb16db7de904ae0,29,58),(0xd9618379361993dd20,31,31),(0x3beffaf528218c00680,31,52),(0x18d248eec8996252238,31,53),(0x230773e50f46e47c2a0,31,57),(0x7e1a9ed655be1d158,33,39),(0x41125fb4b6ee31d2404,33,48),(0x43dfc03d2620f50f8e0,35,35),(0x2cf22574084043b498,35,39),(0x608eb0a8b824758cba0,35,54),(0x90f2041d57e6cfa9080,36,46),(0x84f69dd45d40d67c8,36,53),(0x292f868d7ed74bf3b0,38,48),(0xb666cd4e9cd9f63894,39,44),(0x651daf9e03048a9eb5,39,48),(0x4548d2cb54ae72b594,39,50),(0x93ca0a757eb032e1c,39,53),(0xaacaef21e0125c6600,43,43),(0x42515d0399799b35078,43,49),(0x29c9b05bb074d9d8ee8,43,55),(0x731ed33177766a30b44,44,44),(0x57e47db1594b516613c,44,53),(0x8b90d99688a7fe86784,44,54),(0x4655764d99ffac7bda4,46,48),(0x7a8e3d97a3f5ad6912,47,48),(0x303d77630d15b292438,47,52),(0x1482a7d2aa8d651657c,47,55),(0x37c007474121a7ec6ad,48,57),(0x3e971de8038a6ac9b98,49,49),(0x4da500bfcdcf785a104,52,55),(0x249e2427a9544134178,52,57),(0x481b527fb51a9aeb04c,52,58),(0x66ac344171e900419e0,53,54),(0x6a96421ed10905152d4,53,58),(0x51b1913c6bf9427a4b8,55,55),(0x3d06cdc1dbb34beabac,58,58)]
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
theorem conclusion : AffineWireTree.Solves t1532 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1532

namespace W113Vega13.C00.N1533
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1533
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1533.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1317b9acc9f5457608258,0x1020100110100,[.raw 2 0x1fdf5df 29 0xa380a3705361e3528342d2e502c121d0a16021502141c0e5019012f02]⟩,⟨2,0x3fdb4575dc0e271c14a24,0x1000120110100,[.raw 2 0x1fdf5df 25 0x5370f354b344b324b2c012a0c1d061a1c18060e7815012f02]⟩,⟨2,0x3240e49d182cc30ec9a80,0x1000100211100,[.raw 2 0x1fdfd5f 25 0x12c021435232f052b012a2822021e021c061b0a1902163715]⟩,⟨2,0x2899d5db07dbec0fdda5c,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020f3505340a320f2f021f081d021b061a0618060d2315]⟩,⟨2,0x211a81c8ff3dd7d5e106c,0x1001200111100,[.raw 2 0x1f7f55f 21 0x12c0209042d382d340f321e2f0129101f061b640f]⟩,⟨2,0x67c1f2410fea257fa4f00,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x2a1d8d6b4724532b203a8,0x110101001012,[.raw 2 0x35ddf77 12 0x138012f012c060131020204]⟩,⟨2,0x8f977e5bf47dc28099244,0x120101000011,[.raw 2 0x37ddff5 21 0x138020535052f052e052c04180216020e020d0a11]⟩,⟨2,0xf936c35b8db3fe1e3cd4,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b02053805350219021702160214020e0a0f]⟩,⟨2,0x44e3ba57d8ec9b271120c,0x110201011001,[.raw 2 0x35fdd7d 8 0x133020137020104]⟩,⟨2,0x55593ac6b5f0ca578124,0x111201000011,[.raw 2 0x357dff5 23 0x1380209041e340532052f232c01260a1f0a1a02183c11]⟩,⟨2,0x2287c999b6bf24a83983c,0x111011200011,[.raw 2 0x3575ff5 25 0x1435232f052b012a2822021e021c061b0a1902163715012c02]⟩,⟨2,0x42203cccc4658b7ab98c,0x1001010111102,[.raw 2 0x1f7755f 12 0x131012f012c020208013802]⟩,⟨2,0x445283a110c1a4b3c7c8c,0x1001010110002,[.raw 2 0x1f775ff 12 0x131020138012f012c020208]⟩,⟨2,0x11ef330951adf210bc644,0x1001210100100,[.raw 2 0x1f777df 8 0x137020133020104]⟩,⟨2,0x2a2ccc7967ef9766e279c,0x110021000111,[.raw 2 0x35fdfd5 12 0x132020134012f012c020908]⟩,⟨2,0x1ef829ab6378d8f429a0,0x1000010110102,[.raw 2 0x1ff75df 16 0x1320131012c060138012f012c020908]⟩,⟨2,0x16d84ea2341dad0dc88c,0x1000010111102,[.raw 2 0x1ff755f 14 0x1320131012f022c080138020904]⟩,⟨2,0x20d5bd853ac8fab2740d8,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x2f6aae7de6ca068bb4510,0x110101200100,[.raw 2 0x35ddfdf 23 0x13801370135013002060202020d0131012f012c020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1533.length) := [(0x1d8fac6ecc398f210c548,3,41),(0xf24acc28f8c8a2d72210,13,18),(0x1312b483d35b0e9fd068,13,25),(0x7ff24cdacf629c4092330,14,14),(0x576af84dfe37532409320,14,16),(0x9d940e8022c865fd67f70,14,18),(0x142a472be6f5ba9187f58,14,21),(0x5ece3b67aa945e508bdb8,14,22),(0x291d6c2fd45e8bc929e68,14,30),(0xe67f52e48c127360baf8,14,31),(0x13b7a3c4b42ad7443058,14,40),(0x1f021ee2dbfebba83db88,15,48),(0x1c4ae3a7e5e28980ed138,16,17),(0x536e1302c109c9a57ef98,16,26),(0x42af7b4448bad5e29c14,16,43),(0x1f26d86b71b67fc3c79a8,17,17),(0x24b78f7fbe9218a2ae668,17,29),(0x11f39260a90d02a5cac78,17,33),(0x42b655629e3e1f1c18588,17,53),(0x3d686f9e7c56ed47b7618,18,26),(0x1a9866f7115e625153050,18,33),(0x4daa385333bcfb19d7590,18,53),(0x205803b3aeec30adc4a10,21,25),(0x2b75d68a70ffdfd598418,22,26),(0x26956ca8bf762afcbae18,23,29),(0x571a79a1f2f6cf0ba1b20,23,53),(0xa4017ba8140e30cc0e70c,23,55),(0x23e08cf11728d4d613e08,24,24),(0x3542c7938e7f58a916520,24,29),(0x13d708955344317464654,24,39),(0x48c38704cba049b3bf50,24,40),(0xac700e8776fe5d597074,24,52),(0xf4f8349571450b9c407ac,24,53),(0x1c28a5ad5fe11992590a2c,24,55),(0x326846b8f824e74528170,25,25),(0x1b1344da448eda68e54d0,25,29),(0x779d989847e090a85c8,26,39),(0x124bffd91fa171331a738,26,48),(0xabce0a67ef4fc0974b338,26,53),(0x27d8d7b2c5b773a6c43e8,27,27),(0x519e3257515bdac596c0,27,31),(0x10e4b5e7592b3876398e4,27,46),(0x1081b49f1d1ea46bccfbec,27,56),(0x901c2ffa4f130903c310,29,29),(0x879244e81d7b3c6882d6,29,39),(0x46bb3923beb657c250b0c,31,45),(0x55ab3cebb041bb193a030,31,56),(0xd91431ab738a292a84bf4,32,54),(0xb728a2f7fa27ffb24a6,33,39),(0x3d7b94e95978fd280da28,33,48),(0x1815e9d76fc16bb8597c04,33,53),(0x29c611bded8616040440a,38,44),(0x2e8a7f734a103685aed0,38,46),(0x123542143eaec39ce2fb4,38,55),(0x186edaa1c3e8ca014efae,38,56),(0x1132179da401d2911966,39,39),(0x29dd305137e6bf1906a2,39,43),(0x193bff2a5d159ae0c3142,39,46),(0x10aaf5978b8dfc2cfdc61,39,47),(0x1d934ebd620964454c843,39,50),(0xb9287aa546b0b3d682c0,39,53),(0x3088563e725fd47c7ca4,40,45),(0xf20c0dc7c76fb38c0050,40,46),(0x1c347531a04bb2de237f2,40,47),(0x48b12e1b50d77490916c,40,49),(0xdbd7eb73346b8be8772,40,50),(0xa7c8ad9a731f6411586,40,53),(0x6ef909c732d3b26061b0,41,44),(0x2589ed0e58b6d3c2dee7a,41,53),(0x300c503ca4a7059eadd0,42,46),(0x690d162d306866ff4f8e,42,50),(0x35c03a7355ce5070262ac,42,53)]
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
theorem conclusion : AffineWireTree.Solves t1533 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1533

namespace W113Vega13.C00.N1536
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1536.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x15859e89c33cd247c8,0x1001101111200,[.raw 2 0x1f5d57f 10 0x12c0209020606013802]⟩,⟨2,0x39663edeb1211f1f50,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c021e3819351e2f01260221081f141d081a0c190c180a0d5017]⟩,⟨2,0x41ee6db9ee16df2170,0x110101021001,[.raw 2 0x35ddf7d 18 0x13302013801360134012f012c020c02090e]⟩,⟨2,0x1259f5fa7293364612,0x110101200110,[.raw 2 0x35ddfd7 34 0x1e3846374b361e3569300a2e012a03276424101e121d181501be190131012f012c06]⟩,⟨2,0x131debb7f8e48a574e,0x110101201110,[.raw 2 0x35ddf57 29 0xa370f3605350f333230052c02270a21061f0e19041614013c19013102]⟩,⟨2,0x40528dbb4646bf5cf8,0x110020000111,[.raw 2 0x35fffd5 14 0x138020134012f012c020902060a]⟩,⟨2,0x170118f5a7e486472,0x110010000211,[.raw 2 0x35f7ff5 10 0x13802012c0209020606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1536.length) := [(0x185756f4f68ce55a5a4,1,9),(0x1ceffd7c9e55540a2c,6,21),(0x17b5df0c8ab1ed89264,9,34),(0x29950a5176d3737706,9,55),(0x12821355c3d8106d6c4,11,55),(0x58b1170fc37d8ff14e,12,55),(0x6a2e70262b36637136,13,44),(0x8d3eb62eaa3bc32030,13,47),(0xa76496d6c7d8a7710e,13,48),(0x7c4c1d5e1cddf1dacc,13,55),(0x11178f71e574a5d1c8,14,22),(0x49c44a5b1d46f080e,14,39),(0xe51627be51cac1c2,14,47),(0xf8ae5681a233c626e,14,55),(0x164a452101e25690316,16,44),(0xe7a76f0d028ab1204a,16,47),(0x7473a751ca0d2f3ace,17,44),(0x270a2e2734640251b0,18,22),(0x145691018a5001930c,18,29),(0x62329391860902f3c,18,48),(0x2d268666e9e666f7cc,18,56),(0x3295b208cf1ff480,19,39),(0x3c174e43f7e2fba6c,19,48),(0x3545a6932681a48ace,19,54),(0x2e8cb886c9f9f014c4,19,56),(0xdf3124d2d42173db8,20,20),(0x1b8fa5f7a62e655eb0,20,31),(0x2f881d1a8c71e6acf2,20,47),(0x60c0ebc178b6f2cbc,21,21),(0x27fb00aa1b445cdf28,21,36),(0x5335cfc93e171a1b1c,21,51),(0x430c3bf476f72f6384,21,53),(0x1259b2caa9e84d7774,22,43),(0x2001811af4ef9ae3c6,22,49),(0x473ce7269d545a81c8,22,53),(0x3d05a5565c77731fce,22,56),(0x44714420c6a7be9278,23,29),(0x8ff1ac6478b6b29064,23,52),(0xb3b73f4d15a90e824,24,47),(0x595fcedc562ab2ea3c,24,54),(0x95b709af9944f7762,25,29),(0x149c64e943aeb1406,25,39),(0x1e1f7c6c5c679f5012,26,54),(0x2aefe830f4a9ba1d4,27,39),(0x264c5f417605f43b96,27,52),(0x9a8e16cf77f149966,29,31),(0x47577a2db03becd72a,29,33),(0x8255d5a68283f2a82,29,39),(0xa9bf9f8998a6cf5f9,29,44),(0x3ddc958f80c6691cf3,29,51),(0x93c25bf47a37c6220f,29,53),(0x57d5a574eee09cb41,29,54),(0xcca69888a89c384,30,39),(0x25c7147c47b8be6e4,31,39),(0x589086498d34be044a,31,46),(0x7629e74e1bdb449810,31,52),(0x43206f612975467ca6,31,54),(0x3f8ae3138994357ea,32,39),(0x989702ee5b9cd1ea6,33,39),(0x133d2a9dd314fa855c,33,44),(0xa5a1fea4c0dc0cc348,35,55),(0xa01756564f31933e8,36,46),(0x11ed3a2d0208bbaa9c,36,51),(0x13df608b882115247a0,36,53),(0x94ed87587fff02d7,39,42),(0x7cfeeb37efb58f05e,39,53),(0x2f9374c7517ac7964,39,54),(0xd6c608a100c3da10,39,55),(0x130beec843e25275a,41,47),(0xe6c4a394c31b1e4d77,43,48),(0x33ba957ef91b1ac252,43,54),(0x3ea33736df05a5c3b7,44,44),(0x2774faa93357e95bb8,47,54),(0xf4cb8229e5e216b8dd,47,56),(0x6ff4f142fd583d7c5c,48,48),(0x214791218581cdf425,48,53),(0x1c4e3c1957bcb538a2a,48,56),(0x12fb581989f595c56f4,51,51),(0x622a6bec29bdc228b7,52,54),(0x58f8cee063e48aaaa4,53,55),(0xf83d3ceb95d2910f8e,54,55),(0x5578f40a5e4413226,54,56),(0x10d4b647a370c4a477,55,55),(0x2b3089ee882228ed4da,55,56),(0x1048b9ebe009b29478d,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1536 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1536

namespace W113Vega13.C00.N1537
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1537
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1537.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x5f48e,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020f3505340a320f2f021f081d021b061a0618060d2315]⟩,⟨2,0x51feb,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13802013202]⟩,⟨2,203,0x110101201100,[.raw 2 0x35ddf5f 10 0x1300206040131020104]⟩,⟨2,0x2ec1e,0x110101200110,[.raw 2 0x35ddfd7 34 0x4b3764364b3519326430032a02276424141f0a1d0a16141401c8190131012f012c06]⟩,⟨2,67141,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013802]⟩,⟨2,15001,0x110010200111,[.raw 2 0x35f7fd5 8 0x132022204013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1537.length) := [(845,0,0),(2396,0,1),(2421,0,2),(2385,0,3),(1746,0,4),(2532,0,5),(2361,0,6),(2362,0,7),(2327,0,8),(2521,0,9),(2315,0,10),(2297,0,11),(2270,0,12),(1148,1,1),(2196,1,2),(2142,1,3),(2351,1,4),(1914,1,5),(2299,1,6),(2169,1,7),(2366,1,8),(2052,1,9),(2283,1,10),(2310,1,11),(2416,1,12),(0x33fad,1,15),(0x12b317,1,20),(0x7b43f,1,24),(0xf1f41,1,31),(54570,1,38),(0x15a728,1,51),(1109,2,2),(2221,2,3),(2358,2,4),(2028,2,5),(2254,2,6),(2229,2,7),(2308,2,8),(2090,2,9),(2244,2,10),(2246,2,11),(2306,2,12),(1136,3,3),(2369,3,4),(2217,3,5),(2173,3,6),(2242,3,7),(2189,3,8),(2182,3,9),(2208,3,10),(2203,3,11),(2229,3,12),(0x2283a,3,16),(0x9eb15,3,22),(27781,3,41),(0x4904c,3,51),(0x98db8,3,53),(0x51afb2,3,55),(0x409585,3,56),(918,4,4),(2701,4,5),(2301,4,6),(2349,4,7),(2209,4,8),(2628,4,9),(2281,4,10),(2251,4,11),(2069,4,12),(1457,5,5),(1967,5,6),(2127,5,7),(1753,5,8),(2709,5,9),(2023,5,10),(1943,5,11),(1434,5,12),(1141,6,6),(2225,6,7),(2346,6,8),(2017,6,9),(2272,6,10),(2284,6,11),(2423,6,12),(1126,7,7),(2267,7,8),(2121,7,9),(2209,7,10),(2217,7,11),(2279,7,12),(1257,8,8),(1861,8,9),(2322,8,10),(2382,8,11),(2649,8,12),(1272,9,9),(2058,9,10),(2007,9,11),(1629,9,12),(0x13bb99,9,22),(5061,9,54),(1136,10,10),(2290,10,11),(2451,10,12),(1170,11,11),(2577,11,12),(1561,12,12),(0xd7ddc,12,54),(79441,14,54),(26162,15,52),(0x227d6,16,44),(0x39b16,17,48),(0x37cf6,18,44),(37278,18,54),(83990,19,29),(39992,20,31),(95734,20,43),(0x42d9f,20,47),(0x21e5f,20,48),(0x36419,20,53),(0x4b9f2,20,54),(606,20,55),(0x23be6,21,47),(71190,22,43),(0xa034e,22,44),(0x1e4b8,22,49),(80099,22,54),(41944,22,56),(0x8dd30,23,48),(0x29ee5,23,52),(0x421f5,24,48),(0x41d20,25,29),(0x93382,25,47),(0x3bdb1,25,52),(99365,26,44),(0x19e7b,26,48),(0x2e7b1,26,52),(0x257cf,27,29),(0x8345c,27,48),(8506,28,29),(0x7863c,28,44),(1626,28,48),(0x54996,28,52),(0x4dd08,29,31),(1276,29,40),(9007,29,41),(0x2cf99,29,43),(70203,29,45),(0x316f4,29,50),(0x1d659,29,51),(0x11f205,29,53),(27858,30,47),(10941,30,48),(0x9ad49,31,48),(0x7aea0,31,52),(54139,32,44),(0x7dc60,33,48),(0x25d99,34,56),(343,39,39),(98394,39,53),(21523,39,54),(0x3d856,43,52),(0xf472c,44,44),(0x1bed05,44,53),(0x1c606,46,52),(0x1fb30d,47,51),(0x39c88,48,54),(0xd7b7f,49,52),(0x166993,49,56),(0x916ed,50,52),(0xa7440,51,52),(0x1ced5d,54,55),(0x810ad,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(44124,![1,0,-2,0,0,3,-3,-2,-1,3,-2,4,2]),(1972,![4,0,27,0,-5,-19,18,27,31,-10,-21,-24,-40]),(46697,![1,-1,-1,0,1,4,-1,0,-2,3,-1,-2,-4]),(895,![6,-12,-7,0,15,36,-11,-4,-22,26,-10,-15,-40])]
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
theorem conclusion : AffineWireTree.Solves t1537 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1537

namespace W113Vega13.C00.N1539
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1539
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1539.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x45f0963e39fe620331fa,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,0x7341a2cfc4df9422320,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c02693873360535323237313c2f0a2d0226141c421b440e038617]⟩,⟨2,0x177088dea9ac5c15f4a2,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c021e3805350532052f01260e1d0c190418020d2813]⟩,⟨2,0x8b38a21e5daed69cc0c,0x1001120111000,[.raw 2 0x1f5f57f 12 0x134012f012c020908013202]⟩,⟨2,0x36526a7c83471be107c,0x1001121110000,[.raw 2 0x1f5d5ff 10 0x1340209020606013802]⟩,⟨2,0x38a9183d9de66d8852d0,0x1000100211100,[.raw 2 0x1fdfd5f 37 0x12c0201fa3801fa3701af357d3002f72f642b122a07291e1e281d1e1c01be193c1306a01b]⟩,⟨2,0x3642d90903d57f003a48,0x1001010120110,[.raw 2 0x1f777d7 14 0x13801360134020c02090a013302]⟩,⟨2,0xb9b88995e18359be065a,0x110020001111,[.raw 2 0x35fff55 10 0x1380201340209020606]⟩,⟨2,0x790a7e56e687bb279d4,0x110021000111,[.raw 2 0x35fdfd5 12 0x132020134012f012c020908]⟩,⟨2,0x460b421803e7928defe8,0x110101201110,[.raw 2 0x35ddf57 10 0x1300206020106013102]⟩,⟨2,0x6fe351a12026ec5cd25c,0x120101010011,[.raw 2 0x37dddf5 21 0x538053514240221061d02190a0c140f0137020c04]⟩,⟨2,0x431af349ceed1e163e96,0x1021010101100,[.raw 2 0x1f7775f 21 0x137020c040538053514240221061d02190a0c140f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1539.length) := [(0x534ea4e2b90c6fcc6a6dc,1,14),(0x9af22f8212211fa21d40,1,17),(0x17e02a1f3819735ac5368,1,53),(0x483f712d73010770e4e,3,38),(0xb5119e67bd328c41b3bc,6,21),(0xc1a0bd6d5f4cef3cb5bc,6,25),(0x507690b9c2ced180001c8,6,36),(0x99e13e5c3b5ff733ac9a,9,48),(0x19c48f2a0ddeb4c602dc4,12,14),(0x29fc728c2c499a63696c,12,17),(0x1317a88bf376401a486e8,12,18),(0x1726e59f9da2cb7f7d0d4,12,53),(0x10b2a482b422668c7fcd4,13,44),(0x2a20b0213e071c42b654,14,22),(0x48f749f7176616247ae8,14,25),(0x73bb9c53cc62e273bb6,14,39),(0x8400482b1ea24c125ea8,14,47),(0x126a1e7dee0dd8da831f4,14,48),(0x55576be93f0c9fe792f2,14,56),(0x35abfd06bedeeee3c2e2,16,44),(0xd8f19946c082af14386,17,39),(0x82c2d2675da6d123e150,17,44),(0x149c9e386753f06a22856,17,47),(0x5c7e6ffbc14a76f8b688,18,22),(0x4e1fa1fc4f25075d4190,18,29),(0x1f28a35e0460d5d4c4a,18,39),(0x24a008cd78f4de732990,18,47),(0xf36ee342c5ecd15341f4,18,49),(0x8ea753f52d4a71d5689a,18,53),(0x141bfce7b7940721f054,18,56),(0x4e0fb3e449eeaee52ba8,19,53),(0x3f5154a54b8725e275fc,19,54),(0x1899e15ce94ada110af4a,19,56),(0xd9184df0eb0014ddcab8,20,52),(0xd3d72534860071d33fc,22,39),(0xe73c17f5633a296dc854,22,52),(0x502825dd0de2c837dfa0,22,53),(0x293000c1b732aabe4768,22,54),(0xe73c17f5633a296dc854,22,55),(0x1566dc35b9643c1f6b038,23,52),(0x10031804939c171a683f4,23,55),(0x8d69a0fc757fc182ea38,25,44),(0x4ab4e06ce202ed9495ac,25,54),(0x3551fa359af47ebc3b70,25,55),(0x3514a50397a34540ae24,29,29),(0x25bd6a79494bda9f4de4,29,31),(0x7b330fbc667a6a82b46c,29,43),(0xd6973fff4fc93791ae8a,29,47),(0x2dd9df7be5350925b6b6,29,51),(0x161a5a14a28dc25e33708,29,52),(0x480b570706937ff0450e,29,53),(0xf6cb37e50835df85375a,29,54),(0xc4f11dbb66ee001bb6ee,29,55),(0x13b81f87fac3b863c06b4,31,36),(0xd7a358094c02575f65c,31,39),(0x123151a04ee12c227b40e,31,52),(0xb3091f9478b7e36f2a00,31,53),(0x161fdfcfa2c4b55ceb26,33,39),(0x59fb02c7a03f54f76e5a,33,53),(0x3141b2bc37c59da68d676,36,54),(0x159578501caf988ab5ed,38,44),(0xd2ba1e6aede5722d7,39,39),(0x35a4358e92b6d0ff8f3,39,44),(0xc7173c247a11e0fcfde,39,48),(0x164439774fba5ea7647b,39,53),(0x4b9344cba662de25d60,39,54),(0x28069886624576a73986,39,55),(0x6a6d8a3701db5fe18fe,39,56),(0x4a51e3578eb6bd3503c19,43,44),(0x156662283f6d2e8da35a7,43,48),(0xcf114252544673ffc200,44,53),(0xd95643372f78b2c837cd,47,52),(0xba49cffa50b60c46468c,48,49),(0x400a9edd130735cdf670,48,54),(0xf1563e08619b3ce1281f,48,56),(0x394b4375ace1e4590dd40,51,51),(0x1e3e780db47a43ce636b9,52,54),(0x845688c912ca44714c4e,52,55),(0x210502368f71883d82d50,53,56),(0x4a51e3578eb6bd3503c19,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1539 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1539

namespace W113Vega13.C00.N1540
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1540
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1540.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4b7ea,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c020537052b021f021d0219040d0a0d]⟩,⟨2,0x48228,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x138020132012f012c06]⟩,⟨2,68013,0x1001102111000,[.raw 2 0x1f5f57f 10 0x138012f012c06013202]⟩,⟨2,8487,0x1000120110100,[.raw 2 0x1fdf5df 30 0xf3669342d320f310f2e322c0f2b012a0a21021b1618120e018719012f02]⟩,⟨2,0x29d7a,0x110101201110,[.raw 2 0x35ddf57 10 0x1300206020106013102]⟩,⟨2,17664,0x110012000111,[.raw 2 0x35f7fd5 10 0x132020138012f012c06]⟩,⟨2,92941,0x110210001111,[.raw 2 0x35f7f55 8 0x12d020104013802]⟩,⟨2,36819,0x110120001101,[.raw 2 0x35dff5d 12 0x12d0201360134012f020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1540.length) := [(6044,0,0),(11590,0,1),(11768,0,2),(11568,0,3),(10973,0,4),(11721,0,5),(11896,0,6),(11737,0,7),(12369,0,8),(11848,0,9),(10801,0,10),(11260,0,11),(11135,0,12),(0x2243fd,0,52),(0x5224b5,1,1),(11615,1,2),(11575,1,3),(11504,1,4),(11575,1,5),(11568,1,6),(11616,1,7),(11554,1,8),(11558,1,9),(11560,1,10),(11610,1,11),(11493,1,12),(0x1c6b1e,1,14),(0x29b47,1,20),(0x111d1a,1,24),(0x15b03d,1,31),(35287,1,39),(0xe12f7,1,45),(0x9e4ee,1,55),(6081,2,2),(11593,2,3),(11266,2,4),(10896,2,5),(12161,2,6),(12356,2,7),(12569,2,8),(10963,2,9),(11233,2,10),(10473,2,11),(10478,2,12),(5794,3,3),(11522,3,4),(11569,3,5),(11565,3,6),(11593,3,7),(11561,3,8),(11575,3,9),(11591,3,10),(11581,3,11),(11579,3,12),(0x121dfe,3,53),(0x8b81d,3,54),(6131,4,4),(11227,4,5),(11369,4,6),(11367,4,7),(10786,4,8),(11093,4,9),(12608,4,10),(11733,4,11),(12245,4,12),(6261,5,5),(11194,5,6),(10586,5,7),(11172,5,8),(12890,5,9),(11498,5,10),(12578,5,11),(13164,5,12),(5983,6,6),(12306,6,7),(12363,6,8),(11000,6,9),(10959,6,10),(10744,6,11),(10122,6,12),(6338,7,7),(12712,7,8),(10458,7,9),(11308,7,10),(10090,7,11),(9994,7,12),(6697,8,8),(11127,8,9),(10084,8,10),(10105,8,11),(9474,8,12),(6614,9,9),(11037,9,10),(13008,9,11),(12906,9,12),(0x746f3,9,56),(6340,10,10),(12307,10,11),(11956,10,12),(6674,11,11),(14212,11,12),(6717,12,12),(25019,12,39),(0x192e90,12,44),(0x110076,12,55),(0x7268a,13,44),(0xd5202,13,47),(0x1ad1e,14,48),(0x8fee9,15,44),(53970,16,29),(49649,16,55),(0x1a116,17,44),(0x615ec,18,55),(79104,19,29),(0xa0733,19,44),(43037,19,55),(0x321e9,20,44),(0x3741e,20,53),(0x2ce00,20,54),(0x3703e,20,55),(13671,21,29),(1871,22,39),(0x19c3d,22,43),(0x22b4f,22,55),(0x509b6,23,47),(0x692af,24,47),(0xe332b,24,48),(0x27022,25,29),(0x3b28d,25,48),(0x1034ee,25,52),(0x1e27a,26,44),(0x1e2ff,26,47),(48569,26,48),(0x347aa,26,55),(33804,28,44),(80502,28,52),(0x3f0a4,29,30),(0x1a9cd,29,33),(0xcb361,29,34),(0xe4c07,29,35),(0x3f53f,29,48),(0x4ccf2,29,50),(0xb847e,29,51),(0x5df3a,29,53),(21246,30,47),(0xaca17,31,47),(0x1a024e,31,48),(0x367ce,31,52),(0x717a7,32,44),(0x83c10,33,47),(0x3f224,34,52),(0x20c092,35,44),(0x1aa292,36,43),(0xa894f,36,54),(0x21e20,36,55),(0x1b14d,39,53),(1206,39,54),(12507,39,56),(76463,43,52),(0xc4009,45,52),(0x95315,45,55),(0x104a0d,46,52),(47696,47,47),(0x104eca,47,52),(0x199bf,48,52),(0x2df9a,51,52),(61858,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(117,![27,0,6,0,-16,16,4,8,25,9,-40,-4,-28]),(12101,![0,0,1,0,1,-3,1,3,1,-4,1,-3,-3]),(394,![4,0,-12,0,-13,26,-11,-26,-7,40,-11,32,34]),(833,![9,0,21,0,-16,-13,18,21,35,-9,-22,-31,-40]),(2577,![7,-3,-24,0,2,40,-9,-25,-26,27,-1,11,13]),(188,![13,-2,7,0,3,16,-8,7,2,-2,-30,9,-40])]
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
theorem conclusion : AffineWireTree.Solves t1540 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1540

namespace W113Vega13.C00.N1546
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1546
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1546.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,46354,0x1001101111200,[.raw 2 0x1f5d57f 10 0x12c0209020606013802]⟩,⟨2,0x30e6d,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013a020604]⟩,⟨2,29660,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013a02]⟩,⟨2,44885,0x1000200111100,[.raw 2 0x1fff55f 27 0x12c021935643401962f192d042a01270a1e3c1d1e1b0a17029315]⟩,⟨2,18756,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x12c0202de38193719317d304b2f01280e270a201e1d6e1c01b41903a917]⟩,⟨2,26879,0x1000120110100,[.raw 2 0x1fdf5df 21 0x5380a340a2c0220021b02190218020e0f11012f02]⟩,⟨2,0x2125f,0x110101201110,[.raw 2 0x35ddf57 10 0x1300206020106013102]⟩,⟨2,0x1ff57,0x110020000111,[.raw 2 0x35fffd5 14 0x138020134012f012c020902060a]⟩,⟨2,0x1cf83,0x110010000211,[.raw 2 0x35f7ff5 10 0x13802012c0209020606]⟩,⟨2,0x1e093,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x131020136012f012c020608]⟩,⟨2,0x1c371,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,9233,0x110101201100,[.raw 2 0x35ddf5f 10 0x1300206040131020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1546.length) := [(2573,0,0),(5402,0,1),(5221,0,2),(5836,0,3),(5421,0,4),(5820,0,5),(5504,0,6),(5444,0,7),(5427,0,8),(5931,0,9),(5420,0,10),(5637,0,11),(5481,0,12),(2049,1,1),(5475,1,2),(5696,1,3),(5351,1,4),(5226,1,5),(5894,1,6),(5706,1,7),(5629,1,8),(6121,1,9),(5642,1,10),(5101,1,11),(5419,1,12),(0xb4bb6,1,54),(2443,2,2),(6126,2,3),(5780,2,4),(6134,2,5),(5210,2,6),(5442,2,7),(5002,2,8),(6108,2,9),(5284,2,10),(5404,2,11),(5065,2,12),(2446,3,3),(5261,3,4),(4896,3,5),(5483,3,6),(5512,3,7),(5701,3,8),(4657,3,9),(5513,3,10),(5401,3,11),(5795,3,12),(2602,4,4),(5230,4,5),(5675,4,6),(5484,4,7),(5819,4,8),(5284,4,9),(5536,4,10),(5633,4,11),(5819,4,12),(2345,5,5),(5726,5,6),(5533,5,7),(5868,5,8),(4917,5,9),(5624,5,10),(5266,5,11),(5732,5,12),(2647,6,6),(5368,6,7),(5302,6,8),(5385,6,9),(5423,6,10),(5580,6,11),(5313,6,12),(0x42e42,6,25),(0x145371,6,47),(0x134105,6,48),(0x439b30,6,52),(2699,7,7),(5392,7,8),(5448,7,9),(5439,7,10),(5495,7,11),(5337,7,12),(2612,8,8),(5761,8,9),(5405,8,10),(5522,8,11),(5209,8,12),(2160,9,9),(5527,9,10),(5570,9,11),(5879,9,12),(0x8d94b,9,52),(2749,10,10),(5533,10,11),(5368,10,12),(2677,11,11),(5404,11,12),(2546,12,12),(4509,12,51),(0x24bf8e,12,56),(0x29703,13,29),(0x506b5,13,36),(0x158aea,13,44),(0xf735e,13,47),(0x8c5b8,13,48),(5100,14,39),(0x3725f,14,44),(0xcd49a,14,47),(0x53586,15,44),(0x76e9a,16,44),(0x2b188,17,29),(22899,17,39),(0x92095,17,44),(1063,18,39),(0x367db,18,51),(0x1cfe1,18,57),(78311,20,47),(23417,21,29),(37709,21,39),(3177,21,47),(5250,22,39),(0x19d68,22,51),(0x73c33,23,52),(0x9ff6e,23,57),(0x1c219,24,52),(0x1f92b,25,29),(9901,25,32),(0x49c9d,25,51),(0x3b279,25,52),(0x40602,25,57),(34774,26,29),(0x3bd9b,26,44),(0xb42d4,28,44),(0x28480,29,30),(0x2b913,29,33),(55982,29,35),(17610,29,38),(7553,29,40),(9742,29,41),(0x3dd19,29,50),(0x91fcd,30,44),(11830,31,39),(0x6c0a3,31,47),(14449,32,39),(0x49bc5,32,44),(0x8d114,32,47),(9365,33,39),(0x1e394,33,47),(0x25766b,34,57),(25813,35,39),(0x1142a7,35,44),(0xbec79,36,47),(786,39,39),(4169,39,47),(22095,39,57),(73200,43,57),(84135,46,53),(0x2d955,47,54),(0x249758,48,51),(0x59cee,48,52),(0x1f8ef9,48,54),(0x11b1b0,48,57),(0x51ddb,51,53),(0x47b28,52,52),(0x6bda8,52,57),(19602,53,54),(0x350c7,53,57),(0x77a65,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(79290,![0,1,0,0,0,3,4,0,1,-2,0,-4,-3]),(712,![2,-40,4,1,-4,-15,15,5,9,16,6,-10,0]),(1181,![14,8,34,-31,-16,-30,6,3,18,-40,5,0,21])]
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
theorem conclusion : AffineWireTree.Solves t1546 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1546

namespace W113Vega13.C00.N1547
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1547
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1547.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xa11d3cc5f5e008973e8,0x100101112000,[.raw 2 0x37dd5ff 8 0x13a020139020c04]⟩,⟨2,0x30c2254672237e9adbb2,0x100101211000,[.raw 2 0x37ddd7f 32 0x13a0223382331192e232c012a012946220e1d0a1a18161c150e14180e01be1b]⟩,⟨2,0x15becce1c512b7e87c60,0x200101111000,[.raw 2 0x3fdd57f 10 0x13a020138020c020906]⟩,⟨2,0x17e844a122f4df8ec52e,0x110101201110,[.raw 2 0x35ddf57 10 0x1300206020106013102]⟩,⟨2,0x33234da649101588c88c,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x12c0202de38193719317d304b2f01280e270a201e1d6e1c01b41903a917]⟩,⟨2,0x26d14627934518f24b16,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x2dc3b1360c3322b079a,0x1001121111000,[.raw 2 0x1f5d57f 14 0x134012f012c020902060a013802]⟩,⟨2,0x11cc9ebdcbe4f14be6a0,0x1100121110000,[.raw 2 0x17dd5ff 21 0x503a503401290a1f0a190a110a0f200e6911013902]⟩,⟨2,0xe4cb49eb32914cf4c4,0x1100101112000,[.raw 2 0x17dd5ff 8 0x13a020c04013902]⟩,⟨2,0x788201d32cecdc0b34a,0x110010000211,[.raw 2 0x35f7ff5 10 0x13802012c0209020606]⟩,⟨2,0x7447c957754f70dd902,0x110020000111,[.raw 2 0x35fffd5 14 0x138020134012f012c020902060a]⟩,⟨2,0x17eba6a8014dff9a4778,0x210010000111,[.raw 2 0x3df7fd5 10 0x13802013a020c020906]⟩,⟨2,0x2de252657c4469648f74,0x1210010000111,[.raw 2 0x1df7fd5 10 0x138020c04013a020904]⟩,⟨2,0x10384be48532a0c3fe6c,0x1000120110100,[.raw 2 0x1fdf5df 21 0x5380a340a2c0220021b02190218020e0f11012f02]⟩,⟨2,0x13d8fc9d217465ae520a,0x1001120111000,[.raw 2 0x1f5f57f 12 0x134012f012c020908013202]⟩,⟨2,0x1c73c687c14619cde138,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x131020136012f012c020608]⟩,⟨2,0x142393064ef62df866ee,0x110200101100,[.raw 2 0x35ff75f 25 0x13002053a05390a350a34052c041d0219020e020d14060f15]⟩,⟨2,0x9df27d5a8cd158050d6,0x100121110000,[.raw 2 0x37dd5ff 29 0x3c3a05391938053705361e340126021d081b0a19020e37170139020c04]⟩,⟨2,0xb747b5bee8082d74496,0x110121000110,[.raw 2 0x35ddfd7 12 0x1360206040131012f012c06]⟩,⟨2,0x178aeb126a469af656e,0x110120000110,[.raw 2 0x35dffd7 12 0x136020131012f012c020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1547.length) := [(0x4bbdfc83ff03c3b41a4,3,40),(0x174bdae7faf092b0bee2,3,41),(0xda4a59fd8302cfbccf6,6,42),(0x1fff28f1184949494d4a4,12,13),(0x1a371d5e43ecc658fe94,13,29),(0x7a697b55840c24782670,13,56),(0x20de8857ce908b492054,14,14),(0x129c267cf37954d64738,14,51),(0xe9c5f07bf69edc8df48,15,51),(0x166b877e7d995bf9dc5c,16,16),(0x913333c570ea898910fa,16,44),(0x59390788e37ba4887946,16,47),(0x16c9841c2761b6bddf16,16,56),(0xa24a79fb23c28dae3ae,17,39),(0x5e0931d0ab1347fa4104,19,29),(0x238fc5c20bc59af7d7fc,19,58),(0x2292473e9ecbbafafc26,20,48),(0x82cb149d00a703e86516,20,57),(0x96134e0198982321064,21,25),(0x98125ee35aeef774dc58,21,52),(0xd7cac0e275befc2322b6,22,57),(0x3705b76b54df31ba1dd6,23,52),(0x522ac3d3c6453db13b6,24,48),(0x16ac51110f1b6d546e3a,24,57),(0x19689b45db571c662824,24,58),(0x3beb349949ec96d6dc44,25,25),(0x2b72155f392c3ffb98a0,25,29),(0x43631c1e4246cc770520,25,52),(0x13b15e5f9affeba4aa57a,26,44),(0xf6427945943eee8e10c,26,48),(0x1a72c2417b2233d4644c,28,29),(0x3345b75ef212427293ec,28,57),(0x631d627bf4f1d5a4bd14,29,30),(0x29c66765dff8b4f39950,29,32),(0xc04cc6181caf6e076c4,29,38),(0x6765e96df30a6cdebac,29,39),(0x68fedfdbf68f4b629e,29,41),(0x6937dff5a65b90fdbae,29,42),(0xf2a29e2f9d5ed9864aa,29,43),(0x5fbc4eb830e43f5d3e92,30,52),(0x10ea2257bda0398b72,30,57),(0x77895725aec85dc9d9e6,31,50),(0x17d7495b7a533bbcf92,31,52),(0x604d7872d403174906,32,39),(0x78b5212a98afa9756b86,32,44),(0x96747e544d1451a77fa2,33,58),(0x25cea16c843ed365e94a,35,39),(0xa370d05b403d4f53045,38,44),(0x1921115b787caa10202,38,48),(0x2efbf4c35689c3f3972,38,51),(0xcfd4278a2b44ecdc511,38,52),(0x8767090ab7e6ddcf25f,38,57),(0x7363eb8b897776d3a5c,38,58),(0xaf00e99aad08ca4602,39,39),(0x1c3e2a6cffa56bc9ca,39,43),(0x1bc1297080eb0d5b9b87,39,44),(0x2fb30cd51b26ae8bdee5,39,50),(0xabdd65f28d1c2f7eab2,39,55),(0x4e4285e7a0fc232cc63,40,44),(0x7e23be270234fab0d66,40,56),(0xb0bdea97c2e8b86f185,40,58),(0x274ac5ee943a10a6d628,41,44),(0x4e4557b1d6c82c676d4,41,52),(0x27d29ceae4e79d82804d,41,57),(0x926d42bb800406162a5,41,58),(0x725787c7968f3c84ded,42,44),(0x4f9ee2605b22505e3d6,42,51),(0x182676cdd083e33f72ac,42,52),(0xbb76ec6c27d886c2fad,42,57),(0x6e8dc5b6802cf4a1544,42,58),(0x4793d0f3b8fdea2acf5b,53,56)]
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
theorem conclusion : AffineWireTree.Solves t1547 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1547

namespace W113Vega13.C00.N1549
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1549
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1549.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1a4974e97c851fa41c5c,0x210010000111,[.raw 2 0x3df7fd5 12 0x138020139012f012c020908]⟩,⟨2,0x12ba0e7b72255592e0d0,0x210010001111,[.raw 2 0x3df7f55 12 0x138012f012c060139020904]⟩,⟨2,0xd8435ea021a03b5eade,0x110020000111,[.raw 2 0x35fffd5 14 0x138020134012f012c020902060a]⟩,⟨2,0x10938791d514d68b239c,0x110121001110,[.raw 2 0x35ddf57 12 0x136012f012c020608013102]⟩,⟨2,0x18b888c45d4276b79bf0,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020538052f0220021d02190218020d0a0f]⟩,⟨2,0x11b40b906882694a9c86,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x12c0202de38193719317d304b2f01280e270a201e1d6e1c01b41903a917]⟩,⟨2,0x51d2ed240af33d2f438,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x120b01c09cee355a5b0,0x1001121111000,[.raw 2 0x1f5d57f 14 0x134012f012c020902060a013802]⟩,⟨2,0x2bfb8dad168cb027ef6,0x1201101111000,[.raw 2 0x1f5d57f 12 0x139012f012c020908013802]⟩,⟨2,0x30ff115db0e87ede2ea,0x110101201100,[.raw 2 0x35ddf5f 10 0x1300206040131020104]⟩,⟨2,0x70844ac67b14d9e46c8,0x11010200111,[.raw 2 0x3d77fd5 43 0x5ee3a029338048d37193502ac311930322c01e12b072a0327039a1d501801b41607cf1b0139012f012c06]⟩,⟨2,0x4d20c8a58b6b0bad754,0x1001120111000,[.raw 2 0x1f5f57f 12 0x134012f012c020908013202]⟩,⟨2,0x2a4177dac479120a3da,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x131020136012f012c020608]⟩,⟨2,0xca8d0ed0506d779896,0x1001020111001,[.raw 2 0x1f7f57d 12 0x131012f012c060136020604]⟩,⟨2,0x1206a644c7f655664f2e,0x1010010201110,[.raw 2 0x1df7f57 23 0x13a020c040a3705340530052f0a2b061d021902120f11]⟩,⟨2,0x43b37874d03361ce326,0x101101210001,[.raw 2 0x375ddfd 23 0xa3705340530052f0a2b061d021902120f11013a020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1549.length) := [(0x8e2e80eed9ef4d79cb4,3,38),(0xafd40a7f71c23a804e,3,40),(0x396f6b7d92c24c46b62,6,39),(0x2c7345c4ac88d22b988,12,13),(0x132fcb193fee1821f8dc,12,17),(0x6ca80e8a9e8c59ebf53c,12,26),(0x1a0c5ba249df8f713f90,13,13),(0x56d0e82cabe1620c34c,13,14),(0x117bcfa11e24e4463384,13,22),(0x3cebd67e39f0552c75fc,13,44),(0x4bbbe2cf4e088250e8b6,13,58),(0x70c45703ab0007551d0,14,33),(0x5dc5cd569521f48721a,14,39),(0xeb9b25d7aa0be7dcf10,14,47),(0x12cf1bc9d37ca048a758,14,57),(0x8e20999135aed83ee9a,15,51),(0x3a03d92e51b2ec7a861e,16,56),(0x12783458af43ba985e1c,17,29),(0x41fbab922f9dbe4dd6c,17,39),(0x4323f7452e2772916ae8,17,48),(0x18178d5a119c60715168,17,57),(0x2ea821b0e2a7d684a8a,18,48),(0x29ec444642544033e826,19,44),(0x8fe5a0d3e57160020142,20,58),(0x362ec483b06e3b45c48,21,25),(0x22b62b15b08939fe9ac,21,43),(0x25d629d0cb6b3312074,22,26),(0x135f1f222caeef2c0b72,22,43),(0x203bd7719ac6048544c2,22,49),(0x10d537ce13b949041f8a,23,29),(0xf5a876dd602a046c13e,23,52),(0x50c20501dadac25b126,23,53),(0x190dab6d40face2e1b9a,23,55),(0xcc52a021d5effbcd8fa,23,58),(0x38e97d9d832af34293a,24,29),(0x23cd66b11a5e1f8b3666,24,51),(0x28176f1c844d4107b998,24,53),(0x28da75b44859e1e4103c,24,58),(0x3c52fd77b1a759eca0c,25,25),(0x5c73ab8c8a19f86f01e,25,29),(0x6d3d463df02be870e4e,26,29),(0xc5fa535bda3d7ad684c,27,29),(0x1eef1d065a199b3184be,27,52),(0x23541b42de47bf133b74,29,31),(0x1d7d835847220f934f8,29,38),(0x5441d85219654fc213b,29,39),(0x1483af0c4c74ac7d6e,29,40),(0x5475a1da16253a409d6,29,41),(0x455f8eddd2a88d06a9,29,42),(0xca6f70409889bab8958,31,31),(0x18209b56b45d6d33b02c,31,51),(0x1e4e6af8da0071358e84,31,52),(0x18cfca3407fe033c084e,31,56),(0x6ac34253aca50c005704,31,58),(0x24f5a5c97a72234f6052,32,44),(0x13a152095947b3a696e,35,39),(0x82937c560ca21c30e86,38,44),(0x1d59bb6037d88fe0bdc,38,51),(0x46de094bad2da8009ae,38,53),(0x8e0a655b2a82df07da6,38,58),(0x12452ec59116d4bff640,39,44),(0x85cd31450eaed8b5cd4,39,50),(0x337120779b5abe670bb,39,51),(0x68f7745ef1723d58ea1,39,55),(0x6f5d09936fe576a1259,40,47),(0x54941938bfb773ede89,40,51),(0x7e85d4880799a382f6e,41,44),(0x5dd8e161e95d113da5f,41,58),(0xcb2ddb29e58c695fe4,42,43),(0x935c68b126c1ba767a3,42,47),(0x992086ef48f9f267ab,42,56),(0xed2c7c177b3687b20c,42,58),(0xada21d4db3eb571b402,46,53),(0x929fc2031f90c42fac94,52,55),(0x499602c61a5be18f3ac7,52,58),(0x18bb0ef862d0c209abc0,53,55)]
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
theorem conclusion : AffineWireTree.Solves t1549 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1549

namespace W113Vega13.C00.N1551
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1551
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1551.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x57da174e0b6b665e,0x1000200111100,[.raw 2 0x1fff55f 29 0x12c027d3619357d34193002ac2f092a01270a1f6e1d281b3c1704a617]⟩,⟨2,0xa2a10f7b72759f4,0x1000100211100,[.raw 2 0x1fdfd5f 29 0x12c0202de3819370196304b2f01280d2701261e1d6e1c01be1903a915]⟩,⟨2,0x648bf7be2f331460,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020538052f0220021d02190218020d0a0f]⟩,⟨2,0x6f6ea0d280b0d4a8,0x1000120110100,[.raw 2 0x1fdf5df 21 0x5380a340a2c0220021b02190218020e0f11012f02]⟩,⟨2,0x110f5047ac9c4d20a,0x110101010002,[.raw 2 0x35dddff 8 0x13b020135022304]⟩,⟨2,0x5e0d1f0f81319c58,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x369585f9a74ff662,0x1201101110000,[.raw 2 0x1f5d5ff 10 0x1390209040138020304]⟩,⟨2,0x7d5e89f763969946,0x110101201100,[.raw 2 0x35ddf5f 10 0x1300206040131020104]⟩,⟨2,0xb6890c02e17b59fa,0x1001010101112,[.raw 2 0x1f77757 8 0x135022304013b02]⟩,⟨2,0x4b37339cc3b4d4e2,0x210010001111,[.raw 2 0x3df7f55 10 0x1380203040139020904]⟩,⟨2,0xd2112faefca8ec6a,0x210010000111,[.raw 2 0x3df7fd5 10 0x1380201390209020306]⟩,⟨2,0x2d9ef1df2cf27c3a,0x110010000211,[.raw 2 0x35f7ff5 10 0x13802012c0209020606]⟩,⟨2,0x1a5dcdd33d959d1c,0x1001020111001,[.raw 2 0x1f7f57d 10 0x1310203040136020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1551.length) := [(0x34d3ba34f8f1fbfcc,1,17),(0x10302eb6636e6a008,1,24),(0x12d5b5f0ee3371f06,1,43),(0x2a1c223fad62bd724,6,25),(0xbb3efebb13244eac,6,31),(0x25929cf5d3be571c0,12,14),(0x1f2d7006045131cd2,13,44),(0xb6094a51c0afb8da,13,53),(0x6d46ecd2eeb6015e,13,57),(0x3664178fe4acedf0,14,39),(0x14ec627cee3f28376,14,44),(0x28d28a031bca9610e,14,47),(0xb474a69dc303180e,14,57),(0xc59b5d30568f5832,15,44),(0xf5abf4c04cd9da5c,16,44),(0x536f1b5f9f7288,17,39),(0x3e75c9e8198a09b46,17,44),(0x14498608af845d1e,17,47),(0x5be403dd7a2ab2b4,17,48),(0x15beb0dba53ea3d88,18,35),(0xa77c1a280ba03c84,18,44),(0xa02b2095137ebaf0,18,47),(0xf52e54c786a266e4,19,35),(0xb93d4cb9991ef42e,19,44),(0x525ebbde0a76d5e,21,52),(0x3d368d1c2c78370fc,22,35),(0x1a4899a8de0170718,24,25),(0xa09e82ecc71ce6ea,24,48),(0x59f018c899c354f0,25,25),(0x293bfc7e9d4c4b54,25,31),(0x165b526ea4b5a942,25,50),(0x54536e90ec3f1de2,25,53),(0x14b5cf462a5924802,25,54),(0xfae30317521d56,26,39),(0x14714eb5a76423d8,26,44),(0x15babdd15219dd124,26,56),(0xb9020333e6805eca,27,52),(0x192af64b8369b5514,29,29),(0x22a6536a16a83058,29,39),(0xb563f3899fef7d7a,29,43),(0x1128a6aae817b0ede,29,48),(0x3ec1f2392165c97e,29,49),(0x20bba7dfaa872a41e,29,52),(0x1927184cb8753845a,29,55),(0x12dfed80863e18482,29,57),(0x60145b4f5fa130dc,29,58),(0x88c2674244abc3c,31,31),(0x1e2e34b1128347fb4,31,46),(0x8debbee09d8de27e,31,47),(0x7b0a4ea3d80bd4d4,31,50),(0x1273a4ffe9f1eb522,31,52),(0x1f7c6130c4fa85bc8,31,54),(0x166a85cf467d0fec,32,39),(0x5502a843de9cca2,33,39),(0x10ee43fd26ab61d2a,33,47),(0x1e31a7865ae6a636,35,39),(0x3054823a67983c988,35,53),(0x595331f52d96399d,38,48),(0x109df7942fe85035,38,53),(0x22be0eca70aef676,39,43),(0x53d89276fd5c6e5c,39,46),(0x170aa9c81c6214cf,39,47),(0x2a8c34c1eb30e56,39,51),(0x2a0031ea19db1519,39,55),(0x28dfe40e95ba8fd9,40,47),(0x942f46fc886b1b3,42,47),(0xe5ba09a9b16abec2,46,48),(0x5bb8abe5f87a7b142,46,52),(0x4b7383baae4833f42,46,53),(0x1352caf9c22ad43d4,47,53),(0x9d96c6d3834448f3,48,48),(0x3050023d7e87e428,52,53),(0x1174e553eba435134,52,55),(0x2d9e7a97a9798d8e6,53,54),(0x19d082406ef84277,53,56),(0x9076a9107fe508cc,54,54),(0x129afaf751cf4e4c9,56,56),(0x3cc09493b05fc6d0b,59,59)]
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
theorem conclusion : AffineWireTree.Solves t1551 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1551

namespace W113Vega13.C00.N1552
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1552
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1552.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x938a09f35bbefd500350,0x1001010201110,[.raw 2 0x1f77f57 27 0x13b02143914381e3305310a30142e012a0220021d061c0c193217]⟩,⟨2,0x39879bcb141709fe743c,0x1001010102110,[.raw 2 0x1f777d7 6 0x13b02013302]⟩,⟨2,0x2cf73dc87692693ce0ea,0x1001020101110,[.raw 2 0x1f7f757 27 0x13b020f3828343c3319320a31052f0126041d0a1b061902184617]⟩,⟨2,0xb9313404b595df3945e4,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020538052f0220021d02190218020d0a0f]⟩,⟨2,0x38319fd6d1debc6f4ffa,0x1000100211100,[.raw 2 0x1fdfd5f 29 0x12c0202de3819370196304b2f01280d2701261e1d6e1c01be1903a915]⟩,⟨2,0x3faf828b16c382ab648c,0x1001210100110,[.raw 2 0x1f777d7 31 0x1fa3b3237323619357d3419307d2c042a0127461d1e1b0a19029319013302]⟩,⟨2,0x6e5cad6e24e9c026bc5c,0x110121010001,[.raw 2 0x35dddfd 27 0xf3828343c3319320a31052f0126041d0a1b061902184617013b02]⟩,⟨2,0x9c72ec645bba7cfd5090,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x105c6a87e56fe19629ae,0x1000120110100,[.raw 2 0x1fdf5df 21 0x5380a340a2c0220021b02190218020e0f11012f02]⟩,⟨2,0xad08dba0b529d36620a,0x110101201110,[.raw 2 0x35ddf57 10 0x1300206020106013102]⟩,⟨2,0x4405641f833a16baa762,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1340209020306013202]⟩,⟨2,0x1a80b4e2acb0ea8a215a,0x1201101110000,[.raw 2 0x1f5d5ff 10 0x1390209040138020304]⟩,⟨2,0x152beb59664fb7773a0,0x110101201100,[.raw 2 0x35ddf5f 33 0x1300206040a3b0a380a340531052c0a22061d021a061902160212020d0a031e1b]⟩,⟨2,0x8158c43d3990d385c952,0x210101011001,[.raw 2 0x3dddd7d 33 0x1330202de3b4b3a01963901e138193732311930192b0227032632233c1d01fa19]⟩,⟨2,0x11ae48a719ac93aebe158,0x210010000111,[.raw 2 0x3df7fd5 10 0x1380201390209020306]⟩,⟨2,0x246850135c995929d146,0x110021000111,[.raw 2 0x35fdfd5 10 0x1320201340209020306]⟩,⟨2,0x8d5b16e7104e4fdd9d16,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1310201360206020306]⟩,⟨2,0x3cfcdaad8c4de74bde62,0x10100111200,[.raw 2 0x3ddf57f 10 0x12e02013b013a013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1552.length) := [(0xcb9615b82c3d3fa5a1a8,6,21),(0x1450671c1e431f599f620,12,17),(0x28f4ad4a48f0c324a3b4,13,14),(0x7c51a6074e2a63c388c0,13,22),(0x2750517f420943837706,13,53),(0x1fc924e026c7f79dd8ed4,13,58),(0x132cc82b73e9a1ec47468,13,59),(0x16942d1ad8a731604b1c,14,22),(0x4073d3fe4f6aacceee40,14,33),(0x187bfb9235d686f37b5e,14,39),(0xb09568be05a10ad899f6,14,47),(0x1e83f2842a9cc5903f54e,14,57),(0x133a4e3f4ec9c50b567f2,16,44),(0x81766f015b140f4fa574,16,56),(0x1a16b4d58b09149babd02,16,59),(0x1d830271d2fe4704a0baa,17,44),(0x79ebc46d81b9883ba82a,17,48),(0x3043fd7a3bdc939b755c,17,57),(0x907a8c60f4a323176422,18,29),(0x3043fd7a3bdc939b755c,18,46),(0x2d84c4c5c04a25b6779c,18,48),(0x1a9f858a8daf474c189a,19,29),(0x76353607c1b8bc190fc6,20,47),(0x5a9c7fbe219b76749c2c,20,56),(0x112159525900e6684652e,20,59),(0xd51c57488493520cb4c,21,55),(0x11a8fbd5e706edb3a166,22,38),(0x12c02b400d95f09b2334e,22,56),(0x6c11da3b1a8efd411394,23,46),(0x13e4510db6cbf5a09a21c,24,25),(0xed3530e4e8622e46cc2c,24,29),(0x171284d73ae2ec75bd128,24,52),(0x82033e5b8348f91b90b8,25,25),(0x2ac4a3aa4989df6782ce,25,29),(0x54ee563ce20ed8c8cf6,25,38),(0x30587a5d910f786ad528,25,52),(0x9e9a55a17baa9f49dda6,25,55),(0x17f04733c04a92287c612,26,44),(0x559e1cde04f51bb5bc52,26,52),(0x1e54e22dfb75557bebd6,27,29),(0x252d9bcf84e6f32920f80,27,52),(0xb183b181ee5681ed3d0a,29,29),(0x38454d5d5b04ba5ce4d2,29,39),(0x37e59d74019cfacd19a,29,41),(0x10838556accb9af616507,29,43),(0xe868983466aab8aa3ea2,29,52),(0xd51b2041215ab4c384d,29,58),(0x3024204e4520e9a7a8d4,31,31),(0xdeaaecf8eb60eba90b62,31,46),(0x18e099042872a8520890e,31,50),(0xf6ac6a3c91409d4eeecc,31,54),(0x16a912998cb7f660e3d94,32,36),(0x6c63ceac8946512eab28,32,44),(0xb102a02df4d3f7e5876e,32,57),(0x146833f09457b5754ef04,32,58),(0x1168e4b8e4f699e0227a,33,51),(0xe86f798582d4c0b44f64,33,57),(0x3e39fa48327ca3709e66,35,40),(0x760fbfa0e5f69fea9216a,35,58),(0x6d0e65e4e6a7e6a060fa,36,38),(0x5ed70766dd859c73593,38,47),(0x725431e2d5335b273730,38,48),(0x17ab677ba4d131c6ecb3,39,44),(0x2cbcf11de71f1cd2a949,39,46),(0x3e6eefd392c6418c1053,39,55),(0x24f3928bb613d205348,39,56),(0x3ac4f3008cf0b01ef160,39,59),(0x4a4c5ac82ebbacfeedcc,40,51),(0x10440b2c6718d4ffc7c1,40,56),(0xc0952c408346bf19ce9,42,46),(0x1fcfb07d0145ba6bdf6e,42,47),(0xefb36e2b3365575d08bd,46,52),(0xf75e71c9a5bc4d1660ac,47,54),(0x871650c9e132bc915879,48,48)]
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
theorem conclusion : AffineWireTree.Solves t1552 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1552

namespace W113Vega13.C00.N1554
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1554
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1554.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1338f68461278be93e7a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13802013202]⟩,⟨2,0x182111c9c212eeec4028,0x110101021110,[.raw 2 0x35ddf57 10 0x1390202020106013102]⟩,⟨2,0x346bc5b284258aff2ff2,0x1000100121100,[.raw 2 0x1fdf75f 30 0x12c022d392336373223312d2f02262823241d181a0e190218080d018719]⟩,⟨2,0x59860bea5684874bf752,0x110101021100,[.raw 2 0x35ddf5f 10 0x1390202040131020104]⟩,⟨2,0x54a0617d2c21d0bad6fe,0x100100121100,[.raw 2 0x37df75f 25 0x12b021439053605350531052e052c021d08190416060e0f15]⟩,⟨2,0xd5fdcdd236cfe2c8b74,0x110121001110,[.raw 2 0x35ddf57 29 0x463914361e3532320f2e0f2b032702210a1f081a0e1902185f19013102]⟩,⟨2,0x129988709aed4dcf8ab2,0x1001120111000,[.raw 2 0x1f5f57f 12 0x134012f012c020908013202]⟩,⟨2,0xc81ae450ffb9bb87586,0x110102011000,[.raw 2 0x35dfd7f 8 0x139020137020104]⟩,⟨2,0x2e93d9b1f4d72cefb03c,0x110201011000,[.raw 2 0x35fdd7f 27 0x139020536143505310530052e052c0a2b012a021d081902161e17]⟩,⟨2,0x3ebea1313d36cef35036,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x1733d7a33fd43c31a716,0x110210000111,[.raw 2 0x35f7fd5 8 0x136020004013802]⟩,⟨2,0x1dd19b8fe274d173f0da,0x1021010100111,[.raw 2 0x1f777d5 30 0x23362331192e232c022a46220e1d0a1a26161c150e0e0a0d01be19013902]⟩,⟨2,0x1f801830be08f7c680a8,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x13102463914361e3532320f2e0f2b032702210a1f081a0e1902185f19]⟩,⟨2,0x6f792725f5750bd43fe,0x1001020111001,[.raw 2 0x1f7f57d 12 0x131012f012c060136020604]⟩,⟨2,0x1deec02fb7216f908960,0x110120001110,[.raw 2 0x35dff57 21 0x136012f012c0605391e3719331e3101261619550d]⟩,⟨2,0x1c0f5afbc1450664df5a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1554.length) := [(0x74c1f73754daa4723880,1,13),(0x51e350a083d84d85ee2,9,39),(0xe129bbefe49f29586fc4,11,26),(0xc81957281472acd4b270,12,26),(0x157ddbca9b024751aae78,13,44),(0x15286fdb366e62ab0d698,13,47),(0x32566dbbe1eade5eee96,13,57),(0x5a3e306cfa6453e1728c,14,14),(0x5096ac14f7e99bf59f04,14,19),(0x88e70b63134e8f33f9c,14,39),(0xbc9312a5c4d28b5ce1dc,15,53),(0x25e1d46d25dc492e5ad8,16,35),(0x633991d427ba9dde1a70,16,44),(0xd01015e61ee15501c4ee,17,44),(0x29da133ffeeeb0956cea,17,54),(0x39158eb4fdabb9a646b4,18,22),(0x346b5caa2b3b2b0214c0,18,29),(0x90b593151ba820177e88,18,57),(0x25d1d19b2e3f8892c638,19,26),(0x1c2b4f6accae70f38a44,19,29),(0x5bea766bc083f4dc9e28,19,43),(0x4ac18021e3983f3813dc,20,25),(0x8321b7e61a8939ad8638,20,48),(0xa5eadfb4c02d0cffd24,21,25),(0x1c187db9547d216ed990,21,31),(0xc4e22983ce1fba98d274,21,36),(0x6bf4ad7baa6bf652e72,21,39),(0x11c08d4748a2e7f756290,21,48),(0x3ad090ca539bcc421bda,21,55),(0x7f9439764b180d357954,21,57),(0x5bd9ad1033f68e30b1d6,22,47),(0x14f06c3d7ce84b9c7480,23,48),(0x2dccb71502acb5c403e,24,39),(0x6c3995a0135458e91290,25,25),(0x7ce8a5c5f27f41cd7f9c,25,29),(0x1d9ac3601d355ccce0c,25,39),(0x24a66446d2ffb8a8aa10,25,46),(0xf79f4708e765018bc394,25,52),(0xf336238ce46b0a968bd6,25,55),(0x61dbdd5084cb8b3c3e7a,25,56),(0x43ad5bcba70d6d9a2920,26,48),(0x9f694cba0f1704b6e768,26,53),(0x2b4140256738b7a93c1e,27,54),(0xaef8e7657b22b12f8c50,28,53),(0xb37cc0797595b58c908,29,29),(0x1db975ed8254707617c8,29,31),(0xd8be0234db1e24255b4,29,39),(0x74fdcdf4e7a434bfe2,29,42),(0x4fab87a09f95e5b13cb0,29,55),(0x656e0003b0817bc724a8,30,53),(0xd053a598ad48f6603c,31,31),(0x8cecb9c76667760153da,31,54),(0x16f84708c6656d34332ee,33,48),(0x878d177ba459dbc1acb0,33,54),(0x9bf33c4cc1224ecaba30,33,57),(0x25d437f4acd5f34186a0,35,39),(0x38cadad5f47f4952b860,38,48),(0x8c48e4241d3a48bf8ce,38,57),(0x113adf097d008574f0,39,39),(0x11cc800d13439968f1b3,39,44),(0x16d0730be768ea7edce,39,49),(0xfa171e0ac6e845cf4ac,39,54),(0x3d2a192fa238b47523a,39,55),(0x22460b610439adfea3c,40,47),(0x1b2042b0f9d627461ba,40,53),(0xa11fb49e8409d504345,40,57),(0x251631a24374bced912,41,47),(0x2005972e0e39d6e0f7e6,41,57),(0xa2df9b10404e85a38a3,42,48),(0x940baa9f94ad9b5ee3f,42,53),(0x10cc6c7a124012069695,42,57),(0x7efc93ddd0276427ae81,43,43),(0x34fbbc6cc3f1eafc296c,43,54),(0x56a52540edf41a2a7fed,45,53),(0x13e2ca7c1d54105962a8a,47,52),(0xfe9ec5e097b2abe73111,52,55)]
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
theorem conclusion : AffineWireTree.Solves t1554 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1554

namespace W113Vega13.C00.N1555
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1555
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1555.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3a203,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,14199,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,5980,0x110101201110,[.raw 2 0x35ddf57 10 0x1300206020106013102]⟩,⟨2,0x1ef02,0x1001010100112,[.raw 2 0x1f777d7 6 0x13902013302]⟩,⟨2,40684,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,71571,0x110101201100,[.raw 2 0x35ddf5f 10 0x1300206040131020104]⟩,⟨2,0x24eb0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13802013202]⟩,⟨2,0x22a7c,0x110101011002,[.raw 2 0x35ddd7f 6 0x13302013902]⟩,⟨2,28828,0x110121001110,[.raw 2 0x35ddf57 12 0x136012f012c020608013102]⟩,⟨2,32289,0x110010200111,[.raw 2 0x35f7fd5 8 0x132022204013802]⟩,⟨2,37441,0x110210000111,[.raw 2 0x35f7fd5 10 0x1390136013306013802]⟩,⟨2,0x19c0c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013802]⟩,⟨2,5556,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x131020136012f012c020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1555.length) := [(15413,0,0),(31269,0,1),(31032,0,2),(31058,0,3),(31148,0,4),(31325,0,5),(31352,0,6),(31040,0,7),(31086,0,8),(31220,0,9),(31092,0,10),(31095,0,11),(31082,0,12),(15539,1,1),(31159,1,2),(31129,1,3),(31068,1,4),(30978,1,5),(31017,1,6),(31161,1,7),(31118,1,8),(31084,1,9),(31167,1,10),(31220,1,11),(31175,1,12),(0x64adc,1,13),(0xdbdc7,1,24),(0x46443,1,29),(0x221b97,1,43),(0x29fab,1,46),(0x7af58,1,51),(15710,2,2),(31276,2,3),(30934,2,4),(30827,2,5),(31030,2,6),(31160,2,7),(31397,2,8),(30929,2,9),(31266,2,10),(31195,2,11),(31092,2,12),(15636,3,3),(31122,3,4),(30891,3,5),(31000,3,6),(31065,3,7),(31306,3,8),(30975,3,9),(31190,3,10),(31217,3,11),(31167,3,12),(0x733e3,3,13),(0xd764b,3,29),(0x8f2d0a,3,44),(0x387cad,3,47),(0xe2c05,3,48),(0x35d3c,3,49),(0x486291,3,52),(0x1e298,3,54),(15665,4,4),(31287,4,5),(31106,4,6),(31006,4,7),(31020,4,8),(31180,4,9),(31018,4,10),(31139,4,11),(31130,4,12),(15740,5,5),(31197,5,6),(31187,5,7),(30776,5,8),(31346,5,9),(30945,5,10),(30940,5,11),(31152,5,12),(15610,6,6),(31250,6,7),(31108,6,8),(31100,6,9),(31028,6,10),(30883,6,11),(30946,6,12),(15582,7,7),(31135,7,8),(31143,7,9),(31150,7,10),(31039,7,11),(31060,7,12),(15738,8,8),(30828,8,9),(31244,8,10),(31105,8,11),(30954,8,12),(15653,9,9),(31038,9,10),(31113,9,11),(31239,9,12),(15603,10,10),(31203,10,11),(31140,10,12),(15691,11,11),(31309,11,12),(15682,12,12),(0x8905b,12,35),(0x6ab2f,12,46),(0x101e74,12,47),(0xd4819,13,44),(85032,13,48),(75223,13,53),(6754,14,22),(0x13822e,14,35),(17503,14,39),(0x2db43,19,46),(0x369de,20,47),(0x95c0a,22,35),(6903,22,43),(0x23787,22,47),(0x40e53,24,52),(3828,25,29),(0x5c1c1,25,43),(7995,25,49),(0x2db1c,25,50),(0x4a08c,25,52),(0x83b59,29,36),(10487,29,39),(0x1d4f0,29,43),(0x4ae8e,29,47),(10584,29,48),(0x29c4e,29,52),(0x67fbf,31,54),(2266,32,39),(0x2b037,32,48),(29376,33,52),(69309,35,39),(0xa1098,35,44),(0x22d189,35,53),(0x2dfe0,35,56),(0x3dba3,36,43),(0xc04b0,36,46),(38102,38,48),(12409,39,46),(20707,39,56),(0x858c7,43,44),(0x136453,43,48),(87291,43,52),(60892,43,53),(0xadd6a,44,44),(0x3e9cd,44,49),(0xd37a7,46,48),(0x131b16,46,52),(0x61d58,46,53),(0x718a1,47,48),(0x20afe2,47,51),(0x37122,47,52),(0x87fcb,47,53),(0x42c85,48,56),(49762,49,53),(0x4ae80,50,53),(0x14b754,50,54),(0x2c92b,51,52),(0x3d85f,52,55),(0x5dacf,53,54),(0xb0155,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(784,![4,-9,6,-9,-14,7,33,18,20,-12,-3,-40,-37]),(547,![40,-29,-6,5,4,-9,-21,8,1,-11,-4,-1,-3]),(0x31f83,![0,2,3,0,-2,1,-4,3,-2,1,0,-2,0]),(1762,![12,-7,-33,-24,15,40,12,3,-37,25,-18,-13,4])]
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
theorem conclusion : AffineWireTree.Solves t1555 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1555

namespace W113Vega13.C00.N1556
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1556
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1556.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x372d5,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,0x281d4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x3a0a7,0x110101021110,[.raw 2 0x35ddf57 10 0x1370206020206013102]⟩,⟨2,0x35e0f,0x110021000111,[.raw 2 0x35fdfd5 12 0x132020134012f012c020908]⟩,⟨2,20061,0x110121001110,[.raw 2 0x35ddf57 12 0x136012f012c020608013102]⟩,⟨2,91807,0x110120001110,[.raw 2 0x35dff57 12 0x136012f012c060131020604]⟩,⟨2,39398,0x1001010120101,[.raw 2 0x1f777dd 10 0x1310202040137020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1556.length) := [(12182,0,0),(25380,0,1),(24752,0,2),(24052,0,3),(24946,0,4),(25884,0,5),(26339,0,6),(25777,0,7),(25884,0,8),(23950,0,9),(24702,0,10),(25313,0,11),(24464,0,12),(12936,1,1),(26426,1,2),(25626,1,3),(25120,1,4),(24640,1,5),(25499,1,6),(24311,1,7),(24270,1,8),(25014,1,9),(25758,1,10),(25627,1,11),(26234,1,12),(13263,2,2),(24771,2,3),(25047,2,4),(24870,2,5),(26143,2,6),(24263,2,7),(24400,2,8),(24478,2,9),(25642,2,10),(25705,2,11),(26163,2,12),(0x3d8b97,2,55),(11963,3,3),(25051,3,4),(25772,3,5),(25734,3,6),(25501,3,7),(25718,3,8),(24987,3,9),(24987,3,10),(25130,3,11),(24781,3,12),(0x25604b,3,49),(0x24c358,3,52),(12626,4,4),(25488,4,5),(25293,4,6),(25284,4,7),(25308,4,8),(24992,4,9),(25088,4,10),(25131,4,11),(25036,4,12),(12558,5,5),(24627,5,6),(25290,5,7),(25089,5,8),(25535,5,9),(25155,5,10),(25004,5,11),(25064,5,12),(13092,6,6),(24601,6,7),(24333,6,8),(23686,6,9),(25342,6,10),(25849,6,11),(0x93419,6,12),(0x61f69,6,21),(0x2210dc,6,29),(0xe3593,6,48),(12972,7,7),(25811,7,8),(25575,7,9),(24819,7,10),(24881,7,11),(24449,7,12),(12915,8,8),(25862,8,9),(24916,8,10),(24891,8,11),(24541,8,12),(13810,9,9),(25408,9,10),(24478,9,11),(25116,9,12),(0x266c38,9,44),(12749,10,10),(25316,10,11),(25657,10,12),(12780,11,11),(25463,11,12),(13014,12,12),(0x720ad,12,32),(0x582f66,12,35),(0x28b08,12,43),(0x6d264e,12,47),(0x26a65,12,50),(89486,14,19),(33005,14,25),(5156,14,31),(0x10f3bf,14,36),(14275,14,39),(0xc9050,14,44),(0x2d5ba,14,48),(0x1cebf,14,50),(0x358da,14,53),(7209,14,55),(49560,15,55),(15333,16,55),(0x3799a,18,35),(0x6492e,18,46),(0x201e2,20,55),(0x65ba6,21,50),(0x309ca,21,55),(61743,22,24),(0x3132b,22,32),(0x27271,22,43),(85350,22,47),(0x193aa,24,44),(0x7fe29,24,48),(0x25aac,25,35),(0xb8cc8,25,46),(64181,25,47),(0x2af6c,25,51),(0x259d0,29,32),(0x66bab,29,35),(691,29,38),(2834,29,39),(0x460cf,29,47),(0x41ec7,29,48),(0x97f5d,29,52),(0x2c05c,29,55),(0xa06eb,31,48),(1750,32,39),(0x76803,32,48),(0x3d5b2,32,55),(0x7d87f,33,48),(0xb1798,33,55),(0x44066,34,55),(85656,35,39),(0xb4e80,35,52),(51532,38,44),(8725,39,43),(65928,39,46),(96149,39,50),(15534,40,44),(0xc3987,44,44),(0x10ed74,44,46),(0x4ce76,44,49),(29331,44,51),(0x25705c,44,52),(0xa2cfc,44,55),(0xb4eb9,46,48),(0x10c571,46,53),(47772,46,55),(0x7381a,47,48),(0x155073,48,50),(7977,48,51),(0x39c02,48,55),(0x58de3,50,53),(0x424a8,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(72654,![1,4,3,-1,-1,1,2,-2,-1,-3,-3,3,0]),(0x2c86a,![0,0,0,1,0,-1,2,3,0,-4,1,-2,-1]),(1556,![1,30,40,-3,-2,-11,34,-28,-29,-36,11,19,27]),(5261,![3,-1,-1,0,0,0,2,1,1,-4,-1,1,-2]),(2872,![26,-14,-12,1,4,2,20,13,7,-40,-15,6,-20]),(828,![40,-17,9,39,8,-18,-20,-8,-15,8,5,1,10]),(227,![10,10,23,-7,-27,-40,1,13,37,9,-9,8,-3])]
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
theorem conclusion : AffineWireTree.Solves t1556 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1556

namespace W113Vega13.C00.N1560
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1560
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1560.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xb5dda851b6e427754,0x1000200111100,[.raw 2 0x1fff55f 36 0x12c027d394b3504f1344b3007842f162a052803271e1f02981d028e1b1e1732140cf21b]⟩,⟨2,0xb8dfcc52a70318476,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x5eac61f45e77dbd06,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x220d400a64ca7de14,0x1011020000111,[.raw 2 0x1d7ffd5 12 0x138020134012f012b020608]⟩,⟨2,0x76438d77efc45ee62,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13802012b020604]⟩,⟨2,0xa6e5926656703bafa,0x110101001112,[.raw 2 0x35ddf57 12 0x13901380130020608013102]⟩,⟨2,0x6c43d8fccee6035bc,0x1001010110002,[.raw 2 0x1f775ff 12 0x13102013901380130020608]⟩,⟨2,0x1b3d673b3c963bd8a,0x110101201110,[.raw 2 0x35ddf57 27 0xa3905320f30052e052c01270a230421021d041902151917013102]⟩,⟨2,0xbcd257202f081330,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x1cd52325233d0f3cc,0x100201011011,[.raw 2 0x37fdd75 14 0x13902013801340130020902060a]⟩,⟨2,0xd46ad90338006db2,0x100101011012,[.raw 2 0x37ddd77 12 0x13902013801310130020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1560.length) := [(0x4cd89bb0ee76ba660,2,39),(0x80a52e58299c1a300,6,39),(0x743a105980800600c,13,13),(0x5c54e2f3c8d68ce160,13,35),(0x703370b0b176074ef4,13,44),(0x7d381f1aeb1d15a34,13,47),(0xee98ce5adae8998b2,13,48),(0xa04b6053b4eec0f6,13,54),(0x3fa5e388830610ee8,13,57),(0x1030094b3fefd508e0,15,47),(0x990f0933972966b20,16,35),(0x47cfbc415a7a8aa4,16,47),(0x1824debd335f9dc4,17,47),(0x11fe1e42c1879a6faa,17,56),(0x6e5380eccf72709f6,21,46),(0x19f6d6deb9ea5bc8f8,22,35),(0x841705879d81d4e24,24,29),(0x17831ef81dcc7600c,24,39),(0x1989d8cd4c4a99e3c0,24,47),(0x40c669e8ec03b66a22,24,48),(0x36f04cd0889baa4502,24,52),(0x1b447ec3112225fe7a,24,54),(0x9e3f74544c7482f34,24,56),(0xe0b6c7143fb21a774,25,25),(0x73c453a312856f65c,25,29),(0x1fb6f104774a39b75e,25,48),(0x1b3e744f4bf64f9a52,25,52),(0x4a7d9cee418df4ac,25,54),(0x114745bb2183871c18,26,44),(0xeeeb8ab3bc377ae1a,26,48),(0xcddb8e50c0b98f54,26,56),(0xabf18a31409bd117a,26,57),(0x49e0baeca39af44bc,27,29),(0x1dfc1f74fd3a49878,27,47),(0x26701aa024a1bc7b6,27,52),(0xb6da0cee5c4f77fbe,27,56),(0x451e868a9fd8be58c,29,29),(0x72c717fe9091d0054,29,30),(0x13708044c2f3c98d0,29,31),(0x8fb194cd6034652bc,29,32),(0x16d37433f0627fde12,29,47),(0x3c6699885ee655906,29,50),(0x125cbfc91729c11302,29,52),(0x65c2ea7701a0da17a,30,54),(0xa5ec4d8314a3afd28,30,56),(0x3da267e76d99f2bf0,31,31),(0xef1421512fdda4fb4,31,46),(0x125a6f78a15ecee9f2,31,50),(0xfa44ed6759d841d90,31,56),(0xa0507fe21a8ec59a,32,39),(0x33e5fffe41446ff386,32,48),(0x40aa24b3d2ff7d21a8,32,52),(0x113042b470c6e0e056,32,54),(0x14f4c2d91a5558d5ee,32,57),(0xb74ebda0b0268265a,33,48),(0x169813683e71951b8e,33,57),(0x15cdbe6ba044da385,38,47),(0x409772cca4d25dc44,38,57),(0x11955922cf2fd1a8,39,39),(0x4f5798b1fa46db05f,39,43),(0x23e1bd7a54e40935f,39,44),(0x9dcaf51c8c0d99bb,39,46),(0x582bc2e852e349218,39,50),(0x3ad903678791d74a,39,54),(0x6f592557f584751a,40,47),(0x32395b1c8dfb29ea3,41,47),(0x623f9dde5b744a85,42,56),(0x2b0385eee0e23eba96,43,44),(0x127f244c9750eb26b8,43,52),(0x28c6671d5b2448d8a,43,55),(0x3343b7f5f5df9c2693,43,56),(0x3cbc306f94532855ed,43,57),(0x758e70b3a2dd20f695,44,44),(0xfb960966f434fc15e,46,46),(0x298ff77e2b6b9249fe,46,48),(0xc4e0c6db6dbdff433,46,54),(0x2df6e836e9c750f2f4,47,53),(0x358be8fad47f9024de,48,50),(0x15671ffea7c316372a,49,52),(0x3cb200516977744647,50,52),(0x21fb60929c87949d85,50,54)]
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
theorem conclusion : AffineWireTree.Solves t1560 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1560

namespace W113Vega13.C00.N1562
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1562
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1562.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x569043cecda00b9c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,0x21d5e30808c910b30,0x2000100111100,[.raw 2 0x3fdf55f 31 0x12c0202de3a7d387d3702de3601e1347d2f012913275a1d320e320d03f417]⟩,⟨2,0xdf00ff968647a840,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0xf38730070e7d0882,0x210010000111,[.raw 2 0x3df7fd5 23 0x13a0205370f3605340f2b0127041d02180212040d1913]⟩,⟨2,0x4c23dc0ac84bf8d8,0x110020000111,[.raw 2 0x35fffd5 25 0x13a0205360a3414330a2f052c0127021d08190c1814062315]⟩,⟨2,0xd65ab4afbf2522d6,0x110010000112,[.raw 2 0x35f7fd7 34 0x13a0205d5361935193003c22c092a01273224501f01be1d01be1750145012099719]⟩,⟨2,0xef2a53d5eb737ee8,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201300206020106]⟩,⟨2,0x35d9e1b3f2c47c90,0x110101201110,[.raw 2 0x35ddf57 10 0x1300206020106013102]⟩,⟨2,0x86e7afd04d612e0c,0x1001010210011,[.raw 2 0x1f77df5 10 0x1310201040130020604]⟩,⟨2,0xb472fc520ffd9910,0x1021010100100,[.raw 2 0x1f777df 8 0x139020133020104]⟩,⟨2,0xb0c96237c2f84590,0x120101011001,[.raw 2 0x37ddd7d 8 0x133020139020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1562.length) := [(0x27414f248dd582a70,1,13),(0xefbdade4360a06d8,1,17),(0x423de962f6df65b88,1,24),(0x15e45b3e91a2c4cd0,1,26),(0x9c494f26862d2d0,1,38),(0x125043589de37fb78,1,39),(0x1ef02cb8e541e49c4,3,13),(0x460a108bb90841c,6,39),(0x3fae556a59be19b70,13,29),(0x4484325f9d6957dc,13,39),(0x8dd9debe6b4395336,13,44),(0x8f1aab9fdf058a3c,13,48),(0x3c58809973dfa7d26,13,52),(0xfb1617f95b33b4dc8,13,54),(0xb6a513fd74f2f583c,13,58),(0x4087a692a24d41cc,14,39),(0x5e50b92ee1efdf634,14,58),(0x2684d1d42404d453e,15,47),(0x4f056d4fd1b4336d4,16,44),(0x2550682e5db5e5fc8,16,47),(0xe2c79088ad89a870,16,58),(0xbcd079986af6624,17,39),(0x3252e0a666c6ddffc,18,44),(0x3365df49b1ae9980,20,29),(0xb76b037196096fe0,24,29),(0x1bce670fe4803ccc,24,39),(0x1e0dbce5a90c31e6a,24,47),(0x58bb84d3e3cada80c,24,48),(0x6b3edcdccd68e1b1a,24,52),(0x81d352ff1de958f8,24,53),(0x349f5836e7de8d9b8,24,54),(0x47a28a2916fbd6e20,24,56),(0x1c038838c475aa950,25,25),(0xa08ee8359a2a4f80,25,31),(0x15c473745c234b88,25,39),(0x12e1513eff38cb244,25,46),(0x6225938ab61558d10,25,48),(0x2f5e0211ffd38345e,25,52),(0x3908923c16d610b9c,25,53),(0x38606e1f20a0511a8,25,54),(0x3a4cec0f2c6de9a68,25,56),(0x2baa5d0f06b5458,26,29),(0x2adc0547850676e88,26,47),(0x2f37b2c2061c1284c,26,48),(0x119ac7c63d549b854,26,52),(0xb5f34c2f9e61ac88,29,29),(0x3aee168529cef46c0,29,35),(0x2140ed264110a4fc,29,39),(0x5eb939ad3d9180fc0,29,43),(0x235e00f2e1517c1bc,29,44),(0x17b0cea96d00b10b4,29,46),(0x357c1181ecd59d498,29,47),(0x31bc47c3cc3cdd3fe,29,52),(0x1195fdc05e6de2514,29,54),(0x94091542ecd97d62,30,47),(0x1115973886a79da20,31,46),(0x32408adfdb9024e0,32,39),(0x48a10696fcd7c80e,32,52),(0x1bd8aa2e6a724e1c0,33,47),(0x44766b13a8dd241c,33,52),(0x18be1d04869a4ac7d4,36,46),(0x1e1afb9eb90867acc,36,57),(0x48433b550399be88,39,44),(0x56a84cbbd3a84794,39,50),(0x68564c2259cb51ca,39,57),(0x182c725176ef27a1,40,47),(0x3eed464cb1d2dc3,41,47),(0x10bdb6c268a5ca3bfe,43,44),(0x57ed6115d23b86d2a,43,54),(0x132c193c9ececc8ec,43,56),(0x1c3df9ab7b8d6665e,46,48),(0x172af78239f570c66,46,52),(0xa4324bb1f552c438,46,53),(0x41656fa1642f8ce6,48,56),(0xa09f489ddb5064c6a,48,57),(0x138b028b16ad994ea,49,56),(0xbe6ed29ca421f9468,50,52),(0x1ba3c61753b268d42,53,56),(0xa6957e3add85adca2,54,57),(0x132c193c9ececc8ec,56,57),(0x295100930d5e880ee,58,58)]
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
theorem conclusion : AffineWireTree.Solves t1562 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1562

namespace W113Vega13.C00.N1563
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1563
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1563.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x456f6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x1bffe,0x1000200111100,[.raw 2 0x1fff55f 27 0x12c021935643401962f192d042a01270a1e3c1d1e1b0a17029315]⟩,⟨2,48550,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13a0138012b06013202]⟩,⟨2,62974,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201300206020106]⟩,⟨2,79518,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,5821,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013802]⟩,⟨2,96690,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13a02013202]⟩,⟨2,40326,0x1001010210011,[.raw 2 0x1f77df5 10 0x1310201040130020604]⟩,⟨2,0x2040c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013a02]⟩,⟨2,8204,0x1021010100110,[.raw 2 0x1f777d7 8 0x139020104013302]⟩,⟨2,74087,0x110101201100,[.raw 2 0x35ddf5f 10 0x1300206040131020104]⟩,⟨2,52628,0x120101011001,[.raw 2 0x37ddd7d 8 0x133020139020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1563.length) := [(4811,0,0),(9572,0,1),(9531,0,2),(9734,0,3),(9636,0,4),(9480,0,5),(9490,0,6),(9522,0,7),(9669,0,8),(9649,0,9),(9462,0,10),(9618,0,11),(9608,0,12),(4789,1,1),(0x6d6baa,1,2),(9615,1,3),(9592,1,4),(9538,1,5),(9570,1,6),(9556,1,7),(9601,1,8),(9600,1,9),(9560,1,10),(9612,1,11),(9576,1,12),(0x270cc,1,22),(0x110c9d,1,29),(23319,1,33),(0x35c4e4,1,35),(80311,1,39),(0x464449,1,43),(0x1e583d,1,46),(0x392d0,1,47),(0xea360,1,48),(0xb942a,1,54),(0x3805c,1,56),(4797,2,2),(9540,2,3),(9573,2,4),(9625,2,5),(9613,2,6),(9549,2,7),(9552,2,8),(9548,2,9),(9573,2,10),(9525,2,11),(9581,2,12),(4880,3,3),(9702,3,4),(9439,3,5),(9378,3,6),(9552,3,7),(9680,3,8),(9653,3,9),(9318,3,10),(9558,3,11),(9644,3,12),(0x19c7d,3,13),(0x3fab65,3,44),(0x305163,3,52),(0x336df6,3,54),(0x28d448,3,58),(4817,4,4),(9486,4,5),(9434,4,6),(9594,4,7),(9625,4,8),(9617,4,9),(9456,4,10),(9572,4,11),(9588,4,12),(4842,5,5),(9716,5,6),(9588,5,7),(9491,5,8),(9479,5,9),(9718,5,10),(9548,5,11),(9522,5,12),(4865,6,6),(9604,6,7),(9443,6,8),(9499,6,9),(9794,6,10),(9546,6,11),(9518,6,12),(4786,7,7),(9561,7,8),(9579,7,9),(9582,7,10),(9586,7,11),(9610,7,12),(4799,8,8),(9612,8,9),(9469,8,10),(9579,8,11),(9597,8,12),(4797,9,9),(9497,9,10),(9609,9,11),(9599,9,12),(4890,10,10),(9546,10,11),(9490,10,12),(4786,11,11),(9554,11,12),(4788,12,12),(0x105327,13,44),(0x72736,13,48),(0x6b8a5,13,54),(0x5e64c,20,47),(36533,23,47),(0x1199a2,24,48),(0x4bc60,24,52),(11289,24,56),(0x1c7dc,25,29),(0xc076c,25,44),(0x2814a,25,47),(0x5b9b9,25,48),(0x17a3f0,25,52),(94601,25,53),(0x9f58a,25,56),(0x972f2,26,47),(0x3e31d,26,52),(0x5412d,26,56),(15512,28,29),(25119,29,29),(0x26850,29,36),(0x8407f,29,43),(0x78172,29,46),(46116,29,47),(77714,29,51),(0x679ac,29,52),(0x1b440,29,53),(0xb369d,29,54),(0x807e5,29,58),(0xdd24c,33,47),(0x8b91e,33,52),(0x1fa4dc,35,53),(0x30ce6e,35,54),(0x62934,35,55),(0x2945a0,35,58),(0x9451d,36,46),(0x1209f1,36,47),(19171,39,58),(51034,41,47),(0x178a95,43,48),(0x137edd,43,52),(0x2f410,43,53),(0x186324,43,54),(0x94bb5,43,55),(0x46a21,43,56),(0x2d03c6,44,44),(0x50054,44,54),(41799,44,56),(0x2586fa,46,48),(0x188b82,46,52),(0xb81f0,46,53),(0x197d7,46,54),(0xa24bb,46,55),(24987,46,58),(0xb1276,47,52),(0x226f0d,48,50),(0x126e52,48,57),(0x2d66a,53,56),(0xaf29f,54,57),(0x2f51f,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1a8fb,![2,0,2,-1,-2,0,2,2,3,1,-3,-3,-4]),(746,![26,9,-8,39,22,-28,-38,-2,18,19,-40,3,12])]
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
theorem conclusion : AffineWireTree.Solves t1563 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1563

namespace W113Vega13.C00.N1565
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1565
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1565.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x71deb,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c020f3905340f3205310f2f052e052b021e0a1d0219060d2317]⟩,⟨2,14402,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,62039,0x1000200111100,[.raw 2 0x1fff55f 30 0x12c027d3503db3404d82f0e2a01290527321f01be1d321c01961b08cc15]⟩,⟨2,65914,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,0x3ae6f,0x100101211000,[.raw 2 0x37ddd7f 25 0x138020a34052e052c1e22041d021b021a08160615080e2815]⟩,⟨2,28145,0x1001010210001,[.raw 2 0x1f77dfd 29 0x131020f380a360f321430052e0a2c01270221021f041d041532012819]⟩,⟨2,4433,0x110101201100,[.raw 2 0x35ddf5f 10 0x1300206040131020104]⟩,⟨2,57561,0x110101201110,[.raw 2 0x35ddf57 29 0xf380a360f321430052e0a2c01270221021f041d041532012819013102]⟩,⟨2,59833,0x1001001211001,[.raw 2 0x1f7dd7d 14 0x13602013401320130020902010a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1565.length) := [(859,0,0),(1992,0,1),(2168,0,2),(2371,0,3),(2129,0,4),(1801,0,5),(2612,0,6),(2118,0,7),(2432,0,8),(2301,0,9),(1420,0,10),(2586,0,11),(2315,0,12),(0xe726b,1,1),(2163,1,2),(2202,1,3),(2087,1,4),(2021,1,5),(2224,1,6),(2134,1,7),(2235,1,8),(2181,1,9),(1973,1,10),(2251,1,11),(2179,1,12),(87304,1,14),(0x73d6b,1,25),(0xf65c3,1,29),(0x19d91,1,39),(0x6d1db,1,46),(0x39b69f,1,47),(0x1fd45c,1,50),(0x399d41,1,57),(1070,2,2),(2087,2,3),(2095,2,4),(2186,2,5),(2020,2,6),(2134,2,7),(2074,2,8),(2122,2,9),(2272,2,10),(2032,2,11),(2110,2,12),(982,3,3),(2156,3,4),(2348,3,5),(1818,3,6),(2139,3,7),(1933,3,8),(2027,3,9),(2528,3,10),(1838,3,11),(2037,3,12),(0x1513c6,3,13),(80535,3,26),(0x1bf943,3,35),(0x32144b,3,43),(0x25edca,3,46),(0x4897ba,3,49),(0x2581f7,3,50),(0x8733c,3,51),(1111,4,4),(2130,4,5),(2215,4,6),(2091,4,7),(2153,4,8),(2100,4,9),(1979,4,10),(2171,4,11),(2122,4,12),(888,5,5),(2503,5,6),(2104,5,7),(2389,5,8),(2257,5,9),(1565,5,10),(2529,5,11),(2262,5,12),(816,6,6),(2116,6,7),(1778,6,8),(1949,6,9),(2834,6,10),(1604,6,11),(1927,6,12),(1071,7,7),(2134,7,8),(2150,7,9),(2122,7,10),(2140,7,11),(2160,7,12),(940,8,8),(2021,8,9),(2646,8,10),(1780,8,11),(1987,8,12),(1021,9,9),(2403,9,10),(1949,9,11),(2073,9,12),(589,10,10),(2876,10,11),(2387,10,12),(800,11,11),(1923,11,12),(1038,12,12),(0x2e0d6,14,56),(0x45c87,15,47),(66077,20,55),(0x572b2,22,53),(47903,23,29),(19859,24,29),(25067,25,29),(337,25,39),(0x907d3,25,48),(0xc602a,25,52),(85138,25,54),(0x29b16,26,29),(0x64fe6,26,44),(0x1d6f5,26,52),(0x1fd3d,26,54),(7599,27,29),(44210,29,30),(11814,29,41),(0x11410e,29,46),(0x1ebd0,29,47),(0xd7e18,29,49),(35322,29,52),(0x166b26,29,56),(0xac421,33,44),(0x468211,35,44),(6914,35,52),(0x79476,35,56),(6611,36,46),(48405,39,43),(0x192d3,39,46),(57068,39,56),(15867,39,57),(36187,41,47),(0x65382,43,47),(0x16c614,43,48),(0x200a73,43,52),(0x182a4b,43,53),(0x36458,43,54),(0xe3f06,44,50),(0x21f9f,44,54),(0x1b6896,46,48),(0x196147,46,52),(0x1571ca,46,53),(0x89b0d,46,55),(0x14a6ea,47,47),(0x16c5f6,47,52),(1003,47,56),(0x160722,48,50),(0x23d18,48,53),(0x28eed,48,56),(0x27620c,48,57),(0x156671,50,52),(0x2ea7b,50,53),(0xdd86e,50,54),(0x14cda4,50,56),(0x8dc57,51,56),(0x9534a,52,52),(0x2cd261,52,57),(0x2c7b5,53,53),(0x2b6a0,53,57),(0x2af33c,54,57),(0x133a41,55,56),(0x4ffe3,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1d0ff,![2,-1,1,-1,-2,1,2,2,3,1,-2,-3,-4]),(1737,![26,7,-5,-16,3,23,-29,1,-20,-10,40,-30,-10])]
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
theorem conclusion : AffineWireTree.Solves t1565 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1565

namespace W113Vega13.C00.N1566
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1566
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1566.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1faadbc78011f1a64,0x1000200111100,[.raw 2 0x1fff55f 29 0x12c027d397d3502c53403c22f032a07290527501d321c01c81b07b615]⟩,⟨2,0x259bcdcc0d47a90358,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x12c0219327d3132307d2f042a012701c823281e321d141901fa15]⟩,⟨2,0x7c5f810e5c90ac64,0x1001200111100,[.raw 2 0x1f7f55f 21 0x12c0209042d392d340f321e2f0129101f061b640f]⟩,⟨2,0x125387ede837b9ed44,0x100100211100,[.raw 2 0x37dfd5f 34 0x12b0202de39643664346431642f01af2e06280e270182196416018c15460d068719]⟩,⟨2,0x2f397e82e9f826cdc4,0x110101001112,[.raw 2 0x35ddf57 12 0x139012f012c020208013102]⟩,⟨2,0xbdd8e60f5202105c8,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x1b630206f1bfcefc24,0x1001010111102,[.raw 2 0x1f7755f 19 0x5360531052d0220041a0218020e0f0f013902]⟩,⟨2,0x1437062b43464fc92c,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x13e0dad5d463340238,0x100101211000,[.raw 2 0x37ddd7f 25 0x138020a34052e052c1e22041d021b021a08160615080e2815]⟩,⟨2,0x354413cd52414ad4c,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012c020904]⟩,⟨2,0x44c6d89d06eb73b2c,0x111011200011,[.raw 2 0x3575ff5 27 0x19327d3132307d2f042a012701c823281e321d141901fa15012c02]⟩,⟨2,0x2c668450ca6fc6b58c,0x1000120110100,[.raw 2 0x1fdf5df 23 0xf340532052e0a2c052b021b02190218040e1413012f02]⟩,⟨2,0x2010d35914357f3cc,0x110101201100,[.raw 2 0x35ddf5f 10 0x1300206040131020104]⟩,⟨2,0x7b8dd8d1b0413a390,0x1011010200111,[.raw 2 0x1d77fd5 25 0xa34052e052c1e22041d021b021a08160615080e2815013802]⟩,⟨2,0x182c43b85e8a6cc8d8,0x110021000111,[.raw 2 0x35fdfd5 12 0x132020134012f012c020908]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1566.length) := [(0x1c1fde3a3f75617778,1,33),(0x396277bb69d4cedc38,2,39),(0x2a492461cf87aba680,13,13),(0x5b0009ba1f9851960,13,22),(0x47d768dbf29d35a90,13,26),(0x14d0a152b079a38858,13,33),(0xc1fce67bb041de1ff8,13,35),(0xd88c2955a765c6bb64,13,44),(0x26d3c08ea3dcb2ee30,13,47),(0x144b0eadc4020f6e64,13,54),(0xb2a299053e5796b5c,13,55),(0x32d45a8da8077a140,14,14),(0x15ccfb1ae724406d08,14,16),(0x5b796f55c949d3570,14,22),(0x565e8bd7eea9658618,14,47),(0x15dec657046cb23428,16,35),(0x130b195cfee1e77b14,16,43),(0x10034f3742115b3ac8,16,47),(0x13ce5593afa856300,17,39),(0xfdb52b978d9ef02d8,17,43),(0x462140d7d9343cec8,17,56),(0x35c07a0807901a8c8,20,25),(0x6158125bf900bbd55c,20,46),(0x15eefa240a228a80,21,25),(0x1f8b33bbfbd46acfec,21,52),(0x1dcbe1de9354537848,22,26),(0x2a70bd2965a3d80010,22,46),(0x16e50463aa7662873c,22,50),(0x2225369a5f25d83974,23,46),(0xa8e202cfbb3599d60,24,24),(0x12d7bae3162366dc28,24,27),(0x1b21ab24dd83c3cf4,24,39),(0x2d01b1fb4cef5f68c,24,48),(0x54f82e17251001d2c8,24,52),(0x30419fa23a8bced870,25,25),(0x18021a25155c24eda0,25,29),(0x2ba1068d8647b1fde0,25,52),(0x10d00fca2f22f4c8e0,25,54),(0xcc906a292b8cdfb4e,25,57),(0x1285012616d066a58,26,39),(0xbb6bdbe62eb9772bc2,26,48),(0x96455c020e9a7c050,27,29),(0x70eb7efd57f64ee784,27,57),(0x1a31838845a6f6d3d8,29,29),(0xcc24e6386feb63c6,29,39),(0x67e7214ebb7d2104,29,41),(0x3f0deb4f665295b3a8,29,52),(0x95c4f47cd997284c8,29,57),(0xc5342339fd46ee1e8,31,47),(0x78560d40dd5fbb3c4,32,44),(0x34e219bb3daf7d3c04,32,52),(0x20293eb3ed1664868,32,55),(0x5ecea23c9141298a86,32,57),(0x55f678ffa8873812,33,39),(0x3c0fd2db9eac86d518,33,43),(0x7454d0b71a0c987854,33,44),(0x1bc5178a83715addc8,33,47),(0x69caa2c45ccc9484a4,33,48),(0x1675b438e0d108734a,33,57),(0x108a6e144010b596c3,38,48),(0x6b6bfeeef0fc38600,38,56),(0xa08c0ad63dd2c61b5,38,57),(0x9d9fa36bb8d806ee,39,43),(0x43f71ffe72416a5c9,39,47),(0x36c790035f80f9a49,39,50),(0x4110b79fa226e2862,40,46),(0x7d7bc91c7a405d84c,40,47),(0x4c03f5c71605a0b22,41,46),(0x1ad27a3a0b9d86fe8,42,46),(0x59fcce075d722e143a,43,43),(0x54094e2c5524f4f83e,43,55),(0x34c90c3edcc6aca422,46,52),(0x467e6c9fc75fefcbd8,46,53),(0x75bedc73e3868ba2a6,50,53),(0xf7f88d07c5b1c3b0ac,50,57)]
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
theorem conclusion : AffineWireTree.Solves t1566 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1566

namespace W113Vega13.C00.N1567
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1567
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1567.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,96827,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,0x896bb,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02053705330532052f052b021d02190218040d0f13]⟩,⟨2,5579,0x1000200111100,[.raw 2 0x1fff55f 29 0x12c0219356434193001962f032a012901270a1f321d281b0a17029317]⟩,⟨2,21747,0x1021010100110,[.raw 2 0x1f777d7 8 0x137020c04013302]⟩,⟨2,89668,0x120101011001,[.raw 2 0x37ddd7d 8 0x133020137020c04]⟩,⟨2,0x1f0be,0x110110200110,[.raw 2 0x35d7fd7 36 0x58a3703a93402f7323230322f04d82b0d2a07296e1f01961d14130284100a9419013602]⟩,⟨2,54774,0x1001001211001,[.raw 2 0x1f7dd7d 36 0x13602058a3703a93402f7323230322f04d82b0d2a07296e1f01961d14130284100a9419]⟩,⟨2,41363,0x1001001211011,[.raw 2 0x1f7dd75 37 0x136020104643702ac3401af324b3102de30192f642b0228012702260a1d3c1b280e03c21b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1567.length) := [(26174,0,0),(52408,0,1),(52446,0,2),(52355,0,3),(52245,0,4),(52468,0,5),(52398,0,6),(52487,0,7),(52390,0,8),(52466,0,9),(52336,0,10),(52217,0,11),(52338,0,12),(26212,1,1),(52373,1,2),(52377,1,3),(52435,1,4),(52338,1,5),(52360,1,6),(52384,1,7),(52340,1,8),(52369,1,9),(52408,1,10),(52453,1,11),(52421,1,12),(0x17ae44,1,13),(0x61067,1,14),(0x2b3ad,1,24),(0x1dc174,1,43),(0x2fd91c,1,44),(0x1b1088,1,47),(0x402ea6,1,50),(0x1c5dab,1,55),(26198,2,2),(52365,2,3),(52418,2,4),(52391,2,5),(52556,2,6),(52393,2,7),(52522,2,8),(52417,2,9),(52334,2,10),(52233,2,11),(52175,2,12),(0x20900a,2,54),(26215,3,3),(52383,3,4),(52370,3,5),(52371,3,6),(52372,3,7),(52355,3,8),(52394,3,9),(52417,3,10),(52482,3,11),(52476,3,12),(0xe9480,3,29),(1426,3,39),(0x1525dd,3,43),(0x252d9a,3,44),(27859,3,46),(0x477ecb,3,47),(26127,4,4),(52434,4,5),(52173,4,6),(52441,4,7),(52195,4,8),(52399,4,9),(52483,4,10),(52548,4,11),(52624,4,12),(26189,5,5),(52506,5,6),(52362,5,7),(52504,5,8),(52363,5,9),(52312,5,10),(52233,5,11),(52193,5,12),(26412,6,6),(52451,6,7),(52815,6,8),(52465,6,9),(52196,6,10),(51857,6,11),(51820,6,12),(51318,6,29),(0x5a1e1,6,36),(26179,7,7),(52421,7,8),(52368,7,9),(52351,7,10),(52286,7,11),(52264,7,12),(26402,8,8),(52476,8,9),(52226,8,10),(51907,8,11),(51903,8,12),(26174,9,9),(52332,9,10),(52279,9,11),(52241,9,12),(0xa798f,9,54),(26258,10,10),(52709,10,11),(52658,10,12),(26601,11,11),(53151,11,12),(26557,12,12),(0x8196b,12,35),(0x20c843,12,55),(8291,13,39),(0x843b0,13,47),(0x3f8fa,13,48),(0xae7ab,13,52),(0x2568c,13,54),(0x9e9b6,14,48),(0x3002d,15,54),(0x19a80,16,47),(0x2a53e,19,54),(71287,19,55),(18228,22,43),(0x41d64,24,44),(0x48315,24,48),(0x21c15,24,52),(0x3355d,25,52),(1750,26,39),(0x34663,26,44),(0x22e22,26,54),(0x45a7b,27,54),(0x4f81a,29,29),(54325,29,31),(0x105771,29,43),(0x107615,29,47),(0x7d5d1,29,52),(0x3214d,29,54),(0xaddb4,29,55),(0x217fe,31,51),(49674,32,36),(82358,32,52),(53072,32,53),(0x4694d,32,54),(4353,33,39),(0x425c3,33,44),(0xc7d15,33,48),(0x24c39,33,52),(0xfe54e,35,47),(82796,35,53),(0x52039,35,54),(0x1014de,36,43),(23926,38,48),(73923,39,43),(2150,39,50),(58542,39,55),(31663,43,44),(0x26d200,43,48),(0x2f9ecc,43,52),(0x13df69,43,53),(0xebd2f,43,54),(70127,44,53),(0xaded0,46,47),(9530,46,52),(0xc4b96,47,47),(0x238b1f,47,52),(0xb8469,47,55),(0x154ac9,48,50),(0x2e0d9e,48,55),(0x86c22,49,54),(0x7e624,50,53),(0x239f49,51,52),(0x3a2736,52,55),(0x15cd8d,53,55),(0xa6e7e,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1432,![4,-2,10,-4,-12,8,30,5,28,6,-14,-39,-40])]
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
theorem conclusion : AffineWireTree.Solves t1567 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1567

namespace W113Vega13.C00.N1573
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1573
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1573.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x646ee4c,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020538053505320531052f052e052b041d0219040d0f15]⟩,⟨2,0xe09af2c,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201360131012f06]⟩,⟨2,0x86d409e,0x110101201110,[.raw 2 0x35ddf57 21 0x536053405330f30052f0421021e04190f11013102]⟩,⟨2,0x3f21a18,0x110121001110,[.raw 2 0x35ddf57 8 0x138020604013102]⟩,⟨2,0x53aa3cd,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x54a89ea,0x110101200110,[.raw 2 0x35ddfd7 23 0x53605330a300220021f021d04190a0f0131012f012c06]⟩,⟨2,0xb57f4f3,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402013202]⟩,⟨2,0x30775de,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020138020604]⟩,⟨2,0xb5269,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩,⟨2,0x197c022,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13702013402]⟩,⟨2,0x6326bf,0x110120001110,[.raw 2 0x35dff57 8 0x138020131020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1573.length) := [(62410,0,0),(0x1e7ed,0,1),(0x1e86f,0,2),(0x1e85d,0,3),(0x1e926,0,4),(0x1e7e8,0,5),(0x1e7a6,0,6),(0x1e800,0,7),(0x1e6ff,0,8),(0x1e882,0,9),(0x1e973,0,10),(0x1e8f9,0,11),(0x1e93e,0,12),(62530,1,1),(0x1e820,1,2),(0x1e864,1,3),(0x1e857,1,4),(0x1e887,1,5),(0x1e859,1,6),(0x1e85b,1,7),(0x1e81e,1,8),(0x1e7e5,1,9),(0x1e878,1,10),(0x1e842,1,11),(0x1e831,1,12),(62509,2,2),(0x1e81d,2,3),(0x1e83a,2,4),(0x1e7f3,2,5),(0x1e822,2,6),(0x1e823,2,7),(0x1e828,2,8),(0x1e89d,2,9),(0x1e854,2,10),(0x1e862,2,11),(0x1e866,2,12),(62473,3,3),(0x1e84a,3,4),(0x1e82a,3,5),(0x1e854,3,6),(0x1e82c,3,7),(0x1e848,3,8),(0x1e85b,3,9),(0x1e842,3,10),(0x1e838,3,11),(0x1e82d,3,12),(0x33a7d990,3,22),(0xfe2804a8,3,35),(0xb07563be,3,48),(0x68bf2747,3,51),(0x752f6eca,3,52),(62330,4,4),(0x1e891,4,5),(0x1e8ea,4,6),(0x1e89f,4,7),(0x1e9e5,4,8),(0x1e802,4,9),(0x1e6b5,4,10),(0x1e77d,4,11),(0x1e725,4,12),(62523,5,5),(0x1e849,5,6),(0x1e848,5,7),(0x1e7f7,5,8),(0x1e808,5,9),(0x1e88d,5,10),(0x1e84d,5,11),(0x1e85f,5,12),(62475,6,6),(0x1e81f,6,7),(0x1e77b,6,8),(0x1e820,6,9),(0x1e909,6,10),(0x1e893,6,11),(0x1e8af,6,12),(62498,7,7),(0x1e7b5,7,8),(0x1e842,7,9),(0x1e8a9,7,10),(0x1e85f,7,11),(0x1e891,7,12),(62283,8,8),(0x1e875,8,9),(0x1ea10,8,10),(0x1e91a,8,11),(0x1e977,8,12),(62516,9,9),(0x1e7f1,9,10),(0x1e83d,9,11),(0x1e844,9,12),(0xa5d6408,9,44),(0x5b3f8b03,9,48),(62276,10,10),(0x1e766,10,11),(0x1e6d7,10,12),(62443,11,11),(0x1e79b,11,12),(62396,12,12),(0x16db188,12,43),(0x361dd67d,12,44),(0x62932581,13,44),(0x4bad1630,13,47),(0x82c3452,13,48),(0x136f6fcf,13,51),(0x1f69eab6,14,48),(0x15c61ba8,14,51),(0x62a3cc7,15,29),(0x6129aad,15,47),(0x85717c,17,29),(0x17221195,17,47),(0xe1eb411,17,48),(0x19a106a3,18,44),(0x2c1da2,18,46),(0x727de9,19,29),(0x1d6c5c1,20,43),(0x1d369a7,20,44),(0x26b152,20,53),(0x454940b,21,29),(0x6b579c2,22,53),(0x69132b,24,47),(0xd70fbd3,24,48),(0x104ecc99,25,29),(0xc948df0,25,56),(0x27a6cb9c,26,44),(0x69ea27d,26,48),(0x9f7a934,29,30),(0x89173f5,29,32),(0xda70e58,29,33),(0xd9fb984,29,50),(0x1bbf868b,29,51),(0x1708820a,29,54),(0xaa21c0a,31,36),(0x10e5ca0a,31,56),(0x30ff13d1,32,47),(0x26871de2,32,52),(0x18f2c6c8,32,54),(0x20213eef,33,48),(0x1649c7e5,33,56),(0x1c13e104,34,47),(0x7959e43a,35,51),(0xff384784,35,54),(0x5e77afa1,36,36),(0xee4b0361,36,43),(0x106c8d4b8,36,46),(0x153493322,36,53),(0x5a30cadf,43,48),(0x3091815b,43,49),(0x4df17fb9,43,51),(0x1bff09ec,43,52),(0x799c600,43,56),(0x25b6a6fb,44,52),(0x20380c63,45,46),(0x7232554f,46,48),(0x6795626d,46,49),(0x641dd07a,46,51),(0x21212a30,46,52),(0x3ee18a8,47,48),(0x23d51d1e,47,49),(0x84322dc,47,51),(0x6beddc2,48,53),(0x2a44e0bd,48,56),(0x1155b933,49,51),(0x1ec2771a,50,56),(0x1403efd3,51,51),(0x68704ca1,51,53),(0x21ed42e,52,52),(0x3b8287f5,54,54),(0x4bee25f1,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5f4b5,![26,1,2,0,-33,7,15,9,39,-4,-40,-20,-27]),(0x632d5,![31,-39,37,0,-12,-39,-21,-12,1,40,-8,13,17]),(0x3a998,![4,0,0,0,1,2,-3,-1,-2,0,1,-2,-2])]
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
theorem conclusion : AffineWireTree.Solves t1573 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1573

namespace W113Vega13.C00.N1574
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1574
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1574.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xdc23cb319f106db000da,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201360131012f06]⟩,⟨2,0xb2b0d0995ec32313e8,0x1020100110100,[.raw 2 0x1fdf5df 10 0x1360131012e06012f02]⟩,⟨2,0x215f16654ad1b51ccc94,0x1001010200110,[.raw 2 0x1f77fd7 27 0x133020a3828300a2f052e052b02281e2414231221021d0e193c17]⟩,⟨2,0x38e195ab69e279f9c7f4,0x1001010100210,[.raw 2 0x1f777f7 21 0x13302053805350a2d052c04210220021d020d0f11]⟩,⟨2,0x47258f988bea2910a872,0x1001010201110,[.raw 2 0x1f77f57 36 0x133012f012c064b3819374b324b3101af300129042801c82414212820321d321901fa19]⟩,⟨2,0x241db9cf2dabeb70f0be,0x110101200110,[.raw 2 0x35ddfd7 33 0x1438143614330a321e30052e052b0a2402210c1e0a1d061932190131012f012c06]⟩,⟨2,0x3189dcab406ff54c86bc,0x110101011201,[.raw 2 0x35ddd7d 21 0x53805350a2d052c04210220021d020d0f11013302]⟩,⟨2,0xfb785b02496e4e1cf48,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402013202]⟩,⟨2,0x40d61ac7adc5a945a496,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x8b26abd0c9bdfb4fd9c,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13702013402]⟩,⟨2,0x5fcc3bce2ea4dda7c394,0x1001010210001,[.raw 2 0x1f77dfd 23 0x131020a380536053405330f30052f0421061e14011913]⟩,⟨2,0x263a753107f70c9e1d3c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩,⟨2,0x19f6b9704e876355a7bc,0x2110101001110,[.raw 2 0x35ddf57 10 0x136012f012c06013102]⟩,⟨2,0x66d4adb86aa2cdd8866,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013802]⟩,⟨2,0x1473281f69f1836dba2,0x10110201110,[.raw 2 0x3dd7f57 14 0x133012f012e0224080138020b04]⟩,⟨2,0x1fef11b7d753edba0f4a,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1360131012f06012b02]⟩,⟨2,0xb3adb0cb81baf7b840e,0x110101210001,[.raw 2 0x35dddfd 36 0x4b3819374b324b3101af300129042801c82414212820321d321901fa190133012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1574.length) := [(0x46faf967cc24930f95ca,3,39),(0xe2f5ed4d7e6238b8fec,3,40),(0x322c0c5257e3abe32184,13,13),(0x2d85b58f2d5d0fa4e4d0,13,18),(0x2f59fd57671b85d529d4,13,29),(0x1ce8326ee8afc80ad4e52,13,44),(0x182f9dc3e82d6848fc9e4,13,47),(0x68b7203d2d3c7341242c,13,51),(0x1346cecafb3910ed34f5a,13,52),(0x798e017c57aaa3931a90,13,54),(0xc2be611e6f560f1049da,14,47),(0x234a5943b0a834d361ba,14,48),(0x11571b9e26afd53a0b06,14,51),(0xc340b1d73023ec7e5aea,14,55),(0x13ec0b18bfe3451b62580,15,47),(0x1b7a2ec15d8876ca3c08,16,29),(0x110d8411146632fd8c218,16,44),(0x2a3af19d6db1c1cddff0,18,43),(0x1254ae545bdc9a3c93440,18,44),(0xb7db1f082e8225e6a10,18,46),(0x6797228f6dcd3b14aba,19,44),(0x1a74158bb71bb4801f04,20,24),(0x5fec976b9d650bab87ce,20,51),(0x1859432319ae265d2bb6,22,43),(0x2411ccb639a27eaaae16,22,45),(0xb12da8788f99586028a0,24,34),(0x2b5ae71515d6d44a923dc,24,36),(0xfe6ee262d94c2b26d9ec,24,44),(0x17baa38a16fba7272a18,24,49),(0x299fd349fc52be519e6c,25,29),(0xfe88978869ea28d51636,25,45),(0x4846aa312c0aace48b38,25,53),(0x768c3262552a6b2af8be,25,56),(0xb305bd8bb63a21a526fc,27,36),(0x95bdee949215c78726c,29,32),(0x2d68186ecac5d65515c,29,38),(0xa160113097de278b330,29,39),(0x316f5f5965b0750c0e6,29,41),(0xa20ecd48e72a4eebd558,29,43),(0x1e8da587758a45b569ae,29,52),(0x79b153eadb6c457f1a10,31,36),(0x6ff422cc79e1d0eb8f0,31,45),(0xc9dcbe5762e3b72421a,31,47),(0x2e2a0b0814d348cc77e8,31,56),(0x5b78cd4a47f339891d8,32,36),(0x21b503df89455f8f9a958,32,54),(0x37b51e9dc36fd23baaac0,33,36),(0xdf882e2b65ef23084c,33,40),(0xc6294c788bf35df8a7dc,33,47),(0xd5a4512000e590e79354,33,48),(0x77190d7e1db84a8d38ee,36,38),(0x2b08bb2bd036ccac9502a,36,46),(0x2377406b0be9c21072962,36,53),(0x3a99cd046ab26ab9f73f,38,47),(0x415e43da12a63849974d,38,48),(0x155fe841888adb54592e,38,51),(0x16bbab9edf723b35b96c,38,56),(0x4156875f5b153c97d6c,39,46),(0x3e57c87c0fd455c75a1,39,47),(0x36b74349ae0e4e250447,39,51),(0xa3ea6fdadd1f84406f,39,54),(0xd906d877c1e953c102d,40,43),(0x18f67e6b50b757896de7,40,45),(0x1a3b0309f0233ff1f658,40,46),(0x1301b344e0c77f6255f,40,47),(0x110273727a1ab0495c3f,40,50),(0x33923cc7e3254e9ac173,40,56),(0x553874823968e30b7d9,41,53),(0x566648fe17c52562a79,42,50),(0xd3153db3c2384740ca5b,43,48),(0x5cd31688d5bcbd446019,43,56),(0x48c9db952e6e51eb799c,45,46),(0x1b92d24aafe0363d0158a,45,48),(0xc1ea4f3cb2add9221bff,51,54),(0x207018c897508ec5e5945,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1574 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1574

namespace W113Vega13.C00.N1575
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1575
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1575.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xd2c4ce01c4d9861d6,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c0201360131012f06]⟩,⟨2,0xf6272cdbbd6a951b6,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c02053705330f3205310f2f0a2e0a2b061d021902180a0d0a072319]⟩,⟨2,0xf7e69f3985b2ca12e,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201360131012f06]⟩,⟨2,0x15296b74077ff4566,0x1001010210001,[.raw 2 0x1f77dfd 23 0x13102053705361e3001270a230a21021f0a190a012313]⟩,⟨2,0x26371d4131b8b374a,0x1001010211001,[.raw 2 0x1f77d7d 37 0x131012f012c061e37553628332d32018c300f2e0f2b012a0a210420101e161d321901a51b]⟩,⟨2,0x147b4d539d9f8b19e2,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1330205370a30012814241e230821021d02190a001e13]⟩,⟨2,0x9768958b017f2f33c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402013202]⟩,⟨2,0x112fd0b29ea606d8e0,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x7fb79b9ebcefc1c8c,0x1201111000,[.raw 2 0x3f7d57f 12 0x1370201360131012d020108]⟩,⟨2,0x5871459d80bd06c88,0x110101211001,[.raw 2 0x35ddd7d 23 0x5370a30012814241e230821021d02190a001e13013302]⟩,⟨2,0x10fb57077f69580f96,0x110101200110,[.raw 2 0x35ddfd7 37 0x1e37553628332d32018c300f2e0f2b012a0a210420101e161d321901a51b0131012f012c06]⟩,⟨2,0x52728ead2f12e78c0,0x1110210000111,[.raw 2 0x15f7fd5 12 0x1360131012d020108013702]⟩,⟨2,0x3077568685eb38c6,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1320222020c06013702]⟩,⟨2,0x1018d2e203c8d869c,0x2110101001110,[.raw 2 0x35ddf57 10 0x136012f012c06013102]⟩,⟨2,0x5f4d1cc06b1c2f35e,0x2001010110001,[.raw 2 0x3f775fd 10 0x131020136012f012c06]⟩,⟨2,0x30b3f3d8154835322,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩,⟨2,0x2009d91eb61f19694,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1360131012f06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1575.length) := [(0x2df7b2a849f53cd3e,3,38),(0x22f40d21d1c4ae62,3,39),(0x5732ea0dccdd4d3678,12,13),(0x2d7260d4a1dd249fec,12,33),(0x1cad0020c6d2d47bc,13,13),(0x2cec18f829a8e98a4,13,18),(0xc1827bdf06c89dfa0,13,29),(0x449954f56ab2273e8c,13,47),(0x207d4ae3709038eec0,13,54),(0x11ea90d543842df4b8,14,54),(0x22c813d8f1bc946b0c,15,47),(0x101fc97bf45e9724a0,16,33),(0x422942ff97bd1e93d2,16,44),(0x32f169bd8c4f9d4960,16,51),(0xe992af31b5ce97fe,18,43),(0x256e40b101f7b14cba,18,44),(0xe992af31b5ce97fe,18,50),(0x77e4cbc1669b33dd8,20,46),(0xe8330a2dcec17bb72,20,51),(0x867df6b481f81d5d6,22,43),(0xe8330a2dcec17bb72,22,45),(0x10a9fa3dc2cbdec48c,24,25),(0x3c97b3c6b6af9e2654,24,36),(0x3b1b365a66184f820,25,44),(0x3c0bbba78570f166ac,25,45),(0xac8f059f61fef29a4,25,54),(0x28577a30c58e6588c0,25,55),(0x1b601383eb769420,26,29),(0x3df8c2cf2ea22ae1d2,26,44),(0xb618d7f881546fbd8,27,36),(0x76ec8ba5bde543e28,28,29),(0xb5081be699636b460,28,45),(0x4535e46454bc8e696,28,48),(0x4cb32d912a19d0f8,29,29),(0x11b8d9effb0a310e88,29,30),(0xda5f64d872e888ce4,29,32),(0xcca004f41141a7a,29,38),(0x16eb100e250b999148,29,43),(0x3e6a8a2f06fb88180,29,47),(0x26ccb9fbf9d493f158,30,51),(0x151665bd76ce957cbe,31,45),(0x666807c2575ac1a8,32,48),(0x287d7ef03ebbbf19f4,32,52),(0x2efaa792e47c02d7de,32,54),(0x7abaa8af2f3cd239b4,33,36),(0xa996819b9380352fc,33,45),(0x2f37522f220beee016,33,47),(0x3f462c3fd29af25a18,33,48),(0x1ea26c835db8d2665a,33,51),(0xa286c3418c00bda6e,33,54),(0xdfc8d555e3321e020,36,38),(0x488ff32e509c76a93a,36,46),(0x178a05becc56a4f580c,36,50),(0x2c99fd6566914bcd5,38,47),(0xbabdcdf17e994a2bd,38,48),(0x9c54ebf547a896f6,39,46),(0x3f0a29e0c36f19a4d,39,47),(0x12882fce99159dd0e,39,51),(0xed463e2d2d22a15b,39,54),(0x605ab9c6c940700ad,40,44),(0x53262be23f63b87e2,40,45),(0x17384dd16179bf925,40,46),(0x31f56d694805fd755,40,49),(0x87338e730a16fefb,40,50),(0x282414f0bd7ad0d3b,40,55),(0xf3b3d3827e3e607b,41,44),(0x364796cbbf413158,41,45),(0x2afb0360e22872844,41,55),(0x3703b96d60567b6f39,43,48),(0xc5299f7382299f3e6,45,45),(0x6f9adb67648a25bb33,45,48),(0x2da17945fa691dec4a,48,48),(0x166bf81e1844da26b9,51,51),(0x5ad92aae3cac7b354,53,54),(0x29e3800938ef567ccd,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1575 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1575

namespace W113Vega13.C00.N1576
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1576.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x61f88206f926ad9f122,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c0214360a330f32052f02210420041e0a1d0418100d3215]⟩,⟨2,0x4775a1f9848a41b1a6e,0x1001010200110,[.raw 2 0x1f77fd7 25 0x13302053605340a3001281e2428230821041d0a060a002315]⟩,⟨2,0x2e9d7926d0eeb476d92,0x1000100211100,[.raw 2 0x1fdfd5f 29 0x12c027d364b3219307d2f072a0529032702de23141e321d0a1902f717]⟩,⟨2,0xf5efc248ced7a89f70,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201300206020106]⟩,⟨2,0x2647341bb53e8c6c470,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402013202]⟩,⟨2,0x364bc8d0edf6e0f44f8,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0xcbf8b6e21d4a8df52a,0x110101211001,[.raw 2 0x35ddd7d 25 0x53605340a3001281e2428230821041d0a060a002315013302]⟩,⟨2,0x1fa050db1c8a38d5c12,0x110101201110,[.raw 2 0x35ddf57 10 0x1300206020106013102]⟩,⟨2,0x1a9d03b572ef7d5a712,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1576.length) := [(0x4c30586c71b0f1479a,1,51),(0x1bdd797f694c69b8e50,3,13),(0xab5caa5c62ee52e10fc,3,16),(0x27cdfa338bf413e4f50,3,19),(0x35179a185b7dad08dc4,3,22),(0x1ba45dfb50251eac1820,12,13),(0xae8d8a1e53c73a8afb8,12,14),(0x1b50ef9db0c504f31d6c,12,32),(0x74396e44e33ad52d95c,13,47),(0xf945094f1854a6b86,13,52),(0x858ace42d4cdd7981c,14,18),(0x1976368e02ac7a5f578,14,22),(0x28ff36fed7ebf533010,14,47),(0xb02f50d062ad9f472ba,14,48),(0x159e4e484f028b98bf8,14,52),(0x16feb9d3067d5c8b39e,15,44),(0xdceb6e5722c876d5c38,15,47),(0x25d730ae1d2ef518f84,16,29),(0x186e63f216180cd00360,16,44),(0x3900800d4db944898a2,16,51),(0x1f4dc9b016794e76786,17,47),(0x24babf115b445cb7768,17,48),(0x684ebaa3ed9f5233a0,18,18),(0x684ebaa3ed9f5233a0,18,22),(0x906cb0f729c915c70c6,18,44),(0x11f694e8e9be2732a1e,18,53),(0x7d73d7dbbfed0cdd28,20,50),(0x27170ba9e3d5e31e786,20,54),(0x5e4cf953d2e4c5fb02,21,53),(0x6c5ef05acd29f10cd38,22,44),(0x89f8ebbfa18f535958,22,45),(0x286d8b900cdd81d7948,22,54),(0x65f922eb92a1fcb05c4,23,54),(0xdbad842f0189ae6998,24,25),(0x6adb6e30705112a6fb4,24,36),(0x933a22124bfae5d0f60,25,52),(0x1a4350b842666370d56,25,53),(0x49b0e3b4ac74955aa02,26,44),(0x4172e328d25b013d402,26,47),(0x22753ffd84ebb3081da0,27,36),(0x1f92a5e33cb5f122b9a,28,48),(0x2986315e8ec561350bc,29,29),(0x4b09bbc860d6ca82a34,29,30),(0x248e43c0b9fae8039c,29,39),(0x41e6f0e3cfaa9030f6,29,40),(0x1ce381939f458be9a40,29,43),(0x4405cb9be9b63f77962,29,47),(0x18e188679adb63e5024,29,48),(0x984e42de204bd3d9e12,29,54),(0xaabb9e51e5cb1d1b574,30,51),(0x1409a390f66c651b034,31,31),(0xfd34adf8c3314e877a,31,50),(0xcb808f35c2cda42cd30,32,36),(0x35ed6bd8362c924b9b8,32,44),(0x637978f8124b2445b94,32,52),(0x3c052bb3ff5a21c40e,33,39),(0x6525bb04992aba48fa8,33,48),(0x10016ade0325890472,33,51),(0x1e4e8f1e167bb5dec4,35,40),(0x267d2fa320b3f6810600,35,45),(0xf518c39f096e54163c2,35,52),(0x22a42e3743013a2d794,36,38),(0x114e53edcf5e26c90cee,36,46),(0x3a4e234fcea8045bc84c,36,50),(0x8eb76f3069d094d4a1c,36,53),(0x2de3d8675531b2c3e04e,36,54),(0x1b42c14218ee93ee29a,38,48),(0x9feb41cf7e249488b7,39,46),(0x1f913ee7b5f8a294782,39,47),(0x428316b23a2bb3281c,39,50),(0x134fa21f7a7fc484b6,40,46),(0x9ec2dc295a9e42da0a,40,48),(0x506b8505046f25692b,40,52),(0x2be1db238c63e1223c,40,53),(0x95fb2a6863577efb51,40,54),(0x765ffd18f611a8e492,41,47),(0x23aa605b42b72fbb50,42,54),(0x28178b844384dfb5562,45,46),(0x5d6b88e99ef6de20607,45,48),(0x6aa56ad2534c61c31c4,45,50),(0xd826d25187343ddd457,45,54),(0x88d21f5a82b027b9cc9,48,48),(0x1a3e4ebb92164ca4b63e,51,51)]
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
theorem conclusion : AffineWireTree.Solves t1576 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1576

namespace W113Vega13.C00.N1577
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1577
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1577.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1a4564a1fbb9328,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x4fecdebb298458,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402013202]⟩,⟨2,0x85b60842687640,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩,⟨2,0x7842e0a6ee5920,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13302013502340132012d02230a]⟩,⟨2,0x6b43aee23a5f44,0x1001010100120,[.raw 2 0x1f777df 12 0x13302013501340132020308]⟩,⟨2,0x538ed671c6f7e4,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x164d1381bec088,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13102013401320130020108]⟩,⟨2,0x6c9dd3fca1b190,0x110101201110,[.raw 2 0x35ddf57 12 0x13401320130020108013102]⟩,⟨2,0x13c979b28b9ea4,0x110101011021,[.raw 2 0x35ddd7d 12 0x13501340132020308013302]⟩,⟨2,0x55ae5ad6a8d074,0x110101010021,[.raw 2 0x35dddfd 12 0x13501340132060133020304]⟩,⟨2,0x1f8847b85da2d0,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1577.length) := [(0x5c001dfcdb7df8,0,43),(0x44356100c096668,3,13),(0x11c7b67cf6d1c9c,3,15),(0x959f2f240c00408,9,36),(0x91b958089036df8,12,35),(0x1035bf5a669b210,13,14),(0x424c1835902cd0,13,29),(0x7a7c102cd47206c,13,44),(0xb290fdf4e4c218,13,53),(0x527e559b69f83d8,14,35),(0x152d3352d30910,14,39),(0xd8263c1372254c,14,47),(0x203626c6c3ada14,14,48),(0x2a514b9b8cb876,15,44),(0x1a15b2daa6c11fc,16,44),(0x12b6b7e857942c6,16,47),(0xb1c0a1f5b01da0,17,36),(0x3d915aeea3fe7c,17,44),(0xa0f60b08fd66be,17,47),(0xa94cfe253f2464,17,53),(0xef0de7273356b0,18,35),(0x7d622dde643890,18,43),(0x1ffcf16122733c,18,46),(0x2a883c04dd0dfe,18,47),(0x26b09c4d8d95b48,20,47),(0x5d653c7d41c554,22,43),(0xd1110e2b8dc34c,22,48),(0x2e5b324696d348,22,51),(0xb523b274807f0,23,25),(0x22b7025cd8601c4,23,49),(0x401a7668764c90,24,25),(0x69a7607873571e0,24,36),(0x375a931b42bc908,24,48),(0x2877a877aadfb0,25,45),(0x6395f29dfdbbd0,25,51),(0x168c9ccbf05180,25,52),(0x27bd8e825e2a68,26,44),(0xaf73cd305e3668,27,36),(0x455d3566c5f44f8,29,36),(0x1212794a5d3952,29,39),(0x6632743849690,29,40),(0xf889e25fe2b570,29,47),(0x32404a74e90bac,29,53),(0x15032706cfc6290,30,51),(0x10dbe947280a704,30,52),(0x783efe92190fd0,31,43),(0x5190b52ebe224,31,49),(0x1e36e9ab80a9924,31,50),(0x6298107d9a2a8,31,51),(0x24c4c29ac79c640,32,36),(0x1eeb5d746e8d460,32,48),(0x27bd2f124cc50f4,32,52),(0x1a09167e742b684,32,53),(0x812b4f43ef8be,33,39),(0x116f2e0f4608710,33,47),(0x3002eb64fae998,35,39),(0x79a3c9afb1cd904,35,44),(0x4fbb027a7d0848,35,53),(0xbfc3d600d9b3d88,36,46),(0xfea5e09b8b6c190,36,50),(0x161bce8559d262,38,48),(0x2d485d039ab3bd,39,50),(0x4b11afa29e89e7,40,47),(0x7725c7c39a3d28,43,44),(0x3fe88b9635fbb6,43,48),(0xe370f0d76d6b82,43,52),(0x17e1f27e53af812,43,53),(0xf70bff8482e0d4e,44,44),(0xad1a5780506cada,44,47),(0xcfbce160587a54,45,46),(0x45c2efee1d5bc8,45,49),(0x1f4cb6af6a22b78,45,50),(0x29246e29b6878c0,46,49),(0x1d6a2a013b5b692,46,51),(0x897eb59435f3c,46,52),(0x2578c3a3d8ab9f4,48,48),(0xcff9b220bac600,48,49),(0xacede73d90f050,49,49),(0x29bf4f71464a552,51,51),(0x327269ac80698d0,52,52),(0xd49ef322fb1b64,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1577 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1577

namespace W113Vega13.C00.N1579
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1579
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1579.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2753d,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020132020904]⟩,⟨2,0x274b9,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020534052f0220021d02190218020d0a0f]⟩,⟨2,0x199d0,0x110101201110,[.raw 2 0x35ddf57 10 0x1300206020106013102]⟩,⟨2,0x2c30e,0x1001010100120,[.raw 2 0x1f777df 8 0x133020135022404]⟩,⟨2,10731,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13302013501310130022402060a]⟩,⟨2,91329,0x110100201110,[.raw 2 0x35dff57 10 0x1300201040131020604]⟩,⟨2,99933,0x1000110100120,[.raw 2 0x1fd77df 8 0x133022404013502]⟩,⟨2,0x1e6bd,0x110010000211,[.raw 2 0x35f7ff5 10 0x13402012c0209020606]⟩,⟨2,65447,0x110101211001,[.raw 2 0x35ddd7d 14 0x13501310130022402060a013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1579.length) := [(1352,0,0),(3209,0,1),(3107,0,2),(3575,0,3),(3453,0,4),(2954,0,5),(3288,0,6),(2501,0,7),(2849,0,8),(3151,0,9),(3294,0,10),(3688,0,11),(3444,0,12),(1008,1,1),(3090,1,2),(2300,1,3),(1684,1,4),(4331,1,5),(2671,1,6),(5732,1,7),(4204,1,8),(3010,1,9),(2827,1,10),(1261,1,11),(2477,1,12),(2015,2,2),(2304,2,3),(2094,2,4),(3662,2,5),(2938,2,6),(4070,2,7),(2698,2,8),(2694,2,9),(3279,2,10),(2263,2,11),(3554,2,12),(21837,2,39),(1286,3,3),(3582,3,4),(3320,3,5),(2878,3,6),(2966,3,7),(3561,3,8),(3453,3,9),(3137,3,10),(3117,3,11),(2678,3,12),(0x1abc8,3,38),(2369,3,40),(0x26a9e9,3,45),(0xab949,3,46),(0x4fc9f,3,48),(1581,4,4),(3892,4,5),(2905,4,6),(3663,4,7),(3462,4,8),(4017,4,9),(2990,4,10),(2848,4,11),(2723,4,12),(952,5,5),(3267,5,6),(1522,5,7),(2397,5,8),(2821,5,9),(3462,5,10),(4110,5,11),(3778,5,12),(1461,6,6),(3664,6,7),(3548,6,8),(3270,6,9),(3178,6,10),(2722,6,11),(0x1522c2,6,12),(51393,6,39),(43923,6,40),(858,7,7),(3286,7,8),(1710,7,9),(3045,7,10),(3903,7,11),(3171,7,12),(2234,8,8),(2571,8,9),(2449,8,10),(3099,8,11),(2080,8,12),(1776,9,9),(3285,9,10),(4239,9,11),(3403,9,12),(99492,9,39),(1669,10,10),(3150,10,11),(3409,10,12),(1378,11,11),(2987,11,12),(1786,12,12),(0x202a9,12,32),(0x23f4e6,12,44),(0x23e8aa,12,47),(0x15d917,12,48),(0x3101f0,12,50),(0xd006a,13,44),(0xcc613,13,47),(0xcbc36,14,35),(0x16edf3,14,36),(2501,14,39),(31089,14,47),(0x25b0e,14,48),(4169,15,44),(58221,16,48),(0x1acdd,17,48),(3129,18,38),(0x2e853,18,52),(2395,22,38),(0x1a5bf,22,43),(56275,22,44),(0x86146,22,52),(0x1ec3b,24,25),(0xa0375,24,36),(0xcd6ea,24,44),(0x36ddf,24,48),(0x1f11e,25,45),(16571,25,46),(0x21736,25,51),(0x6dc8e,27,36),(4625,29,32),(65929,29,36),(11408,29,38),(9705,29,40),(62568,29,43),(82544,29,47),(0x3f525,29,48),(0x28135,29,52),(0x3842a,31,48),(0x1df98d,32,36),(9868,32,39),(0x50b82,33,48),(85545,34,44),(28488,35,39),(0x38a114,35,44),(0x586c3,35,51),(0xde22c,36,46),(0x73073,36,47),(0x107747,36,51),(0x36256,36,52),(0x387ef,36,53),(42079,39,46),(13333,39,48),(8507,39,50),(73430,39,51),(31984,39,53),(1053,40,44),(34067,40,51),(0x946e0,43,48),(0x1058b3,44,49),(0x7ae80,45,48),(0x1fa3d,46,47),(0x9c2da,48,51),(0x459d9,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(44,![10,8,13,0,-4,-4,10,-25,-24,-18,-13,40,31]),(505,![10,40,21,0,-1,-23,-10,0,15,-27,-16,-8,-23]),(547,![10,-18,-6,0,-12,26,-5,35,13,7,-16,-33,-40]),(54,![10,-40,-16,-3,4,19,-7,-8,-20,27,1,15,13]),(902,![11,-40,-19,2,-10,13,-16,29,13,25,6,-19,-2]),(173,![5,-1,2,-40,2,0,-9,1,18,-16,-5,-4,-12]),(1738,![13,-38,-9,-13,-20,40,-4,31,-5,10,-11,-16,-7]),(747,![2,-27,-20,40,14,5,4,-18,-28,36,22,12,21]),(253,![4,-6,-36,16,18,-10,-2,2,40,11,-15,2,-31])]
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
theorem conclusion : AffineWireTree.Solves t1579 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1579

namespace W113Vega13.C00.N1581
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1581
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1581.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,45894,0x1000200111100,[.raw 2 0x1fff55f 32 0x12c02019b3501e62f192d05290127141f521d281b0a180a170a140a1302fc19]⟩,⟨2,0x230da,0x1000120110100,[.raw 2 0x1fdf5df 19 0xf35052e052b022102190218040d0f0f012f02]⟩,⟨2,0x221c4,0x1000210101100,[.raw 2 0x1ff775f 26 0x135012f012c06012a01290128012701261421461d141a01af11]⟩,⟨2,74742,0x1000210100100,[.raw 2 0x1ff77df 19 0x13502232f232c012801270a21181d0a1a3c0f]⟩,⟨2,6152,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,22384,0x1000120101100,[.raw 2 0x1fdf75f 23 0x135012f012c060534052f0220021d02190218020d0a0f]⟩,⟨2,0x23423,0x110010000211,[.raw 2 0x35f7ff5 10 0x13402012c0209020606]⟩,⟨2,6524,0x110101201110,[.raw 2 0x35ddf57 10 0x1300206020106013102]⟩,⟨2,8438,0x1001101111200,[.raw 2 0x1f5d57f 10 0x12c0209020606013402]⟩,⟨2,0x3ceb3,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,43748,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013602]⟩,⟨2,0x1c0c3,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201300206020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1581.length) := [(5585,0,0),(10908,0,1),(10760,0,2),(10587,0,3),(10254,0,4),(10676,0,5),(10630,0,6),(10373,0,7),(10656,0,8),(10525,0,9),(10721,0,10),(10641,0,11),(11053,0,12),(0x1bfba0,0,54),(5373,1,1),(10660,1,2),(10605,1,3),(10496,1,4),(10625,1,5),(10648,1,6),(10504,1,7),(10633,1,8),(10583,1,9),(10680,1,10),(10656,1,11),(10784,1,12),(0x7246f,1,29),(0x5f94f,1,51),(5340,2,2),(10658,2,3),(10555,2,4),(10604,2,5),(10595,2,6),(10539,2,7),(10690,2,8),(10570,2,9),(10689,2,10),(10658,2,11),(10696,2,12),(5302,3,3),(10604,3,4),(10637,3,5),(10608,3,6),(10654,3,7),(10664,3,8),(10615,3,9),(10643,3,10),(10642,3,11),(10655,3,12),(0x12f16e,3,26),(0xe20b6,3,32),(0x1f590,3,38),(0x20bcdd,3,43),(0x293c3c,3,46),(0xc4992,3,51),(0x306ad3,3,52),(5439,4,4),(10669,4,5),(10647,4,6),(10786,4,7),(10600,4,8),(10723,4,9),(10521,4,10),(10573,4,11),(10432,4,12),(0x93ba9,4,44),(5316,5,5),(10625,5,6),(10601,5,7),(10651,5,8),(10638,5,9),(10615,5,10),(10607,5,11),(10653,5,12),(5344,6,6),(10615,6,7),(10629,6,8),(10660,6,9),(10613,6,10),(10632,6,11),(10640,6,12),(88737,6,17),(0x30a62,6,39),(0x249e6,6,48),(80620,6,50),(0xf9ecb,6,51),(5398,7,7),(10577,7,8),(10695,7,9),(10589,7,10),(10617,7,11),(10402,7,12),(5340,8,8),(10577,8,9),(10641,8,10),(10624,8,11),(10664,8,12),(5338,9,9),(10584,9,10),(10614,9,11),(10555,9,12),(0x5a4fb,9,29),(5342,10,10),(10665,10,11),(10680,10,12),(5333,11,11),(10628,11,12),(5474,12,12),(0xf8345,12,51),(0x110517,13,35),(0xbb6fa,15,44),(70383,18,46),(0x1cd15,18,51),(15039,19,25),(15934,20,25),(0x2adff,20,47),(0x65dc5,21,47),(0x48bb2,21,53),(14768,22,25),(0x3640e,22,47),(28134,22,51),(94134,22,54),(0x279a3,23,25),(60727,24,29),(0xd27c7,24,48),(0x8c9c9,24,53),(0x25a94,25,26),(9450,25,27),(0x1ae0c,25,29),(0x26576,25,31),(0x3e627,25,43),(25061,25,45),(0x1a16c1,25,46),(86456,25,52),(82161,25,53),(73204,26,29),(0x68c34,26,44),(0x267d0,26,53),(0x1c31c,27,29),(0x2389c,29,32),(62165,29,33),(0xcb66e,29,43),(0xe64b1,29,46),(0x25211,29,51),(0x6b243,30,44),(0x1f00f,30,47),(578,31,47),(1170,31,48),(48738,31,50),(98843,31,53),(0x66fe3,33,48),(0x48e28,36,46),(31721,38,44),(8822,39,43),(48532,39,46),(47058,39,51),(7434,42,47),(62458,43,46),(0xd88f6,45,47),(0x28f210,46,48),(0x14fe7b,46,53),(0x132071,48,50),(0x15b8b1,48,54),(0x920c6,49,53),(0x1710b5,50,53),(0x5f832,51,51),(0x5556b,51,54),(84250,52,52),(0x66e3f,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(342,![40,16,11,0,-23,3,0,-23,6,-10,6,0,32])]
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
theorem conclusion : AffineWireTree.Solves t1581 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1581

namespace W113Vega13.C00.N1582
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1582
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1582.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x7ede6b356e1eca9c4,0x1201101111000,[.raw 2 0x1f5d57f 10 0x136020c020906013402]⟩,⟨2,0x187c9756361ddfd040,0x1000120110100,[.raw 2 0x1fdf5df 19 0xf35052e052b022102190218040d0f0f012f02]⟩,⟨2,0xb9de7400b6e3c71a0,0x1200100110100,[.raw 2 0x1fdf5df 29 0xf360a350a340a3305310a301e2c052b061d0212060e060d1919012f02]⟩,⟨2,0xd97eda0c83c34f05a,0x1001010200110,[.raw 2 0x1f77fd7 27 0x133020a360530052e012814241e230621041d02160a0614002317]⟩,⟨2,0x23285ede12ede5cef8,0x1000210101100,[.raw 2 0x1ff775f 26 0x135012f012c06012a01290128012701261421461d141a01af11]⟩,⟨2,0x256369acd8eec8676,0x201101111000,[.raw 2 0x3f5d57f 10 0x1360209040134020c04]⟩,⟨2,0x268e0ba22f0589596,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013202]⟩,⟨2,0xfcd15e2c4f9ecf05c,0x1210010000111,[.raw 2 0x1df7fd5 10 0x134020c040136020904]⟩,⟨2,0x97ee015b3ef93b6ce,0x110010000211,[.raw 2 0x35f7ff5 10 0x13402012c0209020606]⟩,⟨2,0x71f9c07128a2e9eca,0x110101211001,[.raw 2 0x35ddd7d 27 0xa360530052e012814241e230621041d02160a0614002317013302]⟩,⟨2,0x8aeab69224b3763f2,0x110100201110,[.raw 2 0x35dff57 10 0x1300201040131020604]⟩,⟨2,0x2a7a99c8450b17e34,0x110101201110,[.raw 2 0x35ddf57 10 0x1300206020106013102]⟩,⟨2,0x1b8f3944d8e41b34fe,0x100101211000,[.raw 2 0x37ddd7f 28 0x136022334233323314b2e232c062a0e1d101a3a160e151e0d01ff17]⟩,⟨2,0x52a95767b9c67e094,0x200101111000,[.raw 2 0x3fdd57f 10 0x136020134020c020906]⟩,⟨2,0x1698bcab63c6d060c,0x110100201100,[.raw 2 0x35dff5f 22 0x13002012a01290128012701261421141a461901af11]⟩,⟨2,0x838bfcd5a128284f0,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201300206020106]⟩,⟨2,0x4221afee82319cb1a,0x111021010011,[.raw 2 0x357ddf5 23 0x534052f0220021d02190218020d0a0f0135012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1582.length) := [(0xf3d9184e99d8ddf30,1,26),(0x113a25996a606c1b74,3,38),(0x51cce6688bb8fe8d6,3,42),(0xf93a973838f9cd672,6,38),(0x7c8d61c1b8e95222d4,12,14),(0xf29d68ddca415eab0,13,14),(0x640f6f70b8efc78c,13,35),(0xd6750408c3fae31e0,13,50),(0x54260d744953d9778e,15,44),(0x8547737b879f6420c,15,54),(0x20d52ad81e5e013c3e,16,44),(0x266642381bc2ec71b2,16,47),(0x3779ebf566ea60a0c0,16,52),(0x4d2a23485bbe3362cc,17,54),(0x2321e0f167d40f2938,19,44),(0x8d70e64f586a02d5e,19,47),(0x3ca1fb0fe0b654a62a,20,46),(0x10a8ee6f70f3ec8418,20,52),(0x408956204fb92a90,21,24),(0xc075b6783c13369c0,21,53),(0x161dc3c7c394ccc9f8,22,24),(0xa5aa79027e81ae3a0,22,26),(0x1c07a215cb2ffa5d90,22,49),(0xc3353fca97c38e702,23,46),(0x16b776d9a0b348a4c8,23,52),(0x69473dcc30fa93f360,23,53),(0x1104531ae2f649c7e0,24,25),(0x733c8cb886679d0b8,24,29),(0x1a19b58312a1526a46,24,48),(0x1691cb33be24d8f434,25,25),(0x22c4759c6f9535d890,25,29),(0x1a33217b98d90c363e,25,51),(0x26b5dd19e6ed004c84,25,52),(0x1fac555bd62ecf3a7e,25,53),(0x513fd09fdbcc15e44,26,29),(0x842985283f501d6e2a,26,44),(0x34d1758f68a8cd1344,26,47),(0x262cd093a52242f424,27,29),(0xf7f7e0fa00cdd6e22,27,53),(0x33e472375dcd6a1394,28,29),(0x108828387b07debca2,28,46),(0x15ecd911edf944222e,28,47),(0x5c0f530214f5b9e40,29,29),(0x25a6996abe226f37ac,29,32),(0x2e71b38e7a921ad94,29,46),(0x6c7f82b1557fb4dcc4,29,51),(0x3eb1b8c89266b335de,29,54),(0x27f0cd12c8db1bc1e,31,46),(0x2262358e904c6a8c7a,31,50),(0x250dfda5e8f6f400a0,31,52),(0x3161a99869ca9c3d68,32,36),(0x263faf932c78d5b784,33,35),(0x19984919b4acfc686,33,39),(0x1e7525608052ad4b20,33,54),(0xafa4e3e30667e17ba,35,40),(0x6219fcfe259da1e6f,38,44),(0x72c1ec8c83b2fb809,38,53),(0x4ae96fe1e736c7477,38,54),(0x1d5639e441c21340b,39,47),(0x16ccc5296c8e30eae,39,50),(0x1034cf808cce47735a,39,51),(0x19cce5cb87e6e4df6,39,52),(0xa947de36a8a156c88,40,47),(0x3ee7fbce0ec2007c3,40,49),(0x2584d712379d1c17d,40,50),(0x151608fda2df7e4c7a,41,44),(0x14c125d0c3922192a,41,46),(0x373002051d8d3fe99,41,47),(0x10b6fd7be43bc5f47,41,52),(0x3c419598d9c76624,42,44),(0x7b8f55d2540d6b034,42,46),(0x289f242a28dc57858,42,54),(0x9ad27ec5a85a69c67,45,46),(0x3171dd9dd441d8c609,49,53),(0x75db86a27c2a86f634,50,53)]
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
theorem conclusion : AffineWireTree.Solves t1582 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1582

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve1582 : AffineWireTree.Solves t1582 goal := N1582.conclusion
theorem solve1581 : AffineWireTree.Solves t1581 goal := N1581.conclusion
theorem solve1580 : AffineWireTree.Solves t1580 goal := AffineWireTree.combine t1580 l1580 goal solve1581 solve1582
theorem solve1579 : AffineWireTree.Solves t1579 goal := N1579.conclusion
theorem solve1578 : AffineWireTree.Solves t1578 goal := AffineWireTree.combine t1578 l1578 goal solve1579 solve1580
theorem solve1577 : AffineWireTree.Solves t1577 goal := N1577.conclusion
theorem solve1576 : AffineWireTree.Solves t1576 goal := N1576.conclusion
theorem solve1575 : AffineWireTree.Solves t1575 goal := N1575.conclusion
theorem solve1574 : AffineWireTree.Solves t1574 goal := N1574.conclusion
theorem solve1573 : AffineWireTree.Solves t1573 goal := N1573.conclusion
theorem solve1572 : AffineWireTree.Solves t1572 goal := AffineWireTree.combine t1572 l1572 goal solve1573 solve1574
theorem solve1571 : AffineWireTree.Solves t1571 goal := AffineWireTree.combine t1571 l1571 goal solve1572 solve1575
theorem solve1570 : AffineWireTree.Solves t1570 goal := AffineWireTree.combine t1570 l1570 goal solve1571 solve1576
theorem solve1569 : AffineWireTree.Solves t1569 goal := AffineWireTree.combine t1569 l1569 goal solve1570 solve1577
theorem solve1568 : AffineWireTree.Solves t1568 goal := AffineWireTree.combine t1568 l1568 goal solve1569 solve1578
theorem solve1567 : AffineWireTree.Solves t1567 goal := N1567.conclusion
theorem solve1566 : AffineWireTree.Solves t1566 goal := N1566.conclusion
theorem solve1565 : AffineWireTree.Solves t1565 goal := N1565.conclusion
theorem solve1564 : AffineWireTree.Solves t1564 goal := AffineWireTree.combine t1564 l1564 goal solve1565 solve1566
theorem solve1563 : AffineWireTree.Solves t1563 goal := N1563.conclusion
theorem solve1562 : AffineWireTree.Solves t1562 goal := N1562.conclusion
theorem solve1561 : AffineWireTree.Solves t1561 goal := AffineWireTree.combine t1561 l1561 goal solve1562 solve1563
theorem solve1560 : AffineWireTree.Solves t1560 goal := N1560.conclusion
theorem solve1559 : AffineWireTree.Solves t1559 goal := AffineWireTree.combine t1559 l1559 goal solve1560 solve1561
theorem solve1558 : AffineWireTree.Solves t1558 goal := AffineWireTree.combine t1558 l1558 goal solve1559 solve1564
theorem solve1557 : AffineWireTree.Solves t1557 goal := AffineWireTree.combine t1557 l1557 goal solve1558 solve1567
theorem solve1556 : AffineWireTree.Solves t1556 goal := N1556.conclusion
theorem solve1555 : AffineWireTree.Solves t1555 goal := N1555.conclusion
theorem solve1554 : AffineWireTree.Solves t1554 goal := N1554.conclusion
theorem solve1553 : AffineWireTree.Solves t1553 goal := AffineWireTree.combine t1553 l1553 goal solve1554 solve1555
theorem solve1552 : AffineWireTree.Solves t1552 goal := N1552.conclusion
theorem solve1551 : AffineWireTree.Solves t1551 goal := N1551.conclusion
theorem solve1550 : AffineWireTree.Solves t1550 goal := AffineWireTree.combine t1550 l1550 goal solve1551 solve1552
theorem solve1549 : AffineWireTree.Solves t1549 goal := N1549.conclusion
theorem solve1548 : AffineWireTree.Solves t1548 goal := AffineWireTree.combine t1548 l1548 goal solve1549 solve1550
theorem solve1547 : AffineWireTree.Solves t1547 goal := N1547.conclusion
theorem solve1546 : AffineWireTree.Solves t1546 goal := N1546.conclusion
theorem solve1545 : AffineWireTree.Solves t1545 goal := AffineWireTree.combine t1545 l1545 goal solve1546 solve1547
theorem solve1544 : AffineWireTree.Solves t1544 goal := AffineWireTree.combine t1544 l1544 goal solve1545 solve1548
theorem solve1543 : AffineWireTree.Solves t1543 goal := AffineWireTree.combine t1543 l1543 goal solve1544 solve1553
theorem solve1542 : AffineWireTree.Solves t1542 goal := AffineWireTree.combine t1542 l1542 goal solve1543 solve1556
theorem solve1541 : AffineWireTree.Solves t1541 goal := AffineWireTree.combine t1541 l1541 goal solve1542 solve1557
theorem solve1540 : AffineWireTree.Solves t1540 goal := N1540.conclusion
theorem solve1539 : AffineWireTree.Solves t1539 goal := N1539.conclusion
theorem solve1538 : AffineWireTree.Solves t1538 goal := AffineWireTree.combine t1538 l1538 goal solve1539 solve1540
theorem solve1537 : AffineWireTree.Solves t1537 goal := N1537.conclusion
theorem solve1536 : AffineWireTree.Solves t1536 goal := N1536.conclusion
theorem solve1535 : AffineWireTree.Solves t1535 goal := AffineWireTree.combine t1535 l1535 goal solve1536 solve1537
theorem solve1534 : AffineWireTree.Solves t1534 goal := AffineWireTree.combine t1534 l1534 goal solve1535 solve1538
theorem solve1533 : AffineWireTree.Solves t1533 goal := N1533.conclusion
theorem solve1532 : AffineWireTree.Solves t1532 goal := N1532.conclusion
theorem solve1531 : AffineWireTree.Solves t1531 goal := N1531.conclusion
theorem solve1530 : AffineWireTree.Solves t1530 goal := AffineWireTree.combine t1530 l1530 goal solve1531 solve1532
theorem solve1529 : AffineWireTree.Solves t1529 goal := N1529.conclusion
theorem solve1528 : AffineWireTree.Solves t1528 goal := AffineWireTree.combine t1528 l1528 goal solve1529 solve1530
theorem solve1527 : AffineWireTree.Solves t1527 goal := AffineWireTree.combine t1527 l1527 goal solve1528 solve1533
theorem solve1526 : AffineWireTree.Solves t1526 goal := N1526.conclusion
theorem solve1525 : AffineWireTree.Solves t1525 goal := N1525.conclusion
theorem solve1524 : AffineWireTree.Solves t1524 goal := N1524.conclusion
theorem solve1523 : AffineWireTree.Solves t1523 goal := AffineWireTree.combine t1523 l1523 goal solve1524 solve1525
theorem solve1522 : AffineWireTree.Solves t1522 goal := AffineWireTree.combine t1522 l1522 goal solve1523 solve1526
theorem solve1521 : AffineWireTree.Solves t1521 goal := N1521.conclusion
theorem solve1520 : AffineWireTree.Solves t1520 goal := AffineWireTree.combine t1520 l1520 goal solve1521 solve1522
theorem solve1519 : AffineWireTree.Solves t1519 goal := AffineWireTree.combine t1519 l1519 goal solve1520 solve1527
theorem solve1518 : AffineWireTree.Solves t1518 goal := AffineWireTree.combine t1518 l1518 goal solve1519 solve1534
theorem solve1517 : AffineWireTree.Solves t1517 goal := AffineWireTree.combine t1517 l1517 goal solve1518 solve1541
theorem solve1516 : AffineWireTree.Solves t1516 goal := N1516.conclusion
theorem solve1515 : AffineWireTree.Solves t1515 goal := N1515.conclusion
theorem solve1514 : AffineWireTree.Solves t1514 goal := N1514.conclusion
theorem solve1513 : AffineWireTree.Solves t1513 goal := AffineWireTree.combine t1513 l1513 goal solve1514 solve1515
theorem solve1512 : AffineWireTree.Solves t1512 goal := AffineWireTree.combine t1512 l1512 goal solve1513 solve1516
theorem solve1511 : AffineWireTree.Solves t1511 goal := N1511.conclusion
theorem solve1510 : AffineWireTree.Solves t1510 goal := N1510.conclusion
theorem solve1509 : AffineWireTree.Solves t1509 goal := N1509.conclusion
theorem solve1508 : AffineWireTree.Solves t1508 goal := AffineWireTree.combine t1508 l1508 goal solve1509 solve1510
theorem solve1507 : AffineWireTree.Solves t1507 goal := AffineWireTree.combine t1507 l1507 goal solve1508 solve1511
theorem solve1506 : AffineWireTree.Solves t1506 goal := N1506.conclusion
theorem solve1505 : AffineWireTree.Solves t1505 goal := AffineWireTree.combine t1505 l1505 goal solve1506 solve1507
theorem solve1504 : AffineWireTree.Solves t1504 goal := AffineWireTree.combine t1504 l1504 goal solve1505 solve1512
theorem solve1503 : AffineWireTree.Solves t1503 goal := N1503.conclusion
theorem solve1502 : AffineWireTree.Solves t1502 goal := N1502.conclusion
theorem solve1501 : AffineWireTree.Solves t1501 goal := N1501.conclusion
theorem solve1500 : AffineWireTree.Solves t1500 goal := AffineWireTree.combine t1500 l1500 goal solve1501 solve1502
theorem solve1499 : AffineWireTree.Solves t1499 goal := N1499.conclusion
theorem solve1498 : AffineWireTree.Solves t1498 goal := AffineWireTree.combine t1498 l1498 goal solve1499 solve1500
theorem solve1497 : AffineWireTree.Solves t1497 goal := AffineWireTree.combine t1497 l1497 goal solve1498 solve1503
theorem solve1496 : AffineWireTree.Solves t1496 goal := N1496.conclusion
theorem solve1495 : AffineWireTree.Solves t1495 goal := N1495.conclusion
theorem solve1494 : AffineWireTree.Solves t1494 goal := AffineWireTree.combine t1494 l1494 goal solve1495 solve1496
theorem solve1493 : AffineWireTree.Solves t1493 goal := N1493.conclusion
theorem solve1492 : AffineWireTree.Solves t1492 goal := N1492.conclusion
theorem solve1491 : AffineWireTree.Solves t1491 goal := AffineWireTree.combine t1491 l1491 goal solve1492 solve1493
theorem solve1490 : AffineWireTree.Solves t1490 goal := AffineWireTree.combine t1490 l1490 goal solve1491 solve1494
theorem solve1489 : AffineWireTree.Solves t1489 goal := N1489.conclusion
theorem solve1488 : AffineWireTree.Solves t1488 goal := N1488.conclusion
theorem solve1487 : AffineWireTree.Solves t1487 goal := AffineWireTree.combine t1487 l1487 goal solve1488 solve1489
theorem solve1486 : AffineWireTree.Solves t1486 goal := AffineWireTree.combine t1486 l1486 goal solve1487 solve1490
theorem solve1485 : AffineWireTree.Solves t1485 goal := AffineWireTree.combine t1485 l1485 goal solve1486 solve1497
theorem solve1484 : AffineWireTree.Solves t1484 goal := AffineWireTree.combine t1484 l1484 goal solve1485 solve1504
theorem solve1483 : AffineWireTree.Solves t1483 goal := N1483.conclusion
theorem solve1482 : AffineWireTree.Solves t1482 goal := AffineWireTree.combine t1482 l1482 goal solve1483 solve1484
theorem solve1481 : AffineWireTree.Solves t1481 goal := AffineWireTree.combine t1481 l1481 goal solve1482 solve1517
theorem solve1480 : AffineWireTree.Solves t1480 goal := AffineWireTree.combine t1480 l1480 goal solve1481 solve1568
theorem solve1479 : AffineWireTree.Solves t1479 goal := N1479.conclusion
theorem solve1478 : AffineWireTree.Solves t1478 goal := N1478.conclusion
theorem solve1477 : AffineWireTree.Solves t1477 goal := N1477.conclusion
theorem solve1476 : AffineWireTree.Solves t1476 goal := N1476.conclusion
theorem solve1475 : AffineWireTree.Solves t1475 goal := AffineWireTree.combine t1475 l1475 goal solve1476 solve1477
theorem solve1474 : AffineWireTree.Solves t1474 goal := AffineWireTree.combine t1474 l1474 goal solve1475 solve1478
theorem solve1473 : AffineWireTree.Solves t1473 goal := AffineWireTree.combine t1473 l1473 goal solve1474 solve1479
theorem solve1472 : AffineWireTree.Solves t1472 goal := AffineWireTree.combine t1472 l1472 goal solve1473 solve1480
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
    have v1472 : Valid t1472 x := by
      refine push_valid 38 t1400 ⟨negLinear l1400, true⟩ x v1400 ?_
      change 0 < evalLinear (negLinear l1400) x
      rw [evalLinear_neg, e1400]
      exact neg_pos.mpr (hneg 3406 (by decide))
    exact solve1472 x (fun j => hw.nonneg _) (weights_mass w hw) v1472
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := W113Vega13.PhysicalCase.solution
