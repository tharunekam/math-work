import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
def t2174 := AffineClosure.positive t2173 l2173
def l2174 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t2175 := AffineClosure.positive t2174 l2174
def l2175 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2176 := AffineClosure.positive t2175 l2175
def l2176 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t2177 := AffineClosure.positive t2176 l2176
def l2177 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t2178 := AffineClosure.positive t2177 l2177
def l2178 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,-1,1,1,-1,1]
def t2179 := AffineClosure.positive t2178 l2178
def l2179 : Linear 13 := ![-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,1]
def t2180 := AffineClosure.positive t2179 l2179
def l2180 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2181 := AffineClosure.positive t2180 l2180
def t2182 := AffineClosure.negative t2180 l2180
def t2183 := AffineClosure.negative t2179 l2179
def t2184 := AffineClosure.negative t2178 l2178
def l2184 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2185 := AffineClosure.positive t2184 l2184
def l2185 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2186 := AffineClosure.positive t2185 l2185
def l2186 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2187 := AffineClosure.positive t2186 l2186
def t2188 := AffineClosure.negative t2186 l2186
def t2189 := AffineClosure.negative t2185 l2185
def t2190 := AffineClosure.negative t2184 l2184
def l2190 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2191 := AffineClosure.positive t2190 l2190
def l2191 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2192 := AffineClosure.positive t2191 l2191
def t2193 := AffineClosure.negative t2191 l2191
def t2194 := AffineClosure.negative t2190 l2190
def t2195 := AffineClosure.negative t2177 l2177
def l2195 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2196 := AffineClosure.positive t2195 l2195
def l2196 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t2197 := AffineClosure.positive t2196 l2196
def l2197 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t2198 := AffineClosure.positive t2197 l2197
def l2198 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2199 := AffineClosure.positive t2198 l2198
def t2200 := AffineClosure.negative t2198 l2198
def t2201 := AffineClosure.negative t2197 l2197
def l2201 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2202 := AffineClosure.positive t2201 l2201
def t2203 := AffineClosure.negative t2201 l2201
def t2204 := AffineClosure.negative t2196 l2196
def l2204 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2205 := AffineClosure.positive t2204 l2204
def l2205 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2206 := AffineClosure.positive t2205 l2205
def t2207 := AffineClosure.negative t2205 l2205
def l2207 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t2208 := AffineClosure.positive t2207 l2207
def t2209 := AffineClosure.negative t2207 l2207
def l2209 : Linear 13 := ![-1,-1,1,1,-1,1,1,1,1,-1,1,-1,-1]
def t2210 := AffineClosure.positive t2209 l2209
def l2210 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t2211 := AffineClosure.positive t2210 l2210
def t2212 := AffineClosure.negative t2210 l2210
def t2213 := AffineClosure.negative t2209 l2209
def t2214 := AffineClosure.negative t2204 l2204
def l2214 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2215 := AffineClosure.positive t2214 l2214
def l2215 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t2216 := AffineClosure.positive t2215 l2215
def l2216 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t2217 := AffineClosure.positive t2216 l2216
def t2218 := AffineClosure.negative t2216 l2216
def l2218 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t2219 := AffineClosure.positive t2218 l2218
def t2220 := AffineClosure.negative t2218 l2218
def t2221 := AffineClosure.negative t2215 l2215
def l2221 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2222 := AffineClosure.positive t2221 l2221
def t2223 := AffineClosure.negative t2221 l2221
def t2224 := AffineClosure.negative t2214 l2214
def l2224 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,1,-1,1]
def t2225 := AffineClosure.positive t2224 l2224
def t2226 := AffineClosure.negative t2224 l2224
def l2226 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2227 := AffineClosure.positive t2226 l2226
def t2228 := AffineClosure.negative t2226 l2226
def l2228 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t2229 := AffineClosure.positive t2228 l2228
def t2230 := AffineClosure.negative t2228 l2228
def t2231 := AffineClosure.negative t2195 l2195
def l2231 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2232 := AffineClosure.positive t2231 l2231
def l2232 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2233 := AffineClosure.positive t2232 l2232
def t2234 := AffineClosure.negative t2232 l2232
def l2234 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,1]
def t2235 := AffineClosure.positive t2234 l2234
def l2235 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t2236 := AffineClosure.positive t2235 l2235
def t2237 := AffineClosure.negative t2235 l2235
def l2237 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2238 := AffineClosure.positive t2237 l2237
def l2238 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2239 := AffineClosure.positive t2238 l2238
def t2240 := AffineClosure.negative t2238 l2238
def t2241 := AffineClosure.negative t2237 l2237
def t2242 := AffineClosure.negative t2234 l2234
def l2242 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,1,-1,1]
def t2243 := AffineClosure.positive t2242 l2242
def t2244 := AffineClosure.negative t2242 l2242
def l2244 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2245 := AffineClosure.positive t2244 l2244
def l2245 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t2246 := AffineClosure.positive t2245 l2245
def t2247 := AffineClosure.negative t2245 l2245
def l2247 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2248 := AffineClosure.positive t2247 l2247
def l2248 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2249 := AffineClosure.positive t2248 l2248
def t2250 := AffineClosure.negative t2248 l2248
def t2251 := AffineClosure.negative t2247 l2247
def t2252 := AffineClosure.negative t2244 l2244
def l2252 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2253 := AffineClosure.positive t2252 l2252
def t2254 := AffineClosure.negative t2252 l2252
def t2255 := AffineClosure.negative t2231 l2231
def l2255 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,-1]
def t2256 := AffineClosure.positive t2255 l2255
def l2256 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2257 := AffineClosure.positive t2256 l2256
def l2257 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2258 := AffineClosure.positive t2257 l2257
def t2259 := AffineClosure.negative t2257 l2257
def l2259 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t2260 := AffineClosure.positive t2259 l2259
def t2261 := AffineClosure.negative t2259 l2259
def l2261 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2262 := AffineClosure.positive t2261 l2261
def t2263 := AffineClosure.negative t2261 l2261
def t2264 := AffineClosure.negative t2256 l2256
def l2264 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t2265 := AffineClosure.positive t2264 l2264
def t2266 := AffineClosure.negative t2264 l2264
def l2266 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2267 := AffineClosure.positive t2266 l2266
def t2268 := AffineClosure.negative t2266 l2266
def t2269 := AffineClosure.negative t2255 l2255
def l2269 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,-1,1,1]
def t2270 := AffineClosure.positive t2269 l2269
def l2270 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t2271 := AffineClosure.positive t2270 l2270
def t2272 := AffineClosure.negative t2270 l2270
def l2272 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,1,1,-1]
def t2273 := AffineClosure.positive t2272 l2272
def t2274 := AffineClosure.negative t2272 l2272
def t2275 := AffineClosure.negative t2269 l2269
def l2275 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t2276 := AffineClosure.positive t2275 l2275
def l2276 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2277 := AffineClosure.positive t2276 l2276
def l2277 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t2278 := AffineClosure.positive t2277 l2277
def l2278 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t2279 := AffineClosure.positive t2278 l2278
def t2280 := AffineClosure.negative t2278 l2278
def t2281 := AffineClosure.negative t2277 l2277
def t2282 := AffineClosure.negative t2276 l2276
def t2283 := AffineClosure.negative t2275 l2275
def t2284 := AffineClosure.negative t2176 l2176
def l2284 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2285 := AffineClosure.positive t2284 l2284
def l2285 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2286 := AffineClosure.positive t2285 l2285
def t2287 := AffineClosure.negative t2285 l2285
def t2288 := AffineClosure.negative t2284 l2284
def l2288 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2289 := AffineClosure.positive t2288 l2288
def t2290 := AffineClosure.negative t2288 l2288
end W113Vega13.C00

namespace W113Vega13.C00.N2181
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2181.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1fa2726b7ec64dd91fc00,0x120010001111,[.raw 2 0x37f7f55 25 0x1370214350534052f0f2d142c01280a240a1d021514061e15]⟩,⟨2,0x17093cfed70460cd6e630,0x110010001121,[.raw 2 0x35f7f5d 28 0x137021934642d642c012a04273224321d1e190a180a170a1301c817]⟩,⟨2,0x1c1923d6c3204bec7f76,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x2ee0a7387be86f7d6ac8a,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c020a3705360a3419301e2e0a2d052b0126101d0419020d2817]⟩,⟨2,0x874484b8821fdc0614fe,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x1ea08489ca2ece789a6ac,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x67dcf04b83496b25ba58,0x1001100111020,[.raw 2 0x1f5f57f 19 0xa360534052d0f2c061d021702160f0f012e02]⟩,⟨2,0xc1ef1af67de84562fce6,0x10010201110,[.raw 2 0x3df7f57 21 0x13402230405350531052e0a24021d021306120f0f]⟩,⟨2,0xc6b4ecc0eca8172226a,0x1021101110000,[.raw 2 0x1f5d5ff 25 0x14350534052f0f2d142c01280a240a1d021514061e15013702]⟩,⟨2,0x19a35eb1e8d0b0de90e0,0x10110001120,[.raw 2 0x3dd7f5f 27 0x134020a370a2d052c052b1423021d021906130412040e020d1e17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2181.length) := [(0x1a6343b9cc763bf349ec,0,40),(0x8438218c97e8179b736c,3,40),(0x2cf0275bdfd5dd5009e42,6,40),(0x8e9d61ab124c8061c39a,6,42),(0x267e7685a79af90a8f84,13,22),(0x8e2bbfdb338b2a3325fc8,13,35),(0x7925d6ff0f3808a97da78,13,44),(0x5335c2690dc577842f138,13,47),(0x7ab02ad41a641bf63cb9e,13,55),(0x2b76e18cefcd6ef8aac64,14,18),(0x18e7ecd078195f14fdf8,14,22),(0x1eb249c0830879c38c60,14,40),(0x625b63163e49e3c5d6b4c,14,45),(0x3b80a4c0cd36aaae2181c,14,47),(0x236ea868efc2331e42ea4,14,53),(0x123cb65d2a12636392ada,15,45),(0x81bff1f7ab57598cb75c,16,46),(0x1133eb1b9828a4dd0146c,17,45),(0xa091ba3b449d6c65a02,18,38),(0x49e92ecdadaaa8c79988e,18,43),(0x27fadd6cff8e3be488d4a,18,49),(0x4e0fbfae45ad37298498,19,45),(0x1cf850d8f241715bff28c,21,29),(0xdaa6cfd64c98f6300dc30,21,36),(0x62705f084cf6e4e8102c,21,54),(0x3aeff41fc8f9a05836cbe,22,43),(0x226e243b6bf820996af5a,22,46),(0x33c883afa776fb8e0d4da,22,53),(0x2613e784cab9104b24e0c,23,36),(0x31dbd93debd07dad9a50e,23,43),(0x10a1e8dc4f26471e3bde2,23,52),(0x18aab158a6e66d9d18adc,25,29),(0x328cd04e00c95ddd11d40,25,36),(0x4a3f958b9ab24f5fae014,25,45),(0x34a3a8ab3e1b830c974b8,25,52),(0xdb33de4136de763554d4,26,29),(0x26a898ce9f199d40e31f8,26,44),(0x399041be48a569b7b4b80,26,45),(0x2fcb309c16ea00372dbe0,26,52),(0xa5836e1f353732ded666c,26,53),(0x35c397dce52abb04e95b0,27,52),(0x5fed2679997a7c8316ac0,28,36),(0x4715dfed99c5951992fe4,28,43),(0x3efa8979324a619184ac,28,50),(0x249ae5da75a0f91ef67b8,28,54),(0x132f6e1851e54c1a37bc0,29,29),(0x123ceafaee37f05822d8c,29,32),(0x6753ef3357e38bd5ea90,29,33),(0x1458b6b0488a12fd89c6,29,38),(0x769e522fc1af2a3efc06,29,40),(0x40f0760f18e8949ff6f2,29,41),(0x14bb7fddda649c10b5a72,29,49),(0x11083517da62920ecec96,30,45),(0x3af187cc46184f548532c,31,52),(0x6309a36b3ce7857833534,32,44),(0x1a68425be5e5345b54698,32,45),(0x767fa4f134c372ff7909e,32,47),(0x41581e93e6f3aa13f4112,32,52),(0x600aa0fe5a747f681c46,32,54),(0x1f030d28d0f5d56ffe156,33,53),(0x44f1bb215348664f8749c,33,54),(0x98c936bce1ad195e5ea4,35,39),(0x6899b00fc6623e0697ac,38,44),(0x4b701ee489e58e15d08a,38,45),(0x9e76c059b9786d48fa20,38,52),(0x958dd509e78aa6a8f0f,38,53),(0x34597c713fc13d006301,39,47),(0x7f81c26b2750886c5ae6,39,53),(0x6f700953d97a86f66889,40,46),(0x1984cd9620df37d24e749,40,48),(0xfbcf7a5d4640e2539f73,40,53),(0x861a168c6808aa8c0268,42,43),(0x1f9188ce70c71f25db8b,42,45),(0x4ae765ffab35b1c7b1ac,42,46),(0x4b043f3a7b05005dd06f,42,49),(0xe3117d4bdf3bbf3e26c1f,43,44),(0xd681b44766948446e52d,44,46),(0x2b5d4c6fdc0842c2dbae6,44,49),(0x9c29cff8ecc57d0187d74,44,55),(0x731ecb56b2bcdf1a6e46b,45,46),(0xf1870b13186c7efabe92,47,55)]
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
theorem conclusion : AffineWireTree.Solves t2181 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2181

namespace W113Vega13.C00.N2182
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2182
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2182.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x176dec6696462ac156,0x1000100121100,[.raw 2 0x1fdf75f 32 0x12c022d36503401c33001f02e462d232b05260420641d041a0419120d01fa19]⟩,⟨2,0x665e31d20950a51c,0x1001020111001,[.raw 2 0x1f7f57d 10 0x1300201370132012e06]⟩,⟨2,0x4e1ea0a54c5b3837a,0x1001010121001,[.raw 2 0x1f7777d 27 0x130020537053405310a2f0f2e052d0a2c052b061d020f020d1417]⟩,⟨2,0x633b2677aaeb3b74a,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1370130012f06012e02]⟩,⟨2,0x44670ee9cbe22be08,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x1008ec8257028eb44c,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x137020130012f012e06]⟩,⟨2,0x278f526b9fd7551c,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x137020132020004]⟩,⟨2,0x30e2561c632d3e4c8,0x1001010110200,[.raw 2 0x1f775ff 8 0x13102012f020004]⟩,⟨2,0x2113e3a8e35a0cde6,0x110101020110,[.raw 2 0x35ddfd7 27 0x537053405310a2f0f2e052d0a2c052b061d020f020d1417013002]⟩,⟨2,0x227942f8b05e7b4e6,0x10010201111,[.raw 2 0x3df7f55 12 0x13402230200060137020b04]⟩,⟨2,0xc4c73cf081b1c0376,0x110210001110,[.raw 2 0x35f7f57 8 0x132020137020004]⟩,⟨2,0x2a6f0e43d27c0e60,0x110012001111,[.raw 2 0x35f7f55 10 0x130012f012e06013702]⟩,⟨2,0x39d2b33c6a83907e8,0x110210001111,[.raw 2 0x35f7f55 8 0x132020004013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2182.length) := [(0x301224e719575c88c,13,13),(0x1307623b5b5b57f54,13,22),(0xff2d0ef1dac80b8ac,13,29),(0xfbb08239bec221914,13,35),(0x3372fbb9a880cad2b0,13,44),(0x4b491d02981d103218,13,47),(0x3b5f7c30637cc993d0,13,48),(0x14cb137745bee76ca6,13,53),(0x2527e55cc429b9f664,13,54),(0x6d0f2304d70912b36,14,53),(0x77773ae3589ed700,15,29),(0x1a7b3e46581428e944,15,35),(0x584acb6d45e095e80c,16,35),(0xae449d3f28579552,16,43),(0x5b816c7178b579b1a,16,48),(0xfbbc75b1ca777b486,17,44),(0x3cec9a70fac26d988,17,53),(0xb3b11c6d553ddee4,18,32),(0x5bf848dacd4396bc7e,18,43),(0x2f2a29ffbea3f08a4,18,46),(0xce93bdda10cdcc4ec,18,53),(0x4d0f11e0d65d41744,18,55),(0x40be8d3a2a96766e70,19,35),(0xad451eac9b982fbb0,19,43),(0xa00b50737173a6f28,19,53),(0x5216379fa6b1b509e,22,43),(0xab1f9b97286dca74a,22,44),(0x2d786fc6a744510f0,22,48),(0x1092079f08b9060698,22,53),(0x713f756f99f4555464,24,35),(0xbb741ea6681916410,25,52),(0x3e77f7ef52400c94c,26,34),(0x5323857fa53a41dec,26,53),(0xda9224db99a9dc018,27,36),(0x169329353aaa5d8f8a,27,52),(0xdadb99cc53710938,28,40),(0x1aebec91955faba1e8,28,55),(0x7bf0f4acf49892340,29,33),(0x3a6a60cfa04f453ffc,29,34),(0x4785ea4e4e23af3828,29,35),(0x359eb306064fa246,29,40),(0x21884cd683abb2f98,29,41),(0x19db8be207e0d221c0,29,44),(0x2dc73806d8e0a8a696,29,46),(0x206b8e0ce61a9a8086,30,52),(0x1d5d76fad253ea3410,31,52),(0x2166cfc62da8fc6e96,32,47),(0x26c68c677b27f3eb24,33,44),(0x664a8d3d7121e6970,33,48),(0x46282854a75709580,33,53),(0xba003d4ede60f4666,33,54),(0x1c567847a0214f3dc,34,43),(0x4b76af0525d92b5398,34,49),(0x169dffa01fd15ca4a,35,38),(0x59104533adb3234c,35,41),(0x23ec1db9469f763c,35,42),(0x228f9974f21e07ce4,39,53),(0x14a7da6b8b29958a6,40,45),(0x1bf9dc717048706e0,40,46),(0x640078e1d7a6f5342,40,48),(0x184a4ac8749232582,40,52),(0x11dd7f42c989e6691,40,55),(0x3ac3f6251cdefd534,41,52),(0x3a5528100066b6859,42,43),(0x2e3301b57284bea7c1,43,44),(0xf813be9f9ec7091bec,43,52),(0xf2f6d2c03cca335cf,43,54),(0x54a2f1c6489d33443e,44,44),(0x2f7e916664919c86fa,44,45),(0x7f174ccd81b8d7f1be,44,53),(0xa283675b553d0ccc1,44,54),(0x6b6f7c7a170057b05,45,47),(0x18467ec110389ca64e,45,53),(0x291d786ab2d5a9ef0a,45,54),(0x27ffe2d14dec4d1f05,46,48),(0x5b847d7d708f2cba02,48,52),(0x1d765596074d6ab917,50,52),(0x2907c2d90b114649fa,52,52),(0x1757abf35423214a00,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2182 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2182

namespace W113Vega13.C00.N2183
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2183.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,27271,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1b61e,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,66595,0x100100111200,[.raw 2 0x37df57f 17 0x12b0205360534052d02170216060e0f0d]⟩,⟨2,0x31081,0x100100121100,[.raw 2 0x37df75f 17 0x12b0205360534052d02170216060d0f0d]⟩,⟨2,32329,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x310c3,0x10010201110,[.raw 2 0x3df7f57 21 0x13402230405350531052e0a24021d021306120f0f]⟩,⟨2,69557,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,88287,0x1001010101210,[.raw 2 0x1f77777 8 0x133020136020b04]⟩,⟨2,0x1d8fa,0x110110001120,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩,⟨2,80990,0x1011011000211,[.raw 2 0x1d75ff5 17 0x5360534052d02170216060e0f0d012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2183.length) := [(815,0,0),(789,0,1),(1884,0,2),(2239,0,3),(1676,0,4),(479,0,5),(912,0,6),(1643,0,7),(625,0,8),(421,0,9),(1721,0,10),(2690,0,11),(2744,0,12),(1112,1,1),(2293,1,2),(436,1,3),(751,1,4),(1076,1,5),(873,1,6),(816,1,7),(1716,1,8),(1528,1,9),(594,1,10),(485,1,11),(391,1,12),(1527,2,2),(1535,2,3),(810,2,4),(594,2,5),(975,2,6),(1105,2,7),(345,2,8),(133,2,9),(1161,2,10),(1656,2,11),(1762,2,12),(863,3,3),(793,3,4),(1324,3,5),(1579,3,6),(1586,3,7),(1500,3,8),(1076,3,9),(1108,3,10),(1651,3,11),(1577,3,12),(96048,3,18),(0x20931d,3,34),(0x2d0178,3,36),(24508,3,39),(0x1b138,3,40),(7880,3,43),(207,4,4),(2091,4,5),(1968,4,6),(1353,4,7),(2237,4,8),(1973,4,9),(705,4,10),(292,4,11),(228,4,12),(567,5,5),(912,5,6),(1190,5,7),(1289,5,8),(1552,5,9),(1626,5,10),(1599,5,11),(1584,5,12),(442,6,6),(1251,6,7),(1248,6,8),(1307,6,9),(1599,6,10),(1940,6,11),(1886,6,12),(691,7,7),(1216,7,8),(1188,7,9),(1452,7,10),(1663,7,11),(1701,7,12),(133,8,8),(980,8,9),(2132,8,10),(1451,8,11),(1534,8,12),(804,9,9),(1734,9,10),(1025,9,11),(987,9,12),(316,10,10),(1009,10,11),(969,10,12),(665,11,11),(1340,11,12),(0xdb59f,11,47),(791,12,12),(0x54163,12,35),(0x273a9,12,43),(0x9a51b,12,46),(21141,13,34),(0x9d3be,13,35),(0x63008,13,52),(0x68d7e,15,52),(9248,18,38),(0x6906d,18,43),(0xb0f38,18,46),(0xc6c73,18,48),(0x348dc,18,49),(0x7ac21,18,53),(89037,18,54),(0x46161,22,52),(25700,23,53),(38257,25,53),(0x1f97d,26,52),(0x39802,28,52),(6977,29,40),(0x19fc5,29,43),(0x3b702,29,44),(0x1c503,31,53),(14708,32,34),(0x5ef89,32,52),(0x1fde0,34,43),(0x1feae,34,45),(0x1ebb7e,34,46),(0x14f093,34,48),(0x255862,34,49),(0xd6a32,34,52),(0x23ea0,34,54),(0x10c212,35,35),(30317,35,40),(0x8aaa9,35,45),(0xea2cd,35,46),(0xe8e10,35,47),(0x1bf753,35,52),(0x15c854,35,53),(0x2c167f,35,54),(0x19c7f7,36,47),(0x59820,36,53),(0x15620a,36,54),(8710,39,45),(33419,39,47),(24683,39,54),(675,40,40),(8810,40,44),(7109,40,45),(37759,40,48),(31882,40,54),(1433,42,53),(0x1f5190,43,44),(24273,43,45),(0xba80b,43,47),(0x5a3b7,43,53),(0x5b73c,44,46),(0xc7737,44,48),(95224,45,45),(0xd3eed,45,48),(0x14374b,46,52),(0x50559,47,51),(0xe5198,48,50),(0x75088,48,52),(0x6aec6,48,53),(0x1243e8,51,53),(0xd53f7,52,52),(0x5802f,52,53),(0x8697e,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(266,![6,-4,5,-11,-33,22,27,14,23,11,-40,-22,-26]),(531,![40,-14,30,14,-22,-6,5,8,-4,-21,-2,13,23]),(504,![40,-20,16,-8,-40,14,15,3,26,7,-16,-20,-15]),(730,![19,25,-10,2,-9,16,23,4,-40,-22,19,-17,-9]),(1171,![23,-13,21,32,-5,-15,3,10,-14,-16,-1,40,8])]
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
theorem conclusion : AffineWireTree.Solves t2183 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2183

namespace W113Vega13.C00.N2187
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2187.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2b2c8d2f217bb448bd58,0x1020010000111,[.raw 2 0x1ff7fd5 30 0x13802193419321930192f322d192b0128012703263223141d281c019619]⟩,⟨2,0x753a43afac4c64ec23e,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13802012b0209020606]⟩,⟨2,0x4d9e05b10e9c5189ace4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x14d25dddf2af1c5cee42,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,0x41998f21b7480fd89c68,0x1010010000121,[.raw 2 0x1df7fdd 31 0x138024b3519344b33322d4b2b02280227012632231e1d0a1c0a1b0a197d1b]⟩,⟨2,0x272246481a8d347ac6ce,0x100100121100,[.raw 2 0x37df75f 25 0x12b020538053705340530052d0220021d0217040d0a060f15]⟩,⟨2,0x178f4b951dc27ee420e2,0x1001010101120,[.raw 2 0x1f7775f 34 0x1330202933801e1351932322e4b2d322b0629042801962432235020018c1d04a619]⟩,⟨2,0x10934b23ba2dfff36a20,0x1001010120100,[.raw 2 0x1f777df 33 0x13102693801fa352d3432303c2f232d0a2c052840203c1d28160e10160d02c01b]⟩,⟨2,0x60d91ce39d9aa3aabac,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x1ebdcb8601da32e048e,0x110101001120,[.raw 2 0x35ddf5f 23 0x12f0205380536053305320a300a22041d06190a0b1413]⟩,⟨2,0x2a409bce1fe42cd832e,0x10010201110,[.raw 2 0x3df7f57 24 0x13402230423363231232e022a022906210e1d441201aa11]⟩,⟨2,0x18b53a1d99cc8b72da96,0x1001010110021,[.raw 2 0x1f775fd 23 0x5380536053305320a300a22041d06190a0b1413012f02]⟩,⟨2,0x1b044e9006fdf6ccd578,0x110101010021,[.raw 2 0x35dddfd 34 0x2933801e1351932322e4b2d322b0629042801962432235020018c1d04a619013302]⟩,⟨2,0x1ea07ada7ea3f5fb6540,0x110101020110,[.raw 2 0x35ddfd7 32 0x41360535053437320a310f2f3c2e372d0226142104201a1d040d01821b013002]⟩,⟨2,0x228300df5bb733adf644,0x10210001110,[.raw 2 0x3df7f57 22 0x1340223363231232e022a022906210e1d441201aa11]⟩,⟨2,0x247dec4a7ef521a37050,0x1101001110021,[.raw 2 0x177d5fd 29 0xa380a3505330f2d0f2b3c23041d021a0c130812080e060d4119013402]⟩,⟨2,0x6d84f1d5861f576b52e,0x110101021011,[.raw 2 0x35ddf75 33 0x693801fa352d3432303c2f232d0a2c052840203c1d28160e10160d02c01b013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2187.length) := [(0x10561f99f5c348de41aa,3,39),(0x309de19036536b9eb6b6,6,39),(0x27298519011fc0acf68c,6,40),(0x1a34caf40d86d16d6ac8,9,39),(0x2dc16462630e0f338af2,9,40),(0x1783eebaed3819f197e8,13,18),(0xb48802332218983cf47a,13,53),(0x9cfad0829efbb4ec0948,13,56),(0xab8530a0eb240406a48,14,14),(0xb4b8c50ad8f3802aea2,14,39),(0x12dcac08991065ee18e,14,40),(0x4021be3e82fc42a3e81c,15,48),(0x469d4f7aa72b2ec55072,15,53),(0x3ee9656229031d3b31a0,16,44),(0xf2f76e436c4ea027ae0,17,18),(0x470e10e1edcb0ed488a2,17,43),(0x4e163d48c09b2bc94160,20,35),(0xc3e4f0b3b8ff54396fc,20,52),(0x470e10e1edcb0ed488a2,21,43),(0xefa36cb73a8535560fc,22,25),(0x87910bebd5f6f19ee87c,22,35),(0x2500c7955a84f0463a46,22,43),(0x615cfe43d436e04115e,22,49),(0x1199ca752d0812f92a68,22,51),(0x1841e9a0109dd36b56c4,25,28),(0x3ee9656229031d3b31a0,25,44),(0x470e10e1edcb0ed488a2,25,45),(0x1429b9f870cf59eb0d50,26,43),(0x5128e8ee6a6b0b2ece6c,26,45),(0x65b3b226719d7fae65e,27,40),(0x566a7388a687e0de150e,27,52),(0x10c98782fdfdd21baff0,28,29),(0xcd60d865b13acbf7318,28,30),(0x2c4616e308415114672,28,39),(0x85fe3919a0069db73f2,28,40),(0x79d0d564513f17a4d8a6,28,45),(0xcf9a3dcc2c8d1f2173be,28,52),(0x2c656a4d9af857915080,29,29),(0x91cc3deb99c562cd598,29,30),(0x472b22069a0f80895f70,29,32),(0x111e3e346b9c8954d94,29,40),(0x94a7867c24cb7540370,29,42),(0x6943eadb6f4d2281e96,30,47),(0x302de7999b1fd8818716,30,52),(0x4a1d8ae3b7268778e4c6,31,56),(0x2c7116770757d09c576,32,41),(0x2e438667d998dd30cf1e,32,45),(0x8aa1b643bf6b42e18e1a,33,43),(0x162bebff308cc50c10f2,33,50),(0x89e96761470463e7dd4,34,38),(0x1cf77734d20b1585aee6,35,38),(0x1265bd80c7167e0d8c86,35,42),(0x2409db9a1f850c5af7,38,40),(0x18e4fac793c754237c3c,38,43),(0x2244645f10420f82295,38,48),(0x72be1dfac778dd65d4e,38,52),(0x79cfbe6d12ed2eb6875,38,53),(0x156cd1ebe9e24179a719,38,54),(0x19cdb6908e5fd467c1e0,39,46),(0x181d96995f476789945,39,48),(0x1090c46a77102dd158c9,39,49),(0x1e86875a222e162d90a5,39,52),(0x6d400dcd9e06cfedff6,39,55),(0xa7bb225d3b601536ab3,40,46),(0x175478512f8b91efed9b,40,48),(0x2215a835fc3d7b74f52,40,53),(0x48f8d05c99857471262,41,43),(0x8aca7f3b8c4deaaf0f8,41,45),(0x860b09b58f92784c4bf,41,48),(0xc30dfb09af78d2b93e0,41,49),(0x62db48791116ff07dbf,41,52),(0x57261a1500ba2ae4d27,41,56),(0x7af7b804c2b07aff6f,42,47),(0x3d8835935cd25cf4cd5,42,49),(0x5035537d10d03b568ca,42,52)]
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
theorem conclusion : AffineWireTree.Solves t2187 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2187

namespace W113Vega13.C00.N2188
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2188
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2188.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xd26bea62a4a20f842c,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,0x83974d94cca056409a8,0x102101111000,[.raw 2 0x37dd57f 6 0x13802013702]⟩,⟨2,0x654dd64fb558bfe20b0,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013702]⟩,⟨2,0xb893b401c2ea40364f0,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c02193819340f311930282e1423021e101d021c021a120d4617]⟩,⟨2,0x875b662118e4ebf16c,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1370224022306013802]⟩,⟨2,0x153b9936e91da234c70,0x1001010211001,[.raw 2 0x1f77d7d 29 0x13002193864361934642f192e042a0127322401fa23141e281d01c817]⟩,⟨2,0xdf526e8b32d3d96dc8,0x1001010121001,[.raw 2 0x1f7777d 32 0x1300241360535053437320a310f2f3c2e372d0226142104201a1d040d01821b]⟩,⟨2,0x2e993df9efe98e77c88,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x70146cb557b8ffe7858,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13702013802]⟩,⟨2,0x17583e102a52b937604,0x10010201110,[.raw 2 0x3df7f57 24 0x13402230423363231232e022a022906210e1d441201aa11]⟩,⟨2,0x16e89e93d65f4598584,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012b020604]⟩,⟨2,0x4d558aeb5d604390ac,0x1010210000111,[.raw 2 0x1df7fd5 8 0x137022404013802]⟩,⟨2,0x28476b18364f97c263c,0x110110001120,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩,⟨2,0x308299bdaa42f52d000,0x10110001120,[.raw 2 0x3dd7f5f 23 0x1340205370535052d052b142304130212020e020d1413]⟩,⟨2,0x1eb926bd689bee437e4,0x1001001110021,[.raw 2 0x1f7d5fd 8 0x12d020004013202]⟩,⟨2,0xe246614b855ca92b44,0x1101001110021,[.raw 2 0x177d5fd 23 0x5370535052d052b142304130212020e020d1413013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2188.length) := [(0x1aa11882836c80879a8,3,40),(0xe5f331a33f619c071c0,12,14),(0x2c0c821d621bc7b0a550,12,46),(0x71e26a0bbc6090beb8,13,13),(0x32024f7cfa2d313d5208,13,35),(0xb7ee1a6f23627fb7590,13,44),(0x1a3e7561d6e375178414,13,47),(0x994422a4ad135551210,13,53),(0x3913a829f6b6bc26d88,14,14),(0x658772b0513405ba3c,14,40),(0x8613e5bf18f02d51214,14,54),(0x436fe789d29f3e96a58,15,35),(0x78c3b4acc1bcd5cf188,15,47),(0x254661255ec4b1c1858,16,32),(0x84077ae27f5c8bc042c,16,47),(0x21a14e35ae5891dabcd4,16,48),(0x638f72a1cab2db9788c,18,43),(0x94b923beb332392877c,18,56),(0x13541bbf0e544a47ecb4,21,54),(0x3a7d506ac80b941bc90,22,29),(0x38e4f55a379522d7ec48,22,35),(0xb8c4fb7f8f713b5eb70,22,48),(0x18600b1f1b719f760fb0,22,52),(0x115a19dbba9456c66c58,22,54),(0x8d16ecf100045e4d370,22,55),(0x9cc55d974b1f19af398,25,29),(0xb881320e2bfc27f84fc,25,45),(0x93d87d9170a6fda100a,26,48),(0x352e5a3beab0b4ac4c4,26,52),(0xd4973fbc6dbc321c9fc,26,54),(0x14565b4c57092c6e9bc,27,45),(0x16f3b0ae3f7dc456226,27,52),(0x2caef576ec843acb000,28,34),(0x1a08f331e498069c049e,28,52),(0x817e913044d0497d47c,28,54),(0x3d76eb70ba65bf70ff0,29,29),(0x1e31529b143f0f4cfb68,29,34),(0x1fb8ea293fd019fbb2a0,29,35),(0x1e386b88fe28bce48f0,29,40),(0x78c85ce21ae3662a988,29,53),(0x129827f05203f35da23a,30,52),(0x6e507df8b7c70d0914,32,40),(0x20ae55e80a99ad6e484,32,45),(0xac3e58598953fc3b300,32,52),(0x177405dc25dd28373668,32,54),(0xbc755c942423d49e9a0,33,34),(0x5874c7a9a2fc9f139a2,33,52),(0xc1a1f60fde944b5b34,35,38),(0x4345786268aedba701,38,52),(0x37c04f04ee343aa4912,38,53),(0xf13d43e1ad85ab8e4a,38,54),(0x11420b984238f3e5704,39,43),(0x155599232332109a758,39,49),(0x346a78c7a33b4d77a8,39,54),(0x175d9aaac7da010859a,39,56),(0x2fb476dfd9f62dfdc,40,45),(0x3f9f248e0a36c6d2f36,40,46),(0x3de66c3060896d82b4f,40,48),(0x1fc18487d19c72271a0,40,49),(0x286dc21a32d0f249fee,40,56),(0x50cd82c5244c63f108,41,45),(0x15243c4dcc9de3c333e,41,48),(0x1070760b67803a2d783,41,52),(0x34eeee4062ed69f006,42,45),(0x1bde77aee5910fb2760,42,52),(0x3c3016fdea6724d982ac,43,44),(0x1cd42fd236df663ecc76,43,45),(0x48c6675318e9b1c29a2,43,51),(0x24ef2b16e9636168ff34,43,53),(0x18deb821684e344deff2,45,46),(0xfc66a223522a4bdd28e,45,49),(0x761f56f9906c6ad20f8,46,55),(0x1fd176a18d0b937175ac,47,50),(0x1908575e22e9a7bd0305,48,48),(0x24bf6c4a43e0b074b6b0,53,53),(0x13c170cf7da0ff08f830,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2188 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2188

namespace W113Vega13.C00.N2189
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2189
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2189.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xe24d2ca22d66529030,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x7a9de36769f03637ce6,0x100101211000,[.raw 2 0x37ddd7f 31 0x1370202933602933102932e0e2a0b29018c1d1e1a03d6161e151e0f09e215]⟩,⟨2,0x12de7c799a467c5c53c,0x100201111000,[.raw 2 0x37fd57f 28 0x1370201963601fa347d30042a01283c1d0a1a14162812500e01c815]⟩,⟨2,0x4b62786521fed9ffaac,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02053705340533053105300a2e041d021c040d0f13]⟩,⟨2,0x9fed3b59f6e5eedc9e,0x1001010201110,[.raw 2 0x1f77f57 29 0x133024b3701af364b34322f642e012a092802ac23461d01fa0001e115]⟩,⟨2,0x6fe83c29c22dc894f4,0x110101210001,[.raw 2 0x35dddfd 29 0x4b3701af364b34322f642e012a092802ac23461d01fa0001e115013302]⟩,⟨2,0x1149bddfb9e0639d6c0,0x1001010121001,[.raw 2 0x1f7777d 32 0x1300241360535053437320a310f2f3c2e372d0226142104201a1d040d01821b]⟩,⟨2,0x1525ffedec26af9c0b4,0x1011210000111,[.raw 2 0x1d77fd5 28 0x1963601fa347d30042a01283c1d0a1a14162812500e01c815013702]⟩,⟨2,0x12ca57eab05d5254842,0x10110001120,[.raw 2 0x3dd7f5f 31 0x1340205360f3505300f2d0a2b28230a22021d0216081304120a0e040d321b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2189.length) := [(0x7503d65795c7397ecb0,3,13),(0x72093849d86131f9ac,6,42),(0xd8cacb7e1c86439974,11,33),(0x39d0327638c734f1a68,12,32),(0x12c81ec835a2b0dc2310,12,43),(0x2186efc5fef7a40a804,13,13),(0x6c078d8cf2129c25b64,13,35),(0x10680f486484634b890,13,44),(0xd2128ee41ff9f39a1e,13,45),(0x5bc504d03580549bb0e,13,47),(0x1bc42b8ef64c198fc50,13,53),(0x6166f63eff9f115728,14,16),(0x2f1345498b47c78e2b8,14,18),(0x73c1a0d5028e093576,14,40),(0x1b795757a01d693afe2,14,44),(0x3e30e9a5db2d0b09396,14,45),(0x53821ba7fb2948c0d2c,14,53),(0x3e8f28c215a80c9b1fe,15,52),(0xbd54bf0e782853cbace,16,47),(0xe4c21ddd4dc3ebaab50,16,48),(0x2ef8d32c033c30539b2,16,49),(0xd5e289ba291a9e1674,18,27),(0x7d1e51842b5019363fc,18,43),(0xbab31bee223e7d3376,18,46),(0x1a76fb6810b70a2e2cc,18,49),(0xec24be2c277e222c10,19,29),(0x3508cbb96b2232923d8,20,29),(0x46721a9d76171f05ca4,20,48),(0x10646c8bd31e9efe76f6,21,54),(0x4338b46e51b6b5e9668,22,22),(0x3f5d0af77ee6ab36268,22,29),(0x7d1e51842b5019363fc,22,34),(0x294b547fb8ae6951824,22,48),(0x9af6d81aa019230e64e,22,52),(0x4434fc0826c7562bf04,22,54),(0xc531622834943b9e54,23,29),(0x23abda91924b0b1bcb4,25,29),(0x15260e9d529a3690218,26,29),(0xdbff6824e5d02067950,26,48),(0x7edaf80f72f143f1866,26,52),(0xab398f06602f770a146,26,54),(0x529973278d4422a8bfe,27,52),(0xa9b677e1a4426b4734,27,54),(0x1db5bf541eae9256a68,28,29),(0x744253c1acbec6a2c8,28,40),(0x82d49d74e33a68eaa84,28,52),(0x3faaf6d4327047242d0,28,54),(0x37b19d7bc3a8d62450,29,34),(0x48d935f07f29b250e6,29,41),(0x18a13d43ec9ff7c2c6,29,42),(0x37b0a414422d71c9f6e,29,43),(0x76b377b98341f0a3f78,29,55),(0x277ca85b2b061ac04c0,30,52),(0x1e8eb341fa0a9c47de,32,40),(0x1b6ae96debe16a1252e,32,52),(0x539af0dc0733ff7865e,32,54),(0x16f98643cdd5b3ee8c8,33,34),(0x1cb5b9ae2b6d243f894,33,50),(0x36863074d3398543ed8,33,53),(0x3921fe6ef7f3ec5a050,33,54),(0xe71fd5c7446d9b91d6,38,53),(0x733e77661d62010b21,38,54),(0x1d47ed99bada18841e,38,55),(0x42fafd37512385337e,39,46),(0x12547bf2e5a9e3c151e,39,49),(0x45e07efc31f93aa9b8,39,55),(0xe4b9e8699901b1fc5c,40,46),(0x7476e0f3c143afa6a8,40,48),(0x9bfcf27bd049b9f9a3,40,49),(0x3b1afb63e4d85b6e87,40,55),(0x11d84497ace42076e4f,41,48),(0x8ab8ee120441e6a87d,41,52),(0x590609188a550d96ce,42,45),(0x8450e9a37588027ce4,42,46),(0x125c0fe70445329a039,42,52),(0xb70fd1d07be821eb007,43,44),(0xafaacfe5c293219af92,43,47),(0xa5fa47e19da70f72add,44,50),(0x87740fb09f376d5e86c,46,53),(0x4f4c83048995f9966ae,47,50),(0x19c5e4ace30fd9e1b378,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2189 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2189

namespace W113Vega13.C00.N2192
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2192.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x230f657ce61a1955afe,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,0x15cd7bedc2fa94fe3f0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x5d5786f4adbe1776c38,0x1000100121100,[.raw 2 0x1fdf75f 30 0x12c027d38323619343231192e192b012804260a20461d3c19140d01e119]⟩,⟨2,0x6995a672364140dbe0,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013702]⟩,⟨2,0x11cb1a2f806104ebee0,0x1011011000211,[.raw 2 0x1d75ff5 8 0x137020604012b02]⟩,⟨2,0x24d19e6749aa96a2c48,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012b020604]⟩,⟨2,0x63204d296bb34dc89b8,0x110010001121,[.raw 2 0x35f7f5d 28 0x1380219351934642d4b2c022a012902271e1d0a190a180a17019617]⟩,⟨2,0x3c03838d27b1134010,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x31c4e6740165ee8ec0,0x111011020011,[.raw 2 0x3575ff5 30 0x7d38323619343231192e192b012804260a20461d3c19140d01e119012c02]⟩,⟨2,0x4715071b0015a34b00,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x131e1e2e540b0c62780,0x10110001120,[.raw 2 0x3dd7f5f 27 0x134020a380a2d052c052b1423021d021906130412040e020d1e17]⟩,⟨2,0x11cd959800687d5a45e,0x1101001110021,[.raw 2 0x177d5fd 27 0xa380a2d052c052b1423021d021906130412040e020d1e17013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2192.length) := [(0x1f630cca655c0921042,0,42),(0x581013807c5e10422c,12,43),(0x28aac084a580711a7a2,13,45),(0x3da1bbebab7e5c25528,14,18),(0x62662fa52bbc653a7c4,15,35),(0x7ccf0a64ce089ebb956,16,44),(0x91236e8588127d727c,16,48),(0x7c7e8dafb2072b5998,17,45),(0xd26c79aa638f493317c,18,49),(0x76f3ed484804b4a4370,20,35),(0xa8e26c5efb8912e0298,21,36),(0x20d9b47074bd492f36,21,42),(0x4548b6d111f65b1bde,21,52),(0x5d4d01e8c2aa6ddfa,23,42),(0x6937953efa0e04f3aa8,23,52),(0x8af7acb2286b6ca852a,24,52),(0x1bb84a13d823cc57ea3c,25,34),(0x4bb993f8e1f839297d4,25,36),(0x297339ea6ce413ca6,25,42),(0x1f2b9875513cc856b54,25,45),(0x2a43a0357be3357b4c6,25,52),(0x8b2a6d8b143ec1afba0,26,45),(0x86af4dc49f810099246,26,52),(0x6e4ffd13901dd81dc,27,42),(0xae4d3a08ac321d57f14,27,52),(0x932e4ddce4ea7eeefb8,28,37),(0x39f070d6a2914d75a,28,40),(0x2633c05459804051f4a4,29,34),(0x105c36c9238903a54134,29,36),(0x1579fd43b577ad12ca,29,41),(0x8b1029082cff247f9f0,29,53),(0x1b3340acd4fef0bf7c0,29,56),(0x38ba615975037d9344c,31,52),(0x2339a1669825a01a78,32,35),(0xe308c2aa9a63b7c5dc8,32,36),(0x73d1476482339f4c22,32,45),(0xad5ac9848907a695492,32,52),(0xd14ac454f32222413e,33,40),(0x9e9a010bf19ba5e1050,33,45),(0xaabd1dbfbe2193b637e,34,46),(0x101d057a509983bcd454,34,48),(0x1db80e137c8d222a8eec,34,49),(0x5e5408dade403217de,35,38),(0xb2658348db826ada14,35,39),(0xfd7dcb4e8ed077aad4,35,40),(0x186b84d6651b2ac97834,35,44),(0x354a2e15f438a04ad90,36,46),(0x150a8cd9a654a9a01606,36,49),(0xaad31e3b804e047bb6,38,45),(0xfa67b6d17a5bf5abc,39,44),(0xda9e75f4ceeb507ccb,39,47),(0x7f5182e184e524c369,39,49),(0xb88c1ca6ec7e349054,39,55),(0x12e854cbe1848762233,40,43),(0xbbfbf982d2fcac9e24,40,45),(0x1324a17d70e8e34f0b8,40,46),(0x24c01888808ba15fc9d,40,48),(0x17b48d76ef613cb0533,40,52),(0xb2ae64d7506814ceb7,40,53),(0x4a1f18c4aff6f602c4,40,54),(0xe2b74b0849c496cb3d,40,56),(0x16580ca2500efd65e4,42,46),(0x885b4a516ab976015d,42,52),(0x349cab3c0f731b3d0922,43,44),(0xf78d681a2c284bf1c91,43,45),(0x25c57e44e5d29436c9f5,43,47),(0x4d6469ee3c19738fe26,43,56),(0xf2eadbac39ebc1422a,44,44),(0x5d1eb22b9934ab36619,44,46),(0xef90bf31f5387d28691,44,49),(0x2af7e8af618e50a7c77c,44,56),(0x2fe2c80ca2072b546d7d,45,46),(0x31fcc09be36fd650857,45,53),(0x686987bd9cae9746808,46,52),(0x1c93c191631b463bb146,47,56),(0x5ea2bb8ff2e2940d8de,48,55),(0x89ef4246d79e702dc29,51,55),(0xad35c90aace7e3c5ab,53,55),(0x3650c91e54c7f97ec8d4,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2192 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2192

namespace W113Vega13.C00.N2193
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2193.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1bef8cdd5f46c190bb04d2,0x100100111200,[.raw 2 0x37df57f 8 0x12b020137020604]⟩,⟨2,0x274b07cd547f3e64d9bce2,0x1000100121100,[.raw 2 0x1fdf75f 38 0x12c0202ac3601963401e131643001e12e01962b032902283c2001961d141a3c19780d05a31b]⟩,⟨2,0x560cbd70ebf96eefb2438,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380130012f06012e02]⟩,⟨2,0x1fc16efc1055545e19d66,0x102101111000,[.raw 2 0x37dd57f 10 0x1380136012b06013702]⟩,⟨2,0x16869be669e2d194460d94,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x138020130012f012e06]⟩,⟨2,0x2585f216ee86c78318302,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x138020132020004]⟩,⟨2,0xcaddf107d61af63e8cce,0x100200111100,[.raw 2 0x37ff55f 12 0x12b02013801370136022408]⟩,⟨2,0x60fb3c83e12be616f43c8,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013801370136022402230a]⟩,⟨2,0x3495ee6278f89395bd834,0x1000100211100,[.raw 2 0x1fdfd5f 12 0x12c0201380136012e022208]⟩,⟨2,0xfd02bdafc53e22287b0b4,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0201380130012f06]⟩,⟨2,0x483af8d73f5c27aebed9c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x2c5b38275ee46e3e29280,0x1001010121001,[.raw 2 0x1f7777d 27 0x130020538053405310a2f0f2e052d0a2c052b061d020f020d1417]⟩,⟨2,0x1393b88b6ee6721046a33a,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1370201380136012b06]⟩,⟨2,0x14463ad541c850f72e0952,0x110210001110,[.raw 2 0x35f7f57 8 0x132020138020004]⟩,⟨2,0x10b5b2d04abe5783a84648,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012b020604]⟩,⟨2,0x110349b58299d15c789d0,0x110110001120,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩,⟨2,0x15b69d0bc1a2389fadd4fe,0x10010101120,[.raw 2 0x3df775f 14 0x134022304013801370135020b08]⟩,⟨2,0x15579f0e52e6a004dae24,0x1101101010021,[.raw 2 0x175ddfd 14 0x13801370135020b080134022304]⟩,⟨2,0x89eb18cfc2c5056086be6,0x1001021110001,[.raw 2 0x1f7d5fd 10 0x1380130012e06013202]⟩,⟨2,0x2e4f28bb21403b1022ed0,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x138020004013202]⟩,⟨2,0x749260b7d8be022f0c14c,0x1101001110021,[.raw 2 0x177d5fd 23 0x5370535052d052b142304130212020e020d1413013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2193.length) := [(0x1947680a9f0df57c786d28,11,13),(0xb56ad3e5511454b039604,13,13),(0x6d9f645599859d5333ba4,13,35),(0x16766e978a24e7e52638c4,13,43),(0x86e44bb026de915ff8b94,13,47),(0x1ae42443dd6d09289a9b3c,13,50),(0x61614d978f7d2c4e72c6e2,13,53),(0x5303671aadaaa66822df0,13,54),(0x14b2848003d83bc80695e0,14,14),(0x79f4e13edfccc12931666,14,47),(0x2bf5854ac93fa5838b700e,15,44),(0x6f45c40d86cc4fd771d44,15,52),(0x4e4484dbc5da4f258bdd2a,16,43),(0x1c770e929641a111d34b9a,16,45),(0x3669117870c982eaf876d8,16,49),(0x43ef02f5c7451c3027077a,16,55),(0x4738ed367c924053d42d8,17,45),(0x7ecec3790c3c14450b5dd4,20,35),(0x41b289d947ff6f341be38c,20,48),(0xcee6b17c217db92eaa37e,21,48),(0x55a351444d603506394aa,22,44),(0x120da5b19a33717e46cf2e,22,48),(0xc24300891ad5f1e59c0fc,22,52),(0x231697198a6a41adc3578,23,35),(0x42b64a347af54b38a7c54,24,34),(0x55e0da17ea3dd3b2133b8,25,25),(0x77414fe9c3c5a3ba6b344,25,29),(0x2354dd25f869674a2ef368,25,34),(0x4a32456230f769dcaf0568,25,35),(0x1c1d3ce8129c7a82b85b64,25,48),(0x1e7f74037a435cf42fe1d4,26,52),(0x16f17cd3809b83e4c1c21c,27,36),(0x2a06ffd1d910d5db957d2c,27,52),(0x336d3bd9359a42d56f95f8,28,36),(0x2b7e8daebb54750f29be7a,28,52),(0xd8c51e8dc49844ce58808,29,36),(0x2ce618bf5331d7aca5880,29,40),(0x465f1e8f6813324ad12dc,29,41),(0x813be036f7cbe089517712,30,52),(0x4ea745261f5b969065615e,31,52),(0x1547cf8cb753e2c4dcb48,32,40),(0x2a5027cd317ab6cbaa90cc,32,44),(0x909a8f2faf7df8dfdc006,32,48),(0x42eecc961a33271bda97a,32,53),(0x555ba663bfe34256f3e020,33,34),(0x37943e5836ead0ed089e94,33,35),(0x3e409752540e4b70849802,34,49),(0x10b1df2efd1d2d3c7eee52,35,38),(0xd5d8b53425e33344eb9ce,35,41),(0x2103b127be3d8b1f4e68,38,45),(0x333a3028c85c717694db8,38,53),(0x3305568ea0ecddba300be,39,43),(0xfd8adc412f4e01eb0e59,39,45),(0x606d0e8cf4645b3eb30f,39,54),(0xeafd74eb1355dc6f35a9,40,45),(0x85540a0db79dc51978d46,40,46),(0xca671c7bf4e47a3e2f849,40,48),(0x3ceb31e1ba989d572f048,40,52),(0x3333106c1fcafb98c0f97,40,54),(0x4511a41b1fadcebea68e0,41,43),(0x5145887601429e2191049,41,48),(0x8dceb9f818036789a2b96,41,52),(0x4a458dc6513f17db98b72,42,46),(0x5f369fd65e7980e001a5f,42,56),(0xb305b436a0a9088ea8a811,43,53),(0x292119d59f10ef90f46cad,44,49),(0x9fd845192c84598b86e045,46,52),(0x281f72933c6762e8a8660,46,53),(0x1e3c1d7d32053092914df,50,50),(0x87e9bc7ed213111c5cec8d,55,55),(0x43bcc858acf9cc260cc03c,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2193 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2193

namespace W113Vega13.C00.N2194
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2194
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2194.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0xda4e455,0x1000100121100,[.raw 2 0x1fdf75f 38 0x12c0202ac3601963401e131643001e12e01962b032902283c2001961d141a3c19780d05a31b]⟩,⟨2,0xd573abd,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x10b4f701,0x100101211000,[.raw 2 0x37ddd7f 19 0x1370205310a240a22021d04160215020e0f0f]⟩,⟨2,0x8e32686,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5310a240a22021d04160215020e0f0f013702]⟩,⟨2,0xc52750,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x6416617,0x10110001120,[.raw 2 0x3dd7f5f 29 0x134020a3505300a2d052c052b1e230a22021d06130212080e020d2319]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2194.length) := [(0x3126c,0,0),(0x6263c,0,1),(0x6253e,0,2),(0x62576,0,3),(0x626a5,0,4),(0x62429,0,5),(0x6235d,0,6),(0x62417,0,7),(0x622df,0,8),(0x62428,0,9),(0x626b4,0,10),(0x62598,0,11),(0x66bd6a09,0,12),(0x60b98046,0,52),(0x312c5,1,1),(0x625ba,1,2),(0x62432,1,3),(0x62437,1,4),(0x625ab,1,5),(0x624c9,1,6),(0x6241b,1,7),(0x625c1,1,8),(0x62605,1,9),(0x62512,1,10),(0x6242e,1,11),(0x62435,1,12),(0x312be,2,2),(0x6253c,2,3),(0x62527,2,4),(0x6248c,2,5),(0x62404,2,6),(0x62409,2,7),(0x624dc,2,8),(0x62602,2,9),(0x6251c,2,10),(0x6260e,2,11),(0x85d962e1,2,12),(0x3126f,3,3),(0x62361,3,4),(0x62630,3,5),(0x625d2,3,6),(0x625a3,3,7),(0x6268c,3,8),(0x62645,3,9),(0x623b8,3,10),(0x6241a,3,11),(0x62419,3,12),(0x311da,4,4),(0x6275e,4,5),(0x62668,4,6),(0x62534,4,7),(0x62637,4,8),(0x62418,4,9),(0x625bb,4,10),(0x6215f,4,11),(0x62406,4,12),(0x311c2,5,5),(0x6239b,5,6),(0x6249e,5,7),(0x622c7,5,8),(0x623f2,5,9),(0x6267d,5,10),(0x626bd,5,11),(0x626dc,5,12),(0x312e4,6,6),(0x6263a,6,7),(0x62422,6,8),(0x6235d,6,9),(0x624cf,6,10),(0x62653,6,11),(0x625b0,6,12),(0x589fdb40,6,36),(0x3130c,7,7),(0x625b3,7,8),(0x624a9,7,9),(0x62403,7,10),(0x625bf,7,11),(0x624bc,7,12),(0x311e2,8,8),(0x62529,8,9),(0x62404,8,10),(0x62832,8,11),(0x62605,8,12),(0x313f7,9,9),(0x6231c,9,10),(0x627b5,9,11),(0x6255e,9,12),(0x518483f,9,18),(0x70a6dc53,9,55),(0x313d6,10,10),(0x6220c,10,11),(0x62551,10,12),(0x351c9180,10,44),(0x311f6,11,11),(0x622f5,11,12),(0x3122d,12,12),(0x88cb7fa4,12,35),(0x1274a868,12,43),(0x6210ff1b,12,44),(0x144890790,12,46),(0x159eefe00,12,47),(0x23f22b460,12,48),(0x119fdfdf,13,45),(0x13a202a4,14,34),(0x1077cc0e,14,45),(0x53a846b6,14,55),(0x5f039e5,15,52),(0x5e9988d,16,52),(0x370e558,18,29),(0x3c49166d,18,43),(0x1dd88c14,18,49),(0xb15016,18,54),(0xa5eee12,21,34),(0x1165da5,21,44),(0x156e4722,22,29),(0x13d06f3,22,42),(0x226fe37e,22,48),(0x1d3e9cff,24,52),(0x6fc0e2f,24,53),(0x9c6bcf,24,55),(0x28909117,26,52),(0x1d887fa8,28,52),(0x27ca253d,29,34),(0x604ff7b8,29,36),(0x24fc139,29,40),(0x1f07d7c6,29,45),(0x6f3f4bf,29,48),(0x12de889c,29,53),(0xb0d5b92,29,55),(0xb14e5ea,30,52),(0x9062f02,32,34),(0x35bdae75,32,36),(0x1033a016,32,52),(0x1d9114df,33,34),(0x14ea359,33,36),(0x3c0d493,33,52),(0xac08414f,34,35),(0x1e52f885,34,44),(0x39f17514,34,45),(0x727c53c9,34,46),(0xb26fbe72,34,48),(0x53a1f24e,34,49),(0xb300c0f4,34,52),(0xb5843892,35,44),(0x618c6ed8,35,48),(0x408b2f8f,36,44),(0xfced9a7,36,45),(0x3c7fd9b2,36,48),(0x37c06c60,36,49),(0x4b2922d,36,52),(0x29ceb2d9,36,54),(0x1b729d8,40,43),(0x10cf8a0,40,46),(0x45c8e05,40,48),(0x24e07c6,40,49),(0x3acba0,40,53),(0x1e8a61f,40,54),(0x7ab20,42,52),(0x4ee0767,43,45),(0x3047605b,43,52),(0x263e95b7,44,44),(0x1e2e989b,44,45),(0x539a94f,44,48),(0x38e0626e,44,49),(0x1cd9c2ba,45,48),(0x2aeaa5bf,45,49),(0x3d4101b,47,48),(0x2c4dbf89,48,53),(0x1bf7414,49,53),(0x30a58e20,49,55),(0xc2e8f8b1,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x83374,![24,-15,6,-22,-33,34,21,1,33,12,-10,-40,-25]),(0x2dc03,![17,1,-5,-14,20,12,-1,-11,-19,-34,40,-32,9]),(0x93425,![19,22,27,-3,-13,8,-40,-28,-9,34,10,0,9])]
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
theorem conclusion : AffineWireTree.Solves t2194 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2194

namespace W113Vega13.C00.N2199
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2199.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x6fc56,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x38fe0,0x110010001121,[.raw 2 0x35f7f5d 25 0x1380205370a350532142d0f2c01270a1d0619041702132815]⟩,⟨2,0x26638,0x110010001211,[.raw 2 0x35f7f75 10 0x1380201350209020606]⟩,⟨2,0x24fd2,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2199.length) := [(24699,0,0),(49904,0,1),(50240,0,2),(50717,0,3),(50873,0,4),(49148,0,5),(49907,0,6),(49818,0,7),(50026,0,8),(50351,0,9),(50414,0,10),(50284,0,11),(50967,0,12),(0x2bcee,0,29),(77736,0,40),(24950,1,1),(50323,1,2),(49890,1,3),(49957,1,4),(49945,1,5),(50119,1,6),(50139,1,7),(50174,1,8),(50333,1,9),(50088,1,10),(50268,1,11),(50098,1,12),(25097,2,2),(50133,2,3),(49953,2,4),(50165,2,5),(50079,2,6),(50076,2,7),(50077,2,8),(49701,2,9),(50086,2,10),(49995,2,11),(49770,2,12),(52399,2,40),(24439,3,3),(48846,3,4),(51240,3,5),(50312,3,6),(50573,3,7),(50238,3,8),(50422,3,9),(49615,3,10),(50002,3,11),(49245,3,12),(33393,3,40),(0x604bb,3,53),(0x12888d,3,54),(24490,4,4),(51385,4,5),(50392,4,6),(50567,4,7),(50125,4,8),(50332,4,9),(49607,4,10),(49843,4,11),(49184,4,12),(0x5af8b3,4,45),(24290,5,5),(49763,5,6),(49591,5,7),(50055,5,8),(50215,5,9),(50626,5,10),(50443,5,11),(51311,5,12),(24996,6,6),(49943,6,7),(50045,6,8),(50068,6,9),(50149,6,10),(50127,6,11),(50304,6,12),(38885,6,40),(0x2da01,6,50),(24937,7,7),(50033,7,8),(49987,7,9),(50252,7,10),(50131,7,11),(50474,7,12),(25021,8,8),(49975,8,9),(50083,8,10),(50040,8,11),(50134,8,12),(24794,9,9),(50096,9,10),(49871,9,11),(49918,9,12),(24902,10,10),(49948,10,11),(49663,10,12),(0x24157b,10,36),(0x1d8bcf,10,48),(0x90cb2,10,51),(24961,11,11),(49792,11,12),(24574,12,12),(0x2fa95c,12,35),(0x648967,12,46),(0x80eec,12,49),(0x57e47,12,56),(0x10d88a,13,48),(0x3b701,13,54),(2738,14,39),(0xc6517,14,45),(63759,14,51),(0x823a3,14,54),(74277,16,29),(0x28931,17,54),(0x4a976,18,45),(0x62443,18,49),(0x3453c,18,56),(0x189c9,19,29),(0x361b3,19,45),(18339,21,39),(0x1fe57,21,45),(0x6312c,21,50),(22986,24,48),(0xc8a41,25,55),(0xbe10c,26,54),(0x22a1c,27,54),(35635,28,40),(0xdc177,28,50),(0x53c8d,28,54),(45972,29,33),(0x69588,29,36),(27046,29,42),(0x3d2fd,29,46),(0x7b26e,29,53),(0x5933c,29,55),(75577,29,56),(0x77f2c,32,36),(6191,32,40),(0xb7a9e,32,45),(0xa5cc3,32,53),(2557,33,40),(0x40709,33,54),(0x1167d6,36,45),(0x14b4e1,36,46),(0xd2601,36,49),(5081,37,45),(32719,39,46),(68454,39,49),(58863,40,44),(26627,40,47),(62073,40,55),(7406,41,45),(13917,42,45),(30521,43,53),(0x5ed35,43,55),(0xfee53,44,48),(0x39ff3e,44,50),(0x38746,45,52),(0x12c36f,45,53),(0x5e289,46,54),(0x1c3e00,46,55),(0x4bbff,47,47),(0x13c7ef,47,50),(0x84726,48,48),(0x3171e1,48,53),(0x1f2f71,49,55),(0x72900,50,53),(0x92544,50,55),(25408,52,54),(0x149055,53,53),(0x63270,53,55),(32135,53,56),(0x1f375,54,56),(0x9ccc4,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1389,![26,-1,-4,-33,-34,40,8,14,2,0,-15,-8,-31]),(88250,![3,0,1,-2,-1,1,-1,-3,-4,-2,0,4,3]),(204,![15,28,-15,23,11,8,-1,-8,-9,-40,2,-17,-15])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t2199 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2199

namespace W113Vega13.C00.N2200
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2200.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1444f7c391a4eb52,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x5b1d0e85f52ca72,0x110102001110,[.raw 2 0x35dff57 10 0x12f0201380130012e06]⟩,⟨2,0x640a5d6aee2126c,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x682cca416c7e066,0x110101020110,[.raw 2 0x35ddfd7 27 0xf350a320a310a2f052e0a2d02210420041f061d040d1e17013002]⟩,⟨2,0xc02fd7a1098acf8,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x138020130012f012e06]⟩,⟨2,0x450f58d93e66df2,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380130012f06012e02]⟩,⟨2,0x2c5402b8447bcfe,0x1001010211001,[.raw 2 0x1f77d7d 23 0x130021e360f350f2e1e2d012a0421021f0a1e061d3713]⟩,⟨2,0x77e392d521b30ae,0x1001010121001,[.raw 2 0x1f7777d 27 0x130020f350a320a310a2f052e0a2d02210420041f061d040d1e17]⟩,⟨2,0x25b17b40b1f0a76,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x575fd0e30607ec8,0x110120001110,[.raw 2 0x35dff57 10 0x1320201380130012e06]⟩,⟨2,0x88e24875d644a0c,0x1001010110200,[.raw 2 0x1f775ff 10 0x1310201370134012f06]⟩,⟨2,0xa457bffb496d28,0x110210001110,[.raw 2 0x35f7f57 10 0x1320201380137013406]⟩,⟨2,0xf259a4c30e7420a,0x110012001111,[.raw 2 0x35f7f55 10 0x130012f012e06013802]⟩,⟨2,0x11bf920058ec68e8,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2200.length) := [(0x3e329653c0e94d8,3,44),(0x1080813663fd5bd98,12,35),(0x13ac5fee5826212d2,12,49),(0x242042167febe414,13,14),(0x49233126375e5a8,13,29),(0x749bb2289646b654,13,44),(0xdef8f1844ff21e6,13,45),(0x8d93f586c1886e22,13,47),(0x8f8408656358b7ec,13,48),(0x44d523f117e25900,13,54),(0x1f7e18b77b4a344,14,14),(0x1810759ce3c82b48,14,29),(0x507c0b1ccfa0032,14,46),(0x274927079b2e8e4,14,50),(0x7b7808fecdbd628,15,45),(0x130483a4797df22c,15,54),(0x4b344269c89759c,17,45),(0x5faa8d62a8d18010,17,54),(0x18a3c5c4ee648b44,18,45),(0xba1d7bdafb510ca,18,54),(0x4ca4638e3d5d488,19,45),(0x456ca15237c3352,20,45),(0x3b9f07b6fe380832,20,54),(0x4492bf5452c954,22,29),(0x3c80d0257a8283e,22,45),(0x1baa1d996114e122,22,50),(0x7ee2838907f6a70,22,53),(0x12127afb541f8e04,22,54),(0x187b24f65657da3c,24,48),(0x166a0fabe10ff90c,25,55),(0x3843d01c1b892816,25,56),(0x6fe655dba5bb650,26,29),(0x42326d4ffaa64a6,26,45),(0x10c2d005199162fe,26,53),(0x20dbd303877ab1d8,28,50),(0x426c3606fc96600,29,29),(0x886d6f046f2e76c,29,32),(0x48c2d9d4f29954c4,29,35),(0x20ae08c935fbe92,29,41),(0x94ae8deec6941c0,29,45),(0x2652bcea7d8d3f0e,29,49),(0x5012db5d0bee0f6,29,52),(0x4e416d4eae538bfe,29,53),(0x19452396883f1100,30,55),(0x59d66358351a10,32,40),(0x579d0a14b9d7bfa,32,50),(0x455bed77defe9a4,32,55),(0x34d1d68734ab3626,33,50),(0x11d4ca5796a0e274,33,54),(0xe127be5202a81e90,35,53),(0x3be375b4f5ebe940,36,49),(0x4018caaeabd95c6,38,45),(0x3676d4e9a6ec0d3,38,48),(0x2b5e9c012d22c23,38,54),(0x2fd94cceea9d0f8,39,46),(0x143e63aec302bc9,39,49),(0xd35b00be3cb908,40,47),(0x22adf6bbef7f4d2,40,55),(0x3960c78cc01b86a,40,56),(0x25307600454258,41,49),(0x1ea9c1a824165232,43,44),(0xa9b14c29f926207b,44,44),(0x6705ca5252bb19f4,44,47),(0x79336c3c0fd525d7,45,45),(0xa81df881ef2b30a1,46,51),(0x557c1ac803a8fc7,46,53),(0x3d8f9975b383eae3,46,55),(0x15c10b7a86dad017,46,56),(0x463d4e59c0c5ba3e,47,47),(0x2b020cbc0e42471d,47,50),(0x5a339ca9b308d76b,48,48),(0x38fa200f3d2f06e9,49,50),(0x826d47b30683e01e,49,51),(0xeeaf9b275a56f34,49,53),(0x362fd185a636e882,49,55),(0x3c892e203c669883,51,51),(0x4865f6906e5bb2fd,55,56)]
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
theorem conclusion : AffineWireTree.Solves t2200 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2200

namespace W113Vega13.C00.N2202
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2202.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x65d72208aaf0c88,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x282c572178b3d8c,0x110101020110,[.raw 2 0x35ddfd7 27 0xf350a320a310a2f052e0a2d02210420041f061d040d1e17013002]⟩,⟨2,0x69a0a0ef180e444,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x2666733c81717a0,0x210010001111,[.raw 2 0x3df7f55 29 0x1380201af3764353232022903270a1f1e1d0a1b0a1814171e1201fa17]⟩,⟨2,0x3223e0839f22d48,0x1201101110000,[.raw 2 0x1f5d5ff 29 0x1af3764353232022903270a1f1e1d0a1b0a1814171e1201fa17013802]⟩,⟨2,0x15624ed82c70ce8,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2202.length) := [(0x2b98fb08eecd100,3,40),(0x539331386a3038,6,40),(0x2c8b17e6c79e73c0,10,12),(0xa1cbaa473303268,12,32),(0x3586fcb8faa2c440,12,49),(0x3eb1a77ac6475094,12,55),(0x22b12b632251974c,12,56),(0x9046e57d90a890,13,14),(0x21d6343c907ad48,13,22),(0xef08afbf1b8df90,13,44),(0x58e6dc504733fdc,13,45),(0x3e33cc07f7d7ae0,13,47),(0x56bf5e8f8ba1e5c,13,56),(0x296b67ec5f28c8c,14,29),(0x47b3b60f400ac5c,14,45),(0x678b2c6738c96a8,14,56),(0x113a630b340d002,15,29),(0x19e13df943c498,16,45),(0xdb430fadf5ecf1e,17,54),(0x10fa1c521b4fda0,18,49),(0x1b02025e1c09cd8,18,56),(0xf41edc6d6ba9d8,20,32),(0x475c4945f70a88c,20,46),(0x84421897062d10,20,49),(0x13af3c6db215416,21,29),(0x4818e8a24df38c0,21,36),(0x94a233adce01b8,21,39),(0x885bce230b33992,21,54),(0x8b279fd9b4e8ac2,22,53),(0x213776d4de37ff0,22,55),(0x4126d4cf34dc574,22,56),(0x15caebfe80f0e28,23,29),(0x6740e5ad32d7e48,24,48),(0x1a7b059386b257a,24,54),(0xb6ec733592f9a0,25,25),(0x7916cbafd96ace,25,54),(0x3c4d548dc896b24,26,29),(0xd1a0a0157c2572,26,53),(0xc5004c467b9e696,26,54),(0x2acb16374666d0,28,40),(0x141a87b99b73f68,28,50),(0x1906dadd9006578,28,53),(0x3a5ac147fae73cc,28,54),(0x6dbe2f92e74aa38,29,32),(0x56657c1d41d44a,29,38),(0x1f38c42e5e56c1,29,40),(0x9644e49f5631f7,29,42),(0x2298de0d25f5a3e,29,46),(0x11aee149dd76def,29,52),(0x5eb1726aaace657,29,53),(0x14476cb88465cc00,32,36),(0x128dcbc93a00f0,32,40),(0x10d2980927073e14,32,50),(0x96f688ae18584e4,32,53),(0xfb4f6333fa70c88,33,45),(0x4ad259c78b2ba74,33,50),(0xadc43d0dd774c54,34,53),(0x3abf49ce66662448,36,46),(0x20622418b4a3e404,36,49),(0x106f9a9c853f19e,38,48),(0x4a7f052098b5c4,38,54),(0xbc0bda06694f80,39,46),(0xbc77d9c21477f4,39,47),(0x6098bb2273cdc4,39,49),(0xdeb458fc745b32,40,48),(0x2a0dfba84b01ad,41,54),(0x2176bd0404d2642,43,48),(0x23cf4fbb2299bc7,43,53),(0xd18113b0b16d682,44,44),(0xaae71d9cc79f13c,44,50),(0x76bfed14371846a,44,53),(0x16ad2d93be539d44,45,45),(0x390e628f299e4a,45,46),(0x14806464d5c66f3c,45,47),(0x48edd8dc0e2e208,45,52),(0x9d7a9c33cf8fea0,45,54),(0x26f83ce47e92e50,45,55),(0x3fdf5f18e4399a6,45,56),(0xbdb3bbe37a86d86,47,47),(0xfb7bddcdd4c0934,47,50),(0x213a75c1e28933be,48,53),(0x1fd1ca6f25bbb732,49,51),(0x4eb8ab75afdf6a6,53,53),(0xc25f88d4ef097a8,53,56),(0x530aa9142b8bfd8,55,55),(0x1a23be3781538a9a,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2202 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2202

namespace W113Vega13.C00.N2203
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2203.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4b74f,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,64440,0x110102001110,[.raw 2 0x35dff57 10 0x12f0201380130012e06]⟩,⟨2,0x37620,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,90409,0x110101020110,[.raw 2 0x35ddfd7 27 0xf350a320a310a2f052e0a2d02210420041f061d040d1e17013002]⟩,⟨2,24987,0x110121000110,[.raw 2 0x35ddfd7 10 0x1380132012e06013002]⟩,⟨2,0x2e226,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380130012f06012e02]⟩,⟨2,26364,0x110012001111,[.raw 2 0x35f7f55 10 0x130012f012e06013802]⟩,⟨2,68916,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2203.length) := [(23320,0,0),(45736,0,1),(45616,0,2),(46101,0,3),(44245,0,4),(45415,0,5),(45716,0,6),(46863,0,7),(44673,0,8),(46237,0,9),(46617,0,10),(46619,0,11),(45245,0,12),(22729,1,1),(45193,1,2),(46022,1,3),(45133,1,4),(45846,1,5),(46314,1,6),(46442,1,7),(45853,1,8),(45755,1,9),(46007,1,10),(45407,1,11),(45212,1,12),(22919,2,2),(44682,2,3),(45318,2,4),(46253,2,5),(45658,2,6),(46009,2,7),(46120,2,8),(46094,2,9),(44971,2,10),(45350,2,11),(44954,2,12),(0x1b1849,2,50),(23824,3,3),(44861,3,4),(45051,3,5),(46689,3,6),(46752,3,7),(45238,3,8),(45371,3,9),(47390,3,10),(45901,3,11),(45661,3,12),(0x6d699,3,13),(59418,3,40),(0x182c4d,3,44),(0x3d196c,3,45),(0x18db40,3,50),(0x248d8,3,53),(0x13991e,3,54),(23473,4,4),(46463,4,5),(46259,4,6),(44929,4,7),(47704,4,8),(45060,4,9),(44262,4,10),(43670,4,11),(45316,4,12),(22762,5,5),(44835,5,6),(44566,5,7),(45467,5,8),(45501,5,9),(45038,5,10),(45835,5,11),(46254,5,12),(22640,6,6),(44887,6,7),(44853,6,8),(45135,6,9),(46409,6,10),(46361,6,11),(46758,6,12),(0x81663,6,50),(22921,7,7),(43543,7,8),(45887,7,9),(47114,7,10),(47587,7,11),(46488,7,12),(23036,8,8),(44866,8,9),(44690,8,10),(45294,8,11),(46901,8,12),(23042,9,9),(45822,9,10),(46458,9,11),(45593,9,12),(23770,10,10),(46548,10,11),(0x1f00b9,10,12),(0x3d665,10,44),(0x47b38,10,53),(0x6ae1f,10,55),(0x3595d,10,56),(23073,11,11),(44420,11,12),(22358,12,12),(0x5134d,12,32),(0x1faff5,12,35),(0x28a849,12,46),(0x5b6f8d,12,47),(0x3ab91e,12,48),(0x328a10,12,49),(6630,13,22),(0x43a85,13,45),(0x56cc3,13,48),(74397,13,56),(0x26147,14,54),(66453,15,29),(5304,16,45),(34575,17,29),(0x25732,17,45),(0x7ca74,17,54),(0x3484b,18,48),(0x34434,20,45),(0x36f76,21,29),(0x22b96,21,54),(0x29d6d,22,45),(0x1b0b1,22,49),(15191,22,50),(35690,22,53),(0x5eea6,22,54),(1531,22,55),(36480,23,29),(0x986b4,24,48),(0x35ad1,24,54),(42292,25,55),(94143,26,29),(0x9c5bc,26,54),(0x334d2,28,54),(58131,29,30),(0x2d35b,29,32),(7323,29,38),(0x265b6,29,43),(97260,29,44),(0x60c10,29,46),(0x206b8,29,52),(0x2130d6,32,36),(0x203ac,32,45),(0x74486,32,50),(0x33cb4,33,50),(0x1d535,33,53),(0x2511b,33,54),(0x6f30f,35,51),(0x8f78e,36,49),(60898,38,54),(55150,40,48),(5875,40,55),(59603,44,44),(0x169a6c,44,45),(0x3740bc,44,48),(0x4fdda,44,50),(0x77cfa,45,45),(0x8f485,45,47),(0x75a7c,45,55),(0x22db1d,46,51),(0xc8418,46,56),(0x3e5df,47,47),(0x20b5e,48,55),(0x61df5,49,50),(0xa4773,49,51),(0x5d364,49,53),(0xb260e,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(758,![4,19,19,8,26,-23,-34,-39,-34,-9,5,31,40]),(241,![13,-8,23,-40,-17,10,-22,4,-11,22,-20,16,-14]),(813,![30,8,-7,29,-40,-14,7,35,-33,12,40,31,-6])]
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
theorem conclusion : AffineWireTree.Solves t2203 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2203

namespace W113Vega13.C00.N2206
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2206.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2a3af,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x2a5b7,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,48921,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x3c930,0x1001010101120,[.raw 2 0x1f7775f 23 0x1330205380537052e052d052b1e240a23081d020d1913]⟩,⟨2,4769,0x110101021001,[.raw 2 0x35ddf7d 25 0x1370205350f321e31052e142d041d021b081a021904102d15]⟩,⟨2,1749,0x1001010121001,[.raw 2 0x1f7777d 30 0x130020a364b3546320a31142f412e3c2d0226162108201e1d040d019619]⟩,⟨2,11091,0x110110001120,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩,⟨2,0x19682,0x210110001110,[.raw 2 0x3dd7f57 6 0x13202013402]⟩,⟨2,4212,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,52678,0x110101012001,[.raw 2 0x35dddfd 6 0x13702013302]⟩,⟨2,58844,0x1011011020011,[.raw 2 0x1d75ff5 8 0x136020a04012b02]⟩,⟨2,0x1d130,0x1201001110001,[.raw 2 0x1f7d5fd 6 0x13402013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2206.length) := [(780,0,0),(2680,0,1),(1720,0,2),(2641,0,3),(2763,0,4),(1944,0,5),(1533,0,6),(2840,0,7),(2690,0,8),(2562,0,9),(2336,0,10),(1978,0,11),(2146,0,12),(918,1,1),(2646,1,2),(2049,1,3),(1755,1,4),(2567,1,5),(2815,1,6),(2374,1,7),(2261,1,8),(1982,1,9),(2286,1,10),(2278,1,11),(2016,1,12),(910,2,2),(2723,2,3),(2913,2,4),(1751,2,5),(1915,2,6),(2336,2,7),(2471,2,8),(2368,2,9),(2184,2,10),(2394,2,11),(2422,2,12),(1182,3,3),(2206,3,4),(2196,3,5),(2814,3,6),(1733,3,7),(1882,3,8),(2249,3,9),(2073,3,10),(2749,3,11),(2793,3,12),(25462,3,39),(0x2174f,3,40),(0x63c31,3,43),(0x424c98,3,53),(0x2a3dd1,3,56),(965,4,4),(2438,4,5),(2934,4,6),(2079,4,7),(1994,4,8),(2173,4,9),(2079,4,10),(2545,4,11),(2513,4,12),(5969,4,53),(1205,5,5),(1655,5,6),(2679,5,7),(2632,5,8),(2405,5,9),(2599,5,10),(1888,5,11),(1886,5,12),(840,6,6),(2463,6,7),(2555,6,8),(2511,6,9),(2109,6,10),(2253,6,11),(2433,6,12),(0x5c9d6,6,43),(811,7,7),(1775,7,8),(2160,7,9),(2460,7,10),(2428,7,11),(2408,7,12),(948,8,8),(2201,8,9),(2425,8,10),(2446,8,11),(2438,8,12),(1121,9,9),(2288,9,10),(2390,9,11),(2348,9,12),(0x114c3b,9,35),(0x2b907,9,40),(0x30fbbf,9,45),(0xa5eba,9,48),(0x1180ef,9,53),(1241,10,10),(2036,10,11),(1994,10,12),(1172,11,11),(2434,11,12),(0xcd40a,11,45),(0xfc865,11,55),(1232,12,12),(0x23475,13,53),(0x30613,13,56),(26219,14,35),(0x356e4,15,56),(0x105977,18,35),(0x5bafb,18,49),(12281,22,40),(35054,23,35),(65120,24,35),(1728,24,40),(0x82bff,25,56),(60412,26,56),(15262,29,40),(0x53de3,29,45),(0x1dbe4,29,52),(0x51174,29,53),(77591,32,53),(83383,33,53),(0x4f5ac,34,45),(0x30ff02,34,49),(0x75662,34,54),(0x28119,35,39),(12073,35,40),(0x122e2d,35,51),(0x14d5b7,35,53),(0x29d8e3,35,56),(0x21e203,36,47),(0x3bb85d,36,49),(0x368dbd,36,55),(3643,38,43),(27172,38,48),(16844,39,43),(45118,39,46),(12753,39,48),(8557,39,49),(657,39,51),(24204,40,45),(15203,40,48),(30437,40,49),(10958,40,51),(0x96844,43,44),(0x1710de,43,48),(0x819cc,43,51),(0x34242,43,52),(0x44be4,44,53),(0x6e058,45,45),(0x539b9,45,48),(0x154b7b,45,49),(0x6696d,45,52),(0x375dd,45,53),(0x6a926,47,51),(0x7420a,48,52),(0x6257f,48,56),(0x9483a,49,53),(0x87239,49,56),(40840,51,56),(0xdb1ef,52,55),(0x485ec,52,56),(0x50885,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(154,![27,-34,21,-21,-40,34,21,22,9,-12,9,-17,-29]),(38,![28,20,-3,-39,-10,-2,-40,-4,17,23,-1,12,-3]),(543,![25,1,17,-14,-7,4,24,-40,-31,-5,-5,22,24]),(332,![8,-12,-5,-24,-28,34,-9,32,19,-6,21,-30,-40]),(1777,![27,8,4,-40,-15,1,-13,-12,-4,15,-1,16,15]),(70353,![1,-2,2,0,-1,0,1,-2,1,-4,2,3,-2])]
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
theorem conclusion : AffineWireTree.Solves t2206 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2206

namespace W113Vega13.C00.N2208
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2208.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x6b70df3c49fa6a4,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x21e0cf8a89ab110,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c02053905380532053114300a2f0f2e052d061d040d1415]⟩,⟨2,0x7895615146c47c6,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013702]⟩,⟨2,0x86c5d970426340,0x1001010201110,[.raw 2 0x1f77f57 35 0x133024b39323802de370196354b2e192b062a042902ac2364221e1d0a1c1e1902f71b]⟩,⟨2,0x21a11edd13357d0,0x110101021001,[.raw 2 0x35ddf7d 25 0x1370205350f321e31052e142d041d021b081a021904102d15]⟩,⟨2,0x4b2e77c11f828cc,0x100100121100,[.raw 2 0x37df75f 8 0x12b020136020a04]⟩,⟨2,0x4de8c11110e6c8e,0x110101012001,[.raw 2 0x35dddfd 6 0x13702013302]⟩,⟨2,0x25ee0e6226a2862,0x110102001110,[.raw 2 0x35dff57 10 0x12f0201390136013406]⟩,⟨2,0x1b778aa010271b4,0x1001010121001,[.raw 2 0x1f7777d 30 0x130020a364b3546320a31142f412e3c2d0226162108201e1d040d019619]⟩,⟨2,0x252327432312966,0x110101020110,[.raw 2 0x35ddfd7 30 0xa364b3546320a31142f412e3c2d0226162108201e1d040d019619013002]⟩,⟨2,0x1db94220a9282e6,0x10120101100,[.raw 2 0x3ddf75f 10 0x1390201360134013206]⟩,⟨2,0x5ba643aab34fec4,0x10110201100,[.raw 2 0x3dd7f5f 8 0x139020134020104]⟩,⟨2,0x48b65e18929d478,0x110120001110,[.raw 2 0x35dff57 10 0x1320201390136013406]⟩,⟨2,0x13a301901e162e8,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x15743685477e7b2,0x111011020011,[.raw 2 0x3575ff5 25 0x53905380532053114300a2f0f2e052d061d040d1415012c02]⟩,⟨2,0xb6301cdce84dc4,0x1001021110001,[.raw 2 0x1f7d5fd 10 0x1390136013406013202]⟩,⟨2,0x500f7fa3dce800,0x1201001110001,[.raw 2 0x1f7d5fd 6 0x13402013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2208.length) := [(0x40d7fb56db89edc,3,40),(0x16cf9d223664b96,9,39),(0x268b09d0c888894e,11,51),(0x136bea10d4ff5de0,12,43),(0x4563a4c7c1c00a90,12,49),(0x182c215bdde423fe,13,51),(0xa4ef4f485ca223c,14,16),(0x31fb704a8e8d0f0,14,18),(0x145ab52c7c5c8b0,14,22),(0xb8e350cff8a6e90,14,34),(0x1063ad693db0ba2c,14,35),(0x1f0a2d78a342134c,14,36),(0xc9cc067058a9528,14,47),(0x1322729a8afa02a4,14,55),(0xa04ff6cba9364a0,16,47),(0x10f247afdd7a536e,16,55),(0x14da3208c98923d8,18,35),(0xca00987c16c4806,18,43),(0xe96dc5ab47bdbea,18,47),(0x17bf76a89152701a,18,49),(0x3d556a1fe1faaac,18,53),(0x5bf9728de68f08,22,39),(0xb2b921fdcfdb384,22,53),(0x194abc95ef225e34,24,34),(0x417ee13cdd4d830,24,45),(0xaf905b4eaee1116,28,53),(0xca442a3bf18332,29,39),(0xad52402d82bac9e,29,50),(0xead0de4cc4681e0,29,56),(0x999e441fd8c3e,29,57),(0x3c52d77caf95f924,31,35),(0x11825a31839f46f4,31,47),(0x72986d753560e3c,31,52),(0xf2f8d682789aae8,31,53),(0x979f6c8173513f4,31,55),(0x106fdfe0bd72c1dc,34,43),(0x1040e646aa191f54,34,49),(0xc617e8aee60b69c,35,53),(0x73ad9bc406ef72c,35,54),(0xb37b92f6dd2ba20,36,43),(0x2777cd8b5626b3f0,36,46),(0x3cc126c13524262c,36,49),(0x836802f3c76dca3c,36,55),(0x20f7243241726d2,39,45),(0x79c158e7cfeca2,39,47),(0x25c2b7623d4620,39,49),(0x6597de29efabe5,39,51),(0x1ba872b4bf55808,39,57),(0x1a1ae95568b9c0c,40,48),(0x2d322de576218f1,40,55),(0x12c373eadc31247,40,57),(0x36bbcecc1634bb62,43,44),(0x196d5dd2a81f84c5,43,50),(0x206839a8e9f16a4a,43,51),(0x12fda51bd474a47d,43,53),(0x61544c0e4243a5b,44,44),(0x4069dfa73c7479e,44,45),(0x1fb896517eee8ccd,44,50),(0x10f01a08c4dae264,45,45),(0x433a115f97504c97,45,48),(0xd54f4b737615e5,45,50),(0x17d911fb436ba4e,45,51),(0x25cfb7bd9a2aa27e,45,53),(0x866ec1337dcb9e6,45,56),(0x3fe2bc9235eb28e,46,52),(0x400bc16a06d0502f,47,53),(0x238b768085d024a8,47,55),(0xf1677e15d1b56d,48,48),(0x3845da4f4d75e05,48,53),(0xff3ba6ba3a4f9bc,50,50),(0x561641617b26d7c2,50,51),(0x6fdbb0df3a2b49c,53,55),(0x11584433e5561f7d,53,57),(0x2841dd179b650258,55,55),(0x2809cd09f887bc83,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2208 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2208

namespace W113Vega13.C00.N2211
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2211
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2211.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x676fd65,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x6bd672a,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0xaaa4ca4,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013702]⟩,⟨2,0x4034fec,0x110101012001,[.raw 2 0x35dddfd 6 0x13702013302]⟩,⟨2,0x455c931,0x110101021001,[.raw 2 0x35ddf7d 25 0x1370205350f321e31052e142d041d021b081a021904102d15]⟩,⟨2,0x1329943,0x1001010121001,[.raw 2 0x1f7777d 30 0x130020a364b3546320a31142f412e3c2d0226162108201e1d040d019619]⟩,⟨2,0x12207f2,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x20900ad,0x100100121100,[.raw 2 0x37df75f 8 0x12b020136020a04]⟩,⟨2,0x703f3b,0x2101001010011,[.raw 2 0x377ddf5 6 0x13902013b02]⟩,⟨2,0x27abe73,0x110101020110,[.raw 2 0x35ddfd7 30 0xa364b3546320a31142f412e3c2d0226162108201e1d040d019619013002]⟩,⟨2,0x2933a25,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x6c474a,0x110101001120,[.raw 2 0x35ddf5f 8 0x12f020136022204]⟩,⟨2,0x6dec4d2,0x2010110101100,[.raw 2 0x3dd775f 6 0x13b02013902]⟩,⟨2,0x1331174,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x2867478,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x965421,0x110110001120,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩,⟨2,0x5ec3fd2,0x1201001110001,[.raw 2 0x1f7d5fd 6 0x13402013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2211.length) := [(79662,0,0),(0x26eac,0,1),(0x26eb3,0,2),(0x26f38,0,3),(0x26e43,0,4),(0x26ef1,0,5),(0x26dca,0,6),(0x26f30,0,7),(0x26d79,0,8),(0x26f69,0,9),(0x26e11,0,10),(0x26e23,0,11),(0x26fe8,0,12),(79589,1,1),(0x26e0d,1,2),(0x26e48,1,3),(0x26f27,1,4),(0x26dea,1,5),(0x26fcc,1,6),(0x26d9c,1,7),(0x27024,1,8),(0x26d29,1,9),(0x26f39,1,10),(0x26f75,1,11),(0x26d38,1,12),(79638,2,2),(0x26e4f,2,3),(0x26f36,2,4),(0x26ddf,2,5),(0x26f80,2,6),(0x26da3,2,7),(0x26faa,2,8),(0x26d70,2,9),(0x26efe,2,10),(0x26f48,2,11),(0x26d93,2,12),(79126,3,3),(0x26c67,3,4),(0x2706b,3,5),(0x26e95,3,6),(0x27188,3,7),(0x26fa6,3,8),(0x26e2f,3,9),(0x26e3d,3,10),(0x26e15,3,11),(0x26b7e,3,12),(0x4604560,3,40),(0x6f38d60d,3,50),(0x7361f007,3,53),(79426,4,4),(0x27048,4,5),(0x26d60,4,6),(0x2712d,4,7),(0x26db9,4,8),(0x26fa8,4,9),(0x26d9c,4,10),(0x26d7c,4,11),(0x26e35,4,12),(79522,5,5),(0x26f46,5,6),(0x26c8a,5,7),(0x26f0d,5,8),(0x26dbe,5,9),(0x26f3b,5,10),(0x26f52,5,11),(0x26ef7,5,12),(79533,6,6),(0x26faf,6,7),(0x26cfa,6,8),(0x27016,6,9),(0x26de5,6,10),(0x26d97,6,11),(0x26fcb,6,12),(79278,7,7),(0x26f4b,7,8),(0x26d33,7,9),(0x26f95,7,10),(0x26f9d,7,11),(0x26f4a,7,12),(79373,8,8),(0x270e1,8,9),(0x26db1,8,10),(0x26d6c,8,11),(0x27118,8,12),(79411,9,9),(0x26fb8,9,10),(0x26fc0,9,11),(0x26c81,9,12),(0x4a22918,9,39),(0x1643d91,9,40),(0x4d494d4a,9,53),(79644,10,10),(0x26e08,10,11),(0x26f2f,10,12),(0x2606817f,10,53),(79584,11,11),(0x26f3b,11,12),(79219,12,12),(0xbb03df98,12,35),(0x211a485b,12,46),(0x332730c,14,22),(0x19b52042,14,35),(0x16ed6f52,14,36),(0x3dae29a,14,59),(0x23e16a77,18,35),(0xcd8f51b,18,45),(0x1d4a3ec9,18,49),(0xc9e2b6,22,40),(0x4b1fb16,22,53),(0x2e1ab9ff,24,34),(0xe911ed,24,35),(0x135f4c76,24,45),(0x5cb18e,28,53),(0xc9d6b1,29,39),(0xa917202,29,51),(0x5de5773,29,53),(0x7dd04ed,29,56),(0x10d5e40e,32,53),(0x11f83cb5,34,49),(0x5c57f9,34,54),(0x2247c259,34,58),(0x4ec8eab1,35,47),(0xac8ff0d,35,51),(0xc762aeb,35,57),(0x20d1d134,36,43),(0x1e6e775e,36,46),(0x7b33f84f,36,47),(0xc0f2cb81,36,49),(0xb4e7ca10,36,55),(0x12b81d,39,47),(0x358a524,39,55),(0x5c8566,39,58),(0x23cddf,40,48),(0xda89c2,40,49),(0x1b36665,40,55),(0x103d99d,40,58),(0x26129120,43,48),(0x8a17d0a,43,53),(0x8b6f8f2,43,55),(0x10b1df3a,43,57),(0x71895923,44,50),(0x19d28a1c,44,53),(0x51149843,45,51),(0x1dcc9f1e,45,53),(0x3ee8b108,46,47),(0x1452abbb,46,50),(0x56acec5,46,57),(0x11aeedf4,47,50),(0x15ad1109,47,56),(0x28c2fc92,48,49),(0x4404e614,48,55),(0x20387092,48,57),(0x2ca89776,49,51),(0x83896c,49,59),(0x6af37441,50,51),(0x175dc45,50,58),(0x1996d8a8,51,57),(0x3b83514,53,57),(0x175660b,54,57),(0x83ca644,56,56),(0x3006113d,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2d7478d,![4,-1,3,-1,-2,1,-1,0,-2,-3,-1,4,2]),(0xb6c75,![7,-6,-3,-40,-17,13,6,21,19,-12,1,1,-35]),(0x817b0,![0,2,0,0,2,-2,-3,0,1,1,-4,3,-2]),(0x1d8bcd,![14,-21,-16,16,31,-26,27,-40,33,-38,20,23,-21])]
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
theorem conclusion : AffineWireTree.Solves t2211 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2211

namespace W113Vega13.C00.N2212
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2212.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x32228e05f4e4d764c,0x110101021001,[.raw 2 0x35ddf7d 25 0x1370205350f321e31052e142d041d021b081a021904102d15]⟩,⟨2,0x24e2390775f1b8b24,0x110101012001,[.raw 2 0x35dddfd 6 0x13702013302]⟩,⟨2,0x17c7268a57f20cf38,0x1010110101120,[.raw 2 0x1dd775f 23 0x53a0532052d052c1424041602140210020d1413013b02]⟩,⟨2,0x33b7ce7930847fb42,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013702]⟩,⟨2,0x1cf0e2cb14b9785ee,0x1001010101120,[.raw 2 0x1f7775f 27 0x13302053b0f37053505320a2e0a2d1e240a22061d0216020d1e17]⟩,⟨2,0x1c4f12f094ce76a94,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x4310c887937a8c2ce,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c020a3b053a05320531052e021c021b0216040e1413]⟩,⟨2,0xda1685f13a550c56,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c02193b143a14320f311e300f2e0a230220041e101d0216100d4119]⟩,⟨2,0xcae9a7f75dc20338,0x1101001020011,[.raw 2 0x177dff5 16 0x13902013b013a013501320130020a0c]⟩,⟨2,0x247dfda299cd69cc2,0x110101020110,[.raw 2 0x35ddfd7 30 0xa364b3546320a31142f412e3c2d0226162108201e1d040d019619013002]⟩,⟨2,0x614222ad94aadd2e,0x100100121100,[.raw 2 0x37df75f 8 0x12b020136020a04]⟩,⟨2,0x792cdd362b0a5c46,0x111011020011,[.raw 2 0x3575ff5 29 0x193b143a14320f311e300f2e0a230220041e101d0216100d4119012c02]⟩,⟨2,0x7735cc4934338cc6,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x35a9792fa079f6f62,0x1201001110001,[.raw 2 0x1f7d5fd 6 0x13402013202]⟩,⟨2,0x142ab6c6212ee2648,0x110110001120,[.raw 2 0x35d7f5f 23 0x132020a3b053705350a2d0a2402190416021502121413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2212.length) := [(0x25ccac77c7a848770,3,40),(0x12dbaf2deaf7bb4c68,12,14),(0x171812eb036f0d990,14,18),(0x51fa8eb844e8f92c,14,22),(0xbc455d960adf94694,14,34),(0x1d2b8d73bcdd3f2a30,14,35),(0xbe6aefc006ee03952,16,55),(0xd929419b55ecf04c,17,53),(0x1a931dd9a0d63efeec,18,35),(0xc0c7b9617e5047bb8,18,49),(0x3323bacc3f233bd0,20,39),(0xa2d52063fa89661cc,20,59),(0x6f155ef3c7fc86f2,22,39),(0x292151d9b57cf97e,22,40),(0x2810c00da6d8eb35e,22,53),(0x2374b30d44ae1bf6c,23,53),(0x2e6a70003ec9b070,24,29),(0x3b6433464c39de94,24,40),(0x1cb1d47e17aa1ae0e,24,45),(0x397674e6f5cacee7a,24,59),(0x77f980e8b71d92950,26,53),(0x5fe9b3d330e965fa,28,40),(0x117c17f521f35fdca0,28,53),(0xe38161361c12402c,29,39),(0x5b20f566d240548ea,29,58),(0x564db66701c2e0576,29,59),(0x1cd24127edef1db84,31,35),(0x25f1e1542b5aa22,32,39),(0x3900872680157fc,32,40),(0x2325eca006f506d2a,35,43),(0x2879b16acef72d31f4,35,44),(0x63160b19a9e8712b6,35,50),(0x33e5875aea692ad858,35,51),(0x338a88ef83f2c0f6,36,38),(0x1ce553315d054fcff2,36,46),(0x334d6ce34388b248d6,36,47),(0x87b757edc33dbce32a,36,49),(0x27e67d112ee7193ce8,36,50),(0x332f21ca74d181c588,36,55),(0x3ac430704fd0dfbf,38,51),(0x24394f90f7d91135,38,53),(0x81676d3818876dfa,39,44),(0x14e00208fc27f7828,39,45),(0x14bbcefc52587dc08,39,50),(0xb4366cb44839f496,39,58),(0x522fcb6d723469a8,40,43),(0xc3431739ce6dfe2c,40,48),(0x80cdd506fbb48248,40,51),(0xd68eeafcfab7f596,40,58),(0x718510869d0935a5,40,59),(0x44f9730b8374da5b6,43,50),(0x1eb713b38fd02ee5cb,44,44),(0x3924fbaccdc587c69f,44,50),(0xcad2f6cc90feb84b1,44,51),(0x708b1066058f1fcc3,44,57),(0x61a5d1d76e1d6cb83,44,59),(0x2c808f405a613f1f46,45,48),(0x3cc57a3a5a3b6a5b7,45,51),(0x1e5f9f8d43bb72c190,45,53),(0x161f07f24b2cb885ac,45,59),(0x7bee6c93d73e5e102,46,46),(0x12304a87ab9035932d,46,47),(0x2404558f750b59681,46,55),(0xc5afbfb6654e4a9fd,48,48),(0x1c22e88eaf584e6354,48,50),(0x3b2aadda7aa4b1c08,48,51),(0x19b7fcf29f39bb4d8a,49,51),(0x3538b469fed2965a8e,50,51),(0x6a39258872816c468,50,58),(0x1f8d86f3d2b031d8dc,50,59),(0xb3b17d02686a450b2,54,59),(0x1b09e28c03cac4695c,55,55),(0xae693d943d65dd43c,55,57),(0x59d60cea3aba47fa1,56,56),(0x8762592fed9e2130,56,58),(0x120753725c76a8775b,57,57),(0x253fb27cef0c91eb2,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2212 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2212

namespace W113Vega13.C00.N2213
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2213.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xaf4fc8f831d30c531584,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0xc51e771dc1231832b93a,0x110101001120,[.raw 2 0x35ddf5f 32 0x12f02323a3c355a320a315a300a2e01296422141d041b021a4c19141601f51b]⟩,⟨2,0xa8d29b46f569d1ac39ae,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x74bb9ec4124d2c8a5dee,0x1001010110021,[.raw 2 0x1f775fd 32 0x323a3c355a320a315a300a2e01296422141d041b021a4c19141601f51b012f02]⟩,⟨2,0x115d55e204056d1a334a,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0xf53368a56b98e865c290,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013702]⟩,⟨2,0xb39ae6a538cbc8638df8,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0xdc55f73a49629b7e4bc6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xae94839521ce56dbe442,0x110101021001,[.raw 2 0x35ddf7d 25 0x1370205350f321e31052e142d041d021b081a021904102d15]⟩,⟨2,0xac02ce1a54125a9c89d6,0x110101010021,[.raw 2 0x35dddfd 29 0x53a19370a350a320f2e0a2d1e240a230c1d0419021602102d19013302]⟩,⟨2,0x14909199635e56f864c4,0x1001010120110,[.raw 2 0x1f777d7 25 0x5350f321e31052e142d041d021b081a021904102d15013702]⟩,⟨2,0xe7e9bf3731628f6e4ec,0x110101020110,[.raw 2 0x35ddfd7 30 0xa364b3546320a31142f412e3c2d0226162108201e1d040d019619013002]⟩,⟨2,0xe7944d2f2c97778136be,0x100100121100,[.raw 2 0x37df75f 8 0x12b020136020a04]⟩,⟨2,0xb1d2ba39bc870583c1a8,0x1201001110001,[.raw 2 0x1f7d5fd 6 0x13402013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2213.length) := [(0x5ad3401f826b1eb175f8,9,39),(0x13f48de905b878fdaffce,9,40),(0x38e14129ed1233d1e3858,10,18),(0x1b13d8d983dccc4129e10,13,47),(0x7ead21ba4ed80f4fcec6,13,53),(0x2cd3c389f953efaea8c30,14,35),(0x453d91aa5a11a2b439b44,14,36),(0x25b957527d45dc59b04,14,39),(0x22d6239f7547746dbcbc,14,40),(0x322565bbf25883c1211e8,14,58),(0x87ff5361be52ebf579ac,15,48),(0x3e4e41904c252550d6d4,15,55),(0x1315542ea198932e0d8da,16,47),(0x365041b1ddc6ddb8a8ffc,16,55),(0x560d79bc2582f297756d6,18,49),(0x1f231a0eaed64feb80b8,18,50),(0x204eb71717e3a5930c7da,18,55),(0x7da8956b91e28cc62406,20,56),(0x170c1520b77a332780f4,21,29),(0x1b5cc938323f9f24b304,21,40),(0xcb5a069cfd06320ee080,22,22),(0x2ad11fd951e2c0a3761f0,22,35),(0x1161b808841a952644e,22,39),(0x2b0e4d6258339db41cf0e,22,49),(0xedee0f1ecb6f0921fb62,22,58),(0xa0e3bd7bf9a56ffba78,23,29),(0x265c3fd8172ca57b0ce50,23,35),(0x936683126e72a403c02c,23,49),(0x1a270bb24f2831e1c43ae,23,50),(0x1aecd532634dda870da80,24,35),(0x1c064350d8985c3db64ac,24,56),(0x8bf3fab6689cf16ea2d0,25,45),(0x13abef32d6045bcd820fc,25,53),(0x2b4e6a174326498df95c,25,58),(0x21e45d39abcf0b174d870,26,53),(0x3b57cb1e1b4d1cbde9d72,26,58),(0x4de318baedf7a15b6d74,27,56),(0x18102b1cadafeb0de239a,28,53),(0x103d77fa72a05a028618,29,39),(0x1544c0127f57a67b968,29,42),(0x13b6e180bff728c3ea4f0,29,45),(0x4295d671cbd7a7a1b452,29,53),(0x175b56f81b8deb7246a78,29,56),(0x166a128251073b59b9fd0,31,46),(0x2ffad03e8774d30bb46c2,32,44),(0xbbae016bd09d3321652e,32,53),(0x22b59d7b72458927d84c4,32,58),(0x124004bc3a08a97020548,33,53),(0x9de6427cc8b505858272,34,38),(0x5f4c19ef19d06b1fe4808,34,49),(0x2b456e25def8bea72a75a,34,54),(0x3e3fe0ee54a6102519dc,35,39),(0x4a8abd8b680745aa19a,35,40),(0xdbdc3a4e0e588ebeca36,36,38),(0x3d8d0b8ee77bcba4b30,38,48),(0x38b3911cfc2664361f52,38,51),(0x141ea2baade2e52121d0,38,53),(0x51a78f2ebd1ded09d506,39,46),(0xf0a37386515f1cb4081,39,47),(0x20ec2fce249317a93385,39,49),(0x6903086325d2968406d2,39,51),(0x6d2c3dbda53f34d63028,40,45),(0x1a80543df1b7b21c25ef,40,48),(0xb7a27b10c289c79e2ce5,40,55),(0x661dbe13c2f5147f487,41,45),(0x1f74276b423415e835c6,42,45),(0x2e2e1a92eeef2e7c80f1,42,46),(0x169dee2a0593d583b2b6,42,49),(0x4a903cb2d32cdddfe23e2,44,50),(0x29ecc5afe39a5bd995bca,44,58),(0x47ea75b7d78651cce553e,45,45),(0x5c9a7f3a83c2fe6834cf7,47,47),(0x2441298e99e23e17b7527,48,58),(0x36eab318ea2d1f6bddce,50,51),(0x2bd994c9b39f94629c6c3,51,58),(0x965f9b68d1f3c361f7c3,54,56),(0x3412ee0d6bc799c1d5e5a,55,55),(0x3079f094b41514a4d19d2,57,58)]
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
theorem conclusion : AffineWireTree.Solves t2213 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2213

namespace W113Vega13.C00.N2217
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2217.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x13c1da7e6476c2cbebe,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xa8781ccf7bff58f13c,0x1000010101120,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0xa7b681d21cf6b2c404,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13902012e02]⟩,⟨2,0x2d2013a6c8ac4c44e8,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x34ca421ec6bebcd97a,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x254f0b1512e90a05f6,0x110101001120,[.raw 2 0x35ddf5f 28 0x12f021e3a1e381e371e351e325a3001293c22241d0a1a241901af17]⟩,⟨2,0x702b287a1698b9a702,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0xe774d1f330832b5248,0x1000010201110,[.raw 2 0x1ff7f57 22 0x13a0223353231232e022a022906210e1d441c01aa11]⟩,⟨2,0x20601f8f391684912,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013902]⟩,⟨2,0x5ff9f679fe1c874bde,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x388b99d1e3ac5e9c54,0x1001010121001,[.raw 2 0x1f7777d 30 0x130020a364b3546320a31142f412e3c2d0226162108201e1d040d019619]⟩,⟨2,0x7784aae43a358bc9a,0x110101020110,[.raw 2 0x35ddfd7 30 0xa364b3546320a31142f412e3c2d0226162108201e1d040d019619013002]⟩,⟨2,0x186c0d09e30b991482,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x54a0aa34dafe9e4910,0x111101010021,[.raw 2 0x355ddfd 22 0x12a01290128012701261421461d141a01af11013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2217.length) := [(0x49bf4d32d2cc978330,10,18),(0x4274b0ecd9eab07c00,10,40),(0x3dc65d224574b3ffc8,12,32),(0x80eeea0d2ae994613b8,12,35),(0xd6f85d5d71b1fbc644,13,29),(0x4563d86873ad1e6abd4,13,44),(0x5a87f6429e5eaa7a86,13,47),(0x905c229bdede16e15e,13,48),(0x5bd92ec7a39dad8114,13,54),(0x13244de140a03d7114,14,22),(0x29ac4b77fdfff4acb44,14,35),(0xbcdd20806c587ef7ac,15,58),(0x1aa7c79de08770c3dca,18,49),(0x4990876d32d7ab3244,20,32),(0x5d07895af8f500731e,20,49),(0xb12fd62c65e74c73e6,20,58),(0xc7ddd9029bb2d3854,22,22),(0xda5e2955bf6e0ec92,22,38),(0x31cb4a46019662ae1a,22,46),(0x18fb2b8719af519a6d8,22,49),(0xb77e290b1069e8dfc6,22,58),(0x8a7912ffdf6de58d38,23,32),(0x1a0df30648797c7c72c,24,34),(0xfa784bdc3996685040,24,53),(0x954463725e530c45a2,26,53),(0x1e373e965e8e47af0e,28,40),(0x100100981d1b6e42b6,29,38),(0x141668df115cb030b8e,29,49),(0x3753a0bc02719a00e38,29,53),(0x11951d11b24abee4a8,29,56),(0xc81d12c149d31502,30,40),(0xa82a71e3e1f8956408,31,31),(0x24cf78fe8d39da35a54,31,50),(0x17158c4884df1eb6dcc,32,36),(0xe79f4d5b6af64b728,32,40),(0x2a2a34b24a0a762ff48,32,44),(0x33017bc4a071f51ba0e,32,47),(0x2c478ca8bf3ec14d130,32,53),(0x16d3895f62a46ab3134,32,57),(0x1ac6f6a31f6be5d3b58,32,58),(0x8a08b0ad8f31abef62,33,47),(0x56f0edf12428b81cd0,33,53),(0x4680460fdcfb5b9c0e,33,58),(0xb01405643a75be7214,36,46),(0x1ad33c9d408befef8,38,40),(0x2181c4590cde525886,38,57),(0x19dc454a24bea99378,38,58),(0x1296a9301779a3500d,40,45),(0x6f0b4a7931f22c332f,40,46),(0x2759ff455ac551da52,40,48),(0x220c8f3da797203c,40,49),(0x1e78d396c16133f71,40,50),(0x2528b1a9471546a479,40,51),(0x25fb26163db94b45ac,40,54),(0x1b3f5b417f8bdc12f0,42,49),(0x148c9eecde7f4c74d98,43,53),(0x3531a71320a816bff4,44,44),(0xd9114ca3a135d03a16a,44,48),(0xddd308ea511babfd36,44,56),(0x1c64019e606191c9db,44,58),(0x7db88581ebd43eec67b,45,47),(0x2f14c2f741ad29dfe3d,45,54),(0x3c8ef20a108bd08a9d3,45,56),(0x25921feb1c532038b74,45,57),(0x4be0e2287fc7fe68a01,45,58),(0x4f2b0695f32b40a689,47,47),(0x14875a60390f072715f,47,52),(0xd1e4572cd2329fa74ed,47,56),(0x1b3dbd3a7bf96b5c13f,47,57),(0xa0d49870522896d848e,48,56),(0x5c801e3e4e6dd571465,48,57),(0x1d0ff5fec610de95fbb,49,55),(0x42e2fddab6f3e68fec8,50,53),(0x23ce90f3cbfd63e0396,52,56),(0xc5110a74087f496678,54,56),(0x3e7b9829838edd4d993,56,56),(0xe1c77ba82ade2c3ef,57,57),(0x3130183931b9b8013c3,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2217 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2217

namespace W113Vega13.C00.N2219
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2219.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4560488,0x110201001110,[.raw 2 0x35fdf57 12 0x12f02013a01370130022408]⟩,⟨2,0x91c4459,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x451162,0x110101001120,[.raw 2 0x35ddf5f 21 0x12f02053b053805330a30052c0a22041d06191411]⟩,⟨2,0x2a5d19b,0x1000100121100,[.raw 2 0x1fdf75f 14 0x12c02013a01320130012e012d0a]⟩,⟨2,0x8aafb6d,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02013a0133012e06]⟩,⟨2,0xef6ab2d,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13702013a02240223020308]⟩,⟨2,0x2f444da,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13902012e02]⟩,⟨2,0x3ad6a2d,0x1001010110021,[.raw 2 0x1f775fd 21 0x53b053805330a30052c0a22041d06191411012f02]⟩,⟨2,0x2cd0f6e,0x1002010100110,[.raw 2 0x1ff77d7 8 0x13702013a020304]⟩,⟨2,0x1a22736,0x110101011201,[.raw 2 0x35ddd7d 12 0x13a012e012c020308013702]⟩,⟨2,0x430980d,0x100100121100,[.raw 2 0x37df75f 8 0x12b020136020a04]⟩,⟨2,0x2f8539f,0x112101010001,[.raw 2 0x35dddfd 6 0x13a02013302]⟩,⟨2,0x1622631,0x1201001110001,[.raw 2 0x1f7d5fd 6 0x13402013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2219.length) := [(0x19e84,0,0),(0x33f32,0,1),(0x33d0c,0,2),(0x33e06,0,3),(0x34051,0,4),(0x33cbc,0,5),(0x33ed8,0,6),(0x33ae3,0,7),(0x33d73,0,8),(0x33d3a,0,9),(0x33e28,0,10),(0x33f2b,0,11),(0x3440a,0,12),(0x776758b,0,40),(0x19fe5,1,1),(0x33d9c,1,2),(0x33b56,1,3),(0x33b8d,1,4),(0x33ce8,1,5),(0x33f80,1,6),(0x34217,1,7),(0x33eed,1,8),(0x33e3a,1,9),(0x33dc0,1,10),(0x33c3f,1,11),(0x337d2,1,12),(0x1a091,2,2),(0x33fef,2,3),(0x33f6b,2,4),(0x33e68,2,5),(0x33b46,2,6),(0x33a1b,2,7),(0x33d6d,2,8),(0x33c2e,2,9),(0x33dec,2,10),(0x33ef3,2,11),(0x34232,2,12),(0x19fe3,3,3),(0x33f7a,3,4),(0x33f5a,3,5),(0x33b6f,3,6),(0x33bc3,3,7),(0x33ef5,3,8),(0x33c40,3,9),(0x33db7,3,10),(0x33e9e,3,11),(0x33ffc,3,12),(0x7a10419,3,32),(0xd2a6e7,3,38),(0x241927e,3,40),(0x6cedbf75,3,53),(0x72a34575,3,56),(0x39fc80b8,3,57),(0x1a00e,4,4),(0x33de8,4,5),(0x33bc7,4,6),(0x33c4e,4,7),(0x33fe7,4,8),(0x33a71,4,9),(0x33d15,4,10),(0x33e66,4,11),(0x33fbd,4,12),(0x19fd9,5,5),(0x33d2a,5,6),(0x33d31,5,7),(0x33d0d,5,8),(0x33f52,5,9),(0x33eba,5,10),(0x33e89,5,11),(0x33f02,5,12),(0x1a08a,6,6),(0x34273,6,7),(0x33e53,6,8),(0x33ffc,6,9),(0x33e3e,6,10),(0x33cb7,6,11),(0x338d6,6,12),(0x470e353,6,40),(0x19fb5,7,7),(0x33b04,7,8),(0x3439d,7,9),(0x33f4b,7,10),(0x33e4c,7,11),(0x33e09,7,12),(0x19e57,8,8),(0x33e17,8,9),(0x33dfb,8,10),(0x33f7c,8,11),(0x34335,8,12),(0x1a0ee,9,9),(0x33eb8,9,10),(0x33c4b,9,11),(0x3369c,9,12),(0x19f0a,10,10),(0x33d69,10,11),(0x33be4,10,12),(0x23d1ae0,10,40),(0x16208c21,10,51),(0x29005786,10,55),(0x19ecd,11,11),(0x33d13,11,12),(0x19d4f,12,12),(0x181395d2,12,59),(0x4b3befb,13,48),(0x4f178623,14,35),(0xbd43edd,14,45),(0x4636a1f,14,56),(0x9b523a5,14,59),(0x412cd,17,40),(0x3355061,18,59),(0x15aefa13,19,47),(0x5014d21,22,43),(0x69c442,22,46),(0x5a6fc44,22,49),(0x717d479,22,56),(0x2c33cd7,22,59),(0x12c6008,23,56),(0x2bdcdd1,24,56),(0x15877e0,28,40),(0x6d7c673,29,47),(0x1184100c,29,53),(0x1fe4a70,29,56),(0x1990c575,31,56),(0x726f797,32,48),(0x37f4be,33,40),(0x4689f8a,33,47),(0x4ca36ba8,34,49),(0x2e7c8dd,35,40),(0x9037b6d8,35,44),(0x8295e82c,35,53),(0x10af0185,35,54),(0x14e6961e,35,58),(0x6ec0bfd,36,38),(0xc9331261,36,47),(0x13e5611ab,36,49),(0x3952b544,36,58),(0x8fe3c,40,40),(0x2f18f,40,45),(0x322cc15,40,58),(0x122f7a16,43,47),(0x5d1dc2d,43,53),(0x11fa364d,44,44),(0x21b45716,44,48),(0x216e5747,44,56),(0x1397019b,44,58),(0x20ec7ba6,45,54),(0x48dc707,45,58),(0x1de9d4c0,46,57),(0x24b0c1ef,47,50),(0xc204e21,48,48),(0x1512029e,48,49),(0xa5c9aed,48,56),(0x39b140f3,48,57),(0x50de47eb,49,57),(0xb3f03ef,52,53),(0x243b943e,52,59),(0xbb5c276,53,58),(0x2abab171,54,56),(0x1b20450d,54,57),(0x3d367bb,55,59),(0xb731afa,56,56),(0x1e96d8ae,56,58),(0x1ec5d104,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xb2642,![38,-24,15,0,1,-1,-17,14,27,-32,-13,-9,-40]),(0x7897a,![38,-3,-7,-15,23,-29,3,-2,31,-40,-19,-1,-1]),(0x9438c,![16,-16,5,-23,3,0,-3,15,34,-40,-3,-18,-19]),(0x906cd,![4,-28,31,35,21,11,-40,-35,7,-24,-9,12,31]),(0x724a0,![7,12,-16,-35,28,-21,20,-40,9,-4,-12,12,21]),(0xd2323,![22,-19,16,-1,12,1,-14,-11,18,-40,-3,-4,8])]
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
theorem conclusion : AffineWireTree.Solves t2219 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2219

namespace W113Vega13.C00.N2220
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2220
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2220.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x25f5b,0x1000100121100,[.raw 2 0x1fdf75f 14 0x12c02013a01320130012e012d0a]⟩,⟨2,0x1f977,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02013a0133012e06]⟩,⟨2,18565,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13902012e02]⟩,⟨2,0x35941,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13702013a02240223020308]⟩,⟨2,76434,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,48139,0x110101001210,[.raw 2 0x35ddf77 29 0x12f020a3b0a3a0538053714350f3119300f2e052b061b021a02162819]⟩,⟨2,34083,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,74293,0x1001010110021,[.raw 2 0x1f775fd 21 0x5380535053305320a300a22041d06191411012f02]⟩,⟨2,46169,0x110101011201,[.raw 2 0x35ddd7d 12 0x13a012e012c020308013702]⟩,⟨2,71301,0x112101011001,[.raw 2 0x35ddd7d 8 0x13a020304013702]⟩,⟨2,33369,0x100100121100,[.raw 2 0x37df75f 8 0x12b020136020a04]⟩,⟨2,7877,0x1002010100110,[.raw 2 0x1ff77d7 8 0x13702013a020304]⟩,⟨2,19406,0x110210001110,[.raw 2 0x35f7f57 12 0x13202013b013a0137022408]⟩,⟨2,66025,0x1001201110001,[.raw 2 0x1f7d5fd 12 0x13b013a0137022408013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2220.length) := [(4294,0,0),(7794,0,1),(9478,0,2),(8800,0,3),(8277,0,4),(9461,0,5),(8476,0,6),(8598,0,7),(8588,0,8),(8620,0,9),(8995,0,10),(8539,0,11),(8531,0,12),(4289,1,1),(8846,1,2),(8444,1,3),(7975,1,4),(9349,1,5),(8992,1,6),(8994,1,7),(8388,1,8),(9318,1,9),(9241,1,10),(8533,1,11),(8761,1,12),(4200,2,2),(8798,2,3),(9369,2,4),(8099,2,5),(8526,2,6),(8402,2,7),(9122,2,8),(8224,2,9),(8369,2,10),(8895,2,11),(8659,2,12),(3780,3,3),(7995,3,4),(8737,3,5),(9838,3,6),(9846,3,7),(8758,3,8),(7728,3,9),(9553,3,10),(7747,3,11),(9127,3,12),(0xef58b,3,53),(3870,4,4),(9456,4,5),(9305,4,6),(9353,4,7),(8509,4,8),(8283,4,9),(9548,4,10),(7938,4,11),(8838,4,12),(3902,5,5),(8769,5,6),(8675,5,7),(9055,5,8),(8243,5,9),(8264,5,10),(8830,5,11),(8812,5,12),(3875,6,6),(7784,6,7),(8558,6,8),(9828,6,9),(7929,6,10),(9607,6,11),(8407,6,12),(3881,7,7),(8664,7,8),(9764,7,9),(7915,7,10),(9665,7,11),(8423,7,12),(4307,8,8),(8712,8,9),(8791,8,10),(8635,8,11),(8611,8,12),(4118,9,9),(9205,9,10),(8057,9,11),(9171,9,12),(3922,10,10),(9444,10,11),(8500,10,12),(0x19b34,10,40),(30115,10,57),(0x7d247,10,59),(3948,11,11),(9046,11,12),(4299,12,12),(0x3e2404,12,35),(52120,13,55),(0x4f7d3,13,57),(0x48a02,13,59),(0x949e6,14,35),(0x2e9b3,14,56),(0x50a89,18,47),(2531,18,56),(0x3db0e,22,49),(0x2382e,24,35),(15661,28,40),(92623,28,53),(12206,29,40),(82651,29,45),(13834,29,53),(0x2de85,29,56),(54544,29,59),(40549,31,40),(14582,31,56),(13180,32,36),(3710,32,40),(0x36fa1,32,57),(0x59afc,32,59),(65873,33,47),(0x99a11,34,49),(0x1362a7,34,50),(0x6688e,34,54),(25349,35,40),(0x1be224,35,50),(0x16d21e,35,53),(0x200e8,35,55),(26494,36,38),(0xe6b0a,36,43),(0x1b409,36,46),(0x266478,36,47),(0x63083c,36,49),(0xfe9cc,36,50),(0x39de2,36,53),(0x286447,36,58),(18006,40,46),(5123,40,48),(3912,40,59),(57166,43,47),(69842,43,50),(0x63f1b,43,53),(0x171042,44,47),(0x10925b,44,48),(0xfbeba,44,56),(0x1f742,44,59),(0x77244,45,55),(64047,46,57),(0x24afb,47,47),(0x1b0000,47,50),(0x69eb6,47,54),(0x106e78,47,56),(0xd6b17,48,48),(0xb33fa,48,56),(0x170e22,48,57),(0x11e62c,49,57),(0x523a4,50,57),(39783,53,58),(0xc3b97,53,59),(0x6a7dd,54,56),(0x78963,56,56),(63960,56,58),(0x924db,56,59),(0xdec83,57,58),(0x8f1c4,57,59),(0x8c60b,58,59),(0x2b264,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1072,![35,-36,29,4,9,6,-18,-15,13,-40,-2,-6,-10]),(855,![30,28,-27,-13,23,-40,15,10,14,-27,-10,-4,9]),(3,![7,14,-10,40,33,-10,-37,-38,2,28,-34,34,-12])]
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
theorem conclusion : AffineWireTree.Solves t2220 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2220

namespace W113Vega13.C00.N2222
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2222
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2222.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xa3d6e0580ae4a79804,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x13b33d4df8ab6d29dd4,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x2b466837dd49120e3e,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x260c2701264c121839c,0x1001010200110,[.raw 2 0x1f77fd7 29 0x137020a3a0a39052f052d0f2b0228502450230c21041d101c02125519]⟩,⟨2,0x113a2d4da909cbfac,0x110101020110,[.raw 2 0x35ddfd7 30 0xa364b3546320a31142f412e3c2d0226162108201e1d040d019619013002]⟩,⟨2,0x3341b157bd63a553a4,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x889e49bbcda1d8c2,0x1011011020011,[.raw 2 0x1d75ff5 24 0x7d3a1939192d01280426321d28190a180a0d019613012b02]⟩,⟨2,0x99991bca0161d69c2,0x1001020100110,[.raw 2 0x1f7f7d7 21 0x13702053a0a390a360532052f0f2b0128021d0f11]⟩,⟨2,0x3f3df67a4d874e23c6,0x1011011200011,[.raw 2 0x1d75ff5 28 0x323a64394b2d022a052803276422141d141914160a1201af17012b02]⟩,⟨2,0x20214461696b750b32,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b02323a64394b2d022a052803276422141d141914160a1201af17]⟩,⟨2,0xc287b014c97b87dd64,0x110120001110,[.raw 2 0x35dff57 31 0x132022d3914370f3605351e340f310a300a2d0f2b0228021d02190a17551b]⟩,⟨2,0x46bc8906e5fb355452,0x210110001110,[.raw 2 0x3dd7f57 6 0x13202013402]⟩,⟨2,0x185c703de741ae5e3e,0x1201001110001,[.raw 2 0x1f7d5fd 6 0x13402013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2222.length) := [(0x1df7109ad95f009346,3,40),(0x22d0a1b7bd8af94cafc,9,40),(0x13d82430ce5fb42b0372,9,45),(0x5efd298752291a8b5d6,9,50),(0x2154e99238df94d298,13,18),(0x613cc8bcac1bbf13a6,13,58),(0x3673e253772f2363c3c,14,34),(0x74c26947a53c79de60,14,36),(0x2f20efb67902f7faab4,14,45),(0x1f29fac88133db05784,14,47),(0x11ad70361505d1e4c9a,14,56),(0xa7697c2cda62250f5c,14,58),(0x40f40b94024f21ab08,15,43),(0x3cabe6af9ecf26438a6,15,58),(0x6f0d3765bb3055fb0e,17,45),(0xd0cc55d1c96e85c44,18,29),(0x97ab66a12085c9ae0,18,32),(0x4a63017e6479df60118,18,35),(0x654238b1cbc73fe7e,18,38),(0x2f1feb1cf2f0a82f2a,18,49),(0x28e4eeea481c0088c66,18,56),(0x1a8ca6e55706de156d4,18,57),(0x3b0023bfaf5e7af4dc,24,34),(0x25e6a114648e69e231a,24,45),(0x13d9bc6ef89fd48e38e,24,48),(0x11bbef8e767ea3f4fd6,24,50),(0x879fb43ca24ba606d4,25,55),(0x37f328b95cea23edbd0,25,58),(0x1cd289910cd6642edbe,26,58),(0x2373f9b42a9fe4309a,27,43),(0x2e13d038a70a7e91c4,28,40),(0x1c9e7f978c992fa09de,28,53),(0xb597317a67dcf249c,29,40),(0x245271ac7085fd7c28,29,44),(0x13bca06da01f1acbcd4,29,45),(0xa67fd95bd8ddea6660,29,48),(0x3ed8305047de8646c3c,29,50),(0x1dc83ffd4b2d96cb2a0,29,53),(0x1bd8f1a04d1fe68399e,29,55),(0x43627d46915955c0ae0,31,43),(0x7c1ec56c478cbbcd4e,31,53),(0x6fde35af1d61e7517e,32,58),(0xe08d2aad34f58aebfa,33,53),(0x2092913688fca8e436,33,58),(0xd4d9da789de9c449e96,34,49),(0x2f1f4e2730ee659eaa,35,39),(0xc972e62fdf99f1880,35,42),(0x3ce0cf3b9ee8b1da05a,35,53),(0xe67d5b36f07d6396f6,36,38),(0x19a219616aa865dd6b8,36,49),(0x71ef9ae7bcfb562ef,38,40),(0xa4490c7f3d8dc459de,38,43),(0x407f787533fafb68e7,38,45),(0x6eb0267ccc6f2abf3b,38,58),(0x44dab9cd8da283717f,39,46),(0x8430f20512d5d3f56,39,47),(0xa77c8c068742a4373,39,50),(0x1de00772d13ea09ecf,39,56),(0x344ddb8a80068c8679,39,57),(0x3f004ed3bd8b5f122f,40,43),(0xe7089977f9af42cfc,40,48),(0x10fffdb9efd261b784,40,52),(0xae8df50acd5113b8d3,40,57),(0x1e998ed82d6de360a7,42,43),(0x374173f32f3cfbf9b4,42,57),(0x7a4522755242d3d13f7,43,53),(0x452e669bb5670d78ec,43,57),(0x4a0ef64a298620a5c44,45,45),(0xa9ad79a025f39476704,45,49),(0x4a200afcc317a4995c,46,53),(0x5bdae4797a7ea01e3e7,46,58),(0x2b09739b25d857036e,48,49),(0x50387a125c47e998e8e,48,53),(0x403f58e63c81a58600c,49,50),(0xa112a6269314e033749,50,55),(0xfa8c8fff3c32958ff,52,58),(0x4951494a934796eafc0,53,57),(0x16f7cac4cc2a7c99e7e,55,55),(0x929a35dc55ca1d90b92,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2222 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2222

namespace W113Vega13.C00.N2223
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2223
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2223.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1c652a1888cfb19e598c8,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13802013a0130012f06]⟩,⟨2,0x1200c85b439bbc9fcfd2a,0x101101210000,[.raw 2 0x375ddff 33 0x13a023739373855303c2f192d1e2c012801a0246e230821021d34160a1001b91b]⟩,⟨2,0x2ca399762f02390df234e,0x1001010200110,[.raw 2 0x1f77fd7 31 0x137020f3905380f30142f0a2c0a2b022850245a230a21081d0e1c0212551b]⟩,⟨2,0x63f65471387801f08d82,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x204d4f2adfcdc4160f798,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02053a0539053305320a30052e0220041d040d0f13]⟩,⟨2,0xa0cef40ebaaa18d8f172,0x1110010000211,[.raw 2 0x15f7ff5 16 0x13802013a01390130012f012c02090c]⟩,⟨2,0x16ba44492c9c9e07e886,0x100100111200,[.raw 2 0x37df57f 10 0x12b020139020c020906]⟩,⟨2,0xbea7d1b799591c137d34,0x110101020110,[.raw 2 0x35ddfd7 30 0xa364b3546320a31142f412e3c2d0226162108201e1d040d019619013002]⟩,⟨2,0x42b1ffd253ce72cb03c6,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x10404f6294e651c4b1bb4,0x110101001120,[.raw 2 0x35ddf5f 21 0x12f0205380535053305320a300a22041d06191411]⟩,⟨2,0x8005c3cf37cd68801836,0x1001010110201,[.raw 2 0x1f775fd 31 0x1439053823350a34193132300f2b021d041c0a1b041a0216080e461b012f02]⟩,⟨2,0x715106dc36dde353b4a0,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x5cc4d5cb8f6f972916d0,0x1001010211001,[.raw 2 0x1f77d7d 28 0x13002193a1939643501962f042a012901c82332221e1e1e1d01e115]⟩,⟨2,0x1fadc332cd2ab0707f0e,0x1001010121001,[.raw 2 0x1f7777d 30 0x130020a364b3546320a31142f412e3c2d0226162108201e1d040d019619]⟩,⟨2,0x72fbf7cd693c88c85746,0x110101210001,[.raw 2 0x35dddfd 38 0x1fa394b3801af354b34192f01af2b032a112804d824058a23142001a01d3c1c04f11b013302]⟩,⟨2,0x25c16d5f52de293db78e,0x110101211001,[.raw 2 0x35ddd7d 31 0xf3905380f30142f0a2c0a2b022850245a230a21081d0e1c0212551b013702]⟩,⟨2,0x14a3feabdc09a93162de,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x1aa280f25bcd0e0c51b8,0x1101111200,[.raw 2 0x3f5d57f 16 0x13a01390130012f012c02090c013802]⟩,⟨2,0x85e8f8bed99d94440ac,0x110100101120,[.raw 2 0x35df75f 8 0x12f022204013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2223.length) := [(0x2946d648fee92022137b8,9,40),(0x9009b42628f378a9affc,13,45),(0x6285f73d64d77a8495ecc,14,36),(0x603203776be80df1f2d8,14,40),(0x48557419ef1bbc77149f0,14,45),(0x5415d2cb32656ae102da,14,50),(0x1b7fe097f5bcf204d96ea,14,56),(0x320785fe870118b24f4f0,15,44),(0x8854db25fe591cd7a800,17,47),(0x3765f8dd4c830f98eff2,18,40),(0x87aa2c624048c219bd86,18,56),(0x559514fc93ccb2d7d6470,20,48),(0x51612b1dc98bd94032c5c,20,57),(0x281be4647a49bd407f0,21,53),(0xde432e4f2ed4f4a7055c,22,34),(0x60b5a0040fa9528271fe6,22,50),(0x24ac633ae7fe44eb36d6e,22,55),(0x169845cff4f4e39858c3a,23,50),(0x59aaaafa5cb96f47e2e2,23,53),(0x26596add5a902473ac950,23,56),(0x191365a7877b09361aae2,24,45),(0x4dbe13e547dbe07f8a6a,24,48),(0x1b4280e2bf3897e28146,26,44),(0x39ef4ef867ab9dded61d2,26,45),(0xc5b7361b16f08b621158,26,48),(0x4268a8a6c730bb8b188f6,26,53),(0x4221f412f78fccbb062b4,26,56),(0x2bfbc575d35d917cd374c,27,45),(0x4061f1c7532a7006954c6,27,50),(0x35119c96525277bb8808,28,29),(0x85286e1bf8a42645b596,28,43),(0x11917d13dce0187c51790,29,29),(0x1612e862eb2e3e06b9f60,29,30),(0x335a4384b816ad984f064,29,34),(0x4ea00dce5ed01cfe96518,29,35),(0x38a64d4eebaad284f5aa,29,40),(0x1d5e244ad226de1f867e6,29,45),(0x34bad291a680d5e35d5e6,31,47),(0x27096f5ac5c067b614c3c,31,50),(0x44125a56ce0c1c1eb2f2c,31,53),(0x1aba4a13ac620858f86be,31,56),(0x87aa2c624048c219bd86,32,47),(0x365b791fa0b90a2465ba0,32,53),(0x91bffb6c2e79e698405c,33,47),(0x177c3534bf2fe09c7e428,33,50),(0x19db206c774fe44c32784,34,38),(0x7e1fdb27b791fc13920,35,39),(0x12b198ab67641a31f947e,36,38),(0x264fcd70dfe0930f3e05,38,45),(0x116e5abcc39f8fdf1f8dd,38,47),(0x452d0e6c1d698653738,38,53),(0x93245b2c15a2e1aa1be3,39,45),(0x1660a72c029cbeded413,39,48),(0x11414e96e867ef650cee,39,49),(0x614c58e324fb6c12da56,39,50),(0x425d9875a675d26aa1c,39,55),(0x270cbe426f5816f1fafb,39,58),(0xd3b47d6a5f651b3fff6,40,40),(0x13cd5047b806293481256,40,43),(0xbb897d1d9f26c97608b2,40,48),(0x13433fb4b3dd8da0379b,40,52),(0x21fad053f05eeaeeaffcd,40,57),(0x2a6df220f096678091e,40,58),(0x5cf7c3e2973cdee95d1,41,57),(0x3b710a9904bac9f76d2b,42,50),(0x4f1c0590fb28d36257ed,42,53),(0x522c851d6bab83473374,42,57),(0x169b3ec8e2ae8c5cf113e,45,49),(0x8afec662593396ba8d91,45,58),(0x4b7bbab2e64ca7d68a503,54,54),(0x3c2c0cf1b8a5554393c9e,54,56),(0x8844a4031ba05dd78fd49,56,56),(0x1596dcaa553d16ad26da7,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2223 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2223

namespace W113Vega13.C00.N2225
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2225
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2225.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x200a2f2f3bc4fc4a,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c0219381e320f311430282e14230e1d041c021a0219120d4617]⟩,⟨2,0x664d3751818a49c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020c04012e02]⟩,⟨2,0x23c94084b961a1de,0x1102111000,[.raw 2 0x3f5f57f 8 0x13802012e020c04]⟩,⟨2,0x6e00f104f1648e,0x1001010110021,[.raw 2 0x1f775fd 8 0x136022204012f02]⟩,⟨2,0x8079dda90973024,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x7a3a2eb0c26b83a,0x1001010121001,[.raw 2 0x1f7777d 30 0x130020a364b3546320a31142f412e3c2d0226162108201e1d040d019619]⟩,⟨2,0x9544b489e8e66ae,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013802]⟩,⟨2,0x475ad5957b96890,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x1240fb3f6ba230a,0x110100101120,[.raw 2 0x35df75f 8 0x12f022204013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2225.length) := [(0x329d60e069f359b0,12,13),(0x1f88bc257cd9b880,12,29),(0x160f831c3b8f5f94,13,29),(0xb28c5a897a73148,13,47),(0x2b7b4e7f03cd9de,15,57),(0x8a5cba1f4292a54,16,29),(0x2b66b060bad58aba,16,48),(0x12010659e5ad8c72,16,53),(0xb4ca0a5e2f52da5c,18,35),(0xbbb69536e90ec04,18,46),(0x273cdf93bc2522e8,18,48),(0x1d2c449424f4fc4,18,49),(0x32d208a76aeba680,18,50),(0x29c81a8bf16aa00c,18,53),(0x2fe60349c9ac9c8,20,35),(0x85a74a7eadef688,22,29),(0xbdd995ab2d8988,22,40),(0x12a871cb8f7293e,22,45),(0x3881a6f15791f9de,22,50),(0x451c1f59f68ad02e,22,53),(0x4167bb4c9ee1024,22,55),(0x2e81e184247e0a6,22,56),(0xc9e7f9317c65b54,25,36),(0x14b4260cb248e722,25,57),(0xf3d78a5026579d2,26,57),(0xc7e6e59a0c0e0d4,28,53),(0x81503ba5c09a3cec,29,34),(0x44fc3455ed3fdd0c,29,35),(0x38b719dcad9cde78,29,36),(0xcbe0917189a50,29,40),(0x6d95cec84a7c44a,29,46),(0x85e3a1562a8ae2c,29,48),(0x27a47304d36b8b06,29,52),(0x13f0acfd8fe45230,32,57),(0x2ecdc7a44e4d71e4,33,36),(0x297149b38befca4,33,45),(0xc91aa912c7dd0fce,34,46),(0xd66d5e48d7d4f590,34,48),(0x25e1508057b74984,34,49),(0x14d052e77b18b0bd2,34,50),(0x17d8fda28b0ef2358,34,56),(0x305474adf993abc0,35,48),(0x130c0221f490c548c,35,50),(0xd9e4ba63b35c539c,35,51),(0xc7fffa713342336e,35,55),(0x52445722e766ba82,35,56),(0x14a4131fad3ef2b44,35,57),(0xe9a4bda384ffd9ac,36,46),(0xd0d2fd682e044178,36,48),(0x1fb832351848c2f5c,36,50),(0x5070ae1b6e639cac,36,54),(0x1855399cbe8a19294,36,56),(0x729afcc1d57ae8,39,53),(0x1406082a67162db,39,56),(0x23e39cc72e6a231,40,46),(0x260ef355652fb01,40,50),(0x3868b195ac811a0,40,56),(0x5788156db8e2f7a,42,53),(0x603cd7b42a8503a1,43,47),(0x419080f2ced5ebbb,43,53),(0xb2d7bc15ea56a337,44,44),(0x76693f812793095,44,45),(0x13c90e9283071ee3,44,47),(0x32a88c84e23b299,45,45),(0x8ec93ebb45b1c4a6,45,47),(0x48eef8ba613f7216,45,48),(0x1284baa1d5644e8e,45,50),(0x1672288502072b4a,45,54),(0x6aca269cbf373d83,46,55),(0x2f4a0eca000cb8f7,46,57),(0x9e21584dd8ba248d,47,50),(0x43aeada75d461d20,47,53),(0x5fc5df773a257d10,48,48),(0x17c9f71f01b28948,48,57),(0x37dc1414407b0bc,49,52),(0x52707411e7595f08,49,55),(0x59b6129687fa1ff,49,57),(0x209c8ccd85e07e5e,50,56),(0x28eeac27899be979,50,57),(0x312e4a8a057a5263,52,53),(0x79a66b13336265c,55,55),(0xa667990648bffe4b,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2225 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2225

namespace W113Vega13.C00.N2227
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2227
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2227.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x2820b343c7ec8b1ab3b034,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020c04012e02]⟩,⟨2,0x25b59bbaa4152de9c504e8,0x1210010001110,[.raw 2 0x1df7f57 40 0x13a0206b93906873803903502de34323106873006b92b312a102803ea1d01be1c14191e12109b1b]⟩,⟨2,0x192d1843100f78ad835860,0x1110010200111,[.raw 2 0x15f7fd5 34 0x2933a01e13501fa3403db2e012a0929642404a6226416461003900005d517013802]⟩,⟨2,0x1d8c22868c870af67d570,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013802]⟩,⟨2,0x66e3c0e53422719e002bf0,0x1110010001210,[.raw 2 0x15f7f77 27 0x13a020a39143819350a30052e0221021d041c041b0416040e1417]⟩,⟨2,0x7030cac655d773950f0e5c,0x1001010121001,[.raw 2 0x1f7777d 30 0x130020a364b3546320a31142f412e3c2d0226162108201e1d040d019619]⟩,⟨2,0x21595826fbd4f546f78db0,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c020539053805320531052e021d021c0216040e0f13]⟩,⟨2,0x30fe36c5c1d12e8e998394,0x1101121000,[.raw 2 0x3f5d77f 25 0x138020a3a0a390f350a30052e0221061d0416040f040d1415]⟩,⟨2,0x1de8e42e66491b78383540,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c0219381e320f311430282e14230e1d041c021a0219120d4617]⟩,⟨2,0x285db75b201c359b3cb7fc,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x112db5af788e79933ded54,0x110101001120,[.raw 2 0x35ddf5f 27 0x12f02053a053905370a35053214300a22081d0819021602101e17]⟩,⟨2,0x10b9795eca145694e0fc98,0x1010010121100,[.raw 2 0x1df775f 33 0x13a013801350130012e020a0c0f39053805360a350a330a3205300e1d06121e13]⟩,⟨2,0x195b8a7e4191bef0dfc64,0x1001010110021,[.raw 2 0x1f775fd 27 0x53a053905370a35053214300a22081d0819021602101e17012f02]⟩,⟨2,0xb7bfecdb1381630ceb48,0x110101020110,[.raw 2 0x35ddfd7 30 0xa364b3546320a31142f412e3c2d0226162108201e1d040d019619013002]⟩,⟨2,0x379ae0b5db7d3bf92aee4,0x1000010121100,[.raw 2 0x1ff775f 30 0x13a013801350130012e0a012a01290128012701261421461d141a01af11]⟩,⟨2,0x9a30bbc269a2f51d321b4,0x1001010110200,[.raw 2 0x1f775ff 8 0x13102012f020004]⟩,⟨2,0x13da0b384be2d7e0203e20,0x100100121100,[.raw 2 0x37df75f 8 0x12b020136020a04]⟩,⟨2,0x9565ddca4ab73be1b32f0,0x1001001110021,[.raw 2 0x1f7d5fd 8 0x12d020004013202]⟩,⟨2,0x1180a9410d62669ae53ac,0x110100121100,[.raw 2 0x35df75f 8 0x12b020a04013602]⟩,⟨2,0x15c10710a7f90b855311a8,0x110100101120,[.raw 2 0x35df75f 8 0x12f022204013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2227.length) := [(0x2b907342fb3b8600b241f0,14,18),(0x3002b85e0f19b498f0a9b0,14,57),(0x581a46e22c73711035c8e0,15,22),(0x11b0959c111e87fbc121ee,16,22),(0xeb9c6a46d02695a631ce98,17,53),(0x5f87897eddfa5fe61b2c0,18,32),(0x1100f904561481a19f7378,18,45),(0x1647e3247364d33cb199bc,18,57),(0xf496af0afd623f04b53680,18,58),(0xd48148b8acc68c998f8f04,19,53),(0x59a1fd5cc2655fcf6f7cd0,19,58),(0xbe8126cc5ff7bd8d20b52c,20,46),(0xa457aa7a9d9f39347dac0,22,22),(0x14a742ad5544c5e26188c8,22,24),(0x57a1b8fd5b3e4e4e34091e,22,27),(0xde590bd4d8e1346aaeef0,22,38),(0xb16787141099159404320,22,40),(0x129c47398f9ce44b9b71fc,22,41),(0x201fc8b6ba79f0fadbbb5,22,42),(0x11e5c72124f00fa351e44,22,43),(0x3916649a11a5edaace78ed,22,50),(0x8efdcf4b58bd7d2c821b78,23,53),(0x5899f2eddfbee97589d944,24,53),(0x7de1794f504d5b6390b9e0,25,54),(0xc8a0cd1697ea764df224f0,26,35),(0xae166543264ea54bbd8a6c,26,53),(0x1baa25e29f5b1ca337a090,28,29),(0x144c51fdf74957832f6c188,28,43),(0xc555e1015897787f29d548,28,55),(0x337295e37a60208f221420,29,29),(0xa4317889fa01f9ad0b86c0,29,32),(0xe767f5624a27fc25c8ffc,29,41),(0x1267421715c3de2b7b344c,29,42),(0x106a059d11252d4b854a35c,29,52),(0x958a0cf47ffb494e3377d0,29,57),(0x156cc32ed488e439c52b020,30,53),(0x7f8a0ec8d99c5d4f7b25b0,30,58),(0x1986b524f65a11e9607078,31,31),(0xc68c2b28cf2161bd6deff0,31,36),(0x921a828d2a8c4f96dcdb4,31,40),(0x2fd627063e6394c91446b8,32,43),(0x4b9e2efa9031d8794f852c,32,47),(0x2b7485b198bdc3f4486788,32,50),(0x46b9453ee715d60ddeba5c,32,56),(0x93d849938413321ef00ec,32,58),(0x7c801380e4173068d0e678,33,47),(0x247da75ae49441e62ad038,33,56),(0x2491c5108df9faa2eae27c,35,39),(0x1d9256a966185bcaca392,38,47),(0xa8fb4663d1e13636c9464,38,58),(0x3487cbc159ec500ca4b00,39,46),(0x93226759920a1fbe3007a,39,53),(0x30767527b399d9a6082350,39,56),(0x1561e7a6908a0a110f0fa6,39,57),(0x9137e2882c3e097ad8820,39,58),(0x287eb804c708ba5faf7ec,40,40),(0x13687a30f778b5863518d0,40,46),(0x1658d32ba4c95ee4697872,40,50),(0x29e127e5b2d5e2ba1fff7a,40,53),(0xed3feca9806b6124e94d2,40,54),(0x453436cf342b364d18df82,40,56),(0x20640131a3e0abbac30ff4,40,57),(0xfc53dd080ea424ab2162,41,53),(0x26779fbcf1c36c5a5aa44e,41,56),(0x19fbdf9c45437aab9ffdcc,41,58),(0x56c8873e67fc72c983b0a,42,50),(0xdbaa55368efff2f2b00dc,42,55),(0xca886c2667de2863ac104,42,56),(0x17d3b55fcdd76fee3ee578,42,57),(0x40db2593adf84069fd820,42,58),(0x5bf45dcb05b57a46440990,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2227 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2227

namespace W113Vega13.C00.N2229
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2229
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2229.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x973a05b0bf1eb88392e,0x1010210101100,[.raw 2 0x1df775f 23 0x13b020f39053805360a350a330a3205300e1d06121e13]⟩,⟨2,0xa075df84bd116a6c640,0x1102111000,[.raw 2 0x3f5f57f 8 0x13802012e020c04]⟩,⟨2,0x77f2c7b52574fe545a,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13802012e0222020c06]⟩,⟨2,0x6ba9d6490675b00aafe,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c02193819320f311930282e1423021e101d021c021a120d4617]⟩,⟨2,0x1ddbc0249b36ad3c96c,0x1000100110200,[.raw 2 0x1fdf5ff 23 0x1350205390538053205300220021d0216040e0a030a13]⟩,⟨2,0x488a58648f5f7f480fa,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013802]⟩,⟨2,0xc907a7695d8aaceb2e,0x1001010110200,[.raw 2 0x1f775ff 8 0x13102012f020004]⟩,⟨2,0x312bac9e887a4b1631a,0x1001010121001,[.raw 2 0x1f7777d 30 0x130020a364b3546320a31142f412e3c2d0226162108201e1d040d019619]⟩,⟨2,0xed8893bb9621490cc6,0x1001010110021,[.raw 2 0x1f775fd 8 0x136022204012f02]⟩,⟨2,0x8df70442fe5d8281d8,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x2dd9e1570d2d331b978,0x100100121100,[.raw 2 0x37df75f 8 0x12b020136020a04]⟩,⟨2,0x49cede653c4a4e1d7ae,0x101201010011,[.raw 2 0x377ddf5 23 0xf39053805360a350a330a3205300e1d06121e13013b02]⟩,⟨2,0x54b5f09bb463dbcd24,0x110101020110,[.raw 2 0x35ddfd7 30 0xa364b3546320a31142f412e3c2d0226162108201e1d040d019619013002]⟩,⟨2,0x43bbfac54976adb1dae,0x110101001210,[.raw 2 0x35ddf77 27 0x12f020a39193514311e30052e0221021d041c041b0416040e2817]⟩,⟨2,0xbe749c96fddd12013a,0x101021010011,[.raw 2 0x377ddf5 21 0xf390a38053705320a30052b041d060d1411013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2229.length) := [(0x4a8b9ad836e23600058,10,40),(0x72d6b10fe669fa2f9cc,12,13),(0x34af9a292f688e2dd36,13,22),(0x668d4d6398e964d90f4,13,47),(0x5da254a1a65787a71b0,14,14),(0x55c6ac427cd7d582d22,15,44),(0x2eca4b5543f1784f6c2,15,48),(0x32e241590327d64a19a,16,48),(0xb44d908d95182f02ef2,16,57),(0x71d4a740e68d043db3e,17,53),(0x24aaab037b933f21d30,18,33),(0x21358b090045e44b0040,18,35),(0x7a86505bce4f675bacc,18,43),(0x114027effe9b980339e6,18,44),(0xb686117cbe39b29591e,18,57),(0x5b45fd7d8cad5c1f3a8,19,35),(0x6383b6353be6e877dd4,19,57),(0x369df0246aebfe1c960,20,57),(0x5c3564b3747ce7e51f0,21,50),(0x36056411fe0a1fec868,22,24),(0xed40fc6ccfa28173a64,22,29),(0x13e980d9cff732af16cf,22,43),(0xb169c7ca98878c8bb3c,22,48),(0x88ff2067e19b4126dc1,22,50),(0x742e6b0b3255da34d66,22,54),(0xfac01456cc954b7bb37,22,55),(0xcb3cb692951f067f911,22,57),(0x25ac6b50c758c23121c4,24,35),(0x5bfcf704ca678e63dc,24,53),(0xfe94f60f7aabb105750,26,34),(0x26f638e27cff245b4fe,26,44),(0x103e738177e57c1d552,26,48),(0x7598ee358225a18868c,26,53),(0xa68a268a5d1bb0a97e4,27,53),(0xe0d700ecd815c7f568,27,56),(0x7ea90df685493672f20,28,50),(0x10565de711c2b50dc1c8,29,29),(0x7f9f6b2beb3f474cf54,29,34),(0x2bac5613c427295f6fd0,29,35),(0x9b3aaabcadfed5bce,29,42),(0x14a62b7d468b8ea12e58,29,43),(0x10cf4de6a68b38b6917a,29,52),(0xc052a7fab258716c84,29,55),(0x153469023c85b27005e8,29,57),(0x2e58d4caaa6085ea1b2,30,50),(0xbfa619ba4d2b1e0f0c,30,56),(0x2b14080f2eb1e77e1a8,31,47),(0x82f620a389f537e98c4,31,50),(0x8c3cb5a601f486e5b9a,31,53),(0xa0e67d05972b5fe520,31,59),(0xfbc7fdd542414a50356,32,50),(0x6f73438eb9d7e3dd476,32,55),(0x1c175b0070fa2e93558,32,56),(0x12fd691517d42add7da,33,44),(0x415518df41c977cfe52,33,47),(0x10c8fb7255cd3401812,35,39),(0x3f81bc38056fe28c25dc,35,51),(0x1c1149682707a89c350,38,53),(0x1e40062272c162cacc,39,49),(0x12b0254d6bfe93399e,39,56),(0xd79f6a888e19869de,39,57),(0x1f5badfd170a6d03ccd,40,46),(0x2d21563537210839280,40,48),(0xf026ab2436c23165c,40,49),(0x1fd6bd89687f65aee4f,40,50),(0x150a4a44486db9bdc87,40,54),(0x1ba5dd8565780f72434,40,56),(0xca1bede3ee006bfc4b,41,48),(0x17f0198198c62579214,42,56),(0x70af1250a4dff81335,42,57),(0xccad1b6ae7d8e4b24bc,43,43),(0xba02787fa18d21f51e5,43,44),(0x362a5480537368db317,45,45),(0x76a21452a5941a61502,45,51),(0x576085ec702f10dbb12,50,59),(0x3cc2508c3ed5913e5f9f,56,56),(0x175d4859a981f4239d5e,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2229 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2229

namespace W113Vega13.C00.N2230
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2230
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2230.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x19f8578eac938b5e4d1a3a,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020c04012e02]⟩,⟨2,0x156ecf842fa3d8d2a8c1e4,0x101001020011,[.raw 2 0x377dff5 33 0x13b0219384b3664357d321930322e4b2c0428012614200a191e1601960a01961b]⟩,⟨2,0x206beb51440b272d4348bc,0x111001010021,[.raw 2 0x357ddfd 10 0x13b020a040133022404]⟩,⟨2,0x389de8d56643bb6a58e6b6,0x1102111000,[.raw 2 0x3f5f57f 8 0x13802012e020c04]⟩,⟨2,0x15ae50f5940107fb5452d4,0x110101010021,[.raw 2 0x35dddfd 10 0x13b0224020a06013302]⟩,⟨2,0x14ecb4e87f4bb2f33f6de8,0x1001010100120,[.raw 2 0x1f777df 12 0x13702013b0224020a020308]⟩,⟨2,0xb44304a3f0bd7b75f9cf6,0x1001010101120,[.raw 2 0x1f7775f 10 0x13302013b0224020a06]⟩,⟨2,0x1052642d6bd3258bf07d26,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013802]⟩,⟨2,0x3c0d3d90a840a5ddea1ea,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x135020904012e020304]⟩,⟨2,0x7a93ad3469d9b541c3990,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x2fcda650a35ef2cc56964e,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c02053b143814320f311e30232e0a230220041e101d0216100d4119]⟩,⟨2,0x6fee58e1cb2e05725ca26,0x1000110101120,[.raw 2 0x1fd775f 10 0x133022404013b020a04]⟩,⟨2,0x2a361727ba58c667f1a876,0x1010110101120,[.raw 2 0x1dd775f 31 0x1938193632357d32322e4b2d322c0328022701c8243c16320a01af19013b02]⟩,⟨2,0x9eeb5b6238e8b5dc8a862,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x800954bb4cee780909172,0x1001010121001,[.raw 2 0x1f7777d 30 0x130020a364b3546320a31142f412e3c2d0226162108201e1d040d019619]⟩,⟨2,0x818ce11922ab674649ed8,0x1101001020011,[.raw 2 0x177dff5 18 0x13b020c040138013501320130012e020a0c]⟩,⟨2,0x5c9d19bd76276784f2d0,0x1001010110201,[.raw 2 0x1f775fd 27 0xa39193514311e30052e0221021d041c041b0416040e2817012f02]⟩,⟨2,0x6a99dfad0d8856f0771a,0x1001010110021,[.raw 2 0x1f775fd 8 0x136022204012f02]⟩,⟨2,0x2a6e2bf91eb6a3ab26700,0x1001010110200,[.raw 2 0x1f775ff 8 0x13102012f020004]⟩,⟨2,0x5e01af5b8ee8c39e0dae0,0x110101001210,[.raw 2 0x35ddf77 27 0x12f020a39193514311e30052e0221021d041c041b0416040e2817]⟩,⟨2,0x2e8283e03689cb21fc42e,0x1000100210100,[.raw 2 0x1fdfddf 25 0x135024b3b193919381932192f012904283223141e28166415]⟩,⟨2,0x17ad6b1852ed9befb1cb32,0x110101020110,[.raw 2 0x35ddfd7 30 0xa364b3546320a31142f412e3c2d0226162108201e1d040d019619013002]⟩,⟨2,0xa1517223779ba2ccbdd2a,0x1101210001,[.raw 2 0x3f5ddfd 10 0x13a0201320223020c06]⟩,⟨2,0xa2b1257f303e8131e032,0x1110010201110,[.raw 2 0x15f7f57 10 0x1320223020c06013a02]⟩,⟨2,0x22048d1be7876af7bac584,0x100100121100,[.raw 2 0x37df75f 8 0x12b020136020a04]⟩,⟨2,0x1030daf6d88b84f6a27fa,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020138020c04]⟩,⟨2,0x12f4999d1eeeb4287c99ee,0x1001001110021,[.raw 2 0x1f7d5fd 8 0x12d020004013202]⟩,⟨2,0x9c55727a1d5b68bfe0ebe,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x13a020c04013202]⟩,⟨2,0xbe2d72e1b76bef27f7b46,0x1110010020111,[.raw 2 0x15f7fd5 18 0x13b013501320130012e020c020a0e013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2230.length) := [(0x33dcf56b8c7829694cd35e,10,40),(0x75acd4596473cf9ed8fea,10,42),(0x36ca6c383549f4fd89eaec,12,13),(0x1eb6b6f62fe78d0ea8dab0,13,14),(0x133175a7e6016a7349a4252,13,59),(0x3b40170f52f3936ba0857a,14,46),(0x33144ecf074aad58497656,15,44),(0xdb22089d507a187fce5f8,16,22),(0x257000dde6f88724e1c16c,17,53),(0xdea3fdcce97e458037785c,18,35),(0xd1330506414374a2d93f4a,18,44),(0x4554523b06134134774344,18,46),(0x2159c66e6af924571830a0,18,48),(0x758f9b1720ae00ccca8ac,20,57),(0xe4426978f5481dca177d0,21,50),(0x97dc27184c50c965213d4,22,22),(0x1dd05b022e966757cfc49c,22,30),(0x39e58cf73654552b2f622,22,38),(0x15d61cde4e5959ca1d602a,22,43),(0x445cb50daeaffab9f2c30,22,49),(0x5102a67402a63203498aee,22,55),(0x1d7087c63124b4f208cd06,23,50),(0x1f407d3784f6310889b4008,24,35),(0x1c63d98f3f38b087da242c,24,57),(0x4cad0b7a14aae6d129374e,26,44),(0x271abba63cab8917221308,26,53),(0x8e8a802d71a96182f99640,27,53),(0x5f3084fd72f35be4c9350c,28,53),(0x547f0dcf525f1cc1b8124,29,29),(0x2c9275ccd037cdb54d04b8,29,32),(0x319da43f5620b8f872b22,29,40),(0xc4bc3b946bb48011f1a844,29,46),(0x39996799885c7fa9d5b8f8,31,31),(0x764d84b1f1682387e2036,31,40),(0x10ebd61431e3f8661e5ca2,31,44),(0x31110209e4c8b56403f9c,31,47),(0x69d4c9eb2b60938dc60b7e,31,50),(0x53e8fc55d329503ffd8fc0,31,53),(0xb3677d8e9a26e23b8e4a8a,32,50),(0x18c918747b60670478068,33,40),(0x411d8d1b64be508e7ba0da,33,44),(0x56027bc7a0b81e5ec5c62,33,47),(0x10eb2a60345c2356b0aea6,35,39),(0xbd20f64b35c27c285ee5e,35,42),(0xe61020ca7f1fa1461c288,36,38),(0x7b487a9a8f5703f45053,38,40),(0x77025c3756eea951cca54,38,47),(0x14c0a495d78b2258e4b947,38,53),(0xb609387608d122b101b7d,38,57),(0x42597c8ff10d6bbee5c1,39,50),(0xdefdf999efaa838450a83,39,56),(0xfda5ea7d6a5c82e5be88,40,46),(0x20d10ca8c17fd51239b429,40,48),(0x7eba2ab94edef20133444,40,49),(0xe9578c84a071d27ceedbe,40,50),(0xbd42c5c9cc73a48eb75ef,40,54),(0x14b20c2d231093180b4c10,40,56),(0xa1e65204c144c07bce5dd,42,50),(0x11463b259b5d29f833009,42,56),(0xda3b921e32b01edc81a2a,43,43),(0x73fb7e47a4632fa3e9c801,43,44),(0xe0f122749b7676a677bf6c,56,56),(0xd0ae040c11a98a448badda,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2230 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2230

namespace W113Vega13.C00.N2233
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2233.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,57084,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020535053205310530052e0220041d0219020d0f13]⟩,⟨2,83687,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x31b1f,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x1f6ee,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,61026,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013602]⟩,⟨2,48972,0x110101021000,[.raw 2 0x35ddf7f 28 0x1370264314b2e4b2c042a012932243222281d641a0a190a0d029317]⟩,⟨2,0x2f775,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013302]⟩,⟨2,0x20f90,0x210110001110,[.raw 2 0x3dd7f57 6 0x13202013402]⟩,⟨2,68642,0x110110001120,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩,⟨2,18813,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2233.length) := [(9723,0,0),(21050,0,1),(20564,0,2),(19775,0,3),(20268,0,4),(20356,0,5),(20832,0,6),(20166,0,7),(20457,0,8),(20255,0,9),(19984,0,10),(20262,0,11),(20491,0,12),(95661,0,42),(0x2b7830,0,52),(9909,1,1),(20252,1,2),(20862,1,3),(20365,1,4),(20456,1,5),(20035,1,6),(20594,1,7),(20224,1,8),(20481,1,9),(20650,1,10),(20412,1,11),(20389,1,12),(0xff09c,1,55),(10109,2,2),(20446,2,3),(20641,2,4),(20200,2,5),(20121,2,6),(20400,2,7),(20474,2,8),(20701,2,9),(20276,2,10),(20346,2,11),(20331,2,12),(9998,3,3),(20446,3,4),(20159,3,5),(20584,3,6),(20098,3,7),(20449,3,8),(20202,3,9),(20170,3,10),(20448,3,11),(20248,3,12),(9940,4,4),(20689,4,5),(20651,4,6),(20351,4,7),(20097,4,8),(19589,4,9),(20603,4,10),(20481,4,11),(20411,4,12),(10047,5,5),(20128,5,6),(20367,5,7),(20647,5,8),(20966,5,9),(20106,5,10),(20330,5,11),(20328,5,12),(9938,6,6),(20552,6,7),(20592,6,8),(21037,6,9),(20385,6,10),(20399,6,11),(20303,6,12),(0x207523,6,34),(10143,7,7),(20388,7,8),(20341,7,9),(20270,7,10),(20308,7,11),(20383,7,12),(10104,8,8),(20009,8,9),(20610,8,10),(20344,8,11),(20387,8,12),(9726,9,9),(20737,9,10),(20371,9,11),(20528,9,12),(0x717264,9,34),(0x32a78,9,36),(18226,9,39),(0x19a25,9,42),(10049,10,10),(20322,10,11),(20329,10,12),(10161,11,11),(20371,11,12),(0x10153b,11,44),(10204,12,12),(0x80cc3b,12,35),(0xb2028,12,44),(0x74f6e,12,52),(56240,13,44),(0x1a36d,13,55),(74378,14,14),(45287,14,18),(0x32bad,14,22),(0xe16ea,14,51),(5366,14,52),(0x6296d,14,55),(0x1f36b,16,55),(71471,17,55),(16936,18,22),(0xa0115,18,44),(0x8928f,18,46),(0x71ce5,18,49),(0xe1cb1,18,55),(0xa7a91,20,55),(5204,21,42),(0xd4658,22,36),(0x39615,22,43),(0x1c76d,22,50),(14021,22,52),(0x9be6f,23,34),(184,23,42),(0x5aa7d,23,55),(0x8a660,24,44),(0x2ab64,24,55),(30888,26,55),(0x416c2,27,36),(0x6dda5,27,55),(17382,29,35),(7305,29,39),(0x7a3a6,29,44),(4719,29,49),(0x7e9da,29,51),(0xa7088,29,52),(0x477e1,31,55),(9433,33,55),(0x192da8,34,35),(0x151587,34,43),(55379,34,49),(0x2348e7,34,51),(0x5b5d1,35,36),(0x15fbc4,35,47),(0xeb9a0,35,50),(0xb7cd6,36,43),(0x4f2c64,36,46),(0x2da95e,36,47),(0x1bbece,36,49),(5965,42,45),(7947,42,53),(0x1fb7f,43,45),(85282,43,47),(0x66791,44,44),(0x9cec3,44,48),(0xbdc59,44,50),(99152,44,51),(0x4550e,45,45),(0x3fbd6,45,49),(0x3648c,45,52),(0x3fb32,46,47),(0xe3488,47,52),(0xd2c3a,48,48),(0x19aa5c,49,51),(0xdd9b9,50,51),(0xa4c8f,51,51),(0x57d39,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(33448,![1,3,0,2,2,-3,-2,-2,-4,-2,-1,4,4]),(708,![40,-34,7,28,-27,30,5,10,-25,-40,33,3,4]),(416,![36,-29,-17,26,24,-16,-40,13,10,40,0,2,-5])]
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
theorem conclusion : AffineWireTree.Solves t2233 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2233

namespace W113Vega13.C00.N2236
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2236
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2236.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x41b816ed8678348e5d4c78,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020535053205310530052e0220041d0219020d0f13]⟩,⟨2,0x61d7e844240f3c7fea727a,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c0205390535053305310a2e0220021d041b020e1413]⟩,⟨2,0x6277874e45bdd516374f80,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x14ad7c3addea3901eda1cc,0x1001010121100,[.raw 2 0x1f7775f 29 0x1310130012f0605390a3605320f2e0a2d052c1e240a22081d020d1e15]⟩,⟨2,0x31343626251d69b1fa2c,0x1001000121001,[.raw 2 0x1f7f77d 27 0x1390205361e321931052f142e0a2d012628240621081d08192817]⟩,⟨2,0x581f1cc35f59ddeb26186,0x1001000111200,[.raw 2 0x1f7f57f 21 0x1390131012f061e2e192c01290a240a1f0c1b3c0d]⟩,⟨2,0x1f0e3ed29ec8378ddc4938,0x210110001110,[.raw 2 0x3dd7f57 6 0x13202013402]⟩,⟨2,0x1c0ae3f1002d4c512ddebe,0x110110002110,[.raw 2 0x35d7fd7 8 0x132020139020604]⟩,⟨2,0x13f0e978b9dd2249f0d53e,0x1001010110021,[.raw 2 0x1f775fd 23 0xa3905370a3205310a240a22021d0619020d1413012f02]⟩,⟨2,0x2b434e83c3450097abc95e,0x1001001110021,[.raw 2 0x1f7d5fd 27 0x233905380a2f192d052c052b012a0821041d121902154617013202]⟩,⟨2,0x1281873da02ac13e9582b0,0x110101001120,[.raw 2 0x35ddf5f 23 0x12f020a3905370a3205310a240a22021d0619020d1413]⟩,⟨2,0x5ed0a37f012b56019517a,0x1001010101120,[.raw 2 0x1f7775f 25 0x1330205390a3605320f2e0a2d052c1e240a22081d020d1e15]⟩,⟨2,0xd7915cc9a1c5d382e7458,0x110101010021,[.raw 2 0x35dddfd 25 0x5390a3605320f2e0a2d052c1e240a22081d020d1e15013302]⟩,⟨2,0x65e90269403e1ee87c9d0,0x110101011002,[.raw 2 0x35ddd7f 6 0x13602013702]⟩,⟨2,0x187847a51005bbdba2d206,0x110101020011,[.raw 2 0x35ddff5 29 0x5390a3605320f2e0a2d052c1e240a22081d020d1e1501310130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2236.length) := [(0x22492c5feeee1149f65fc,10,40),(0xa1933b592d005433d3f30,13,30),(0x4656c66a648b6e519c5c34,13,32),(0xaefa2a80dd23b6c3e085ce,13,56),(0x34872a23c99c92ef800f38,13,57),(0x3dfec6313768930142744,14,22),(0xcf49aad7fb94fa26968dc,14,31),(0x1dbd4720689e38624415e,14,40),(0x795dff0e8e6d89ff3b320,14,44),(0x1e9dbef449ec22ad1c68ba,14,57),(0x73469b7b5d95d5607036a,15,43),(0x20b1c32c723261f84849e4,15,56),(0x82e3287592ae0db299d946,15,57),(0x3cd458d2e98ee38cc8b570,16,50),(0x785eb73b28fe71798396d2,16,56),(0x2541baff19b24495d7549e,18,56),(0xb072b362a03f8a5752dc8,19,32),(0x73469b7b5d95d5607036a,19,45),(0xc7d8a8ce073fb74c60b3f2,19,57),(0x94952d9439caf9f92f1a,20,42),(0xaf158b7a68f72b698769e,20,46),(0x51667db6d03b4d850211e,20,53),(0x51088767b5f6a67b77f1c,21,40),(0x971fb4f246285021f83c0,22,24),(0x23666f22befc856552be0,22,40),(0x31e09822cb5b7ffaf103c4,23,46),(0x634103691ca934333fddc2,23,49),(0x4408c28a9f6840e2cfb8da,23,50),(0x1276bec1936c094aa983d0,24,27),(0x9e968d1097257bd77fc78,24,28),(0x11e7f014541fb55bf8b8f8,25,29),(0xbce98cc6d583c20596279a,26,49),(0x11945556eceed1ceacfe4,26,50),(0x8bf904d66a3e6516ca9502,26,56),(0x15b3298e47c623388053eac,26,57),(0xcf9e56e358c05e31bf120,27,40),(0x5b6f70e318cead82d6994,27,42),(0xc5735ac93d342a1ffcac70,28,36),(0x3c5754e526f358d8615468,28,49),(0x12dba85609e2fce34f11e0,29,29),(0x35aad3010376ec26e51a28,29,32),(0x72670825804be07e86f74,29,40),(0x3aa716dc49149dd373480,29,41),(0x50838f72008a0b2d65d36,29,42),(0x54b3ac4c6cfc6958399d3e,29,43),(0xa9e5b4a48263d4a593a4d8,30,36),(0xc745e72586bf32721994c,30,50),(0x353d7318b5096cb7afd95e,32,37),(0xf11310b1c6fbe4e92b536,32,39),(0x17cb2bd1dab507fa2bb2578,32,44),(0x52e8d655436d8001b7aad6,32,45),(0xdf621e408b57b02f295a0,35,41),(0x6f192d66d71e95a557275c,36,38),(0x1081d51b173c713c121302,38,43),(0xae8377f0f09fb891c3904,38,45),(0x9edb060c5c46c3c30888e,38,49),(0x499e74355186881567cf3a,38,57),(0xbedca71ee9ea4ecfb1fb,39,39),(0x74dc93427568333bed0bc,39,45),(0x258163fd69f1dfdb4941ba,39,46),(0x2f8344c832070765cfc4bf,39,49),(0x15f2a8f65063e7de986fd0,39,50),(0x2202502b1b0424a7afcb09,39,53),(0x577c4ef68979a9c837e2,40,40),(0x122e82db61d5416ec4c545,40,49),(0x2181f19ae5ff6eb004a865,40,53),(0x64bae2735e7b9c59c7101,40,54),(0x38c6633be0c66c4ca54d,41,43),(0x2a0656627e0e221516cdba,41,45),(0x23a353dc4fe66bf02245f0,41,50),(0x26cd0e5cc8eb00c28db271,41,57),(0x219aba6def03efcc5adb6d,42,49),(0x3a7172e8e4089c0d2d26a,42,50),(0x57e1cf517910ae721bda3c,43,44),(0x13f004da6d665d1f9cec6a1,44,53),(0x414a7105a12249789ebcae,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2236 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2236

namespace W113Vega13.C00.N2239
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2239
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2239.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xb5a9507e65eadf8b3cfc,0x110010000121,[.raw 2 0x35f7fdd 29 0x13b0205330a32052f1e2d052c0a240221041d06170414041214032319]⟩,⟨2,0x1602c8234853fa6eacc2,0x110101020110,[.raw 2 0x35ddfd7 25 0x53b0a390531052f052d0a2c02210220041d020d1415013002]⟩,⟨2,0x241a5ed1388f59071a4,0x110101001210,[.raw 2 0x35ddf77 10 0x12f0201370136013106]⟩,⟨2,0x52c3bf53ef78ce7c6afe,0x110101001120,[.raw 2 0x35ddf5f 27 0x12f02233b0537193328300f2d142c012914240c1d081902184117]⟩,⟨2,0x2629e3c31475726b1460,0x1001010121100,[.raw 2 0x1f7775f 21 0x1310203041e3b1e361e2d01293c240a210c1d550f]⟩,⟨2,0xad72952001affd917ec,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x32b14d906a063a2c9ce8,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02053b05350220021d02190218020d0a0f]⟩,⟨2,0x8247046f67eabde85ce,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x4acb3a63cbaaea283f6,0x100100121100,[.raw 2 0x37df75f 12 0x12b02013a0136012d020708]⟩,⟨2,0x246227ed64120890c7a6,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013a020604]⟩,⟨2,0xe43e3e89f9cb4b2b394,0x1001020111001,[.raw 2 0x1f7f57d 6 0x13002013902]⟩,⟨2,0x12417977bc094bbbd5a,0x210110001110,[.raw 2 0x3dd7f57 6 0x13202013402]⟩,⟨2,0x55eb1fc46fd7936ba26a,0x111001020011,[.raw 2 0x357dff5 14 0x13b0136012d020908012c020704]⟩,⟨2,0x450175e2d4832f85e0c8,0x110101010021,[.raw 2 0x35dddfd 19 0x1e3b1e361e2d01293c240a210c1d550f013302]⟩,⟨2,0x29defe29b557343fef8c,0x110101021001,[.raw 2 0x35ddf7d 21 0x13602053b05390a310a2d021d041a021802101411]⟩,⟨2,0x5a04c1721fb22422da16,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013602]⟩,⟨2,0x10dcda9d6c828b7003a2,0x1001010101120,[.raw 2 0x1f7775f 19 0x133021e3b1e361e2d01293c240a210c1d550f]⟩,⟨2,0x19012832e4631453f608,0x1001010110021,[.raw 2 0x1f775fd 27 0x233b0537193328300f2d142c012914240c1d081902184117012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2239.length) := [(0x31b5678c68d7151d6520,0,40),(0x38f01c8fdfb87814fcb8,6,40),(0x66ccdd1f80cf51980c3e,9,39),(0x839500d2f2789fd7a2fc,13,18),(0x5c4bae4737b58ba39268,13,56),(0x769b3f4bcfd8ebfe1452,14,45),(0x101142992f4f0bf7a4c76,16,54),(0xda3cc06378c6256eebd8,16,56),(0xb23d51ae99cb4308c92c,17,34),(0xb58c56afa839509f4424,17,43),(0x18215bd904dceab0920a,17,45),(0x7e4b9ed4de018d09448a,17,50),(0xca69b793836d00802440,17,59),(0x3484fa5a911240777468,18,22),(0x13cefef0329c7635f60,18,38),(0x181e6ac3c8bcf187a403e,18,44),(0x9e2eae82fe67630b240e,18,59),(0x7bdff958c160e212d1e6,19,45),(0x43eec6d9ba6f31b36310,19,54),(0x295a9069010bf949c4,20,23),(0x3697020c2825f4a5ba68,20,46),(0xb7480689a8428d087ad4,20,59),(0x8af427cb50da74037de,21,39),(0xcabb80e599a35ad7928,21,40),(0x1504452d1d29133c99c2,21,50),(0xf94a70851a89cb34464,22,43),(0x19f4211bec369b5b2db54,22,59),(0x41814f252c5e566525bc,23,24),(0x7f5179181a06a407860,23,39),(0x1c512b8481523ed0704,23,40),(0x55b057f810e220e6730,24,24),(0x7bac181773884ae29422,24,51),(0x8009524b032122d922a,24,55),(0x1504452d1d29133c99c2,25,45),(0xc40fe7896d2ccfce27ec,25,49),(0x3bd930993127518886fe,25,58),(0x100de7890377ee04b9e1e,26,45),(0x299ded8adfbfffea56bc,26,51),(0x2e8dafef24d01b82307f8,27,36),(0x2494e04aa2e3fb4fcca,27,40),(0x67cd62992245e7244ae,28,39),(0xc3b48ff9fe01effc3f8,28,40),(0x82d6bb9ec0569956ccc8,28,45),(0x4e334f0e1545e7d9feb0,29,29),(0x24d3303a52b259b4879e,29,52),(0x12930bcd43dcab307574,29,57),(0x3e15a4c7918234530d74,30,58),(0x1d488bdeb236ed346860c,32,36),(0x656bcfa953134c1b507e,33,45),(0x1961f978ea35bfc8205e,33,54),(0xa7f927d9028e6dd72558,33,56),(0x10420b0490dbf71b9f8e,33,59),(0x30a63b14d03b4befa7fe,36,38),(0x9ab31cc934b00f3a1ab,38,43),(0x1ee13b9fa6dfbd0564bd,38,44),(0x80022968bddb758ef1c,39,44),(0x9bc612d0a61f16b6352,39,45),(0x261b059a85a3123e8719,39,47),(0x18d7997aa46ec15c1e7a,39,51),(0x198840760fb3171f4131,39,58),(0x6d723c4d138521bde2f,40,44),(0x86a82673b092db37905,40,47),(0xae7bf7e01ba773f42d4,40,54),(0x6281fb5a836800ec05b,41,49),(0x13e0b798529e5d332f15,41,53),(0x1fb23ebabf1487201ae,41,54),(0x265b258188ddd4d7a3a8,42,45),(0xda25014364929c45966,42,49),(0x4b1c65a8963611c2c51,42,59),(0xc94a5711e73ed5d3209d,43,44),(0x56ac1a6c4db7aee367d6,43,58),(0x66c1fd81bebeef1eec8a,44,53),(0xba9d58d421a85f72a5c,53,56),(0xb2502ad2e37549a1b74,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2239 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2239

namespace W113Vega13.C00.N2240
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2240.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2d518,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,76181,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013b02]⟩,⟨2,30666,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020535053205310530052e0220041d0219020d0f13]⟩,⟨2,93698,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13b02012e02]⟩,⟨2,44940,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,3911,0x1201001110001,[.raw 2 0x1f7d5fd 6 0x13402013202]⟩,⟨2,78716,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013a020604]⟩,⟨2,0x1c0c6,0x210110001110,[.raw 2 0x3dd7f57 6 0x13202013402]⟩,⟨2,21849,0x110110001120,[.raw 2 0x35d7f5f 10 0x1320201370136012d06]⟩,⟨2,4322,0x1011011000211,[.raw 2 0x1d75ff5 8 0x13a020604012b02]⟩,⟨2,0x24f23,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013602]⟩,⟨2,0x1e68d,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013302]⟩,⟨2,9289,0x1001001110021,[.raw 2 0x1f7d5fd 10 0x1370136012d06013202]⟩,⟨2,7588,0x111011020011,[.raw 2 0x3575ff5 23 0x535053205310530052e0220041d0219020d0f13012c02]⟩,⟨2,52442,0x1011011020011,[.raw 2 0x1d75ff5 12 0x13a0136012d020708012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2240.length) := [(3861,0,0),(7540,0,1),(7696,0,2),(7823,0,3),(7822,0,4),(7622,0,5),(7845,0,6),(7611,0,7),(7542,0,8),(7529,0,9),(7779,0,10),(7632,0,11),(7808,0,12),(3413,1,1),(8244,1,2),(7903,1,3),(7358,1,4),(7996,1,5),(7984,1,6),(7367,1,7),(7415,1,8),(7635,1,9),(7847,1,10),(7932,1,11),(8080,1,12),(3688,2,2),(7479,2,3),(7876,2,4),(7486,2,5),(7376,2,6),(7921,2,7),(7995,2,8),(7671,2,9),(7453,2,10),(7574,2,11),(7404,2,12),(3556,3,3),(7375,3,4),(7967,3,5),(7400,3,6),(7708,3,7),(7991,3,8),(8398,3,9),(7574,3,10),(7907,3,11),(7455,3,12),(91762,3,40),(3333,3,56),(3643,4,4),(8052,4,5),(7729,4,6),(7459,4,7),(7659,4,8),(8230,4,9),(7751,4,10),(7950,4,11),(7778,4,12),(3679,5,5),(7767,5,6),(7926,5,7),(7624,5,8),(7307,5,9),(7689,5,10),(7397,5,11),(7726,5,12),(3568,6,6),(7816,6,7),(8246,6,8),(7983,6,9),(7455,6,10),(7922,6,11),(7141,6,12),(3739,7,7),(7595,7,8),(7843,7,9),(7760,7,10),(7857,7,11),(7845,7,12),(3585,8,8),(7400,8,9),(7921,8,10),(7471,8,11),(8187,8,12),(3414,9,9),(7811,9,10),(7312,9,11),(7910,9,12),(3797,10,10),(7735,10,11),(7473,10,12),(3675,11,11),(7834,11,12),(0x28ea8,11,44),(3564,12,12),(0xc7800,12,45),(0x3f0eb,18,35),(0x5acac,18,45),(28363,18,49),(28809,22,40),(76387,22,50),(16237,23,34),(0x1ed49,23,50),(0x97b74,25,34),(4986,28,40),(0x7ae48,29,35),(0x3939d,29,36),(5518,29,39),(0x80bdd,32,36),(0x1dbc8,34,43),(0x2926fd,34,49),(0x11faf7,34,51),(0x102852,34,53),(0xae533,34,59),(0x301e82,35,36),(16500,35,39),(13451,35,40),(0x7f45e,35,44),(0x248e4b,35,47),(0x221cae,35,58),(0x751b6,35,59),(0x2678bf,36,47),(0x2df49e,36,49),(0xcbc2e,36,50),(0x523859,36,54),(0x3a7689,36,58),(0x2bb5a,37,45),(5974,39,45),(14011,39,47),(9315,39,58),(27872,40,43),(20069,40,44),(670,40,47),(27728,40,54),(0x200c42,43,44),(0x141832,43,56),(0x134b94,44,45),(0xd0927,44,48),(1282,44,52),(0x2c2ef,45,45),(0x68e7b,45,48),(0x2ee06,45,49),(0xd0a39,45,51),(0x662a0,45,52),(0x3030e,45,58),(0x78e7f,48,48),(0x34b2d,48,49),(52724,48,50),(0x2f37c,48,54),(0xe18cd,48,56),(0xe8b56,49,51),(0xe1807,49,53),(0x2d712,49,56),(0x1e5c63,50,51),(0x3ed3b,50,59),(0xd342d,51,54),(18624,51,56),(0x1168ab,51,58),(0x10c216,52,54),(0x8a144,53,56),(0x493a4,56,56),(0xf59af,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(55370,![1,-2,0,-2,-2,3,3,3,1,-2,1,-4,-3]),(5707,![1,3,-2,-4,0,1,-4,1,4,3,-2,1,-4]),(279,![13,31,-25,-36,-4,7,-40,8,37,35,-18,14,-38]),(8215,![0,4,-2,2,4,-4,0,2,0,-4,-1,-3,-1]),(424,![3,-40,23,-17,-37,35,4,-23,-2,38,6,27,10]),(810,![2,-39,7,40,13,7,-24,0,33,-29,-1,28,-32])]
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
theorem conclusion : AffineWireTree.Solves t2240 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2240

namespace W113Vega13.C00.N2241
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2241.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1dc45,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020535053205310530052e0220041d0219020d0f13]⟩,⟨2,0x2b8be,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,81823,0x100101211000,[.raw 2 0x37ddd7f 28 0x13a0219387d31322e192c032a022964243222281d6e160a1502ac17]⟩,⟨2,36717,0x110101021001,[.raw 2 0x35ddf7d 27 0x13602053905370f322331052e142d052c061d081a021904103217]⟩,⟨2,0x2fd8b,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013302]⟩,⟨2,0x1c612,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013602]⟩,⟨2,13733,0x110110001120,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩,⟨2,0x22743,0x210110001110,[.raw 2 0x3dd7f57 6 0x13202013402]⟩,⟨2,56678,0x1011010200111,[.raw 2 0x1d77fd5 28 0x19387d31322e192c032a022964243222281d6e160a1502ac17013a02]⟩,⟨2,44851,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,12563,0x111011020011,[.raw 2 0x3575ff5 23 0x535053205310530052e0220041d0219020d0f13012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2241.length) := [(7313,0,0),(15951,0,1),(15102,0,2),(14956,0,3),(15432,0,4),(15331,0,5),(16551,0,6),(15239,0,7),(16188,0,8),(16102,0,9),(15166,0,10),(16356,0,11),(15151,0,12),(7590,1,1),(15611,1,2),(15423,1,3),(15337,1,4),(16153,1,5),(15478,1,6),(15738,1,7),(15480,1,8),(15339,1,9),(15905,1,10),(14741,1,11),(15370,1,12),(7599,2,2),(15526,2,3),(15562,2,4),(15572,2,5),(15853,2,6),(15451,2,7),(15726,2,8),(16007,2,9),(15338,2,10),(15930,2,11),(15641,2,12),(0x779e7,2,56),(7632,3,3),(15026,3,4),(15751,3,5),(16357,3,6),(15345,3,7),(16011,3,8),(15973,3,9),(15534,3,10),(16002,3,11),(15195,3,12),(0x10ff0b,3,49),(0x190c2c,3,56),(7547,4,4),(15977,4,5),(16193,4,6),(15469,4,7),(15945,4,8),(15507,4,9),(15876,4,10),(15270,4,11),(14895,4,12),(7458,5,5),(15208,5,6),(15525,5,7),(15364,5,8),(15590,5,9),(15132,5,10),(16057,5,11),(15972,5,12),(7129,6,6),(15872,6,7),(14782,6,8),(15018,6,9),(15649,6,10),(15195,6,11),(16292,6,12),(7775,7,7),(15765,7,8),(15620,7,9),(15449,7,10),(15689,7,11),(15442,7,12),(7573,8,8),(15123,8,9),(15657,8,10),(15279,8,11),(15936,8,12),(7718,9,9),(15752,9,10),(15335,9,11),(15812,9,12),(7561,10,10),(16142,10,11),(15763,10,12),(3590,10,42),(0xfc020,10,55),(7502,11,11),(15605,11,12),(0x43aa9,11,45),(7541,12,12),(0xd21de,12,35),(0xffa14,12,45),(0x30662,13,48),(64555,13,58),(360,14,40),(0x3dd9d,14,45),(0x9894f,14,54),(0x4fd2e,14,58),(0x5709d,18,35),(56100,18,45),(0x39759,18,49),(54197,18,54),(0x2a37d,22,36),(19627,22,40),(6800,22,42),(0x5dbcf,22,50),(0x56502,23,34),(0x2d772,24,54),(0x46b3a,24,58),(0x8593b,29,36),(2936,29,39),(92760,29,45),(0x35d09,29,51),(0x42a58,29,55),(0x633f0,29,58),(332,31,40),(0x6b027,34,44),(0x2cdb6,34,47),(0x6bb80,34,51),(0x54959,34,55),(0x13d276,35,36),(0x539a3,35,56),(0x1ac341,36,46),(0x3839d9,36,47),(0x732a51,36,49),(0xb7b6a,36,50),(0xf53df,36,53),(0x4bfb01,36,54),(6091,39,49),(18623,40,43),(41872,40,46),(33167,40,47),(12367,40,53),(50489,40,54),(7547,42,54),(52635,43,44),(0x92bb1,43,56),(0x5fbc8,43,58),(0x63518,44,44),(0x4e1d0,44,48),(0x47732,44,49),(0x3d693,44,56),(0x15c74f,44,58),(0xa6c57,45,48),(0x4f43f,45,51),(0x19ec7,45,52),(0x1b600,45,55),(0x3f20b,45,56),(0x77e33,46,56),(29245,47,49),(66703,47,56),(0x3b47b,48,48),(0x49774,48,58),(0x252bc0,49,51),(0x284cd2,50,51),(0x5e3c8,50,58),(0x1baf8,51,56),(0xfb931,54,58),(0x8357a,55,56),(0x6fd34,56,56),(0x6ea65,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(448,![16,-33,13,-10,-35,40,17,4,7,-6,31,-34,-25]),(443,![1,-35,17,38,-19,5,0,-20,-10,40,5,36,16]),(1458,![35,-7,14,23,13,-3,-40,10,-24,-19,9,-20,19])]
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
theorem conclusion : AffineWireTree.Solves t2241 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2241

namespace W113Vega13.C00.N2243
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2243
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2243.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2180aa112f2aaa26,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x7a8b35a71529f8d6,0x1001120111000,[.raw 2 0x1f5f57f 8 0x138020c04012e02]⟩,⟨2,0xb6c51e4f59c42438,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x8431cd5ec3ae7856,0x1000100121100,[.raw 2 0x1fdf75f 28 0x12c02323819350f31412e14230a20021e1a1d021c0c1a260d019117]⟩,⟨2,0x395323efd83c86ba,0x101101211000,[.raw 2 0x375dd7f 14 0x1380134012f0601390137012e06]⟩,⟨2,0x76e538d73f038c24,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x38c8605d98f5d0fa,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x58fa9da929eee472,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013602]⟩,⟨2,0x24f889a6091a8064,0x1010010200111,[.raw 2 0x1df7fd5 14 0x1390137012e0601380134012f06]⟩,⟨2,0x17e783d2cc31912,0x210110001110,[.raw 2 0x3dd7f57 6 0x13202013402]⟩,⟨2,0x4d470f186b142c2a,0x110110001120,[.raw 2 0x35d7f5f 10 0x1320201370136012d06]⟩,⟨2,0xec64af6cbca554e,0x110021000111,[.raw 2 0x35fdfd5 8 0x12e020138020c04]⟩,⟨2,0x119299e37a8b7e0,0x1001001110021,[.raw 2 0x1f7d5fd 10 0x1370136012d06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2243.length) := [(0x40a319653dcfb3aa,12,43),(0xe6f9571f1a368f14,12,45),(0x1fbf8b5adf57ac854,12,53),(0x31b3ab4c2ff110dd0,13,51),(0x13447015782f69580,13,52),(0x15680969ffcc63eae,13,57),(0xf5c5ad514dc57850,14,34),(0x21748ecf3d2a7663c,14,35),(0x1958a1fdfd0b7ea3a,14,51),(0x7312bb2b25f8714,16,44),(0x225324f453032da2,16,47),(0x151d949a452847026,16,54),(0x1e7508b41108c3e74,18,35),(0x5d93c452b8690fbc,18,43),(0x153a8307f113c2d6,18,45),(0xf356e072a24ff282,18,46),(0x263463f37ffeba77c,18,49),(0xe4807f123770b8e4,18,54),(0x930e32935b127376,19,43),(0x70272ae69eb5e5e,21,42),(0x30e96c2593b796e,21,57),(0x1373f5d7242d6a6d0,22,34),(0x1ae83ba5bd6f0f3f0,22,36),(0x109dd8a9d05b22dd8,22,55),(0xcb55ecd0bbbb6f58,22,57),(0x68ab2384556a2e2e,23,43),(0xb252547b0d6555cc,24,43),(0x2bb4619bb9431af2,25,44),(0x25d4c79cfb3247cc,25,57),(0x5239824092e9743e,26,50),(0xe48689886fc9508,28,57),(0x1417f1c672533be,29,39),(0x547fb58ca89985c,29,42),(0x11dc6df5777441de2,29,43),(0xc414746210a146b2,29,45),(0x47e48797d894d346,29,52),(0x2f5bf2fe6e5cbcba,29,57),(0x1ba9d69bddb97d2ac,32,36),(0x7b39dfad38196bba,32,57),(0xb34e248699f0b8c4,33,50),(0x2f56a0484599715c8,33,57),(0x630797fb07f25d96,35,39),(0x1f530846c258900c,35,42),(0x456baf6d246602898,35,44),(0x3affa94b3a19fc364,35,50),(0x79a86f216a263be8c,36,47),(0x8266b7f8c04319a12,36,54),(0x33bf8c171e99f71e,39,47),(0x15c73be0a91fc14f,40,47),(0x2a3ce85b90ebb0f,40,54),(0x7ed4016a8527779,42,49),(0x3b34bba374c79c62,42,56),(0x4cebceb36dead9ac2,43,44),(0x4835f1eb374e5a628,43,51),(0x26ae0919098ff656,43,55),(0x767b303b19d02c,44,50),(0x654670b9df46ce125,44,51),(0x576464a17f820064,44,56),(0x2a50846914146ecef,45,45),(0x19f5c6dc66bbd797c,45,50),(0x10da03f3bfb00b6dd,46,47),(0x307552ddf5e750bcd,46,51),(0x2eb61d2e715886b1,46,55),(0xbfa1ae6470e926b0,47,49),(0xb7c9da77073419b4,47,56),(0xe632713f1d996b2d,48,48),(0x1716d41fab9cf1bdf,48,53),(0x123ffc600f254a2b2,48,54),(0x4410084f8057f7502,48,57),(0x279b1333df301d1f,49,51),(0x287bcca8d8a34457b,49,55),(0x7e3c35e486510d960,49,57),(0x868dae7c2266218a,50,51),(0xdcb32ed1e1c86b9a,50,54),(0x3d21c7a29ba1cb0b,52,52),(0x47804e030422077bc,52,54),(0x78037f7c4eb9a7c4,55,55),(0x3f0a3cd89076ff004,56,56),(0x213231655e5c010c3,56,57)]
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
theorem conclusion : AffineWireTree.Solves t2243 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2243

namespace W113Vega13.C00.N2246
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2246
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2246.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0xadbf42573ed454ed9dc22,0x110101021001,[.raw 2 0x35ddf7d 23 0x1360205370a3214310a2d0221021d021a021902101913]⟩,⟨2,0x18067bed177e1abbd9e0f2,0x210101011001,[.raw 2 0x3dddd7d 27 0x136025f3b143919372d3305322d31192d012a081d1010260e7317]⟩,⟨2,0x613445f52cdd204ef6a88,0x1001120111000,[.raw 2 0x1f5f57f 8 0x138020c04012e02]⟩,⟨2,0x7c30fb4b03e328bd2711c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13a02012e02]⟩,⟨2,0x3fa1a1fa0bede7a75dff38,0x1000100211100,[.raw 2 0x1fdfd5f 36 0x12c027d3b02933803f43502932e182a0b2909b023141e6e1d141c141914161e1508cc1b]⟩,⟨2,0x2cd1b646b3dfb8e45c2804,0x110101010021,[.raw 2 0x35dddfd 23 0x53b05360a2e052d052c1424061d0216020d1413013302]⟩,⟨2,0x47c6601c793021ea8727c,0x1200100110100,[.raw 2 0x1fdf5df 19 0xf3b05310a2c0a24021d0215060e0a0f013502]⟩,⟨2,0x56f284c78f652927aa8b12,0x200100111000,[.raw 2 0x3fdf57f 22 0x13b02022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x19b237fe58aa3bfe0e9ea0,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0xf296bf55b3cebd2c55b9e,0x100101211000,[.raw 2 0x37ddd7f 21 0x13b02060405310a240a22021d04160215020e0f0f]⟩,⟨2,0xbeb67cc199811535cb322,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x1ed1308aec08484c47990e,0x1120111000,[.raw 2 0x3f5f57f 8 0x13802012e020c04]⟩,⟨2,0x3d7eb1f3fcd0267b4c8c10,0x100100211000,[.raw 2 0x37dfd7f 22 0x13b02012a01290128012701261421141a461501af11]⟩,⟨2,0x2192b2c37045a986a91ce8,0x110121100,[.raw 2 0x3fd775f 25 0x138012e012c06053b0536052d052c021d0216040e020d0a11]⟩,⟨2,0xec98aefb3b10d0d81f3e,0x1110001020111,[.raw 2 0x15fdfd5 23 0x53b05360a2e052d0f2c021d0216040e020d0a13013802]⟩,⟨2,0x15b6756d57a14fbec951de,0x110101020011,[.raw 2 0x35ddff5 25 0x53b05360a2e052d052c1424061d0216020d14130131020304]⟩,⟨2,0x1cac7ce0254b6a3d4fdcfe,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013602]⟩,⟨2,0x1d51b418cf0ae4ded5faec,0x1001010101120,[.raw 2 0x1f7775f 23 0x13302053b05360a2e052d052c1424061d0216020d1413]⟩,⟨2,0x2c96c23fce27a8cb55580,0x1001010100112,[.raw 2 0x1f777d7 6 0x13702013602]⟩,⟨2,0x110b10f976ae0d9e46aa9a,0x1001020110100,[.raw 2 0x1f7f5df 8 0x131020135022404]⟩,⟨2,0x5742b2744ce25dd74ecda,0x110110001120,[.raw 2 0x35d7f5f 10 0x13202013a012e012d06]⟩,⟨2,0x215a67cd10a2eefa684cb2,0x111011200011,[.raw 2 0x3575ff5 36 0x7d3b02933803f43502932e182a0b2909b023141e6e1d141c141914161e1508cc1b012c02]⟩,⟨2,0x2c62a6a6313fc535aa3f10,0x210101001110,[.raw 2 0x3dddf57 19 0x12f020f3b05310a300a24021d0215060e0a0f]⟩,⟨2,0x1e499303b621d472c96e0,0x1001010200111,[.raw 2 0x1f77fd5 31 0x13702643b19387d36192e642d03280227322432232820141e01c80a02ac19]⟩,⟨2,0xde908bda448f8b26be5cc,0x1111001020011,[.raw 2 0x157dff5 25 0x53b0536052d052c021d0216040e020d0a110138012e012c06]⟩,⟨2,0x84ea25af9c9831e5c86,0x1001010100211,[.raw 2 0x1f777f5 10 0x1370201360131012f06]⟩,⟨2,0x83c92285daeea4572562e,0x1201010110001,[.raw 2 0x1f775fd 19 0xf3b05310a300a24021d0215060e0a0f012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2246.length) := [(0x45a04b314f91bbe311700,10,42),(0x5db5db852e3cba798386ec,13,14),(0x33f145eb5257fe128ac378,13,18),(0x1517d41f2ee3d7383a0d08,13,26),(0x17994e2af3dd479c42a480,13,51),(0x22067493c925b83d167690,14,14),(0x1c7d908efc4f3d16b29294,14,16),(0xb26fb5c5f7aaaa83629a,14,39),(0x14f64b525adfa4aa5760e8,15,31),(0x5cb3f6de8b69c75ec263f6,15,59),(0x26edfa83c7d3a494646678,16,22),(0x1db978f6d472b994cd2914,16,53),(0x3cb361e5c121f2899d9a2c,17,59),(0x50ab54ae9a4d47834aae,18,45),(0x4eaa9fa106205c3039aca,19,45),(0x62a0fa3bdbe895a3f5774c,19,59),(0x24800244fb22df9d0620bc,20,21),(0x1177296a5dc6dc5ba062e8,20,49),(0x2f819e51d780451306e39c,21,21),(0x2333b0c9239733e60ae114,21,23),(0xf3b79c9b1dec7f43ef4a,21,42),(0x593432e6b72c9737590d4,22,22),(0x13796d27c329a23e252db4,22,25),(0x185de116763203a293554,22,39),(0x5b86540d5a78d92ec4fd0,22,40),(0x8a1713c14958153d8d38,22,42),(0x1407eef03dbb4c28a6a668,23,32),(0x11c3bf32f94052b0c58dd8c,23,49),(0x3334ba72d2b510ad32b74,25,25),(0x6707a5db6aed453cc825c,25,28),(0x3ee5678e36c628b51364ac,25,29),(0xc48fe7caa57e629924069a,26,48),(0xc5274c7c0ad0a4534a6752,26,59),(0x718f4bf6765a3142dd4f28,28,36),(0xe687a64a4dc2e6833864c,28,44),(0x150eb3cd9c1865eacd8274,29,29),(0x16f15db44e871fbb6fb1a0,29,33),(0x4d7616bf2d0d03c16786a,29,41),(0x2cb2f9c9ce65a2911bf066,30,59),(0x2dbeed124e73978156d74c,31,31),(0x6176fbc4671e465392ee30,32,36),(0xd28ce814271ad1cee80ce,32,58),(0x238f16dbd0a9fea2aafbde,36,38),(0xc4c1dc79121e2664d374c,38,47),(0x21daf77e001be5b5e1793,38,51),(0x77926c98b119bb175a85f,38,56),(0xc9e812dc5c8e460b0e9ba,38,58),(0x18d56b7ca1363748a5cada,38,59),(0xbbf1b6e5de19e0025c9c0,39,45),(0x978e303f9c7a72af43e4e,39,46),(0x1b79e6b387e591bcf1721,40,47),(0x45eb8517bc086ad31b54b,40,53),(0x1725a27437d96b6a2d9f6c,40,54),(0x4b1cdb760cc04450b43d7,40,56),(0x10e42142ea8655cb242913,41,45),(0xb93eb988084fbcd619a99,41,47),(0x186656e96ccb6c0b1944d9,41,54),(0x5f2e0090b0cc50b7b70b8,41,56),(0x21ce631617247cac54fd3,41,57),(0x7b83c11df814f6a88df51,42,44),(0x5c74ac611b0dbfde69df7,42,46),(0xc6ca98ddc93526c6f653d,42,49),(0x9d75f2ab3b92ecb062f0d,42,54),(0x1b721402843a7bf628d30c,42,56),(0xb0bf16a9f24b1f0fcb811b,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2246 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2246

namespace W113Vega13.C00.N2249
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2249
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2249.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x7d5326cf95a4b67db5c43c,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c02053905350531052e0220021d021b0216020e1413]⟩,⟨2,0xf04c45fd7b3b0af334bc5c,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013b02]⟩,⟨2,0x2f53e1a19d2ab67625b546c,0x1000100121100,[.raw 2 0x1fdf75f 28 0x12c02323819350f31412e14230a20021e1a1d021c0c1a260d019117]⟩,⟨2,0xea35d50de3d3be87d0207c,0x110101021001,[.raw 2 0x35ddf7d 23 0x1360205370a3214310a2d0221021d021a021902101913]⟩,⟨2,0x1146556aad008169887bb64,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013302]⟩,⟨2,0x132a6d7083bdafe9c6a8c34,0x1110020000111,[.raw 2 0x15fffd5 8 0x13d020138020604]⟩,⟨2,0x222a3a19ee9f2635276b87c,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13d0201380134012f06]⟩,⟨2,0x1840f75801ff3f9a85a8328,0x1001010110021,[.raw 2 0x1f775fd 21 0xf3d053a0a38052d0a22021d021a06191911012f02]⟩,⟨2,0xa81adcb4f8e45fac2f4cdc,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x189c964ab0ee53fb929fc4c,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0xd2488ef56f5c75eb6c1c14,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013602]⟩,⟨2,0x27fcd22ccefe69a0b238880,0x1001010101120,[.raw 2 0x1f7775f 23 0x133020a3d05380f360a2e0f2d1e240a220221081d2313]⟩,⟨2,0xb758015b60772676284980,0x1110010000121,[.raw 2 0x15f7fdd 14 0x13d02013801370136012f012d0a]⟩,⟨2,0x735f4ab7387ef86bc43aac,0x1201001110001,[.raw 2 0x1f7d5fd 6 0x13402013202]⟩,⟨2,0x2b71390ed020d0e7a0e104,0x210110001110,[.raw 2 0x3dd7f57 6 0x13202013402]⟩,⟨2,0x5a59b8499f9cc0a73f16b4,0x1111001020011,[.raw 2 0x157dff5 16 0x13d0136012d0209080138012e012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2249.length) := [(0x565ec5d14d7a3dddc1e628,10,42),(0x41bc080992fd5a8768ff4,14,39),(0x9d2ddc567b07edea018200,16,60),(0x3246c0b9528e7bc15cccf48,17,44),(0x1e7076380fcb27a84af6ae0,17,45),(0x45749b097adeadc55797e8c,18,61),(0x1581abe2f9d9cc76991883c,19,45),(0x22edad5d3ae5e4b07b98980,20,35),(0x29e47c570a4cb0dfbcd5b8,20,46),(0x54fafc2cd5630fec089ebdc,20,56),(0x2f5b590e970efb2701c9c8c,20,57),(0x80830ab8abbefd1ec72c8,21,39),(0x1d6dc17a1802bc5a260430,21,40),(0x56f57886281f461df00cc38,22,35),(0x26de066d1bbbdcc0629298,22,39),(0x41f36481973d4bc690e504,22,40),(0x25143e1616f4bf928f6a98,22,45),(0x2002e74e522034f8b22f10c,22,48),(0x3abe3e560c107ee39827c0,23,56),(0xd1bef6c581afb6b8a6fc14,24,44),(0x181768b0ec9847da0f42f14,24,56),(0x27e42fb628a4b83a5d339c8,26,44),(0x75644711565ca2dd15eeec4,26,45),(0x1cfff8eb68c4f57d77e25a4,26,56),(0xb010bd1e1192141b39714f0,26,61),(0x7eaef9208966d2d30f205c,27,56),(0x48ec4db1ffa8916464f50b4,28,56),(0x972768fb54c4ad7a06f978,29,29),(0x186cca11fd2aa798f31120,29,39),(0x250c2067250c5f0f09eb30,29,41),(0x1eafdd87fc685e774f36d4,29,43),(0x43da6d3efb1a5c3331d3f40,29,52),(0x27236a1b77eaf95c9ddca20,29,53),(0x2b3db6e4cb83e0ea7ea88c,29,56),(0x1faa428d8796202dd2288c,29,57),(0x3c55d5119b485b0a47006a0,31,36),(0x2c6db2b54adc6d345bd66c0,31,44),(0x127d8ac82841975dd7a4c04,31,50),(0x315cef82cb2316ff2aa9194,31,61),(0xf82602561f6153e3c27fac,33,56),(0x92805bffd8cc209c1538dc,34,57),(0x20c13a193398480a5d6aaa8,35,38),(0x9f4b3883030b200f4a24bc,35,39),(0x21a14d84c6150f5d57a7d8,35,42),(0xb8e8d9186adc6f808ed2204,35,58),(0x22ee4eb7189763f81f813ac,36,38),(0x2b0929a6aa9e247c89ca2ac0,36,59),(0x3e3855b1b5154daaac3ce,37,42),(0x83aa34aa0a56c201860fc,38,44),(0x99b6c466cc2e40e9b9b59a,38,58),(0x7e1bb4be0c9b21705e7a90,39,46),(0xf4b5b052d9736a4cfa1052,39,47),(0xddcfb800bedf7757a1977a,39,49),(0x55c2a846605cc7d075c3e2,39,57),(0x9a7eeb69f83f11934ac7f2,39,60),(0x60ec03abdc7fc8579dd244,40,54),(0xb44b31f892090a53a02152,40,57),(0x253a8d7247ad99758e19f4,41,56),(0x5b4e82f312e150edc5c9be,42,45),(0x255025aea101317f94766c,42,49),(0x62911ce8a83887c8b1de04,42,56),(0x76645ea479a573e1847875e,43,43),(0x61fd0dcea6a3e4c480e82a6,43,44),(0x1a764ff55cca4a844a6eda,43,58),(0x1498419fccff09eeea52b2e,44,48),(0xa5233b5e13fb545c9d67b64,44,51),(0x566e433c6eb8bcc02b099f2,45,57),(0x2da163e40867a7eae84706b,47,47),(0xc3e9cd7af5851e3fc499ccb,48,48),(0x4e7dd5f85083787c3b971c8,49,58),(0x1d7ca6aa9c7715c2287bd69,51,51),(0xe5dad30a0ec37404192c8b,54,54),(0x19194d63f86ecc7c3b18e56,55,61),(0x40d0698098da15333ac8500,57,61),(0x52ebc08b8dcdb333d1dfc2,60,61),(0x792df959f51da308aec512c,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2249 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2249

namespace W113Vega13.C00.N2250
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2250
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2250.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1b0cb5831df5b66eaa56,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13d020c04012e02]⟩,⟨2,0x33db920dcb4c90a534d8,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c02053905350531052e0220021d021b0216020e1413]⟩,⟨2,0x882731a67f48fe98e2ce,0x1000100121100,[.raw 2 0x1fdf75f 28 0x12c02323819350f31412e14230a20021e1a1d021c0c1a260d019117]⟩,⟨2,0x225293b13d499e2f762,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013b02]⟩,⟨2,0x71c33a00cbbee1059d1e,0x1102111000,[.raw 2 0x3f5f57f 8 0x13d02012e020c04]⟩,⟨2,0x290b2b877fe7e1add2c4,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013302]⟩,⟨2,0x6b92236699ff6659e48,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x3b7642d101e92ead2f98,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013602]⟩,⟨2,0x41e7587a25dc32fe03c,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013d02]⟩,⟨2,0x9bc5bb1f6019f0e8df2,0x1201001110001,[.raw 2 0x1f7d5fd 6 0x13402013202]⟩,⟨2,0x46fa85a0d2c03bec6d8,0x110110001120,[.raw 2 0x35d7f5f 10 0x1320201370136012d06]⟩,⟨2,0xa870ab70ee1018aa06c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013d02]⟩,⟨2,0x1cc4b0b893eb3e61bdca,0x210110001110,[.raw 2 0x3dd7f57 6 0x13202013402]⟩,⟨2,0x966e8076661bb14bca,0x111011000211,[.raw 2 0x3575ff5 23 0x53905350531052e0220021d021b0216020e1413012c02]⟩,⟨2,0xc5e4b2a0b9f62192adc,0x111011200011,[.raw 2 0x3575ff5 27 0x1af38029335642e0e2a0629322406d223141f461d04d813012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2250.length) := [(0x6201ccba401e5094815a,3,44),(0x7937f87396c14a7204c4,10,51),(0x1041c0bcef38f6214da9e,13,45),(0xf0d23dd7121e56af49ac,13,48),(0x5e3d09724bacbc0e394c,16,50),(0x52e09f3160b3ec3ee8c4,18,44),(0x1c1db28dfc16e0bf06ea,18,50),(0x539e59384de021d39d52,18,54),(0xdb500faa4072bf39de8,20,35),(0x33f823af42c666f61670,22,34),(0x11fe86c1452d5ca337a,22,39),(0x3a1a74d61f9907133fee,22,56),(0x1977cffed7e6da7e35e4,25,34),(0x39ac7e2f01fe982e3ac,25,56),(0x995d8a94ef8034c01c18,26,34),(0x6f585d00aee127ccf1b4,27,36),(0xcdf76dd1772177021d08,28,34),(0x5bcaeff70b3597bebe9c,29,34),(0x1103d4fafb3853be62398,29,35),(0x18dafc0827f57b67bda54,29,36),(0x8327b2643715bcd78c6,29,39),(0x65578f7b8c860ea5cca4,29,45),(0x6d5a692eed2e782cb0e8,29,52),(0x4451d8bcf85f73411706,29,53),(0x503be76205330875e49e,31,44),(0x18a40c19b87c67a1496a4,32,36),(0x8fb34b38ab0366ba66d0,32,44),(0x196216a665e1170980580,33,36),(0x2cff83025ddf590ca04c,34,45),(0x2f0f190451ad598a06b60,34,56),(0x191141d126f3c0b7e59f0,34,57),(0x1e3ffa76f32d59ba53ad0,34,61),(0x2d9168a4b097429bbec4,35,38),(0x3a90957224571620dbf0,35,39),(0xaef93e28ada2b147158,35,40),(0x8f1eb76bd940efafafb10,35,58),(0x991ea1851e14733a8a2,36,38),(0xbb3a463cd06013cc2ad8,36,46),(0x1441668301a5ef2997582,36,49),(0x20b8fa5543c83054f2b8e,36,54),(0x6f8e3ecfa674c0226f5d6,36,56),(0x1c3dec1f0f9d7bb815216,36,59),(0xfa61c6dfd8e3d5b131fa,36,60),(0x661a95f7b4c852aea3c,39,47),(0x192e73b275480ac96d61,39,49),(0x1d74878f60203dc0998,39,61),(0x2817e6b75b8f29d8b02,40,43),(0x9513948548847d21dc9,40,46),(0x1917d8e9c86f8ab7a551,40,54),(0x3db4700d0b2eab8774a,40,56),(0x38fe23ac313c28889e5,40,57),(0xb7db15dd3d877e91ab3,40,60),(0x13559c0554a24c9d176,40,61),(0x2990db6369da7e5bd13,42,49),(0x1a093e3ece269dd235e,42,61),(0x1100e994af99194bb968f,43,44),(0xd41ee90aaf31caf77703,43,45),(0x47ca26f8b074422aa772,43,54),(0x1636ac7785567f89faeb5,44,44),(0x22632e9f912b737aa0101,44,48),(0x22e056dc45e65aeb3dfdd,44,51),(0x77c4255cfe43b867fd0,45,45),(0x2020c81953becbe8a5e8b,45,48),(0x196333d538497cccb5ac7,45,50),(0xaf337de344ccf07200c9,45,51),(0x640c8b994d2940e54ce,45,60),(0x1baf60e430dd60822b8ee,48,50),(0x1062ff15bdb287d9c4b4a,48,54),(0x4a12284a5a5d3490b46e,49,55),(0x14e2b61a3383a49a55a6a,49,58),(0xca28565d64b5eaa215a1,50,50),(0x67b0333cd75c21f7d80c,50,53),(0x1cfc2ab6c3c004a739079,53,56),(0x52eb681dc89bb41ba729,54,54),(0x9ccb69762b407261b8e7,56,56),(0x208e70c6405ceaec3d0f4,61,61)]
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
theorem conclusion : AffineWireTree.Solves t2250 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2250

namespace W113Vega13.C00.N2251
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2251
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2251.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1a73d902f583446a6d31a6,0x110101021001,[.raw 2 0x35ddf7d 23 0x1360205370a3214310a2d0221021d021a021902101913]⟩,⟨2,0x17251274302da107941f1a,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013302]⟩,⟨2,0x32079d9ebc9ba999aa258,0x110101011002,[.raw 2 0x35ddd7f 6 0x13602013702]⟩,⟨2,0x5051a7137b28df9fdfc24c,0x1000100121100,[.raw 2 0x1fdf75f 28 0x12c02323819350f31412e14230a20021e1a1d021c0c1a260d019117]⟩,⟨2,0x12589f118bdad4021e4978,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c02053905350531052e0220021d021b0216020e1413]⟩,⟨2,0xf6b45517ff520b66242d6,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013b02]⟩,⟨2,0xbf6734427db008ca11c48,0x1001120111000,[.raw 2 0x1f5f57f 8 0x138020c04012e02]⟩,⟨2,0x1cb3c5ca3f48adb10ae6ee,0x100102111000,[.raw 2 0x37df57f 10 0x13c0136013306013b02]⟩,⟨2,0xbe50c6bce5cd2f6852b16,0x100101210000,[.raw 2 0x37dddff 22 0x13c02012a01290128012701261421141a461601af11]⟩,⟨2,0xf60397e4acb85615ed710,0x100102110000,[.raw 2 0x37df5ff 10 0x13c02013b0136013306]⟩,⟨2,0x11eea72a8c24a3fa841948,0x1120111000,[.raw 2 0x3f5f57f 8 0x13802012e020c04]⟩,⟨2,0x21c031529cb1123247472c,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013602]⟩,⟨2,0x1b0a02063b1dbc8bb2a218,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0xcd28451b7d0f0385b7348,0x100101210001,[.raw 2 0x37dddfd 12 0x13c013a012e060133020a04]⟩,⟨2,0xa27e37ead256a6cfb69c2,0x110120001110,[.raw 2 0x35dff57 10 0x13202013c013b013006]⟩,⟨2,0x55d587e5b66c303c0b882,0x100201110000,[.raw 2 0x37fd5ff 10 0x13c02013b013a013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2251.length) := [(0x594f191f1e5bb76db2a3c,10,39),(0x236c4b2d077c2aee86e1d4,13,13),(0x1720cef620197d506b8fc4,13,18),(0x5fed522854f6ef247e3e44,13,48),(0x2cb360ff4f7b1b3f82df10,13,50),(0xbddbc20e9dc24d0583308e,13,51),(0x12720cce113e05411ab450,14,14),(0x32d6fed894ef85d16380e6,14,44),(0x6fab61740f5d1976a334f4,15,47),(0x17acaaf2394ba97fd2f672,16,43),(0x853db81ff89031035daea,16,45),(0xbade7acaf1e98c652badc,16,47),(0x2e386eb6a8c85f769d2d44,16,49),(0x19900bb064732fa590a40e,16,53),(0x1ef5d6382a598f960a6758,16,54),(0xcc741b42c57e0f23c5d86,17,44),(0x338b39651a991e9d5e788e,17,50),(0x27e445ef769eefdb6dc938,18,43),(0x3d006b77b7cd0418532bb0,18,50),(0x15d22111692c4a0cfe780a,19,45),(0xde29f372e2839bf4745ec,20,22),(0x848c38298b6d2e2843a83e,20,56),(0x1397997daec08646b47320,22,22),(0x28cd1034742b3da42d1e,22,40),(0x2fabda7f63dadf61333e2,22,42),(0x94c67e2375c91199609b4,22,58),(0x5927f008e2f9d74e67d78,24,34),(0x313e0be7d0a62f67c724,25,29),(0x58673ddcbb337951db3ff6,25,60),(0xc911bcc6b141daa75438e0,26,44),(0x9473ce0a97f6096d5dabb6,26,50),(0x4211316e0429e008bd4152,26,58),(0x90c29fc3750ca9e3a9e6d6,26,60),(0x6933f2678cafc7eae5cb90,27,60),(0x227f13b754a3d9e24a200,29,29),(0xe81893344fc1f9e1c09ef4,29,36),(0xe7c244fe4a57601a8ca6,29,39),(0x4826ab1a67a820826b4676,29,45),(0xbb9c6d2faebf4bd6de2c6a,29,53),(0x95aaad1fa43068f802164,29,56),(0x3e4a6e4fd761351495a376,29,58),(0x21b091849553e40d823ee0,29,60),(0x1813ee20989f96ef0c7b368,32,36),(0x51ef8170a5b831ab917e4a,32,44),(0x99178a73059bc77df4121e,32,58),(0x25e88f3eee7f1b62c5f306,33,60),(0x24e5ed6663ee74765b8c,35,39),(0x11120ecaf0f2f9cb327584,35,40),(0x7ba3812aa8fcf1d8b6647c,36,46),(0x2e6b604ec0778f27005938,36,56),(0xec5b1c98232e603f6f0ac,38,60),(0x222dc21375978f34983d7,39,45),(0x823b6191beeccd2e72bd9,39,47),(0xa822372ad1e774662b23a,39,49),(0x65750fe8cc3ff69febe31,40,46),(0x186b9f9cea3710de048cc1,40,54),(0x53ca7a6bf6c4f290bffc4,41,54),(0x5fc6beff434369f79a279,41,56),(0xf08f14c7e1b6f977a97d,42,54),(0x514ecc9ca9c6fe3ea3487,42,56),(0x6a241b7f18133653c9e45,42,59),(0x29202433c105accb364ddd,43,44),(0x25c56d597686bb6af703cb,43,45),(0xec4fac86f6ef2779d58b2,43,51),(0x5784f0940c4f62f3f756da,43,58),(0xe28df51221521ced2c5bcd,44,53),(0x325fb21319888439ab0912,45,45),(0x251ae61c23b6579e36f23d,45,51),(0xf3ddc90c9d8df04882b5fc,48,48),(0x20e7b97fdf33eebefb88da8,49,58),(0x4bfa505d40eb496c89dfde,50,50),(0x72a00b25411d0feb598a8e,50,51),(0x4e8f10787fc2c783a39f8c,50,53),(0x769b6ca74285ee2f06a5ca,50,56),(0x61e71abc1cca84dc76323a,56,56),(0x7465366d46a64c6001aa4c,56,60)]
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
theorem conclusion : AffineWireTree.Solves t2251 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2251

namespace W113Vega13.C00.N2253
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2253
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2253.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2a7bb,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x3be50,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013302]⟩,⟨2,49311,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02053a0538052e021d021c021a040d0f0f]⟩,⟨2,38342,0x110101021001,[.raw 2 0x35ddf7d 27 0x136020a3a0537053214310a2d052c061d061a0219021804102317]⟩,⟨2,0x29acf,0x1001010101120,[.raw 2 0x1f7775f 25 0x13302053b053a0a36052e052d052c14240a22081d02191915]⟩,⟨2,7726,0x110101020110,[.raw 2 0x35ddfd7 21 0x503a192d372c012a1421201d0a180a0f6911013002]⟩,⟨2,3199,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,39030,0x210110001110,[.raw 2 0x3dd7f57 6 0x13202013402]⟩,⟨2,0x26f3f,0x110110001120,[.raw 2 0x35d7f5f 10 0x1320201370136012d06]⟩,⟨2,0x1b8a0,0x111011000211,[.raw 2 0x3575ff5 27 0xa3a0a3905350a31052e0221021d041c041b0416040e2817012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2253.length) := [(2319,0,0),(2399,0,1),(2520,0,2),(3398,0,3),(3423,0,4),(5269,0,5),(2368,0,6),(4059,0,7),(4296,0,8),(4114,0,9),(3896,0,10),(2678,0,11),(2797,0,12),(0x47753,0,52),(2090,1,1),(4062,1,2),(2602,1,3),(3628,1,4),(3131,1,5),(4653,1,6),(3829,1,7),(2291,1,8),(3771,1,9),(2723,1,10),(2959,1,11),(4629,1,12),(1960,2,2),(1583,2,3),(3461,2,4),(3958,2,5),(4918,2,6),(3179,2,7),(2734,2,8),(4000,2,9),(2739,2,10),(2726,2,11),(3922,2,12),(1083,3,3),(5253,3,4),(4585,3,5),(3301,3,6),(3722,3,7),(3829,3,8),(5424,3,9),(2261,3,10),(2848,3,11),(2191,3,12),(40739,3,34),(1605,4,4),(2626,4,5),(2264,4,6),(4338,4,7),(4682,4,8),(3537,4,9),(4025,4,10),(4221,4,11),(3344,4,12),(1994,5,5),(3034,5,6),(2989,5,7),(3778,5,8),(2469,5,9),(4968,5,10),(4134,5,11),(3604,5,12),(1846,6,6),(3317,6,7),(4369,6,8),(2378,6,9),(4356,6,10),(3871,6,11),(2983,6,12),(1552,7,7),(3269,7,8),(4125,7,9),(2770,7,10),(3863,7,11),(4163,7,12),(1324,8,8),(3492,8,9),(3356,8,10),(3712,8,11),(3431,8,12),(1279,9,9),(4232,9,10),(4122,9,11),(3643,9,12),(1539,10,10),(3116,10,11),(3216,10,12),(0x3bb24,10,18),(0x8ac8a,10,36),(1496,11,11),(2643,11,12),(1617,12,12),(0xd69c1,12,52),(0xa9b69,14,35),(61311,14,45),(74352,14,48),(86297,14,52),(0x25ec1,18,29),(0x887d2,18,34),(0xa89df,18,44),(0x1abce,18,49),(0xdd38e,18,58),(12471,22,34),(0xff54e,22,36),(25395,22,40),(64511,22,48),(0x2bac9,22,52),(0x6452f,22,58),(73469,22,59),(73128,23,52),(0x78894,29,36),(4288,29,39),(74179,29,51),(0x2bd28,29,52),(0x103171,34,44),(1358,34,47),(0x4b9234,34,51),(0xbc304,34,57),(55433,35,40),(10908,35,42),(98626,35,57),(0x1075e1,36,44),(0x381c3e,36,49),(0x78be1f,36,54),(0x3929d0,36,58),(55020,39,44),(15295,39,45),(20599,39,54),(66242,40,47),(37013,40,51),(9122,40,52),(16030,40,57),(11211,42,45),(0x142b9a,43,44),(0x32d6d,43,45),(0x45ee0,44,45),(0x74502,44,50),(0x15575e,44,51),(0x39bf9,44,53),(0xa7071,44,56),(0x2d233,44,58),(0xdbb70,44,59),(0x109b5c,45,49),(0x1aac9,45,52),(0x3e73e,45,57),(0x1b017,45,58),(0x1f942c,47,58),(0xb67f4,47,59),(0x591f1,48,49),(0xd2ddb,48,52),(0x1b207,51,54),(0x36ae4,51,58),(0xad74e,51,59),(0x23785f,52,54),(0x64ec0,54,55),(0x4ed10,54,57),(0x2048b3,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1253,![19,1,16,15,16,-17,1,9,-40,-33,2,-4,4]),(244,![18,-40,-38,-3,36,15,22,2,-24,30,-24,-9,15]),(246,![36,-9,15,-13,-35,40,2,-25,5,-19,30,0,1]),(1936,![8,25,1,-40,16,6,8,-36,-13,13,-29,2,16]),(59,![40,-20,14,-27,2,2,17,1,-9,-37,10,-18,-8]),(265,![25,3,15,40,-14,-20,2,-16,-4,-15,14,27,34]),(553,![15,33,1,-31,3,1,-14,-6,-17,10,-18,-9,40]),(373,![40,-32,-34,29,27,12,-26,21,-13,23,-10,-13,7]),(669,![25,-1,-32,-26,-11,-3,32,-14,-3,34,12,40,-12]),(1234,![40,-14,22,-25,-14,8,11,-25,6,-34,22,18,-2]),(216,![24,-6,-7,-7,21,-10,21,-9,-32,11,-24,2,40]),(8,![19,-40,-40,11,18,17,0,-2,18,17,6,11,-16])]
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
theorem conclusion : AffineWireTree.Solves t2253 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2253

namespace W113Vega13.C00.N2254
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2254
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2254.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x17cb0459e5682ae1ed3ba,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013302]⟩,⟨2,0x60c9d508091b50e2c367c,0x1102111000,[.raw 2 0x3f5f57f 10 0x13b020304012e020c04]⟩,⟨2,0x9fb39c66c5fa0ee71d1c,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13b02012e020c020306]⟩,⟨2,0x3388b0b94761e922c0b0e,0x1101210000,[.raw 2 0x3f5ddff 12 0x13b02012e0222020c020308]⟩,⟨2,0x11a64be6c7d34f97b4778,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13b02013701360132020c08]⟩,⟨2,0x726b1ff14d7f8fced5ff6,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02053a0538052e021d021c021a040d0f0f]⟩,⟨2,0x332c24c8349a6b2780298,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c020a3a0a3905350a31052e0221021d041c041b0416040e2817]⟩,⟨2,0x13452bfd21807d3d88f3a,0x1000100211100,[.raw 2 0x1fdfd5f 35 0x12c027d3b01e13805bc3502de2e1a2a0e290a94230390221e1e5a1d1e1c1e190ac619]⟩,⟨2,0x6f2b18325342f9ce10c78,0x110101021001,[.raw 2 0x35ddf7d 27 0x136020a3a0537053214310a2d052c061d061a0219021804102317]⟩,⟨2,0x32d9e9332423f69092692,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013602]⟩,⟨2,0xb3b92b18729ef6c18f78,0x110101210001,[.raw 2 0x35dddfd 25 0xf3b0f3a28360f34053128243c22021d0615020e2815013302]⟩,⟨2,0xbf9813889085035c456,0x1001201110000,[.raw 2 0x1f7d5ff 12 0x13b020c0401370136013206]⟩,⟨2,0x251ba633eccbb9a4d4bc6,0x1001120111000,[.raw 2 0x1f5f57f 8 0x138020c04012e02]⟩,⟨2,0x2e1b43fd46170147f02a,0x1110010201111,[.raw 2 0x15f7f55 12 0x12e0222020c020308013b02]⟩,⟨2,0x98a43d881d438e3fc810,0x1110210001111,[.raw 2 0x15f7f55 12 0x13701360132020c08013b02]⟩,⟨2,0x303208d4821a04a843ca,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0xccafb278a2c0ba6a32d4,0x10110201110,[.raw 2 0x3dd7f57 29 0xf3b193a143805360a320a2f052d052c3c241422022112162d19013402]⟩,⟨2,0x723cfa92cce580829a3d4,0x110120001110,[.raw 2 0x35dff57 25 0x132020f3b0a3a053605341930052c142402190215060e1915]⟩,⟨2,0x10c6f5cefb085a8c6fcda,0x111011000211,[.raw 2 0x3575ff5 27 0xa3a0a3905350a31052e0221021d041c041b0416040e2817012c02]⟩,⟨2,0x146bf826adbbf64f93906,0x1101001210001,[.raw 2 0x177ddfd 29 0x134020f3b193a143805360a320a2f052d052c3c241422022112162d19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2254.length) := [(0xdbfb41d51b8dd6722a086,13,45),(0x1080873d6bcac4e609e822,13,48),(0x4f9c52c9ca7a4324c4b80,14,14),(0xa02abfb9ea05c4768e2,14,42),(0x3a35f27765ea95c5a3dc4,15,36),(0x4820a3ebbf5e809fb3188,15,48),(0x1b3daf1d6e48a1fc6fd5e,16,29),(0x74ca153b088d1d12d489c,16,43),(0x18546f7942545ff25a63ae,16,50),(0x5562f9b10e0d2a3971e80,17,34),(0x213141e28eb3b997170b6,18,29),(0x28440af502b9e027ffb268,18,34),(0x67d1ae64257f4c915917c,18,43),(0x5e010da59ebd89a9d6ae6,18,44),(0x36112ecc7d3014def6a1c,18,45),(0x1843f6e12c4d29ecfb1a58,18,49),(0x3e411222f208bd3db89c6,18,52),(0x7b892eafabeea9a005be6,18,58),(0x5755a80c8ce8809096914,19,29),(0x39e36ac3160f1734bc2a8,20,34),(0x1400c6331439143607fb2,20,58),(0x1c36a3a15ed88aa631decc,22,34),(0x14b12228a01ab0d54d1ae,22,40),(0x922a04817f1f19eb584c,22,42),(0x2b424031712f7d0bed1c2,22,49),(0xd5fcb0784089022222936,22,59),(0xa1916e33e4d7b7d1c5510,23,44),(0x12a201bce20c6e52fa6726,23,58),(0xf5dd18e2b3abe79315f64,24,35),(0xc546507929efeae4517e8,24,45),(0x31762bc91f83b802ed63a,24,54),(0x35348d9f8b4cf8e40217e,25,48),(0xe83c982950c13580f63c0,26,34),(0x190590ea12f654f4688d0,29,30),(0x184b657e84d1fd7c656ee6,29,35),(0x216249d312cef2fd1efb28,29,36),(0x8d0d0eacd223093eaa829,29,43),(0x80881b88e1b335745af3c,29,47),(0x8f6158a3744d2377d487f,29,53),(0x3683da6396747f038c0c0,29,54),(0x172eb893b96cdcef5ec516,29,58),(0x1108de8c981f06fe5b6c,31,40),(0x11cc6a66c968dea2f237fa,31,44),(0x24fc8ef7c11d55fe1c1c6,31,54),(0x3cdac04dbe7d9e87f724c,31,59),(0x13721bc1ae01a9616a443e,32,44),(0x703a02235e39c855f7f28,32,50),(0xce653427f50e206e6d890,33,44),(0x6d5c54526ac7ac725fd4,34,42),(0x38941094a61c3208a10e,36,41),(0x713992ff07f8c3ac0c4060,36,49),(0x25582eff6fe89d068d43,38,51),(0x10a7cf86ba44815765910,39,43),(0x31824f6d1e1c2fbbb6ae,39,45),(0x29e3942b0efb3e74bef8,39,51),(0x30a07399a2cfc9d7e9f6,40,46),(0x268c9ccc93276baeb33bc,40,47),(0x50c50a783ca822c7725f3,40,54),(0x18d67940cbfa5aaeaa2d,40,57),(0x1a052d31f292663e5a1f7,40,59),(0xa4d84503eba10640a502,41,48),(0xa8d11125d9ad2404806f,41,54),(0x1b4a031404cb1b330ffe2,42,54),(0x2aa6f053745957ae6a764,42,58),(0x10211afe473e4325fcc23,42,59),(0x2bf84a683656dc67a4dc9,43,44),(0xc93c89bd621f27343058c,43,50),(0xf3921c45df3a2af72b48e,45,51),(0x28d9b9c81ac1f19681829f,49,51),(0x5ee45d0eea06262f1d476,50,50),(0x1996de0374457e4907c679,56,56),(0x222e0a3829d898da2a3b5b,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2254 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2254

namespace W113Vega13.C00.N2258
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2258
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2258.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xd306b92a47d1a0c969a,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x1cc03671527734377378,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1db38d116df116c223bc,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13802012b020604]⟩,⟨2,0x491fa553a83f453b89ac,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020535053205310530052e0220041d0219020d0f13]⟩,⟨2,0xcd1202e125a455b3082,0x110101001120,[.raw 2 0x35ddf5f 23 0x12f0205390a360a30052b0a240a22041d0419020d1413]⟩,⟨2,0x9ebce5f160333613bb2,0x110110001120,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩,⟨2,0x15b28de53d498dc4d03e,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x690d9cfe243327c4d764,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1360205390535053405301e240a230420021d041c1413]⟩,⟨2,0xda952d291ce2640ad14,0x1001010110021,[.raw 2 0x1f775fd 23 0x5390a360a30052b0a240a22041d0419020d1413012f02]⟩,⟨2,0x106f31cb9bd12a68c3ce,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x235c1023392ffbdcdd56,0x210110001110,[.raw 2 0x3dd7f57 6 0x13202013402]⟩,⟨2,0x649b2e571edc5b2d4ca,0x10110201110,[.raw 2 0x3dd7f57 12 0x13701360135022408013402]⟩,⟨2,0x2b1943b97f2d7c61fd4,0x1201001110001,[.raw 2 0x1f7d5fd 6 0x13402013202]⟩,⟨2,0x92368971985a43fb5aa,0x1101001210001,[.raw 2 0x177ddfd 12 0x13402013701360135022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2258.length) := [(0x22b259d30ba048b8aff6,0,40),(0x4c36a1c04e37ff17722,6,40),(0x109fea2408d862c407a0,13,18),(0x49f2cba8c8beebc02802,13,43),(0xa7f4ecadc71b10bf3f04,13,45),(0x3f6ec43edeb6200615a6,13,57),(0x8b5fe7fc02f2405c1f98,14,34),(0x4b977c4dd215711c798c,14,35),(0xa46ae8cc096ad1bd8904,14,36),(0x642be10c698aed87f398,14,57),(0x2d09bc5ba3d5e95c75f4,15,57),(0x12d6cb54ac77a217b6b2,16,43),(0x1b744229a794bdc82b30,18,49),(0x18522d06fce304d10736,18,50),(0x67abc7387e0b5a04582,20,54),(0x564df6c3bbe311539ee,23,40),(0x3bc0a31fee0e7b71e63e,23,54),(0x490bf70df0063e521474,25,54),(0x5ca9c2b9c386ea4bbb78,26,54),(0xe6a256be720c5a4d92bc,26,57),(0x26f2103d9288a4c40164,27,36),(0x1bc96cae65cd9dee8cb8,28,36),(0x3969dc21dfe1d9a716c,28,40),(0x23c97303c563a6358418,29,29),(0x498d536cc69185fc7e0,29,40),(0x9cf1f5ce53977dd64366,29,48),(0x2ad6bf10a66198542b82,29,53),(0xed10ce62ece7f4c7f6b6,29,54),(0x10a46cdc9ba83e65e3b8,31,54),(0x27295a934d8eabe534214,32,36),(0x3d00224db26c239706212,34,49),(0x15e4f788009e3b90b2f4,35,38),(0x3cde99b6688d2f2a4be,35,42),(0xcfca861a56fb1d6ba38c,35,44),(0xc564bc20bb1f951fc72e,35,55),(0x2d8e63882ac03e96c3c0,35,56),(0x1047ae35b1a6b6510a5f0,36,43),(0x1c43f98cc8da84916fb2c,36,49),(0xb0d569bc0abc7a194f36,36,53),(0x598e4b682da8f4828dbc4,36,56),(0xd5811adeadfd3d35a203,37,53),(0xb40ad7904350f2ec15a,38,44),(0x1c5f1e34654751de938,38,45),(0x6251613065dd8394e06,38,47),(0xe9159dbac3e8bb6d1c7,38,57),(0x49e8d49781019ccc14c,39,43),(0x5dd9290302765f238bc,39,46),(0x6696f67b77e18b4c596,39,47),(0x3d88285a7dcbe1c7ea2,39,49),(0x998690fbb131b6f01a4,40,43),(0x1407de24562658f12af,40,46),(0x153df44fc215babaaf8,40,48),(0x1c925af00eeb97d91a58,40,49),(0x19f3c612381c125cc825,40,53),(0xe0a1ec83dba62d77572,40,55),(0x1c9784c336c71a272c296,43,44),(0xdd546a1238c4b2de158,43,45),(0x31e0bfa7526bd33fa2d6,43,50),(0x1f598f063cab61f07560,43,57),(0x4f44afd158168008f8,44,53),(0x60e9734463efa852b22,45,45),(0x1521c562e3f2d8da585b4,45,49),(0xc2c46be0e1292386c462,45,50),(0x419a999a3970264deff1,45,51),(0xeecc71f2154fd8831dc,46,55),(0x5de7680ed4a2dfb95033,46,57),(0x6298cf860ce643d5aeb2,47,49),(0x1703cab57ec4acb4f11c8,47,52),(0x7bb1cb28fd486565cd28,48,50),(0x162a2694b92b3788e0fc,49,57),(0x69915f52bcdf8bb48f05,50,50),(0x586a6c735883ad0cb7d8,50,53),(0x1313e35e86935023bb625,51,54),(0x2138144c90549e84049ef,52,52),(0x13353de2df97bd9f811e5,52,57),(0x34f6dd7b4a98c4a1942a,53,54),(0xe2d2ee17862a61d76de2,53,56),(0x8f17301e0c408d0372c,54,55)]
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
theorem conclusion : AffineWireTree.Solves t2258 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2258

namespace W113Vega13.C00.N2260
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2260
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2260.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2ff216af0f4d509d322,0x1000100111200,[.raw 2 0x1fdf57f 15 0x12c02013901380135012e0202020b]⟩,⟨2,0x685b07955a8aa1d7be4,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020535053205310530052e0220041d0219020d0f13]⟩,⟨2,0x247cd6ef957b343fb92,0x110101001210,[.raw 2 0x35ddf77 8 0x12f020131020004]⟩,⟨2,0x8f28ee9e59132afb36,0x110201001110,[.raw 2 0x35fdf57 12 0x12f02013901380130022408]⟩,⟨2,0x29f87e106bcfba68d3e,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x2167f1b9b70ac05a5a4,0x1001210110001,[.raw 2 0x1f775fd 12 0x13901380130022408012f02]⟩,⟨2,0x579c4fa8b7d17460552,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13602013701350134022408]⟩,⟨2,0x47d5eab887f7c1eb8c,0x110101020110,[.raw 2 0x35ddfd7 25 0x5320a310a2f0a2e052d0a2c0a240220061d020d1415013002]⟩,⟨2,0xe05208f41036adf328,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13802012b020604]⟩,⟨2,0x284ebfad0ad60ecf554,0x112101000110,[.raw 2 0x35ddfd7 10 0x1390138012f06013002]⟩,⟨2,0x2d433ffa860460fad28,0x110110001120,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩,⟨2,0x22f38de7b6ce4b4dd0,0x101101210000,[.raw 2 0x375ddff 14 0x1390201380135012c022402230a]⟩,⟨2,0x6c31c50ec073ead2e6,0x110110201100,[.raw 2 0x35d7f5f 10 0x13a020704012d020004]⟩,⟨2,0x8cfbcf8fe3906a0ee2,0x100101111020,[.raw 2 0x37dd57f 12 0x135012d012b022408013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2260.length) := [(0x6736541a3f53d97edb0,12,14),(0x6b09c5e3b3b349161b0,12,33),(0x14e7a6d383ae5f58a11c,12,43),(0x308109fdd86f191bef08,12,46),(0x1c51c03f8d779d53295a,12,52),(0x31e3f6e5e435ef7171c,13,13),(0x2079e89b73a52cf9ba88,13,44),(0x9064ff7a7cc04c163ac,13,45),(0xe969147dc65ebdc11c,13,47),(0x5935c3284ced5db7c7a,13,52),(0xde2397cf85afbebb9e2,13,53),(0x1a3b350efa6944b2f52,15,48),(0x21c96ff34a6c9a5be88,15,53),(0x4133fcf3a2a3acf465c,15,56),(0x288e577180a0efb42b8,16,49),(0x379050ae2c74d3d84e2,16,56),(0x7c1b79184b3e88d0e86,17,44),(0xb62259d6edf46cc0ab4,17,58),(0x3dd20cfb5f96fba1d9c,18,46),(0x502f6407bc5f565552a,18,49),(0x14f977f2d26798338ce,20,49),(0x6e5185e62b5aa642c5e,21,58),(0x2d8df7988c2ab36922,22,44),(0x1efcbe9f9f422a3e368,23,23),(0x3e2ea81972508266f2,23,40),(0x45bd75b74fc5121d464,24,50),(0x134a94927b1e2fc0cc2,24,54),(0x47af5ab455229511aa4,24,58),(0x66e77caaf44427e1976,25,54),(0x575b7729864d5538f00,25,56),(0x8676cc1fcb0dd4a0b04,26,44),(0xa132d0a5b62acd8c0c,26,58),(0x10c0e0d35691c95baaa4,27,36),(0x174ad9773111cccdde0,29,49),(0x3034c339724f83ebb94,29,50),(0xa1bd0d9c5ff172481f8,29,57),(0x3cae2f23bc13beef940,30,45),(0x3509974d7b2590134f8,30,56),(0x21d9d1f8fae0206f6,31,53),(0x461efd324508f3eee3e8,32,36),(0x5f1f539879262dffc26,32,45),(0x3a127373b43fe7a50dc,33,50),(0x1263d09a2dbf641cc8f2,33,58),(0x5fd6bcd281e48fabd4,36,38),(0x55df33eb8c1cfeb8083e,36,49),(0x9ac4e8c80b121a5710,38,45),(0xfffa9db4160a44f1a7,38,48),(0xfa604f76c6b205bbe5,38,53),(0x1abce67a7370e555724,38,58),(0x1115e9e778f3036e1da,39,46),(0x1066bc1402f9acad1cf,39,47),(0x52e7dd6a576893e86,39,53),(0x501f2b35987fd56401,39,57),(0x462e37ee574689d098,40,46),(0x71bd206f5aa47b4233,40,53),(0x10ccc7fb0d400b95ed6,40,55),(0x38cf0a198f6c2f2a14,40,56),(0x13827041b3db0e13576,40,57),(0x16fa4e50ee5b0021003,41,53),(0x2b6d42724628b3af69,41,56),(0xe9cc01bd2254be7941,42,56),(0xb891c274b2de0839dc6,43,44),(0x99d685397ed87dfec19,43,45),(0xbbd5417327c4851a6d7,43,50),(0xf30865c0d979f5acb5,44,44),(0xe0cfa3587707fbdbc46,45,45),(0x6e3c70bd335da1769f2,45,46),(0x1cabf871be9dd1a8fa5b,45,49),(0x5c275644d0945be0928,45,50),(0xd96b936b7045987c555,48,48),(0x145f7109934109222e20,49,58),(0x77853243f1a98c77066,50,53),(0x79743be52ad1cafeb57,51,51),(0x1a87c655bc622154bac,54,54),(0x6140cf7e6a6769c4d9e,54,55),(0x1b4e46dd06d12ad4ca8,55,56),(0x3f3b1bc63cf0c15390d,55,58),(0x42c79a209c7fc9116ed,56,58)]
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
theorem conclusion : AffineWireTree.Solves t2260 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2260

namespace W113Vega13.C00.N2262
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2262.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x7f6d584b74e6f6702,0x1012010000111,[.raw 2 0x1df7fd5 8 0x138020139020304]⟩,⟨2,0x19a09b201185a856b8,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13802012b020604]⟩,⟨2,0x1ec53be1321cfa5f4c,0x1001101110200,[.raw 2 0x1f5d5ff 12 0x1390138012c020608013b02]⟩,⟨2,0x4dc3fe550f15278cfe,0x1201101110000,[.raw 2 0x1f5d5ff 8 0x139020c04013b02]⟩,⟨2,0x1cdca66ee43d4a00800,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12c0201963b193a4b3532326431192e022803261e205a1d4619140d02ac19]⟩,⟨2,0x12c7a5a2a7f45324b0,0x1000100111200,[.raw 2 0x1fdf57f 15 0x12c02013901380135012e0202020b]⟩,⟨2,0x2f8e93530149ece9c6,0x1210010001111,[.raw 2 0x1df7f55 8 0x13b020c04013902]⟩,⟨2,0xbdedfa902d7ed0024,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013802]⟩,⟨2,0xaffad20da2917355aa,0x110010001211,[.raw 2 0x35f7f75 12 0x13b0201390138012c020608]⟩,⟨2,0x21e3cf868005e025bb8,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13602013701350134022408]⟩,⟨2,0xe60b65c6eca5221f18,0x100100121100,[.raw 2 0x37df75f 27 0x12b021e3a1938193705350f2f052e0a2d01280a240419080d3217]⟩,⟨2,0xa787e1a397ea566850,0x102101111000,[.raw 2 0x37dd57f 8 0x139020304013802]⟩,⟨2,0x4c108a2b598c7d9518,0x110101211001,[.raw 2 0x35ddd7d 12 0x13701350134022408013602]⟩,⟨2,0x1d5665d90e395a3b98,0x111011000211,[.raw 2 0x3575ff5 15 0x13901380135012e0202020b012c02]⟩,⟨2,0xac92d87fc0f6d150e8,0x210110001110,[.raw 2 0x3dd7f57 6 0x13202013402]⟩,⟨2,0x28f16a8aa092e46c08,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x2f120e89dcd96ae584,0x1201001110001,[.raw 2 0x1f7d5fd 6 0x13402013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2262.length) := [(0x11bb99ac69b2888d6e9c,12,12),(0x34bed7ec73265145bda,13,45),(0x1686760d8665ad18cc2,13,59),(0x1298778ddedf09bbe6e,14,45),(0x3b5d66701b0b2262234,14,59),(0xb5aea21423f28edd80,18,45),(0x96c69bb3f1a5a54922,18,57),(0x15f227c7e1124dd31e8,21,36),(0x7189cb2ee2bb2d9d6,22,55),(0x23cb48147f06f9cdf8,23,54),(0x2143a2d198f41695ac0,23,55),(0xa1b6f264c37230c8a08,24,36),(0x2e939778b5fe37ac5ae,24,45),(0x27195ed0b04217b295c,24,54),(0x31833cc1093e889420,26,36),(0x223864e49a95268ee00,27,36),(0x2fd621c73780577708,28,40),(0x36edbd2e97ef96d40c,29,29),(0x1f8e9ab4681202ac98,29,40),(0x20f691ecbea44d57a4e,29,45),(0x1455fd822485b7c91c6,29,50),(0xacb42214628158028e,29,59),(0x1e0a197102f3e58baa,32,40),(0xaddf533ca609a909b2,32,47),(0x374663949b7634b7d5c,33,36),(0x3a97ece0e821a421af4,34,49),(0x4bfb8403a9df1681ba0,34,57),(0x2c22af1c8804ba28de6,35,44),(0x24a3a419775ca91088a,35,47),(0x150b73d679f0592deb90,35,56),(0x28233a7b0e9b02a62,36,38),(0x11ecdc4924f39fd378d2,36,46),(0xfe1523d6b754f2e562a,36,49),(0x41288e6e91afe21930e,36,53),(0xfd0550baba75000d8ca,36,55),(0x913306d3cda97a7b918,36,56),(0xebcde27c80cb050c7f,38,44),(0x3d49bc9c9b12ceb313,38,47),(0x21194d3ea6120f03fb,39,47),(0x46a888600719f6ca5,39,54),(0x1dd7938d271d015b6,40,40),(0x439ebf198698e81d16,40,46),(0x2609fd9aa4098d3009,40,48),(0x5408ba120a8ff982b1,40,49),(0x29a5f6f75e2e14554c,40,52),(0xb2eaa5148490444cb7,40,53),(0x45ba7f36c78c9aaa3d,40,55),(0x390a247105724a487c,40,56),(0x76db3e6a7243ae45ce,40,58),(0x64f1a2a62efeccb12d5,43,44),(0x2a2adb5686b8e059b77,43,47),(0x88995fc875ec0ca55b,44,44),(0xdc889923850fd2be42c,44,52),(0x127e9b7cc3193cf78e85,44,59),(0x2bc0f4562224207d85,45,50),(0x6577727f388e867ae4c,45,54),(0x2e4f773062c4654f202,45,56),(0x5aa9ffec1d0c4e82088,45,58),(0x44a18621a43547b6b21,46,47),(0x5bf9dd8fecc6256df7e,47,57),(0x7503d9ddc5cc2d802f1,48,50),(0xdcf32f8d79b676c1659,49,53),(0x2a30c8439c76ba819b4,50,50),(0x9091cdacd75b2929c7c,50,53),(0x6a14a222683a2361581,50,58),(0xfd9452e3e20c7b5199,52,52),(0x11a6be12be26ba472c5,53,57),(0x3cf1d127e0bd03a0b54,54,54),(0xe931c6f0550c8297cc8,54,55),(0x17e8bd16e520a5de26d,54,56),(0x594d245f74c823a54bc,54,58),(0x4991e1324215ea4976a,55,55),(0x62ae88e942d3623a06,56,56),(0x1176fd5f4c01e05a2cc,56,59),(0x10da0f585687bca250c,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2262 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2262

namespace W113Vega13.C00.N2263
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2263.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1a4d0,0x1000100111200,[.raw 2 0x1fdf57f 15 0x12c02013901380135012e0202020b]⟩,⟨2,10673,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020535053205310530052e0220041d0219020d0f13]⟩,⟨2,0x29d6a,0x100100121100,[.raw 2 0x37df75f 27 0x12b021e3a1938193705350f2f052e0a2d01280a240419080d3217]⟩,⟨2,0x2469e,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13b020304012e02]⟩,⟨2,54540,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13b02012e020304]⟩,⟨2,0x400fe,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13602013701350134022408]⟩,⟨2,48405,0x1001010110021,[.raw 2 0x1f775fd 8 0x13a022204012f02]⟩,⟨2,27284,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x13b020004013202]⟩,⟨2,29615,0x110210001110,[.raw 2 0x35f7f57 8 0x13202013b020004]⟩,⟨2,18370,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013b02]⟩,⟨2,8953,0x1001020111001,[.raw 2 0x1f7f57d 10 0x13002013b0132012e06]⟩,⟨2,23700,0x1001010121001,[.raw 2 0x1f7777d 25 0x1300205320a310a2f0a2e052d0a2c0a240220061d020d1415]⟩,⟨2,49124,0x110120001110,[.raw 2 0x35dff57 10 0x13202013b0130012e06]⟩,⟨2,38096,0x111011000211,[.raw 2 0x3575ff5 15 0x13901380135012e0202020b012c02]⟩,⟨2,593,0x1010010201111,[.raw 2 0x1df7f55 12 0x13802240223020308013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2263.length) := [(4392,0,0),(9666,0,1),(10297,0,2),(9546,0,3),(9107,0,4),(9383,0,5),(8967,0,6),(9253,0,7),(9280,0,8),(9138,0,9),(9345,0,10),(8824,0,11),(9216,0,12),(0xbe098,0,50),(5198,1,1),(9671,1,2),(9168,1,3),(9213,1,4),(8973,1,5),(8855,1,6),(8837,1,7),(9012,1,8),(8960,1,9),(8873,1,10),(9400,1,11),(9188,1,12),(4079,2,2),(8566,2,3),(9230,2,4),(8993,2,5),(10045,2,6),(9184,2,7),(9279,2,8),(9677,2,9),(9314,2,10),(9275,2,11),(9103,2,12),(4395,3,3),(9519,3,4),(9159,3,5),(9980,3,6),(9371,3,7),(9307,3,8),(9740,3,9),(9439,3,10),(9744,3,11),(9420,3,12),(0x78b1f,3,13),(0x474b4,3,40),(0x1cc56,3,49),(4846,4,4),(9259,4,5),(9081,4,6),(9160,4,7),(9204,4,8),(9424,4,9),(9472,4,10),(9927,4,11),(9841,4,12),(4727,5,5),(9799,5,6),(9565,5,7),(9484,5,8),(9586,5,9),(9568,5,10),(9049,5,11),(9206,5,12),(4485,6,6),(9673,6,7),(9628,6,8),(8962,6,9),(9302,6,10),(8777,6,11),(9062,6,12),(4810,7,7),(9549,7,8),(9565,7,9),(9654,7,10),(8709,7,11),(9195,7,12),(4743,8,8),(9452,8,9),(9481,8,10),(8968,8,11),(9140,8,12),(4488,9,9),(9017,9,10),(9698,9,11),(9312,9,12),(4358,10,10),(9955,10,11),(9151,10,12),(4963,11,11),(10470,11,12),(4924,12,12),(1557,13,40),(0x3347c,13,48),(1693,15,40),(10254,18,55),(56511,20,48),(0x1c3e9,22,48),(40353,24,34),(0x1adc95,24,36),(0x2bd03,25,48),(0x31c2a,29,35),(0x5bb53,29,36),(17683,29,50),(0x31bbe,29,54),(0x294f0,32,44),(32895,34,40),(0x1f3d8b,34,49),(0x1406f2,34,53),(0x52961,34,55),(0xdd55b,34,56),(0x6d162,34,58),(0x4ec74,34,59),(29550,35,40),(0x26ec1,35,47),(0xec3e1,35,50),(0xfd6a0,35,53),(0x20ec07,35,56),(0x4e59f3,35,59),(0xc9264,36,43),(0x5b7e7,36,49),(0x227ce9,36,50),(0x1cba10,36,55),(0x1073ab,36,56),(40430,36,58),(249,38,40),(33437,40,43),(70923,40,44),(11278,40,48),(6703,40,49),(3325,40,52),(56105,40,55),(40861,40,56),(1545,41,48),(0x81614,43,55),(0x2a611d,44,45),(0x1ab9a,44,46),(0x16721d,44,52),(0xb0533,44,53),(0x6cf61,44,55),(0xa9c7d,44,56),(96515,44,58),(0x76b1a,45,45),(0x137aed,45,48),(0x1f35c9,45,50),(0x1fad8,45,51),(0x2bc3a,45,54),(0x1b5481,45,56),(0x2d79f,45,59),(0x19c24,47,49),(41159,48,48),(0x8c31d,48,56),(0x5fc08,48,59),(0xd7cb2,49,53),(0xfadc5,50,53),(0x18f15c,50,56),(0x7f2e0,50,59),(0x2d7eb,54,55),(0x1ad1d,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(46147,![1,-1,0,0,-2,1,2,2,1,0,0,-4,-3]),(604,![6,-13,4,-4,-21,14,19,20,15,-3,-1,-40,-30]),(48,![14,-5,-3,-9,2,5,3,15,4,-20,-40,34,-20]),(0x28b65,![4,-2,1,-1,0,-1,-1,0,0,-2,2,0,0]),(11676,![17,-1,-40,-28,5,-10,33,-1,-3,23,9,6,2])]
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
theorem conclusion : AffineWireTree.Solves t2263 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2263

namespace W113Vega13.C00.N2265
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2265.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x111afc784a79d9c904,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020535053205310530052e0220041d0219020d0f13]⟩,⟨2,0x4b190545a7a8af1de,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x29c8e080b2c45caa0,0x110101001210,[.raw 2 0x35ddf77 8 0x12f020131020004]⟩,⟨2,0x22ecfe314fc584876,0x110101020110,[.raw 2 0x35ddfd7 25 0x5320a310a2f0a2e052d0a2c0a240220061d020d1415013002]⟩,⟨2,0x828bf0999e7f79fb4,0x1001010200110,[.raw 2 0x1f77fd7 31 0x136020a390a380537052e052d01280a240a230621021d0219021614001e1b]⟩,⟨2,0x2202eb9f7134ad2ce,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x8a30c16fc5dc40e8,0x1001010121001,[.raw 2 0x1f7777d 25 0x1300205320a310a2f0a2e052d0a2c0a240220061d020d1415]⟩,⟨2,0x1e349346a7dc4d78a,0x110101211001,[.raw 2 0x35ddd7d 31 0xa390a380537052e052d01280a240a230621021d0219021614001e1b013602]⟩,⟨2,0x8b9bb914495c06de,0x100101211000,[.raw 2 0x37ddd7f 19 0x1380205310a240a22021d04160215020e0f0f]⟩,⟨2,0x1f5702b395dc39e7e,0x110110001120,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩,⟨2,0x9b9ac52be3b4068,0x110110201100,[.raw 2 0x35d7f5f 10 0x139020704012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2265.length) := [(0x1b10f5962d8fd301c,12,13),(0x346345617278e6728c,12,14),(0x1816316acee6d22600,12,32),(0x3f3f8b400c47309a4c,12,33),(0x2c836fb6f0502ff3d4,12,43),(0x5ed764304173c09868,12,46),(0x180847949cc40b824,13,13),(0x198abd29d0f7024146,13,45),(0x2e086012f6772afb4,13,47),(0x1890644f18542d8598,13,48),(0x5f072a8ebe0e66bc,13,53),(0x2044f74d31d852018,14,16),(0x177c4b37a02a4fc20,14,22),(0x10dfe88932e20920b4,14,36),(0xe55f94fa5766e23d2,14,45),(0x20215d9073a9637e36,14,48),(0x9d9467f720a8759ea,14,57),(0x10aa6a6e17e73bf6cc,17,57),(0x1cd7568cf27147bf4,18,46),(0x12c2efddd8ef341ce4,18,49),(0x2ba0a9d656ecc2256,18,56),(0xc1a602afffa49f40c,20,49),(0x47d0d49e169720fd8,21,36),(0xd93f30477bb3e7210,21,57),(0x3e1dc785d04035156,22,44),(0x94d76fecf7c2ec9e,22,57),(0x3a42e5bdfdac68ccc,23,23),(0x77c71a2de6905f958,24,48),(0x7dfe91f2f3dd146b8,24,53),(0x901c69020680d322c,24,57),(0x1292e3af7217789b0,25,29),(0x4ae879b1c7c174a8,26,54),(0xc9f710302592e7a18,26,57),(0x52a8de51d165c9ed4,27,29),(0x213e276d59689409c0,27,36),(0x5ed197dd2a1a71cc,27,53),(0x75113ba9001eab90,29,40),(0x16400b17ee91a695c,29,49),(0x59f124afedfaf3248,29,50),(0x8b3faafd5977ba6d2,29,55),(0xd03101257f2cabae4,29,56),(0x485e0a1a08beedf378,32,36),(0x183a2db3d797b4b67e,33,57),(0x143e934890f5dca14,36,46),(0xae3cb554d331146abe,36,49),(0x61bc05296a8f15932,36,53),(0x230a13d0c00c2c86,38,45),(0x51ff3ee880fbe511,38,53),(0x3ba90a5c8dff96d1,38,57),(0x16caa43c62e058a94,39,45),(0xb356402a76ccbcc7,39,46),(0xc5ba511aaa214c83,39,47),(0x8203decd97ed3e99,39,55),(0x10772b664bb6c64e,40,40),(0xad7cc29c57deb2f1,40,48),(0x2096bc8b5860f6136,40,53),(0xca68036159c715d8,40,55),(0x567efe1d92a03326,40,56),(0x2e297dd6aea1feef1,40,57),(0x2b7c0a230938e07ee,41,53),(0x13a30bb7cbd5dac8,42,53),(0x13603b661a2d74b7,42,55),(0x3d4f564100a049768,43,44),(0x6440ff04002927c4b,43,45),(0x1e8e25a379e4564243,43,48),(0xb648e9e5c622cbb9e,44,44),(0x2bc0c5d2041c6c578d,44,48),(0x1a8ede5477e4b69ad0,44,51),(0x8004e84a8f6a73f12,44,57),(0x11ed5ea73e893a4e8c,45,45),(0x69de2ea71c6ee122d,45,47),(0x14463c280558d68177,45,49),(0x20b3ed3bf04c54f9d6,46,47),(0x194c63adb783956b02,47,47),(0x10846a6844fa9daefd,47,56),(0x45281726abc45d5af,49,51),(0x242d3f101af8cfd849,49,57),(0x25ab6c2a8f42ec3f1d,50,51),(0x15ae5e5ce2c6ea5b6e,50,53),(0xfc83c2891ff2bdca7,54,54),(0xb51c1839e72cc2362,54,55)]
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
theorem conclusion : AffineWireTree.Solves t2265 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2265

namespace W113Vega13.C00.N2267
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2267
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2267.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3ce71,0x1000100121100,[.raw 2 0x1fdf75f 37 0x12c02048d3a19394b384b37019635323201af31642e02281226028e1d01dc19320d06b91b]⟩,⟨2,48229,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1a3e7,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1360205380537052f01281e2428230621021d041c14002815]⟩,⟨2,0x22b68,0x1001010100120,[.raw 2 0x1f777df 31 0x136021e3a0a39053805370a350f2f142d142c01281e2402210a1d1400281b]⟩,⟨2,0x2555c,0x100101211000,[.raw 2 0x37ddd7f 19 0x1380205310a240a22021d04160215020e0f0f]⟩,⟨2,12221,0x100100121100,[.raw 2 0x37df75f 8 0x12b020139020a04]⟩,⟨2,77371,0x110010001121,[.raw 2 0x35f7f5d 21 0x13a0205360a2d192c01270a240c1d081902172311]⟩,⟨2,85346,0x110101211001,[.raw 2 0x35ddd7d 25 0x5380537052f01281e2428230621021d041c14002815013602]⟩,⟨2,79595,0x210110001110,[.raw 2 0x3dd7f57 6 0x13202013402]⟩,⟨2,8540,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,31949,0x111011020011,[.raw 2 0x3575ff5 37 0x48d3a19394b384b37019635323201af31642e02281226028e1d01dc19320d06b91b012c02]⟩,⟨2,4689,0x1001101110020,[.raw 2 0x1f5d5ff 21 0x5360a2d192c01270a240c1d081902172311013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2267.length) := [(9791,0,0),(18591,0,1),(18923,0,2),(18468,0,3),(18372,0,4),(18250,0,5),(17860,0,6),(18543,0,7),(17982,0,8),(17964,0,9),(19078,0,10),(17688,0,11),(19055,0,12),(9487,1,1),(18395,1,2),(18556,1,3),(18597,1,4),(18008,1,5),(18257,1,6),(18593,1,7),(18101,1,8),(18301,1,9),(18213,1,10),(18265,1,11),(18723,1,12),(9248,2,2),(18064,2,3),(18117,2,4),(18738,2,5),(18297,2,6),(18368,2,7),(18377,2,8),(18625,2,9),(18538,2,10),(18243,2,11),(18489,2,12),(9047,3,3),(18640,3,4),(18610,3,5),(18278,3,6),(18688,3,7),(18543,3,8),(18473,3,9),(18121,3,10),(18222,3,11),(18577,3,12),(88030,3,40),(0x3eb98c,3,49),(9378,4,4),(18128,4,5),(18404,4,6),(18703,4,7),(18369,4,8),(18317,4,9),(18374,4,10),(18388,4,11),(18677,4,12),(9310,5,5),(18618,5,6),(18088,5,7),(18659,5,8),(18557,5,9),(18849,5,10),(18702,5,11),(18009,5,12),(9634,6,6),(18267,6,7),(18253,6,8),(18167,6,9),(17536,6,10),(19254,6,11),(18615,6,12),(0x1305ad,6,36),(82739,6,40),(9292,7,7),(18335,7,8),(18243,7,9),(18496,7,10),(18221,7,11),(18665,7,12),(9521,8,8),(18958,8,9),(18888,8,10),(18382,8,11),(17654,8,12),(9439,9,9),(18828,9,10),(18312,9,11),(17604,9,12),(9638,10,10),(17482,10,11),(18112,10,12),(9631,11,11),(18433,11,12),(9775,12,12),(0xee046,12,29),(97866,12,49),(0x87098,12,52),(0xd0b70,12,55),(0x2d3bff,12,58),(12769,13,40),(22869,13,47),(72522,13,53),(0x9e890,14,45),(0x4d4ee,14,47),(0x31d19,14,56),(29492,14,58),(2845,17,40),(0x26682,17,44),(5587,18,29),(43537,18,50),(0x1e9a5,18,58),(9750,22,40),(14304,22,49),(0x2c5f2,22,50),(6801,23,50),(0x59918,24,36),(0x3dcc6,24,45),(8682,26,40),(0x1096dd,27,36),(7086,28,40),(57532,28,44),(44804,29,29),(0x3aaa5,29,45),(19046,29,48),(28927,29,50),(0x5ac6a,29,53),(0x8ef53,29,56),(51682,32,36),(16110,32,40),(62006,32,44),(0xf22a6,34,57),(6566,36,38),(0x1efc9,36,46),(0x19467f,36,47),(0x46c711,36,49),(0x269b2c,36,55),(0x41aba,36,56),(0x118838,36,57),(80,38,40),(17586,38,44),(10951,38,47),(15837,39,44),(3232,40,45),(25722,40,52),(0xe2f46,43,44),(0xa8172,44,45),(0x227034,44,47),(0x1126c1,44,52),(0x177280,44,58),(0x91ec8,45,54),(0x7d942,45,57),(0x7de9f,46,47),(0x7d193,47,56),(0x9c28d,47,58),(85314,48,49),(0x5cb35,48,50),(0xb51bc,48,54),(0x4cbed,48,55),(69349,49,51),(0x1cf77f,50,53),(0x126028,54,54),(0x1838f5,54,55),(1147,54,57),(0x40cb8,56,56),(22691,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(357,![35,-34,38,-23,-40,38,24,-30,-15,-15,10,17,10]),(1178,![25,-4,8,0,-3,4,-34,3,13,13,40,-34,-12]),(1346,![33,10,-3,5,11,-15,-4,13,-24,-24,-2,-11,40]),(46,![7,8,-15,-40,3,24,-8,8,7,7,-25,-14,4])]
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
theorem conclusion : AffineWireTree.Solves t2267 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2267

namespace W113Vega13.C00.N2268
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2268
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2268.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x46327,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020535053205310530052e0220041d0219020d0f13]⟩,⟨2,67277,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x2ff41,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a0135012c06012e02]⟩,⟨2,42196,0x100101211000,[.raw 2 0x37ddd7f 19 0x1380205310a240a22021d04160215020e0f0f]⟩,⟨2,0x2d38b,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1360205380537052f01281e2428230621021d041c14002815]⟩,⟨2,43685,0x110010201111,[.raw 2 0x35f7f55 10 0x1320223020006013a02]⟩,⟨2,7708,0x110101020110,[.raw 2 0x35ddfd7 25 0x53a0a320531052f0f2e052d0f2c0220061d020d1415013002]⟩,⟨2,34893,0x110010201110,[.raw 2 0x35f7f57 10 0x132022304013a020004]⟩,⟨2,0x1ab05,0x110101211001,[.raw 2 0x35ddd7d 25 0x5380537052f01281e2428230621021d041c14002815013602]⟩,⟨2,11423,0x110210001110,[.raw 2 0x35f7f57 8 0x13202013a020004]⟩,⟨2,14329,0x110120001110,[.raw 2 0x35dff57 10 0x13202013a0130012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2268.length) := [(7304,0,0),(14756,0,1),(14745,0,2),(14866,0,3),(14889,0,4),(14589,0,5),(14555,0,6),(14508,0,7),(14556,0,8),(14705,0,9),(14641,0,10),(14929,0,11),(14985,0,12),(0xa135b,0,44),(0xabe33,0,50),(7217,1,1),(14541,1,2),(14566,1,3),(14467,1,4),(14951,1,5),(14807,1,6),(15038,1,7),(14916,1,8),(14773,1,9),(14623,1,10),(14225,1,11),(14367,1,12),(7271,2,2),(14557,2,3),(14593,2,4),(14805,2,5),(14778,2,6),(14869,2,7),(14723,2,8),(14809,2,9),(14652,2,10),(14499,2,11),(14602,2,12),(7264,3,3),(14534,3,4),(14874,3,5),(14867,3,6),(14906,3,7),(14954,3,8),(14658,3,9),(14687,3,10),(14258,3,11),(14287,3,12),(0x1f21aa,3,35),(0x365e0,3,40),(0x10a4b6,3,44),(7208,4,4),(14956,4,5),(14879,4,6),(15083,4,7),(15100,4,8),(14618,4,9),(14724,4,10),(14136,4,11),(14070,4,12),(7215,5,5),(14516,5,6),(14296,5,7),(14374,5,8),(14708,5,9),(14708,5,10),(15237,5,11),(15218,5,12),(7285,6,6),(14452,6,7),(14511,6,8),(14689,6,9),(14728,6,10),(15120,6,11),(15057,6,12),(7058,7,7),(14201,7,8),(14720,7,9),(14707,7,10),(15499,7,11),(15433,7,12),(7094,8,8),(14785,8,9),(14751,8,10),(15492,8,11),(15535,8,12),(7285,9,9),(14688,9,10),(14588,9,11),(14503,9,12),(0x3e043,9,45),(0x25425,9,48),(7348,10,10),(14648,10,11),(14656,10,12),(6721,11,11),(13440,11,12),(6679,12,12),(0x70af3,12,35),(0x4340b3,12,44),(0x7b216,12,45),(0x112236,12,48),(0x1d3780,12,53),(22911,13,22),(18376,13,40),(0xab0c2,13,53),(0x40c1c,14,34),(16970,14,36),(0x4caa3,14,56),(0x8c25d,18,55),(0x7673d,18,56),(0x1e760,20,55),(0x1c0ad,22,43),(0x30154,22,44),(0x26a6d,22,48),(0x2c38b,22,49),(0x81e5c,22,50),(0x421bf,24,34),(21070,24,45),(0x7eafc,24,56),(0x1072e2,29,35),(0x15212f,29,36),(0x4a6d4,29,48),(15848,29,49),(0x811a9,29,50),(37967,29,54),(36653,29,55),(0x4c1e3,29,56),(0x9ea70,31,36),(1645,33,40),(0xbce64,34,48),(0x1df8c8,34,53),(27543,35,40),(0x449ea8,35,44),(27906,36,40),(0x1ffa7c,36,43),(0x16d0df,36,46),(0x40f4a6,36,49),(0x26354b,36,53),(0x1806d6,36,55),(5386,38,48),(5730,39,48),(21621,40,44),(44345,40,46),(27021,40,48),(39191,40,55),(39337,40,56),(0x823af,44,44),(0xc004b,44,46),(0x2003e,44,47),(0x818c2,44,55),(0x1335aa,44,57),(0x5004c,45,48),(0xa3657,45,50),(0x14fe89,45,54),(0x4a7fc,45,58),(0x8d149,46,47),(87080,48,52),(0x147eb0,48,54),(50117,48,55),(0x4e6c4,50,53),(0x110fe6,50,54),(0xed8e0,50,55),(0xc7598,50,56),(0x55478,50,58),(0x53e92,55,58),(0x3722b,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1273,![9,-13,-5,-13,-19,17,12,25,25,-4,-1,-39,-40]),(96178,![1,-4,2,0,-3,3,0,-2,-1,1,3,1,1]),(46169,![4,-1,0,0,1,-1,-1,0,1,-3,-1,2,-1]),(4086,![35,-4,-40,-36,13,-3,28,-6,-21,34,6,-2,7])]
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
theorem conclusion : AffineWireTree.Solves t2268 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2268

namespace W113Vega13.C00.N2271
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2271.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x24350,0x1001010121001,[.raw 2 0x1f7777d 25 0x1300205320a310a2f0a2e052d0a2c0a240220061d020d1415]⟩,⟨2,0x21fb6,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,80832,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020535053205310530052e0220041d0219020d0f13]⟩,⟨2,0x4a9fc,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x46491,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,38124,0x1201100111000,[.raw 2 0x1f5f57f 25 0xa390f38053705320530052d052b061d021802121415012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2271.length) := [(40492,0,0),(80066,0,1),(80601,0,2),(79815,0,3),(79990,0,4),(78973,0,5),(79220,0,6),(79478,0,7),(79605,0,8),(79699,0,9),(80278,0,10),(79715,0,11),(81041,0,12),(0x7fcb6,0,29),(39633,1,1),(78287,1,2),(80601,1,3),(80718,1,4),(80113,1,5),(80466,1,6),(79842,1,7),(79493,1,8),(79421,1,9),(80122,1,10),(80723,1,11),(80507,1,12),(39646,2,2),(79978,2,3),(79965,2,4),(80063,2,5),(79947,2,6),(80215,2,7),(80743,2,8),(80660,2,9),(80495,2,10),(79888,2,11),(80126,2,12),(40002,3,3),(80083,3,4),(79585,3,5),(79835,3,6),(79591,3,7),(79260,3,8),(79289,3,9),(79741,3,10),(80070,3,11),(80194,3,12),(40112,4,4),(79435,4,5),(79770,4,6),(79458,4,7),(79068,4,8),(79104,4,9),(79774,4,10),(80151,4,11),(80495,4,12),(40222,5,5),(80149,5,6),(80200,5,7),(80233,5,8),(80198,5,9),(79475,5,10),(79646,5,11),(78703,5,12),(40036,6,6),(79912,6,7),(79675,6,8),(79717,6,9),(79494,6,10),(79895,6,11),(79345,6,12),(40089,7,7),(80315,7,8),(80328,7,9),(79718,7,10),(79547,7,11),(79147,7,12),(40460,8,8),(80936,8,9),(79792,8,10),(79126,8,11),(78886,8,12),(40459,9,9),(79862,9,10),(79174,9,11),(78905,9,12),(39987,10,10),(79661,10,11),(80255,10,12),(0xdf9b5,10,48),(0x2d309e,10,53),(0x81cd0,10,55),(40076,11,11),(80218,11,12),(40800,12,12),(0x19f2b,14,36),(50665,17,29),(0x50ff1,17,56),(33917,19,29),(69365,21,50),(7792,21,55),(0x51064,22,29),(0x34bd1,22,36),(47481,22,43),(0x1ffb0,22,44),(0x10fe70,22,46),(0xc3299,22,49),(0x4420c,22,56),(0x85310,22,57),(0x385b4,24,35),(1654,26,29),(0x7a3e2,26,56),(0x5da5f,26,57),(50422,28,29),(12552,28,40),(0x1b53b,28,46),(0x1a9e1,28,49),(0x33da8,28,50),(0xb82e7,28,54),(0x571c3,29,32),(0x21700,29,33),(35146,29,43),(0xbf387,29,44),(0x8cf2f,29,45),(0x54170,29,49),(0x4ace3,29,52),(0x19e1af,32,36),(12081,32,40),(72045,32,45),(56666,32,53),(48826,32,54),(0x1a158,32,56),(0x7f71e,32,57),(0x5d36e,33,56),(0x32c2a,33,57),(0x2086f,34,44),(0x1085d5,35,36),(40703,35,38),(0x3f2938,35,44),(89870,35,45),(0x3c1c21,35,47),(0x2d6c5,35,49),(0x1ce453,35,55),(0x3bfe03,36,47),(0x22ed5c,36,49),(0x227a62,36,53),(0x1c5eb,37,47),(18389,38,56),(33342,39,54),(1813,40,40),(6960,40,53),(13587,40,54),(0x243173,44,44),(0x83426,44,57),(0xfce00,45,45),(0x2a4078,45,46),(0x173835,45,47),(0x1871c,45,50),(0x3a060,45,54),(0xd1aa3,45,56),(0x1b4737,45,57),(0xe9800,46,47),(0x1c11d1,46,56),(0x1ff0a0,47,47),(0xdbcea,47,57),(0xa481e,48,57),(0x1507a9,49,56),(0x4ea8e,49,57),(0x235dc,51,56),(0x69816,52,57),(0xa2d96,53,56),(94300,54,54),(0xc6a7b,56,57),(43299,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(846,![19,18,-8,14,21,-22,-5,-18,-32,-31,5,16,40]),(263,![40,-23,28,-10,-8,-21,-24,-2,19,20,19,-17,24])]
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
theorem conclusion : AffineWireTree.Solves t2271 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2271

namespace W113Vega13.C00.N2273
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2273
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2273.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x7694bd814ae8a44bee76,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020535053205310530052e0220041d0219020d0f13]⟩,⟨2,0x7684ddefbfeb24fcbd0c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020a04]⟩,⟨2,0x53e9c6d5d66f6d174f2,0x1001010121001,[.raw 2 0x1f7777d 25 0x1300205320a310a2f0a2e052d0a2c0a240220061d020d1415]⟩,⟨2,0x74d1bbd3354edda83112,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x3ac424887327282b102e,0x1001010111002,[.raw 2 0x1f7757f 8 0x130020139020a04]⟩,⟨2,0x7bbca2e9f05d356f823e,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x1e03b2fb44778a89aa1a,0x110101020110,[.raw 2 0x35ddfd7 25 0x5320a310a2f0a2e052d0a2c0a240220061d020d1415013002]⟩,⟨2,0x6c01c1efe1e00ef2069e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b020137020a04]⟩,⟨2,0x32cf95ba2d6737f6559a,0x110101011201,[.raw 2 0x35ddd7d 12 0x13a0135012e022c08013602]⟩,⟨2,0x8d5411cf65f5266cb7d8,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13602013a0135012c022402230a]⟩,⟨2,0x1c036d580f47d1fc84bc,0x1002010100110,[.raw 2 0x1ff77d7 10 0x13602013a0135012c06]⟩,⟨2,0x3bfa520cf0c45dcea502,0x1002010101110,[.raw 2 0x1ff7757 6 0x13302013a02]⟩,⟨2,0x1cadc74b53229fd6d4bc,0x1200010101110,[.raw 2 0x1ff7757 14 0x13801320130012e012d0a013a02]⟩,⟨2,0x215d0b81b4bbd4116976,0x1211011000011,[.raw 2 0x1d75ff5 8 0x137020a04012b02]⟩,⟨2,0x4bfec7378769c3836a0,0x111201010001,[.raw 2 0x357ddfd 8 0x13a020133022404]⟩,⟨2,0x3c7168e4efb6ee55863e,0x112101010001,[.raw 2 0x35dddfd 6 0x13a02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2273.length) := [(0x7c9595e2230fb0a47b54,13,13),(0x5cc50d50819232035668,13,22),(0x4ebe7615907fd9167a24,13,33),(0x5e9a46c5b5e6ef2c3e5e,13,45),(0xfbcbf94c2c3ceeb0f382,13,47),(0x54d5b5b9a8e7b91e43a6,13,53),(0x18b640c8299643575fc12,13,55),(0x49fe4c458a9289d511fc,14,22),(0x18e2ec685b4b6de7f859c,14,36),(0x6663d7ae39949d38ff5c,14,56),(0x73a05f201d151506574,15,22),(0x116b1abd3030c981beb72,15,53),(0x7a5d15d9cca7bed0990a,15,56),(0x140ecf62dbb2df501fed8,16,44),(0x4f56b4f607967a5f224c,16,47),(0x539a1da13df0f1a063ac,17,35),(0xe0032556fc5ec700263e,18,44),(0xecc6b075f02084d8ebe4,20,49),(0xc07e01950ce276a2414,22,22),(0x1351326f4e3e581ac80,22,38),(0xed918f16120164d721a,22,40),(0xd7d4687555126ef81e42,22,44),(0x1a910579b9446d9fc78c8,22,46),(0x3e1e5c728528565bcd5c,22,48),(0x10e84ebca89f4774fb290,22,49),(0x357476885a2dd27583ae,22,50),(0x1e13b03f4a0362895a32,22,56),(0x9ba9281c432382b4e9f8,23,50),(0x559544107ee54d17f548,24,34),(0x136a89153225d9965018,24,40),(0x1dd52fa535f9f2e74dce8,24,54),(0x1706bfdca43c28f46a10,26,45),(0x75371324019dc9ef078,26,56),(0x1ca7242cf66e8c88507ec,27,36),(0x45dc55b8ceec1d29f352,28,49),(0x249454c139ed38ba5ab2,28,50),(0x6310ab5c0d3c3a090c64,29,29),(0x3153e1d0150e7a970ae8,29,32),(0x5267139f256569064932,29,43),(0x521c5ee98f25123e8b4a,29,46),(0x1b01f67842cd2727d9ffa,29,49),(0x2fe97afeb5edad5313cb8,32,36),(0x11f0e90b6380f1e28a8e,32,40),(0x2f19590ca7f8d066a0ca,32,45),(0x2712756915a48441c49e,32,56),(0x1511b3c88e7a229bc5b0c,33,36),(0x119bc3eff3f5181c92256,33,44),(0x1f79285baa8909c38f9e,33,45),(0x13bcbc6d67bfd5eddec8a,33,56),(0x753b1193fbacd9293efc,35,38),(0x22970965d8d82aebca4,35,39),(0xbf4867e2100b89e8571e,36,38),(0x4f760a5cda218d3dc948,36,58),(0x1936d9e58fb0221ae2e1,38,45),(0xb49cc126b0f4ed03db4,38,47),(0xe09c04ade2459a49dc6,38,53),(0x4a1fa71bfea9d7c6325,38,56),(0x2a33e073119581ca1406,39,47),(0x137dae3c2221ee43d6ce,39,53),(0xbd27c5925aed5802b33,39,54),(0x37cdf0fffc2d0e1dc6f7,40,48),(0x1dfd857b053f52b01a8c,40,49),(0xfbc948fd5f09f9b1a03,40,53),(0x17fa55e4d7bfc1f93df5,40,57),(0x6639ea67573f55729cb8,40,58),(0x389b90b87345b2d71c6,41,57),(0x2b886b6073788721b95,42,46),(0x33e9b084d9cc1c55d9d4,43,45),(0x8727de2b02018610a427,45,45),(0x3878f945d7aaeda7bd1c,45,53),(0x27eb6c23ea14389e946a6,46,56),(0x89b78160a2b6cc6c968b,46,57),(0x2b0f42feb5af84c33abaa,48,48),(0x3094ee02841b02a5faeb8,48,56),(0x562a9ac6e50edbe54f31b,49,56),(0x12c903b47997765472c6c,49,57)]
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
theorem conclusion : AffineWireTree.Solves t2273 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2273

namespace W113Vega13.C00.N2274
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2274
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2274.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2244b8a49d81d5828dcd0,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020535053205310530052e0220041d0219020d0f13]⟩,⟨2,0x1e30860e32dd24a65dbc0,0x1001010111200,[.raw 2 0x1f7757f 12 0x1350131012c060139020a04]⟩,⟨2,0x51d8500baf8c5641ef84a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020a04]⟩,⟨2,0x1898cdfae2236e9a88ee,0x110101000112,[.raw 2 0x35ddfd7 8 0x139020a04013002]⟩,⟨2,0x1b8c74d5dd9bc7b8576fc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b020137020a04]⟩,⟨2,0x72ec3adcbb3e6b1ba86,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02013502]⟩,⟨2,0x120b0898c9e42d0b4c0a,0x110101020110,[.raw 2 0x35ddfd7 25 0x5320a310a2f0a2e052d0a2c0a240220061d020d1415013002]⟩,⟨2,0x67ca263445c6143361974,0x1000010201110,[.raw 2 0x1ff7f57 29 0x13a0232397d31032a0329042864223220461d501c141501960002f717]⟩,⟨2,0x1ddbe0bf593b028a3ecfa,0x110101001120,[.raw 2 0x35ddf5f 27 0x12f020f3a053905360a311430142414220a1d04190216040d2317]⟩,⟨2,0x176737cd4103df86f40d2,0x1001010111002,[.raw 2 0x1f7757f 8 0x130020139020a04]⟩,⟨2,0xe3625ce3149b318e030c,0x1001010121001,[.raw 2 0x1f7777d 25 0x1300205320a310a2f0a2e052d0a2c0a240220061d020d1415]⟩,⟨2,0x63e5d3a47bbec1e13da,0x1001010110021,[.raw 2 0x1f775fd 27 0xf3a053905360a311430142414220a1d04190216040d2317012f02]⟩,⟨2,0x2bdcd72f7ff064feb832,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x6a24b5d2bb00ae0f5d80,0x110101000121,[.raw 2 0x35ddfdd 12 0x139020a0401320130012d06]⟩,⟨2,0x20bb33551b6099e77632,0x100101000211,[.raw 2 0x37ddff5 12 0x1390201350131012c020a08]⟩,⟨2,0x7889f88b5ba3539cb6b0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x137020a04012b02]⟩,⟨2,0x6916755df5548493756c,0x101101010021,[.raw 2 0x375ddfd 31 0x53a0f390f3705350530052d0f2b0221121d0219061802172d19013a020a04]⟩,⟨2,0x3b9bc28840d8e69425f6,0x111101010021,[.raw 2 0x355ddfd 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x7d8452bccb0eced96958,0x111101210001,[.raw 2 0x355ddfd 29 0x32397d31032a0329042864223220461d501c141501960002f717013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2274.length) := [(0x36e7ad3c657f1f7ded1b4,10,33),(0x462a28bd26abf9e445b58,13,13),(0x586ad5ef201bc3fc2557e,13,45),(0x3d4a0813d99b934d0d50e,13,53),(0xb1eb4f57ef127ccbc128,13,56),(0x7a9fe7cbeae5cce058592,13,58),(0x4beff248684d2d92463c0,14,22),(0x95ffd86257c910bd8528,14,40),(0x3f0601f8be2c1c56e39ee,14,56),(0x417666aa36c133ceec64,15,22),(0x1b97ce8f40e6bc22b6992,15,48),(0x471ec50aef2149a33eab6,15,58),(0x2d5fd6203bad23d365b90,16,44),(0x151f981d555e1b24bd088,18,44),(0x36a90f9dda03464b5589c,18,46),(0x3c3cadf1ff7a7de649eca,18,49),(0x4f7a6962cb55af42ea512,19,44),(0x4502741f1494de1a60cd0,20,24),(0x4271b3409e69830f2b380,20,32),(0xdeeed7660b018d3f0c78,21,27),(0x9379210f049e6fa5d8,21,28),(0x2eeabf19d3a9cac40ec0,21,32),(0x7bbdcf7c72fab5eeafe0,22,31),(0x554ab6ef2183a515e63c,22,33),(0x1e61d72f32627e20c2aa,22,38),(0x6084666bf80e264e683c6,22,46),(0xdb4cc6f5f267ed0e2dd8,23,34),(0x15e300a1878a37fa42,23,42),(0x67037a8e4fa9e7d9eb4a,24,40),(0x2871522d2908b5f9a0ace,24,54),(0x170ecec1c9d98808a5afc,25,58),(0x4d592ec33b4d777c004,26,44),(0x18ec126014abddff45fbe,26,48),(0x26ac1a8b69dc88ec997f8,26,56),(0x693b0ea8b31b9aae984ae,26,58),(0x5c74d95d478c27b48994c,27,57),(0x39d690dddb16f6add91c4,28,36),(0xbc3dcc832fc652e83d22,28,40),(0x654584c9839d74d2b7b86,28,44),(0xa6b3ad4e3bf8ec4deefec,28,49),(0x66da83ac42a3aec1adea,29,38),(0x574255de257c19152d97c,29,46),(0x9e56a1360ff79df17f66c,31,36),(0x2eced5fab795466d98fa,31,40),(0x2a2cbdda36c0aba8522b2,31,47),(0xa9392dbba7d1b1a8ce64,32,36),(0xdbf016d0f8d9486fbb0c,32,40),(0x74cd2ec9e6e5babcfcca,32,47),(0x39d4d223f7cf5a4bf05f2,32,57),(0x4c15810f61a8efc1a10c,33,40),(0x20295191bbf5930e2098e,33,44),(0x288519501ec335b3ddc16,33,47),(0x8099fe64b30986826ebac,33,56),(0x3a7b622832a3229f85c,38,40),(0xd6f54556013dfff74b7,38,45),(0x9e84e97d599f739702bf,38,56),(0x9b441ccde470adf0c9dc,38,57),(0x38561d4f05f7c9d3e34a,38,58),(0x2bf01cebf36ebb9c405e,39,44),(0x9db9036c6b618feca545,39,46),(0x64fc22b64dd68322c630,39,49),(0xdcda35486cd144dc35a4,39,58),(0xb1c3371b0aeca1a716d7,40,48),(0x75ab628c981deda148cb,40,49),(0xd5b6ddb6557f2705055b,40,53),(0x1987fc3f36638b154a94,40,57),(0x38587f60e6ae6f6f6925,41,48),(0x62b76bfb18c43c5997d8,42,49),(0xd336e1f8292c43a57ad,42,57),(0x1121ff8b36f01e851b94e,45,45),(0x83fc5c40e7a968cbe81c9,46,56),(0x223d7d212fe246bf7fb55,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2274 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2274

namespace W113Vega13.C00.N2279
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2279
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2279.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x75211bbe7436cc499f0c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020a04]⟩,⟨2,0x22a9320a549706f9eb20,0x100100121100,[.raw 2 0x37df75f 8 0x12b020138020c04]⟩,⟨2,0x6e57b35b18967bdc6be,0x100101110200,[.raw 2 0x37dd5ff 14 0x13c01380134012f012b0a013a02]⟩,⟨2,0x2977e701e2cc0c313d10,0x1001010121001,[.raw 2 0x1f7777d 27 0x13002053c05320531052f052e052d052c02210220041d020d0f17]⟩,⟨2,0x212ba626f8e25a49d50,0x1001010110201,[.raw 2 0x1f775fd 8 0x131020004012f02]⟩,⟨2,0x3d4e149cadc8875441d0,0x1001010110021,[.raw 2 0x1f775fd 12 0x1380137012c022208012f02]⟩,⟨2,0x64d77ff7ffbabfa2fc3c,0x1011010001211,[.raw 2 0x1d77f75 14 0x13a02013c01380134012f012b0a]⟩,⟨2,0x433c5e8907da5f9ebe04,0x1000210100100,[.raw 2 0x1ff77df 26 0x13c02323519323230192d012628212a1d141414120a03019b15]⟩,⟨2,0x25242e9156e6e177bf0a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0xf9a322095da2f4a3738,0x1000120101100,[.raw 2 0x1fdf75f 33 0x13b0201aa380196354b314b2e01aa2b0329081e1e1d081c081b081a540d03b319]⟩,⟨2,0x2115e6b062226ae5d0,0x1001011200011,[.raw 2 0x1f75ff5 14 0x13c0135012d020008012b020a04]⟩,⟨2,0x983157bb790e04c12d8,0x110101001120,[.raw 2 0x35ddf5f 12 0x12f0201380137012c022208]⟩,⟨2,0x17b868cad017857dcd8a,0x110100201110,[.raw 2 0x35dff57 12 0x12f022204013b0138013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2279.length) := [(0x26c3b2fb6b7a06afaeb8,0,16),(0xb5e9356fcb6f2205f4,0,40),(0xbcdcfaa1ecdb54aa2,6,40),(0x13ce13d7efdd34dbb24f8,13,35),(0x7ee6fe235d67a43f6b1e,13,43),(0x2bc8ab83b9cb82a854,13,52),(0x15bb885abb606d97e324,14,48),(0x594cf4745411d66e1108,14,53),(0x11d579ce2dc514b1cfd9a,14,55),(0x35bb438b3f67411273dc,15,35),(0x1d97fe2477218fbe9fc4,15,44),(0x232f779974f08ec652bc,16,43),(0xfbf764bcf791d6df082,17,48),(0x165bbdb67b60c9005754,17,55),(0x4eb3dbc258211deeb10,18,44),(0x3edd6e6893540aa44220,18,48),(0x427d708ca57ef74718cc,18,49),(0x8234cd3ffb155798c0ac,18,58),(0x7bf6ce7e313de75b61c8,19,44),(0x1bc050099477104916a4,20,35),(0xd2fa9c3a0d83559825d0,20,43),(0x2ef6fb23eebe31cbf4a8,21,50),(0x2e2e04194283120d6988,22,27),(0x510950ef0a54ace86a66,22,46),(0xfbbb72fcffc92c95430,22,49),(0x9a4566ae6b57bcf2e512,22,54),(0xde25e6de550621aa2f44,22,56),(0x60adc4e53831c2865fe4,22,58),(0x2dce5f6e89e5f628f8f4,23,59),(0x61b9052ab4bcf1ff0660,23,60),(0x24d86e5e7c0fe2a06e04,24,29),(0xc050048ae6f5f471e0,24,60),(0xe2c6cdfa9aee6e2d90d2,25,45),(0xbbf964e5cce5933421b4,26,34),(0x3470db3207a58ecd602,26,44),(0xb26462c694ec9418e0d8,26,60),(0x5c97c9737ddbfafe24e8,27,29),(0x53a46c4338397996264c,27,34),(0x3b7890b4860b3b0cfce0,27,45),(0x139e8ec5e37f1293e72c,27,47),(0x4efad441962e6b647794,27,59),(0x41371d4328b381ca5d74,27,60),(0x4af960e09cfbbdd4214c,28,29),(0x28b0ae6b7a767629680,28,56),(0x5602b34475e7f89359d0,29,29),(0xdb52579a4a80f58321c,29,32),(0x52ed0edc05e42295f3c,29,38),(0x53e43834e46595026e2,29,39),(0x43f7065f3db7af773450,29,45),(0x95129441d4047c8c2ec2,29,49),(0x71562a9a4631a1d1ae16,30,60),(0x84fe74346b1021ffaf0,31,47),(0x251bc7e9081e5f556b2c,32,45),(0x1499cd1403910706464fc,32,47),(0x8900e1f4569440bb7c28,33,34),(0x517b8deddad4b085ac98,34,56),(0x562fe3d6cd513473cd6c,35,38),(0x3d17159c4ec31cc91a10,35,41),(0x5e005ab7afec56ac2d9,38,44),(0x2f7d6a9dbee84a3c52c,38,47),(0x12e6f5a8034a2379c40f,38,55),(0x417e10c2f3d4689c8155,38,59),(0x27cccfe7b93e4a5bd4f,39,43),(0x239f1b3f38e645f1d11,39,48),(0x5d2d3158bce4d9b8e22,39,53),(0x10e1b4ca5a22a40728c5,40,43),(0x1ae6fff3907b47329b4e,40,44),(0x9e56a651e445dfb9e14,40,46),(0x109b76609b0f3d3a6221,40,48),(0x80164b3faf8fda42ded,40,53),(0x28c6897994ff562b4fe9,40,56),(0x999a928e7d19165d802,41,60),(0xff1a2a80f867cb4f7cc,42,44),(0xa82e2d90125e69b1986,42,58),(0x9fee6368ec5d5820376,42,59),(0xd977e3b749d3fa91a8bb,43,45),(0x12d62040aa5d09cd6bad,45,56),(0x9ab1948ddf66d1a3dc3f,50,52)]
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
theorem conclusion : AffineWireTree.Solves t2279 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2279

namespace W113Vega13.C00.N2280
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2280.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x17877fd32f3f4d7efe476,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020a04]⟩,⟨2,0x508a3e955c399a0e393e,0x1000100121100,[.raw 2 0x1fdf75f 33 0x12c0201aa380196354b314b2e01aa2b0329081e1e1d081c081b081a540d03b319]⟩,⟨2,0x1bd3de8b62b8c507d67f4,0x1001010100120,[.raw 2 0x1f777df 8 0x13602013c022404]⟩,⟨2,0x6f32dca6e016fd2bec0,0x1000100211100,[.raw 2 0x1fdfd5f 37 0x12c0201fa3b01af3602933501af2e042a0b2807842301c822281e01d21d281b2819058a19]⟩,⟨2,0x81cb964138a7a45c1418,0x100100121100,[.raw 2 0x37df75f 8 0x12b020138020c04]⟩,⟨2,0xacf3d0a8407a0ffcdee,0x1000110201100,[.raw 2 0x1fd7f5f 19 0x13b02193c012a012978230a20181d0a1a550f]⟩,⟨2,0x1093c6f48ebba04370aa2,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x31f5047fce54824231a,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x3e28b2334fb7e2db16c8,0x1001210110001,[.raw 2 0x1f775fd 25 0x233b05340a311430052e0a240a22101d0215020d1915012f02]⟩,⟨2,0xc3757e6697903dfb8906,0x1001010120100,[.raw 2 0x1f777df 8 0x13102013c022404]⟩,⟨2,0x22513353a4b315c3d27a,0x1001010110021,[.raw 2 0x1f775fd 12 0x1380137012c022208012f02]⟩,⟨2,0xd3f8490f046c9be70fa,0x1001010110201,[.raw 2 0x1f775fd 8 0x131020004012f02]⟩,⟨2,0x5917464869e69fad103a,0x110101011021,[.raw 2 0x35ddd7d 8 0x13c022404013602]⟩,⟨2,0x180dd1c4bc743289ec88,0x1001021110001,[.raw 2 0x1f7d5fd 10 0x13b0138013406013202]⟩,⟨2,0x35eb7b709d1a1829bdaa,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x1984b40309ba27c5d2d6,0x1011011020011,[.raw 2 0x1d75ff5 8 0x138020c04012b02]⟩,⟨2,0x4114ed3782e09a2eae6e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x137020a04012b02]⟩,⟨2,0x39491cc30c7b89b180fa,0x110101021011,[.raw 2 0x35ddf75 8 0x13c022404013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2280.length) := [(0x7e45c737acd6ec196a8,13,40),(0x28f960182f0b899c9880,13,52),(0xd40ae804cc4dad55344c,13,55),(0x8b6ca59832fbc89e723a,13,58),(0x2d2127243ddb5d09c8a32,13,60),(0x341dd70ee1cce6147cc0,14,35),(0x219c327cbe68b09909ffa,14,46),(0x15a71103092dae86166de,14,52),(0x1179665e98d6ed9cd91b8,15,47),(0x90813dec8ec4f7719648,15,52),(0x67fa6dfa8de28a23d00a,15,55),(0x5c5d3a3f5531c8db1078,16,44),(0x269daa0a3c71cacb3c11a,16,58),(0x5be03f98d2a9416ec0a4,16,60),(0x7577306f126722d2d20,17,34),(0x23849768d0b46473ed58,18,33),(0x7f97840f30a2c6dd1e2e,18,43),(0xcd3b7a907912ad80b16c,18,44),(0x7088c909c328cee3b1c,20,45),(0x2bc2d56217637cb7e324,21,29),(0x8f7779103bdfc20a36d8,22,25),(0x3cc9477b40f922203080,22,26),(0x176cd73760f6d8b43c24,22,32),(0xfecd3824e225a9341004,22,46),(0x28cb6215d047fa956284,22,49),(0xd5dce22d0ec3e77e1108,22,51),(0xd86806f47458cf885724,23,29),(0x845f4739697e4566ae0e,23,59),(0x3ab8b03b95735bd66204c,24,34),(0x10ec2663ed222f483a7ec,24,35),(0x525efcd20bcb1235107e,24,45),(0x12781a49676373ac37ffe,25,54),(0x2738786fe330a31c77e3c,26,35),(0x3b72dd480aeefdcad800,26,48),(0x13e4532838e4a2217b0d0,26,52),(0x4339cbc31eed0c3ea390,26,55),(0x403d3ffb159fcb4059712,26,59),(0x27b66b530f526abc8244,27,28),(0x7286956db2a4560ec280,27,29),(0x22cee45ed11846b692584,27,59),(0x190d069963bd6f810d8e0,28,29),(0x36bc64b6f6e9c5d1f182,28,56),(0xb01a36dab013f53cb94c,29,29),(0x96e8d42f2cfcf897dd1c,29,32),(0x3a9be98d4690f6f50f0c,29,38),(0x26700b78d1d92b913a8a,29,39),(0x6ef43df03883648678c,29,42),(0x1458093682757aa325014,31,44),(0xcee7fb61fff0fb76cfea,32,57),(0x2cf8aa757916be1b30ea4,33,44),(0x27c48883de807399dc0a,33,47),(0x1a85d575aa4b3ba90bcaa,35,38),(0x147cbaaa0edc02c28ca50,35,42),(0x29ef53a54473b8c42eda,36,38),(0x14c2833cda49a7a219e,38,40),(0x27479251082193f4ed90,38,47),(0x444f76e33a92a65e1c1a,38,55),(0x1a5aa06dc695875efb4bd,38,59),(0x11570c94859507241a32,39,56),(0x4e2ba011b67a007a3d55,39,60),(0x54ca94be23870ef7a357,40,44),(0x4741dba33d4d7f6ae322,40,48),(0x4a15ec9a5a7f20f9ab5b,40,49),(0x11c35155a48da053f7d9,40,50),(0x16b8453b1fd934dca623,40,55),(0x377f04e479261d8c1106,40,56),(0x3ef7112f6bcc412fb215,40,58),(0x4f94df47b79cdc3ef6bb,40,60),(0x3df73b5dc6d9f13f4d4f,41,49),(0xce83315df0c8421f365,41,52),(0xe5bd3c27067ffbb9c20,41,59),(0x15ac77adacb081119516,42,46),(0xc2b7f4567c9ae7734514,42,59),(0x12cacbe1b33ac77bc0ca4,45,45)]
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
theorem conclusion : AffineWireTree.Solves t2280 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2280

namespace W113Vega13.C00.N2281
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2281
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2281.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,50601,0x1001010101120,[.raw 2 0x1f7775f 8 0x13302013b022404]⟩,⟨2,0x611e3,0x1001010100120,[.raw 2 0x1f777df 10 0x13602013b0224020306]⟩,⟨2,0x35614,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c02013b0139013706]⟩,⟨2,58573,0x1000100121100,[.raw 2 0x1fdf75f 35 0x12c0202933b08813805ee3501c83102932e08812b162903266e1b1e1a039a0d129517]⟩,⟨2,63416,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,38290,0x100100121100,[.raw 2 0x37df75f 8 0x12b020138020c04]⟩,⟨2,34670,0x1001010110021,[.raw 2 0x1f775fd 12 0x13b01360130022408012f02]⟩,⟨2,46732,0x110101020110,[.raw 2 0x35ddfd7 25 0x5320a310a2f0a2e052d0a2c0a240220061d020d1415013002]⟩,⟨2,39645,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,25683,0x2010110101100,[.raw 2 0x3dd775f 10 0x13902013b0137012c06]⟩,⟨2,13542,0x2101001010011,[.raw 2 0x377ddf5 10 0x13b0137012c06013902]⟩,⟨2,12409,0x1211011000011,[.raw 2 0x1d75ff5 10 0x13b0139013706012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2281.length) := [(16306,0,0),(30442,0,1),(30846,0,2),(30716,0,3),(31290,0,4),(30897,0,5),(31399,0,6),(31224,0,7),(32145,0,8),(30680,0,9),(30906,0,10),(31342,0,11),(30876,0,12),(0x125673,0,50),(14993,1,1),(30252,1,2),(31744,1,3),(32012,1,4),(31265,1,5),(31363,1,6),(31622,1,7),(31627,1,8),(31854,1,9),(31570,1,10),(31362,1,11),(31708,1,12),(15923,2,2),(31288,2,3),(30962,2,4),(31904,2,5),(31526,2,6),(31292,2,7),(31017,2,8),(31144,2,9),(31290,2,10),(31448,2,11),(31388,2,12),(15564,3,3),(31232,3,4),(31159,3,5),(31314,3,6),(30622,3,7),(30518,3,8),(30994,3,9),(31268,3,10),(31448,3,11),(31254,3,12),(0xd733a,3,44),(16070,4,4),(29571,4,5),(30394,4,6),(31344,4,7),(31150,4,8),(30728,4,9),(31520,4,10),(30898,4,11),(31498,4,12),(16492,5,5),(31631,5,6),(30980,5,7),(30288,5,8),(31548,5,9),(30871,5,10),(31165,5,11),(30841,5,12),(15418,6,6),(31594,6,7),(30895,6,8),(31368,6,9),(31107,6,10),(30725,6,11),(31100,6,12),(0x3cd5b,6,45),(15153,7,7),(31349,7,8),(30788,7,9),(30784,7,10),(31532,7,11),(30766,7,12),(16523,8,8),(31249,8,9),(30135,8,10),(30463,8,11),(30092,8,12),(15801,9,9),(30692,9,10),(31024,9,11),(30668,9,12),(0x3f4e66,9,35),(45236,9,40),(0xf67f9,9,45),(15868,10,10),(31578,10,11),(31694,10,12),(15490,11,11),(31552,11,12),(15832,12,12),(0x5ef6c,13,47),(8072,13,55),(0x61764,13,58),(0x797da,14,35),(0xf7c38,14,36),(0x29532,14,48),(0x6cf83,14,55),(0x3f417,15,55),(21740,16,44),(8348,17,55),(1648,17,57),(0x58705,18,44),(30888,18,50),(85360,18,55),(23906,18,57),(0x8cb0b,21,57),(12671,22,44),(79342,22,55),(0x55fa2,23,34),(10921,23,40),(0x18fd3,23,45),(23452,23,50),(0x3c00f,24,34),(3352,24,40),(0x3938e,26,55),(0x67125,27,35),(48172,28,34),(0x38c3e,28,44),(0x6e5e8,28,50),(0x284f7,28,55),(0x37374,28,57),(24109,29,40),(44165,30,44),(0x4e229,30,55),(0x9257f,31,44),(0x1bbc6,31,57),(0x77b73,32,55),(0x559cd,32,57),(0x221b0,33,44),(10818,33,55),(0x3a908c,34,49),(0x1ba712,35,49),(0x1b1b9,35,58),(0x31eec0,36,47),(0x592a34,36,49),(0xfbc18,36,58),(204,38,40),(35292,40,48),(38886,40,49),(41160,40,56),(555,40,59),(0x1de5cd,43,57),(0x2c8fe,44,48),(0xd5b7b,45,49),(6989,45,58),(22432,46,48),(28207,46,53),(0x5ab16,47,49),(0x11084d,47,50),(0xc8ea9,47,56),(66397,47,57),(0xd7f2a,48,55),(0x5ff75,49,53),(72037,50,53),(0xc3bf1,51,57),(0x8c978,53,55),(0x72dfb,54,54),(12276,54,57),(0x6f368,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(652,![16,-12,10,-13,-40,38,14,3,30,16,-31,-11,-31]),(576,![40,-20,26,-10,-5,-2,1,2,-10,-34,8,11,8]),(1803,![20,3,-11,-10,20,-35,-9,5,40,-5,-12,-10,-12]),(1584,![10,-3,2,19,-14,-1,-28,40,-3,11,10,-26,10])]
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
theorem conclusion : AffineWireTree.Solves t2281 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2281

namespace W113Vega13.C00.N2282
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2282
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2282.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1f989420b33c7f6,0x1000100211100,[.raw 2 0x1fdfd5f 25 0x12c02643a19387d35022a032901c82332221e1b1e1601e113]⟩,⟨2,0x33c0d2d95b0e326,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020a04]⟩,⟨2,0x383a7a77f575018,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13602013a0135012c020a02000a]⟩,⟨2,0x22a6498eb066600,0x100101211000,[.raw 2 0x37ddd7f 23 0x13a0135012c0605310a240a22021d04160215020e0f0f]⟩,⟨2,0x29e5dee1f1b30,0x100101210000,[.raw 2 0x37dddff 22 0x13a02012a01290128012701261421141a461601af11]⟩,⟨2,0x230a98a307344a8,0x1001010121001,[.raw 2 0x1f7777d 35 0x13002233a05391e3823325f31019b2f01822e232d01a02c0129421d0c0f0e0d01e11b]⟩,⟨2,0x8ba3815efe1354,0x100100121100,[.raw 2 0x37df75f 8 0x12b020138020c04]⟩,⟨2,0x395543f89784e8,0x1001010211001,[.raw 2 0x1f77d7d 31 0x130023c3a05391436282f192e052d142c012a0820101d121604150610501b]⟩,⟨2,0x159de74a84d1358,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0xa5e6fa16c2a1a0,0x1011010200111,[.raw 2 0x1d77fd5 23 0x5310a240a22021d04160215020e0f0f013a0135012c06]⟩,⟨2,0x8ff2f96a93b6e0,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013a02]⟩,⟨2,0xd7bd304655dd0c,0x1001010110021,[.raw 2 0x1f775fd 12 0x1380137012c022208012f02]⟩,⟨2,0x447d00a57a27d8,0x110101020110,[.raw 2 0x35ddfd7 35 0x233a05391e3823325f31019b2f01822e232d01a02c0129421d0c0f0e0d01e11b013002]⟩,⟨2,0xe0c31e23f5ab24,0x110101211001,[.raw 2 0x35ddd7d 14 0x13a0135012c020a02000a013602]⟩,⟨2,0x1f7deb829a8ab58,0x1010120101100,[.raw 2 0x1ddf75f 10 0x1390201380137012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2282.length) := [(0x20e4735184cba06,3,38),(0x6ee44168f25345e0,9,36),(0x3f68be321941904,9,57),(0x510c2584b60f30,13,13),(0xd0cbecb24a7a608,13,35),(0xaa482407ea1127a,13,44),(0x34a4ac6ef6ba0f0,13,48),(0x6187994b6a7dc5c,13,53),(0x536cd6044ea3514,13,55),(0x2a259cba052f688,14,36),(0x21f6d3b81af48bc,14,48),(0x3ea31df37e50ae8,15,44),(0x819b20cd8af08f8,15,47),(0xb557d06d2c59d4,17,58),(0x62461d80960068,20,24),(0x2a2d6ba7633a0e8,20,44),(0xa0c6595c2122db0,20,48),(0x51a09a60cb6a028,22,24),(0x2384eb18d8632a8,22,29),(0x36f9541f234c39e,22,44),(0x9151ac466bf1f18,22,49),(0x7f729dbd19951a8,22,50),(0x5ef380c59f45424,22,56),(0x1397cb02c1a4e4,23,58),(0x2de6b80880890d0,24,29),(0x202e78122b6ae1a,24,44),(0x1cea844bd7e6880,24,45),(0x5a6b02ca1f36144,24,48),(0x483ac53c92f35a4,24,57),(0x19705dc5832c2f74,24,58),(0x79e868c91786d84,26,44),(0x5a5661aac254a5e,26,55),(0x4ef4b2207acd740,27,36),(0x9c7f5ab4351e84c,27,57),(0x4db91ab31323608,29,29),(0x147f2e1ef2c07ec,29,45),(0xf47bbc4ef2140,29,48),(0xe5a436ffd5b0090,29,49),(0x3803bdf33f62210,29,50),(0x2075efa4df2b3f4,29,51),(0x9c422315986a518,29,53),(0x1ad38dbe6fc00cc,29,56),(0x41c09755f9548,32,40),(0x62538f19a08d370,33,44),(0x85406e66ff4af48,33,55),(0xd4100ab3907aac0,34,49),(0x9c97cae0bbc9b44,34,56),(0x3a34f5286b3a40,38,47),(0x40440dac18fdab,38,53),(0x8decf42299a61,38,55),(0xa6da5987aa151a,38,58),(0xab76f76fc89f1a,39,47),(0x7dd8175b22c1bc,40,43),(0x1693870db0ae44,40,44),(0xba193af5934316,40,46),(0x19e0521d8fec19a,40,48),(0x6eec78cd1e3718,40,49),(0xa90f61765a0e70,40,52),(0x2b5ffbdb927946,40,56),(0x7a05656cb3d79e,41,47),(0x7ff162609f5732c,43,55),(0x4e4be5705de4da2,44,50),(0x4e4be5705de4da2,45,45),(0x6435427734feb6e,45,55),(0x133085fd9f956b2,46,55),(0x105df8f6450601b0,47,50),(0x9a5237c4c42091a,47,58),(0x1a749fbd2adcb476,48,50),(0x2c6462354ded1aa,49,53),(0x21734e4eef9f8b95,49,55),(0x7ada10448f4cb24,50,51),(0x1ae2fe17bacfd74e,51,54),(0x4b8f32dd8f8c08,51,55),(0x138dc44302350917,53,55),(0x250018907918f82,55,55),(0x86dd45aa1395be8,56,57),(0x6fb75bfc67a0f96,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t2282 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2282

namespace W113Vega13.C00.N2283
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2283
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2283.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2b7ac,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020a04]⟩,⟨2,89790,0x1000100121100,[.raw 2 0x1fdf75f 33 0x12c024b3901aa384b354b324b314b2e5f2b0329081e261c081b081a540d03b31b]⟩,⟨2,6474,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c02053905350531052e0220041b0216020e1411]⟩,⟨2,56080,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02013502]⟩,⟨2,36629,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,6464,0x1001010110021,[.raw 2 0x1f775fd 27 0xa3905380f360f30052c1e241422021d02190216040d1e17012f02]⟩,⟨2,0x3c0b3,0x1001010100120,[.raw 2 0x1f777df 14 0x1360201390130012f0224020a0a]⟩,⟨2,0x18b23,0x1001010101120,[.raw 2 0x1f7775f 10 0x1330201390224020a06]⟩,⟨2,30350,0x100100121100,[.raw 2 0x37df75f 8 0x12b020138020c04]⟩,⟨2,35193,0x1201001110001,[.raw 2 0x1f7d5fd 6 0x13402013202]⟩,⟨2,0x1dc78,0x110101011021,[.raw 2 0x35ddd7d 14 0x1390130012f0224020a0a013602]⟩,⟨2,17681,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,38156,0x110101020110,[.raw 2 0x35ddfd7 25 0x5320a310a2f0a2e052d0a2c0a240220061d020d1415013002]⟩,⟨2,26973,0x101001020011,[.raw 2 0x377dff5 25 0x13902143814320531052e2d2c012806150210040f0a0a2815]⟩,⟨2,9048,0x1010110121100,[.raw 2 0x1dd775f 25 0x143814320531052e2d2c012806150210040f0a0a2815013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2283.length) := [(3854,0,0),(8178,0,1),(8956,0,2),(7737,0,3),(7496,0,4),(8346,0,5),(7949,0,6),(7927,0,7),(7721,0,8),(7776,0,9),(7997,0,10),(8165,0,11),(7846,0,12),(0xc63d5,0,44),(0x4b48a,0,50),(4468,1,1),(8368,1,2),(7385,1,3),(7540,1,4),(7928,1,5),(7991,1,6),(7555,1,7),(7861,1,8),(8002,1,9),(7615,1,10),(7391,1,11),(7594,1,12),(3742,2,2),(8075,2,3),(8084,2,4),(7623,2,5),(7499,2,6),(8101,2,7),(7890,2,8),(7520,2,9),(7627,2,10),(8219,2,11),(7864,2,12),(3951,3,3),(7713,3,4),(8645,3,5),(8288,3,6),(8088,3,7),(7986,3,8),(8243,3,9),(8136,3,10),(8258,3,11),(8063,3,12),(0x277842,3,50),(3873,4,4),(8552,4,5),(8471,4,6),(7991,4,7),(8247,4,8),(8474,4,9),(8259,4,10),(7777,4,11),(7946,4,12),(3703,5,5),(7403,5,6),(8378,5,7),(8041,5,8),(7619,5,9),(7859,5,10),(8561,5,11),(8171,5,12),(3640,6,6),(8474,6,7),(8782,6,8),(8181,6,9),(7682,6,10),(8294,6,11),(7639,6,12),(0xb5114,6,34),(3965,7,7),(7701,7,8),(7967,7,9),(8392,7,10),(8044,7,11),(8395,7,12),(3925,8,8),(8290,8,9),(8600,8,10),(7378,8,11),(8406,8,12),(4159,9,9),(8109,9,10),(7723,9,11),(8142,9,12),(516,9,45),(4019,10,10),(8222,10,11),(7779,10,12),(0x1de05,10,47),(0x12bb1d,10,53),(0x1762fd,10,55),(4336,11,11),(8511,11,12),(3878,12,12),(17317,13,40),(0x12af0f,14,35),(0xf4c4e,14,36),(0x1a351,14,47),(0x8eae4,14,55),(0x8c9f2,15,47),(0x35f4d,18,44),(1365,20,40),(0x3e956,22,35),(4206,22,39),(12843,22,40),(0x74f1c,22,46),(0x24c7e,22,49),(0x23ef4,22,54),(39320,23,34),(0x1ef3c,23,44),(32188,23,45),(0x3851f,23,50),(0xd39f7,24,35),(0x167776,24,36),(36270,24,40),(38421,24,45),(3815,25,44),(21234,26,40),(0x514de,26,44),(14673,28,40),(96435,28,45),(14017,28,50),(7097,29,40),(0x3f37f,29,44),(83069,29,56),(0x62ce1,31,44),(56176,31,47),(199,32,40),(0x81eab,32,55),(19760,33,44),(0x2cdda,34,48),(0xf2005,34,49),(89895,35,40),(0x16d6a5,35,44),(0x122648,35,49),(0x147551,35,54),(0x23c32,36,38),(0x31d37c,36,46),(0x1e787b,36,57),(1331,38,40),(7102,38,47),(30504,39,54),(8617,40,50),(31368,40,56),(23156,40,57),(0x7b8d6,45,57),(69783,46,47),(0x32879,46,55),(93536,47,50),(0x8fb2d,47,56),(0x18a5a5,48,55),(0x12708d,50,57),(0x8af8e,54,54),(0x71a96,55,56),(0x17a37d,55,57),(0xc04a8,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(43605,![2,1,0,1,3,-4,-3,-1,-2,-2,3,1,4]),(416,![16,-18,21,2,-22,25,-12,10,-22,-25,-4,40,4]),(6008,![0,0,1,0,0,2,4,-2,-3,0,2,-2,3]),(259,![4,3,-10,1,5,-16,-40,22,32,-2,-19,17,-27]),(874,![13,20,-19,23,31,-40,-10,-1,-2,-10,-2,-6,10]),(597,![14,-6,0,-22,5,-5,-26,21,40,-17,20,-19,-31])]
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
theorem conclusion : AffineWireTree.Solves t2283 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2283

namespace W113Vega13.C00.N2286
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2286
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2286.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1ffa816260e4c7266,0x110010001211,[.raw 2 0x35f7f75 10 0x1350201340209020606]⟩,⟨2,0x561274c9c0098f00,0x110010001121,[.raw 2 0x35f7f5d 19 0x135020a2d0a24011d011b0118011401120a0f]⟩,⟨2,0x232e15e2ace80ffa8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x86dd4fcba76df16,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0xb17dee4105d3d33a,0x1000100121100,[.raw 2 0x1fdf75f 14 0x12c0201350133012d020902070a]⟩,⟨2,0x24b2de7b35e86758a,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x2d46bb4af54d77da,0x1001101110200,[.raw 2 0x1f5d5ff 10 0x1340209020606013502]⟩,⟨2,0x76a501611ebbf462,0x1001010121001,[.raw 2 0x1f7777d 25 0x1300237340a333c320a310a2f372e3c2d02261621161d7815]⟩,⟨2,0x99a8c0dfa01b771c,0x1001010121110,[.raw 2 0x1f77757 17 0x53519321e2d0126141a0218370d013302]⟩,⟨2,0xc2cdb042b86d8d14,0x110110001120,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩,⟨2,0x2de1b44e7197df208,0x110101020001,[.raw 2 0x35ddffd 17 0x13302053519321e2d0126141a0218370d]⟩,⟨2,0x30f388a8b72fed8a,0x1001001110021,[.raw 2 0x1f7d5fd 8 0x12d020004013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2286.length) := [(0x11028b0198650b64c,3,40),(0xbc32b81b5492c5cd4,9,18),(0x1938eeb6c824eb47c,9,39),(0x36fac0b373e1a74b8,11,22),(0x27d5efce4302b4e,12,40),(0x2a67b13602fd450b4,13,45),(0x36acad84e302ed3e6,13,47),(0x3fe6826acffb24fac,13,52),(0x14029493595cd54dc,14,18),(0x2d12262d4aee83394,14,34),(0x18d589c167b004c4,14,39),(0x4a99a2928867eac0a,14,45),(0x323f554e61598c800,14,51),(0x3afca044adabcc81a,14,52),(0xca0b3c78154cccfec,14,53),(0x2b82eeff073bf1b88,16,35),(0x30b61f3d08fb49c54,16,45),(0x18598100805d1736a,16,53),(0x255e24c389121e58,17,39),(0x26eb251b94ad76432,17,45),(0x312b43c281b44ce9e,17,52),(0x39006a0fb7dbd958,17,53),(0x2f06227d82f926c4,18,38),(0x10c8a9e67c2ebeec,18,39),(0x3bd7da722e32f570,18,40),(0xb6f0eeebcd9ad7f6,18,43),(0x7e34cac98f8537972,18,45),(0x4cf523157e2160fa8,18,49),(0x3e8da6acacaad3dda,18,51),(0x3ccfbfabc50fcb02e,18,52),(0x152c1ed2a5a06de912,18,53),(0x235894ec02f625fe4,19,45),(0x7b4994fd0dc1d1d50,20,49),(0x663dbdeecb9428f4,21,25),(0x1a73d7528146b3234,21,36),(0x26ab3b1b16e06e36,21,39),(0x2a36efa41f6789cd0,22,37),(0x2fb12b1145186188,22,39),(0xd40f8a7cf9ca410,22,40),(0x67ac1aba8601b764,22,43),(0xd385b41d3e5123f90,22,51),(0x1d72353c25e72faf4,22,52),(0xb45c27be23a23050e,22,53),(0x59536334b1afcf76,23,39),(0x1286f850e4b2bfd0a,23,51),(0x44561a670d5a7ba10,24,48),(0x98866700caaab4d6,26,53),(0xeda09f5318d7484,27,39),(0x162167150b9f98c2a,27,50),(0x7da5d24a985949c,28,39),(0x1393e37da40cdec2,29,39),(0x3fa9ee81f5c7837e,29,42),(0x5a6583162d104a8bc,29,43),(0x51b2080b7da07ba68,29,51),(0x6143f9996fea24e4,31,45),(0x704353f25ccdea3ca,31,50),(0x94ae63565ff248cac,32,36),(0x11f6148540b4008ac,32,45),(0x2b6957e9e8476909a,32,50),(0x4d4d8356502d4bdba,33,45),(0x562e09fcec6b3b46,33,52),(0xc324c480943a550e,35,42),(0x25ea8f55a81704e2,36,38),(0xd2b9ccae359bc926,36,46),(0x10dbc6f37febfba934,36,49),(0x3e43f32409512b86,39,44),(0x1144636ab0f77c634,39,47),(0x4580c505aae09cbf,40,44),(0x104280670a874cf6,40,47),(0x1a011357225fc78a6,40,51),(0x3856afb89daa24079,43,43),(0x124f7f78369d04cf04,43,44),(0x24503f58ba3e75fe9,43,47),(0xbf4e72100971c67cc,44,53),(0x31ceb5a4bf28324a5,45,46),(0x39f878b865ecef532,47,50),(0x14d20f4317039ad19f,47,51),(0x8bca1dfd3c9176298,47,52),(0x7c5e30119114794d9,48,49)]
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
theorem conclusion : AffineWireTree.Solves t2286 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2286

namespace W113Vega13.C00.N2287
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2287.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,77381,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x2203f,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13502012e020304]⟩,⟨2,0x21bb8,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,74033,0x1001102111000,[.raw 2 0x1f5f57f 8 0x135020304012e02]⟩,⟨2,91893,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013502]⟩,⟨2,98917,0x110102001110,[.raw 2 0x35dff57 10 0x12f0201350130012e06]⟩,⟨2,0x3891b,0x110101020001,[.raw 2 0x35ddffd 17 0x133021e3205311e2d0126161a0a033c0d]⟩,⟨2,63356,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,21257,0x110121000110,[.raw 2 0x35ddfd7 10 0x1350132012e06013002]⟩,⟨2,46357,0x1001010121110,[.raw 2 0x1f77757 17 0x1e3205311e2d0126161a0a033c0d013302]⟩,⟨2,17603,0x110210001110,[.raw 2 0x35f7f57 8 0x132020135020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2287.length) := [(6970,0,0),(13259,0,1),(13828,0,2),(14166,0,3),(13261,0,4),(13029,0,5),(14309,0,6),(12871,0,7),(13447,0,8),(13057,0,9),(13599,0,10),(13655,0,11),(13263,0,12),(0xd62d1,0,35),(0x228383,0,50),(6532,1,1),(12583,1,2),(13141,1,3),(13784,1,4),(14054,1,5),(12852,1,6),(14132,1,7),(13654,1,8),(14010,1,9),(13564,1,10),(13482,1,11),(13922,1,12),(6406,2,2),(13962,2,3),(13553,2,4),(13581,2,5),(13927,2,6),(13511,2,7),(13657,2,8),(13587,2,9),(13813,2,10),(13745,2,11),(13695,2,12),(0x2598a,2,50),(7202,3,3),(13201,3,4),(12838,3,5),(14647,3,6),(12593,3,7),(13386,3,8),(12899,3,9),(13715,3,10),(0x3f578e,3,11),(13173,3,12),(0x19a13,3,40),(0x229c59,3,43),(0x2fc095,3,52),(6808,4,4),(13499,4,5),(13052,4,6),(13480,4,7),(13407,4,8),(13566,4,9),(13380,4,10),(13434,4,11),(13600,4,12),(6841,5,5),(12919,5,6),(13848,5,7),(13429,5,8),(13628,5,9),(13180,5,10),(13194,5,11),(13353,5,12),(7543,6,6),(12726,6,7),(13507,6,8),(12778,6,9),(13592,6,10),(13607,6,11),(12874,6,12),(0x39d042,6,50),(7032,7,7),(13486,7,8),(13718,7,9),(13066,7,10),(13088,7,11),(13316,7,12),(6726,8,8),(13402,8,9),(13354,8,10),(13361,8,11),(13271,8,12),(6833,9,9),(13268,9,10),(0x4b8dc4,9,11),(13548,9,12),(15454,9,39),(0xa91ac,9,52),(6798,10,10),(13578,10,11),(13544,10,12),(5825,10,39),(6797,11,11),(13542,11,12),(0x2983d,11,14),(91173,11,22),(6906,12,12),(0xd008a,12,35),(0x105820,12,43),(0x6e48c,14,45),(28694,14,48),(46657,17,48),(0x1b899,17,50),(0x136d01,18,35),(0x946b0,18,45),(0x73ee5,18,49),(0x6732c,18,51),(49875,19,50),(0x685d0,22,35),(6624,22,39),(7945,22,40),(0x20bb2,22,43),(0x79afe,22,51),(55167,23,48),(0x37477,23,50),(0x6cfbe,24,45),(68958,25,34),(0x7e331,25,45),(66726,25,50),(71000,26,45),(0x37d0e,26,50),(0x1cf84,27,50),(0x136cc2,29,35),(172,29,40),(0x4f808,29,43),(0x5f63e,29,51),(0x62343,30,50),(0x21aa6c,34,49),(0x3fb7c,34,51),(0x2a5a75,34,53),(0x281eb5,35,36),(85213,35,42),(0x9cefe,35,52),(0xf85db,36,43),(0xa8e7a,36,49),(0x2de9c7,36,51),(5915,38,48),(18416,39,44),(23526,39,51),(7641,39,52),(251,40,40),(24177,40,47),(44257,40,51),(0x11d099,43,44),(0x1304f5,43,50),(0xb33d0,44,45),(0x103a0d,44,48),(0x21127,45,45),(0xa35a2,45,47),(0x740cd,45,50),(0x5053a,45,52),(0x4f40d,46,48),(0xc68fc,46,52),(0x5189e,47,51),(0xfa3d7,48,48),(0x2dee8,49,52),(0x7d764,50,52),(0x1c85a2,51,53),(0x1052e7,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(938,![4,3,4,7,14,-16,-27,-28,-12,3,22,21,40]),(48575,![1,1,3,-1,1,-1,0,0,-2,0,-4,2,-1]),(46870,![2,-2,-1,-4,3,-2,-1,-1,3,-2,0,1,-2]),(819,![23,-20,7,33,-8,-16,40,-23,1,-16,9,9,-8])]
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
theorem conclusion : AffineWireTree.Solves t2287 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2287

namespace W113Vega13.C00.N2289
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2289
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2289.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1a1e2a7ad795f8e69e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x646f50f022af0cdc8,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c021e350a34053305320a31012602200e1d0e19020d2d15]⟩,⟨2,0x16383b7b9bde27ae46,0x110010001121,[.raw 2 0x35f7f5d 19 0x135020a2d0a24011d011b0118011401120a0f]⟩,⟨2,0x1a32592ab496a1f624,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x226a7ab94aa63d228,0x1001010121001,[.raw 2 0x1f7777d 25 0x130023733373237311e2f052e372d052c012a1421021d5515]⟩,⟨2,0x292a03f8d18885c9a2,0x110101020001,[.raw 2 0x35ddffd 17 0x13302053519321e2d0126141a0218370d]⟩,⟨2,0x30376875efc7256,0x1001010121110,[.raw 2 0x1f77757 17 0x53519321e2d0126141a0218370d013302]⟩,⟨2,0xc56248fecad5b4c7a,0x110110001120,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2289.length) := [(0x339129912799e041c,0,39),(0x5e44611c17f2863f38,9,18),(0xeaaab43b8a918cc7a,9,39),(0x4fd0431c43f2fc8fb8,9,43),(0x18f36f48ada89f58714,11,44),(0x19091e53bbe6a62fbca,11,47),(0x453adc74272186d9e0,12,14),(0x27790dbaeff7c0a44,13,45),(0xff1445eeed8def542,13,47),(0xb26d1c666d3bd186c,14,18),(0x5df58f432d07796d00,14,34),(0x1ee2d38502290fc1a4,14,45),(0x45f53fa7a0f59430a,14,51),(0x392268d9d10817ec0c,14,53),(0x1065f6cbfdeeda2a6c,16,35),(0x12cbb372ed67ea6fb0,16,45),(0x6c38821ea2575dcde,16,47),(0x2cd2a69b2da239063c,17,45),(0xee740814ea7381a5a,17,53),(0x3dad47b1e83d0a3c0,18,34),(0x1c410c2ec93b1373c,18,39),(0x1bde241339316456e,18,40),(0x58bd60b88867d5dbc,18,43),(0x20f3274ee8072f9634,18,44),(0x28a178386b4be17d74,18,45),(0x5e3d4829f6f2a9a366,18,49),(0x38790fb5f9304698c6,18,51),(0xa5f3a2f1b6aad07df4,18,53),(0x39d7fe2b247c889a60,19,35),(0x3e04cb1de90ae91ec4,19,45),(0x1b43252ccc2f54e6,19,51),(0x2bee90fec7970a1992,20,49),(0x13c6bd4da0d97c38e,21,39),(0x1eab6c9546c39a5724,22,35),(0x3bdfed2a686e129a6,22,39),(0xcb283d0ee92ee8a2,22,40),(0x11e92f730b7976a74c,22,43),(0x8aa1a72d5045a74b4e,22,51),(0x2facbd26958de6914a,22,53),(0x2db7bba8e505ee6c4,23,39),(0x89df015e2080f569a,23,50),(0x3b2f46acbb99f2ce4,24,24),(0x15b434fe4fb3c1f91c,24,43),(0x101ee7c9dc4a6708c,25,50),(0x128262ef6e8ab1358,27,39),(0xd9da59735476bf60,28,39),(0x237dcae77c6abe804,29,35),(0x190cb109a0a1aafb2,29,42),(0x59d8a22890078716a0,29,43),(0x3c4e92c6b7f68420a0,29,51),(0x568968d9401f4d5e0,31,45),(0x55165418683558d4c6,31,50),(0xfcff09f55ebbe96ae,31,51),(0xba5e44dcb07f93bab0,32,36),(0x33bb91ebb03cae6d8,35,42),(0xbd29957c779d8de786,35,53),(0xaf24c61d2a4c98bd9e,36,45),(0xc63476efb429a9ffee,36,49),(0x1e3937ad25048468d,38,44),(0x577b8448805ccd6be,39,43),(0xd74a45e4b6e174ae2,39,47),(0xf301b2436ba2d847,39,52),(0x48ce44f44b3ffd9a,40,44),(0x5bc2593000169a1ba,40,48),(0x120a9861aab6f71193,40,51),(0x18ab4809948b5cb3,42,42),(0x24bc41d5c676ebbce,42,49),(0x78b4c1ecd7ada4fc2,42,51),(0x2951db34da6924224,42,52),(0x1ee95f82c75f6f37e8,43,43),(0x645fd3cbf6a4861466,43,44),(0x7a5767e43045371f11,43,48),(0x1f74f2f8f3d668994,44,45),(0x65115bbf9c0a4c2817,44,53),(0x8b26cd574b0b2040cc,45,46),(0x20ce6bb553a60dd711,45,47),(0x6989e6f3eaabdc9c54,45,51),(0x1614717d814f0872c85,47,51),(0x1b0e519be279fce19,47,53),(0xe6c0e6c3f7ec759ea,51,51),(0x28238d8ac9a421512f,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2289 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2289

namespace W113Vega13.C00.N2290
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2290
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2290.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x32cb2,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13502012e020304]⟩,⟨2,13688,0x1001102111000,[.raw 2 0x1f5f57f 8 0x135020304012e02]⟩,⟨2,0x222f5,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,98366,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,64545,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,84186,0x110102001110,[.raw 2 0x35dff57 10 0x12f0201350130012e06]⟩,⟨2,0x3ee13,0x110101020001,[.raw 2 0x35ddffd 17 0x133021e3205311e2d0126161a0a033c0d]⟩,⟨2,17650,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020135020304]⟩,⟨2,0x19d0e,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013502]⟩,⟨2,10197,0x110120001110,[.raw 2 0x35dff57 10 0x1320201350130012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2290.length) := [(7041,0,0),(14064,0,1),(14044,0,2),(14049,0,3),(14039,0,4),(14101,0,5),(13976,0,6),(14087,0,7),(13999,0,8),(14072,0,9),(14034,0,10),(13995,0,11),(14080,0,12),(0x15923d,0,35),(0x48ae6,0,43),(30657,0,48),(7002,1,1),(14044,1,2),(14049,1,3),(14101,1,4),(14029,1,5),(14022,1,6),(14023,1,7),(14039,1,8),(14070,1,9),(14034,1,10),(14065,1,11),(14086,1,12),(7041,2,2),(14051,2,3),(14075,2,4),(13986,2,5),(14018,2,6),(14021,2,7),(14013,2,8),(14027,2,9),(14068,2,10),(14095,2,11),(14042,2,12),(7000,3,3),(13992,3,4),(14096,3,5),(14187,3,6),(14166,3,7),(14141,3,8),(13954,3,9),(13921,3,10),(13890,3,11),(13787,3,12),(0x1214f2,3,43),(6956,4,4),(14180,4,5),(14125,4,6),(14230,4,7),(14080,4,8),(13983,4,9),(13927,4,10),(13840,4,11),(13857,4,12),(6947,5,5),(13875,5,6),(13823,5,7),(13955,5,8),(14091,5,9),(14207,5,10),(14266,5,11),(14289,5,12),(6878,6,6),(13725,6,7),(13921,6,8),(14228,6,9),(14344,6,10),(14445,6,11),(14564,6,12),(6865,7,7),(13888,7,8),(14170,7,9),(14331,7,10),(14396,7,11),(14507,7,12),(6992,8,8),(14134,8,9),(14193,8,10),(14214,8,11),(14286,8,12),(6968,9,9),(13914,9,10),(13903,9,11),(13775,9,12),(6897,10,10),(13721,10,11),(13604,10,12),(6830,11,11),(13507,11,12),(0x3be80,11,22),(0x64f60,11,29),(0xccb6c,11,44),(0xc0519,11,47),(0x5f50e,11,49),(6619,12,12),(0x1841db,12,43),(0x60982,12,45),(0x5743a,14,45),(0xf155b,18,35),(0x44d61,18,45),(0xb227f,18,49),(0x6b9a7,18,51),(0xacc90,18,52),(93146,19,45),(0x77390,20,51),(0x307f7,22,35),(9879,22,39),(10275,22,43),(0x9b755,22,51),(0x6d290,23,50),(0x518c0,24,45),(0x2d0a2,24,50),(12094,24,52),(0x5d286,25,34),(0x6069f,25,45),(0x53f21,25,50),(0x32ffc,26,50),(0x76ced,27,50),(63417,28,50),(0x1331f5,29,35),(0x4a439,29,36),(0x9c237,29,43),(0x2813f,29,45),(0x1b22a,30,50),(87677,31,43),(0x60ca2,31,50),(28073,31,51),(0x1ca9f,32,50),(0x1dc26,34,34),(0x2748e,34,37),(32944,34,39),(25824,34,42),(0xbd4cd,34,48),(0x11f871,34,49),(0x2c7840,34,53),(0x18d23,35,42),(0xe10c8,35,44),(0x971d9,35,48),(0x298293,35,50),(0xbf56d,36,43),(0xfe86d,36,44),(0x1ac2fc,36,45),(0x31c00,36,48),(0xf7a33,36,49),(0x4069c0,36,51),(31541,39,44),(29504,39,47),(13403,39,51),(25249,40,44),(0x232022,43,44),(46328,43,48),(0xf7e09,43,50),(0x113b1d,44,45),(0x13571b,44,48),(0x54fe1,44,52),(0x3e3bb,45,53),(0x899ac,46,48),(0x20ae4,47,51),(0xc77e2,48,48),(0x37d01,50,52),(0x1729e5,51,51),(0x15833c,51,52),(0x18a628,51,53),(0xd2a48,52,53),(0xe81da,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1011,![0,2,2,-12,-12,15,26,26,12,-12,-23,-29,-40]),(35923,![1,2,3,-1,1,-1,0,0,-3,0,-4,2,-1])]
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
theorem conclusion : AffineWireTree.Solves t2290 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2290

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve2290 : AffineWireTree.Solves t2290 goal := N2290.conclusion
theorem solve2289 : AffineWireTree.Solves t2289 goal := N2289.conclusion
theorem solve2288 : AffineWireTree.Solves t2288 goal := AffineWireTree.combine t2288 l2288 goal solve2289 solve2290
theorem solve2287 : AffineWireTree.Solves t2287 goal := N2287.conclusion
theorem solve2286 : AffineWireTree.Solves t2286 goal := N2286.conclusion
theorem solve2285 : AffineWireTree.Solves t2285 goal := AffineWireTree.combine t2285 l2285 goal solve2286 solve2287
theorem solve2284 : AffineWireTree.Solves t2284 goal := AffineWireTree.combine t2284 l2284 goal solve2285 solve2288
theorem solve2283 : AffineWireTree.Solves t2283 goal := N2283.conclusion
theorem solve2282 : AffineWireTree.Solves t2282 goal := N2282.conclusion
theorem solve2281 : AffineWireTree.Solves t2281 goal := N2281.conclusion
theorem solve2280 : AffineWireTree.Solves t2280 goal := N2280.conclusion
theorem solve2279 : AffineWireTree.Solves t2279 goal := N2279.conclusion
theorem solve2278 : AffineWireTree.Solves t2278 goal := AffineWireTree.combine t2278 l2278 goal solve2279 solve2280
theorem solve2277 : AffineWireTree.Solves t2277 goal := AffineWireTree.combine t2277 l2277 goal solve2278 solve2281
theorem solve2276 : AffineWireTree.Solves t2276 goal := AffineWireTree.combine t2276 l2276 goal solve2277 solve2282
theorem solve2275 : AffineWireTree.Solves t2275 goal := AffineWireTree.combine t2275 l2275 goal solve2276 solve2283
theorem solve2274 : AffineWireTree.Solves t2274 goal := N2274.conclusion
theorem solve2273 : AffineWireTree.Solves t2273 goal := N2273.conclusion
theorem solve2272 : AffineWireTree.Solves t2272 goal := AffineWireTree.combine t2272 l2272 goal solve2273 solve2274
theorem solve2271 : AffineWireTree.Solves t2271 goal := N2271.conclusion
theorem solve2270 : AffineWireTree.Solves t2270 goal := AffineWireTree.combine t2270 l2270 goal solve2271 solve2272
theorem solve2269 : AffineWireTree.Solves t2269 goal := AffineWireTree.combine t2269 l2269 goal solve2270 solve2275
theorem solve2268 : AffineWireTree.Solves t2268 goal := N2268.conclusion
theorem solve2267 : AffineWireTree.Solves t2267 goal := N2267.conclusion
theorem solve2266 : AffineWireTree.Solves t2266 goal := AffineWireTree.combine t2266 l2266 goal solve2267 solve2268
theorem solve2265 : AffineWireTree.Solves t2265 goal := N2265.conclusion
theorem solve2264 : AffineWireTree.Solves t2264 goal := AffineWireTree.combine t2264 l2264 goal solve2265 solve2266
theorem solve2263 : AffineWireTree.Solves t2263 goal := N2263.conclusion
theorem solve2262 : AffineWireTree.Solves t2262 goal := N2262.conclusion
theorem solve2261 : AffineWireTree.Solves t2261 goal := AffineWireTree.combine t2261 l2261 goal solve2262 solve2263
theorem solve2260 : AffineWireTree.Solves t2260 goal := N2260.conclusion
theorem solve2259 : AffineWireTree.Solves t2259 goal := AffineWireTree.combine t2259 l2259 goal solve2260 solve2261
theorem solve2258 : AffineWireTree.Solves t2258 goal := N2258.conclusion
theorem solve2257 : AffineWireTree.Solves t2257 goal := AffineWireTree.combine t2257 l2257 goal solve2258 solve2259
theorem solve2256 : AffineWireTree.Solves t2256 goal := AffineWireTree.combine t2256 l2256 goal solve2257 solve2264
theorem solve2255 : AffineWireTree.Solves t2255 goal := AffineWireTree.combine t2255 l2255 goal solve2256 solve2269
theorem solve2254 : AffineWireTree.Solves t2254 goal := N2254.conclusion
theorem solve2253 : AffineWireTree.Solves t2253 goal := N2253.conclusion
theorem solve2252 : AffineWireTree.Solves t2252 goal := AffineWireTree.combine t2252 l2252 goal solve2253 solve2254
theorem solve2251 : AffineWireTree.Solves t2251 goal := N2251.conclusion
theorem solve2250 : AffineWireTree.Solves t2250 goal := N2250.conclusion
theorem solve2249 : AffineWireTree.Solves t2249 goal := N2249.conclusion
theorem solve2248 : AffineWireTree.Solves t2248 goal := AffineWireTree.combine t2248 l2248 goal solve2249 solve2250
theorem solve2247 : AffineWireTree.Solves t2247 goal := AffineWireTree.combine t2247 l2247 goal solve2248 solve2251
theorem solve2246 : AffineWireTree.Solves t2246 goal := N2246.conclusion
theorem solve2245 : AffineWireTree.Solves t2245 goal := AffineWireTree.combine t2245 l2245 goal solve2246 solve2247
theorem solve2244 : AffineWireTree.Solves t2244 goal := AffineWireTree.combine t2244 l2244 goal solve2245 solve2252
theorem solve2243 : AffineWireTree.Solves t2243 goal := N2243.conclusion
theorem solve2242 : AffineWireTree.Solves t2242 goal := AffineWireTree.combine t2242 l2242 goal solve2243 solve2244
theorem solve2241 : AffineWireTree.Solves t2241 goal := N2241.conclusion
theorem solve2240 : AffineWireTree.Solves t2240 goal := N2240.conclusion
theorem solve2239 : AffineWireTree.Solves t2239 goal := N2239.conclusion
theorem solve2238 : AffineWireTree.Solves t2238 goal := AffineWireTree.combine t2238 l2238 goal solve2239 solve2240
theorem solve2237 : AffineWireTree.Solves t2237 goal := AffineWireTree.combine t2237 l2237 goal solve2238 solve2241
theorem solve2236 : AffineWireTree.Solves t2236 goal := N2236.conclusion
theorem solve2235 : AffineWireTree.Solves t2235 goal := AffineWireTree.combine t2235 l2235 goal solve2236 solve2237
theorem solve2234 : AffineWireTree.Solves t2234 goal := AffineWireTree.combine t2234 l2234 goal solve2235 solve2242
theorem solve2233 : AffineWireTree.Solves t2233 goal := N2233.conclusion
theorem solve2232 : AffineWireTree.Solves t2232 goal := AffineWireTree.combine t2232 l2232 goal solve2233 solve2234
theorem solve2231 : AffineWireTree.Solves t2231 goal := AffineWireTree.combine t2231 l2231 goal solve2232 solve2255
theorem solve2230 : AffineWireTree.Solves t2230 goal := N2230.conclusion
theorem solve2229 : AffineWireTree.Solves t2229 goal := N2229.conclusion
theorem solve2228 : AffineWireTree.Solves t2228 goal := AffineWireTree.combine t2228 l2228 goal solve2229 solve2230
theorem solve2227 : AffineWireTree.Solves t2227 goal := N2227.conclusion
theorem solve2226 : AffineWireTree.Solves t2226 goal := AffineWireTree.combine t2226 l2226 goal solve2227 solve2228
theorem solve2225 : AffineWireTree.Solves t2225 goal := N2225.conclusion
theorem solve2224 : AffineWireTree.Solves t2224 goal := AffineWireTree.combine t2224 l2224 goal solve2225 solve2226
theorem solve2223 : AffineWireTree.Solves t2223 goal := N2223.conclusion
theorem solve2222 : AffineWireTree.Solves t2222 goal := N2222.conclusion
theorem solve2221 : AffineWireTree.Solves t2221 goal := AffineWireTree.combine t2221 l2221 goal solve2222 solve2223
theorem solve2220 : AffineWireTree.Solves t2220 goal := N2220.conclusion
theorem solve2219 : AffineWireTree.Solves t2219 goal := N2219.conclusion
theorem solve2218 : AffineWireTree.Solves t2218 goal := AffineWireTree.combine t2218 l2218 goal solve2219 solve2220
theorem solve2217 : AffineWireTree.Solves t2217 goal := N2217.conclusion
theorem solve2216 : AffineWireTree.Solves t2216 goal := AffineWireTree.combine t2216 l2216 goal solve2217 solve2218
theorem solve2215 : AffineWireTree.Solves t2215 goal := AffineWireTree.combine t2215 l2215 goal solve2216 solve2221
theorem solve2214 : AffineWireTree.Solves t2214 goal := AffineWireTree.combine t2214 l2214 goal solve2215 solve2224
theorem solve2213 : AffineWireTree.Solves t2213 goal := N2213.conclusion
theorem solve2212 : AffineWireTree.Solves t2212 goal := N2212.conclusion
theorem solve2211 : AffineWireTree.Solves t2211 goal := N2211.conclusion
theorem solve2210 : AffineWireTree.Solves t2210 goal := AffineWireTree.combine t2210 l2210 goal solve2211 solve2212
theorem solve2209 : AffineWireTree.Solves t2209 goal := AffineWireTree.combine t2209 l2209 goal solve2210 solve2213
theorem solve2208 : AffineWireTree.Solves t2208 goal := N2208.conclusion
theorem solve2207 : AffineWireTree.Solves t2207 goal := AffineWireTree.combine t2207 l2207 goal solve2208 solve2209
theorem solve2206 : AffineWireTree.Solves t2206 goal := N2206.conclusion
theorem solve2205 : AffineWireTree.Solves t2205 goal := AffineWireTree.combine t2205 l2205 goal solve2206 solve2207
theorem solve2204 : AffineWireTree.Solves t2204 goal := AffineWireTree.combine t2204 l2204 goal solve2205 solve2214
theorem solve2203 : AffineWireTree.Solves t2203 goal := N2203.conclusion
theorem solve2202 : AffineWireTree.Solves t2202 goal := N2202.conclusion
theorem solve2201 : AffineWireTree.Solves t2201 goal := AffineWireTree.combine t2201 l2201 goal solve2202 solve2203
theorem solve2200 : AffineWireTree.Solves t2200 goal := N2200.conclusion
theorem solve2199 : AffineWireTree.Solves t2199 goal := N2199.conclusion
theorem solve2198 : AffineWireTree.Solves t2198 goal := AffineWireTree.combine t2198 l2198 goal solve2199 solve2200
theorem solve2197 : AffineWireTree.Solves t2197 goal := AffineWireTree.combine t2197 l2197 goal solve2198 solve2201
theorem solve2196 : AffineWireTree.Solves t2196 goal := AffineWireTree.combine t2196 l2196 goal solve2197 solve2204
theorem solve2195 : AffineWireTree.Solves t2195 goal := AffineWireTree.combine t2195 l2195 goal solve2196 solve2231
theorem solve2194 : AffineWireTree.Solves t2194 goal := N2194.conclusion
theorem solve2193 : AffineWireTree.Solves t2193 goal := N2193.conclusion
theorem solve2192 : AffineWireTree.Solves t2192 goal := N2192.conclusion
theorem solve2191 : AffineWireTree.Solves t2191 goal := AffineWireTree.combine t2191 l2191 goal solve2192 solve2193
theorem solve2190 : AffineWireTree.Solves t2190 goal := AffineWireTree.combine t2190 l2190 goal solve2191 solve2194
theorem solve2189 : AffineWireTree.Solves t2189 goal := N2189.conclusion
theorem solve2188 : AffineWireTree.Solves t2188 goal := N2188.conclusion
theorem solve2187 : AffineWireTree.Solves t2187 goal := N2187.conclusion
theorem solve2186 : AffineWireTree.Solves t2186 goal := AffineWireTree.combine t2186 l2186 goal solve2187 solve2188
theorem solve2185 : AffineWireTree.Solves t2185 goal := AffineWireTree.combine t2185 l2185 goal solve2186 solve2189
theorem solve2184 : AffineWireTree.Solves t2184 goal := AffineWireTree.combine t2184 l2184 goal solve2185 solve2190
theorem solve2183 : AffineWireTree.Solves t2183 goal := N2183.conclusion
theorem solve2182 : AffineWireTree.Solves t2182 goal := N2182.conclusion
theorem solve2181 : AffineWireTree.Solves t2181 goal := N2181.conclusion
theorem solve2180 : AffineWireTree.Solves t2180 goal := AffineWireTree.combine t2180 l2180 goal solve2181 solve2182
theorem solve2179 : AffineWireTree.Solves t2179 goal := AffineWireTree.combine t2179 l2179 goal solve2180 solve2183
theorem solve2178 : AffineWireTree.Solves t2178 goal := AffineWireTree.combine t2178 l2178 goal solve2179 solve2184
theorem solve2177 : AffineWireTree.Solves t2177 goal := AffineWireTree.combine t2177 l2177 goal solve2178 solve2195
theorem solve2176 : AffineWireTree.Solves t2176 goal := AffineWireTree.combine t2176 l2176 goal solve2177 solve2284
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
    have v2174 : Valid t2174 x := by
      refine push_valid 38 t2173 ⟨l2173, false⟩ x v2173 ?_
      change 0 ≤ evalLinear l2173 x
      rw [e2173]
      exact hpos 4793 (by decide)
    have e2174 : evalLinear l2174 x = signedMass w 4788 := eval_mask w 4788 l2174 (by decide +kernel)
    have v2175 : Valid t2175 x := by
      refine push_valid 38 t2174 ⟨l2174, false⟩ x v2174 ?_
      change 0 ≤ evalLinear l2174 x
      rw [e2174]
      exact hpos 4788 (by decide)
    have e2175 : evalLinear l2175 x = signedMass w 3470 := eval_mask w 3470 l2175 (by decide +kernel)
    have v2176 : Valid t2176 x := by
      refine push_valid 38 t2175 ⟨l2175, false⟩ x v2175 ?_
      change 0 ≤ evalLinear l2175 x
      rw [e2175]
      exact hpos 3470 (by decide)
    exact solve2176 x (fun j => hw.nonneg _) (weights_mass w hw) v2176
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
