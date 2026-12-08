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
def t2291 := AffineClosure.negative t2175 l2175
def l2291 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t2292 := AffineClosure.positive t2291 l2291
def l2292 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t2293 := AffineClosure.positive t2292 l2292
def l2293 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t2294 := AffineClosure.positive t2293 l2293
def t2295 := AffineClosure.negative t2293 l2293
def t2296 := AffineClosure.negative t2292 l2292
def l2296 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t2297 := AffineClosure.positive t2296 l2296
def l2297 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t2298 := AffineClosure.positive t2297 l2297
def t2299 := AffineClosure.negative t2297 l2297
def l2299 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2300 := AffineClosure.positive t2299 l2299
def l2300 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2301 := AffineClosure.positive t2300 l2300
def l2301 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2302 := AffineClosure.positive t2301 l2301
def t2303 := AffineClosure.negative t2301 l2301
def l2303 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t2304 := AffineClosure.positive t2303 l2303
def t2305 := AffineClosure.negative t2303 l2303
def t2306 := AffineClosure.negative t2300 l2300
def t2307 := AffineClosure.negative t2299 l2299
def t2308 := AffineClosure.negative t2296 l2296
def l2308 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t2309 := AffineClosure.positive t2308 l2308
def t2310 := AffineClosure.negative t2308 l2308
def l2310 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t2311 := AffineClosure.positive t2310 l2310
def t2312 := AffineClosure.negative t2310 l2310
def t2313 := AffineClosure.negative t2291 l2291
def l2313 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2314 := AffineClosure.positive t2313 l2313
def l2314 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t2315 := AffineClosure.positive t2314 l2314
def l2315 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t2316 := AffineClosure.positive t2315 l2315
def l2316 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2317 := AffineClosure.positive t2316 l2316
def l2317 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2318 := AffineClosure.positive t2317 l2317
def t2319 := AffineClosure.negative t2317 l2317
def l2319 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t2320 := AffineClosure.positive t2319 l2319
def t2321 := AffineClosure.negative t2319 l2319
def t2322 := AffineClosure.negative t2316 l2316
def t2323 := AffineClosure.negative t2315 l2315
def t2324 := AffineClosure.negative t2314 l2314
def l2324 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2325 := AffineClosure.positive t2324 l2324
def l2325 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2326 := AffineClosure.positive t2325 l2325
def l2326 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2327 := AffineClosure.positive t2326 l2326
def l2327 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t2328 := AffineClosure.positive t2327 l2327
def t2329 := AffineClosure.negative t2327 l2327
def t2330 := AffineClosure.negative t2326 l2326
def l2330 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t2331 := AffineClosure.positive t2330 l2330
def l2331 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t2332 := AffineClosure.positive t2331 l2331
def t2333 := AffineClosure.negative t2331 l2331
def t2334 := AffineClosure.negative t2330 l2330
def l2334 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t2335 := AffineClosure.positive t2334 l2334
def t2336 := AffineClosure.negative t2334 l2334
def t2337 := AffineClosure.negative t2325 l2325
def t2338 := AffineClosure.negative t2324 l2324
def t2339 := AffineClosure.negative t2313 l2313
def l2339 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2340 := AffineClosure.positive t2339 l2339
def l2340 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,-1,-1,1,1]
def t2341 := AffineClosure.positive t2340 l2340
def l2341 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,1,-1,1]
def t2342 := AffineClosure.positive t2341 l2341
def l2342 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t2343 := AffineClosure.positive t2342 l2342
def l2343 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2344 := AffineClosure.positive t2343 l2343
def l2344 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t2345 := AffineClosure.positive t2344 l2344
def l2345 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,1]
def t2346 := AffineClosure.positive t2345 l2345
def l2346 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t2347 := AffineClosure.positive t2346 l2346
def t2348 := AffineClosure.negative t2346 l2346
def t2349 := AffineClosure.negative t2345 l2345
def t2350 := AffineClosure.negative t2344 l2344
def t2351 := AffineClosure.negative t2343 l2343
def t2352 := AffineClosure.negative t2342 l2342
def l2352 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t2353 := AffineClosure.positive t2352 l2352
def l2353 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t2354 := AffineClosure.positive t2353 l2353
def t2355 := AffineClosure.negative t2353 l2353
def t2356 := AffineClosure.negative t2352 l2352
def t2357 := AffineClosure.negative t2341 l2341
def l2357 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t2358 := AffineClosure.positive t2357 l2357
def t2359 := AffineClosure.negative t2357 l2357
def t2360 := AffineClosure.negative t2340 l2340
def l2360 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1]
def t2361 := AffineClosure.positive t2360 l2360
def t2362 := AffineClosure.negative t2360 l2360
def l2362 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t2363 := AffineClosure.positive t2362 l2362
def t2364 := AffineClosure.negative t2362 l2362
def t2365 := AffineClosure.negative t2339 l2339
def l2365 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2366 := AffineClosure.positive t2365 l2365
def l2366 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t2367 := AffineClosure.positive t2366 l2366
def l2367 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t2368 := AffineClosure.positive t2367 l2367
def l2368 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2369 := AffineClosure.positive t2368 l2368
def t2370 := AffineClosure.negative t2368 l2368
def l2370 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,1]
def t2371 := AffineClosure.positive t2370 l2370
def t2372 := AffineClosure.negative t2370 l2370
def l2372 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t2373 := AffineClosure.positive t2372 l2372
def t2374 := AffineClosure.negative t2372 l2372
def l2374 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2375 := AffineClosure.positive t2374 l2374
def t2376 := AffineClosure.negative t2374 l2374
def l2376 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t2377 := AffineClosure.positive t2376 l2376
def t2378 := AffineClosure.negative t2376 l2376
def t2379 := AffineClosure.negative t2367 l2367
def t2380 := AffineClosure.negative t2366 l2366
def l2380 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,-1,1,1]
def t2381 := AffineClosure.positive t2380 l2380
def l2381 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2382 := AffineClosure.positive t2381 l2381
def t2383 := AffineClosure.negative t2381 l2381
def t2384 := AffineClosure.negative t2380 l2380
def l2384 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t2385 := AffineClosure.positive t2384 l2384
def t2386 := AffineClosure.negative t2384 l2384
def t2387 := AffineClosure.negative t2365 l2365
def l2387 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t2388 := AffineClosure.positive t2387 l2387
def t2389 := AffineClosure.negative t2387 l2387
def l2389 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2390 := AffineClosure.positive t2389 l2389
def t2391 := AffineClosure.negative t2389 l2389
def l2391 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t2392 := AffineClosure.positive t2391 l2391
def t2393 := AffineClosure.negative t2391 l2391
end W113Vega13.C00

namespace W113Vega13.C00.N2294
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2294
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2294.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4815c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x49aaf,0x110101020001,[.raw 2 0x35ddffd 10 0x1330201310203020106]⟩,⟨2,47749,0x101001021011,[.raw 2 0x377df75 10 0x1350201310224020a06]⟩,⟨2,20958,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,57015,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,29318,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,29016,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13202012f0222020706]⟩,⟨2,0x189b4,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013202]⟩,⟨2,0x1cd8a,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13202012f020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2294.length) := [(3868,0,0),(10135,0,1),(9743,0,2),(9267,0,3),(9341,0,4),(10237,0,5),(8032,0,6),(9728,0,7),(10106,0,8),(8456,0,9),(9185,0,10),(9321,0,11),(9727,0,12),(4284,1,1),(9174,1,2),(10034,1,3),(9182,1,4),(9104,1,5),(10111,1,6),(9133,1,7),(9301,1,8),(9235,1,9),(9610,1,10),(9090,1,11),(9190,1,12),(4313,2,2),(9120,2,3),(10108,2,4),(8356,2,5),(10151,2,6),(8897,2,7),(9567,2,8),(9685,2,9),(9122,2,10),(9582,2,11),(9264,2,12),(4156,3,3),(9870,3,4),(8849,3,5),(9223,3,6),(9293,3,7),(9060,3,8),(10125,3,9),(8912,3,10),(9834,3,11),(9322,3,12),(0x3ab9f5,3,52),(4170,4,4),(10291,4,5),(8791,4,6),(9723,4,7),(9018,4,8),(9115,4,9),(9752,4,10),(9044,4,11),(9258,4,12),(3913,5,5),(10611,5,6),(8737,5,7),(9358,5,8),(10232,5,9),(9090,5,10),(9800,5,11),(9084,5,12),(3983,6,6),(9982,6,7),(9404,6,8),(8762,6,9),(9281,6,10),(9197,6,11),(9775,6,12),(4528,7,7),(9424,7,8),(9576,7,9),(9289,7,10),(9435,7,11),(9275,7,12),(0x1b46a2,7,34),(13162,7,39),(4235,8,8),(10071,8,9),(9426,8,10),(9417,8,11),(9073,8,12),(3942,9,9),(9494,9,10),(8769,9,11),(9727,9,12),(4570,10,10),(9556,10,11),(9402,10,12),(0x3ada59,10,36),(64237,10,39),(0x67dca,10,52),(4519,11,11),(9412,11,12),(0x8b162,11,22),(0x19ee9d,11,47),(4615,12,12),(0x7c0896,12,35),(0xbfb97,12,48),(0x4332d,13,44),(0x18f88,13,48),(12638,14,14),(46970,14,22),(0x1b9b1,14,35),(16724,14,50),(0x601da,14,53),(15497,16,16),(0x2f2d7,16,43),(56166,16,44),(27578,16,53),(12659,20,39),(0x3400e,20,43),(0x1cb90,20,51),(7602,21,39),(0x2a744,22,50),(0x8d1e2,22,51),(0x47e02,24,43),(0x25a2e,24,48),(0x58210,25,53),(7071,27,39),(21789,29,39),(4235,30,39),(0x149589,34,43),(0xe22b9,34,45),(0x2f316c,34,47),(0x2debe3,34,48),(0xc7c92,34,49),(0x3774e9,34,51),(0x5e532,34,53),(0x1d3ead,35,36),(0x557cd,35,52),(0x29808,36,45),(0x33b866,36,47),(78053,36,48),(0x68a12c,36,49),(0x1d9886,36,51),(0x3c8d4a,36,53),(4733,37,48),(19534,38,52),(7734,39,45),(32049,39,46),(43978,39,49),(58390,39,51),(9764,40,51),(7904,41,48),(38765,43,43),(0xbac14,43,45),(0xf53f0,43,53),(0xbf90a,44,49),(43913,44,51),(0x3c999,45,45),(0x49c00,45,50),(0xc4d83,45,52),(13274,46,53),(0x37e27,47,51),(0xfb28a,47,52),(23296,48,48),(0x73403,48,49),(0x11fcda,49,50),(0x176c7f,49,52),(52381,49,53),(51223,50,50),(0x4bdef,50,51),(0x247c24,51,51),(0xb2038,51,52),(26686,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x19990,![1,0,1,1,1,-2,-1,-1,-2,-1,1,3,4]),(481,![33,-37,11,40,-32,12,22,0,-11,-11,23,-18,-8]),(4649,![2,1,2,-2,-3,1,-1,1,-4,4,0,1,-1]),(1990,![15,14,20,-21,-25,11,-12,12,-40,39,1,8,-8]),(977,![34,-11,-25,-11,21,-40,35,-17,-6,28,-4,11,-11])]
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
theorem conclusion : AffineWireTree.Solves t2294 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2294

namespace W113Vega13.C00.N2295
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2295
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2295.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x12801984,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x66c57a2,0x110101020001,[.raw 2 0x35ddffd 10 0x1330201310203020106]⟩,⟨2,0x125c95d,0x101201011011,[.raw 2 0x377dd75 8 0x134020104013502]⟩,⟨2,0x2225c02,0x110102001110,[.raw 2 0x35dff57 8 0x12f020132020704]⟩,⟨2,0x18977ac,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x46cf430,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x3887921,0x101201011001,[.raw 2 0x377dd7d 8 0x134020135020104]⟩,⟨2,0x26ed242,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1350134012d020308012e02]⟩,⟨2,0x41c21b4,0x1001010121110,[.raw 2 0x1f77757 10 0x1310203020106013302]⟩,⟨2,0x416d4c1,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013202]⟩,⟨2,0x4776d9f,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13202012f020704]⟩,⟨2,0x6ce1828,0x1010210100100,[.raw 2 0x1df77df 8 0x135020134020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2295.length) := [(0x6c4ab,0,0),(0xd8e55,0,1),(0xd8944,0,2),(0xd8838,0,3),(0xd8d98,0,4),(0xd8eb2,0,5),(0xd89e5,0,6),(0xd8c26,0,7),(0xd897b,0,8),(0xd8a82,0,9),(0xd8c2c,0,10),(0xd870d,0,11),(0xd8d97,0,12),(0x6c474,1,1),(0xd8c4b,1,2),(0xd8c32,1,3),(0xd8765,1,4),(0xd877a,1,5),(0xd8a6e,1,6),(0xd8a69,1,7),(0xd8f61,1,8),(0xd83db,1,9),(0xd95e1,1,10),(0xd93f0,1,11),(0xd878c,1,12),(0x6c305,2,2),(0xd8b49,2,3),(0xd8e0f,2,4),(0xd8a82,2,5),(0xd8e30,2,6),(0xd865a,2,7),(0xd9270,2,8),(0xd856c,2,9),(0xd9216,2,10),(0xd8b24,2,11),(0xd876b,2,12),(0x6c2b0,3,3),(0xd8c63,3,4),(0xd8a47,3,5),(0xd93c4,3,6),(0xd8465,3,7),(0xd8c77,3,8),(0xd8e9c,3,9),(0xd87c1,3,10),(0xd8e1d,3,11),(0xd8860,3,12),(0x1de440ff,3,16),(0x365b0f5,3,39),(0x1182a4803,3,43),(0x1ce063da,3,52),(0x1e081be7,3,53),(0x6c6fa,4,4),(0xd8bcc,4,5),(0xd8903,4,6),(0xd8d70,4,7),(0xd8729,4,8),(0xd901a,4,9),(0xd8412,4,10),(0xd8baf,4,11),(0xd8efb,4,12),(0x6c6d1,5,5),(0xd8937,5,6),(0xd912b,5,7),(0xd8554,5,8),(0xd8d47,5,9),(0xd89cb,5,10),(0xd8712,5,11),(0xd92c3,5,12),(0x6c4be,6,6),(0xd8c66,6,7),(0xd9088,6,8),(0xd8be7,6,9),(0xd8b9d,6,10),(0xd8dde,6,11),(0xd88c8,6,12),(0x6c6d5,7,7),(0xd8645,7,8),(0xd8e20,7,9),(0xd89b4,7,10),(0xd84a5,7,11),(0xd904f,7,12),(0x294947b1,7,34),(0x6c6a9,8,8),(0xd8d8e,8,9),(0xd88d6,8,10),(0xd930f,8,11),(0xd855c,8,12),(0x6c539,9,9),(0xd8b5e,9,10),(0xd83a7,9,11),(0xd92b1,9,12),(0x6c5ce,10,10),(0xd9187,10,11),(0xd83e7,10,12),(0x6c6a3,11,11),(0xd8496,11,12),(0x211c2ef2,11,48),(0x6c898,12,12),(0x1dc7adb04,12,35),(0x2ca2ff1,13,22),(0x311e252,13,34),(0x133aa4a3,13,44),(0x1820c95,13,45),(0x8be114c,14,35),(0x689b9be,16,35),(0x847c196,16,47),(0x1a26d79,16,49),(0x2c8ee81,20,35),(0x9d2de2c,20,43),(0x3363b5,22,39),(0xfcb29b2,22,52),(0x7949b8f,24,35),(0x2ad7054,24,43),(0x2ee4110,24,45),(0x8d1c15f,24,47),(0xe743fba,28,52),(0x1497016,29,35),(0x829e7b,29,39),(0x14697013,29,43),(0x57860e4,29,47),(0x8765a5d9,34,35),(0xb959256,34,43),(0x18d7be97,34,46),(0x3d3ae1f6,34,47),(0x929354d6,34,49),(0x15989e89,34,51),(0x52365216,34,52),(0xe3a10019,35,36),(0x387a77c8,35,52),(0xd14efb5,35,53),(0x77b32a91,36,43),(0x9a9fdf2,36,45),(0xa3cfcb40,36,47),(0xf802ee6c,36,49),(0x85faed8,36,51),(0x954075,39,45),(0x43d8396,39,46),(0xa3ac06,39,47),(0x4db0e96,39,49),(0x8c9940,43,43),(0x23fb2413,43,44),(0x301e873c,43,45),(0x2f216c1c,44,48),(0x38345c2d,44,49),(0x131b076c,44,51),(0x67f4c47,44,52),(0x19d31ad8,45,45),(0x5483fd,45,51),(0x2da529ad,45,52),(0xa019344,47,52),(0x1668f696,47,53),(0x3a87af20,48,49),(0x12aa655e,49,50),(0x3352e54,50,52),(0x491e924f,51,52),(0x1c8ab9de,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6e136,![11,21,27,9,20,-30,-16,-16,-40,-12,-19,40,40]),(0xa63d7,![5,6,31,-9,-22,4,-1,17,-12,40,-30,12,-28]),(0x75344,![34,-40,-3,39,5,-10,-17,18,9,1,-6,6,-4]),(0xbe924,![15,-8,-16,-23,2,31,-20,35,-40,12,-4,-32,38]),(98020,![18,10,38,-5,-16,-17,4,0,-32,11,-40,21,10]),(62523,![4,-1,17,23,-19,10,-40,18,10,-6,12,19,-14]),(0x628200a,![2,2,3,0,-1,-1,1,-1,-4,2,-3,0,-1]),(0x63617,![3,9,12,11,37,-17,-12,-4,-11,-40,-9,-27,23]),(0x53180,![12,34,19,-27,-13,11,-37,-3,-9,-40,34,25,-34]),(0x3b384,![13,-26,26,-4,-14,-19,-3,10,-29,11,7,40,25]),(0x50e75,![0,40,18,-29,-7,20,-5,-11,-30,40,-38,13,-29]),(0x621bc,![13,-32,-21,-40,4,12,19,-18,10,-1,8,17,-21]),(0x2ea46,![5,1,-20,26,-5,-26,34,-12,10,40,-7,4,1]),(0x6b378,![10,-35,-9,1,37,14,-9,6,-14,17,-40,-26,23])]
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
theorem conclusion : AffineWireTree.Solves t2295 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2295

namespace W113Vega13.C00.N2298
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2298
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2298.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x37b580758fa74e1b0226d6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xdbe1ab6b7fef6512b787a,0x1001000111002,[.raw 2 0x1f7f57f 21 0x136021931232e012a012946240a21141f0e1b7811]⟩,⟨2,0x243dede295faae592b99c0,0x1001012110001,[.raw 2 0x1f775fd 8 0x132020704012f02]⟩,⟨2,0x1f1c3a41db983e731de50c,0x1001000111200,[.raw 2 0x1f7f57f 25 0x1360131012f061931232e012a012946240a21141f0e1b7811]⟩,⟨2,0x710da6596cdd4520d911a,0x1001010121100,[.raw 2 0x1f7775f 27 0x1310130012f06053605340533052d052b0a24041f041d020d0f13]⟩,⟨2,0x19af82840cb09f14a1a564,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13202012f020704]⟩,⟨2,0x2d4c8e5d6e1195057aaba,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0xb9a93b1b9c486685cf974,0x110102001110,[.raw 2 0x35dff57 8 0x12f020132020704]⟩,⟨2,0x2cd9cde10d397e46bfd22,0x110111000112,[.raw 2 0x35d5fd7 21 0x1931232e012a012946240a21141f0e1b7811013602]⟩,⟨2,0xcbb634684e471dad738c8,0x110111200110,[.raw 2 0x35d5fd7 38 0x1af3401e13101af2e01af2d01af2b092a102902de241421462002c01e018c1b08fe19013602]⟩,⟨2,0x583a0d735f7f51ac6771a,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013202]⟩,⟨2,0xc472bda9d091c9fa562fa,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013202]⟩,⟨2,0x7679e000668821cf9a262,0x1001010121110,[.raw 2 0x1f77757 12 0x1310130012f020108013302]⟩,⟨2,0x499ca425016c617019494,0x110101020001,[.raw 2 0x35ddffd 12 0x1330201310130012f020108]⟩,⟨2,0x1138d67889f2e44d3a572c,0x120101010001,[.raw 2 0x37dddfd 12 0x1330201340130012f020908]⟩,⟨2,0x14521c9299c4a731d9ca,0x1020010101110,[.raw 2 0x1ff7757 12 0x1340130012f060133020904]⟩,⟨2,0x4728bbc48f735e9a6eb04,0x121101010001,[.raw 2 0x375ddfd 12 0x13302090401340130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2298.length) := [(0xd1d921b4723eac95b243e,7,40),(0x1d365238bc36eb3216d41c,13,16),(0x13256e7b7b7410cac85acc,13,18),(0x1413f9e422a61e4315f0c4,13,19),(0x29b045de01d4136c39c94,13,25),(0x39e1c6e22cc88a2986a03e,13,44),(0xb917b2b40b8b5cc854be8,13,45),(0x2a1b0111ebcb3ac1de791a,13,53),(0x17271c5a78503743cf734c,14,14),(0x2558319459d7f8c6400432,15,45),(0x1ca2b989d54d3b2846e1ae,15,54),(0x3c3d2343556e0b57aa8484,16,43),(0x35a77e583228cfed5eacec,17,43),(0x19fd497d045fe986e430c,19,29),(0x673e5f4db865e4a879ccc,19,45),(0xe8ba56e5eb39311432920,19,52),(0x6ee87ae7920cf07cad79b8,19,54),(0x271bd8e9d3753cdc1b83cc,20,43),(0x166f7bcf949f6dadd153e2,20,49),(0x44307c670e7b2685630776,22,53),(0x1052ed96ba2edfd46bb802,22,54),(0x4f08842ec41986783e80,23,40),(0x1f0a553ec61268e53bc52,23,49),(0x1af62267ddf24c506e944,24,28),(0x58e1025a8420a15447a00,24,32),(0x3295128728bf23adb6d7c,24,38),(0x209a5e5a7d2874ce0cd4d6,24,43),(0x2727e744e7f8c6c91e4b0a,24,49),(0x1868499ac3d96f065b97e,25,40),(0x3ce88f1c5d7a3516873a5e,26,52),(0xb7eebcfc1b2857a7771102,26,54),(0xa5de4aa3174b12c3bfdb0,27,39),(0x17c8ec08b45ba14e6f0e6c,27,51),(0x4d48cb55901e1d9d698a,28,39),(0xa2f46a93a6d29cb48ad76a,28,51),(0x189ee1fe41474312bd7b10,29,29),(0x5f158b896e153509041aa,29,39),(0x61e4904f19a6571f0fda,29,41),(0x1ce20679d79b3f5efa62d6,29,43),(0x26eadfbf595d42da9ddba2,29,44),(0x1e081cd8e3576654f1552,29,45),(0x3d4d13f29b76efc3a711a,30,39),(0x3d950ba8581071997c76e0,30,49),(0x11ecc23b6e3fd530695bea,31,51),(0xf5363199e12bc0c058c52,32,43),(0x5dae828b0eb480d86e7518,32,45),(0x73502b0db6a680f76aa5aa,32,53),(0x2c9f634407dd850f0418e2,33,43),(0x1d10644ad15b39c2ebcecc,33,51),(0x1eb38f86e974e3b6c77d5c,33,53),(0x65e8e48f755b02ffe359a,34,39),(0xe11d9690880a41a22ce6a,35,39),(0xe23ed7019ec0e9cc9b1e4,36,38),(0x7b7d1ab5ec465fbc811e2,38,47),(0x256df077df5f360e0bfa8a,38,54),(0x4b6d0eed9c16763f66d3,39,40),(0x22881fe1e827c5c881e26,39,48),(0x4309e5a65f30407853c02,39,52),(0x15a6f9d37defad05c24b,40,40),(0x80843ee773fcdb9abd5d,40,46),(0x1ce8cb4ea76df56ed9c04,40,48),(0xab80643ba1acaad2151a7,40,52),(0x258ef980ab77e837cee66,41,45),(0x122c105976bff10ad2ff26,41,49),(0x4d1b111670446af5e615,41,52),(0x6bedd8776ce7ef54429ea,41,54),(0x3d62e4e53e838e6b31dff,42,46),(0x93263addea1bf6ce89de4,42,49),(0x7c82d2b78752cfd038a5,42,51),(0x78af7eb8b9ccbfd9539b,42,52),(0x44c68878c03943f4fc141,42,54),(0x41df422ad29969ed487aaf,43,44),(0x5affd679503ffe879775,43,45),(0x609847cdaf4af75e90abdd,45,45),(0x9bfdfb29bbc6d91a19a16a,46,53)]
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
theorem conclusion : AffineWireTree.Solves t2298 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2298

namespace W113Vega13.C00.N2302
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2302.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x8d771e54d7aae93404b830,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x783497856816fcd523c240,0x1001020111001,[.raw 2 0x1f7f57d 6 0x13002013602]⟩,⟨2,0x146e8a08087c9027ca4cb0,0x1001010121001,[.raw 2 0x1f7777d 29 0x1300205390f3819360a341431142f0a2d0a2b0c2102200a1d060d4119]⟩,⟨2,0x60cabbe37dd0c956bddc5e,0x110102001110,[.raw 2 0x35dff57 10 0x12f0201360132013006]⟩,⟨2,0x44f8d36758eb5c1f25a91c,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x14a1a36e4f858ef510aab0,0x110101020110,[.raw 2 0x35ddfd7 29 0x5390f3819360a341431142f0a2d0a2b0c2102200a1d060d4119013002]⟩,⟨2,0x11823d29136334cb6940ea,0x1001010121100,[.raw 2 0x1f7775f 27 0x1310130012f06053905370533052f0a240a220221041d04191413]⟩,⟨2,0x2df6e636a15de2536d93e2,0x110121000110,[.raw 2 0x35ddfd7 6 0x13602013002]⟩,⟨2,0x1174cbadad0b66e5addf00,0x1001010121110,[.raw 2 0x1f77757 12 0x1310130012f020108013302]⟩,⟨2,0x683d0d0ed9359ed2f23aa,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x4364f2df3009b2e09b87e0,0x110110201110,[.raw 2 0x35d7f57 12 0x1360130012f022208013202]⟩,⟨2,0x4527fbd12972684face3d2,0x110112001110,[.raw 2 0x35d7f57 10 0x1360130012f06013202]⟩,⟨2,0x4b098520be34374d431ea0,0x1001002110001,[.raw 2 0x1f7f5fd 10 0x1320201360130012f06]⟩,⟨2,0x2351bc1831ef23bf2cc62e,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x1320201360130012f022208]⟩,⟨2,0x1057cd157d8d7a5bb8e293a,0x120101010001,[.raw 2 0x37dddfd 12 0x1330201340130012f020908]⟩,⟨2,0x241ff9fd53b9ac06f67c1e,0x121101010001,[.raw 2 0x375ddfd 12 0x13302090401340130012f06]⟩,⟨2,0x4d15b668385f9b4758ec14,0x1021010100110,[.raw 2 0x1f777d7 12 0x13402090401330130012f06]⟩,⟨2,0x3b9eb3d8a15664121ce1a,0x1021010101110,[.raw 2 0x1f77757 12 0x1340130012f020908013302]⟩,⟨2,0x305dc0ab100d27b57dc0dc,0x1020010101110,[.raw 2 0x1ff7757 12 0x1340130012f060133020904]⟩,⟨2,0x1935faa9484137586fa32c,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2302.length) := [(0x3058598f35a8709baced0,1,39),(0xd23273c8ef20945fe8b8,9,42),(0x1c81f9401b4f078ff41c48,13,56),(0x7fe4e320f13f92fce33ff4,14,16),(0xe84c1170c6186134a70c80,14,19),(0x4519b9f3d562353f23f88,14,22),(0x629a64e985a0c34056fd40,14,31),(0x51bf85353db616cc9f7fd4,14,53),(0x1c81f9401b4f078ff41c48,14,55),(0xa17aa8eeaac2c44dce576,15,43),(0x1968f26c4b7d16406b3ed9e,16,43),(0x6dbeb8d2ed007fbd78c32c,16,55),(0x1250c66e971ee360c1316ca,16,57),(0x7777d7e70ad03b99766ad4,17,29),(0x1279cbb78dec6f8dfec3f0c,17,43),(0x1543cbcf8d3e44d91bcd3e,17,53),(0x85fda7cabf6a16ebf6f53c,18,22),(0x6616f6186a3678db9f530,18,43),(0xac84631869aff31dfcb67a,18,45),(0x298a6264d522877f3ac816e,18,49),(0x1e6fef2a215371a3786eec,18,52),(0x96c01dff2e154281a53cfc,18,55),(0x2cbb321f4e8f9aef64ad380,18,57),(0x8c3173942a89f6b4ad2774,19,35),(0x1012c00c3856f61fa588e08,19,43),(0x10505c2278245474ec7d9ac,19,45),(0xe983c9d0b5625ceeb96386,19,50),(0xadbdc7c3210c44d2627eac,19,57),(0x32c038cf5c9193c58db98,20,39),(0xc1c018f8eafd17769cee42,20,43),(0x21d520050f6829e655af908,20,49),(0x136c6534bfc1508496e546,20,50),(0xd0d26e43834d83a66d1974,20,57),(0x16e3e6241400e1e7c69cc8,22,39),(0x1860265ffd176ccee4ebe,22,42),(0x1841ff7a0dec6c0cb849c4c,22,55),(0x46e7d24fd04395d5a84c2c,23,57),(0x2ee47cc64bb5a2dfd2f65c,24,28),(0xd0eaedbb4f7c004b9e4694,24,43),(0x5f255ed618fc72e137e25e,24,48),(0x1b820885bb04921d551e6a,24,57),(0x1dc549dbf7848065dfc6c60,26,55),(0x4ddb9a9c4f676423a9e900,26,56),(0x77debad63415ec349e5c8,27,27),(0x7c983979ef3bb1c891434,27,39),(0xa8039b6e62ce844de7260c,29,29),(0x9491abdd191e77d9277a8,29,38),(0xdfbca9f68047889559e3e,29,43),(0x115a9ebc3163d9d324adc46,29,49),(0x20021dcf808d7d7dfe17e,31,39),(0x232ec8776cc619ccf95a1a,31,46),(0x16b9615fd021297cae8c740,31,47),(0x1fa251f6c57f4beb8942e04,31,57),(0x6ea3c66251eabe06d39500,32,36),(0x6bad36239b8f79f8c0d22,32,53),(0x1330522a087295b54067794,33,43),(0x1d07491f220facb209ec696,33,55),(0x16644aa9fc8fec4b69861b8,33,57),(0x10b7d92ed99c5425a61eda,34,39),(0x4948d44c809dd4e834f60,35,42),(0x6d41d4d4af10687b8debf8,35,53),(0x3248a8347f8ab4400d6596,36,38),(0x199de4b217d48a343114b7,38,48),(0x14cef540e2d3b5a8d37b2,39,39),(0xcf28431110bba7e1ceba,39,42),(0x1db5ff4d48aa0ee7cd5957,39,47),(0x35651836755dc6813391e1,39,52),(0xb83ddca6372ec8fcc8da3,40,48),(0x67dbdd276b421d3d16fee,41,50),(0xcc2fc14576b62c9acbef75,43,53),(0xa01568de8e13250af3cefb,44,57),(0xec420f9194cad9e41c1766,50,53)]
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
theorem conclusion : AffineWireTree.Solves t2302 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2302

namespace W113Vega13.C00.N2304
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2304.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x33dea17f3d11ad63a8,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13202012f020704]⟩,⟨2,0x1911432e80a14c6b4,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013202]⟩,⟨2,0x3c519c92d9460cde18,0x1001012110001,[.raw 2 0x1f775fd 8 0x132020704012f02]⟩,⟨2,0x2f56dae288db215328,0x110112000110,[.raw 2 0x35d7fd7 10 0x1360201320130012f06]⟩,⟨2,0x1c9ef56589e216fae4,0x110101200110,[.raw 2 0x35ddfd7 12 0x1360132012f022208013002]⟩,⟨2,0x223fe44780c8406fc,0x1001100111200,[.raw 2 0x1f5f57f 19 0x53a052c011d011b0118011401120a0f012e02]⟩,⟨2,0x81ad7b7f17bf0a98d4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xd4816c2bc85ab338,0x1001010111200,[.raw 2 0x1f7757f 14 0x1310130012f0601390133012f06]⟩,⟨2,0x4c59e54ae023260a68,0x120101010001,[.raw 2 0x37dddfd 12 0x1330201340130012f020908]⟩,⟨2,0xec34fe9eb770961ec,0x1001010121110,[.raw 2 0x1f77757 12 0x1310130012f020108013302]⟩,⟨2,0x2d594264b7c00d5088,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013202]⟩,⟨2,0x1f2f0c639dacb73e2,0x1001010101112,[.raw 2 0x1f77757 10 0x1390130012f06013302]⟩,⟨2,0x428d1a588da7257c26,0x1021010101110,[.raw 2 0x1f77757 12 0x1340130012f020908013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2304.length) := [(0xb1c833f303d90abdc,3,40),(0x435446c0be77daea920,3,55),(0x9f509f3c8cfe2b517c,9,39),(0x121b24344eb0c9a23c,11,55),(0x32491c2f0a6e0e3760,13,18),(0x290d187de88c78c10c,13,45),(0x8540446c167a4df772,13,48),(0x4e0ca466ac9f4fe578,13,53),(0xe3a509a16573822974,13,56),(0x4bbc3366acc946f06,14,48),(0x267a4b513d52a6f168,16,43),(0x7308cf8783f54c9a54,16,58),(0xae78f648b980f93210,18,35),(0xcd035acb53f88be,18,48),(0xaf83512a31cf8610,18,49),(0x100d392e636bece6038,18,58),(0x126cf8677ad61dea88,20,24),(0x28848bfd384e88e19c,20,49),(0x29fb62b779c6358336,20,51),(0x1f7f0d52734e371062,21,48),(0x113920c27ba195bbc,22,39),(0x2d3756c1db77a6afe8,22,58),(0xadc36587e784441130,25,58),(0x3ef3ff435f70c3d274,26,55),(0x2025ce6e5a6d476acc,26,58),(0x37b335a4f4eae09b48,29,29),(0x6712d672044681d4,29,40),(0x106a2b5da534179a7d8,29,43),(0x2780b90bbf6082263e,29,51),(0x29afbffb38c55b8550,29,53),(0xf67fa2a4c7655345f4,29,55),(0x153e56fc01196ae058,29,56),(0x2f8fa9be34e504434,31,43),(0xe5bc9e4b7b3a6ee28,33,43),(0x759c286854032e13e2,33,48),(0x14c95c2f40de6ac654,34,39),(0xf19b79ae38c37cba4,34,40),(0x481b1338cac77015480,34,49),(0x2efaffe4b126b72984,35,39),(0x2a6a601c4dc8b7233dc,35,53),(0x82343a2961ca359ad0,35,55),(0x163cd4beed8ab66e4f0,35,56),(0x23d084cd683f326048,36,38),(0x49a3e383b783460befc,36,49),(0xa98009d2d726617bf6,36,51),(0x15d778b63e19af6b2,38,47),(0x11cc743788b2015ce2,39,46),(0x74efeb89570180e48,39,52),(0x596355090460c0e48,39,55),(0xedd88489dde167428,39,57),(0x21cdc9c4f884839e3f,40,48),(0x6272ac5bdec05a4f7,40,51),(0x79fa08296aeb8296,40,52),(0x4a326e487072490d9,41,48),(0x29096c6a1d023b0239c,43,44),(0xb46e015081bb844872,43,47),(0x74dde196bbe08588ad,43,51),(0x3772b7b1ac1559061c,43,53),(0x765b70f03d618b886,44,49),(0xbbc1169872c332dacc,44,51),(0x158699913c36e99f498,44,58),(0x10fd7881a00e435d4fe,45,45),(0xf1214e7d8da0cda917,45,51),(0x826e0aee1071d3c8de,45,55),(0x11c6b5614519176bc6,45,58),(0x13558fa394a07a896f2,46,55),(0x1066b68c13bacf84f6,46,56),(0x429bc752032b8642c00,47,51),(0x331ae29f2e66b4708b4,47,53),(0x64e943444333b678f7,48,50),(0x1162333d111c1730c14,48,55),(0x1cbf46545df051b9b84,48,56),(0x4db0998d1ce8033bec,49,57),(0xa0b20616ecbc5f32be,52,53),(0x30a927a397c4f21182,53,58),(0x108c03aa81bb1e52fc6,55,55),(0x1405d1146cd551fa414,55,57),(0xbd61b021c9b7e90260,55,58)]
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
theorem conclusion : AffineWireTree.Solves t2304 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2304

namespace W113Vega13.C00.N2305
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2305
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2305.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xeb05de,0x1001012110001,[.raw 2 0x1f775fd 8 0x132020704012f02]⟩,⟨2,0x11c7d8c3,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x34ad6ec,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x398498a,0x120101010001,[.raw 2 0x37dddfd 12 0x1330201340130012f020908]⟩,⟨2,0xae0c92,0x1001010120110,[.raw 2 0x1f777d7 12 0x13102010401330130012f06]⟩,⟨2,0x6d63f9,0x1001010121110,[.raw 2 0x1f77757 12 0x1310130012f020108013302]⟩,⟨2,0x746f34a,0x1021010100110,[.raw 2 0x1f777d7 12 0x13402090401330130012f06]⟩,⟨2,0x18a902e,0x1021010101110,[.raw 2 0x1f77757 12 0x1340130012f020908013302]⟩,⟨2,0x404d8d1,0x100100211100,[.raw 2 0x37dfd5f 16 0x12b02013a013401320130012f02090c]⟩,⟨2,0x557cc44,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013202]⟩,⟨2,0x5884111,0x110112000110,[.raw 2 0x35d7fd7 10 0x1360201320130012f06]⟩,⟨2,0x23ade52,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13202012f020704]⟩,⟨2,0x9014c0,0x101101210001,[.raw 2 0x375ddfd 16 0x13a0132012b02090801340130012f06]⟩,⟨2,0x667fdab,0x121101010001,[.raw 2 0x375ddfd 12 0x13302090401340130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2305.length) := [(0x88490,0,0),(0x110a13,0,1),(0x1106ff,0,2),(0x110990,0,3),(0x11119d,0,4),(0x1105f9,0,5),(0x110bc6,0,6),(0x1102a4,0,7),(0x110923,0,8),(0x110661,0,9),(0x110a47,0,10),(0x110421,0,11),(0x110ca5,0,12),(0x88233,1,1),(0x110700,1,2),(0x110949,1,3),(0x11098e,1,4),(0x110a99,1,5),(0x11087d,1,6),(0x110b65,1,7),(0x110f9b,1,8),(0x11088a,1,9),(0x110ab8,1,10),(0x110934,1,11),(0x1103d0,1,12),(0x88305,2,2),(0x11094f,2,3),(0x110c62,2,4),(0x11099f,2,5),(0x110b27,2,6),(0x110825,2,7),(0x110d9f,2,8),(0x1108f0,2,9),(0x110a48,2,10),(0x110680,2,11),(0x110888,2,12),(0x884a6,3,3),(0x1109b7,3,4),(0x110965,3,5),(0x11097a,3,6),(0x11095e,3,7),(0x11096d,3,8),(0x11095f,3,9),(0x11094d,3,10),(0x11096b,3,11),(0x110961,3,12),(0x7fadbd,3,40),(0x97770f18,3,51),(0xa499543,3,52),(0xd624eb2,3,55),(0x6933862,3,56),(0xb8a9a9a2,3,58),(0x880bc,4,4),(0x110a00,4,5),(0x1104ef,4,6),(0x111269,4,7),(0x11072c,4,8),(0x110820,4,9),(0x110bb6,4,10),(0x110c34,4,11),(0x11037e,4,12),(0x884f2,5,5),(0x110a7f,5,6),(0x1107ce,5,7),(0x1108f4,5,8),(0x110ad8,5,9),(0x110809,5,10),(0x11096e,5,11),(0x110c84,5,12),(0x8846e,6,6),(0x110c54,6,7),(0x1108c9,6,8),(0x110a73,6,9),(0x1109d1,6,10),(0x110ae5,6,11),(0x1106f7,6,12),(0x87f9d,7,7),(0x11084a,7,8),(0x110a11,7,9),(0x110605,7,10),(0x110891,7,11),(0x11114b,7,12),(0x880f3,8,8),(0x110b74,8,9),(0x110699,8,10),(0x110dd8,8,11),(0x110e98,8,12),(0x88533,9,9),(0x1109c8,9,10),(0x11074a,9,11),(0x1109a2,9,12),(0x3a9a373,9,39),(0x443ed95,9,55),(0x883b2,10,10),(0x110c7e,10,11),(0x110b5c,10,12),(0x8803c,11,11),(0x110af0,11,12),(0x17f663e2,11,55),(0x8806e,12,12),(0x17cda1d,13,56),(0x7df354,14,55),(0xd95dfa8,15,47),(0x1d1e05c6,15,48),(0xb7bf313,16,47),(0x1fb8b029,18,35),(0x59d46c8,18,43),(0x731ea71,18,49),(0x21e88fc,22,39),(0xe94a94,22,48),(0x354834,22,55),(0x173d4b8,24,45),(0x288fa07,24,47),(0x88dac37,26,48),(0xebdd2,29,39),(0x151795,29,40),(0x1350f94e,29,43),(0x1ac5b64,29,51),(0x187051a,29,55),(0x198c5ed,34,43),(0x138f56b7,34,46),(0x792cfba1,34,49),(0x1c7543da,34,51),(0x75b6fcea,35,44),(0x35dcaf29,35,48),(0x42bfb5a3,35,53),(0x20130339,35,55),(0x492fb33e,35,56),(0x13bb665a,35,57),(0x18c30bb7,35,58),(0x14b119bf6,36,47),(0x138970f3f,36,49),(0xa70637f4,36,51),(0x14f880c,39,45),(0x325e38b,39,46),(0x1e8f30c,39,47),(0x34bda72,39,49),(0xa028b,39,57),(0x74bbe4,40,45),(0x94551e,40,47),(0x12c3594a,43,44),(0x1a32c59,43,45),(0x49479714,43,47),(0xf88bb27,43,51),(0x3afc2c71,43,53),(0xdf42432,43,55),(0x566ac169,44,48),(0x2173eb3,45,48),(0x108bef1,45,49),(0x17245a,46,55),(0x24a0859a,47,55),(0x28beb02d,49,56),(0x18419ba2,49,58),(0x8ba4183,51,57),(0x1a5ce308,51,58),(0x2963521,52,57),(0x35b0c83e,52,58),(0xda22610,55,55),(0x139c4296,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x23273eb,![3,-2,2,0,-4,3,1,1,-1,-1,0,-1,-4]),(46710,![1,15,12,0,7,0,12,-31,-38,20,-27,40,19]),(0x29593,![36,-9,13,0,-32,3,-19,33,-5,4,-3,40,-27]),(0xcb9c8,![9,-26,4,0,-31,23,-10,26,18,7,8,-2,-40]),(0x4a50d,![8,7,18,0,-39,13,34,-10,-40,35,-6,0,8]),(0x50951b9,![3,3,3,0,-3,-2,-3,4,-3,-3,3,-2,2]),(0x28b14,![14,-6,-18,0,-23,7,5,40,12,-5,17,-7,-29]),(0x1348e5,![14,29,23,0,-32,0,-1,13,-40,7,2,1,13]),(0x5c3af,![40,2,-5,0,19,-24,2,-10,-13,-20,9,-1,-9])]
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
theorem conclusion : AffineWireTree.Solves t2305 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2305

namespace W113Vega13.C00.N2306
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2306
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2306.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xbf2a03e4fe583b8,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x62f3012b2cd7a5c2,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c021438053605340a330a31052b041d021a0219020d0a041917]⟩,⟨2,0x412c9ebe89ff3bba,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c020a3805320a31052f0a2e052b021d041b0216020e1915]⟩,⟨2,0x1099bae3b1a43dd8,0x111011000211,[.raw 2 0x3575ff5 25 0xa3805320a31052f0a2e052b021d041b0216020e1915012c02]⟩,⟨2,0x4ff82be2b6c99de,0x110102001110,[.raw 2 0x35dff57 10 0x12f0201360132013006]⟩,⟨2,0xbaf281a111b7b54,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x252dbf12f75afbfc,0x110101020110,[.raw 2 0x35ddfd7 27 0xa36053405330a310a2f052d052c052b0421041d020d1917013002]⟩,⟨2,0x1d38267452f98a36,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x4427b6a85b7eac42,0x1001012110001,[.raw 2 0x1f775fd 10 0x1360132013006012f02]⟩,⟨2,0x8a9b647262e2a54e,0x120101010001,[.raw 2 0x37dddfd 12 0x1330201340130012f020908]⟩,⟨2,0x6fc2a4b639a7d84,0x1001010120110,[.raw 2 0x1f777d7 12 0x13102010401330130012f06]⟩,⟨2,0xb7b73c4fcd70832,0x1001010121110,[.raw 2 0x1f77757 21 0x5380534052f052d052b041a0418020d0f11013302]⟩,⟨2,0x3b5d431ce3551c0c,0x1021010101110,[.raw 2 0x1f77757 12 0x1340130012f020908013302]⟩,⟨2,0x6f7f6ede1599fb6,0x110112000110,[.raw 2 0x35d7fd7 10 0x1360201320130012f06]⟩,⟨2,0x1c7c3e6a7c8e5782,0x110110201110,[.raw 2 0x35d7f57 23 0x5380534052b0a22021f021e021d021802100f13013202]⟩,⟨2,0x3ce48ceeac928d6e,0x110112001110,[.raw 2 0x35d7f57 10 0x1360130012f06013202]⟩,⟨2,0x333381531f8928c,0x2110110001110,[.raw 2 0x35d7f57 6 0x13502013202]⟩,⟨2,0x26b9fcb2aa209a74,0x101101211001,[.raw 2 0x375dd7d 23 0xa380a32052f0f2b0a22021d021b041702121413013402]⟩,⟨2,0x233e71644a0f756,0x1010010200110,[.raw 2 0x1df7fd7 23 0x134020a380a32052f0f2b0a22021d021b041702121413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2306.length) := [(0x39685e2f061523dc,3,40),(0x8b59b7a7fee06288,9,39),(0x79ac9416a63159bc,13,45),(0x9787a8c941a19e42,14,55),(0x1c8d91c1d6b77a36,15,56),(0x9bb72a4a695e6754,16,51),(0x51397c3cfd4fa6dc,16,56),(0xd9fba7815017c0ec,18,35),(0x19f4b20ca30e581aa,18,43),(0x9f5f3b420bae196a,18,45),(0xe7c2e0862b2e8b40,18,47),(0x17286b70f0eace1a2,18,49),(0x1342cdcbe47fb36f2,18,50),(0xcd43248b3bcc3962,18,51),(0xcdaf4aa65f9ab76c,18,55),(0x111be621e20f8793a,18,56),(0x2de3e949301e1ff8,19,45),(0x2f4ff0bb62727102,19,56),(0x64a100cde5c39380,20,43),(0x11a36da672942b2c,22,39),(0x6e04ad0fa15a1538,22,43),(0x6ef901d2eb78276a,22,55),(0x4d8b85077d42206,23,43),(0x655c397014da2274,26,55),(0x197e03fa75d623e,29,39),(0xda3bbaa5bdc77016,29,43),(0x7d340fc69a5de694,29,45),(0x1584c4e098ae318ae,29,51),(0x32388cc3b07784a2,31,43),(0xa915d19717be260e,31,47),(0x5770f45d1052736,31,51),(0x647ab7d61326df06,31,56),(0x4f7da8b95ae04622,32,44),(0x3a4b801e1f0a8ef6,33,51),(0x89656922ee16bd68,33,55),(0x21354da62e4aa3738,34,46),(0x6d357599f15b1875a,34,49),(0x37fbc6a8217461aac,35,36),(0xc51551e853bec1e4,35,53),(0x5652562f38a71406,36,38),(0x14f0098690559311e,36,43),(0x3ec744b3bf86ba9a2,36,49),(0x15b8bdeca3672fa5c,36,51),(0x6cb56fc5e2e97192,36,52),(0x87ee1712129d93d6,36,56),(0x983251c8c17b087,38,44),(0x270ef9c25d3480e,38,47),(0x5e5a12c45c17a49,39,47),(0xe763e6734952604,39,49),(0x7995666a42fbaa0,39,50),(0x16ba14ddf1b20643,39,52),(0x142677ff77efda06,40,48),(0xeefbc93b1396df5,40,56),(0xb754d05c885c40f,42,52),(0x1465cd520b6c12c6,42,56),(0x1c2fb5cbb4534b283,43,44),(0x2711ad46eb3e28a77,43,47),(0x223507aa0aa3ae77f,43,53),(0x161f4fd6b44f9f7db,44,55),(0x741d7095bd3fb777,45,45),(0xa8f186f886f2e2fc,45,53),(0x1455905237a7abc9a,45,55),(0x106651aafa7602394,47,47),(0x40e1f013f32167bc,47,51),(0x7695053841831b9f,47,53),(0x35c58a8c1b2b6742d,47,55),(0xd5c0e94b7dd81000,48,48),(0x34390be656762659e,48,55),(0x1bfc46b2e4ea796e,50,55),(0x3372c6a0abfb5c62,51,53),(0x148268ec7517d0a70,51,56),(0x7d6d64479e8f4bcc,53,56),(0x10b07fd9db0063ccc,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2306 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2306

namespace W113Vega13.C00.N2307
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2307
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2307.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3f419,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x23b0a,0x120101010001,[.raw 2 0x37dddfd 12 0x1330201340130012f020908]⟩,⟨2,53394,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1370135013206012e02]⟩,⟨2,11038,0x1001010121100,[.raw 2 0x1f7775f 12 0x1310130012f060133020104]⟩,⟨2,0x1e1eb,0x1102111000,[.raw 2 0x3f5f57f 10 0x1370201350132012e06]⟩,⟨2,28398,0x101101211000,[.raw 2 0x375dd7f 10 0x137020b040134020004]⟩,⟨2,45572,0x1001010121110,[.raw 2 0x1f77757 12 0x1310130012f020108013302]⟩,⟨2,35503,0x1021010101110,[.raw 2 0x1f77757 12 0x1340130012f020908013302]⟩,⟨2,42959,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,38318,0x110102001110,[.raw 2 0x35dff57 10 0x12f0201360132013006]⟩,⟨2,22518,0x1001020111001,[.raw 2 0x1f7f57d 6 0x13002013602]⟩,⟨2,23638,0x1001010121001,[.raw 2 0x1f7777d 27 0x130020a36053405330a310a2f052d052c052b0421041d020d1917]⟩,⟨2,9424,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,5697,0x1110010200111,[.raw 2 0x15f7fd5 12 0x1350132012e022208013702]⟩,⟨2,19782,0x1020010101110,[.raw 2 0x1ff7757 12 0x1340130012f060133020904]⟩,⟨2,0x1aebb,0x110110201110,[.raw 2 0x35d7f57 12 0x1360130012f022208013202]⟩,⟨2,24839,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1350132012e06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2307.length) := [(6658,0,0),(12944,0,1),(13461,0,2),(13158,0,3),(12950,0,4),(13262,0,5),(13486,0,6),(13178,0,7),(12974,0,8),(13191,0,9),(13080,0,10),(13049,0,11),(13206,0,12),(6939,1,1),(12645,1,2),(13228,1,3),(13732,1,4),(12952,1,5),(12574,1,6),(13244,1,7),(13628,1,8),(13321,1,9),(13366,1,10),(13627,1,11),(13376,1,12),(7152,2,2),(12545,2,3),(12741,2,4),(13062,2,5),(14297,2,6),(13403,2,7),(12432,2,8),(13316,2,9),(12253,2,10),(12606,2,11),(13125,2,12),(7101,3,3),(13274,3,4),(13569,3,5),(12770,3,6),(12678,3,7),(13423,3,8),(12499,3,9),(14128,3,10),(13373,3,11),(13434,3,12),(42276,3,40),(0xef06d,3,43),(0x2d53da,3,44),(0x129e02,3,48),(0x379856,3,51),(0x132b62,3,53),(6884,4,4),(12925,4,5),(12704,4,6),(13202,4,7),(13641,4,8),(13177,4,9),(13168,4,10),(13293,4,11),(13400,4,12),(6790,5,5),(13086,5,6),(12991,5,7),(13134,5,8),(13121,5,9),(13742,5,10),(13411,5,11),(13147,5,12),(7215,6,6),(13164,6,7),(12320,6,8),(13069,6,9),(12324,6,10),(12543,6,11),(13248,6,12),(6963,7,7),(13641,7,8),(13371,7,9),(12786,7,10),(12707,7,11),(12806,7,12),(7168,8,8),(12893,8,9),(13640,8,10),(12963,8,11),(12877,8,12),(7145,9,9),(12949,9,10),(13974,9,11),(13091,9,12),(0xcd3dd,9,35),(96283,9,39),(7263,10,10),(13869,10,11),(13224,10,12),(7298,11,11),(13477,11,12),(0x2021c3,11,55),(6777,12,12),(0x2403c,13,18),(46818,13,29),(0x2344e,13,36),(0x421f5,13,44),(0x33752,13,53),(0x65e41,16,48),(0x62d89,18,43),(0x1d3eb,18,47),(0x5605b,18,49),(38103,18,52),(0x2ba6f,19,52),(0x383cf,20,43),(98345,20,48),(0x1bd4b,20,52),(13627,22,39),(30311,22,48),(0x5a1bb,24,35),(0x4ecfc,24,52),(0x8394e,29,43),(53599,29,45),(0x40241,29,51),(0x3d9ee,29,52),(0x1e03b,29,53),(0xd2abd,34,43),(0x1fbe90,34,46),(29309,34,49),(0x2b83e,34,52),(0xa76de,34,55),(20361,35,39),(0x1ec4b,35,53),(0x30750,36,43),(0x4f26ae,36,47),(0x1ef28f,36,48),(0x2f9d22,36,49),(0x272de7,36,51),(0x39f4f,36,52),(0x27c5a6,36,55),(4602,39,46),(75091,39,47),(22534,40,48),(0x16c5af,43,44),(0x89340,43,47),(63073,43,51),(0xf772f,43,53),(0x1b7e5,43,55),(0x14d5d7,44,48),(0x66014,44,51),(0xa0df2,44,52),(0x4309e,45,49),(18183,45,53),(0x1deb6,45,55),(0x137d5e,46,53),(16604,48,51),(0xe0d62,48,55),(63831,51,51),(0x8abec,51,55),(0x11cfd8,52,53),(0x9addf,52,55),(0x205bc,53,55),(0xee947,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(536,![7,-30,3,-11,-38,30,-13,28,16,26,26,0,-40]),(60,![7,-15,6,17,-19,19,13,-34,-40,9,18,32,15]),(155,![5,-15,1,26,-9,10,9,-6,6,-40,13,-30,-1]),(35269,![1,-2,4,-3,-1,-1,4,1,-3,0,-4,-3,0]),(42,![10,-20,40,-26,-14,-8,40,9,-25,4,-38,-25,-4])]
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
theorem conclusion : AffineWireTree.Solves t2307 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2307

namespace W113Vega13.C00.N2309
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2309
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2309.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x773ef7fe0ac4bad7c2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x2e1422c008ebeab8f0,0x1001010110200,[.raw 2 0x1f775ff 8 0x13102012f020004]⟩,⟨2,0x12c86817d0f2a41c28,0x1001010121001,[.raw 2 0x1f7777d 27 0x13002053405330f310f2f052d052b0a240221021f041d020d1417]⟩,⟨2,0x15487c8e6c67d2d348,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13602012e02]⟩,⟨2,0x2564a32fb22312da1e,0x101101211000,[.raw 2 0x375dd7f 14 0x1360135012f0207080134020004]⟩,⟨2,0xc05d741b1a2db66b0,0x1001010121100,[.raw 2 0x1f7775f 12 0x1310130012f060133020104]⟩,⟨2,0x26264aa426bc569e0e,0x1001012110001,[.raw 2 0x1f775fd 8 0x132020704012f02]⟩,⟨2,0x6754f5332106dc2f0,0x110102001110,[.raw 2 0x35dff57 8 0x12f020132020704]⟩,⟨2,0x3c376e847f5711fd5a,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x49de058ff6e4f2656,0x110101020110,[.raw 2 0x35ddfd7 27 0x53405330f310f2f052d052b0a240221021f041d020d1417013002]⟩,⟨2,0x1508ad2e32f2862356,0x101101210001,[.raw 2 0x375ddfd 31 0x323601963519337d2b012a04280a1f321b0a19281302931501340130012f06]⟩,⟨2,0x103ab30776a63687b0,0x1001010121110,[.raw 2 0x1f77757 12 0x1310130012f020108013302]⟩,⟨2,0x358f85e8c10369a6c0,0x120101010001,[.raw 2 0x37dddfd 12 0x1330201340130012f020908]⟩,⟨2,0x3b4d12631b48a55b2,0x1021010101110,[.raw 2 0x1f77757 12 0x1340130012f020908013302]⟩,⟨2,0x587f15d2261eba660,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013202]⟩,⟨2,0x179ffb0463c9f3222a,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013202]⟩,⟨2,0x20ed1a04aee1a5466,0x1021010100110,[.raw 2 0x1f777d7 12 0x13402090401330130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2309.length) := [(0x47b76d10c39261bfc14,3,44),(0x21b1bf397694b796f8,7,39),(0x3d14d69256e0150508,12,13),(0x11734a868b9931cddce,12,43),(0x11b37c2ec0eb15feb10,13,36),(0x5e45438a10b6710ed4,13,44),(0xbef50e862d7760bd9e,13,50),(0x124aefbde1300d39016,13,54),(0xa1ec3d6a14f97b494,14,14),(0x8720dbe434a92ae518,14,46),(0x72d3c022bb5cdd0658,14,48),(0x2df714cd3fba704a6c,14,52),(0x2ed3cb4f6c69cea70,15,52),(0x6ff82b8f60538d323c,16,47),(0xb26735fb904db93c04,16,48),(0x669c6ee11b98b008d6,18,43),(0xc9f45c46eafa5f8d80,18,47),(0xd560ea42d51c8bd4e,20,43),(0x191cc43a1bc9be5dc0,20,48),(0x79d237dda75a7b05bc,20,51),(0x10916bad89351d5eda8,20,52),(0x1a91982d1df86b9c2a,21,52),(0xb629eeca811c35d04,22,48),(0xa2ae21ed70905b7618,22,49),(0x7500d86a18e37b1ae2,22,54),(0x2eac14788f57f88966,23,48),(0x7630f39764bf658136,23,51),(0x1e2e26348672cabe54,24,24),(0x1a03977acfadda45ec,24,48),(0x71107c9aa6220be440,24,52),(0x16eef9bc87bdf5259b2,24,53),(0x832ed7143ed155ac,25,53),(0x5bc0a65a08669bb78a,26,54),(0x8940e56ce27aa699a,27,39),(0xfc5367b7b67767aa0,28,51),(0xb9cac29ffd7f6d0ec,29,36),(0x6d1aa9686d456de98,29,39),(0x557056be7793084ab8,29,43),(0xeebfbfbd2035edf04,29,44),(0x66dbc7d05b36ff8270,29,51),(0x17f6d3c9d4bed3dbc,32,47),(0xb91424b8b0f832874c,32,54),(0x5e587eb4ba1f6b245c,33,47),(0x4f9866c3b68c21b998,33,51),(0xe260bfa8786e8010aa,33,52),(0x482a3e76e8c07f3bd8,33,54),(0x2e5f69b345d1b986da,36,38),(0x5c60122b2d2d3abb0ec,36,43),(0x1573a23fd7ed494fc3a,36,49),(0x4bb74135c34a130d80,36,51),(0x85fed8c159022a53d,38,54),(0x15862617de066539e,39,39),(0x2119864aebc0c31d3,39,46),(0xb503090c1dab05ae6,39,53),(0x1cc2bf4bc2a179c21d,40,48),(0x66d1f7faae6c5f915,40,51),(0x4432a0f8cb6dd0552,41,53),(0xd84f058a2f2469bf1,42,48),(0x7cc8af14a83e3288,42,52),(0xe02083f41304eb0e4,42,53),(0x73f49006accc35fead,43,44),(0x82d04b2c352c9f51ec,43,45),(0x4683c9785edbc60dfe,43,54),(0x697e888642f5d21f9d,44,48),(0x73f6b7dc62140860f4,44,49),(0x260b8da346f1b11fcb,44,51),(0x2c80b565a3e5d96899,44,52),(0x15b218ee0ec32c0ddbe,45,45),(0x15858ecb0062114c343,45,51),(0x732bf7016dd6c3b0f,45,53),(0xbf430e07358f3ed0a,46,54),(0x1387b68e8130b1ef3d3,47,51),(0x5b9069ae6791f899e3,49,50),(0x2df941a9ea0598a4aca,49,54),(0x176c9280fab33229edd,51,53)]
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
theorem conclusion : AffineWireTree.Solves t2309 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2309

namespace W113Vega13.C00.N2311
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2311
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2311.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2f77f8b9e7928b64,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x16e93d85795ff668,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x92b107016118dc4,0x1101100111200,[.raw 2 0x175f57f 10 0x12c020b020906013602]⟩,⟨2,0xc1be1745bc0d2c0,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201370209020706]⟩,⟨2,0x711330dde72581c4,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040137020904]⟩,⟨2,0x205025049cf5e84,0x1101211001,[.raw 2 0x3f5dd7d 25 0xf350a300a2f0a24021f021d0218021402120f130134020b04]⟩,⟨2,0x5f292e3cdf7de81c,0x120101010001,[.raw 2 0x37dddfd 12 0x1330201340130012f020908]⟩,⟨2,0x6c59b65248b77ec8,0x101101210001,[.raw 2 0x375ddfd 38 0x1af351930642b012a032801276424141d281b0a181e130a1201960b02931b01340130012f06]⟩,⟨2,0x1a2bd4d61c012c04,0x110101020110,[.raw 2 0x35ddfd7 19 0x1e375531552f01293c240a210c1d550f013002]⟩,⟨2,0x662071c2a139838,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013202]⟩,⟨2,0x3cd27553fc0b80e8,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0xe339bc85740656c,0x121101010001,[.raw 2 0x375ddfd 12 0x13302090401340130012f06]⟩,⟨2,0x4a1a3a8692162264,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013202]⟩,⟨2,0x7b4ec68a3fece48,0x111001020011,[.raw 2 0x357dff5 10 0x137020904012c020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2311.length) := [(0xad5a6f9d059b1ad0,3,14),(0x835c9b15bb8746b8,3,16),(0xf69f1c506c66a20,3,18),(0x26e18757291f98b28,3,24),(0x2adb8d2e05126760,3,40),(0x1d3762b29757ec5ec,3,51),(0xc9f08b096c77074,9,39),(0x2442ce309a123480,9,40),(0x12f57d18442f86590,11,14),(0x4228dcc0269ae0c68,11,18),(0x3ccdcc1918bcc6f10,11,44),(0x1c80d2d418084b7f8,12,43),(0x9cc3a49b6588938,13,18),(0x1a5b0a23e1f9d250,14,14),(0x3b1bd29233322530,14,18),(0x38cc072b2ba772b8,14,31),(0x1d4002b5edd5c868,14,46),(0x6bc6929be3f08f40,14,47),(0x12998744132957f68,16,43),(0x39b7b63bb0f00eb8,16,47),(0x136f90ebc244acf34,16,54),(0x970c2fcbe34717d8,16,55),(0x2753dca77575780,17,18),(0x1e3d7c400f81f8c,18,38),(0x2c2391e610cdc51c,18,45),(0x7fd03293054fd4fc,18,47),(0x21c9f4bc40b5c1d8,18,49),(0x1ce913703da86136d,18,53),(0x22c9b356bbdde2998,18,55),(0xeb0ccb0449a0218,20,39),(0x31c803e076d4f90,20,51),(0x2be2a4e4f8d0f64d,20,53),(0x7069c61d6ebc2f60,20,55),(0x64a8354537f7938,22,39),(0x39e7ca932f9fb858,22,48),(0xe252b58163a3477c,24,43),(0xb30079af465ee78c,24,44),(0x41f08d98a2ce0478,24,48),(0x31c803e076d4f90,24,51),(0x13b793e48176747d,24,53),(0x79d06e016807acc0,27,47),(0x12586ef3b1aa7ad6d,27,53),(0x17ef2a1b5472cb08,29,36),(0x83b01e50e49b8d4,29,39),(0x1a6cd2cc9d1c2d8,29,40),(0x93e54a82baca825c,29,43),(0x121baf7c614801010,29,44),(0x262d8921ae0eb788,29,45),(0xc0158446959be458,29,47),(0xda25d65ef7dc3769,29,53),(0x1d60abf716e9dd844,29,55),(0x5a2685ace31944e8,31,31),(0x153c3544eae4173b4,31,43),(0x34cfcdbf94d4b1f8,31,47),(0x815a38b0e8546b10,31,48),(0x31c803e076d4f90,31,51),(0x6512d8aa681fdc,34,39),(0x70f14f81001637d4,34,52),(0x1f555fd1510e12e8,34,54),(0x69697cc66ecbfa00,36,38),(0x35f3cf237b622fe28,36,43),(0x271722f3cd58d0,36,49),(0x5b2a491f4ddfef9a,36,53),(0x379350781af78c2e4,36,55),(0x1a0093ea030e321a,39,44),(0x9274c8a5d92ad10,40,47),(0x1abd8c431a0407f6a,43,44),(0x8f62ecbd25cdfdc2,43,47),(0x6338d9531043fc6e,48,48),(0xe4d679832352e690,48,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1a6b415c55ef9c00,![0,1,0,4,-1,-1,1,0,0,0,1,0,1]),(0x24e255e425f95d88,![1,2,0,0,1,1,-3,-2,-3,-4,2,1,3])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2311 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2311

namespace W113Vega13.C00.N2312
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2312
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2312.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2f2ea,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,51113,0x100100121100,[.raw 2 0x37df75f 25 0x12b0205370a3605330a30052f052d052c021d0214060d0f15]⟩,⟨2,73253,0x100100111200,[.raw 2 0x37df57f 25 0x12b0205370a3605320530052f052c021d0214040e020d0f15]⟩,⟨2,47213,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13701330130012f012d0a012e02]⟩,⟨2,63242,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x1370133012d060130012f012e06]⟩,⟨2,9677,0x1010110201100,[.raw 2 0x1dd7f5f 18 0x137013401330130012f0a0135020b020106]⟩,⟨2,6695,0x1001210101100,[.raw 2 0x1f7775f 8 0x137020133020104]⟩,⟨2,59636,0x1001012110001,[.raw 2 0x1f775fd 8 0x132020704012f02]⟩,⟨2,10320,0x101101210001,[.raw 2 0x375ddfd 27 0x5372335192b01280a24021d0a1b0a13140b3c1301340130012f06]⟩,⟨2,87591,0x120101010001,[.raw 2 0x37dddfd 12 0x1330201340130012f020908]⟩,⟨2,26789,0x120101011001,[.raw 2 0x37ddd7d 12 0x1330130012f060134020904]⟩,⟨2,78195,0x1001210101110,[.raw 2 0x1f77757 8 0x137020104013302]⟩,⟨2,0x2566c,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013202]⟩,⟨2,4482,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13202012f0222020706]⟩,⟨2,84379,0x121101010001,[.raw 2 0x375ddfd 12 0x13302090401340130012f06]⟩,⟨2,28777,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013202]⟩,⟨2,3712,0x110201010001,[.raw 2 0x35fddfd 8 0x133020137020104]⟩,⟨2,18472,0x1011011020011,[.raw 2 0x1d75ff5 25 0x5370a3605330a30052f052d052c021d0214060d0f15012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2312.length) := [(13861,0,0),(27814,0,1),(27225,0,2),(27799,0,3),(28647,0,4),(27477,0,5),(28249,0,6),(27558,0,7),(28369,0,8),(27998,0,9),(27618,0,10),(28169,0,11),(28486,0,12),(13512,1,1),(27865,1,2),(27947,1,3),(27857,1,4),(28097,1,5),(27717,1,6),(27736,1,7),(28327,1,8),(27380,1,9),(28400,1,10),(27517,1,11),(28110,1,12),(13685,2,2),(27924,2,3),(28484,2,4),(27549,2,5),(28405,2,6),(27463,2,7),(28515,2,8),(27974,2,9),(27511,2,10),(27974,2,11),(28715,2,12),(62803,2,48),(13942,3,3),(27850,3,4),(27905,3,5),(27895,3,6),(27825,3,7),(27908,3,8),(27873,3,9),(27839,3,10),(27858,3,11),(27901,3,12),(0x605297,3,36),(0x1e0df7,3,43),(0x2b7f94,3,51),(13330,4,4),(28526,4,5),(27608,4,6),(28351,4,7),(26879,4,8),(27808,4,9),(28769,4,10),(27180,4,11),(26971,4,12),(13768,5,5),(28073,5,6),(27667,5,7),(28316,5,8),(28064,5,9),(27333,5,10),(28338,5,11),(28341,5,12),(13590,6,6),(28227,6,7),(27697,6,8),(27705,6,9),(28013,6,10),(28094,6,11),(27321,6,12),(13774,7,7),(28364,7,8),(27859,7,9),(27742,7,10),(27905,7,11),(28402,7,12),(0x2158fa,7,34),(0x204ab3,7,47),(0xdfded,7,55),(13440,8,8),(28001,8,9),(28211,8,10),(27478,8,11),(26972,8,12),(0x22ae8a,8,47),(13784,9,9),(28258,9,10),(27677,9,11),(27839,9,12),(13464,10,10),(28661,10,11),(28234,10,12),(6741,10,39),(13507,11,11),(27615,11,12),(0x2ac57d,11,47),(0x1d584a,11,49),(13442,12,12),(0xe2687,12,43),(0x18afa3,12,47),(0x38bf8c,12,48),(0x5f385,13,34),(0x4a576,13,55),(11333,14,53),(0x30d08,15,47),(0x89f45,15,48),(0x21a89,16,43),(0x374ce,18,49),(0x399dc,18,53),(4988,20,39),(0x22d77,20,43),(21505,22,39),(0x5982d,23,48),(71396,23,53),(0x2b85f,24,36),(16878,24,39),(14565,24,43),(0x24487,24,47),(0x53ff8,24,48),(0x8bcac,24,53),(3908,29,39),(5339,29,40),(0xbb15a,29,43),(0x5ad64,29,51),(0x3932f,29,52),(94164,31,43),(0x5d6ac,31,47),(0x1de60,31,53),(0x31624,33,48),(72712,34,49),(0x55062,34,52),(0x98ccc,36,47),(0x43405c,36,49),(0x36f85e,36,51),(0x261fd4,36,52),(0xb2efd,36,53),(20882,39,44),(18240,39,47),(5788,39,51),(17335,39,55),(10714,40,47),(19010,40,51),(4035,40,55),(0x1f60b0,43,44),(0x10bb6c,43,51),(0x64e0c,43,55),(0x24226,44,45),(0x9b579,45,45),(0xb4e75,45,51),(0xdd83c,47,51),(0x9e395,47,55),(0xe3311,51,53),(0xf2084,52,55),(0x4d9fc,53,53),(0x45c46,53,54),(0x194e26,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(40158,![2,-2,4,0,-2,-1,1,-3,-3,0,-1,2,4]),(448,![6,40,12,0,6,-11,-11,14,-19,21,-35,30,-18]),(517,![24,-1,27,0,-40,21,-16,17,-33,-6,25,-21,-35]),(6,![3,-23,15,0,9,1,-40,8,21,-17,0,26,-6])]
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
theorem conclusion : AffineWireTree.Solves t2312 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2312

namespace W113Vega13.C00.N2318
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2318
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2318.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,7854,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x5020e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,58233,0x110101021001,[.raw 2 0x35ddf7d 27 0x138020a370a36053405330f31052d0f2b041d021b021902141917]⟩,⟨2,50959,0x1001010101120,[.raw 2 0x1f7775f 23 0x133020a3805360534052e052d052b1424081d02191913]⟩,⟨2,0x1f810,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013802]⟩,⟨2,17669,0x100100121100,[.raw 2 0x37df75f 8 0x12b020137020a04]⟩,⟨2,2446,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,70783,0x110101012001,[.raw 2 0x35dddfd 6 0x13802013302]⟩,⟨2,32584,0x110101010021,[.raw 2 0x35dddfd 23 0xa3805360534052e052d052b1424081d02191913013302]⟩,⟨2,0x1fff6,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013202]⟩,⟨2,22416,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013202]⟩,⟨2,19049,0x101001021011,[.raw 2 0x377df75 10 0x1350201310224020a06]⟩,⟨2,0x1d788,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13202012f020704]⟩,⟨2,8987,0x1011011020011,[.raw 2 0x1d75ff5 8 0x137020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2318.length) := [(1575,0,0),(1825,0,1),(1544,0,2),(3568,0,3),(2520,0,4),(1133,0,5),(3049,0,6),(2178,0,7),(1713,0,8),(2041,0,9),(2693,0,10),(2772,0,11),(2003,0,12),(1240,1,1),(1715,1,2),(1881,1,3),(2707,1,4),(2508,1,5),(1388,1,6),(2159,1,7),(2472,1,8),(2464,1,9),(1726,1,10),(2335,1,11),(2212,1,12),(1490,2,2),(1256,2,3),(1580,2,4),(3010,2,5),(2354,2,6),(2032,2,7),(2329,2,8),(2021,2,9),(2019,2,10),(1406,2,11),(2459,2,12),(906,3,3),(3406,3,4),(1344,3,5),(2914,3,6),(1324,3,7),(1545,3,8),(1895,3,9),(2077,3,10),(2502,3,11),(2615,3,12),(0xeb452,3,43),(0x6cfa7,3,52),(1214,4,4),(1524,4,5),(1734,4,6),(2664,4,7),(2151,4,8),(2391,4,9),(2347,4,10),(2898,4,11),(1593,4,12),(1455,5,5),(1665,5,6),(2274,5,7),(2585,5,8),(2179,5,9),(2020,5,10),(1683,5,11),(2311,5,12),(1792,6,6),(2106,6,7),(1713,6,8),(1863,6,9),(2750,6,10),(2097,6,11),(2021,6,12),(837,7,7),(2181,7,8),(2107,7,9),(1863,7,10),(2128,7,11),(2695,7,12),(1206,8,8),(2244,8,9),(1956,8,10),(2019,8,11),(2294,8,12),(1155,9,9),(2036,9,10),(2257,9,11),(2304,9,12),(66587,9,39),(1249,9,40),(1117,10,10),(2155,10,11),(2396,10,12),(0x200880,10,36),(0x18aa8,10,39),(1328,11,11),(2153,11,12),(801,12,12),(0x69f1e,12,43),(630,14,40),(44821,14,50),(0x2d220,18,35),(0x19f04,18,43),(0x309be,18,49),(0x215a8,20,43),(21192,22,40),(0x474d7,22,52),(0x73bb7,24,34),(0x40304,24,35),(0x37815,24,54),(0x20df0,28,52),(9568,29,39),(0x50c24,29,43),(61695,29,50),(0x378e4,31,47),(30190,32,53),(41713,34,39),(0x540a2,34,49),(51716,34,52),(50327,35,39),(22763,35,40),(0x20c998,35,44),(0x3a49b,35,51),(0x1b7b1d,35,52),(0x26a0d1,36,47),(0x67910e,36,49),(0x50b40,36,53),(0x404a5a,36,56),(5385,38,52),(30375,39,47),(6662,39,49),(13723,39,52),(34921,39,53),(25571,40,47),(81791,40,49),(32988,40,50),(6788,40,52),(12542,40,53),(74517,40,56),(0x6584f,43,44),(0x6bd32,43,47),(0x94eb1,43,56),(0x840fe,44,45),(0x18c061,44,49),(0x92879,44,52),(0xbce0d,44,53),(0x130241,44,56),(0xc0fb7,45,48),(0x3b434,45,53),(0x4d5c2,47,48),(0x8707a,47,52),(0xdfdad,48,56),(82244,49,50),(0x1a86ef,49,51),(0xa85f8,49,53),(68850,50,50),(0x1e19a,50,53),(0xbb341,52,52),(0x108b80,52,53),(0x31748,52,54),(47056,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(6215,![4,-4,4,-1,-4,2,2,-1,-1,1,0,0,-3]),(54835,![0,3,-2,-3,-1,0,2,0,-2,4,-1,0,0]),(668,![11,-28,23,-1,-23,2,40,-7,-10,-13,11,-18,2]),(575,![2,-3,-10,-29,32,-11,13,-34,-7,-10,-9,2,40]),(683,![20,-2,-9,40,18,-23,5,5,-18,-6,-1,1,2]),(48136,![2,-4,1,-1,-4,2,3,1,0,1,1,2,-2]),(1682,![23,-8,-5,-40,16,7,7,-18,-9,-5,-13,-10,7]),(4,![40,-7,-29,34,26,-37,23,-7,-18,-4,9,21,-3])]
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
theorem conclusion : AffineWireTree.Solves t2318 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2318

namespace W113Vega13.C00.N2320
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2320.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x47ba3,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,51422,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,7368,0x1001100111200,[.raw 2 0x1f5f57f 23 0x539053805330532052f0f2c041d021c04181413012e02]⟩,⟨2,0x47002,0x1001010100120,[.raw 2 0x1f777df 10 0x1380201350224020a06]⟩,⟨2,25724,0x110101011021,[.raw 2 0x35ddd7d 10 0x1350224020a06013802]⟩,⟨2,66848,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013202]⟩,⟨2,56834,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013202]⟩,⟨2,31986,0x1011011020011,[.raw 2 0x1d75ff5 8 0x137020a04012b02]⟩,⟨2,55555,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13202012f020704]⟩,⟨2,35635,0x1010110120100,[.raw 2 0x1dd77df 10 0x1310224020a06013502]⟩,⟨2,15650,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,68364,0x101001011021,[.raw 2 0x377dd7d 10 0x1350201380224020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2320.length) := [(4525,0,0),(9385,0,1),(8833,0,2),(9318,0,3),(9631,0,4),(8580,0,5),(8567,0,6),(9178,0,7),(9417,0,8),(8998,0,9),(9014,0,10),(8591,0,11),(9298,0,12),(4268,1,1),(9622,1,2),(8681,1,3),(8168,1,4),(9697,1,5),(9446,1,6),(9171,1,7),(8896,1,8),(8921,1,9),(8575,1,10),(9316,1,11),(8487,1,12),(4403,2,2),(9277,2,3),(9478,2,4),(8619,2,5),(8602,2,6),(9105,2,7),(9143,2,8),(9212,2,9),(9487,2,10),(8832,2,11),(9507,2,12),(4383,3,3),(8669,3,4),(9358,3,5),(9439,3,6),(8950,3,7),(8844,3,8),(8939,3,9),(8786,3,10),(9557,3,11),(8686,3,12),(0x20a548,3,49),(0x2bf2e8,3,52),(4139,4,4),(9709,4,5),(9654,4,6),(9163,4,7),(8986,4,8),(8799,4,9),(8349,4,10),(9554,4,11),(8291,4,12),(4227,5,5),(8673,5,6),(8904,5,7),(9050,5,8),(9319,5,9),(9678,5,10),(9009,5,11),(9618,5,12),(4342,6,6),(9017,6,7),(9200,6,8),(9311,6,9),(9491,6,10),(8764,6,11),(9589,6,12),(4500,7,7),(9067,7,8),(8912,7,9),(9058,7,10),(9039,7,11),(9104,7,12),(4556,8,8),(8842,8,9),(8978,8,10),(9000,8,11),(8977,8,12),(4499,9,9),(9133,9,10),(9049,9,11),(9032,9,12),(12667,9,40),(4389,10,10),(9107,10,11),(8620,10,12),(0x4a5af3,10,36),(63146,10,56),(4427,11,11),(9325,11,12),(4242,12,12),(77707,13,36),(25712,22,40),(9088,24,40),(0x309f9,24,54),(3481,27,40),(8747,28,40),(0x82f0c,29,36),(21274,29,43),(0x23d5d,29,47),(53516,29,53),(0x48108,29,57),(15147,31,52),(0x179252,32,36),(23892,32,40),(0x3f0b9,32,56),(0x49c2f,34,47),(0x1cf889,34,49),(0x2c2a7e,34,56),(0x34f84,34,57),(0x12ef1d,35,47),(0x10cf72,35,56),(0x210bb,35,57),(0x2c3145,36,46),(0x627b0,36,48),(0x1965ef,36,49),(0x96bad,36,52),(0x16d5c6,36,57),(4058,40,43),(27667,40,49),(38994,40,50),(57246,40,53),(39545,40,56),(32804,40,57),(50212,42,56),(0x19748c,43,44),(0x7b884,43,47),(0xa2dff,43,50),(0x9a796,43,57),(0x2767d,44,44),(2971,44,49),(0xbe518,44,53),(0xce832,44,55),(0x5b623,45,50),(0x106603,46,47),(86437,46,50),(0x1e84f4,46,56),(0x13a5ff,46,57),(0x98c86,47,49),(0xd43fd,47,53),(0x154f16,47,54),(0x51c68,47,57),(0x5b71d,48,52),(0x2ec32,48,55),(0x1447da,49,50),(0x148506,49,54),(0x3facf,50,50),(0x161352,50,52),(0x32d7a,50,53),(0x35830,50,55),(0x8717c,50,56),(0x48e5a,52,52),(11829,52,53),(0x2522f,52,54),(0x67351,53,55),(0x36f21,53,57),(0x5d5df,54,55),(0x10471e,54,57),(0x276b6,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(259,![20,-32,23,-22,-40,31,28,3,-5,-7,-21,8,-27]),(32960,![1,1,-1,1,-2,-1,-1,4,4,2,0,-3,-3]),(874,![14,-18,14,-31,-40,18,28,2,10,8,14,-29,-6]),(246,![14,5,-5,2,22,1,14,-17,-26,-40,28,-29,31]),(367,![40,-4,1,-8,10,-19,-11,16,25,-22,-21,-12,-8]),(675,![21,3,-2,-27,-4,-21,8,-13,-12,0,15,40,-1])]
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
theorem conclusion : AffineWireTree.Solves t2320 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2320

namespace W113Vega13.C00.N2321
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2321
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2321.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x38a57717454362e37874,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x22891ee6a282949ce8c72,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x25610b7a08b91af5aa770,0x1001010100120,[.raw 2 0x1f777df 10 0x1380201350224020a06]⟩,⟨2,0x66da7734f383dd4b8902,0x110101011021,[.raw 2 0x35ddd7d 10 0x1350224020a06013802]⟩,⟨2,0x20c3e533253fc3076de8,0x100100121100,[.raw 2 0x37df75f 8 0x12b020137020a04]⟩,⟨2,0x4cf6f097cf0b44e05e94,0x1001010110021,[.raw 2 0x1f775fd 19 0x1e391e381e343c3001290c1d0a1a550f012f02]⟩,⟨2,0x557840c646935566a5b8,0x1001010110201,[.raw 2 0x1f775fd 8 0x131020004012f02]⟩,⟨2,0x39d17dfe0cbd2f4ea5a4,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x2d603de6a9d69db3417c,0x111001021011,[.raw 2 0x357df75 10 0x135020a040131022404]⟩,⟨2,0x79ac407d118627d5c4a4,0x110102001110,[.raw 2 0x35dff57 25 0x12f02053905380537193214310530192e0128041908174115]⟩,⟨2,0x1936ae485429554cbca10,0x1110010000121,[.raw 2 0x15f7fdd 12 0x1340201390130012f020908]⟩,⟨2,0x94b4a9d8d49afed65652,0x101001011021,[.raw 2 0x377dd7d 10 0x1350201380224020a06]⟩,⟨2,0x2554b7583dfc2ab913cc,0x101001021011,[.raw 2 0x377df75 10 0x1350201310224020a06]⟩,⟨2,0x9d6cece0894d46e960c,0x1011011020011,[.raw 2 0x1d75ff5 8 0x137020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2321.length) := [(0x70fc849705a8b517d76,9,40),(0x937d3e0b4b4e9e6b1e368,10,36),(0x3eb819bfb0c8b32fef2a,13,44),(0x3af7e01add36653dc4750,13,47),(0x60760aaf59413b0050274,13,48),(0x626683cb6900069a581c,13,50),(0x1f9c7d737a8e1ef60d974,13,53),(0x20e58b27af21d518784e8,14,57),(0x1f4f05f437d480f4d462c,15,44),(0x87365f1f363931c8f078,18,49),(0x2945d900b63ebcc234d2,18,54),(0x62ec0000c5b4619b25dc,20,24),(0x464612615082837b44e4,20,27),(0x6152cd916a4e152a5a4,20,29),(0xa08d1b8f93709f74b6a8,20,57),(0x3cc40ce38243cf494d60,22,40),(0x29517b35248d0ad08c3e,22,49),(0x2f8576c7a05e5132a6494,22,56),(0x1850063e27af878db5c0,22,57),(0x2da70bd942b32511a55b0,24,36),(0x5022488a603f7707e908,24,40),(0x5020202ec12a0f102f20,24,48),(0x24fd16a144f7c7993e09a,24,54),(0x3f06125c5b978268e13ca,24,57),(0x3a161548f938c0f49300,27,40),(0x3e868e194489fd14d3ac6,27,56),(0x22883c38474f4e3975a4,28,40),(0x2a70b4260a071347457fa,28,56),(0xc93f4580afebaf73fb08,29,29),(0x9767820d6c712c33d338,29,31),(0x1785157e1203186addaa,29,40),(0x8767e9eac48ddab773ca,29,47),(0x1942da31aba81b8ef68e6,29,48),(0x156b82694b4f689b69eb4,29,53),(0x3abedf791d206131add0,29,54),(0x1f4b8dab697a0d1e75c76,29,57),(0x610e57a450b8ce6152b44,31,36),(0x1185880903f945d8b7e2e,31,52),(0x22a4544c3d5bd74268fb4,32,36),(0xc1a99c71d96d4118d62,32,40),(0x302d0114122ce2a59384e,32,44),(0x16b7db574d10c7c195da2,32,56),(0x44a08ad81922e10bbf304,34,43),(0x1061ebb95bf7b62ab2e88c,34,49),(0xa7379d48a1cd917df5e4,35,39),(0x322678a3c9790e0c5204,36,38),(0x10e322fd21f0a8da5098c2,36,49),(0x4a13466860d369826b0e,38,47),(0x171cbacdc4daa4b8f484,38,50),(0x6a498f160dddec311920,39,46),(0x1f0aab5cbfbb4d3819a5,39,49),(0x2287249f1eb316caf409,39,56),(0x2e84cf3be95ab5f581c6,40,49),(0xb93f7dc5db995924a1cf,40,50),(0x40f6060a0272dbd19740,40,53),(0x2b0e72804b3574d42b2f,40,57),(0x35891f6c7aadaffd7e48,42,46),(0x3195763dfab11118c841,42,57),(0x29a7d73450791a19eb2b,43,43),(0x24093d2f6f1f694dd3818,44,44),(0x6ad3af301a636287e749d,44,49),(0x149a3779eb39c7a56c5aab,44,53),(0x260547be0a6bd69b14a87,44,54),(0x611971823f597cadb8d77,44,55),(0xc6a11835ea87be523b9,44,57),(0x11ec80837943649280a4c,45,53),(0x24093d2f6f1f694dd3818,46,50),(0xff4889482dde765f0315,46,52),(0x27ad6aa6ca522b327d40,47,53),(0xa3b97713241fc05465e92,49,50),(0xe66e539ba16363478e19a,50,52),(0x97b0b49aced05af1f2f20,50,56),(0xb36aded72350ae93485d2,50,57),(0x2acb7b864be5ef58980fa,52,54),(0xf9d338f5be0f0047383e,52,55),(0xb883e05ce2681d31ec78,53,53),(0x1db5e574885aa2913af59,55,55),(0x777fda62f198240ddd73f,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2321 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2321

namespace W113Vega13.C00.N2322
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2322
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2322.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xc5c525cdd7f7c86df06c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x27575613b509064dea0c,0x110102001110,[.raw 2 0x35dff57 8 0x12f020132020704]⟩,⟨2,0x87236e1161668ae38808,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x3444881e442db071c26c,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013202]⟩,⟨2,0x39833a22f193d1926c72,0x1001010120100,[.raw 2 0x1f777df 10 0x1310201350224020a06]⟩,⟨2,0xf2974083869b6eef23e,0x1001100111200,[.raw 2 0x1f5f57f 21 0x537053505320a2c021d04180214020e0f11012e02]⟩,⟨2,0x656ce3c5619fc7e0620,0x1001010201110,[.raw 2 0x1f77f57 29 0x1330228370a34193205310f30192e012846240a220c20121d0c194119]⟩,⟨2,0x25d1d942bc4cfa5786b0,0x110110201100,[.raw 2 0x35d7f5f 34 0x13702070419374b3519347332732d322c022a64241021141d2e192416061302a71b]⟩,⟨2,0x5057d0658cd1a47450,0x1010110120100,[.raw 2 0x1dd77df 10 0x1310224020a06013502]⟩,⟨2,0x19f4f6d8a41214eb4a4e,0x1210110100100,[.raw 2 0x1dd77df 15 0x1370134013101250224020b013502]⟩,⟨2,0xe845ac868bad2c14a2a,0x101001021011,[.raw 2 0x377df75 10 0x1350201310224020a06]⟩,⟨2,0x9e78ce2d8e48508a392,0x201001011011,[.raw 2 0x3f7dd75 15 0x1350201370134013101250224020b]⟩,⟨2,0x1c7faabb8a16424eeba4,0x110100201100,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩,⟨2,0x40822d9b0c8ef4d56888,0x110101210001,[.raw 2 0x35dddfd 29 0x28370a34193205310f30192e012846240a220c20121d0c194119013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2322.length) := [(0xec71b1c34f4a5687960,7,20),(0x3301a6b8db108193e756,10,40),(0x21390ab621cc42d288e,13,40),(0x273cae50c40f9d0386c00,13,44),(0x4338e4f5d1090b0f56d6,13,45),(0x2d315fd078ce1050e16,13,47),(0x893433540961139d9f78,13,52),(0x13e4516f02c8285115f66,13,53),(0x148d4dc8b8a423264bc4,14,29),(0x2f511897bda31b92714,14,40),(0x191b711fbc018364590,17,53),(0x15305a4bf60d34e5c13c8,17,55),(0x1c8405643010d46a7f74,18,29),(0x450ee40e59b28a7629ce,18,46),(0x424f8d4827b1de3ac928,19,50),(0x1056d6c537647d748e2c,20,46),(0xc2c0ce9f4d26396f62bc,20,49),(0xb64bb74db64cf824f510,21,36),(0xa6f7dc0b685851837be0,22,36),(0xa1080d93a0a2a7b0f3bc,22,52),(0xf827bd3515933a7fdfc8,22,55),(0x3fbc27f6b34ac3c365a0,24,24),(0x6b101b49cf5d494761c4,24,48),(0x6aee911f785d3015fc1a,24,54),(0xe40744ac34cdef8a7aa4,24,55),(0xfac553cd74a88500a80,26,52),(0xf6c70f2a0a0f2e0224b8,26,55),(0x4abb10e31e21e437e31c,27,29),(0x14439b34030e50007796,27,55),(0x109ecc6e8d07336a2a3c,28,29),(0x3004c96eafa2ec96d6aa,28,55),(0x340ec5b410f921d139f8,29,31),(0x860ad17d272dfae3225c,29,32),(0xd008b5f1dfd86820a5c,29,39),(0x32c6daec465388fca66,29,40),(0x89016890a92c92cf44a,29,47),(0x381eb6a7297c4e350d24,29,50),(0x6757bc32172891c9f9d6,29,53),(0x75ef54b5d731840acf1a,29,55),(0x5965b271cc800751ff8d8,32,36),(0x726d9c6d03b309b866fa,32,44),(0x15c7b7495e952e4717a4c,32,52),(0xbb80262522669182defc,33,55),(0x463f9ff3754e660c28aba,36,49),(0x6291e65affb02b9df510,36,50),(0xa4b3c73a9e1c4bc969,38,40),(0x5eef062561cf5dedd93,38,45),(0x22a64d33a6e93415db5b,38,48),(0x93bd1b710e0f4ce5fd2,38,55),(0x42a97c5fda740af5a6,39,39),(0x4456b4e6651d56bf60df,39,46),(0x2ad8e200d2046c2308ab,39,47),(0x22530e8c609d68016703,39,49),(0x32d6acb42bfc2587426,39,54),(0xaa5902b3baabd1643d3,39,55),(0xcec283ae04145f0c3a,40,40),(0x2388f52d7f2cd474645,40,46),(0x18d27ae6503af6e7f095,40,47),(0x16f68b137846079fc196,40,55),(0x14e814cfc75f0bf0480e,41,50),(0xd0cff09ed3903e120b1,42,46),(0x5fcf70ef3bc19e8e721,42,50),(0x1b08ed8129028db5fb279,43,44),(0xef62380f5a29909a6534,44,44),(0xf8531dfe81e5f59bf701,44,49),(0x39067db1e8b8604eb3cae,44,53),(0x1a4d4c65a77133b880ab1,45,45),(0xd2631b1a567131ee0ee9,45,47),(0x390fc36b92e55ebc67e7,45,53),(0xde038205a93234a1acb0,46,52),(0x1620ef531193c10204cb3,47,47),(0x7bfc800a5e31d912999c,47,53),(0x187f429a59e4f9ae15f8f,47,54),(0xd139bfc75aa888379f65,48,52),(0xc9c507475bea4a452c89,49,51),(0x198262b8ff8c53a988a69,52,52),(0x74291794d504820c597c,52,53),(0x11a16ec227693f9d6e4a5,53,55)]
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
theorem conclusion : AffineWireTree.Solves t2322 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2322

namespace W113Vega13.C00.N2323
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2323
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2323.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x56cad,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1bdae,0x101001021011,[.raw 2 0x377df75 10 0x1350201310224020a06]⟩,⟨2,1570,0x110102001110,[.raw 2 0x35dff57 8 0x12f020132020704]⟩,⟨2,30466,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,13134,0x110101010201,[.raw 2 0x35dddfd 12 0x136012e012c020a08013302]⟩,⟨2,54663,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,5875,0x1001012110001,[.raw 2 0x1f775fd 8 0x132020704012f02]⟩,⟨2,17316,0x1002010101110,[.raw 2 0x1ff7757 8 0x133020136020a04]⟩,⟨2,79242,0x1012010101110,[.raw 2 0x1df7757 8 0x133020a04013602]⟩,⟨2,50266,0x1010210101110,[.raw 2 0x1df7757 10 0x1330224020a06013602]⟩,⟨2,24876,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013202]⟩,⟨2,0x25e3d,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13202012f020704]⟩,⟨2,24176,0x102101010001,[.raw 2 0x37dddfd 8 0x136020133020a04]⟩,⟨2,73624,0x112101010001,[.raw 2 0x35dddfd 8 0x136020a04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2323.length) := [(3615,0,0),(7967,0,1),(7575,0,2),(7270,0,3),(8270,0,4),(8067,0,5),(7516,0,6),(7262,0,7),(7886,0,8),(7832,0,9),(8241,0,10),(7724,0,11),(7844,0,12),(3867,1,1),(7912,1,2),(7677,1,3),(7689,1,4),(7656,1,5),(7791,1,6),(7803,1,7),(7715,1,8),(7859,1,9),(7778,1,10),(7541,1,11),(7889,1,12),(3883,2,2),(7653,2,3),(7997,2,4),(7788,2,5),(7559,2,6),(7635,2,7),(7771,2,8),(7721,2,9),(7834,2,10),(7909,2,11),(7721,2,12),(3864,3,3),(7624,3,4),(8171,3,5),(7628,3,6),(7940,3,7),(8210,3,8),(8316,3,9),(7207,3,10),(8164,3,11),(6988,3,12),(0x1e77c1,3,49),(0xad882,3,52),(3740,4,4),(7411,4,5),(7996,4,6),(7734,4,7),(7739,4,8),(7655,4,9),(8577,4,10),(7402,4,11),(8060,4,12),(3779,5,5),(7967,5,6),(8139,5,7),(7863,5,8),(7691,5,9),(7594,5,10),(8201,5,11),(7527,5,12),(3802,6,6),(7688,6,7),(7901,6,8),(7825,6,9),(7753,6,10),(7996,6,11),(7634,6,12),(3955,7,7),(8014,7,8),(8178,7,9),(7147,7,10),(8164,7,11),(7198,7,12),(3753,8,8),(7730,8,9),(7348,8,10),(7627,8,11),(8080,8,12),(3730,9,9),(7018,9,10),(8407,9,11),(7546,9,12),(4409,10,10),(6735,10,11),(9099,10,12),(50940,10,40),(0x77a97,10,44),(0x8eb07,10,52),(3609,11,11),(7766,11,12),(3880,12,12),(0x19163e,12,35),(79101,13,36),(0x83b2f,13,44),(1253,14,50),(0x1e758,20,35),(28435,20,46),(82037,20,49),(13948,20,53),(2452,22,40),(0x24259,22,46),(0x3c786,22,49),(6467,25,40),(0x3214e,25,54),(779,28,40),(0x79678,29,36),(7967,29,40),(23974,29,45),(0x35ae1,29,54),(781,30,40),(0xc411f,32,36),(17108,32,40),(0x92dde,32,44),(0x89c3b,34,45),(0x97073,34,47),(0x177b42,34,49),(0x6f589,34,54),(47295,35,39),(29466,35,40),(0xa0f7e,35,50),(0xc54fe,35,52),(0x25c47d,35,54),(0x2f9805,36,49),(0x6986a,36,52),(0xfe73f,36,53),(0x13cea7,36,54),(0x9303a,37,54),(76701,39,46),(8370,39,48),(36050,39,49),(6324,39,50),(6004,40,46),(50090,40,48),(0x8b52d,43,44),(0x3a394,44,44),(0x6cde0,44,45),(0x19df2b,44,48),(0x213b3,44,49),(0x2cc4d,44,52),(0x32b65,44,53),(0x4ed8b,45,45),(0x1a230,45,48),(0x4e4bd,45,50),(0x5a9c6,45,53),(0x454a9,46,52),(0x31a52,48,48),(0x1dcce,48,49),(0x8cb55,48,52),(0x134710,49,50),(0x4c3b8,49,51),(0x4796a,49,54),(0x63ba7,50,50),(0x745b8,50,51),(0x19a7b6,50,52),(0x6408d,50,53),(0x9d16b,52,52),(0xa67da,52,53),(0xa4d95,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(876,![10,-13,13,-15,-32,1,12,2,13,40,17,-31,-16]),(25,![11,1,0,-19,15,-9,-1,-18,-4,-16,40,-17,24]),(120,![40,-9,18,37,-21,-15,24,25,-29,-16,-23,-30,40]),(606,![32,-17,2,-40,11,-7,-4,3,22,-20,-33,-5,-11]),(277,![22,3,6,9,-27,-33,5,13,13,-20,30,40,-22])]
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
theorem conclusion : AffineWireTree.Solves t2323 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2323

namespace W113Vega13.C00.N2328
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2328.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x17b0ed2b5c792e3b9a5acc,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xd2c0cef1ae70d3227781c,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0xe018b1fcf1906b592422c,0x110102001110,[.raw 2 0x35dff57 26 0x12f0232396436193364321931322e322b012a04280a1901af15]⟩,⟨2,0xcb50119ed24d28095e0a2,0x1001010121100,[.raw 2 0x1f7775f 29 0x138013301310605390f380a34052e0a2d052b1424081d02190a011e15]⟩,⟨2,0x51b83833344df811aaa90,0x21101111000,[.raw 2 0x3f5d57f 12 0x1390138012d020908013402]⟩,⟨2,0x10c24c275b010dafe36fca,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013802]⟩,⟨2,0x61398a2a92b43f5a9d46,0x100100111200,[.raw 2 0x37df57f 21 0x12b020a390a360532052f052c021d0216060e0f11]⟩,⟨2,0x235e7efdf7726eb1e81ec,0x1001010201110,[.raw 2 0x1f77f57 36 0x133024b3901e138323501af32642e7d2b032a072901962401c82364221420321d03901b]⟩,⟨2,0xc1ff6f8b3b9731d257bb4,0x100100121100,[.raw 2 0x37df75f 21 0x12b020a390a360532052f052c021d0216060d0f11]⟩,⟨2,0xe613a8126b9a5d68e580,0x1120010000111,[.raw 2 0x17f7fd5 12 0x1340201390138012d020908]⟩,⟨2,0xb7c02bb861d7b6102b50a,0x10110201100,[.raw 2 0x3dd7f5f 27 0x139020a3405330a2e0f2d052b1423041d021a04130812020d2317]⟩,⟨2,0x12ec28ddbbeb91f317b40c,0x1110010000211,[.raw 2 0x15f7ff5 16 0x13402013901360132012f012b02090c]⟩,⟨2,0x4f4655b7573b78076f478,0x1101021010011,[.raw 2 0x177ddf5 8 0x136020b04013902]⟩,⟨2,0xa7d103f5200d2ac02a91a,0x1121001010011,[.raw 2 0x177ddf5 12 0x1380134012d020908013902]⟩,⟨2,0x1433e371eb7a799b169dc,0x110121100,[.raw 2 0x3fd775f 16 0x1390136012b0601380134012d020908]⟩,⟨2,0x88d4df407d1769521b76a,0x1001012110001,[.raw 2 0x1f775fd 26 0x32396436193364321931322e322b012a04280a1901af15012f02]⟩,⟨2,0x9e58d32cc1824df2f82c,0x121101011001,[.raw 2 0x375dd7d 12 0x13802090401390134012d06]⟩,⟨2,0x78a301a31264aea44c222,0x1020010100110,[.raw 2 0x1ff77d7 12 0x1390134012d060138020904]⟩,⟨2,0xa01bd2fae68a203b4efa6,0x110101010021,[.raw 2 0x35dddfd 25 0x5390f380a34052e0a2d052b1424081d02190a011e15013302]⟩,⟨2,0x2cfef5bcc0e489cafc92c,0x110110201110,[.raw 2 0x35d7f57 23 0x53905370533052b0a22041e021d0210020d1413013202]⟩,⟨2,0x5433c37db960ec8318620,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013202]⟩,⟨2,0xf8a19c22b554e860c902,0x110101020110,[.raw 2 0x35ddfd7 25 0x5390a310f2f0a2e052d0a2c052b0a24061d040d1415013002]⟩,⟨2,0x1b613fbd4182804e84740,0x110101210001,[.raw 2 0x35dddfd 36 0x4b3901e138323501af32642e7d2b032a072901962401c82364221420321d03901b013302]⟩,⟨2,0x12dcb9461c149f2ff9e00,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13202012f020704]⟩,⟨2,0x123cc8d45063c899e4cc6,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1320201040139020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2328.length) := [(0x695ce4697c62414a38c74,3,40),(0x24529987ab0160747e180,9,40),(0x102070015e3fd257b97bac,13,18),(0x6719af39182b0b50f3c750,14,36),(0x12ed4767089c88c52947a,14,39),(0xde3945754e98100b2e8e0,15,44),(0x2dbe03bac1e4bf654a4dc,16,24),(0x7946b77d30607b9de5da,16,52),(0x3e635b3e11e92ef1a754c6,17,43),(0x7aebc28d6786a403676a,17,56),(0x17fbff1bd3a431f475aea,18,43),(0x11fa7765255edfc9f5ea04,18,52),(0x37d75e8a01059a24c730a,19,43),(0x144d43f8186d5fc9c34f1e,20,43),(0x14ab73066acb9db535d87a,21,43),(0x1a5720202be006eca5ce30,22,51),(0x26ad8dbfaa9cedf50710b0,22,52),(0x12e3c66d98a0ca0f09d656,22,54),(0x3ed17269491ec6304d252,23,43),(0x343d6f30ca13feaf7bed94,24,45),(0x23236cc289244b7a50321c,24,48),(0x2f2d383514e4658de24e,25,50),(0x35636586db60518c1c6f8,26,43),(0x9e0d6c37d5bd2cdbf331e,26,48),(0x3a8c0914ba8f2f41350798,26,52),(0x56407242322b581174eac,27,29),(0x907d921832bd02e9a70a0,27,34),(0x3d8243a7f23889707d70,27,40),(0x11f2285e8192cf567f49e0,27,57),(0xa14cbcd4749399fcd2974,29,29),(0x2223e81282d312b8cfe16,29,38),(0x771e5ebdf6517ccd20e00,29,39),(0xc1336d564046dc4b748c,29,41),(0x2c0edfc03ab3ed491dccc,29,53),(0x31a8aa6fe6d448b438ef94,31,52),(0x2a11c500f182e3b4c8d7ec,32,36),(0x1760cb4505ff8304aee8f8,32,43),(0x14099bd5965b8377787cd0,33,36),(0x122170aeafd6d6c7ee972a,33,43),(0x114255d8046b632e0e2dd8,33,47),(0x268ab771f7469289dbe01e,33,56),(0xc6721e2fda46588c92450,36,38),(0x45d88610d1489734eace1,38,47),(0x1846152603c29f7f861c7,38,48),(0x9fdf4e53e4c6d18b448a7,38,51),(0xc9c414846646def5b21b7,39,46),(0x2287aefdc73c3bd9b2cfe,39,47),(0xa757ee1dbdbcd7a9a3f41,39,50),(0xebdca1e66cd572287b72c,39,51),(0x13ffd3270b056c58ea6a4,39,54),(0x8523860db5f47ce6be06a,39,57),(0x871b12e92fce39ee68f,40,46),(0x19faf2736cc8f412a50d0,40,48),(0x89778bede92c0cb622a8f,40,49),(0x2c1eb6dd007104cee8a94,40,54),(0xac0fda96deba704de2be7,40,56),(0x907aaacaf154047f3b115,40,57),(0xe9dff09e4422da219fb3,41,49),(0xbc1ef7f7f8f3e349a84ff,41,50),(0x488697991fa4f03997c5a,42,48),(0x1d9db90d8a8f5e3416a2,42,51),(0xa746b1c03b168f3e995,42,52),(0x110a4f040a718954d2010,42,57),(0x2b11dd76c132ceb32724df,44,44),(0x64fb27d137b7b0b06897ce,45,54),(0x843bca95e857cb80cb11d,52,52),(0x8b7973de7aa3f87fcbd304,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2328 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2328

namespace W113Vega13.C00.N2329
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2329
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2329.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2fe66,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,89092,0x110101021001,[.raw 2 0x35ddf7d 8 0x138020131020104]⟩,⟨2,0x2cabf,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013802]⟩,⟨2,34082,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,79247,0x2101001010011,[.raw 2 0x377ddf5 10 0x1390201380135013306]⟩,⟨2,81606,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013202]⟩,⟨2,55739,0x1001012110001,[.raw 2 0x1f775fd 8 0x132020704012f02]⟩,⟨2,29760,0x2010110101100,[.raw 2 0x3dd775f 10 0x1380135013306013902]⟩,⟨2,12941,0x100100121100,[.raw 2 0x37df75f 8 0x12b020136020a04]⟩,⟨2,84448,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,21613,0x2110101010001,[.raw 2 0x35dddfd 10 0x1390138013506013302]⟩,⟨2,17090,0x110101012001,[.raw 2 0x35dddfd 6 0x13802013302]⟩,⟨2,43816,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013202]⟩,⟨2,31763,0x1011011020011,[.raw 2 0x1d75ff5 8 0x136020a04012b02]⟩,⟨2,36199,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13202012f020704]⟩,⟨2,3432,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2329.length) := [(9256,0,0),(18129,0,1),(18210,0,2),(17849,0,3),(17932,0,4),(18714,0,5),(18542,0,6),(18435,0,7),(18528,0,8),(18595,0,9),(18105,0,10),(18427,0,11),(17734,0,12),(9196,1,1),(18249,1,2),(18506,1,3),(18597,1,4),(18072,1,5),(18091,1,6),(18188,1,7),(18148,1,8),(18268,1,9),(18352,1,10),(18128,1,11),(18659,1,12),(9093,2,2),(18141,2,3),(18124,2,4),(18536,2,5),(18189,2,6),(18429,2,7),(18519,2,8),(18631,2,9),(18279,2,10),(18201,2,11),(18120,2,12),(9329,3,3),(18773,3,4),(17942,3,5),(18062,3,6),(18010,3,7),(18143,3,8),(18348,3,9),(18430,3,10),(18098,3,11),(18923,3,12),(11669,3,39),(0x5f47f,3,43),(0x10f088,3,52),(9410,4,4),(17791,4,5),(17837,4,6),(18125,4,7),(18200,4,8),(18239,4,9),(18689,4,10),(18123,4,11),(18914,4,12),(9322,5,5),(18709,5,6),(18465,5,7),(18305,5,8),(18104,5,9),(17998,5,10),(18565,5,11),(17741,5,12),(9071,6,6),(18704,6,7),(18695,6,8),(18562,6,9),(18447,6,10),(18313,6,11),(17751,6,12),(9087,7,7),(18258,7,8),(18248,7,9),(17922,7,10),(18428,7,11),(18015,7,12),(0x459cd,7,47),(9076,8,8),(17956,8,9),(18076,8,10),(18511,8,11),(18062,8,12),(8846,9,9),(18170,9,10),(18496,9,11),(18291,9,12),(0xe8b27,9,36),(44298,9,40),(9109,10,10),(18274,10,11),(18693,10,12),(9142,11,11),(17987,11,12),(9616,12,12),(0x8c975,13,51),(0x2eebe,14,36),(51511,14,45),(0xf2d35,18,35),(26513,18,46),(0x4554c,18,49),(5614,22,39),(4942,22,40),(50141,22,43),(41055,22,52),(0x2db7b,22,53),(0x125d57,24,34),(91986,24,35),(81432,24,45),(0x4df13,24,51),(24672,29,39),(5042,29,40),(78243,29,43),(57863,29,50),(0x1c68f,29,52),(53909,29,53),(0x4877a,31,47),(0x46dc1,31,52),(2814,33,52),(58450,34,43),(8741,35,39),(24777,35,40),(0x2214a6,35,52),(0xdeead,35,53),(0x6b922,36,47),(0x41ff34,36,49),(0x2a639e,36,56),(8705,38,48),(19197,39,46),(15161,39,47),(28391,39,49),(6258,39,51),(20841,40,49),(0x1a794,40,56),(0x72ff5,43,44),(0x3cc8d,43,45),(0x13144e,43,47),(0x2a758,43,52),(0x1b7a1,43,56),(0xb51ad,43,57),(0x10231c,44,49),(0x1f1296,44,56),(0x2dd96,46,47),(0x4ce3b,46,50),(0x44360,46,53),(0x6385d,46,56),(0x6d842,47,48),(96741,47,51),(0x5a6eb,47,53),(0x11da57,48,49),(6836,48,52),(0x6ca64,50,54),(0x3a4da,50,57),(0x9d3f8,51,51),(0x40d51,52,52),(87314,52,55),(0x1b4cc,52,56),(0xa2f6e,52,57),(28757,56,56),(0x5be42,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(51929,![2,-2,1,-3,-3,3,2,1,1,0,-2,1,-4]),(42,![23,-15,7,-26,-31,27,20,14,11,3,-15,12,-40]),(25,![14,-1,22,-1,9,-18,33,-17,-29,-40,-20,16,6]),(738,![27,-2,15,30,-23,-13,-30,40,-2,-40,37,7,-7])]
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
theorem conclusion : AffineWireTree.Solves t2329 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2329

namespace W113Vega13.C00.N2332
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2332
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2332.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x159bc8fd4a41256748866,0x1000010101120,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0xb1279b662343fc79c26c0,0x2000010101110,[.raw 2 0x3ff7757 27 0x13a020a390536053505320a2f192c01280c1d0212060e020d2317]⟩,⟨2,0x11b6f5a3ea1725648ad6c,0x110102001110,[.raw 2 0x35dff57 8 0x12f020132020704]⟩,⟨2,0x2ce66dae1dc3839269c46,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x111a99cb85c4f73af8176,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x61a86f8131cb8ad313604,0x2000100111100,[.raw 2 0x3fdf55f 25 0x12c027d3a323919361932192f192e04280127321d0a0e6415]⟩,⟨2,0x25b950ca81a4e2d189d4e,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x89a839f586c5b0b918de,0x1001012110001,[.raw 2 0x1f775fd 8 0x132020704012f02]⟩,⟨2,0x1c80315fd28766f85d480,0x1001010111200,[.raw 2 0x1f7757f 25 0x1310130012f060a3a053905350a32052f052b041f061d0a11]⟩,⟨2,0x238eb363347d9e2041d28,0x110101000211,[.raw 2 0x35ddff5 25 0xa3a053905350a32052f052b041f061d0a1101310130012f06]⟩,⟨2,0x338b1d2fb29b065e5c2c,0x110011000211,[.raw 2 0x35f5ff5 21 0x12e0205390a330532052f0f2c041d021c04181411]⟩,⟨2,0x847affbeb0b865bfb558,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b027d3a323919361932192f192e04280127321d0a0e6415]⟩,⟨2,0x1ebcec40dfbba9753422a,0x1211011000011,[.raw 2 0x1d75ff5 25 0x7d3a323919361932192f192e04280127321d0a0e6415012b02]⟩,⟨2,0xc3a2f5f8354b4f11a768,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013202]⟩,⟨2,0xcbc683522798c2c8b884,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13202012f020704]⟩,⟨2,0x349599f8b83ff7caa192,0x1001001110002,[.raw 2 0x1f7d5ff 6 0x13202013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2332.length) := [(0x4e093879958e5fa25ef04,13,13),(0x1d8d256ccf7b07f58edf8,18,32),(0x1201a4655677cb0fb994,18,33),(0x2a0b1da53df066846f94,18,38),(0x2cf51f72be2126583b184,19,44),(0x208a393ca1646f6ccf4b6,19,57),(0x20ed3a829a8e9289014f4,20,24),(0x356b48d7c62a2e615818,20,38),(0x131e3c3754b4843143b9e,20,43),(0x1879402f8b1a00d8140bc,20,49),(0x1ae12c98a42bf094d83d6,20,53),(0x3a0bbf8fe151bf9695fa,22,40),(0x7c2f0614f776c6394838,22,43),(0x47ee837f779b269509a3a,22,46),(0x3320a27a0e1f8c15f57a0,22,52),(0x2a74d2bda402fb0a377fe,22,54),(0x692b33f1707fef954324,23,28),(0x302c3186ce41233c6ec2,23,53),(0x42319b6979a250bc3eda4,24,24),(0x20930ab4b3159fb3b5ca0,24,28),(0x97a48cfa4506e5d9d834,24,40),(0x3efe01cb903577fd20,24,41),(0x1a05c0bd14623ff3ffa6,24,42),(0xf8219d6bf8b8c13b3f76,24,53),(0x3eae268b849f5a3251708,25,29),(0x386de96eff3e7d969c914,26,44),(0x440d239bad35a6affbd58,26,50),(0x17e97c5425da57faf6c4fc,26,57),(0xd38463ffb4422876dd94,27,29),(0x1386917e11254c2ef4876,27,53),(0x9f65b48ab17a9371af58,28,31),(0x5fe05775d652fbc0ca64,28,38),(0xd861e21e3050a239e17c,28,53),(0x1decaf3993193c172a3e4,29,31),(0x1226d2b2ea2d6d66bf8e8,29,33),(0x185eb09fcac09e29dbbba,29,38),(0xa1dd0b2161893423a998,29,41),(0x14f374731e4bdffa437c,29,42),(0x5e84ced09040b0e0cc882,30,53),(0x1ff188fb65f5a61801270,31,31),(0xc1d5cc02b939ddcb849c,31,40),(0x48ff10b5b9b2796d349c,31,42),(0xf932d6a6085164c32978,32,40),(0x446f81eaed525f6f4fae,32,42),(0x22b07da19bc5f0d3801fc,33,33),(0x5800874991dfa5a7fd7cc,33,44),(0x55631cca9a4c8f6f349ec,33,52),(0x3857cf867b8bb1e363cd6,34,38),(0xdc99c7681f5f2e3a6b5,38,40),(0x690d84cf252cda39cd5c,38,44),(0x2dc8d36c9f8dca7be4125,38,47),(0x3dd2c493cc4e4db68320c,38,58),(0x2c245fd23505ee640194,39,43),(0x1fd5c00ce439c6dd98ad8,39,46),(0x4b421214b885d63edb81,39,49),(0xd6ba06fa85d447fae8fb,39,50),(0x1a891dfa7374f8cf26f9a,39,54),(0x13ac49ffe9a772b8c2266,39,57),(0x18425faf98129da5fa08a,40,48),(0x525b2422db6ab3a38a0c,40,49),(0x15facc3cedd5e30241880,40,50),(0x1e75ede2a27e12dee5594,40,57),(0x3effcf30c6fa8db0b73c,40,58),(0x95b097c6e1826962536e,41,44),(0xa0466729dd8875401679,41,48),(0x3ac971051d29bc52e3ce,41,49),(0x13eaa5f37bd550390e403,41,50),(0x5901fcb46144338a5ce3,41,54),(0x8f4a1f54ecb12f59cc50,41,57),(0xd0035e757ee8e29fb4aa,41,58),(0x56aab0c007a7750bceda,42,43),(0x11307563bcb644988754,42,44),(0x93e538ba1b2d5edbdf45,42,47),(0x7af24b8b28ac7b2e79c3,42,50),(0x96802051240825273be1,42,57)]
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
theorem conclusion : AffineWireTree.Solves t2332 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2332

namespace W113Vega13.C00.N2333
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2333
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2333.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,47557,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,76529,0x1001010200110,[.raw 2 0x1f77fd7 14 0x13802013a0130012f022402230a]⟩,⟨2,0x2256d,0x1002010100110,[.raw 2 0x1ff77d7 10 0x13802013a0130012f06]⟩,⟨2,51641,0x1002010101110,[.raw 2 0x1ff7757 6 0x13302013a02]⟩,⟨2,37539,0x1001010110021,[.raw 2 0x1f775fd 8 0x136022204012f02]⟩,⟨2,7772,0x1001010110201,[.raw 2 0x1f775fd 8 0x131020004012f02]⟩,⟨2,73781,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,257,0x1001210110001,[.raw 2 0x1f775fd 12 0x13a01380130022408012f02]⟩,⟨2,0x230b9,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02013a0133012e06]⟩,⟨2,0x1cf09,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013202]⟩,⟨2,27434,0x110100101120,[.raw 2 0x35df75f 8 0x12f022204013602]⟩,⟨2,56991,0x110101011201,[.raw 2 0x35ddd7d 14 0x13a0130012f012e012c0a013802]⟩,⟨2,72310,0x100100121100,[.raw 2 0x37df75f 8 0x12b020136020a04]⟩,⟨2,55632,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013202]⟩,⟨2,25995,0x112101010001,[.raw 2 0x35dddfd 6 0x13a02013302]⟩,⟨2,49104,0x1011011020011,[.raw 2 0x1d75ff5 8 0x136020a04012b02]⟩,⟨2,2897,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13602012b020a04]⟩,⟨2,11826,0x111011000211,[.raw 2 0x3575ff5 10 0x13a0133012e06012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2333.length) := [(3775,0,0),(7060,0,1),(7838,0,2),(7353,0,3),(7014,0,4),(8179,0,5),(8038,0,6),(7507,0,7),(7473,0,8),(7310,0,9),(7446,0,10),(7488,0,11),(7037,0,12),(4081,1,1),(7188,1,2),(7571,1,3),(7800,1,4),(6923,1,5),(7280,1,6),(7795,1,7),(8075,1,8),(8006,1,9),(7938,1,10),(7364,1,11),(7859,1,12),(3690,2,2),(7543,2,3),(7256,2,4),(7703,2,5),(8242,2,6),(7311,2,7),(7116,2,8),(7857,2,9),(7624,2,10),(7890,2,11),(7377,2,12),(3324,3,3),(7833,3,4),(7584,3,5),(7463,3,6),(0x74d098,3,7),(8097,3,8),(7220,3,9),(7535,3,10),(7203,3,11),(7728,3,12),(0x1d299d,3,43),(0x2a7ca7,3,48),(0x2835ea,3,52),(0x3376b,3,57),(3848,4,4),(7137,4,5),(7120,4,6),(8191,4,7),(8314,4,8),(8323,4,9),(7662,4,10),(7252,4,11),(7423,4,12),(4141,5,5),(8317,5,6),(7234,5,7),(6615,5,8),(7114,5,9),(7405,5,10),(7775,5,11),(7400,5,12),(3700,6,6),(7637,6,7),(7138,6,8),(6471,6,9),(7170,6,10),(7288,6,11),(7165,6,12),(3458,7,7),(7424,7,8),(7341,7,9),(7721,7,10),(7775,7,11),(8318,7,12),(0xa6397,7,48),(3778,8,8),(8248,8,9),(7668,8,10),(7930,8,11),(8146,8,12),(3481,9,9),(7345,9,10),(7455,9,11),(7935,9,12),(3785,10,10),(7304,10,11),(7729,10,12),(0x1029be,10,36),(30244,10,39),(8354,10,40),(3664,11,11),(7079,11,12),(0xb48eb,11,47),(0x186ad5,11,57),(3794,12,12),(51487,13,44),(0x8ec47,15,47),(79405,16,47),(26209,18,57),(10500,22,40),(0x1e603,22,52),(87334,24,52),(55099,26,47),(35120,29,40),(88597,29,43),(88014,29,44),(0x4ef2f,29,52),(0x71116,30,47),(71808,31,52),(0x2e9de,31,53),(0x12c73d,32,36),(8251,32,39),(13113,32,40),(0x2441d,33,52),(0x2bbb2c,34,49),(0x72343,34,54),(0x6a6a0,34,57),(0x6c6e8,35,53),(0x1788ce,35,57),(0x196b74,36,49),(0x5393f,36,53),(0x2f8282,36,57),(37833,38,48),(21374,39,57),(20253,40,44),(36406,40,48),(36887,40,50),(11998,40,58),(0x1443e2,43,44),(0xf2818,43,50),(99463,43,57),(0x52bd1,44,45),(56569,45,45),(61831,45,49),(0x1ca41,45,50),(0x93b75,45,54),(0x92551,46,53),(0x37a7c,46,56),(0xc330b,47,51),(0x8cf05,47,56),(50355,47,57),(0x169097,48,53),(0xd08e6,49,51),(0x7f168,49,52),(0x35e5c,49,56),(0x48b81,51,53),(0x92ea7,51,57),(0xeaaec,52,54),(0x3b194,52,57),(35647,52,58),(0x2c0b8,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(167,![25,-30,18,-6,-31,40,32,-11,-34,-26,-10,6,-22]),(737,![13,7,2,-12,32,-10,-1,-40,-15,-28,-3,16,27]),(231,![13,-37,11,-7,13,-14,-21,-20,25,28,-27,40,-35]),(4960,![2,1,1,4,0,0,-3,2,-2,-1,-1,1,0]),(1185,![16,9,13,40,2,-2,-30,16,-16,-15,-9,8,-3]),(150,![7,-4,-25,33,0,-13,31,-6,-32,40,12,25,12])]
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
theorem conclusion : AffineWireTree.Solves t2333 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2333

namespace W113Vega13.C00.N2335
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2335
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2335.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x40b4990cd0848920074ec,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x8c6971d8f6b102d81f54,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x2d7f71007d7f77b84f0ec,0x1001010110200,[.raw 2 0x1f775ff 8 0x13102012f020004]⟩,⟨2,0x6662370b5352cdcfd6710,0x1000010101120,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x15692cf70caef348afe6c,0x1000010201110,[.raw 2 0x1ff7f57 26 0x13a02233523324b31232e232b032a032910211c1d581c01ff15]⟩,⟨2,0x1a2fc83ab244bdde5ed64,0x110102001110,[.raw 2 0x35dff57 8 0x12f020132020704]⟩,⟨2,0x1c28d499779f14167e74,0x110101001120,[.raw 2 0x35ddf5f 19 0x12f02053a053405300a22041d041902180f0f]⟩,⟨2,0x165f289bcbe0159100528,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x2607b5b56d0f424d38f0,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x1b003966338c0b4bb45d4,0x1001012110001,[.raw 2 0x1f775fd 8 0x132020704012f02]⟩,⟨2,0x20617d1c7ab72921ccfa0,0x100100121100,[.raw 2 0x37df75f 8 0x12b020136020a04]⟩,⟨2,0x1d21bae31ab92c4917680,0x111101010021,[.raw 2 0x355ddfd 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x133c53790cc92aca6d5d8,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x68e769a133a455e73258,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x42ed7622510d37f80a44,0x111101210001,[.raw 2 0x355ddfd 26 0x233523324b31232e232b032a032910211c1d581c01ff15013a02]⟩,⟨2,0x43399fb2ef4629997dfd8,0x1110010000121,[.raw 2 0x15f7fdd 8 0x134020139020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2335.length) := [(0x4ed66c42d307b2baee888,3,18),(0x20fb6aa1f1063302a6e50,3,39),(0x3e7d9d7a292e45264e2a,10,40),(0x132a66efaa6e360ce5c024,13,44),(0x839c3376c926bdf8bc49c,13,50),(0x1dbcaea0325651b180c,13,54),(0x7b9e801458d674da24540,14,48),(0x53148bdd873fd8cbb324,16,49),(0x62f372b010c6171795b4,16,50),(0x911c29da3c6912ded8e8,17,43),(0x22aa18abe41e5cae4db68,18,47),(0x69a881b20a66a73c6530c,18,49),(0x1fd008b2595d04f1bcf8c,18,50),(0xf6ab1f45fa4e858c10100,20,49),(0x9f9259f04a164788032d0,21,58),(0x183866ddf2789523a4200,22,31),(0x94198024cc687a002a3a,22,40),(0x45a2641cf1bac31bc04b0,22,43),(0x4b722683a72993bc291c,22,52),(0x3c90a17f4df431edd2bc8,22,53),(0x7b903d22923b47d51ced4,22,58),(0x215369d3ef227ad6bd7a8,24,24),(0xcd0794053b8f393b35b8,24,34),(0x28a2d9a86b8fa96cf2e78,24,44),(0x1e75082314f6fccbdd044,25,58),(0xaa14f600e5ce43a021db0,26,58),(0x2ceebf4e39a427daa9340,27,29),(0x12e6d5f9fa7074eb90b0,27,40),(0x957a91249bf589994b9e0,27,53),(0x46076574e863f1c78f610,29,29),(0xa66aa852eea9a0ddb328,29,38),(0x74c2e489ed46d5a4f6a0,29,43),(0x1f43902b83ec4478d5e08,29,46),(0x571acd7ba10221dfe56a0,29,49),(0x4b52dfb8e3a0f4b493abc,29,52),(0x1fe699f883f1d6a4ec570,29,53),(0xb8054086288d49b8234c4,29,54),(0x24c8945ee7d824fedb268,30,50),(0x127342a4032405c190c40,30,53),(0xd19c1841a7b5e5f4371a,31,40),(0xd7731a7a1223f068b22f0,31,47),(0x1ee12f3b81359fbb5cbf8,32,43),(0x9c83f74c6a400ede283d8,32,44),(0x249aeb56b23803f58d498,32,52),(0x2e9145a446af6cf61c630,33,52),(0x257da1db21c598502c4f8,33,58),(0xf59269c18f6b8e8c4514,34,38),(0x5e75a8d734a8c87fc7f,38,40),(0x6aadf238526864e16718,38,43),(0x3c1d892f6607443d200c,38,48),(0x96bddcf548f9c4fed5e8,38,50),(0x69d51023f18fcb438c48,38,56),(0x28b076dd7911c66a139a,38,58),(0x14c91af8d8e90d134f38e,39,46),(0x1afe9ec139c813727f2c8,39,47),(0xd454668f12e4c5ae83b0,39,49),(0xa739b58f9ddc158da472,39,50),(0x2dfaaaf85d96c2094827,40,46),(0x18108e3c87b4acea33489,40,48),(0x90650a82a8aff8dfe791,40,49),(0x56288aae732b3b293f56,40,50),(0x12c47694f0b23be467af2,40,53),(0x2b6c70c068edaaa0661b,40,54),(0x103d49cd92a24dd953005,40,57),(0x5edc4cf70082b91abbbe,41,50),(0x8cf5b40140ad5508e3d4,41,54),(0xda150f999c0e89f5e250,42,46),(0x46dbcb34c154f230e05a,42,48),(0x1b3d56b5eb91d83170029c,43,44),(0x357a2e2453effd158a0d6,43,50),(0x5347fd9647a9745bac36,44,44),(0x738dd55ffb938db10af0,44,45),(0x9b55726290e5ae15d4030,44,57),(0x36ea39806c86cdebfbda6,45,54),(0x12835ada508598559d7bee,53,57),(0xe05fe8f6a0822c53d972,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2335 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2335

namespace W113Vega13.C00.N2336
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2336
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2336.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,34488,0x1001012110001,[.raw 2 0x1f775fd 8 0x132020704012f02]⟩,⟨2,10729,0x1001210110001,[.raw 2 0x1f775fd 12 0x13a01380130022408012f02]⟩,⟨2,0x36d22,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02013a0133012e06]⟩,⟨2,0x43203,0x1001010100120,[.raw 2 0x1f777df 14 0x13802013a013901340130012f0a]⟩,⟨2,26600,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,61002,0x110101001210,[.raw 2 0x35ddf77 8 0x12f020131020004]⟩,⟨2,72131,0x100100121100,[.raw 2 0x37df75f 8 0x12b020136020a04]⟩,⟨2,28080,0x112101011001,[.raw 2 0x35ddd7d 10 0x13a0130012f06013802]⟩,⟨2,48051,0x110101010021,[.raw 2 0x35dddfd 10 0x13a0139013406013302]⟩,⟨2,3536,0x112101010001,[.raw 2 0x35dddfd 6 0x13a02013302]⟩,⟨2,52289,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13202012f0222020706]⟩,⟨2,34413,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013202]⟩,⟨2,12241,0x1011011020011,[.raw 2 0x1d75ff5 8 0x136020a04012b02]⟩,⟨2,0x1c8d4,0x1110010000121,[.raw 2 0x15f7fdd 10 0x13402013a0139013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2336.length) := [(3407,0,0),(6755,0,1),(6686,0,2),(6645,0,3),(6671,0,4),(6660,0,5),(6564,0,6),(6738,0,7),(6599,0,8),(6733,0,9),(6690,0,10),(6587,0,11),(6635,0,12),(3219,1,1),(6411,1,2),(6794,1,3),(6744,1,4),(6847,1,5),(6489,1,6),(6853,1,7),(6846,1,8),(6978,1,9),(6737,1,10),(6588,1,11),(6566,1,12),(3303,2,2),(6780,2,3),(6863,2,4),(6793,2,5),(6809,2,6),(6456,2,7),(6511,2,8),(6575,2,9),(6526,2,10),(6679,2,11),(6993,2,12),(3302,3,3),(6691,3,4),(6585,3,5),(6724,3,6),(6546,3,7),(6609,3,8),(6529,3,9),(6619,3,10),(6712,3,11),(6669,3,12),(0x77ab9,3,24),(0x10d14d,3,43),(0xe118c,3,48),(0x2aeae9,3,52),(0x369397,3,57),(3360,4,4),(6618,4,5),(6978,4,6),(6349,4,7),(6284,4,8),(6292,4,9),(6531,4,10),(6720,4,11),(7144,4,12),(3283,5,5),(6623,5,6),(6671,5,7),(6710,5,8),(6642,5,9),(6676,5,10),(6659,5,11),(6526,5,12),(3736,6,6),(5993,6,7),(5966,6,8),(5846,6,9),(6298,6,10),(6899,6,11),(7684,6,12),(3669,7,7),(7413,7,8),(7425,7,9),(7060,7,10),(6543,7,11),(5673,7,12),(3771,8,8),(7498,8,9),(7128,8,10),(6572,8,11),(5534,8,12),(3730,9,9),(7072,9,10),(6480,9,11),(5472,9,12),(58992,9,39),(0x1f2a8,9,40),(3452,10,10),(6603,10,11),(6051,10,12),(0x87181,10,36),(0x1b012,10,52),(0xd737b,10,56),(3383,11,11),(6892,11,12),(0x8f582,11,47),(4053,12,12),(0x5cbd3,13,44),(0x1d4d6,14,57),(0x66f05,15,47),(33450,16,47),(10577,18,47),(0x26cd0,18,49),(997,22,39),(22614,22,40),(0x1c9db,22,56),(47803,24,34),(898,24,40),(0x412de,24,48),(0x53ef1,24,57),(3526,27,40),(1383,28,40),(0x56f6c,29,43),(0x3090b,29,54),(0x25274,31,53),(0x19e651,34,49),(0x1b7f1,34,54),(0xb6c1d,35,44),(0x341005,35,56),(0xc6be2,36,46),(0x3477c7,36,49),(25670,38,48),(47418,39,46),(15989,39,58),(11086,40,46),(44454,40,48),(56881,40,49),(14467,40,50),(44125,40,57),(72049,40,58),(0x142b81,43,44),(3235,43,50),(0x5f9b2,43,53),(18029,43,58),(0x39976,44,46),(60901,44,48),(0x9f856,44,49),(0x2f614,44,52),(91178,45,50),(0x2cf8e,45,54),(0x786cb,46,52),(0x39758,46,53),(0x3db85,46,56),(0x5f60b,47,55),(0x213388,48,52),(0x19708,48,53),(0x829d7,49,56),(0x590e5,50,52),(0x8377d,50,57),(0x33e7d,51,53),(9043,52,53),(0x6d328,52,54),(0x13992c,52,58),(0x5d75e,53,53),(0xb0051,53,57),(0xa003d,54,57),(0xc7c0c,56,56),(0x24aa0,56,58),(0xfa20e,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(5534,![0,1,-1,0,-1,0,-3,3,3,3,2,-1,-4]),(407,![1,6,-7,-2,-13,2,-28,27,30,31,16,-6,-40]),(40180,![0,4,-2,1,4,-4,-2,0,1,-1,1,-2,2]),(4284,![3,-2,0,2,-2,0,0,4,1,-4,2,-1,1])]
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
theorem conclusion : AffineWireTree.Solves t2336 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2336

namespace W113Vega13.C00.N2337
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2337
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2337.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x122dff1670213c60,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xfaae8a48dc37754,0x1001010201110,[.raw 2 0x1f77f57 25 0x133020a370535053405300a2e052b1e240a23041d061c1415]⟩,⟨2,0x304baaa27ac687c,0x1001010110021,[.raw 2 0x1f775fd 8 0x136022204012f02]⟩,⟨2,0x3b0d710a17bbde8,0x1001012110001,[.raw 2 0x1f775fd 29 0xa3705360535193214310a301e2e052b0128021b0a190a175519012f02]⟩,⟨2,0x25a814fc9d8c5d4,0x1001010110200,[.raw 2 0x1f775ff 8 0x13102012f020004]⟩,⟨2,0x1824d241cf1ab0,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x2daed7520e6775e,0x2110101000110,[.raw 2 0x35ddfd7 23 0xa370a340a2f0a24011d011b0118011401120a13013002]⟩,⟨2,0x2d6d64fbde73c1a,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13202012f020704]⟩,⟨2,0x23fc7d5d0b38cfc,0x100100121100,[.raw 2 0x37df75f 8 0x12b020136020a04]⟩,⟨2,0x14b9c6e0358950e,0x100100111200,[.raw 2 0x37df57f 17 0x12b020a370534041f021d02180216050d]⟩,⟨2,0xfcf052976c8e7c,0x2110010000111,[.raw 2 0x35f7fd5 23 0x134020f370a300f2f0a24021d02180217021402121413]⟩,⟨2,0xf57e6b9498a2f4,0x2110010001111,[.raw 2 0x35f7f55 23 0x1340130012f060a370a24011d011b0118011401120a0f]⟩,⟨2,0xa59765b3c1a138,0x1001102110000,[.raw 2 0x1f5f5ff 23 0xa370a24011d011b0118011401120a0f0130012f012e06]⟩,⟨2,0x44eef56e0a15cb4,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013202]⟩,⟨2,0x2dc2cf2d2061fb6,0x110101210001,[.raw 2 0x35dddfd 25 0xa370535053405300a2e052b1e240a23041d061c1415013302]⟩,⟨2,0x22539c41c828b24,0x101001210011,[.raw 2 0x377ddf5 25 0xf37053405330530052b0a22061f041d051101350130012f06]⟩,⟨2,0xad38a6dda38c60,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x1350130012f060f37053405330530052b0a22061f041d0511]⟩,⟨2,0x49053403a104fbe,0x1110010000211,[.raw 2 0x15f7ff5 17 0x134020a37052b041f021d02180216050d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2337.length) := [(0x196470a3d7c706a0,7,20),(0x188eefd2011955b8,7,22),(0x2979a5a8de4a4e2e,7,51),(0x2c00c57417a180b0,10,53),(0x165451016374afc,13,29),(0x24ddedca050edbf6,13,44),(0x2f2395ccb9045c18,13,48),(0x54c890927d4be02,13,51),(0x56aee73d89b2364,13,52),(0xa68110c1e44638c,13,55),(0xdd7bf9da93771d4,14,36),(0x1f300c5d87cae53c,15,47),(0x57b92beca06db9a,15,55),(0x7e22e9f7f43b58,16,22),(0x94cc79896f6587c,16,29),(0x8fc908c591bd52a,16,43),(0x15440ed277a45c,18,29),(0x505330dc03449b8,18,43),(0x20a82d201525ce7c,18,46),(0x948eeae7b6349d4,18,52),(0x3c885bf0d83e4d0,19,29),(0x147832f7aa826264,19,55),(0xbde11aa6abf3820,20,55),(0x17c571b06758fd48,22,36),(0x96d565ebf9514e,22,40),(0xd7539b2690daa16,22,43),(0xdbf4e7120778902,22,53),(0x58b90b41b14aa96,23,55),(0x53fbd0230466ef0,24,29),(0x6d9350cdff65bac,24,30),(0x11dcc29cf2f54e8,24,31),(0x383d4a0c61fd5c78,24,34),(0x4afad652c124892c,24,36),(0x3b51a9374f7b8c4,24,48),(0x1e7d0497bf41e424,24,55),(0x2f1a4a96843c1e8,26,29),(0x1d0b04bab58357ec,26,52),(0x9034af41db84e5e,26,55),(0x8e79fd3081a21f4,27,36),(0x907d48986e04b4,27,40),(0x175a72cab9e3746,28,40),(0xcc8360f7ff1ed6c,29,29),(0x13d2c1f53cc2fac,29,39),(0x187a6e5257e59ebc,29,43),(0x27b23f557f9c8068,29,51),(0x128cbaea3bb33790,29,52),(0x3c6fb4178e0759e4,33,36),(0x5c2fc243a7b6a88,33,55),(0x8577e5cf521ec210,34,49),(0x62927997998055ee,35,52),(0x1887699de13f484a,36,46),(0xb363b3abdb6662e4,36,49),(0x1adc0222ccad7e9,38,55),(0x377c2da02bedfda,39,46),(0x2580c0a329f8619,40,43),(0x17f7228b9d34943,40,46),(0x29523ce525813b6,40,48),(0x8ee375c62a4edd,40,53),(0x11fabeba5cd8c36,41,48),(0x6bc409793ed5a3,41,55),(0x80d852292c459f0b,43,44),(0x765c099491420b6,43,47),(0x136814556f8333d6,44,46),(0x7c9822dfcc54b602,44,47),(0x108c31d1b268317da,44,48),(0x499f95fdc15d0cad,44,55),(0x13d3cb18c57d83e6,45,55),(0x35b2526aa85afd91,47,52),(0x669f302fe8c7f1c,47,53),(0x126f69886c258449,48,54),(0x82d73a586b1b4902,51,51),(0x85d0cb893c0a01d,51,52),(0x8da0022ad05ca69,51,54),(0x23bde8aa2f3c527d,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2337 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2337

namespace W113Vega13.C00.N2338
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2338
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2338.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x5f17b,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x27640,0x110102001110,[.raw 2 0x35dff57 8 0x12f020132020704]⟩,⟨2,0x1cda3,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,87683,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013202]⟩,⟨2,0x2d556,0x1001010201110,[.raw 2 0x1f77f57 31 0x13302233605350a3419320f30192e052b01283c240a220c20121d0c19411b]⟩,⟨2,12963,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,40715,0x110101210001,[.raw 2 0x35dddfd 31 0x233605350a3419320f30192e052b01283c240a220c20121d0c19411b013302]⟩,⟨2,3931,0x110110201100,[.raw 2 0x35d7f5f 10 0x136020704012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2338.length) := [(12674,0,0),(25355,0,1),(25317,0,2),(25413,0,3),(25127,0,4),(25320,0,5),(25237,0,6),(25255,0,7),(24856,0,8),(25202,0,9),(25278,0,10),(25722,0,11),(25384,0,12),(7974,0,54),(12860,1,1),(25730,1,2),(25468,1,3),(25064,1,4),(25095,1,5),(25020,1,6),(25336,1,7),(24927,1,8),(25197,1,9),(25329,1,10),(25303,1,11),(25191,1,12),(12873,2,2),(25355,2,3),(25199,2,4),(25078,2,5),(25008,2,6),(25186,2,7),(25053,2,8),(25090,2,9),(25209,2,10),(25179,2,11),(25106,2,12),(12600,3,3),(25303,3,4),(25213,3,5),(25204,3,6),(25019,3,7),(24917,3,8),(25168,3,9),(25147,3,10),(25527,3,11),(25235,3,12),(0xa2e424,3,36),(0x2dbb5,3,38),(12242,3,40),(0x1657b2,3,43),(0x1322fc,3,44),(0x33ece,3,48),(0x4804ab,3,52),(12584,4,4),(25348,4,5),(25380,4,6),(25459,4,7),(25527,4,8),(25281,4,9),(25381,4,10),(25199,4,11),(25320,4,12),(12638,5,5),(25325,5,6),(25366,5,7),(25609,5,8),(25326,5,9),(25352,5,10),(24994,5,11),(25226,5,12),(12710,6,6),(25340,6,7),(25557,6,8),(25391,6,9),(25351,6,10),(25179,6,11),(25303,6,12),(12443,7,7),(24834,7,8),(25265,7,9),(25019,7,10),(25767,7,11),(25395,7,12),(0xc4c23,7,50),(12481,8,8),(25363,8,9),(24888,8,10),(25884,8,11),(25612,8,12),(12692,9,9),(25332,9,10),(25358,9,11),(25326,9,12),(12551,10,10),(25662,10,11),(25388,10,12),(72212,10,18),(0xefca2,10,36),(25234,10,40),(61831,10,52),(12249,11,11),(24972,11,12),(12600,12,12),(0xb2861,12,13),(0x15151e,12,46),(0x194557,12,54),(0xcf01d,13,44),(0x633d3,13,45),(56863,13,47),(0x770ae,13,51),(0x25e4d,13,52),(28407,14,29),(75623,14,51),(19140,14,54),(0x600aa,15,54),(0x6e8f8,17,54),(0x3c531,21,54),(0x25cb2,22,54),(51627,24,48),(0xa994f,24,54),(1312,26,54),(61844,27,29),(0x4c629,29,36),(0x29234,29,37),(10880,29,38),(1389,29,39),(28303,29,40),(0x63484,29,43),(0x9c56c,29,46),(66336,29,49),(0x4adb4,29,52),(59928,29,53),(0x292f8,31,53),(0x31d81,31,54),(0xa20b2,32,36),(31064,32,44),(0x78bbd,33,36),(0x3b685,33,54),(0x9b3cc,35,52),(0x1ee921,36,46),(0x70f372,36,49),(419,38,40),(80719,38,48),(0x225e0,39,46),(15243,39,47),(1589,39,49),(5790,39,50),(1382,40,40),(53150,40,46),(20772,40,50),(0x84b34,43,44),(53829,43,45),(53223,43,48),(0x2ef1e,43,53),(0xcb9cc,44,45),(22888,45,45),(0xaa9a7,45,47),(0xffc7b,45,49),(0x159b7c,46,52),(0xb7cd2,47,47),(67200,48,48),(0x29283,48,52),(0x1d8ca,48,53),(0xc7681,49,51),(0x124274,49,52),(0x1aa2e,50,53),(0x21cef,51,51),(0x62c13,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(98799,![2,-1,0,-2,-4,2,2,0,0,1,-1,0,-1]),(239,![15,-1,-1,13,-6,-12,-6,25,34,1,19,-40,-14]),(0x30e74,![4,-2,0,1,2,-1,1,-1,0,-4,-1,0,0]),(51728,![3,4,2,2,-2,-2,-2,0,-3,-1,1,1,-1]),(1192,![27,40,23,16,-19,-19,-18,1,-30,-8,10,10,-13])]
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
theorem conclusion : AffineWireTree.Solves t2338 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2338

namespace W113Vega13.C00.N2347
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2347
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2347.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1dc109678a1fb17a3f29f0,0x100100111200,[.raw 2 0x37df57f 31 0x12b02193c0a3b1e350f340f320531052f192e0a2d0221081d060e040d281b]⟩,⟨2,0xf9b32e8b56297b84c1080,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c0205370534053305300f2e052b041d021b040e1413]⟩,⟨2,0x2b1a45ba1a1aec58905ab4,0x1000210101100,[.raw 2 0x1ff775f 22 0x13c02012a01290128012701261421461d141a01af11]⟩,⟨2,0x3571fb778423b0eee8222,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x20b111e04b9492c9a576ea,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13c02012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0xef23556d7fb6790726ec,0x1001010110201,[.raw 2 0x1f775fd 10 0x1390131012e06012f02]⟩,⟨2,0xfa6ea6b4e6f4bb15e78ea,0x1001010110200,[.raw 2 0x1f775ff 10 0x131020139012f012e06]⟩,⟨2,0x130f6ecf285401dbe6d648,0x1001012110001,[.raw 2 0x1f775fd 27 0xa3c05341e32193105301e2e0128021d0a190817020d5017012f02]⟩,⟨2,0x2a77c366aaaebbfcbf9d0,0x110101001210,[.raw 2 0x35ddf77 10 0x12f0201390131012e06]⟩,⟨2,0x11d42d823b4c43a94ebee6,0x110102001110,[.raw 2 0x35dff57 27 0x12f020a3c05341e32193105301e2e0128021d0a190817020d5017]⟩,⟨2,0x738c972769362334f981e,0x1011010201100,[.raw 2 0x1d77f5f 25 0x137020f3c05360532052f052e052b0a230a22081d02190a15]⟩,⟨2,0x4dcd72cff1df3e54a0b50,0x110101200110,[.raw 2 0x35ddfd7 31 0x143b05340a32282f142e142d142b012a0a2414231e22041e081d3c1b013002]⟩,⟨2,0xa441a478f672a9aaf0720,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0xca74074d137b43349fe48,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13402012e0222020c06]⟩,⟨2,0x11454070ddef63f065a18,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013402]⟩,⟨2,0x7e08a50a511fc5d927e2e,0x111001010211,[.raw 2 0x357ddf5 29 0xa370f3505340a320531142e0a2d192b04210a1d040e020d1e19013c02]⟩,⟨2,0x23e1215a8148b86ff0748,0x100101210011,[.raw 2 0x37dddf5 25 0xf3c05360532052f052e052b0a230a22081d02190a15013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2347.length) := [(0x8241db9a5eebb1f011926,3,40),(0x2317f8ab0290f2cc795eec,13,35),(0x28ae59b3fde7ddee824c2c,13,43),(0x37e50d2aac3b75fe676802,13,50),(0x1b97863c941cd1960340ba,13,56),(0xbf29a9a78e574fe5017e8,14,14),(0xf6033e3f93ac925d411a2,14,53),(0xb0c52f45d4e336cc3be56,14,54),(0x5533e258f7c12a83f3a7c,15,44),(0x26a42ebb3c86f937d1cf74,15,48),(0x248ad9aea6d0e10ab10338,16,53),(0x150e3bf503ed604fd27784,19,43),(0x88dc0d703d89d2384cd934,20,35),(0xc9ca495c01e3586131614,22,26),(0x1a8f4699bfacf2211fec4c,22,33),(0x52aad7afc59bfa06ea9b6,22,46),(0xa44b930be34a7fed245c,23,50),(0x9759232a7c1d3f96545da0,24,34),(0x4e06ecc4efddfce7003f58,24,35),(0x117ee1362f1f7ff81941aa,24,43),(0x1418f3383f7ca0c66dcbb4,24,50),(0x19bd2e8787862878248da4,25,50),(0x296a30a8f9efde1730cdd8,26,34),(0x1dc11a7ded8839f3d2504a,26,43),(0x3a88e991499945c268ae88,26,50),(0x2a6a2e931294b64fc51194,28,29),(0x1d3e66ef38b7f8bd0e2f24,29,29),(0x118d82aa4554a54f7f1270,29,32),(0x36b50588c0f9230882620,29,42),(0x149be8152570acf3abd450,29,50),(0x1074f46cbac82aa9451eb4,29,52),(0x357328804d106196c98654,32,44),(0x31e3c6659cd89b618dbd9c,32,47),(0x1843d8e1854f1ff93b44b8,32,57),(0x20e4db063ed4d4f12a394,33,33),(0x4e89de8eafd88f8c1b9204,33,35),(0x6d9c78f36ab5ea949d37e2,33,43),(0x2e1691bd481d90ea71fb64,33,47),(0x2408e8d84f508ab602960c,33,56),(0x254d166e535855c371ece,33,57),(0x73876bc150d65e76ef712,35,38),(0x1ae5190f42bf2f09e9f624,35,41),(0x1161a0dfe04f875272746,38,43),(0xefeb98086cd27ec6f953,38,45),(0x3b211db260fcb7b1a4db,38,48),(0x2625fdce285a57b99dc4d,38,60),(0xa966bc7fc6cae560552,39,45),(0x369c8f1c41fa51e8478de,39,46),(0x3da024c7d44d28a3fa083,39,49),(0x53f28ba59fffe0c699b3,39,51),(0x13e5b5f6e9a35ccbeb2fa,39,55),(0x1fb6c7aa6cd004c7ab7a,40,43),(0x464cfb851b5ddfc02c12d,40,44),(0x7d4703368a30445c8eb8f,40,46),(0x42296306a09984deb8454,40,48),(0x735889ab7ee3f77dfd51,40,53),(0x49235c87e369ec1807b0f,40,55),(0x7dc6bfb0c2d1ebf8074d4,40,60),(0x49eeeeae4e4bb5335fb73,41,43),(0x4a273b1f3d66932ca2aab,41,50),(0xe4067f6f289adbdaa396,41,52),(0xc8d834b3bed44dcc55ee,41,55),(0x1926dc7757ea015d813d4,41,60),(0x7a226f4a1f42982c3eb7c,42,46),(0x15f6638bee41d5ecb152c,42,51),(0x5cd8e9e7d2563b869bed6,42,52),(0x481645d21e41a72fe1869,42,53),(0x601ca21c657efdb5c3fcb,42,60),(0x90bf87a5284b0c8d283702,49,56),(0x69b50ec9f413b328c013b0,52,52),(0x81e179205540169cdcb0,52,59),(0x1b747969fe7e2914b91d1f,54,54),(0x2635a8d6f6e381bc8f8092,54,56),(0x2455cef732ae161e40f74,59,60)]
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
theorem conclusion : AffineWireTree.Solves t2347 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2347

namespace W113Vega13.C00.N2348
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2348
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2348.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x5c43b0aa687f1a45d6512,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013c02]⟩,⟨2,0x3cf5548585af7077042956,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c020a3c05370534053305300f2e052b061b040e1e13]⟩,⟨2,0xca9d2e4ddefa3d1cdc880,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013c020704]⟩,⟨2,0xf1585c77868a16bf8a7b4,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x465387fccb6335892227d4,0x1020110101100,[.raw 2 0x1fd775f 8 0x137022404013c02]⟩,⟨2,0x13d954dcec9832113d42a4,0x1001010121001,[.raw 2 0x1f7777d 12 0x13002013c0131012f022408]⟩,⟨2,0x932f140c1a8847900e6e8,0x1001010121100,[.raw 2 0x1f7775f 19 0x1370136013501340231012b030d013c022404]⟩,⟨2,0x14d7025dc138b8e0d284b2,0x1001012110001,[.raw 2 0x1f775fd 8 0x132020704012f02]⟩,⟨2,0x2554991bfd2ef7431448ee,0x1001010101120,[.raw 2 0x1f7775f 8 0x13302013c022404]⟩,⟨2,0xcf60bc99acaba21a9690c,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013202]⟩,⟨2,0x1bd8d5103059e9eef8d74a,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13202012f0222020706]⟩,⟨2,0xda5f523b6282dfa22a994,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x2e7049573e882f634df6ba,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0xa527922b0a7563b4553c6,0x1001100111200,[.raw 2 0x1f5f57f 25 0x539053705330532052f0a2c052b041d0418020e1415012e02]⟩,⟨2,0x1ae27483ddb469210b9a92,0x110101010021,[.raw 2 0x35dddfd 8 0x13c022404013302]⟩,⟨2,0x981f224b6e61a073b391c,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013402]⟩,⟨2,0xcdf00fe0062457ff443f8,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020c04]⟩,⟨2,0x118d29f56c990b0fdcd91c,0x121001010011,[.raw 2 0x377ddf5 8 0x13c020137022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2348.length) := [(0x1048508fd242627a0c1460,13,14),(0x394cb4c82729a0f374766e,13,50),(0x2bd87bbc460febe7722c9c,13,54),(0x1158d8c9469a81e29657c4,14,14),(0x26c6b23814eeceb3cdfade,14,46),(0x3c69fcbb4e1db760977732,14,50),(0x60d3ac3fac3260e3422424,15,44),(0x988136cee77ecaf018934,16,35),(0x141120f63a29bebd08c96c,16,43),(0x5b82a2c1cf0f1922140d28,16,51),(0x46f680f6edf2e696c98f16,16,55),(0x15cfdce7e3b5a216c73ea8,18,44),(0xdfbd46094b5592a85c8e6,18,46),(0x15174472bb861e5d4443aa,18,49),(0x45c46690f9feab13de392,20,43),(0x62dbccab1f6ead5ca6c4b4,22,48),(0x3871b543b33289d628b57a,22,54),(0x3b5291efdf0a2465994eb8,22,59),(0x1e17693045758e150f31f6,23,59),(0x1d4c15d2c764ef3d4c9d70,24,34),(0x219dd079358ed4f398de1c4,24,35),(0x8673e68974b54b4424ee,24,46),(0x35575a62c1e7f5be2f9296,25,50),(0x1285452d443ba8aa6d88a0,25,55),(0x2a6ebed5f80a1356fefabc,25,57),(0x59db12cc6dcdef3d68d6bc,26,43),(0x1427dc4825c00b8ac26fd8,26,48),(0x9322cdcb2495cf4db1938,26,56),(0xcf64ba1807b27800a09ae,27,46),(0x4308f6a61a61871a1a91e4,27,59),(0x31d184b0638ad34f40033c,28,36),(0x1109db7060735888a03e4c,28,59),(0x503e309cc4cdb5dd68e9c8,29,29),(0x3070e2dd0bc01b6a0edb4a,29,43),(0xd8438c3887cc02612f9e8,31,31),(0x10e89655c8b895cac61c6a,31,52),(0xd1577ada12911b0caac398,32,36),(0x26e6e39e3360dfb4d100b2,32,44),(0x1c6d14cfa183efaebf08c0,32,47),(0x262c84150e7e3c9c6cfed4,32,53),(0x542ef52ee9afb13f027052,32,56),(0xef165fa10f81f0e93a2ce,32,57),(0x2e1466a231b538f16058d6,33,43),(0x3a3a2262087ab335e91902,33,44),(0x1722255366a0b4881aee26,34,39),(0x21563ca476fa5751f610ae,35,39),(0x2e62e1af77c70273c8f38,36,38),(0x34905ae70b1968a48acdc,38,47),(0xa63a4468c2ebd73aad83c,39,46),(0x2002ae25cca65f81ea711,39,51),(0x6a1f0ac7a35f403be1a72,39,52),(0x2db1145b7a87e9d776c0b,39,59),(0x5bd8218d540936ce47034,40,43),(0x3d68245945033bf1abcba,40,46),(0x1123533b245ca7623638b4,40,48),(0x201d61139267bfef4ee2b,40,52),(0x24574b09f55783300ecd7,40,60),(0xb3b36fdafa35d63f6c683,41,43),(0x4f11948d9e6633ca5d13f,41,48),(0x3893b506f28a20e2c9006,41,55),(0x21c72ed2da6b0573c9dab,42,48),(0x5476bf2a5d1ad5a17ccfc,42,49),(0x15981bbc730fda6e20059,42,51),(0xedf3a017c28709fdb4e0,42,52),(0x21bb87069031160997cd04,43,57),(0x6bcffc249452c95fc78d16,44,44),(0x4ea2ee6e639f6807b80d1a,44,50),(0xb405cdbbc3729114945a88,44,54),(0x28d59fd626d691908501e5,46,53),(0xec9df502de2b9213df7aaa,49,57),(0x11b6985b6d473ee517de6f6,52,52),(0x109c6c1e904ba57cc4d49f,52,59),(0x48b4e17cd2e198894c8eca,54,54),(0x45005924996cd034cb54f8,54,55)]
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
theorem conclusion : AffineWireTree.Solves t2348 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2348

namespace W113Vega13.C00.N2349
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2349
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2349.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4de25,0x1000100111200,[.raw 2 0x1fdf57f 28 0x12c023c3b23373731732e01270a230c1d0a1c261b0a160c0e01d217]⟩,⟨2,0x3eca7,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,52368,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13202012f020704]⟩,⟨2,31107,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013202]⟩,⟨2,92787,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012e02]⟩,⟨2,73328,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013202]⟩,⟨2,0x264d9,0x1010110102100,[.raw 2 0x1dd77df 8 0x137022404013b02]⟩,⟨2,14386,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013402]⟩,⟨2,2933,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2349.length) := [(749,0,0),(1796,0,1),(1400,0,2),(1506,0,3),(1993,0,4),(1691,0,5),(1729,0,6),(1452,0,7),(1378,0,8),(1171,0,9),(1622,0,10),(1769,0,11),(2158,0,12),(772,1,1),(1770,1,2),(1586,1,3),(1323,1,4),(1611,1,5),(1619,1,6),(1826,1,7),(1776,1,8),(1919,1,9),(1578,1,10),(1685,1,11),(1342,1,12),(765,2,2),(1560,2,3),(1763,2,4),(1737,2,5),(1759,2,6),(1596,2,7),(1459,2,8),(1346,2,9),(1632,2,10),(1799,2,11),(1944,2,12),(704,3,3),(1365,3,4),(1971,3,5),(1945,3,6),(1642,3,7),(1475,3,8),(1568,3,9),(982,3,10),(1971,3,11),(1996,3,12),(585,4,4),(1708,4,5),(1702,4,6),(1633,4,7),(1951,4,8),(2088,4,9),(1135,4,10),(1766,4,11),(1405,4,12),(712,5,5),(1399,5,6),(1721,5,7),(1813,5,8),(1875,5,9),(2073,5,10),(1304,5,11),(1224,5,12),(693,6,6),(1751,6,7),(1769,6,8),(1847,6,9),(2057,6,10),(1296,6,11),(1190,6,12),(837,7,7),(1395,7,8),(1430,7,9),(1646,7,10),(1715,7,11),(1920,7,12),(663,8,8),(1126,8,9),(1432,8,10),(1831,8,11),(2201,8,12),(480,9,9),(1509,9,10),(1826,9,11),(2440,9,12),(283,10,10),(2301,10,11),(2236,10,12),(0x1aebb7,10,47),(638,11,11),(1103,11,12),(325,12,12),(0x8c267,12,59),(49272,13,44),(70135,13,47),(0x33a0c,13,59),(0x3b84a,14,55),(0x7a443,14,59),(351,16,55),(0x49a19,24,34),(0x8e59a,24,55),(425,25,50),(0x931c7,29,34),(0x70c2f,29,36),(0x9d468,29,43),(0x50a96,29,47),(0x5fd6e,29,50),(0x233c3,29,51),(2205,29,52),(0x6e08a,29,57),(0x316e3,31,34),(0x1bde3,31,55),(0x19b3f9,34,36),(0x25b18,34,47),(0x342851,34,49),(51303,34,51),(0x1180d2,34,53),(0x2b33b3,34,58),(0x603d5,34,59),(0x12e697,35,36),(0x3cb76,35,45),(0xf50ae,35,47),(0x1559d4,35,51),(0x443fd7,35,56),(0x313a01,36,43),(0x177019,36,52),(0x1896b4,36,55),(0x422fff,36,59),(3948,39,49),(4621,40,44),(13587,40,53),(570,42,52),(0x23449e,43,47),(72581,43,53),(0x731fd,43,55),(0x12fed4,44,44),(0x42eb7,44,45),(0x15166c,44,54),(0x6c18d,44,56),(0x4c671,45,45),(0x147cd0,45,47),(72020,45,56),(0x8c44f,46,50),(0x1997b4,46,51),(56944,46,52),(0x106ccb,47,48),(0x8487b,47,49),(0x3a4bb,47,55),(0xb4a96,47,58),(0x1b4d1e,48,50),(4696,48,53),(0x1ffed,48,56),(0x11f3b3,48,57),(0xc0166,48,59),(0x1c09dd,49,50),(0x72f81,49,51),(0x87590,49,56),(0x14eaf9,49,57),(0x40da1,49,59),(0x1f9ce,51,52),(2551,51,55),(0xa760b,52,52),(87290,53,56),(0x72a2b,53,59),(0x8a802,54,55),(0x46655,55,56),(0x125fb2,56,59),(0x26932,57,59),(0x6cd94,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(706,![20,-18,11,-22,-40,9,8,9,14,29,-40,15,-11]),(4738,![2,-1,1,2,0,-2,-2,1,2,3,3,-2,-4]),(280,![16,-8,10,18,-3,-18,-18,9,20,26,30,-22,-40]),(283,![33,-30,-9,-40,40,-10,-18,-37,26,-5,-3,-3,11])]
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
theorem conclusion : AffineWireTree.Solves t2349 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2349

namespace W113Vega13.C00.N2350
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2350
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2350.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x6d5a8,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c0205370534053305300f2e052b041d021b040e1413]⟩,⟨2,0x22610,0x1001010111002,[.raw 2 0x1f7757f 23 0x13002283a0539052f192c012a1424081f0a1d041b4613]⟩,⟨2,6079,0x1001010111200,[.raw 2 0x1f7757f 34 0x1370136013501340231012b030d283a0539052f192c012a1424081f0a1d041b4613]⟩,⟨2,26747,0x1001012110001,[.raw 2 0x1f775fd 8 0x132020704012f02]⟩,⟨2,88840,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x1370224040f3a0f380a34053305300f2e052b0a22041d06191415]⟩,⟨2,14027,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13202012f020704]⟩,⟨2,20640,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013202]⟩,⟨2,0x1d067,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013202]⟩,⟨2,41880,0x101001210011,[.raw 2 0x377ddf5 27 0xf3a0f380a34053305300f2e052b0a22041d061914150137022404]⟩,⟨2,94173,0x110101210001,[.raw 2 0x35dddfd 30 0x283a0a3423320f310530232e03280182246e221420161d04197319013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2350.length) := [(41550,0,0),(83016,0,1),(83089,0,2),(82909,0,3),(82776,0,4),(83164,0,5),(83031,0,6),(83150,0,7),(83181,0,8),(83235,0,9),(82732,0,10),(83177,0,11),(82968,0,12),(41650,1,1),(83173,1,2),(83081,1,3),(83072,1,4),(82916,1,5),(83037,1,6),(83016,1,7),(82951,1,8),(82867,1,9),(83278,1,10),(83041,1,11),(83080,1,12),(41623,2,2),(83006,2,3),(82846,2,4),(83001,2,5),(83070,2,6),(83143,2,7),(83082,2,8),(83068,2,9),(83025,2,10),(83142,2,11),(82959,2,12),(41644,3,3),(83484,3,4),(82973,3,5),(83058,3,6),(82883,3,7),(82946,3,8),(82798,3,9),(83429,3,10),(82852,3,11),(83181,3,12),(0x35854f,3,43),(0x8fb17,3,54),(41957,4,4),(82953,4,5),(83011,4,6),(82731,4,7),(82819,4,8),(82443,4,9),(83814,4,10),(82479,4,11),(83473,4,12),(41557,5,5),(83081,5,6),(83096,5,7),(83135,5,8),(83231,5,9),(82864,5,10),(83187,5,11),(82986,5,12),(41524,6,6),(83063,6,7),(83082,6,8),(83040,6,9),(83065,6,10),(83032,6,11),(83057,6,12),(41617,7,7),(83146,7,8),(83324,7,9),(82732,7,10),(83265,7,11),(82870,7,12),(0x21386,7,39),(0xf57c2,7,51),(41574,8,8),(83251,8,9),(82797,8,10),(83232,8,11),(82912,8,12),(41822,9,9),(82383,9,10),(83522,9,11),(82802,9,12),(41958,10,10),(82553,10,11),(83396,10,12),(41730,11,11),(82827,11,12),(41607,12,12),(0xf097d,12,48),(0x5fbf7,12,52),(0x36c3c5,13,36),(0xc22b5,13,48),(42021,13,51),(0x27752,13,52),(0x13b9af,13,56),(0xdae2f,13,58),(0x193ef,14,58),(0x3123e,15,48),(0x2a36a,15,55),(0x32ec9,15,58),(0x27397,16,55),(0x5b132,17,58),(41820,18,48),(0x64cdb,18,52),(0x35744,18,58),(0x392a5,24,29),(92904,24,34),(0x3b3ac,24,48),(0x8bdca,24,52),(0x3a6b1,24,55),(0x6b421,24,58),(0xc8996,27,58),(0xfbcec,29,36),(23790,29,39),(26500,29,51),(0x39479,29,52),(0x8d426,29,56),(0x5c111,29,58),(24076,31,40),(0x3373d,34,43),(0x939bf2,36,43),(0x1ce926,36,52),(0x27f0fb,36,55),(0xaec82,37,48),(0x3443f,37,55),(29631,38,55),(13078,39,46),(4209,40,48),(43181,40,52),(30663,40,53),(46291,40,58),(1987,41,48),(36259,41,52),(0x3622f,43,44),(0x81a71,43,45),(0x653da,43,51),(0x28a47,43,55),(0x1ad614,43,56),(0x107614,43,57),(0x3f266,44,44),(0x5ccd6,44,48),(0x7a2c1,44,52),(0xb43d1,44,54),(0x2b0c0,44,55),(0x6662f,45,54),(0x10de2d,46,56),(0x3e61a,47,55),(0x108dfe,48,50),(0xa0582,48,54),(97624,48,56),(0x3ce63,49,51),(0x645c6,49,52),(0xc2e8c,49,56),(0x87228,49,57),(0xbfd23,51,51),(0x6b1be,52,56),(0x1af59,54,54),(0x4bc82,54,55),(0x712c5,54,58),(0x130fc2,55,56),(0x5547a,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(5315,![1,-1,0,-2,-4,1,0,2,1,3,-4,3,-2]),(735,![13,-7,5,-18,-39,9,0,17,13,32,-40,26,-17]),(634,![20,-30,14,-35,1,1,12,17,20,-29,-5,-40,-5]),(0x1a4db,![3,1,-1,3,-1,-1,-2,2,3,1,3,-1,-4])]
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
theorem conclusion : AffineWireTree.Solves t2350 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2350

namespace W113Vega13.C00.N2351
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2351
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2351.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x52199db,0x1001020111001,[.raw 2 0x1f7f57d 26 0x1300201c839192c022a012902270196241e1f281d281801fa13]⟩,⟨2,0x458a721,0x1000100121100,[.raw 2 0x1fdf75f 15 0x12c021e39053001280c1d0a1a1e0b]⟩,⟨2,0xc6470da,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c02053905340530052e052b021d021b0216040e0f13]⟩,⟨2,0x3ba225f,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x6f89dc7,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0x62fc03a,0x101101211000,[.raw 2 0x375dd7f 37 0x23391438233405330a300a2b0a22021f041d021c021b0a123719013901350132022402220a]⟩,⟨2,0x5244e56,0x100100121100,[.raw 2 0x37df75f 27 0x12b020a3905370a35053405320530052c1424041d0219040d0f17]⟩,⟨2,0x2d65e7b,0x2110110001110,[.raw 2 0x35d7f57 12 0x13901380135022408013202]⟩,⟨2,0x21d22c6,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x4f554b3,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013402]⟩,⟨2,0x140979,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013402]⟩,⟨2,0x5b86a07,0x1101001210001,[.raw 2 0x177ddfd 18 0x1380132012e06013901350134022402220a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2351.length) := [(0x3a2ce,0,0),(0x743b0,0,1),(0x74b5b,0,2),(0x744b5,0,3),(0x741d9,0,4),(0x7395b,0,5),(0x741ab,0,6),(0x73e24,0,7),(0x74354,0,8),(0x73e4a,0,9),(0x745e5,0,10),(0x74b17,0,11),(0x746f6,0,12),(0x67cc4de,0,55),(0x3a5eb,1,1),(0x73dd5,1,2),(0x7407b,1,3),(0x74b1f,1,4),(0x745b3,1,5),(0x73dc5,1,6),(0x7467a,1,7),(0x73d90,1,8),(0x743c2,1,9),(0x746e7,1,10),(0x73a29,1,11),(0x748c2,1,12),(0x3a20b,2,2),(0x73eb6,2,3),(0x74362,2,4),(0x74298,2,5),(0x74452,2,6),(0x73c6b,2,7),(0x7409b,2,8),(0x74d05,2,9),(0x73c28,2,10),(0x741a8,2,11),(0x74809,2,12),(0x3a3b8,3,3),(0x745a2,3,4),(0x742b2,3,5),(0x743cc,3,6),(0x746f7,3,7),(0x742f3,3,8),(0x73ce1,3,9),(0x74292,3,10),(0x747f2,3,11),(0x74313,3,12),(0x112178354,3,44),(0x2fcdf187,3,56),(0x3a4ee,4,4),(0x73da8,4,5),(0x73d64,4,6),(0x7451b,4,7),(0x73fd9,4,8),(0x73a1f,4,9),(0x74b5a,4,10),(0x745ae,4,11),(0x746c3,4,12),(0x3a4f1,5,5),(0x7444e,5,6),(0x74863,5,7),(0x74847,5,8),(0x7424f,5,9),(0x74620,5,10),(0x73e4a,5,11),(0x73a3b,5,12),(0x3a545,6,6),(0x740d1,6,7),(0x74585,6,8),(0x7449b,6,9),(0x73d34,6,10),(0x745ce,6,11),(0x73fe3,6,12),(0x3a698,7,7),(0x743f6,7,8),(0x73d56,7,9),(0x74729,7,10),(0x73ff7,7,11),(0x73f92,7,12),(0x3a2b7,8,8),(0x749b2,8,9),(0x73ec1,8,10),(0x740ab,8,11),(0x73f28,8,12),(0x3a275,9,9),(0x744fd,9,10),(0x74353,9,11),(0x73db0,9,12),(0x3a2c8,10,10),(0x73cf4,10,11),(0x746e9,10,12),(0x3a60b,11,11),(0x746b1,11,12),(0x3a5f6,12,12),(0xe0dfb44,18,29),(0x1377d17a,18,44),(0xa23261a,19,44),(0xd38e7a1,22,44),(0x3b1d500,22,45),(0x19708b4e,24,34),(0x13b21f4,24,47),(0x1fbc65fc,24,50),(0x3be67d96,29,34),(0x5701ca7e,29,36),(0x8b065d,29,43),(0x43d62fb3,29,47),(0x28729323,29,48),(0x26b7a67d,29,50),(0x14239b9,29,52),(0xca52850,29,53),(0x55d25aa,29,55),(0x9a3f925,29,56),(0x1a026590,33,56),(0x70b44664,34,44),(0xff6f9fe,34,45),(0x15c1620,34,48),(0x7e95abc7,34,53),(0xe268ce4,34,55),(0x176d1bf5,34,56),(0x5fb273ce,34,57),(0x6e83cfb9,35,56),(0xa0c5d7c2,36,36),(0x1e958a8,36,40),(0xc3d36122,36,43),(0x2a457869,36,44),(0x70bf170f,36,47),(0x114b194e7,36,48),(0xb73b8d45,36,52),(0xcf2334d1,36,53),(0x36d82cfe,36,55),(0xefb5b14,36,56),(0xf1d86ecb,36,57),(0x57ce38f,43,44),(0x28eba700,43,55),(0x179d1ed6,43,56),(0x31e1bebb,44,44),(0xfaa2d28,44,45),(0x79368c0,44,47),(0x3839aa5e,44,52),(0x10af972c,44,56),(0xdbc8007,45,48),(0x16792534,45,50),(0x14e7aa2b,45,52),(0x148e63e8,45,53),(0x3b4059f,46,55),(0x9bd2d4b4,47,48),(0xd72ad72d,47,57),(0x9393661,48,50),(0x458219bd,48,55),(0x23db26e5,48,56),(0x956ef7,49,53),(0x4433aff,50,53),(0x7832adad,50,57),(0x839c003,51,55),(0x1b3e4463,52,52),(0x3c6f0efe,52,55),(0x204b65c3,52,56),(0x5b55fb8a,52,57),(0x444202d1,53,55),(0x4ffd783f,53,57),(0x8a5599b9,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2dac2,![1,-13,24,-22,-40,11,5,-13,25,28,-7,-12,-9]),(0xb45c4,![33,-21,9,12,0,-32,28,-21,-19,-19,-32,40,38]),(0x3b5b0,![40,-4,-38,-38,22,29,-8,16,-7,-7,-18,-25,27]),(0x2b900,![22,-40,20,-6,-27,-5,3,-13,18,18,-21,19,-11]),(0x9bac2,![29,15,20,-4,8,-34,-11,-20,-11,-2,5,3,40]),(0x4126b4,![30,-22,-40,13,29,15,-1,8,-25,35,-27,-14,17]),(0x378a1,![20,-26,-2,27,15,-24,-8,-7,-3,-5,1,40,2]),(0xbd20b,![19,30,-19,-3,37,-3,-40,24,-20,-21,27,-15,32]),(13919,![8,12,32,-26,4,-22,-9,-40,-9,20,6,0,15])]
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
theorem conclusion : AffineWireTree.Solves t2351 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2351

namespace W113Vega13.C00.N2354
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2354
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2354.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x2a9a8dbfd08ebca70e55328,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c0205370534053305300f2e052b041d021b040e1413]⟩,⟨2,0x45f324a365d18ce07f452de,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02053a0537053405300a2e052b061d040d0a070f13]⟩,⟨2,0x1741a1019682f45e1e678c4,0x1100100111200,[.raw 2 0x17df57f 10 0x12c020b040138020904]⟩,⟨2,0x58a56e6fd0ca53c99b56948,0x1000010101120,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0xa631bf06b61ce181126046,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x43843beac96d7312370af82,0x100100111200,[.raw 2 0x37df57f 36 0x12b0203903801c8356432642d01c82c012801270326501d0a184617461401e60e06871b]⟩,⟨2,0xe9ad10a57fd78d9f03a1d4,0x100100211100,[.raw 2 0x37dfd5f 26 0x12b02323a64384b2d022a022905280127141d28160a1201af15]⟩,⟨2,0xd4efc08c82717000089c6c,0x11011000211,[.raw 2 0x3d75ff5 10 0x138020904012c020b04]⟩,⟨2,0x31bad70c361aac60d1687a0,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0x3302f9707aa5ecb238350ec,0x1000010201110,[.raw 2 0x1ff7f57 32 0x13a0201af3801af3201e13101af2b102a09291421018c1d02c01c460f07cf15]⟩,⟨2,0x77de25ec253334eda4738c,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013402]⟩,⟨2,0xa3ab5d4ef490bd079191e2,0x111101010021,[.raw 2 0x355ddfd 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x70e0e33c38b418f0da7264,0x10110201110,[.raw 2 0x3dd7f57 14 0x139013801340222080132020b04]⟩,⟨2,0x4738724dfaf4d545d1002a,0x110110201110,[.raw 2 0x35d7f57 23 0x53a0537052b0a22021f021e041d02100a070f13013202]⟩,⟨2,0x140d02f222c685862da3132,0x1001010121001,[.raw 2 0x1f7777d 27 0x1300205380a310f2f052e052d052c052b0a24061d020f020d1417]⟩,⟨2,0x3c71cd6e37ee34efa0ec16,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013202]⟩,⟨2,0x1aa2ff8b7f8cbb4ae69574a,0x1110110001120,[.raw 2 0x15d7f5f 23 0x139020f3a053805340a320530052b0a23081d021b0f13]⟩,⟨2,0x5401bd5448b00ae9e5003e,0x111101210001,[.raw 2 0x355ddfd 32 0x1af3801af3201e13101af2b102a09291421018c1d02c01c460f07cf15013a02]⟩,⟨2,0x8dc0965ca9a40aeab377aa,0x11101010021,[.raw 2 0x3d5ddfd 34 0xa3a4b381435143405320f300f2d372c0128461d021806170e1401821b013a020b04]⟩,⟨2,0x16772145911457d9709ce06,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020c04]⟩,⟨2,0x2a6cc086acf351ee2bbbfb4,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013402]⟩,⟨2,0x3d890b1313dc62a111cc1c,0x1101001210001,[.raw 2 0x177ddfd 14 0x132020b04013901380134022208]⟩,⟨2,0x9be2bd49fd7e98c60a33fc,0x110101020110,[.raw 2 0x35ddfd7 27 0x5380a310f2f052e052d052c052b0a24061d020f020d1417013002]⟩,⟨2,0x5618f78a59547c6bf40ac0,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x298ef079604f6cf8f3d8c0e,0x101001210011,[.raw 2 0x377ddf5 27 0xf3a05340a320530052e052b0a23081d021b140b0f150137022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2354.length) := [(0x281656b9896e9b7e21b611c,13,18),(0x4539ea0e1c4e109f158f952,13,57),(0x64648a86e75bebd037d25bc,14,14),(0x2ba49a480dff5d7588b2c80,14,18),(0x9425dd8abef687da024a10,14,29),(0x2b6440f1fb4c44efe31b400,14,53),(0xb8b4d08e8a092f69622a0c,14,57),(0x194b66824fb9582ae49adfe,15,53),(0x7e2aed6cf3616686b0a2422,15,57),(0x73d0a6b3d717cd2ffa3414,17,18),(0x26833512f91c08fb8169104,17,43),(0x10115f149a3f42e36cb100c,17,50),(0x1d5d27b1c778e7364bd5122,18,49),(0x579a57aaf2faf00b020ac0,18,50),(0x7a67178c139f7e13aaea7da,20,43),(0x127e936b0e529b6d38469f52,20,56),(0x404b871ba8a4172fe6fa8e0,21,58),(0x3ca453c713c13cf9387da98,22,24),(0x104a2e83b30eccb4039b14,22,40),(0x2f682d6d272c33d70b7a0b2,22,56),(0xba94f31b9933861975f405c,22,58),(0x159ef28b1632ac2cd4999710,24,34),(0x491d2384d761ebeb17e55ac,25,50),(0xeade1c9c0b861c350b1070,26,36),(0x701802ee4c509f03d83f7aa,26,44),(0x756caeb1cdcfb8abb638892,26,58),(0x11c73c02f14ff5266a602b4,27,27),(0x226d7e9e331c840425bad5c,27,29),(0x23cfd78cdaebfee46440234,28,44),(0x2a4d7334abe3bfe407cfb0,29,38),(0xa0c55012752c3edb6fe6c8,29,40),(0xaae02c2ea292e2ea7e6cd6,29,41),(0x267338896917073fb6fdc6,29,42),(0x33263c304b0687fdf095be,29,46),(0xc9611525739663af72af88,31,31),(0xfaa569dae7e196305947f8,31,56),(0x4bcd88a477580a65ea4c458,31,57),(0x1bd55d29d6a5cb62aea3c66,32,43),(0x3b32c53faf32dc1b5a10a76,32,44),(0xa6e3efe5081467dde2a8648,33,43),(0x120019ef09638205c617f04,34,38),(0xbed79d4548acdee014f70c,34,40),(0x22ad3a05a8fa6cadd53ac08,36,38),(0x17f001829990cc4a734d2c,38,43),(0xfd59a9348d3a86d17891fa,38,44),(0x382e8a3fc1a95f59d850fa,38,58),(0x74995ead65d7d7d8998204,39,50),(0x14a153db6e56e599b862ecb,39,52),(0x138d6bc7e192c7f81d63265,39,55),(0x7d260e52da1a2e06fadebc,39,58),(0x7dc87fdba8f9be4447cf1,40,40),(0x223350de0d1614a483bbd21,40,43),(0x80a1e0626a0c981f828c1c,40,44),(0x23327fa9f92606751efb94a,40,48),(0x1aabb74f62584e1530a585a,40,52),(0xcbec668199c99beeac517d,40,53),(0x169db1b914c5a7ad4165957,40,55),(0x35217c0e0ab5b3ce4dcf67d,40,56),(0x99b9cacdec7970adcebd2b,41,48),(0x40e037302186090447e720,41,56),(0x77c2f16b58c58e7d1ee017,41,58),(0x6bcffbd9587ccab29e4bc1,42,43),(0x52f1df690d1a269d92be4,42,52),(0x89c4e63c18e484c84f650d,42,53),(0x1a24488b8f87c7d6d2fff1,42,55),(0x14026d13476f068615132bf,42,56),(0x907d6fe1d6fea74165c9e59,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2354 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2354

namespace W113Vega13.C00.N2355
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2355
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2355.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xed6158b8ae4526f86cc,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c0205370534053305300f2e052b041d021b040e1413]⟩,⟨2,0xe3694c46dc30107aba,0x1100100111200,[.raw 2 0x17df57f 12 0x12c020b04013a0138013306]⟩,⟨2,0x4e3408197956d057bd6,0x100100111200,[.raw 2 0x37df57f 36 0x12b0203903801c8356432642d01c82c012801270326501d0a184617461401e60e06871b]⟩,⟨2,0x40dacc312c02a3019b0,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x6f47b1bfbe758d2816a,0x1002010101110,[.raw 2 0x1ff7757 6 0x13302013a02]⟩,⟨2,0xed477d695a94658456,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013402]⟩,⟨2,0x534ee1c1d738e8482a4,0x1000210101110,[.raw 2 0x1ff7757 8 0x133022404013a02]⟩,⟨2,0x88cea8924dbba4f20fe,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012e02]⟩,⟨2,0x74cddac7490162ed0e4,0x112101010001,[.raw 2 0x35dddfd 6 0x13a02013302]⟩,⟨2,0x39e0687121b9c8a8b1e,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13202012f0222020706]⟩,⟨2,0x23dfcffea48274a3dec,0x1011011020011,[.raw 2 0x1d75ff5 32 0x5038193514341430192d372c01280a24101d021806170e14360d018c1b012b02]⟩,⟨2,0x3874cc67624cfbd6124,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013202]⟩,⟨2,0x288aac7b274b5da23d2,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013202]⟩,⟨2,0x3da76486051648dc414,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013402]⟩,⟨2,0x1e740a590b92234e34c,0x1011011000211,[.raw 2 0x1d75ff5 36 0x3903801c8356432642d01c82c012801270326501d0a184617461401e60e06871b012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2355.length) := [(0x83a24fe1104f9feec40,3,40),(0x4432604bb635b95aa4d4,10,36),(0x53ece22554b64897b3b4,11,50),(0x384c0227fa55a6eb4764,12,54),(0xada1914592934a2bb60,13,34),(0x1e58d358168456556278,13,36),(0x465ace6770952658ef0,14,14),(0x969beb12b4ea812f4f8,15,36),(0x4b5910b98350390b984,16,29),(0x1e5c19a3e29f2266a2f2,16,44),(0x71f66f582ca558d5160,18,35),(0xf68f131094a808c0a28,18,55),(0xa877314d65cd5c03ba,20,43),(0x127840027466e952f83c,24,34),(0xc15d4c9c397025d10e8,29,34),(0x1c45fd2ef819da0e156c,29,35),(0x57ca05e927b484ac56e0,29,36),(0xecfe2b0be9c2919762,29,40),(0x8e578913ba0b0f02150,29,43),(0x526d6708a8b890686c0,29,45),(0x3612d09d44f49224040,31,55),(0x2b0d846cbf6d78f626,34,38),(0x79006c5623f63ccc2da,34,40),(0x23b879a85e87b9a243b8,34,43),(0x912c9d3693165afeb84e,34,49),(0x18d87f3d73d1d79ea0a,34,52),(0xba80ff7d47775e99e8f2,34,57),(0x14aa51df988ef072544a,34,58),(0x43559b46d67513f889d0,35,53),(0xb382c2651f38ab7cf81a,36,43),(0x33643058325839ed0614,36,48),(0x76c3d5843d73074e2b58,36,52),(0xf38d212f06469caa4c94,36,55),(0x136c6de4defa320e94336,36,56),(0x5039fd1e10826dfc58,39,43),(0x870be3e56f92a13e44,39,55),(0x164d46589022d36d54b,39,56),(0xf116c0b1dc808cd16,40,40),(0x1f1c0a1fcdb7daf6e45,40,43),(0x72c076bc58639694c6,40,44),(0xf0a98be2c5be060e59,40,47),(0x23af649b9a9bc06d1e0,40,52),(0x33b0eceef39f68bb0a6,40,56),(0x4ce666dde003e083e5f0,43,44),(0x45ef9058fa745dbfcdd2,43,47),(0x1d9d9cf03a3da2da118e,43,52),(0x7236ad6698243e677c,43,53),(0x74f8ef7be00600de54d,43,57),(0x1fee56af6fca8b96c187,44,44),(0x3e1aa23c12a3543095e9,44,45),(0x4edf12beb7771c07ee92,44,48),(0x47887be4f5685392550e,44,54),(0x8c24daea1b4bf4c7ef8,45,45),(0x26ec0b6ab7bed0f83fed,45,52),(0x4c8abfb514575015ab,45,54),(0xc396ef0063a11239010,45,57),(0x370c165dbb3c6eff8094,47,49),(0x1f49e2fdb884a7d555dd,47,55),(0x12c9fa3794ee52ec367b,47,57),(0xf31b95d30d678f5007e,48,48),(0x2380b4bb4f6d8ab14eae,48,49),(0x418c681f7a9f2051b4c4,48,50),(0xe686db4cb99e4540bb8,48,51),(0x1f00032b39f748dbd3ed,48,54),(0x57040e954e8bb04298a,48,55),(0x2563fc2e5be02651efee,49,51),(0x23c283d85f4adaf005c0,50,50),(0x2a3f84c04186bb35737,50,51),(0x2f67a9186187a06a6aa8,51,51),(0x1e7c0569992d022e8b51,51,54),(0x1488946260b47fe46079,51,55),(0x6e28331c1aea4da6112e,51,56),(0x241c7a0bffbac3971c8,52,52),(0xf819e2c2327de2ed8ec,53,56),(0x551c1207b2e7bfc1b107,54,57),(0x3522f7f60caef3f3b74b,55,55),(0x52887ce29d317795710,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2355 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2355

namespace W113Vega13.C00.N2356
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2356
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2356.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x14a57daff71c4efaa4,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c02053905370533052e052b021f021d021b020e020d0f15]⟩,⟨2,0x44268fe21d3db26fc,0x1100100111200,[.raw 2 0x17df57f 29 0x12c020b040539143805370a350a3405330531052e041d041b020e2317]⟩,⟨2,0x2bf1af83a1bfe2960,0x100100121100,[.raw 2 0x37df75f 32 0x12b025038193514341430192d372c01280a24101d021806170e14360d018c1b]⟩,⟨2,0x7bf520b283f1b06e4,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x991ae1aad61bfd090,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012e02]⟩,⟨2,0xd9ba6b4836c0515b4,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x1370224040f3905360a33052e052b0a23061d021302100a0b1415]⟩,⟨2,0xc22b768cbef207384,0x1001010201110,[.raw 2 0x1f77f57 12 0x1330201390224020b020a08]⟩,⟨2,0x697d155301217f2f8,0x1110110001112,[.raw 2 0x15d7f57 10 0x1350224020b06013902]⟩,⟨2,0x285baedeee96db714,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013202]⟩,⟨2,0x289a698316336fadc,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013402]⟩,⟨2,0x609458c7ae5d5adb8,0x110101210001,[.raw 2 0x35dddfd 12 0x1390224020b020a08013302]⟩,⟨2,0x2277ecbd6caeef6be,0x1011011020011,[.raw 2 0x1d75ff5 32 0x5038193514341430192d372c01280a24101d021806170e14360d018c1b012b02]⟩,⟨2,0x19be0006eed6556ca,0x1011011000211,[.raw 2 0x1d75ff5 36 0x3903801c8357d324b2d01c82c02270326501d0a184617461401dc0e0a0d06871b012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2356.length) := [(0x9c3c80a3f490a48a8,3,40),(0xd4af7c733b73f44354,11,11),(0x17a4cb7905317d4d08,11,14),(0x2fa82ef33052597e60,11,31),(0x64f2811cdef2ca8afc,11,57),(0x2f4b1423d18aaa87d8,12,48),(0xb0328a9d88fc1a3ee4,12,54),(0x289e660713ca43ff00,13,44),(0x32ac91f46b52dce2b8,13,48),(0x191410c2c98f9903f0,13,51),(0x65c88c8159a7ff68,14,48),(0x5e7bc03cb6aaf1918,14,57),(0x2fac1dc14b99581c8c,15,47),(0x42da4c39034fca58,16,16),(0xd05f338fef18d21bc,16,29),(0x85d5adfa8b9505a58,16,34),(0x85d3625c602f6bba0,16,36),(0x27418e46375ff3cf4,16,51),(0x6f77f21fa218c9de8,18,43),(0x2b364a0736d481188,18,56),(0x5f6be73dd740727d8,18,57),(0x60593a3c9212c4386,22,43),(0xb48844c84e6270af58,24,34),(0x2895f588b15af3a1f4,24,47),(0x14fae528609c67a740,24,57),(0x2b41f961c2a878478,27,34),(0x2714e89231a22a8a4,29,31),(0x1384650e586c1c0f00,29,34),(0x76f97c59689c7b479c,29,36),(0xabe40b06858a2c,29,39),(0x26a2b5b415cc11210,29,40),(0x8615d49a2a0e22860,29,43),(0xe74b6ef2c6b5479ee,29,47),(0xb7925d1fd187185ae,29,52),(0x103be15547b14ae36,29,56),(0xf7ae5ac302093858,31,31),(0x3974b6677792d79468,34,34),(0x1c24503fda1a91809c,34,53),(0x3bfe03eb14c15337d0,35,36),(0x1ce004a952496c33114,36,43),(0xc7a1ab37d0949f3268,36,47),(0x921ed8f8dce3bb0484,36,48),(0xa36ab9fbb6fa98d288,36,52),(0x3b8c9f2d683900865c,36,54),(0x1e151af59856705fae4,36,55),(0x1b555f985d0facff664,36,56),(0x67e450ffd94c67c6,39,54),(0x260d60a2c82b1a8d0,39,56),(0x1c849cfb90eb6c82,40,40),(0x5caad1312cba732b2,40,43),(0x13e4a06aca83a2e9e,40,44),(0x4ef1f43c162dae1b4,40,48),(0x44be9d51983b37382,40,55),(0x6945e27ab2a1f24ae,40,56),(0x12b4f60a125aed3de,40,57),(0x234d2297983440574,42,57),(0x67dc8ddd6349a58550,43,44),(0x43d965561462528b19,43,47),(0x220d1ea3e673c4411d,43,50),(0x162cea96b9c640ac6,43,52),(0x2f0e73bcfb8d26e994,43,53),(0x4c55d6914a71d94e8,43,54),(0x4adbba2de1b93d10db,44,44),(0x2306148ba57ebca38a,44,45),(0x8192319d7b9f24b032,44,48),(0x22d644a2a7cd0b61c,44,52),(0x67af3972a76d0000aa,44,54),(0x31cfc180733d2ae290,44,55),(0xa6fab6dcdd25e8651,45,45),(0x26f5503b0f9127f2f2,45,52),(0xa00013eefcbdf364e,46,53),(0xa7a7ffcf99a018985,47,47),(0x4a25b63a4d165ee520,47,55),(0x8cb295e621a418caa,49,51),(0x59b950affcb25884ec,51,51),(0x1fc807d07429614470,51,54),(0x888b02bd5254b2df2,52,52),(0x66435a06aef5587b50,53,56),(0x5844e0ca76d2e1adf7,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2356 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2356

namespace W113Vega13.C00.N2358
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2358
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2358.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x7dd0943201ba9ae8d1c58c0,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x5d7cf7ab7240f1d97d297e2,0x1001010101120,[.raw 2 0x1f7775f 8 0x133020137020a04]⟩,⟨2,0x27936b3c022fa65abbb0248,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x4dbc21953192eb172d2d74e,0x100100111200,[.raw 2 0x37df57f 29 0x12b0214380f3505340a320531052f0f2e052d061d020e020d0a0a1419]⟩,⟨2,0x65f2e4b5bb2c5d966502164,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13802012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x205881beb8f8a28524d6c20,0x1001010120100,[.raw 2 0x1f777df 12 0x1310201370130012f020a08]⟩,⟨2,0xfc097bf557c12c681b0402,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x2e1dcd13cb8356c359fa34a,0x1001012110001,[.raw 2 0x1f775fd 27 0xa3805341e32193105301e2e0128021d0a190817020d5017012f02]⟩,⟨2,0x3c361945e3ebaaf559b7f12,0x110101010021,[.raw 2 0x35dddfd 8 0x137020a04013302]⟩,⟨2,0x40925c035c1c49888ab3ba8,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0x9843909a540c9661117038,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13402012e0222020c06]⟩,⟨2,0x35737f705907a27ce343a2,0x110201001110,[.raw 2 0x35fdf57 25 0x12f02323805321e313c30052e012a32240a221e1d020d4115]⟩,⟨2,0x14e9ce31a3f6e7b4f2b057c,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x77c66b30c81fdcc9bba9c8,0x110101200110,[.raw 2 0x35ddfd7 25 0x14380a320531192f142e0a2d052528220220081d1915013002]⟩,⟨2,0x107c74176c1c6aebf408c0,0x110101020110,[.raw 2 0x35ddfd7 12 0x1370131012f020a08013002]⟩,⟨2,0x17daf2e413ffa36f8e67eb6,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013402]⟩,⟨2,0xd52f0772cc5c04b1c9f402,0x111001010211,[.raw 2 0x357ddf5 29 0xf3505340a320f310a2f0a2e0f2b142304210a1d040e020d1e19013802]⟩,⟨2,0x8f8ef250b6cce620094278,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13202012f020704]⟩,⟨2,0x1070d5ec0715871f24367e8,0x1011011000211,[.raw 2 0x1d75ff5 29 0x14380f3505340a320531052f0f2e052d061d020e020d0a0a1419012b02]⟩,⟨2,0x1112a08f651e23c40f732da,0x101001210011,[.raw 2 0x377ddf5 29 0xf3705340a3305320530052b2823061d021b020e0a0b19170138020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2358.length) := [(0x2699e77e4661963a22ffd14,10,40),(0x8f7d1469bec4fd068915c2,10,42),(0x92e1211bdb9230cd26bf8cc,13,14),(0x2f1341da8da45a48a3a8238,13,18),(0x85c834b27bc2eee044d0c32,13,43),(0x207ad6d7f77c4f582150308,14,14),(0x2258ed66e6418097a02184,14,22),(0x43dd124187efafd6315994,14,33),(0x9c9134a28d73105b0da99f6,15,43),(0xf537a17e15fba64b4a3e72,15,44),(0x12d56bbaa38d45c1386d60e,15,53),(0x8cfdb85066df161457df240,16,53),(0x46cc09761464c06b7e7e490,17,35),(0x1d8931a157c04d854e40de6,17,44),(0xf537a17e15fba64b4a3e72,18,45),(0x5b18566123470508336afb0,20,35),(0x186365d1a5c020ad6d83d7a,20,46),(0x288664f94a749f1692f64c8,22,22),(0x2850a2d833e843cac4efb54,22,25),(0x1caef57af8c010bdba18420,22,26),(0x24987eb23ad4c427ed12594,22,54),(0x8549b5252d59ec7f2159318,23,35),(0x1bb36fc21a19390334957190,24,35),(0x1149a17f49c8153332dd47a,24,43),(0xec7b1af1d4c3f0a5a3db488,26,35),(0xe5175bdff80bc850c854b14,26,43),(0x27f3f5bd7fdac34f83db730,26,48),(0xc74ac27bfc9954859c99568,26,50),(0x110c878dfb215221f943960,28,29),(0x9fddd0506119559ceeae28c,29,29),(0xb2088bf88535eb67479f300,29,32),(0x480cb4f1e35ac4ffa1e5ea,29,39),(0x895fa027cdacb614e90c9e,29,42),(0x49b5a7e663233a5fdefbda6,29,52),(0x6b427d36803916d8f34a544,30,53),(0x18f85d4f285095591965200,30,56),(0x3b0de956a542e44639c153c,32,33),(0x32276ce2c2cf635a24eb182,32,53),(0xd337cc2ac56f2fe99ad5670,33,43),(0x36480bc485dab68a08e2e6c,33,44),(0x694253608c2ff5cbced0286,33,50),(0x39e609888218999b2385fc6,33,54),(0x7fd08a84ff1b52e9d2053a,34,39),(0x43c36e07762182a25d9412e,35,38),(0x453735ed240466ae634c8d4,35,39),(0xf710a35a7aaa02551dafd8,35,41),(0xa94564d56c9f80cf6ebf01,38,44),(0x782aa934feb8128afc9ef3,38,47),(0xf746109ad85038aa1fed7b,38,55),(0x3fbd3c5b8fd4d8042039f80,38,56),(0xa593e8508f9f3774cf830f,39,46),(0x14709c32cebff9faab421ad,39,52),(0x90bc09b4eeb69584a3f88e,40,46),(0x190c9c433632223254a0f17,40,48),(0x15451ac2ab33243c5f37089,40,49),(0xbea2ad6e47d9cd729dd62,40,50),(0xbeea00c06b835da8a6063f,40,52),(0xbb273213f25208f30086bf,40,53),(0x1cc4ae9abaf365de137f5a0,41,43),(0xb881881c764b94d7a04639,41,49),(0xfe58ac67fc0579304993b1,41,50),(0x3a4dba0c361d3dfe659bee,41,52),(0x58db6f4403ce47283c7ac0,42,45),(0x19ff80372f97f079bfa0a57,42,46),(0x538347c3742f5b532597e1,42,49),(0xaf8187af083942ca45c1bf,42,52),(0x14f5329139f269688837475,42,53),(0xda9684849a7b96ec5a9894,42,56),(0x3e6ce945e4c9755ebf7cd00,44,54),(0xe73d138b8292c08fec33c8c,52,52),(0x41a466a0007e7a9c623ad79,53,54),(0x75428347f23241c5dd8512e,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2358 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2358

namespace W113Vega13.C00.N2359
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2359
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2359.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3fc08,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,30710,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13202012f020704]⟩,⟨2,14242,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13202012f0222020706]⟩,⟨2,13486,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x24a36,0x1001010101120,[.raw 2 0x1f7775f 8 0x133020137020a04]⟩,⟨2,52458,0x110101010021,[.raw 2 0x35dddfd 8 0x137020a04013302]⟩,⟨2,45431,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0x25506,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012e02]⟩,⟨2,1850,0x1000110101120,[.raw 2 0x1fd775f 8 0x133022404013802]⟩,⟨2,36042,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013402]⟩,⟨2,19959,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013202]⟩,⟨2,71764,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013202]⟩,⟨2,0x1c65d,0x111001020011,[.raw 2 0x357dff5 8 0x13802012c020704]⟩,⟨2,27102,0x111001010021,[.raw 2 0x357ddfd 8 0x138020133022404]⟩,⟨2,6603,0x111011020011,[.raw 2 0x3575ff5 8 0x138020704012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2359.length) := [(11830,0,0),(23854,0,1),(24437,0,2),(23658,0,3),(23896,0,4),(24035,0,5),(24071,0,6),(23612,0,7),(23725,0,8),(24010,0,9),(23631,0,10),(24280,0,11),(23804,0,12),(12098,1,1),(23237,1,2),(24560,1,3),(24026,1,4),(24093,1,5),(23713,1,6),(24202,1,7),(24165,1,8),(23928,1,9),(24069,1,10),(24054,1,11),(23674,1,12),(12678,2,2),(23439,2,3),(23833,2,4),(23218,2,5),(25026,2,6),(23455,2,7),(23434,2,8),(23841,2,9),(22926,2,10),(23751,2,11),(24535,2,12),(11981,3,3),(23676,3,4),(24325,3,5),(23849,3,6),(23812,3,7),(23815,3,8),(24496,3,9),(24099,3,10),(23846,3,11),(23744,3,12),(0x3daf0,3,34),(13739,3,39),(2200,3,40),(0x68333,3,51),(11958,4,4),(24081,4,5),(23721,4,6),(24002,4,7),(23927,4,8),(24006,4,9),(24183,4,10),(23896,4,11),(23844,4,12),(11941,5,5),(23741,5,6),(24189,5,7),(24343,5,8),(23807,5,9),(24410,5,10),(23733,5,11),(23908,5,12),(12112,6,6),(23885,6,7),(23303,6,8),(23909,6,9),(23072,6,10),(24167,6,11),(24277,6,12),(11804,7,7),(24165,7,8),(24176,7,9),(24337,7,10),(23898,7,11),(23674,7,12),(12066,8,8),(24027,8,9),(24644,8,10),(23843,8,11),(23832,8,12),(11867,9,9),(23711,9,10),(24114,9,11),(23932,9,12),(12498,10,10),(23995,10,11),(23475,10,12),(12984,10,40),(0x836d9,10,55),(11748,11,11),(24168,11,12),(11932,12,12),(0x223127,12,35),(0x9628e,12,48),(14080,13,55),(0x269dc,16,43),(0x26846,16,47),(0x8148c,18,35),(0xc4174,24,35),(0x460be,29,35),(0x11cbba,29,36),(0xbbb13,34,35),(1396,34,38),(0x7565c,34,43),(0x5ad96,34,46),(0xa1f8c,34,48),(47176,34,49),(0xbf83b,34,52),(0x5f84e,34,56),(0x1e27f,35,39),(29817,35,40),(0xc79ad,35,43),(0x5ae47,35,44),(0x23f49b,35,53),(84564,36,38),(0x2e3e48,36,43),(0x105f73,36,46),(0x2b442,36,47),(0x4265d,36,52),(0x1935b4,36,53),(81236,36,56),(9395,39,52),(10209,39,53),(7124,39,56),(46937,40,44),(24744,40,46),(55489,40,48),(40012,40,52),(15648,40,53),(4556,40,55),(16778,40,56),(0x7a837,43,44),(0x3130f,43,52),(0xb30ab,44,44),(0x132710,44,48),(0x2013c,44,49),(31140,44,50),(0xb77db,44,52),(0xcc345,44,54),(0x940f0,45,48),(0x3c934,45,50),(34426,45,51),(0x35b6a,46,53),(0x1f48b,46,55),(0x26440,47,48),(0x1953c,47,49),(47168,48,50),(0x64004,48,51),(0x38561,48,55),(0x3a7fd,49,50),(0x72456,49,55),(40772,50,53),(0x26f17,50,55),(0x29e41,52,52),(0x35712,52,55),(0xd7030,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1165,![11,-9,4,-9,-27,11,12,29,22,9,-18,-25,-40]),(466,![9,-15,40,-10,-5,-15,24,-11,-18,-1,-31,1,14]),(94,![2,-31,18,-40,12,-3,-14,1,18,-22,31,-7,2]),(1125,![19,-19,-1,40,11,-22,-3,29,15,-32,-7,5,8]),(18,![30,7,-24,-7,1,-24,23,-6,2,11,15,-40,22]),(742,![17,8,13,-6,-20,15,-36,40,-34,8,5,-11,28])]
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
theorem conclusion : AffineWireTree.Solves t2359 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2359

namespace W113Vega13.C00.N2361
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2361
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2361.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xc348d5d83752a8fd7004,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x354bfdd0370168a9eaa3a,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020537053405330a30052f0a2e052b041d060d0f13]⟩,⟨2,0x1c72ed8441fa22b86158b,0x10110201100,[.raw 2 0x3dd7f5f 14 0x1370130012f060132020b020106]⟩,⟨2,0x1d440c30e52cf6fda880a,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012e02]⟩,⟨2,0x11013ff2128ed8c4bd2b8,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0x818fa2ff97d47d5c94ee,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0xd85787dff97e8b91ed9e,0x10110200100,[.raw 2 0x3dd7fdf 14 0x1370201320130012f020b02010a]⟩,⟨2,0x77f064a83a21b804bc74,0x1001010110200,[.raw 2 0x1f775ff 8 0x13102012f020004]⟩,⟨2,0x671cab108bb13f498a25,0x110110201100,[.raw 2 0x35d7f5f 14 0x1370130012f020b080132020104]⟩,⟨2,0x30c746b622cd2719da6e,0x1001012110001,[.raw 2 0x1f775fd 8 0x132020704012f02]⟩,⟨2,0x1637a60e5937dc865b55e,0x1001010201110,[.raw 2 0x1f77f57 29 0x1330205370f32052f142e0a2c052b01281e241423142202200a1d2319]⟩,⟨2,0x5803b79ef174adc94b16,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013402]⟩,⟨2,0x38ae257328ff47e1dbf3,0x110110201110,[.raw 2 0x35d7f57 23 0x53705330a30052f052e052b021e041d04100f13013202]⟩,⟨2,0x1c19efae90ed5c09d55e,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013202]⟩,⟨2,0x5e6247a5cbffbffafef9,0x10110201110,[.raw 2 0x3dd7f57 14 0x1370130012f0201080132020b04]⟩,⟨2,0xef7d8cca8b6b4e42f536,0x110101210001,[.raw 2 0x35dddfd 29 0x5370f32052f142e0a2c052b01281e241423142202200a1d2319013302]⟩,⟨2,0x1ce8d831c0ac666bd946,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013402]⟩,⟨2,0x3ddb63835280b5324906,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2361.length) := [(0x380d20079cdb54934d81a,3,40),(0x2411ed86e876b34d533cc,11,45),(0x116534869aea92e0fdf0,12,46),(0x45968377a65544d4f821e,12,50),(0x44fb9866ea7845a1d320,13,16),(0x5a29c7787ef7ef596ecc,13,40),(0x9a46d8609afc6b413b48,14,14),(0x194c6c2d8cb6fee0bab04,14,50),(0x6ad9d05b0f3d64ad46e,14,54),(0xe27055d43db9d887071a,15,47),(0x1736efa27ea4a77cb69a0,15,53),(0x3c986de50a0bbcf0c3cc2,16,43),(0x1b8ecc26b9d84223bbcd0,16,47),(0xb0b06a3d9bbd74922f8a,16,48),(0x26cfbb520c108bf194cd0,16,53),(0x8c6d9b2f2f196b5cad4c4,18,43),(0x294880e1143e4806e95e2,18,46),(0x86e38fcd39a75edfa6cac,18,50),(0x24458314ac27f2dce1bdc,19,43),(0x296b7c84374341f732566,20,43),(0x39aafbd753fb4481719ea,20,48),(0xd1311ae2d137f48a96e0,24,34),(0x19366796c420cd9dd29ab8,24,35),(0x22fe9e22e020ea5398a50,24,44),(0xf2517ed4e3ec66982bc2,24,45),(0x26e3932feb87d3ee2f0,24,48),(0xdd5d0cd6707d8cc1ef92,24,50),(0x2439d874811a469b6500e,25,51),(0xf4dba9ca038cc95e17848,26,36),(0x2d51b244ca6653abd0750,29,34),(0x3bf01e854ac50d95b89c,29,35),(0xb0a2a8fde6f76848bf0,29,39),(0x1525351fd779f29cbf92,29,40),(0x2ebea1125ae7bfe2ce82,29,41),(0x7314467a4609bf0a1412,29,45),(0x3d4654c0ead061d5db890,29,51),(0x3c2f755df5491a0670aa6,29,52),(0x11986999ed6fbf91014b8,29,55),(0xc66570f0540bcc61a79c,31,47),(0x103f1550c7afcd0c3f768,31,53),(0x1b71e7a86d4cdec782af0,31,54),(0xe066b11409f10ed0bcbb0,32,36),(0xf74a145c8682dbe09538,32,47),(0x4203651fae5a9e82f1b0,33,36),(0x10467bc704e2facac9b26,33,53),(0xae20b4cacc5bd99c1cf6,35,40),(0xf2f5cb853136daed90578,36,46),(0x170c43187a2b1264198940,36,52),(0x6da96013b7689ee05a3f,38,44),(0x18cb80fc3710527281e8,38,54),(0x1e4a79a668405f17449b,39,45),(0x34e61205914f2c6e9dff,40,47),(0x137500e125d0de150dbc,40,50),(0x4eb19eee0c26a8e85e0,40,53),(0x82da58d0716bbb33e72,40,54),(0xfbd93f36384070542039,40,55),(0x10629bbc009024a8348f,41,48),(0xc3c128d8c0722edb6464,43,43),(0x172654a1f73b30656903b,43,44),(0x3d5c28eec041d71b6b12,43,54),(0x77831e3d961178591b484,44,44),(0x7a7c9f162333205432399,44,47),(0x3e97881393d8587312229,44,52),(0xf1952e6ea5fe9ca2e54b8,44,53),(0xcdd3fb6e9934b8bc78150,45,51),(0x30784a40d8664b53f9621,46,54),(0x61cc9a81c2bdc4c386116,47,47),(0xc15fa48a265141fdca457,47,55),(0x44b077737ba24c024488,48,48),(0x41fda043f803b67bba1f7,48,52),(0x92b88de4291a3052156c5,51,51),(0x2fe92bd460e3efbe3445c,52,52),(0x45e931b6762b3de66f950,53,55),(0xb5db2d018ad7d2fe82bf6,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t2361 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2361

namespace W113Vega13.C00.N2363
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2363
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2363.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x23a24,0x1001010111002,[.raw 2 0x1f7757f 12 0x1300201370136012e022408]⟩,⟨2,23466,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x58727,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c0205370a3605350a3405330530192e052b041b020e040d0a0b1e19]⟩,⟨2,63154,0x1001012110001,[.raw 2 0x1f775fd 10 0x1380132012e06012f02]⟩,⟨2,10250,0x110101000112,[.raw 2 0x35ddfd7 12 0x1370136012e022408013002]⟩,⟨2,82357,0x1001002110001,[.raw 2 0x1f7f5fd 10 0x132020138012f012e06]⟩,⟨2,6825,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,64410,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380132012f06012e02]⟩,⟨2,0x202a4,0x110110201110,[.raw 2 0x35d7f57 12 0x138012f012e022208013202]⟩,⟨2,27967,0x1102001011011,[.raw 2 0x17fdd75 10 0x1370201380136012e06]⟩,⟨2,73189,0x12110100100,[.raw 2 0x3dd77df 10 0x1380136012e06013702]⟩,⟨2,3607,0x111011000211,[.raw 2 0x3575ff5 29 0x5370a3605350a3405330530192e052b041b020e040d0a0b1e19012c02]⟩,⟨2,4790,0x110101210001,[.raw 2 0x35dddfd 27 0x5360a32142e0a2c052b012828241e230a2202200a1d2317013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2363.length) := [(1962,0,0),(6516,0,1),(4826,0,2),(5763,0,3),(4454,0,4),(6551,0,5),(4315,0,6),(6506,0,7),(4716,0,8),(5327,0,9),(5667,0,10),(6018,0,11),(5116,0,12),(1561,1,1),(5914,1,2),(5343,1,3),(6256,1,4),(4231,1,5),(5909,1,6),(3596,1,7),(4998,1,8),(5033,1,9),(5485,1,10),(4658,1,11),(5886,1,12),(2219,2,2),(5361,2,3),(5002,2,4),(5865,2,5),(4773,2,6),(6472,2,7),(6009,2,8),(4936,2,9),(5045,2,10),(4934,2,11),(4880,2,12),(2433,3,3),(5037,3,4),(4806,3,5),(5162,3,6),(5155,3,7),(5269,3,8),(5372,3,9),(5240,3,10),(5619,3,11),(4789,3,12),(0x57df55,3,36),(0x22ee84,3,43),(0x259dc,3,44),(0xa1390,3,49),(0x3b8e74,3,56),(2396,4,4),(5529,4,5),(5097,4,6),(5638,4,7),(5236,4,8),(5665,4,9),(4725,4,10),(5602,4,11),(4922,4,12),(0x8bc43,4,54),(2098,5,5),(5666,5,6),(4325,5,7),(5176,5,8),(4917,5,9),(5454,5,10),(4937,5,11),(5243,5,12),(2772,6,6),(5703,6,7),(5737,6,8),(5166,6,9),(4674,6,10),(4539,6,11),(5303,6,12),(8139,6,54),(1856,7,7),(3848,7,8),(5127,7,9),(6153,7,10),(5366,7,11),(5886,7,12),(1713,8,8),(6090,8,9),(5439,8,10),(6174,8,11),(5948,8,12),(2303,9,9),(5542,9,10),(4849,9,11),(5215,9,12),(2399,10,10),(5537,10,11),(4479,10,12),(0x10b5f5,10,44),(2763,11,11),(4778,11,12),(0xc1a0a,11,35),(2337,12,12),(0xe383a,12,43),(0x10b7c3,12,48),(0x8a195,12,52),(0x20fe91,13,36),(0x34bd3,13,44),(0x8e807,13,51),(0x6a14c,13,55),(70405,15,54),(0x55766,16,46),(0x5a2bb,16,49),(32763,16,52),(0x18b64,16,53),(0x1e5d5,23,48),(0x547f1,24,54),(0x47597,27,54),(18553,29,40),(0x37c72,29,44),(0x2ae70,30,54),(0x376b8,31,54),(0x122636,34,49),(33400,34,53),(0x16d3bc,35,51),(0x1dfda6,35,55),(0x42090c,35,56),(0x4a9c16,36,43),(0x1346da,36,48),(0x1b3ec5,36,49),(0x148b2f,36,52),(0x678ac,36,53),(0xc8568,36,54),(35479,39,46),(32330,39,48),(16603,40,45),(42130,40,46),(69558,40,48),(7995,40,49),(15230,40,52),(55999,41,54),(0xd1f85,43,44),(0xc53da,43,45),(0x8a5e0,43,47),(27798,43,53),(0x33b55,43,54),(0x34c8a,43,55),(0x27ebb,44,44),(0x36fd3,44,45),(0x17d73d,44,48),(0x6eaf7,44,52),(0x23f32,45,54),(0x52a0a,45,56),(0x84558,47,54),(0xacca9,47,56),(0xf8599,48,49),(0x426b0,48,50),(85909,48,51),(0x1087c2,49,50),(0x1210ea,49,54),(0xa1cff,49,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(39,![40,-32,0,-22,23,-26,18,-16,28,-22,-6,-34,-2]),(31,![40,-11,16,0,-14,-4,-29,16,-13,-14,29,22,-10]),(1042,![34,6,13,-25,-23,-15,6,13,-3,25,-40,-2,-29]),(858,![18,0,-11,8,0,-8,-18,22,40,-22,7,-12,-12]),(21164,![0,2,-3,1,3,0,-3,-3,2,3,-1,4,-3]),(623,![18,-1,13,29,-28,-5,-24,20,-26,13,40,33,-13]),(56139,![0,2,0,-1,3,1,-3,-2,1,-4,2,-2,2]),(353,![31,-40,30,4,10,-25,9,-40,-29,1,21,8,16]),(1643,![11,-1,10,-21,-12,0,24,12,-11,-9,-11,-40,6]),(45075,![1,1,-3,-4,3,1,1,-3,-1,2,-2,1,-1]),(20,![5,40,14,-30,-32,-13,0,5,-19,-5,31,27,-8])]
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
theorem conclusion : AffineWireTree.Solves t2363 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2363

namespace W113Vega13.C00.N2364
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2364
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2364.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x6ea14,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c020538053605350a34053305300f2e052b041b020e040d0a0b1919]⟩,⟨2,16114,0x1001010111002,[.raw 2 0x1f7757f 23 0x13002233805370536192c012a14240a1f0a1d021b4113]⟩,⟨2,99892,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x35f5b,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013202]⟩,⟨2,29415,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13202012f020704]⟩,⟨2,11190,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,7026,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012e02]⟩,⟨2,95416,0x1102001011011,[.raw 2 0x17fdd75 8 0x137020136020704]⟩,⟨2,17623,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013402]⟩,⟨2,49166,0x110101210001,[.raw 2 0x35dddfd 27 0x463819362d30192b022902285a2402211220081d0a195f17013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2364.length) := [(6018,0,0),(12503,0,1),(11847,0,2),(12257,0,3),(13053,0,4),(12315,0,5),(12997,0,6),(12298,0,7),(12929,0,8),(13351,0,9),(12569,0,10),(12689,0,11),(12615,0,12),(6225,1,1),(12907,1,2),(13063,1,3),(11698,1,4),(12517,1,5),(12734,1,6),(13015,1,7),(12223,1,8),(12398,1,9),(12920,1,10),(12390,1,11),(12814,1,12),(6015,2,2),(12396,2,3),(12408,2,4),(12456,2,5),(13056,2,6),(13094,2,7),(12904,2,8),(12874,2,9),(12593,2,10),(11989,2,11),(12953,2,12),(5892,3,3),(13200,3,4),(12754,3,5),(12214,3,6),(12258,3,7),(12822,3,8),(12499,3,9),(11930,3,10),(12516,3,11),(12471,3,12),(0x2f73f,3,15),(0xa270f,3,24),(0x21416,3,40),(0x25d425,3,43),(0x5e63d,3,44),(6122,4,4),(12292,4,5),(12852,4,6),(12551,4,7),(12751,4,8),(12677,4,9),(13250,4,10),(12748,4,11),(12298,4,12),(6264,5,5),(12794,5,6),(12780,5,7),(12555,5,8),(12707,5,9),(12697,5,10),(12337,5,11),(12787,5,12),(5919,6,6),(12193,6,7),(12242,6,8),(12010,6,9),(12056,6,10),(12786,6,11),(12228,6,12),(6157,7,7),(11957,7,8),(12458,7,9),(12103,7,10),(12695,7,11),(12675,7,12),(64176,7,39),(0xfc56e,7,51),(0x3a1c6,7,55),(6042,8,8),(12503,8,9),(12494,8,10),(13124,8,11),(12316,8,12),(5904,9,9),(12417,9,10),(12585,9,11),(12167,9,12),(5966,10,10),(12726,10,11),(12338,10,12),(6205,11,11),(12378,11,12),(38446,11,54),(0xef93d,11,56),(6299,12,12),(0xa3528,12,52),(0x6c997,13,16),(0xae129,13,36),(19858,13,39),(0xc654e,13,44),(0x129c3a,14,48),(0x90c41,14,56),(0x49651,15,36),(0x20c0c,15,44),(77502,15,48),(0xa4d34,16,43),(0x108406,16,47),(0xa50f5,16,48),(0x1f725,16,53),(0x5f294,16,54),(78458,17,54),(10155,18,52),(67263,24,45),(0x781d6,24,52),(0x31f73,24,54),(0x99394,24,56),(0x578bd,27,54),(0x642b2,27,56),(19890,29,40),(55057,29,43),(0x50675,30,54),(34749,31,54),(0x9dc40,32,36),(0x5fe90,34,43),(0x1fc37,35,36),(0x269c44,36,43),(0x42452e,36,46),(0x3be877,36,48),(0x2352b2,36,49),(0x12bfa2,36,52),(0x28de3c,36,54),(74923,39,46),(467,39,52),(2638,39,54),(27283,40,43),(37667,40,46),(40324,40,48),(15203,40,49),(63128,40,52),(34104,40,53),(33916,40,56),(2935,42,48),(14278,42,54),(0xc8853,43,44),(0xe891b,43,45),(0xac040,43,47),(66091,43,54),(0xa9327,43,55),(0x8cf3a,44,44),(0xe6a77,44,48),(71739,45,49),(0xb722b,46,55),(97609,47,53),(0x813eb,48,48),(0x217ba2,48,49),(0x15a417,49,54),(0x93c0b,49,55),(0xaff55,50,52),(41399,51,51),(0x6c5cb,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(51445,![2,-1,1,-1,-3,0,1,2,1,3,-4,2,-2]),(59045,![0,4,-2,2,-1,1,-4,2,1,2,2,3,-2]),(589,![26,5,-14,-14,-1,3,-7,30,40,-39,1,-34,-15]),(100,![31,-28,25,40,-35,-5,-1,7,-16,-18,27,6,-7]),(1282,![33,-36,-28,4,40,-19,2,-34,27,13,12,28,-32]),(65,![22,12,32,-17,16,16,-40,-23,-21,-29,-28,15,-15])]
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
theorem conclusion : AffineWireTree.Solves t2364 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2364

namespace W113Vega13.C00.N2369
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2369
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2369.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x411adf37efbc7503e,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c0205380537053405330530142e052b061d040d1413]⟩,⟨2,0x4b700e8ac1befa80,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x2978a8c3bbce8d84,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012e02]⟩,⟨2,0x15f9a104d676344f2,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0xbba932144651211e,0x1001012110001,[.raw 2 0x1f775fd 10 0x1370132012e06012f02]⟩,⟨2,0x160a15c68522f9bc0,0x1001010201110,[.raw 2 0x1f77f57 12 0x1330201390135012e020a08]⟩,⟨2,0x3ee301d3c6ff885a,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13402012e0222020c06]⟩,⟨2,0x2c6cbcea344928358,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0x4ae3937cf74416d8,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x103efe7c88ee196c2,0x110101210001,[.raw 2 0x35dddfd 12 0x1390135012e020a08013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2369.length) := [(0x251051c00425f0a1c,13,13),(0x17cbb74e27ce82904,13,47),(0x1f06fcd5bf0972478,13,48),(0x1a0d93368771de780,13,57),(0xd69ad0227a7df788,14,14),(0x16c85e6af97bc0e,14,50),(0xb6b8b3e3b378800ba,14,54),(0x1d626ec25b15c0aa0,16,29),(0x370b21092f569b360,16,43),(0x23ae8a17bcc3518b2,16,48),(0x12032e6009ccbbda4,16,56),(0x205cb997312860636,18,48),(0x11f5f2f40353c76a6,18,56),(0x2f3ea446b3f806b44,20,34),(0x1d33ecc0e66b46ef6,20,52),(0x725fcf9e335e00e2,20,53),(0x32936d71839f74cbc,22,24),(0x2fc3cfaf5293ba510,22,29),(0xc8b8032fcfd5506,22,54),(0x2b307a26106792dec,22,55),(0x2f472187cbb3be8a4,22,56),(0x40e7974e924b43148,24,34),(0xa185e080493bef88c,24,36),(0x8ea73f1511d4a5454,24,53),(0x11dbff7a668ef5490,25,29),(0x130a02fe2aa49f028,25,55),(0x2e6dede4b793601f8,26,53),(0x509e5512e072b0f0,28,53),(0x144ea14a6cd0b5aa,28,56),(0x20f058820310859a,29,40),(0x154c5b53635151c,29,41),(0x1e74f965debf47226,29,45),(0x6483b6717044dce0,29,48),(0xb24dbe5117c3eab56,29,53),(0x588eb228a1c64e8c0,29,57),(0xd033267e838535dc,31,34),(0xae014a7eeb6d31c28,31,36),(0x58bc005387bb6eea,31,56),(0xc0a4f57863b4d962,32,47),(0x247e015f0c9f22872,32,54),(0x5d37f8b454441b154,32,57),(0x3d1cbe4ae42f105a6,33,47),(0x170a214f5604c3f28,33,53),(0x3f75d3bde60dbf6a,33,57),(0x1497e5ee419a306a4,34,55),(0x9a37daea1916c9e34,35,54),(0xa09c29a45bf88dfea,36,43),(0xb85a51bdc1f73f288,36,52),(0xcd8a6f5207809e2e,39,46),(0xc50290e0126e64c8,39,53),(0x9922bda72ca03136,39,56),(0x25cd714428e526a,40,40),(0x5a6c9954febbf581,40,43),(0x1223bb7b6b4ce5221,40,46),(0x77a4b614804ca51f,40,50),(0x241b5dfdeae4649f,40,52),(0x4534b86ca74b6649,40,56),(0x11499c7190a11ef8d,43,44),(0x5d54d2f04999e5e54,43,50),(0x5b5e07aa2845f167a,43,53),(0x1a6b57a828018609d,43,57),(0x113d45d1d9a4393bac,44,44),(0xe8a3b68af8cece1a4,44,47),(0x945355dff0fcff3b5,44,48),(0x4b250dbd336341394,44,50),(0x4da59c6c6b904649,45,45),(0x4ea32e9c985e73434,45,51),(0xa12871471eaaeacf9,46,54),(0xc631163eea1c68aa3,46,57),(0x2520cd5d1f2b7fa84,47,54),(0x54b62e1acdaa421e6,47,56),(0xfccc232597770d801,48,57),(0xec5d7bfb76a91da88,49,57),(0x16dc2bce21b321630,50,54),(0xd0fdaef3d6db74d5,50,57),(0xbf7ab9fe0280184c8,51,51),(0x6877177ae511f5466,51,54),(0x370dc9e3c9f24e864,51,55),(0x87ddfc3ce07444eb9,52,53),(0x1f4d665244d9620eb,52,56),(0x92ca03aae52f2b140,53,56),(0x680a7bad0f98cc699,56,57)]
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
theorem conclusion : AffineWireTree.Solves t2369 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2369

namespace W113Vega13.C00.N2371
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2371
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2371.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2bc896e0264d5e13ad638,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0x46ae2c38ef4615da3c08,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13702012e02]⟩,⟨2,0xb90d0daa5d18deb96518,0x1001102110001,[.raw 2 0x1f5f5fd 25 0x5360f320a24021d021b021702140212141101390130012f06]⟩,⟨2,0x586ee77163761899155d0,0x1000100121100,[.raw 2 0x1fdf75f 15 0x12c021e39053001280c1d0a1a1e0b]⟩,⟨2,0x7bb8b45e9fe962d10988,0x1001010211001,[.raw 2 0x1f77d7d 37 0x1300201913901913603863501f52f5a2d2d2b0d2a24212420241e4c1d01ae16121004e71b]⟩,⟨2,0x61a9cce7f000c51c48c0,0x1001010121001,[.raw 2 0x1f7777d 35 0x1300208b33905ee3602c52d04290427112603d62103ae1d281a0182180182100ea117]⟩,⟨2,0x151883fc13009dbca8d20,0x110121000110,[.raw 2 0x35ddfd7 25 0x1af3932376436022903273c1f1e1d0a1b0a1801fa13013002]⟩,⟨2,0x181292629aec0b3ec4cf8,0x110101200110,[.raw 2 0x35ddfd7 37 0x1913901913603863501f52f5a2d2d2b0d2a24212420241e4c1d01ae16121004e71b013002]⟩,⟨2,0xae9df744671d9f458ad8,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13402012e0222020c06]⟩,⟨2,0x2371042f03980f72dd38,0x1001012110001,[.raw 2 0x1f775fd 25 0xa3905361e3214310a30142e0128021b0a190a175015012f02]⟩,⟨2,0x2451fa41cfcb27a4bf68,0x110102001110,[.raw 2 0x35dff57 25 0x12f020a3905361e3214310a30142e0128021b0a190a175015]⟩,⟨2,0x2f403e0b42272ffec87d0,0x1001010201110,[.raw 2 0x1f77f57 27 0x133020a3a0f380a360f3514320530282e3c241422081d0c1c3717]⟩,⟨2,0x156bafb5d3378b582b4b0,0x110101210001,[.raw 2 0x35dddfd 27 0xa3a0f380a360f3514320530282e3c241422081d0c1c3717013302]⟩,⟨2,0x23fd03d54f14086581e0,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013402]⟩,⟨2,0x6ff5ce86775563bada20,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013402]⟩,⟨2,0x398aa2192aee9b032710,0x110110201110,[.raw 2 0x35d7f57 31 0x14390f380a370a33192b5a22121f0c1e0a1d021b021a04140c10641b013202]⟩,⟨2,0x10e99f34749f79c59148,0x1101210011,[.raw 2 0x3f5ddf5 27 0x536053505340533021f041d021902160a000a13013a0139013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2371.length) := [(0x88827da4772c37fe53f00,12,13),(0x21e3d5e051de635d346f0,13,13),(0x2555f7c2837032383d688,13,47),(0x9b881257bfb30cb6431c,14,29),(0x2914061fbf7c81a9f630,14,50),(0x6c2e12f61a5b001ff5ae0,14,54),(0xa2edd1dcee29f301bff30,14,58),(0x5338494564f0db9541858,16,43),(0x124594b69330943486e00,16,48),(0x26245c897d8ba87bc42b8,17,54),(0x223c4095ea2c619cb9048,18,48),(0x1a83702880d4fcc6c9d70,18,53),(0x4235ec4969f1b68124c20,18,54),(0x1473aef5ca20b3ba38178,18,56),(0x8400e003d7260430efdb8,18,57),(0x177b57e6e3058b1b39eee,19,29),(0x57ea9afd6c04ebbc4f170,20,34),(0x1b15e65d666fde756c4c8,20,52),(0x5b6050ec52eedc5929458,20,57),(0x1d03d8b6c84b15c4958b0,21,54),(0xabbb3f88efac5c49c690,22,27),(0x323c22f99c806070330,22,40),(0x60fc132b6b4490c91bf8,22,53),(0x4aa6a84273e17c7d5fd68,22,54),(0xaf304fe020462e637ceb8,22,55),(0xee690418b506b51b890c0,24,34),(0x7f62993906c56ea1247d0,24,53),(0x2b6b7445a9629321cc1d0,25,29),(0x15a7183743cdcbd356560,25,58),(0x10fd62e8a457b40455c40,26,58),(0x1bca933d56241ea276e70,27,36),(0x40e633eb7e3905463e0,27,40),(0x2ee2cbaa960dbfea6b78,27,58),(0x3f6818de5fc1e4d11aa60,28,29),(0x71079717d8451d5d1620,28,53),(0xe3c85d214351509f17340,28,58),(0x8210708652c6fdd26cf2,29,30),(0x29d929da0b5ab569ac6f8,29,35),(0x36233b69eae3d8138368,29,39),(0x358032e6beaf5321ea13,29,40),(0x21d8e4a49ae625e52335,29,41),(0x94c482ec818755253cf,29,42),(0x5efd507541911aa5e29cd,29,53),(0xbcba329fb785c5185a88e,29,57),(0xd8f8e4a7ff724f84fba50,31,36),(0x9cb03814a62c725e48d90,32,36),(0x105f9e3b33c1e3f5cab80,32,58),(0xae1b93c7a90ed27b1a60,33,36),(0x1aef71a47c054a1010a80,33,47),(0x1ba1a0c121e4461d7688,34,39),(0x2a679b1c1b6f67e3f0158,36,38),(0x5a182d5f867c36c88d710,36,43),(0x25ce3d07a91a6b55778,39,53),(0x18f7bbfa2704ebf6f50e4,39,57),(0x4a11eec37c7b555dc4,40,40),(0xac1239103e65e2cda2b0,40,46),(0x1011574bacb528918872c,40,48),(0x73a29644c2f9ffb782f4,40,50),(0x15b3a12b851739fa01930,40,52),(0x817f6c4e10fdbc66e050,40,57),(0xa9fca85d9d5978575f0,42,54),(0x196303faae7f9066a664,42,57),(0x4dffc54619b0b60bfc0,42,58),(0x791ad48f930039291a4a8,43,44),(0x390c98b6216a658675c40,43,45),(0xc1a72c273d9d5dd407d4,43,55),(0xb0dd795a2898ec4867874,44,44),(0x10ef2ae0c5b696ed33dc5c,44,47),(0x15b0b65764bbf167b5e06c,45,51),(0x216333e1c026fb1a4c144,49,58),(0x2c28a31feeba44b721914,50,54),(0x13c319c7b4bf302ee5a08,51,54),(0x85e23ddf032f29c287c,51,56),(0x7dd585438990895c1bc1c,52,52),(0x6cd19ca4140144e8d9ec4,52,53)]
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
theorem conclusion : AffineWireTree.Solves t2371 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2371

namespace W113Vega13.C00.N2373
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2373
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2373.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x12a229cfc762d99cf2,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0xc8ac6e3c0803a33d8,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012e02]⟩,⟨2,0x3945824a001439076,0x100100111200,[.raw 2 0x37df57f 23 0x12b020a3b0a3a0532052f052c021d0216060e140c0f13]⟩,⟨2,0x14fceb3f95740f7a3a,0x1000100121100,[.raw 2 0x1fdf75f 15 0x12c021e39053001280c1d0a1a1e0b]⟩,⟨2,0x915781cc5275875ce,0x1000100111200,[.raw 2 0x1fdf57f 19 0x12c02053a0539052b021c021b0216040e0f0f]⟩,⟨2,0x1e440ef8d2d148f4dc,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13b020132020b020106]⟩,⟨2,0x66d91e76fb536743e,0x1001010201110,[.raw 2 0x1f77f57 31 0x13302053b0a360a350a32052f0f2e01280a240a2314220421061d02161e1b]⟩,⟨2,0x50ecf5438472eec56,0x10120101100,[.raw 2 0x3ddf75f 10 0x13b02013a020c020b06]⟩,⟨2,0x2a8ea70fb8551a18,0x1001102110001,[.raw 2 0x1f5f5fd 23 0x5360f320a24021d021b02170214021214110139020304]⟩,⟨2,0xbfc752e266f449f62,0x1001010121001,[.raw 2 0x1f7777d 35 0x1300208b33905ee3602c52d04291127042603d62103ae1d281a01821801820f0ea117]⟩,⟨2,0x1131b0bc34836df58,0x110101001211,[.raw 2 0x35ddf75 8 0x12f020004013102]⟩,⟨2,0x3b3608514643b622,0x1001012110001,[.raw 2 0x1f775fd 31 0x193a3239193601fa3201c831323001c82e012a092850195a1705bc17012f02]⟩,⟨2,0x554755fef69a439f4,0x100100121100,[.raw 2 0x37df75f 29 0x12b020a3a0a3805360532052f0a24021f021d0216020e020d0a0c0f19]⟩,⟨2,0x30deda84a77fb2b2,0x100101210001,[.raw 2 0x37dddfd 31 0x1350200040a391e38143314310f2f0a2d01270621041d1816041404106419]⟩,⟨2,0x8da527f0841446c9c,0x110101210001,[.raw 2 0x35dddfd 31 0x53b0a360a350a32052f0f2e01280a240a2314220421061d02161e1b013302]⟩,⟨2,0x7ded9eb01d79748f0,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1390222020c060134020004]⟩,⟨2,0xa0059ba1e6346aa60,0x1001010110200,[.raw 2 0x1f775ff 8 0x13102012f020004]⟩,⟨2,0x4c426a05032cfe7d6,0x1001010110021,[.raw 2 0x1f775fd 10 0x13a0222020c06012f02]⟩,⟨2,0xee8f1d0ac0a483a8,0x1101021010011,[.raw 2 0x177ddf5 10 0x13a020c020b06013b02]⟩,⟨2,0x19934c8974e4ac48c,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013402]⟩,⟨2,0x895a2f6ad1a262c4,0x10110201110,[.raw 2 0x3dd7f57 10 0x13b0201040132020b04]⟩,⟨2,0x57c4d7422764c1716,0x110112001110,[.raw 2 0x35d7f57 19 0x193a053905371e2f01270c1f0a0f3c0f013202]⟩,⟨2,0x69a3777c40905d85a,0x1011012000111,[.raw 2 0x1d77fd5 25 0xa3b0a3a0532052f052c021d0216060e140c0f130135020304]⟩,⟨2,0x121809bdd651c8dd4,0x1101001210011,[.raw 2 0x177ddf5 10 0x132020b020106013b02]⟩,⟨2,0x19dbc2943982175ea,0x111011020011,[.raw 2 0x3575ff5 15 0x1e39053001280c1d0a1a1e0b012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2373.length) := [(0x949ea692c3a6e6f164,3,16),(0x18ad6938a0a360b9a8,3,40),(0x4f88958d8cc523b5f2,13,48),(0x148ab969ab756789a4,14,14),(0x1cc500a431a1f59840,14,16),(0xd170a06a6b924d12,14,40),(0x856b456544bd3bf4,16,22),(0xea7163468fd7af1f0,16,29),(0x2f584981fdbd6a436c,16,43),(0x1191708413881304c4,16,44),(0xd1a8e3879862c19fe,16,48),(0x19e52e5b31c349161e,17,54),(0x3d93f7d88db62596cc,18,43),(0x297d2caee2ba6ac1a0,18,44),(0x34974e1b419f7c7a2,18,48),(0x42b6141dcd251d33c4,18,50),(0x2c45a942ab78748bec,18,53),(0x417336bd6d2d17fc3a,18,58),(0x626bf9fcfa859ae62,19,43),(0xa0c5edc0f49dc71a8,19,51),(0x42051dca8d327e916,20,47),(0x3d0f331e73ae99d30,21,54),(0x8e593d29c7fc1a2d0,22,24),(0x1103b6b5916fd69814,22,31),(0x193f56ff25ce67d98,22,43),(0x331f3bf4a6bd0eec8c,22,54),(0x19d3ba69e48010c860,22,55),(0x576c01f01b497acbcc,24,34),(0x16373bcf0df4a38ea,24,48),(0x23a7eb683c29d3701e,25,51),(0x1fa3edeef7e821d77c,26,36),(0x1e102ee76a77a4bc0,26,54),(0x1eb64a9261e781485e,27,50),(0x7da9d6ffcbb1ec204,28,29),(0x1c747d2dc313fe9f4,29,30),(0x3be6f29bcd85be38a0,29,34),(0x1c59590a02d64127a4,29,35),(0xf54a7b1af7cde6ca,29,40),(0xe61c1458e8bbb5f4,29,41),(0xb38fbe6169bd4cd6,29,42),(0xd886bf8f5826efe48,29,46),(0x25efe6816addb5a660,29,53),(0x205d5e1c2129d9a8cc,29,57),(0x64299038ff4931b60,31,47),(0x11ae0181c155b5d8cc,32,54),(0x19ef5a843b5a273d00,33,36),(0x3bb9944ec9d68a5a34,33,44),(0x2b2b8f9dab170b532e,33,47),(0x23153c4b8bcca721ce,33,55),(0x1199deed90dc84aed30,35,55),(0x222879d5d4006d2a18,36,52),(0x26e657ad7d3e701d9,38,54),(0xcc9a644ba7256246,39,47),(0x110bbcd48c46adb3f,39,59),(0x264643e1605774b64,40,47),(0x5da39f61904ac5459,40,59),(0x6c22ae24e30d3c958b,43,51),(0xfa6966c5dcac734a5,44,44),(0x544b3d6b98a7284460,45,51),(0x59580136b4aedaec78,45,55),(0x2c3aac63ebcee7c68e,50,55),(0x65764d36952aba9bf3,51,51),(0x3fb65d57745592026a,51,53),(0x31eb7cbbc4dd9c132b,52,59),(0x44bec6fde45e44ea25,55,56),(0x89243c6e1a49060aca,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2373 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2373

namespace W113Vega13.C00.N2375
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2375
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2375.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x1b6a5a44e160db088123c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x13c800800b58aa7d68e6dc,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13702012e02]⟩,⟨2,0xc2508c30b3f440dec2bc2,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012e02]⟩,⟨2,0x7aed53710177117274706,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013c02]⟩,⟨2,0x76a837e2b78acf8a695fc,0x1001010101120,[.raw 2 0x1f7775f 31 0x13302233c0f3b053a19390a36052d3c241e220221101d041906160210411b]⟩,⟨2,0x3eb0bddbdd94b27867a7c,0x110101021001,[.raw 2 0x35ddf7d 28 0x13c02053a37391e361e3341311e2d0129181d221a0a180e10019617]⟩,⟨2,0x19e7064fe077238981ba86,0x110101010021,[.raw 2 0x35dddfd 31 0x233c0f3b053a19390a36052d3c241e220221101d041906160210411b013302]⟩,⟨2,0x5133af698d41f13a67fa0,0x110101012001,[.raw 2 0x35dddfd 6 0x13c02013302]⟩,⟨2,0x8485ce3b12f0b305eed84,0x1001102110001,[.raw 2 0x1f5f5fd 25 0x5360f320a24021d021b0217021402121411013c0139013306]⟩,⟨2,0x425e75eaba537c157b278,0x101101210000,[.raw 2 0x375ddff 23 0x135020904013c013b02390130012c0624022302160411]⟩,⟨2,0xc56683d226bde55fa663e,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0x4e70ba835ad209dc845ca,0x1001020111001,[.raw 2 0x1f7f57d 25 0x1300201af393236022903276424281f1e1d0a1b1e1801fa13]⟩,⟨2,0x18925a0d0272dfadecb44,0x1001010121001,[.raw 2 0x1f7777d 35 0x1300208b33905ee3602c52d04291127042603d62103ae1d281a01821801820f0ea117]⟩,⟨2,0x145488e52f60b4be5407e8,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c02053a1939052b01280a1d081a0216020d1e11]⟩,⟨2,0xdb451fc60160a68fc7788,0x100101210001,[.raw 2 0x37dddfd 31 0x1350200040a3b14391e380a330a31052f0a2d0a2b0127062118160c146419]⟩,⟨2,0x3fc9c3f1b486160aaab44,0x110121000110,[.raw 2 0x35ddfd7 25 0x1af393236022903276424281f1e1d0a1b1e1801fa13013002]⟩,⟨2,0x50ebc828143f040c2cdf4,0x1001010120110,[.raw 2 0x1f777d7 28 0x53a37391e361e3341311e2d0129181d221a0a180e10019617013c02]⟩,⟨2,0x2070724b7d8371a3c0aee,0x110101001211,[.raw 2 0x35ddf75 8 0x12f020004013102]⟩,⟨2,0x688751fb950ba216f1f04,0x1101001020011,[.raw 2 0x177dff5 27 0x13b02053c053a05390f380f360534052b0a22061f021b02160f17]⟩,⟨2,0xd3450f32fa17edf23fe56,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020c04]⟩,⟨2,0x5060169f8e4dfd096b8ca,0x110101020011,[.raw 2 0x35ddff5 35 0x233c0f3b053a19390a36052d3c241e220221101d041906160210411b013c0133013106]⟩,⟨2,0x5363efa12bf23d18e9032,0x1001010110200,[.raw 2 0x1f775ff 8 0x13102012f020004]⟩,⟨2,0x35ffea8f7b0a3b42a5c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x56d68ff1ee9025f6bc7ce,0x110110201110,[.raw 2 0x35d7f57 33 0x2d3a19392d385a2b012701be22261f1a1e121d081b08160a142c1001fa1b013202]⟩,⟨2,0x9cc2c326314154af9f398,0x10110121100,[.raw 2 0x3dd775f 27 0x53c053a05390f380f360534052b0a22061f021b02160f17013b02]⟩,⟨2,0xed28702162e71c3c869c6,0x1010010201111,[.raw 2 0x1df7f55 23 0x13c013b02390130012c06240223021604110135020904]⟩,⟨2,0x569df9d840fd38608be0,0x111011020011,[.raw 2 0x3575ff5 21 0x53a1939052b01280a1d081a0216020d1e11012c02]⟩,⟨2,0x2c2a60a65b49c91f2db28,0x110001020111,[.raw 2 0x35fdfd5 31 0x83c063b023a0a39073602320231032e042b04230221021d04160e1b013702]⟩,⟨2,0x129e0f9a25df7fc3de664,0x11011020011,[.raw 2 0x3d75ff5 25 0x53c0f3a05390a380536021f041d021602151413012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2375.length) := [(0x12b15cd7886a55d2bc85a,9,42),(0x5b073f25c03609d886994,13,31),(0x11d93a5fbe0f7b20397964,13,36),(0x8f8f93f3af25806e14acc,13,43),(0x249aa9d7e54e90a8df796c,14,22),(0x1557967f8e232147d09afc,14,34),(0x152bb94fb84881efd6d1e6,14,46),(0x2ad67cf22243febb358cc6,14,48),(0x2fa4911d73ff774af4ecc,15,31),(0x27d1137d6aaf1c5a8103c,15,43),(0x6c5bef376d01d0acbedcc,15,48),(0x825f96b4a8290c8a2e640,16,26),(0xfb6a0a7e244a3993535c8,16,33),(0x18a5fbc3c3e21a1772d6ca,16,43),(0x22a2fcce72dd377ac7924,16,59),(0x1b24ae7fb1168700632d6c,17,43),(0x1b52aae3b9b8f2ef744c34,17,54),(0x171d0ad1694426df2652a0,18,43),(0x32657700e1d24132824826,18,50),(0x65dce09a00a4c71e377e2a,18,53),(0x475f6940dad7b87d4f5d88,18,56),(0x2bbd86c5e04e57c739ebe8,18,57),(0x395865d07f91879e7bdb68,20,34),(0x2d71d3f373cd29bc3d416c,20,56),(0x9984fc05f41afee0db330,23,29),(0x2911ca922ff9cf81b0accc,24,34),(0xc85aa659361bfc78d34,24,40),(0x4238d367e25ef0de9e7f20,24,53),(0x312438380aef385d91704e,25,55),(0x2713ac302fde0d7b5d174c,26,48),(0xac582f786c45c43718bc8,26,54),(0x9169438b827c6ce53aca,27,40),(0x492d5ba0c5003dfde5c888,27,53),(0x1849a2d5cf85c4f689f856,27,54),(0x1b783502a8292dd473f282,27,56),(0x88af808cb5ab05b4ef5d16,27,57),(0x280bd915e4cdf6e29228,27,58),(0x4aabd9d29e53b7b97331a,28,54),(0x9fe202f533709d7709974,29,29),(0x105411b783ed3ca54898c,29,41),(0x14c855b4dc67d1241a53e,29,42),(0x939ab2ce557d000e71af8,29,53),(0x3d10423937c99e0a519a6,29,58),(0x889825025f3401231991a,31,54),(0x36c30d5dbef08e3a206f0c,31,60),(0x3b97f21c1edbddd04c6faa,32,55),(0x3b00ea65e4dd4a0aef9e38,33,36),(0x3e441a6d153147c1944d1a,33,54),(0x41ac740d3afb4ded04084a,33,60),(0x12b2f81ff7a1b5d166e06,36,38),(0x33b0a283d69741117f2ef,38,54),(0x6bfbedec8e1ce10021678,39,47),(0x31228a4f850968cb4ec15,39,51),(0x2428c160fb37a6f4f063a,39,54),(0x28d57ab3ca67e4f331ab,40,48),(0x7d42204ac407c5a6492ed,40,60),(0x12bee4af66791899a1cb,41,55),(0x658e90bc86c91b31f5ef,42,48),(0xd523db73b6447529c15fc,43,59),(0x148c3294362646f3c9d1e3,47,53),(0x4d83f4eec39ccceecc3979,55,56),(0xd8a63ff0eeb268304e10bc,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2375 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2375

namespace W113Vega13.C00.N2377
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2377
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2377.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x7558aa25727930d7d5f850,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1370132012f06012e02]⟩,⟨2,0x663df2b94e65f01e53b3d2,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0xb603798b7a572498f8fc8,0x1001012110001,[.raw 2 0x1f775fd 28 0x53c053a053905363232283105302d2e022810191217018c17012f02]⟩,⟨2,0x1627a492c92011c47ddae82,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c02053a1939052b01280a1d081a0216020d1e11]⟩,⟨2,0xb94b9c2bbede5a176846a,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13402012e0222020c06]⟩,⟨2,0xef5caad73339ca87c4b856,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0xb16a6ff5ac5b4acd9e6fa,0x1001010211001,[.raw 2 0x1f77d7d 37 0x1300201913901913603863501f52f5a2d2d2b0d2a24212420241e4c1d01ae16121004e71b]⟩,⟨2,0x7a12728eb4f780d2b585b4,0x1001010110021,[.raw 2 0x1f775fd 29 0xa3c233b3c3a053819361e3001291e2450220c160810020d6419012f02]⟩,⟨2,0x356ae41fd04779150408e2,0x100101211000,[.raw 2 0x37ddd7f 33 0x13502030402933602933102932e0e2a0b29018c1d1e1a03d6161e151e0f09e215]⟩,⟨2,0x55d0e8efd97ccec61268f8,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0xd67bd19caf9b03c848ae2c,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13c020135020a0203020008]⟩,⟨2,0x512a2980f476021d4c5cc4,0x110101211001,[.raw 2 0x35ddd7d 12 0x135020a0203020008013c02]⟩,⟨2,0x7109bd7a5d7c8c080af0ca,0x100101211001,[.raw 2 0x37ddd7d 30 0x1350203020006643c64394b386436012a012902270126281d461601fa15]⟩,⟨2,0x50c9fd1bcaca5dbb24fd40,0x110101020110,[.raw 2 0x35ddfd7 35 0x8b33905ee3602c52d04290427112603d62103ae1d281a0182180182100ea117013002]⟩,⟨2,0x4ae6e2c989e7c96ecbfafe,0x1001010110200,[.raw 2 0x1f775ff 8 0x13102012f020004]⟩,⟨2,0x26204415504531ba66f32a,0x100100121100,[.raw 2 0x37df75f 25 0x12b020a3a0a380532052f052c1424021d0216040e020d0f15]⟩,⟨2,0x3eed5429374b2ce72e5c12,0x1001002110001,[.raw 2 0x1f7f5fd 17 0x132021e391e37052f01270a210c1f3c0d]⟩,⟨2,0x107753934b3b0465f2bc86,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1390222020c060134020004]⟩,⟨2,0x1cfab054072aac95cd129e,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2377.length) := [(0x405e384a5e2ae6ccf33be8,13,29),(0x187df5cf75e862c035e6a70,13,59),(0xec608106e56aca48e3728,14,14),(0x1698c8de01cf6ba820d674,14,40),(0x213a6097a1dbc78069a5b0e,14,54),(0x2986b19d20d1cc720fe594,15,47),(0x6e7a94ad22f69a0c972256,15,59),(0x1356d03954e76fb8f2657e6,16,47),(0x30ff579994dea0268d612e,16,61),(0xc7565b747e4786d5401798,18,54),(0x11f9f90ad2ccbc6f8449f16,18,56),(0xf15bc411cfa1f0a3b217e4,20,34),(0x2041c5e7640ff61232ba668,20,53),(0x225b3de8b246175ffbd2014,20,56),(0x4deb6444416c99cb1e75b8,20,57),(0x13ea325054f515e374e7c2e,20,58),(0x108b6a9101ad28e4b07ecb2,21,54),(0x1dd24229542fe7da83f11b4,22,24),(0xbe82274e6b62cd97a35ae4,22,29),(0x135ea30c94d2d6faed2bdde,22,54),(0x30d654b1841cf3cf9641214,22,56),(0x178743c0cae2e0b77f5fac4,24,34),(0x148c2a5c827538971c0f158,24,36),(0x362d8c10e742a9c87c7ff76,24,53),(0x1724415f64234d54f00514,25,54),(0x4f29e81b19febddd786c36,25,58),(0xd330f9aee18fb7a0d63884,26,36),(0x56eb9ef1da0941d75a6a5c,26,48),(0x10d4da00a1ffdf72888f3ea,26,54),(0x2da93354fd77d85062bf68,26,56),(0x38acdc9cf3770fbaf7dba34,26,61),(0x1d929160540affa3bfb6a2c,27,36),(0x468f17aa1e145bc5e9b79c,28,29),(0x8a1a970b836824916a70c,28,40),(0x46463256c34b90311d94c0,29,30),(0x2d19302a88ad0f7e1d9c58c,29,35),(0x1dd44726e02623ff812a16,29,40),(0x1469f438e99e04c9c315e6,29,41),(0x3aa08ead5b3d76f79366ba,29,46),(0x271fb5e31d008dc8b839e02,29,57),(0xa8a6f6e8d0f758da93a37c,31,31),(0x75bd3d66ac8000caf9be78,32,44),(0x232ea51187cacd8e335279e,32,54),(0x36b2cd56113ff09db09a14,32,59),(0x1f1d1d50299553409f61850,32,61),(0x1494caf4f9e07d802c1c986,33,44),(0x11fe9e5ff78c43d6ee0b838,33,54),(0x985fe5aa800f931bc820a0,36,38),(0xadd5bfae30b0ecc4559a4,38,59),(0x335f23bb7de981c206ac2b,39,47),(0x369c3b000e5d944f80ba71,39,56),(0x14907b65a854b618d2812f,39,57),(0x693538ad541a06ab74c0d,39,58),(0x40eb3757b3d9e0e123c97,40,40),(0x784021abd3d665ac0ead93,40,43),(0x4fe980621d227369949127,40,48),(0x3d5b5bc4ba84c47b43e2c9,40,50),(0x4e70aec218361055694955,40,57),(0x159433550a2e0c12f8909d,40,58),(0xde73b448906cdeff00009,41,48),(0xa6a78f14dda14b8d6d6e2,41,58),(0x1c4bbd997aa5dec05c0cd,42,57),(0x1078a4a7650a4d1efd2a1ae,43,61),(0x5a576494272a138a46a74b,45,45),(0x17e101a8dd37ecf0e55e224,45,56),(0xf3152d968ba179fc1bbfd2,45,58),(0x162fec0b65a61ab0921fefe,45,61),(0x6e46d1cb2658ad2ae75722,52,52),(0x5a7bbe4ebe8bcd8225a07e2,52,53),(0x282e35d42e840e0b1e3206,52,58),(0x5b2a251fe1de632c6b79ba,53,55),(0x1f2be8750fe6f92d12e3f8f,59,59),(0x51e6a7414b02585d007967a,60,60)]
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
theorem conclusion : AffineWireTree.Solves t2377 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2377

namespace W113Vega13.C00.N2378
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2378
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2378.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xdd34097e341fca2,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1370132012f06012e02]⟩,⟨2,0x42faa2acbf2f610,0x1101211001,[.raw 2 0x3f5dd7d 12 0x13402000401390222020c06]⟩,⟨2,0x54c87463041581c,0x1001010121001,[.raw 2 0x1f7777d 35 0x1300208b33905ee3602c52d04290427112603d62103ae1d281a0182180182100ea117]⟩,⟨2,0xbf54d13dd377dc,0x1001010110021,[.raw 2 0x1f775fd 31 0x53d0a3c233b373a053819362330012914244622021d0a160a105f1b012f02]⟩,⟨2,0x8912600539ce790,0x100101210001,[.raw 2 0x37dddfd 19 0x1350200041e3c1e38052f01270a210c163c0d]⟩,⟨2,0xfe71c9dfbdfa14,0x100101211001,[.raw 2 0x37ddd7d 30 0x1350203020006643c64394b386436012a012902270126281d461601fa15]⟩,⟨2,0x105130a9a974c27a,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c02053a1939052b01280a1d081a0216020d1e11]⟩,⟨2,0xa38b9f35db2355c,0x1000100111200,[.raw 2 0x1fdf57f 19 0x12c02053a0539052b021c021b0216040e0f0f]⟩,⟨2,0x53cae1489af9ed8,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x2235f3e6c6c54ba,0x1011010200110,[.raw 2 0x1d77fd7 30 0x643c64394b386436012a012902270126281d461601fa1501350203020006]⟩,⟨2,0x1586912ff58b55b8,0x1101001010021,[.raw 2 0x177ddfd 12 0x13b02013d0137012f022208]⟩,⟨2,0x8a763f7989b408,0x111101020011,[.raw 2 0x355dff5 26 0x12a01290128012701261421461d141a01af1101390130012c06]⟩,⟨2,0x410b1ce1e12405a,0x10110101120,[.raw 2 0x3dd775f 12 0x13d0137012f022208013b02]⟩,⟨2,0x1791ba1997b5ea0,0x1010010201111,[.raw 2 0x1df7f55 14 0x13d0222020c0203080135020904]⟩,⟨2,0x86b63f986ace1a6,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2378.length) := [(0xaccada708669430,3,15),(0x4efdfed1af691b4,3,33),(0x183ca16971ac078,3,40),(0xad62f968c451acf2,11,59),(0x5e7bc7efe0003ca6,12,56),(0xb76c715cc97dab02,12,59),(0xf40be9dc9f3555a,13,48),(0x120956cf1824da66,14,48),(0x17980caaf3fb59dc,14,54),(0x7b039ae9c23e38a,14,59),(0x6ffc9853205adc0,15,44),(0x1b8bc70831c48f4,16,16),(0x663d0652f596806,16,29),(0x3fb9e6e9e5c1084,16,36),(0x3049eca39d23f12,16,43),(0x1f54ec73bf717cba,16,47),(0x54b87af7efbf9496,16,48),(0x5cbbbad8ddf82e36,18,43),(0x36b74645dab38d88,18,52),(0x1c70c8209286aef4,18,53),(0x12b187037db5b046,18,56),(0xf7b52beaaf67ce6,18,58),(0x6b68b2bf46eb8f7a,18,61),(0x1c78a30e3f0ecec,20,20),(0x1cb0a4ff3a4690b4,20,34),(0x1ddd1940a3a00878,20,52),(0x571f81534f82970,22,22),(0x970ab708239ea14,22,36),(0x2d57711f17bc132c,22,44),(0x7e6e6ab58d92d52,22,48),(0x1722b5b9a344128a,22,54),(0x3434057712bbb24a,22,55),(0x355127ea7803514,24,34),(0x7792457055729e2,24,54),(0x21a9cede1ab354d8,27,34),(0x92dee12721648f2,27,53),(0x26df29f1316bb96,27,54),(0x20b54bcfb6e49326,27,61),(0x602c45849fd6a6a,28,29),(0x8ab282fb9b5ec02,29,33),(0x13a9704fad7ef6e2,29,35),(0x2590f0f4c949ca7,29,40),(0x4136f2cc7d0214,29,41),(0x1a87388db8f00995,29,45),(0xd32e96c1bc15d12,29,48),(0xdd6df72a5cc2fa5,29,53),(0x27243b4a9921cf4,29,56),(0x2e6e3a3d515fb657,29,59),(0x55569788b44fffbc,31,36),(0xb164bd52bc383a,31,40),(0x46e5594bbd23346,32,47),(0x144b81fa7a60e72,33,47),(0x9ca1a0615458a2c,34,39),(0xa470da908ca3e0,34,40),(0x7fbf8069623760,36,40),(0x11c7b8209976f6db2,36,43),(0xa4971fce29ff02,38,47),(0x10683b67e1af085,38,54),(0x264cc75204dae2c,39,47),(0x32584e19cee8371,40,43),(0xa0333efda3a5029,40,48),(0x2205a85e315e9e26,43,43),(0xb1a9efe6eddfc80,43,53),(0x444cfad84d773e93,43,54),(0x507333f6e636bba7,44,44),(0x351b8dfccd8f9eab,44,48),(0x766a1d8afed943d3,44,56),(0xe82ee98690f5c8c9,44,59),(0x12dcb306fd109dec,45,55),(0xe730fd0966e86d10,48,59),(0x3327bd35e5093c37,52,55),(0x64823833cb7c1870,53,55),(0x22ebb85f1acc9ecc,55,56),(0x5e010215ce72f1ab,55,61)]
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
theorem conclusion : AffineWireTree.Solves t2378 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2378

namespace W113Vega13.C00.N2379
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2379
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2379.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x16bc3d82,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x9f10f61,0x110101210001,[.raw 2 0x35dddfd 10 0x135020a020006013302]⟩,⟨2,0x1b3b341,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x390a82,0x1001012110001,[.raw 2 0x1f775fd 10 0x1370132012e06012f02]⟩,⟨2,0x8d8ee52,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1370132012f06012e02]⟩,⟨2,0x1027d109,0x1001010201110,[.raw 2 0x1f77f57 10 0x133020135020a020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2379.length) := [(0x8ea25,0,0),(0x11d4a4,0,1),(0x11d26b,0,2),(0x11d160,0,3),(0x11d14e,0,4),(0x11d1c6,0,5),(0x11d35c,0,6),(0x11d663,0,7),(0x11d3d7,0,8),(0x11cf9d,0,9),(0x11d20a,0,10),(0x11cf38,0,11),(0x11d444,0,12),(0x8ec86,1,1),(0x11d3a1,1,2),(0x11cc72,1,3),(0x11d32a,1,4),(0x11d00e,1,5),(0x11d0da,1,6),(0x11d267,1,7),(0x11d06b,1,8),(0x11d7c5,1,9),(0x11cfc4,1,10),(0x11d1a2,1,11),(0x11d054,1,12),(0x8eb2e,2,2),(0x11d51b,2,3),(0x11d62b,2,4),(0x11d0cf,2,5),(0x11d10a,2,6),(0x11cfc2,2,7),(0x11d204,2,8),(0x11cd79,2,9),(0x11d31d,2,10),(0x11d1a5,2,11),(0x11d8d3,2,12),(0x8ee63,3,3),(0x11d2e8,3,4),(0x11d50e,3,5),(0x11d28d,3,6),(0x11cd41,3,7),(0x11d2ca,3,8),(0x11d1bf,3,9),(0x11d690,3,10),(0x11d52c,3,11),(0x11d2a2,3,12),(0x35572708,3,13),(0x1f851150f,3,36),(0x6ecbb94,3,40),(0xaf4c0154,3,44),(0x79629987,3,53),(0xbefc2c2a,3,54),(0x8eca8,4,4),(0x11d0e3,4,5),(0x11d2ef,4,6),(0x11c96d,4,7),(0x11ce7b,4,8),(0x11d257,4,9),(0x11d1a2,4,10),(0x11d290,4,11),(0x11d8ac,4,12),(0x8ea5f,5,5),(0x11d2ed,5,6),(0x11d561,5,7),(0x11d577,5,8),(0x11d1f4,5,9),(0x11d3a8,5,10),(0x11d400,5,11),(0x11d0fe,5,12),(0x8ea2c,6,6),(0x11d2bc,6,7),(0x11d3ae,6,8),(0x11d380,6,9),(0x11d30a,6,10),(0x11d2ae,6,11),(0x11d023,6,12),(0x8ee71,7,7),(0x11d689,7,8),(0x11d8c2,7,9),(0x11d2e7,7,10),(0x11cff1,7,11),(0x11c6fd,7,12),(0x8ec48,8,8),(0x11d42b,8,9),(0x11d156,8,10),(0x11ce45,8,11),(0x11c9fa,8,12),(0x8e9ba,9,9),(0x11d080,9,10),(0x11d4d7,9,11),(0x11d31d,9,12),(0x8eb96,10,10),(0x11d5a8,10,11),(0x77f83e08,10,12),(0xadd5f4af,10,36),(0x132f6003,10,40),(0xc5b2cc18,10,44),(0x44cbd7a9,10,47),(0xbe63c2b,10,50),(0x2cf1aad9,10,54),(0x11beb05ba,10,56),(0x8ec3e,11,11),(0x11d72a,11,12),(0x8ed07,12,12),(0x115a7628,12,13),(0x5b3050a5,12,46),(0x9459dff4,12,48),(0x6497862,13,22),(0x17815e91,13,44),(0x60fa78e,13,48),(0x38074d0,13,50),(0x1692d61,13,51),(0x2666abca,14,53),(0x1446964,16,48),(0x8553929,16,52),(0xe5a4e04,18,48),(0xd7523c,20,53),(0x745d4b0,22,46),(0x42f6a79,24,34),(0x92b460b,24,45),(0x1b563293,24,53),(0x1ac4d12d,29,35),(0x3212a517,29,36),(0x245e12d,29,40),(0x4b6e16,29,46),(0x4e1e5b8,29,48),(0x3693ed3,29,50),(0x1fcad273,29,53),(0x221e175,29,54),(0x5cc8395,33,36),(0x731170f6,34,49),(0xdf83812,34,52),(0x1f11b3dd,35,44),(0x2c034677,35,47),(0x16e0222f,35,54),(0x53d97fd5,35,55),(0xa998a4f7,36,43),(0x2597831a,36,44),(0x1088f48b2,36,47),(0x17c450edd,36,49),(0x2215dfae,36,52),(0x15bc3f8,39,48),(0x3b6c98,40,43),(0x98cd984,40,46),(0x5c7421a,40,48),(0xbcfde9,40,52),(0x7140bff,40,53),(0x3b36156,43,50),(0xd9adf792,44,48),(0x9117889e,44,53),(0x170c631b,45,49),(0x1a34fc30,45,54),(0x896c39c,45,55),(0xd22aa4e,46,47),(0x131c1b5a,46,54),(0x3cc0fe0d,46,56),(0x11d1cbaa,47,48),(0x2e8944bb,47,54),(0x11a62e8d,50,53),(0x28d38bc,53,55),(0x4c799fc5,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6d1bc,![14,-22,10,16,14,-3,0,-40,-31,-10,9,36,25]),(0x4d6435f,![1,-4,1,0,0,1,1,-2,-1,-1,3,1,1]),(0x145e7e,![11,-40,8,-1,2,7,11,-19,-13,-5,25,8,5]),(0x6a007,![9,-17,-17,-5,-40,21,-11,33,15,19,14,17,-37]),(0x15de72,![40,-11,9,3,2,-10,5,4,19,-35,-24,-13,-21]),(0x1cc8cd,![13,0,-18,-40,15,-5,4,-7,1,13,-4,2,-4]),(0xa8c46,![19,-40,0,0,-24,17,0,19,20,-8,26,-11,-28]),(0x1b3d2,![20,30,7,0,14,-13,-31,-1,27,-16,27,-40,16]),(0x79b3b,![29,27,-6,-40,-28,-16,3,36,-36,26,16,2,-1]),(0x64cf4,![9,-2,-10,-9,-3,4,-37,28,40,-8,20,-9,-20]),(0x1d896,![35,-40,14,-15,-13,10,-5,-23,-17,22,17,16,-32]),(0xc17f2,![31,-10,1,11,17,-14,6,-3,10,-40,-24,15,-5]),(0x15081c,![9,10,9,-40,6,-4,-13,0,-9,-2,-12,-5,11]),(0x19d1d,![2,5,-40,-21,0,-1,32,13,9,20,-26,3,-31])]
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
theorem conclusion : AffineWireTree.Solves t2379 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2379

namespace W113Vega13.C00.N2382
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2382
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2382.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x147bd6611c2713b72,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x14fec1df408d05a,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x136020130012f012e020908]⟩,⟨2,0x553e6c270c52bd904,0x110101010021,[.raw 2 0x35dddfd 10 0x1390224020a06013302]⟩,⟨2,0x4a353806c20b4814e,0x100101210001,[.raw 2 0x37dddfd 10 0x1350200040133020a04]⟩,⟨2,0x55e18982909627456,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040139020a04]⟩,⟨2,0x391a31df9dbd51904,0x1001010111200,[.raw 2 0x1f7757f 25 0x1310130012f060f3705360a24021f021d021b021402121411]⟩,⟨2,0x42fe94760b098e6e2,0x101001010021,[.raw 2 0x377ddfd 10 0x1390201330224020a06]⟩,⟨2,0x420e7f43a5430cdcc,0x111011020011,[.raw 2 0x3575ff5 10 0x139020a020706012c02]⟩,⟨2,0x3994f9c883395f8a,0x100101010021,[.raw 2 0x37dddfd 10 0x1390224040133020a04]⟩,⟨2,0x49e9c0b92c14b887e,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0x3ba866bb9605205a2,0x1000110101120,[.raw 2 0x1fd775f 10 0x1330224040139020a04]⟩,⟨2,0x1af2ec2dd09171f14,0x1010110101120,[.raw 2 0x1dd775f 10 0x1330224020a06013902]⟩,⟨2,0x2f8f29a5f4854fa6c,0x1011010201110,[.raw 2 0x1d77f57 10 0x133020a040135020004]⟩,⟨2,0x169cd98b87e98fbb8,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13202012f0222020706]⟩,⟨2,0x4d43eeb04d5bf255c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x356365e071b7a9ae4,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13202012f020704]⟩,⟨2,0xf379599f888582e0,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020c04]⟩,⟨2,0x20320c119c1a1cf4,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013202]⟩,⟨2,0x19f070937a9643958,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013402]⟩,⟨2,0xbff99ea9b63ed916,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2382.length) := [(0x16afe2070c7174acc,3,33),(0xff196ff801439fc2,3,40),(0xad470373ab72ac63c,12,13),(0x9f32b98c0e53a7ea8,13,29),(0x12a085ed182d90d664,13,48),(0xfcabb4e7489b394e4,13,55),(0x3e20cf8ae3c9eb120,14,46),(0x7bf1fa261e2b86952,14,48),(0x6cceb5b6cd3493b9e,14,49),(0x6d7e73a2eae5f8c0a,14,54),(0x201f62a41a8c73f770,14,56),(0x4b09db22a8f423b0,15,16),(0x4350a894f4b1bc8b4,15,31),(0x4040c520e24806b12,15,43),(0xa25c690d589df536e,15,48),(0x2515f05b5ae1a264e,16,43),(0x6ca59bb60c349fdcc,16,55),(0x2baac37cf0517c0a8,18,32),(0x827cf8b967fb0e0,18,38),(0x85ad0ab3edd6874,18,40),(0x91bb8c1167164241a,18,52),(0x14b557205dee107bd2,18,53),(0xf428199782ac7ee62,18,55),(0x96127a8bf595ea6de,18,56),(0x11da3d87de9a9ba7f6,19,48),(0xa6fb5ba32e0f15d4,20,22),(0x71e3bdce267a1fd4c,20,34),(0x10b11df0d4e9c23f0,20,39),(0x1ad501bb59cee253e,20,51),(0x18745d60fa766181c,22,24),(0x35b6cd574c69555a2,23,48),(0x1ad560786b7f1ae4,24,40),(0x5c134ce5bc7d3d50a,24,55),(0x6ca59bb60c349fdcc,26,48),(0x714f5fe15cae646c4,27,46),(0x48d108bf19f5e8eea,27,52),(0xd512759595755354,27,53),(0xeb4140faa3f1dfb08,27,54),(0xae61f7958cb717a20,28,36),(0x2b48c2ff52ec420ac,29,29),(0x1609ba4263938a648,29,32),(0xc44506dd4a9783e30,29,47),(0x1387146a6f18ba9294,29,53),(0x4633c923e85996bba,29,56),(0x7764b77f8874d97f0,31,31),(0xaf0f7a4b0920880e,31,40),(0x20d31a9aa1fe60a06,31,54),(0x154ec489f125339c44,31,55),(0x74ac9c5c08f6848,33,48),(0x15bab8be0270ecc5c,34,39),(0xb6c9a84ab4238b6a,36,38),(0x41e0fb03cc26f72c4,36,43),(0x7e2db186519ffde6,38,54),(0xe91c4cf1a724ad42,39,54),(0x8b056f26ef69b543,39,55),(0x2893d6964d92614f,40,43),(0x1a8a96186e169ba69,40,44),(0x1519a70bd21c76a0f,40,48),(0x193f07d9e25707490,40,55),(0x23a89c0819c36958,41,55),(0x4cd44aff29b13e2b,42,48),(0x1273f75f280d28e3f,42,55),(0x42de4c795473b8e003,43,44),(0x18b910435376273c7b,43,54),(0xfd58c5b698e826b70,43,56),(0x3cdf65fbc502e2af64,44,56),(0x962fe32b14dfeb6a9,47,56),(0x61e0977210868444e,48,56),(0x1e89198b5e0115d357,55,56)]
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
theorem conclusion : AffineWireTree.Solves t2382 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2382

namespace W113Vega13.C00.N2383
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2383
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2383.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1da73b4ba2ab4efa0e,0x2010110101100,[.raw 2 0x3dd775f 8 0x139020138020904]⟩,⟨2,0x162730e4032de3a6b6,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x136020130012f012e020908]⟩,⟨2,0x1473fa83374b2458fa,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x12e2cdd5398e555996,0x2101001010011,[.raw 2 0x377ddf5 8 0x138020904013902]⟩,⟨2,0x1010397181e25d94c,0x1001010201110,[.raw 2 0x1f77f57 27 0x1330223393c37193623353c30192e022932240a200e1d141c6e17]⟩,⟨2,0x2851c9f6cf59947196,0x1001010111200,[.raw 2 0x1f7757f 25 0x1310130012f060f3705360a24021f021d021b021402121411]⟩,⟨2,0x12b222abc70d9f4a72,0x1011010201110,[.raw 2 0x1d77f57 10 0x133020a040135020004]⟩,⟨2,0x8af6f41dbbea1487c,0x1010110101200,[.raw 2 0x1dd777f 25 0x1390205380f37053405330530052b021d021b0418020d0a15]⟩,⟨2,0x2ccf40ed64a42b0b0,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013202]⟩,⟨2,0x54bc56ab6eccf96ca,0x101001010211,[.raw 2 0x377ddf5 25 0x5380f37053405330530052b021d021b0418020d0a15013902]⟩,⟨2,0x1d864c52de3e92ebf4,0x110101210001,[.raw 2 0x35dddfd 27 0x23393c37193623353c30192e022932240a200e1d141c6e17013302]⟩,⟨2,0x8971e0c2b25a9cc6,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020c04]⟩,⟨2,0x1ecabd22755a8a7c6,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x91453f70386b3edc6,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013202]⟩,⟨2,0x7132d208dc082eb36,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13202012f020704]⟩,⟨2,0x1963925810fea46b24,0x1110012000111,[.raw 2 0x15f7fd5 19 0x5390a38052e021f0215020f040e140f013402]⟩,⟨2,0x842d230aedbc1071e,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2383.length) := [(0x30fc9690f94df9c680,11,25),(0x274b6ec64a28c520,13,14),(0x1140c3f65725f51850,13,18),(0x133d39dbea5bd8efb8,13,24),(0x6bf9c03e3b75a0446a,13,48),(0x216c9efc6eefc03ea6,14,48),(0x10affee4b1dc6cba7e,14,49),(0x3bd01a26714cf84c1a,14,55),(0x7f618f246be22e748e,14,56),(0x18326b75f6f95fbb28,15,43),(0x636be6d309381988de,15,57),(0x140107be68c9cbbd8c,16,24),(0xa2216dda19fe62164,16,26),(0xd0eaccf5463b3dd88,16,31),(0xc2ef901dc9b10358,16,33),(0x57bc0ee846085d6de,16,43),(0x6b1b4d7647eee61790,16,55),(0x19427a5ec4fcd9a594,17,43),(0x14075aeeee0d42e464,17,48),(0x1cc559b5877ef2f34a,17,56),(0x1a55ca69041e64ea0e,18,46),(0x86c3954189c82e2868,18,48),(0x6182235f96330520,18,49),(0x167308da8b732f621c,18,52),(0xbdecd1293af1cba71a,18,53),(0x12be01b6127f5757dc,18,55),(0x26ef9ce749f5328af0,19,48),(0x84bd07fa238e1adba,20,48),(0x12becb4f12e5ade6,21,48),(0x2a9cef4bfa3d543a00,22,24),(0x32e426dd391e00fc54,22,31),(0x78d0babf2e9c40d38,22,36),(0x14075aeeee0d42e464,22,48),(0x135ef7262b4d40068e,22,56),(0x11c937672130f9effa,22,57),(0x14e68b937f13b340dc,24,34),(0x284dad973de3f7756,24,39),(0x1a72a415f24eccb56,24,40),(0x27399d0e3fe0ab6f4,24,49),(0x2996ff9036832a95b8,26,56),(0x113c17c37a2b2b8d38,27,27),(0x2bc1f70dbb989e40ee,27,53),(0x1906c103c511341c54,28,29),(0xf5d6a78213f4d33c,29,32),(0x49b47b6155ea76530,29,39),(0x4b1c8255b0497968a,29,40),(0x12a39801cf68c50ee,29,42),(0x142329744ca4a9ff4a,29,52),(0x20bc2e6f7cc6c46c84,29,53),(0x39c97a98394ba228ae,29,55),(0x44287c09c787958fd0,29,57),(0x1a550783d7c68898,31,31),(0x4ee4a9bc84e42c6c,31,39),(0x8254db5cb20a3d89e,31,40),(0x5083b0e30cc8a1e770,31,47),(0xab5fdd6d4bebbb6fe2,31,55),(0x3a865a3327cce007da,31,57),(0x3158ac77204a51c95e,33,43),(0x4208ab5bd226be83dc,33,56),(0x3a72c1feb32648363,38,56),(0x463904b2b9642888f,39,51),(0x6bc2abf9fe715413e,40,48),(0x1b377c764e3379155a,40,55),(0x98e8b2870a6a61d57,40,57),(0x3870a4651c62cd72c,41,51),(0xb50f9639fe24613cf,42,51),(0xda8fff8ec62471e9c,42,55),(0x160a37f379e0fbeba9,43,43),(0x539ee4868cddedc5a7,43,44),(0x7647dee22822b5c461,43,56),(0x380b5316942dbc7d11,51,51),(0x65ea224e1f5c43e464,51,56),(0xa3d98e1d9b9d641d85,55,56),(0x5e30ceec1dabce208f,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2383 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2383

namespace W113Vega13.C00.N2385
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2385
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2385.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5ea2fb3647ca0586cb4,0x1000100110200,[.raw 2 0x1fdf5ff 34 0x1360250395f3801af370f3401b4337d303c2f0f2b02260e21341f0e1c400d01e11b]⟩,⟨2,0xa313d67b48de7b63d3e,0x1000100111200,[.raw 2 0x1fdf57f 26 0x12c023739373850375033502e01260a1c141b0a1a200d01b915]⟩,⟨2,0x1e60d1c750e2a309634,0x110101010201,[.raw 2 0x35dddfd 25 0xa3905380a370a360530052c0220041f040d0a0a0f15013302]⟩,⟨2,0x4216d72adeef174bb1e,0x112101010001,[.raw 2 0x35dddfd 8 0x139020a04013302]⟩,⟨2,0x1501eb75a15b94283da,0x102101010001,[.raw 2 0x37dddfd 8 0x139020133020a04]⟩,⟨2,0x5e8c6a53e55ad8a7bf4,0x101201010001,[.raw 2 0x377ddfd 10 0x1390201330224020a06]⟩,⟨2,0x4fbe3196f547a4fc2da,0x1001010111200,[.raw 2 0x1f7757f 29 0x1310130012f0605391e370536052f142c012a0a240a1f0a1d02163c15]⟩,⟨2,0x3ceb302438a208c68f4,0x1001010201110,[.raw 2 0x1f77f57 31 0x133021937193614350a30192e022832241e220a200e1d061c061908164b1b]⟩,⟨2,0x2cf70b7ab7bfb0f6a78,0x1002010101110,[.raw 2 0x1ff7757 8 0x133020139020a04]⟩,⟨2,0x4983e62b86f1575bbcc,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0x11ea38933f5794caeac,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013202]⟩,⟨2,0xf917e792adafceaebc,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13202012f0222020706]⟩,⟨2,0x47bbb08ca787daac9aa,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013202]⟩,⟨2,0xa19cde8314362a5ea,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013402]⟩,⟨2,0x90c33cc0710d306b62,0x1012010101110,[.raw 2 0x1df7757 8 0x133020a04013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2385.length) := [(0x3243169de8fc5d09da0,3,40),(0x2e5771e646437873d11c,12,13),(0x4dd12c448279702aa2,12,38),(0x4f044d77c20de4ed950,13,16),(0x2427ce2c01f6b1f4160,13,18),(0x120f6693f3d50be6a9c,13,20),(0x1e3eba174c562fd7848,13,36),(0x610646580fc5e92e8a,13,39),(0x12f42015c10505ccc56,13,40),(0x18a1f823f4ff6c763e,13,41),(0x193094e4d064c4c3e7ba,13,44),(0xaae6cc69c739b077758,13,45),(0x17299933502a1aa7c50,13,54),(0x17d6f2bb1b76c37c9772,14,55),(0x42f76e18d465236bad0,15,16),(0x11e0d75d3c901448c4a4,15,36),(0xf2864047717010d7986,15,48),(0x564bef716e582822ab4,15,55),(0x1d17110ae90789cb86c,16,31),(0xaa7fbb3d8c39e57660,16,32),(0x24c1d8226bd1987dee,16,38),(0x1397d97f590bccdf8196,16,47),(0xf956a632b124c28032e,17,48),(0xb60f3aa4a1323909c0c,18,53),(0x188f15683056b2461136,18,55),(0xa258a92de41f285d4d2,19,48),(0x5bd254d33dc6ec22622,19,53),(0x6909994c26c9e4c9342,20,52),(0x7b9af32f94db2141602,20,53),(0x5008790fc06f4e5588e,21,48),(0x66a98db1eee8bd2532,23,48),(0x575a026634be49f32d6,24,45),(0xb61237f0e54e58dfcf0,24,53),(0x9e6fc75564ee0cd18c8,26,48),(0x28af7398938bac01b80,26,54),(0xec9b62e7f42780bc74,27,57),(0x6704e9b68ac31e96820,29,29),(0x6dddf113d31a15c500,29,32),(0x1c7f9d50365a97e4f0,29,38),(0xfb78234454877b65a8,29,40),(0x17a9f987d77e1bfbea6a,29,49),(0x154a5ecbf7c987155e00,29,53),(0x77bc6a99c72dcbaa98a,29,54),(0x10d80762fdaccbbb6336,29,55),(0xcdb41f6ffb1566dcc2,29,56),(0x4d8a224649242cad460,31,31),(0x6d73d11442f509a6038,31,47),(0x186cb4bd8a80111db808,32,36),(0x222cc6f67a05bc487ac2,32,44),(0x675a613143d3c774d82,33,44),(0xc725a7f2263ed326844,33,53),(0x5b43d77fced81b17c92,36,38),(0xbfcd1c75d6a8bbd59,38,40),(0xf0f09c51c153df8e5c,38,48),(0x1a015ec7dbd83deb261,38,51),(0x10b6e52492fbcf3acfd,38,55),(0x5f0aa808960d27e819,39,46),(0x3338c5ddad646d567e6,39,49),(0x1826200e70811cf0c33,39,52),(0x2348ffcb1c0a648bcce,39,55),(0x12a2066e4753c630086,39,56),(0x1405598c481dc4f962,40,40),(0x197f5521a40a73db5ca,40,43),(0x1bbbe57549e62774953,40,48),(0x1e7a2daa72ad3bf200,40,51),(0x20ca76a8692729fea74,40,52),(0x4e995cb2599f56e817f,40,55),(0x2966a1975c26a395e27,40,56),(0x148fd4a4d45addd4349,40,57),(0x633d44e444e2716781,41,52),(0x1044dcb5d207f84dfee,42,53),(0x1ef48d0dbe884fd4b1d,42,55),(0xb84303abb215b5e58d,42,56),(0x251daf32b156f336aa18,43,44),(0x19c0ac8a6e5001632975,44,45),(0x6b88d8ed2d800f602d5,44,48),(0x250b94af4a4660dd533c,48,54)]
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
theorem conclusion : AffineWireTree.Solves t2385 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2385

namespace W113Vega13.C00.N2386
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2386
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2386.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xf0f4489494e5db010,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c0205380a37053405330530052e052b041b020e040d1415]⟩,⟨2,0x11727fddffb5f818,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x221be71dbcad7f5d4,0x1001010111200,[.raw 2 0x1f7757f 25 0x1310130012f060f3705360a24021f021d021b021402121411]⟩,⟨2,0x5718efd0abc2b5f3a,0x1001010121100,[.raw 2 0x1f7775f 25 0x1310130012f06053905370535053014240221061d020d1411]⟩,⟨2,0xc359ab624951ae30e,0x110101010021,[.raw 2 0x35dddfd 21 0x53905370535053014240221061d020d1411013302]⟩,⟨2,0xc3ef06f94f8b9254,0x110101000211,[.raw 2 0x35ddff5 25 0xf3705360a24021f021d021b02140212141101310130012f06]⟩,⟨2,0x3def1dedd5d6c6f0c,0x111011000211,[.raw 2 0x3575ff5 25 0x5380a37053405330530052e052b041b020e040d1415012c02]⟩,⟨2,0x5aaa31098601b4,0x1001110111002,[.raw 2 0x1f5757f 19 0xa300a24011d011b0118011401120a0f013702]⟩,⟨2,0xdea921107017d736,0x1001010121001,[.raw 2 0x1f7777d 25 0x1300205390536053505310a2f052e0221041d0218020d0f15]⟩,⟨2,0x6ee7f38c92441c810,0x1001010101120,[.raw 2 0x1f7775f 21 0x13302053905370535053014240221061d020d1411]⟩,⟨2,0x33dada0c9a3bb40f2,0x101101210001,[.raw 2 0x375ddfd 29 0xa3719350a340f3223301e2b012a0a1d021c0c1b021906124619013902]⟩,⟨2,0x6262d6c5ea34bf5a2,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0x2c8bfce2f06387e0c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013402]⟩,⟨2,0x296335af2bfb28c74,0x110110201110,[.raw 2 0x35d7f57 25 0x539053805350533052b0a22041f021d0210020d0f15013202]⟩,⟨2,0x2286a01f0c7d0a3fc,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020704013202]⟩,⟨2,0x160f522b5e147aed8,0x110101210001,[.raw 2 0x35dddfd 36 0x7d397d3701fa367d354b3001fa2e0129092801fa246422461d01821c141903f41b013302]⟩,⟨2,0x1a811464c19b9c8ee,0x1010010201110,[.raw 2 0x1df7f57 29 0x139020a3719350a340f3223301e2b012a0a1d021c0c1b021906124619]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2386.length) := [(0x384c84fce80b77ade,3,40),(0x6d73aa6c4f0cc384,11,14),(0x2fb4a3ca313cd2ee74,12,13),(0x8c73fc682e51f58e,12,38),(0x427d60e0a7b1a6854,13,16),(0xed7a564e791e0dcb8,13,18),(0x222933319c65853e8,13,24),(0x13113ba8980c005d3c,13,36),(0xf9b2e237a0736e6ba,13,47),(0x12e63837d9cae1aef8,13,54),(0x905fd63dd0586e6ac,14,14),(0x54322da99de1b836c,14,53),(0x4834e058943c59610,14,55),(0x8bc99318ed65b698,15,16),(0x51377b4f6dc4e0760,15,36),(0xc001f74adab7ca6c,15,44),(0x9271b4826585a92d8,15,47),(0x58a14b9e7dbffa55c,15,48),(0x1b52f566f606d4fc0,16,24),(0x383395a4bce6be33c,16,33),(0xb2b48c5f02d363c80,16,43),(0x15d66f88cb51caa34,16,44),(0x39d068e3e7c5aed7c,16,48),(0x59ab47015d9f89842,16,55),(0x8005dbee78a998068,16,57),(0x1e7fbe4ef8e1fd99ce,17,48),(0xa12132379a975e76,18,38),(0x80943557d4a619c72,18,47),(0x172f984e4f43de0d54,18,48),(0x554e318e573ab7724,18,52),(0x3870427c3b3e89c638,18,53),(0x2d7702956cda6c2d2e,18,55),(0x93ee2ef23c9e8568c,18,57),(0x13fcab8b2c3f71a2f2,20,53),(0x1e02fceec26c6c16f6,22,48),(0x2f9a84de6eb2f4bde,22,51),(0x992680c7680e4e12,24,40),(0x218f1d40d4e227fc2a,24,53),(0x53967a034e92fea0e,24,57),(0x15d77efbe517e487c,25,56),(0xb93391b31c7dca6cc,26,48),(0x11e1182eaceaddc662,27,55),(0x745fe1e39c9e308b4,29,29),(0xad70edb7dafa369b8,29,36),(0x72999a46443d5a5e,29,39),(0x16b77e9c408e38a62,29,40),(0xc8e21d88ca7536ec,29,47),(0x1ef55507e965c95364,29,53),(0x1b80332e693217b6c,31,31),(0xc8bd2d5efd01dfb4,31,40),(0x5c9e8268dc927a742,31,43),(0x9e93e78e2ae3acf6a,31,48),(0x7114f10cf485d892a,31,55),(0x30e7526b92d425c0b4,33,36),(0x7eacbbfca38ad06ee,33,47),(0x96a665f7aaaa88d84,36,38),(0x11bd8c5e5eea11d32,38,48),(0x114574605c347f37,38,51),(0x4d40920e5098e106d,39,51),(0x5794e794a85a6024d,39,55),(0x3e05734146f7b1ac2,39,56),(0x16d0ff45b608518c4,40,51),(0x8b77051afbe12c0f,40,55),(0x251c25edce8b6dd0d,40,56),(0x57853e3e524c54ce,42,48),(0xcb599aa724c865ae,42,55),(0xfc705bd2bbf9aefb,42,56),(0xffa02aa61f748f34,43,43),(0x437c995178748c5f4f,43,44),(0x1dcf565a3005ba7bce,43,55),(0x103b191a20aa1ebe6b,44,44),(0x311f32b16e1f423963,44,47),(0x38fe44558e391d2e8,47,54),(0x7cb8fe6e264351395,53,56)]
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
theorem conclusion : AffineWireTree.Solves t2386 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2386

namespace W113Vega13.C00.N2388
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2388
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2388.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x101f418b8334b44c,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c020536053405310a2e052b021d021b0216040e1413]⟩,⟨2,0xcd636baf2c7f62,0x112101010001,[.raw 2 0x35dddfd 8 0x137020a04013302]⟩,⟨2,0x294d58d06ea3166,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012e02]⟩,⟨2,0x1b08b66c1d943aa,0x101201010001,[.raw 2 0x377ddfd 10 0x1370201330224020a06]⟩,⟨2,0x5227b9258fe311a,0x102101010001,[.raw 2 0x37dddfd 8 0x137020133020a04]⟩,⟨2,0x2cc67beb87f8f2a,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x448dd7121dc5dcc,0x1001012110001,[.raw 2 0x1f775fd 8 0x132020704012f02]⟩,⟨2,0x136b3cdd625e8ee,0x1001010201110,[.raw 2 0x1f77f57 10 0x133020135020a020006]⟩,⟨2,0x1ededa90166cd3a,0x110101010201,[.raw 2 0x35dddfd 12 0x137012e012c020a08013302]⟩,⟨2,0x6296008d2a061de,0x1002010101110,[.raw 2 0x1ff7757 8 0x133020137020a04]⟩,⟨2,0x37fd911240861aa,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0x2054100f09b7ce,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13402012e0222020c06]⟩,⟨2,0x499889a8d83de4,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0xb532cca3b043f4,0x1010210101110,[.raw 2 0x1df7757 10 0x1330224020a06013702]⟩,⟨2,0xe18228bde89d34,0x1012010101110,[.raw 2 0x1df7757 8 0x133020a04013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2388.length) := [(0x41c92edc3781838,10,29),(0x204173985526850,10,40),(0x14304899a97be74,10,52),(0x348cc3f56511e68c,12,13),(0x1988f0548dec7d80,12,32),(0x16e19d0327d9ecba,12,43),(0x3af0956f6fe0fbf6,12,46),(0x265d7c6ad03fee0,12,49),(0x164997e821c686c,13,29),(0xb762f008b87e3e4,13,34),(0x1f8b881c64b645d2,13,44),(0xdc5ecef1659c64c,13,45),(0x6722e028a3bcdc8,13,48),(0x5759e357eca890c,14,50),(0x7abeab73a3fbb34,14,54),(0xf75cb5c5ce83efc,14,55),(0x135cc06441fcbbbc,15,36),(0x2edb3d130e73d58,15,44),(0x821fad29582b022,15,48),(0x435212490432c22,16,49),(0x2a6e7b9bf6d8bca,17,48),(0x137d9ceac3e0f6ec,18,48),(0x4652a2af50edac2,18,49),(0x15c7a2ffdd8bb32c,20,52),(0x38fb6a458cc746e,20,53),(0x1c14884e95fedade,22,49),(0x8f98ca7e47e4ec2,23,48),(0x7fa71d77aedca36,23,53),(0x2b968b8836e92f94,24,36),(0x22066d0bb44bcc6,24,48),(0x1346ff3fd31515dc,24,53),(0x581030710f96d70,29,29),(0x142924d813b34050,29,36),(0x3f372f1ef59074,29,40),(0x1ae754428f03b088,29,53),(0x15a613c12d2836c,31,53),(0x1d281779c51e24cc,32,36),(0xa0a10250f012f68,32,44),(0xb61df85ac676014,32,47),(0x5a28cc874a6bb68,32,50),(0x107c0513b49c7b5c,33,36),(0x1784c5b337747894,33,48),(0x1b1a5acbdc67146,34,38),(0x2f38c2ce25621c40,34,49),(0x95279832eb32cda,34,55),(0x3be70a53449ed12,35,40),(0x256e0a7d44c4ba58,35,47),(0x1305de63c1adb760,35,50),(0x4cfdde1236b540e8,36,46),(0x2827d23985c104c2,36,49),(0x985af7846b84c3,38,48),(0x350d083de4c39cb,39,46),(0x24391f8c784a098,39,49),(0x8e49e879af001f,39,53),(0x10e765e861ddd63,39,54),(0xd260d3fe5d4e21,40,52),(0xd0c3aec7e0f2d5,40,53),(0xf7f2662e4c0e03,40,54),(0x1b203fedac14b3,40,55),(0xa513e9f0ac2617,41,48),(0x8b5b7b05fbee86,41,53),(0x395ff32625960f,42,46),(0xad54c4b75c2fbe,42,54),(0x374f103aa52811b4,43,44),(0x1d4687005c884270,43,53),(0x4a1220473357216d,44,45),(0x56955ac03e0c1cdd,44,47),(0x50f14d5d14ba4928,44,48),(0xc55682ca4f739f7,44,54),(0x113a48676e7a75c9,45,47),(0x2b8215aac60fc10f,46,55),(0x10ca58c47328dde3,47,47),(0x2e49bf9752e346be,49,50),(0x9d82632af920506,49,51),(0x1941ac8bbf9798f,52,52),(0x4e338465f4f18b9,52,53),(0x36d2a53d1fbbf372,53,55)]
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
theorem conclusion : AffineWireTree.Solves t2388 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2388

namespace W113Vega13.C00.N2390
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2390
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2390.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x338360db3573f0,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c0205370a3605350a310530052e021f061d020d0a041415]⟩,⟨2,0x2cac73ae402ae,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c02053805360531052e0220041b0216020e1411]⟩,⟨2,0x4df3ea9840f64,0x1010110101120,[.raw 2 0x1dd775f 17 0x1e37192c01290a240a1f0c143c0d013802]⟩,⟨2,0x13d39e622293c6,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x4ad4f22e2159e,0x111001020011,[.raw 2 0x357dff5 25 0x138020a0405370535053105300a2c0a24041f0418020d1413]⟩,⟨2,0x25fead06c2fe34,0x101001010021,[.raw 2 0x377ddfd 17 0x138021e37192c01290a240a1f0c143c0d]⟩,⟨2,0xbb302929c60f0,0x1001010121100,[.raw 2 0x1f7775f 14 0x1310130012f0601380224020a06]⟩,⟨2,0x80226d2b1e47a,0x110101010021,[.raw 2 0x35dddfd 10 0x1380224020a06013302]⟩,⟨2,0x15364d1220eb62,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0x5854ecf354fd2,0x1001010121001,[.raw 2 0x1f7777d 25 0x13002053705350f310f2f052e052c0a240221061d020d1415]⟩,⟨2,0x7cd8856d79cb4,0x1001010101120,[.raw 2 0x1f7775f 10 0x1330201380224020a06]⟩,⟨2,0x3a22f55f652be,0x101101010021,[.raw 2 0x375ddfd 19 0xf3805331424041d021b02180212140f013702]⟩,⟨2,0xa7feda60ecc84,0x101101210001,[.raw 2 0x375ddfd 31 0xa38143505340f321430192b012a061d041c081b021702120a003c1b013702]⟩,⟨2,0x954ff952430b8,0x1011010200111,[.raw 2 0x1d77fd5 37 0x3237323201e1317d2e4b2c092a012901c82464225a1d01d216140d04bf1901350130012f06]⟩,⟨2,0x1b8a39f2d3406a,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020c04]⟩,⟨2,0x49ec17d0ac710,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013402]⟩,⟨2,0xf85afec86fa2a,0x1010010101120,[.raw 2 0x1df775f 19 0x137020f3805331424041d021b02180212140f]⟩,⟨2,0x1c5591cca08f0,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x8bca4f931459e,0x1010010201110,[.raw 2 0x1df7f57 31 0x137020a38143505340f321430192b012a061d041c081b021702120a003c1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2390.length) := [(0x241d277a0a4f0,0,40),(0x1efac3ce340e45e,9,53),(0x21ceb2eeff585c,12,13),(0x10f5cb6ab4ab2c,12,33),(0x3fca7b614c9d264,12,56),(0x369822b71ec64,13,48),(0x18eae16ff349a,13,54),(0x2ce72c88245338,14,14),(0xbd000e586c9d4,14,22),(0x99bea414528e4,14,31),(0x9fc3621c089f4e,14,44),(0x35fe6ab9a057a0,14,48),(0xb491c562338b0,14,56),(0x504f798d843ce8,15,36),(0x1331c5104d4760,15,44),(0x22739125b4f39c,16,44),(0x6ed56d77a91cb6,16,46),(0xa6d604412296c,16,48),(0x2fe19baa0fcd30,16,55),(0x1211834cd9240,18,40),(0x95085c7e036a38,18,44),(0x548ed1a95ef61a,18,46),(0x2dd85326b4b6a6,18,48),(0x1a557e8c38c1ae,18,50),(0x8eefdda52fe958,18,53),(0x8b1f08fec14aba,18,55),(0x21dfeb5324e498,18,56),(0x2a0fa46b5a5138,20,22),(0xf31388c28dff2,20,50),(0x3b05e1aa1faeec,20,52),(0x1f1081346c27dc,22,24),(0x1fefdc317d0f2,22,39),(0x6e09525f40e0,22,42),(0x5a48e2b119c58,22,51),(0x19dda203586230,24,48),(0xbb545dfabef92,24,49),(0x1a557e8c38c1ae,24,50),(0x4b697408c3a36c,24,53),(0xc6d197a123db2,24,55),(0x35f99c47ff4a7a,26,48),(0xaee7bf93c79374,27,36),(0x19171760bc0316,27,46),(0x322a8fba1f185e,27,53),(0x264affb32d5338,29,29),(0xb720ba02933c,29,31),(0x2525c1d9ca680,29,40),(0x4dd0b38323636,29,46),(0x4848dee3817d3a,29,48),(0xfe81e48269842,29,52),(0x11c433c11ad3d8,29,53),(0x3faf8d0f5dded8,29,56),(0x165825c4d230a4,31,31),(0x441ebadf0ce0d4,31,34),(0xdc2b35adf6708,31,48),(0x3a868be30bc95a,33,48),(0xe70369f4e56fc,33,54),(0x215e00d9d3b7c,34,39),(0x3b889b23ece82,36,38),(0xc14f4a814aa6a,40,44),(0x4d54e3617c49d,40,48),(0xe90c9c79e2796,40,54),(0x584f0698a9dcb,41,54),(0xe6f0d06a8c883c,43,44),(0xc6876a7c639e37,44,47),(0x8488d8dfc4116e,47,47),(0x55266996d01909,50,54),(0x5cea1fd93b8a4,54,55)]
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
theorem conclusion : AffineWireTree.Solves t2390 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2390

namespace W113Vega13.C00.N2392
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2392
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2392.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x641d40e65b3e047af8,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c02053705360534053105300a2e052b061d040d0a071415]⟩,⟨2,0x8d68c6d0cb0569f10,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c020536053405310a2e052b021d021b0216040e1413]⟩,⟨2,0x1ebe311b739e553832,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0x2bd60abd74d2ccde0c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012e02]⟩,⟨2,0x1c7514a9efdca900d0,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x385e2799bc7f28594,0x1001010121001,[.raw 2 0x1f7777d 25 0x13002053705350f310f2f052e052c0a240221061d020d1415]⟩,⟨2,0x1680454d818b93e60e,0x1001010201110,[.raw 2 0x1f77f57 10 0x133020135020a020006]⟩,⟨2,0xc9c5af2d7168a60d6,0x1010010201110,[.raw 2 0x1df7f57 21 0x137020a3505320530052b021d041b021602120f11]⟩,⟨2,0x28458cb78243aa5eb6,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0xdde7b80ebdc43ccee,0x1001010110200,[.raw 2 0x1f775ff 8 0x13102012f020004]⟩,⟨2,0x2183e03cbdcbc33f2a,0x101101210001,[.raw 2 0x375ddfd 21 0xa3505320530052b021d041b021602120f11013702]⟩,⟨2,0x8fcbcef4bf6584a6e,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013402]⟩,⟨2,0xbd7de2ec7fbab5bea,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2392.length) := [(0x1079c21412cb11f5eca,3,55),(0xb7d032baeefe1cc7b8,12,13),(0xb9046ef57ca2d3453c,12,43),(0x36c87074c00d73760a,13,45),(0x401d6109e2fe9b0434,13,47),(0x202ffcb10b8aeda20e,13,57),(0x7d29ea5ff8f741960,14,14),(0xff3b0c729e9d2efe,14,46),(0x4c8065f215b44aef86,14,50),(0x1aef424fdab2117ad2,18,43),(0xa1d80455f9d1dcc86,20,49),(0x8b1d4ccd7dc0d03b2,20,52),(0x4f191afcffa8f967e4,20,55),(0x2fd6a3528e21c323c2,22,48),(0x744e4fec7f6637f30e,22,49),(0x1d051f02461b19bc8a,22,56),(0x57a1a8bb21d420c3a,23,53),(0xf669f12ca65e9cd4d8,24,34),(0x50edbcd4ee6a856c12,24,53),(0x79e6a935c595dda758,24,55),(0xca5d28513d1890690,25,29),(0x2587d6ad404bedce68,27,53),(0x321216e89e6c2af780,29,29),(0xdd512095bdac75f11c,29,34),(0x72560ff3ccc354956,29,40),(0x8f35b383df785bcc,29,41),(0xf75e96eefd49206570,29,46),(0x4f1d20304fedde1698,29,48),(0x2481020d04b85c1928,29,49),(0x5dc0b65aa40f8e0cc8,29,52),(0x91565b72bf68eb5d06,29,53),(0x3b3ec3571cf5c3aa90,29,54),(0x10e684f0040e750faf2,29,55),(0xfacdcc6ac1d2aa0ef8,31,36),(0x3ac50fc33e78553578,31,53),(0xc0f0869ec5c55ec560,32,36),(0x59de86f97c29825c4,32,44),(0x37a37eb97cd738aa06,32,56),(0x522c91bd11b4875846,32,57),(0x5961f5404ae71bb782,33,44),(0x6c7ff177c2af44aef4,33,57),(0x14e4ae8a239714fb774,35,57),(0x12fa40dffb15f496ef0,36,43),(0xab186f7d94a7785996,36,46),(0x1863e5699f562941b9c,36,49),(0x117f23c2f9ee6191256,36,54),(0x2e902c3cbdf2aa7b2,38,50),(0xc126568af7319a8bb,39,53),(0x1cc2c635cc534dcb00,40,48),(0x101e40b0add237aab,40,53),(0x40ce1b3337cb773c0,41,54),(0x6ba96bdf0d5a4b5e7,42,43),(0x70815799da5873a3a,42,49),(0xb11d3f3e5514ad3107,43,44),(0xb919dbaccd5a6a52c9,43,50),(0x83e6488f4b14a80371,43,57),(0x79ac2475f39d2c3b24,44,44),(0x41af3f72b7bb3e65dc,44,45),(0x8ad664953485c8e802,44,50),(0x84ae11ed70f7ad6723,45,45),(0x8c95f4cc412251599,45,47),(0x17b34171470b54f4118,46,56),(0x5871173e8db1f50cd6,46,57),(0x6330391b4c9c74db3e,47,47),(0x22a0d8a3de10169026,47,53),(0x97c4f2fce41da2ddbd,47,55),(0xb7657f417f6a5d82f3,48,57),(0xffc97fa4dfd2a325,49,56),(0x9303e57b2b53e4f9eb,49,57),(0x2fd170cdb957fed9f9,50,50),(0x81b35245b7cf161a4e,50,57),(0x9671bbf0d38f0a2577,52,52),(0xa0087c191d869ec5b9,52,53),(0x18e0a4b14a56782ca93,52,56),(0xa3e0eade16995ad2d9,53,54),(0xa9bc5847e0507472a,54,55),(0x167f0fa84188ca3cf50,55,55),(0x10662a99219fadabc5e,55,57),(0x97c938baa3efdab7d,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2392 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2392

namespace W113Vega13.C00.N2393
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2393
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2393.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x13fead9911c25b7055891e99789ab70,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x8c8f8fcc08b2b18e81d0c2257e0e79e2,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020539053605310530052b021e041d040d0f11]⟩,⟨2,0x1333597806ea4b8e9033e3b17ae0e096,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012e02]⟩,⟨2,0x1d1cfaeec64aa414b900627fffec6b4c,0x100100111200,[.raw 2 0x37df57f 19 0x12b020a390534021d02180216040e140c0f0f]⟩,⟨2,0x31fc4e6041a088dcd7f8b62344519218,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0x16a11568ea6af9d15aaf98afda2385e2,0x1001010201110,[.raw 2 0x1f77f57 27 0x1330205390a380f350f32052f142e0a2c012828220421081d2317]⟩,⟨2,0x2df4beec9f6dc2e31c360bc0de3ff330,0x111011000211,[.raw 2 0x3575ff5 30 0x1e392d3605341931232b282304200a1d161b041a02161c0e018219012c02]⟩,⟨2,0x548d0e624c74056bd6da572de0391b5c,0x1010010201110,[.raw 2 0x1df7f57 21 0x137020a3505320530052b021d041b021602120f11]⟩,⟨2,0xa44de3e758b155ef59419657178e9ac,0x111011020011,[.raw 2 0x3575ff5 21 0x539053605310530052b021e041d040d0f11012c02]⟩,⟨2,0x7604251b5a81426b04109fb655eeaa8,0x110101001211,[.raw 2 0x35ddf75 8 0x12f020004013102]⟩,⟨2,0x121ae0f3d35054f7e9990982e0129560,0x101101210001,[.raw 2 0x375ddfd 21 0xa3505320530052b021d041b021602120f11013702]⟩,⟨2,0x437ef48775d80a258919300b1b6a1bf2,0x110101210001,[.raw 2 0x35dddfd 27 0x5390a380f350f32052f142e0a2c012828220421081d2317013302]⟩,⟨2,0x2cf0aefa3eab5f8d6abdeb6d22056e,0x1010010201111,[.raw 2 0x1df7f55 10 0x1370200040135020904]⟩,⟨2,0xb1635990c3b412d596f78ec326633ba,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020c04]⟩,⟨2,0x3c5b1e66ed8e18d29a0ae713daf9da0,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013402]⟩,⟨2,0x25874c4847307726280deb971e1a48ac,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2393.length) := [(0x2c2358d07a00da20ee9131a9f84dfcbe,0,40),(0x2074a5b1b8cd42b080d7b57656fe2ab4,3,40),(0x1ae83161d22c7c6eb3a3ab1925f10cc8,12,32),(0x19ba0bc765916f8bababa44c3c87c4b4,14,14),(0x303e8042ec894bee1db7b01a1a2891c8,14,36),(0x8c22bba1115e00bc0d11399fb09d910,14,53),(0x37ac356e51959e11bed1dde21eaa56f8,15,36),(0x2fc9548e07928bc9870869e3557c6350,15,54),(0x67607e611f3dc098da797e20325152e8,16,43),(0x1d76e799fde2bcf8a6624b35973bc7a8,16,55),(0xe5681af765018ca1f6ec84047a399fd2,16,57),(0x1653ed61c8ec7089ad5166304002e84,18,40),(0x8438f38986cf48afde77e10b5c11130e,18,43),(0xcef5523ada4da9f555d8b12f287d49ac,18,53),(0x80b75dc7f7181f9225a0012ae5454d4a,18,57),(0xb8181750e4a9f22107d7d7f60f26510,19,48),(0x1acd2183b6f6abafae3703c63fc0f54c,20,34),(0x70d77d0fb8f0a28c07edee430a87120,20,51),(0x3b38d980cd76541d8f78032bd09e41fe,20,55),(0x3719cf73569799e29590febd671b243c,20,57),(0x60a577452c909baee98794df6057f638,22,47),(0x87e82f0f572c0cc24b49f2db4e2a8c0,22,54),(0x1b038b421e6af303a5636db98dbc0704,23,48),(0x19d3cd51d1e997139a52e90a030d8a8a0,24,34),(0x132be61e9caeff332e86b8faadc84eb6,24,44),(0x10cb97f985954ff3592b7bdd1d621fa8,24,47),(0x515af5734489a13dff29ef83f808c94,24,50),(0x77974c6a10587c3b8174c349c6650aa4,24,51),(0x1911128e5101e167680b5e1e9b4a90d8,24,57),(0x58e27c0105887ee61f9d20d119682c8e,25,48),(0xb2d1c9f7fb57c26b5d206ebf782588c,26,36),(0x3138ce3ac10b61a6f7d981edcf09cd12,29,30),(0x4481004fa566cb3e4630006e99d42732,29,31),(0x70ad85ba757c1cd72c8c3dfc6c646128,29,35),(0xf284d700ec28c8dc408e9e2c29f650,29,39),(0x641b2e51378d9256dbda04e56742bc4,29,40),(0x11cffef24362431a09a88d27fb08d37,29,42),(0xbd89ed8901ae2f6c6a548c2f7092c8aa,29,46),(0x841e3a02440006e7ffb1d8ed873a903d,29,50),(0x17ba078fce7f91ee20c07283cc9eb7349,29,53),(0xf2b940b184472d32caa95f033fc7495a,29,54),(0x457beb9b4aa7a6f9697380fbf35fb333,29,57),(0x219722b6fa85774dc4646d13aee4560e0,33,36),(0x3163049151d5bdac5d3cefeff08644b4,33,48),(0x2a97ea44ebc2603415ee515173f06f06,36,38),(0xb0e80c56ef22c1ae34ee83de349b7ca0,36,43),(0x277af10d585e412bd3cb5142da150733c,36,46),(0x3ede2921e91c5a58aeac8e5184e4e1b12,36,49),(0xfe8a37112314f6a05dc41771c90ea96,39,44),(0xa8ae936e53f5a642db4ac9fbdf3cde6,40,43),(0x68c28f5c0e5fb1249e94d504e3b9bd1,40,48),(0x17b6a1d5508484c1facb993191c19633,40,54),(0x6f4bb75077b0b45e8bb0620fe23a19f,41,48),(0x8fd94c4ce4230732d55c8a8bddec211,41,54),(0x7d4bcf64abedd85214849e4bcee5ca,42,54),(0x213e55709d5f44b880caadfaf1eb9abff,43,44),(0x668b9f450c4869c555531b01ae963f20,43,47),(0x223c746490d0e80867e6dd8a998691fe,44,52),(0x16d0ac58f71591564a14064ddd1e3e19b,44,54),(0x78deeb22e31796b2cdb7800489d6f019,45,48),(0x22092c009ee1fda5268245a7d02494ec,47,49),(0x56d8a00ec3a9c2a26250ffd3261d0427,48,53),(0x25cf1a8cf086624e09257bfa8d060f022,53,56),(0x62677f46ed88a51f04f7ed948562f5f6,54,56),(0x155828672df7f39b1bf91de18408c82c4,54,57),(0x5f53aa14dc4552fb059949d51c868b14,55,56),(0x1aa4b2958ce9a39b2875cc3a31082eba4,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xad5e3692a322d5a006b70a6e95831bc,![1,4,0,1,2,-2,-1,0,-1,-3,-2,4,4]),(0x3275edcb4ed45bc12539050efc369ec0,![2,3,2,-3,1,-2,-1,0,-2,-1,-1,1,4]),(0x2508fbc27c4f638b80746692562eef9c,![0,1,-1,3,1,-1,-2,0,0,-1,4,2,3]),(0x13a9e433d38f98de2da8fba63884ec10,![4,3,0,-4,-2,-2,1,3,-2,-1,0,0,4]),(0x12ac0b107fdf45930bc9a59752b8c10,![25,-40,16,3,-2,0,23,-16,-14,-9,-2,22,-1]),(0x6e58124ccc8abd38487b5b09020edc,![24,-10,-4,15,4,1,-28,20,13,-29,40,-3,-25]),(0x2337138640b0809f9930af8132229c,![3,3,1,-1,0,-3,0,2,-1,-3,0,1,4]),(0x2d2110c1c0ebaa3552e1736093a170,![15,-2,-6,-35,-21,-4,17,40,-6,8,-16,-6,-33])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 151
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2393 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2393

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve2393 : AffineWireTree.Solves t2393 goal := N2393.conclusion
theorem solve2392 : AffineWireTree.Solves t2392 goal := N2392.conclusion
theorem solve2391 : AffineWireTree.Solves t2391 goal := AffineWireTree.combine t2391 l2391 goal solve2392 solve2393
theorem solve2390 : AffineWireTree.Solves t2390 goal := N2390.conclusion
theorem solve2389 : AffineWireTree.Solves t2389 goal := AffineWireTree.combine t2389 l2389 goal solve2390 solve2391
theorem solve2388 : AffineWireTree.Solves t2388 goal := N2388.conclusion
theorem solve2387 : AffineWireTree.Solves t2387 goal := AffineWireTree.combine t2387 l2387 goal solve2388 solve2389
theorem solve2386 : AffineWireTree.Solves t2386 goal := N2386.conclusion
theorem solve2385 : AffineWireTree.Solves t2385 goal := N2385.conclusion
theorem solve2384 : AffineWireTree.Solves t2384 goal := AffineWireTree.combine t2384 l2384 goal solve2385 solve2386
theorem solve2383 : AffineWireTree.Solves t2383 goal := N2383.conclusion
theorem solve2382 : AffineWireTree.Solves t2382 goal := N2382.conclusion
theorem solve2381 : AffineWireTree.Solves t2381 goal := AffineWireTree.combine t2381 l2381 goal solve2382 solve2383
theorem solve2380 : AffineWireTree.Solves t2380 goal := AffineWireTree.combine t2380 l2380 goal solve2381 solve2384
theorem solve2379 : AffineWireTree.Solves t2379 goal := N2379.conclusion
theorem solve2378 : AffineWireTree.Solves t2378 goal := N2378.conclusion
theorem solve2377 : AffineWireTree.Solves t2377 goal := N2377.conclusion
theorem solve2376 : AffineWireTree.Solves t2376 goal := AffineWireTree.combine t2376 l2376 goal solve2377 solve2378
theorem solve2375 : AffineWireTree.Solves t2375 goal := N2375.conclusion
theorem solve2374 : AffineWireTree.Solves t2374 goal := AffineWireTree.combine t2374 l2374 goal solve2375 solve2376
theorem solve2373 : AffineWireTree.Solves t2373 goal := N2373.conclusion
theorem solve2372 : AffineWireTree.Solves t2372 goal := AffineWireTree.combine t2372 l2372 goal solve2373 solve2374
theorem solve2371 : AffineWireTree.Solves t2371 goal := N2371.conclusion
theorem solve2370 : AffineWireTree.Solves t2370 goal := AffineWireTree.combine t2370 l2370 goal solve2371 solve2372
theorem solve2369 : AffineWireTree.Solves t2369 goal := N2369.conclusion
theorem solve2368 : AffineWireTree.Solves t2368 goal := AffineWireTree.combine t2368 l2368 goal solve2369 solve2370
theorem solve2367 : AffineWireTree.Solves t2367 goal := AffineWireTree.combine t2367 l2367 goal solve2368 solve2379
theorem solve2366 : AffineWireTree.Solves t2366 goal := AffineWireTree.combine t2366 l2366 goal solve2367 solve2380
theorem solve2365 : AffineWireTree.Solves t2365 goal := AffineWireTree.combine t2365 l2365 goal solve2366 solve2387
theorem solve2364 : AffineWireTree.Solves t2364 goal := N2364.conclusion
theorem solve2363 : AffineWireTree.Solves t2363 goal := N2363.conclusion
theorem solve2362 : AffineWireTree.Solves t2362 goal := AffineWireTree.combine t2362 l2362 goal solve2363 solve2364
theorem solve2361 : AffineWireTree.Solves t2361 goal := N2361.conclusion
theorem solve2360 : AffineWireTree.Solves t2360 goal := AffineWireTree.combine t2360 l2360 goal solve2361 solve2362
theorem solve2359 : AffineWireTree.Solves t2359 goal := N2359.conclusion
theorem solve2358 : AffineWireTree.Solves t2358 goal := N2358.conclusion
theorem solve2357 : AffineWireTree.Solves t2357 goal := AffineWireTree.combine t2357 l2357 goal solve2358 solve2359
theorem solve2356 : AffineWireTree.Solves t2356 goal := N2356.conclusion
theorem solve2355 : AffineWireTree.Solves t2355 goal := N2355.conclusion
theorem solve2354 : AffineWireTree.Solves t2354 goal := N2354.conclusion
theorem solve2353 : AffineWireTree.Solves t2353 goal := AffineWireTree.combine t2353 l2353 goal solve2354 solve2355
theorem solve2352 : AffineWireTree.Solves t2352 goal := AffineWireTree.combine t2352 l2352 goal solve2353 solve2356
theorem solve2351 : AffineWireTree.Solves t2351 goal := N2351.conclusion
theorem solve2350 : AffineWireTree.Solves t2350 goal := N2350.conclusion
theorem solve2349 : AffineWireTree.Solves t2349 goal := N2349.conclusion
theorem solve2348 : AffineWireTree.Solves t2348 goal := N2348.conclusion
theorem solve2347 : AffineWireTree.Solves t2347 goal := N2347.conclusion
theorem solve2346 : AffineWireTree.Solves t2346 goal := AffineWireTree.combine t2346 l2346 goal solve2347 solve2348
theorem solve2345 : AffineWireTree.Solves t2345 goal := AffineWireTree.combine t2345 l2345 goal solve2346 solve2349
theorem solve2344 : AffineWireTree.Solves t2344 goal := AffineWireTree.combine t2344 l2344 goal solve2345 solve2350
theorem solve2343 : AffineWireTree.Solves t2343 goal := AffineWireTree.combine t2343 l2343 goal solve2344 solve2351
theorem solve2342 : AffineWireTree.Solves t2342 goal := AffineWireTree.combine t2342 l2342 goal solve2343 solve2352
theorem solve2341 : AffineWireTree.Solves t2341 goal := AffineWireTree.combine t2341 l2341 goal solve2342 solve2357
theorem solve2340 : AffineWireTree.Solves t2340 goal := AffineWireTree.combine t2340 l2340 goal solve2341 solve2360
theorem solve2339 : AffineWireTree.Solves t2339 goal := AffineWireTree.combine t2339 l2339 goal solve2340 solve2365
theorem solve2338 : AffineWireTree.Solves t2338 goal := N2338.conclusion
theorem solve2337 : AffineWireTree.Solves t2337 goal := N2337.conclusion
theorem solve2336 : AffineWireTree.Solves t2336 goal := N2336.conclusion
theorem solve2335 : AffineWireTree.Solves t2335 goal := N2335.conclusion
theorem solve2334 : AffineWireTree.Solves t2334 goal := AffineWireTree.combine t2334 l2334 goal solve2335 solve2336
theorem solve2333 : AffineWireTree.Solves t2333 goal := N2333.conclusion
theorem solve2332 : AffineWireTree.Solves t2332 goal := N2332.conclusion
theorem solve2331 : AffineWireTree.Solves t2331 goal := AffineWireTree.combine t2331 l2331 goal solve2332 solve2333
theorem solve2330 : AffineWireTree.Solves t2330 goal := AffineWireTree.combine t2330 l2330 goal solve2331 solve2334
theorem solve2329 : AffineWireTree.Solves t2329 goal := N2329.conclusion
theorem solve2328 : AffineWireTree.Solves t2328 goal := N2328.conclusion
theorem solve2327 : AffineWireTree.Solves t2327 goal := AffineWireTree.combine t2327 l2327 goal solve2328 solve2329
theorem solve2326 : AffineWireTree.Solves t2326 goal := AffineWireTree.combine t2326 l2326 goal solve2327 solve2330
theorem solve2325 : AffineWireTree.Solves t2325 goal := AffineWireTree.combine t2325 l2325 goal solve2326 solve2337
theorem solve2324 : AffineWireTree.Solves t2324 goal := AffineWireTree.combine t2324 l2324 goal solve2325 solve2338
theorem solve2323 : AffineWireTree.Solves t2323 goal := N2323.conclusion
theorem solve2322 : AffineWireTree.Solves t2322 goal := N2322.conclusion
theorem solve2321 : AffineWireTree.Solves t2321 goal := N2321.conclusion
theorem solve2320 : AffineWireTree.Solves t2320 goal := N2320.conclusion
theorem solve2319 : AffineWireTree.Solves t2319 goal := AffineWireTree.combine t2319 l2319 goal solve2320 solve2321
theorem solve2318 : AffineWireTree.Solves t2318 goal := N2318.conclusion
theorem solve2317 : AffineWireTree.Solves t2317 goal := AffineWireTree.combine t2317 l2317 goal solve2318 solve2319
theorem solve2316 : AffineWireTree.Solves t2316 goal := AffineWireTree.combine t2316 l2316 goal solve2317 solve2322
theorem solve2315 : AffineWireTree.Solves t2315 goal := AffineWireTree.combine t2315 l2315 goal solve2316 solve2323
theorem solve2314 : AffineWireTree.Solves t2314 goal := AffineWireTree.combine t2314 l2314 goal solve2315 solve2324
theorem solve2313 : AffineWireTree.Solves t2313 goal := AffineWireTree.combine t2313 l2313 goal solve2314 solve2339
theorem solve2312 : AffineWireTree.Solves t2312 goal := N2312.conclusion
theorem solve2311 : AffineWireTree.Solves t2311 goal := N2311.conclusion
theorem solve2310 : AffineWireTree.Solves t2310 goal := AffineWireTree.combine t2310 l2310 goal solve2311 solve2312
theorem solve2309 : AffineWireTree.Solves t2309 goal := N2309.conclusion
theorem solve2308 : AffineWireTree.Solves t2308 goal := AffineWireTree.combine t2308 l2308 goal solve2309 solve2310
theorem solve2307 : AffineWireTree.Solves t2307 goal := N2307.conclusion
theorem solve2306 : AffineWireTree.Solves t2306 goal := N2306.conclusion
theorem solve2305 : AffineWireTree.Solves t2305 goal := N2305.conclusion
theorem solve2304 : AffineWireTree.Solves t2304 goal := N2304.conclusion
theorem solve2303 : AffineWireTree.Solves t2303 goal := AffineWireTree.combine t2303 l2303 goal solve2304 solve2305
theorem solve2302 : AffineWireTree.Solves t2302 goal := N2302.conclusion
theorem solve2301 : AffineWireTree.Solves t2301 goal := AffineWireTree.combine t2301 l2301 goal solve2302 solve2303
theorem solve2300 : AffineWireTree.Solves t2300 goal := AffineWireTree.combine t2300 l2300 goal solve2301 solve2306
theorem solve2299 : AffineWireTree.Solves t2299 goal := AffineWireTree.combine t2299 l2299 goal solve2300 solve2307
theorem solve2298 : AffineWireTree.Solves t2298 goal := N2298.conclusion
theorem solve2297 : AffineWireTree.Solves t2297 goal := AffineWireTree.combine t2297 l2297 goal solve2298 solve2299
theorem solve2296 : AffineWireTree.Solves t2296 goal := AffineWireTree.combine t2296 l2296 goal solve2297 solve2308
theorem solve2295 : AffineWireTree.Solves t2295 goal := N2295.conclusion
theorem solve2294 : AffineWireTree.Solves t2294 goal := N2294.conclusion
theorem solve2293 : AffineWireTree.Solves t2293 goal := AffineWireTree.combine t2293 l2293 goal solve2294 solve2295
theorem solve2292 : AffineWireTree.Solves t2292 goal := AffineWireTree.combine t2292 l2292 goal solve2293 solve2296
theorem solve2291 : AffineWireTree.Solves t2291 goal := AffineWireTree.combine t2291 l2291 goal solve2292 solve2313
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
    have v2291 : Valid t2291 x := by
      refine push_valid 38 t2175 ⟨negLinear l2175, true⟩ x v2175 ?_
      change 0 < evalLinear (negLinear l2175) x
      rw [evalLinear_neg, e2175]
      exact neg_pos.mpr (hneg 3470 (by decide))
    exact solve2291 x (fun j => hw.nonneg _) (weights_mass w hw) v2291
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := W113Vega13.PhysicalCase.solution
