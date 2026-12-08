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
def t2394 := AffineClosure.negative t2174 l2174
def l2394 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t2395 := AffineClosure.positive t2394 l2394
def l2395 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t2396 := AffineClosure.positive t2395 l2395
def l2396 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t2397 := AffineClosure.positive t2396 l2396
def l2397 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t2398 := AffineClosure.positive t2397 l2397
def l2398 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2399 := AffineClosure.positive t2398 l2398
def t2400 := AffineClosure.negative t2398 l2398
def l2400 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t2401 := AffineClosure.positive t2400 l2400
def t2402 := AffineClosure.negative t2400 l2400
def l2402 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t2403 := AffineClosure.positive t2402 l2402
def l2403 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2404 := AffineClosure.positive t2403 l2403
def t2405 := AffineClosure.negative t2403 l2403
def t2406 := AffineClosure.negative t2402 l2402
def l2406 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t2407 := AffineClosure.positive t2406 l2406
def t2408 := AffineClosure.negative t2406 l2406
def t2409 := AffineClosure.negative t2397 l2397
def l2409 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,1]
def t2410 := AffineClosure.positive t2409 l2409
def t2411 := AffineClosure.negative t2409 l2409
def l2411 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2412 := AffineClosure.positive t2411 l2411
def t2413 := AffineClosure.negative t2411 l2411
def t2414 := AffineClosure.negative t2396 l2396
def l2414 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t2415 := AffineClosure.positive t2414 l2414
def l2415 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2416 := AffineClosure.positive t2415 l2415
def t2417 := AffineClosure.negative t2415 l2415
def t2418 := AffineClosure.negative t2414 l2414
def l2418 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2419 := AffineClosure.positive t2418 l2418
def t2420 := AffineClosure.negative t2418 l2418
def t2421 := AffineClosure.negative t2395 l2395
def l2421 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2422 := AffineClosure.positive t2421 l2421
def l2422 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2423 := AffineClosure.positive t2422 l2422
def l2423 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t2424 := AffineClosure.positive t2423 l2423
def t2425 := AffineClosure.negative t2423 l2423
def l2425 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2426 := AffineClosure.positive t2425 l2425
def t2427 := AffineClosure.negative t2425 l2425
def t2428 := AffineClosure.negative t2422 l2422
def l2428 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t2429 := AffineClosure.positive t2428 l2428
def t2430 := AffineClosure.negative t2428 l2428
def t2431 := AffineClosure.negative t2421 l2421
def l2431 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2432 := AffineClosure.positive t2431 l2431
def t2433 := AffineClosure.negative t2431 l2431
def l2433 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2434 := AffineClosure.positive t2433 l2433
def t2435 := AffineClosure.negative t2433 l2433
def l2435 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2436 := AffineClosure.positive t2435 l2435
def t2437 := AffineClosure.negative t2435 l2435
def t2438 := AffineClosure.negative t2394 l2394
def l2438 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t2439 := AffineClosure.positive t2438 l2438
def t2440 := AffineClosure.negative t2438 l2438
end W113Vega13.C00

namespace W113Vega13.C00.N2399
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2399
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2399.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x46ee22a4b431f88ea2c6a,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020136020a020706]⟩,⟨2,0x164be51b3094b429c2060,0x111001020011,[.raw 2 0x357dff5 10 0x136020a04012c020704]⟩,⟨2,0xa67a4eb70673e1563aea2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xc8846c5bf683c4416cb3e,0x101001020011,[.raw 2 0x377dff5 10 0x13602012c020a020706]⟩,⟨2,0xe9e366934deaef010d2dc,0x110101010002,[.raw 2 0x35dddff 10 0x1340201320130012f06]⟩,⟨2,0x9aaccbe5f8992331a9fee,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x586957d85b0e42a28cb5a,0x100101011002,[.raw 2 0x37ddd7f 23 0x133020a340532052e052d0a22021804160214020e0f13]⟩,⟨2,0x2bd70015247e4e7abe18a,0x1001000112001,[.raw 2 0x1f7f5fd 8 0x13502012f020704]⟩,⟨2,0x205e9375a3c5745e92040,0x110101001210,[.raw 2 0x35ddf77 21 0x12f020a350a3405320f2e052d0a220818020e0f11]⟩,⟨2,0x9b7ea09ea7238b974640,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x2c935526f263e74cae5cc,0x110011000112,[.raw 2 0x35f5fd7 25 0x12e0201e1354b31322c032a02293224141f1e1d3c1801e113]⟩,⟨2,0x35d56eeff1517afe15894,0x110111200110,[.raw 2 0x35d5fd7 33 0x4b3401962e4b2d192b022a0129022732246422321e0a1d28180a1401c81b013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2399.length) := [(0xd36e1c45b4a28ae7b5a0,7,40),(0x2c3efc85c5456182fc02c,10,40),(0x7746b035d41833ff3175e,10,42),(0xb746686ed784ce163410,13,16),(0x92e97f4c194c67c09b8f4,13,18),(0x23527e40182f9573a281c,13,21),(0x34d3748bc166a79ac9d0c,13,35),(0x17d66ff9da28765de9c66,13,39),(0x6332ca2f22ac852048892,13,46),(0x4164478d31e93d42a0964,14,14),(0x369350acf163c9d19f468,14,15),(0x75b716e8f73228b58b130,14,22),(0x5305f8a87ab181cb5e380,14,26),(0x11221f13638278ab2591e8,14,35),(0xcb3890f57f90fdb95d492,14,46),(0x217a3ef22980de163a86f6,15,44),(0x13e7581776f1c36a10fb16,15,51),(0x6a70cad6fcade02cd5014,15,53),(0x4bfda31af16a882d3f0d4,16,16),(0x359ad42afd015b5e9b53c,16,26),(0x73e4d0f73ddd84b07baa4,16,32),(0x39e6c15813bb87a343b64,16,33),(0x19e617448a39ec1ac64456,16,46),(0x1c1e90221234a143dc45c,16,51),(0x19923ea251a1f1c3849d8a,16,54),(0x944e2082f46f727f421a4,17,45),(0x8f9aef56da254a451ff86,19,45),(0x10d92c4853fae4c4250c50,19,46),(0x6f5bed88bb9a14f90e5ec,19,54),(0x1ea06d50ce6ab00ada1b8,20,35),(0xa8b4ef9804ceeca3bf62,20,40),(0x6f5bed88bb9a14f90e5ec,20,54),(0xbad29981280d459c67ba,22,38),(0x30f22ab6d67d105988074,23,43),(0x111d4d4217150e2e7b61c0,23,54),(0x230a8811ed857b57f532c,24,24),(0x976434c87d228e40a2758,24,27),(0xb49ca2469878bca1bf9b0,24,28),(0x121d19f30dd8149c3dbe8,24,42),(0x2a86a1eb33329b167c3a8,25,29),(0x8d07ed0c850d44179599e,25,43),(0x2c61d020de893b164a08c0,26,35),(0x24c2d0ce6a0587cba9edd8,26,53),(0x16564b548ee67082114da,27,45),(0x666920f093734f2028986,27,52),(0x16fce4454e703429a77a2,28,45),(0x1bff4ae63f08505032ffe4,28,52),(0x429ce6184b3b8c898f604,29,30),(0x8c454b73f13f946072b8a,29,45),(0x1b92d805fd43e7b0cd806,30,39),(0x58de779c2cedc9da5f3b6,31,52),(0x149d24a7c2f04741266fe,32,39),(0xae845334edac5be04aefc,33,43),(0xe1e1c5c4ed055709d6b18,33,45),(0x5accbf72ff54751ee5966,33,46),(0x1e2f7607ec2f969fe80c70,33,51),(0x85c4a173adc126be4ab6a,33,52),(0xbae3931b9bd8d81f11666,33,54),(0x18c2b1403914f7440fe,34,42),(0x2acf70d5a0b0226fe2630,35,39),(0x345c209603a981ea1374e,35,42),(0x83163c5552bd07e65ba62,36,38),(0x3fffa2bcc8e5769d0ba1b,38,44),(0x11a85d0768cd65ed7bd16,38,48),(0xb31016de2d36d02c3471,38,53),(0xb24400372698bcf45c6e,39,45),(0x733d37e71e0ba2bb07d3,39,49),(0x1309e58b962f90d78abc2,39,52),(0x1776f2e606f51c5b6e8,40,40),(0x1b8831fe8a02561c4b11d,40,48),(0x7d9d64c6928d664b844f,40,52),(0xda30e6e4720a6f6b162,41,46),(0x39b5b81044e4cb8e2707,41,47),(0x127c119e81b80052b0c55,41,51),(0x1c1fa062124746cf6939,41,52),(0x1ac9c205a6b41a8c890b9,41,54),(0x24cd51ab83a399fa7dc49,42,52),(0x1b2b40b71580dd3b8f8d,42,54),(0x68aebd12c46b3eeb8b006,43,44),(0x3173147e21faec007368bb,44,54)]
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
theorem conclusion : AffineWireTree.Solves t2399 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2399

namespace W113Vega13.C00.N2401
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2401
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2401.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x10d23ac4a9374cf89850a,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020137020a04]⟩,⟨2,0x3c6c6b35e03ca08f9c176,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1eb31a6c9859c1fff565c,0x101021010011,[.raw 2 0x377ddf5 6 0x13702013602]⟩,⟨2,0x3bbaefc6fff5996e4a8d0,0x110101010002,[.raw 2 0x35dddff 10 0x1340201320130012f06]⟩,⟨2,0xc857732bdcf3a8313bce,0x111011020011,[.raw 2 0x3575ff5 8 0x137020a04012c02]⟩,⟨2,0xec7732e0d635633802ac,0x1001000112001,[.raw 2 0x1f7f5fd 10 0x1350201370136012f06]⟩,⟨2,0x1ff672f8d53ea84ca95bc,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x2b8068c65d159f36962c6,0x100101011002,[.raw 2 0x37ddd7f 8 0x133020132020a04]⟩,⟨2,0x2ddb93b2f9260d001fe6,0x110101001210,[.raw 2 0x35ddf77 21 0x12f020a350a3405320f2e052d0a220818020e0f11]⟩,⟨2,0x123bb2057ad4779cb3dd6,0x1010120101100,[.raw 2 0x1ddf75f 6 0x13602013702]⟩,⟨2,0xb19052976056e339affa,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1360133012d020908012e02]⟩,⟨2,0x4c5b28dbb28221956f6c,0x110012000111,[.raw 2 0x35f7fd5 12 0x12e0201360133012d020908]⟩,⟨2,0x2c2937eaa17b3b70f9c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x3397b1e389f47cc2db4c,0x1001010110201,[.raw 2 0x1f775fd 21 0xa350a3405320f2e052d0a220818020e0f11012f02]⟩,⟨2,0x9256974c9e071bdbf5be,0x1001010101112,[.raw 2 0x1f77757 10 0x1320130012f06013402]⟩,⟨2,0x11d667709adcb8f531926,0x101011010012,[.raw 2 0x3775df7 14 0x137020136013501340132012f0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2401.length) := [(0x2ace32d42f42c021c0fa0,10,39),(0x12e1d5427420cfce062f4,10,42),(0x8cf0d1584036852885e0,13,14),(0x269da5363134db5f09e58,13,16),(0x10416863a6746a05e7408,13,17),(0x16b0837565e0e50c6d874,13,26),(0x3176a88f6b294a452ab3a,13,44),(0x13c3cda11758f364ce28,13,45),(0x3a3b18c3b11356ff96b88,13,51),(0x7518d91f0e463f522ad0c,13,53),(0x2c630bb1a4b9a901fd6d8,14,14),(0x1809e7747ca6b3b54abdc,14,26),(0x24af4655cacb750cf6eb4,14,32),(0x528e1c36d5b80d65ca614,14,35),(0x20da8249fc5d52594569c,14,45),(0xb73cd68ed957b574f6a18,14,46),(0x5c1c33136ec596c92c684,14,53),(0x71e66dd6b24481d21fb02,15,51),(0x3bc3824702c31229fa43c,15,53),(0x1149a7426cdc90ebd3f04,16,35),(0x63f7ff29aa8586e389016,16,43),(0x35ce8a4236c2fa681c796,16,45),(0x31ea779eddaed532e48ce,16,46),(0x6068e71e7293897848360,16,47),(0xb27da835b1f0a292e0d4,16,55),(0x4faf01ba1789777b2d5d4,17,43),(0xcec3459e13d020a1e2c40,17,45),(0x1927e7b2f5fb041ddaac8,17,51),(0x7a552cdc58ee032ee0f0,17,53),(0x1832f6f132433dd63ffae,18,51),(0x3d45c0c73047b37a6feb8,19,35),(0x2734d6687ec64f829edc,19,43),(0x4c1f213d7339b3063d92,19,45),(0x740420dda62cfdcf5be2a,19,46),(0x3a42e7f33c2af2a98d0e4,19,53),(0x137467039ba09acf49578,19,55),(0x1bcd238eccc6ac446cce0,20,35),(0x18dc71caa1c30ee7564,20,38),(0x10592ef6f5e6d1d397ac,22,22),(0x176c2479917eeeb521a90,23,29),(0x2e2974e773c28c7b6c880,23,43),(0x91de0951dd52c0bab4ca,23,53),(0x3179ea0af898a7047ae4a,23,55),(0x2fdbcba823adc24bdc1b4,24,27),(0xfa71fd1d0a0e8c841b48,24,28),(0x234d05e47e467e3d306e4,24,32),(0x9dd4ad874d2f3e40ffc,24,38),(0x4f16675e19c362b5d39e,24,42),(0x31f2045b7ac3c58e83048,25,29),(0x3438d9985231f83c27924,26,35),(0xd2dd60d4a02275495b6a,26,45),(0xbbeddd3be5abac64e6db0,26,53),(0x4765767be0c6a76df388,27,29),(0x3911744136cd6e577c654,27,52),(0x2f6d432f6f3cedbfeca4,29,39),(0x10553da516b509d323e240,29,52),(0x17781d5ec22f1e51bb24,30,39),(0x80d155413565782e7d7c4,33,43),(0x3d79e5206ae75ac229fe6,33,45),(0xa2cb14c1cae22a21f586a,33,51),(0x7fcd1a486d44fe04f83e,35,41),(0xe95f3f27228a5787c8ec,35,42),(0x26e0167ce9fde1a650f8c,36,38),(0x5597c33d652e119335bd,38,50),(0x14d56a1894bb3dfdae018,38,53),(0x19c4449c370a490c644b,38,54),(0xb4a4ad39bb1807aa694e,39,47),(0xa8d75e85580e08065d42,39,52),(0x9bf0093f17e064bd9e54,39,54),(0x16cbb219762712f5d8998,39,55),(0x3eb64626b215dfdc8229,40,47),(0x66c1ea710973ab8b10d,40,51),(0x5be4be7c0a578fac1185,40,53),(0x334fb6ac9157eb272157,41,47),(0x5e32a3f135b7e35408f7,41,55),(0x5d79defe0d100e5f492bb,43,44)]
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
theorem conclusion : AffineWireTree.Solves t2401 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2401

namespace W113Vega13.C00.N2404
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2404
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2404.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x9c87221b1099b82a456b2,0x101201010011,[.raw 2 0x377ddf5 8 0x138020104013602]⟩,⟨2,0x23854e7314f7285460ee4,0x1000200110100,[.raw 2 0x1fff5df 10 0x1390201310209020706]⟩,⟨2,0xf830ed23679c1289b2622,0x110101010002,[.raw 2 0x35dddff 10 0x1340201320130012f06]⟩,⟨2,0x1458cb1a521056e9e2ff78,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x464370ec615abc41df2d2,0x1001010111002,[.raw 2 0x1f7757f 25 0x130021e391e381e371e321e311e2f3c2e012a0a210c1d7315]⟩,⟨2,0x24dda1143bfc039524d5a,0x1001010211001,[.raw 2 0x1f77d7d 32 0x130024b3919386437193219317d2e4b2d4b2b022a03276423321e3c1d01fa1b]⟩,⟨2,0xa003c3beecf24211246f4,0x1010210101100,[.raw 2 0x1df775f 8 0x136020138020104]⟩,⟨2,0x8c0deb8b36fd7a76acc52,0x110102001110,[.raw 2 0x35dff57 14 0x12f02013801360130012e012d0a]⟩,⟨2,0x53df5f2dca8af4be86182,0x1001200110100,[.raw 2 0x1f7f5df 10 0x1390209040131020704]⟩,⟨2,0x8c8736be5f39af5b7142e,0x1001210110100,[.raw 2 0x1f775df 25 0x1439052e05250a230a22021d061b02191018040d2815013102]⟩,⟨2,0x645ef57469f54ff8e84c,0x110111200110,[.raw 2 0x35d5fd7 36 0x2de39323203902e01af2d322b1229072601fa22142002f21e018c1b141408fe19013502]⟩,⟨2,0x544f2084c033a6f2f8e,0x110112001110,[.raw 2 0x35d7f57 16 0x12f020704013801370130012e012d0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2404.length) := [(0xad16b7ab0dd4bfdec6776,7,40),(0x6242d27e3322a8a2c8ed8,13,14),(0x7a2b18c07880814ebd910,13,16),(0x4d84b2f244b5a405db004,13,25),(0x1a76f984c5a46eec0c4dc,13,39),(0x166fe242b1b94e9035fbca,13,44),(0xd426e3ab33e0a32f97f06,13,45),(0x65102b394551956dd818a,13,48),(0x81bed758db01192c92d00,13,51),(0x3e434df3cb1ba892453c94,13,53),(0x1ae08662c0439ed8fa30f2,13,57),(0xf5a70e3b7fd6a596f651c,14,43),(0x1a02cff492411108962f8,14,45),(0x4973def8c73a5a56ede85a,14,46),(0x1498fddcde5283de7342c,14,51),(0x1e0abd3b6e73f7ccbb2908,14,53),(0x1721c530c521c45a7eac5a,15,51),(0x16856199f1185cf7c6362,16,38),(0x192c5492932e9cf284e7d4,16,43),(0x8883526ede394da3f890a,16,45),(0x35bcc94aa0018e3cb72088,16,46),(0x16e969754d2295be897b9e,16,47),(0x10417fbce07aad98789612,17,53),(0xd0133eae0bcafbb0a57dc,18,45),(0x7caf2a7b4e2765be15f2,18,46),(0x2eda1bdf68424e7a4c59d8,19,35),(0xe1789dc15bd0357615c02,19,45),(0xc7e05664fe4554c4e342a,19,46),(0x321a44dd4a7d7d9526f20c,20,35),(0x83973a04865d3edf0568,20,38),(0x2ba6475e8dd19ecdb305e,20,45),(0x22cbf29f4612661df3e9c,23,35),(0xb201412c32b47e8fc237e,23,43),(0x1ab8157494b98d5333d70a,23,46),(0x6029c742a2448e9883c3c,24,39),(0x1cc1f2a3742e64808b538,24,41),(0x9eddfa77fc03662e1fc10,24,52),(0x6536a37c35b32c64daeb4,24,57),(0x5840b58e21fc02f493b4c,25,43),(0x74ba106a568c00f2db1e4,25,56),(0x2c827777b50151add25570,26,43),(0x1090d8798a30d7d05a0b62,26,45),(0x1689579a2efc08806137e0,26,46),(0x185069d3be1b81a6ddee68,26,51),(0x337aa4b9f38654cc6ac442,26,53),(0x1122675f265e17852b1ebe,27,56),(0x1edcb9326933faffbd8e8,28,29),(0x1d7114b474dfe32fcfe68,28,56),(0x9f316f552ca27d9fc9168,29,29),(0xcddbd22b12a2c19c7cde8,29,30),(0x24a40c54dab768f4dd0de,29,39),(0xd88aab4ef0a19a4d2240c,29,49),(0x364f1b4f15208cfa9e17d4,29,56),(0x40698e2f6cb424f1d4b04,30,56),(0x2e8921245a47417ff08e80,31,35),(0x6df604d1bcdf9bae20848,32,49),(0x468385b370a2afdace2bba,32,51),(0x3bda984aa0aa8cbdea36,33,45),(0x84ecd3a3e69810544fa0c,35,39),(0xbf6ca715f175da66409c,35,40),(0x660f24d3fba2edd20c5b8,35,41),(0x66d10f0ea26cb55a0e14,36,38),(0x2f332f52d2a5fb1497d5,38,39),(0x1c67e44121a64bf69eecc,38,48),(0x2cd350d03632a3e1bf3a1,38,53),(0x1d3626eaeed04a3bf6dcf,38,54),(0x507068e2b8baa361af4f9,38,57),(0x1145b8001310fdb19f5bf,39,45),(0xe0ae9baa6daf562f4e660,39,46),(0x4d3c2b9ae2da90152014a,39,47),(0x674ef44aedacc8f9f5111,39,53),(0xc381ca16fce352360dcc,41,51),(0x48fda60c9b0e272aac4010,43,49),(0x12392f2c990e2e40cf0578,43,50),(0x3382e59fc774aa55d010cf,43,53),(0x3e7231876a36a37e6691fe,43,57),(0x95aae8d6821a169126b21,47,55),(0x39b88ddf968aa144f2ca4,47,57),(0x1199af1778ef1523164fd8,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2404 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2404

namespace W113Vega13.C00.N2405
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2405
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2405.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2a31c640153e9027a13138,0x101201010011,[.raw 2 0x377ddf5 8 0x138020104013602]⟩,⟨2,0x45f601f26e71a5e86392b6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x29e796422f83177e97f216,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b0205390a37052e0525021d061902160f0f]⟩,⟨2,0x260bf929cc4fbc7101df62,0x110101010002,[.raw 2 0x35dddff 10 0x1340201390132012c06]⟩,⟨2,0xfe09c2f6f2f5896b36570,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0xd61b7b12a1cce704264d8,0x1001010111002,[.raw 2 0x1f7757f 29 0x130020f38323723332d32282f552e052d1e2c012a0a241e1d02107819]⟩,⟨2,0xad7936908cce161cb75f4,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x5f43818837843f8d7bc7a,0x110102001110,[.raw 2 0x35dff57 14 0x12f02013801360130012e012d0a]⟩,⟨2,0xd9ac03f019274c84fbb4a,0x1010210101100,[.raw 2 0x1df775f 8 0x136020138020104]⟩,⟨2,0x7bb46165130d4eed86b66,0x100101011002,[.raw 2 0x37ddd7f 23 0x1330205370532052e0a22021d021802160215020d0f13]⟩,⟨2,0x1b7bd395602981ce21ba4,0x1001000112001,[.raw 2 0x1f7f5fd 8 0x13502012f020704]⟩,⟨2,0x876b9605d846cd2428ba0,0x1001000111002,[.raw 2 0x1f7f57f 17 0x135021e2e192c01290a240a1f0c1b3c0d]⟩,⟨2,0x12cded855306c790b0c494,0x1001012110001,[.raw 2 0x1f775fd 14 0x13801360130012e012d0a012f02]⟩,⟨2,0x7dd57c2408a0266488e7e,0x1001102111000,[.raw 2 0x1f5f57f 29 0xa390538283714352333142f412d012701260a1d0e1814177319012e02]⟩,⟨2,0x1137602d963717c63afcd8,0x110101001210,[.raw 2 0x35ddf77 21 0x12f020a350a3405320f2e052d0a220818020e0f11]⟩,⟨2,0x7836877f9fc24e3e11bd0,0x110111200110,[.raw 2 0x35d5fd7 39 0x323701963403c22e01c82d322b052a0429062701962402ac2201961e321d01821804bf1b013502]⟩,⟨2,0x316d9e801e3f740cecea,0x1001002110001,[.raw 2 0x1f7f5fd 16 0x13801370130012e012d0a012f020704]⟩,⟨2,0xfc1b00e4bc4dc120f940,0x1000102110100,[.raw 2 0x1fdf5df 14 0x1380136012e012d012c0a013902]⟩,⟨2,0xdcab9626df1b31e11c838,0x1010010101112,[.raw 2 0x1df7757 12 0x1370130012e020108013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2405.length) := [(0x1dac51142c60eeb54d2dca,7,40),(0x119572b4b7950946c35734,10,39),(0x882f5fb79241a4ffecaa8,13,14),(0x3cc1caacf97c92d3dbf004,13,16),(0x12785126d9ce7405c3ee74,13,17),(0x2cb24c275a0b41b9889df4,13,26),(0x21fea3e3ec13adfc490974,13,32),(0x2a700de426cb0c0a8d57e,13,39),(0x207e88132fda0933c6e456,13,46),(0x7e77240ad7e51cb9a73a0c,13,51),(0x5cc29ba4f3419f2f95cf50,13,53),(0x197bade872ef93ac4a3ecc,14,14),(0x137e5cb3353598111af288,14,26),(0x1a7eb854e71a463b50908c,14,53),(0x3f23a8eeb154b0354af3b8,15,51),(0xa326afc472392b76a4889c,16,43),(0x755f263fd5ee4b9badcfc4,16,46),(0x8ee723998bb3a8cb1c693e,17,43),(0x5eb7cb084100d271f28fe,17,51),(0xaee6cb0860ceb194c8bb6,18,57),(0x205a121012e87595b9a08a,19,43),(0x2b0cce1cdb1c95460585e8,19,45),(0x26b7a4d75963db2bf36fc4,19,46),(0x33cfa5533f4aff088abcda,19,53),(0x595d8bb38aabbc44f99e8,20,32),(0x23df8717028f1797958648,20,35),(0x25fcf93e4ffa25e75a12a,20,46),(0x2033e165292e3c3a2ced00,21,45),(0x16846a28050378c9fd6124,23,35),(0x115ea0183b9cfebb0a38e4,23,57),(0x98a0729c1b49674107b5c,24,28),(0x2bf6c2f697b00c941adeec,24,30),(0x89157302b34aa5c0685c68,24,35),(0x3f8221b7e3c78a4884510,24,38),(0x230eece28817cc55a7d2a,24,39),(0xf8ebfa78c22a7f7d1850,24,40),(0x4cea3bbf108ecb5846fac,24,41),(0x715a9bf20c7e91f15d24e,24,42),(0x1f1cdc7919f78a145303ea,24,43),(0x5aaf273ba766be9a8e854,25,25),(0xc2e395b182775d4fc7b70,25,29),(0x157ca1050353d1e047ce1c,26,35),(0x1f74cc24e58257513a8956,26,43),(0xc69e48e14d7fda81947ad8,26,53),(0x3701f0f6fa6411ca062ee8,27,29),(0x160297f209f2dfc241119e,27,56),(0x420efc1284235167b5ff8,29,30),(0x12960c192efaa9ecd3a6a,29,39),(0x7c63b5246dd5913a08f5e8,29,56),(0x8626e6c56d9ff6c1edfb10,32,49),(0x4b9c46320387715e6805c8,33,45),(0x194539e00a4e9c22edc26,33,46),(0x39bb5ce0891825f33fcb9e,33,51),(0x1d6669e625199a09fb4c66,33,57),(0xbc95ebdc5789471cbb3a,35,41),(0x19cca986343d3c4ccaf67e,36,38),(0x3fa748e5e6b366a8de1de,38,45),(0x7a4f74901cce3e36be716,38,48),(0xcde9b6c0f5e0d390c8c7,38,51),(0x7966e11e60f8fb0f9bbd8,38,53),(0x135a8674fe1d3afcf3b301,38,55),(0x11f9aaa4e3fd7b7ca1096c,39,45),(0x1530f468be4c7d247aef37,39,46),(0x7ebcb215b2e64657cc3d2,39,57),(0xf429053e56c3ec45a9c88,41,45),(0x22d4939c8d3140935585c,41,46),(0xc92097a83ec1953742d14,41,52),(0x9676b0096b82ab098dd29,41,53),(0x35a5d5c85f091bba3919f,41,55),(0x136d51de99e0d37b5049f,42,45),(0x16c3cbe6904f4c785e6cf4,42,46),(0xa1a5e105d73c4c65af674,42,57),(0x46df1859fb3838da865324,43,51)]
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
theorem conclusion : AffineWireTree.Solves t2405 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2405

namespace W113Vega13.C00.N2407
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2407
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2407.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x9f9bcbeecc32b0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1318859fd7c4220,0x100121100,[.raw 2 0x3fdf75f 22 0x13902012a01290128012701261421141a460d01af11]⟩,⟨2,0x7562095ab02d9ec,0x100111200,[.raw 2 0x3fdf57f 22 0x13902022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x9d0c01b08248d18,0x100211100,[.raw 2 0x3fdfd5f 33 0x139027d327d3102c52e052a09291228122705bc23018216018213018c0d088117]⟩,⟨2,0x434ae8110b9dc00,0x120101010001,[.raw 2 0x37dddfd 8 0x134020138020904]⟩,⟨2,0x14d8c489a4d5824,0x110101001210,[.raw 2 0x35ddf77 23 0x12f02053905350a340a32052e0a230618020e020d0f13]⟩,⟨2,0x424c7433498495c,0x1001000121001,[.raw 2 0x1f7f77d 24 0x135020196394b2f7d2e0329022732240a1d28183c0d7d13]⟩,⟨2,0x1139463150243bc,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x9f9bcbeecc32b0,0x1001000111002,[.raw 2 0x1f7f57f 17 0x135021e2e192c01290a240a1f0c1b3c0d]⟩,⟨2,0x9f9bcbeecc32b0,0x1111001020011,[.raw 2 0x157dff5 33 0xf37233505340a2f142d0a2b062102200a1d021304100e0e160d4b1b0139020704]⟩,⟨2,0x1c6368e1fdf8288,0x100101021001,[.raw 2 0x37ddf7d 29 0x1330223391938052d05250a231422081d021b08180215080e0c0d1e19]⟩,⟨2,0x9f9bcbeecc32b0,0x101101210001,[.raw 2 0x375ddfd 29 0x5390a3505340a330532052d0a2b0a250a23021d061b02191419013802]⟩,⟨2,0x21c8fa6b9f13fc,0x110101000112,[.raw 2 0x35ddfd7 29 0x32390a3405322331142e052d0f2c012a0a240a1d0210140e4119013002]⟩,⟨2,0x22bfc6cdbdbb74,0x1001010121001,[.raw 2 0x1f7777d 21 0x130020f390534052f052d021b0210020e040d0a11]⟩,⟨2,0x13f3797dd986560,0x1020010101110,[.raw 2 0x1ff7757 8 0x138020134020904]⟩,⟨2,0x7dd2d1832d1eb4,0x110101001012,[.raw 2 0x35ddf77 23 0x13102053905350a340a32052e0a230618020e020d0f13]⟩,⟨2,0x13f3797dd986560,0x1010010101210,[.raw 2 0x1df7777 23 0x138020539053505340533052d052b041b0218040e0a13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2407.length) := [(0x4f2f6313e4583c,3,41),(0x1cf80ec05f0fe2c,13,40),(0x7e912cea5747bc,13,41),(0x91194507a25ca0,14,39),(0xe73e3de00f40e4,14,42),(0x141cb4f4a0edec,15,39),(0x32b8e76a42105c,15,40),(0x27e6f2fbb30cac0,16,16),(0x13eb982f40dd598,16,18),(0x13fb5acc722f528,16,19),(0x27e6f2fbb30cac0,16,25),(0x20f028639419420,16,26),(0x1b7bc1ca81550d8,16,33),(0x5f66d03d36ffa,16,39),(0x465d5e7979c158,17,25),(0x186bfb5cde02bd8,18,25),(0x31e0afba9fcfd70,18,43),(0x1f089b3516f42f0,19,25),(0xf9b80a421cee78,19,26),(0x2ea93c0ca828d2,21,39),(0x56d0938cb2c90,22,42),(0x164836b28daa6c,23,41),(0x3171f01599e2d0,24,39),(0x13488d70d39010,24,40),(0x999fe71088b090,24,41),(0x3a9d0817c25dc0,25,26),(0x1f199b444b95084,26,51),(0x433dcc4be41a68,27,38),(0x8315b77835c848,27,42),(0xa30e48bf52e0cc,29,41),(0x81707670791a20,30,41),(0x154c56249059f8,31,39),(0x7c45205cd83fcc,33,39),(0x21a23310b11c08,33,41),(0x3394149734bbc54,33,49),(0xa9dfbc53dfb9f90,33,51),(0x26c3a818321a54,34,38),(0xaca0267db56d8c,34,40),(0x394f8db7539a8,34,42),(0x28e6810ec40b8e,38,39),(0xcfc3575fad4c8,38,41),(0xd03e7b99d035a,38,42),(0x1fe22c155733fc8,38,48),(0x29e7f237338b966,38,49),(0x168c0bf8ecdd84,38,50),(0x1bcf8c382fae540,38,51),(0xa5e1a33f042878,38,53),(0x454b8f50a0f1804,38,57),(0xcf6db15e5c92f,39,42),(0x4c867e2612d618,39,44),(0x150ecb4bf3dba0,39,46),(0xd82118cbefeebb,39,56),(0x5ef4eddf8edd86,40,46),(0x13179e7fb8bef2c,40,50),(0x5d5e7d056208c0,40,56),(0x1575cef8ed61e32,40,57),(0xf19266a3128e6c,41,45),(0x149ac8c31a40402,41,47),(0xcd8f119cc89938,41,51),(0x23922e67316f76c,41,57),(0xb14a0ea26514ac,42,46),(0xaf73e956553bfc,42,48),(0x15b9d68ded5703c,42,53)]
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
theorem conclusion : AffineWireTree.Solves t2407 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2407

namespace W113Vega13.C00.N2408
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2408.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x320c68bcb8c7049511102,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013902]⟩,⟨2,0x22cebaaf6e03e3d070a22,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013902]⟩,⟨2,0x66f48bf83f93b4adaea,0x110101010002,[.raw 2 0x35dddff 10 0x1340201320130012f06]⟩,⟨2,0x22e73cedfab703b3a7024,0x120101010001,[.raw 2 0x37dddfd 8 0x134020138020904]⟩,⟨2,0x3155448fc1cc913085c0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x2e36c1fcc763a04a8ae6,0x110101011002,[.raw 2 0x35ddd7f 10 0x1340130012f06013202]⟩,⟨2,0xd8f4a9e9f80a552d254e,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x166b8308c5a8f953f82,0x1001000211001,[.raw 2 0x1f7fd7d 39 0x13502323801c83403902e01c82d322b072a0229062701962402ac2201961e321d01821804bf1b]⟩,⟨2,0xce97428d63127ee77dc,0x1001010211001,[.raw 2 0x1f77d7d 37 0x1300201af376434323101c82e02932d01af2b012a0427322401c8221e1e0a1d461b02de1b]⟩,⟨2,0xcb4f2d56e5337c23b570,0x1001010111002,[.raw 2 0x1f7757f 10 0x1300201340132012f06]⟩,⟨2,0x1074df4f61d9aed82ccd8,0x1001000112001,[.raw 2 0x1f7f5fd 8 0x13502012f020704]⟩,⟨2,0x1d5add096a132ecd4b3c,0x1001000111002,[.raw 2 0x1f7f57f 17 0x135021e2e192c01290a240a1f0c1b3c0d]⟩,⟨2,0x3755859a3964aec42126,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0xb28db89b73d037ed6538,0x2111011000011,[.raw 2 0x3575ff5 6 0x13902012c02]⟩,⟨2,0x79a76f3fba815a3ae344,0x100101012001,[.raw 2 0x37dddfd 8 0x133020138020904]⟩,⟨2,0xce56fd24f1764e74b74e,0x1020010101110,[.raw 2 0x1ff7757 8 0x138020134020904]⟩,⟨2,0x42cfdbe2af51777f7d28,0x110101001012,[.raw 2 0x35ddf77 21 0x131020a350a3405320f2e052d0a220818020e0f11]⟩,⟨2,0x29793154c593061e4cb8,0x110012000111,[.raw 2 0x35f7fd5 12 0x12e0201360133012d020908]⟩,⟨2,0xbfb111fa0e0d3553f5fc,0x110101200110,[.raw 2 0x35ddfd7 37 0x1af376434323101c82e02932d01af2b012a0427322401c8221e1e0a1d461b02de1b013002]⟩,⟨2,0x3ec1eb92f458257acda8,0x101011210011,[.raw 2 0x3775df5 16 0x133012e012d0222020902070c013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2408.length) := [(0xdbe344a3f728fb700288,13,13),(0xba141ba32a6a962b918,13,25),(0x1d197cb07f2ce3cd6394,13,40),(0x365bdcdb515b6c20b637c,13,49),(0x31da1836bf200284048ba,13,51),(0x2669be2c0c90b400a8f4,13,57),(0x165a9fe9b18dde7cd9f78,14,14),(0x789c443a0b5198342dd9a,14,57),(0x1528d5fc7ab9a570c57ce,15,51),(0x2f803235204aac56b520,16,16),(0x25053103ba5daa735d4,16,26),(0x1230c9246b25a617f5bf8,16,33),(0x3c90d39de6754755774c0,16,56),(0x866d9bd04fb71c9c3794,17,45),(0x172e883cfeafada89601e,18,45),(0x2b99f1d26b87403be847a,19,43),(0x17fd58347f2bb48588032,19,56),(0x47c3604e3382c79aafe,20,38),(0xaa0e4fae668eb174402a,23,43),(0x334dd22995d4029b7b5a,23,45),(0xe7a3c0b999b56eb90898,24,24),(0x3b2173ef52f155b96e38,24,25),(0x69e435d8547335dcede0,24,39),(0x5af8355f6782c0a4e5ec,24,40),(0x587c3ba2d0f3ddd023a8,24,41),(0x7762a74ec751cc7e87be,24,42),(0x72fd893490577727e7c,25,38),(0x21a9ad98245a860db58b0,26,43),(0x74231a81827d1589be6a,26,51),(0x57df7ba203e05b27baea8,26,53),(0xf6aa56cec8fed5f29cc0,27,55),(0x4c396d41b67fb0d0c97c,29,29),(0x1063820978f3f564abac,29,32),(0x28351850a2d4da9b6f5a,29,38),(0x5d87d3322280424e0eae,29,41),(0x3888eb2730fee90450b8,29,42),(0xb455c2475e9cc87db66c,30,32),(0x8cfb2b5ce7ee09fd716e,30,43),(0x28f8c517ae61e57bad2e,30,55),(0xa550d11e7721d1fce2c,31,55),(0x7c05da96a7a0b51e370a,31,56),(0xa9728740eef20107fa0,32,39),(0x25cfbdee5d9e4154e3a,32,41),(0x1e8fa84da80b3018c7b24,33,45),(0x784eed5634da45e13d0f4,33,51),(0x149ac4aa2bd674117d37a,34,38),(0xa53ba9ddc40cada8dac2,35,40),(0x5dce848d689026dd713a,35,42),(0x1aa0747416b887200f40,36,38),(0x15da0862caa36855514,38,39),(0x1bcc6f76c2020f10d64a,38,45),(0xa1e59e5c6f3d06a1dea9,38,49),(0x91205b4e6d485367e28d,38,51),(0x4d2502b072bbcc6c7954,38,55),(0x591a50945534a6f34ac,39,43),(0x68181c2d79609bd21673,39,44),(0x5d64824665b91fcef2cf,39,45),(0x1090f7bffe6e2e19e9270,39,46),(0x9ab3bffb156776ce6e52,39,47),(0x3965eb97ff6f72c112e6,39,56),(0x4191cd34b0ee80dfbd31,40,48),(0x5feb55ecd8c75159bdf,40,56),(0x2d4677aea95c8698858e,41,43),(0xb168d5b8dab187d81a69,41,45),(0x8b6a7728d451671782fc,41,46),(0x83d9aa9c8855963c8ccd,41,47),(0xb38b8ce75fc80265fdfa,41,51),(0xa35a2770fa2258855f60,41,56),(0x44b58eddbcfe962a1693,42,43),(0xac312f5629e5d657bc3e,42,46),(0x85988f675b446cbe3694,42,53),(0x210833966c30174f02c1,42,56)]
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
theorem conclusion : AffineWireTree.Solves t2408 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2408

namespace W113Vega13.C00.N2410
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2410
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2410.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1fa78123838a8d18810,0x110101010002,[.raw 2 0x35dddff 10 0x1340201320130012f06]⟩,⟨2,0x37baa7a9dd64f277b0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x31c9d202b4fffd2422,0x100201011001,[.raw 2 0x37fdd7d 21 0x1330205350a340532052d0a2202180614020e0f11]⟩,⟨2,0x6bfc011c4b718bb9be,0x100101011002,[.raw 2 0x37ddd7f 23 0x1330205360535053405321422021804160215020e1413]⟩,⟨2,0x1a645803ab9936f91f0,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201360135013006]⟩,⟨2,0x10143823ee55b0fae0,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x7a2e038b7fbc1cdd60,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x2fc056c24ec5b2ce70,0x1001010111002,[.raw 2 0x1f7757f 10 0x1300201340132012f06]⟩,⟨2,0x130fc7fc592a1c6140,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x3a292f5f427ba368d0,0x1001210110100,[.raw 2 0x1f775df 19 0x5350a340532052d0a220818020e0f0f013102]⟩,⟨2,0x22d432f325e788b330,0x1001010101112,[.raw 2 0x1f77757 10 0x1320130012f06013402]⟩,⟨2,0x2386cc8e5ccb943d10,0x1011001020011,[.raw 2 0x1d7dff5 10 0x1360201350130012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2410.length) := [(0x918439498cd89ce23c,3,39),(0x13a027cb312631bb894,10,39),(0x2c889b6bf5cb67aac00,12,13),(0xf8dab5b21fcc67d220,13,13),(0x664b86bc778dda8960,13,24),(0xfcbc085afa15b69d20,13,48),(0x30b9be2ef3e5b7f5d30,13,49),(0x292886bdfa609e4de10,13,50),(0x2f81abdd6a325bedc6a,13,51),(0x69f6a7dc508423b540,14,14),(0x5cd63dfa4f27bf7e5d0,14,43),(0x1602278af5e22cb7a10,15,51),(0x45365fae083c56b4e0,16,24),(0x5f685a24b93457c4a0,16,46),(0x1ade9d30ed3729c7e10,16,47),(0xd2bd192e9bfc42da90,16,54),(0x4ee9d3219dbcd74f600,20,35),(0xfc0cd166389a49e30,20,45),(0x55ae789c5f1ccdd5630,20,52),(0x128650bbafd3988500,20,53),(0x2d14f4d3f2efd4184e0,21,35),(0x2d516c8f7785f63b240,22,35),(0x18b81d7519dc1e0cb30,22,48),(0x70e59ce4e4e4053380,24,34),(0x35902fd9b5a84bbda0,24,39),(0x82d0aaed517844e30,24,40),(0x338f43794b3cad9d30,24,41),(0x4421bb04fba7fc76af0,24,43),(0x13bbdf5360498eccc60,25,45),(0x29c84304632eaefcde0,25,52),(0x24e2e0efd54e6d145a0,26,43),(0x147f78ca6b5bc9fe42c,26,51),(0x14c94a33807fac41930,27,52),(0x28ab4780d4f7530936,28,51),(0x20287047dcab61f5c0,29,29),(0xe649b4306e4b31730,29,39),(0xd05bfacca88a74f730,29,45),(0x1b9876690fff3d277ba,29,51),(0x18c0cdc6d598393100,29,52),(0xad6c54766d6efec7a0,29,53),(0x11fded91db8f10831d0,30,45),(0x1072db982b7621be1e0,30,51),(0xebb9888dfbdd84e5f0,30,53),(0x31e738df0a20f15f620,32,34),(0x1c4694bfa6f25c69e40,32,36),(0x1d437526969a5fd610,32,45),(0xa674593bee92ed6580,32,50),(0x48c4fed4a00b26f2064,32,51),(0x142b795f2a2fbdabde0,33,45),(0x159f48ea9305238cf48,33,51),(0x6b87e51db087b5434c0,34,46),(0x56ec83554700706d1e0,34,54),(0x14c2c3ab6307cb0560,35,42),(0xa1fb61baa06b9540,36,38),(0x1bbdc8d870c2b0628,38,39),(0x4118340b6969707b8,38,45),(0x57d77445cbc629a9e8,38,50),(0x3441040acc1e0cd1e5,38,51),(0x35e09570bda45323b0,39,46),(0x13a9c4fa5483528470,39,48),(0x394d84499121e165de,39,52),(0x59951d98b23f10c1b0,39,53),(0x6aa5db61fefbfdf4d8,39,54),(0x1b424ee187dccc3480,40,53),(0x1d560fc9fd9a43f000,41,45),(0xb9a7535e14c1d778d,41,51),(0x29fcf2b5f3f4dbe18,42,46),(0x15be87fbd5a9566dd8,42,47),(0x12e84ab3059cb124eb8,43,43),(0x35401446aaeeb883398,43,44),(0x51aaf10c03597a76338,43,47),(0x8d9051c32e25aaac90,43,51),(0x825d496758b0c83db0,45,45),(0x23ade707b762bbab4b0,46,49),(0x6cb7aa9bad02a93d6a8,46,50),(0x2b0df0da14d31fd88c8,47,50),(0x27602be061970df5098,48,48),(0x1e41b46118dd2061bf8,50,54),(0xdd29dfa5a231c51b398,52,52),(0x1efd31b15077d2b0d8,52,53)]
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
theorem conclusion : AffineWireTree.Solves t2410 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2410

namespace W113Vega13.C00.N2412
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2412
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2412.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x106f0767f94d9eb2c658,0x110101010002,[.raw 2 0x35dddff 21 0x1340205360a330532052d021a04160214020e0f11]⟩,⟨2,0x202ee5c69dfe84efe306,0x110201010001,[.raw 2 0x35fddfd 27 0x13402053705360f330a32052f052d021904180a140210020e1917]⟩,⟨2,0xde490f9adea856b89fc,0x100101011002,[.raw 2 0x37ddd7f 8 0x133020132020a04]⟩,⟨2,0x66405e88ce58b4d3f40,0x100201011001,[.raw 2 0x37fdd7d 21 0x1330205350a340532052d0a2202180614020e0f11]⟩,⟨2,0x102dd5e9a5eaad2a4a50,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x6b83638aa98fb48992a,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c02013701350130020a08]⟩,⟨2,0x19ecb97533d87ef2819e,0x201001010011,[.raw 2 0x3f7ddf5 10 0x137020136020c020a06]⟩,⟨2,0x330cf82d7d7489f4b38,0x111011020011,[.raw 2 0x3575ff5 12 0x13701350130020a08012c02]⟩,⟨2,0x818f83396c478f6ef94,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0xc97b07bd4c0e902c30e,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x137020c040136020a04]⟩,⟨2,0x5e31bdf068a4e3bd2c0,0x110101020110,[.raw 2 0x35ddfd7 12 0x1370135012c020a08013002]⟩,⟨2,0x3fe3b843bc711a6237e,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x127dc726c81e694e771c,0x110110201100,[.raw 2 0x35d7f5f 27 0x136020a040f370a3405310f2d0f2c061906160415021302122815]⟩,⟨2,0x61142e641685cb9751c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x1292f795f7e9882c8840,0x100101210000,[.raw 2 0x37dddff 26 0x1360134012d06012a01290128012701261421141a461601af11]⟩,⟨2,0x1fabf10b24221bb5260,0x1001010101112,[.raw 2 0x1f77757 21 0x5360a330532052d021a04160214020e0f11013402]⟩,⟨2,0xd37012336230edfca8,0x1011210100110,[.raw 2 0x1d777d7 21 0x5350a340532052d0a2202180614020e0f11013302]⟩,⟨2,0x5b78b26e5090ab59fc0,0x1011010200111,[.raw 2 0x1d77fd5 16 0x132020a04013601340130012f012d0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2412.length) := [(0x81ea5f23f30e34ddd7c,10,40),(0x19d459766f71e2bb74d0,10,42),(0x1551dcfb457f55fa437c,13,14),(0xdc29fb585ec9a1ad754,13,18),(0x136ce41880d12d6b20c8,13,22),(0xa087a9c72507ba2c85a,13,51),(0x1677dcc16efd30e11b30,14,15),(0x26929525535810d346c,14,26),(0x713cd2207b39b9ddbd0,14,33),(0x32aad3ed1e8bb6b805c,15,16),(0x5982789d720d9a95b58,15,22),(0xcc24439ad279ae59708,15,32),(0x62a6d2e8704bcb93f70,15,35),(0x3d6ece5463dd308034ec,15,44),(0x16ba31e6ff06fa26bb48,15,51),(0x1530c6bc211398982aac,15,54),(0xa321690653217ef7ab8,16,16),(0xfb5c7cb97bdfa5ea076,16,46),(0x58b71e92ce17acd76ab0,17,44),(0x66b1a6cf1d2bb4527430,17,55),(0x3fe8fe6d32082974390,18,46),(0x325e5d41cece698f6a0,20,38),(0x2c2c097fe7de4625182,20,39),(0x12c37b4482e48e78b744,21,24),(0x958d443dc958e8a760c,21,25),(0x7812926e16d4409bb20,22,22),(0x614ff4fa3c26ea948c,22,41),(0x354ca8742dbe56f1a8b6,23,55),(0x15fde0a3cae206193d54,24,25),(0x3285e4e1608a4f13ffc,24,28),(0x1649f26cf0090ca68708,24,29),(0x1728ce76220bb61ce60,24,38),(0xbe8c68a05cc6fbffca,24,39),(0x22a71e6a67fc9a3ed06,24,41),(0x1d814830aacbcbaf36,24,42),(0x5cc0d226f5166e105a0,25,25),(0x4c451eb282e92da5662,26,44),(0x47b5b79c94acfa7fca0,27,29),(0x5ce0eb29bfe3215dfc2,27,45),(0x80cb371c787363ba56a,27,52),(0x96e9ab2d8f2e1152990,29,29),(0x12a118441f83d4a7f0c,29,39),(0x3dd83fc64027c0b42a0,30,32),(0x20be9e3d69148de4f244,31,32),(0x4271379d01b1b5b474,32,41),(0x3142a7303e8a18cc32,32,42),(0x9a00c417b05cfa7e9fe,33,46),(0x43e10eac0ced8f9c7f66,33,51),(0x361e7ebb0d715f5101a,35,41),(0x45bdb168025ee7dd328,35,42),(0x60311191942611b50a4,36,38),(0x220d066be3ba7e6f5c3,38,44),(0x62c4ce5236a6e5a2fc5,38,45),(0x393daeaf500911c48e4,38,48),(0x9489ee39e0fda7f5803,38,51),(0x293fe5d9864a9ef8b2d,38,52),(0x5cfd49240c44cb3f294,38,54),(0x36d2c9b30bf177be37a,39,45),(0x314dc271d53b8d4371e,39,47),(0x63eb53509e6712c5ca0,39,53),(0x3ce92c9521cdfeb05f6,39,55),(0x30461746287c28e3107,40,46),(0x257e5c9e5cf439a9677,40,48),(0x4244acac85e46f94a3e,40,52),(0x22fd5f48783c6591f64,40,54),(0x2d76dfe51de343b404d,41,45),(0x41dd9e27c7142dd10a4,41,47),(0xd3b8489221ffb179a6f,41,51),(0xbaeebca6988027bbe2,42,44),(0x7026a64aa184b4b38e1,42,45),(0xaf693adec0fc2a33616,42,46),(0x7de32db37cae7834216,42,52),(0x339495e8f2852841087,42,55)]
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
theorem conclusion : AffineWireTree.Solves t2412 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2412

namespace W113Vega13.C00.N2413
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2413
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2413.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1d515621b5dbdc484,0x110101010002,[.raw 2 0x35dddff 21 0x1340205360a330532052d021a04160214020e0f11]⟩,⟨2,0x56e898c123d20958,0x110101011002,[.raw 2 0x35ddd7f 10 0x1340130012f06013202]⟩,⟨2,0x303de1b5398cdc198,0x110201010001,[.raw 2 0x35fddfd 21 0x1340205360a330a32052f052d02180614020d0f11]⟩,⟨2,0x4879b75189317fba4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x134723bafdaef6a06,0x101201010011,[.raw 2 0x377ddf5 21 0x5360a330a32052f052d061d0218020d0f11013702]⟩,⟨2,0x3a01b72257e96652,0x100101011002,[.raw 2 0x37ddd7f 8 0x133020132020a04]⟩,⟨2,0x81d9037a75f0f8cc,0x1001210101110,[.raw 2 0x1f77757 21 0x5360a330a32052f052d02180614020d0f11013402]⟩,⟨2,0x398f218914ae2ea28,0x1010210101100,[.raw 2 0x1df775f 21 0x1370205360a330a32052f052d061d0218020d0f11]⟩,⟨2,0xabae9744a5d883ea,0x100101211000,[.raw 2 0x37ddd7f 16 0x13601340130012f012d0a0132020a04]⟩,⟨2,0x37f398f2087b67450,0x1001210110100,[.raw 2 0x1f775df 19 0x5350a340532052d0a220818020e0f0f013102]⟩,⟨2,0x1a978b3fdb33db87c,0x110012000111,[.raw 2 0x35f7fd5 12 0x12e0201370133012d020908]⟩,⟨2,0x330190d36bf831fe,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x743c528570b6dc,0x110101200110,[.raw 2 0x35ddfd7 25 0xf3605350f34142f0f2d052c1e22021d0615020e1915013002]⟩,⟨2,0x4a25bd931f648ca2,0x1011010201111,[.raw 2 0x1d77f55 26 0x12a01290128012701261421141a461601af1101360134012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2413.length) := [(0xc51f71737e2d43894,9,29),(0x5d253f4da7f7f5d58,13,14),(0x232a1d173d3c0a3fc,13,22),(0x34155900073a1052,13,39),(0x1b07fc73a053ad510c,13,44),(0x6cffc7adf2f03cddc,13,45),(0xfc26a330d8fb43c26,13,48),(0xd9d45f428a5cce93c,13,54),(0x75b7b29ece83bd94,13,55),(0x490d26514bf19a438,14,35),(0x24682a2d630e3c8c,14,38),(0x18742a5f62eee7862,14,46),(0x21882cfaeced32db0,14,54),(0x9bc1c153e55c65f4,15,51),(0x20426b6c3f904c720,16,24),(0x17452eb5c44f9a80e0,16,35),(0x369b986cdcad9e1fe,16,46),(0xc5af5d9dc600dec74,16,47),(0xee58f53d737e36b2,16,51),(0x3d9f0deb211edb118,17,45),(0x3f6e7b5584edee304,18,35),(0x7b59b0f36c94b3a04,19,35),(0x136d47ee537765960,19,45),(0x39ca94765869baf38,19,51),(0x212517b15f7a41b34,20,35),(0x2ddc7326770926bbe,22,43),(0x1adc30c7e38dadbdc,22,46),(0x1a750b671904fad7e,22,47),(0x3d31d9bfb1e8854b0,22,51),(0x960779cc5ec15d954,23,35),(0x92562ff399bca99a4,24,34),(0x110bcab4206b9ee0e,24,37),(0xa8c045779d7a7c26,24,39),(0x11f342865de76bd0,24,41),(0x4690518adda8c756,24,42),(0xc371a873d6db39806,24,45),(0xbe47b60d05da86160,24,54),(0x1221c323309c34d74e,24,55),(0x598521b9857f780a,26,43),(0x1b3cf962fef56d1d4,26,45),(0x60c43a8ceccfbb71c,26,48),(0x344754c03e5e255e4,26,51),(0x11fd89591a89f3e90,28,48),(0x723fda3dd84ad69d8,29,29),(0x2698feade6af9d1a,29,39),(0xa37712497bd7f8218,29,45),(0x4783673e587de155a,29,48),(0x7a1be3749176ef7cc,29,49),(0xf27ac0875287de0c8,29,54),(0x85a525b99ab393d84,32,49),(0x1cefbcc307e17236,32,50),(0xecb15c6bd38e57f30,32,51),(0x37060123f956e7fac,32,54),(0x4df17a18458ba5d0,32,55),(0x549978a5f32f7295a,33,45),(0x295bf383dabe428d4,33,51),(0x16f2861bb704a2b6e,33,54),(0x1c3ce7224eb324bbc,35,39),(0x1485c927c917dbe28,35,42),(0x178a84cf76261afc6a,35,50),(0x168ac6d7045fe130,39,46),(0x4a54577b09897874,39,47),(0x116a747c8b144d1a,40,52),(0x409070ff22b569c8,41,51),(0x14e6ee5a7575649a4,42,46),(0x1fcc482d388142a7f0,43,44),(0x3b856567043f359f5,43,45),(0x39e5a8bc99753f3b1,43,48),(0x12bc13e4744cc9d90c,43,50),(0x13b372f601b6b8f9dd,43,51),(0x464210978c5160ded,44,45),(0x23da31f8105d58265,44,51),(0x3b856567043f359f5,45,45),(0xb70c2d1ac57250486,46,49),(0x83464721fd57145aa,46,55),(0xf0763062a67578963,47,50),(0x835d250ed1edb84bf,52,55)]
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
theorem conclusion : AffineWireTree.Solves t2413 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2413

namespace W113Vega13.C00.N2416
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2416.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x9825a1982f1c8c81048c,0x101001020011,[.raw 2 0x377dff5 10 0x13602012c020a020706]⟩,⟨2,0x123b76ce1d0e5f9bac964,0x101001010021,[.raw 2 0x377ddfd 10 0x1360201340224020a06]⟩,⟨2,0x1ba927f8ecc00234102c,0x111001020011,[.raw 2 0x357dff5 10 0x136020a04012c020704]⟩,⟨2,0x56910c1fe6630063ef7c,0x111001010021,[.raw 2 0x357ddfd 10 0x136020a040134022404]⟩,⟨2,0x9addffb8294257ebbdf8,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020136020a020706]⟩,⟨2,0x15b55a67b87f6a08b9b40,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x777707f27d84282e7c6,0x111011020011,[.raw 2 0x3575ff5 10 0x136020a020706012c02]⟩,⟨2,0xd7caf95405727c6d4af4,0x110101010021,[.raw 2 0x35dddfd 10 0x1360224020a06013402]⟩,⟨2,0x95b43a6934f0a2412782,0x110101011002,[.raw 2 0x35ddd7f 8 0x133020a04013202]⟩,⟨2,0x1084d20871d8530b9df90,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x282e471a9abe707111ba,0x100101012001,[.raw 2 0x37dddfd 8 0x133020134020a04]⟩,⟨2,0x694c4ea9f22ca025b4ea,0x100101011002,[.raw 2 0x37ddd7f 8 0x133020132020a04]⟩,⟨2,0x58b57bdfa67a991f7e8e,0x1010110101120,[.raw 2 0x1dd775f 10 0x1340224020a06013602]⟩,⟨2,0x588013f692561269e62c,0x1001000112001,[.raw 2 0x1f7f5fd 8 0x13502012f020704]⟩,⟨2,0x27d31a0fe07dd4f43aba,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x88f52f8a3a0a494b37da,0x110011000112,[.raw 2 0x35f5fd7 25 0x12e0201e1354b31322c032a02293224141f1e1d3c1801e113]⟩,⟨2,0x29a0ce04c3daf119c454,0x1001010102110,[.raw 2 0x1f777d7 8 0x134020133020a04]⟩,⟨2,0x27c795f3b4ee8252b504,0x1011010100112,[.raw 2 0x1d777d7 8 0x132020a04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2416.length) := [(0x1022765f6a446405e9848,10,42),(0x2a3b4d5207b743745aac,13,14),(0x5d9f41418c8c71901d0c,13,16),(0x472be2baef4b892b585c,13,18),(0x2a3b4d5207b743745aac,13,32),(0x44bb7f6c2378b5da420,13,33),(0x250f943a939b935292320,13,51),(0x103d9c9c6221cf498a728,13,53),(0xdf901521021d25d66f74,14,15),(0x3ce037bf77cb0742508c,14,25),(0x1f95713b9b3a610fa6cbe,14,45),(0x622eab9c95a51b51820ca,14,46),(0x600dedb3b289ee982198a,14,53),(0xc40fadec7fba8840b2e0,15,17),(0x4cc2848c221365af9b90,15,33),(0x43c671d02ad8742efbbc,15,44),(0x3ac4551fa6f9922c16b2,15,45),(0x310a87faa532932b2d164,15,51),(0x24b661faa701acc208508,15,53),(0x11b3a200ec113c6ea5af4,16,16),(0x9c875f58be99ad41a884,16,32),(0x18969458564be0559d08a,16,45),(0x4c399a90e18e75d0244f2,16,46),(0x34369c78d19558bb88bd0,17,45),(0x1757a45b1a90967e63816,17,46),(0x100eb42b78dd105b4fc58,19,35),(0x7bfb806d84afa9061c2c,19,45),(0x22495cfcd2dc28049e908,19,46),(0xa1873ea1f7050848e2,20,38),(0x137503d8716cc5e4ed2c,20,39),(0x1820962f5f95ba3a8a44,20,40),(0x1249aafd305ef9be414e,22,38),(0x1040d1b797c7d0c88c64,23,29),(0x17ae51ffc50eeac3cd6c4,23,34),(0xe286e32916c8b1f3b6e,23,40),(0x42712581ae8283a590c4,23,43),(0x1c1e0a8824bac0125b076,23,54),(0x104e68adfcd4a090f3cc4,24,27),(0x53647100880cd9f63794,24,28),(0x118fd9db0ebb1fc3fac6,24,40),(0x2f6a4f8360065aee0f72,24,42),(0xd1f8e5df69920ceaaeb4,25,29),(0xd8a725f98ede0a62970,25,38),(0x117cefdcd1abe356cb2e,25,42),(0xee3b46bd28a9d4a8e5b0,26,45),(0x420766d93219ccb383414,26,53),(0x3b93c6c7c5598de347368,28,36),(0xc18a249932b8903d4854,29,29),(0xa4d19579d574e27960f0,29,32),(0x45fb5ea532c28316592,29,40),(0x65f5a547224f31ce344,29,41),(0x4fe7d464f1419e94658,30,39),(0x694be765ab9495ae9c0,32,33),(0x105baa2cdddf445b4884,32,38),(0x1c6aca62e6389dc4c7a,32,39),(0x1714f80c8ecb89f37b0a,32,40),(0x51342a8a5a6505d92b420,33,51),(0x1c243e6a9415c38a4264,35,42),(0xc0b2ae21591dab388fd2,36,38),(0x2ea18c2241974942d286,38,44),(0x28799c55d7c139f5a44,38,49),(0x11097917bb8a5d23408,38,53),(0x42a4f125bc5903c65d5b,39,49),(0x126157cee45c7dfff4,40,40),(0x284055c6e297bbe8c8de,40,48),(0x4a4a067bf27889656d9,40,49),(0x1ce812db5822621db882,40,53),(0x4191fb983396c5800f79,41,51),(0x23263052d98b9e4b88f7,41,53),(0x4c5a4785e5a39af84949,41,54),(0x657972eb85ee4e5411e5,42,46),(0x79f88b307007b63254c70,43,44),(0x7a5af4206b3db2d6ba196,44,54)]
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
theorem conclusion : AffineWireTree.Solves t2416 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2416

namespace W113Vega13.C00.N2417
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2417
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2417.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x78185,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1afed,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x1360205340a330532052d052b1e23061d021b02190a0b1415]⟩,⟨2,54348,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,22319,0x101001210011,[.raw 2 0x377ddf5 25 0x5340a330532052d052b1e23061d021b02190a0b1415013602]⟩,⟨2,0x4e552,0x1001010102110,[.raw 2 0x1f777d7 8 0x134020133020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2417.length) := [(3575,0,0),(6976,0,1),(7163,0,2),(7229,0,3),(7512,0,4),(6537,0,5),(6233,0,6),(6990,0,7),(6744,0,8),(6797,0,9),(7242,0,10),(7601,0,11),(7694,0,12),(0x275a4,0,35),(3297,1,1),(7027,1,2),(7169,1,3),(6468,1,4),(7032,1,5),(7055,1,6),(6918,1,7),(7205,1,8),(7835,1,9),(7208,1,10),(7591,1,11),(6708,1,12),(0x11a065,1,52),(3411,2,2),(6904,2,3),(6675,2,4),(7340,2,5),(7407,2,6),(7182,2,7),(7253,2,8),(7213,2,9),(6872,2,10),(6593,2,11),(6538,2,12),(3442,3,3),(6953,3,4),(7324,3,5),(7123,3,6),(7316,3,7),(7237,3,8),(6967,3,9),(6816,3,10),(6495,3,11),(6590,3,12),(2996,4,4),(7441,4,5),(7088,4,6),(7254,4,7),(7452,4,8),(8640,4,9),(6964,4,10),(7271,4,11),(6046,4,12),(0x107be3,4,51),(3233,5,5),(6785,5,6),(6512,5,7),(6484,5,8),(6736,5,9),(7319,5,10),(7892,5,11),(7998,5,12),(4050,6,6),(6214,6,7),(6508,6,8),(6289,6,9),(7173,6,10),(6618,6,11),(7956,6,12),(3434,7,7),(6684,7,8),(7364,7,9),(7295,7,10),(8280,7,11),(7598,7,12),(0x44af4,7,13),(0x93128,7,15),(0x283e23,7,44),(0x4c0f0,7,48),(0x12bc30,7,52),(0x1ab887,7,53),(3262,8,8),(6765,8,9),(7243,8,10),(7996,8,11),(7912,8,12),(2560,9,9),(6949,9,10),(6618,9,11),(7862,9,12),(3415,10,10),(6543,10,11),(6625,10,12),(0xf17ff,10,54),(2956,11,11),(5610,11,12),(0x18de46,11,51),(2672,12,12),(0xb2ff7,13,35),(90672,13,43),(0x9831b,13,52),(6399,13,54),(0x1f45ed,14,35),(0xa13f3,14,51),(0x5e494,14,52),(20154,16,46),(0x9dc64,16,53),(0x1b929,19,52),(0xb347e,20,52),(1239,21,52),(72029,23,35),(22492,23,46),(0x4d7b6,23,51),(33730,24,25),(0x130f0d,24,34),(0x1a58f9,24,36),(62662,24,45),(0x5b719,24,49),(0x9f4f8,24,52),(0x353fd,25,29),(0x4e57e,25,35),(11162,25,38),(0x5db7d,25,53),(0x891e0,26,51),(0x5a6a2,27,52),(26144,29,34),(0x11d15e,29,36),(0x97ffd,29,37),(0x40828,29,45),(0x53107,29,50),(0x964ee,29,54),(97521,30,52),(0x24c8e,31,46),(0x109c0e,32,34),(0x62a18,32,36),(0xc9e63,32,51),(0xc9451,32,54),(19368,33,51),(0x716b7,34,43),(27804,34,46),(0xc5102,34,47),(0x380211,35,44),(0x2449d,35,48),(0x1d83b5,35,50),(0x2be095,35,51),(0x1107ba,35,53),(0x124585,35,54),(0x30d6e2,36,46),(89774,36,53),(27494,37,38),(0x2510b9,37,46),(0xf5529,37,53),(47160,38,45),(9077,38,51),(73805,38,54),(65035,39,46),(73212,42,52),(34289,43,43),(0xe4eda,43,45),(0xf3cb9,45,48),(0x1420dc,45,52),(0x169fae,46,49),(0x1ba340,46,50),(0x18fbf9,46,54),(0x1ee42c,48,54),(0x21b1f,50,52),(0x5b214,51,53),(0x4a214,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(523,![17,-15,-6,-7,-31,19,17,7,19,36,-6,-19,-40]),(318,![13,7,-10,-2,10,4,-40,26,13,8,-2,22,-17]),(2280,![10,-9,-22,-3,-31,15,2,14,15,40,-3,12,-31]),(307,![9,17,-10,-13,14,20,-1,28,20,-27,-13,-40,-26]),(1815,![40,-10,-2,-1,6,-13,-20,6,-13,10,-1,-13,9])]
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
theorem conclusion : AffineWireTree.Solves t2417 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2417

namespace W113Vega13.C00.N2419
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2419
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2419.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1a6c33e7190d39bf120,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c02013601350130020a08]⟩,⟨2,0x137c03cf93e0948e3b5ac,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xc24b81571196fdb81e60,0x101001010021,[.raw 2 0x377ddfd 10 0x1360201340224020a06]⟩,⟨2,0x7093390078e3d0b50274,0x111001010021,[.raw 2 0x357ddfd 10 0x136020a040134022404]⟩,⟨2,0x6e40b0c8333220b41f9c,0x101001020011,[.raw 2 0x377dff5 12 0x1360201350130012c020a08]⟩,⟨2,0x78bda0b86ee986fffa5a,0x1010110101120,[.raw 2 0x1dd775f 10 0x1340224020a06013602]⟩,⟨2,0xb5d3cdb6d539157beb20,0x110101010021,[.raw 2 0x35dddfd 10 0x1360224020a06013402]⟩,⟨2,0x2f270683b20f991a8aa2,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x62e0341f49ab8467895e,0x110101011002,[.raw 2 0x35ddd7f 8 0x133020a04013202]⟩,⟨2,0x1dba46f8552ee7fa745e,0x110101012001,[.raw 2 0x35dddfd 8 0x133020a04013402]⟩,⟨2,0x43e7eb7207edfeabecb2,0x100101012001,[.raw 2 0x37dddfd 8 0x133020134020a04]⟩,⟨2,0xa074963879c13963f332,0x100101011002,[.raw 2 0x37ddd7f 8 0x133020132020a04]⟩,⟨2,0x41958138760e834e5e9c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x310ba25a727e54a8e584,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x4299bc1d308e40ac3f5a,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x6ba088e4903c9fd0f486,0x1001010100112,[.raw 2 0x1f777d7 8 0x132020133020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2419.length) := [(0x1ad778c996f92eadbd06,10,39),(0x56be471f355ae7888a40,10,40),(0x5776d445ae95b423579a,10,42),(0x3ddcbef0ec1bd418e3bc,13,13),(0x118e68463ab4bdd249584,13,14),(0xd3ebde4c5418b1d2dbc,13,18),(0xbda011a2f43af63d63e0,13,35),(0x53f4aefd6f10404b3ae94,13,44),(0x18779b3dc59b866b55fda,13,51),(0x2e770ce51a983618c42aa,13,54),(0x68746772b9a047052334,14,15),(0x40f06127b16618550944,14,16),(0x64f34360f41791055f5c,14,22),(0x311fb66f7996cc559774,14,25),(0x5f4303f0400cb7ff5fa60,14,35),(0x15740bc61e26e345bf1d0,14,46),(0x56b27d711c61f2427f4a4,15,35),(0x2af3b99d38bc939007c40,15,51),(0x9d294c0bcfc9da9d0250,16,16),(0x17239cf8bef58733f1ec,16,22),(0xb98b2c91c838b6df71a8,16,46),(0x8a4a06b11d2610047b96,16,47),(0x4d84b3800927ac4f5370,17,45),(0x184c6a6d3974dbdfed1fc,18,46),(0x28a8f733823c7ea14d168,19,35),(0x83aa6ba0d89470a5298c,19,44),(0x555104c45b925d20f34,20,28),(0x12fae72203ed497e7290,20,38),(0x69acaeb2c94c0ef6bf0,20,40),(0x74bd53c408862efe3d6,21,42),(0xaf92747ff6d2cd211a,22,40),(0x38d264adb22948f19b04,23,29),(0x196f62ccafef754715950,23,34),(0xa66827b4f41181a8aa8,23,38),(0x673cd305d8054b5bf9c,23,40),(0xb477fa6f11e6f5c5c68,23,43),(0x14d46fcae56a3838c8cba,23,54),(0x3e42b927ca481432e0b4,24,28),(0x1a278e0a84312131c580,24,29),(0x12d3cde00f05b4ef9ef4,24,38),(0x1b74db60fcae06f0348,24,40),(0x1771e0fa4ac11417cab2,24,42),(0xb86c6a09933a86e326,25,40),(0x130fe79e61b48bdd0536,25,42),(0xb224a81116de88f37cb8,25,43),(0x170b252b96e41382e85a2,25,54),(0x17f20f41632523fd72cdc,26,35),(0x37f3aa3642158fb641b0,26,44),(0x131af63a81738e1d93a4,26,45),(0xb39787b2b591a10a5500,27,53),(0xe196fa83b0baeb5e7e20,28,53),(0x913cabe000a27e564138,29,29),(0xc9341e389838c1adcf6,29,40),(0x5f79e4385949cb76d40a,29,45),(0x1f42b0ec06bb063a871da,29,53),(0x9ae3f390625bb013e48,31,40),(0xca3d6be4f1daf7e179a,32,41),(0xf71f1f85575723dd108,32,42),(0x65a2a1e25c1afe640d82,32,44),(0x4f2c927e992dd7088cb8,33,43),(0x572515a844f17fc7176b2,33,51),(0xb19ff24023d3fb2e6cac,36,38),(0x1f7321028add5f258a69,38,44),(0x193976a1344ffe86fffa,38,45),(0x30f7a2f518bd74ca4de1,38,51),(0x426e2eb220c62a726b2,39,43),(0x1a3fbb6e18cad0d60ee8,39,47),(0x2f07a93447d26bd5d1f5,39,49),(0x3309402255949f5f35fc,40,48),(0x5e802b62ad9d03840976,41,51),(0xda7329ea3daf8f0eedc,42,44),(0x281fc7a7d1c02b92650c,42,45),(0x6b39432627918cb66ae0,42,46),(0x81f9131079c261a29c98a,43,44),(0x514957c13a4e23224a129,44,54)]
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
theorem conclusion : AffineWireTree.Solves t2419 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2419

namespace W113Vega13.C00.N2420
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2420
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2420.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1a5d9173f1197b4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xd8fcf5a7ca7b88,0x101201010011,[.raw 2 0x377ddf5 21 0x53505340f330a32052d081d02180a0b1411013602]⟩,⟨2,0x14813ab232dd2e8,0x1010210101100,[.raw 2 0x1df775f 21 0x13602053505340f330a32052d081d02180a0b1411]⟩,⟨2,0xf3a631f1a7a330,0x110101012001,[.raw 2 0x35dddfd 8 0x133020a04013402]⟩,⟨2,0x183a8e0315d8a4,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1360133012d020908012e02]⟩,⟨2,0x6645e9a2dade70,0x110012000111,[.raw 2 0x35f7fd5 12 0x12e0201360133012d020908]⟩,⟨2,0x5b3944660cab34,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0xb79883b688e0e0,0x1001010102110,[.raw 2 0x1f777d7 8 0x134020133020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2420.length) := [(0x17fcf061af92610,9,25),(0x2e87a217e8a7fc8,9,34),(0x20b6532aaced98,9,42),(0x4d979f195ac2b4,10,39),(0x193e0ba908bd00,10,40),(0x8b07e6bc4c9d98,13,13),(0xd71a033fb02400,13,14),(0x7cc11942edd310,13,22),(0x45525c3aa215600,13,35),(0x63092bff63d4378,13,44),(0x53ed6b73b59850,13,48),(0x47b678102ba92d4,13,51),(0x3dec81e4521cc40,13,54),(0x173756a17d7d5c,14,14),(0x187c7885f136220,14,43),(0x187c7885f136220,14,45),(0x633eb272497afc,14,47),(0x2da57dbb42e8122,14,52),(0x112a59a70f6c7dc,15,46),(0x570b64d52c281e,15,51),(0xecb7f5bd4f9054,16,46),(0x36af1270452a550,16,52),(0x397264fda2a2ef8,18,35),(0x51e8d2877875dc0,19,35),(0x54101c2ab9b860,19,51),(0x2d8872073dbe38,20,24),(0x570b64d52c281e,21,51),(0xf7185aecf29e4,22,38),(0x33fc3cf3b0852e4,22,46),(0x7c09f3c05244e8,22,52),(0x9c289264d09918,24,25),(0xb097c8407da0a0,24,30),(0x574f3d5d247a7c8,24,34),(0x134147ced1a5528,24,45),(0x10421f020ef6b4,24,49),(0x7aea7f2a1d67f8,24,53),(0x41ca48b2c7f7bec,24,54),(0x17a98d220905bd0,26,35),(0x316c775aae64618,26,51),(0x1318485f9d2cb26,26,52),(0x243c95592c85338,27,29),(0x1e366e1e3165c90,27,35),(0x11a29f487733000,28,51),(0x1fe57ec032849a8,29,29),(0x17306112035bd20,29,34),(0x1c0d3f21cf7d5d8,29,35),(0x1fdc56838ccc0d0,29,43),(0x2b74870c8e79f60,29,45),(0x13cee7f71c27dc0,29,50),(0x2310d9447e432c2,29,51),(0x8fb042ed6952542,29,52),(0x2cdd58cdd792178,32,36),(0x6dd7c787de3624,32,37),(0x3fbe0ed45cfd8e4,32,51),(0xa8b42069d9cd6c,32,53),(0x221f4aba5c1f728,32,54),(0x2c315730f605998,33,35),(0x3ac3ad45a3b3558,33,51),(0x28743b3be368dc,35,41),(0x4c6325c338ada4,35,42),(0xae5a5d89d4b3be,37,47),(0x2e41d7d9a76e0,38,48),(0x100b25f7fa756,40,46),(0x1149d0824789bc,41,46),(0x23f7746fa9a956,41,51),(0x5c1006881cc41c,42,46),(0x1e425a61717782,42,47),(0x5c9ac0da242cd8,42,51),(0x77435aa1e175b,43,43),(0xc5cdbde7f6bf4a2,43,44),(0xee86b543c2eb6,43,45),(0x66f84d6b114a57d,43,52),(0x2ea261f101dbc20,44,45),(0x16eddc618b084a3,44,52),(0x77435aa1e175b,45,45),(0x3154247ef33caed,45,52),(0x33bab82e0051cff,46,46),(0x41a558454fdc554,46,54),(0x9f51ad616a8209,48,48),(0x5d3c3eede33792f,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2420 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2420

namespace W113Vega13.C00.N2424
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2424
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2424.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x9945e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x22402,0x120101011001,[.raw 2 0x37ddd7d 6 0x13502013302]⟩,⟨2,27544,0x1021010100110,[.raw 2 0x1f777d7 6 0x13302013502]⟩,⟨2,14720,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x1e14d,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,66426,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2424.length) := [(3246,0,0),(5218,0,1),(7556,0,2),(5562,0,3),(5285,0,4),(5597,0,5),(7369,0,6),(6143,0,7),(6533,0,8),(6334,0,9),(5620,0,10),(7198,0,11),(5699,0,12),(3114,1,1),(6292,1,2),(6118,1,3),(6555,1,4),(5526,1,5),(6301,1,6),(6385,1,7),(6590,1,8),(5503,1,9),(6674,1,10),(6226,1,11),(6297,1,12),(3006,2,2),(6202,2,3),(5635,2,4),(6915,2,5),(6020,2,6),(5603,2,7),(5588,2,8),(7199,2,9),(5608,2,10),(6358,2,11),(5893,2,12),(3150,3,3),(6567,3,4),(5675,3,5),(6127,3,6),(6243,3,7),(6093,3,8),(5844,3,9),(6424,3,10),(6436,3,11),(6745,3,12),(3431,4,4),(5685,4,5),(5749,4,6),(6304,4,7),(6302,4,8),(5485,4,9),(6911,4,10),(6115,4,11),(6592,4,12),(0x523724,4,49),(3026,5,5),(6981,5,6),(6787,5,7),(6925,5,8),(5950,5,9),(6125,5,10),(6144,5,11),(5780,5,12),(3019,6,6),(5908,6,7),(5761,6,8),(6934,6,9),(5620,6,10),(5906,6,11),(5808,6,12),(0x1afe37,6,34),(3271,7,7),(6471,7,8),(6090,7,9),(6365,7,10),(5281,7,11),(5828,7,12),(0xa5e88,7,43),(3203,8,8),(6085,8,9),(6212,8,10),(4985,8,11),(5598,8,12),(3310,9,9),(5635,9,10),(6984,9,11),(6221,9,12),(0x1ae6b,9,18),(0x2250d0,9,37),(0x227344,9,50),(3308,10,10),(5518,10,11),(6405,10,12),(0x1237ec,10,48),(3526,11,11),(6861,11,12),(0x50d96,11,49),(3629,12,12),(0x47370,13,49),(11257,14,52),(67535,15,49),(45880,17,49),(0x16873b,18,35),(0x34476,20,43),(27873,21,39),(51979,22,52),(2057,23,39),(6660,23,43),(0x4c7ea,24,29),(0xb30b0,24,34),(22424,24,39),(20927,24,40),(0xda5f8,24,43),(0x388f5,24,48),(0x39665,24,49),(0x1c3a53,24,54),(8705,25,39),(8873,25,40),(90869,25,43),(0x311dd,27,34),(795,27,39),(0x22098,27,49),(0x21a1c6,29,36),(13173,29,39),(52327,29,40),(0x9f0e6,29,43),(0x229089,29,44),(0x1441fe,29,45),(0x8ad8d,29,48),(41820,30,49),(0x598c7,31,34),(2425,31,39),(0x8b0d3,32,34),(4777,32,39),(0x1d35a5,34,47),(0x5bd0e,34,53),(0x139778,34,54),(0x350f70,35,36),(0x1599bc,35,37),(0x13ed71,35,44),(0x144f00,35,45),(0x430b21,35,52),(16705,36,38),(17226,36,39),(0xc85db,36,43),(0x1735eb,36,46),(0xa94df,36,47),(0x13aa4d,36,48),(0x91854,36,54),(0x2d76b,37,46),(64184,38,49),(17545,39,44),(46278,39,47),(3932,40,43),(4088,40,44),(13125,40,53),(0x2c5b8,40,54),(3905,42,46),(0xe5b31,43,49),(0xc5597,43,54),(0x11546d,44,46),(72500,44,48),(0x1c199,44,52),(0x5f437f,44,54),(0xcac2c,45,47),(0x434caf,45,54),(0xcc140,47,49),(0xa77f1,48,51),(0x3acb6,48,52),(0x1cc0c0,49,54),(0x1c1123,52,54),(0x324b7,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1140,![7,-4,1,-18,-14,23,11,22,29,-5,-2,-37,-40]),(154,![40,-21,30,-13,-33,7,22,-14,-13,32,-31,28,-9]),(922,![40,26,-37,16,4,34,-31,-16,-23,21,-5,-20,-3])]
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
theorem conclusion : AffineWireTree.Solves t2424 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2424

namespace W113Vega13.C00.N2426
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2426
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2426.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x5c8d9,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020136020704]⟩,⟨2,0x41ab9,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,85467,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,52392,0x110101000112,[.raw 2 0x35ddfd7 10 0x136012e012c06013002]⟩,⟨2,74338,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,90191,0x120101011001,[.raw 2 0x37ddd7d 6 0x13502013302]⟩,⟨2,42178,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,7352,0x110101011002,[.raw 2 0x35ddd7f 6 0x13502013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2426.length) := [(8385,0,0),(14735,0,1),(16138,0,2),(15003,0,3),(14893,0,4),(15298,0,5),(15146,0,6),(15930,0,7),(15370,0,8),(15892,0,9),(15811,0,10),(16215,0,11),(14777,0,12),(8143,1,1),(15419,1,2),(16146,1,3),(16014,1,4),(15514,1,5),(15455,1,6),(15087,1,7),(15564,1,8),(15203,1,9),(15212,1,10),(15314,1,11),(16134,1,12),(8480,2,2),(15717,2,3),(14541,2,4),(15232,2,5),(14965,2,6),(15288,2,7),(15119,2,8),(16054,2,9),(15329,2,10),(15923,2,11),(15505,2,12),(8088,3,3),(15632,3,4),(15393,3,5),(15431,3,6),(15303,3,7),(15325,3,8),(15173,3,9),(15276,3,10),(15210,3,11),(16422,3,12),(0x13f2c7,3,34),(0x6d384,3,45),(8401,4,4),(15296,4,5),(15906,4,6),(15691,4,7),(15553,4,8),(13841,4,9),(15858,4,10),(15326,4,11),(16222,4,12),(7970,5,5),(15727,5,6),(15428,5,7),(15823,5,8),(16365,5,9),(15400,5,10),(15333,5,11),(15207,5,12),(7983,6,6),(15457,6,7),(15713,6,8),(15385,6,9),(15595,6,10),(15173,6,11),(15634,6,12),(7918,7,7),(15551,7,8),(15374,7,9),(15879,7,10),(15973,7,11),(15321,7,12),(0xcba99,7,48),(0x50b8a,7,54),(7887,8,8),(15976,8,9),(15502,8,10),(15399,8,11),(15176,8,12),(9232,9,9),(14983,9,10),(15481,9,11),(14171,9,12),(56434,9,39),(7926,10,10),(15698,10,11),(15390,10,12),(7956,11,11),(14974,11,12),(8543,12,12),(0x323df,12,35),(33357,13,43),(0x196e7,13,44),(76266,13,45),(0x3b48b,13,48),(0xcceb6,13,49),(0x3fd12,15,43),(23850,15,45),(0x442e5,15,48),(0x254b0,16,43),(0x4a0e5,18,35),(51759,18,51),(56335,20,43),(0x184f7d,24,34),(30515,24,39),(23425,24,40),(0x27a14,24,43),(0x14b3fd,24,49),(0x688e9,24,52),(11470,24,54),(0xa7c60,29,36),(6690,29,39),(9821,29,40),(0xc0701,29,49),(26165,32,39),(15590,32,40),(0x35309,32,48),(75384,32,49),(0x1647e9,34,46),(0x4bf0a,34,47),(0x362076,34,53),(0x13439b,34,55),(0x3cb248,35,36),(0x1c6d0,35,39),(0xcb594,35,44),(0xbed9e,35,45),(0x76efe,35,48),(0x49a17b,35,49),(0x1aaf06,35,50),(0x549e4b,35,52),(0x23a044,35,54),(0xb7b4d,36,43),(0x33fa6c,36,47),(0x3d506,36,55),(14057,38,44),(24023,38,45),(3654,38,49),(7891,38,50),(1768,38,54),(99579,39,46),(43625,39,55),(24968,40,43),(46012,40,45),(44807,40,46),(1719,40,48),(25315,40,53),(33842,40,55),(8946,43,44),(0x2b1e21,43,45),(0xe5660,43,53),(0xae441,44,52),(0xebb27,45,45),(0x16afb2,45,48),(0x1adb6a,45,51),(0x129eea,45,53),(0xd9928,46,49),(0x155aa5,46,54),(0x1a3655,47,49),(0x8f6ad,48,48),(0x226e5,48,51),(0x122ce3,48,53),(70884,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1396,![6,-1,-2,-14,-7,16,7,25,15,5,-4,-12,-40]),(25926,![2,-2,1,-2,-3,1,1,0,1,4,0,0,-3]),(373,![17,-23,10,-17,-28,12,5,1,6,40,-1,1,-28]),(2803,![5,5,-13,-13,-8,14,-6,11,16,34,-3,9,-40]),(1367,![13,10,40,13,-30,-9,-23,-8,-14,23,-13,7,6]),(617,![40,-26,13,-18,2,-18,-13,24,-9,-29,22,30,-18])]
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
theorem conclusion : AffineWireTree.Solves t2426 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2426

namespace W113Vega13.C00.N2427
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2427
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2427.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1763115582b55cee,0x120101011001,[.raw 2 0x37ddd7d 6 0x13502013302]⟩,⟨2,0x1f4df34a105cc898,0x110101011002,[.raw 2 0x35ddd7f 6 0x13502013202]⟩,⟨2,0x32c43e6b8c45173a,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020136020704]⟩,⟨2,0x17cf0b27f0804922,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x256d5e4a42a7bb88,0x1000210111100,[.raw 2 0x1ff755f 8 0x12c020704013602]⟩,⟨2,0x133705fa4855fda6,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x9cb9a330ebec48a,0x110101200110,[.raw 2 0x35ddfd7 23 0x373719331e2f052e052c012a0821021d0c163713013002]⟩,⟨2,0x3e5e7aeb50683fa,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x44e912841dcf396,0x1021010100110,[.raw 2 0x1f777d7 6 0x13302013502]⟩,⟨2,0x27c64f6b8668400,0x1011010200111,[.raw 2 0x1d77fd5 21 0x5340a22021d0218021604150f0d01370130012f06]⟩,⟨2,0x104640283353eb38,0x1211010000111,[.raw 2 0x1d77fd5 12 0x13402090401370130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2427.length) := [(0x28871620e9eae82e6,3,45),(0x3109777b4a5c1a1c,7,46),(0x46de2f3479107b02c,9,9),(0x2ea116f4213dd99c,9,29),(0x3f14179458bd1094,13,47),(0x62ceac95b0cf04a8,13,48),(0xa6ad06f53011305c,13,49),(0x843f201af756b30,14,14),(0x2021b26cf4ff5ae6,14,52),(0x34067541e51093bc,14,55),(0x1dcaf2b3bedb93d4,15,45),(0xea64c2464455ccf0,15,48),(0xaeeee52c6e559510,16,47),(0x31cde5a2b8d2eaf2,16,48),(0x4f670dc5baaf0b6,20,43),(0x1739690807500956,20,53),(0x760489ef10afd30,21,51),(0x3407e7136829178,23,51),(0xac512dc2d029a68,24,34),(0xc531a8bf76724d4,24,39),(0x3ec368d2b1b3aa,24,40),(0x216086cfa64df67e,24,43),(0x1f95fe7ecc5bc2ba,24,49),(0xf0994ce20d03d740,24,53),(0x1148b8ad56b9dc68e,24,55),(0x6ab110f46cc1f7ae,27,51),(0x72e1448fdf33c86,28,51),(0x8ab8471d29f8e28,29,29),(0x207ce2cd4f7bf60,29,39),(0x1c3a0a1747cfd21c,29,43),(0x4355929ef6ff7308,29,47),(0x26c029a9d6fa92be,29,48),(0x827af36cc3bf9e9e,29,49),(0xb5bde09c4918c7e0,29,55),(0x37d259d2c6db752,30,51),(0x3a06148fecd1d8c,32,39),(0x13d742030c49e9afe,32,49),(0x93468f89eec940be,32,55),(0xf06e18b865e0fc,35,39),(0x18bfdf7b31201c64,35,42),(0x553031adeb952f40,35,44),(0x16d526b58159c18c,35,45),(0xe082c45fcf5563e,35,52),(0xcc97b743373eb4da,35,54),(0xb57850acbc8991d4,36,46),(0x3099ba3aecdab046,37,46),(0x13b89e115bcd0a33,38,44),(0x60e9bf108899136,38,45),(0x286879b7cf543d5,38,51),(0xe747878ba988cc5,38,52),(0x37008a5630e86b4,39,43),(0x137bfcef72063f81,39,46),(0x525b2a9be45935a,39,51),(0x87ae89d9066d3f4,40,46),(0x15962d5c0a3d713,40,51),(0x246ef08c8a5cbcd8,43,43),(0x1bbcb4dbb2feeff5,43,45),(0x10b13eecf5b32b20f,43,48),(0xd87de3f8a0ec77f4,43,49),(0x1048559ffdf1e04c9,43,52),(0x14476c587f9d8655,43,54),(0x562b2bc4f3d40683,44,44),(0x123aaf575b06ba8e2,44,45),(0x1de4329ff141c3e9,44,47),(0x22be36c93651cd1d2,44,52),(0xe5192f17f999460e,45,45),(0xac2c55968f083799,45,48),(0x1e840df45225b23c4,45,52),(0x33095ccc7052636,45,53),(0x13fd05dbebe8f1961,45,55),(0x321003016589fd4,46,46),(0x18c7f0bcff3fda21f,46,52),(0xadc4550d885112a3,46,54),(0x1847f8b03edead09a,46,55),(0x19432b5a8f934899,47,47),(0x8ab8a7ca6ba6159b,47,52),(0xda159d96f7a4e2cf,48,52),(0xb649de6fecb6a09,51,55),(0x406b793dcf6afd9c,52,52),(0x983d4a1b2db2b6c9,53,55)]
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
theorem conclusion : AffineWireTree.Solves t2427 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2427

namespace W113Vega13.C00.N2429
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2429
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2429.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x7c66ccbf507d40c1462,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020136020704]⟩,⟨2,0x139988c21b03a77f0a4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x248d8a8544f1f76b7b6,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x265dbaad42df55af01a,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x1811a2e522cd82830c6,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0xfc804f850e0d244056,0x110101001120,[.raw 2 0x35ddf5f 12 0x12f02013601350130022408]⟩,⟨2,0x4ba3b28f832a6ffb3f8,0x1001010200110,[.raw 2 0x1f77fd7 19 0x135020534053105300a240420041c02190f0f]⟩,⟨2,0x14e4bc3b0fb0ff0fea,0x1001010101120,[.raw 2 0x1f7775f 12 0x1350130012f060136022404]⟩,⟨2,0x160c6b0f4a499ca8012,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x1ce5eef2743239ea402,0x1001010110021,[.raw 2 0x1f775fd 12 0x13601350130022408012f02]⟩,⟨2,0x27446dfc87e2844aff0,0x110101011021,[.raw 2 0x35ddd7d 8 0x131020404013502]⟩,⟨2,0x21efacafe2c65b6c8be,0x111001020011,[.raw 2 0x357dff5 8 0x13602012c020704]⟩,⟨2,0xb64b81658fded00fbe,0x110101010021,[.raw 2 0x35dddfd 12 0x13602240401350130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2429.length) := [(0x137381682a489380a5a4,7,28),(0xe97e07fdf8a3b93c8e8,7,29),(0x291d23d7782fba28df4,13,43),(0x10883f9c9aab0a61f8e,13,45),(0x88b21a8a76fd7aab12a,13,48),(0x26d4ff946cca1d0216e,13,49),(0x143e09c4af1491308e8,14,15),(0x81b1564d2eb2223fadc,14,35),(0xbef28d1280e0bc26bbe,14,44),(0x72b2414b7c301cf321c,14,45),(0xa64d22f55fe10de6438,14,52),(0x3a34ffcd97de1f6a8c,15,43),(0x6d5b64985a913fb47b2,16,48),(0x239cafc97e3e379ec28,16,54),(0x2117574e14407ad3a70,17,35),(0x1ab1e72ef453b107e28,17,45),(0x3122f060dc1ef97e178,18,35),(0x46600791d3cd05f39fe,18,48),(0x5ffdcbaf5483930c14a,18,54),(0x5d9d8d8e875d821cb0,20,46),(0x9b27c8bf81b6c6c6bc,20,48),(0x254b0b30eebb576f9c0,20,53),(0x17de1ba46fd40effc0,21,40),(0x21fba3d6e75de87f51a,22,48),(0x2cc073d451ad9c1f880,22,49),(0x27850f2ad7263eb1068,24,24),(0x6e2e735e62e2dad4a,24,40),(0x54dad240ee972e64338,24,53),(0x4f3d5287282fc0fb08,25,29),(0x228fff50b7288e765c,25,40),(0x170e97321ad5cf1139c,25,51),(0x1c1c5968fb4ec55b18,26,49),(0x1c2ff42118f8611907c,27,29),(0x8799305550d42443be,27,40),(0x3ae3ce4fffa9fe9c72c,27,49),(0x3dd6cd1051fc7e5872,28,40),(0x88a60fe47e0728e0648,28,53),(0x4858bf927404e2d824,29,29),(0xf80127b1f6ae1e06a4,29,30),(0x43cf0b066c836b30c1c,29,43),(0x47f3fa6bba13e32b5ae,30,53),(0x5128ccf82e4dceae18a,31,49),(0xc8de599bc1afc68a5a,32,40),(0x7555d8a56d3791b5a,32,42),(0xe25fef9cd0cafb35c30,32,44),(0x7f029f1b67d16764a5a,32,52),(0x3435dc77b49fe0cf740,33,43),(0xcc154a246e048180b08,33,49),(0xec8edcd06688c4623e,35,38),(0x2eb91cddcd04db6b64,35,39),(0xa73a9c4779c893127a,35,42),(0x15f418ce75be92d0df56,35,44),(0x4e4e1217d8e3509a6dc,35,52),(0x138ef81bb2eacb39822,36,38),(0x97d1fc8df84639303ce,36,54),(0x726f2d49b94bcf0fb,38,40),(0x142a05ed6131f19a6c2,38,44),(0x1417fbd6a1f8cf6447,38,45),(0x2e25df19acf0d4aff32,38,49),(0x23ec6fde8a05a2b816,39,45),(0x1232a734e7b6f3a70d7,39,47),(0xeadb42d7ee6acfe0f6,39,53),(0x11c8f9fcff539a8c20d,40,48),(0x12700f1da93e62cde21,40,54),(0x122d3417b524655acc,41,54),(0x1f3ae938adf22749b81,42,46),(0x3389bbf64d5863d7c468,43,44),(0xd6ad0be403c5c779180,44,46),(0xea42adaa43238af8c70,44,52),(0x93f049eea0f48ce561c,45,45),(0x16adbd6cce7cfc60cfb2,45,52),(0x1ee3320467ada84ba195,45,54),(0x1e83c17f243a2f66a24,46,51),(0x7aa00d11ba06f658746,46,52),(0x25e12c7c7a13bd6d972d,47,52),(0x32efe33ef3d4bb6693bf,48,52),(0x1e4748e0967aa58a3acd,49,54),(0xcdd344e62720843ef38,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2429 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2429

namespace W113Vega13.C00.N2430
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2430
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2430.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4d7b0018604,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x46c0eda1a5c,0x1001010100120,[.raw 2 0x1f777df 8 0x135020131020404]⟩,⟨2,0xad46ec428e,0x1001010200110,[.raw 2 0x1f77fd7 19 0x135020534053105300a240420041c02190f0f]⟩,⟨2,0x52fe5de39a,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x20dc3d38b40,0x1000210101100,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩,⟨2,0xa979d181f2,0x1001010211001,[.raw 2 0x1f77d7d 25 0x13002323505341e310a2e0a2d012a1e240a221820081d3c15]⟩,⟨2,0x395187fdda,0x110101011021,[.raw 2 0x35ddd7d 8 0x131020404013502]⟩,⟨2,0x1fbbe1f92e0,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x209d67e5172,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013602]⟩,⟨2,0x4b0daa6d92,0x110101211001,[.raw 2 0x35ddd7d 19 0x534053105300a240420041c02190f0f013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2430.length) := [(0x3ea3db56eec,3,18),(0xe7be00e6a2c,9,29),(0xc15922e11d0,9,30),(0x50567e2a6e,9,39),(0x16e17ef8ac8,9,41),(0x40251ae12ba,9,49),(0x42f771370d4,13,14),(0x954a51950c,13,43),(0x18ab4069bb40,13,44),(0xb33c71d19b4,13,47),(0x84f257577f0,13,48),(0x2d2909d444,13,54),(0x136c1294dc84,14,35),(0x13d5e005ff4,14,45),(0x23b42361c4c,14,48),(0x8b4800e30c0,14,49),(0x52da033ddd0,14,54),(0x34b6781b450,15,35),(0x1253b6a7f1e,16,47),(0x11a89d516d8,16,48),(0x515da877130,17,35),(0xbd0ba9342c,17,53),(0x31c3708704,18,51),(0x12f2953f7a6,19,47),(0x5151a7c856,19,48),(0x4d7e660cee0,22,35),(0x1b615ae59ee,22,45),(0x1efa135128,22,46),(0x3b992804428,22,47),(0x35e3bc87408,22,48),(0x22c2d1a1b24,22,53),(0x3258dbaf788,23,46),(0x2a4575d1e8,24,25),(0xa26b4f85bc,24,29),(0x954a51950c,24,43),(0x9e553d0a6a,24,44),(0xd148ea1d1a,24,45),(0xa4a1a84af12,24,49),(0x100f5944bbd2,24,54),(0xf8d132a314,26,43),(0x197e3831a7c,26,44),(0x4b35cf6db46,26,48),(0xd486b81840,27,29),(0x2e186663158,28,29),(0x18a552bca98,29,29),(0x92e2e1def6,29,45),(0x1cc06d29d52,29,47),(0x8501f6de094,29,53),(0x17fee9b1a2,32,41),(0x7d20b1de860,32,44),(0x11a5e00d4a2,32,45),(0x223bade09b0,32,49),(0x6fe2e253a4,32,52),(0xda81bf73ac0,32,54),(0x3e82dee267c,33,46),(0x5834d64c212,33,47),(0x503a1345176,33,48),(0x1095b5fb25e,35,38),(0x19d938db53c,35,42),(0x717652fa0c0,36,46),(0x981d599f3,39,48),(0x472d92113f,40,46),(0x45ea542f22,40,48),(0x24e9f95505,41,46),(0xcd596c82bc,41,48),(0x12f57b97c15,42,46),(0xab60025830,43,43),(0x1bdf62eda5e1,43,44),(0x56efecf8a8d,43,45),(0x2ef76906a6,43,51),(0x4c39ecd325d,44,46),(0x4473633e0d3,44,52),(0x4c39ecd325d,45,45),(0xd191793baec,46,49),(0x7140889ce66,46,52),(0x3b27a32f318,46,54),(0xc2d19d72e02,47,49),(0x3ce8b6c4ed8,47,52),(0x1bdf62eda5e1,51,54),(0xa1e6d907ac8,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2430 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2430

namespace W113Vega13.C00.N2432
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2432.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x184ef64efbba1d1443c,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c0205350a3405330a300f2e052b041d060d1411]⟩,⟨2,0xcd62087a5a49fa0034,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x5a7ee608db0c1e9dac,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013402]⟩,⟨2,0x62cc72b0e8a6d6b844,0x111011020011,[.raw 2 0x3575ff5 21 0x5350a3405330a300f2e052b041d060d1411012c02]⟩,⟨2,0x46c5d110d82a625494,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x6384cde98ed128bed4,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x1976ca6d7f4a25006c,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2432.length) := [(0x3a96b497fd39702f5c,10,40),(0x481adada1b5dec3ebc0,10,45),(0x2336e1bd29608e4d178,10,48),(0x7f72a197c5877fed31c,10,53),(0x9fdb977595b8699ef8,12,22),(0x2eef126dc80a6517c2f0,12,35),(0x26a9cb68d0755394bf4,13,45),(0xce8d6c33279733d3e8,13,48),(0x30a2f1d45ad49bf6af4,13,49),(0x4b5bf35f5baa443e28,13,53),(0xa7fca975784b924378,14,14),(0x3991dd53f78bf374c,14,39),(0x47abd5dc8c0200bfd40,14,44),(0x1c065f2599924402578,14,49),(0xb1814019147e149a00,14,50),(0x53bffd9b111f939c98,15,48),(0x7ac24f8ff1c1195a80,15,53),(0x1a80bb6b936f88a99f0,20,46),(0x10a3f5c4611c7a255c4,20,52),(0x86a24ebc9e54d3f5b4,20,53),(0x15aa13802567524f2b8,22,34),(0x24fb7bfb94ad5090428,22,36),(0x177a7a59157f2f8c58,22,39),(0x32965449c69d1f7ec4,22,44),(0xb72c40b28768bd24fc,22,48),(0x193182c932c4d073970,22,50),(0x27bb06b358ebd261658,24,34),(0x407a9b31ed1d3f2ef0,24,50),(0xbba5e678d75c8c948,25,51),(0x1d60f6bd8a96751d2b8,25,53),(0x1198c27edf027ba418,26,34),(0xceee0c1b7c76c6d644,26,44),(0x196f6dcb5e8321cb420,26,49),(0x6c6d39baab292c5aba8,29,34),(0x19c3eca52648f89b10,29,35),(0x3c0a011e72010338d98,29,36),(0xb52adb994a92cc548,29,39),(0x131873f4835b66b818,29,40),(0x96d068e1b7912ff56c,29,45),(0x1df8ac4a12473a2b958,29,48),(0x55f0a86db6674c9b0c,29,49),(0x6b1f02056a6fd4694c,29,52),(0xa2c7f8f8d21542deb8,32,34),(0x1d6cc3d6cb70ae5f690,32,44),(0x6c1c23591a0df628dc,32,45),(0x20d8c92dc4c3f165a94,32,49),(0x6cecde61985b363200,33,49),(0x7062adebe3abdfffe34,34,43),(0x1485124155896ebcd754,34,46),(0x64cc2cc95f446cd1b28,34,48),(0x8e53fac8c8e89baa0c6,34,52),(0x16d53538fc57d76e5c,35,40),(0x5ddddc6020554dd8fc8,35,45),(0x51fd3cdc50c4e54f520,36,46),(0x3232a439803850edbca,36,52),(0x243c19e4deb8ce94b0,36,53),(0x529d388ccdefaa6dc8c,37,46),(0x9da2ca2740ca6c9fc,38,44),(0x44c095fca361020048,39,43),(0x18d24e07e303d70ca4,40,46),(0x47f1b2f80eba5e4334,40,48),(0x17a3dd81ee4cd225c6,40,51),(0x1dc72d85f005f98bbe,40,53),(0x8f3390c22e57cfbe2,41,48),(0x12e764c54645032754,41,52),(0x4b9af73bb884909e8,41,53),(0x3462c551bffaa06fef,42,52),(0x6634d32a738ec0431ba,43,44),(0x37002891f28d3916292,43,49),(0x12288bf278887e9fc58,43,50),(0x51798954f411de36d34,44,44),(0x445b452301005119000,44,48),(0x72c15dc3bec44f0c08,45,45),(0x71a14257e63ac066ce,45,47),(0xe3ed00a094501ce60,45,52),(0xb75e596fa3bcb679ea,45,53),(0x56a2428e4b8edf15ed6,46,49),(0x474d073c54524d2546,46,51),(0x217bf5d191655b42200,48,48),(0x588532ed2c2b1843400,49,52),(0x3245e3440441518626e,49,53),(0x17d68414962456e4362,51,53),(0x48a29593ed0b8d01d57,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2432 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2432

namespace W113Vega13.C00.N2434
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2434
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2434.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x64a92b57f8cfa43bbde03c,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020136020a020706]⟩,⟨2,0xba17def83aa8f70f0d7ee0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xc5d7c9502439ca664c8b0,0x111001020011,[.raw 2 0x357dff5 10 0x136020a04012c020704]⟩,⟨2,0x91a4f3f10bc56360581820,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013501330131020708]⟩,⟨2,0x985be5708753c9e3f3fe58,0x101001020011,[.raw 2 0x377dff5 10 0x13602012c020a020706]⟩,⟨2,0x6b1938d6d3f14f7f2a4d4c,0x101001010021,[.raw 2 0x377ddfd 12 0x1360201330130012f022408]⟩,⟨2,0x32e66c1dc218612958a4a0,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x51683959062fd69232b3ac,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x13133d518d7b72baa0ac4,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x2a621286d0a25814c09ba8,0x1001012110001,[.raw 2 0x1f775fd 8 0x135020704012f02]⟩,⟨2,0x59c34f9aeda50527a035f4,0x1010110101120,[.raw 2 0x1dd775f 12 0x1330130012f022408013602]⟩,⟨2,0x21cfd2b819996609f10c18,0x100101211001,[.raw 2 0x37ddd7d 32 0x19367d35193401c83132307d2e02ac2b0428012764241e191e1702c519013302]⟩,⟨2,0x328924c6f7e6525339fcd0,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x1350201330131012b020708]⟩,⟨2,0x2848f345e35d9be6295ff0,0x100101010021,[.raw 2 0x37dddfd 12 0x13602240401330130012f06]⟩,⟨2,0x321d73b93f919acaf977f4,0x100101011021,[.raw 2 0x37ddd7d 12 0x1360130012f022408013302]⟩,⟨2,0x60b23ccd6cd2474ee4d800,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020c04]⟩,⟨2,0x78ea753a0316c405188bc,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13502012f020704]⟩,⟨2,0x1c48648424fead287195d0,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013402]⟩,⟨2,0x7b2f31f7f510f1f47612ac,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0x1e224c5e60caf93d16aec0,0x111011200011,[.raw 2 0x3575ff5 21 0x1360134013301310130022e012502220211012c02]⟩,⟨2,0x1ec42e06d5d1337b20fe14,0x1011011200011,[.raw 2 0x1d75ff5 12 0x13501330131020708012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2434.length) := [(0xcad57cd3a9e479404ffce8,10,40),(0x167c3c675c1051e6621904,10,42),(0x65d645b6ef5f37232fbf98,13,13),(0xf67042b4346f17e0e52988,13,35),(0x28c356784b98892e1bb10,13,40),(0x283b22ec8c4ef5007e7c5e4,13,49),(0x1555c8eda50e2cbe01942d0,13,53),(0xd2b3f4d109f7aba64f6230,13,54),(0x50b27f12ed08abe7c6ee7c,14,14),(0x1340eccddf4bd0c0ce19d4,14,44),(0x14fb309b86bc9013fcabbac,14,46),(0x1c6f1a98facf0233f2f806c,15,43),(0xccb891812b8d2c082aa014,15,44),(0x1e1e4e18c0622e3c916ff10,15,54),(0x2eb3672171b7c64bbf02c,16,16),(0x165c0c8397c7a30e29fd7b4,16,43),(0x1dbed45d12abe468dab7784,17,44),(0x43a28979a16c118ebae85c,18,44),(0x11a79707ace1524293855f8,18,54),(0xf698b6a2a865580eb49f8,19,48),(0xe2e5d5522001b1ea84e17c,19,54),(0x6194219c47aaeecc175168,20,22),(0x1419b4f828660e403c9c484,20,46),(0x129cb2d9c46adc5691b2884,20,51),(0xee1c99359a416e1fd1ab94,20,52),(0x3cac6dd5ca077273b566a0,20,53),(0x1db452e28ca4d339669870,21,53),(0xaf6b286db163d7287b5488,22,24),(0x5a9c994fa0f66e57bf0e4,22,42),(0x33ce84f307d8edc3c79244,22,50),(0x8d06a66baf66f8dae6dc34,22,53),(0x2633d6a0f1e92806d9085e8,23,34),(0x6e4f3c8916241e02980138,24,34),(0x1f5407adce4c5771be51a8,24,40),(0x25ee8646508e021d8dd9f50,24,46),(0xa3d00ce0b0163ad2e58848,25,53),(0x5848300c9b33dc42f9c610,26,48),(0xb114a0dfe81c2c1a691004,26,49),(0x2766ceff67b3ba896f364e0,27,36),(0x46856b77953ee3d09203d8,28,36),(0x7983ef615146416835ec8,28,48),(0x3e67d74519fb57a1ce905c,28,49),(0xae7a943ea53b0eb4c5a1d0,29,34),(0x1be127ffe7d64078b53ec,29,40),(0x1966fbbd80e47cc9f54bf5c,29,46),(0x2429464b73c8838bfd04434,29,52),(0x1a6589fe24eb6ddfab4090,29,53),(0x18ea71efc4659b611ca0f8,30,44),(0x1cae452d2930b29645a713c,30,49),(0xa0bb66745f96ac4fee550,31,40),(0x6bc6d5462a2585ca932ba8,32,49),(0x682f9e0bbf986a59dbe5cc,33,48),(0x130236cd4fbf2088327c83c,33,49),(0x5aed73f2e80df590c64730,33,54),(0x2a41a78f613f3fb77e5b14,35,39),(0x39a4aad721e6127fba66bc,36,38),(0x3a44267fe56e09af02bef4,36,40),(0x349aec4f0a2861fefe590,36,42),(0x1326d2563a6e8574c9afe,38,49),(0x60e08c8536d599443a6f,39,39),(0x4391208ff060cb686e406,39,51),(0x48d009f1d93142512e162c,40,44),(0x32a14b348c5c5f33a845ac,40,46),(0x452e321bb7d4f0a883ae5a,40,48),(0xe35e6bf475980710dd51e,40,52),(0x626cf0e0d5049c6ee3a0a,41,48),(0x3a353bfd6671f3e7e6c06a,42,46),(0x2cfef34759558175bcd318,42,52),(0x25a96cbbd88063fb5c6348c,44,54),(0x68dba398f426ca9ef5bea,45,45),(0x4248c5e82e5c4d7bde86dfb,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2434 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2434

namespace W113Vega13.C00.N2436
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2436
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2436.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x9d044,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1fa0d,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b020a360f350534283323310a2e0128021b0e1902160215020e3c19]⟩,⟨2,49684,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,14305,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,65540,0x100101211001,[.raw 2 0x37ddd7d 21 0x135013401310130012e012b0224020b0211013302]⟩,⟨2,20554,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,13201,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013402]⟩,⟨2,64027,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020706013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2436.length) := [(7187,0,0),(9454,0,1),(13399,0,2),(10051,0,3),(8214,0,4),(10319,0,5),(9731,0,6),(11855,0,7),(9768,0,8),(9805,0,9),(9767,0,10),(10292,0,11),(9384,0,12),(6052,1,1),(9415,1,2),(10673,1,3),(11574,1,4),(10649,1,5),(10891,1,6),(10225,1,7),(10276,1,8),(10155,1,9),(10429,1,10),(10718,1,11),(11624,1,12),(0x1621b1,1,49),(6056,2,2),(9832,2,3),(9341,2,4),(10364,2,5),(10025,2,6),(11274,2,7),(10340,2,8),(10424,2,9),(10354,2,10),(10391,2,11),(9383,2,12),(5426,3,3),(11227,3,4),(10264,3,5),(10281,3,6),(10886,3,7),(10610,3,8),(10756,3,9),(11506,3,10),(10915,3,11),(11429,3,12),(0x1d516,3,40),(6031,4,4),(11054,4,5),(10135,4,6),(10139,4,7),(10831,4,8),(10175,4,9),(10789,4,10),(11686,4,11),(11490,4,12),(5472,5,5),(10851,5,6),(9981,5,7),(10913,5,8),(10405,5,9),(10233,5,10),(10259,5,11),(10210,5,12),(5768,6,6),(10228,6,7),(11192,6,8),(11843,6,9),(10903,6,10),(9523,6,11),(10189,6,12),(5775,7,7),(10456,7,8),(9942,7,9),(10512,7,10),(10277,7,11),(10921,7,12),(6073,8,8),(10765,8,9),(9883,8,10),(9474,8,11),(9589,8,12),(5916,9,9),(11134,9,10),(9753,9,11),(10759,9,12),(5466,10,10),(11689,10,11),(11427,10,12),(0x1c1b4,10,24),(0x45535,10,34),(0x34b026,10,36),(0x11249a,10,45),(0x2a0b0,10,48),(6213,11,11),(12092,11,12),(6176,12,12),(0x359632,12,35),(0x32699c,12,43),(0x2a32af,12,52),(0x7092a,13,44),(0xac9e1,13,48),(0x3969c,13,54),(0x34539,16,43),(0x1f343,19,48),(0x1c41b,20,48),(12663,21,48),(35861,22,39),(0xa2e42,22,48),(26229,23,48),(0x1cffc5,24,35),(0x99e1f,24,43),(0x109643,24,47),(0xaa5e7,24,52),(90033,24,55),(58859,25,48),(0x7069c,25,49),(0x2f3bd,27,49),(0xff039,29,34),(0x8196c,29,36),(33386,29,39),(34385,29,43),(0x87797,29,44),(0x8a9bd,29,48),(0x821a1,29,49),(95817,29,52),(8334,29,54),(0x21450,32,34),(0xc949e,32,49),(0x18ba3,33,34),(0x31c2b,33,49),(0x140ec1,34,35),(0x7d557,34,43),(0x3037d0,34,46),(0x1a911a,34,47),(0x139881,34,52),(0x24fdb8,34,55),(42989,35,36),(0x260371,35,44),(96474,35,53),(0xf3460,36,46),(49668,36,48),(0xc0ec9,36,49),(0x15546b,36,52),(0x69fe4b,36,55),(0x2cf65,39,46),(19707,40,43),(38282,40,52),(8977,40,55),(0x2c0c6,43,44),(0xbbe38,43,45),(0x1f6270,43,49),(0x61f28,44,46),(0x12411b,44,48),(0xc8c02,44,55),(0xf40fb,45,52),(0x32893,45,54),(0x27c149,46,49),(0x257a46,46,53),(0x712ce,48,53),(0x1cb54,49,52),(72205,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(4667,![2,-3,2,0,-4,0,1,-1,0,4,-1,2,-1]),(780,![24,15,6,-20,-16,6,0,13,18,-10,-18,-40,-19]),(619,![32,6,24,23,-24,-19,-30,40,-23,-24,16,7,33]),(1468,![3,-6,9,6,-35,5,-6,28,10,40,-5,14,-31]),(294,![19,0,5,-14,-19,13,9,-9,0,-2,8,-40,-8]),(368,![40,-10,27,-13,-3,0,-14,-8,-28,-19,-14,27,-10]),(1834,![1,18,-7,-9,-11,-17,37,-2,-40,26,-5,5,17]),(868,![8,-18,-32,-40,37,5,19,-18,14,21,-16,10,-37]),(951,![34,-38,32,-3,-40,-5,7,16,11,28,-5,-11,-37]),(1320,![5,16,-14,-18,-8,8,-12,12,23,-2,25,-40,2]),(1478,![7,-20,0,-7,30,9,-18,8,33,-40,-21,6,-26])]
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
theorem conclusion : AffineWireTree.Solves t2436 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2436

namespace W113Vega13.C00.N2437
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2437
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2437.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4542a09bfd0917a,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201370209020706]⟩,⟨2,0x8f3f7c4961cc434,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x6c8fc328c31b64c,0x100100211100,[.raw 2 0x37dfd5f 40 0x12b0203db370196360196340196337d2e01962d132806270a1e01be1901be16018c15460d08e51b]⟩,⟨2,0x4bedb2ee49656c,0x1000210111100,[.raw 2 0x1ff755f 10 0x12c0207040137020904]⟩,⟨2,0xf919cb8b1fb232,0x1001010111102,[.raw 2 0x1f7755f 21 0x5350a30052e052b022104180216020e0f11013702]⟩,⟨2,0x3f06b8646c46f4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x64360ee0f85618,0x111201000011,[.raw 2 0x357dff5 10 0x137020904012c020704]⟩,⟨2,0x14ac643151493de,0x110101000112,[.raw 2 0x35ddfd7 25 0xf370535052f0a2e0f2c052b021d041b0216020e1915013002]⟩,⟨2,0x8dd4fd5e8b713a,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0x514f1411a19b67e,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x16c916abfabd708,0x1001012110001,[.raw 2 0x1f775fd 8 0x135020704012f02]⟩,⟨2,0x1e9f23260c41b5a,0x110101200110,[.raw 2 0x35ddfd7 33 0x1b93773332332232f232e732d232c732b052a04213c20201e0e1b02d91b013002]⟩,⟨2,0xe7c6138047503a,0x100101211001,[.raw 2 0x37ddd7d 12 0x1370130012b020608013302]⟩,⟨2,0x1f393b9289c7f7e,0x100101210001,[.raw 2 0x37dddfd 16 0x1370135012b02070801330130012f06]⟩,⟨2,0xf7ef9f9d3664e,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0x1f79a7a72da5482,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2437.length) := [(0xf10429317aa87bc,7,22),(0x21534f768538a1ac,10,13),(0x61737d71d26d768,10,15),(0x58f8f8f17b7cbc,13,13),(0x3a4514761823ca4,13,15),(0x197783a186893b90,13,43),(0x52a74b5b0704bb2,13,44),(0x189adf06f1fbd9c2,13,45),(0xfc3883aeaf7898,13,48),(0x1e7efda840348bb2,13,49),(0x8772f57eaa7b944,14,14),(0x1701385b79b9d14,14,24),(0xfd280afce0867aa,14,43),(0x10f2ac6a0fbc0cf4,15,44),(0xf56eb15551ad23e,15,48),(0x448d0d858465e58,16,43),(0x166b0c147521c3cc,16,47),(0x3e288bf4993efdc,17,43),(0x1d096654c85b83e,18,48),(0x825bb8fb4038a22,19,48),(0xd3cfa8c15bd5458,20,51),(0xcca49798659dc4a,20,52),(0x85481e999b9daaa,21,48),(0x10e9a5e7cd6c96c,21,52),(0x1cd2ed8b88bdbbe,22,54),(0x21a35d5cf111e34,24,27),(0x14a86a5be98f840c,24,34),(0x4ddf2c30529d6e4,24,35),(0x6d3b4861bcec76,24,39),(0x12bba366f6a6e46,24,40),(0x446d6b8a1199d28,24,43),(0xf33457a31d25d2e,24,46),(0x2003fa7f182ea120,24,55),(0x5f3582255ea27f2,26,55),(0xdd317afd1b528a8,29,34),(0xad1f263382ba7e,29,39),(0xd3ba92267a07a,29,40),(0x99683d07952096e,29,43),(0x10a0342c7ec71f48,29,52),(0x22b486076f1ac8e4,29,55),(0x1e065d8fed42dc,30,51),(0x7e9c3c7af8743a4,30,52),(0x22fdcbd22811fd0,31,51),(0x71a9522a54b0072,32,45),(0x8c8d06ebf0e1828,32,49),(0x590a66fea76bbaa,32,54),(0x1dae7d47a0aa0bfa,32,55),(0x2b6a26f2fbfb5cc,33,35),(0x117d7276112aae12,33,48),(0x1941c53834082708,35,44),(0x8ccd2244b59d6e,38,43),(0x1707aec83b85b3a,39,43),(0x53b8b71bb92a600,39,46),(0x1c51d7c3b192a8,39,47),(0x13d46d1a63fdae3,39,52),(0xe7155feb9a56bc,40,46),(0xb426c3e7d6fb92,40,52),(0x8f6bb59a281810,41,48),(0x425c3a69d07d1,41,52),(0x300e7d1fc692ad,42,46),(0x5e2fb206424730,42,48),(0x3256bd9b57738875,43,43),(0xa79af3b6cb6406f,43,47),(0x245aac99254413c8,44,45),(0x41176a2ff3bf4a60,44,47),(0x11c160e0b86b06ad,45,45),(0x1f533da04d16ec0,45,47),(0x6fd90f1df1531f3,45,49),(0x158591eec9c8e7fb,45,54),(0xbcf3c1091d71055,46,54),(0x8e9fe01259ec4c51,46,55),(0x438b7c9d86f99c4,47,49),(0xda1b8bb80e272ed,51,51),(0x93dff45038e3ff3,51,54),(0x35da5f2b3c5f42a,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2437 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2437

namespace W113Vega13.C00.N2439
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2439
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2439.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2015082f9303f5398c4e70,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x724ef4b5aeea6d01b7d7c,0x1201100111000,[.raw 2 0x1f5f57f 8 0x133020904012e02]⟩,⟨2,0x1192ddae25314f50a472a4,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩,⟨2,0xa05250fbd965bcb4e5ade,0x1200100111000,[.raw 2 0x1fdf57f 8 0x13302012e020904]⟩,⟨2,0x8807802b1b6929c68adae,0x1001010112001,[.raw 2 0x1f775fd 6 0x13002012f02]⟩,⟨2,0x1906193ecc5e5039fbbd70,0x110101021000,[.raw 2 0x35ddf7f 21 0x13202052e052c0a22021d021a02190218020e0a11]⟩,⟨2,0x85ea33306b2898dc34382,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2439.length) := [(0x522720c702b5341c3505c,13,22),(0x4f7e88a0666295f94e5436,13,44),(0x23f87c59ae01f0a0d15eec,13,49),(0x1f1f2f3d6337958c127c0a,13,51),(0xeedc6b2df50256ebc0f50,14,14),(0x4aa4e17e5c90bb29ac4c90,14,35),(0x1386f5d97ede3ae22b1770,14,45),(0x32c778107c23ea952c9f6e,14,48),(0xd516cb516ed9f70044298,14,51),(0x88f7a68531fef9385896c,15,45),(0x5b9e52a52d7ac0972f7a0,15,49),(0x3be88d6d209bf1ed074594,16,35),(0x226fe4cedfc2bcfc41d9c,16,43),(0x1d76eb27e435b1d91b6768,16,47),(0x6fff83fcc652edf1b5728,18,29),(0x2baae01e3533cba1a269e4,18,34),(0x622389f78e0c57046bd08,19,46),(0x9982c24d03c070d08876c,20,22),(0x7331296b62a558a524448,20,31),(0x224c8b6dba80122db61854,20,35),(0x113f5a5870d64b2ff857a4,20,43),(0x1682eb51000f67aebe582a,20,50),(0x25ff88909d1f72d5a486,21,39),(0x1e14b89093a89da1aa9f00,21,50),(0x3c21cf7223d98ddac7ee8,22,24),(0x26cfb957fb8b2ebacee4,22,39),(0xc16532660ac4467f422a8,22,48),(0xbc52403d5b95df8608fdc,22,49),(0x167aa9d60c2bbe20450ef8,22,50),(0x6bd140397bfc6709cfaea,22,51),(0xad154b88b6f9fcb9cbe50,23,29),(0x5d9ca33f9bceb3a8640430,23,34),(0x8ccc5238fa0c18f653b20,24,24),(0x16f0271a406cfd6a75f3c,24,25),(0xb8e3dd19c6b5a10ee15a4,24,28),(0x3526e60824e71b8cb66914,24,34),(0x15784866e0b1654fe7cc6,24,42),(0xa5fc2458981eb0487b010,25,25),(0x1b35ece06fcfc7441c5958,25,27),(0x1b0d4a3af4c1ee2889e372,25,44),(0xcc5c15bac5ae4c75638c4,26,26),(0x14beede00f7cb179774464,26,43),(0x195a09e987f1d350e2690,26,44),(0x4977f175e3ac6f85760d42,26,51),(0x24c790858891cab2233cc0,27,27),(0x22cd151f90c81a9991e,27,39),(0xb3d70cf7b345d68982a8,29,31),(0x11536ee770d00a4338e84,29,32),(0x62d26169eacad4e70c7ea8,29,35),(0xdb6f11d68cca9659f212,29,39),(0xea2cbd341f2d5fd492796,29,43),(0xb3c3c29e4a9f0af222096,29,47),(0x2df0a4dc9095f06041755a,29,49),(0xec948e8474dbce491e1c0,30,36),(0x1b45b2f43d38fa50a056d6,30,44),(0x68657f4b32dae764f0f86,30,47),(0x175e7cfa4652d6a7d2b80c,31,34),(0x2cdca87703d64526ae2e3c,32,36),(0x1498bccae082b3ca963b72,32,44),(0x48dfc1e4a512425dabbb4,32,45),(0x1d27ff6339abf50b362d3c,32,49),(0x5c5f424daef9abd26e8a8,32,50),(0x2c2aaed39535534db0a498,32,51),(0x80a446183b1d891ff880c,33,45),(0x2ca52a8a6341c5a39ecfc,33,50),(0x76794651fc39de280734,35,39),(0xac60daf6c0fe3392a122a,35,42),(0x76602540641474cf601f,38,45),(0x2f083c9aa80185b6534f5,38,49),(0x48c7ddcffbc99ff1928fa,38,50),(0x1ae5bb0e3f5e0e1e83f7,39,42),(0x1d6a7a60e9277e771e4c4,39,45),(0x35cf277ca68c9abc8ab6e,39,46),(0x4df587af7d080d2ad33ba,40,48),(0xa52a3afd4bbf514bec54,40,50),(0x18f385e26bf12ea1c075f,41,43),(0x1106c8be8b84f54f20730,41,45),(0xfbd64a4b73aacef6bbd4,41,47),(0x63d1e0c7d3fd7b0a9eb94,41,50),(0xa8ebdc6244b88c11be55,42,45),(0x344d1125520b673d4516e,42,48),(0x821b6814fdcca23abcc7,42,50),(0x5bce03678ac07e7dbfecf4,43,44),(0x44328421642fcd1f908660,45,45),(0x833f0399bb3a30082a9706,46,49)]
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
theorem conclusion : AffineWireTree.Solves t2439 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2439

namespace W113Vega13.C00.N2440
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2440
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2440.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x908ed8cb3dd0c3ddb72,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x66a3f220673049a0cb4,0x100100111200,[.raw 2 0x37df57f 8 0x12b020133020c04]⟩,⟨2,0x34686737151e8f93fa,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x2b9483862f4dc3ced6,0x120101011000,[.raw 2 0x37ddd7f 10 0x1320201330222020c06]⟩,⟨2,0x1f1b442b9dc70cf739e,0x110101021000,[.raw 2 0x35ddf7f 21 0x13202052e052c0a22021d021a02190218020e0a11]⟩,⟨2,0x19359ab914c5a682f8c,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x192061f71452f3c726c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩,⟨2,0x6350c54b5f793b9b09a,0x110101002110,[.raw 2 0x35ddfd7 6 0x12f02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2440.length) := [(0x27dd69854ee28506f950,11,14),(0x4a5b9206210d4c47c30,12,14),(0x2bd4415df43b98f233e,13,43),(0x14e316c6bc6e155f4e92,13,44),(0x2faa333bcdea1cd61f6,13,48),(0x6b8102967a57cc0836c,13,49),(0x2a8fcf127e1fab8edc,14,14),(0xd9247110a43cc73b10,14,16),(0xfc27d46086d4836e72,14,39),(0x529670315647d0d4a50,14,48),(0xda4726e6ec4dd46318a,14,49),(0x68139411dc2c301f05e,15,48),(0x867f18b1a2371a4344,15,50),(0xb70b7fce37417ab21c,16,16),(0x1cb9bfd2afa323ef8c4,16,22),(0x290c227da8ce8286e74,16,26),(0xf83c2af848c5e418e70,16,43),(0x54702294cdcf4183716,16,44),(0x97e9470faf28464c2d4,16,45),(0x19f79e4ff90c5b480e8,17,45),(0x2bd47d7f2e791415b4,19,43),(0x621e1a3b67afe7ac4c0,20,34),(0x2bd47d7f2e791415b4,20,43),(0x153102a1fd626a6b4ea,20,48),(0x4006ae0c798d4d74aa4,20,50),(0x7dcdf2de484a87b50a4,21,34),(0x289403b479ff47e7506,21,50),(0x4cfc4d198148ee929d8,22,34),(0x335824e3e2cd1b104f0,22,48),(0x13038e2d1cafa9a74814,23,34),(0x9881fc26a2c20bc29e,23,50),(0x31ee8d34323299c4998,24,24),(0x2dba35391091a7ee58,24,27),(0x1897c14591af106d864,24,30),(0x9c4c08336cec24d290,24,40),(0x1affd82af634f37c1bc2,24,43),(0x126f44647cc6e1ec24cc,24,51),(0x4f14e3f6c543ef04bdc,25,29),(0x4dcadb037348ae1ce6,25,42),(0x901dea621468ce8271c,26,34),(0x1638bcf13562beeebd0,26,43),(0x7e85f26c3d6a3d19e18,26,49),(0x5340939c0911b263c0,27,29),(0xe4e0364c8e93fa7dcc,27,34),(0xb674dd025a5ef46b4,27,42),(0xfc623d3fcb521ff03d4,27,49),(0x5b20625543be3f29f8a,28,49),(0x4914a75e104fd405d6,29,39),(0x2c6e6a7f1bd973e28,29,40),(0x18f64d4b27335212b3c2,29,43),(0x97d445926d937c2825a,29,48),(0x1176036b15a3f2ffd2e0,30,36),(0x740e5947306f1364462,30,45),(0x7d2e0c98be9dcaa9390,30,49),(0xe2481d55d027a92ed44,31,34),(0xa97d6990bfd0c77794c,32,36),(0x21b0e2480dac6f789a8,32,45),(0xbfb3116d48548e8cbb4,32,49),(0xfffc74d5f24e9ae6488,33,34),(0x30d29ab2ebb9e309b12,33,45),(0x4ce7e7b5c2f81044dac,33,49),(0x9c8f2a094aad91f71e6,33,50),(0x315a711b7ceba542d6c,34,38),(0x4b13fef4be35a1672e,34,41),(0x10e6c7169755ccb7a28,34,42),(0x245079d8c56ff5b6f818,35,44),(0x16c0b897e4b8fe44de,36,38),(0x61c4b56ec78a7b1afa,36,40),(0x1dc5efe9e5fb33a2db,37,42),(0xe5b8d9bfe7e9e36f66,38,49),(0x912a77661b4270e080,38,50),(0x64fe7022d81100255f,39,44),(0x25f6d418cbf413b6bc,39,45),(0x141e7122b020935c498,39,50),(0x1bc42f4f22fb593a4e6,39,51),(0x1efca3c4e23d0e509,40,42),(0xabd0b53b45df91d943,40,48),(0x23828f3396e67f76d99,41,50),(0x3446917fbd3ab7604,42,42),(0x2d3ea71cb4e425b28c0,42,51),(0x22d6e973633d1b947016,43,44),(0x8cfe9db5e847b59908d,44,50),(0xe138d36a0a76cc468b1,45,45),(0x117cd4853a37728db889,49,51)]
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
theorem conclusion : AffineWireTree.Solves t2440 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2440

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve2440 : AffineWireTree.Solves t2440 goal := N2440.conclusion
theorem solve2439 : AffineWireTree.Solves t2439 goal := N2439.conclusion
theorem solve2438 : AffineWireTree.Solves t2438 goal := AffineWireTree.combine t2438 l2438 goal solve2439 solve2440
theorem solve2437 : AffineWireTree.Solves t2437 goal := N2437.conclusion
theorem solve2436 : AffineWireTree.Solves t2436 goal := N2436.conclusion
theorem solve2435 : AffineWireTree.Solves t2435 goal := AffineWireTree.combine t2435 l2435 goal solve2436 solve2437
theorem solve2434 : AffineWireTree.Solves t2434 goal := N2434.conclusion
theorem solve2433 : AffineWireTree.Solves t2433 goal := AffineWireTree.combine t2433 l2433 goal solve2434 solve2435
theorem solve2432 : AffineWireTree.Solves t2432 goal := N2432.conclusion
theorem solve2431 : AffineWireTree.Solves t2431 goal := AffineWireTree.combine t2431 l2431 goal solve2432 solve2433
theorem solve2430 : AffineWireTree.Solves t2430 goal := N2430.conclusion
theorem solve2429 : AffineWireTree.Solves t2429 goal := N2429.conclusion
theorem solve2428 : AffineWireTree.Solves t2428 goal := AffineWireTree.combine t2428 l2428 goal solve2429 solve2430
theorem solve2427 : AffineWireTree.Solves t2427 goal := N2427.conclusion
theorem solve2426 : AffineWireTree.Solves t2426 goal := N2426.conclusion
theorem solve2425 : AffineWireTree.Solves t2425 goal := AffineWireTree.combine t2425 l2425 goal solve2426 solve2427
theorem solve2424 : AffineWireTree.Solves t2424 goal := N2424.conclusion
theorem solve2423 : AffineWireTree.Solves t2423 goal := AffineWireTree.combine t2423 l2423 goal solve2424 solve2425
theorem solve2422 : AffineWireTree.Solves t2422 goal := AffineWireTree.combine t2422 l2422 goal solve2423 solve2428
theorem solve2421 : AffineWireTree.Solves t2421 goal := AffineWireTree.combine t2421 l2421 goal solve2422 solve2431
theorem solve2420 : AffineWireTree.Solves t2420 goal := N2420.conclusion
theorem solve2419 : AffineWireTree.Solves t2419 goal := N2419.conclusion
theorem solve2418 : AffineWireTree.Solves t2418 goal := AffineWireTree.combine t2418 l2418 goal solve2419 solve2420
theorem solve2417 : AffineWireTree.Solves t2417 goal := N2417.conclusion
theorem solve2416 : AffineWireTree.Solves t2416 goal := N2416.conclusion
theorem solve2415 : AffineWireTree.Solves t2415 goal := AffineWireTree.combine t2415 l2415 goal solve2416 solve2417
theorem solve2414 : AffineWireTree.Solves t2414 goal := AffineWireTree.combine t2414 l2414 goal solve2415 solve2418
theorem solve2413 : AffineWireTree.Solves t2413 goal := N2413.conclusion
theorem solve2412 : AffineWireTree.Solves t2412 goal := N2412.conclusion
theorem solve2411 : AffineWireTree.Solves t2411 goal := AffineWireTree.combine t2411 l2411 goal solve2412 solve2413
theorem solve2410 : AffineWireTree.Solves t2410 goal := N2410.conclusion
theorem solve2409 : AffineWireTree.Solves t2409 goal := AffineWireTree.combine t2409 l2409 goal solve2410 solve2411
theorem solve2408 : AffineWireTree.Solves t2408 goal := N2408.conclusion
theorem solve2407 : AffineWireTree.Solves t2407 goal := N2407.conclusion
theorem solve2406 : AffineWireTree.Solves t2406 goal := AffineWireTree.combine t2406 l2406 goal solve2407 solve2408
theorem solve2405 : AffineWireTree.Solves t2405 goal := N2405.conclusion
theorem solve2404 : AffineWireTree.Solves t2404 goal := N2404.conclusion
theorem solve2403 : AffineWireTree.Solves t2403 goal := AffineWireTree.combine t2403 l2403 goal solve2404 solve2405
theorem solve2402 : AffineWireTree.Solves t2402 goal := AffineWireTree.combine t2402 l2402 goal solve2403 solve2406
theorem solve2401 : AffineWireTree.Solves t2401 goal := N2401.conclusion
theorem solve2400 : AffineWireTree.Solves t2400 goal := AffineWireTree.combine t2400 l2400 goal solve2401 solve2402
theorem solve2399 : AffineWireTree.Solves t2399 goal := N2399.conclusion
theorem solve2398 : AffineWireTree.Solves t2398 goal := AffineWireTree.combine t2398 l2398 goal solve2399 solve2400
theorem solve2397 : AffineWireTree.Solves t2397 goal := AffineWireTree.combine t2397 l2397 goal solve2398 solve2409
theorem solve2396 : AffineWireTree.Solves t2396 goal := AffineWireTree.combine t2396 l2396 goal solve2397 solve2414
theorem solve2395 : AffineWireTree.Solves t2395 goal := AffineWireTree.combine t2395 l2395 goal solve2396 solve2421
theorem solve2394 : AffineWireTree.Solves t2394 goal := AffineWireTree.combine t2394 l2394 goal solve2395 solve2438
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
    have v2394 : Valid t2394 x := by
      refine push_valid 38 t2174 ⟨negLinear l2174, true⟩ x v2174 ?_
      change 0 < evalLinear (negLinear l2174) x
      rw [evalLinear_neg, e2174]
      exact neg_pos.mpr (hneg 4788 (by decide))
    exact solve2394 x (fun j => hw.nonneg _) (weights_mass w hw) v2394
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := W113Vega13.PhysicalCase.solution
