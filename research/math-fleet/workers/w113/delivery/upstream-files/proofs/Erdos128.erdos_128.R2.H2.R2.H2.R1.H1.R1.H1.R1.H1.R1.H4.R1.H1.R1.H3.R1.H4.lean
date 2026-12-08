import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
def t1747 := AffineClosure.positive t1746 l1746
def l1747 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t1977 := AffineClosure.negative t1747 l1747
def l1977 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2081 := AffineClosure.negative t1977 l1977
def l2081 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2082 := AffineClosure.positive t2081 l2081
def l2082 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t2083 := AffineClosure.positive t2082 l2082
def l2083 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,1,-1,1]
def t2084 := AffineClosure.positive t2083 l2083
def t2085 := AffineClosure.negative t2083 l2083
def l2085 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2086 := AffineClosure.positive t2085 l2085
def t2087 := AffineClosure.negative t2085 l2085
def t2088 := AffineClosure.negative t2082 l2082
def l2088 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2089 := AffineClosure.positive t2088 l2088
def l2089 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t2090 := AffineClosure.positive t2089 l2089
def t2091 := AffineClosure.negative t2089 l2089
def t2092 := AffineClosure.negative t2088 l2088
def l2092 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t2093 := AffineClosure.positive t2092 l2092
def t2094 := AffineClosure.negative t2092 l2092
def l2094 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2095 := AffineClosure.positive t2094 l2094
def t2096 := AffineClosure.negative t2094 l2094
def t2097 := AffineClosure.negative t2081 l2081
def l2097 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2098 := AffineClosure.positive t2097 l2097
def l2098 : Linear 13 := ![-1,-1,1,1,1,1,1,1,-1,1,-1,-1,1]
def t2099 := AffineClosure.positive t2098 l2098
def l2099 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2100 := AffineClosure.positive t2099 l2099
def t2101 := AffineClosure.negative t2099 l2099
def l2101 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2102 := AffineClosure.positive t2101 l2101
def l2102 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,1,-1,1]
def t2103 := AffineClosure.positive t2102 l2102
def t2104 := AffineClosure.negative t2102 l2102
def l2104 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,1,-1,1]
def t2105 := AffineClosure.positive t2104 l2104
def t2106 := AffineClosure.negative t2104 l2104
def l2106 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2107 := AffineClosure.positive t2106 l2106
def l2107 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2108 := AffineClosure.positive t2107 l2107
def t2109 := AffineClosure.negative t2107 l2107
def t2110 := AffineClosure.negative t2106 l2106
def t2111 := AffineClosure.negative t2101 l2101
def t2112 := AffineClosure.negative t2098 l2098
def l2112 : Linear 13 := ![-1,-1,1,1,1,-1,1,1,1,-1,1,1,-1]
def t2113 := AffineClosure.positive t2112 l2112
def l2113 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2114 := AffineClosure.positive t2113 l2113
def t2115 := AffineClosure.negative t2113 l2113
def l2115 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,1,-1,-1]
def t2116 := AffineClosure.positive t2115 l2115
def t2117 := AffineClosure.negative t2115 l2115
def t2118 := AffineClosure.negative t2112 l2112
def l2118 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,-1,1,1]
def t2119 := AffineClosure.positive t2118 l2118
def l2119 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2120 := AffineClosure.positive t2119 l2119
def l2120 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2121 := AffineClosure.positive t2120 l2120
def l2121 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,1,-1,1]
def t2122 := AffineClosure.positive t2121 l2121
def t2123 := AffineClosure.negative t2121 l2121
def t2124 := AffineClosure.negative t2120 l2120
def l2124 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,1,-1,1]
def t2125 := AffineClosure.positive t2124 l2124
def t2126 := AffineClosure.negative t2124 l2124
def t2127 := AffineClosure.negative t2119 l2119
def t2128 := AffineClosure.negative t2118 l2118
def l2128 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2129 := AffineClosure.positive t2128 l2128
def t2130 := AffineClosure.negative t2128 l2128
def l2130 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2131 := AffineClosure.positive t2130 l2130
def l2131 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2132 := AffineClosure.positive t2131 l2131
def t2133 := AffineClosure.negative t2131 l2131
def t2134 := AffineClosure.negative t2130 l2130
def l2134 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2135 := AffineClosure.positive t2134 l2134
def l2135 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t2136 := AffineClosure.positive t2135 l2135
def l2136 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2137 := AffineClosure.positive t2136 l2136
def l2137 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t2138 := AffineClosure.positive t2137 l2137
def t2139 := AffineClosure.negative t2137 l2137
def t2140 := AffineClosure.negative t2136 l2136
def t2141 := AffineClosure.negative t2135 l2135
def t2142 := AffineClosure.negative t2134 l2134
def t2143 := AffineClosure.negative t2097 l2097
def l2143 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2144 := AffineClosure.positive t2143 l2143
def l2144 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t2145 := AffineClosure.positive t2144 l2144
def t2146 := AffineClosure.negative t2144 l2144
def l2146 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,1,-1,1]
def t2147 := AffineClosure.positive t2146 l2146
def l2147 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t2148 := AffineClosure.positive t2147 l2147
def l2148 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,-1]
def t2149 := AffineClosure.positive t2148 l2148
def l2149 : Linear 13 := ![-1,-1,1,1,1,1,1,1,-1,1,-1,-1,1]
def t2150 := AffineClosure.positive t2149 l2149
def t2151 := AffineClosure.negative t2149 l2149
def t2152 := AffineClosure.negative t2148 l2148
def l2152 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2153 := AffineClosure.positive t2152 l2152
def t2154 := AffineClosure.negative t2152 l2152
def t2155 := AffineClosure.negative t2147 l2147
def l2155 : Linear 13 := ![-1,-1,1,1,1,1,1,1,-1,1,-1,-1,1]
def t2156 := AffineClosure.positive t2155 l2155
def l2156 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,-1,1,-1]
def t2157 := AffineClosure.positive t2156 l2156
def t2158 := AffineClosure.negative t2156 l2156
def l2158 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2159 := AffineClosure.positive t2158 l2158
def t2160 := AffineClosure.negative t2158 l2158
def t2161 := AffineClosure.negative t2155 l2155
def t2162 := AffineClosure.negative t2146 l2146
def l2162 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2163 := AffineClosure.positive t2162 l2162
def l2163 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2164 := AffineClosure.positive t2163 l2163
def t2165 := AffineClosure.negative t2163 l2163
def t2166 := AffineClosure.negative t2162 l2162
def t2167 := AffineClosure.negative t2143 l2143
def l2167 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2168 := AffineClosure.positive t2167 l2167
def l2168 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2169 := AffineClosure.positive t2168 l2168
def t2170 := AffineClosure.negative t2168 l2168
def t2171 := AffineClosure.negative t2167 l2167
end W113Vega13.C00

namespace W113Vega13.C00.N2084
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2084
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2084.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2a657,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201300209020706]⟩,⟨2,0x37d31,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201330131013006]⟩,⟨2,0x20d72,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x1cbeb,0x1001011020011,[.raw 2 0x1f75ff5 10 0x1310201330130012b06]⟩,⟨2,0x23d48,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e0201300207020206]⟩,⟨2,12196,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e0207040130020204]⟩,⟨2,5441,0x111201000011,[.raw 2 0x357dff5 10 0x130020904012c020704]⟩,⟨2,0x1fce2,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,50762,0x110201000111,[.raw 2 0x35fdfd5 10 0x130020204012e020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2084.length) := [(13292,0,0),(27067,0,1),(25880,0,2),(26624,0,3),(25936,0,4),(26253,0,5),(26963,0,6),(27265,0,7),(26221,0,8),(25065,0,9),(28160,0,10),(26819,0,11),(27275,0,12),(0xdea57,0,46),(13296,1,1),(26877,1,2),(26869,1,3),(25769,1,4),(26527,1,5),(27238,1,6),(27628,1,7),(26585,1,8),(25990,1,9),(26783,1,10),(26228,1,11),(25820,1,12),(13860,2,2),(26409,2,3),(25860,2,4),(26596,2,5),(25591,2,6),(26313,2,7),(26652,2,8),(27223,2,9),(25806,2,10),(25197,2,11),(27649,2,12),(0x403a76,2,35),(13244,3,3),(25600,3,4),(26715,3,5),(26585,3,6),(26923,3,7),(26716,3,8),(25895,3,9),(27334,3,10),(25693,3,11),(27176,3,12),(0xa99c8,3,14),(0x2dfc3,3,29),(0x49de8,3,33),(0x3c1c40,3,44),(0x18f902,3,47),(0x29a288,3,49),(0x18bff,3,50),(0xf9b70,3,51),(13249,4,4),(27491,4,5),(26407,4,6),(26837,4,7),(27447,4,8),(26889,4,9),(26364,4,10),(25645,4,11),(26651,4,12),(13057,5,5),(25935,5,6),(24987,5,7),(26104,5,8),(26406,5,9),(26191,5,10),(27817,5,11),(26490,5,12),(13488,6,6),(26793,6,7),(25943,6,8),(25398,6,9),(27679,6,10),(26998,6,11),(27168,6,12),(13516,7,7),(25007,7,8),(28482,7,9),(26169,7,10),(26318,7,11),(26968,7,12),(0x2279f,7,21),(0xb2e5b,7,22),(0x4dc01,7,47),(0x37cbb,7,49),(0xa715f,7,50),(13051,8,8),(26426,8,9),(26191,8,10),(27813,8,11),(26516,8,12),(13579,9,9),(26141,9,10),(25478,9,11),(28736,9,12),(13600,10,10),(27185,10,11),(24833,10,12),(0x2e6feb,10,35),(12699,11,11),(26422,11,12),(11920,12,12),(0x5d1d3,13,50),(0x1c80b,14,43),(0x2ec99,14,46),(92391,14,51),(81368,15,22),(0x32a28,16,50),(0xace01,20,35),(0x6e082,21,35),(59935,21,46),(48138,22,32),(0x50857,22,35),(5130,22,40),(62082,22,43),(28538,22,44),(0x8b7fa,22,48),(13482,24,39),(0xb287a,24,48),(0x4429b,25,48),(0x2fb28,26,48),(0x50dce,27,35),(0xd7b94,29,48),(17466,30,31),(29833,30,47),(0x1a0ca,31,31),(0x47fcd,31,35),(90302,31,44),(0x83a3e,31,48),(0x5b49a,32,46),(0xcb3d8,32,48),(0x87d1a,33,35),(0x6cea8,34,50),(0x6a576,35,44),(0x63701,35,47),(0x211ac7,35,49),(0x2100e5,35,50),(62613,38,43),(379,39,43),(12921,39,44),(649,39,45),(7193,39,49),(34220,39,51),(52413,40,43),(13546,40,44),(12480,40,45),(1158,40,46),(2596,40,50),(73023,40,51),(0x46c52,43,50),(0x85e56,44,44),(0x1c9298,46,49),(0xb2365,46,50),(0x1eabe8,46,51),(0x3017d,47,51),(0x42bdc,48,49),(0x122433,48,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(29483,![1,-1,0,0,0,-2,-3,-1,-2,-1,0,4,4]),(32,![36,-24,-3,3,-7,24,16,11,24,-6,-11,-29,-40]),(71887,![0,1,-4,-1,1,0,1,3,0,3,1,0,-1]),(11,![25,-11,-24,15,16,0,-8,-23,0,-27,40,4,9]),(15,![24,7,5,21,22,-22,8,-33,-22,26,-21,33,-40]),(634,![20,21,24,27,-24,-23,18,40,-23,-18,22,3,-5]),(866,![0,8,-3,5,18,-18,-19,-8,-18,-24,16,12,40]),(33199,![1,0,-4,-1,1,-1,2,4,-1,2,1,0,0]),(2798,![13,4,-40,-10,13,-14,21,37,-14,20,11,-1,4]),(378,![0,3,-34,-22,5,13,-9,-40,13,19,-7,-22,17]),(2112,![22,6,-30,2,-5,7,24,-27,7,-40,22,26,-29])]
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
theorem conclusion : AffineWireTree.Solves t2084 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2084

namespace W113Vega13.C00.N2086
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2086
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2086.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,93428,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201300209020706]⟩,⟨2,0x1be1e,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020134020a020706]⟩,⟨2,0x3f677,0x111001020011,[.raw 2 0x357dff5 10 0x134020a04012c020704]⟩,⟨2,876,0x1011011020011,[.raw 2 0x1d75ff5 8 0x131020a04012b02]⟩,⟨2,0x212da,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13102012b020a04]⟩,⟨2,0x3da6d,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,45106,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e0201300207020206]⟩,⟨2,98259,0x110211000111,[.raw 2 0x35f5fd5 10 0x1300207020206012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2086.length) := [(41864,0,0),(82075,0,1),(82472,0,2),(0x2936d7,0,3),(84334,0,4),(83348,0,5),(82691,0,6),(82941,0,7),(83395,0,8),(82367,0,9),(83025,0,10),(82889,0,11),(83166,0,12),(0x330de,0,46),(0xdd29b,0,51),(41265,1,1),(83047,1,2),(83224,1,3),(83651,1,4),(83286,1,5),(83212,1,6),(83172,1,7),(83309,1,8),(83350,1,9),(82298,1,10),(82950,1,11),(83195,1,12),(41671,2,2),(83003,2,3),(83019,2,4),(83069,2,5),(82822,2,6),(83111,2,7),(83049,2,8),(83117,2,9),(82583,2,10),(83210,2,11),(83290,2,12),(40830,3,3),(82484,3,4),(83321,3,5),(82517,3,6),(82777,3,7),(83314,3,8),(83031,3,9),(82398,3,10),(82917,3,11),(83120,3,12),(0x81a33,3,14),(0x461b73,3,44),(0x1ad5ff,3,49),(41117,4,4),(82992,4,5),(82601,4,6),(82830,4,7),(82976,4,8),(82504,4,9),(83859,4,10),(83116,4,11),(82829,4,12),(0x19f05,4,40),(41570,5,5),(83328,5,6),(83067,5,7),(83120,5,8),(83004,5,9),(83612,5,10),(82548,5,11),(82567,5,12),(41753,6,6),(83058,6,7),(83341,6,8),(83634,6,9),(82798,6,10),(82597,6,11),(82655,6,12),(41515,7,7),(83077,7,8),(83146,7,9),(82914,7,10),(82974,7,11),(82984,7,12),(0x11011a,7,14),(16612,7,22),(0x2aba1,7,27),(0x5c7a0,7,31),(18563,7,38),(0x2869c,7,40),(0xa4164,7,52),(41557,8,8),(82963,8,9),(83645,8,10),(82562,8,11),(82550,8,12),(41898,9,9),(82936,9,10),(82926,9,11),(82841,9,12),(41149,10,10),(82494,10,11),(83043,10,12),(0x8f7e3,10,22),(58607,10,40),(0xfac71,10,46),(0x3ad645,10,48),(0xe59ae,10,50),(0x5d7b3a,10,52),(41985,11,11),(83831,11,12),(0x2e143d,11,35),(41807,12,12),(0x33f6a,13,22),(25673,13,50),(61045,14,20),(73261,14,30),(0x73171,14,35),(0x16ee42,14,44),(0x1e9a0,15,22),(0x3ca50,15,50),(0x1d2ef,16,35),(0x7d909,17,35),(0x60f75,19,35),(324,20,40),(4913,21,22),(16891,21,52),(0xb2606,22,24),(0x5cbdc,22,25),(14399,22,32),(0x738a1,22,35),(14223,22,38),(0xa2677,22,48),(0x3e669,24,24),(17812,24,38),(2475,24,40),(0x11c051,24,51),(69574,25,51),(0xa8f31,26,51),(34766,27,35),(0x3df09,28,35),(0x948b9,29,51),(73261,30,35),(25,30,40),(0x1ec82,31,31),(0x1007ea,31,35),(0x7219c,31,51),(0x2c766,32,34),(0x96867,32,44),(0xb9246,32,46),(0x106669,32,48),(98615,32,51),(0xac4e5,33,35),(0x2a1ba,33,51),(0xb05f3,34,50),(0xb8cde,35,52),(25414,39,49),(56905,39,52),(27633,40,43),(35680,40,44),(12027,40,45),(0xaf84f,43,44),(0x342ad,44,44),(0x42df2,44,46),(0xe0c89,46,49),(0x4d950,46,50),(0xf55f8,46,52),(0x171406,48,52),(0x2e522e,49,52),(0x85d24,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(67806,![2,-1,1,0,1,-2,-3,-1,-2,-3,-1,4,4]),(76,![15,-6,9,1,10,-20,-34,-5,-20,-26,-8,40,35]),(118,![40,-13,-13,0,24,15,-13,-4,15,-28,20,-22,-11]),(940,![8,8,-3,-40,-22,8,-14,-7,8,0,-13,-2,0]),(4901,![26,34,10,9,-38,-14,5,1,-14,-6,40,8,-12])]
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
theorem conclusion : AffineWireTree.Solves t2086 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2086

namespace W113Vega13.C00.N2087
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2087
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2087.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xe2d107f1f0481fe,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201300209020706]⟩,⟨2,0x2fe4d33bac47a84,0x1000210111100,[.raw 2 0x1ff755f 12 0x1340131012b060130020904]⟩,⟨2,0x2c6de0da5f4c27dc,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013401310130022302090a]⟩,⟨2,0x1e07f19cc16ec3ee,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e0201300207020206]⟩,⟨2,0x47b812956de93bac,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x7c80978163f630a,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13102012b020a04]⟩,⟨2,0xfdc292d9e50ff74,0x1011011020011,[.raw 2 0x1d75ff5 8 0x131020a04012b02]⟩,⟨2,0x2d9eaf2a6194f000,0x101201010011,[.raw 2 0x377ddf5 27 0x233305320a2b01260e1d021b0a1a02190218020d0a092d17013402]⟩,⟨2,0x22faf5d32a452e30,0x100100121100,[.raw 2 0x37df75f 8 0x12b020131020a04]⟩,⟨2,0x143ec855f9338abe,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x172715b54163a8e,0x111201000011,[.raw 2 0x357dff5 12 0x13002090401340131012b06]⟩,⟨2,0x38c0f7d56146ca8,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13401310130022302090a012b02]⟩,⟨2,0x855c6d1dca660a8,0x110201000111,[.raw 2 0x35fdfd5 10 0x130020204012e020704]⟩,⟨2,0x5f0b42cc0bafce2,0x1011211000011,[.raw 2 0x1d75ff5 12 0x13401310130020908012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2087.length) := [(0x855c6d1dca660a8,2,39),(0x12b1b355d9589d770,2,51),(0x13b04486cfac534c,3,14),(0x13f1bb1394a02d114,3,15),(0xe99833093dd0e930,3,33),(0x31750b3e7e8bc55e,3,44),(0x3566b8a277d4530a,4,40),(0x7cf6bb84e5753d54,9,49),(0x1e7ce551297c8530,13,22),(0x5978cdc98a2328c,13,24),(0x58df8213bde9abc,13,26),(0xf2095de1dd4b294,13,29),(0x30f9692922f5f260,13,50),(0x3580b6c64f8f3e8c,14,22),(0x516e750bb3a6fc7c,14,24),(0x1c2a9c09c44e919c,14,31),(0x14b44f50b5747908,14,32),(0xee735df8e985aae6,14,43),(0x65e36c9b8d9d8da0,17,35),(0x4638a645522cc3bc,19,50),(0x8bff628d8368cf0,21,35),(0x607bbe5a487449a,21,50),(0x51b3c8f609c683c4,22,25),(0x70fcdd827955fa4,22,31),(0x168f4af518b71814,22,32),(0x10108902ec412de4,22,33),(0x86d0562f7f3fe60,22,44),(0x55d6e431ec62b77a,22,52),(0x978844df80dd3820,23,35),(0xd2e39e11fa371fc,24,24),(0x78f88284e3a2328,24,38),(0x2bb912b4c4fdfea,24,39),(0x2bb912b4c4fdfea,24,40),(0x79ffa9c76494e8f6,24,46),(0x4bf79a6b18f6e8d2,24,51),(0xc85460be6afaedc,24,52),(0x2fc3f116d9623b9c,25,35),(0x1bebdccbb57f18f8,25,50),(0x5093813dc88427c,26,35),(0x3821e97218fb352e,26,46),(0x49d5683e88dccbae,26,50),(0x31c57f6c2562ca66,26,51),(0xc059f8f300c8ba0c,27,35),(0x4fcbfb10b7f20d9e,27,51),(0x3ac648a759b88a40,29,29),(0xab600aadad3bf878,29,35),(0x42584d9bd8a06b38,29,49),(0x38b22476a55259e2,29,50),(0x1de880f982de1590,31,31),(0x14cc683e3391fd6,31,51),(0x125c77cb6df1d5aa,31,52),(0x15daad2c293b7994,32,32),(0x459593ce23055ac2,32,46),(0xe46a86757069d492,32,48),(0x332740a913d13560,32,50),(0x995f7ddc6f9144f8,32,52),(0x1563d4f34ee61b528,33,35),(0x1121f8433fa0a30e,33,46),(0xf4f15c040a2c8278,33,51),(0x207b18ce036ab6e,35,38),(0xf273a1659afb8d0,35,39),(0x124ffa243537a7bb,39,49),(0x7ee1496cf287fba,40,43),(0xe6bf5682a17f636,40,49),(0x10c4df4d3ad325525,43,43),(0xe06e4de12576fa54,43,44),(0xe242d5bf599e28c,44,50),(0x646587cb1a6a41e,46,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2bfde9cef02ac5d8,![1,1,-1,-1,-1,2,1,0,2,2,0,-3,-4]),(0x11a3689f63127a80,![0,0,0,3,0,0,1,1,0,-2,4,-3,1])]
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
theorem conclusion : AffineWireTree.Solves t2087 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2087

namespace W113Vega13.C00.N2090
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2090
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2090.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,50478,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201300209020706]⟩,⟨2,46185,0x1000210111100,[.raw 2 0x1ff755f 10 0x12c0207040130020904]⟩,⟨2,0x35636,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,20456,0x1000210110100,[.raw 2 0x1ff75df 14 0x1320131012c0601300209020306]⟩,⟨2,46558,0x111001020011,[.raw 2 0x357dff5 8 0x13402012c020704]⟩,⟨2,70467,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x131020132020304]⟩,⟨2,7702,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13102012b020a04]⟩,⟨2,11980,0x1001011021011,[.raw 2 0x1f75f75 12 0x13102030401340132012c06]⟩,⟨2,97222,0x1001200111000,[.raw 2 0x1f7f57f 28 0x12e025f325a310530052f032a0a242221241f021b0215020e01be17]⟩,⟨2,0x29753,0x1001010111102,[.raw 2 0x1f7755f 6 0x13302013002]⟩,⟨2,71229,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,11149,0x110101000012,[.raw 2 0x35ddff7 6 0x13002013302]⟩,⟨2,0x189f3,0x110211000111,[.raw 2 0x35f5fd5 28 0x5f325a310530052f032a0a242221241f021b0215020e01be17012e02]⟩,⟨2,77233,0x100100121100,[.raw 2 0x37df75f 8 0x12b020131020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2090.length) := [(10216,0,0),(19628,0,1),(17804,0,2),(18892,0,3),(19054,0,4),(18457,0,5),(19426,0,6),(18803,0,7),(18358,0,8),(18286,0,9),(19743,0,10),(19042,0,11),(18501,0,12),(10206,1,1),(18778,1,2),(18896,1,3),(18205,1,4),(18132,1,5),(20259,1,6),(18857,1,7),(18068,1,8),(18830,1,9),(19135,1,10),(19239,1,11),(18301,1,12),(14654,1,40),(9928,2,2),(18860,2,3),(18597,2,4),(18863,2,5),(18831,2,6),(18897,2,7),(18873,2,8),(19410,2,9),(18267,2,10),(19061,2,11),(19203,2,12),(9429,3,3),(18876,3,4),(18864,3,5),(18866,3,6),(18905,3,7),(18906,3,8),(18862,3,9),(18898,3,10),(18896,3,11),(18885,3,12),(0xf2fb6,3,13),(0x90ffd,3,15),(0x18cea,3,21),(10728,3,24),(0x35139,3,29),(45885,3,38),(0x560f43,3,44),(0x14293a,3,45),(0x36c95,3,46),(0xa143c,3,50),(0x3bd6de,3,51),(9748,4,4),(19106,4,5),(18127,4,6),(18838,4,7),(19066,4,8),(18620,4,9),(19128,4,10),(18833,4,11),(19246,4,12),(10172,4,40),(9803,5,5),(18250,5,6),(19023,5,7),(19660,5,8),(19009,5,9),(18603,5,10),(18243,5,11),(18749,5,12),(10086,6,6),(18910,6,7),(18301,6,8),(18936,6,9),(19024,6,10),(19095,6,11),(18310,6,12),(28382,6,24),(0x10e1d1,6,50),(9477,7,7),(19065,7,8),(18999,7,9),(18794,7,10),(18696,7,11),(18716,7,12),(0x81438,7,22),(21123,7,40),(0x219b1,7,52),(9858,8,8),(19054,8,9),(18629,8,10),(18285,8,11),(18803,8,12),(9615,9,9),(18437,9,10),(18732,9,11),(18841,9,12),(9702,10,10),(19092,10,11),(18830,10,12),(13238,10,40),(0xaeed5,10,49),(9790,11,11),(19302,11,12),(0x1ba42,11,22),(9767,12,12),(57063,13,52),(32082,14,22),(0x3237f,14,34),(0x75641,14,35),(15320,14,43),(0xed9e1,14,44),(36128,14,50),(0x2bbee,14,52),(0x4c31d,15,35),(18137,16,22),(0x1b51e,17,35),(0x2273c,19,35),(0x3a085,20,35),(0x2dc7b,21,35),(8522,22,39),(0x62ae6,22,46),(76629,22,47),(0x3f752,22,50),(1998,24,39),(0x45fda,24,46),(0x7e0ed,24,47),(0x6f138,24,48),(0xd2b99,26,35),(0x21460,28,50),(0x39347,31,31),(0x6e6a0,31,48),(65475,31,50),(0x11e84a,32,46),(41622,32,47),(0x179cff,33,35),(82678,35,38),(49651,35,42),(0x167dc3,35,49),(0xe787e,35,51),(11968,38,43),(9831,39,49),(25967,39,52),(11675,40,45),(27447,40,49),(20707,40,52),(0x102afd,43,48),(0xa9b2f,44,44),(0x60959,44,47),(0x25306,45,51),(0x1531c2,46,49),(0x1e70a9,46,52),(0xe49ed,48,49),(0x41867,48,50),(0x38731d,48,52),(0x641f1,49,49),(0xe5a34,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(13990,![1,1,-2,0,-1,3,2,1,3,1,-1,-4,-4]),(511,![7,9,-17,0,-14,27,15,13,27,9,-6,-40,-40]),(690,![36,-19,-40,0,30,7,-21,-5,7,-25,26,-3,1]),(0x195a0,![1,0,-2,0,0,-1,-1,4,-1,4,0,0,1]),(3896,![31,40,-13,0,-13,-24,34,-3,-24,-8,16,13,-13])]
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
theorem conclusion : AffineWireTree.Solves t2090 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2090

namespace W113Vega13.C00.N2091
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2091
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2091.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x23688028a1c0fb4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x15d30f801aab8c76,0x1001010111102,[.raw 2 0x1f7755f 6 0x13302013002]⟩,⟨2,0x17bcdf6c17b21056,0x100100211100,[.raw 2 0x37dfd5f 16 0x12b020134013101300223020a02090c]⟩,⟨2,0x29993ca2c77fc7e,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013402]⟩,⟨2,0x38cabadac7e8d2c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,0x16b121336a24ee2,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13102012b020a04]⟩,⟨2,0x2ff23b20919fa88,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e0207040130020204]⟩,⟨2,0x1a878bc6e2cad92,0x110201000111,[.raw 2 0x35fdfd5 10 0x130020204012e020704]⟩,⟨2,0x2473a738fa7cfa2,0x1011011020011,[.raw 2 0x1d75ff5 8 0x131020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2091.length) := [(0x3a41aa0bbcf3f92e,2,52),(0x864410aa86867a84,3,15),(0x328e16af3b6b87dc,3,25),(0x6afeef337a504950,3,26),(0x3ce2095e73a4e698,3,32),(0x366746ab17037518,3,33),(0x503adb301a7a3a4,3,43),(0x93a08a78ce326f8,3,44),(0x763ae0dca728e2c,3,50),(0x25c2d20f4ed9dce,4,40),(0x28c83fc22870d8bd6,4,46),(0x5681f834bc1e2424,9,24),(0x3acb53384e13198,9,50),(0xa6e74b2b88da95c,10,13),(0x49139616f0170d0,10,22),(0xd4e09e0ac99372a4,10,48),(0x15a5c83cd1544a20,11,32),(0x42c486d01aa0d48,13,29),(0x18a53c2277d1248,13,33),(0x84a5bae26df63da,13,51),(0x82d098cfd295cc,14,14),(0x5935fe4d3aae03c,14,15),(0x350f178dc595b24,14,16),(0x65ef9f01482ab64,14,22),(0x3a86727f27173c,14,31),(0x82292dd19a1387c,14,32),(0x54fbd073232a604a,14,43),(0xf0623cfe5ea572,14,44),(0x152dd1e8b8a93ce6,14,52),(0x702a51b03eeaba2,18,49),(0xe31710e89fef52c,21,22),(0x2db5392d79eae9ea,21,49),(0x1b8925acdaa859c,22,22),(0x3946c16e518199c0,22,35),(0x4855dd0be485fc,22,38),(0x43bd2db60656a,22,40),(0x99d17aa74231f72,22,45),(0x1576afcde1667070,22,49),(0x99d17aa74231f72,22,50),(0x2b20de0b4cd17848,22,52),(0xcdb5493c974037b0,24,35),(0x1211bd08679be56,24,39),(0x1211bd08679be56,24,40),(0x648572fdfcbb3b2,24,46),(0x4e4b8a81762277f4,24,48),(0x58c32f25ed1dcfa,24,50),(0x611e04259042fa8e,24,52),(0x340f8bcdc6d1ebc,25,49),(0x253e398ae7ab72b4,26,35),(0x5e35c3523a9bd8,26,40),(0x6adf9b44e565bca,28,49),(0x51301a001d2b350,29,29),(0x120a436dd6355658,29,35),(0xbc243d80f9d6b8,29,46),(0x2dc4f060d3c7ab2,31,49),(0x8ab9d7c9fa3f6b4c,32,35),(0x15431e0f63f84ec,32,47),(0x1b100a5dbd90f3b2,32,48),(0x2e48ae44d76a43ca,32,52),(0x1fb1a958e6ed6764,33,35),(0x1a73b3cf852f64e4,33,52),(0x1a6c062b1c4fda2,35,38),(0x1d65a99c27098cc,35,45),(0x2de92720e0df3d12,35,49),(0x1d65a99c27098cc,35,51),(0x2fbad589079a583,39,49),(0x3816d17a416235,40,43),(0x557b5cc7b0916090,43,43),(0x38f4b549076346d2,43,46),(0x60217ff0074f08,45,49),(0x207ed8cfbd256110,48,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7d339ac0315dab0,![1,1,1,1,1,-2,-2,1,-1,-3,-4,4,1]),(0x200fd2f49547b6c,![0,0,2,3,0,-1,4,1,-1,-4,2,-2,1]),(0x550e869d7f5a7d8,![3,3,-3,-3,2,0,1,-4,0,-3,2,1,-4])]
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
theorem conclusion : AffineWireTree.Solves t2091 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2091

namespace W113Vega13.C00.N2093
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2093
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2093.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x5411484441af4,0x100100211100,[.raw 2 0x37dfd5f 26 0x12b0202c533042911280427282101aa1901aa1601aa1506d211]⟩,⟨2,0xda434b404f3e744,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201300209020706]⟩,⟨2,0x1e166886014a6572,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020134020004]⟩,⟨2,0x9063f66d36e6cec,0x110101001120,[.raw 2 0x35ddf5f 29 0xa340f33052f052e0a2c02210220021f0216020e1e0319170131022204]⟩,⟨2,0xa8a8521b14bf978,0x110201000110,[.raw 2 0x35fdfd7 14 0x1340130012c06012e0207020006]⟩,⟨2,0xc0bef739d78c2b6,0x112011000111,[.raw 2 0x35f5fd5 8 0x134020004012e02]⟩,⟨2,0x3ddd8b92895f7a4,0x1001210110100,[.raw 2 0x1f775df 19 0x532052c021d02190418020e0a0d0130020304]⟩,⟨2,0x107479f8233430e,0x1001210110001,[.raw 2 0x1f775fd 33 0x1320131012e0200080a340f33052f052e0a2c02210220021f0216020e1e031917]⟩,⟨2,0x58b92e18cff15fe,0x1001210111001,[.raw 2 0x1f7757d 14 0x12e020702000601340130012c06]⟩,⟨2,0x41dd8f11942568,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020134020004]⟩,⟨2,0x1294dffdc7e1829a,0x110201000010,[.raw 2 0x35fdff7 17 0x13302012a01280a210a1a181846003c0d]⟩,⟨2,0x7933a41dc8aad16,0x1001010110121,[.raw 2 0x1f775dd 19 0x532052c021d041a0219020e0a0d0133020304]⟩,⟨2,0x7770be78cc3afde,0x1001010111121,[.raw 2 0x1f7755d 20 0x12a012901280127012614215a1a01af0f013302]⟩,⟨2,0x99ee16b8be881ba,0x1001010111120,[.raw 2 0x1f7755f 19 0x5340533052d061a0218020f0a030f0f013002]⟩,⟨2,0x217131f80acd2dc,0x1001210110101,[.raw 2 0x1f775dd 21 0x532052c021d02190418020e14000a0f0133020304]⟩,⟨2,0x394a7165370663a,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13102012b020a04]⟩,⟨2,0x10a6c20dfb08d5e,0x1011011020011,[.raw 2 0x1d75ff5 8 0x131020a04012b02]⟩,⟨2,0x512915256fa4528,0x1011011200011,[.raw 2 0x1d75ff5 26 0x2c533042911280427282101aa1901aa1601aa1506d211012b02]⟩,⟨2,0x37576b4dd8f89ec,0x100100121100,[.raw 2 0x37df75f 8 0x12b020131020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2093.length) := [(0x168d467b9d073e44,0,40),(0xc2395ad69ec4a5a6,0,50),(0x302afebff8a88a88,3,13),(0xf3e5f0817726de0,3,15),(0x44203a2592d793c,3,26),(0xbbea242ef09959b4,3,33),(0x170fe0f56982607a,3,38),(0x1583601ece63a41c,13,13),(0x1b9e47dfca3a5ba0,13,14),(0x17681bc3cfbe37e0,13,22),(0xbb0eff8854633b88,13,35),(0x7a063025cb07d6bc,13,44),(0x5e83a264c3823b4,14,14),(0x8c58c2604e289c8,14,22),(0xce1bc2f68435d68,14,31),(0x529a16b705645fb8,14,43),(0x8b3225621d30b9e,14,50),(0xfc0b78e2b9be9c,15,22),(0x18d4b03007ea4fdc,15,44),(0xc4eafc3fca146b6,16,52),(0x49601eb154e788f8,17,35),(0x488f4064a042b98c,20,35),(0x8d03ea5fce75b08,21,22),(0xe1c7432532c30c0,22,25),(0x1ddcfac8bc02b12c,22,31),(0x6bb66643d86404c,22,32),(0x2e5a7ad76ff18f2,22,49),(0x12e22d82764d958e,22,50),(0x2bdfff627a26650,22,51),(0x2865d4f05d4ddea0,22,52),(0x1692b1f177847fe2,23,52),(0xf4f21a5632a3ef0,24,24),(0x4c6ec35b6bc3e34,24,40),(0x1d767b916ea9e890,24,50),(0x3a934cc55a86385c,24,52),(0x9472660d4e017ef8,26,35),(0x55b5db04f18ed2c6,26,46),(0x1d490ef7c53cb64,28,40),(0x365944f956c15b1e,28,49),(0x2f0baa23fc66d136,28,50),(0x1b277742c628bed8,28,51),(0x651c0c0211d8158,29,29),(0x1bbcdb4c409907a,29,40),(0x1f3f4843a99d0dda,29,46),(0x2ab42a2273e1ac82,29,49),(0x10aee955c1818dea,29,51),(0x5bce04858287f538,32,34),(0xadd06f20ea6e06,32,40),(0x2871a44f8289bfb0,32,44),(0x385b6de9e796e79a,32,46),(0x3038b1dd25db8b3a,32,48),(0x35df18d9ded96454,32,51),(0x4513f390c1933b4c,33,35),(0xb4d0101621b24,33,40),(0x10448c6bdafce802,33,43),(0x2110c8fa6c6ff642,33,51),(0x13567ea465cdd010,35,38),(0x5b233129512b82,35,41),(0x6cfef820b0d6fe7c,35,45),(0x56f83984c22451b,40,49),(0x2bfa1e75bf49df8,40,52),(0x2505f73b15c5883,42,52),(0x1596861334049f83,43,43),(0x63b69d0b52b9cb8d,44,44),(0x2a133ff2808711db,45,49),(0x2ee59d4c6b804873,46,49),(0x14c7abdf211519f8,46,52),(0x5ed74ca56039c541,47,52),(0x77ba1c6653a05377,48,52),(0x8aa5fbf55979a2f4,49,51),(0x5b95a19e0c44193d,50,52),(0xee4cb610094fdabb,51,52)]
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
theorem conclusion : AffineWireTree.Solves t2093 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2093

namespace W113Vega13.C00.N2095
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2095
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2095.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xb15f510f0e878,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x13ff00a4ade780,0x110201000111,[.raw 2 0x35fdfd5 29 0x5350533053205300a2f052c0221021d02160215020e1917012e020704]⟩,⟨2,0x14d9519341c58,0x1000210111100,[.raw 2 0x1ff755f 10 0x12c0207040130020904]⟩,⟨2,0x105ed9061dd4e2,0x100100211100,[.raw 2 0x37dfd5f 26 0x12b0202c533042911280427282101aa1901aa1601aa1506d211]⟩,⟨2,0xc560f0bcf752,0x110101001120,[.raw 2 0x35ddf5f 12 0x13302030202060131022204]⟩,⟨2,0x1d1d46a5124c8,0x111201000011,[.raw 2 0x357dff5 10 0x130020904012c020704]⟩,⟨2,0xc0added6c660,0x100100121100,[.raw 2 0x37df75f 8 0x12b020131020a04]⟩,⟨2,0x505a15b4e816,0x1001210111000,[.raw 2 0x1f7757f 29 0x12e02070405350533053205300a2f052c0221021d02160215020e1917]⟩,⟨2,0x5ce6d02b43cda,0x1001010110121,[.raw 2 0x1f775dd 19 0x532052c021d041a0219020e0a0d0133020304]⟩,⟨2,0x5b7b298a4a76,0x1000210110100,[.raw 2 0x1ff75df 14 0x1320131012c0601300209020306]⟩,⟨2,0x496abd2a1f22,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13102012b020a04]⟩,⟨2,0x2203caf2f9302,0x100101010021,[.raw 2 0x37dddfd 27 0x1310130012b060f330a230220021a06180616020e020d0a030f13]⟩,⟨2,0x3b9e8872962c4,0x1011011020011,[.raw 2 0x1d75ff5 8 0x131020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2095.length) := [(0x2979d1a4c613e4,3,13),(0x17e8ee5bc484e4,3,14),(0xb869570828420,3,15),(0x455d11acf51b34,3,26),(0x2e8faf1f770178,3,31),(0xc06781747178c,3,33),(0x32e9ca66d5c80,3,38),(0x74b027b4b70b0,9,31),(0xbeb76cc503cc,9,40),(0x47b682a3103b4,13,13),(0xd8383c766d7cc,13,14),(0x23b1546a9260f6,13,46),(0x70e09ee2e7ea,13,49),(0xe83dbf28a58da,13,52),(0x14b26bf49ca64,13,53),(0x4c82fabf41a94,14,14),(0x534b246aaaaa0,14,15),(0x5d9b20ab65cec,14,16),(0xeb936aa3ce1c0,14,24),(0x99adadb347790,14,26),(0x94fefd317cd18,14,31),(0x8914a0df977fc,14,33),(0x5d68deb610a62a,14,43),(0x34d2c36037e8,15,51),(0x793e920df033c,16,53),(0x16be9e5fb949c0,21,22),(0x1ab98bac4f1a8,21,24),(0x23da5a9c95ba38,21,49),(0x22d247c5e7f106,21,51),(0x583e491c196a8,22,25),(0x15d17023cf09c,22,31),(0x8d0e8108fb624,22,32),(0xaefeef03cf8,22,40),(0xb6914bd796850,22,50),(0xf1f4ecca30efa,22,53),(0x1fa006ac02eb2c,23,35),(0x15d8b4ff2c0748,23,51),(0x7d345f80e6014,24,24),(0x2ffebe9750264,24,38),(0x52dcc69da20e,24,39),(0x40df7287eb500,24,40),(0x12483e92387126,24,44),(0x80a09d47c1b3c,24,46),(0x3eb87d1c99f1c,24,47),(0x4ad6f3c69f570,24,50),(0x28e941ecd1fc32,24,51),(0x6661ed9b77fa,25,51),(0x2f07a6b3899d0c,26,44),(0x26ba0f45deb608,26,53),(0xce18268dba8f2,28,49),(0x86b303f94941c,29,29),(0x370a32d2d465d4,29,35),(0x104844005b9874,29,49),(0x3a5813da5b858,29,52),(0xa90ff462d4444,30,35),(0x4e8a46c75462,32,40),(0x396f5bea53d74,32,51),(0x2035d87077db36,32,52),(0x363e1aaecb5574,33,35),(0x16164eb1d5d776,33,43),(0x4647bb2e03d122,33,51),(0x11ff57eca4de9a,33,52),(0x82400c71f0d12,35,38),(0x3c2aa450127f4,35,40),(0x624997f728704,35,41),(0x510ea491f63b6,38,51),(0x36318e675f5c0,40,49),(0x7afbf474713d3,40,53),(0x27462c2a99c8c,42,51),(0x6d0e158fb42aab,43,43),(0x381b318b5e408d,43,46),(0x5f1a0b54a68d2,45,49),(0x59a71366736868,48,53),(0x769a22a5d55551,51,53)]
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
theorem conclusion : AffineWireTree.Solves t2095 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2095

namespace W113Vega13.C00.N2096
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2096
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2096.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x4534703c562db,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b021935143305300128081f08160812140e120d0a035f15]⟩,⟨2,0x4be66088eff9a,0x2000100111100,[.raw 2 0x3fdf55f 25 0x12c021935143305300128081f08160812140e120d0a035f15]⟩,⟨2,0x19470a255ee5e,0x1001010101120,[.raw 2 0x1f7775f 23 0x13502030202060534053305320421021d0219020d0f0f]⟩,⟨2,0x16aa0981d837e,0x110201000111,[.raw 2 0x35fdfd5 27 0x13002020419350534053301280421021f021d0e18140414032815]⟩,⟨2,0x4323d1490e8e2,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x13909dff2e126,0x1001010200111,[.raw 2 0x1f77fd5 31 0x1350202020006143505340a3301280a2304210e20021f021d140414032817]⟩,⟨2,0x8b744c9fc6c5,0x110101210100,[.raw 2 0x35ddddf 21 0x532052c0420021d0219020e0a0d01350203020006]⟩,⟨2,0x57f6ae2046c9,0x1001210111000,[.raw 2 0x1f7757f 27 0x19350534053301280421021f021d0e181404140328150130020204]⟩,⟨2,0x3b29c0f34e89,0x110101011021,[.raw 2 0x35ddd7d 29 0x19350a340a3301280a231621041f041d020d14041e0332170135020204]⟩,⟨2,0xc82e21db359a,0x110101001120,[.raw 2 0x35ddf5f 23 0x1330203020206053505340532021d041a0219020d0f0f]⟩,⟨2,0x13201a7f170d,0x110101010021,[.raw 2 0x35dddfd 23 0x534053305320421021d0219020d0f0f01350203020206]⟩,⟨2,0x1950905c7a872,0x1001210110000,[.raw 2 0x1f775ff 31 0x1320131012e0605340a330f2f0a2e06210420061f021c0616060e14032817]⟩,⟨2,0x10da6596899fe,0x110101211000,[.raw 2 0x35ddd7f 31 0x143505340a3301280a2304210e20021f021d14041403281701350202020006]⟩,⟨2,0x3de626b1f74a,0x2111011000011,[.raw 2 0x3575ff5 25 0x1935143305300128081f08160812140e120d0a035f15012c02]⟩,⟨2,0x1a0860a1a273f,0x1211011000011,[.raw 2 0x1d75ff5 25 0x1935143305300128081f08160812140e120d0a035f15012b02]⟩,⟨2,0x1ddcaf3deb1e,0x1001010101020,[.raw 2 0x1f7777f 19 0x1350203040532052c0421021d0219020e0a0d]⟩,⟨2,0x358372cdf4736,0x1001010200011,[.raw 2 0x1f77ff5 24 0x135020004012a012901280127012614214620141a01af11]⟩,⟨2,0xe93831bd0b2,0x1011211000011,[.raw 2 0x1d75ff5 21 0x53305310a30041802170216020e0a0a0a11012b02]⟩,⟨2,0x1d444bcc310a,0x1001011200011,[.raw 2 0x1f75ff5 23 0x5350533052f0a23021904170216020e0f11012b020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2096.length) := [(0x1e02935026e4f,2,39),(0x20d040a4a6ada8,3,13),(0x1cffad5e9174e,3,26),(0x1a4102c333b64,3,33),(0x1f73e1e36fcb3,3,38),(0x5906703139a7,3,40),(0x808e29594da8,4,40),(0x154dbf9ece8e,10,40),(0x11f0a15d4fa,10,42),(0x3f50725cbd4ee,13,13),(0x2667bd85d8812,13,14),(0x5c6ce928bbd2,13,40),(0x2f746df14602,13,49),(0x49ba1f3949618,13,51),(0x413bae40c3247,13,53),(0xd4f5a5b9795c,14,16),(0x7c23b974bd74,14,26),(0x3bb95e7bd63c,14,33),(0x1b83d17642b8,15,22),(0x8dab1b32ba46,15,43),(0x1f04c6221f5c,16,22),(0x4aa5fca3aec,16,43),(0x18f2e434934f8,18,26),(0x21a32e8ef54c,18,43),(0x1b9c9c286d214,22,26),(0x3cc8aeec9e2be,22,31),(0x21a32e8ef54c,22,47),(0x21a32e8ef54c,22,50),(0x12fb5f2d4f34,23,24),(0x2b5245b71c838,24,24),(0x3fcf1687b7a46,24,32),(0x744394f03857,24,38),(0xcc2c632efca5,24,40),(0x214661e4faf66,24,44),(0x214661e4faf66,24,50),(0xc02263ec5ed61,24,51),(0xb147fc2ffe702,24,53),(0x261db75d57758,25,29),(0x5bb0adb50a7bb,26,52),(0x9d6d711e0bc03,26,53),(0xddb6e3d94fd6,28,32),(0x11bf2324ca1d,29,40),(0x22a49399f4797,29,48),(0x3ac59dcf201cb,29,49),(0x1bbaa6e97bcd5,29,51),(0x1b2ac8992c932,31,33),(0x21a32e8ef54c,31,43),(0x4311a31d2f17a,32,32),(0x27b51ad505eb,32,39),(0xb28c530999a9,32,40),(0x1529c35617432,32,46),(0x1529c35617432,32,50),(0x66cd62146090a,32,51),(0x9cfdc132a0a5d,32,53),(0x93679c56da361,33,43),(0x7358b3c2cd941,33,51),(0x43eaf57eef6fd,33,52),(0x3ebf23db26cd,35,39),(0x89366077239,39,49),(0x24c21a03d175,40,49),(0x278218eb97aec,49,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t2096 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2096

namespace W113Vega13.C00.N2100
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2100.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,42314,0x1000210111100,[.raw 2 0x1ff755f 10 0x12c0207040130020904]⟩,⟨2,0x3bc12,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201300209020706]⟩,⟨2,0x1cc49,0x1000200110100,[.raw 2 0x1fff5df 12 0x13202013002090207020308]⟩,⟨2,69765,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x233aa,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x28829,0x110100201100,[.raw 2 0x35dff5f 22 0x13102012a01290128012701261421141a461901af11]⟩,⟨2,74333,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12e020a3205300a23081f061b0219020f020d1911]⟩,⟨2,8822,0x1001210111000,[.raw 2 0x1f7757f 23 0x12e020704053205310a30052f0421021b0215020e1911]⟩,⟨2,29592,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013102]⟩,⟨2,0x18fd9,0x110201000111,[.raw 2 0x35fdfd5 23 0x53205310a30052f0421021b0215020e1911012e020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2100.length) := [(5759,0,0),(10494,0,1),(10231,0,2),(11110,0,3),(11522,0,4),(11521,0,5),(11069,0,6),(11276,0,7),(11575,0,8),(10095,0,9),(10974,0,10),(11010,0,11),(10818,0,12),(5466,1,1),(10423,1,2),(11167,1,3),(11282,1,4),(11354,1,5),(10673,1,6),(10342,1,7),(11342,1,8),(11873,1,9),(11300,1,10),(11086,1,11),(11022,1,12),(0x21b9c9,1,35),(6122,2,2),(11091,2,3),(11429,2,4),(10991,2,5),(9604,2,6),(9617,2,7),(10985,2,8),(10144,2,9),(11065,2,10),(11481,2,11),(12713,2,12),(5498,3,3),(11053,3,4),(11022,3,5),(11059,3,6),(11059,3,7),(10997,3,8),(11040,3,9),(11063,3,10),(11045,3,11),(11055,3,12),(0x427f8,3,13),(0xe87dd,3,15),(0x450dc,3,21),(0x675f0,3,25),(0x14dbbb,3,26),(0x5a161,3,28),(3573,3,33),(12057,3,41),(0x8d242,3,45),(54135,3,50),(0x2d68af,3,52),(5732,4,4),(10584,4,5),(11732,4,6),(11500,4,7),(10627,4,8),(10399,4,9),(9935,4,10),(10741,4,11),(11860,4,12),(5633,5,5),(11495,5,6),(11768,5,7),(11252,5,8),(10650,5,9),(11044,5,10),(10804,5,11),(10318,5,12),(5531,6,6),(10859,6,7),(11485,6,8),(11692,6,9),(11209,6,10),(10757,6,11),(10747,6,12),(5759,7,7),(11718,7,8),(11393,7,9),(11712,7,10),(11014,7,11),(9886,7,12),(1176,7,23),(0x3f38e,7,24),(0x6a1de,7,46),(0x44a10,7,49),(0x35c708,7,52),(5613,8,8),(10626,8,9),(11052,8,10),(10816,8,11),(10296,8,12),(7728,9,9),(12339,9,10),(11297,9,11),(9295,9,12),(72574,9,22),(6384,10,10),(11476,10,11),(9502,10,12),(5931,11,11),(10756,11,12),(0x1d15e,11,22),(0x693b2,11,52),(7092,12,12),(0x7741ac,12,35),(66452,13,24),(0x4ff6a,13,35),(0x215f0,13,46),(0x27947,13,49),(0x192b9,13,52),(0x1b136,14,24),(45285,14,26),(33281,14,43),(0x7f12a,14,49),(0x4ae36,14,52),(29404,16,49),(45656,16,52),(0x4b691,20,35),(0x30c45,21,35),(3886,22,39),(25593,22,45),(0x18d55,22,46),(0x2bcbc,22,47),(0x61db9,23,35),(45974,23,45),(19152,24,39),(7482,24,40),(9419,26,39),(5858,26,40),(0xc62f5,26,48),(0x73ce1,29,35),(0xf8742,29,48),(69212,31,35),(0xf2286,31,48),(0x1ee32,31,49),(0x905b3,33,35),(12732,35,39),(18614,35,41),(0x1daa92,35,48),(23873,39,50),(27534,39,52),(13489,40,43),(18739,40,44),(10802,40,45),(3928,40,52),(0x1f600,43,48),(0x8ca67,43,49),(5097,44,46),(0x9ab7e,45,47),(0x13bac3,46,50),(0x219085,46,52),(0x232e95,48,52),(0xca9eb,49,49),(0x6221c,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(26951,![1,2,1,0,-2,1,1,-1,1,-4,-2,-2,1]),(482,![6,17,12,0,-17,9,9,-6,9,-40,-23,-18,9]),(940,![6,5,37,0,-40,0,-12,11,0,-28,29,24,-25]),(1926,![8,-7,-15,0,-7,13,15,22,13,14,-10,3,-40]),(928,![1,-5,25,0,15,-10,-11,-17,-10,-36,-30,10,40]),(155,![28,-16,-25,0,15,15,4,24,15,-40,-7,-8,-13]),(896,![18,28,38,0,-40,-12,25,32,-12,-19,-7,0,-13]),(245,![31,40,-36,0,14,-22,31,-31,-22,1,-3,4,3]),(41547,![0,2,-2,0,-1,0,1,1,0,3,0,2,-4]),(957,![0,15,-20,0,-9,2,6,9,2,34,-1,16,-40]),(122,![13,-27,-40,0,24,16,-13,11,16,-5,8,-11,-2])]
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
theorem conclusion : AffineWireTree.Solves t2100 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2100

namespace W113Vega13.C00.N2103
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2103.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x29176,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201300209020706]⟩,⟨2,56911,0x1000210111100,[.raw 2 0x1ff755f 10 0x12c0207040130020904]⟩,⟨2,0x20d35,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020134020a020606]⟩,⟨2,0x1c693,0x1001010111102,[.raw 2 0x1f7755f 6 0x13502013002]⟩,⟨2,63649,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,69618,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013402]⟩,⟨2,69575,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12e020a3205300a23081f061b0219020f020d1911]⟩,⟨2,49217,0x110100201100,[.raw 2 0x35dff5f 22 0x13102012a01290128012701261421141a461901af11]⟩,⟨2,83948,0x110101201100,[.raw 2 0x35ddf5f 10 0x1310206040134020404]⟩,⟨2,0x1942a,0x110211000111,[.raw 2 0x35f5fd5 21 0xa3205300a23081f061b0219020f020d1911012e02]⟩,⟨2,84482,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2103.length) := [(7973,0,0),(16019,0,1),(15573,0,2),(15853,0,3),(15891,0,4),(15907,0,5),(16116,0,6),(15932,0,7),(15389,0,8),(16253,0,9),(15658,0,10),(15891,0,11),(15991,0,12),(8012,1,1),(15576,1,2),(15864,1,3),(15950,1,4),(15972,1,5),(16101,1,6),(15922,1,7),(15294,1,8),(16194,1,9),(15725,1,10),(15754,1,11),(16070,1,12),(8042,2,2),(15840,2,3),(15855,2,4),(15709,2,5),(15793,2,6),(15615,2,7),(16535,2,8),(15410,2,9),(15965,2,10),(16282,2,11),(15356,2,12),(7906,3,3),(0x5de28b,3,4),(15810,3,5),(15862,3,6),(15874,3,7),(15857,3,8),(15868,3,9),(15838,3,10),(15833,3,11),(15894,3,12),(0x278ac6,3,13),(0xcc3b3,3,31),(85401,3,32),(0xac755,3,33),(0x6fa39,3,43),(0x39c973,3,44),(0x241d8c,3,50),(0xf0926,3,51),(0x23026f,3,53),(0x910ee,3,54),(7908,4,4),(15865,4,5),(15821,4,6),(15984,4,7),(15688,4,8),(15940,4,9),(15855,4,10),(15642,4,11),(16042,4,12),(48414,4,40),(0x90192,4,46),(0x1e8450,4,48),(7943,5,5),(15961,5,6),(15986,5,7),(15540,5,8),(16141,5,9),(15755,5,10),(15726,5,11),(16111,5,12),(7879,6,6),(16008,6,7),(15381,6,8),(16013,6,9),(15768,6,10),(15389,6,11),(16181,6,12),(8050,7,7),(15313,7,8),(16327,7,9),(15653,7,10),(15610,7,11),(16241,7,12),(0x4acef,7,23),(0xdfa33,7,24),(0xe092b,7,31),(0x19e79a,7,47),(94972,7,49),(0x2e88e,7,54),(8713,8,8),(14663,8,9),(16315,8,10),(16540,8,11),(14785,8,12),(8324,9,9),(15645,9,10),(15038,9,11),(16804,9,12),(7885,10,10),(16227,10,11),(15427,10,12),(7900,11,11),(15440,11,12),(8322,12,12),(10646,12,54),(69522,13,32),(0x5de87,13,43),(0x31a8f,13,44),(0x1fddb,13,53),(0x2f364,13,54),(83893,14,24),(0x1f587,14,31),(0x7688b,14,43),(0x63c78,14,50),(0x2d973,14,54),(26686,23,35),(0x18f45,23,45),(1228,24,38),(0x63428,24,49),(0xce4e2,24,52),(89930,25,25),(0x2af29,25,45),(12356,25,46),(15811,25,48),(0x93fe7,26,52),(58537,29,45),(0x2a54c,29,46),(0x9d10e,29,48),(0x26a4c,31,31),(0x134907,31,35),(17467,31,39),(0x96eb0,31,49),(0x9901c,31,52),(829,32,40),(0x59692,32,46),(68192,33,49),(0x3695b,35,47),(0x197f8,35,48),(0xb8481,35,50),(0x9a53f,35,54),(51422,38,54),(6899,39,51),(1347,39,53),(51486,39,54),(1989,40,51),(15527,40,54),(0x653a7,43,43),(0x131620,43,46),(0x176da0,43,49),(0x180c1e,44,44),(0x3f398,44,51),(0x1eb0a,45,47),(27451,45,51),(0x2d682,45,53),(0x7267c,46,51),(0xd1416,48,51),(0x93a68,49,51),(0x4e953,49,54),(0x24116,51,52),(0x15b4cf,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(94852,![1,-1,-2,0,1,1,2,1,2,2,1,-3,-4]),(20974,![4,-4,-2,0,4,-1,-1,-1,0,-1,1,1,1]),(788,![24,9,13,0,-12,2,-22,4,-3,-29,27,-40,14]),(196,![11,14,-16,0,4,8,11,14,-40,30,-12,-19,27])]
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
theorem conclusion : AffineWireTree.Solves t2103 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2103

namespace W113Vega13.C00.N2105
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2105.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,88830,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201300209020706]⟩,⟨2,0x25e91,0x1000200110100,[.raw 2 0x1fff5df 12 0x13202013002090207020308]⟩,⟨2,0x2d552,0x1001010111102,[.raw 2 0x1f7755f 6 0x13502013002]⟩,⟨2,49380,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,92543,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013401330130020a08]⟩,⟨2,0x35aa1,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013402]⟩,⟨2,75272,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013102]⟩,⟨2,41172,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12e023c3705360530372f02292c1f730d]⟩,⟨2,45056,0x1001210111000,[.raw 2 0x1f7757f 23 0x12e020704053205310a30052f0421021b0215020e1911]⟩,⟨2,46975,0x110211000111,[.raw 2 0x35f5fd5 17 0x3c3705360530372f02292c1f730d012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2105.length) := [(19416,0,0),(38398,0,1),(37889,0,2),(37889,0,3),(37510,0,4),(38368,0,5),(37123,0,6),(38073,0,7),(37506,0,8),(37410,0,9),(37455,0,10),(37504,0,11),(38164,0,12),(19099,1,1),(37877,1,2),(37975,1,3),(37644,1,4),(38216,1,5),(37313,1,6),(37853,1,7),(37382,1,8),(37754,1,9),(37687,1,10),(38004,1,11),(38246,1,12),(19153,2,2),(0xb11d9,2,3),(38018,2,4),(38029,2,5),(38240,2,6),(38476,2,7),(38296,2,8),(37651,2,9),(37745,2,10),(37032,2,11),(37863,2,12),(0x14fe76,2,35),(18963,3,3),(37948,3,4),(37920,3,5),(37932,3,6),(37882,3,7),(37933,3,8),(37922,3,9),(37936,3,10),(37935,3,11),(37883,3,12),(0xa810f,3,13),(80784,3,14),(0x1747e1,3,15),(0x1918ce,3,26),(0x6296c,3,32),(0xc8c96,3,33),(0x1b196,3,43),(0x11f114,3,50),(12182,3,51),(0x1c43dd,3,53),(0x23fbe5,3,55),(19124,4,4),(37720,4,5),(38595,4,6),(38172,4,7),(38362,4,8),(38115,4,9),(38159,4,10),(37638,4,11),(37777,4,12),(0x28d90,4,45),(0x68dc71,4,46),(19015,5,5),(37162,5,6),(37513,5,7),(37279,5,8),(37442,5,9),(37513,5,10),(38490,5,11),(38478,5,12),(19464,6,6),(38022,6,7),(38266,6,8),(38065,6,9),(38020,6,10),(38333,6,11),(38473,6,12),(19053,7,7),(37937,7,8),(37093,7,9),(37258,7,10),(37939,7,11),(38727,7,12),(0x1e42cf,7,51),(19084,8,8),(37496,8,9),(37465,8,10),(38670,8,11),(38712,8,12),(19251,9,9),(38401,9,10),(39450,9,11),(38160,9,12),(19131,10,10),(39303,10,11),(38389,10,12),(18698,11,11),(35912,11,12),(18332,12,12),(0x24963,13,25),(83452,13,29),(0x33940,13,32),(80564,13,33),(0x43fd5,13,43),(10151,13,45),(0x190bd,14,24),(51990,14,26),(91742,14,31),(0x3a598,14,43),(0x9fe55,14,44),(0xd443d,14,55),(0x77efc,24,35),(0x892a1,24,49),(0xd4739,24,52),(74333,26,35),(0x35ddf,26,49),(0x5d66d,26,52),(0x854f6,26,54),(5862,29,40),(0x3043a,29,46),(0x2cde8,29,48),(0x726d9,29,54),(30612,31,31),(0x982e2,31,49),(0x3fce8,31,54),(23903,32,38),(0x245c2,32,45),(90804,32,46),(0x116431,33,35),(13626,33,38),(1419,33,40),(0x2ae2e,33,48),(70200,33,49),(0x496ce,33,54),(68005,35,44),(0x97faa,35,45),(0x8ed03,35,47),(0x230f7,35,51),(4551,38,51),(17052,40,43),(7478,40,51),(34666,40,55),(0x5db15,43,46),(0x41c3b,43,48),(0x15bdcf,43,49),(0x334b5,43,52),(0x1890ce,44,44),(0x68cce,44,55),(0x45f3d,45,46),(0x34bb4,45,50),(0x6cec3,45,53),(0xec4e0,46,51),(0x50793,47,55),(0xbe7f8,49,51),(0x14356a,49,55),(0x83ebf,51,52),(0xd7997,51,54),(0x136d4d,52,55),(0x3e6a7,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1222,![2,6,-10,0,-7,17,9,15,19,17,18,-40,-39]),(82335,![2,-2,-4,0,4,1,1,-1,0,-1,0,0,0]),(589,![38,16,12,0,-13,19,-28,17,-7,-40,-31,-37,13]),(65,![18,21,-25,0,-24,23,-40,-28,-28,18,15,25,-19]),(1338,![4,15,6,0,11,2,18,-4,-40,16,21,-25,25])]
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
theorem conclusion : AffineWireTree.Solves t2105 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2105

namespace W113Vega13.C00.N2108
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2108.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x5be58c5,0x110101011102,[.raw 2 0x35ddd5f 6 0x13802013402]⟩,⟨2,0x64f08b1,0x110101011002,[.raw 2 0x35ddd7f 23 0x139020a340532052f0a23021b021a02180216020e1413]⟩,⟨2,0x8109b6a,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013402]⟩,⟨2,0xbe62336,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x7a7eb92,0x1201011010011,[.raw 2 0x1f75df5 17 0x537052b02190218020e040d0a0d013102]⟩,⟨2,0x46f9236,0x1001210111000,[.raw 2 0x1f7757f 23 0x12e020704053205310a30052f0421021b0215020e1911]⟩,⟨2,0xf91c08,0x110201000111,[.raw 2 0x35fdfd5 23 0x53205310a30052f0421021b0215020e1911012e020704]⟩,⟨2,0x573d16a,0x210100101100,[.raw 2 0x3ddf75f 17 0x131020537052b02190218020e040d0a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2108.length) := [(0x602ab817,2,49),(0x1009e31de,3,3),(0x185d7286,3,13),(0x6c9e52c0,3,15),(0x11176914,3,31),(0x26c312a4,3,44),(0x5fee1b00,4,14),(0x1ea6755c,4,35),(0x10b7db3fe,4,46),(0x1b50e555e,4,55),(0xa712447a,4,57),(0xd90a9f40,7,9),(0xb34eb5c,7,14),(0x26512a7c,7,51),(0x10cd1cf6,10,45),(0x9e69778,10,46),(0x6f0255c,10,51),(0x10cd1cf6,10,57),(0x7450cd4,13,13),(0x131671ec,13,14),(0x2528f97c,13,24),(0x30879b8e,13,35),(0x85209d8,13,43),(0xd53b15c,13,44),(0x11a0957c,13,46),(0x582d6ce,13,51),(0x4dd8c28,13,53),(0x2c84e8c,14,15),(0x162f63c,14,20),(0x2a4b5d0,14,24),(0x7e813c,14,30),(0x2017500,14,33),(0x29e17c,14,45),(0x5e1c012,14,50),(0x4bf73aa,22,49),(0x1dfbc80,22,50),(0x104f562c,24,24),(0x5a4ccb9c,24,35),(0x1df7a68,24,38),(0x13e28926,24,46),(0x5a2eed2,24,49),(0xa46a67c,24,50),(0x1ba3efd8,24,52),(0x6590b86,24,55),(0xf75d50,25,29),(0x1c497322,26,50),(0x1fc71ea0,29,35),(0x928512,29,38),(0x544aa,29,40),(0x1b0b6736,29,45),(0x5572416,29,54),(0x1a87b29c,29,57),(0x107b9ea8,31,49),(0x207bd66,32,38),(0x497092e,32,46),(0x2f56f4ee,32,48),(0x4bf73aa,32,49),(0x213bfbc0,32,50),(0xa6e75e4,32,52),(0x4bf73aa,32,55),(0x59ac18,33,38),(0x2440b360,33,49),(0xcb1736,33,50),(0x2fae5c2,33,55),(0xeeabb852,35,35),(0x18452b4a,35,43),(0x12093177,43,44),(0x160c7766,48,51),(0x40345ef,49,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t2108 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2108

namespace W113Vega13.C00.N2109
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2109.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x69d08e3cd14426db6,0x1000210111100,[.raw 2 0x1ff755f 10 0x12c0207040130020904]⟩,⟨2,0x52c6ba5fddcbaaee7,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020134020a020606]⟩,⟨2,0x5fd2a834267ce545,0x110100211100,[.raw 2 0x35dfd5f 10 0x1310204040134020604]⟩,⟨2,0xc4c62dc81d84f9af6,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x4a501cea63d16294,0x1001010200110,[.raw 2 0x1f77fd7 14 0x1390201380130012e022302070a]⟩,⟨2,0xe3c6f367c5ddc94a6,0x110101011102,[.raw 2 0x35ddd5f 6 0x13802013402]⟩,⟨2,0x4a39c1e191a958db0,0x1001010101120,[.raw 2 0x1f7775f 10 0x1390203040130020404]⟩,⟨2,0x9519a5a8b6df49b36,0x1201011010011,[.raw 2 0x1f75df5 17 0x537052b02190218020e040d0a0d013102]⟩,⟨2,0x2e25e316326bc2ecb,0x100101211100,[.raw 2 0x37ddd5f 25 0x53705360a33052f142b0a20021f041904112d130134020a04]⟩,⟨2,0x5d3faf1e35613e98f,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013402]⟩,⟨2,0x15d8a127fb79e70f0,0x1001210111000,[.raw 2 0x1f7757f 23 0x12e020704053205310a30052f0421021b0215020e1911]⟩,⟨2,0x395f757c548f0d296,0x110201000111,[.raw 2 0x35fdfd5 23 0x53205310a30052f0421021b0215020e1911012e020704]⟩,⟨2,0x2339664c52053ae74,0x111201000011,[.raw 2 0x357dff5 10 0x130020904012c020704]⟩,⟨2,0x67b06ddada3de0024,0x210100101100,[.raw 2 0x3ddf75f 17 0x131020537052b02190218020e040d0a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2109.length) := [(0x4b8f54455fb2507054,3,15),(0x1a43cad30158f4b438,3,26),(0x3738e5472923334eb8,3,31),(0x4e7b332c7f0791802,4,38),(0x15d1446839a22d9aad2,4,46),(0x114bd1b7e1f7503793c,4,55),(0x1e56ebbae44f5ce460,7,14),(0x18a51187583ee9adf8,10,31),(0x25c6d5698b5c954d0,13,13),(0xc777ef35821d3bde0,13,14),(0x5f34fd7da2c890590,13,29),(0x274075ea7d9861a48,13,33),(0xa1641153074495f64,13,45),(0x34c9cb068aa086162c,13,46),(0x174637cb24578b811c,13,51),(0x26261f756760ff273a,13,56),(0x3c3ded6921c9c1a0,14,15),(0x5c5095f8a569d9e8c,14,20),(0x729914e5538d52300,14,24),(0x809a7d77b57cfbe68,14,31),(0x1d6a15281d08c6180,14,32),(0x8dc07a119d5dd2774,14,33),(0x24c2c75bebf87269a8,14,43),(0x73ce36ff5791dc436,14,49),(0x5754b3ed21e34018,14,57),(0xd08fdbb033a91878,15,24),(0x1bde48fd3786086c6a,15,51),(0x12be02c37d91f0cd0,17,35),(0x676ec47e3c2b29a24,22,22),(0x3876ab7d3afe5ddfc,22,31),(0x5dfed207da82468e6,22,44),(0x89879a48c9af881cc,22,49),(0x124d176d1ca7924cc4,22,50),(0x1d5c36a94db7b49d4,24,35),(0x26fa0b9c844c573dc,24,38),(0x15110daedd19c5838,24,40),(0x1c3262b9b07e292dc4,24,44),(0x26ec229e195f17156e,24,49),(0x24e2aad2ff5058767a,24,55),(0xbac08cb6f8d121640,26,46),(0x4894bf4e3710f26f2,26,55),(0x9e56ff22b2ff16a70,28,35),(0x1baca1841eb30a3f6,29,48),(0xbcc0d3975d54a3f8a,29,55),(0x4c73c3e094480df34,29,56),(0x307f0fe5cf88333b8,31,49),(0x966fc4611c1c1838,32,40),(0x5bb75396f07fd6066,32,46),(0x26d23ecffe78094c5e,32,48),(0x372b9844ad964eb6ea,32,49),(0x154b0d54099d0cc08e,32,50),(0x261c591603f11c5254,32,55),(0x67b17ea953c90f204,32,56),(0x114a54054a5b92eaa,33,38),(0x83a6c5d205c82e802,33,46),(0x40a87bc7b643690ed0,33,49),(0x13f7f65c9021a645c2,33,50),(0x24fdd802709d8de536,33,55),(0x1f25cf51a13b0690e,38,57),(0x10ccea6b1f0fba3cc,40,51),(0xe368cd1dacaaef68,40,57),(0x793da7be86d48014c,43,46),(0x183f08b48b7713837f,43,55),(0x169ca409fa4a5f03c,44,57),(0x1321e1136cdc06611c,46,56),(0x44e5c11efdaf9f1656,48,56),(0xb7e32123d5984ce02,49,49),(0x11d4f06034d06c1646,49,57),(0x11b816d2cd376070e0,50,57),(0x1ce2bee28f316baaa6,55,57),(0x11f1d05da2853b374d,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x12e9f4eb922e7a074,![2,-1,-2,3,4,-1,4,-2,-1,-3,2,3,-2]),(0x8f18adb7eef762e50,![1,0,3,2,0,-2,-4,3,-1,-4,0,3,3]),(0x6f5142226237d70,![4,-17,-40,-13,31,40,-37,5,-27,12,-34,14,5])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t2109 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2109

namespace W113Vega13.C00.N2110
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2110.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x4efd66ab19f722,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b0264387d3764300129092805273216018c0e018c0d05bc13]⟩,⟨2,0xad104fa9bf9d8c,0x2000100111100,[.raw 2 0x3fdf55f 26 0x12c0264387d3764300129092805273216018c0e018c0d05bc13]⟩,⟨2,0xa86dcede06414,0x1001010110120,[.raw 2 0x1f775df 12 0x13802040202060137020a04]⟩,⟨2,0x21d870ae9ba14,0x110101211101,[.raw 2 0x35ddd5d 19 0x5350530192b01280a2102200a151e0f013802]⟩,⟨2,0x49f0250592b508,0x110201000111,[.raw 2 0x35fdfd5 23 0x53205310a30052f0421021b0215020e1911012e020704]⟩,⟨2,0x20490cb1dc22b6,0x1001010101120,[.raw 2 0x1f7775f 12 0x13802030202060130020404]⟩,⟨2,0xd291a12e11ce,0x110101210101,[.raw 2 0x35ddddd 35 0x3db3502933203db300429012802ac2301be200a1f0a1d641b320d03f4170138020304]⟩,⟨2,0xa6e0df3426a70,0x110101011021,[.raw 2 0x35ddd7d 12 0x137020a0204060138020204]⟩,⟨2,0x9de8c1a710c62,0x1001010110020,[.raw 2 0x1f775ff 21 0x13802040405370531052e0421021f0215020e0f0f]⟩,⟨2,0x208d5bdeb0954,0x1001210111000,[.raw 2 0x1f7757f 23 0x12e020704053205310a30052f0421021b0215020e1911]⟩,⟨2,0x1b86a97c9c7d0a,0x1211011000011,[.raw 2 0x1d75ff5 26 0x64387d3764300129092805273216018c0e018c0d05bc13012b02]⟩,⟨2,0x44eb1d1c9c3704,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0xa5e58ba53b94,0x110101001021,[.raw 2 0x35ddf7d 12 0x137020a0401380204020206]⟩,⟨2,0x142ca9bcb05b2a,0x110101010021,[.raw 2 0x35dddfd 12 0x13002040401380203020206]⟩,⟨2,0x5186ab6600340,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013102]⟩,⟨2,0x1c5ca810c9224c,0x1001010200010,[.raw 2 0x1f77ff7 19 0x1380205350530192b01280a2102200a151e0f]⟩,⟨2,0x76f3ae0268b5d0,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13402012a012901280127012614214620141a01af11]⟩,⟨2,0x1b2ce3ccaabc0,0x111201000011,[.raw 2 0x357dff5 10 0x130020904012c020704]⟩,⟨2,0x434c499e3530,0x110101200010,[.raw 2 0x35ddff7 19 0x1e3819313730192d01290c200a1e500f013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2110.length) := [(0xa294c81ca43474,3,13),(0x34ae8b149f7126,3,38),(0x380e22bcdddae0,4,40),(0x97fe6cd516e2b0,13,13),(0x1fa9322c1a4ec0,13,22),(0x17224ba15e396,13,40),(0x6d3bbfcb682b1a,13,55),(0x6781aaeec14e2c,14,14),(0xa30d56cc00680,14,16),(0x5629e30a16df4c,14,22),(0x34220bab567bbc,14,26),(0xe1cf183b48418,14,32),(0x8dc71db391d61c,14,35),(0x1a08b62f9f650,14,39),(0xcb6069da5d055a,14,55),(0x2680f8c926e94,15,22),(0x2f8a6c708bac4,15,24),(0x197a158fe01040,15,49),(0x18343d05a2013c,16,33),(0x1700353f58c9f2,16,53),(0x2418e93c947aac,18,35),(0xf7bdae9d7d0d0,20,24),(0xe428a9ed59afc,20,33),(0x611aa397e935de,21,56),(0x2680f8c926e94,22,25),(0x244aee54777ae8,22,26),(0x323d33e0141cec,22,31),(0x611aa397e935de,22,53),(0x933487fbd1d94,23,29),(0xe755ef33f9e24,24,24),(0xd80c10fd1fef8,24,29),(0x181fcc7e38e364,24,38),(0xecf2037f7b90e6,24,48),(0x50d2b3649e1926,24,50),(0x3ec63ec653dbd0,24,54),(0x2a07784d59e844,25,29),(0x838bfea3a80a,25,56),(0x5fd839ded5e850,26,35),(0x6b8c8d11e80af8,26,44),(0x191a2582d9c5c6,26,49),(0xbbd5f76b13e922,26,55),(0x1729588ed3c01f2,26,56),(0x7382ea5b74bbc,27,32),(0x5cdac0627c614,29,29),(0x60426df6e1472,29,50),(0x60426df6e1472,29,54),(0x120c749e4a3d56,31,49),(0xcb4c5f13ee480,32,38),(0x229ebcdecbc8c,32,39),(0x5e9f3268b5ba8,32,40),(0x3452fd91706a2,32,42),(0x29f26c9434ece,33,39),(0x46c6db70a512c,33,40),(0x120c749e4a3d56,33,46),(0x583554231767ae,33,55),(0x1c74b51586d534,33,56),(0xb0562682eec96,38,49),(0x23d410d93982b7,38,56),(0x635f2ee5d116a,39,51),(0x28fcae42f12a5,39,53),(0x1245c9d08da233,40,51),(0x14a4a3875debb9,40,53),(0x93756bec119a7,42,49),(0x1e14c25d26663a,43,50),(0xf0a612e93331d,49,50)]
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
theorem conclusion : AffineWireTree.Solves t2110 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2110

namespace W113Vega13.C00.N2111
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2111.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x10c6d3e5647a72,0x110201000111,[.raw 2 0x35fdfd5 23 0x53205310a30052f0421021b0215020e1911012e020704]⟩,⟨2,0x27463063b83408,0x200100111100,[.raw 2 0x3fdf55f 31 0x12b020293350293340b280427281f2816281201dc0e01be0d02de03088115]⟩,⟨2,0x487c3f0f92b7a2,0x2000100111100,[.raw 2 0x3fdf55f 31 0x12c020293350293340b280427281f2816281201dc0e01be0d02de03088115]⟩,⟨2,0x57f8885194afa,0x110101001120,[.raw 2 0x35ddf5f 12 0x13502030202060134020404]⟩,⟨2,0xaa0645022abbe,0x110101210100,[.raw 2 0x35ddddf 32 0x193504bf320929012804d82303ae200a1d01dc1b6e0d320708cc150134020304]⟩,⟨2,0x986f7dae91328,0x1001210110100,[.raw 2 0x1f775df 29 0x534373201260a232822021d141b081920180a0d0a0769170130020304]⟩,⟨2,0x37963ffda55c48,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0xa110c345abce2,0x110101001020,[.raw 2 0x35ddf7f 24 0x135020304413201293c230a221a1b321a02190e0d018211]⟩,⟨2,0x4914863fe47fa,0x1211011000011,[.raw 2 0x1d75ff5 31 0x293350293340b280427281f2816281201dc0e01be0d02de03088115012b02]⟩,⟨2,0xa441ccd85bfdc,0x2111011000011,[.raw 2 0x3575ff5 31 0x293350293340b280427281f2816281201dc0e01be0d02de03088115012c02]⟩,⟨2,0x6033980ff9aca,0x1001210111000,[.raw 2 0x1f7757f 23 0x12e020704053205310a30052f0421021b0215020e1911]⟩,⟨2,0x4bdac15fdcebe,0x1001010100121,[.raw 2 0x1f777dd 27 0xa340532052f0a23021b021a02180216020e141301350204020306]⟩,⟨2,0x8e75a5b563cea,0x1001010101021,[.raw 2 0x1f7777d 12 0x13402030401350204020206]⟩,⟨2,0x34265a4b5899e0,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13402012a012901280127012614214620141a01af11]⟩,⟨2,0x1b85ce584d018,0x110100201100,[.raw 2 0x35dff5f 22 0x13102012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2111.length) := [(0x105fadd8847b14,2,39),(0x161f989d20b1f40,3,13),(0x7e65a1ad68ab18,3,26),(0x25aa88d4f7f08,3,31),(0x9fcdf6448c7384,3,33),(0x7d8cea02003e2,3,40),(0x1314ad4626ce4a,4,40),(0x703dea938493c,10,25),(0xeaf714d8d488,10,40),(0x409acc3bb4cc8c,13,13),(0xf110388632d0,13,18),(0xbb82769df93c,13,40),(0x7a7e26dc3ba8c,13,52),(0x4d6b783f617360,13,53),(0x1a5a81c91e2bec,14,14),(0x567f8fa846b8c,14,18),(0xc9b18ac338864,14,22),(0x5e08116c784f4,14,31),(0xe2a74b45eb206,14,43),(0x33fa1a9546ca2,14,47),(0x379c6e480acece,14,49),(0x3137e60271038,15,22),(0x46b03dfd28c8a,15,49),(0x4e2ac69f79ac,18,33),(0x4011a89b97d34,18,43),(0x2226e27a0dd68,21,24),(0xf7252b96ac24,21,29),(0x1d5ee29b1a910,22,26),(0x3be38c3443c8,22,30),(0x19b88304c60288,22,31),(0x3a8481cec09cc,22,35),(0x4011a89b97d34,22,43),(0x4a12e1991add1c,24,24),(0xa1bcbe9a19c,24,28),(0x2a65ea982bee28,24,32),(0x2a4800f2e2902,24,38),(0x7635bdee10866,24,40),(0xaa2572c69c28,24,46),(0x3d3c46e07a9fae,24,49),(0x832ed3e1235c,24,50),(0x10eb1ccb7f25dc4,24,53),(0x1c8947e1cdc3cc,25,29),(0x48c5982a7104f0,26,35),(0x421054b1196f4c,26,44),(0x1a7fa10d0611a,26,49),(0x2a5d55a39fbc,27,29),(0x947f98d227766,27,49),(0x2a5d55a39fbc,28,32),(0x69e956190f56,29,50),(0x785249375a752,32,40),(0x12d5446a7bf84,32,46),(0x38fe45e50bec6e,32,49),(0xc8766ba8652b8,32,52),(0xc1014f24d28d00,32,53),(0x425abe6ce3462,33,40),(0x69e956190f56,33,44),(0x3a33c9384e2ca2,33,47),(0x566cb81adc37c4,33,49),(0x29dcaea1d6b9f0,33,52),(0xba54a86728c854,33,53),(0x887e228c494a2,35,39),(0xc7653dad396bc,35,41),(0x8936cdf869fe7,38,49),(0xc2d78a8e80e3b,38,51),(0xc3332608356e,39,51),(0x129b5cd678ec0,40,51),(0xd312d8886717d,43,44),(0xa74ff856dc9d3,43,49)]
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
theorem conclusion : AffineWireTree.Solves t2111 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2111

namespace W113Vega13.C00.N2114
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2114.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x89c2d8751f3db1c,0x110201000111,[.raw 2 0x35fdfd5 23 0x53205310a30052f0421021b0215020e1911012e020704]⟩,⟨2,0x4821337d2fad9a0,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201300209020706]⟩,⟨2,0x187a2b273f0b88c,0x110211000111,[.raw 2 0x35f5fd5 21 0x53305320220061f041b0419020f020e1411012e02]⟩,⟨2,0x7eac3625678733c,0x1001210111000,[.raw 2 0x1f7757f 23 0x12e020704053205310a30052f0421021b0215020e1911]⟩,⟨2,0x37afbb436916f7c,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12e02053305320220061f041b0419020f020e1411]⟩,⟨2,0x1672e1b6f5b8af8,0x1001210110100,[.raw 2 0x1f775df 25 0x533323201260a232822141b0a1920180a0d64130130020304]⟩,⟨2,0x731c0cd76f13848,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x437943772632684,0x110101011002,[.raw 2 0x35ddd7f 19 0x135020533052f0a23021904180216020e0a0f]⟩,⟨2,0x13b52afa4a8f268,0x1000210110100,[.raw 2 0x1ff75df 12 0x13202070401300209020306]⟩,⟨2,0x1988efd54ada2e4,0x110201011001,[.raw 2 0x35fdd7d 31 0x135023c3319320f2f142d02270a23081e0a1b061a1019261806160a0e5a1b]⟩,⟨2,0x4f3ba031ff718c,0x1001010210011,[.raw 2 0x1f77df5 19 0x5330a22021a04190218020d0f0d0131020604]⟩,⟨2,0x1b233e74ede5f90,0x110101201100,[.raw 2 0x35ddf5f 19 0x13102060405330a22021a04190218020d0f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2114.length) := [(0x1db3c6a9328eab48,3,13),(0x475581633988c3f8,3,15),(0x12a583bf79bd8200,3,31),(0x234a611393124970,3,33),(0xb03877b38b37432c,3,44),(0x4597f41c0e77fd98,3,50),(0x33f2cab03acee88,9,38),(0x1e9a4b736036f60,13,13),(0xeba558c9acc5430,13,14),(0x77b3597314dfca8,13,43),(0x2575c8fc57f57f0,13,44),(0x3853451bd59eb864,13,46),(0x86b11921fb7918,14,14),(0x1cf785d12c144a0,14,16),(0x4f6bba0e796640c0,14,35),(0x20ae75f59ba71964,14,44),(0x780b2eae8763f64,14,50),(0x1e385ac6504b3df0,14,51),(0x1de5f1ff46da9db0,14,52),(0x14b1916367cc3810,16,35),(0x6ca072761cf9724,17,45),(0x10c6d157a318ee0,18,35),(0x6175ae2185c2494,21,51),(0x6060b65619e3f30,21,52),(0x2396dd88da6ef0,22,39),(0x37a7f863a1a9a9c,22,47),(0xc7098e240e08a20,22,51),(0x57b4a76c1e1b4d4,22,52),(0x18fc76614854e4c8,23,35),(0x29cdb5bde4189f8,23,45),(0x58f6ff29bd0dc88,24,38),(0x97cea02ad92a462,24,45),(0x47ec7d183a754,24,46),(0x3424600c57c80304,24,51),(0x2c7a27a35a03bf8,25,53),(0x220dd4b195765750,26,35),(0x72609b0e94885ac,26,43),(0xeff77487c45cbe,26,45),(0x40ab4ff253cfa22,27,45),(0xb40dfabb0e5358,27,51),(0x50316f16de47046,28,45),(0x1863145f3dd78f8,28,51),(0x2c26fd3853f2b8,29,40),(0x3393ed26733d286,29,45),(0x8016c21ee66c418,29,47),(0xa16fb9bbfadabc0,29,51),(0x102f588454efaa40,31,52),(0x518f79885dc450,32,32),(0xf77d4528f3f6212,32,45),(0x21cba72ccae521cc,32,48),(0x385f6ab6b5d1e0ac,32,51),(0xc24e22e289967f4,32,53),(0x5dc0c955884566e8,33,35),(0x1905e48117ceb13e,33,45),(0x3a5776b4c8038b0,33,47),(0x1b124855bb2c7988,33,51),(0x97102006f121ddc,35,38),(0x2cdb6254bfc1440,35,39),(0x25e64782ff25a84,35,40),(0x2306b231cd02020,35,41),(0x2ae65679adf9b14,35,42),(0x14abc064c490e62,38,45),(0x5b3e85228500c,38,50),(0x2c9c9dcaff15654,39,52),(0x40a1add057669b,40,45),(0x153ae0c6ec23742,40,53),(0x8b23ecf91428286,43,43),(0x30892b8b78b8374,43,44),(0x10fafb9c1c7566c8,43,50),(0x848bccc8b32e442,43,53),(0x47bf79cd577f7664,44,44),(0x14038e54d400ea3c,44,52),(0x13ea161531565667,45,50),(0x142481818a25a20e,46,53),(0x2de875ae3119a990,47,51),(0x2ea08526f806c34a,47,52),(0xdb2618b04782110,51,53),(0x58707c4f86da2814,52,53),(0xc26a3e2686b056e,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2114 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2114

namespace W113Vega13.C00.N2116
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2116.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xdf2be7c87c6ac,0x1000200110100,[.raw 2 0x1fff5df 12 0x13202013002090207020308]⟩,⟨2,0x5ba2e6fd3342a,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201300209020706]⟩,⟨2,0x9be4f4fcdd7ea,0x110211000111,[.raw 2 0x35f5fd5 21 0x53305320220061f041b0419020f020e1411012e02]⟩,⟨2,0x15e4c23e468836,0x110201000111,[.raw 2 0x35fdfd5 23 0x53205310a30052f0421021b0215020e1911012e020704]⟩,⟨2,0x12808680e7e458,0x1001210111000,[.raw 2 0x1f7757f 23 0x12e020704053205310a30052f0421021b0215020e1911]⟩,⟨2,0x889092149a8c,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12e02053305320220061f041b0419020f020e1411]⟩,⟨2,0xd17b08256d832,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x10078050c4dae,0x110101011021,[.raw 2 0x35ddd7d 25 0xf3428330a2e0f2d01281821041e0a19040d50034b15013502]⟩,⟨2,0xc722c8f8de0a8,0x1001010110120,[.raw 2 0x1f775df 27 0x53614350a3405330532052d052b041a0219040d19150130020304]⟩,⟨2,0x288c292893e58,0x110101211000,[.raw 2 0x35ddd7f 14 0x1340130012e0223080135020004]⟩,⟨2,0x8b3ba6ce629e,0x110101201100,[.raw 2 0x35ddf5f 19 0x13102060405330a22021a04190218020d0f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2116.length) := [(0x2e263581729f10a,2,51),(0x31b0f9663bd958,3,14),(0x19f8f2a4eaa5c0,3,15),(0x27f22048a727a4,3,26),(0x460014a2e61e44,3,33),(0x3d538379064e,3,38),(0xa3176fc80d73d2,3,44),(0xec422828736016,3,50),(0x85d3698aac890e,3,52),(0x2ec589c37d0aa0,9,25),(0x1105864b001918,13,13),(0x1c3af3515030cc,13,14),(0x14ece8f2db25ec,13,32),(0x1376330b6d7870,13,35),(0x1ca0c2481c7ca4,13,44),(0x6c4223a8915ec2,13,46),(0x7d1aff75bbdf4,14,16),(0x4c6ea41b30c34,14,25),(0xf6e7b4f577680,14,31),(0x90dc753d4c1920,14,35),(0x17c67a548cc7f4,14,43),(0x5ef9a8dd234b1c,14,44),(0xd130127ed5952,14,45),(0xe7e08007b9ae6,14,52),(0x2e7872d0e03c1c,14,53),(0x352398bb5d4dbc,15,35),(0x2a70522aaa61c8,16,35),(0x9e2d0b7006d46,18,52),(0x496b0e686d27e0,19,35),(0x2d66dfb3535e90,20,35),(0x21768a87c046a4,22,35),(0x35a3f54e537c2c,22,52),(0x48f7eec79b41a4,23,35),(0x792a52bca9e72,24,38),(0x3e11bbe6835616,24,53),(0x294627b3c3405c,26,35),(0x4aaf0ed09f80c,26,51),(0x17bde2dd01abae,26,53),(0x924b3d9cefd0,28,46),(0xc1d0b5898dfc8,28,52),(0x10c7918a7fa08,29,29),(0x134c79a0f0aec,29,32),(0xd2ec92741e7a,29,40),(0x137c9e9f9bafd4,31,31),(0x18e9603679700,31,47),(0x772e507c1e014,32,32),(0x4e55c6cced630,32,33),(0x1a7fa83de0069e,32,43),(0x23782dd6914188,32,45),(0xe1f08da2929c,32,46),(0x58edda80ce9f90,33,35),(0x22c0aeb8da4ab8,33,45),(0x206b3642554eb2,33,51),(0x293d91d79663e,33,52),(0x5ab879997df70,35,42),(0x106f4e89a9252,39,52),(0xd360a7333439,39,54),(0x2acacfe679c5b,40,46),(0x238ca081d51b2,40,54),(0x34a13f0c0fd739,43,46),(0xef639cb05764c1,44,44),(0x522b3f2cd1fe8c,45,47),(0x26f8e5823fa5ca,45,50),(0x36b7dc1181c852,45,54),(0x108d7bca32e13,46,52),(0x7a1994a3727402,47,51),(0x3fc827339fae45,47,52),(0x84c6816c71807,47,53),(0x3dbb24dda28195,48,52),(0x224255e2a052e3,48,54),(0x2218a84e53ff67,49,52),(0x14704ec483cdf8,50,51),(0x5ea63188223dc8,51,54),(0x46a715a8f42f12,53,54)]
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
theorem conclusion : AffineWireTree.Solves t2116 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2116

namespace W113Vega13.C00.N2117
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2117.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x155030577880beec0,0x1001010101120,[.raw 2 0x1f7775f 33 0x135020304643401c83332323230322d032902285a211420141d3c19140d03a919]⟩,⟨2,0xbfd3ef956466b688,0x110201000111,[.raw 2 0x35fdfd5 23 0x53205310a30052f0421021b0215020e1911012e020704]⟩,⟨2,0x10fdbe49730528c88,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020136020a020906]⟩,⟨2,0x2074e4b8e1558271c,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c020136020a020906]⟩,⟨2,0x76705a0535e03b7c,0x1001010110120,[.raw 2 0x1f775df 27 0xf350a3405330532052d0a23021d041a0218020d14150130020304]⟩,⟨2,0x1d1d82a36f06ab92,0x1000200110100,[.raw 2 0x1fff5df 12 0x13202013002090207020308]⟩,⟨2,0x2f0abe8a01fa9672,0x1001200110100,[.raw 2 0x1f7f5df 12 0x13202090401300207020306]⟩,⟨2,0x906b6bd5a72b21f6,0x110101010021,[.raw 2 0x35dddfd 33 0x643401c83332323230322d032902285a211420141d3c19140d03a9190135020304]⟩,⟨2,0x515d56d24f23ebe2,0x2001100111000,[.raw 2 0x3f5f57f 27 0x12e0219360a3405330a320421042006160415020f080e020d2817]⟩,⟨2,0x167651d9180837334,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x3bee64f5f6111662,0x110101001021,[.raw 2 0x35ddf7d 27 0x1300203040f350a3405330532052d0a23021d041a0218020d1415]⟩,⟨2,0x25945a9561a90686,0x2110011000111,[.raw 2 0x35f5fd5 27 0x19360a3405330a320421042006160415020f080e020d2817012e02]⟩,⟨2,0x8916a2aab6fb1ff0,0x1001010200111,[.raw 2 0x1f77fd5 14 0x13502000401340130012e022308]⟩,⟨2,0xc808b631923704f6,0x110101211000,[.raw 2 0x35ddd7f 14 0x1340130012e0223080135020004]⟩,⟨2,0x874bf9cf96de9648,0x1001010210011,[.raw 2 0x1f77df5 19 0x5330a22021a04190218020d0f0d0131020604]⟩,⟨2,0x7f15589ea6b1a30,0x2100011000111,[.raw 2 0x37f5fd5 10 0x136020204012e020a04]⟩,⟨2,0xe7fadd99c7a8c65a,0x1211011000011,[.raw 2 0x1d75ff5 10 0x136020a020906012b02]⟩,⟨2,0x4750ff6583dbe1bc,0x1210011000011,[.raw 2 0x1df5ff5 10 0x136020a04012b020904]⟩,⟨2,0x21d3f63f43862c84,0x2011100111000,[.raw 2 0x3d5f57f 10 0x12e020a040136020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2117.length) := [(0x390cca1ef535cf9b4,2,30),(0x3f375fd2f423954a,2,39),(0x36485cef157147c9c,3,13),(0x2ba62ee9ae2252c0,3,17),(0x13b616ad88ea04ffa,3,38),(0x5bf3f102d4be345e,4,40),(0x9a04c20b6843fa74,13,13),(0xddb1cc1062a5723c,13,14),(0x18e845e48d19c912,13,40),(0xd5a0c11c5283e6d0,14,22),(0x89c79f59a43613e,14,39),(0x285ea8e901ea488a0,14,45),(0x2935773d364b1b2da,14,51),(0x3c02d0ad42aba8336,14,54),(0xba3e5925dfffc7e,15,44),(0x27b2bb444be90168,17,32),(0x3d1584cde1e614a6,17,44),(0x8e550965b7000b36,17,46),(0x34e2c413e51fe8d34,18,35),(0x3f21d6d74cd5f326,18,44),(0x35188c44e8a92c14,18,46),(0x32c63bd60694ac44,19,32),(0xf54cdec77cee8760,20,24),(0x19b197c6dbc10c8c,20,32),(0xd6ce543460d2a3a,21,52),(0xadcd574c5efb8088,22,22),(0xdd52df76f96c7a0c,22,26),(0x1fbf317dcfb5fdcb0,22,31),(0x31c0256ed8663428c,22,35),(0xe1a6df5107be5fd0,22,54),(0x7e804e817d0f7ebc,23,50),(0x8701dc2330740550,24,25),(0x4fabc2f42164c908,24,30),(0x93357959718129c0,24,32),(0xd38eb1081079d40,24,40),(0x22184a4eae4de0492,24,48),(0x2bbc02d998268f200,24,50),(0x16c5e70de853c61bc,24,51),(0x1d5547d4e78239d98,25,29),(0x5dd3541364f84e520,26,35),(0x2e79cf13e32e44a,26,40),(0x43c6fc4b704f274e,26,45),(0x341fa263dbe3ed832,26,46),(0x43c6fc4b704f274e,26,51),(0x526e6c675577a63d6,26,54),(0xabc02002ca517e04,29,29),(0x795d888abea7532,29,40),(0x21033003fc44996e,29,52),(0xc23ab5598f723a80,30,32),(0xbeed7947d69c7cac,32,32),(0x2705e8505393a5cc,32,33),(0x142469bb44e0be60,32,42),(0xd6ce543460d2a3a,32,43),(0x150959e646e18759c,33,33),(0x74daacfc8d4e0a1c,33,45),(0x5179acb83ffb43e52,33,51),(0x45d6aaf62f79a6f52,33,54),(0x165bcd9b4dbd7ec8,35,39),(0x1a66c15b0f33a9e4,35,42),(0x1f36e12bad7070cd,39,52),(0x1f3123d8b2cf78c2,40,46),(0x56ade394254e2c8e,40,52),(0x13f7c37cf14abae,42,52),(0xfd96c92d9e85dc0a,43,44),(0x98dad37080929b7b,50,50)]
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
theorem conclusion : AffineWireTree.Solves t2117 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2117

namespace W113Vega13.C00.N2122
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2122.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x64eb4d4fd8f34432c,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201300209020706]⟩,⟨2,0x2bf7b1b89e7a6c5ec,0x1000210111100,[.raw 2 0x1ff755f 10 0x12c0207040130020904]⟩,⟨2,0x7b09ac4376061b9e,0x1001010111002,[.raw 2 0x1f7757f 21 0x13702053205310a30052f0421021b0215020e1911]⟩,⟨2,0x255e76a784d86ab4,0x1001010211001,[.raw 2 0x1f77d7d 33 0x137020196333232192f7d2d192b032a02275020321e141b141a1415140e02ac1b]⟩,⟨2,0x8ce025183f4208ee0,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110134020704]⟩,⟨2,0x2e64e0112cddfd848,0x2110011000111,[.raw 2 0x35f5fd5 10 0x135020a020706012e02]⟩,⟨2,0x527c23ae3f2da1696,0x1001200111100,[.raw 2 0x1f7f55f 19 0x534052e022102200418020e0a0d0130020704]⟩,⟨2,0x16f439c0a1e6dd828,0x1001010111102,[.raw 2 0x1f7755f 6 0x13602013002]⟩,⟨2,0x8a2b506ca1a5f64d2,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x7a271519a6d0f94d8,0x110101000112,[.raw 2 0x35ddfd7 21 0x53205310a30052f0421021b0215020e1911013702]⟩,⟨2,0x1b2be19e2a747172c,0x110211000111,[.raw 2 0x35f5fd5 21 0x53305320220061f041b0419020f020e1411012e02]⟩,⟨2,0x2886edf0bbee139ce,0x110201000111,[.raw 2 0x35fdfd5 23 0x53205310a30052f0421021b0215020e1911012e020704]⟩,⟨2,0x5a2b136c52521e164,0x1001010210011,[.raw 2 0x1f77df5 19 0x5330a22021a04190218020d0f0d0131020604]⟩,⟨2,0x2a33702a509519702,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013102]⟩,⟨2,0x19c276a0530ea4052,0x111201000011,[.raw 2 0x357dff5 10 0x130020904012c020704]⟩,⟨2,0x27c3cc8e1a43ad0e0,0x110100201100,[.raw 2 0x35dff5f 22 0x13102012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2122.length) := [(0x81f5403a29a436b68,2,39),(0x3b70d202fcceeb9bb8,3,13),(0x3fcb6cc66e3a1dfd58,3,15),(0x33609638816f7ac620,3,25),(0x28014fa5bda60b737c,3,33),(0x369334191328ac6,3,41),(0x2235384714d371f20,4,40),(0xa8df3b95982e0e16c,7,27),(0xfc04b9dc256de29e4,7,31),(0x9e23ece3b08df9148,13,28),(0x4e9baf8e2558c41a8,13,29),(0xa830e7024a2d97ce,13,45),(0x13b5bfc0320b9274d6,13,46),(0x10521ed548a5f4d7c6,13,53),(0xb90c9c7ae1c1b4228,13,55),(0x4a7a5b541c4041a0c,14,14),(0x114f1d5c2a85b51ce,14,43),(0xe4ab301522f646a02,15,53),(0x10b352ef85b89a08be,15,56),(0x1148500978c3db2290,16,53),(0x12642a59feb0343dd0,16,56),(0x6e6e5a0c61d41224a,22,56),(0x56a98aad634b72678,24,24),(0x271686d0407f91fde,24,38),(0x96975aa92c87d0d4,24,39),(0x41b5000ffaa72e38,24,40),(0xfb699dcf4b3d11a02,24,51),(0x286670672c1801e60e,24,52),(0x5e8ace9b32e790610,24,55),(0x6a6c1adc66fab6088,25,31),(0x13ef27105aa42a98cc,25,45),(0x6c5237c56308f6b72,25,55),(0x13e9059a4ed5226562,26,51),(0x54c6b06dc334a32ba,26,52),(0x4e7c2811ba727e37a,26,53),(0x1c7745f0646307f314,26,55),(0x48887242eb38468e4,27,27),(0xfed60605a6e504bb0,27,35),(0x23845d0a641d2db4ce,27,51),(0x8f38d89e709e66bae,28,45),(0x680ac4b7b55c79c88,29,32),(0xc22d83b500bee8138,29,35),(0x16a2f321103abbe0,29,38),(0x10e0e8bae2fd714cea,29,45),(0x7f64181b40b98cc4c,30,31),(0x5fa05c6ca59325ec,31,31),(0x5fa23a041c441b7ec,32,33),(0x11bcaff5b3ac90f20,32,38),(0x396932f3f6d8392c,32,39),(0x20cc096451e7802f8,32,40),(0x1ff7909466417b2b20,32,51),(0x14a6a25b967187d0,33,38),(0x1483d30b059a98610e,33,46),(0x126214df45e1231baa,33,49),(0xd4e7c688b451e562a,33,51),(0x17ec0558244cd473ae,33,53),(0x7f45220d8280d31c,33,55),(0x31c4b4d48bb6f8a4,33,56),(0x26f091c8b36a58b3a,35,39),(0x75fda8398cce20ac,38,43),(0x18bca3acfcc4afa91,39,43),(0x24a3838b0ee9b53a5,39,56),(0xa6d44311b1cbef9,42,56),(0x8064719c9b38b572c,43,46),(0xa6adbfb79f780b642,43,49),(0x13493f0617b63f11f4,43,52),(0x13beb535a0d71b91c8,43,53),(0x2749b70a0f16f1ffc,44,53),(0x3c869cbb6e76fde49,45,45),(0x155e5f944b28b77714,45,53),(0x13aeaea6b029a1d0e2,50,53),(0x148dc50d939c2ed769,51,54),(0x3e925976dd3f6b5d1,53,53),(0x28e918defdf4351d52,53,56),(0x146b94d838ade164b4,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2122 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2122

namespace W113Vega13.C00.N2123
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2123.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x43511b5,0x1001010111002,[.raw 2 0x1f7757f 21 0x13702053205310a30052f0421021b0215020e1911]⟩,⟨2,0x35925ba,0x110201000111,[.raw 2 0x35fdfd5 23 0x53205310a30052f0421021b0215020e1911012e020704]⟩,⟨2,0xce35a60,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110134020704]⟩,⟨2,0x7eecdfa,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x8b08035,0x1201011010011,[.raw 2 0x1f75df5 21 0x5380537052d052b021f0218020e040d0a11013102]⟩,⟨2,0x412d825,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x4dad5,0x210100101100,[.raw 2 0x3ddf75f 21 0x1310205380537052d052b021f0218020e040d0a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2123.length) := [(0x1ee0669,2,39),(0x69b87cca,2,51),(0x48ce5674,3,13),(0x4444a54a,3,15),(0x13dd1608,3,22),(0x25578616,3,25),(0x1989cdbc,3,26),(0x1ffef848,3,31),(0x3265f176,3,32),(0x269d8f52,3,33),(0x1e54b5a0,3,50),(0x63472da,4,38),(0x2a0cff6,4,40),(0x96067c8c,4,46),(0x778cf524,4,52),(0x662fc658,4,53),(0x7412273e,4,55),(0x4709e7cc,4,56),(0xb0f667a,6,13),(0x2c9ec38a,6,29),(0x2042481e,7,24),(0x332e99d2,9,13),(0x1089b5e2,10,14),(0x50a9592,13,14),(0x5a116ca,13,29),(0x1a56940,13,38),(0x13dd1608,13,53),(0x7179c95,13,55),(0x32cf292,14,14),(0xaa466e,14,20),(0xde28ea4,14,24),(0x22bf834,14,30),(0x9776a4c,14,31),(0x1273728,14,32),(0x1329eb3c,14,50),(0xb0f667a,14,51),(0x13dd1608,22,35),(0x740a14e,24,24),(0x4b8f23c,24,35),(0xd97f2f,24,38),(0x104b495,24,39),(0x587b33d,24,51),(0x1021240f,24,52),(0x1975a28d,24,55),(0x87472e8,25,29),(0x587b33d,26,51),(0x13dd1608,26,53),(0x87472e8,29,32),(0x15231f44,31,35),(0xc865d4c,32,32),(0x204647c,32,33),(0x1533bf2,32,38),(0x8078b6f,32,48),(0x587b33d,32,51),(0x13dd1608,32,53),(0x1429b2b,33,38),(0x30fa3446,33,51),(0x32f1716,35,44)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t2123 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2123

namespace W113Vega13.C00.N2125
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2125.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xae0a143d0ed288d7,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201300209020706]⟩,⟨2,0x161beb450d4ce3af1,0x1000210111100,[.raw 2 0x1ff755f 10 0x12c0207040130020904]⟩,⟨2,0x24f52d55a3115faa4,0x110101001120,[.raw 2 0x35ddf5f 19 0x13702030405330a22021a04190218020d0f0d]⟩,⟨2,0x4221e2687efaeede,0x110201000111,[.raw 2 0x35fdfd5 23 0x53205310a30052f0421021b0215020e1911012e020704]⟩,⟨2,0x87640ac01156d728,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b020134020a0207020608]⟩,⟨2,0x37838b074a7f8b0d,0x1001200111100,[.raw 2 0x1f7f55f 19 0x534052e022102200418020e0a0d0130020704]⟩,⟨2,0x1224b40938cd41141,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x59445c76fde3f166,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110134020704]⟩,⟨2,0x841ae1e91ddc12e8,0x2110001000111,[.raw 2 0x35fdfd5 10 0x135020a04012e020704]⟩,⟨2,0xf83e3be6e8b7f1aa,0x2110011000111,[.raw 2 0x35f5fd5 10 0x135020a020706012e02]⟩,⟨2,0x14219c5204271af00,0x110101010120,[.raw 2 0x35ddddf 12 0x13702040401340207020306]⟩,⟨2,0x135dd9f74e6261128,0x1001010110021,[.raw 2 0x1f775fd 19 0x5330a22021a04190218020d0f0d0137020304]⟩,⟨2,0xaec14aa00c08c0a2,0x1001200110100,[.raw 2 0x1f7f5df 21 0x53405320220021d0418020e0a0d01300207020306]⟩,⟨2,0x4762a56a3cda3efa,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12e02053305320220061f041b0419020f020e1411]⟩,⟨2,0x2218c6501a174e5c,0x110101210100,[.raw 2 0x35ddddf 31 0x193301fa320429012601fa2301c820641b0a19320d03f41301340207020306]⟩,⟨2,0xafed8201b3088f48,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013102]⟩,⟨2,0x106857394e1a70eec,0x110100201100,[.raw 2 0x35dff5f 22 0x13102012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2125.length) := [(0x79726f9c6765769c,3,15),(0x15ac70c6386b086,3,40),(0x376ecc8d82cc4b2e,4,40),(0x1d2b977234a9a2208,13,28),(0x14af35900cf9d8dbc,13,29),(0x134a1b18ba0f3693e,13,43),(0x55b47bafb565a54a6,13,53),(0x45040e1ac43e945ba,13,54),(0x2b20a474598f3b40,14,14),(0x8266cd35b72a2288,14,22),(0x6f85c059b945257c,14,24),(0x3e832918c6a3c43b6,14,49),(0xc4e9fdc597bc1434,14,51),(0xae5e16af84c791cc,14,52),(0xb42af5b237072f60,15,43),(0x31837d6c29756f58a,15,53),(0x3f36c97c2a18d151c,16,53),(0x1632111ad2abd772,16,54),(0x7bfcf64376feb3a06,16,56),(0x1fde788c584571160,17,43),(0x15be2b98469f6144,22,24),(0x230c758417b0c53f0,24,24),(0x4ed4809107d1a7ce,24,38),(0x331fb982832c9e62,24,40),(0x1209a92a50b26bc64,24,49),(0x3e868bf2984413022,24,51),(0x43bde9752f9baf67e,24,52),(0x324d4bc19135c5ca8,25,25),(0x191318b8d28f870a,26,38),(0x83112df917ab5b1fc,26,49),(0x128a85133bccff14e,26,51),(0x225c75bd0e86b70ac,26,53),(0x225c75bd0e86b70ac,26,56),(0x14dc66d9fb3a1970,27,27),(0x39b8e74afc2cddfe8,27,35),(0x16b7ee7154243598,27,39),(0x25f619503ae5f4042,27,49),(0x1f0ca452b42612d5c,27,51),(0x3640d6336069b777e,27,52),(0x1a5443d96975801d2,27,55),(0x24ea53f9e4fbe3c0,28,35),(0x13940313fb545d044,29,29),(0xdc4b82638a14b020,29,32),(0x54d3808db1449ba,29,38),(0x3e58c2d851b1bbaf0,31,31),(0x399912fa59a21bd0,31,38),(0x4d830030759ed0f4c,31,51),(0x7873afa1e8e694a4,32,32),(0x125447e078aa26f0,32,33),(0x2c725276be22a626,32,39),(0x68dc8ebed8a49ff4,32,40),(0xc85512cbabd3601a,32,45),(0xc3ca0fd1fc1028d8,32,46),(0x8f12250e160932b7e,32,48),(0x7b7a460fba33794f8,32,51),(0x15aef08b68a92d4,33,40),(0x83b2d9b2b0caa484c,33,46),(0x4372896bbb6980b4,33,51),(0x2a4f435c056b233c8,33,53),(0xada08fb2c61094e,38,43),(0x79e6127768c52c70,38,55),(0x3559678712eef568,38,56),(0x6e2cd7299a63e85,39,43),(0x9077e43076b5d72,39,54),(0xf60fc940d21075b,39,56),(0x69bb4393881dcc87,40,56),(0x1a19fb0730de3d604,43,43),(0x4d07becce19df23a,43,46),(0x4fac2d5edcad9ab70,43,49),(0x6d73f580bb083af23,46,53),(0x74a8e56df28e8060,51,54),(0x377d2ac30ead9a9d,52,54),(0x119387f4ec829babf,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t2125 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2125

namespace W113Vega13.C00.N2126
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2126.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x295a3920,0x110201000111,[.raw 2 0x35fdfd5 23 0x53205310a30052f0421021b0215020e1911012e020704]⟩,⟨2,0xf7119fc,0x1001010111201,[.raw 2 0x1f7757d 6 0x13602013702]⟩,⟨2,0x8528cc1c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x57744bac,0x110101001120,[.raw 2 0x35ddf5f 19 0x13702030405330a22021a04190218020d0f0d]⟩,⟨2,0x66e2b2cc,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110134020704]⟩,⟨2,0x38507c5a,0x110101010120,[.raw 2 0x35ddddf 12 0x13702040401340207020306]⟩,⟨2,0x7bcebffa,0x2110011000111,[.raw 2 0x35f5fd5 10 0x135020a020706012e02]⟩,⟨2,0x26ac8f02,0x1001010110021,[.raw 2 0x1f775fd 19 0x5330a22021a04190218020d0f0d0137020304]⟩,⟨2,0x7bcebffa,0x1201011010011,[.raw 2 0x1f75df5 19 0x538052b02190218020e040d0a030a0f013102]⟩,⟨2,0x1b420386,0x2001100111000,[.raw 2 0x3f5f57f 10 0x12e020135020a020706]⟩,⟨2,0xad910c,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x21048b9a,0x1001010200011,[.raw 2 0x1f77ff5 24 0x134020704012a012901280127012614214620141a01af11]⟩,⟨2,0x1a2e9408,0x210100101100,[.raw 2 0x3ddf75f 19 0x131020538052b02190218020e040d0a030a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2126.length) := [(0x55c9a4,2,39),(0x136a96a,2,40),(0x479ddf3c4,3,13),(0x253f619e0,3,31),(0x120161194,3,32),(0x4a1d61154,3,33),(0x515491104,3,50),(0x2ffe318c,4,38),(0x5f8ef8c08,4,46),(0x762e6a8de,4,52),(0xe9cb2f52,4,53),(0x2026d7dfc,6,13),(0xaacf01c,9,13),(0x4b727978,10,31),(0x1110ba340,13,14),(0xacbd783c,13,24),(0x44a647ec,13,29),(0xb754df78,13,32),(0x35c5d1e,13,38),(0x4b727978,13,45),(0x8233ef32,13,53),(0x2fb985d3e,13,54),(0x12b41844,14,15),(0x3414c614,14,20),(0x4100aa64,14,24),(0x4ed5fb58,14,30),(0x6d5b77ec,14,32),(0xfa89822,14,38),(0x1d29c86e,14,45),(0x287b9fcb0,14,51),(0x881f3014,14,55),(0x1103e5024,22,24),(0xe8869adc,22,31),(0x4d6137fc4,22,35),(0x10ad40660,24,24),(0x297e9de,24,39),(0x3d920878,24,43),(0x10f172ffe,24,49),(0x25b93cbc,24,52),(0xf79d7ff4,25,29),(0xa501144,26,38),(0x14ca93876,26,49),(0x26b09bfe2,26,53),(0xf16e518,29,32),(0x34fe6d46,29,55),(0x153e169ec,32,32),(0x9eb32a4,32,38),(0x4bc055a,32,40),(0x35f71f7c,32,49),(0x116b218fa,32,51),(0x25b93cbc,32,53),(0x245508326,32,56),(0x1ecc1ba2,33,38),(0x25b93cbc,33,46),(0x3b7b2f858,33,51),(0x970356,38,54),(0x7206c30,39,55),(0x9820ce,40,54),(0x14581d5fd,43,54),(0x14581d5fd,46,54),(0x28b03abfa,49,55),(0x30b9e4bdf,51,54),(0x1c61c75e2,51,55),(0x14581d5fd,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2126 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2126

namespace W113Vega13.C00.N2127
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2127.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x41597c5bba,0x110201000111,[.raw 2 0x35fdfd5 36 0x535053205310a300421041b0215190f19360a3301280a23061a04191418020d1e032813]⟩,⟨2,0x17ca82d0f7,0x1001210111000,[.raw 2 0x1f7757f 36 0x19360a3301280a23061a04191418020d1e0328130535053205310a300421041b0215190f]⟩,⟨2,0x265f5b6ae1,0x110101001120,[.raw 2 0x35ddf5f 21 0x136020302020605330a22021a04190218020d0f0d]⟩,⟨2,0xcd490a348c,0x2000100111100,[.raw 2 0x3fdf55f 24 0x12c0219364b3403280227141f280e320d3207320301e113]⟩,⟨2,0xaba4c90bbc,0x200100111100,[.raw 2 0x3fdf55f 24 0x12b0219364b3403280227141f280e320d3207320301e113]⟩,⟨2,0x2b52f0c427,0x110101210100,[.raw 2 0x35ddddf 31 0x193301fa320429012601fa2301c820641b0a19320d03f41301340207020306]⟩,⟨2,0x224c592fae,0x1001210110100,[.raw 2 0x1f775df 25 0x533323201260a232822141b0a1920180a0d64130130020304]⟩,⟨2,0x3537eda749,0x2001100111000,[.raw 2 0x3f5f57f 10 0x12e020135020a020706]⟩,⟨2,0xd5c41d74d1,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x311c2d0c3d,0x110101001020,[.raw 2 0x35ddf7f 24 0x136020304413201293c230a221a1b321a02190e0d018211]⟩,⟨2,0x3bceb55a4,0x1001010110021,[.raw 2 0x1f775fd 21 0x5330a22021a04190218020d0f0d01360203020206]⟩,⟨2,0x45b2e7ec22,0x2111011000011,[.raw 2 0x3575ff5 24 0x19364b3403280227141f280e320d3207320301e113012c02]⟩,⟨2,0x70bf6f5b14,0x1001010200111,[.raw 2 0x1f77fd5 42 0x535053405330a23021b021a041802150a070f131936053301280a230c20061a021902180a0414032315]⟩,⟨2,0x430e723e96,0x1211011000011,[.raw 2 0x1d75ff5 24 0x19364b3403280227141f280e320d3207320301e113012b02]⟩,⟨2,0x4aed92d46f,0x1001010210011,[.raw 2 0x1f77df5 19 0x5330a22021a04190218020d0f0d0131020604]⟩,⟨2,0x34b3f67e48,0x110101211000,[.raw 2 0x35ddd7f 42 0x1936053301280a230c20061a021902180a04140323150535053405330a23021b021a041802150a070f13]⟩,⟨2,0x14b171c190,0x1001010200011,[.raw 2 0x1f77ff5 24 0x134020704012a012901280127012614214620141a01af11]⟩,⟨2,0x3f2d0e7d26,0x1001010101021,[.raw 2 0x1f7777d 14 0x134020702030601360204020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2127.length) := [(0x5890e556a94,3,13),(0x1cd48a393c,3,26),(0x5dedb5656c,3,33),(0x1e547fab62,3,38),(0x2124cf2ee9,3,40),(0x197487d12da,7,22),(0x7e5a1cfa4c,13,13),(0x54f8d1852e,13,14),(0x692a08da2,13,23),(0x49a907ba,13,25),(0x7e5f044434,13,26),(0x6dc49955c,13,28),(0x1504c4db19,13,40),(0xc619212426,14,14),(0xdb8932ab8,14,22),(0xdb8932ab8,14,31),(0x55a7c5c31,14,40),(0x224d6feacc,14,51),(0x224d6feacc,14,53),(0x35a9ab3a842,14,54),(0x224d6feacc,15,35),(0x23c8761b82,18,33),(0x11182b45570,22,26),(0xc00dce84de,22,31),(0xe21d2a2480,24,24),(0xdb8932ab8,24,30),(0xe7ffd5d0b,24,39),(0x192852f4b3,24,40),(0x224d6feacc,24,49),(0x224d6feacc,24,50),(0x18ddaf7cf29,24,54),(0x11182b45570,25,29),(0x6da06e4a,26,40),(0x2abc6c2d598,26,53),(0xb06cb6afc7,26,54),(0x1fcbe9b854,28,33),(0x514cf2fe8e,31,33),(0x3d1e1d5ba8,32,32),(0x7e9964929,32,38),(0x18f52dab91,32,39),(0x13eea1041f,32,40),(0x28144f906b,32,54),(0x11fa2275ef,33,40),(0x114e224cfc8,33,43),(0x1b9320df09c,33,51),(0x71cb38379e,33,53),(0x3101859007b,33,54),(0x292d6829bd,35,41)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t2127 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2127

namespace W113Vega13.C00.N2129
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2129.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1594bd2de6c,0x1001210111000,[.raw 2 0x1f7757f 23 0x12e020704053205310a30052f0421021b0215020e1911]⟩,⟨2,0xf734fa7cd4,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110134020704]⟩,⟨2,0x10d6b59a1e0,0x100100211100,[.raw 2 0x37dfd5f 26 0x12b024b36193519326430022802270126642328191415019615]⟩,⟨2,0x13a4ef82ae4,0x110211000111,[.raw 2 0x35f5fd5 21 0x53305320220061f041b0419020f020e1411012e02]⟩,⟨2,0x974a9f0e5c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x2b5592a8a8,0x110100201100,[.raw 2 0x35dff5f 22 0x13102012a01290128012701261421141a461901af11]⟩,⟨2,0x6a45c80884,0x110101201100,[.raw 2 0x35ddf5f 19 0x13102060405330a22021a04190218020d0f0d]⟩,⟨2,0x3f08649b40,0x1001010111120,[.raw 2 0x1f7755f 12 0x136012d012b020708013002]⟩,⟨2,0x52ab075d98,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2129.length) := [(0x1109667c19f8,2,51),(0x171c2431b9a4,3,13),(0xf3d7bcbee0,3,18),(0x3428755e750,3,23),(0x29984438814,3,26),(0xd741151f2ec,3,32),(0x733563e96a4,3,33),(0x87dc43314,3,40),(0x815f8221d6e,3,43),(0x1a8b739bbc84,3,44),(0x117dc024c954,3,50),(0x24cb225188,4,38),(0x47ad36f3978,4,51),(0xe6acdbc29d8,4,52),(0x5bacf81646c,6,45),(0xd0d93678a1a,6,50),(0xfab5e0151a8,6,53),(0x43a3a265930,7,24),(0x145bee8d5438,7,35),(0x2156d204e44,7,43),(0x8a86cc9c350,7,47),(0x205ea11124f0,7,54),(0x12743a8a730,13,13),(0xddb85c2678,13,14),(0x51fca92c40,13,32),(0x12d7e1b674,13,38),(0x5009e7ab8,13,40),(0x106a72ab648,13,43),(0x3c1bb0509a8,13,46),(0x2f57a19e408,13,47),(0x1b9edf0db80,14,32),(0x31ffeb61374,14,43),(0xdbed5620f6,14,44),(0x19d5724d3f8,14,45),(0x2c271459f8,14,50),(0x7535c449e20,24,35),(0x3715656250,24,38),(0x170ff93000,24,39),(0x108146a7aee,24,50),(0x6ede849fbc4,24,51),(0xf4c1e2c0c8,24,54),(0xdfb03e06d0,25,25),(0x1cb4383cfce,25,44),(0xd4b047d08,25,46),(0x2e2a556af10,25,53),(0x21f763d5a30,26,44),(0x259a4336300,31,31),(0x9fd46c24028,31,35),(0x64603532ec,32,38),(0x1cf5a853c4,32,40),(0x21028d4f5dc,32,44),(0x5148cc5de24,32,45),(0x2287028bc30,32,46),(0xd8bd10bee0,32,48),(0x6da5dbbc9f0,32,51),(0x8e4264b4c,33,38),(0x2e5ad4560ec,33,51),(0x5c2486bd608,35,43),(0x5a166563800,35,45),(0x13c735fe2fe4,35,54),(0x23e05098e0,38,43),(0x2fb1a0536c,38,54),(0x1d5611f2a6,39,43),(0x56fe00eaa6,39,54),(0xafb502158c6,43,43),(0x294330a3353,44,47),(0x5a166563800,45,47),(0x186b504ef88,49,54),(0x294330a3353,50,54),(0x38b558019a0,51,54),(0x118eecba98c,52,54),(0x22c6dbf0eaa,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2a26373b588,![2,2,0,-2,-1,-1,3,-3,0,-4,3,3,-4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2129 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2129

namespace W113Vega13.C00.N2132
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2132.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x45747070b,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x13394ecbfa8,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b020538053605350534021f060e020d0a030a11]⟩,⟨2,0x1463cb2c054,0x2000100111100,[.raw 2 0x3fdf55f 21 0x12c020538053605350534021f060e020d0a030a11]⟩,⟨2,0x29f71839e7,0x110101011002,[.raw 2 0x35ddd7f 23 0x1370205340533052f0a23021a04180215020e0a070f13]⟩,⟨2,0x127933123e,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12e02053305320220061f041b0419020f020e1411]⟩,⟨2,0x26ee6ebbc0,0x110201000111,[.raw 2 0x35fdfd5 23 0x53205310a30052f0421021b0215020e1911012e020704]⟩,⟨2,0x308a97e27,0x110101210100,[.raw 2 0x35ddddf 35 0xf360535053301f0320531042901e62301bc205e1b0415340d03e01701340207020306]⟩,⟨2,0x40543be003,0x2111011000011,[.raw 2 0x3575ff5 21 0x538053605350534021f060e020d0a030a11012c02]⟩,⟨2,0x3cb5d37f06,0x1001210110000,[.raw 2 0x1f775ff 30 0x53805360535053302190418040e0a0f0534052e02210220041f020e0a0d]⟩,⟨2,0x1ccdb1264d,0x1001210110100,[.raw 2 0x1f775df 30 0x1e361e35413201290a220e1b0a1a02192818180e020d0182170130020304]⟩,⟨2,0x121341431a,0x1001010100112,[.raw 2 0x1f777d7 23 0x5340533052f0a23021a04180215020e0a070f13013702]⟩,⟨2,0xa64eb8d27,0x110101210000,[.raw 2 0x35dddff 41 0x5380a360535053304200215020e020d0f116e3401276e23361f2a1a2c180a160a12160e3c0301d715]⟩,⟨2,0x7586efd511,0x1001010210011,[.raw 2 0x1f77df5 19 0x5330a22021a04190218020d0f0d0131020604]⟩,⟨2,0x15edd87c178,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x36af804636,0x1211011000011,[.raw 2 0x1d75ff5 21 0x538053605350534021f060e020d0a030a11012b02]⟩,⟨2,0x43cb82b5c7,0x1001010201111,[.raw 2 0x1f77f55 41 0x6e3401276e23361f2a1a2c180a160a12160e3c0301d71505380a360535053304200215020e020d0f11]⟩,⟨2,0x7e8205e533,0x1001010200011,[.raw 2 0x1f77ff5 24 0x134020704012a012901280127012614214620141a01af11]⟩,⟨2,0x4b5b87a4,0x1001010201011,[.raw 2 0x1f77f75 35 0x13402070203060f360535053301f0320531042901e62301bc205e1b0415340d03e017]⟩,⟨2,0x30004631b2,0x1001010100012,[.raw 2 0x1f777f7 10 0x1340207040137020204]⟩,⟨2,0x4d0ca3ec52,0x110101201100,[.raw 2 0x35ddf5f 19 0x13102060405330a22021a04190218020d0f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2132.length) := [(0x7ccd32b4a1,2,39),(0xbbc94273b8c,3,13),(0x1b18a03c2fc,3,14),(0x4920da50b42,3,33),(0x6e9cd9d086,3,38),(0x7586efd511,4,40),(0x27c3694ca28,7,22),(0x1345263074a,13,13),(0x962c326aa,13,14),(0x17177fd6cd8,13,52),(0xcec9e6edce,14,14),(0xa7ab78052,14,26),(0x49e4cc48f8,14,31),(0x49d6f465ee,22,31),(0xaff2ce2c6,24,24),(0x2c4bad411b,24,38),(0x80fe52d3c,24,39),(0x80fe52d3c,24,40),(0x437c3c303d,24,46),(0xd19dc1e165,24,52),(0x1114e6dfa91,24,53),(0x1114e6dfa91,24,54),(0x1114e6dfa91,24,56),(0xb5ceb0ad68,25,29),(0x1345263074a,26,31),(0x8dfdf40340,26,35),(0x3ebb9e9fb08,26,52),(0x1c684b9b184,26,56),(0x1346617a8e,29,31),(0x8c8df30d99,29,45),(0x8c8df30d99,29,55),(0x8446e23f9a,31,33),(0x5c5dff5b36,31,53),(0xc809cceffa,32,32),(0x1bc1c0d7ae,32,39),(0x1bc1c0d7ae,32,40),(0xb8bbfeb66c,32,52),(0x484c00584,33,39),(0x25312acbf1d,33,51),(0x11a8141ec9e,33,52),(0x114f7625a09,33,54),(0x70f6c089e4,33,55),(0x8c8df30d99,33,56),(0xe32fecd20,35,42)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t2132 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2132

namespace W113Vega13.C00.N2133
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2133.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x620a91a33582,0x110201000111,[.raw 2 0x35fdfd5 23 0x53205310a30052f0421021b0215020e1911012e020704]⟩,⟨2,0x413bc821bba8,0x1001200111000,[.raw 2 0x1f7f57f 27 0x12e021e3805360533233201291e1f041b02190215020f020d5017]⟩,⟨2,0x21167f4f98b9,0x1000210111100,[.raw 2 0x1ff755f 12 0x12c02070401380130012e06]⟩,⟨2,0xc5d464ca8745,0x1000200111100,[.raw 2 0x1fff55f 21 0x12c02053605350534052e041f021b020e020d0a11]⟩,⟨2,0x170379f18dada,0x112011000111,[.raw 2 0x35f5fd5 6 0x13802012e02]⟩,⟨2,0x74330829002,0x1001200110100,[.raw 2 0x1f7f5df 21 0x53405320220021d0418020e0a0d01300207020306]⟩,⟨2,0x3e19447ff4e7,0x1001200111100,[.raw 2 0x1f7f55f 19 0x534052e022102200418020e0a0d0130020704]⟩,⟨2,0x26e10e526073d,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0xee658cada05a,0x110101010102,[.raw 2 0x35ddddf 14 0x138013701320601340207020306]⟩,⟨2,0x12352bbace6ee,0x110101011102,[.raw 2 0x35ddd5f 12 0x1380137012c060134020704]⟩,⟨2,0x414d4d507116,0x111201000011,[.raw 2 0x357dff5 12 0x1380130012e06012c020704]⟩,⟨2,0x137934c428fe,0x1001010210011,[.raw 2 0x1f77df5 19 0x5330a22021a04190218020d0f0d0131020604]⟩,⟨2,0x11dc29704975a,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013102]⟩,⟨2,0x267695745114a,0x110101201100,[.raw 2 0x35ddf5f 19 0x13102060405330a22021a04190218020d0f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2133.length) := [(0xcce5c2eed550c,3,13),(0x166dfbd9c29918,3,15),(0xe674ed169da8,3,22),(0x105b88f63a61ec,3,26),(0x104c4d88054204,3,33),(0xb356cd255b8e,3,38),(0x11a18bd220740a,4,52),(0x1416328db1ab68,6,53),(0x52763cb47846a,7,52),(0x108ec76ce80bc,10,31),(0x1e2288432adf8,13,14),(0x4411f878a24d8,13,24),(0x71e2c14b4aa4,13,44),(0x1d5987f1dcb78,13,47),(0xb3cafdc06f30,13,49),(0x68efe8d9a585a,13,52),(0x1c823b3d41476,13,55),(0x1a9d989590c28,14,14),(0x2f1a6895d60f0,14,15),(0x34abdffae384,14,22),(0x4c4c9c024e698,14,32),(0x28b687514abd0,14,33),(0xe3c582969548,15,35),(0x18fa8a0369258,15,44),(0x9d5d8ef12b18,16,50),(0x2044edc6f2d4,22,31),(0xa9702c16fa08,22,35),(0xeb8d4332c73a,23,45),(0x1b401a87327b0,24,24),(0x509d04999984,24,38),(0x35f8d44859e66,24,43),(0x6465bbb4bace,24,46),(0x7317057cc79f0,24,51),(0x5d61310bb432,24,52),(0x12545e501e5b8,24,53),(0x26a1176dddd0,24,54),(0x257830ae6848a,25,53),(0x22f5c09319ae8,26,51),(0xa33d18f96d04,26,52),(0x29a70324a1368,26,54),(0xa1b110d85c8a,30,50),(0x28523166adb70,31,32),(0xf9e15aa259cc,31,33),(0x1092ebe40481c,31,50),(0x2e2cbaaf786ee,31,51),(0x7e163e82fca2,32,38),(0x37903c6f6884,32,39),(0x237d8d20e75d8,32,44),(0x1f23d9f864efa,32,49),(0xe713b07067c3e,32,51),(0x42ed27638ede,32,54),(0x16ff66bbff4,33,38),(0x5085da591c246,33,51),(0x3360b04ca35ee,33,54),(0x2eef8a74e25a0,33,55),(0x1e68c7b8ce2a,35,40),(0x6f28cb51c8424,35,43),(0xcc54958efe70,35,49),(0x256f70c2d480,38,56),(0x55dec4d20940,39,56),(0x8078078ce74fa,43,50),(0x9062ef3d0bbe2,44,44),(0xba71f37ba71d4,45,45),(0x24ce127fef211,45,46),(0x5feb8f028fdfe,45,47),(0xab5a590d3009,45,48),(0x9e727f1f0230f,45,54),(0x174e3e6f74e3a8,45,55),(0x1362a5fed902a,50,51),(0xd6fd48a919651,51,56),(0x5451ca90b142b,53,55),(0x152afd8b243538,54,55),(0x8078078ce74fa,54,56),(0xdf4005fb963e5,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2133 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2133

namespace W113Vega13.C00.N2138
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2138.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2fdae403dcbbc,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110134020704]⟩,⟨2,0xa64acad943996,0x110101001120,[.raw 2 0x35ddf5f 30 0x139021e3a1e371e361e351e345a3301292e1a30190c180c0f180d01eb19]⟩,⟨2,0x6e5404f5052fa,0x1000200111100,[.raw 2 0x1fff55f 21 0x12c02053605350534052e041f021b020e020d0a11]⟩,⟨2,0x1e813701c472a,0x110101011120,[.raw 2 0x35ddd5f 10 0x1390204040134020704]⟩,⟨2,0x2280295a1d6de,0x110201000111,[.raw 2 0x35fdfd5 32 0x1e391e383c331e321e303c2f012a16210c200c1b18150c0e01eb19012e020704]⟩,⟨2,0x3845bf77a3bce,0x1000200110100,[.raw 2 0x1fff5df 23 0x13202053605350534052e041f021b020e020d14030a13]⟩,⟨2,0x15ac04ea088a8,0x1001010110021,[.raw 2 0x1f775fd 30 0x1e3a1e371e361e351e345a3301292e1a30190c180c0f180d01eb19013902]⟩,⟨2,0xfe6216182,0x110100201100,[.raw 2 0x35dff5f 22 0x13102012a01290128012701261421141a461901af11]⟩,⟨2,0x638b1dd4a37ba,0x112011000111,[.raw 2 0x35f5fd5 6 0x13b02012e02]⟩,⟨2,0x39e77a1e9e3fe,0x1000100110200,[.raw 2 0x1fdf5ff 8 0x13202013b020304]⟩,⟨2,0x4d49b234b7b88,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x5d5a6d2726ba0,0x1001010210011,[.raw 2 0x1f77df5 32 0x1e3a1e371e361e351e345a3301292e1a30190c180c0f180d01eb190131020604]⟩,⟨2,0x2dc0cc175f8ee,0x1001010101120,[.raw 2 0x1f7775f 26 0x1370203041e361e351e331e323c3001292e210c19180d01af13]⟩,⟨2,0x3a42b184418e,0x1211010000111,[.raw 2 0x1d77fd5 19 0x5330531021a0218040e020d0a0d0136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2138.length) := [(0x1c749822376c34,3,15),(0xf83fcb08bffd4,3,22),(0x434130ec39550c,3,33),(0x750fe506184b4,3,38),(0x4b15a13677870,13,13),(0x716bb11c5f870,13,14),(0xa0ffc9154efa,13,40),(0x86c061880722a,13,44),(0xc745aeec52a46,13,45),(0x81a9782517200,13,50),(0x1a1c1b9a48fec2,13,52),(0x1f1f45d8c51c12,13,56),(0x102aba0d77004,13,58),(0x89c00d4e6386c,14,15),(0x31a65bce8ccc4,14,22),(0x10c9bd85016bd0,14,26),(0xb19dc2d9ec824,14,31),(0xbcfe1ec1ead44,14,32),(0x6f7a2a3f4288,14,33),(0x92d6502b88934,14,50),(0x29647c4fd98934,14,55),(0x1886963f15358c,15,35),(0xfee67b572b9ae,15,44),(0x11f197826cbd54,21,35),(0x54b21f623b78,22,31),(0x6890e1ab9369e,22,57),(0x1d382a41b8888,24,24),(0x1b233181251d4,24,31),(0xa055e50a6618,24,39),(0x62fa91c3760e,24,40),(0xeca2d91be69cc,24,49),(0x103b11f96f05e4,24,51),(0x10baca197c5e94,24,53),(0x24451b3f8f408,25,29),(0x4f7ea6e78a,25,45),(0x36352c6989692,25,52),(0x160d0acb453672,25,53),(0x2e120a6ff3505c,26,35),(0x10baca197c5e94,26,43),(0xcc626409a4e6,26,44),(0x62ecdeb5171b8,26,49),(0x84ded54362364,26,51),(0x73a21425f9ffc,27,59),(0xb21f2f8ab60c2,31,49),(0xaeb17d299d5b0,31,51),(0x95dfeb04d934a,31,53),(0x2b06699e18a2c,31,56),(0x2b06699e18a2c,31,57),(0x6906905252664,31,59),(0x1d736ac3fb622,32,38),(0xd4c325044e6a,32,39),(0xda57155092c8,32,40),(0xfa21460227bb4,32,48),(0x31e13d5db09390,32,51),(0x136cd68f05ec0,32,54),(0x120653c86f31e4,33,51),(0xada2dbe055ac,35,41),(0x62af025b5d88,35,42),(0xe5c3193d5c832,35,50),(0x19dbb82cfce8e,38,59),(0x619ced36ac6d,39,56),(0x1aba01462bb76,39,59),(0x29d58a3c00c1,40,56),(0x1aba01462bb76,40,59),(0x2f4c15e0bde1bc,44,44),(0x37209afc2d081d,45,54),(0xc6bca142d9,49,57),(0x6d1f9ce69fcd82,51,59),(0x18f6b5289836df,53,59),(0x26c9f7b95dff92,54,56),(0x18f6b5289836df,54,59),(0x57278aa7ac3cc,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2138 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2138

namespace W113Vega13.C00.N2139
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2139
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2139.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1f4d8825f30e,0x1001210111000,[.raw 2 0x1f7757f 32 0x12e0207041e391e383c331e321e303c2f012a16210c200c1b18150c0e01eb19]⟩,⟨2,0x622cbbfc9f68,0x1001210110000,[.raw 2 0x1f775ff 34 0x53b05360535053302190418040e0a0f0a3905380530052f0221021f041602121911]⟩,⟨2,0xa672d4d04daa,0x2000100111000,[.raw 2 0x3fdf57f 22 0x13b02022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x150545cc8ac88,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b02053b053605350534021f060e020d0a030a11]⟩,⟨2,0xd8e85ea43db8,0x2000100111100,[.raw 2 0x3fdf55f 21 0x12c02053b053605350534021f060e020d0a030a11]⟩,⟨2,0xca635507ebcc,0x110101001120,[.raw 2 0x35ddf5f 30 0x139021e3a1e371e361e351e345a3301292e1a30190c180c0f180d01eb19]⟩,⟨2,0x397f735a3b0,0x1001010200110,[.raw 2 0x1f77fd7 29 0x1370201e13401e133012a1d286e21028e20501f0a1e641a5a1905bc15]⟩,⟨2,0x663ec06bbb9a,0x110201000111,[.raw 2 0x35fdfd5 32 0x1e391e383c331e321e303c2f012a16210c200c1b18150c0e01eb19012e020704]⟩,⟨2,0x40d0d5aa26,0x1001210110001,[.raw 2 0x1f775fd 21 0xa3a2333193202280a1b061a0e190e183c11013902]⟩,⟨2,0x687f3dc53432,0x2111011000011,[.raw 2 0x3575ff5 21 0x53b053605350534021f060e020d0a030a11012c02]⟩,⟨2,0xbf7e80cd13f6,0x1001010101120,[.raw 2 0x1f7775f 26 0x1370203041e361e351e331e323c3001292e210c19180d01af13]⟩,⟨2,0x1bb590f04f5e,0x1001010200111,[.raw 2 0x1f77fd5 51 0x3c3a3c3705341e33192f012a021f0a1908160215731501a03b7d394b364b351930032801c8234020141f0e1e221c360d038b19]⟩,⟨2,0x7e967d3f6b9a,0x110101210001,[.raw 2 0x35dddfd 31 0x283a233828365a330532012902282420021b14191015020d7d190137020304]⟩,⟨2,0x764ccb2dd2d2,0x1211011000011,[.raw 2 0x1d75ff5 21 0x53b053605350534021f060e020d0a030a11012b02]⟩,⟨2,0x306c838653ae,0x200101111000,[.raw 2 0x3fdd57f 19 0x13602030405330531021a0218040e020d0a0d]⟩,⟨2,0x9c104a15f60c,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x5d10f3faca68,0x1001010210011,[.raw 2 0x1f77df5 32 0x1e3a1e371e361e351e345a3301292e1a30190c180c0f180d01eb190131020604]⟩,⟨2,0xe203cdf2c7c4,0x1001010200011,[.raw 2 0x1f77ff5 24 0x134020704012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2139.length) := [(0x15422af42805c,3,13),(0x18c05653f60cc,3,26),(0x52aa71c23e86,3,38),(0x4a7ca3061278,4,40),(0x37fd5ef850424,7,22),(0x10e85f9f57fc4,13,13),(0xfc7f63547bb4,13,14),(0x8d589442400,13,22),(0x339cda945eec,13,23),(0x459d04bff58c,13,31),(0x1d604213c184,13,40),(0xae088bdfe5de,13,52),(0x7932f99a5cc2,13,57),(0x1b03b5560aefc,14,26),(0xb0aeb952d00,14,43),(0xf7055950ad9c,14,51),(0x347fc8feab40,21,32),(0x118261c10349c,21,35),(0x1060283c2fb34,22,31),(0x118261c10349c,22,35),(0xb0aeb952d00,22,55),(0x1eb599aa66e1,24,39),(0x9c37813da2d,24,40),(0x188006b0c677,24,42),(0x2765f77ad5b43,24,53),(0x1532e7007f9a7,24,54),(0x2765f77ad5b43,24,59),(0x1b92d4d43fc08,25,29),(0xb0aeb952d00,25,53),(0x879c8986c5e4,26,26),(0x3c4e5f2729e6c,26,35),(0x118261c10349c,26,43),(0x459fc2cbf2314,26,59),(0xb0aeb952d00,31,49),(0x1ebf9baeb004,32,40),(0x7b1be0418d6,32,42),(0x1a6707e220dbc,32,49),(0xc5fb5b594b02,32,53),(0x256560250febe,32,54),(0xc5fb5b594b02,32,59),(0x832d37b7a268,33,43),(0xe50b037402d6,33,47),(0x3c0b91ddd26ac,33,51),(0x39d06966d28,33,54),(0x295e899a2c3e8,33,57),(0x286b1c56875e,35,42),(0x4ea32fcc8730,38,57),(0x199a984d038,39,56),(0x42c62448d754,40,56),(0x1b9b4cf4f080,45,54),(0x116e5015c3c,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2139 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2139

namespace W113Vega13.C00.N2140
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2140
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2140.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x24ad3e0ea9a6,0x110201000111,[.raw 2 0x35fdfd5 47 0xf3a0f391e382d330f322d2f012a10210620061b1215060e01a019193a0a3301280a23061a04191418020d1e032813]⟩,⟨2,0xdf7df6ce1a4,0x1001210111000,[.raw 2 0x1f7757f 47 0x193a0a3301280a23061a04191418020d1e0328130f3a0f391e382d330f322d2f012a10210620061b1215060e01a019]⟩,⟨2,0x4d0897bf684,0x110101001120,[.raw 2 0x35ddf5f 27 0x13902643732350196333232322b012904285a1a5019280d02f715]⟩,⟨2,0x4a9056ea7ffa,0x200100111100,[.raw 2 0x3fdf55f 24 0x12b02323a32377d3407280327321f460e640d640303a913]⟩,⟨2,0x3e2575aa8b8c,0x2000100111100,[.raw 2 0x3fdf55f 24 0x12c02323a32377d3407280327321f460e640d640303a913]⟩,⟨2,0x35e267b00ac,0x200101111000,[.raw 2 0x3fdd57f 19 0x1360203040533052b02180216040e020d0a0d]⟩,⟨2,0x17a263369e4a,0x110101210000,[.raw 2 0x35dddff 49 0x643a01c8366435643364320129042864236e2028153c0d03db176e3401276e23361f2a1a2c180a160a12160e3c0301d715]⟩,⟨2,0x10c354778ee0,0x2111011000011,[.raw 2 0x3575ff5 24 0x323a32377d3407280327321f460e640d640303a913012c02]⟩,⟨2,0x2950f3d4e6e0,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x1432b2367c22,0x110101001020,[.raw 2 0x35ddf7f 24 0x13a020304413201293c230a221a1b321a02190e0d018211]⟩,⟨2,0x96d9214a09c,0x110201000010,[.raw 2 0x35fdff7 26 0x13a0202de3801af33102a0928142101e61a01e618461705ee11]⟩,⟨2,0x9aa83c9bca6,0x1001210110001,[.raw 2 0x1f775fd 27 0x53819330a3201280a23041b021a0a190e18020e0a002317013902]⟩,⟨2,0x1403fbc71b82,0x1001010200111,[.raw 2 0x1f77fd5 31 0x137020004323a05350533052c052b02280a2318200e1a0419020d1e034619]⟩,⟨2,0x50fdb074e06,0x1211011000011,[.raw 2 0x1d75ff5 24 0x323a32377d3407280327321f460e640d640303a913012b02]⟩,⟨2,0x1cf33b7c164,0x1211010000111,[.raw 2 0x1d77fd5 19 0x533052b02180216040e020d0a0d0136020304]⟩,⟨2,0x7db5011fb42,0x1001010101021,[.raw 2 0x1f7777d 16 0x1340207020306013a01380137020408]⟩,⟨2,0x35dde19aec88,0x1001010200011,[.raw 2 0x1f77ff5 24 0x134020704012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2140.length) := [(0x1f6f32f796538,3,13),(0xe26bca04038,3,38),(0x81372e9e476,3,39),(0x173d6481a156,4,40),(0x4051f5c7d300,13,13),(0x1807eb937ec4,13,14),(0xd1c655d2cd8,13,23),(0x50fdfff08a4,13,31),(0x3284f0f3f14,13,40),(0xca7affd959a,13,52),(0x381c0490eec8,14,14),(0x119e5252c914,14,26),(0xa8415dbbd40,14,33),(0x418dfad1e038,14,51),(0x15e04b15958c,16,26),(0x344e7474a08,17,26),(0x344e7474a08,20,24),(0x105884647228,21,35),(0x2f44c66d3c94,22,31),(0x17332c6dd71c,24,24),(0xfe64d51563e,24,38),(0x284dd49c0d4,24,39),(0x880a0a8d1f8,24,40),(0x479c924dbd2,24,42),(0xadd3f1bea5a,24,49),(0x848eae3f3ce,24,58),(0x2ba65efdb9cc,25,29),(0x1b7af835995c,25,35),(0x366f31c45aa0,26,44),(0x37907c1a83be,26,52),(0x15a35926f720,26,57),(0x358212346ac,32,38),(0x1a191a5193e,32,40),(0x36b0bbb5f5de,32,49),(0x82c42323914,32,54),(0x45ac5b05ae0e,33,43),(0x285352d93050,33,47),(0x3250d1908cca,33,51),(0xdf3fd46a383c,33,58),(0x278fa0d9df30,35,38),(0x52521d225b2,35,39),(0x11aff777bb5a,35,41),(0x2f1515e82f2,35,42),(0x29d68bda3f8c,38,58),(0xfbf50d35bca,39,56),(0x194b5bc28a6b,40,56),(0x63fb7faf1b1,41,58),(0x7fe94792b16,42,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t2140 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2140

namespace W113Vega13.C00.N2141
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2141.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xa726a345bc,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12e02053305320220061f041b0419020f020e1411]⟩,⟨2,0xb12973f6ffe,0x1001010210001,[.raw 2 0x1f77dfd 20 0x13902373403271e211e201e1e0816081301960f]⟩,⟨2,0x8a8e1bdc5a6,0x1001010110002,[.raw 2 0x1f775ff 17 0x139020534052e02210220041f020e0a0d]⟩,⟨2,0x72d0b868d8a,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110134020704]⟩,⟨2,0x1a474508d8e,0x1001210110100,[.raw 2 0x1f775df 33 0x1af3901af3703c2320b290426462001b41b281a02c018460d08b3150130020304]⟩,⟨2,0x9d8f380756c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x4ad3329f5f0,0x1001010110120,[.raw 2 0x1f775df 10 0x1370204040130020304]⟩,⟨2,0x1bcfa437d52,0x110101001112,[.raw 2 0x35ddf57 17 0x534052e02210220041f020e0a0d013902]⟩,⟨2,0x30f32c85c72,0x110201000111,[.raw 2 0x35fdfd5 23 0x53205310a30052f0421021b0215020e1911012e020704]⟩,⟨2,0x6aa146f4862,0x110211000111,[.raw 2 0x35f5fd5 21 0x53305320220061f041b0419020f020e1411012e02]⟩,⟨2,0x7513b128e1e,0x1201011010011,[.raw 2 0x1f75df5 19 0x539053705360a2f0218080d1e030f0f013102]⟩,⟨2,0xa726a345bc,0x1211010000111,[.raw 2 0x1d77fd5 19 0x533052b02180216040e020d0a0d0136020304]⟩,⟨2,0x3669334990a,0x200101111000,[.raw 2 0x3fdd57f 19 0x1360203040533052b02180216040e020d0a0d]⟩,⟨2,0x776e26bc31a,0x210100101100,[.raw 2 0x3ddf75f 19 0x131020539053705360a2f0218080d1e030f0f]⟩,⟨2,0xdfc0b8922,0x110101201110,[.raw 2 0x35ddf57 20 0x373403271e211e201e1e0816081301960f013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2141.length) := [(0x3e4797daa2b0,3,13),(0x2efa3d86f360,3,15),(0x12d2683d15b0,3,21),(0xaf931efe770,3,26),(0x9b2a2e67cb60,3,33),(0x6fe08200d34,3,38),(0x1ede544b4cf8,4,14),(0xd4762354632,4,38),(0x1292cd7a9e2e,6,53),(0x688e64c95d0,7,14),(0x388a4ac0e74,7,53),(0x1e00061a4478,9,13),(0x2e6061620e44,13,14),(0x77e7161abe2,13,45),(0x46f290b3e1e6,13,46),(0x3ff8e9510938,13,52),(0x33885ea3ba3c,13,56),(0x11204d9ffdc0,14,24),(0x263125d16348,14,31),(0xefce2c357c4,14,43),(0x205c07547d28,14,44),(0xd55cf4521f8,14,50),(0xefce2c357c4,14,53),(0xb10479cc0a4,14,55),(0x18607051c3ca,16,55),(0x969341e8ad8,22,55),(0x527ee4feb2c,24,24),(0x92cecbcc3c,24,38),(0x13db5ef990e,24,39),(0x203559d6dbe,24,40),(0xfb4f0c92520,24,44),(0x1de8541abe72,24,46),(0xb356746feb8,24,51),(0x3da17a1eab6e,24,52),(0x3b065cf7fd8,25,57),(0x969341e8ad8,26,43),(0x1d0363ef2e18,26,44),(0x57c98f7f3b8,26,51),(0x71f8eb8a254,26,52),(0xb1d3d899440,26,57),(0x20df317773c0,29,45),(0x3e53f077e20,29,57),(0x202a43bb70dc,31,53),(0x16afaf8be96,31,55),(0x348cf803188,32,32),(0x3b6beebea76,32,38),(0xfb4f0c92520,32,44),(0x1d2f5cfcb1b2,32,45),(0xb284615e2f2,32,46),(0x2c1bba290340,32,51),(0x2c37741125ba,32,52),(0x848a2a5bc8,33,38),(0x586291dac54,33,43),(0x2290c15e8d04,33,44),(0x22de09d1464c,33,51),(0x113ae67f39b0,33,54),(0x1560476353f,39,55),(0x437c6a41bc,40,57),(0x94966bd4f17,43,45),(0xc073d00de85,44,56),(0x94966bd4f17,45,45),(0x688de50547f,49,55),(0x43698ee62e7d,51,56),(0x1a871f583e4e,52,57),(0x1787024c5b1c,53,57),(0x94966bd4f17,54,56),(0x1cdf1bb3d2fd,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t2141 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2141

namespace W113Vega13.C00.N2142
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2142
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2142.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x17dda8be2b,0x1001210110000,[.raw 2 0x1f775ff 34 0x538053605350533053204180217020e020d0f130534052e02210220041f020e0a0d]⟩,⟨2,0x35143a0f9,0x1001210111000,[.raw 2 0x1f7757f 47 0x32380536193505332d2e192c142b0128121f18180a17140d140301821b053205310a30052f0421021b0215020e1911]⟩,⟨2,0x4c7726e198,0x200100111100,[.raw 2 0x3fdf55f 24 0x12b0219383234193003280227141f280e320d320301e113]⟩,⟨2,0x5a51aefae6,0x2000100111100,[.raw 2 0x3fdf55f 24 0x12c0219383234193003280227141f280e320d320301e113]⟩,⟨2,0x22448000dc,0x110201000111,[.raw 2 0x35fdfd5 47 0x53205310a30052f0421021b0215020e191132380536193505332d2e192c142b0128121f18180a17140d140301821b]⟩,⟨2,0xefb9f35df,0x1001010101120,[.raw 2 0x1f7775f 26 0x1370203041e361e351e331e323c3001292e210c19180d01af13]⟩,⟨2,0xdb5b296cb,0x1001010200111,[.raw 2 0x1f77fd5 33 0x1370200040f38053605350f330a2d052c012802211420041f0219040d2803321b]⟩,⟨2,0x11f14b51fb,0x2111011000011,[.raw 2 0x3575ff5 24 0x19383234193003280227141f280e320d320301e113012c02]⟩,⟨2,0x31deb93f6,0x110101011021,[.raw 2 0x35ddd7d 29 0xf38053605350f330a2d052c01281621041f0219040d28033219013702]⟩,⟨2,0xac0067aaf,0x1211011000011,[.raw 2 0x1d75ff5 24 0x19383234193003280227141f280e320d320301e113012b02]⟩,⟨2,0x2905d75086,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0xa646ef5d2,0x1001010101020,[.raw 2 0x1f7777f 28 0x1380203043c337332022a5a212e202e1b161a1819020e2c0d029d15]⟩,⟨2,0x3cea5f018c,0x1001010200011,[.raw 2 0x1f77ff5 24 0x138020004012a012901280127012614214620141a01af11]⟩,⟨2,0x1261317f8b,0x1001010210011,[.raw 2 0x1f77df5 29 0x6437323632350196333232012904286e1a3c19280d02f7150131020604]⟩,⟨2,0xe00f1e600,0x110101001021,[.raw 2 0x35ddf7d 10 0x1300203040137020404]⟩,⟨2,0xd6e2e641a,0x110101211000,[.raw 2 0x35ddd7f 33 0xf38053605350f330a2d052c012802211420041f0219040d2803321b0137020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2142.length) := [(0xed358b4c5,2,39),(0x231a46f7ea8,3,13),(0x317bb9fa76,3,14),(0xbabd03f6ba,3,26),(0x383bfd9166,3,31),(0x5c4eacbe8a,3,33),(0x25d33da114,3,38),(0x9fdfe1bed,3,40),(0x12523d8466,4,40),(0x79742e4e04,7,22),(0x55a4980cfc,13,13),(0x301518c16,13,40),(0x94aa256fe,13,45),(0x2ef15b3a68,13,52),(0x2cf0284034,14,14),(0x1bb34287c6,14,26),(0xb3f32b6ae,14,31),(0x129544adfc,14,49),(0x73cc4ae2c9,14,56),(0x1d60bfcd54,18,33),(0x211833f020,22,31),(0x129544adfc,22,35),(0x197769ab3,24,38),(0x6dc4c9a3e,24,39),(0x96e067e94,24,40),(0x1c1dfec8b3,24,46),(0x5d5e81fb5d,24,50),(0x94aa256fe,24,51),(0x5d5e81fb5d,24,53),(0x5413dfa45f,24,54),(0x18c82a49dd,24,56),(0x3962a39954,25,29),(0x4709cfcd6c,26,31),(0x306e451034,26,35),(0x19a8579b9,26,40),(0x94aa256fe,26,43),(0x8f7698ff52,26,44),(0xcdb6864a41,26,52),(0xb375f2fcdc,26,56),(0x12218d16a6,31,33),(0x2bd99a6b5e,32,32),(0x2793e0895,32,38),(0x6111b6ef2,32,39),(0x3ef90860a,32,40),(0x16274edac6,32,46),(0x94aa256fe,32,49),(0x5f6afeded,32,52),(0x94aa256fe,32,54),(0x5618595b23,32,56),(0x98c13b5650,33,51),(0x21fee27ec9,33,56),(0x11e1ca4fa2,35,40)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2142 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2142

namespace W113Vega13.C00.N2145
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2145.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4678473ce3678e9cf0e3c2,0x1000210111100,[.raw 2 0x1ff755f 10 0x12c0207040130020904]⟩,⟨2,0x307b4e54161243fac7bc3a,0x1000200111100,[.raw 2 0x1fff55f 25 0x12c020f32193005250a22021d061b02190818020d0a072315]⟩,⟨2,0x4f78d699108fd7a3b14646,0x1000100211100,[.raw 2 0x1fdfd5f 15 0x12c0205320f31021b0619020d0a0b]⟩,⟨2,0xa14f5a6b87565d2e2542,0x111201000011,[.raw 2 0x357dff5 10 0x130020904012c020704]⟩,⟨2,0x19bf60219d052b6093af52,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x22283eb44d65ea5f71e6f4,0x110201000111,[.raw 2 0x35fdfd5 10 0x130020204012e020704]⟩,⟨2,0xa76800b6487e97dc2ebec,0x111211000011,[.raw 2 0x3575ff5 25 0xf32193005250a22021d061b02190818020d0a072315012c02]⟩,⟨2,0x321d6e08a1a22ba9fdc76,0x111011002011,[.raw 2 0x3575ff5 6 0x13202012c02]⟩,⟨2,0x16a5005921031727812e88,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e0207040130020204]⟩,⟨2,0x34c528cc6cd6e88227d4e8,0x1001010111102,[.raw 2 0x1f7755f 6 0x13302013002]⟩,⟨2,0xf7a1a82e7fb0a5b893450,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2145.length) := [(0x9b5aeba472d03c17614140,3,25),(0x11a76d754a7687bfcbae8c,4,40),(0xb60f7da8178ae11af9b45e0,4,46),(0xf80cffda31722c25a7222,4,48),(0x4ce2d7dfe561fe2e340494,4,50),(0x198d975fae009b4d6683a4,10,43),(0x14fd64f7dc52379f64a4be,10,47),(0x4d4dd681fbd55a68b5163cc,12,52),(0x9b5ccce98e2c1af3272b4,13,13),(0x19f1c6bb0e959bb38741318,13,35),(0xc557f09b38ee744886f1e,13,44),(0xd4365064b259cdb5f04156,13,46),(0x32d101af42273fbcfc9a80,14,26),(0x36a453b612e60b8371a90,14,43),(0x3aea7ea7594ed5cf64df5a,14,45),(0x6397b54aa3630a294ac0ec,14,49),(0x169d1f41e957d93559a0d8,15,45),(0x7bbe9cd6275ea597920c,16,22),(0x628722cc49dcd4800f8e4,16,32),(0x1e5b07e8590ec0b3c6cda8,16,35),(0x8a3633aabc59109d381c44,16,52),(0x8e0599282c9f54738f13b0,19,35),(0x2a00a43f9c59c278032944,20,35),(0x2d82e5ffb71762b95ae224,21,24),(0x327c8495164261acf849c,21,45),(0x4348269dc35644e0ac0916,21,50),(0x2d1825b7aa63837ad54e8,22,26),(0x10b086a62c01cf3b2340f30,22,35),(0x266aea31cf60927686177c,22,43),(0xdfec6e965fbca7c787b38,22,45),(0x3d5c4bc04e54f257b0bb88,22,47),(0x9a0d1fccb892c861ecf46,22,52),(0x3bdabe491714ebb9f66dc,23,24),(0x80404d3e0a2f07dad0c9e4,23,35),(0xe2f94e782a674b9072c12,24,39),(0x7c2832db24b5019e9be56,24,40),(0x42c193304588cae7d1aa2c,24,46),(0x1b3c1e1cbe5b551e2ce1b68,24,48),(0x87418e7de2375564a9e518,24,49),(0x13c0ca683dec3c43d9165be,24,50),(0x4de8d0f5a401f31b9af5c2,25,50),(0x149aab2ec23790c0541f36,25,51),(0x29ba84bc22c5ab2e027916,25,52),(0x25da1c73eef1e4b25ea544,26,35),(0x3939615a95e91831431d8,27,50),(0xb20db17985ce8d770278,29,39),(0x2d87b46bf2ecaa7245b57b8,29,48),(0x10eba327f4a58364bf5e8e,29,49),(0x9920223252be0001dc315e,29,50),(0x182ce09d76897edc3f0e4e,31,45),(0x2f39326dac227320ee74,32,39),(0x6160eaef8564d0de44f5e4,32,46),(0x368ae6b11e03ccfa63be32,32,47),(0x34d71a8fa2986a981abe24,32,48),(0x53f9fb7368bc97c036ad46,32,50),(0x2a400e002a8f9f1d73e2858,33,35),(0xc6a06b1948cfb749b01e4,33,45),(0xc5f291ac14d84bf4f16796,33,50),(0x2941b565cf208279fcb90a,35,39),(0x206e543f97eae41ceb2b84,35,40),(0x185e8861d2361822a8c5de,35,41),(0x744b8a2016b2eb8e492fc,35,42),(0x38635cdfd543f11c2c223,39,51),(0xc03698f64343f638721a,39,52),(0x695adedadffc1ffeb04e1,40,52),(0x123bb243dbe5caec82b6,42,45),(0x446f444604f2e88df9da34,43,46),(0x18d52633b32ed7794fcab6,43,49),(0x1e6da44ca04864ac916d78d,44,44),(0x40af03b20455e7705e7769,45,47),(0x4d8f06f7f1926708623e95,45,49),(0x48684541bd6d8278795dda,46,51),(0x2439514bbe57b3828dffc7,48,51),(0x3b66ca5cd5fa1fe12c30b49,48,52),(0xa2553a7c38d01a1ce42daa,49,49),(0x9323b6fa2c3efb5708a0db,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3b933b4d35ae4a810fd9ec,![0,0,1,-1,-1,1,0,0,1,2,-3,0,-4]),(0x16b97f649afa3eb831c0,![22,-8,-40,20,22,5,1,-11,5,-9,1,-2,-22]),(0xf29cb8f52e37c58c264bc,![0,1,0,-3,-3,2,-1,0,2,4,2,-4,-4]),(0xe3fba4cbaf8c4c431bf0,![2,-15,25,29,-14,-2,-17,40,-2,-2,7,4,-6])]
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
theorem conclusion : AffineWireTree.Solves t2145 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2145

namespace W113Vega13.C00.N2150
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2150
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2150.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x5901e,0x1000200111100,[.raw 2 0x1fff55f 19 0x12c0205341e321e3001290c1b0a180a073c0f]⟩,⟨2,83529,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013102]⟩,⟨2,72011,0x111211000011,[.raw 2 0x3575ff5 19 0x5341e321e3001290c1b0a180a073c0f012c02]⟩,⟨2,0x1a629,0x1001210111000,[.raw 2 0x1f7757f 23 0x12e020704053505310a300a2f0421021b0215020e1e11]⟩,⟨2,0x26c88,0x1001010111102,[.raw 2 0x1f7755f 6 0x13302013002]⟩,⟨2,22392,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,59218,0x110101000012,[.raw 2 0x35ddff7 6 0x13002013302]⟩,⟨2,0x19aa2,0x110201000111,[.raw 2 0x35fdfd5 23 0x53505310a300a2f0421021b0215020e1e11012e020704]⟩,⟨2,26227,0x111201000011,[.raw 2 0x357dff5 27 0x5340a3205310a30052f0a2e041d021b0215020e1915012c020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2150.length) := [(1062,0,0),(1827,0,1),(1029,0,2),(627,0,3),(1127,0,4),(906,0,5),(1356,0,6),(713,0,7),(723,0,8),(889,0,9),(528,0,10),(209,0,11),(1130,0,12),(1076,1,1),(1898,1,2),(1162,1,3),(710,1,4),(653,1,5),(983,1,6),(928,1,7),(568,1,8),(352,1,9),(425,1,10),(852,1,11),(1277,1,12),(1323,2,2),(1622,2,3),(90,2,4),(819,2,5),(558,2,6),(1408,2,7),(838,2,8),(9,2,9),(519,2,10),(1320,2,11),(1015,2,12),(863,3,3),(962,3,4),(621,3,5),(438,3,6),(1106,3,7),(658,3,8),(467,3,9),(1153,3,10),(1792,3,11),(1627,3,12),(0x10026a,3,13),(0xec17c,3,43),(0x3f4f8,3,54),(972,4,4),(672,4,5),(961,4,6),(432,4,7),(625,4,8),(1234,4,9),(1371,4,10),(1178,4,11),(1857,4,12),(0x5eac3c,4,35),(34713,4,40),(0x853b80,4,48),(0x63c14d,4,52),(750,5,5),(1303,5,6),(1251,5,7),(1537,5,8),(1328,5,9),(961,5,10),(528,5,11),(123,5,12),(808,6,6),(921,6,7),(1368,6,8),(1383,6,9),(870,6,10),(341,6,11),(462,6,12),(42716,6,53),(698,7,7),(1299,7,8),(940,7,9),(1016,7,10),(1065,7,11),(475,7,12),(0xba6e2,7,22),(0xe48a2,7,24),(0x4b160,7,32),(0x1ef805,7,50),(0x189178,7,54),(0x5575d,7,56),(798,8,8),(1387,8,9),(1021,8,10),(586,8,11),(165,8,12),(874,9,9),(1263,9,10),(712,9,11),(471,9,12),(744,10,10),(1485,10,11),(1197,10,12),(0x747aa,10,25),(0x9b73a,10,35),(0x79ce7,10,47),(0xaaf00,10,48),(1147,11,11),(1888,11,12),(1211,12,12),(68712,12,32),(0x6d2bd8,12,35),(0x1ed13,12,55),(0x1cccd,13,24),(3137,13,32),(0xa93cb,13,44),(44476,13,47),(13272,13,54),(0x1bf6f,13,56),(0x218e4,14,26),(74391,14,35),(0x24894,14,44),(0x21bfd,14,45),(0x22e05,15,35),(0x35faf,15,50),(0x1cf81,15,56),(0x19099,16,56),(0x48c8a,17,35),(2651,22,39),(0x30ee7,22,49),(11644,23,53),(12214,24,49),(0x6003e,24,50),(0x297f2,24,52),(9883,25,29),(0x2edbd,25,45),(0x16db6d,25,50),(99887,25,55),(0x13475e,26,35),(6096,26,38),(56484,26,49),(17752,26,50),(0x4c30d,27,35),(33258,27,45),(0x30b53,27,50),(0x53f06,29,50),(0x46716,32,44),(0x7d4ec,32,50),(0x4fa98,33,35),(4768,33,39),(0xc1283,33,50),(61941,35,38),(0x3be13,35,51),(0x4340a,35,54),(1648,39,53),(8323,40,55),(0x2b5f2,43,44),(0x2c8498,44,44),(0x25e32,44,49),(0x1b361d,44,56),(0x25e6e,45,51),(0x25302,45,54),(37426,45,55),(76834,46,54),(0xca586,46,56),(0xaf1c3,48,55),(0x51e6b,50,51),(0x3f03d,50,53),(49906,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(354,![11,-8,-15,-26,-12,24,24,6,24,18,-7,-38,-40]),(2158,![0,4,-6,-40,-16,10,20,-6,10,21,-21,-8,-29]),(1365,![9,26,40,8,-26,0,-3,10,0,-22,-17,-5,-8]),(2314,![40,25,-10,-11,23,-16,13,-24,-16,-8,-15,-20,22]),(38126,![1,-1,0,1,0,0,-3,4,0,4,-3,-2,1])]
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
theorem conclusion : AffineWireTree.Solves t2150 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2150

namespace W113Vega13.C00.N2151
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2151
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2151.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xe633cfaf1570259365e,0x1000200111100,[.raw 2 0x1fff55f 29 0x12c0201c8387d320229052805270326321f321d641b5019321803f417]⟩,⟨2,0x14a4c72a9ff8f9dc5072,0x110201000111,[.raw 2 0x35fdfd5 23 0x53505310a300a2f0421021b0215020e1e11012e020704]⟩,⟨2,0x8064885bf684668a0fc,0x1001200111000,[.raw 2 0x1f7f57f 27 0x12e0219387d377d35042a012601c81f321b3c190a0e280d03f415]⟩,⟨2,0x4531870a55829ec80d6,0x1001210111000,[.raw 2 0x1f7757f 23 0x12e020704053505310a300a2f0421021b0215020e1e11]⟩,⟨2,0x100ea02fbff5f1c1c0ec,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x677660b80055d929038,0x111211000011,[.raw 2 0x3575ff5 29 0x1c8387d320229052805270326321f321d641b5019321803f417012c02]⟩,⟨2,0x788279c717c9d25bd02,0x1001010210011,[.raw 2 0x1f77df5 19 0x5380a22021a04190218020d0f0d0131020604]⟩,⟨2,0x1a46eb0862f2511a428,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013102]⟩,⟨2,0x3de226c58f84fa50580,0x1211011001011,[.raw 2 0x1d75f75 8 0x132020c04013702]⟩,⟨2,0x11ed536a480ae920012c,0x110101201100,[.raw 2 0x35ddf5f 19 0x13102060405380a22021a04190218020d0f0d]⟩,⟨2,0x2336a59d2a5780c9b1e,0x1001010111102,[.raw 2 0x1f7755f 6 0x13302013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2151.length) := [(0x3b05b943c95ec009ac74,2,14),(0x311421021c9ae9cb56926,2,56),(0xf2906f35def5fd48d848,3,14),(0x9cc869edef0797668050,3,32),(0xbb1a6d8baaa961f80c8,4,21),(0x1865fd5ba6c00c46722,4,39),(0x1d3c211dd2aa774ec1f4,4,47),(0xee8a845064ee02f942de,4,48),(0x35e3c79238cc54b32172,4,49),(0xf06e314a35fb5e256a6,4,52),(0x52b757378437225ce4fc,6,13),(0x675754ae79e8c42bd930,7,22),(0x7fa63c4fa424e566b2f4,7,54),(0x32d29fdca05171bdfeae,13,45),(0x1a1722e17f5e6a897ca4,13,49),(0x478af2afa3fa2517132a,13,54),(0x47dadb5bc6a343c25b8,14,14),(0x3364188c7c4cc0cf740,14,22),(0x2b7d09ca6b5d2fa10788,14,24),(0x227031dcabed52a6568,14,26),(0x1fa972e488f3d6edf8,14,32),(0x38870293f7ce01e010ec,14,35),(0x807a3d5f36bfe206a20,14,43),(0x24b812da0e5ed8cfc736,14,44),(0x3f0859da0c0b871f6476,15,50),(0x12ee032ea050e46da7d8,21,35),(0x30b8ec2b413204aa0654,22,35),(0x10bcf3eb7d7e542cd204,24,24),(0xace5f8e375150c3bbc20,24,35),(0x571e4fafc6473fafdea,24,38),(0x8ab792ea1ca8d8946b2,24,44),(0x18c9d7c2bb8af4b99ab2,24,45),(0x1e4652223782d3e65d0,25,25),(0x25f1037094e7fa45798,25,45),(0x2e116b3d534944e73bdc,25,50),(0x1f9bf508de6fb2105a22,25,56),(0x4103bde53367f293650,26,35),(0x4acdac4d03fcab874bf6,26,44),(0x17b766406df49e884d4,27,35),(0x86ccd8962733f35303c,29,45),(0xffddb9a1ba037bf43ea,30,50),(0x5fb4222bf08314c6ea,31,50),(0x2b89d7b0eb36863ec20,32,35),(0x2aa23e86e9bd39aa3a,32,39),(0x21722b2898ef1e61226,32,40),(0x3c1aac63fdf16aa3678e,32,44),(0xd047a65ccc509de506c,32,45),(0x173ffa1fcaa29e66c700,32,48),(0x1c37468a574cf33b9ed8,32,49),(0x878945fe4cafe451dac,32,56),(0x3e98e1b8352a47a6c5d0,33,35),(0x1cb9aa339b72515c0572,33,50),(0x18989dd96105a527753e,33,56),(0x5f493345bfb9fce78dc,35,39),(0xa9215660b3c746bb336e,35,47),(0xa6131ee9047cd59d66fc,35,54),(0xba8e532a8b4f25a31d,40,45),(0x9c3d96f279bc560b5,42,50),(0x12af6ef99a041a64e07fd,44,44),(0x3f5251b2cdd2432363f,44,54),(0x493bc6eadb403a69285,45,46),(0x2a6d93ecc244ff945a6,45,52),(0x5218017488ab8f072850,45,54),(0x3b6edc808dd15c2e2391,47,50),(0x3d045c774452da6ec680,50,53),(0x1957ff6b6817e40a2ef,50,55),(0x32274543ec4bb80dee27,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa6a76fa2ec770acaf0c,![1,-4,-4,2,3,0,0,-1,0,0,1,1,1]),(0x21f4bf21d77e7c862940,![2,0,-2,3,1,0,-4,2,0,3,-3,-3,1]),(0x9de982b684e2f626d8,![1,0,-1,-3,0,1,3,-1,1,3,-2,-2,-4]),(0x1efd1064f722f6c480,![6,1,-6,-28,1,13,25,-8,12,27,-22,-22,-40]),(0x162633c3efde6cb4410,![3,4,4,1,-4,1,-2,0,0,-3,-2,-2,-2])]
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
theorem conclusion : AffineWireTree.Solves t2151 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2151

namespace W113Vega13.C00.N2153
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2153
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2153.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x82b619e1fa3aab6,0x1000210111100,[.raw 2 0x1ff755f 35 0x12c0207043c3701af34783241316e30732f0227441d141c161b14160215160e038b1b]⟩,⟨2,0x74ace39dee0b23a,0x1000200111100,[.raw 2 0x1fff55f 19 0x12c0205341e321e3001290c1b0a180a073c0f]⟩,⟨2,0x9ae2106fdf22690,0x100200111100,[.raw 2 0x37ff55f 27 0x12b025a371e3505347830012a0c1b0c192e18020e0a0d0a077817]⟩,⟨2,0x3a5bff3caec4e4c,0x1002100110100,[.raw 2 0x1fdf5df 8 0x134020204013202]⟩,⟨2,0x14a3ac7bdc8b60ae,0x110100201100,[.raw 2 0x35dff5f 22 0x13102012a01290128012701261421141a461901af11]⟩,⟨2,0x72765072d2f87aa,0x110201000111,[.raw 2 0x35fdfd5 23 0x53505310a300a2f0421021b0215020e1e11012e020704]⟩,⟨2,0x3940bfe5d9e956c,0x1001010111102,[.raw 2 0x1f7755f 6 0x13302013002]⟩,⟨2,0x332918cff1f93f2,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013102]⟩,⟨2,0x2fd112cd9cee2e4,0x1020100110100,[.raw 2 0x1fdf5df 6 0x13502013202]⟩,⟨2,0xef28777ca60f4de,0x110102011100,[.raw 2 0x35dfd5f 14 0x1380201370134012f022302070a]⟩,⟨2,0x883f86f5193137a,0x1001210111000,[.raw 2 0x1f7757f 23 0x12e020704053505310a300a2f0421021b0215020e1e11]⟩,⟨2,0xd017ed43e01f3a,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0xc638c509b97b922,0x110101000012,[.raw 2 0x35ddff7 6 0x13002013302]⟩,⟨2,0x24fadb0d5fe7534,0x100101210100,[.raw 2 0x37ddddf 16 0x1380134012f022302070a0137022204]⟩,⟨2,0x51fd95dcf57ae90,0x110211000111,[.raw 2 0x35f5fd5 25 0xa3505300a2f0a23081f061b0219020f020d14072315012e02]⟩,⟨2,0x71ea2d88b9e6ac6,0x111011200011,[.raw 2 0x3575ff5 23 0x5341e3219310530012946230c1b0a190a073c13012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2153.length) := [(0x1226d0919766da28,1,14),(0x7a4c0eced9eb2224,3,13),(0xcfa3f109050a3c,7,23),(0xed06fc4843dff68,13,13),(0x349dc30b7406196c,13,43),(0x5dfea325f7d76992,13,44),(0x7d1b8d93d1eca40,14,14),(0x27a4360cf86302c,14,16),(0x1af7a377bc9e9140,15,49),(0x1a33c4dadf0daf30,15,55),(0x1d30eb51f44bb7a,18,43),(0x594b663d8cdd6ce,18,56),(0x10e25b57dbe9940,20,47),(0x6fb78177627e96e,21,49),(0xf73243f00a001d2,21,52),(0x11aeb7dbdab043e,22,39),(0x2510b974061bbd4,22,47),(0x5f9ae10552a7336,23,56),(0x1c75ed66a802509c,24,25),(0xc80c364b8d9ea18,24,30),(0x4e9593a6d78b56,24,38),(0x58698126d7876f4,24,49),(0x38ec09789af9f074,24,52),(0x28a1272f389ae1d0,25,25),(0x304ed319b33da6fc,25,48),(0xff6731a5bcaa230,25,49),(0x1cb4a99bafa4e848,25,50),(0x2f7d983f088c23dc,25,52),(0x277a6bbd8c9cc30c,25,55),(0x62117c46bb02480,26,35),(0x2315b27f63762be,26,45),(0x98d1a9207a57c66,26,47),(0x48698da8c1c2dc66,26,49),(0x35961e0063f705f6,26,55),(0x16fe9309082e8a6,27,48),(0x215bdb9f93b10f2c,27,49),(0x57454da00c8d018,27,52),(0xcf617f18264eea,28,52),(0x1d409845e9e188ca,29,47),(0x3385226cf621aaf0,29,48),(0x39ed22f78f7520d0,29,50),(0x141f6547cc355c76,29,52),(0x5d7ec9e477cd378,30,35),(0xc12408ec3805bd2,30,47),(0x339173bc3eada10,30,49),(0x11f6fc03cbbe7384,31,31),(0x15bcf94487ef8d7c,32,46),(0x428b96856dd4e7e6,32,48),(0x1e186eb2461a2c8,32,49),(0x324177d5e4e5830,32,52),(0xbfe36f4fb6cc54c,32,55),(0x60e6059f1cd10350,33,35),(0x10ae5ab3b36e561a,33,47),(0x1f107b548c3b6538,33,50),(0x2683aac686f33bc,35,39),(0x462cc53785792bd,38,49),(0x1563dbbc6bdb1db,38,50),(0x4234649f7638248,39,56),(0x430b0ab8d2181e,40,50),(0x5a2a8788e1da4,40,52),(0x14bdbefb97d7158,40,55),(0x1d32cee3aa4fada,41,49),(0x100442b9f3f78b1,41,50),(0xa1ec19b1773e7427,43,44),(0x231fab179d622f4e,43,54),(0x5f48f60fa8951ca7,44,44),(0x68c140c0c845aee,44,54),(0xc7e4a21b7d2ec1,45,45),(0x2b8853fb797116dd,45,47),(0xc7e4a21b7d2ec1,45,54),(0xb8d871dfd8c9be34,46,56),(0x12f7812160c112b5,47,53),(0x4bd50cef2084e78d,48,53),(0x1c7d1884400f73a7,49,53),(0x97920bdff2950d5,50,53),(0x33b9d2bee0d2cbc0,53,55)]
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
theorem conclusion : AffineWireTree.Solves t2153 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2153

namespace W113Vega13.C00.N2154
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2154
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2154.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1e9fd1c1ca9b08394310,0x1000210111100,[.raw 2 0x1ff755f 34 0x12c02070432386e377d34463273313c30732f0227581d141c161b0215160e038b1b]⟩,⟨2,0x2b11b085fd01a8cdd56d48,0x1000200111100,[.raw 2 0x1fff55f 19 0x12c0205341e321e3001290c1b0a180a073c0f]⟩,⟨2,0xcee37bc16956d3616f68,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b027d3864371930192d032902281e200a1e0a193c15640a02ac17]⟩,⟨2,0x33645da36f8cad753f690,0x1011011200011,[.raw 2 0x1d75ff5 28 0x7d3864371930192d032902281e200a1e0a193c15640a02ac17012b02]⟩,⟨2,0x67155795086a25009ba40,0x1001200111000,[.raw 2 0x1f7f57f 25 0x12e020a3505300a2f0a23081f061b0219020f020d14072315]⟩,⟨2,0x1b73b014eeb6940a62a358,0x1001210111000,[.raw 2 0x1f7757f 23 0x12e020704053505310a300a2f0421021b0215020e1e11]⟩,⟨2,0x1e25ff238ad884de574f90,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013102]⟩,⟨2,0x48dec9a734801ff9d858,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x1d0528aa66f1debec20a40,0x1001010111102,[.raw 2 0x1f7755f 6 0x13302013002]⟩,⟨2,0xb95fd87ba7f92a07a570,0x1011011002011,[.raw 2 0x1d75ff5 6 0x13702012b02]⟩,⟨2,0x94e7535ce68cbcd1db120,0x110211000111,[.raw 2 0x35f5fd5 25 0xa3505300a2f0a23081f061b0219020f020d14072315012e02]⟩,⟨2,0x89a43d4294f06f0946108,0x111211000011,[.raw 2 0x3575ff5 19 0x5341e321e3001290c1b0a180a073c0f012c02]⟩,⟨2,0xae97b6217572ab26135d8,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013802]⟩,⟨2,0x2fab46923b011bfe50a910,0x110101201100,[.raw 2 0x35ddf5f 10 0x1310206040138020404]⟩,⟨2,0xebca325aa4bf6061b47b8,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2154.length) := [(0xf1837856e407c35e008c8,4,40),(0x253181d0b8d28b0533f3000,4,47),(0x26413a1025cf4805a40c60,4,49),(0x387362b001195bf0b7c25b0,4,52),(0x18deee60312e17e452d9ed8,7,49),(0xbd5926c82a26da64932a48,7,54),(0x1224d916936199623885a0,13,24),(0x4594f6037962621fba0b10,13,32),(0x73eadbfd4de840d5767c88,13,44),(0x1dc18b1c6ebf5600928960,13,45),(0x4f462d656cfe1addd086b8,13,47),(0x15b67f3af3356fccbeed68,13,49),(0x5e0c33a7561fa4aa1ea438,13,54),(0x8e20cd32571097ab6c7fd8,13,55),(0x124d592d7752dc470ba00,14,22),(0xf04226b3301bc254f7d70,14,24),(0x5f4d7ac37170601fbdc350,14,35),(0x74085d3414939858f4140,14,43),(0x2ef9f5c6979d5c00440108,14,44),(0x9ce0ab1a7deff4db3d6090,14,49),(0x1ec33810ff2142ebbab1f0,15,24),(0x7e5b3e182da1470ad46552,15,50),(0xe2601f96ffe774de3c8,15,54),(0xa0edef7b0bdd7c8217c28,15,55),(0x6f7652bacb1faebae9498,16,54),(0x1b67d1ddcfd98e3b8aab40,24,24),(0x4ae9e4bdea758b20bc3990,24,35),(0x1109f9fe72fc8368aa58c0,24,43),(0x5739f1bb96e4d4177de858,24,44),(0xb4469d1b8308b44b269348,24,49),(0x52a91f981d78e3e698caf6,24,50),(0xa420b62c3b5ca387a525c0,24,56),(0xf22f14962047a9980e930,25,29),(0x13aa962f9b0acd03cfb738,25,45),(0x72c9db833c9364c8ad8cb4,25,50),(0x1ab36a1eb67ca11ac54848,25,55),(0x50a021052c9a71398882d0,26,35),(0x100e5e587b275fe836ecae,26,50),(0x620e37a42f736db6bf4c40,26,55),(0x48ef18ac44a25f32e37720,26,56),(0x1f30c7ce0d636d5bb12816,27,50),(0x54d968907f8a8dab7e2cd6,29,50),(0x3be128cc0426a9f5752c64,31,50),(0x541cc5d5f83f38534e720,32,32),(0x25c107aa838010f9aed8,32,40),(0x7bb715fd3272cab86c2a96,32,43),(0x686fb27247e083a53ac3ea,32,44),(0x4d4ddc887f2178fb604798,32,48),(0xe9e7a89d8dfaa26f584f28,32,49),(0xae1958e44db532af260176,32,55),(0x2a31f16ce6f832113559d0,33,35),(0x63604c0cada97a803ef8,33,40),(0x30999f72d05e6d5c6f6f88,33,48),(0xaf10c6d65ea5d4d151132,33,50),(0x11006988db37604c3cd08,35,39),(0x280f23630ad3a99e864730,35,43),(0x114b10f52d89b323d39cc70,35,44),(0x2122f08e738505a292384,40,45),(0x3c9f671962f130286823ac,43,45),(0x74932323360a2a5887d2d,43,50),(0xd21ece1576e1d25dc92bd0,43,54),(0x192e3fce947322a8dcf4024,44,44),(0x3e29c1efae07822543ed80,44,45),(0x7ab9e32a41edd0a720e3a8,44,54),(0x5e579b283fb2d07a65e724,44,55),(0x309a1c157308cb88fa5a0c,45,47),(0x1662c33df0e2e082a18794,45,51),(0x2966a7fc02ef0185ed0795,50,53),(0x3ec9847b16e449ac055b38,51,55),(0x2228855970a3b3eee75830,53,55),(0x1b292a2bc98787cc26890c,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2912a723897eab6349530,![4,-4,-1,-2,0,1,2,0,1,2,0,-3,-3]),(0x1821402f3af5262753fd60,![4,3,2,0,-3,0,-3,2,1,-3,-2,-2,-2]),(0x658a3297b94784a9cb00,![1,6,19,40,0,-9,-39,9,-11,-28,13,23,25]),(0x96fe664916288e17077a0,![0,4,4,-2,-4,0,0,2,0,-1,-1,-1,-1]),(0x19b839d7ee49361a3ff0,![40,27,-13,-15,17,-5,-7,-26,-11,-23,-7,-3,-2])]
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
theorem conclusion : AffineWireTree.Solves t2154 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2154

namespace W113Vega13.C00.N2157
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2157.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x465dbc0d2f662e97ff8,0x1000200111100,[.raw 2 0x1fff55f 24 0x12c024b3619344b324b30322e02290328501b1e1a029313]⟩,⟨2,0x3d267e3d1ea67bb5c8,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b0202c53602c53002c52d03291d2803271e2101a01902a21602a2150baa15]⟩,⟨2,0x27b3c7114ef0b43041c,0x110201000111,[.raw 2 0x35fdfd5 25 0x53505310a300a2f0421021b0215020e1e1101360133012e06]⟩,⟨2,0x1343b33c7b1b56ac388,0x1001210111000,[.raw 2 0x1f7757f 25 0x1360133012e06053505310a300a2f0421021b0215020e1e11]⟩,⟨2,0x9c61cb0a1652e76db4,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x2961b5c5088fe533634,0x1001010111102,[.raw 2 0x1f7755f 6 0x13302013002]⟩,⟨2,0xae88394dfbcfecb6e0,0x1011011200011,[.raw 2 0x1d75ff5 32 0x2c53602c53002c52d03291d2803271e2101a01902a21602a2150baa15012b02]⟩,⟨2,0x862e87d6fc724c48b0,0x111201000011,[.raw 2 0x357dff5 27 0x5380a3405320a30021d021c021b0216020e141301360133012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2157.length) := [(0x31bee5b7995a39f34ea8,2,54),(0x7372de77298e8d87cb8,3,13),(0xbd39d94192523ea1416,3,43),(0x19b7ed30b146ef5a330,4,40),(0xe845c960003530e494a,4,46),(0x1c8be86ef428a342de4c,4,48),(0x497a540e4ca050860732,4,52),(0x416a3f91d2d1c763478,7,22),(0x2ba5d9006d9a6970e9c,7,24),(0x2885d50e1f8f03639c8,12,32),(0x18cec6ab100057d1a9c,13,22),(0xdda0c5b1f724e50310,13,32),(0x2170e3a9aa9f176fac,13,33),(0x88290dc6a3d0b75128c,13,35),(0x1cec8b464f0efa35f9c,13,45),(0x37b1b894481a0fd2328,13,46),(0x13737399fcd50e855c4,13,50),(0xaaa770562477d4e112,13,51),(0x4da3cbce5b822476c4a,13,56),(0x19bed5110d388372770,14,22),(0x3f40ba76f48347c6f08,14,26),(0xdcf6d3bfac8f659ac0,14,35),(0xb29b6a88941f95f4440,14,44),(0x5a6420784dde779272,14,56),(0x41be9dbaf662fdd02f0,15,35),(0xfeaedb2947a0d59dec,15,50),(0x107695b3e968c5f0644,16,35),(0xf0eac883e96ad8af96,16,55),(0x7aeb6d2cc5b96f7af78,17,35),(0x30a34209295a29afac,19,35),(0x866afe368fcfd3e2d34,20,35),(0x36dc943209f3c496028,21,35),(0x341ff52f15d6c6ea914,22,24),(0x20a2998ee0b01b8e244,22,32),(0x19b7e0a13f501c88bae,22,43),(0x1502fd220085bd6eb70,22,53),(0x8f48594bfb52d947a0,22,54),(0x6f12d61815d74d583f4,23,35),(0x10319ce0d780ed4c4e,24,40),(0x12464a48d37dffa64942,24,44),(0x57ecad50e90f32f8bc,24,49),(0x88f20a8f0686fbd4a9c,24,50),(0x5efd10a299728dfb376,24,54),(0xc81fd92661940475364,25,50),(0x54aa5772e90ba135c8,26,32),(0x1192dc87d571a8a63914,26,35),(0x1f2384d3b9fa18f2ae6,26,49),(0x722ccb0cce85a7bb34c,27,50),(0x368a91e85eb0f9f9260,29,54),(0x6c9c09c5b1a6700972c,31,50),(0x3079dcb31e1f13e850,31,56),(0x2852284b94ade3e63e8,32,34),(0x1a08aa3d72f7824c1b6,32,48),(0x31e16a5f1ba5c07e62c,32,50),(0xb2bbd0fe8cc1c964ae,32,52),(0x51c93c8406f24bdb1c6,32,54),(0xbd9c92850353b9a10e0,33,35),(0x6655c192c131cc23a1c,33,50),(0x279f716a16bf417dd5c,33,52),(0x17bf6bb16e1b7d7117e,33,56),(0x77495e0a395a8ed55c,34,55),(0xeaeb9f4ff3c497a9a4,35,38),(0x183cee598f0f89f428,38,51),(0x36af05fc8a8cd4a59,40,50),(0x380f60f4dee68d8c74,40,55),(0x1d9c74f2a3d589b1aca,43,44),(0x92409a23ca4a5e046a1,43,56),(0xe42437fec204cff4026,44,44),(0x8a317bbd079524f4375,44,49),(0x1a978256794f8113c2fa,44,55),(0x42870c283ea1bcbfa91,44,56),(0x203b7f4e63e0036350e,45,51),(0x5babcbd16e44de70455,46,55),(0x654efc6ea8673c13da1,47,53),(0x7a96dcccc6e9665cea5,48,53),(0xa03e62fd82845ca3f46,49,51),(0x9087f0e91f91723ffaa,50,53),(0x41ab9a125265afe7a7b,51,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x23d24d9f9dc50ec9f3c,![1,0,0,-4,-1,1,0,-1,1,4,-2,-1,-3]),(0x201aa2c6d222e68d46c,![2,3,-1,0,0,0,1,-2,0,-1,0,-4,0]),(0x14f731a31f7276aca9c,![1,-2,-3,-2,4,-1,1,1,-1,2,0,0,3]),(0x2f677e07207b6f4fc,![0,24,20,-40,-22,-12,9,3,-12,2,-5,-3,15]),(0x71576b41144bc53d0,![40,32,11,12,24,-9,-5,-34,-9,-40,12,1,2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2157 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2157

namespace W113Vega13.C00.N2159
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2159
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2159.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1e49bc913a1c330662,0x100100211100,[.raw 2 0x37dfd5f 32 0x12b0202c53602c53002c52d03291d2803271e2101a01902a21602a2150baa15]⟩,⟨2,0x9a99aaf4ef84d66f88,0x1000100211100,[.raw 2 0x1fdfd5f 30 0x12c02193819360196327d31192b022a032901fa230a1d281b3c19029317]⟩,⟨2,0x62ff784050751a50f6,0x1002100110100,[.raw 2 0x1fdf5df 8 0x134020204013202]⟩,⟨2,0xa399638e98b65a4a78,0x110201000111,[.raw 2 0x35fdfd5 25 0x53505310a300a2f0421021b0215020e1e1101360133012e06]⟩,⟨2,0xd16fd0354cbce20166,0x110101000012,[.raw 2 0x35ddff7 6 0x13002013302]⟩,⟨2,0x6965bce2ce5d47c1f4,0x110100201100,[.raw 2 0x35dff5f 22 0x13102012a01290128012701261421141a461901af11]⟩,⟨2,0x332744bea2e90e9e7c,0x1001200111000,[.raw 2 0x1f7f57f 29 0x12e020a380a360535142f02200a1f061b021a02190215040f020d2d19]⟩,⟨2,0x9e30cc5230977eb4e,0x1020100110100,[.raw 2 0x1fdf5df 6 0x13502013202]⟩,⟨2,0x5a12acd6846f36b43e,0x1001010111102,[.raw 2 0x1f7755f 6 0x13302013002]⟩,⟨2,0x18ac7c01695bee409c,0x110211000111,[.raw 2 0x35f5fd5 29 0xa380a360535142f02200a1f061b021a02190215040f020d2d19012e02]⟩,⟨2,0xf63d8e6e3b03698c0,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2159.length) := [(0x832722be0114908978,13,13),(0x6990ea3e54be1e8af8,13,35),(0x75f9e063fb150c0336,13,43),(0x278268aa0250c98dc92,13,44),(0x5607886e8083a770ee,13,45),(0x67d20a4081ab7bf870,13,48),(0x2832bec1710f717040,13,49),(0x220794210f8eaac4ff0,13,50),(0x665813a66b2d647d74,14,14),(0x2ca4332efa97018710,14,16),(0xbd0b04cff59055bb38,14,22),(0x48b0e093b97f0a33ec,14,26),(0x609dcefc62e8011318,14,35),(0x1447a0c3846ad574ed0,14,43),(0x16b6b52e748e0374ee4,15,49),(0x1cc35acda06f97ee8e,15,50),(0x1f6e6574b5759a785a0,16,35),(0x40775c15e75c67434c,16,44),(0x15d281caadace93eb2a,16,57),(0x22cc298fbcc21e3b00c,18,35),(0x153ffab0988dcaa032,18,43),(0x1d4ca45191d38b6496,18,47),(0xb6ff19e7f26b89f65a,18,57),(0x258c3f8f0dd9c7922c8,20,35),(0xe68d7a8f4e6634de78,20,57),(0x1094d954ba4fe647b0,21,22),(0x1d40cc2bd115ffc964,21,24),(0x452217a0780de90990,21,25),(0x87f0c43cfa82614d96,21,54),(0xc039c25c75ec8ffa0,22,22),(0x25c7eec28ecfdcc58,22,26),(0x1d66ea21b3f6f2e8da,22,53),(0x476fecca44def95860,23,25),(0x15263038f96286c710,23,32),(0x6b8ac633c09e11fa18,23,35),(0x81475777435efa655c,23,54),(0x28883dd47ba009a1b2,23,55),(0x43580896aea1ad5482,23,56),(0x1579d67af4e2fb2148,24,24),(0xbe9d78c478c81a14ec,24,49),(0xc64c04973ed94d7c56,24,52),(0x4ed6342e61a18cc0be,24,54),(0x5d6a9e5b3895a50b88,25,50),(0x2923289c34c5bf49aa0,26,35),(0x9775d04f49f399bb68,26,45),(0xfaca42cd7c33e46800,26,49),(0x1018080d148275a7604,26,50),(0x19f96b60855f19ab36a,27,49),(0x165f963e6aa3cbb614c,27,52),(0x1a523e251c1ae9b3d9a,27,54),(0x1d66ea21b3f6f2e8da,28,56),(0x57e1906f681034e50,29,29),(0x271ad021866f214fa7a,29,48),(0x77b2db930fec98b3dc,31,31),(0x10bd907945c7260c60,31,32),(0x5dc1634feb049565fc,31,35),(0x4228603f2d46ea560a,31,54),(0x7aa082f5795f52f244,32,46),(0x195f3a52f0e76b5748,33,33),(0x30a2626f7ef812a3538,33,35),(0x2d9cec13b6c89fce0c,33,57),(0x17964b74ea549ed766,35,39),(0x74ab59ba4f531315e,35,40),(0x1235ae3c0f085e30be,35,41),(0x200250b2006536abd,38,46),(0x2664725adf51ccb319,38,50),(0x3ce9b9b1fc1c426ef8,38,52),(0xb9f48ef7fa6108a2e,39,44),(0x4aaae89f3c1fe9c77,39,47),(0x1767184b9ac98b72c,39,51),(0xd03cc61c4fecffd52,39,57),(0x6885477d47b7a256,40,47),(0x1494e939067cf704fb,40,50),(0x4b748649cf3a1bb2c,40,56),(0x1abca6b9d84bbeb9cd,40,57),(0x956369255e98ab396,41,57),(0x6ab63b392cf1c3088,42,47),(0x544c20b7f552c8e02c,46,56),(0x97b05cd993a8b6278f,46,57),(0xdfb5ac1ceebb46beb5,48,56),(0xd15204c467865b0a1,50,51)]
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
theorem conclusion : AffineWireTree.Solves t2159 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2159

namespace W113Vega13.C00.N2160
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2160.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xc5faa36c6f08036,0x200100111100,[.raw 2 0x3fdf55f 31 0x12b02643932367d3219314b30192e192d04280127640e3c0d01fa0c03f419]⟩,⟨2,0x193a2562095bfb08,0x2000100111100,[.raw 2 0x3fdf55f 31 0x12c02643932367d3219314b30192e192d04280127640e3c0d01fa0c03f419]⟩,⟨2,0xb7a8f6cf68b0128,0x110201000111,[.raw 2 0x35fdfd5 40 0x53505310a300a2f0421021b0215020e1e11053905380a360a320a2e0a2c052b06180217020d1915]⟩,⟨2,0x4f94093abc1f57a,0x1001010111102,[.raw 2 0x1f7755f 6 0x13302013002]⟩,⟨2,0x262340341efc3a,0x1001200111000,[.raw 2 0x1f7f57f 29 0x12e020a380a360535142f02200a1f061b021a02190215040f020d2d19]⟩,⟨2,0x15772d0fff660a6,0x110101210100,[.raw 2 0x35ddddf 39 0x7838783601af354134412f01e62b022a0a23028220161d301b5c195e0e05851b01390132012c06]⟩,⟨2,0x5225db81f899cc,0x111011200011,[.raw 2 0x3575ff5 21 0xf390a36143201296423021e061c0e1b4611012c02]⟩,⟨2,0xb0076bfb01f232,0x111211000011,[.raw 2 0x3575ff5 32 0x3db3901e13601fa320b2913280a2701c81f02a21d02a21b64180da415012c02]⟩,⟨2,0x7e7771fd2500ea,0x2111011000011,[.raw 2 0x3575ff5 31 0x643932367d3219314b30192e192d04280127640e3c0d01fa0c03f419012c02]⟩,⟨2,0x4dfdb0367055ee,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013102]⟩,⟨2,0x33ef0b26f9d0f22,0x1211011000011,[.raw 2 0x1d75ff5 31 0x643932367d3219314b30192e192d04280127640e3c0d01fa0c03f419012b02]⟩,⟨2,0x4eff4c061cdbfee,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x68b03a9e5f3dae8,0x110101000012,[.raw 2 0x35ddff7 6 0x13002013302]⟩,⟨2,0x10526f1377c2915a,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13902012a012901280127012614214620141a01af11]⟩,⟨2,0x67b70e2cee59de,0x1001010210011,[.raw 2 0x1f77df5 25 0xa39053805360534052b0221041a0219020d14130131020604]⟩,⟨2,0x77de46167189a6,0x1011011200011,[.raw 2 0x1d75ff5 32 0x2c53602c53002c52d03291d2803271e2101a01902a21602a2150baa15012b02]⟩,⟨2,0x4919f0dfceb1602,0x110101201100,[.raw 2 0x35ddf5f 25 0x1310206040a39053805360534052b0221041a0219020d1413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2160.length) := [(0x75e8de0fec8457e,2,39),(0x8bd5f372881c87e8,3,13),(0x9f64b082bb11416,3,38),(0x3141a3b364a0d6a,4,40),(0xe698aa4b178cadc,13,13),(0x78ac0ff0b72ddfc,13,45),(0xe515e59542cc84,13,50),(0xa5e2e484ab0cd50,14,14),(0x211bb491a6e81f4,14,22),(0x286bb0ac306b894,14,26),(0x13ae3d1292d489e4,14,35),(0x173fecdab0f1bc14,14,44),(0x290c551310437d46,14,49),(0x166f20712c2d1728,14,50),(0x51b3cb05bd43ca4,14,54),(0x1834e82e1dc62e8,15,44),(0x18f7caa895f920e,15,50),(0x506ba7653588594,21,24),(0x82d572833aa458,22,22),(0x4cf812a7b354b1c,22,31),(0xf2efb22024c5d1c,22,35),(0x462b44c6e3a76f6,22,54),(0x9168458c4af1cb8,23,24),(0x141361921c0c436,23,52),(0x18323288ff8e4018,24,46),(0x31ab2874bf736818,24,49),(0xa2b6397cd0ab7a4,24,52),(0x25f9d6760345ac76,24,54),(0xb4e4f51e1d979a8,25,45),(0x1b1ff560f033d714,25,50),(0x6b3087b257f96c8,25,52),(0x6aa019ebe98779a,25,56),(0xfbc3843ecc73e84,26,35),(0x3c30ca0d96d380c6,26,44),(0x18f37745ea5682,26,45),(0x1efc8d6765457872,26,49),(0x2720527aefee7aba,26,50),(0x1f4506ac22655ec6,26,57),(0x876fb1c867c228,27,45),(0x37c53438e8cea20,27,50),(0x3846e97f787e292,29,52),(0x2c5be56f2ecf570,29,54),(0x858a904e7fe9570,31,49),(0x4871fd3e0d437bc,31,50),(0xa6f6e816be9efc8,32,32),(0x17b6a7df0ee4ba8,32,40),(0x15ae79a16ecd44a,32,43),(0x377b9df9757e8488,32,46),(0x2797affc4f53e6c4,32,49),(0x14497c107e2798,32,50),(0x2d7220e6e27c3ae2,32,54),(0x579fda85f20ddc8,33,35),(0x28e3f3b13db650aa,33,44),(0x14969853fca9eb4,33,46),(0xd0d85c7a94c21e,33,47),(0x2279d3a514ec0f08,33,48),(0x2d50c20a5e157b8,33,49),(0x27feddcba8738426,33,50),(0x5ea30668e7377a0,33,54),(0x275462d62f74fdf4,33,57),(0x36b71009504f4a,35,38),(0x33a82a196c1f73,38,44),(0x1c0001daa6ef87d,38,55),(0x6ced1bb46806b7,39,43),(0x641b7bdd81cdcd,40,56),(0x2a8a460645cb575,43,47),(0x79cf3950fc36f40,45,47),(0xf79a8b39f9dd44,45,51),(0xb234f8cd97efbd3,46,51),(0x7f7f0fdf28ddbb,46,56),(0x129a88c5f398456a,49,55),(0x840f315d453cafc,53,54),(0x8cf148d67b33bc1,54,56)]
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
theorem conclusion : AffineWireTree.Solves t2160 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2160

namespace W113Vega13.C00.N2161
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2161.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x39dd76ab5b96,0x1001210111000,[.raw 2 0x1f7757f 42 0xa3719360f32192e0f2c01280a23061a04191418020d4117053505310a300a2f0421021b0215020e1e11]⟩,⟨2,0x294b110dfbdee,0x110201000111,[.raw 2 0x35fdfd5 42 0x53505310a300a2f0421021b0215020e1e110a3719360f32192e0f2c01280a23061a04191418020d4117]⟩,⟨2,0x3e6077b6ead6d,0x2000100111100,[.raw 2 0x3fdf55f 32 0x12c0201af37643601e132642e072803276423461901c80e320d03c20c06a017]⟩,⟨2,0x2df8f4fd2e78,0x1001200111000,[.raw 2 0x1f7f57f 27 0x12e020537053605350533052f0220061f041b0419020f020e1917]⟩,⟨2,0x152e691a153bd,0x200100111100,[.raw 2 0x3fdf55f 32 0x12b0201af37643601e132642e072803276423461901c80e320d03c20c06a017]⟩,⟨2,0x252974f567da,0x110101211000,[.raw 2 0x35ddd7f 43 0x323723364b32232e0f2d3c2c0228142340201419060f040d01a0190537052f0a23021904180216020e0a0f]⟩,⟨2,0x2f2e7a457c6,0x1001210110000,[.raw 2 0x1f775ff 29 0x136013401330605320530052f052e052c02210220021f0216020e0f15]⟩,⟨2,0x29807e69b04ff,0x1211011000011,[.raw 2 0x1d75ff5 32 0x1af37643601e132642e072803276423461901c80e320d03c20c06a017012b02]⟩,⟨2,0x5345b5d67230,0x112011001011,[.raw 2 0x35f5f75 8 0x132020134020204]⟩,⟨2,0x5051409ce64e,0x1002100110100,[.raw 2 0x1fdf5df 8 0x134020204013202]⟩,⟨2,0x125af86fc57e,0x1000100211100,[.raw 2 0x1fdfd5f 31 0x12c0219371936193403903202f7310e29012807842301aa1b01a01906b915]⟩,⟨2,0x2bbb813925a48,0x1001010111102,[.raw 2 0x1f7755f 6 0x13302013002]⟩,⟨2,0x12171ccf9b3f9,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x15179f1213fea,0x1001010200111,[.raw 2 0x1f77fd5 43 0x537052f0a23021904180216020e0a0f323723364b32232e0f2d3c2c0228142340201419060f040d01a019]⟩,⟨2,0x1a54a4818f83,0x1001010210011,[.raw 2 0x1f77df5 19 0x5370a22021a04190218020d0f0d0131020604]⟩,⟨2,0x1e5f3e4503dc6,0x110101201100,[.raw 2 0x35ddf5f 19 0x13102060405370a22021a04190218020d0f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2161.length) := [(0x2874e71d2cb2c,2,39),(0x12a1bcb2fe1d0c,3,26),(0x10b2db3f15538c,3,33),(0x39114a26b2166,3,38),(0x8b0976ff9e6f,4,40),(0x1bbd698ad89952,7,22),(0xbcd0c7b16120,13,13),(0xb86e5c6022aa,13,14),(0x22fc6aede817,13,40),(0x9e46dfa8fc3bf,13,44),(0x2999193e83233,13,45),(0xe69c88792f122,13,50),(0x1fc8deb25802a,14,14),(0x13a5c1c42f66e,14,26),(0x563d5976259e6,14,35),(0x7015b11172a6d,14,44),(0x24e1d16fc8f4f,14,50),(0x3d5b1d71d3ab4,14,54),(0x5332327d06466,14,55),(0x5bc6da2edb76,16,35),(0x20b812f64cf56,22,26),(0x4a52e9eacfb4,22,31),(0x18798c70b1f6c,23,24),(0x1d21fa1e6ccbe,23,32),(0x134abc7da042,24,31),(0x108eafbeaf3f4,24,48),(0x2e2ec99179588,24,49),(0x7bc92432b05ef,24,52),(0x9dc37e52f53de,24,54),(0x3b7865983d8f4,24,55),(0x44957b334296c,25,29),(0x2ad132b498787,25,46),(0x10cb69e194c97,25,50),(0xc80a3f9fce0c,26,31),(0x101f185e04d724,26,35),(0x108b1470c9bee3,26,44),(0x51cc2f67c0657,26,47),(0x26bae26d0c478,26,49),(0xe5dcc8f1e858,27,50),(0xe5dcc8f1e858,29,44),(0x13415a2eb64d6,29,45),(0x4e38d9f97c7e,29,54),(0x33381e21089d4,32,32),(0x9d174524e6d,32,40),(0x38ea9d1bb2562,32,46),(0x5ab4dc9ac062b,32,49),(0x582c370caa880,32,54),(0x14daf71e5be28,32,55),(0x9b94dda0a6af0,33,35),(0x3cd613128b2c6,33,44),(0xcfb3873becc7,33,45),(0xb9cf48cb0742,33,47),(0x26c01b28506b1,33,48),(0x3b737ef72b735,33,54),(0xf82996b295919,33,55),(0x91584f56ddc9,35,39),(0x80257b9b9bf6,38,44),(0x24a763a1be92,40,50),(0x3c5c4383c3352,46,51),(0x316b7d709710,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2161 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2161

namespace W113Vega13.C00.N2164
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2164
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2164.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3de87aecc3c62070c78,0x1000200111100,[.raw 2 0x1fff55f 19 0x12c0205341e321e3001290c1b0a180a073c0f]⟩,⟨2,0x527fd30ce768b8dafe2,0x1000210111100,[.raw 2 0x1ff755f 23 0x12c020704053505310a300a2e041d021b0215020e1411]⟩,⟨2,0x12f10296528f78e4043e,0x1000100211100,[.raw 2 0x1fdfd5f 23 0x12c0205341e3219310530012946230c1b0a190a073c13]⟩,⟨2,0x126ffc716e58bf98b504,0x110100201100,[.raw 2 0x35dff5f 22 0x13102012a01290128012701261421141a461901af11]⟩,⟨2,0x18f35e2520c162a4484e,0x210100101100,[.raw 2 0x3ddf75f 29 0x131021e350534192f142c0f2b0a19081802120210020f040e200d4b19]⟩,⟨2,0x1881a00349df82a3b112,0x110201011100,[.raw 2 0x35fdd5f 33 0x1370241350187343c300a2f022a0182240a22141a02191e16020e018c07018219]⟩,⟨2,0x52a7bc69d621bdc2076,0x110201000111,[.raw 2 0x35fdfd5 10 0x12f020a04012e020704]⟩,⟨2,0x8db1c90e13790e1994,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e02012f020a020706]⟩,⟨2,0x2856f5bbbfe6e96c3d4,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012f020a04]⟩,⟨2,0x1f95c80c130cdd887878,0x110101000012,[.raw 2 0x35ddff7 6 0x13002013302]⟩,⟨2,0x44a5f72240ca40e580e,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x1707752b762a989c796,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013102]⟩,⟨2,0xa702f8fcf6953c1f8f2,0x111011200011,[.raw 2 0x3575ff5 23 0x5341e3219310530012946230c1b0a190a073c13012c02]⟩,⟨2,0x3d05513f4a2b1cbff54,0x1001010111102,[.raw 2 0x1f7755f 6 0x13302013002]⟩,⟨2,0x10befe72283aa8b239d2,0x110101210000,[.raw 2 0x35dddff 40 0x13701340130022302070a4b350a340a33142f412c022a0a23161a0419041826160410020e01a01b]⟩,⟨2,0x2aedcba4ba561a6db42,0x1001210100011,[.raw 2 0x1f777f5 33 0x41350187343c300a2f022a0182240a22141a02191e16020e018c07018219013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2164.length) := [(0xc3e16686e7a5d5d0afc,7,39),(0xf40b274cbf60e049d62,7,40),(0x1e831524adc38b7349fc,13,13),(0x124a92087b8f1105a808,13,14),(0x250ccb169624570da14,13,33),(0x8ce06c19551acc55358c,13,44),(0x39a15e2becb4fb708c6a,13,53),(0x2080d3c076627ff40fc8,13,55),(0x119151d183028cf9e98,14,14),(0xe3205f5ecc43ca4e254,14,22),(0xc9125cd30c838ee568,15,16),(0x99d1e36fce11e91eeb4,15,22),(0x16ab57f3f9d64cb43a0,15,49),(0x17154105a1b36bb03d02,15,53),(0x58686020509c67cc8b8,16,22),(0xb1b36cf68cc66fa54fc,16,49),(0x5f1f431281d323b06fc,16,55),(0x28e92d82d7a82a3a5d60,18,35),(0x3103cc036c8f8d73ed2,19,55),(0x643bb9aaa946f54684,20,21),(0x4d61fc2ebe832975a7c,20,25),(0x773c4e88d74fba0908,20,27),(0x2e7f0fa41ae7d0f3168,21,21),(0x19bb1416859160bbeb0,21,25),(0x2faf17b34ac46da6d08,21,27),(0x2d9c50e71de7379fcf5c,21,48),(0xefe6448c512a52225e0,21,52),(0x1f499ddb0ce49f8a50c6,21,53),(0x937ac0a18d07bcc7530,22,22),(0x5c5daa8aa83d67bfcd4,22,25),(0xab9535a6acc1b34baa,22,40),(0xc9eb9d7879cc6efaea,22,42),(0x190bd89d50d3978b3138,23,35),(0x173511517a17523eb4f2,23,52),(0x21ad0a70ee6add1965d8,24,25),(0x538278591d366f324b4,24,27),(0x1d71d469f16b9d4c19dc,25,25),(0x4bc84b39b299d89d432,25,52),(0x2dcf063a8ebaef40904,26,35),(0x6de9f0859850c14e8d6,26,45),(0x18bcbb806c5b95e0c34c,26,46),(0x4a57433180c1a7c99bfe,26,49),(0x4404f890dc728481b762,26,53),(0x587e12b769d5317b014,27,27),(0x35091c43e0263129c04,27,31),(0xde7150d20582f29acc,27,39),(0x84d90611f983a052952,27,48),(0xf14ce93fe8513265972,28,52),(0x1bde550e6c31e59502,29,39),(0xde0534c3eb2281693a,29,40),(0x47349773911b4ff1036a,29,48),(0xb80ee65408dbaff5858,29,52),(0x346b788eef0976f7750e,29,53),(0xc1f90c93c2ccfd112e,31,40),(0x3dc5801b9fd20461d338,32,48),(0x1afb883b0f64eb727e8,32,53),(0xc42817918b331441c4,33,35),(0x5df6d82f59a54d71afe,33,45),(0x2f783e0eb82ea3400f0,33,48),(0x2939065cbe797fee9fae,33,49),(0x30c8ac50b66d7bf2bd6e,33,53),(0x45fdc0cef16b1fb4a10,35,39),(0x4e54f9c94dc9536ee3f,38,48),(0x87e83fce2901afda644,38,49),(0x8ee18d6f533fb1b2906,38,52),(0x1ea2219da6ccf7c3a06,38,53),(0x285991e33381226f2ca,39,52),(0x818df47bcaf9aa1eaed,39,55),(0x84c881e3d92aaad2c1f,40,55),(0x9f117879cf498d8503b,41,48),(0x4f54baa49a7b7b4c4e8,41,53),(0x6527e1c38de4d2e2ec9,41,55),(0x45cd5c70c1184e631e3,42,49),(0x4434a46b0ca137d45aae,43,44),(0x4e8b2c4270e363d19ca,51,53)]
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
theorem conclusion : AffineWireTree.Solves t2164 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2164

namespace W113Vega13.C00.N2165
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2165.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x9b9a6dbf06c,0x1000200111100,[.raw 2 0x1fff55f 19 0x12c0205341e321e3001290c1b0a180a073c0f]⟩,⟨2,0xd8f99928ee4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0xd2594d5c264,0x1001010111102,[.raw 2 0x1f7755f 6 0x13302013002]⟩,⟨2,0x37948603adc,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e02012f020a020706]⟩,⟨2,0xe5c8759468c,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012f020a04]⟩,⟨2,0xe80e114acb0,0x110101011102,[.raw 2 0x35ddd5f 6 0x13602013702]⟩,⟨2,0xbd1e891c390,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,0x39fa251f648,0x110201000111,[.raw 2 0x35fdfd5 10 0x12f020a04012e020704]⟩,⟨2,0x1d100804c2e8,0x1201011010011,[.raw 2 0x1f75df5 25 0x5370f350f2f0a2c052b041904180211020f120d2815013102]⟩,⟨2,0xad4a0c2d1ac,0x100101211100,[.raw 2 0x37ddd5f 25 0x1935192f192c2d2b01261c20081f1219081173130137020a04]⟩,⟨2,0x4f8a2e2c290,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩,⟨2,0xb0d5b7f748,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0xddb55cb0a40,0x210100101100,[.raw 2 0x3ddf75f 25 0x1310205370f350f2f0a2c052b041904180211020f120d2815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2165.length) := [(0x1d7b605ab38,2,39),(0xe3d526307520,4,14),(0x1b481bb877d8,4,40),(0x2e239ba97ee64,4,46),(0x47b63bf25bb4,4,48),(0x2ded276828f0,7,14),(0x9d5c73bc4a40,7,22),(0x30361e0738,10,16),(0x4d23633ec,10,40),(0x5f1f8c44ddbe,10,48),(0xb527309bd20,13,13),(0x27bf27ae2a58,13,14),(0x82295e9770,13,33),(0xde7d2360758c,13,44),(0x9d73ccbf47c,13,45),(0x413a948b92e0,13,46),(0x7335e1d395fc,13,50),(0x8ec5cf9198c,13,53),(0x12beda496bcc,13,54),(0x38fd8989620,14,20),(0x12c374d3ea00,14,24),(0x2700352c4b8,14,26),(0x520d9d7950,14,27),(0x22352a2e1f7c,14,43),(0x5cf79d5af68,15,22),(0x4d66ce914ee8,15,44),(0x17832ef15f4,15,50),(0x561a979d1284,15,53),(0x2c0bbbc73df8,21,35),(0xbd2a5a33e58,22,22),(0x2e1624382c9c,22,44),(0x1bf45a04bd4c,22,55),(0x3caf9d44464,24,39),(0x3caf9d44464,24,40),(0x1293f0f1011c,24,44),(0x11604f6ba9c,24,47),(0x1051a73c5ad8,24,48),(0x22bcd3c24c98,24,52),(0x1c72aef92828,24,53),(0x111ab0c3ba78,24,55),(0x1aa72c171090,25,29),(0x4b01efd1808,25,35),(0x3d4fcffcfed4,25,52),(0x601451add4e4,25,53),(0x97457fcccebc,26,44),(0x22352a2e1f7c,26,49),(0x24b7231331c6,26,53),(0x115e69e1264c,29,45),(0x115e69e1264c,29,54),(0x7326de64cbc,31,53),(0x19bc4beac150,32,32),(0xa67c72706c,32,38),(0x692d47cbc554,32,44),(0x52492946c9d0,32,48),(0x30bbdac45600,32,49),(0x22bcd3c24c98,32,52),(0x1fa741d76434,32,53),(0x2f4982095bdc,33,44),(0x4265d9641064,33,48),(0x5400581acfb4,33,49),(0x43a927ed9874,33,53),(0x5099e6d57520,35,35),(0x2e40b21ef48,35,38),(0x2a141dd1a87,38,53),(0x3d7d4e46f740,43,53),(0x92fe9bb05d2e,44,44),(0x200d5183634,47,50),(0x137e43196b47,48,50)]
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
theorem conclusion : AffineWireTree.Solves t2165 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2165

namespace W113Vega13.C00.N2166
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2166
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2166.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x49b35a76acc61e,0x1001010111120,[.raw 2 0x1f7755f 25 0x14360535052c06210620041a06180216020e040d1415013002]⟩,⟨2,0x17cf508845db63c,0x200100111100,[.raw 2 0x3fdf55f 36 0x12b0201c83601c83503a930102809270a175a160a120a1002840e028e0d02de0c0bdc19]⟩,⟨2,0x33c661c6ce1c674,0x2000100111100,[.raw 2 0x3fdf55f 36 0x12c0201c83601c83503a930102809270a175a160a120a1002840e028e0d02de0c0bdc19]⟩,⟨2,0x15f41b53e079be,0x1001010110120,[.raw 2 0x1f775df 12 0x13602040202060130020304]⟩,⟨2,0x3896fb7452abe,0x111211000011,[.raw 2 0x3575ff5 22 0x32361935022903281e1f1e1d281b0a1401c811012c02]⟩,⟨2,0x15f91b40239814c,0x110201000111,[.raw 2 0x35fdfd5 10 0x130020204012e020704]⟩,⟨2,0x8ce61c7b6a7ba0,0x1211011000011,[.raw 2 0x1d75ff5 36 0x1c83601c83503a930102809270a175a160a120a1002840e028e0d02de0c0bdc19012b02]⟩,⟨2,0x201c443d1a2184,0x1001010110020,[.raw 2 0x1f775ff 27 0x13602040405350a30052f0a2e052c04210420041f0416040e1915]⟩,⟨2,0x265ba6c0264c36,0x1001010101120,[.raw 2 0x1f7775f 23 0xa360535052c0221022002180216020e0a110130020404]⟩,⟨2,0x3c4e68bea3f55a,0x110101010021,[.raw 2 0x35dddfd 23 0x1300204040a360535052c0221022002180216020e0a11]⟩,⟨2,0x10139187714a44,0x110101001121,[.raw 2 0x35ddf5d 27 0x5350a30052f0a2e052c04210420041f0416040e19150136020404]⟩,⟨2,0x11aef201853e88,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13402012a01290128012701261421461f141a01af11]⟩,⟨2,0xb5597765bdb924,0x1001210110000,[.raw 2 0x1f775ff 27 0x13402070405350a30052f0a2e052c04210420041f0416040e1915]⟩,⟨2,0x253ce633a630b66,0x1001010200011,[.raw 2 0x1f77ff5 26 0x1360133013006012a012901280127012614214620141a01af11]⟩,⟨2,0x10b9fe368459cd0,0x1001010200010,[.raw 2 0x1f77ff7 19 0x1360205330530192b01280a2102200a151e0f]⟩,⟨2,0x7531e3df195afe,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0xaabdf468d8e382,0x110101001021,[.raw 2 0x35ddf7d 12 0x13002030401360204020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2166.length) := [(0x609ceacfb7487a,2,42),(0x8c03a41e0bcf14,3,38),(0xa1ebf8ed0cf804,4,40),(0x32eab69bc0af304,13,13),(0x1dcbab396fffbd0,13,22),(0x1ebe98eb9eda34,13,40),(0x39869e6566e7746,13,44),(0x1740434e64d3dfe,13,45),(0xc84195e7e65c4e,13,46),(0x29f82844b2c30,13,50),(0x3b05fd9cd1516d8,13,53),(0x144576ce9a74f5c,14,14),(0x5658fa1955c608,14,16),(0x10393c359f8ec88,14,22),(0x7f7b0f8d5f54,14,26),(0x16dca48f5356318,14,35),(0x14e1b77ae8630e0,14,44),(0x21029f88d440ce8,14,49),(0x299cf9890d99772,14,53),(0x15253511a07dfc,15,22),(0x11af2e9459d5b6,15,44),(0x6b9b1e419d7680,16,33),(0x10de302feb481e,17,53),(0x15389295ef1e31a,18,51),(0x99b21b44524224,20,24),(0x2d2acc1dbc9774,20,32),(0xc997110479a7a4,21,35),(0x8a4ccb57815caa,21,51),(0x8a4ccb57815caa,21,54),(0x1be47b8b31ce08,22,25),(0x6c51951e3967ac,22,26),(0x104fa9cda2d7eb4,22,31),(0x10de302feb481e,22,43),(0x15389295ef1e31a,22,51),(0xa01a54324898f6,23,50),(0xb89119d42a47ec,24,24),(0x49185518ca73b8,24,38),(0xa16dc302cd1d6,24,39),(0x2ee0d5f46c8a08,24,40),(0x5112faa2b79f606,24,48),(0x10f38ac64106a2c,24,49),(0x10bfc9f8742f290,24,52),(0x9a7f51547ba22c,25,29),(0xf784b7a29ef1c0,25,52),(0x3d795e9ab85441c,26,44),(0x2631c88c00b6e7a,26,49),(0x1dc27e84577236e,26,53),(0x8fd6e3d2ee350f0,26,54),(0x54dc2430c48288,27,32),(0xf38adc399d26c,27,54),(0x586aba079a38a8,29,45),(0xfb1e6f5757aa72,29,54),(0x7af818cbdf567c,31,50),(0x5160938ea478c6,32,38),(0xd5ee57b55ae60,32,39),(0x4ea43487848734,32,40),(0x1d8cfbd688a11d0,32,49),(0x10bfc9f8742f290,32,52),(0x2bbb4207b0a0c9a,33,46),(0x152911ac354b358,33,49),(0x146c0cf3bcbc114,33,53),(0x125da9b962c0a0,35,42),(0x182c8b7323e4b9,38,44),(0x11ff6a3e12f96c,38,53),(0xd64322de14e7fc,38,54),(0xcea5caf9e0955,39,44),(0x68cca02024653,40,50),(0x63dbd3f771047f,40,51),(0xd489066f8c338,42,51),(0x119febf0569806,42,54),(0xae540425f747b2,43,44)]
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
theorem conclusion : AffineWireTree.Solves t2166 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2166

namespace W113Vega13.C00.N2169
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2169
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2169.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x153bd21c4e1b2d7da,0x110201000110,[.raw 2 0x35fdfd7 12 0x133020204012e0207020006]⟩,⟨2,0x10303c2045b074e22,0x110201000111,[.raw 2 0x35fdfd5 10 0x130020204012e020704]⟩,⟨2,0x454e54d98345de40,0x1000210111100,[.raw 2 0x1ff755f 10 0x12c0207040130020904]⟩,⟨2,0x50282354baf914a,0x100100211100,[.raw 2 0x37dfd5f 26 0x12b0202c533042911280427282101aa1901aa1601aa1506d211]⟩,⟨2,0x8d5ef5eced898a96,0x1000200111100,[.raw 2 0x1fff55f 28 0x12c02193301963201af30042901283222461b0a1946180a0d02c515]⟩,⟨2,0x1c7c7e18796834e96,0x1000100211100,[.raw 2 0x1fdfd5f 25 0x12c0219337d3264310429012802ac2332223c1b3219029313]⟩,⟨2,0x29a7a2725413a738e,0x110101000020,[.raw 2 0x35ddfff 20 0x13302012a012901280127012614215a1a01af0f]⟩,⟨2,0x11c0b1bca0aec24f8,0x110100201100,[.raw 2 0x35dff5f 22 0x13102012a01290128012701261421141a461901af11]⟩,⟨2,0xaef244dd4af38ea,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e0201300207020206]⟩,⟨2,0x3799b54dcc3f63e,0x111201000011,[.raw 2 0x357dff5 10 0x130020904012c020704]⟩,⟨2,0x7fb32a77a19f1ec,0x1001010111120,[.raw 2 0x1f7755f 23 0x5352d33012614231e1a0818020e020d0a032d13013002]⟩,⟨2,0x5a138f272e2033d6,0x1001010111121,[.raw 2 0x1f7755d 20 0x12a012901280127012614215a1a01af0f013302]⟩,⟨2,0x126db061fe62fc06,0x1001210111101,[.raw 2 0x1f7755d 26 0x3234192f022a032832240a1d281a32180a163200019615013302]⟩,⟨2,0x23118f7511ccf906,0x111011200011,[.raw 2 0x3575ff5 25 0x19337d3264310429012802ac2332223c1b3219029313012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2169.length) := [(0x18a82081ef05c88b4,3,13),(0x101a3d46502de4e28,7,23),(0x676d471ca4fdc644,13,13),(0x925cc6f780d317e0,13,14),(0x281411aa5d7c8a50,13,22),(0x4601bb0be2b4ca38,13,33),(0x630742a9deb12ce70,13,35),(0x2d5b77ee7264bc8c0,13,44),(0x2d2f3a77456918da,13,53),(0x4319fa71d5ffb18c,14,14),(0x133aa244603295960,14,16),(0x76dadb0954312a20,14,18),(0x6cd5d69ebcd2078c,14,22),(0x32c7435ab27d458ac,14,26),(0xa2ca3bb4fca76c3c,14,46),(0xa05046a975f2294,15,22),(0x8d9114c769f34102,15,44),(0x1d6af94bcaa06bf66,15,49),(0xce38c549ef61b8ee,15,50),(0x5ec2016530b5b3e1c,16,35),(0xc0b771a5c93f9f54,16,44),(0x190c8b0a7a6dd672,16,47),(0x545b3d016543c923e,16,53),(0x3d15ad5f4afc245d0,18,35),(0x190c8b0a7a6dd672,18,43),(0xda379b8203efe61e,18,53),(0x28379e07842a26f1c,19,35),(0x190c8b0a7a6dd672,19,49),(0x18197d94c6810bc62,19,53),(0x6cf1e95fc33714f58,20,35),(0x4fc338e54a304f82,20,53),(0x40893e609db242cc,21,24),(0x3c6bc485a4e068f0,22,31),(0x19a3e95eb4a5f468,22,32),(0x46b23e111777354,22,33),(0x18ecd84b4bdab22c4,22,53),(0x1223aef85fbc07014,23,25),(0x3972c8a6e4f99fe08,23,35),(0x181d3ad68edf65494,24,24),(0x1d8568db88d2ede8,24,40),(0x9a0644098080e918,24,50),(0x639a10fa070de314,25,25),(0x17d39bc41f08b07f8,25,50),(0x2bc86cbc47af341c0,25,51),(0xb9b71d7c69b2bf85c,26,35),(0x3d24efc7a0864d36,26,43),(0x232fb897fbe552cd6,26,49),(0x36735441143b842fe,26,50),(0xb7dd411b23a73022,26,51),(0x23f0229d14cd0c0a2,26,53),(0x101212b9f9a4fa6e4,27,27),(0x2729f6bad9ff1ffe,27,40),(0x36b2bbaf51bcf502,27,48),(0x2b0347dacaaa70358,27,49),(0x514a274179498e636,27,51),(0x77f320227f503ab4,29,29),(0x190c8b0a7a6dd672,29,48),(0x630cbe838ae73f1a,29,49),(0x80d1ea32816f2714,29,52),(0x2f7b08d5ea21e01c,31,31),(0xc2290f3d9dffac,31,47),(0xfbcf676ee6eb48ca,32,46),(0x6a496c5f6eaf3ff0,33,33),(0x4b3042be3f9e38518,33,35),(0x6542ef5a4292ee4,33,49),(0x3ffb377ce3f6ff37e,33,50),(0x3dc7706588f627308,33,51),(0x57c9013c85b5d423,38,50),(0x5c86bcda4d7fcb4a,38,51),(0x26dd940b49deb1c7,39,51),(0x3dbb4e9f1ab03a5,40,40),(0x2bc32a2f8c78dd0c,40,52),(0x54b2a81c4aafc1a5,40,53),(0x1b714bfdd903c54f,41,50),(0x3f9507adf3da9864,42,49),(0x219c686899ac58b0,42,50),(0x19e150319c7fe48a,42,51),(0x4a5dee553a1ad1c2d,46,53)]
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
theorem conclusion : AffineWireTree.Solves t2169 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2169

namespace W113Vega13.C00.N2170
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2170.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x49bc13affd04ee,0x110201000111,[.raw 2 0x35fdfd5 10 0x130020204012e020704]⟩,⟨2,0xf5705df253a564,0x200100111100,[.raw 2 0x3fdf55f 34 0x12b0202933502933301af320b280427281f2816281201dc0e01be0d02de0c09b017]⟩,⟨2,0x1241e4d6e1dba06,0x2000100111100,[.raw 2 0x3fdf55f 34 0x12c0202933502933301af320b280427281f2816281201dc0e01be0d02de0c09b017]⟩,⟨2,0x6665f1c6b3ebe0,0x110201000110,[.raw 2 0x35fdfd7 14 0x13302020401350134012e020708]⟩,⟨2,0xf07e8cae058f20,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x587a4d854d5a12,0x2111011000011,[.raw 2 0x3575ff5 34 0x2933502933301af320b280427281f2816281201dc0e01be0d02de0c09b017012c02]⟩,⟨2,0x4576d27c0bffb2,0x110101001020,[.raw 2 0x35ddf7f 12 0x13302030401350204020206]⟩,⟨2,0x2974524b0618f6,0x1001010110021,[.raw 2 0x1f775fd 12 0x13502040401330203020206]⟩,⟨2,0x2676b74943d62a,0x110101010020,[.raw 2 0x35dddff 27 0x1330204040f350a2f0a23021f041a041806160211020e1e032315]⟩,⟨2,0x3203963c0983e8,0x110101211000,[.raw 2 0x35ddd7f 16 0x1340133012e022302070a0135020204]⟩,⟨2,0x4a425d18960b8e,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e0207040130020204]⟩,⟨2,0xa9d755dbae0134,0x1001010200111,[.raw 2 0x1f77fd5 16 0x13502020401340133012e022302070a]⟩,⟨2,0x7cea45b0b1c490,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x244a512ee786bc,0x1001010101021,[.raw 2 0x1f7777d 12 0x13502030401330204020206]⟩,⟨2,0x6bde22789e61c,0x1001011200011,[.raw 2 0x1f75ff5 10 0x1350206040131020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2170.length) := [(0x139a1cfd39a2868,3,33),(0xaadbf900b18e8,3,38),(0x48b60633170506,3,39),(0x192ffaf76b30ec,4,40),(0xd811450c8cffb0,13,13),(0x1b5f465ad7f9f4,13,18),(0x1b5f465ad7f9f4,13,22),(0x1752d0cfcc19a6,13,40),(0x38bfc065da09814,13,44),(0x3ef67521251892,13,45),(0x38d0800727cb54,13,46),(0x37861209b607780,13,50),(0xbf8942ac5de994,14,14),(0x6c759638fe6b58,14,16),(0x6014cd32e7ed9c,14,26),(0x54615ab2a036c,14,31),(0x906d61354215dc,14,33),(0x122c0dd50bc2cf0,14,50),(0x189f3d5160b9fe,15,50),(0x14cfb17b25f36c,16,26),(0x253c0bfd1992d0,16,33),(0x666d75122f981e,16,44),(0x309eab63c511a,16,52),(0xb0f49b0a9ab424,22,31),(0x7903eabfc0a590,23,24),(0x92d6fa04d5b28c,24,24),(0x101a87a8dbda8,24,30),(0x25718e31d728cc,24,31),(0x50a48710b486c2,24,38),(0x2436a26e25d9f8,24,40),(0x53c7c8ef2da52,24,42),(0x1b0eb158be9b392,24,49),(0xe69009d31c4ea0,24,51),(0x9f5115d95bc11c,25,29),(0x21b56ac5b17e8c,25,45),(0x9de5f2af2901f0,26,35),(0x604d06311054c,26,39),(0x7a72dbf3c694b0,26,49),(0xafce919105266,26,50),(0x2132ea47461f2e0,27,51),(0x4dce37c0cede20,29,44),(0x21b56ac5b17e8c,29,51),(0x14cfb17b25f36c,31,32),(0x2c18ccfb1d5f94,31,49),(0x1d98fb3f7b8c8e,32,40),(0xd02f826d56f3ca,32,49),(0x293b05c3697f80,32,53),(0x16d2123118e3b36,33,43),(0x21b56ac5b17e8c,33,44),(0x4d426088f48724,33,47),(0x3a7494f3e38f7da,33,51),(0xaebeefefd26124,35,38),(0x5481ad24217c24,35,39),(0x48d04770c594e8,35,41),(0x806f27e9a8f1,38,44),(0xbf8e226f69bed4,38,51),(0xc7b4f96f483ba,39,44),(0x2a7004574f1771,39,52),(0x3acbbbf97c7f7,40,45),(0x22118a7f41e6ea,40,50),(0x619d83a613aa41,40,52),(0x7335aa04bd93c,41,51),(0x119b5298098ca,42,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t2170 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2170

namespace W113Vega13.C00.N2171
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2171
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2171.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xf852d9e414,0x110201000111,[.raw 2 0x35fdfd5 10 0x130020204012e020704]⟩,⟨2,0x172476e44a1,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b0219341433053205300128081f08160812140e120d0a0c6417]⟩,⟨2,0x1dfe155f867,0x2000100111100,[.raw 2 0x3fdf55f 27 0x12c0219341433053205300128081f08160812140e120d0a0c6417]⟩,⟨2,0x1ea91e678,0x110101010021,[.raw 2 0x35dddfd 12 0x13002040401340203020206]⟩,⟨2,0x132c80a1dbe,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x143b89e1d6,0x1001010110021,[.raw 2 0x1f775fd 14 0x134020402000601330203020206]⟩,⟨2,0x879bd459b8,0x1001010100120,[.raw 2 0x1f777df 12 0x13402020401300204020306]⟩,⟨2,0xbed4afcb0,0x2111011000011,[.raw 2 0x3575ff5 27 0x19341433053205300128081f08160812140e120d0a0c6417012c02]⟩,⟨2,0x5aaef7d68c,0x110101001020,[.raw 2 0x35ddf7f 14 0x133020304013402040202020008]⟩,⟨2,0x2ebf4f450,0x110101001120,[.raw 2 0x35ddf5f 14 0x133020302020601340204020006]⟩,⟨2,0x3b6407dfe2,0x110101011021,[.raw 2 0x35ddd7d 12 0x13002040203060134020204]⟩,⟨2,0x19b1677dd2,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110134020004]⟩,⟨2,0x32c4ccbcb6,0x1211011000011,[.raw 2 0x1d75ff5 27 0x19341433053205300128081f08160812140e120d0a0c6417012b02]⟩,⟨2,0x73604a77e2,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e0207040130020204]⟩,⟨2,0x184de98ac6,0x111011200011,[.raw 2 0x3575ff5 25 0x4b343232042901280390231e1f0a1d141c321b01fa13012c02]⟩,⟨2,0x1bb040515a2,0x1001010200011,[.raw 2 0x1f77ff5 24 0x134020004012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2171.length) := [(0x1369a695ba,2,39),(0x28b7bc9960,3,15),(0x35ef0aef7a2,3,26),(0x82c1732514,3,38),(0x579b83765e,3,40),(0x73737abcf0,4,40),(0x19342ad3cf8,13,13),(0x7ea023615c,13,25),(0xabd3c1386,13,40),(0x64ff1eb55b8,13,44),(0xf30b1f6bbc,13,46),(0x6c9777b0b96,13,50),(0xbc5e8e3080,14,14),(0x80ef710348,14,16),(0x1fb7cad830,14,18),(0x1fb7cad830,14,22),(0xc1811db38,14,39),(0x136ca165e98,14,49),(0xc8d10ad256,14,50),(0xa11f9163b8,14,52),(0x79858fb5de,15,44),(0x79858fb5de,16,50),(0xae00028858,18,33),(0xae00028858,22,31),(0x198e00eba12,23,24),(0x4a27ea6af2,23,32),(0x57b71ddf5e,24,38),(0x15024e3780,24,40),(0x53ac07d4493,24,49),(0x601527f478a,24,51),(0x1d133bc0272,24,52),(0xae00028858,25,29),(0x739c95094c,26,26),(0x1b3000654dc,26,44),(0x13c90587366,26,49),(0x1a4f6af925d,26,52),(0xae00028858,31,33),(0xae00028858,32,32),(0x2a34e26f42,32,38),(0x2ebef45396,32,40),(0x1f5f4227ec3,32,49),(0x234598717b8,32,51),(0x4baa6ceafa8,32,52),(0x52c774332,33,40),(0x18e44a597e9,33,44),(0x103523b3908,33,48),(0x2ef905ec842,33,49),(0x18e44a597e9,33,50),(0x3fb741ef20d,33,51),(0x36a2d25e5,35,39),(0x8e2efd508b,35,42),(0xc26f4c563,38,44),(0xc26f4c563,40,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2171 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2171

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve2171 : AffineWireTree.Solves t2171 goal := N2171.conclusion
theorem solve2170 : AffineWireTree.Solves t2170 goal := N2170.conclusion
theorem solve2169 : AffineWireTree.Solves t2169 goal := N2169.conclusion
theorem solve2168 : AffineWireTree.Solves t2168 goal := AffineWireTree.combine t2168 l2168 goal solve2169 solve2170
theorem solve2167 : AffineWireTree.Solves t2167 goal := AffineWireTree.combine t2167 l2167 goal solve2168 solve2171
theorem solve2166 : AffineWireTree.Solves t2166 goal := N2166.conclusion
theorem solve2165 : AffineWireTree.Solves t2165 goal := N2165.conclusion
theorem solve2164 : AffineWireTree.Solves t2164 goal := N2164.conclusion
theorem solve2163 : AffineWireTree.Solves t2163 goal := AffineWireTree.combine t2163 l2163 goal solve2164 solve2165
theorem solve2162 : AffineWireTree.Solves t2162 goal := AffineWireTree.combine t2162 l2162 goal solve2163 solve2166
theorem solve2161 : AffineWireTree.Solves t2161 goal := N2161.conclusion
theorem solve2160 : AffineWireTree.Solves t2160 goal := N2160.conclusion
theorem solve2159 : AffineWireTree.Solves t2159 goal := N2159.conclusion
theorem solve2158 : AffineWireTree.Solves t2158 goal := AffineWireTree.combine t2158 l2158 goal solve2159 solve2160
theorem solve2157 : AffineWireTree.Solves t2157 goal := N2157.conclusion
theorem solve2156 : AffineWireTree.Solves t2156 goal := AffineWireTree.combine t2156 l2156 goal solve2157 solve2158
theorem solve2155 : AffineWireTree.Solves t2155 goal := AffineWireTree.combine t2155 l2155 goal solve2156 solve2161
theorem solve2154 : AffineWireTree.Solves t2154 goal := N2154.conclusion
theorem solve2153 : AffineWireTree.Solves t2153 goal := N2153.conclusion
theorem solve2152 : AffineWireTree.Solves t2152 goal := AffineWireTree.combine t2152 l2152 goal solve2153 solve2154
theorem solve2151 : AffineWireTree.Solves t2151 goal := N2151.conclusion
theorem solve2150 : AffineWireTree.Solves t2150 goal := N2150.conclusion
theorem solve2149 : AffineWireTree.Solves t2149 goal := AffineWireTree.combine t2149 l2149 goal solve2150 solve2151
theorem solve2148 : AffineWireTree.Solves t2148 goal := AffineWireTree.combine t2148 l2148 goal solve2149 solve2152
theorem solve2147 : AffineWireTree.Solves t2147 goal := AffineWireTree.combine t2147 l2147 goal solve2148 solve2155
theorem solve2146 : AffineWireTree.Solves t2146 goal := AffineWireTree.combine t2146 l2146 goal solve2147 solve2162
theorem solve2145 : AffineWireTree.Solves t2145 goal := N2145.conclusion
theorem solve2144 : AffineWireTree.Solves t2144 goal := AffineWireTree.combine t2144 l2144 goal solve2145 solve2146
theorem solve2143 : AffineWireTree.Solves t2143 goal := AffineWireTree.combine t2143 l2143 goal solve2144 solve2167
theorem solve2142 : AffineWireTree.Solves t2142 goal := N2142.conclusion
theorem solve2141 : AffineWireTree.Solves t2141 goal := N2141.conclusion
theorem solve2140 : AffineWireTree.Solves t2140 goal := N2140.conclusion
theorem solve2139 : AffineWireTree.Solves t2139 goal := N2139.conclusion
theorem solve2138 : AffineWireTree.Solves t2138 goal := N2138.conclusion
theorem solve2137 : AffineWireTree.Solves t2137 goal := AffineWireTree.combine t2137 l2137 goal solve2138 solve2139
theorem solve2136 : AffineWireTree.Solves t2136 goal := AffineWireTree.combine t2136 l2136 goal solve2137 solve2140
theorem solve2135 : AffineWireTree.Solves t2135 goal := AffineWireTree.combine t2135 l2135 goal solve2136 solve2141
theorem solve2134 : AffineWireTree.Solves t2134 goal := AffineWireTree.combine t2134 l2134 goal solve2135 solve2142
theorem solve2133 : AffineWireTree.Solves t2133 goal := N2133.conclusion
theorem solve2132 : AffineWireTree.Solves t2132 goal := N2132.conclusion
theorem solve2131 : AffineWireTree.Solves t2131 goal := AffineWireTree.combine t2131 l2131 goal solve2132 solve2133
theorem solve2130 : AffineWireTree.Solves t2130 goal := AffineWireTree.combine t2130 l2130 goal solve2131 solve2134
theorem solve2129 : AffineWireTree.Solves t2129 goal := N2129.conclusion
theorem solve2128 : AffineWireTree.Solves t2128 goal := AffineWireTree.combine t2128 l2128 goal solve2129 solve2130
theorem solve2127 : AffineWireTree.Solves t2127 goal := N2127.conclusion
theorem solve2126 : AffineWireTree.Solves t2126 goal := N2126.conclusion
theorem solve2125 : AffineWireTree.Solves t2125 goal := N2125.conclusion
theorem solve2124 : AffineWireTree.Solves t2124 goal := AffineWireTree.combine t2124 l2124 goal solve2125 solve2126
theorem solve2123 : AffineWireTree.Solves t2123 goal := N2123.conclusion
theorem solve2122 : AffineWireTree.Solves t2122 goal := N2122.conclusion
theorem solve2121 : AffineWireTree.Solves t2121 goal := AffineWireTree.combine t2121 l2121 goal solve2122 solve2123
theorem solve2120 : AffineWireTree.Solves t2120 goal := AffineWireTree.combine t2120 l2120 goal solve2121 solve2124
theorem solve2119 : AffineWireTree.Solves t2119 goal := AffineWireTree.combine t2119 l2119 goal solve2120 solve2127
theorem solve2118 : AffineWireTree.Solves t2118 goal := AffineWireTree.combine t2118 l2118 goal solve2119 solve2128
theorem solve2117 : AffineWireTree.Solves t2117 goal := N2117.conclusion
theorem solve2116 : AffineWireTree.Solves t2116 goal := N2116.conclusion
theorem solve2115 : AffineWireTree.Solves t2115 goal := AffineWireTree.combine t2115 l2115 goal solve2116 solve2117
theorem solve2114 : AffineWireTree.Solves t2114 goal := N2114.conclusion
theorem solve2113 : AffineWireTree.Solves t2113 goal := AffineWireTree.combine t2113 l2113 goal solve2114 solve2115
theorem solve2112 : AffineWireTree.Solves t2112 goal := AffineWireTree.combine t2112 l2112 goal solve2113 solve2118
theorem solve2111 : AffineWireTree.Solves t2111 goal := N2111.conclusion
theorem solve2110 : AffineWireTree.Solves t2110 goal := N2110.conclusion
theorem solve2109 : AffineWireTree.Solves t2109 goal := N2109.conclusion
theorem solve2108 : AffineWireTree.Solves t2108 goal := N2108.conclusion
theorem solve2107 : AffineWireTree.Solves t2107 goal := AffineWireTree.combine t2107 l2107 goal solve2108 solve2109
theorem solve2106 : AffineWireTree.Solves t2106 goal := AffineWireTree.combine t2106 l2106 goal solve2107 solve2110
theorem solve2105 : AffineWireTree.Solves t2105 goal := N2105.conclusion
theorem solve2104 : AffineWireTree.Solves t2104 goal := AffineWireTree.combine t2104 l2104 goal solve2105 solve2106
theorem solve2103 : AffineWireTree.Solves t2103 goal := N2103.conclusion
theorem solve2102 : AffineWireTree.Solves t2102 goal := AffineWireTree.combine t2102 l2102 goal solve2103 solve2104
theorem solve2101 : AffineWireTree.Solves t2101 goal := AffineWireTree.combine t2101 l2101 goal solve2102 solve2111
theorem solve2100 : AffineWireTree.Solves t2100 goal := N2100.conclusion
theorem solve2099 : AffineWireTree.Solves t2099 goal := AffineWireTree.combine t2099 l2099 goal solve2100 solve2101
theorem solve2098 : AffineWireTree.Solves t2098 goal := AffineWireTree.combine t2098 l2098 goal solve2099 solve2112
theorem solve2097 : AffineWireTree.Solves t2097 goal := AffineWireTree.combine t2097 l2097 goal solve2098 solve2143
theorem solve2096 : AffineWireTree.Solves t2096 goal := N2096.conclusion
theorem solve2095 : AffineWireTree.Solves t2095 goal := N2095.conclusion
theorem solve2094 : AffineWireTree.Solves t2094 goal := AffineWireTree.combine t2094 l2094 goal solve2095 solve2096
theorem solve2093 : AffineWireTree.Solves t2093 goal := N2093.conclusion
theorem solve2092 : AffineWireTree.Solves t2092 goal := AffineWireTree.combine t2092 l2092 goal solve2093 solve2094
theorem solve2091 : AffineWireTree.Solves t2091 goal := N2091.conclusion
theorem solve2090 : AffineWireTree.Solves t2090 goal := N2090.conclusion
theorem solve2089 : AffineWireTree.Solves t2089 goal := AffineWireTree.combine t2089 l2089 goal solve2090 solve2091
theorem solve2088 : AffineWireTree.Solves t2088 goal := AffineWireTree.combine t2088 l2088 goal solve2089 solve2092
theorem solve2087 : AffineWireTree.Solves t2087 goal := N2087.conclusion
theorem solve2086 : AffineWireTree.Solves t2086 goal := N2086.conclusion
theorem solve2085 : AffineWireTree.Solves t2085 goal := AffineWireTree.combine t2085 l2085 goal solve2086 solve2087
theorem solve2084 : AffineWireTree.Solves t2084 goal := N2084.conclusion
theorem solve2083 : AffineWireTree.Solves t2083 goal := AffineWireTree.combine t2083 l2083 goal solve2084 solve2085
theorem solve2082 : AffineWireTree.Solves t2082 goal := AffineWireTree.combine t2082 l2082 goal solve2083 solve2088
theorem solve2081 : AffineWireTree.Solves t2081 goal := AffineWireTree.combine t2081 l2081 goal solve2082 solve2097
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
    have v1747 : Valid t1747 x := by
      refine push_valid 38 t1746 ⟨l1746, false⟩ x v1746 ?_
      change 0 ≤ evalLinear l1746 x
      rw [e1746]
      exact hpos 4920 (by decide)
    have e1747 : evalLinear l1747 x = signedMass w 5816 := eval_mask w 5816 l1747 (by decide +kernel)
    have v1977 : Valid t1977 x := by
      refine push_valid 38 t1747 ⟨negLinear l1747, true⟩ x v1747 ?_
      change 0 < evalLinear (negLinear l1747) x
      rw [evalLinear_neg, e1747]
      exact neg_pos.mpr (hneg 5816 (by decide))
    have e1977 : evalLinear l1977 x = signedMass w 4796 := eval_mask w 4796 l1977 (by decide +kernel)
    have v2081 : Valid t2081 x := by
      refine push_valid 38 t1977 ⟨negLinear l1977, true⟩ x v1977 ?_
      change 0 < evalLinear (negLinear l1977) x
      rw [evalLinear_neg, e1977]
      exact neg_pos.mpr (hneg 4796 (by decide))
    exact solve2081 x (fun j => hw.nonneg _) (weights_mass w hw) v2081
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H4 := W113Vega13.PhysicalCase.solution
