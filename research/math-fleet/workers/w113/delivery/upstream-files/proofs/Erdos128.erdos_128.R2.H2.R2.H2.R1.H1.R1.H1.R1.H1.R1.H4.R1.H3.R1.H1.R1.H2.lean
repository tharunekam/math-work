import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
def t8832 := AffineClosure.negative t0 l0
def l8832 : Linear 13 := ![1,1,-1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t8833 := AffineClosure.positive t8832 l8832
def l8833 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8834 := AffineClosure.positive t8833 l8833
def l8834 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t8835 := AffineClosure.positive t8834 l8834
def l8835 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t8836 := AffineClosure.positive t8835 l8835
def l8836 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t8954 := AffineClosure.negative t8836 l8836
def l8954 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t8955 := AffineClosure.positive t8954 l8954
def l8955 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t8956 := AffineClosure.positive t8955 l8955
def l8956 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t8957 := AffineClosure.positive t8956 l8956
def l8957 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t8958 := AffineClosure.positive t8957 l8957
def t8959 := AffineClosure.negative t8957 l8957
def t8960 := AffineClosure.negative t8956 l8956
def l8960 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t8961 := AffineClosure.positive t8960 l8960
def t8962 := AffineClosure.negative t8960 l8960
def t8963 := AffineClosure.negative t8955 l8955
def l8963 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t8964 := AffineClosure.positive t8963 l8963
def l8964 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t8965 := AffineClosure.positive t8964 l8964
def t8966 := AffineClosure.negative t8964 l8964
def l8966 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8967 := AffineClosure.positive t8966 l8966
def t8968 := AffineClosure.negative t8966 l8966
def l8968 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,-1,-1]
def t8969 := AffineClosure.positive t8968 l8968
def t8970 := AffineClosure.negative t8968 l8968
def t8971 := AffineClosure.negative t8963 l8963
def l8971 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t8972 := AffineClosure.positive t8971 l8971
def l8972 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8973 := AffineClosure.positive t8972 l8972
def t8974 := AffineClosure.negative t8972 l8972
def l8974 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8975 := AffineClosure.positive t8974 l8974
def t8976 := AffineClosure.negative t8974 l8974
def t8977 := AffineClosure.negative t8971 l8971
def t8978 := AffineClosure.negative t8954 l8954
def l8978 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8979 := AffineClosure.positive t8978 l8978
def l8979 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t8980 := AffineClosure.positive t8979 l8979
def l8980 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t8981 := AffineClosure.positive t8980 l8980
def t8982 := AffineClosure.negative t8980 l8980
def t8983 := AffineClosure.negative t8979 l8979
def l8983 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8984 := AffineClosure.positive t8983 l8983
def l8984 : Linear 13 := ![-1,1,-1,-1,1,1,1,-1,1,1,-1,1,-1]
def t8985 := AffineClosure.positive t8984 l8984
def t8986 := AffineClosure.negative t8984 l8984
def l8986 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t8987 := AffineClosure.positive t8986 l8986
def t8988 := AffineClosure.negative t8986 l8986
def l8988 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8989 := AffineClosure.positive t8988 l8988
def l8989 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8990 := AffineClosure.positive t8989 l8989
def t8991 := AffineClosure.negative t8989 l8989
def t8992 := AffineClosure.negative t8988 l8988
def t8993 := AffineClosure.negative t8983 l8983
def l8993 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t8994 := AffineClosure.positive t8993 l8993
def t8995 := AffineClosure.negative t8993 l8993
def l8995 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t8996 := AffineClosure.positive t8995 l8995
def t8997 := AffineClosure.negative t8995 l8995
def t8998 := AffineClosure.negative t8978 l8978
def l8998 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t8999 := AffineClosure.positive t8998 l8998
def l8999 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t9000 := AffineClosure.positive t8999 l8999
def l9000 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t9001 := AffineClosure.positive t9000 l9000
def l9001 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,-1,-1,1]
def t9002 := AffineClosure.positive t9001 l9001
def t9003 := AffineClosure.negative t9001 l9001
def t9004 := AffineClosure.negative t9000 l9000
def t9005 := AffineClosure.negative t8999 l8999
def l9005 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,-1,-1]
def t9006 := AffineClosure.positive t9005 l9005
def l9006 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t9007 := AffineClosure.positive t9006 l9006
def t9008 := AffineClosure.negative t9006 l9006
def t9009 := AffineClosure.negative t9005 l9005
def t9010 := AffineClosure.negative t8998 l8998
def l9010 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,1,1]
def t9011 := AffineClosure.positive t9010 l9010
def t9012 := AffineClosure.negative t9010 l9010
def l9012 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t9013 := AffineClosure.positive t9012 l9012
def l9013 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,1,1,1,-1]
def t9014 := AffineClosure.positive t9013 l9013
def t9015 := AffineClosure.negative t9013 l9013
def l9015 : Linear 13 := ![-1,1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t9016 := AffineClosure.positive t9015 l9015
def t9017 := AffineClosure.negative t9015 l9015
def l9017 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,-1,-1]
def t9018 := AffineClosure.positive t9017 l9017
def t9019 := AffineClosure.negative t9017 l9017
def l9019 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t9020 := AffineClosure.positive t9019 l9019
def l9020 : Linear 13 := ![-1,1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t9021 := AffineClosure.positive t9020 l9020
def l9021 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t9022 := AffineClosure.positive t9021 l9021
def t9023 := AffineClosure.negative t9021 l9021
def t9024 := AffineClosure.negative t9020 l9020
def l9024 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t9025 := AffineClosure.positive t9024 l9024
def l9025 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t9026 := AffineClosure.positive t9025 l9025
def t9027 := AffineClosure.negative t9025 l9025
def t9028 := AffineClosure.negative t9024 l9024
def t9029 := AffineClosure.negative t9019 l9019
def t9030 := AffineClosure.negative t9012 l9012
end W113Vega13.C00

namespace W113Vega13.C00.N8958
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8958
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8958.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4655874aa4d1ff58adc,0x1001010121100,[.raw 2 0x1f7775f 25 0x1340133013006053305320a30052f14240220061d02100f11]⟩,⟨2,0x112d5d4d3becad573f0,0x110011000211,[.raw 2 0x35f5ff5 6 0x12e02013402]⟩,⟨2,0x2d17c22527d275e2568,0x1101001020011,[.raw 2 0x177dff5 21 0x1320205330a30052c0a240a220420021d04180a11]⟩,⟨2,0x2273e38234c1e1ce080,0x11011020011,[.raw 2 0x3d75ff5 19 0x5330a30052c0220041d021902180a0f013102]⟩,⟨2,0x17fa36d84a48577019c,0x1100100111200,[.raw 2 0x17df57f 8 0x131020130020904]⟩,⟨2,0xe97a5f3bca9658c928,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013102]⟩,⟨2,0xcb30168814835ba1d0,0x110101020011,[.raw 2 0x35ddff5 25 0x53305320a30052f14240220061d02100f1101340133013006]⟩,⟨2,0x94ad6d28e926a58344,0x10110121100,[.raw 2 0x3dd775f 21 0x5330a30052c0a240a220420021d04180a11013202]⟩,⟨2,0x24b79629f890cc4dffc,0x1001000111002,[.raw 2 0x1f7f57f 19 0x12f0219311930052e01290a240a1f0c1b3c0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8958.length) := [(0x1335046bfa5d7f3d88,1,42),(0x3e9eda2970f5c436130,1,50),(0x355eb11a7de095d0860,13,47),(0x89ce40db2e529bd3f00,14,34),(0x377036638744c72c7e8,15,47),(0x4355ed39af16a06cacc,15,51),(0x329b35c428c3c234000,16,44),(0x1f0cf6db4f5f56fe92c,16,47),(0x6c8fe5caa83fe71e10,17,34),(0x9ca2f6ccdeb17bef560,18,34),(0x843182419f0dd3f510,19,34),(0x51647442b552aaf5c6,19,39),(0xb93644d7dd92f00bb18,20,36),(0x5fa260212ad5ce6502,20,39),(0x5dcb332d052e219dee4,20,47),(0x4733f100873d25aa3ec,20,48),(0x7b8d2dc6a9ee9be83b0,20,51),(0xe5e06265818c58b7a8,21,48),(0x7521e2a94e2fda51b28,22,36),(0x5142c56971d4a50150,22,47),(0x83478cfc1f9637074cc,22,48),(0xadd02cd54e4b8e4710,23,35),(0xe73d77581ff1b6a8c,23,39),(0x1b3c4fab07b4d40a130,23,48),(0x2c1376c8e65847ae4c0,24,24),(0xc8ca36b94b31f82988,24,37),(0x2376f317f71bb8c178,24,38),(0xbc9dba81f5017cfad8,24,42),(0xbf9471a7ac705264be0,24,51),(0x1f6dc531a4aa95e6060,25,29),(0x47f40a90bf2a7c86bb8,25,34),(0x3a7a1bef400bf8c160,25,39),(0x17cd2b00ea63ecf3c,25,44),(0x150129fa763fc2e56c50,25,47),(0x5679df48b3736902750,26,48),(0x67d99647cd40f5e3e2c,27,48),(0x362d532b9634642d170,27,51),(0x4c7c0bf7d9fe0057590,28,36),(0x25b76d5716a22e50c2,28,39),(0x110aa70efecc14e87b4,28,51),(0x2dd366f69385fe496a8,29,29),(0x61a25078636024f500,29,32),(0x98a4f6d9079ff717bb8,29,36),(0x79f7321ccbdaef09e8,29,39),(0x3ab33568f13999c264,29,40),(0x876dfc3401a1b8049c,29,41),(0x121351fb9c1bab08cc0,29,50),(0x266a08d7f4bafe7b10,30,30),(0x568899520ddd6a01de0,30,35),(0xbdb2db4d8d058c92c94,30,50),(0x4b6b35b4d4c0ac43ee4,30,51),(0x346b072c32f09bd840,31,35),(0xb5ced1a84c6cc7e1094,31,48),(0x100cfcf4c6b0bbbcac,31,50),(0x43ec88d69a8bb50a4a4,31,51),(0x1fad1c60ab55d25fad8,32,32),(0x131674bede60398b9f0,32,36),(0x42041ab5ced8081ea4,32,39),(0x27f6da1ed5ce4d98c4,32,40),(0xc4202a9634e4ce9730,32,43),(0x37fd31a614fc457665c,32,44),(0x10b1d349e126175d39c,32,47),(0x1a42b3653aeb5fcac6c8,33,36),(0x3c9adc510eb3ab50ae,33,39),(0x14bff8fad9523282109c,33,47),(0x3f37ef43e646bdbb99c,33,48),(0xae8810f0851215893c,34,40),(0x52c10f3f2441e71ae0,34,42),(0x1af5f6d958daa343c44,36,38),(0x3877dca94685894eee,36,39),(0x31f80f0dbe195b6378,36,41),(0xbbc0aa0c7596cdd61c,38,47),(0x207af1e207b59915cf0,38,48),(0x54746f3cb5d9c5cb2,39,41),(0x297c417e6b7d02f4bf,39,43),(0x14d35f49f72554e4cd5,39,48),(0x517bfcb71c96b5b362,40,47),(0x7e194d27d12852eeb8,40,51),(0x66c79ac2d566fa1924,41,44),(0x6432863b938050c9ce,41,47),(0x21baa4dc336d6318fae,41,48),(0xc98e06045dfd8e991a0,43,44),(0x1266ad59f0d6bcece02e,50,50)]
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
theorem conclusion : AffineWireTree.Solves t8958 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8958

namespace W113Vega13.C00.N8959
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8959
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8959.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3687a74cab6d8d5a20,0x110021000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x2fb1cee5479f7728c,0x110012000011,[.raw 2 0x35f7ff5 31 0x134020a321e301e2f052b01271e2402210620061d02190c1802140c11281b]⟩,⟨2,0x321c74d9533427942,0x11011000211,[.raw 2 0x3d75ff5 8 0x130020904013102]⟩,⟨2,0x10dfcec64ad5dd4cda,0x11011020011,[.raw 2 0x3d75ff5 19 0x5330a30052c0220041d021902180a0f013102]⟩,⟨2,0xec3072b73ee2182f0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013102]⟩,⟨2,0x1efe726b2e1a2c9ff0,0x110011000012,[.raw 2 0x35f5ff7 27 0x134020a310a302d2f012a0a240a21021d041b0c18021402112817]⟩,⟨2,0xec376b607481812a,0x1000120111100,[.raw 2 0x1fdf55f 23 0x5330a310a30052c142402200219061814110134020904]⟩,⟨2,0xe9ef5b7f343a5cd5a,0x11011200011,[.raw 2 0x3d75ff5 34 0x1af3401c83001e12f022a08270196221420141e461d0a1c1e19461801c819013102]⟩,⟨2,0x1ada98f3815de4fa88,0x1101001020011,[.raw 2 0x177dff5 23 0x1320205340530052c05240a220420011d051805040a13]⟩,⟨2,0x185eadeb771c7adcf0,0x1101002010011,[.raw 2 0x177fdf5 25 0x13202233428302d2f022732240e20041d021c041b14182815]⟩,⟨2,0x79c86d2fc51fb52ca,0x1100100121100,[.raw 2 0x17df75f 19 0x1310205330a30052c0220041d021902180a0f]⟩,⟨2,0xbce69b735067e15e,0x1001000111002,[.raw 2 0x1f7f57f 19 0x12f0219311930052e01290a240a1f0c1b3c0f]⟩,⟨2,0x183627033047b2d67c,0x1001000121001,[.raw 2 0x1f7f77d 19 0x12f020534053205300220021d04180210050f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8959.length) := [(0x254faa4411e03d7e08,1,26),(0x223ec72e0605fc0740,1,33),(0x1e8fab24efbae726d8,1,42),(0x3edfc90e0c4aa87612,13,44),(0x4e071acd0b5b3f810,14,20),(0x3c48e50ee1c44dc384,14,36),(0xb282346bb713e5430,16,26),(0x637da94a88dae6734,16,50),(0x2e5edc6af86f34d2bc,16,51),(0x1342c4294678a7df6,17,39),(0x86bbe2ea0b69bb0cf4,17,47),(0x85ec654febb6df88,18,39),(0x4a51dc0b10afc7a94,19,39),(0x7c96be72aabdfae0e,19,50),(0x4a2735463f5e2eec0,20,23),(0x4671b45f335af6ce90,20,24),(0xa82b4b65da2b41dae,20,43),(0x5205941d8ebc756dd2,20,44),(0x9ac6d6957f81bcf790,21,48),(0x241cadfd6e8e8dd1ee,21,50),(0x32f4836a91f3cd8e54,22,36),(0xfa5b1a0e712f1aecc,23,29),(0x4d25bc1713ef81b520,23,34),(0x2dbb440edf242d37c0,23,44),(0xbb0668b6f4e76d80e,23,47),(0x2fd6f66d5d736e6aa0,24,24),(0x3609ebf78194c71d8,24,38),(0xe8fc67f5e64b9316,24,40),(0x42ff96aa15e06fd58,24,42),(0x75b7c7e7c1671fe978,25,29),(0x82b5f2c843c216a0d6,25,47),(0x3e44a40b1d09febc8c,26,34),(0x1e17d30a89fba6a93a,26,47),(0xb47a3d374bf7800fca,26,48),(0xc9136a93d4daf1c4,26,52),(0x5056c177cd9cdc53e4,27,34),(0x13a114c3f2c435780e,27,48),(0x6438e9b2a6684f284,28,29),(0x250d396c1b2d4bc7ea,28,48),(0xb365f1f646a1848c,29,30),(0x3ee444f13bd1b3e514,29,31),(0xb29bb59cd72e77b40,29,32),(0x27f4f95f40f08d367c,29,33),(0x9da67017fc4382e0a,29,38),(0x5735c890a6f3448c2,29,39),(0x94c53649c9999b90,29,40),(0x5700d9a7918207b0,29,41),(0x7bf1e42fcb179255c,29,42),(0x12ab6638c8717fa9a4,30,30),(0x27e57cca9c0bda25a,30,39),(0x3d22f4f2900b307e2,32,38),(0x63673bc046ad52b6e,32,39),(0x20e1e175e804c0904,32,41),(0x250d0b03ab5bafe564,32,52),(0x1c243fc7123ca98964,33,33),(0x1557cbbf19f78fdcb2,33,44),(0x9bc83bd56de3db251a,33,47),(0x3be6be8e0e315f6e9c,33,48),(0x39391ac9c43e0b546,33,52),(0x8e6c3e613e10c46b0,34,38),(0x16f752743de474dece,34,40),(0x4d7440e1d51e178ea,34,41),(0x131aec8bcd037f276a,36,38),(0x11970c7dfe645c85ce,38,47),(0xb00cd6c4e237222ec,38,48),(0x674f24f97f716bf83,38,52),(0xc090cf1aa8d65366,39,39),(0x1c68aae96c1ea55057,39,47),(0x23a4e65ac31154cc84,39,48),(0xa8f5d21337de28687,39,50),(0xa8e460cf0acb45473,39,52),(0x17bdac3cbd1444d7e1,40,48),(0xb97132589040fe813,41,44),(0x8b7ef767814f67b44,41,47),(0x84c306421b90e446d,41,48),(0x46afbdda14a597d09,41,49),(0x4a1e3167fc8248303,42,48),(0xb0ec3f9a968830287,42,49),(0x1ec0c8794d63fcbe4a,50,50)]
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
theorem conclusion : AffineWireTree.Solves t8959 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8959

namespace W113Vega13.C00.N8961
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8961
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8961.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x27dcd,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012e020904]⟩,⟨2,0x59021,0x2000100111100,[.raw 2 0x3fdf55f 13 0x134020132012e012c01250209]⟩,⟨2,0x36447,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020b04]⟩,⟨2,0x1ed8d,0x2111011000011,[.raw 2 0x3575ff5 13 0x132012e012c01250209013402]⟩,⟨2,0x1e27f,0x1001000111002,[.raw 2 0x1f7f57f 17 0x12f0219341e2e01290a240a1f0c1b3c0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8961.length) := [(12508,0,0),(23289,0,1),(23499,0,2),(24127,0,3),(25153,0,4),(24144,0,5),(23307,0,6),(23460,0,7),(22969,0,8),(23849,0,9),(23062,0,10),(23291,0,11),(24237,0,12),(12130,1,1),(24181,1,2),(23749,1,3),(23284,1,4),(23639,1,5),(24234,1,6),(24207,1,7),(24514,1,8),(23721,1,9),(24440,1,10),(24250,1,11),(23476,1,12),(0x1c711,1,25),(0x4f6053,1,36),(0x14397b,1,47),(12053,2,2),(23659,2,3),(23349,2,4),(23704,2,5),(24164,2,6),(24140,2,7),(24365,2,8),(23843,2,9),(24296,2,10),(24160,2,11),(23663,2,12),(12060,3,3),(24082,3,4),(24299,3,5),(23738,3,6),(23649,3,7),(23398,3,8),(24176,3,9),(23486,3,10),(23718,3,11),(24394,3,12),(0x6c2b22,3,36),(21751,3,39),(22691,3,40),(0x3fa80,3,44),(12654,4,4),(24107,4,5),(23298,4,6),(23301,4,7),(22930,4,8),(23956,4,9),(23018,4,10),(23284,4,11),(24276,4,12),(0x10d809,4,36),(0x5d1ddb,4,47),(12251,5,5),(23618,5,6),(23622,5,7),(23148,5,8),(24233,5,9),(23268,5,10),(23599,5,11),(24634,5,12),(12096,6,6),(24191,6,7),(24487,6,8),(23786,6,9),(24408,6,10),(24200,6,11),(23545,6,12),(12103,7,7),(24482,7,8),(23778,7,9),(24415,7,10),(24204,7,11),(23539,7,12),(0x440bd,7,34),(0x30a522,7,47),(12623,8,8),(23530,8,9),(25025,8,10),(24522,8,11),(22927,8,12),(12049,9,9),(23623,9,10),(23791,9,11),(24305,9,12),(12430,10,10),(24433,10,11),(23112,10,12),(12109,11,11),(23531,11,12),(38718,11,13),(0x90e5f,11,16),(0x208cd,11,29),(0x25fc1,11,32),(0x2d1cc1,11,35),(0x9a203,11,36),(0x1bcd6,11,41),(0x7555d,11,48),(12408,12,12),(0x3d98a,13,46),(0x2eeea,14,48),(0x5d49e,24,25),(15929,24,27),(0x338fc,24,29),(0x1c1b0,24,30),(0x2bf3f,24,31),(0x18cbf6,24,34),(0x224b4c,24,36),(0x1d6e7,24,39),(0x163e2a,24,47),(0x514eb,25,29),(0x20af1,25,32),(90772,25,46),(0x4c7bf,25,48),(0x2b369,27,48),(0x2897e,29,29),(0x1e4b8,29,32),(0x95a69,29,34),(0x61e58,29,36),(30760,29,37),(36552,29,39),(5366,29,42),(16517,29,46),(0x4ae2e,29,49),(51298,30,32),(0xc1390,30,35),(1574,30,38),(0x22fac,30,44),(0x236fe,30,47),(73458,30,52),(0x97ab4,32,36),(16387,32,39),(12903,32,40),(0x3d501,32,44),(0x28514,32,50),(0x27eff5,34,48),(0x2ffed9,35,35),(0x65d4ad,35,36),(0x54def,35,39),(0x1a7a5,35,40),(13471,35,41),(0x3972d0,35,44),(0x55ec04,35,47),(0x2ec864,35,50),(0x14d77c,36,44),(0x105f9f,36,50),(0xa21af,37,48),(171,39,39),(53713,39,44),(0x20946,39,46),(12524,39,48),(0x1da74,39,50),(38961,40,44),(11527,40,50),(0x261d3,43,50),(0xaae77,44,44),(0x79ad8,44,48),(0x139e3f,44,50),(0x2542a,46,46),(0x6dfd3,46,48),(0x12c59a,46,50),(0x1be6db,47,50),(0x2a0c9,48,50),(0x8662f,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(95409,![3,-3,4,-3,-4,-1,-1,-1,0,3,-2,0,0]),(157,![22,-17,-13,18,24,25,-17,-17,-40,13,-34,-18,32])]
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
theorem conclusion : AffineWireTree.Solves t8961 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8961

namespace W113Vega13.C00.N8962
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8962
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8962.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x60f61,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013102]⟩,⟨2,43781,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13102013402]⟩,⟨2,26347,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013102]⟩,⟨2,0x32957,0x2100100111100,[.raw 2 0x37df55f 6 0x13102012b02]⟩,⟨2,0x4f797,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0201340133013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8962.length) := [(23309,0,0),(45573,0,1),(45559,0,2),(45113,0,3),(45186,0,4),(45055,0,5),(44813,0,6),(45223,0,7),(45153,0,8),(45163,0,9),(44764,0,10),(45672,0,11),(45111,0,12),(22547,1,1),(45084,1,2),(45446,1,3),(45937,1,4),(45394,1,5),(45406,1,6),(45336,1,7),(45432,1,8),(45434,1,9),(45213,1,10),(45199,1,11),(45208,1,12),(0x14bdec,1,24),(0x92419,1,25),(0x829bf0,1,35),(0x41564c,1,36),(0x271dd,1,38),(23343,2,2),(44998,2,3),(44863,2,4),(45432,2,5),(44278,2,6),(45030,2,7),(44927,2,8),(44921,2,9),(45350,2,10),(46182,2,11),(46319,2,12),(22818,3,3),(45329,3,4),(45474,3,5),(45890,3,6),(45678,3,7),(45731,3,8),(45735,3,9),(45268,3,10),(45162,3,11),(44993,3,12),(0x15fd4b,3,44),(0x1c5e12,3,50),(22794,4,4),(45192,4,5),(45873,4,6),(45329,4,7),(45278,4,8),(45281,4,9),(46018,4,10),(44994,4,11),(45243,4,12),(22744,5,5),(45539,5,6),(45513,5,7),(45510,5,8),(45485,5,9),(45444,5,10),(45396,5,11),(45414,5,12),(23238,6,6),(45801,6,7),(45933,6,8),(45914,6,9),(45460,6,10),(44668,6,11),(44660,6,12),(22862,7,7),(45757,7,8),(45737,7,9),(45071,7,10),(45211,7,11),(44966,7,12),(3012,7,39),(22904,8,8),(45814,8,9),(45124,8,10),(45134,8,11),(44880,8,12),(22905,9,9),(45129,9,10),(45151,9,11),(44875,9,12),(23108,10,10),(45170,10,11),(45922,10,12),(22951,11,11),(45838,11,12),(23197,12,12),(4888,13,39),(0x89704,13,47),(0x3cb34,15,47),(0x45f15,16,47),(0xc5773,16,50),(0x121bb2,20,36),(0x21410,24,24),(0x2bec6,24,25),(94522,24,30),(0x16928b,24,34),(0xffa1a,24,36),(59904,24,39),(0x1e021c,24,47),(0x12f3fe,24,51),(0x230e50,24,52),(31345,25,25),(60931,25,29),(26441,25,30),(3556,25,39),(0x13d2b2,25,47),(0x4eedb,25,51),(0x925e3,25,52),(0x1a03a,29,30),(0x6a4b5,29,36),(0x205ed,29,50),(0x343b6,29,51),(0xd3241,29,52),(69477,30,43),(0x97fc7,30,44),(52231,30,50),(77581,30,51),(0x39f25,31,34),(99138,32,32),(0x1505af,32,35),(0x3f919e,32,36),(25858,32,39),(0x178d8d,32,47),(0x6cffb,32,48),(0x69cd2,32,50),(0x729c32,34,36),(0x3036f6,34,48),(0xe05e5,34,51),(0x2f1640,34,52),(0x209b4,35,39),(0x28afbb,35,44),(0x2dc4af,35,47),(9288,35,51),(0x617b2e,36,44),(0x277088,36,48),(0x41614c,36,49),(0x1133be,36,50),(0x7e544,37,48),(531,38,39),(30547,38,48),(643,39,46),(74723,39,48),(9480,39,50),(25557,39,52),(16861,40,48),(0x77b1b,44,44),(0x1bfcae,44,47),(0x1e6f3c,44,48),(0x3b23b,44,50),(0xa7436,44,52),(0x1cb38,46,48),(0xf7fa4,47,50),(0x106d57,48,48),(0x12957e,48,51),(0x1560e4,48,52),(0xed3cc,50,50),(0x385b48,50,51),(0x8388e,50,52),(0x187bc,51,51),(0x100da1,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(878,![26,0,7,6,-27,0,-8,13,12,12,-40,13,-20]),(449,![10,-6,40,-16,-13,-2,-37,-15,-19,-19,3,24,31]),(84307,![2,-3,2,-3,-2,-1,3,-1,0,0,0,-4,0]),(48420,![1,0,-3,-1,-2,2,1,4,-2,-2,0,0,2])]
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
theorem conclusion : AffineWireTree.Solves t8962 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8962

namespace W113Vega13.C00.N8965
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8965
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8965.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xe7cced254028823275e56,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13302012e020904]⟩,⟨2,0x1d5610ba6e66bce71ea444,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13302012b020b04]⟩,⟨2,0x3dc71b27b516acc0172b6,0x2100100111100,[.raw 2 0x37df55f 6 0x13102012b02]⟩,⟨2,0xf84d3069ac7832994842e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013102]⟩,⟨2,0x5dd1331e75175753d98e8,0x1100100111200,[.raw 2 0x17df57f 8 0x131020130020904]⟩,⟨2,0x143b5f9db2d6b0aebcde52,0x10011000112,[.raw 2 0x3df5fd7 31 0x130027d34643102932f012a042832240a1d281b0a1828130a12640b029319]⟩,⟨2,0xc317981699587a00625c,0x110011000112,[.raw 2 0x35f5fd7 26 0x12e0203f42f042a0127039024281f501d50181e141e1203db13]⟩,⟨2,0x1d2f917ae650b9233daca4,0x110110002110,[.raw 2 0x35d7fd7 8 0x13402012f020604]⟩,⟨2,0x3e4d6784ac26282eaffa,0x1101100111002,[.raw 2 0x175f57f 31 0x7d34643102932f012a042832240a1d281b0a1828130a12640b029319013002]⟩,⟨2,0x2abb17959f77e7c68c232,0x1001000112001,[.raw 2 0x1f7f5fd 8 0x12f020134020604]⟩,⟨2,0x33af08d40d008d8ab4c3c,0x1101000111002,[.raw 2 0x177f57f 21 0x12f020b04053314301424021d041b02170214190f]⟩,⟨2,0x87a325d5323759b2fdb6a,0x1001001112001,[.raw 2 0x1f7d5fd 8 0x12f020604013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8965.length) := [(0xb3940dee41386d748cbc8,13,13),(0x69b9b0f68eacbf7e4c117c,13,35),(0x45eb14d61d40c4d73b22c8,13,44),(0x2bde66d3880d6ca425838,14,18),(0x6bebc4d2d1186831aab0,14,39),(0x108e1848048af1e91e2ec2,14,47),(0x3269a973fa8a2a62cfc7c,15,25),(0x47c1d093974f85f40a518,16,26),(0x934e05724e5335818f884,16,32),(0x1262e05dd21c86bf8ec398,16,35),(0xc8aa6442b61e6eb32b00a,16,51),(0x416f46d0a1051b80dab1c8,16,52),(0xa26d2c82f207ce201a228,17,29),(0x1cf05679c1c83a5243636,17,39),(0x4a64e9d0654d14eeb38c,17,42),(0x675eb638a23015b7cd9c,18,38),(0x19298446c5736a4f780,19,34),(0x2ca92c938d5d0e591fcf2e,19,47),(0x4c16b62d1db15321972b4,19,50),(0x3f051050ec613152fe724,20,51),(0xbf32dd01d5617debaf750,20,52),(0x51ba8f198c4e6cf272e0f4,21,48),(0x13ed33e6b4094e0b946434,22,48),(0x192e1e7a6e2c938394e65c,23,29),(0x22b3cc655d8dd26e95fe0,23,35),(0x3a5b506fd59f3d9f28803c,23,47),(0x8283c5a66ef5f16726f22,23,50),(0x18b0e502c3f7fc5ea268,24,24),(0x5c98ffce3f223a5b6213c,24,34),(0x34b11cfeb05f52b3016,24,39),(0x6061a9457905539d054e,24,41),(0x3681afc2d4c7901b22f2c8,24,50),(0x25e325829bd53df0ad55c,25,38),(0x298b31e90f2d0adcdf4ba,25,41),(0x44d7a63a64092e33d6422,25,44),(0x9e70ae6fe431df11a2718,25,50),(0x2ba1fa24f1914d3f43eb5c,26,35),(0x4469417a7e7b5b200ae96e,26,47),(0x202837319b4d8b8c1b7fea,26,51),(0x37124b1c4691e1842911fe,26,52),(0x25067a1b5d2b064314e28,27,39),(0x1a37a742cd711293869fa,27,42),(0x10c64503e1b6ee876bcd2a,28,51),(0x1b172b315bb9ca4e3a540,29,29),(0xc7a1f376873bc79714190,29,30),(0xd573f08261b426143f34c,29,31),(0x1763fae255acfee2529eb4,29,32),(0xdcc0ec4c421bf1b8e5ae,29,38),(0x577e0fdfe590fbf60b1c,29,39),(0x35b3b737bfd8b50d4f622,29,41),(0xe736108c017854738560,29,42),(0x179eb1ad78b7d78560f214,30,44),(0x2ab7a920c43e5ba3a1812,30,50),(0x193cea4b78c0e646a833e6,30,51),(0x9b5a0f5e6ffab1bc2b070,31,32),(0x1ae1065d27ee493224edb6,31,47),(0x98ab4e5d8e950978cad10,31,48),(0x1ee4e1d0771d77b69fc108,32,36),(0x22593ce0dee129b3178d2,32,40),(0x182a276ca3a74467243d7c,32,44),(0x2d3b371e540a8b6b42b1f8,33,35),(0xcdd712d93296589cb8a48,33,47),(0x5f02ab1c7b7cb917d0ef2,33,50),(0x691b494141e71f802e6f8,33,52),(0x12e780334be1e1b9c92216,35,39),(0xea3bcd755ec3b3455b43a,35,41),(0xf3561279ea538d5834a54,36,38),(0x6e913613151c38edbd9e,38,39),(0x1cbce189e1cbf1091496,38,40),(0x99583ce932da4b7d9f1f8,38,47),(0x2f43d29ae29180e1b1eb6,39,46),(0x67669afacfd46a1911847,39,47),(0x5c57b3d5da26b266093ce,39,48),(0xd0e2a3d34b3ab8be93945,40,47),(0x8b95b8e6b6e48e00662d4,40,48),(0x2edc858c2061008022ba9,41,47),(0x8ef8f48b6f3586caea341,41,51),(0xc4831568363c20f34d9df,41,52),(0x52d67b10cd0278c1908,42,42),(0x85dfc7aaa92eeec4ea1b5,42,47)]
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
theorem conclusion : AffineWireTree.Solves t8965 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8965

namespace W113Vega13.C00.N8967
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8967
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8967.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xbf1b89b1400cef07380,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904013302]⟩,⟨2,0x62f65de3c7f7df4b7a,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013302]⟩,⟨2,0xadf5cf66f942e546f36,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013102]⟩,⟨2,0x1afbdcdf983fa9148684,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13302012e020904]⟩,⟨2,0x501287e9bfc41b274e4e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13302012b020b04]⟩,⟨2,0x130d51bcff726b641340,0x10110201100,[.raw 2 0x3dd7f5f 10 0x132020134020b020106]⟩,⟨2,0xc0dcd47c955a2f55894,0x110111200110,[.raw 2 0x35d5fd7 29 0x4b351930012a0129032732241e20141e0a1d141914180a137d19012f02]⟩,⟨2,0xd70a980cd7c7765d588,0x10110201110,[.raw 2 0x3dd7f57 10 0x1320201040134020b04]⟩,⟨2,0x9235a46d707f426a494,0x110111000112,[.raw 2 0x35d5fd7 21 0x3c2e012a012946240a210a1f0e1b0a187811012f02]⟩,⟨2,0x63723736d8f24ddd386,0x1021011000011,[.raw 2 0x1f75ff5 17 0x12b020535052f0420021d021802100a0d]⟩,⟨2,0x1004a60266450254b02c,0x110011000211,[.raw 2 0x35f5ff5 23 0x12e02193541331930322f02271a1d1a18061610116913]⟩,⟨2,0xeb745aee326fe49b4c6,0x1001000211001,[.raw 2 0x1f7fd7d 29 0x12f024b351930012a0129032732241e20141e0a1d141914180a137d19]⟩,⟨2,0x18742922e4d37a94886e,0x1001000111002,[.raw 2 0x1f7f57f 21 0x12f023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0xa18dc7a16a772f83cbc,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1340201040132020b04]⟩,⟨2,0x8ded8d48affcd22b9fa,0x110010001112,[.raw 2 0x35f7f57 29 0x13502030401af346433192f042a01276424321d0a1b0a182817029315]⟩,⟨2,0x22e861001354bc03ff08,0x120010000111,[.raw 2 0x37f7fd5 39 0x1350205ee33193202f72f02f72c04a62b072817270f2602e82002ac1d01961946173c1408cc1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8967.length) := [(0xd90c1942524421466ed4,1,16),(0x443eefaaf38793a982d4,1,26),(0x10b38e0c894b61b9b984,1,33),(0x6cc8625d48b3580fbba,1,41),(0x518f1a36f0b7aa164c64,3,16),(0xa4acbc2f8d66f6581f6,3,41),(0x2a1e75912a76541c4ed8,7,32),(0xd807f053ea8ddfedfc20,11,17),(0x132a27751966f8013cc0,13,25),(0x9affb87e5f96fac2228,13,30),(0x3894ac3882360b5ecf98,13,32),(0x9ea820ac32de2c60aaa8,13,44),(0x5e63a5fdb5ffaa69dc1c,15,44),(0x1255e24070571e4a5338,16,24),(0xcd7884159a67ce5f914,16,32),(0x4621c38de717ff01524,16,53),(0xb0e41a647b3ebb9e384,17,19),(0xca2de06ffb11ac6bb0a,17,39),(0x478a6022ab44f6b2510c,17,47),(0x3271dd0669735e8cdf94,21,53),(0xa24b77533c87be63cf0,22,25),(0x11bfd2d82f69c270e40,22,44),(0x3f693b4090950d4b0364,23,29),(0x50b28d5b35b58c104542,23,47),(0x29460d8499576cecb130,24,29),(0x68559a91b6a0480caf10,24,36),(0x273ae3a9c1826a0ec64,24,39),(0x157e5596f7476b5e99c,24,41),(0xe99b20377c9cc8c93830,24,50),(0x658d2322c4435242013e,24,51),(0x20230b965c29e13b2404,25,25),(0x1a8eca7ab505858a62d0,25,26),(0x41efd2ef8c097b873c,25,32),(0x1fa44c3dbb751bb814c,25,38),(0x2a4839e8ceb2a73129a,25,39),(0x23f76a7ff0420f60c27c,25,48),(0x14e93c54ba4a0126f9aa,26,44),(0x206803f37f1692c30148,26,47),(0xf4ae02efca9861d4a94,27,29),(0x50e42a6cba4865987d4,27,39),(0x161baf529ae8bc45f8e4,29,29),(0x3605b37ff55de8a6ef78,29,30),(0x2090311e42ab3e46ff10,29,32),(0x20984e35db9bbec78018,29,36),(0xd9d749ddeab41aa6c2,29,39),(0x35cef77d643ce5f4fba,29,42),(0x192ff4ed0efd251ac8d4,29,48),(0x34157d29fc9cfe89b0c4,29,51),(0x495f98b6cea2e6f148ac,30,32),(0x32e66a8bc25040a5b0a,30,39),(0x86e704a39914ece662b0,30,44),(0x977ce2c8d3ffb62865d2,30,51),(0x9257629168f4a5247260,31,47),(0x951401cc75603492d4c6,31,48),(0xfe85543a1bed3aaab7d8,32,36),(0x1568f667796f3c49ab6,32,41),(0x28e1c5f03870b089c140,32,44),(0xe22f13e9e795443ba76,33,53),(0xbbd4fb1a83f7b9c473a,35,39),(0x18369d190df55c3aa282,35,40),(0x2d69a7cd7e9b304bbd0,36,38),(0x46ef43594bcb88d5acb,38,44),(0x39806f1475fc3e605a,39,39),(0x104f156748934a680a31,39,47),(0x21613218184d1d5f23dd,39,48),(0xba1e7b8b9a60ad6b714,39,53),(0x3ec58be2631b4773c61,40,47),(0x8fe4e00059ee0315982,40,48),(0x79c0fed27d116a2b34a,40,51),(0x256f12b9eb56dd7a8f2,41,51),(0x8b4d7274d7c28a8b88c,42,53),(0x26ad80fa2ff034f54c1f,44,44),(0x258aafac51164aa7a310,44,48),(0x56809d54d0c326a2d81a,49,49),(0x256d00e7b5de502697dd,50,50)]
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
theorem conclusion : AffineWireTree.Solves t8967 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8967

namespace W113Vega13.C00.N8969
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8969
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8969.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x71f1e3e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13302012e020904]⟩,⟨2,0x17432b36,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13302012b020b04]⟩,⟨2,0x2e36579,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013102]⟩,⟨2,0x404a605,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904013302]⟩,⟨2,0x81da2c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e020133020904]⟩,⟨2,0x31baece,0x10110201100,[.raw 2 0x3dd7f5f 10 0x132020134020b020106]⟩,⟨2,0x4eb108,0x110110201100,[.raw 2 0x35d7f5f 10 0x132020b040134020104]⟩,⟨2,0x2952f6d,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013502]⟩,⟨2,0xe80c537,0x1001000111002,[.raw 2 0x1f7f57f 19 0x12f0219311930052e01290a240a1f0c1b3c0f]⟩,⟨2,0x14e4668,0x110111000112,[.raw 2 0x35d5fd7 19 0x19311930052e01290a240a1f0c1b3c0f012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8969.length) := [(0x43731,0,0),(0x87181,0,1),(0x8707b,0,2),(0x871fc,0,3),(0x86c1a,0,4),(0x87199,0,5),(0x8700d,0,6),(0x86b2a,0,7),(0x871d6,0,8),(0x87286,0,9),(0x87168,0,10),(0x8704d,0,11),(0x870fd,0,12),(0x43721,1,1),(0x86d8c,1,2),(0x8719d,1,3),(0x876b3,1,4),(0x86b77,1,5),(0x87600,1,6),(0x87474,1,7),(0x86b8a,1,8),(0x86b83,1,9),(0x86ec4,1,10),(0x263b628c3,1,11),(0x871b7,1,12),(0x4520d015,1,25),(0x16b3397a,1,34),(0x1c7d82c1c,1,36),(0x93f6696,1,37),(0xc94c394,1,39),(0xa6bb7295,1,47),(0x42eaca69,1,50),(0x4391b,2,2),(0x86f04,2,3),(0x86d3e,2,4),(0x87023,2,5),(0x87030,2,6),(0x86f87,2,7),(0x8701a,2,8),(0x87236,2,9),(0x870da,2,10),(0x86ffa,2,11),(0x86f86,2,12),(0x436e0,3,3),(0x87555,3,4),(0x87072,3,5),(0x86cfe,3,6),(0x87639,3,7),(0x86ff3,3,8),(0x86d21,3,9),(0x86e49,3,10),(0x87009,3,11),(0x86ea4,3,12),(0x190125a4,3,13),(0x15be99f07,3,34),(0xd1a2da9a,3,47),(0x2b48890d,3,51),(0x438eb,4,4),(0x8718d,4,5),(0x87053,4,6),(0x86c5f,4,7),(0x8721c,4,8),(0x86d67,4,9),(0x86fa8,4,10),(0x87061,4,11),(0x8726a,4,12),(0xce168ba,4,29),(0x43606,5,5),(0x875dc,5,6),(0x871a6,5,7),(0x86c1d,5,8),(0x86f29,5,9),(0x86ffc,5,10),(0x8702b,5,11),(0x87141,5,12),(0x4331f,6,6),(0x871e9,6,7),(0x8757f,6,8),(0x870f5,6,9),(0x86fcb,6,10),(0x87024,6,11),(0x86d1a,6,12),(0x433c4,7,7),(0x872db,7,8),(0x8711f,7,9),(0x87161,7,10),(0x8703a,7,11),(0x872b5,7,12),(0x435ec,8,8),(0x86ed3,8,9),(0x86fac,8,10),(0x87019,8,11),(0x87104,8,12),(0x43970,9,9),(0x870de,9,10),(0x8701f,9,11),(0x86f12,9,12),(0x43820,10,10),(0x87017,10,11),(0x86f50,10,12),(0x4380f,11,11),(0x87023,11,12),(0x53a845e5,11,13),(0x14098f215,11,35),(0x1f493a972,11,36),(0xcac8540,11,39),(0xc9391d37,11,47),(0x92b246f0,11,48),(0x6882f1f4,11,54),(0x4377e,12,12),(0xf1d451c,13,44),(0x271be2f2,13,47),(0x5abec6f,14,44),(0x52ea698,16,47),(0x65949dc,19,29),(0x162a86c,20,44),(0xc3c72b,21,44),(0xab2088a,24,25),(0xc902e11,24,29),(0x25929da3,24,35),(0x4f55dacd,24,36),(0x3544993,24,39),(0x1c4a3d7,24,44),(0x11fd05b4,24,47),(0x164ffc2b,24,50),(0x92b48a9,25,29),(0x25c83d3a,25,35),(0x99ac505,25,44),(0x94a6d42,25,47),(0x6f1752c,25,48),(0x16c4a36c,25,54),(0xa15a99,26,44),(0x56e90d3,27,29),(0x7292012,27,48),(0x5685df,29,29),(0x5d75ed5,29,30),(0xda8269,29,32),(0xc870425,29,36),(0x1db964,29,41),(0xf5fb866,29,50),(0x1052ed4c,29,54),(0x2eaa41ed,30,47),(0x1b543a95,30,54),(0x33693295,34,50),(0xfa061f52,35,36),(0x3d3502ad,35,37),(0xde8099,35,41),(0x1b9e500,35,42),(0x30b40cfc,35,43),(0x7b7e6a96,35,44),(0x49b85688,35,52),(0xfd6830f4,36,54),(0x5e7178,38,44),(0x85868ea,39,46),(0x1ad91d7,39,54),(0x1fbc07,40,54),(0x28786444,43,48),(0x35f50191,44,48),(0x9698eca,44,51),(0x489a9e2d,44,54),(0x2c1f23b4,46,46),(0x59bddd9,46,48),(0x212a8986,47,49),(0x360405bc,47,53),(0x2d606851,50,51),(0x58eb1d4,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x499c8f8,![1,0,4,-1,-4,0,1,-3,1,3,-3,0,0]),(0xb1b33f9,![3,0,1,-2,1,-1,-4,3,2,-1,-2,0,0]),(0x8cc42,![12,-34,24,-23,-40,2,-4,-8,0,33,11,0,-10]),(0x31c42,![21,-40,-1,-10,22,-33,38,32,-36,-12,-5,0,3]),(29456,![19,4,1,-33,18,13,-40,40,8,-3,-7,0,-20])]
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
theorem conclusion : AffineWireTree.Solves t8969 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8969

namespace W113Vega13.C00.N8970
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8970
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8970.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4c1f9,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13302012b020b04]⟩,⟨2,2704,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13302012e020904]⟩,⟨2,94142,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013102]⟩,⟨2,0x3ff7e,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013302]⟩,⟨2,32828,0x110110201100,[.raw 2 0x35d7f5f 10 0x132020b040134020104]⟩,⟨2,89023,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013502]⟩,⟨2,30992,0x110110201110,[.raw 2 0x35d7f57 10 0x132020b020106013402]⟩,⟨2,0x2b16f,0x1001000111002,[.raw 2 0x1f7f57f 19 0x12f0219311930052e01290a240a1f0c1b3c0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8970.length) := [(6985,0,0),(13691,0,1),(13152,0,2),(14075,0,3),(13945,0,4),(13030,0,5),(12655,0,6),(13539,0,7),(13473,0,8),(11933,0,9),(14048,0,10),(14314,0,11),(13784,0,12),(7394,1,1),(13603,1,2),(13356,1,3),(12840,1,4),(13077,1,5),(13491,1,6),(0x2fe89,1,7),(13217,1,8),(13126,1,9),(12920,1,10),(15070,1,11),(14476,1,12),(89150,1,13),(0x6c99b,1,36),(16171,1,39),(66984,1,40),(43590,1,43),(0x2ec17,1,44),(6302,2,2),(13609,2,3),(14225,2,4),(13354,2,5),(13707,2,6),(14095,2,7),(12995,2,8),(12673,2,9),(14141,2,10),(13972,2,11),(13944,2,12),(0x1bed27,2,54),(7013,3,3),(13449,3,4),(13150,3,5),(12910,3,6),(13110,3,7),(13771,3,8),(12752,3,9),(13516,3,10),(13689,3,11),(13415,3,12),(0x667dd,3,14),(0x49cdc,3,16),(0x123268,3,29),(0xbd740,3,32),(46915,3,39),(0xe12d5,3,43),(0x20d99c,3,44),(0x3f6aa,3,50),(0x5797e6,3,51),(6591,4,4),(13616,4,5),(13086,4,6),(12556,4,7),(13804,4,8),(13797,4,9),(13085,4,10),(12937,4,11),(12789,4,12),(0x5438c,4,30),(6871,5,5),(13691,5,6),(13738,5,7),(13544,5,8),(14048,5,9),(13552,5,10),(12633,5,11),(13066,5,12),(7534,6,6),(13471,6,7),(13477,6,8),(15389,6,9),(12367,6,10),(11905,6,11),(13499,6,12),(0x1b6ffd,6,29),(6511,7,7),(13674,7,8),(14342,7,9),(12887,7,10),(13488,7,11),(13234,7,12),(0x1e5490,7,44),(0x26dd5b,7,47),(6316,8,8),(12526,8,9),(14267,8,10),(14433,8,11),(13666,8,12),(7506,9,9),(13556,9,10),(12468,9,11),(13550,9,12),(6719,10,10),(12744,10,11),(12497,10,12),(7234,11,11),(14134,11,12),(0x783d5,11,29),(0xc5f25,11,44),(0x2f78a1,11,48),(7082,12,12),(0x3de35,13,29),(0x2fac6,13,44),(0x3e71e,13,48),(7834,16,29),(0x5051d,16,48),(94758,18,29),(73882,24,25),(0x19985,24,30),(0xfd0c5,24,36),(20721,24,47),(0x27a1f,24,50),(0x3a11a,24,54),(0x1c6b29,25,35),(0x7e81d,25,44),(49339,25,51),(57850,27,47),(0x333dc,27,48),(0x2e7aa,29,30),(73942,29,31),(0xdd499,29,35),(0xd846c,29,36),(1984,29,40),(20928,29,49),(0x3fb21,29,54),(96395,30,32),(0x52e54,30,44),(0x286c7,30,48),(0x6704b,30,49),(61662,30,51),(0x1617e9,31,35),(6455,31,47),(0x53ada,32,36),(0x93e7c,32,54),(34942,35,39),(0x13f906,35,44),(0x19aaea,35,53),(0xbfff2,36,44),(0x3f5d2,36,51),(0xc0966,37,48),(20002,38,48),(26717,39,46),(17888,39,47),(11106,39,48),(12145,42,48),(0x6608c,44,45),(0x1313ce,44,46),(0x63582,44,54),(0x163e50,46,48),(0x1c954,46,54),(0xa572a,47,53),(0xa7ee3,47,54),(0x33a75,48,54),(0x204b70,49,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(93,![15,1,30,0,-40,1,9,-31,6,29,-30,4,-4]),(20,![22,-1,0,23,-16,-8,-16,-12,-5,-29,15,40,3]),(1625,![25,-27,10,27,28,-14,7,-30,10,-24,-7,-40,-10]),(1567,![5,-10,-11,2,31,0,-40,13,9,-37,30,-3,-14]),(4241,![0,13,12,-11,9,-7,-16,3,32,12,-23,-40,-6]),(618,![15,40,10,1,-4,-18,-18,-1,9,-24,-21,32,28])]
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
theorem conclusion : AffineWireTree.Solves t8970 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8970

namespace W113Vega13.C00.N8973
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8973
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8973.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x4a521,0x211011000011,[.raw 2 0x3d75ff5 6 0x13302013102]⟩,⟨2,0x334a7,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013102]⟩,⟨2,0x3cb89,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13102013302]⟩,⟨2,0x19d80,0x110010000112,[.raw 2 0x35f7fd7 31 0x135022d30502f0a2b01274624042104200e1d161708140413081212116e1b]⟩,⟨2,13534,0x1001000211001,[.raw 2 0x1f7fd7d 29 0x12f024b351930012a0129032732241e20141e0a1d141914180a137d19]⟩,⟨2,0x1ca91,0x1001000111002,[.raw 2 0x1f7f57f 21 0x12f023c2e012a012946240a210a1f0e1b0a187811]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8973.length) := [(5875,0,0),(11617,0,1),(12076,0,2),(11356,0,3),(10991,0,4),(11868,0,5),(11467,0,6),(11402,0,7),(11999,0,8),(12122,0,9),(11115,0,10),(11501,0,11),(11424,0,12),(5855,1,1),(11640,1,2),(11601,1,3),(11569,1,4),(11628,1,5),(11664,1,6),(11672,1,7),(11654,1,8),(11655,1,9),(11632,1,10),(11660,1,11),(11637,1,12),(0x39d25,1,17),(0xcca1c,1,19),(0x29a6d,1,21),(0x5f2dc,1,23),(0x10f78d,1,25),(11734,1,30),(0x2b7a5,1,32),(0x19081,1,33),(0x1ee02,1,38),(48978,1,43),(0x183729,1,46),(0x666a10,1,49),(5779,2,2),(11330,2,3),(11708,2,4),(11115,2,5),(11019,2,6),(11941,2,7),(12679,2,8),(12687,2,9),(11236,2,10),(10968,2,11),(10651,2,12),(5956,3,3),(11950,3,4),(11917,3,5),(11947,3,6),(11371,3,7),(10837,3,8),(10737,3,9),(12302,3,10),(12106,3,11),(12379,3,12),(0x4d2f0,3,25),(0x32d34a,3,29),(0x3cb31,3,39),(0x2590bf,3,44),(0x4499a6,3,47),(0x10a79e,3,48),(0x165604,3,50),(0x1dc4dc,3,53),(5710,4,4),(12629,4,5),(12738,4,6),(10841,4,7),(9905,4,8),(10067,4,9),(12271,4,10),(12741,4,11),(13197,4,12),(59947,4,39),(5305,5,5),(10989,5,6),(12686,5,7),(12402,5,8),(12270,5,9),(11740,5,10),(11030,5,11),(10828,5,12),(5758,6,6),(12465,6,7),(11858,6,8),(11387,6,9),(12252,6,10),(11384,6,11),(11375,6,12),(5198,7,7),(10419,7,8),(10671,7,9),(11856,7,10),(12510,7,11),(12770,7,12),(0x4a7a1,7,53),(5890,8,8),(12391,8,9),(10537,8,10),(11799,8,11),(11523,8,12),(6221,9,9),(10486,9,10),(11320,9,11),(11185,9,12),(6180,10,10),(12250,10,11),(12560,10,12),(0x10a399,10,48),(5667,11,11),(11454,11,12),(5805,12,12),(0xd4ee9,13,36),(0x522ae,13,47),(0x677db,13,48),(0x35ad8,13,53),(0x4a28b,17,47),(0x43725,19,48),(0x969de,20,36),(1018,23,25),(0x29ea9,23,47),(0x57211,24,25),(29976,24,29),(0x15f980,24,36),(16347,24,39),(0x3888b,24,50),(0xf2c40,24,51),(0xba431,24,53),(0x8393c,25,29),(20629,25,39),(828,25,40),(1425,25,42),(0xb0b01,25,44),(0x14fff6,25,47),(0x289ef,25,48),(0x81309,25,50),(0x30ffc,25,51),(77288,28,48),(60408,29,31),(0x17da41,29,36),(0x11a790,29,51),(0x4152e,29,53),(0x1dd14,30,44),(0xf3f4f,30,48),(93702,31,47),(0x189cc,31,53),(0x23e7dc,32,36),(1729,32,39),(0x48fc1,32,47),(8143,33,39),(0x40de4,33,47),(0x23fae,33,48),(0x3cdd4,35,35),(0x164d19,35,49),(0x30677c,36,47),(0x2ae8c5,36,49),(0x1fe01f,36,52),(75261,38,47),(22149,39,49),(0x15a798,43,48),(0x8570d,44,50),(0x7b611,44,53),(0x1a5f8d,47,48),(0x30915d,47,49),(0x81ca5,48,52),(0x5b579,51,53),(0x7f751,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2917,![14,0,-7,29,3,10,-40,7,-11,-11,-8,-7,20]),(805,![16,0,23,-16,-32,0,-15,-7,31,40,-36,-15,-26]),(587,![4,0,-24,7,40,-32,-22,34,26,12,14,-22,-25]),(42775,![1,0,1,2,0,-2,-2,4,2,4,-3,-2,-3]),(170,![9,0,12,16,-5,-24,-15,35,25,40,-33,-15,-28]),(726,![1,0,40,-5,-11,-16,9,-12,-8,-4,-37,9,36]),(1453,![2,0,-15,-11,0,-19,24,-10,-23,40,6,24,-5])]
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
theorem conclusion : AffineWireTree.Solves t8973 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8973

namespace W113Vega13.C00.N8975
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8975
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8975.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x10ed0c6a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13102013302]⟩,⟨2,0x4e287f0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013102]⟩,⟨2,0x1afaf719,0x211011000011,[.raw 2 0x3d75ff5 6 0x13302013102]⟩,⟨2,0x34d3514,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013502]⟩,⟨2,0xaa1c1e,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013502]⟩,⟨2,0x6d8ed5c,0x1001000111002,[.raw 2 0x1f7f57f 19 0x12f0219311930052e01290a240a1f0c1b3c0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8975.length) := [(0x830e6,0,0),(0x106110,0,1),(0x10632a,0,2),(0x106155,0,3),(0x106113,0,4),(0x1060e9,0,5),(0x106229,0,6),(0x105f54,0,7),(0x106163,0,8),(0x10612a,0,9),(0x10602e,0,10),(0x10627d,0,11),(0x1062f9,0,12),(0x830f8,1,1),(0x106195,1,2),(0x106170,1,3),(0x1060cc,1,4),(0x106197,1,5),(0x1061de,1,6),(0x7ff3f52a,1,7),(0x10618d,1,8),(0x10617a,1,9),(0x1061d6,1,10),(0x1061bd,1,11),(0x10616f,1,12),(0xa2aac58,1,14),(0x2e14f658,1,17),(0x26ca2c0a,1,23),(0x1db68a97,1,24),(0x2e96be5f,1,25),(0x70308d3,1,26),(0x46090397,1,37),(0x2f595a7,1,39),(0xc21d8a,1,42),(0x1829d8e89,1,49),(0x82fc4,2,2),(0x10606f,2,3),(0x1060e7,2,4),(0x1060f8,2,5),(0x106301,2,6),(0x1060aa,2,7),(0x106220,2,8),(0x106646,2,9),(0x1060d9,2,10),(0x106246,2,11),(0x105d2c,2,12),(0x8305b,3,3),(0x1062ac,3,4),(0x106133,3,5),(0x10634a,3,6),(0x106057,3,7),(0x1060bd,3,8),(0x106143,3,9),(0x1061f2,3,10),(0x1061c1,3,11),(0x106203,3,12),(0x51666b6a,3,29),(0xa94841ce,3,34),(0x53e9b6f,3,39),(0x83158,4,4),(0x106186,4,5),(0x105f20,4,6),(0x106221,4,7),(0x106207,4,8),(0x105fb8,4,9),(0x1062dd,4,10),(0x106068,4,11),(0x1061f8,4,12),(0x8318e,5,5),(0x1061c9,5,6),(0x1061ef,5,7),(0x1060ff,5,8),(0x1061b8,5,9),(0x1061d1,5,10),(0x10615e,5,11),(0x106049,5,12),(0x8302a,6,6),(0x106134,6,7),(0x106241,6,8),(0x106173,6,9),(0x10614e,6,10),(0x106213,6,11),(0x105ffb,6,12),(0xb750db34,6,47),(0x8329c,7,7),(0x1060d7,7,8),(0x1061a9,7,9),(0x10619b,7,10),(0x106034,7,11),(0x10634c,7,12),(0x83084,8,8),(0x106022,8,9),(0x10610b,8,10),(0x10615b,8,11),(0x106360,8,12),(0x82fcc,9,9),(0x105db0,9,10),(0x106224,9,11),(0x1065d0,9,12),(0x831f9,10,10),(0x1060d9,10,11),(0x106380,10,12),(0x83142,11,11),(0x10603f,11,12),(0x82de4,12,12),(0x31c5ba1,13,48),(0x277bc03e,15,47),(0x134c2683,16,48),(0xc7c62b0,17,47),(0x87c3ec,18,48),(0x2f06e19,20,36),(0x2e6ea7b,21,48),(0x9008d3f,23,47),(0x1acc9635,23,48),(0x8b121d0,24,35),(0x9abf34ee,24,36),(0x17969a5,24,39),(0x2d9eef89,24,47),(0x3e705660,24,51),(0x7302c2,24,54),(0x2462ea18,25,29),(0x21d2cb6f,25,34),(0xc79ad1,25,39),(0x2dfdd4a1,25,44),(0x2aaac16f,25,47),(0x18f8a485,25,48),(0x1ccc47ac,25,50),(0xa6abf4,25,54),(0x2524a9c5,26,48),(0xdfcbfa7,28,48),(0x2fbfffd,29,29),(0xb2bdf6f,29,30),(0xae5bf68,29,31),(0x443b2758,29,36),(0x1ccd6be9,29,51),(0x14eece49,29,54),(0x4aa5d7,30,39),(0x105c507,30,44),(0x11e1f066,30,47),(0x18a6692c,30,48),(0xaede26,31,47),(0xabd218a5,32,36),(0xd9edea,32,39),(0x64b2821,32,44),(0x1f84c8f,32,47),(0x430e62a,32,52),(0x9790e7f7,34,36),(0x1c000d06,34,54),(0x3e3162bd,35,44),(0x13e77bfa6,35,49),(0x2d33ff7f,35,54),(0xc226508d,36,44),(0x19cda565,36,47),(0x144302c61,36,49),(0xc6c1f386,36,52),(0xe1975fd,37,48),(0x689013,38,48),(0x4afa32e,39,48),(0x31ca597,39,49),(0x2f5f78f,39,53),(0xaa142b,41,48),(0x958088d0,44,54),(0x8ae1a638,47,49),(0x65962acf,47,53),(0x9d0f3e0,50,54),(0x12d1673a,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xf377e7,![1,0,3,0,-1,0,-2,2,2,4,-4,-1,-4]),(0x25afc72,![2,0,3,0,-4,0,0,-3,1,2,-2,1,0]),(0x2d055b,![5,0,2,17,7,1,18,-40,-10,-30,17,15,2]),(0x618b6,![2,0,-33,-28,16,-11,40,-15,-5,36,5,8,-16]),(0x6fd93,![30,0,27,-3,-27,-40,21,-36,13,37,-40,17,4]),(0x1a1ed2,![10,0,-22,6,-4,-5,-13,14,13,32,9,-4,-40]),(0x44c2c,![16,0,29,-11,-29,23,24,-24,-15,34,-40,30,-28]),(0x18a06e,![6,0,12,-4,7,8,8,-40,5,-34,5,1,9]),(95962,![28,0,-39,-12,18,-40,15,-30,11,24,22,18,-22])]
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
theorem conclusion : AffineWireTree.Solves t8975 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8975

namespace W113Vega13.C00.N8976
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8976
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8976.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4b7c2,0x211011000011,[.raw 2 0x3d75ff5 6 0x13302013102]⟩,⟨2,0x2f2e2,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013102]⟩,⟨2,0x32579,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13102013302]⟩,⟨2,74748,0x10110201110,[.raw 2 0x3dd7f57 16 0x132020104013601330131012f012e0a]⟩,⟨2,47216,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013502]⟩,⟨2,19939,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013502]⟩,⟨2,5041,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013602]⟩,⟨2,8467,0x1101001210001,[.raw 2 0x177ddfd 16 0x13601330131012f012e0a0132020104]⟩,⟨2,26815,0x1101001210011,[.raw 2 0x177ddf5 16 0x13601330131012f012e02010c013202]⟩,⟨2,12854,0x1001000211011,[.raw 2 0x1f7fd75 16 0x12f0201040136013301320131012e0a]⟩,⟨2,96283,0x1001000111002,[.raw 2 0x1f7f57f 19 0x12f0219311930052e01290a240a1f0c1b3c0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8976.length) := [(1595,0,0),(3019,0,1),(3701,0,2),(2977,0,3),(2587,0,4),(3171,0,5),(3866,0,6),(2263,0,7),(3389,0,8),(3855,0,9),(2065,0,10),(2847,0,11),(2142,0,12),(1518,1,1),(2959,1,2),(2942,1,3),(2961,1,4),(2962,1,5),(2943,1,6),(3013,1,7),(2951,1,8),(2995,1,9),(2977,1,10),(2924,1,11),(2965,1,12),(0x83572,1,13),(0x60ab5,1,20),(0x62270,1,23),(0x68db4,1,24),(0x46ac2,1,26),(36651,1,27),(49871,1,38),(56151,1,42),(0x55311a,1,49),(0x1b721,1,54),(1383,2,2),(2994,2,3),(2826,2,4),(2926,2,5),(2417,2,6),(2960,2,7),(2817,2,8),(3099,2,9),(3174,2,10),(3778,2,11),(2519,2,12),(1171,3,3),(3098,3,4),(3127,3,5),(3248,3,6),(2902,3,7),(3475,3,8),(3379,3,9),(2470,3,10),(2388,3,11),(2831,3,12),(0x16f76a,3,29),(0x1a486b,3,34),(0x59607e,3,35),(35247,3,39),(0x3df27c,3,44),(0x89219,3,51),(0x997b0,3,52),(1725,4,4),(2834,4,5),(3245,4,6),(2852,4,7),(2813,4,8),(2401,4,9),(3372,4,10),(2782,4,11),(3461,4,12),(1367,5,5),(2281,5,6),(3630,5,7),(2593,5,8),(2987,5,9),(3148,5,10),(3646,5,11),(3363,5,12),(779,6,6),(3727,6,7),(1818,6,8),(2316,6,9),(3799,6,10),(5041,6,11),(3428,6,12),(1156,7,7),(3808,7,8),(2902,7,9),(3074,7,10),(1460,7,11),(2735,7,12),(0x79e21,7,47),(0x921b9,7,48),(1290,8,8),(2673,8,9),(3361,8,10),(3655,8,11),(3337,8,12),(1578,9,9),(3079,9,10),(4277,9,11),(2387,9,12),(1242,10,10),(1602,10,11),(3521,10,12),(1016,11,11),(1839,11,12),(1591,12,12),(0x1b974,13,47),(58257,13,48),(38572,13,50),(73251,15,47),(0x4ace1,15,48),(0x1e1c3,16,47),(84374,16,48),(0x9db3c,17,47),(0x24d71,20,48),(0x20eb6,21,48),(0x1f801,22,48),(0x59ecd,23,47),(0x3e862,23,48),(0x5d328,24,34),(0x1ef40e,24,36),(3343,24,39),(0x48a4c,24,47),(49242,24,50),(0xfdce7,24,51),(0x69a52,25,29),(0xaecda,25,34),(10982,25,39),(0x72f54,25,44),(0x7975f,25,47),(0x32faa,25,48),(69203,25,50),(14138,29,30),(0x3c53a,29,31),(0x1b4296,29,36),(0xf214a,29,51),(19101,29,53),(0x5171b,30,48),(0x40fe8,31,48),(0x1e88e3,32,36),(0x1e7ba,32,44),(422,33,39),(0x6cfc7,35,44),(0x170e7f,35,49),(0x1dad6,36,39),(0x19d4e2,36,44),(0x48a34e,36,47),(0x442aec,36,49),(0x218235,36,52),(30915,38,47),(28270,39,49),(62823,41,48),(0x1941c1,44,48),(0x716b6,44,49),(64826,44,50),(0x162687,47,49),(0x55bdd,49,50),(0x59cbe,49,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2134,![7,0,-21,0,8,2,-40,21,1,-21,25,6,-4]),(1634,![4,0,-16,10,3,2,18,-40,-1,-20,27,6,-7]),(243,![25,0,31,6,-26,6,8,-9,-11,40,-33,36,-29]),(1145,![18,0,-8,7,-4,-20,-40,29,-18,-7,13,37,18]),(2311,![13,0,18,-8,11,6,8,-32,-8,-40,-9,21,16]),(194,![40,0,5,0,-30,-16,-25,7,33,34,-28,7,-28]),(40744,![3,0,2,-1,-2,-3,-1,1,0,4,-3,3,0]),(779,![5,0,3,-1,6,-4,40,-39,-9,1,-5,14,-5]),(79,![2,0,-12,-40,9,-2,9,-6,32,13,-13,-31,-3])]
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
theorem conclusion : AffineWireTree.Solves t8976 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8976

namespace W113Vega13.C00.N8977
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8977
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8977.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x5d91c,0x211011000011,[.raw 2 0x3d75ff5 6 0x13302013102]⟩,⟨2,0x239bf,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013102]⟩,⟨2,0x58ad3,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13102013302]⟩,⟨2,0x1a492,0x1001000111002,[.raw 2 0x1f7f57f 19 0x12f0219311930052e01290a240a1f0c1b3c0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8977.length) := [(3018,0,0),(5920,0,1),(6901,0,2),(5719,0,3),(5072,0,4),(6233,0,5),(5365,0,6),(6182,0,7),(6678,0,8),(6568,0,9),(5153,0,10),(5583,0,11),(5992,0,12),(2998,1,1),(5969,1,2),(5977,1,3),(5910,1,4),(5992,1,5),(6020,1,6),(5992,1,7),(5965,1,8),(6003,1,9),(5975,1,10),(5967,1,11),(5985,1,12),(0x8a2fd,1,13),(0x60f2d,1,14),(0xe6c7a,1,17),(0x2f58b,1,23),(0x9c922,1,24),(0x233ed,1,26),(25611,1,31),(0xa1964,1,33),(17390,1,38),(0x36926b,1,43),(0x138007,1,44),(0x32bc7d,1,49),(3317,2,2),(6002,2,3),(5867,2,4),(5992,2,5),(4848,2,6),(6716,2,7),(6334,2,8),(7026,2,9),(5053,2,10),(6427,2,11),(4380,2,12),(2883,3,3),(5735,3,4),(6028,3,5),(6304,3,6),(5658,3,7),(6014,3,8),(5730,3,9),(5975,3,10),(5563,3,11),(6636,3,12),(2896,4,4),(5925,4,5),(6837,4,6),(5292,4,7),(5792,4,8),(5362,4,9),(6353,4,10),(5405,4,11),(7494,4,12),(0x66a4c,4,44),(0x15f547,4,47),(2918,5,5),(6082,5,6),(5882,5,7),(5791,5,8),(6263,5,9),(5867,5,10),(6393,5,11),(5588,5,12),(3015,6,6),(6201,6,7),(5767,6,8),(4689,6,9),(7210,6,10),(5708,6,11),(6277,6,12),(2857,7,7),(5996,7,8),(6884,7,9),(5148,7,10),(6054,7,11),(6028,7,12),(0x76848,7,44),(2958,8,8),(6775,8,9),(5380,8,10),(6600,8,11),(5108,8,12),(3513,9,9),(4798,9,10),(5734,9,11),(4902,9,12),(3498,10,10),(5620,10,11),(7430,10,12),(2430,11,11),(6778,11,12),(2683,12,12),(0x69b2e4,12,47),(0x2cf8f,13,44),(0x652d2,13,47),(0xb905d,16,48),(28426,17,39),(0x105371,17,47),(0xc57e4,18,48),(0x53ab0,19,48),(0x68a5c,21,48),(63896,24,25),(0x2d1023,24,36),(4110,24,39),(0x448ba,24,47),(0x10401a,24,51),(0x43d59,25,29),(0x12d572,25,34),(8763,25,39),(24998,25,47),(0x301a3,25,50),(0x52923,25,52),(5376,26,39),(0x219cb,29,35),(0x3f96f3,29,36),(23448,29,39),(0x14f8c3,29,46),(50377,29,47),(0x1f699a,29,49),(0x16665e,29,51),(0x16c1db,29,52),(0x62456,30,48),(5602,31,39),(0x319d2,32,35),(0x1cdbb7,32,36),(0x774dc,32,48),(0x831b1,33,47),(0x21793,33,48),(0x2b1826,34,35),(0x1b109d,34,36),(0x44e717,34,44),(0x3bb51,34,49),(0x2d8e7f,34,52),(0xe1ebb,35,35),(0x7b24e6,35,36),(0x1aa68b,35,44),(0x7d3f04,35,49),(0x6d4aaa,36,44),(0x335dbe,36,48),(0x102f06b,36,49),(14522,39,46),(76363,39,48),(0x46596,39,49),(93482,39,52),(19867,42,52),(0x1de7a1,43,48),(0x55a65,44,44),(0x6b073,44,50),(0x30b1ac,44,51),(0x1b0b6f,44,52),(0x265e99,47,48),(0x54f699,47,49),(0x26f7df,47,52),(0x108514,48,52),(0xe3d66,51,52),(0xdacd6,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(14923,![2,0,3,-1,-4,0,0,-1,2,3,-3,1,0]),(472,![21,0,28,-6,-40,2,-1,-13,16,28,-32,6,-3]),(71177,![2,0,3,-1,-1,1,-4,3,2,3,-3,0,-4]),(371,![16,0,29,-5,-6,6,-40,31,17,33,-31,-1,-39]),(476,![18,0,-16,15,20,-14,7,-3,-22,9,10,40,-33]),(352,![2,0,-14,9,33,6,-40,39,6,-13,14,-4,-36]),(16862,![3,0,3,2,1,-3,0,1,0,4,-4,4,-3]),(121,![11,0,-17,29,-20,31,9,-27,-29,-12,31,40,-31])]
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
theorem conclusion : AffineWireTree.Solves t8977 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8977

namespace W113Vega13.C00.N8981
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8981
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8981.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x8e74b,0x11021000011,[.raw 2 0x3d7dff5 10 0x1310201320224020b06]⟩,⟨2,47215,0x111021000011,[.raw 2 0x357dff5 10 0x131020b040132022404]⟩,⟨2,61320,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1320224040131020b04]⟩,⟨2,0x31cb5,0x1001020111100,[.raw 2 0x1f7f55f 10 0x1320201310224020b06]⟩,⟨2,0x19649,0x1001000111002,[.raw 2 0x1f7f57f 21 0x12f023c2e012a012946240a210a1f0e1b0a187811]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8981.length) := [(16496,0,0),(32785,0,1),(32328,0,2),(32497,0,3),(34065,0,4),(32914,0,5),(32987,0,6),(33179,0,7),(32735,0,8),(32717,0,9),(33108,0,10),(32214,0,11),(32745,0,12),(16514,1,1),(33122,1,2),(33271,1,3),(32838,1,4),(32930,1,5),(32996,1,6),(32845,1,7),(32836,1,8),(32848,1,9),(33107,1,10),(0xe51c8,1,11),(33079,1,12),(0x5622e,1,17),(0x1bb248,1,24),(22661,1,38),(0xcd06f,1,46),(16359,2,2),(33170,2,3),(33635,2,4),(32829,2,5),(32969,2,6),(33098,2,7),(32510,2,8),(32525,2,9),(33619,2,10),(32945,2,11),(33258,2,12),(0x9d627,2,49),(16912,3,3),(33528,3,4),(32597,3,5),(32636,3,6),(32824,3,7),(32069,3,8),(32098,3,9),(33748,3,10),(33606,3,11),(33530,3,12),(0xa3109,3,29),(0x338146,3,34),(0x44074d,3,47),(16251,4,4),(32811,4,5),(32710,4,6),(32286,4,7),(32833,4,8),(32781,4,9),(32341,4,10),(33431,4,11),(32740,4,12),(16528,5,5),(32943,5,6),(33200,5,7),(33259,5,8),(33247,5,9),(32853,5,10),(32813,5,11),(32932,5,12),(16272,6,6),(33391,6,7),(33154,6,8),(33169,6,9),(32873,6,10),(33123,6,11),(33111,6,12),(16353,7,7),(33459,7,8),(33472,7,9),(32508,7,10),(32826,7,11),(32650,7,12),(0x8c5af,7,29),(16819,8,8),(33613,8,9),(32726,8,10),(32349,8,11),(32763,8,12),(16804,9,9),(32748,9,10),(32374,9,11),(32762,9,12),(16481,10,10),(33705,10,11),(33138,10,12),(0x16cc5b,10,36),(16604,11,11),(33310,11,12),(0x4f431,11,16),(22589,11,29),(0x3f6503,11,34),(16544,12,12),(0xba19e,12,35),(129,13,39),(0x1bbb7,13,47),(0x11b174,16,35),(0x1fbfd8,16,36),(10529,16,39),(0x1368b5,16,46),(0xe7ab3,16,47),(0x7b3be,16,50),(70083,17,34),(0x95154,18,48),(0x2dc03,18,51),(28606,19,51),(0x2b348,20,35),(0x1db128,20,36),(0x1ecdc,20,50),(0x6a687,20,51),(0x36cb5,21,47),(0x20eca,21,51),(0xf8f27,22,36),(0x3af05,22,51),(0x5791b,24,44),(0xb7559,25,47),(0x400be,27,51),(0x35243,29,30),(0x314658,29,35),(0x3528f0,29,36),(20193,29,39),(0x3ba1e,29,49),(0x952ec,29,51),(27767,30,39),(0x4a68c,30,44),(0x9a398,30,47),(0xc00df,30,48),(19701,31,34),(56061,31,44),(0x2544fc,32,36),(19120,32,39),(0x1220ad,32,47),(0xd1e6b,32,48),(0x89609,33,51),(0x3fce9a,34,36),(0x5811f9,34,50),(95722,35,39),(0x1baa5a,35,47),(0x1e234c,35,48),(0x349fa5,36,44),(0x1ca8e8,36,52),(1704,39,39),(15438,39,43),(3403,39,44),(26908,39,46),(15231,39,48),(69774,39,49),(42319,39,51),(12413,42,51),(0x1e347c,43,47),(0x1ac7c6,43,48),(0x64c5e,43,51),(74418,44,48),(0x1ae5a,44,49),(0xffaa2,46,47),(0x34bb1,46,48),(0xaf70b,47,51),(0x18b1c3,48,48),(0xd86f7,48,49),(0x152813,49,51),(99218,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(438,![27,-6,17,-2,-40,7,5,-13,22,22,-30,6,-13]),(1063,![19,-11,-6,-37,-31,15,10,8,40,40,-34,-21,-20]),(97277,![2,0,1,-1,-1,-1,-4,2,0,0,0,2,1]),(663,![17,2,7,-11,-6,-9,-40,22,-1,-1,-5,18,12])]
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
theorem conclusion : AffineWireTree.Solves t8981 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8981

namespace W113Vega13.C00.N8982
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8982
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8982.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x291700469f2c05a2619d003ae,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1320224040131020b04]⟩,⟨2,0x7c2abe16c9e756cc109819fc,0x1100120111100,[.raw 2 0x17df55f 23 0x5340533052f0a2e0a2406180210020f140b0f13013102]⟩,⟨2,0x310dd938e745d8cc5a02be6c,0x1100102111100,[.raw 2 0x17df55f 23 0x53405330530052f052e0a2406110210020f0f13013102]⟩,⟨2,0x22143e453df0ac34d41691cea,0x11021000011,[.raw 2 0x3d7dff5 23 0x1310205340533052f0a2e0a2406180210020f140b0f13]⟩,⟨2,0x28e51c60cd1cf8451f22f37ca,0x1101001020011,[.raw 2 0x177dff5 23 0x1330205340530052e052c0a220220021d0418020f0a13]⟩,⟨2,0x5eae45c0065051d6885879c8,0x1101102111000,[.raw 2 0x175f57f 27 0x193419330f32052f01270126081d0218101208100a0b4617013002]⟩,⟨2,0x14bbd7be6d1ac8182a6508076,0x110101020011,[.raw 2 0x35ddff5 23 0x53405330530052f052e0a24061d0210020f0f13013202]⟩,⟨2,0xde62cd5d4e9deacc53df3b4a,0x100102111100,[.raw 2 0x37df55f 10 0x134020b020206012b02]⟩,⟨2,0x85cd1e6900195442b4608a4e,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020134020b020206]⟩,⟨2,0x737aa19572a00223516d458a,0x110012000111,[.raw 2 0x35f7fd5 34 0x12e0203c2347d2f642c01e12b01270426321d32182814281301821101fa0c05a319]⟩,⟨2,0x10f1f4a2c039fd7bae6b0e4da,0x1001020111100,[.raw 2 0x1f7f55f 10 0x1320201310224020b06]⟩,⟨2,0x12f4a50519008fe66de57be50,0x1001010121100,[.raw 2 0x1f7775f 23 0x13202053405330530052f052e0a24061d0210020f0f13]⟩,⟨2,0x121c1a3962f0e01a201376306,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040134020904]⟩,⟨2,0xb7dd2aa9fa548913e9a4e900,0x1011010002111,[.raw 2 0x1d77fd5 10 0x12c0202040134020b04]⟩,⟨2,0x3795f5e4ff9afa02121d35e8,0x10110121100,[.raw 2 0x3dd775f 23 0x5340530052e052c0a220220021d0418020f0a13013302]⟩,⟨2,0xca25ea5f6ee56d5bbd188598,0x1001100111002,[.raw 2 0x1f5f57f 26 0x3f42f042a0127039024281f501d50181e141e1203db13012e02]⟩,⟨2,0x742d91c8e38d21cfd301c066,0x100101112000,[.raw 2 0x37dd5ff 10 0x134020b04012c020204]⟩,⟨2,0xacba6cc166864141e46c00ea,0x110121000011,[.raw 2 0x35ddff5 10 0x1310224020b06013202]⟩,⟨2,0x6e510011487ae9ac647c6a76,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b0222040134020b020206]⟩,⟨2,0x5c974a1697e54a7006bce2a,0x11010200011,[.raw 2 0x3d77ff5 25 0x131022204053405330530052f052e0a2406110210020f0f13]⟩,⟨2,0xf610aa15563846630fbad4bc,0x1001000211001,[.raw 2 0x1f7fd7d 36 0x12f0201fa346433643003db2e062a04290a2702de223c205a1d14190182185a1003db1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8982.length) := [(0x20d1c6fb86cfa456a324f1a0e,13,44),(0xe412eceabf5c79335b6609d4,14,14),(0x1f899c6fde8892e5658a6030e,14,49),(0x2dfec6c474e9c9b38857559b0,15,15),(0x62a86a17d4bdda557e480b84,16,16),(0x12e954210404846d0ffd4f380,16,19),(0x460f92bd7024e93c316cbd6d4,16,26),(0x9cf5dcc0f6b2c0b14d492250,16,29),(0x4287354c3c695ac881743271c,16,33),(0x192df229a4b5bedffd82542a,16,42),(0x36ca2b26926b9f9f81be140ee,17,52),(0xe61ddf80bf75945a8008a418,18,32),(0x2229abe9356328d8312e46d8c,19,29),(0x4637e08c975151f40ac16a3c,20,25),(0x4c871a2d708614a04482abdc8,20,36),(0x497776d563070bc268a5b7658,20,52),(0x49b3ce9c53304accacddbff4e,21,48),(0x1d137057699329ab2af1a4606,21,51),(0x618aaa5d63b03b2f87e828c5c,22,36),(0x2fd41e719cf97b98f8751f14c,22,48),(0x5b991a061f251c08d388e1e4,23,47),(0x51782a624153afd0c2d0962e,23,48),(0x30805a45a887b5559a63de6a0,24,24),(0x306b911c51762ba73a2bb358,24,25),(0x27a956866126fd014b7f18d4,24,40),(0x5a77a84ab9c8407a58a2625a,24,42),(0x1323be4f44ce33f29d8300502,24,47),(0x691a1495a04457c3fcab55c0,25,26),(0x247b7676a35fb5cf271bc8d64,25,51),(0xc82ae7f5e2ba724ef1c3c17c0,26,47),(0x32a31db7e093500cd819a0e70,26,51),(0x625ff9040df15c1e95d7c823e,27,46),(0x5668c6900a8fbfbc59d64a0ae,28,52),(0xde064fa2a28d11766b543428,29,32),(0x8f770f42d971963fd26dfa0,29,40),(0x2dff9324fd2650cdeb5dafe4,29,41),(0x463f4f2b7e1318a832293e46,29,42),(0x51c45bfa9a2d3997c3cd34382,29,52),(0x1e97c8d81e6fb8a9358ae8650,31,32),(0xbc1004540c8614ab1820bd88,32,36),(0x21f3efc801b96d1278dac3e,32,40),(0x2efdfa3ca807cd344fb20f7c8,32,52),(0x767dfec1a6a81597c0e759ac,33,33),(0x4d6590ff82ad83b1f1896ef4,33,36),(0x2849bcfb7070579ce2543198,33,41),(0x86c640586002bd867b9923b08,33,47),(0x202b33aa2e4b44ba6876c3570,33,51),(0x1e6ea5eee0f5ccce770da5e8e,34,38),(0x108b1b1585eddd35591ebcc9a,34,39),(0x11422a197f2e626edc33d8782,34,40),(0x1cfbfddb64b99cacbe5374318,34,42),(0xa27d3695ae427369fc7e226c,36,38),(0x886b75e4b5c1d0ca09772e9,38,44),(0x1ecd10097635cc7b406db035,38,49),(0x8f1bdfd91403dc8bbbf50aec,38,52),(0x3917e2401022689487215ab,39,39),(0x4a905c1d91c240a428c5c18,39,42),(0x427becb4dca468ce1ccb3c78,39,46),(0x6bc17e33ddbccb506727dc27,39,48),(0x5dba39fc124a735f01e84288,39,49),(0xd326606839dc0fca23e0b980,39,51),(0x60492c418f11b2503681747d,40,44),(0x30e5acec5d50e120e0969061,40,46),(0x896a2031dfcd350e8121da4c,40,48),(0x8239d480a3ee07c004791f16,41,44),(0x138bf2f1558d8c83499ea0826,41,47),(0x870b063732051d0ee9709849,41,48),(0x666f9d3cc6d8375f80ed52f9,41,51),(0x9a9f61b3374e9b70e89ca8fa,41,52),(0x1e8d419652700803a889dce5,42,44),(0x6d9c87ec888c5393eb807f2b,42,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8982 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8982

namespace W113Vega13.C00.N8985
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8985
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8985.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x679e990ee3b7486e,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x4b3f2d6fa05db07a,0x11021000011,[.raw 2 0x3d7dff5 10 0x1310201320224020b06]⟩,⟨2,0x828853a3d0e1294,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1320224040131020b04]⟩,⟨2,0x1c737d6bd1621796,0x1100120111100,[.raw 2 0x17df55f 10 0x1320224020b06013102]⟩,⟨2,0x3c82d9951b56d4e,0x10011000112,[.raw 2 0x3df5fd7 21 0x130020f2f0a24021d021b021802120210140b0f11]⟩,⟨2,0xfbfccdeb2ee2faa,0x10110201100,[.raw 2 0x3dd7f5f 12 0x133020135012f012e020c08]⟩,⟨2,0x9257ff20daf11aa,0x1101100111002,[.raw 2 0x175f57f 21 0xf2f0a24021d021b021802120210140b0f11013002]⟩,⟨2,0x20fd5d6f131a4822,0x1010010201101,[.raw 2 0x1df7f5d 23 0x5340a330530142f052e142402200210060e0f13013502]⟩,⟨2,0x289252d0d9dcd0e,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x1350130012f020c080133020b04]⟩,⟨2,0x4eb8233b00e3f84,0x1101001210011,[.raw 2 0x177ddf5 12 0x135012f012e020c08013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8985.length) := [(0x393b5ea980ae30b0,1,13),(0x899fce465f954e88,1,17),(0x3011bceae4dd8128,1,25),(0xd0059c600c0781c,1,33),(0x1dd45d4410a12eb2c,1,52),(0x26541542a9c42f3c4,1,53),(0x441fe4ad61f6b204,11,14),(0x4ba870e4a344ee6c,11,16),(0xf9a3f69fbb4a79d8,11,27),(0x42f6407216895880,12,20),(0xb18790f32ec996e0,12,24),(0x169b5944ddb24af8,12,32),(0x20d3aeed296373b78,12,33),(0x2fdc80841ce7886c,12,50),(0x515cace446a7da778,12,52),(0x7b813897e436838,14,14),(0x85f11ba3c382114,14,17),(0xb48dcbc1cf121fc,14,24),(0x2146562aceda85e,14,39),(0x1dcc8aaca10c5ac,14,42),(0x70cc532c653fc1fa,14,47),(0x36435b56a7e07f7c,15,16),(0x2c8cae8f6a99c5f8,15,47),(0x1310bde8cb45ef80,16,16),(0x1ce25ff9c9e22c38,16,31),(0x2930a458614a3ca8,16,33),(0x36453a6ee435b840,16,36),(0x6843d8a748b750ba,16,46),(0xb182e23c8458a9b2,16,47),(0x619bdba4341423b2,16,52),(0x8575d3beb923b58,17,20),(0xcef684095e17848,17,24),(0x1d0845c5fb301908,17,29),(0x2b0cbd70d3602a0,17,39),(0x6b47e4ed7306b2a8,17,53),(0x63987ef9cc9723e,19,39),(0x2e15fbee7642d34,20,48),(0x5157d9afd5ec09d4,21,48),(0xae4c4567b5d6e70c,22,36),(0x1018dd85654ea0c0,24,24),(0x18b448b640a1394b0,24,34),(0xe6f02017b09c6f0c,25,47),(0x1939158452e91f4,27,39),(0x53648c79eecc6ca6,28,36),(0x5c2e51ad7e4fcae2,28,48),(0x60ffdaa6eb1c46c,29,32),(0x167f7e716ce443aae,29,36),(0x17041f85a64d6e6,29,39),(0x5992c9a806788ade,29,46),(0x8875e09678f4a748,29,52),(0x7c0b9bf4faaf73d8,31,36),(0x16d9db915faa4cc4,31,46),(0x3139ada0c2fed2e4,32,32),(0x734441994ef0359e,32,36),(0x510fbc9ee6f3aa5a,32,44),(0x14aa4e29f6c5756,32,47),(0x2a277d5e0fa631dc,32,48),(0x82939a0213381948,32,52),(0x46005d981ba63b6c,33,35),(0x6e0d94ad7b8ecb12,33,36),(0x142ef6fa0f6060a06,33,47),(0x448a71a7e68541c4,33,48),(0x13219b385017ebe14,35,44),(0x18e498fbac639523,36,39),(0x114ca49aa40768e5,36,42),(0x16d24d912df616508,36,44),(0x85c4d9090723e7e,38,47),(0x2a44d4ab829a99,39,39),(0x1eba2617d40d9f9,39,44),(0x20853b95b8be4d5b,39,48),(0x9adad9e48995f8e,39,49),(0xbf6dc4e84f3f2d1,40,47),(0xa636d504eaf67a5,41,47),(0x570960b8af478f,42,42),(0xb328d4f041915bb,42,47),(0x681701e223b3e689,43,47),(0x2175322c74867b32d,43,48),(0x358f9aa61b7f4501,44,46),(0x5d7d5f6c6c3f5c74,47,48),(0x245cba80fd159c8a,48,49),(0xdd6fdb65aeb4c304,52,52),(0x1c0f699dbf617532,53,53)]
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
theorem conclusion : AffineWireTree.Solves t8985 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8985

namespace W113Vega13.C00.N8987
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8987
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8987.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1bdc87515cb3916770d8,0x11021000011,[.raw 2 0x3d7dff5 23 0x1310205360a34052f0f2e1e2406180211020f1e0b1913]⟩,⟨2,0xb5a4ce5653732f0d7d0,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53605350534052e142402200219061814110131020b04]⟩,⟨2,0x178b9aacbf3ffebc01f0,0x1100120111100,[.raw 2 0x17df55f 23 0x5360a34052f0f2e1e2406180211020f1e0b1913013102]⟩,⟨2,0x1f71ef0de1eb6fcbf3e8,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x1b17191906c0890c5030,0x1001010121000,[.raw 2 0x1f7777f 21 0x13402053605350530052e0220041d021802130a11]⟩,⟨2,0x7990f6148de012f5920,0x11011000021,[.raw 2 0x3d75ffd 6 0x13102013602]⟩,⟨2,0x16e2dcf8c2224b7ef438,0x1020010001101,[.raw 2 0x1ff7f5d 25 0x1350219361934193219300129042764221e203c1d14197d15]⟩,⟨2,0x6919764c36050b49bc0,0x110011000112,[.raw 2 0x35f5fd7 26 0x12e0203f42f042a0127039024281f501d50181e141e1203db13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8987.length) := [(0x366f60a2b644eb91fe30,11,14),(0x26030f9d30ddc85d59b0,11,27),(0x4eeed939c23035ab18,11,42),(0x378c8ab0f35150e89330,12,33),(0xba01fc221b0ee2dc848,13,44),(0x664ce49a773c5f261688,13,47),(0x1313dd9678ad1d667f28,13,53),(0x1c65e7085416f57b7e20,13,54),(0x74370dbd8cfb80a0300,14,14),(0x17e1f0f6a277c23fdf0,14,39),(0x5828386d16bb32eb9c48,15,52),(0x2e3b68125c36a71f6b20,15,54),(0xa8deedcf5cf293ec040,16,18),(0x1b7a81ddc6530d8de70,16,30),(0x32d87f46414ef7bfa60,16,32),(0x885e466c23937c75ab8,16,47),(0x208f5ca631604a2e1998,16,52),(0x1aeabd2219f8af498fd0,17,29),(0x1fa848c10685d013028,17,39),(0x16b6a7a122b3b33e838,17,42),(0x84c50f456906dc123a,18,39),(0x48d279f90f3705a5940,19,20),(0x12508785a1208d721dc0,19,24),(0x1306e6a2123fabe15f38,19,48),(0x2fc18d11d23a37b33020,20,35),(0x19dcf930556a16b22730,20,54),(0x21377d716774ab5e5f78,21,47),(0x44dc7accf7acf2bef0,21,48),(0x38fc6085ecf32e9b5080,22,35),(0xdcf917b03aaec950b670,22,36),(0xe1b31d1f7362377e9d0,24,24),(0x3b813c52b39ea924ac10,24,34),(0xdbfd2b7e8666f98948,24,52),(0x20aab9fc22b108f8540,25,25),(0x1686f1479a4bfb158cb0,25,29),(0x43053439be49e27c678,25,39),(0xb93132abadce13b7ae78,25,47),(0x292e217aa7d8e63567e0,25,48),(0x172eb640ff771b6c2130,25,49),(0xbd71d3bcf9920d1b72,26,39),(0x676904eeec61f3df6910,27,34),(0x139e3cc5408526b8f98,27,42),(0x15203dcce9d52f5d0b50,28,36),(0xad46f28c241f639d250,29,29),(0xad02607aa000bb91320,29,30),(0xc51cbdefec1c7ba36b0,29,31),(0x1e79a50c7bc8bdf28c30,29,32),(0xd2b628653d5afafaee8,29,46),(0x3ed4495de11769919cb0,30,34),(0x85bc061e132688ae740,30,36),(0x3ab7d360897d9e937210,30,52),(0x2ae6c53fb87eedbb73e,31,39),(0xe6943d84ed34b36f4b0,32,32),(0x17c28037b8a944e207b0,32,36),(0x60986bd62f6e2fa872,32,39),(0x2288a0160ed0a59cae88,32,43),(0x34e4075a3b177e9b1310,32,47),(0x4b8adf69174b1a711f10,32,48),(0xb3ddb1d09bb694e35f30,33,35),(0xee69bb73a44a8997c930,33,36),(0x1f061df35eac774f7f0,33,39),(0x4673e972e0af8903d9c0,33,47),(0x390d16b42190fd58b220,33,54),(0x974327fec694c0135e8,34,42),(0x3b211f219a59a20f5e0,35,40),(0x605650ec96706106e8,35,41),(0xdf2d343ee0966b9eab8,36,40),(0x1c8f59f3ac1b9b1ab88,36,41),(0x4389eb37153dcf3157,38,39),(0x6f8081de145e4fd3498,38,47),(0x35dd718d552fbce5a08,38,54),(0xe3d015a97ee3347472,39,47),(0x12b352949f2f92977193,39,48),(0x2789c1f71d2bb03c5b5,39,49),(0x136ffb1fed766367371,39,53),(0x4571d8238549f02fa4,40,52),(0x14acc2458acfddf7520,40,54),(0x18fdcd834042c69d91c,41,49),(0x2f871225c52e02f4798,41,52),(0x316fe94394df028b4,42,42),(0x13118f0f6a8fc5e456c18,43,48),(0x1c1f967025668f958460,52,52),(0x51a69be3ccb3187bde90,53,53),(0x2f9140952d9f2db36e0c,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t8987 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8987

namespace W113Vega13.C00.N8990
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8990
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8990.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0xb5887c49727588507c,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0xc6e34a783c328b011a,0x11021000011,[.raw 2 0x3d7dff5 10 0x1310201320224020b06]⟩,⟨2,0x92e313615306aed50,0x111021000011,[.raw 2 0x357dff5 10 0x131020b040132022404]⟩,⟨2,0x6965d3ef8a5e946f3a,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1320224040131020b04]⟩,⟨2,0xb922326d852d0f11ca,0x110010001102,[.raw 2 0x35f7f5f 21 0x138020530052f0a24021d02190214021302110a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8990.length) := [(0x10b5aa479596537faa8,1,13),(0x12a186339a6b9f40778,1,32),(0x2b990ba68afeb8b49c,1,38),(0x6ad2bb017672d78664,2,14),(0x77e64dcc5c5577b56ac,2,56),(0x3e12cffb6bbe6c31f8,11,20),(0x32dbbd2886126556710,11,29),(0x23b663fb65fa79b4df8,12,13),(0x16f5261e79e433ca788,12,25),(0x1f3bd52d8217f70e2d8,12,52),(0x5b0a101e95d3a12988,13,32),(0x2168121f067a9638834,13,47),(0x104e42f140ce4082514,14,34),(0xd3a60594e4bb37a1f4,16,16),(0x1ab21d52ad67887c18,16,26),(0x88ce12122e0f1b6788,16,32),(0x6bbc14c4046465a590,16,33),(0x68b33c53abd8d836fc,16,47),(0x244d3d2d1b6ee94cdc,16,50),(0x11d488bc65407055e60,16,52),(0x48c058806ba099ca8,17,24),(0x32ec1dffa509d713d4,17,29),(0xc866d4e4e95f5b61e8,17,34),(0x15fe8a59ca308a39bc,17,39),(0x629c701dc7e7c5e676,17,53),(0xd5a918053a3eef1aa4,18,34),(0x4a8d9d8f77e74bb57c,19,29),(0x3badb321b0d86dc6520,19,34),(0x17dd15d64b4a7c4982,19,39),(0x15f338d98602df90fa,19,53),(0x7612cf64645450dc8,19,54),(0x1e88a2b93727dbaf810,20,36),(0x1b4ffa8578519ea0ff2,20,52),(0x1697b8ea9a6b7206134,22,36),(0x2e6018779e4fcd772c,24,24),(0x2e533c4444229bd56fc,24,34),(0xe83bae5616694c7ff4,25,29),(0xf44315794c9d13c332,25,47),(0x1e70fdf3fc705d7f08,25,48),(0xc2d5766928b4f961e0,25,52),(0x272f6b7951c7bf0bf4,26,34),(0xe12ef67d766061f2,27,39),(0xfd12616ecc299b86bc,28,36),(0x5ed185bfe245dddf40,29,32),(0x77d78e20a7dae6f6c4,29,35),(0x30dd9cca893aefe47b8,29,36),(0x10bb180207418fd86e,29,39),(0x67c367b12de85d10ec,29,46),(0x147eb2ac5873e134acc,30,47),(0x181248e1229fac3f49a,30,48),(0x51a7e3659c318f8c6,31,39),(0x8c118bc6ef6abb8b3c,31,48),(0x64709694f8be9489ac,32,32),(0x45bd2b7d556c0ca7d4,32,36),(0x159b5ba4d8b974df144,32,47),(0x10df651d024cdf4dec2,32,52),(0x4f3fc1a7b57f533662,32,53),(0x141329e5b99d507430,33,35),(0x7dcf22c7b0547c0042,33,53),(0x2ed6a709bc04117116,33,56),(0x234e9d87f0f879a10,34,42),(0xa0e5eac30c1ac2585c,34,56),(0xd352855c655fc865a0,35,43),(0x11e356cbab28569a272,35,44),(0x24bf0afe98bc119616,36,40),(0x173a2371ee5f1b245a,36,41),(0xd53e9f3f705d849e8,36,49),(0x2cf8e896c480de9a60,36,54),(0x4cf790f93855de5a,39,39),(0x728d458e6b08b67654,39,46),(0x21751bd2bfe3a76502,39,48),(0xd8a5710b01c352156,39,49),(0x1e49dd2f2269dd7624,39,54),(0x15fe02f9fc6cab8b18,39,56),(0x1c832cc2c256245f70,40,47),(0xa79d46ceba7b5cc20,40,48),(0x4214d654fd4b13a739,41,48),(0x91a97e53cfd7a7a9,42,42),(0xf7ec51e1c1cd9b3f,42,48),(0x7ea147c5d8c83964935,46,47),(0x2208e075b710ed17742,46,48),(0x1842f2d5719ffd2eb12,48,48),(0x9426d751f25fea070,48,54),(0x81115c1d8c02039f54,52,52),(0x7bd1991e1c02be5686,55,55),(0x1406f60e3886f720a55,55,56),(0xa50b7aeb0027610371,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8990 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8990

namespace W113Vega13.C00.N8991
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8991
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8991.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x6e42a1406121cc26a32278,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1320224040131020b04]⟩,⟨2,0x619ff9883ea9370044fe6,0x11021000011,[.raw 2 0x3d7dff5 10 0x1310201320224020b06]⟩,⟨2,0x8c4578ad55542481e986ca,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x22f0162fddbfc2cf688548,0x11021000001,[.raw 2 0x3d7dffd 14 0x136020138013701320224020b0a]⟩,⟨2,0x19b5cfeefc512dc2ee662,0x111021000001,[.raw 2 0x357dffd 14 0x136020b04013801370132022408]⟩,⟨2,0x3778142a32c59fc3b8dbc2,0x1100120111100,[.raw 2 0x17df55f 10 0x1320224020b06013102]⟩,⟨2,0x2fa316aa0531af499b39e0,0x10110201100,[.raw 2 0x3dd7f5f 12 0x133020138012f012e020b08]⟩,⟨2,0x6b2f13db33b6639d0faa36,0x110010001112,[.raw 2 0x35f7f57 29 0x137020a3814360f350a300a2f14240a220420021d06180e1304112319]⟩,⟨2,0x1adf75782b3ce64545e748,0x10011000112,[.raw 2 0x3df5fd7 29 0x13002643702c52f042a012701fa24501d501846121e1003c20b039015]⟩,⟨2,0x40601a3e426ac3ac8a1b76,0x1020010001101,[.raw 2 0x1ff7f5d 25 0x13502053805340a32052e01271e220a20141d081904102815]⟩,⟨2,0xf568f658be90600a9547c,0x2010010001101,[.raw 2 0x3df7f5d 8 0x135020138020b04]⟩,⟨2,0xb0704661611c5c5a91904,0x110010001121,[.raw 2 0x35f7f5d 6 0x13702013802]⟩,⟨2,0x3bfebc7482b996d2288370,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x138012f012e060133020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8991.length) := [(0x5a2d421ebb486db491eac,2,39),(0x28421b20c0583c8fc65f4,13,13),(0x154ac3d8670e446a692574,13,33),(0x1b67cf2a144cdd702792886,13,47),(0x64c2a890184b5884daa250,13,52),(0x287a8368023635c2e2af40,13,53),(0x257a615bd236d9f8c61d84,14,14),(0x5ee0584b5a8c6affae5cc,14,17),(0x1bb9f08c87fe5225c2eb24,14,46),(0x74ad995ba9765d08236c9c,14,55),(0x4416b250800d813dfdff44,15,16),(0xd43e54f01ea6a9bac02fc,15,32),(0xfd0d58635b4135d9807cfe,15,47),(0x4c0fe296f74e68de4a167e,15,52),(0x175e6537b78ebe6b651486,15,53),(0x60f6161a16c596107693c8,16,24),(0x5776c76cb0d9f179e7c8c,16,26),(0xc0e1856b58e3a7fff32808,16,33),(0x12d83239d7fa85c0beaa842,16,50),(0x4145080120341964b6ba0a,16,53),(0x162d5fe3438a2679831d84,17,17),(0x1a876fe35727fdd3e90d00,17,55),(0x1e99786f65b004976aaa1c,19,19),(0x261a997c23468aac56b354,19,29),(0x40ac08be62bf873b9aed2,19,46),(0x22f824d4831347060cc6bc,20,36),(0x80fea9243c329ecd373232,21,48),(0x3f2dfb780e13f7db7ff190,22,36),(0xb0f47acc962db4a6b1fab0,22,52),(0x9541f868b354fa98ad844,23,56),(0x307e28f625f7ac2cbaf8ec,24,24),(0x57c38281634d5b9084dbd4,24,29),(0x2c391c631767c9e2b2045c,24,32),(0xa48fdfff444a49096a26e8,24,34),(0x46c951afcc4f62d7ac64dc,24,56),(0x47eb7d40ff69cc9b96df8,25,29),(0x10647f2fbb0c7f7b67fc7f4,25,47),(0x92d017314e851af786d80a,25,48),(0x768ffd284ee2bc7af802e8,25,56),(0x75cd38d24e095e28c82c2a,26,56),(0x4f056638feeb306aeda65c,29,30),(0x76d7245ccdab548e32c028,29,32),(0xaba16615b094bc5b65ee8,29,42),(0x946b2c2e091e24e58ad44c,30,47),(0x1183cc32104dea6754ec6c,31,32),(0x1224fb1f859052bced64604,31,35),(0x271363e2ad6178558704da,31,47),(0x6a5b0cd1d9251b7dbb3074,31,53),(0x2e6f33df452a22029449ba,31,56),(0x5f2c5e986f45593d64b040,32,33),(0x259581639233d048b1e14,32,38),(0x2be3f9cafbe3b305f7a44,32,40),(0x3ab9c0347d094a8f4b465c,32,51),(0xf80a46600afaf701b057dc,32,52),(0x43058e9f119c8452c4ec12,33,52),(0x4c16458c759d3cf696c470,33,53),(0x4b88be3ded635f23821ce,34,38),(0xc598e1c9c1055279abec2,34,39),(0x3c8e3129fe6387918f0854,34,42),(0x90385ca515f73e59bb994,36,40),(0x295125e102249bcd833310,36,41),(0x1d13740e6b2eda83ded6c7,38,52),(0x6a665b1404cc93f53ee05,38,53),(0xaa11a58d23482be60e9f9,38,56),(0xca4f5e5e798fd83c842a,39,39),(0xebb91b32ca010f653c65,39,42),(0x44a26c662197979dd5b1da,39,46),(0xe1414b24aae0cffc41b8c,39,48),(0x23bf73b77c3dae87cac8a,40,47),(0xdd6e434d0b80329244336,40,48),(0x10738d9740361423695e0,40,53),(0x704f0bf4c040c6efdb31d,40,56),(0x1289f26fd6ccd05ed46a22,41,47),(0x79448bd3e1a0efef5c39e,41,56),(0x4df35f208849024e0ee51,42,54),(0x1ae6237457715e9cfab0147,43,48),(0xf04915285eb91893573899,51,51),(0x426ed6c3f4656a90f482f6,53,53),(0x5b1c05c10e15a01010d47c,54,54)]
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
theorem conclusion : AffineWireTree.Solves t8991 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8991

namespace W113Vega13.C00.N8992
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8992
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8992.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x58db9020eb8b33ce89d8e72,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x38d884dbf39ffeac9ec59be,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1320224040131020b04]⟩,⟨2,0x11d3f0bd3876130e53cc25c,0x11021000001,[.raw 2 0x3d7dffd 12 0x1360201320224020b020108]⟩,⟨2,0x14510a58ae507c040943a62,0x2010010001101,[.raw 2 0x3df7f5d 10 0x135020137020b020106]⟩,⟨2,0x171ddebd6123e12dde6e760,0x1020010001101,[.raw 2 0x1ff7f5d 27 0x13502053705340a32052e01271e220a20141d081904100a012817]⟩,⟨2,0xe79bc62beeca078120b108,0x1100120111100,[.raw 2 0x17df55f 10 0x1320224020b06013102]⟩,⟨2,0x3ef03514daf9b75b1fa936,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020137020304]⟩,⟨2,0x32df2a3eac43381fd9a578a,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013702]⟩,⟨2,0x4be772b3990748b6cf6e96,0x10110201100,[.raw 2 0x3dd7f5f 14 0x133020137012f012e020b02010a]⟩,⟨2,0xec2b34daae7a7b3f473b04,0x1001001210001,[.raw 2 0x1f7ddfd 14 0x137012f012e060133020b020106]⟩,⟨2,0x113159e773711fc88f339e8,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x137012f012e0201080133020b04]⟩,⟨2,0x9130cbf15a2c09c5bf8e64,0x1101001210011,[.raw 2 0x177ddf5 14 0x137012f012e020b02010a013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8992.length) := [(0x5d070db8d8a951914157f8c,1,25),(0x145e6b27af814f838965e68,1,26),(0x671257ce0c18d9b8960734,1,38),(0x67887ff2a23f377ce2cd2,11,42),(0x23b6eec8ed6154365334a80,13,33),(0xe69b0b212adde2aa97dbf02,13,47),(0x61486a67f84cb2ac28d528,13,48),(0x345661b48ae09e27e495914,13,52),(0x199af168438adf04d242404,14,14),(0x300743fd2bf392671f8d6,14,39),(0x52ebb03de32a7ffc39e0160,14,46),(0x2f44372e80b5da24b2b7398,15,16),(0x41eb8c09b7b8dbce452e7c,15,32),(0x539c13bc5a7171543219e00,15,47),(0x59d7b447e1e57ce0ba0f99e,15,52),(0x1baad39a2ebd3e5b69b6404,16,22),(0x2cd2732e53ec42f944e4be0,16,24),(0x137024fcc3d82df4f8e0cac,16,26),(0x1339084d7c9fc6698b926c,16,29),(0x3c91bad52bf012601fc3f58,16,33),(0x14859b4c31a682b281758f4,16,44),(0x184659f687fad05c8a54874,16,50),(0x114b142e3bc62095cd41d10,17,17),(0xda603ea3cd76c24ec9c9f4,17,29),(0x21c4a5b3c9ef284ce652c,17,39),(0x23955397fcc4fbf4a94ad30,19,19),(0x1e0ced404b4f93dbcac1f5c,20,24),(0x4f638cc37c73e5d3360be4,20,52),(0x40f443e0f09c673489f4ad6,20,55),(0x1e52a613b57921489922162,21,48),(0xfe53cb0f35f08be8d78ad0,22,48),(0xfaf0273d9bf793c4a4af60,24,29),(0x14554b9f2e8d17e5cc2365c,24,32),(0xf91b858f3325a94ec38884,24,34),(0x10bd7957e72299c3522c29c,25,29),(0x9f692ab7609db5b4d2c1ce8,25,47),(0x6688b93b296480197cb1170,25,48),(0x2f06e841cc2df5355523d0a,26,52),(0x8f01f1211d5cbe2761ceea0,27,34),(0x2c0b40f8ede344cb604f6,27,42),(0x262e56d707825fe9e25e2f8,28,36),(0x106f615e17d08313e846c34,29,30),(0x268d95aa0fecf49bea73738,29,32),(0x2eb1aa8ce18e0b4859793b8,29,36),(0x50a65e895577e0bcd09608,29,42),(0x1e6899203ce7c2bf5494be8,29,55),(0x174c7917f834ce63e4e8f2,30,52),(0x589f6b78e6646ccc12b960,30,54),(0x3f9cd4ee2d8d71bdaf1d612,31,46),(0xa513c31afbf20cacbee98c,31,53),(0xf4bf35f273006b41766b6c,32,32),(0x2c92de57c4486ca0b01d1a4,32,33),(0x887960d7edfc553fcf182,32,40),(0xb895654be40774248d963a,32,44),(0x3f87b5185eccd9dd1a6568a,32,47),(0x2cc337d59d07bcbf363f4ea,32,52),(0x746e40534d0dd112564c5f8,33,52),(0x387b9a609cf35817c6a977a,33,53),(0x196c7dd34160ea730c47bc,33,55),(0x6711fbf9a0bb329f2d4d20,34,38),(0x3a174bfed4013731e2c104,34,39),(0xb6397f676256b00528b956,34,42),(0x5cee7f8283a89b38b531da,35,39),(0x689a612f02e704a16778ca,35,40),(0xa9ab1ea6ce55fd61384cba,36,40),(0x4f11e518ed66befc72d508,38,47),(0xb8df104b0355b4116bd516,38,52),(0x2ff499ede51b2dfb8cbea,39,39),(0x28f56932852e0df21c612a9,39,46),(0x3abbfbc3a057caf3ae3c03,39,54),(0xbd087fdfa4366b2d690d2d,40,48),(0x2a2d60d838c1802ff2da7a,40,53),(0xae4efb832545fb9129f62a,41,47),(0x2270979731fe8334f12c4c,42,54),(0x183399b5558fc5f6ad2b667,43,48),(0x6d5c0aaeae28e29fb3c6185,44,46),(0x1e427b881497803eadb22b5,51,51),(0x1fe726acaa3a0ce0b072090,53,53),(0x4b3e29ab1798cdf7544c0a9,54,54),(0x4c350e9f50e446dbd1acf55,55,55)]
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
theorem conclusion : AffineWireTree.Solves t8992 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8992

namespace W113Vega13.C00.N8994
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8994
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8994.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x4a6e7,0x11021000011,[.raw 2 0x3d7dff5 10 0x1310201320224020b06]⟩,⟨2,49134,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1320224040131020b04]⟩,⟨2,0x2ffc5,0x1100120111100,[.raw 2 0x17df55f 10 0x1320224020b06013102]⟩,⟨2,88169,0x1001010111200,[.raw 2 0x1f7757f 6 0x13202013402]⟩,⟨2,0x2cddb,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x1a172,0x10011000112,[.raw 2 0x3df5fd7 21 0x130020f2f0a24021d021b021802120210140b0f11]⟩,⟨2,70641,0x110121000011,[.raw 2 0x35ddff5 10 0x1310224020b06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8994.length) := [(5571,0,0),(10442,0,1),(10786,0,2),(10839,0,3),(9969,0,4),(10541,0,5),(10422,0,6),(10887,0,7),(10476,0,8),(10499,0,9),(10041,0,10),(10758,0,11),(10448,0,12),(4846,1,1),(11615,1,2),(10014,1,3),(9417,1,4),(11221,1,5),(9859,1,6),(11268,1,7),(10120,1,8),(10134,1,9),(10956,1,10),(9492,1,11),(0x5c259e,1,12),(0x7bc7c,1,36),(0x1e29e,1,38),(0x2ca2a,1,43),(0x3f0803,1,48),(0xf8221,1,53),(5512,2,2),(9741,2,3),(11689,2,4),(10285,2,5),(10187,2,6),(9524,2,7),(10863,2,8),(10832,2,9),(10047,2,10),(11370,2,11),(10693,2,12),(5849,3,3),(9888,3,4),(10208,3,5),(10718,3,6),(11135,3,7),(10544,3,8),(10503,3,9),(10450,3,10),(10843,3,11),(9990,3,12),(4742,4,4),(11570,4,5),(9751,4,6),(11483,4,7),(9895,4,8),(9882,4,9),(11553,4,10),(8860,4,11),(11474,4,12),(0x209012,4,47),(5180,5,5),(10890,5,6),(9789,5,7),(10902,5,8),(10892,5,9),(10089,5,10),(10965,5,11),(10337,5,12),(5327,6,6),(11227,6,7),(10750,6,8),(10730,6,9),(10253,6,10),(10003,6,11),(9887,6,12),(0x2108cc,6,47),(4919,7,7),(10871,7,8),(10889,7,9),(10012,7,10),(11601,7,11),(9951,7,12),(5230,8,8),(10412,8,9),(10451,8,10),(10097,8,11),(10719,8,12),(5223,9,9),(10495,9,10),(10058,9,11),(10730,9,12),(5715,10,10),(10768,10,11),(10640,10,12),(4968,11,11),(10989,11,12),(0x1ab5cd,11,34),(0x152fb9,11,44),(5292,12,12),(19042,12,24),(0x8a622,12,32),(0x3d769,12,34),(0xb6dec,12,35),(0x3c564,13,36),(0x97f88,15,36),(0x38d83,16,17),(64759,16,24),(13567,16,25),(70968,16,35),(0x20031,16,36),(0x2966d,16,48),(0xa9a09,16,50),(0x2e0bf,17,29),(0x2b712,17,34),(2409,19,51),(0x27832,20,47),(1022,24,39),(0x6ab2b,24,47),(219,25,32),(21721,25,39),(0x126422,25,47),(0x317b8,25,52),(0x12b573,29,35),(0x18ae49,29,36),(5107,29,39),(0x3ddc8,29,53),(0xd07b0,30,36),(0x41724,30,47),(8784,31,39),(0x285ed,31,53),(0xfcfc5,32,35),(0x1251fc,32,36),(2509,32,39),(0xa0abc,32,47),(0xb2690,33,36),(0x9f0a95,34,36),(0xa4509,34,46),(0x220c8d,34,50),(0x23b974,34,53),(1063,35,39),(45187,35,43),(0x326bbd,35,44),(0x1a34fa,35,48),(0x1d48d,35,51),(0x50032d,36,44),(0x56b22,36,53),(15224,38,47),(6102,39,45),(18566,39,46),(36325,39,48),(79411,39,49),(868,39,51),(13548,39,53),(0x86457,43,48),(0x12cf36,44,47),(93097,44,53),(0x6e842,47,48),(0xe0947,47,49),(0x884c4,47,50),(0x14753d,47,53),(0x2391a,48,48),(0x11df04,48,49),(22681,48,52),(0x3cf91,49,53),(2551,51,53),(0x250c1,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(181,![25,-3,10,6,-27,4,-6,13,12,12,-40,15,-18]),(343,![3,14,38,-40,13,11,-30,-13,3,3,-7,-1,14]),(1422,![21,3,7,27,-5,-27,-40,4,-17,-17,23,34,16]),(20726,![0,3,-2,0,4,-2,1,-3,2,2,-2,3,-2]),(980,![4,32,-21,1,40,-19,7,-28,15,15,-15,34,-16]),(3376,![40,2,-6,-20,-10,-20,15,-15,-5,-5,9,-16,-1]),(1138,![12,-7,21,-18,-21,13,-40,17,14,14,-25,2,-19])]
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
theorem conclusion : AffineWireTree.Solves t8994 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8994

namespace W113Vega13.C00.N8996
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8996
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8996.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1ee57,0x11021000011,[.raw 2 0x3d7dff5 10 0x1310201320224020b06]⟩,⟨2,0x20047,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1320224040131020b04]⟩,⟨2,0x19b0a,0x1100120111100,[.raw 2 0x17df55f 10 0x1320224020b06013102]⟩,⟨2,0x283f4,0x1101021010011,[.raw 2 0x177ddf5 6 0x13602013302]⟩,⟨2,75815,0x110121000011,[.raw 2 0x35ddff5 10 0x1310224020b06013202]⟩,⟨2,0x24125,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,34970,0x1001010111012,[.raw 2 0x1f77577 10 0x12d0201040135020b04]⟩,⟨2,61176,0x1001010111210,[.raw 2 0x1f77577 10 0x1320201040135020b04]⟩,⟨2,93886,0x10120101100,[.raw 2 0x3ddf75f 6 0x13302013602]⟩,⟨2,58179,0x10011000112,[.raw 2 0x3df5fd7 21 0x130020f2f0a24021d021b021802120210140b0f11]⟩,⟨2,454,0x110011000112,[.raw 2 0x35f5fd7 27 0x12e0205350533192f052c0a24021f041d06180413021202101e17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8996.length) := [(9195,0,0),(21017,0,1),(20918,0,2),(20267,0,3),(19636,0,4),(21786,0,5),(21491,0,6),(20699,0,7),(21530,0,8),(21363,0,9),(21281,0,10),(20472,0,11),(21234,0,12),(10250,1,1),(20519,1,2),(20668,1,3),(21159,1,4),(20551,1,5),(20564,1,6),(20534,1,7),(20510,1,8),(20527,1,9),(20526,1,10),(20541,1,11),(0x101b9b,1,12),(0x4e28e,1,17),(0x6f386,1,18),(28026,1,25),(0x6a82a,1,37),(13674,1,38),(0xaaa24,1,43),(32867,1,46),(0x174b26,1,50),(0x4fd38,1,53),(0x10c845,1,54),(10175,2,2),(20523,2,3),(21372,2,4),(20670,2,5),(20546,2,6),(20489,2,7),(20606,2,8),(20478,2,9),(20583,2,10),(20240,2,11),(20504,2,12),(9943,3,3),(21133,3,4),(21111,3,5),(21675,3,6),(19962,3,7),(20947,3,8),(20941,3,9),(20440,3,10),(20497,3,11),(20199,3,12),(0x26fd28,3,35),(8909,4,4),(21243,4,5),(20518,4,6),(21935,4,7),(21453,4,8),(20942,4,9),(21057,4,10),(21224,4,11),(21030,4,12),(9714,5,5),(20104,5,6),(20685,5,7),(19875,5,8),(20089,5,9),(21143,5,10),(21041,5,11),(20964,5,12),(9435,6,6),(21785,6,7),(20261,6,8),(19818,6,9),(20984,6,10),(20177,6,11),(21042,6,12),(9731,7,7),(20504,7,8),(21070,7,9),(20338,7,10),(20821,7,11),(20359,7,12),(10041,8,8),(20377,8,9),(20734,8,10),(20868,8,11),(20815,8,12),(9941,9,9),(21123,9,10),(20240,9,11),(20749,9,12),(9712,10,10),(20797,10,11),(19973,10,12),(9807,11,11),(20540,11,12),(0x31432f,11,35),(0x3df504,11,36),(9967,12,12),(0x3c90e,12,13),(0xcb08a,12,33),(50400,12,54),(74454,13,17),(45735,13,47),(93557,14,48),(0xbae11,15,47),(73373,16,16),(0x283ba,16,24),(55017,16,36),(0x1dc8c,17,29),(0x1a418,17,32),(0x20a4f,17,44),(18421,17,54),(0x29aad,20,47),(21561,21,47),(0x2843f,23,47),(0x1e7e9,24,24),(0xde9cf,24,34),(0x93535,24,36),(22069,24,39),(0xb0d22,24,47),(0x6337b,24,53),(11860,25,39),(0x111040,25,47),(0x26aa5,25,48),(0x292b7,25,53),(5365,26,39),(96245,29,35),(0xe1323,29,36),(42747,30,47),(0xe6b32,32,36),(0xad3c9,32,47),(0x3583b,32,54),(0x80ec7,33,36),(0x28d58,33,47),(0x15ee3b,34,36),(26865,34,39),(0x1a1329,34,48),(0xfdfe3,35,44),(0x14c3cc,35,54),(21196,36,39),(0x114dfd,36,44),(0x3a834,36,50),(0x17ab4d,36,51),(35,39,39),(249,39,42),(544,39,44),(63092,39,48),(57802,39,49),(29658,39,51),(0x3c9d2,43,48),(0xc4db5,44,47),(0x8cc3c,44,48),(0xf19fa,47,49),(0x20f0c,48,48),(0x5a36c,48,49),(0xc7bd6,48,53),(0x26a4f,49,53),(31429,53,53),(0x7ec91,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(683,![26,0,6,3,-31,17,-4,16,10,10,-40,11,-25]),(645,![5,0,40,-38,-1,1,-29,-11,4,8,-4,-4,20]),(1275,![17,0,3,27,-17,-20,-40,29,-10,-21,16,-1,14]),(499,![31,0,10,2,9,-34,17,-18,-21,6,-2,40,2]),(112,![20,0,-4,-40,-25,-17,19,2,18,-36,32,-11,-30])]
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
theorem conclusion : AffineWireTree.Solves t8996 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8996

namespace W113Vega13.C00.N8997
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8997
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8997.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2003b,0x21011000011,[.raw 2 0x3f75ff5 12 0x131020136020c020b020408]⟩,⟨2,0x2abb6,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1320224040131020b04]⟩,⟨2,0x254e0,0x1100120111100,[.raw 2 0x17df55f 10 0x1320224020b06013102]⟩,⟨2,0x2b21b,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x1b991,0x1021011010011,[.raw 2 0x1f75df5 19 0x536052b022102190218040d0a0d0136020b04]⟩,⟨2,16687,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b020136020b020406]⟩,⟨2,3146,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x1ccfb,0x110121000011,[.raw 2 0x35ddff5 10 0x1310224020b06013202]⟩,⟨2,52735,0x110011000112,[.raw 2 0x35f5fd7 36 0x12e027d36643505d52f7d2c012a042802ac245a1f641d01be180182130a12281006d21b]⟩,⟨2,34369,0x10100201100,[.raw 2 0x3ddff5f 25 0x13602192e012801260a1e141a221914130a0d01aa0b018713]⟩,⟨2,26384,0x110100201100,[.raw 2 0x35dff5f 24 0x136020b04012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8997.length) := [(41452,0,0),(83092,0,1),(82462,0,2),(83547,0,3),(83327,0,4),(82403,0,5),(82592,0,6),(82925,0,7),(82194,0,8),(81850,0,9),(84327,0,10),(83049,0,11),(83267,0,12),(41470,1,1),(82908,1,2),(0x43b5f3,1,3),(82810,1,4),(83027,1,5),(0x2583a1,1,6),(83157,1,7),(82996,1,8),(82835,1,9),(82817,1,10),(82886,1,11),(0x31fcac,1,12),(0xa4887,1,13),(0x41bae,1,15),(0xa4ae7,1,17),(0x4bb7a,1,18),(0x1241e0,1,25),(1554,1,31),(0x338c87,1,36),(0x494cc,1,46),(0xe8508,1,50),(41369,2,2),(82917,2,3),(83614,2,4),(82658,2,5),(83487,2,6),(82276,2,7),(82635,2,8),(82968,2,9),(83449,2,10),(82914,2,11),(83119,2,12),(41454,3,3),(82589,3,4),(83045,3,5),(82332,3,6),(83453,3,7),(83051,3,8),(82730,3,9),(82670,3,10),(0x5fdfe9,3,11),(82764,3,12),(0x63d17,3,36),(24089,3,39),(0x398451,3,47),(0x308219,3,54),(40982,4,4),(83462,4,5),(82837,4,6),(83413,4,7),(83744,4,8),(83585,4,9),(81560,4,10),(83016,4,11),(82419,4,12),(41401,5,5),(83089,5,6),(82771,5,7),(82889,5,8),(82687,5,9),(83343,5,10),(82894,5,11),(83262,5,12),(42039,6,6),(82026,6,7),(83128,6,8),(84307,6,9),(82139,6,10),(82909,6,11),(82610,6,12),(0x277c03,6,47),(41772,7,7),(82726,7,8),(81728,7,9),(83716,7,10),(82851,7,11),(83403,7,12),(41514,8,8),(82668,8,9),(83230,8,10),(82842,8,11),(83344,8,12),(41853,9,9),(83275,9,10),(82933,9,11),(83156,9,12),(40926,10,10),(82942,10,11),(82188,10,12),(41459,11,11),(82879,11,12),(74272,11,16),(45702,11,39),(41367,12,12),(0x12f47a,12,36),(0x6d54a,12,46),(0x5ee97,12,47),(0x459f7,12,48),(30404,12,50),(0x2b50e,13,17),(0x8647c,13,36),(0x10a3ce,13,47),(0x2b8f4,13,48),(0x71c58,14,48),(0x2e119,15,47),(52469,16,16),(95502,16,24),(0x64871,16,36),(0x25aa1,16,47),(0x4ff23,16,50),(75911,17,29),(86904,17,32),(0xb1424,17,36),(69949,24,24),(0x1913c,24,25),(0xd6415,24,36),(0xa29a4,24,47),(0x2cbd7,24,54),(7072,25,39),(66984,25,44),(0xe345c,25,47),(50096,25,48),(0x5d0f3,25,49),(9139,25,53),(0x927af,25,54),(0x78fa0,29,36),(4109,29,39),(0x1fb53,30,54),(160,31,39),(28209,31,54),(0x28b8b,32,35),(0x203aad,32,36),(0x72c03,32,47),(37084,32,54),(0x25098,33,35),(0x4aa1e,33,36),(14386,36,44),(0x91314,36,47),(61578,39,46),(74311,39,49),(59865,39,50),(76883,44,46),(0x76e3a,44,48),(0x83f40,47,48),(0x1196b7,47,50),(47941,48,54),(0xac58f,49,54),(0x1bd7d,50,53),(36586,51,54),(0x8cbd6,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(906,![27,-4,18,-12,-34,15,-11,17,17,20,-40,0,-19]),(27760,![0,0,4,-4,1,-1,-3,-1,0,0,1,0,3]),(1570,![21,7,-13,15,-8,-1,-40,32,-4,-36,14,0,4]),(359,![36,-5,8,0,-24,-18,7,-21,-40,9,28,7,-19])]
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
theorem conclusion : AffineWireTree.Solves t8997 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8997

namespace W113Vega13.C00.N9002
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9002
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9002.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x541ed,0x121001010011,[.raw 2 0x377ddf5 23 0x134020104053305320530052f0220041804100a0c0a11]⟩,⟨2,0x1e443,0x110201000011,[.raw 2 0x35fdff5 22 0x13202012a01290128012701261421141a461801af11]⟩,⟨2,0x33585,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013202]⟩,⟨2,30692,0x1001010111102,[.raw 2 0x1f7755f 32 0x193419331930692f502e012a0a200a1f321a34181412140f0a0e01cd1b013202]⟩,⟨2,0x18ed6,0x11011000002,[.raw 2 0x3d75fff 14 0x13302012f0224020b020202010a]⟩,⟨2,50898,0x1020110101100,[.raw 2 0x1fd775f 23 0x53305320530052f0220041804100a0c0a110134020104]⟩,⟨2,58187,0x10011000112,[.raw 2 0x3df5fd7 27 0x130020a32192f021f021d021b0618021302120210020f1e0b1917]⟩,⟨2,79284,0x110011000112,[.raw 2 0x35f5fd7 21 0x12e023732692f012a0a210a1d20180a170a106911]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9002.length) := [(10292,0,0),(20842,0,1),(21112,0,2),(20998,0,3),(20922,0,4),(21093,0,5),(20988,0,6),(21081,0,7),(20623,0,8),(21076,0,9),(20784,0,10),(20927,0,11),(20975,0,12),(0x173d09,0,35),(10332,1,1),(20780,1,2),(21134,1,3),(21110,1,4),(20811,1,5),(21420,1,6),(20721,1,7),(20778,1,8),(20845,1,9),(20904,1,10),(21125,1,11),(20635,1,12),(0x11b804,1,17),(54943,1,39),(0x777c1c,1,50),(0x3d07db,1,52),(0x74877,1,53),(0x2d0ebf,1,54),(10315,2,2),(20982,2,3),(21009,2,4),(20695,2,5),(21112,2,6),(20632,2,7),(21048,2,8),(20748,2,9),(20924,2,10),(20971,2,11),(20714,2,12),(0x20e29,2,35),(10271,3,3),(20637,3,4),(20942,3,5),(20262,3,6),(21010,3,7),(21021,3,8),(20884,3,9),(20904,3,10),(20633,3,11),(21110,3,12),(10323,4,4),(20930,4,5),(20254,4,6),(21109,4,7),(21032,4,8),(20982,4,9),(20818,4,10),(20560,4,11),(21167,4,12),(10337,5,5),(20995,5,6),(20677,5,7),(21095,5,8),(20724,5,9),(20924,5,10),(20901,5,11),(20745,5,12),(9764,6,6),(21227,6,7),(21282,6,8),(20926,6,9),(20943,6,10),(20319,6,11),(21396,6,12),(10327,7,7),(20929,7,8),(20754,7,9),(20920,7,10),(20999,7,11),(20657,7,12),(10266,8,8),(20981,8,9),(20838,8,10),(21115,8,11),(20821,8,12),(10397,9,9),(20890,9,10),(20871,9,11),(20769,9,12),(10458,10,10),(20940,10,11),(20883,10,12),(10326,11,11),(21082,11,12),(0x11d3ad,11,13),(0x516132,11,36),(0x1bc894,11,47),(10309,12,12),(0x137c11,12,24),(0x2d022,12,32),(0x306eb,12,46),(0x4f8ba,12,48),(0xa13e2,12,54),(89074,13,17),(0x7999e,13,47),(0xe737a,14,35),(0x69f6b,14,54),(48535,16,16),(11780,16,17),(0xe246f,16,35),(0x27aa2d,16,36),(0x6e35d,16,46),(93100,16,47),(0x3771c,16,48),(0x87e6e,16,54),(97933,17,32),(0x81186,17,36),(39616,17,49),(0x57fd8,17,50),(0xdbeee,20,35),(0x7a531,24,25),(198,24,39),(0x35bd2,24,50),(81292,24,53),(0x7d35f,24,54),(84030,25,29),(0x63000,25,47),(0xee355,25,50),(0x6686a,25,52),(0x5bd64,25,54),(0xad66d,26,35),(0x496f8,29,35),(0x50a99,29,53),(0x4d957,30,47),(0xcb023,32,36),(0x105480,32,47),(0x2377d,32,48),(0xbc9a0,32,50),(0x2bbde,32,51),(22479,32,52),(0x27b76,32,53),(0x2f32d,33,35),(0x265fd,33,53),(0x5ca44,34,53),(0x117a56,34,54),(0x39a5a6,35,36),(18061,35,41),(0x260f65,35,47),(0x81718,35,48),(0x75148,35,50),(0x33f34,36,39),(0x4c75c8,36,46),(0x5156dc,36,47),(10501,39,54),(75138,44,54),(0x6da36,46,48),(0xcbc8a,47,50),(74310,47,51),(0x1201b8,47,53),(0x140ffa,47,54),(0x36198,48,48),(0x20e0fb,48,50),(0xaa77c,48,53),(0xb096f,48,54),(0xb0619,50,52),(0x8f964,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x186b9,![1,-3,1,1,-2,-1,1,0,-1,-3,2,0,4]),(28900,![3,2,4,1,1,-1,-1,-1,-2,-2,-1,1,0]),(2073,![3,16,7,-19,-18,4,-40,11,10,2,1,-17,16]),(3860,![37,-2,-33,0,0,-33,-6,-25,40,-19,7,-10,-13])]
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
theorem conclusion : AffineWireTree.Solves t9002 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9002

namespace W113Vega13.C00.N9003
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9003.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xd63aa4d00de9747c4,0x21011000011,[.raw 2 0x3f75ff5 23 0x131020a36052f052c0221022002110210020f140c1413]⟩,⟨2,0x133f8dc68bc48f57f4,0x110201000011,[.raw 2 0x35fdff5 22 0x13202012a01290128012701261421141a461801af11]⟩,⟨2,0x4436d60f881a0e1f0,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020132020204]⟩,⟨2,0x21eabfe5574d43d78,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013202]⟩,⟨2,0x9e590431ffde09ccc,0x121001010011,[.raw 2 0x377ddf5 23 0x134020104053305320530052f0220041804100a0c0a11]⟩,⟨2,0xa1087b1fb309ea510,0x1001010111102,[.raw 2 0x1f7755f 29 0x5360a330530142f0f2e0220021f0c1a0a180612040f040e2d19013202]⟩,⟨2,0x19cf491ebc9e828d8,0x110101000112,[.raw 2 0x35ddfd7 8 0x132020204012d02]⟩,⟨2,0xe9709ea02ed11806c,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020304]⟩,⟨2,0xeb14ca6d00e8cb68,0x1021010111100,[.raw 2 0x1f7755f 21 0x53605300a2c0a23022004180211020d0a11013202]⟩,⟨2,0x36ed78e6370611b44,0x110111200110,[.raw 2 0x35d5fd7 34 0x2c5367d3501af30052a0229082701962401c81e1e1b3c191418141305bc19012f02]⟩,⟨2,0x520a4fbdfe6cf793c,0x110011000112,[.raw 2 0x35f5fd7 21 0x12e023732692f012a0a210a1d20180a170a106911]⟩,⟨2,0x17cdc3d9891f4aeac,0x1100100111112,[.raw 2 0x17df557 14 0x12f0224020b020202010a013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9003.length) := [(0x197dfe91e4f2756d0,1,25),(0x106c78c23317cdea18,1,30),(0x27e88dacadef45fd98,1,32),(0x9b3655c82bc32be9c,1,39),(0x30fda9a7c1ddcbac68,3,32),(0x17361383d85b7a0ff4,3,44),(0xcf7bf18711eb32c00,11,25),(0x27fdd0f14235febfc,11,38),(0xe9d4cd0452223dc,11,41),(0x524acc70b2f07cb28,12,12),(0x2193fb250a338a9e00,12,17),(0x659d0982fcc1402a0c,12,47),(0x16264d8cdc85afff50,13,47),(0x22842fbb5cc0ed438,14,25),(0x1570e80b9aa3d1784,14,39),(0x268c57193737c544a0,14,48),(0x2199fab0d537a55ce4,14,50),(0xe7736b6b4c4fb7d04,14,53),(0xd8ceee4fc42afaab0,15,16),(0x6f00e6b2d3f7e9c80,15,47),(0x5d605bf9116297564,16,16),(0x50dac7053bd6b36b40,16,36),(0x44ee3ae6b4b12936f4,16,46),(0x31a95a4cea4d360358,16,47),(0x12fbda02f80709a98,16,51),(0x3cd54025c99dc7e0,16,53),(0x5a32dac75c07664c,17,17),(0x6d414008ca9d85c3c,17,48),(0x2f98ef310a1398994,17,53),(0xebcefb54c5fbad7d8,20,48),(0x33877d92bbfbfbf18,20,53),(0x1dbe2289308f4c1fc,21,50),(0x1b0730495355cbcfd4,22,53),(0x279ed12954ae3e088,24,39),(0x15d65a7d2b5f1bd32c,24,51),(0xb3ebedd89053bbdec,24,52),(0x5d5b2c4dc5050d878,25,29),(0x26423f4710f8fc20,25,33),(0x2ca3aa9c123b3f320,25,39),(0x631e7f8adc6421f954,25,47),(0x16110f3090c30500f4,25,50),(0x165465eff8e2c77068,25,52),(0x16a00ad66fde25bcb0,25,54),(0x402293a2a8674359d8,26,35),(0x175e03d2a21d9f9358,26,53),(0x10187a8e9139ad7040,27,35),(0x530ea8f559be312f0,29,35),(0x6813172188e0655b4,29,49),(0x28ffa65b95a48c8610,29,50),(0x796baf6dd8bf7b38c,29,51),(0x3a9e60a3f862c40210,29,53),(0xf6b1cb731c464b3d0,30,35),(0xf114a96e46ef81f48,30,54),(0xcb89c0db17122e188,31,35),(0x97b476ef6a49ae144,31,44),(0x250c0658cdd8e6accc,31,47),(0xdc2f366965a51d0f8,32,32),(0x3c08731f94b51bc00,32,33),(0x2367400b929926f140,32,47),(0x1207e1861475a38ae4,32,50),(0x3d9bbeeb3c47144e78,33,35),(0xe2036fc5b361d5f90,33,48),(0x30f766aea3b9762308,33,50),(0xf54392db755da1548,33,53),(0x81b94d7f10da2c2714,34,51),(0x34d08217524733565c,36,44),(0x1df4d2fcc30a1a5d,39,39),(0x3413496d6240fcad0,39,47),(0x32d81b2ac012e47d2,39,49),(0x27fadf24008dab514,39,50),(0x13690ea59339af968,39,53),(0x2266f543ba701f6cd2,43,50),(0x1f9385338dbba90ec,44,44),(0x3177aac4d8461776e0,44,47),(0x8f2597134c0a43502,44,51),(0x15ddeff072e5a9c924,47,48),(0x8fd9131db11ee16e,48,50),(0x2349ca16e94089d30d,49,49),(0x69122b3ad527bd5fa,50,50),(0xfda7854b86be8f6cc,51,54)]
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
theorem conclusion : AffineWireTree.Solves t9003 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9003

namespace W113Vega13.C00.N9004
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9004
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9004.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x108e3ab94552e70c,0x21011000011,[.raw 2 0x3f75ff5 12 0x131020135020c020b020408]⟩,⟨2,0xa5952df18211f30,0x121011000011,[.raw 2 0x3775ff5 12 0x131020b040135020c020406]⟩,⟨2,0x1cfbc4e847e73e90,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013202]⟩,⟨2,0x30dffdffef4880c,0x121001010011,[.raw 2 0x377ddf5 23 0x1340201040a3505330530021802170410020f140c1411]⟩,⟨2,0x192fd4eef00bfac,0x1120100111100,[.raw 2 0x17df55f 12 0x135020c020b020408013102]⟩,⟨2,0x10a53c1212a603b8,0x1121011010011,[.raw 2 0x1775df5 22 0x2290128012701261421141a0a0e3c0d01af11013502]⟩,⟨2,0x20d2fd51af568dc0,0x110201000011,[.raw 2 0x35fdff5 22 0x13202012a01290128012701261421141a461801af11]⟩,⟨2,0xb0a64bf086badcd,0x1001011210001,[.raw 2 0x1f75dfd 34 0x19346933502f4b2e012a6e2452191418081220111e0f0a0b01e6190135020b020106]⟩,⟨2,0x2e40643650fb0eb,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af110135020b04]⟩,⟨2,0x6cbc65e2f01f137,0x1101011210001,[.raw 2 0x1775dfd 33 0x19346933502f4b2e012a6e2452191418081220111e0f03d60b01e6190135020104]⟩,⟨2,0x6229e1d131bfe35,0x1101011210011,[.raw 2 0x1775df5 25 0x192e012801260a1e141a221914130a0d01aa0b018713013502]⟩,⟨2,0x184ccdbc37215a7c,0x110101000112,[.raw 2 0x35ddfd7 8 0x132020204012d02]⟩,⟨2,0xb4644cf23d666c6,0x20100111100,[.raw 2 0x3fdf55f 29 0x13502040419331932192c01270a1908120810120e120d0a0c3c0b7817]⟩,⟨2,0xad89ba1af3cf0ee,0x120100111100,[.raw 2 0x37df55f 10 0x135020b020406012b02]⟩,⟨2,0x8ee510d5d3b3e88,0x1020110101100,[.raw 2 0x1fd775f 23 0xa3505330530021802170410020f140c14110134020104]⟩,⟨2,0x12511a0d12a9410,0x10100201100,[.raw 2 0x3ddff5f 25 0x13502192e012801260a1e141a221914130a0d01aa0b018713]⟩,⟨2,0x565073a294cf048,0x10100201110,[.raw 2 0x3ddff57 33 0x13502010419346933502f4b2e012a6e2452191418081220111e0f03d60b01e619]⟩,⟨2,0x8590556a201b94,0x110100201110,[.raw 2 0x35dff57 34 0x135020b02010619346933502f4b2e012a6e2452191418081220111e0f0a0b01e619]⟩,⟨2,0x18e4b332ffc4d3c,0x10011000112,[.raw 2 0x3df5fd7 27 0x130020a32192f021f021d021b0618021302120210020f1e0b1917]⟩,⟨2,0x15fd5266b99f6bd8,0x110011000112,[.raw 2 0x35f5fd7 21 0x12e023732692f012a0a210a1d20180a170a106911]⟩,⟨2,0x24f01e6b0fbe480,0x1000100111112,[.raw 2 0x1fdf557 14 0x12f022402020201080133020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9004.length) := [(0x3fe19eac53c547d8,1,17),(0xde95d996c3facc8,1,31),(0x61d2090a779717b0,1,32),(0xa82b5f6db757c80,1,33),(0xf0f83ca0341a180,1,39),(0xb3b8369a5ac27f8,3,25),(0x101dc6c147bb4fe8,3,30),(0x3dbeb633152a3578,3,32),(0x20f64d6df889b64,3,39),(0x35c0ddf93ecc6bcdc,3,47),(0x27d097b1dba18390,11,21),(0x197b405e2fe056c0,12,12),(0x3020424bf5b34b0,12,14),(0x2d9afb0e3b8646f8,12,16),(0x41bc22327b78de8,12,24),(0x2ea27262c397d100,13,17),(0x69af4ba3ad33da0,13,24),(0xa47bd8132dad7a8,13,29),(0x158fb01bdc5db8d8,13,33),(0x634c43c547c60714,13,44),(0x5001193d06731fec,13,47),(0x4aca3877c0980,14,24),(0x55bf2b483d68cd40,14,36),(0x4908d9b94e3e9d00,14,46),(0x1149da31a135836c,14,48),(0x9550a4a920da9b8,15,16),(0x4a8d5d77724103d8,15,36),(0x4719651e75170440,15,47),(0x1604603fefd0a378,16,16),(0x1d756d3905608428,16,24),(0x40861725d3d440c8,16,48),(0x583a3557c8da010,16,53),(0x166032176afcc360,17,17),(0x776ed53c2b10270,17,25),(0x9e1a570e817f2c,17,39),(0x5c8cf33face814d0,17,50),(0x3ff360c74a2b638,24,24),(0x1876b63178e3c30,24,25),(0x44562dc59bff244,24,38),(0x4bea804a23d4904,24,39),(0x986b4e5da9e2a500,24,51),(0x473bfaaad69ef80,25,25),(0x229bacbcfda76ca8,25,29),(0xd91443655d66c684,25,47),(0x5df20e37035b228,25,49),(0x3e67f3bf1f620b38,25,50),(0x2463ff020e33740,26,39),(0x25069213f8610642,26,46),(0x214063a6c6e9dd56,26,48),(0x3b184327babcd90,30,35),(0xbc0fef5353778,30,39),(0x197006fdbbed5ec4,30,47),(0x13bfc9958c52cea2,30,50),(0xb073aebbd658588,31,35),(0x49caa0567bff991c,31,47),(0x698cd3ce578793b8,31,50),(0x2374148d3060ced0,32,32),(0x5c1e7218f2f6e332,32,50),(0x47ff4ecc356714b0,33,50),(0xfc8dc8328a84e6c0,36,47),(0x10705e89f1abfb580,36,53),(0x7e2e241b183998c,38,47),(0xc83095bfe6c4ba,38,50),(0x106c729dc422663,39,46),(0x676c95b2a5d879f,39,48),(0xadd277ea5b3d58e,39,49),(0x39c473e0b3ca3af4,44,46),(0x1fc5abbe9c7459a0,47,51),(0xd6c410af30a15c3f,49,50),(0x994da341eb2a466e,49,51),(0x80a2f79c30ad6401,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t9004 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9004

namespace W113Vega13.C00.N9007
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9007
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9007.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x46504343f2bfe76f0,0x110201000011,[.raw 2 0x35fdff5 22 0x13202012a01290128012701261421141a461801af11]⟩,⟨2,0x9f8b881927874e0f0,0x111021000001,[.raw 2 0x357dffd 10 0x133020b040134020404]⟩,⟨2,0xb7cd312b61e719b4c,0x121001010011,[.raw 2 0x377ddf5 21 0x13602053305320530052f0220041804100a0c0a11]⟩,⟨2,0x6fadee838f93b7b9e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013202]⟩,⟨2,0x11d652eea1eb691ae,0x1001010111102,[.raw 2 0x1f7755f 28 0x3233692f692e012a0a210a20321a34181412140f0a0e01cd17013202]⟩,⟨2,0x42f1e18991af82192,0x1020110101100,[.raw 2 0x1fd775f 21 0x53305320530052f0220041804100a0c0a11013602]⟩,⟨2,0xb4939c9b4a1d94fe,0x1001012111100,[.raw 2 0x1f7755f 17 0x53505300a2304180411020d0a0d013202]⟩,⟨2,0x42b3819230abefdb4,0x110011000112,[.raw 2 0x35f5fd7 21 0x12e023732692f012a0a210a1d20180a170a106911]⟩,⟨2,0x80603f4395eeac290,0x10011000112,[.raw 2 0x3df5fd7 27 0x130020a32192f021f021d021b0618021302120210020f1e0b1917]⟩,⟨2,0x4d17f71ae9cbda68,0x1000120111110,[.raw 2 0x1fdf557 10 0x1340204040133020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9007.length) := [(0xed555fc3e11feaa58,2,25),(0x13dfe86a995a40e248,11,13),(0xc0ff9eec68307af14,11,15),(0x17714b5be4f049ce24,11,29),(0x3266329e841b175de,11,38),(0x359427a3796638be,11,40),(0xc3502b27574ce118,11,41),(0x1f14375d9319e76034,12,15),(0x9fdc6b42ac5415fb0,12,32),(0x8056b4cffc73df78,12,38),(0x29661b912d9282d78,12,39),(0xae9fe117d9724947c,13,17),(0xeb981ea0cdb4ccdce,13,46),(0x1856c2188040d10902,13,47),(0xc4d38e5df6b48bef4,14,35),(0x103e7c2ef3d7331976,14,48),(0x7e1c83e0710b8bbf2,14,53),(0x380782efce14bc7c4,15,15),(0xf9da655fd1022c4f8,15,35),(0xa4e863a2c79312b12,15,46),(0x2b2eb061ea80bcb494,15,47),(0x8790f8d1ac5197b2c,15,51),(0x7aae3e83bb31e8b98,15,52),(0x566313c9466241052,15,53),(0x10589e1edff89fc8e4,16,35),(0x52d06a244304b8669c,16,36),(0xe0373633e52ca38ac,16,46),(0x2099f33fce583073c,16,47),(0x848f6410d170dc35a,16,48),(0x558d8671ea1436f60,17,32),(0xb3570803455c60060,17,35),(0x86a7157c7e763bcc,17,39),(0x13c8cf9ec65e1b2226,17,47),(0x32d9dc7adfaa3a320,17,51),(0x1149444783c48059c0,18,47),(0x1d59b1b45e82841602,18,50),(0x26c78334833dcb992,18,53),(0x4c7bf6c2e3e451230,19,51),(0x2802b5a5610d393d4,20,52),(0x16723774f80762efb0,22,52),(0x6a8c7ca92a9464c7c,22,53),(0x5bfcb7ea9f6a594d8,24,24),(0x449cb25c29c1c52c4,24,25),(0x852e8a7013dce080c,24,29),(0x4000096a13cf0c8,24,39),(0xefb33825b250d1bfc,25,29),(0x118258eaf0667ae6d4,25,34),(0x122aeb56979365454,25,39),(0x364c8d0c66d3697610,25,47),(0xd25159d3cbb38f86a,25,51),(0x12e298e9622dde484,28,53),(0x5514fd136ae85c5f8,29,29),(0x14891b3b24318e31d8,29,53),(0x7500497056b183ba8,29,54),(0xfa4b6785e36450778,30,47),(0x29ec9bb299c103da80,31,35),(0x533620550ff75ed0c,31,47),(0x56ec95ff1702cfc0a,31,50),(0x3906ffe797644b1b4,32,32),(0x478cfa1aae132a620,32,35),(0x1704d8a4e31a85e95e,32,50),(0x56fe9e5ba5a0e46ac,32,51),(0x37be5e4b0c5869d1c,33,47),(0xf61f5ef4143a3978a,33,50),(0x2c96a0d56a8cfcb04,33,53),(0x1bc5c7001b480cf10,35,42),(0x6be8bd834117c0ba,36,39),(0xb56556ab7a8cfed2,36,51),(0x178e6d0d7a7c636e3,38,51),(0x100a81a2fc92f4d0d,38,52),(0x4503a9c510f44755,38,53),(0x13a41cbc2de7cb4d0,39,52),(0xfe7069e427a30e42,40,53),(0x6b1bf0d78f0c98a4,42,50),(0x1dac6e025bad998c5,44,53),(0xb870b95cd5f592c83,46,48),(0x9414196480bab9b4d,47,52),(0x219745c0bc4d8126fd,47,53),(0x773db2746ade43d3a,48,48),(0x66bfed9482f409db0,48,50),(0x1ab2ec357c7e5fba33,51,52),(0x9315b3d42c16145e6,54,54)]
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
theorem conclusion : AffineWireTree.Solves t9007 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9007

namespace W113Vega13.C00.N9008
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9008
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9008.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x16d4dbdd62dfa7fd1ae0,0x111021000011,[.raw 2 0x357dff5 10 0x131020b040136020404]⟩,⟨2,0xf4cd61a8dfd19134188,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013202]⟩,⟨2,0x18ef540e2fbe0014e5da,0x1001010111102,[.raw 2 0x1f7755f 28 0x3233692f692e012a0a210a20321a34181412140f0a0e01cd17013202]⟩,⟨2,0xf1aa082a49b5a8278fa,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360204040131020b04]⟩,⟨2,0x8828d36faf5874de90c,0x1100120111100,[.raw 2 0x17df55f 10 0x136020b020406013102]⟩,⟨2,0x1b187aa2e6e9aaf51f6,0x11021000001,[.raw 2 0x3d7dffd 10 0x133020134020b020406]⟩,⟨2,0x13f06e724dc0be7a8b66,0x111021000001,[.raw 2 0x357dffd 10 0x133020b040134020404]⟩,⟨2,0xee790e63c5b193faff2,0x1001010101102,[.raw 2 0x1f7775f 14 0x136012f012e0209080132020404]⟩,⟨2,0x10471ed1fd1e0e35856a,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013602]⟩,⟨2,0xa6802d10bacf080b04e,0x110201010011,[.raw 2 0x35fddf5 10 0x1320204040136020904]⟩,⟨2,0x1179f73b8865e1fbcd8a,0x1000120101100,[.raw 2 0x1fdf75f 19 0x136020535052e0a23041d0418020d0a0b0a0f]⟩,⟨2,0x1bdba095d133217f082a,0x110201000011,[.raw 2 0x35fdff5 22 0x13202012a01290128012701261421141a461801af11]⟩,⟨2,0xab782b9c3f26c4ac34e,0x111201010001,[.raw 2 0x357ddfd 21 0x5330532052f052e041d02180211020f0a11013402]⟩,⟨2,0x8c8bb5fc9fea824ccde,0x1001010101002,[.raw 2 0x1f7777f 16 0x1340133012f020b0801320204020206]⟩,⟨2,0x259e674c28c505559d70,0x1000210101100,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩,⟨2,0x220e5b93147c477c7a8,0x1000210101110,[.raw 2 0x1ff7757 21 0x1340205330532052f052e041d02180211020f0a11]⟩,⟨2,0xa7f7ed0cefe298f2954,0x11201010001,[.raw 2 0x3d7ddfd 23 0x53305320530052f0220041d04180a0c0a110134020b04]⟩,⟨2,0x1176ef0c241485298ec,0x110101000112,[.raw 2 0x35ddfd7 8 0x132020204012d02]⟩,⟨2,0x1f3c51b2192c51f25c10,0x10011000112,[.raw 2 0x3df5fd7 27 0x130020a32192f021f021d021b0618021302120210020f1e0b1917]⟩,⟨2,0x12b785d00f5178973efe,0x110011000112,[.raw 2 0x35f5fd7 21 0x12e023732692f012a0a210a1d20180a170a106911]⟩,⟨2,0x76a1b9f5c190a1e9d48,0x1100120111110,[.raw 2 0x17df557 10 0x134020b020406013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9008.length) := [(0x45d4cc72b30e5519aa8,1,39),(0x8793b83c2e96d56c8b8,11,40),(0x12021eec04d78be306e4,13,14),(0x2ca2e8d47a6701946910,13,16),(0x28a47065f400ba3c7b28,13,17),(0xb7422f188704a34c854,13,32),(0x9dd96e0ecd33db278b4,13,33),(0x6668299f53e37ac36812,13,47),(0x528d197c1d7122fbede,13,53),(0x1f2c60374ca1597ecfb4,14,14),(0x167ad5c7696f165deb80,14,32),(0x2d47e37c64def8baad72,14,46),(0x5c43d257d9927372ca00,14,53),(0x17baf5ae074c594d0c60,15,16),(0x39fbb52193b567d44182,15,54),(0xde4f20f1083884148c0,16,16),(0x37660ffa1131e2961dfc,16,33),(0x1df557fe58aac4e26504,16,53),(0x16f9dec13bea995c4bc4,17,29),(0x42a9531560f68415588,17,32),(0x49f03f3fa6d02926576,17,39),(0xd43f0d2ccf5c0c66154,18,32),(0x307258def0ee8a02fb7c,19,29),(0x181a482e84d5b0833ac,19,32),(0x4427524a98e7023f540,20,25),(0x2047549c2af47455028,20,32),(0x72d5f098357063ca2814,20,54),(0x17fc87283894ed89c9a6,21,48),(0x2e9de3212f301580c178,22,48),(0x904e1e64b83d4141486,22,53),(0x3e8f2c08e01ec3a096f4,22,54),(0xc7344ec9f37ed47d798,23,32),(0x25795689c5aaa1ee7a60,24,24),(0x5b381b4c191b479d50,24,25),(0xb9498b699aa4aae9f0c,24,29),(0xa649903a4aab353db0,24,39),(0x2046e1de16fa8cf6d550,24,51),(0xc04c7386291c68c0684,25,29),(0x25850c03b9e1bd9f2d2,25,39),(0x53699e7d13a39b89efb0,25,44),(0xa42b1884f7164638cc44,25,47),(0xeab92c4a6957f80a664c,26,35),(0x2dbcc58856b218a64aba,26,47),(0xdf650e0994e83d59b52,27,51),(0x1c39e8404ce5b7730cf4,29,29),(0xc62ab59782bbdcdcc54,29,30),(0x167905dcc186d43894cc,29,32),(0x228e528ed0a8035d02a,29,39),(0x95a094ede9bf3b22e1ae,29,51),(0xdf650e0994e83d59b52,30,47),(0x7dd4941fdf413b75ce4,31,50),(0x26943e65b12ad2175234,32,33),(0xe8216f09793c4b3be6,32,39),(0x938b32211616cbf9e6,32,40),(0x261ed009eeffcc05d6ea,32,43),(0x7a7023edf2c76c377058,33,35),(0xa996adc7b3d14ee9ecea,33,47),(0x2f96f7e1016fa73adcea,33,50),(0x1d681c6af54ff63aea4c,33,53),(0x19a76c110069c372a4aa,35,38),(0x126ca63779f1c561f5a2,35,39),(0xf4506613c4ec453b910,35,40),(0x170b8401d18b12488c50,35,42),(0x8d4479aff22995b9cfb,38,47),(0x1f82e2f9acfb90d2616e,38,54),(0x935ad39a6446cc076f1,39,47),(0x43fca6da50c70b689e0,39,48),(0x8e2167cdcdd86d54832,39,49),(0x109f2c710ac8b8c58de7,40,47),(0x23ea24b9280a1611a8d,40,50),(0x7cc79fc68d742dfe07c,40,53)]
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
theorem conclusion : AffineWireTree.Solves t9008 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9008

namespace W113Vega13.C00.N9009
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9009
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9009.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x63f3b0c33bafbcd78,0x12011000011,[.raw 2 0x3df5ff5 8 0x131020135020304]⟩,⟨2,0x1e3b38eaf26091c76,0x111021000001,[.raw 2 0x357dffd 10 0x133020b040134020404]⟩,⟨2,0x4b436167052af1ae,0x110201010011,[.raw 2 0x35fddf5 14 0x132020404013501340133020308]⟩,⟨2,0x35a04d34a24cf5ae,0x1001010111102,[.raw 2 0x1f7755f 28 0x3233692f692e012a0a210a20321a34181412140f0a0e01cd17013202]⟩,⟨2,0x2719445edd804691c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013202]⟩,⟨2,0x33ccbd517a9d6dc8,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020132020204]⟩,⟨2,0x480b3e441aeadafe,0x1021010111100,[.raw 2 0x1f7755f 19 0x53505300a2c0a2304200418020d0a0f013202]⟩,⟨2,0x6946e32cae2f1900,0x110101000112,[.raw 2 0x35ddfd7 8 0x132020204012d02]⟩,⟨2,0xddaef6eea3f52bc8,0x110101010112,[.raw 2 0x35dddd7 27 0x23350532233001291a21021d0219020f461101340133012f020b08]⟩,⟨2,0x6c7defc9ef9f15ea,0x110101210100,[.raw 2 0x35ddddf 29 0xf35053305320a300a20021d04190210020f191301340131012f020b08]⟩,⟨2,0x38951b6d17a426d4,0x1000210101110,[.raw 2 0x1ff7757 17 0x1340205350a330221041d0212020f0f0d]⟩,⟨2,0xbd234ff64c29d560,0x1000120101110,[.raw 2 0x1fdf757 10 0x134020133020b020406]⟩,⟨2,0x3e0a295cf9f8462e,0x11201010001,[.raw 2 0x3d7ddfd 23 0x53305320530052f0220041d04180a0c0a110134020b04]⟩,⟨2,0x36f7c209e7950eb4,0x110111200110,[.raw 2 0x35d5fd7 23 0xf35053305320a300a1e021d04190210020f1913012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9009.length) := [(0x376ac867bb00ccdc,3,13),(0x737513c803ab486c0,3,15),(0x5b7f00f04a30e955c,3,16),(0x17e948f94948a8064,7,16),(0x3743dc9f1b9f4b198,11,15),(0x67e3e3a40d3b89b90,11,24),(0x20ef7b9071c46d89c,11,26),(0x14d8dbff4e34db21f8,11,27),(0x5b3a7e3de4fc61ca,11,42),(0x5193547c8930f4b72,11,53),(0x130d2e72aced28e50,12,17),(0x2f43331fd3897248,12,33),(0x5ade1ae0b4d902c8,13,13),(0x1a248a0742d8fd180,13,32),(0x2b53c80bbe709c0c,13,39),(0x785ab92b410e9e85c,13,44),(0x2fb8170e774ec4bf8,13,47),(0x161e8b027bf8b41e6,14,52),(0x1107e7ec44da17130,15,15),(0x2291dda6182f4d0f6,15,45),(0x5cec5b9a3c86a5e0e,15,46),(0x34dab9714df223094,15,51),(0x5bac6641027207fa2,15,52),(0x242671402cc7fe458,16,36),(0xd099700abc2d05b8,16,45),(0x2eba123f0690a91fc,16,51),(0x36fc3b5eea4a8b6f0,17,17),(0x220f74b46deb32f60,17,47),(0x1e5e9634c633b5d10,17,50),(0xcd88ba16e50a61dc,17,53),(0x7a5d34cb8e87643b4,20,36),(0x643f4dd803c9b54d2,20,51),(0x3e44cc38b572e8774,20,52),(0x7caddb3b5047afafe,21,48),(0x622004aca4df21fa4,22,52),(0x3aabcfd5d8858d6a4,24,24),(0x2f9afc9acf6bd2a0c,25,29),(0x228534f3f20dc71c0,25,32),(0x797c2aff19b7fe588,25,35),(0x1c18124256c112c2,25,39),(0xb40a583bf5db96450,25,44),(0xa0cc8de3199547af8,25,47),(0x12922601f851322ba,25,50),(0xb70404fac99c6e5f2,25,53),(0xdfcea0464d3730efc,29,36),(0x668149eb758aceca8,29,51),(0x2d267292967f2d708,29,52),(0xbe7aafa53d5eb7474,31,47),(0x30d086a8ef03c0fee,31,53),(0x261a170a7143e4964,32,32),(0x45668ffbd5c5fb7c,32,35),(0x58c99eced14f14cc0,32,43),(0x4dd4e3975ebae4c08,32,44),(0x1744dd3885369b8c,32,47),(0xd8b78708da0905c4,32,48),(0x96fc238d492f953d2,32,50),(0x1dce772ae3322c8f0,33,35),(0x373ea4453e3fd7686,33,47),(0x5e6b23c0621a4f98c,33,48),(0xaa0967750b8b4cdfc,33,50),(0x2ed6ee5e14ebbb560,33,52),(0x58c0426a02c72fe2,35,38),(0xb121a0b20ebf4674,35,40),(0x259c8c6167bb41a,36,42),(0x77b46bc8e66c2146,38,47),(0x106839e6f94e435b8,38,50),(0x7736cf59c2925100,39,48),(0xaa8bb77f4a867e19,40,47),(0x8b49478713d078a1,40,48),(0x1d6aec1288c9facb,41,48),(0x19883c0f82c1a9ed,42,50),(0x514c5bd4b5a1374ea,43,48),(0x50f2644e5e978450d,44,48),(0xb17de18fb7583f65,44,51),(0x104ff793405f380e2,47,47),(0x9393d9efea3551101,48,50),(0x612f2238f786fb5bd,51,51),(0x24b48624192100506,52,53)]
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
theorem conclusion : AffineWireTree.Solves t9009 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9009

namespace W113Vega13.C00.N9011
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9011
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9011.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x4f6fa,0x11021000011,[.raw 2 0x3d7dff5 8 0x131020134022404]⟩,⟨2,91888,0x110201000011,[.raw 2 0x35fdff5 22 0x13202012a01290128012701261421141a461801af11]⟩,⟨2,0x42c32,0x1100120111100,[.raw 2 0x17df55f 8 0x134022404013102]⟩,⟨2,0x32766,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020132020204]⟩,⟨2,8919,0x110101000112,[.raw 2 0x35ddfd7 8 0x132020204012d02]⟩,⟨2,10912,0x10011000112,[.raw 2 0x3df5fd7 27 0x130020f3405331e32192f052d021d041b061804120210020f1e17]⟩,⟨2,82760,0x110011000112,[.raw 2 0x35f5fd7 21 0x12e023732692f012a0a210a1d20180a170a106911]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9011.length) := [(7657,0,0),(13354,0,1),(13381,0,2),(13191,0,3),(14875,0,4),(13977,0,5),(13086,0,6),(14061,0,7),(14072,0,8),(13267,0,9),(13368,0,10),(13472,0,11),(13430,0,12),(7169,1,1),(14182,1,2),(14339,1,3),(13608,1,4),(13954,1,5),(14841,1,6),(13347,1,7),(13710,1,8),(14623,1,9),(13978,1,10),(14181,1,11),(13861,1,12),(0x85621,1,36),(0x2d9bf,1,50),(6983,2,2),(14385,2,3),(13507,2,4),(14285,2,5),(14647,2,6),(13535,2,7),(14013,2,8),(14571,2,9),(13679,2,10),(14272,2,11),(13441,2,12),(7075,3,3),(13501,3,4),(13994,3,5),(14927,3,6),(13176,3,7),(13690,3,8),(14713,3,9),(14018,3,10),(14023,3,11),(14184,3,12),(0x3f696,3,15),(0x73eed,3,16),(0x4b9e8,3,32),(0x7dec2,3,35),(0x20267f,3,44),(0x1d924f,3,47),(0x7bf51,3,50),(7529,4,4),(13729,4,5),(13667,4,6),(13668,4,7),(13682,4,8),(13499,4,9),(13799,4,10),(13412,4,11),(13854,4,12),(0x1507c7,4,35),(0x12297e,4,50),(6759,5,5),(13273,5,6),(14572,5,7),(13903,5,8),(13673,5,9),(14303,5,10),(14134,5,11),(14472,5,12),(7720,6,6),(12919,6,7),(13040,6,8),(15271,6,9),(14335,6,10),(14468,6,11),(14165,6,12),(7454,7,7),(14789,7,8),(12879,7,9),(13996,7,10),(13562,7,11),(14161,7,12),(7140,8,8),(13352,8,9),(14118,8,10),(13952,8,11),(14262,8,12),(7645,9,9),(13805,9,10),(14499,9,11),(13679,9,12),(7105,10,10),(13803,10,11),(14071,10,12),(7035,11,11),(13918,11,12),(0x1efe67,11,51),(6856,12,12),(0x1df3f,12,32),(0x1fbd2f,12,48),(0x55ba6,13,35),(0x90725,13,47),(0x68df0,13,50),(0x414d5,13,51),(0x6114b,15,51),(0x4d82e,15,52),(15210,16,17),(0x20f16,16,47),(64102,16,48),(2069,17,20),(0x33f6f,17,29),(1980,17,39),(0x1ed55,17,44),(83227,17,49),(0x29fba,19,51),(21321,21,48),(0x211aa,24,25),(0x166eac,24,35),(0x2343e5,24,36),(21549,24,39),(0x4816c,24,47),(73277,24,50),(0x52f40,24,51),(0xb8521,24,52),(46631,25,29),(0x2f58f,25,32),(96215,25,34),(39872,25,39),(0x1be844,25,47),(0x60def,25,48),(0xc4fd2,25,49),(0x836e0,25,50),(0x7accf,25,51),(0x1cb47a,29,36),(41388,29,51),(0x680c9,29,52),(41315,32,32),(0xfa3da,32,35),(0x1db3a1,32,36),(11227,32,39),(0xcae30,32,47),(30591,32,48),(0x612b1,32,50),(0x2a356,32,51),(0x4f5324,34,36),(0x103c60,34,52),(0x33f8ab,35,44),(0x168bc9,35,48),(0x4edcd1,36,44),(0xf9abf,36,47),(0x37c9c,36,51),(0x53923,37,48),(536,39,39),(27621,39,47),(42210,39,48),(39257,39,49),(9270,41,48),(0xd6479,43,48),(0x6b337,44,47),(0x3ea35,44,52),(0xc00f6,46,51),(0xabdf6,48,48),(0x117e68,48,50),(0x7efca,50,51),(0x6d00c,50,52),(0x4c01e,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(831,![26,-2,25,-9,-27,0,-23,-1,8,24,-40,20,-29]),(372,![4,3,-21,40,16,-8,-6,21,-6,-4,1,22,-30]),(735,![15,-19,-14,-21,2,11,-40,34,21,-36,1,-11,5]),(472,![15,8,26,5,4,-40,-22,11,-20,1,16,10,27])]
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
theorem conclusion : AffineWireTree.Solves t9011 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9011

namespace W113Vega13.C00.N9014
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9014
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9014.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x23f488b26c15e40c2aeac,0x12011000011,[.raw 2 0x3df5ff5 21 0x1310205360532052f0418041102100a0b0a020f11]⟩,⟨2,0x77cffb8c3f69c03ca97c,0x112011000011,[.raw 2 0x35f5ff5 21 0x131020b04053605340530052f0418041102100a0f]⟩,⟨2,0x194287eee0ae68d52361e,0x1002100111100,[.raw 2 0x1fdf55f 21 0x53605340530052f0418041102100a0f0131020b04]⟩,⟨2,0x14eb90dad099cd2eb8a7a,0x110011000211,[.raw 2 0x35f5ff5 19 0x12e02053605340530052f0418041102100a0f]⟩,⟨2,0xf6b16ae4152cfb55b952,0x110101000112,[.raw 2 0x35ddfd7 8 0x132020204012d02]⟩,⟨2,0x4e19c0a7a717d8c452d6,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020132020204]⟩,⟨2,0xc532d02a5149e9531994,0x1020100111100,[.raw 2 0x1fdf55f 23 0x53605340530052f042004180210140c0a110131020b04]⟩,⟨2,0x4858f33c607c6c91db50,0x1120100111100,[.raw 2 0x17df55f 25 0x5360a3405330a2f0420021802110210060f040e1415013102]⟩,⟨2,0x20980c37c7ad430944f30,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b0205360532052f052e0420041802100a0f]⟩,⟨2,0xfe1fcda4c18a7aaf96a8,0x110201000011,[.raw 2 0x35fdff5 22 0x13202012a01290128012701261421141a461801af11]⟩,⟨2,0x95179e46fd08b7da17dc,0x10101000112,[.raw 2 0x3dddfd7 10 0x134020204012d020b04]⟩,⟨2,0x537e80f99fcc0df7761c,0x10011000112,[.raw 2 0x3df5fd7 25 0x1300232360532372f012a32240a1f16181e120a103c0b6915]⟩,⟨2,0x1b14bb7e3072cba75af12,0x110111200110,[.raw 2 0x35d5fd7 30 0x323601963201962e012a0427322232200a1e32195018141001af17012f02]⟩,⟨2,0x2ae0deb793a44b71d8f4,0x20100111100,[.raw 2 0x3fdf55f 21 0x53605340530052f0420041802100a0f012b020b04]⟩,⟨2,0x12a54a26d337fe98e446,0x1001000211001,[.raw 2 0x1f7fd7d 30 0x12f02323601963201962e012a0427322232200a1e32195018141001af17]⟩,⟨2,0x2c2ffb6a1a23207b4890,0x1101000211001,[.raw 2 0x177fd7d 33 0x12f020b04323601963419307d2e012a0427322232200a1e32195018141001af19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9014.length) := [(0x33d70bd56ccb9de18e28,1,39),(0x1608a2591e0f7cab03196,3,40),(0x112fe6dfd3570604a19c8,13,13),(0xf14c5df357993a1f170,13,16),(0x976a811dbe3eddae88e8,13,25),(0x90c76f621fb9fee501bc,13,30),(0x66ebf981e64bace3f78ec,13,35),(0x33cf81c07a835c7a44,13,39),(0x29ecc67a9c7dadca872f0,13,44),(0x1ce65cd0a2ecfd71072,14,39),(0xc25940ff8e91bd037386,14,51),(0x953ec2bfb27f99e3cea8,15,15),(0xb93bd5bd9c3cbbc25bb0,15,30),(0x2f010951e82c9027a44,15,44),(0xc0fec5f45bd4b6c4e29c,15,45),(0xbad475cd391d045ae358,16,16),(0x469cc468e6a396bbd114,16,24),(0xf18a99de7f9941e728c8,16,25),(0x1a5257132e8fb1ce08ab0,16,26),(0x4e5ca913380ddd9cf5b0,16,30),(0x55a0297996e0a8cbd94c,16,31),(0x2a57cd7d9593417b365d0,17,17),(0x5f8a6cf0b5988932b78e,17,39),(0x2a6c80d93213196d470c4,17,50),(0xc38ac5efcea0f29a898e,18,51),(0x3d188c7f293967f38cbe4,20,46),(0x4b817bf451be3b85acc16,20,48),(0x5094068a9109b2c62aca4,22,36),(0x173c8b3631d66d8c13d50,22,46),(0x7c5d102928cb339eafd24,23,35),(0x4886297ee3ca005263322,23,52),(0x482fae2d8eb829841bdd0,24,24),(0x72c415923664bdf6075d4,24,34),(0x330776021692bb62f5b6,24,39),(0x26f6a6fd32b2c352f542,24,40),(0x1852ba22dff9efd3789e,24,42),(0x8c49af092ecadf4afae4,25,25),(0x20383fb33d1d66978dd30,25,32),(0x444b249331835ecd582a,25,39),(0x15eb83596f4fb2e3b733a,25,44),(0x53f22ecdd2a8b896bd8b4,25,47),(0x15a7a3ce72ccfb56d1388,25,51),(0x2f0f784a8fb6928b6d0c8,25,52),(0x78cfdb8e88b8d6b1dcfd8,25,54),(0xda7a9aa42c8e234c1d92,26,51),(0x15491974e7aad98d7edd4,27,50),(0x1c4057ef9d82f6c994708,27,52),(0x1fb8ac3a12bd821dc0b74,27,54),(0x295275057a1431e8ae99a,29,50),(0x43e22b1d1e70565da5d10,30,32),(0x4264a9a6c4f87b88928c,30,44),(0x19a0e7d037450a41c6cde,30,52),(0x6047e7d2596b3e7fcc8dc,30,54),(0x3277a198ddb9466882a8,31,32),(0x250b2ea7fd2fb4ffbec3e,31,47),(0x332ad9f21e37cf99ac9c,31,48),(0x52cef40066c7e83ea1db8,31,54),(0x8b8fd00bc6d7bbf528d9c,32,36),(0x17b000ed8b9ae838e856,32,50),(0x4520a040f220b5b3e4652,33,48),(0x5df00952bd8eb7057f258,33,51),(0x4bc1f0b86e18eef055d08,33,52),(0x14da2280a08b51a5bc868,36,38),(0x14476bd37567f6fd492c,38,44),(0x14d6f00b1b23cb5247d4,38,49),(0xe9e93466455c6cf17ffd,38,52),(0x12f6172c1bf9c68e9c764,38,54),(0x5ac26166009bf684286,39,39),(0x5927fcf6be8c44243309,39,44),(0xc77dd3f44f1e58f202a0,39,48),(0x2196d97fc1afcc6a58e3,39,51),(0x1633c3122d752fe855b2,39,52),(0x2ea31cece890d16314a8,40,48),(0x2101600234002aa40f32,41,52),(0x950eaf8a24a1b900c8ed,42,46),(0x7b0699793777f38e8866,42,50)]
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
theorem conclusion : AffineWireTree.Solves t9014 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9014

namespace W113Vega13.C00.N9016
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9016
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9016.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x130c5989f62cd9e,0x21011000011,[.raw 2 0x3f75ff5 23 0x1310205370532052f052c04200218020f020e0a0b0a13]⟩,⟨2,0x112c0ce9e1d1490,0x121011000011,[.raw 2 0x3775ff5 23 0x131020b0405370534052f052c04200218020f020e0a11]⟩,⟨2,0xbedfcc1f675e74,0x110101000112,[.raw 2 0x35ddfd7 8 0x132020204012d02]⟩,⟨2,0x5fc830ec791a6a,0x1000100111102,[.raw 2 0x1fdf55f 25 0x5370a3205300f2f052e021f04180211020f0a130131020b04]⟩,⟨2,0x45e605867ec692,0x1020100111100,[.raw 2 0x1fdf55f 23 0x5370534052f052c04200218020f020e0a110131020b04]⟩,⟨2,0x713dfd4663d48,0x1120100111100,[.raw 2 0x17df55f 23 0x5370532052f052c04200218020f020e0a0b0a13013102]⟩,⟨2,0x4b5b30f4d4d41c,0x110201000011,[.raw 2 0x35fdff5 22 0x13202012a01290128012701261421141a461801af11]⟩,⟨2,0x9d01c39fdf90a2,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013202]⟩,⟨2,0x8d62272da1a644,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020132020204]⟩,⟨2,0x63fac42a5ae5a,0x1101010111002,[.raw 2 0x177757f 10 0x12d020b040134020204]⟩,⟨2,0x1b5e5c7d9c42a0,0x1101000210011,[.raw 2 0x177fdf5 27 0x1370131012f040b080a3605320a31052e052c0a22062004180f11]⟩,⟨2,0x16776780c795da,0x1000100111120,[.raw 2 0x1fdf55f 10 0x1370203040131020b04]⟩,⟨2,0x1796abc23d0e4a,0x1100100111120,[.raw 2 0x17df55f 6 0x13302013102]⟩,⟨2,0x1b805a8ea628c2,0x10011000112,[.raw 2 0x3df5fd7 27 0x1300205330f32192f052d021d041b061804120210020f1e0b1e17]⟩,⟨2,0x24e6cee4322274,0x10111200110,[.raw 2 0x3dd5fd7 32 0x4b3732344b314b30022a0129022632221420321e0a191e1801c819012f020b04]⟩,⟨2,0x2b48150fcb8bc2,0x110111200110,[.raw 2 0x35d5fd7 30 0x19374b327d2e01290327012664221420141e0a1d14192818019619012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9016.length) := [(0x3c450c7a50318a0,3,16),(0xe4aa495db28654,3,32),(0x8d4f1810ed3bb62,3,47),(0xb2df1cbc3f1a1c,11,39),(0x2a92578476498,13,13),(0x1fb80febcddf840,13,32),(0x2fe88fbb4810,13,39),(0x3e1ebfd07711e72,13,44),(0x597419f47aa8c4,13,47),(0x1d771a0e9ad9a1a,13,51),(0x1f5aead859708,13,55),(0x27c93b2ffda6d52,14,46),(0xb3dfd22a3a800,14,50),(0x12986341b87d840,14,54),(0x1f98ba11853b5de,14,55),(0x75c0d4f0608224,15,15),(0x27d88acc65a438c,15,35),(0x50e54621a2b715c,15,36),(0x45c8bdb4cdf422e,15,47),(0x9a29d34c5e36a,15,55),(0xad9e433af33ef8,16,32),(0x14fe559647f50dc,16,36),(0x4abc62511eba36e,16,48),(0x252fa9aa25da87c,16,51),(0xd75e39cd648f44,17,17),(0x16932573b6364,17,39),(0x13609824d00b0bc,17,46),(0x32fc113381c446,17,50),(0x27ad4ebcbc30dbc,17,52),(0x2977b99e7e3918,17,54),(0x1223387b4ca3946,20,46),(0x230e2af98ca7df0,24,24),(0x44e6167314df28c,24,34),(0x35df831989a3e6,24,39),(0x37ca1283d1f9484,24,46),(0x31a5350d3156410,24,49),(0x255d9cae367facc,24,50),(0x6e33c5590cdf88,25,29),(0x27adcd67056a46,25,39),(0x6e76c852bf1e1a8,25,47),(0x1bab70a91d4d01e,25,53),(0xc963bcecfe378e,25,55),(0x8fbb3e975d6120,27,46),(0x28e721a55117cdc,27,50),(0xc60603c2e0cb66,29,46),(0x10e21514bd50f12,29,49),(0xaf6e7185102b5a,30,47),(0x23889ac6d82ebcc,31,47),(0x3c11674fd38a7a,31,55),(0xc458b92b632ae0,32,32),(0x1325ca09b314914,32,36),(0x4946d0fe22a29a,32,44),(0xa502726b42ad12,32,47),(0x3f291e36d9e10d2,32,51),(0x3b72e3fde2e3f72,32,52),(0x4815dc0cbff761a,32,54),(0x9452b7c27a9ad4,33,46),(0x1297a9f807913fe,33,47),(0x6df87636a75964,33,50),(0x12e36c1635af610,33,52),(0x1f927a36871ec,33,54),(0x1ac69547eef9e50,33,55),(0x2eb04caf385cd74,35,44),(0xce5ead95db6da,38,52),(0xa924b10f34d9c,39,46),(0x3ff67d24478768,39,49),(0x2ba63c44684a50,41,55),(0x93319e3b6f689,42,48),(0x20d0042fed4a30f,44,51),(0x889ad6c2e4b3b86,44,54),(0x1d899fa9977565c,47,51),(0x43c1d94daa513c0,47,54),(0x2d482d14ab9f355,48,50),(0x47762904503164c,49,49),(0x1aa05b53a189f2a,51,51),(0x68c41c3ddb3625b,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t9016 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9016

namespace W113Vega13.C00.N9018
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9018
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9018.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x284f866cfa8a7c3594ec,0x12011000011,[.raw 2 0x3df5ff5 21 0x1310205380533052f021d04180211020e140b0f11]⟩,⟨2,0x76aa5221868de1af4b5c,0x112011000011,[.raw 2 0x35f5ff5 23 0x131020b040538053505340533052f06180211020e0f11]⟩,⟨2,0x1d262ddabd405e36b09e,0x110201000011,[.raw 2 0x35fdff5 22 0x13202012a01290128012701261421141a461801af11]⟩,⟨2,0xe1e9fdee693bbbf4b32,0x1020110101100,[.raw 2 0x1fd775f 23 0xa3805360534052d052b02180210040f020e1413013502]⟩,⟨2,0x1cdeda0a494727f4b8c4,0x110101000112,[.raw 2 0x35ddfd7 8 0x132020204012d02]⟩,⟨2,0x1c965cd6cae12482aa76,0x121001010011,[.raw 2 0x377ddf5 23 0x135020a3805360534052d052b02180210040f020e1413]⟩,⟨2,0x3573d693398f7c83a42a,0x10201000011,[.raw 2 0x3dfdff5 23 0x134021937193301290a1b0a1a20180a110a0f6e0b6913]⟩,⟨2,0x18994fd24bfe07fd290e,0x10110201100,[.raw 2 0x3dd7f5f 27 0x138020704053505330532052f0a23041902130211020e0a0b1415]⟩,⟨2,0x3a9db5cc39f50af67884,0x110011000211,[.raw 2 0x35f5ff5 21 0x12e020538053505340533052f06180211020e0f11]⟩,⟨2,0x361119100d3277cef190,0x1002100111100,[.raw 2 0x1fdf55f 23 0x538053505340533052f06180211020e0f110131020b04]⟩,⟨2,0x145f896c7c5c0b5030fa,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af110138020b04]⟩,⟨2,0x5f3f4b25ee90eab058,0x1121011010011,[.raw 2 0x1775df5 22 0x2290128012701261421141a0a0e3c0d01af11013802]⟩,⟨2,0x14228d52bc86613baf28,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020132020204]⟩,⟨2,0xad508a41110d9945d4,0x1101010111002,[.raw 2 0x177757f 10 0x12d020b040134020204]⟩,⟨2,0x27e146abf5f92c427e3c,0x1001010111102,[.raw 2 0x1f7755f 24 0x732f732e012a02280a210a201e1a38180a0e01a513013202]⟩,⟨2,0xe3f5eb85a9d2334c626,0x1101210111100,[.raw 2 0x177755f 23 0x1937193301290a1b0a1a20180a110a0f6e0b6913013402]⟩,⟨2,0x1b9ce91e520d8e0f83ce,0x1121001010011,[.raw 2 0x177ddf5 23 0x538053505340533052f0211020e060d0f110138020704]⟩,⟨2,0x26207d3a649f67511a80,0x20101000011,[.raw 2 0x3fddff5 31 0x134020f38143737351933052f0a2e142c012650231c18140f0e0e140b551b]⟩,⟨2,0x3efd85debdcb29f0df7c,0x20100101100,[.raw 2 0x3fdf75f 22 0x1380202290128012701261421141a0a0e3c0d01af11]⟩,⟨2,0x35eef05b5462cec1cdac,0x10100201100,[.raw 2 0x3ddff5f 29 0x138021937192e01290a1e141a2a1914130a110a0f0a0d01a00b019b17]⟩,⟨2,0x202f17c262ec3ae73b0c,0x110100201100,[.raw 2 0x35dff5f 24 0x138020b04012a01290128012701261421141a461901af11]⟩,⟨2,0x81072519df8b171ce78,0x1100100111120,[.raw 2 0x17df55f 6 0x13302013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9018.length) := [(0x5d04c87f6442d2953d0,1,39),(0x2bd567eb6822320b3f68,3,21),(0x13e1f39b5c7664a18615c,3,22),(0x100295c2add3b4bd9890,3,40),(0xfbd6f8c25d5b94f2dc4,13,14),(0x2137e7c5cbb94a1c9a0,13,17),(0x70540ea70d9456eed4ec,13,33),(0xb20d279796a55c35a266,13,44),(0x614b8b54050be211e5c0,13,55),(0x60b221002cef284aee8,14,14),(0x9d29810f2a9e84f09b6,14,44),(0x1e54959c1c203e83d35c,15,15),(0x2b6ac40235d7ca34dbde,15,44),(0x38f94fbbef306ad8dd68,15,55),(0x28e675905527c25df0a8,16,16),(0x549a8facbdc6c1276d2c,17,17),(0x4d47c42272422d80ba6c,17,25),(0x3ce014c2804663af94c,17,39),(0xa869924e5e58142c5764,18,51),(0xb1d32e33b0ee2a3a0c4,18,53),(0xb92b6c1f317eea8f4822,20,48),(0x963822134252094a078,20,52),(0x7edd6df9f7d965d8a02c,21,51),(0x929967406005026c897e,22,48),(0x5cdca0c0b53f6b74b40e,22,54),(0x352b52336564c2f68b92,22,55),(0x4be99623954b46de57cc,23,52),(0xae526e1dc83224848a18,24,24),(0xaa3b275404b7aedee30,24,39),(0xe4ff3de5f3d75daeee,24,42),(0x117cde9ad852dd2dc782,24,52),(0xad50167361d98fe78a2c,24,56),(0x3643c0ba418164bdfdc8,25,25),(0x22edbd2c6ea97ab8eb60,25,26),(0x3a78da8c8a0ed2a79ccc,25,29),(0x5ced1f2b63723801318,25,39),(0x11386c5170fa0c6786d86,25,47),(0x8d650b1d9c4fe049e214,26,47),(0x362c3524f57bfceba8a0,26,51),(0x380eeead958acc9dc54a,26,54),(0x9d9a35d0bfa9ba0cbbee,27,50),(0x1a9bada3b89b9700236c,29,29),(0x3cb112b5a0d9a988afe,29,39),(0x19e9713ffdbfd06de718,29,49),(0x4a859f4253c6980c224,30,34),(0x88234fccb2620503bb14,30,47),(0xd2370ec00b5b45c0ad4e,30,56),(0x1fabbfe7d1be8c5ef53a0,31,35),(0x3214ba853b2d3f5c51e2,31,47),(0x37a36194b0f5ec614856,31,51),(0x6bd2b109c040ab7fa8c8,33,33),(0x3893cce70ccc864b6178,33,47),(0x49ccf3b11b1233bf19f6,33,52),(0xd201ed5c09728da54214,33,54),(0x2da96192021094cb5fe,38,44),(0xbda9c95221354bee8d9,38,47),(0x178ca69947565604afce,38,50),(0x477690a56d5c71cbd75,38,55),(0x2b6698c93ca6cbdcb48,38,56),(0xcb0e44e9f6b11116efb,39,48),(0xf973845e1edb9a5dcb6,39,51),(0x52169d0f6536f1a845b,39,53),(0x1bb8114c285a8193244,40,47),(0xa795d20f2cc79faa598,40,48),(0x115ebf2024dd225b1f4e,40,56),(0x48f169f41275fddfc46,41,49),(0xcfe57522d099142e24a,41,55),(0x25583fbdb359085dd92,42,46),(0x18e82838e4c275e28591,42,48),(0x21e45d504f5d919a03d9,44,54)]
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
theorem conclusion : AffineWireTree.Solves t9018 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9018

namespace W113Vega13.C00.N9022
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9022
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9022.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x5fedc7d38c3cdc5078f4e,0x11012000011,[.raw 2 0x3d77ff5 21 0x131020a3b0a3605340f33052f06200211020e1911]⟩,⟨2,0x4c102255a1e869a019394,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020132020204]⟩,⟨2,0x33a9ac2cbfed4a8454e0c,0x11011000021,[.raw 2 0x3d75ffd 6 0x13102013302]⟩,⟨2,0x1a899864ade81d351bd3a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013202]⟩,⟨2,0x45c6fa3f833e65232b45e,0x1101010110002,[.raw 2 0x17775ff 12 0x13b02220401340203020206]⟩,⟨2,0x50b77f365a1b6ecf39a3c,0x110201000011,[.raw 2 0x35fdff5 22 0x13202012a01290128012701261421141a461801af11]⟩,⟨2,0x16e15c23313853698f078,0x1100100111102,[.raw 2 0x17df55f 19 0x5330f320f2f0f2e06180211020f0a0f013102]⟩,⟨2,0xd4f3f62e93fa989b27d2,0x1021010001011,[.raw 2 0x1f77f75 21 0x12c02053b053a053405320a2206200218020e0a11]⟩,⟨2,0x3c7f9d6831eb1c3cbf202,0x111002010011,[.raw 2 0x357fdf5 6 0x13502013602]⟩,⟨2,0xc1dbcdc479737a7ad4a0,0x10011000112,[.raw 2 0x3df5fd7 31 0x13002053b05330f32232f0a22021f041d041b081806120410020f1e0b281b]⟩,⟨2,0x226d7f3c1499a8d43fbd0,0x110011000112,[.raw 2 0x35f5fd7 29 0x12e0232341e3201822f012a0a1f141d0a1a2a1814120a100a0f019b17]⟩,⟨2,0x2c351676a7756510bdc92,0x1101011010002,[.raw 2 0x1775dff 12 0x13b02013402220203020208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9022.length) := [(0x146219da52d2a50e58dd0e,13,47),(0x431395deaeece7b49c236,13,51),(0x170269c43800937e69988,14,32),(0x120c282c7d6d47bfe44b2a,14,48),(0x1782fa28536e1329eb816e,14,51),(0x6a980b22e23d05b1b098,14,54),(0x6da5f258cc1a13f05643e,14,59),(0x5e34be87e8f842ddbbd34,15,16),(0x976bf9d500d5b67cc910e,15,47),(0x859553e3c76b40b7651bc,15,48),(0x21abee237e1c6b4abba4c,16,20),(0x263f401737ddd29c1eb40,16,22),(0x731d370eb8dc3c638d44,16,24),(0xebe8fe3fd69213ccbc8c,16,28),(0x149df24397a6339786f38,16,33),(0x5a83096121b34bcb1bf6,16,40),(0x3d6e301ec8f8a26a6b8f0,16,44),(0x148d8a9ad9a751b37bcd0,17,17),(0x29723d59a6b7e59ab0ffc,17,32),(0x61df5f5899d0a5274e40,17,47),(0x88012e30722ec446997ee,17,51),(0xf255cf7da1a092eff30c,19,52),(0x362b66497d759c75cd684,19,58),(0x4355c35a48b247349009c,20,35),(0x1dd6e6f0603fe8f4f747e,20,58),(0x108e22234d7a191d027902,20,59),(0x604de001c68e33c6e8af6,22,48),(0x3a96988a723a94f10ede,22,59),(0xc42a1b4fd47cb8653e526,23,47),(0x8b45554bd99345d035788,24,24),(0x6b0318782fa8a81623d44,24,34),(0xf9fbb156a9d76c6569fe,24,39),(0x885f304df3ece91c554c,24,42),(0xcbdd10dffe02cce5e0e8c,25,34),(0x197d7cd664382bde0fda,25,39),(0x1b249fa3caddabbef55d8a,25,47),(0x109a365da840026f547ac,25,58),(0x262bd74d0e19ca8e8bc62,26,44),(0xa04bd8f813abcaad09aac,26,52),(0x67c916f59f2bd21801c,26,58),(0x1f8a835c5f0059a124f2,27,48),(0xfc6a7c7b843f63b2d9ad8,27,59),(0x2d9d1e02a410928f854b4,28,35),(0x4c4abfd4f50ac78fef1d2,29,46),(0x559ab34011468f27117e6,29,58),(0x9f6b7b144bc9a51f3996c,29,59),(0x1bcef86b3d171c9df7f290,30,34),(0x9129a532cc1b80ee23bc,30,39),(0x2af02ed24a4ef7fb421fa,30,49),(0x1ed160d75135db6c921b6,30,58),(0x2568e489937dd94950052,31,44),(0x432bbb0e2e2fa5fc4b5e,31,52),(0x8a58a2d2aabe837964f0,32,32),(0xc4e6c9fc8a8c8735a8e4,32,38),(0x27b8efa4ae78ae02301e,32,39),(0x19073dac99e7e2286098e8,32,51),(0xfc77d8cbd74946464bd4a,32,59),(0x8a9c919f15e65a0098f4a,33,47),(0xc884cc2dfd37670205132,33,51),(0x22c496eeec6fc72a1931a0,33,52),(0xaebfdce3c17d350fd428,35,40),(0x3306068dfa593144dfa8e,38,47),(0x1a61a286f1b69c6e1831e,38,48),(0x293de6599440180afc957,38,52),(0x9748211f8b4ca2931a03,38,54),(0x606c368e3aa2dea09784,39,51),(0x1cd700cefe4744689be5a,39,52),(0x2da6bb293b25b15b4fd,39,56),(0x1c5bc218f75f126c2b052,39,57),(0xc0abb3f697de77a75053,39,58),(0x668fce926168f30fcd68,39,59),(0x1dda03607a74da62c886b,41,52),(0x1436d93a1e096a664686,41,58),(0x12e0b7dc413e8cb86a5b2,42,52),(0xc9d282f40861f4174315,42,58),(0x18a1e6fe36dbe658b16dbd,44,54),(0x25b13ab996a8804d82b27a,47,51),(0x1786c6b90faa79882b40b,47,54),(0x731abbfadb713a6d90f31,51,53),(0x17d87e785a4cd57c04b4e9,53,54)]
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
theorem conclusion : AffineWireTree.Solves t9022 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9022

namespace W113Vega13.C00.N9023
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9023
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9023.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x206d00aaeabcd515950,0x11011000021,[.raw 2 0x3d75ffd 6 0x13102013302]⟩,⟨2,0x38b9e67ed7cecf71a8,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020132020204]⟩,⟨2,0xd2bcdb2b583e5480dc,0x1001011010021,[.raw 2 0x1f75dfd 8 0x13902013b020b04]⟩,⟨2,0x38fb7de140a57325a8,0x1101010111002,[.raw 2 0x177757f 10 0x12d020b040134020204]⟩,⟨2,0x1ece9e0de365a42fe0,0x1101210111100,[.raw 2 0x177755f 23 0x538021c021b021a081802110210020f1e0b1913013402]⟩,⟨2,0x12d3e6e4aeabce59878,0x1101011010021,[.raw 2 0x1775dfd 6 0x13802013b02]⟩,⟨2,0xadf7ec16bbbd06aafc,0x1001010111120,[.raw 2 0x1f7755f 8 0x13a020304013202]⟩,⟨2,0x751562ddb177b8ba5c,0x10011000112,[.raw 2 0x3df5fd7 27 0x1300205330f32192f052d021d041b061804120210020f1e0b1e17]⟩,⟨2,0xb81ed33e9e9fb7ba78,0x110011000112,[.raw 2 0x35f5fd7 29 0x12e0232341e3201822f012a0a1f141d0a1a2a1814120a100a0f019b17]⟩,⟨2,0x130bc4310b93ca50f8,0x1001100111002,[.raw 2 0x1f5f57f 29 0x32341e3201822f012a0a1f141d0a1a2a1814120a100a0f019b17012e02]⟩,⟨2,0x65e87e7c77c645c3d8,0x10101000012,[.raw 2 0x3dddff7 23 0x134020a2f0a2e052d021b021a02180211020f140b0f13]⟩,⟨2,0x2410751a31a195a120,0x10201000011,[.raw 2 0x3dfdff5 23 0x134020538021c021b021a081802110210020f1e0b1913]⟩,⟨2,0x66f7bd40b1e02dc320,0x1000100111102,[.raw 2 0x1fdf55f 12 0x12f02240202060131020b04]⟩,⟨2,0x447bc8656e2d6e8d38,0x20101000011,[.raw 2 0x3fddff5 21 0x13402053b0a3a0a370535052f0211060f020e0f11]⟩,⟨2,0x49799ee68d5a8e9c44,0x111002010011,[.raw 2 0x357fdf5 6 0x13502013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9023.length) := [(0x365367f2b984894fe0,11,42),(0x1759acad8804200970,12,33),(0xa53e836f6658f79b70,13,32),(0x6a6cdf259b8d17be70,13,47),(0x26f64c07307a755a858,13,51),(0x1c2df3b2ad25cdb6874,13,58),(0x6b7471e44f02c66d8,14,24),(0xdb66cc865113b94978,14,25),(0x9518801ef5177abb70,14,32),(0x207c509453d3d9c6890,14,36),(0x57b83ef2efe77848d28,14,48),(0x28f2aa44df83cd709f0,14,51),(0x13da0ccbb0068907728,14,57),(0x12c3354389c0faaf428,15,15),(0x23b44c21834c56e07ac,15,44),(0x50f822d29f73b5d56e0,15,47),(0x2f4df6cb77c69cbb7c8,15,48),(0x1780e5bbf8eb2c2278c,15,52),(0x988d2bfb0a015b6340,16,22),(0x1be302ba8d594c223a0,16,24),(0xd103185a772a726590,16,31),(0x2fcdaebd309eac4f9e0,16,34),(0x41e6fb72b8e03f6e4,16,42),(0x22ea998560a31c64478,17,32),(0x1c4b571948b0e8b20,17,39),(0x178c00de5808e2c6c58,17,57),(0x4961b7e5c8909b2c78,17,58),(0x13ff5e294b809570a5c,18,58),(0x6cfffd6202449262e8,19,58),(0x30b13903a486a5f674,23,47),(0x162cef08517776a8380,24,24),(0xd28686c6331445f168,24,25),(0x16be8f640124a1dcb4,24,42),(0x15f6b03e4153cebd890,24,45),(0x4081814f90a2063ce8,24,54),(0x5b2620f6809ff6578,24,55),(0xad224e064fe2bd3a0c0,25,47),(0x3c8c0e58f8a65282674,25,59),(0xa67770592d8db1fb32,26,47),(0x7ff27bf650eb84d7dc,28,58),(0x2bd86174f11b1b238,29,35),(0x2d6b7eac4e9b730c3c,29,48),(0x3e930e7829dd8a1e6c4,29,52),(0x2b0f9d050e6a444b4f8,29,54),(0x1f6b882ff57f04d2f08,29,57),(0x114021c64f8ac64a540,29,58),(0x18e2e9833371ab35d0a,31,50),(0xbb49e4dd28136bc0d0,32,32),(0xd8c79eee14bccfac,32,39),(0x1ec3c0d37d06debad8c,32,51),(0xb30edbfd6a0eb86e10,33,35),(0xaa113b9607f4936e128,33,47),(0x1dbc93fef6d8a2e1378,33,50),(0x21bbbe88a3dbf11549c,33,51),(0x13b0a32373eb4c7d22c,33,52),(0x8299eda03fee51151,38,47),(0x57fede2e432c5914b5,38,50),(0x3f962a84d430d61050,38,52),(0x3a986aa7dcdcafcce4,38,56),(0x311b54554dbdcc4c4,39,46),(0xbd42173c40141126f0,39,47),(0x2b0ad42cdad82d7432,39,50),(0x26fe4a99a2232bc19e,39,51),(0xbc46cf5ba5d83a514,39,58),(0x3bec39ea880977b504,39,59),(0x82a7b259103eef194e,40,47),(0xc34032df524bb9555,40,50),(0x4697f1da7f4bdfaa0,40,52),(0xc28a26f911066101a,40,58),(0x501c66eec3b88d6cf9,41,50),(0x1f274bd2152ebd130,42,44),(0x1324aa7ba2a3bcfc174,44,54),(0x8fd81508ebecc789adc,46,59),(0x99d045978ec740b18e,51,53),(0xd63a3ea63db682bdb16,54,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t9023 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9023

namespace W113Vega13.C00.N9026
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9026
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9026.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x51a24288e9c5bc5244782,0x11012000011,[.raw 2 0x3d77ff5 29 0x13102143c053a0f361e330a32052f052e0a2308200811020f020e3219]⟩,⟨2,0x1efc7428106f09e144da0,0x110201000011,[.raw 2 0x35fdff5 22 0x13202012a01290128012701261421141a461801af11]⟩,⟨2,0x3797098fb67032fb9641c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013202]⟩,⟨2,0x26789131e21a7da6dcb4,0x1101012111100,[.raw 2 0x177755f 35 0x643b01c83801963719367d3301fa2e0127092603f4231420018218461103f419013402]⟩,⟨2,0x180e890fa36f3a709e896,0x111011000012,[.raw 2 0x3575ff7 12 0x131020b04012f0224020206]⟩,⟨2,0x1f83c1a5b7b90e42079d8,0x110101000012,[.raw 2 0x35ddff7 31 0x13202193c01872f552e012a012814200a1f0a1b281a2c180a0f0a0e01b919]⟩,⟨2,0x4b891f05ab51567908352,0x1001010110002,[.raw 2 0x1f775ff 12 0x13c022204013a0202020106]⟩,⟨2,0x2455218d3bcb097fd810,0x11011200001,[.raw 2 0x3d75ffd 25 0x53c053705340a32053114230a2202200618020e0a15013302]⟩,⟨2,0x18b2f3278f80c868fcbf8,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020132020204]⟩,⟨2,0xb9f3ce38cd889b149d2a,0x1100100111102,[.raw 2 0x17df55f 19 0x5330f320f2f0f2e06180211020f0a0f013102]⟩,⟨2,0x12eca9dd1680ea3fd1a,0x1101010110002,[.raw 2 0x17775ff 14 0x13c0222020b0601340203020206]⟩,⟨2,0xd6619daab3bbb1bf2042,0x1000100111102,[.raw 2 0x1fdf55f 12 0x12f02240202060131020b04]⟩,⟨2,0x2df3e9338e0ecf00c6476,0x10011000112,[.raw 2 0x3df5fd7 31 0x13002053a053805330a32192f0a22021d041b061804120210020f140b1e1b]⟩,⟨2,0x2d225772b97678341b1d4,0x111002010011,[.raw 2 0x357fdf5 6 0x13502013602]⟩,⟨2,0x27c904ce680700c98e718,0x1101011010002,[.raw 2 0x1775dff 14 0x13c020b04013402220203020208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9026.length) := [(0x1aca80c3f98f90595518,12,17),(0x19fba0cba4a46d22fbf644,12,32),(0x1959642623d828148b94,13,17),(0x53e327718ba0bbfac70b2,13,50),(0x11395cb5fc7408098bbe4,13,51),(0x2f5e339b48d91702a4fdc,14,32),(0x102a52e17672f163285d32,14,48),(0x13d839b5cf1db46aba2b10,14,51),(0x1cdbf9263450c5d967c0a,14,59),(0xa4bd28e636b28fce3c092,14,60),(0x232da59af083fc2059d90,15,16),(0x9e8e858acd65619741f0,15,17),(0x10eccf42fe4f0973a08ba4,15,47),(0xc3e41f4a18e410a81870,15,51),(0x299fa05bb5dc269c38030,15,58),(0x2d793aa9bc3bfc13cdf18,16,16),(0x253a84f3cb792a4b2cd0c,16,20),(0x6cc32b3778ae2be041b20,16,22),(0x314993c6cb0b8799d849c,16,33),(0x10dc6f407fd79f510bfb0,17,32),(0x5f765feb7922d993bfdc2,17,51),(0x7ba16926fa02fcdfb4b0,17,52),(0x3bbad927cf22dead91346,17,59),(0x449ce777d05d84d66d4a6,19,52),(0x8a2a117c916fd5b41aa04,20,35),(0x1dc589547ec37d017686e,20,46),(0x7c4c7651675b1f763c1c,20,51),(0x39dabeff454345c704a48,20,54),(0xc751361a98363a4b2de7a,20,60),(0x245d5a3056571741ccd64,22,35),(0x6e56c791da98bbabc654,22,46),(0x8e53beaa1c4efdd6633dc,22,60),(0x41db14356026383fa2ee,23,47),(0x4a440add7393875606f58,24,24),(0xd59ca0782b7c7ecb6da4,24,39),(0x6e1458b4a74970d5b6aa,24,42),(0x16a955376d6f7788e132e0,25,34),(0xabfed7c0f5d647fe3466,25,39),(0x1bf0d21fc795ee9e169e62,25,47),(0x56ba19e5375a7609db8aa,25,52),(0x61e1e413a88d8a3aefaca,25,53),(0x3eaf5854cdc18a08255aa,26,47),(0x3f09a6e9f832d54664404,27,35),(0x5e27c6a2e91e0622a06a,29,39),(0x2f05d47d732de72d9482c,29,50),(0x8833abcf8ae024d60ce2a,29,51),(0x8ee4cd415656db46e5ee2,29,60),(0x55691a5017e88fc47722c,31,44),(0x3512f5552ce5eb95f0278,32,32),(0x10d5491d115fa5280d0d7e,32,51),(0x3be1c7f816221b2a96108,32,52),(0xe7839d159fd5195709138,33,47),(0x1089dd9a341434e599fe2,33,50),(0x6b7bcd7ed6d71cbd39e2,33,51),(0x105769d5fc3fdaead579a8,33,52),(0x6ed2eb67bb29c82976,34,39),(0x14a5a922a4be4f9f4c982,34,41),(0x1ff83ef10a73be1d5a810,35,38),(0x161fa0c51378e3933aea5,38,47),(0x34877adfb744671d325f,38,51),(0x186974cb5a07c0745f845,38,52),(0x76455eca8e81450d5ea,38,54),(0x389dd3c361cb3a03a82a,38,58),(0xbfc8c65a22090ccd8d4b,38,60),(0x4c14d9bcaadaf029cde1,39,46),(0x1762d4fdf6e5a1b86030,39,49),(0xc1d9a8783137e213ef4,39,53),(0x412969885920b359eaaa,39,56),(0x2132e71ba23bde819882,42,60),(0x15dfafb436b8d0ea2525c,44,46),(0x33ee0fb67216aaf13231d,44,54),(0x28327789216697533b9e8,47,51),(0x94a192cc72d6c71742f9b,47,56),(0x12bfdccdf7cbd90f66941d,47,59),(0x10de2b4c2f289a2db6897b,51,59),(0xd673d6ce45af78be21630,53,54),(0x144665c4554c62f505167,55,55)]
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
theorem conclusion : AffineWireTree.Solves t9026 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9026

namespace W113Vega13.C00.N9027
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9027
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9027.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x55f66404f9f5577e,0x110201000011,[.raw 2 0x35fdff5 22 0x13202012a01290128012701261421141a461801af11]⟩,⟨2,0x5aa6cda4c8558dd0,0x11011000021,[.raw 2 0x3d75ffd 6 0x13102013302]⟩,⟨2,0x7db8b50483872078,0x111011000012,[.raw 2 0x3575ff7 12 0x131020b04012f0224020206]⟩,⟨2,0x216d10a20d63ddfa,0x110101000012,[.raw 2 0x35ddff7 24 0x13202732f732e012a02280a210a201e1a38180a0e01a513]⟩,⟨2,0x1e7daa335444e2a4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013202]⟩,⟨2,0x132431f553fb103e,0x1121010111100,[.raw 2 0x177755f 21 0x535052c0a2302200418020f020e0a0b0a11013402]⟩,⟨2,0xdf2e6803804e36ce,0x1001011010021,[.raw 2 0x1f75dfd 6 0x13902013c02]⟩,⟨2,0x61c2dced66f732c,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020132020204]⟩,⟨2,0x3814f52843a16ba,0x110101000112,[.raw 2 0x35ddfd7 8 0x132020204012d02]⟩,⟨2,0x19fc126b75210790,0x20101000011,[.raw 2 0x3fddff5 21 0x134020535052c0a2302200418020f020e0a0b0a11]⟩,⟨2,0xe5036d18df77a10,0x10201000011,[.raw 2 0x3dfdff5 25 0x13402053c05380537021b021a081802130211040f140b1915]⟩,⟨2,0x1979f1b3bc3dcdbe,0x10101000012,[.raw 2 0x3dddff7 23 0x134020a2f0a2e052d021b021a02180211020f140b0f13]⟩,⟨2,0x351ecfc8aefad360,0x111002010011,[.raw 2 0x357fdf5 6 0x13502013602]⟩,⟨2,0x1f9c33eef2434b6a,0x1000112101100,[.raw 2 0x1fd775f 6 0x13602013502]⟩,⟨2,0x7b56e5df6dc45e7e,0x10011000112,[.raw 2 0x3df5fd7 31 0x13002053a053805330a32192f0a22021d041b061804120210020f140b1e1b]⟩,⟨2,0x12e08cf22d9233ee,0x110011000112,[.raw 2 0x35f5fd7 29 0x12e0232340532019b2f012a141f141d2a180a130a120a100a0f019b17]⟩,⟨2,0xf5e36b9977b4bc8,0x1000100111102,[.raw 2 0x1fdf55f 12 0x12f02240202060131020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9027.length) := [(0x5b687338cbbc85f2,11,39),(0x14f94a0e8dcf05d2,13,47),(0x1362d146b49c214b0,13,51),(0x3f99491cacec17b4,14,15),(0x31683efb6d525490,14,25),(0x2c45a844bb22ccb8,14,30),(0xc01562316ee8740,14,32),(0xd3107601d52aa694,14,36),(0x1f75018c17ac6794,14,45),(0x1eec7a195fb4d2020,14,48),(0xd21a4256972992ae,14,51),(0x8f44fd1d083ccae8,14,54),(0x1599669409ab84856,14,57),(0x60e91aa4d312ce38,14,59),(0x9b3e9f5860144844,15,15),(0x1b3167368d8bb39fe,15,46),(0x2def90dae500f878,16,16),(0xf08f33e6e55e87cc,16,24),(0x1b036fe5bc2cbf0fc,16,34),(0x72914c1f5231d9ec,16,44),(0x53c52c1bb583ab7e,16,46),(0x30ae187825d36e042,16,47),(0x1c55a668a7f01a61c,16,50),(0xc21491a7985f9abc,16,58),(0x975a2d92c22002f0,16,60),(0xca4c14fc7c9e0414,17,32),(0xef9a19c63a773450,17,35),(0x9fa0718f4a76db90,17,53),(0x7dbb96ae489d8caa,17,59),(0x1bd891d2d67eeb84,18,47),(0x1f2998eec5ebd68e,20,50),(0x9dc4ac015ee7c3f4,21,35),(0xac8b2d4fd2caff24,24,24),(0x2aaf29f7d1a1eba0,24,25),(0x1080bd9927b267b8,24,37),(0x14567b92c9224788,24,39),(0x15aa10f906741ff6,24,54),(0x292d94871bd89464a,25,47),(0xc7097c5b5271e3fa,25,52),(0xae419fec9117cba,25,53),(0xe341fe358be60476,25,60),(0xbeffd177ec8491a4,29,35),(0x26411153b521f0616,29,50),(0xa0499c784f1861f6,29,51),(0xb89cd85d224c46ce,29,54),(0x12c6aa10fdeaad9e,29,56),(0xd5784e8ae9b3baee,30,47),(0x1fa91cff63f0a2600,30,52),(0x278efd0722be7030,31,34),(0xd852b8ba41e99f0,32,35),(0xe33608e23b9cc0da,32,51),(0x9d553eddbc06cbee,32,52),(0x568a664782fd0988,32,59),(0x7635aefa3c2953c4,33,35),(0x34ee4a497c3b7f134,33,47),(0x180878d58bb063fa6,33,52),(0xe8d83195b3174c6,34,39),(0x3a68eb02ccc2567,38,47),(0x35bc55731be31deb,38,52),(0xb6fa913b56291ec,38,57),(0x124ce05ac6fd74f0,39,47),(0x2471ab6eda36dc2,39,50),(0xb115ac739a499d1,39,51),(0x341ac9e08fd60221,39,60),(0x2e5b2c902f292e34,40,47),(0x137cce62c05225fb,41,47),(0x216f0119614e110,41,52),(0xf6a6dcc359a437af,44,46),(0xa535fe07d7a911be0,46,60),(0x31b92a2bbfd83088,51,58),(0x95ba5f187a7a26e0,51,59),(0x675928e2db69e2a4d,54,60),(0xfce2df362f63ed66,56,60),(0x12e2cab3a47d926c7,59,60)]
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
theorem conclusion : AffineWireTree.Solves t9027 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9027

namespace W113Vega13.C00.N9028
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9028
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9028.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x4925333ee06470d68fa54,0x11011000021,[.raw 2 0x3d75ffd 6 0x13102013302]⟩,⟨2,0x8ad6c3179beee380aebac,0x111011000012,[.raw 2 0x3575ff7 12 0x131020b04012f0224020206]⟩,⟨2,0x1b404e74f8c2456fec016,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013202]⟩,⟨2,0x79594428f582db21c28da,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020132020204]⟩,⟨2,0x6b4fd942a2e1f8167f5d4,0x1001010111102,[.raw 2 0x1f7755f 28 0x193b19306e2f552e02280a210a20281a36180a12140e01b917013202]⟩,⟨2,0x724cbeefeeb4d1f013398,0x1001010110002,[.raw 2 0x1f775ff 14 0x13b0139012f0601320203020206]⟩,⟨2,0xe6aa3b59abbd76ebaa932,0x110201000011,[.raw 2 0x35fdff5 22 0x13202012a01290128012701261421141a461801af11]⟩,⟨2,0x118a6644cd62859dae46a8,0x121001010011,[.raw 2 0x377ddf5 30 0x13502193b193a0f365a3455306e2f0427281802160e10340f0a0e01b419]⟩,⟨2,0xde9a367cb90b6080dcff6,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13902013b020304]⟩,⟨2,0x25ba9137126003510fab8,0x110101001112,[.raw 2 0x35ddf57 14 0x1320203020206013b0139012f06]⟩,⟨2,0x1fbaad4af07f2cce8f97a,0x1020110101100,[.raw 2 0x1fd775f 30 0x193b193a0f365a3455306e2f0427281802160e10340f0a0e01b419013502]⟩,⟨2,0x3aebf266cf6c2f7a2c0,0x110201001001,[.raw 2 0x35fdf7d 21 0x13a02053b05350534053302190618020e0a010a11]⟩,⟨2,0x762110982afdd8a8180e4,0x110110201100,[.raw 2 0x35d7f5f 25 0x13b02030405350a340533052f0a23041902180211020e0f13]⟩,⟨2,0x3c1814bc7829e433a4a36,0x110120101100,[.raw 2 0x35df75f 8 0x13b020304013902]⟩,⟨2,0x3f2060e73a872a35cdee2,0x11011200001,[.raw 2 0x3d75ffd 41 0x6eb3b03903701af3601af3409fb3101af3008cc2f122a072601fa2001e619141832110bdc1b013302]⟩,⟨2,0x6abd9af77a8658bce5396,0x10011000112,[.raw 2 0x3df5fd7 25 0x130020a3b053a05380a330f2f052c021d021b021804121415]⟩,⟨2,0x49a09e9793f3412265800,0x110011000112,[.raw 2 0x35f5fd7 29 0x12e0232341e3201822f012a0a1f141d0a1a2a1814120a100a0f019b17]⟩,⟨2,0x25ec73816cbea962d56e0,0x1000100111102,[.raw 2 0x1fdf55f 12 0x12f02240202060131020b04]⟩,⟨2,0x2d51b18b2183e8d21ed68,0x1100100111102,[.raw 2 0x17df55f 29 0xf3b053a05380f330a32282f142e1e24042108180411040e1e19013102]⟩,⟨2,0x6d8b581ef819ca977010,0x110100101102,[.raw 2 0x35df75f 10 0x13a0222020206013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9028.length) := [(0x2f279cec780f29f41941c,13,14),(0x1ec8077375048476410ac,13,17),(0x9cd362216e9cb716274bc,13,58),(0x690f5b81103a457159708,14,15),(0xf69f9ad99e2fe1134aa10,14,33),(0x5ec09c910f93b5ee3ab80,15,15),(0x38baa4bb4ac4f3991a8d22,15,47),(0x128d73fb34b2dccdeb6220,15,58),(0x1828ba9dec80ac01c5e528,16,16),(0x284abc589e0a25170ea6ca,16,46),(0x296cd99921ce8f4c714bdc,16,58),(0xa00ec52b3829405e8b6e2,16,59),(0x68be64e59c80df5edb37c,17,25),(0xc0bd0a7f2a326691b096c,17,29),(0xa1183ac6e38c598d3ca0c,17,32),(0x7bd95cac94d144480682,17,39),(0x2198e3bb5087638b2d477a,17,51),(0x496cde5180e88622f8b72,17,57),(0x6974d5b8a5e7548c0390,19,24),(0x8837b6994eb6fc160970e,20,46),(0x14bf2b76f06acc74fce9fc,20,54),(0x1e1d3975f5a23496a6bd4e,21,57),(0x1593071d58558916102466,22,46),(0x544f7f3d3f0279c0afaba,22,51),(0x899cd7f3a4cfebe51f256,22,56),(0x2b7bb5e1b2f80a02657b2e,23,47),(0x7bffc79dc462652dd92d4,23,53),(0x106bb291b6fb063dfb788,24,25),(0x37ab0106cbdaf1e11f520,24,39),(0x2642da1157295bec76a2,24,42),(0xa8a1b0b5c2c95e4b6ffea,24,47),(0x1e44ebaaaf9e337df3d03e,24,59),(0x341d089f6b730964b3afc,25,25),(0x1353c64da54b9ff48e940,25,29),(0x14f2cc3bd288a7f9a6f86,25,39),(0x13c9caf928098810f1b5d8,25,47),(0x156324e279935190b6c100,25,53),(0x112168ecce4b0ad89f49c,26,39),(0x24fa8210b18055f107db56,26,47),(0x279cfed53fdf99e537f50,26,51),(0xda6e97506ba73f9069db6,28,52),(0x8f75dcbfb5b097484ef9c,29,29),(0x745764852782047d7775a,29,50),(0x1c2347a0d4e79f711eef98,29,56),(0x3683ebdcb42a13589b36,30,39),(0x3548d32142338076be724a,30,47),(0x7e4c9a9ba6520338cbfd6,30,52),(0x1d5a170b1ce94ec3bc5a0,31,47),(0x8f81ecf9f724b11577eae,31,52),(0xa38078cf8f194d7547fcc,32,33),(0xb73da9711be6ce9ce65e,32,38),(0x4499dec8e93b5133aa882,32,54),(0x1ac008a2fb648f70fbb266,32,57),(0x268d5d556e4b8c55eb85a,33,52),(0x11d82edca411d754d1e3aa,33,58),(0x2190ed18ef5dcfaf12a82,35,39),(0x2d02d02ad3824d465c10c,38,47),(0xfbcb8b9edf0f43a3f10f,38,48),(0x20b26e431d3d670c8271,38,52),(0xa7327115862fdf14f7f,39,39),(0x7d7762f5c55683badf9b,39,47),(0x16611a6f1d3da9ab19b99,39,49),(0x3be371dbc672c2e4d6d1f,39,50),(0x13e004978b512fb8df03,39,52),(0x1ce5357ddd159ca65eb1,39,54),(0x1c440746989c538823a96,39,59),(0xcdbd906caf1e7dd07829,40,52),(0x35e3a567649b2244863c6,41,47),(0x1b1eae3a9ddc5927196e6,41,52),(0x2ed9b41b77ad0df035f75,42,48),(0x6eb35b5938267e565a14,42,51),(0x35cdea1898b2bc9b805918,59,59)]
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
theorem conclusion : AffineWireTree.Solves t9028 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9028

namespace W113Vega13.C00.N9029
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9029
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9029.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x262896e51678573e0fb899a,0x12011000011,[.raw 2 0x3df5ff5 21 0x1310205390533052f021d04180211020e0a0b0f11]⟩,⟨2,0x16017ef41c6ba7b76f9c622,0x110201000011,[.raw 2 0x35fdff5 22 0x13202012a01290128012701261421141a461801af11]⟩,⟨2,0x4cab9ea369ca1b4e19762a,0x110101000012,[.raw 2 0x35ddff7 24 0x13202732f732e012a02280a210a201e1a38180a0e01a513]⟩,⟨2,0x56c2fb174eca349a394a7c,0x1101010210011,[.raw 2 0x1777df5 29 0x13802220423391436373414313230322f02271e200e18021608116e17]⟩,⟨2,0x36d22686d20c8347a2e28e,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020132020204]⟩,⟨2,0x64592c8d01345ec200510e,0x121001010011,[.raw 2 0x377ddf5 23 0x135020a39053605340530052f0a2b04180210040f1413]⟩,⟨2,0x2faf36b0986c4ee8864f8c,0x110110201100,[.raw 2 0x35d7f5f 25 0x13902070405350a340533052f0a23041902180211020e0f13]⟩,⟨2,0x121cf91f1ebce75ee3cd036,0x1101012010011,[.raw 2 0x1777df5 27 0x1380223391436373414313230322f02271e200e18021608116e17]⟩,⟨2,0xd7b535403de6fed951b6f2,0x1201011010011,[.raw 2 0x1f75df5 6 0x13802013902]⟩,⟨2,0x4289ebeaff82f57c0a695e,0x1101011010012,[.raw 2 0x1775df7 25 0x1380278393c343c303c2f012a01280a210a1a181846007815]⟩,⟨2,0x8b741c6c49725f6110752,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020139020404]⟩,⟨2,0xec21ed94eaa00e738f71b6,0x1001010111102,[.raw 2 0x1f7755f 24 0x732f732e012a02280a210a201e1a38180a0e01a513013202]⟩,⟨2,0x4206dddcee76b1f6cc95d2,0x1121010111100,[.raw 2 0x177755f 27 0x193905350533052f0a2e052c01260a23061a06180a0d1e17013402]⟩,⟨2,0x512f671b4e5ad6aab4d8a4,0x1020110101100,[.raw 2 0x1fd775f 23 0xa39053605340530052f0a2b04180210040f1413013502]⟩,⟨2,0x56384d6f66cfa15ea42596,0x1101010111002,[.raw 2 0x177757f 10 0x12d020b040134020204]⟩,⟨2,0xc04aadb71fd967c08fa9bc,0x10101000112,[.raw 2 0x3dddfd7 10 0x134020204012d020b04]⟩,⟨2,0x8babf35b2f9ffaee26da60,0x120100111100,[.raw 2 0x37df55f 8 0x139020404012b02]⟩,⟨2,0x6a8c9bcf307d6180a8cf4,0x20101000011,[.raw 2 0x3fddff5 27 0x13402193905350533052f0a2e052c01260a23061a06180a0d1e17]⟩,⟨2,0x11a937a0119b39d056c7002,0x110100201100,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩,⟨2,0x183ab8e716eaa0f0f869c2,0x10102101100,[.raw 2 0x3ddf75f 27 0x23391436373414313230322f02271e200e18021608116e17013802]⟩,⟨2,0x3e46d4ed8c5778596ec39e,0x110200101100,[.raw 2 0x35ff75f 27 0x1390223382d340421061f04191a18021702140613020e080d3c17]⟩,⟨2,0xbc5936f7c25cfb4beb99c,0x10011000112,[.raw 2 0x3df5fd7 27 0x1300205330f32192f052d021d041b061804120210020f1e0b1e17]⟩,⟨2,0x991a83beefd8adc3b0fcc2,0x110011000112,[.raw 2 0x35f5fd7 29 0x12e0232341e3201822f012a0a1f141d0a1a2a1814120a100a0f019b17]⟩,⟨2,0x3a8a317dcc610e52ceb45c,0x1000100111102,[.raw 2 0x1fdf55f 12 0x12f02240202060131020b04]⟩,⟨2,0x398b736d552a4834278868,0x1100100111120,[.raw 2 0x17df55f 6 0x13302013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9029.length) := [(0x107697b6b2c443b529e8ca6,1,39),(0xc3845ff0c0f84b98cf04dc,13,14),(0x29c8ebb0c8758226fb33484,13,44),(0x1502bf09f2f3699edd47070,14,33),(0x19011a68e7c7f47fc00bf3c,14,51),(0x10ae4357877cd6673b25748,15,44),(0x141305fb5f1af203318af84,16,16),(0x7294eaed17929dbb7a5688,16,26),(0xa5c15d75d6a418dd7f69d4,16,31),(0x11a96fdffb7f984db6cf4b4,17,25),(0x1110b5c45c7f8e4e6ed9018,17,29),(0x108cadd1304d081cac5a540,17,32),(0x334a65c88c260814aed5f6,17,39),(0x54554e547a3b3dae41057ba,18,51),(0x156245d8f3d332e6ecfe41c,20,48),(0xb98f3da2ae9a85a009a540,20,54),(0x2a4440303fc88c38f1a1a5c,21,52),(0x4223ab7d428d75f5846dd0a,22,48),(0x242a172308ddcbcab4a396c,23,47),(0x25ddf68a22bd40e9a04610c,23,52),(0xa318abbf5db19b44c11694,24,24),(0x96bfb983e9615dd802767c,24,25),(0x4ca8cb1ba3b3c5c28374f6,24,38),(0x2bb4d91d82c6d944954968,24,39),(0x78db0b55c29f241531ebe,24,41),(0x4ada49f1b74769b319d8de,24,42),(0xa7db0935b306360b2d2820,25,26),(0xce6465f00d96bd08c5a8e4,25,29),(0x26bb26585b20d37734037e,25,39),(0x69826543699a22e49b2b92c,25,47),(0x338f414e04b183feb9dd74,26,26),(0x230803f7df14e97ef2d5b4,26,30),(0x78f4451e6580ccc5ddf2e,26,39),(0x6443836a09b661b579134c6,26,47),(0x8f083ab0a5be5d038dd780,26,51),(0x127386f15a86abd085d4f0e,26,54),(0x29c83bd52b9faababc9444,27,29),(0x50ab1ba466012c3b78b77c,29,32),(0x1b9b99d5fe243ee26e3d5bc,29,50),(0x3b30f8d18e7d7321367f410,29,52),(0x30e5fb933f04963cbc3a98,29,54),(0x31235901038ba609b0e19e,29,55),(0x54554e547a3b3dae41057ba,30,47),(0x4326677b2e278e48e83aa64,30,57),(0x1b75c88e0e112df8f15e6b8,32,32),(0x8ea8644e28b76b31262d64,32,33),(0x9ce0dcf479f83ed4537b84,33,33),(0xdfe0008c6dd9c1ad00be8,33,39),(0x3fa708a8265edd0daa19b2a,33,47),(0x23cdae59092b6eb59ede022,33,48),(0x2d27199a25f4f2c22d5c76,33,52),(0xf822e4190fa5b5d3c7755c,38,47),(0x77d20ff10e0a860ea7f7ae,38,52),(0x1d83819349af6090af0132,38,57),(0xa6ab011f1cecee88020916,39,48),(0x61e8a573f1d1e6ec20a85a,39,49),(0x6312d3e7d4e184c77207c,39,52),(0x1855a91e949f2b4035783c,39,56),(0x5bd5ab221acb64aec39cb1,40,44),(0x30c7170fc4554ebed018ae,40,53),(0x384733e929f8e4ffbae606,41,48),(0x2c90ae17ebfaa9c08c3fa1,41,52),(0x2d459f5ff9052c53425d66,41,55),(0x5d5a9757453e3d9191132b,42,48),(0x14ec5f7a974b2bc1f020df,42,53),(0x3980cc60d2cd3e19383f77,42,56),(0x974f2b675731cb72715afd,44,44)]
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
theorem conclusion : AffineWireTree.Solves t9029 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9029

namespace W113Vega13.C00.N9030
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9030
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9030.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x8b170242d0f536fa66,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013202]⟩,⟨2,0xf09a588dd22b83bbc8,0x11021000011,[.raw 2 0x3d7dff5 10 0x131020135020b020406]⟩,⟨2,0x23477a83c6efe1a6c80,0x111021000011,[.raw 2 0x357dff5 10 0x131020b040135020404]⟩,⟨2,0x261fff5b0cf9e1e0b6,0x11011000021,[.raw 2 0x3d75ffd 6 0x13102013302]⟩,⟨2,0x1c5ff4be0d9b01c4e3a,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1350204040131020b04]⟩,⟨2,0x1695b1d3805d93071ee,0x1001010111102,[.raw 2 0x1f7755f 24 0x732f732e012a02280a210a201e1a38180a0e01a513013202]⟩,⟨2,0x19baf4206257757d4d0,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013502]⟩,⟨2,0xa3f73e77e4dcf30260,0x111011000012,[.raw 2 0x3575ff7 12 0x131020b04012f0224020206]⟩,⟨2,0xe53698abc423cad6a2,0x110201000011,[.raw 2 0x35fdff5 22 0x13202012a01290128012701261421141a461801af11]⟩,⟨2,0x1d81c3025a0ade04928,0x1001010101102,[.raw 2 0x1f7775f 14 0x135012f012e0209080132020404]⟩,⟨2,0x1490e4a54b9b1436258,0x110101000112,[.raw 2 0x35ddfd7 8 0x132020204012d02]⟩,⟨2,0x647b97804e597e684e,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020132020204]⟩,⟨2,0x36e090f5686fc387d2,0x1101010101102,[.raw 2 0x177775f 16 0x135012f012e020b02090a0134020404]⟩,⟨2,0x1177c3be12ab91d3610,0x1000210101100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,0x116b0828e5807dc8a9c,0x1000120101100,[.raw 2 0x1fdf75f 10 0x135020131020b020406]⟩,⟨2,0x15084cc696e4ae9a602,0x10011000112,[.raw 2 0x3df5fd7 25 0x130020f350533192f052d081d041b04120210020f1e0b1e15]⟩,⟨2,0x71f847ac955509bba4,0x110011000112,[.raw 2 0x35f5fd7 29 0x12e0205353234019b2f012a141f161d28180a130a120a100a0f019b17]⟩,⟨2,0x328edb617ad86dd5d6,0x1100100111102,[.raw 2 0x17df55f 19 0xf3505330f2f0f2e061d0211020f0a0f013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9030.length) := [(0x4ce3a5e7438f0e3226,3,39),(0x1067a8d88311150f6ec,3,40),(0x1316b9df811801aa014,13,13),(0xd7ec9c98f90596d130,13,14),(0x2462eb45026a29770f0,13,16),(0x32f9b5f3401416e5da4,13,32),(0x6b8e486a86ec51464,13,39),(0x578855513e016b29e88,13,44),(0xbc6541e7444f1e4ffe,13,46),(0x92d3abf63e12cddb890,13,47),(0x3157647684a0f287cc,14,25),(0xf9035eb26b900a6f60,14,32),(0x7e0c1f4c985c4b689da,14,46),(0x3e0cfcd1be5a6c1aa2e,14,51),(0x88363ae5e93b1621a0,15,15),(0x12562f9168f10e602c4,15,32),(0x1adb4af16a0ade422fe,15,51),(0xab1a7a02bda055b8434,15,53),(0x125551ae0a732b6bc54,16,32),(0x1293671d4f762c07108,16,33),(0x9ff3428879205865fe,16,46),(0x584d7bed0eab599eda,16,51),(0x1a1e7c54f0b5608a168,17,25),(0x6a51bdb02f6e4adbce,17,39),(0x160ccc84aa59c898c94,19,29),(0x651db6c2f5b0dbabac,19,32),(0xb5fb4cdd0bcfbe2830,20,35),(0x26ada5cca8475bb85c4,20,53),(0x15879fc82a46c9d9500,21,48),(0x2b40d54bb14bcbeadc6,22,48),(0x40c87513db9295c42c6,22,51),(0x99164d1e2c09e737400,22,53),(0x3d3c1ed8de6a5c7c800,24,24),(0x145af10884aaebded44,24,29),(0x36e6ed9ed51be740cdc,25,29),(0x84f449484fc69a43c,25,33),(0x1ce81c1716f5675164,25,39),(0x5694b0084636acce794,25,44),(0x6f7c7bb760ce08c2c1c,25,47),(0x1b5123b3b4ca0dbf7f00,26,35),(0x2e926f63c0b97a87e4,26,39),(0x1a8f21138aa568eef18,26,47),(0x904f697e15ffb0d080,27,29),(0x4b6a0604c0be3d8832,27,50),(0x41443501ad1fb030f0,29,30),(0x6bb209c99497564adf8,29,50),(0x1f51e70a4f67f416cfc,29,53),(0xe53b64fdb0c1071648,30,33),(0x2a550cbe6a59403928,30,44),(0x4468e491092668a4fbe,31,44),(0x17620b538a797130d94,32,33),(0xfd4eb8e9a07fe09674,33,35),(0xb08f4595aa011688482,33,47),(0x1bb4275faf492162294,33,48),(0x38d70a7b1063ca303a8,33,51),(0x20b58749489f4aabfda,33,52),(0x6200b2c0293471894,33,53),(0x821578924010a4bbaa,35,38),(0x19222566225664dd624,35,39),(0x1f91cfbd4535576448c,35,40),(0x57a20cabfc58a565ee,35,42),(0x914c69891acd0f572c,38,47),(0x3806f6b86c659497de,38,50),(0xf51afd71f7b2b431c8,38,52),(0x589604ea006d949b89,38,53),(0x3d92415728525e7766,39,46),(0x2a54c10f005d1af335,39,47),(0x3c8aea17d9204b6afe,39,48),(0x430cbeec9795515688,39,49),(0x48a69c1035e15ce467,40,47),(0x27266765b6fbcae77b,40,51),(0x679656625045a3ecc,41,50),(0x5a4a3ebe8dc4f11a2a,42,49)]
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
theorem conclusion : AffineWireTree.Solves t9030 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9030

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve9030 : AffineWireTree.Solves t9030 goal := N9030.conclusion
theorem solve9029 : AffineWireTree.Solves t9029 goal := N9029.conclusion
theorem solve9028 : AffineWireTree.Solves t9028 goal := N9028.conclusion
theorem solve9027 : AffineWireTree.Solves t9027 goal := N9027.conclusion
theorem solve9026 : AffineWireTree.Solves t9026 goal := N9026.conclusion
theorem solve9025 : AffineWireTree.Solves t9025 goal := AffineWireTree.combine t9025 l9025 goal solve9026 solve9027
theorem solve9024 : AffineWireTree.Solves t9024 goal := AffineWireTree.combine t9024 l9024 goal solve9025 solve9028
theorem solve9023 : AffineWireTree.Solves t9023 goal := N9023.conclusion
theorem solve9022 : AffineWireTree.Solves t9022 goal := N9022.conclusion
theorem solve9021 : AffineWireTree.Solves t9021 goal := AffineWireTree.combine t9021 l9021 goal solve9022 solve9023
theorem solve9020 : AffineWireTree.Solves t9020 goal := AffineWireTree.combine t9020 l9020 goal solve9021 solve9024
theorem solve9019 : AffineWireTree.Solves t9019 goal := AffineWireTree.combine t9019 l9019 goal solve9020 solve9029
theorem solve9018 : AffineWireTree.Solves t9018 goal := N9018.conclusion
theorem solve9017 : AffineWireTree.Solves t9017 goal := AffineWireTree.combine t9017 l9017 goal solve9018 solve9019
theorem solve9016 : AffineWireTree.Solves t9016 goal := N9016.conclusion
theorem solve9015 : AffineWireTree.Solves t9015 goal := AffineWireTree.combine t9015 l9015 goal solve9016 solve9017
theorem solve9014 : AffineWireTree.Solves t9014 goal := N9014.conclusion
theorem solve9013 : AffineWireTree.Solves t9013 goal := AffineWireTree.combine t9013 l9013 goal solve9014 solve9015
theorem solve9012 : AffineWireTree.Solves t9012 goal := AffineWireTree.combine t9012 l9012 goal solve9013 solve9030
theorem solve9011 : AffineWireTree.Solves t9011 goal := N9011.conclusion
theorem solve9010 : AffineWireTree.Solves t9010 goal := AffineWireTree.combine t9010 l9010 goal solve9011 solve9012
theorem solve9009 : AffineWireTree.Solves t9009 goal := N9009.conclusion
theorem solve9008 : AffineWireTree.Solves t9008 goal := N9008.conclusion
theorem solve9007 : AffineWireTree.Solves t9007 goal := N9007.conclusion
theorem solve9006 : AffineWireTree.Solves t9006 goal := AffineWireTree.combine t9006 l9006 goal solve9007 solve9008
theorem solve9005 : AffineWireTree.Solves t9005 goal := AffineWireTree.combine t9005 l9005 goal solve9006 solve9009
theorem solve9004 : AffineWireTree.Solves t9004 goal := N9004.conclusion
theorem solve9003 : AffineWireTree.Solves t9003 goal := N9003.conclusion
theorem solve9002 : AffineWireTree.Solves t9002 goal := N9002.conclusion
theorem solve9001 : AffineWireTree.Solves t9001 goal := AffineWireTree.combine t9001 l9001 goal solve9002 solve9003
theorem solve9000 : AffineWireTree.Solves t9000 goal := AffineWireTree.combine t9000 l9000 goal solve9001 solve9004
theorem solve8999 : AffineWireTree.Solves t8999 goal := AffineWireTree.combine t8999 l8999 goal solve9000 solve9005
theorem solve8998 : AffineWireTree.Solves t8998 goal := AffineWireTree.combine t8998 l8998 goal solve8999 solve9010
theorem solve8997 : AffineWireTree.Solves t8997 goal := N8997.conclusion
theorem solve8996 : AffineWireTree.Solves t8996 goal := N8996.conclusion
theorem solve8995 : AffineWireTree.Solves t8995 goal := AffineWireTree.combine t8995 l8995 goal solve8996 solve8997
theorem solve8994 : AffineWireTree.Solves t8994 goal := N8994.conclusion
theorem solve8993 : AffineWireTree.Solves t8993 goal := AffineWireTree.combine t8993 l8993 goal solve8994 solve8995
theorem solve8992 : AffineWireTree.Solves t8992 goal := N8992.conclusion
theorem solve8991 : AffineWireTree.Solves t8991 goal := N8991.conclusion
theorem solve8990 : AffineWireTree.Solves t8990 goal := N8990.conclusion
theorem solve8989 : AffineWireTree.Solves t8989 goal := AffineWireTree.combine t8989 l8989 goal solve8990 solve8991
theorem solve8988 : AffineWireTree.Solves t8988 goal := AffineWireTree.combine t8988 l8988 goal solve8989 solve8992
theorem solve8987 : AffineWireTree.Solves t8987 goal := N8987.conclusion
theorem solve8986 : AffineWireTree.Solves t8986 goal := AffineWireTree.combine t8986 l8986 goal solve8987 solve8988
theorem solve8985 : AffineWireTree.Solves t8985 goal := N8985.conclusion
theorem solve8984 : AffineWireTree.Solves t8984 goal := AffineWireTree.combine t8984 l8984 goal solve8985 solve8986
theorem solve8983 : AffineWireTree.Solves t8983 goal := AffineWireTree.combine t8983 l8983 goal solve8984 solve8993
theorem solve8982 : AffineWireTree.Solves t8982 goal := N8982.conclusion
theorem solve8981 : AffineWireTree.Solves t8981 goal := N8981.conclusion
theorem solve8980 : AffineWireTree.Solves t8980 goal := AffineWireTree.combine t8980 l8980 goal solve8981 solve8982
theorem solve8979 : AffineWireTree.Solves t8979 goal := AffineWireTree.combine t8979 l8979 goal solve8980 solve8983
theorem solve8978 : AffineWireTree.Solves t8978 goal := AffineWireTree.combine t8978 l8978 goal solve8979 solve8998
theorem solve8977 : AffineWireTree.Solves t8977 goal := N8977.conclusion
theorem solve8976 : AffineWireTree.Solves t8976 goal := N8976.conclusion
theorem solve8975 : AffineWireTree.Solves t8975 goal := N8975.conclusion
theorem solve8974 : AffineWireTree.Solves t8974 goal := AffineWireTree.combine t8974 l8974 goal solve8975 solve8976
theorem solve8973 : AffineWireTree.Solves t8973 goal := N8973.conclusion
theorem solve8972 : AffineWireTree.Solves t8972 goal := AffineWireTree.combine t8972 l8972 goal solve8973 solve8974
theorem solve8971 : AffineWireTree.Solves t8971 goal := AffineWireTree.combine t8971 l8971 goal solve8972 solve8977
theorem solve8970 : AffineWireTree.Solves t8970 goal := N8970.conclusion
theorem solve8969 : AffineWireTree.Solves t8969 goal := N8969.conclusion
theorem solve8968 : AffineWireTree.Solves t8968 goal := AffineWireTree.combine t8968 l8968 goal solve8969 solve8970
theorem solve8967 : AffineWireTree.Solves t8967 goal := N8967.conclusion
theorem solve8966 : AffineWireTree.Solves t8966 goal := AffineWireTree.combine t8966 l8966 goal solve8967 solve8968
theorem solve8965 : AffineWireTree.Solves t8965 goal := N8965.conclusion
theorem solve8964 : AffineWireTree.Solves t8964 goal := AffineWireTree.combine t8964 l8964 goal solve8965 solve8966
theorem solve8963 : AffineWireTree.Solves t8963 goal := AffineWireTree.combine t8963 l8963 goal solve8964 solve8971
theorem solve8962 : AffineWireTree.Solves t8962 goal := N8962.conclusion
theorem solve8961 : AffineWireTree.Solves t8961 goal := N8961.conclusion
theorem solve8960 : AffineWireTree.Solves t8960 goal := AffineWireTree.combine t8960 l8960 goal solve8961 solve8962
theorem solve8959 : AffineWireTree.Solves t8959 goal := N8959.conclusion
theorem solve8958 : AffineWireTree.Solves t8958 goal := N8958.conclusion
theorem solve8957 : AffineWireTree.Solves t8957 goal := AffineWireTree.combine t8957 l8957 goal solve8958 solve8959
theorem solve8956 : AffineWireTree.Solves t8956 goal := AffineWireTree.combine t8956 l8956 goal solve8957 solve8960
theorem solve8955 : AffineWireTree.Solves t8955 goal := AffineWireTree.combine t8955 l8955 goal solve8956 solve8963
theorem solve8954 : AffineWireTree.Solves t8954 goal := AffineWireTree.combine t8954 l8954 goal solve8955 solve8978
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
    have v8832 : Valid t8832 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e8832 : evalLinear l8832 x = signedMass w 5771 := eval_mask w 5771 l8832 (by decide +kernel)
    have v8833 : Valid t8833 x := by
      refine push_valid 38 t8832 ⟨l8832, false⟩ x v8832 ?_
      change 0 ≤ evalLinear l8832 x
      rw [e8832]
      exact hpos 5771 (by decide)
    have e8833 : evalLinear l8833 x = signedMass w 4793 := eval_mask w 4793 l8833 (by decide +kernel)
    have v8834 : Valid t8834 x := by
      refine push_valid 38 t8833 ⟨l8833, false⟩ x v8833 ?_
      change 0 ≤ evalLinear l8833 x
      rw [e8833]
      exact hpos 4793 (by decide)
    have e8834 : evalLinear l8834 x = signedMass w 3271 := eval_mask w 3271 l8834 (by decide +kernel)
    have v8835 : Valid t8835 x := by
      refine push_valid 38 t8834 ⟨l8834, false⟩ x v8834 ?_
      change 0 ≤ evalLinear l8834 x
      rw [e8834]
      exact hpos 3271 (by decide)
    have e8835 : evalLinear l8835 x = signedMass w 4665 := eval_mask w 4665 l8835 (by decide +kernel)
    have v8836 : Valid t8836 x := by
      refine push_valid 38 t8835 ⟨l8835, false⟩ x v8835 ?_
      change 0 ≤ evalLinear l8835 x
      rw [e8835]
      exact hpos 4665 (by decide)
    have e8836 : evalLinear l8836 x = signedMass w 6968 := eval_mask w 6968 l8836 (by decide +kernel)
    have v8954 : Valid t8954 x := by
      refine push_valid 38 t8836 ⟨negLinear l8836, true⟩ x v8836 ?_
      change 0 < evalLinear (negLinear l8836) x
      rw [evalLinear_neg, e8836]
      exact neg_pos.mpr (hneg 6968 (by decide))
    exact solve8954 x (fun j => hw.nonneg _) (weights_mass w hw) v8954
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := W113Vega13.PhysicalCase.solution
