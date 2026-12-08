import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
def t0 := roots 8 true
def l0 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t565 := AffineClosure.negative t1 l1
def l565 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t643 := AffineClosure.negative t565 l565
def l643 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t911 := AffineClosure.negative t643 l643
def l911 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t912 := AffineClosure.positive t911 l911
def l912 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t913 := AffineClosure.positive t912 l912
def l913 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t914 := AffineClosure.positive t913 l913
def l914 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t1008 := AffineClosure.negative t914 l914
def l1008 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1009 := AffineClosure.positive t1008 l1008
def l1009 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t1010 := AffineClosure.positive t1009 l1009
def l1010 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1011 := AffineClosure.positive t1010 l1010
def t1012 := AffineClosure.negative t1010 l1010
def l1012 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1013 := AffineClosure.positive t1012 l1012
def l1013 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t1014 := AffineClosure.positive t1013 l1013
def t1015 := AffineClosure.negative t1013 l1013
def l1015 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t1016 := AffineClosure.positive t1015 l1015
def t1017 := AffineClosure.negative t1015 l1015
def t1018 := AffineClosure.negative t1012 l1012
def t1019 := AffineClosure.negative t1009 l1009
def l1019 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,1,1,1,-1]
def t1020 := AffineClosure.positive t1019 l1019
def t1021 := AffineClosure.negative t1019 l1019
def l1021 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t1022 := AffineClosure.positive t1021 l1021
def t1023 := AffineClosure.negative t1021 l1021
def t1024 := AffineClosure.negative t1008 l1008
def l1024 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1025 := AffineClosure.positive t1024 l1024
def l1025 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t1026 := AffineClosure.positive t1025 l1025
def l1026 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1027 := AffineClosure.positive t1026 l1026
def l1027 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1028 := AffineClosure.positive t1027 l1027
def l1028 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,-1,-1,-1,1]
def t1029 := AffineClosure.positive t1028 l1028
def l1029 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1030 := AffineClosure.positive t1029 l1029
def t1031 := AffineClosure.negative t1029 l1029
def t1032 := AffineClosure.negative t1028 l1028
def t1033 := AffineClosure.negative t1027 l1027
def t1034 := AffineClosure.negative t1026 l1026
def t1035 := AffineClosure.negative t1025 l1025
def l1035 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1036 := AffineClosure.positive t1035 l1035
def l1036 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1037 := AffineClosure.positive t1036 l1036
def l1037 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1038 := AffineClosure.positive t1037 l1037
def l1038 : Linear 13 := ![1,-1,-1,-1,1,-1,-1,-1,1,-1,-1,1,1]
def t1039 := AffineClosure.positive t1038 l1038
def l1039 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t1040 := AffineClosure.positive t1039 l1039
def l1040 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1041 := AffineClosure.positive t1040 l1040
def t1042 := AffineClosure.negative t1040 l1040
def t1043 := AffineClosure.negative t1039 l1039
def l1043 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t1044 := AffineClosure.positive t1043 l1043
def t1045 := AffineClosure.negative t1043 l1043
def t1046 := AffineClosure.negative t1038 l1038
def t1047 := AffineClosure.negative t1037 l1037
def l1047 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1048 := AffineClosure.positive t1047 l1047
def t1049 := AffineClosure.negative t1047 l1047
def l1049 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1050 := AffineClosure.positive t1049 l1049
def t1051 := AffineClosure.negative t1049 l1049
def t1052 := AffineClosure.negative t1036 l1036
def t1053 := AffineClosure.negative t1035 l1035
def t1054 := AffineClosure.negative t1024 l1024
def l1054 : Linear 13 := ![-1,1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t1055 := AffineClosure.positive t1054 l1054
def l1055 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,1,1,1,-1]
def t1056 := AffineClosure.positive t1055 l1055
def t1057 := AffineClosure.negative t1055 l1055
def t1058 := AffineClosure.negative t1054 l1054
end W113Vega13.C08

namespace W113Vega13.C08.N1011
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1011
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1011.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xae5c86882902a2dc28e,0x1101001010021,[.raw 2 0x177ddfd 6 0x13602012702]⟩,⟨2,0x4f83e14022ca6e80e44,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x136020132012f012706]⟩,⟨2,0x8e439752c17d09cc66a,0x2101001010011,[.raw 2 0x377ddf5 14 0x136020132012f012d012c01270a]⟩,⟨2,0x5a0f0c28351e20ad078,0x1101001020011,[.raw 2 0x177dff5 11 0x13602012b192701261907]⟩,⟨2,0x2169cec44306838473e,0x1101001210001,[.raw 2 0x177ddfd 23 0x1e36193505331e32052e012a3c230a200c125a13012702]⟩,⟨2,0xde0962b8a3b25093d42,0x1001010111200,[.raw 2 0x1f7757f 25 0x1340132012706053605340a33052d052c061f021d02190a11]⟩,⟨2,0x4446e0604adb348a5fe,0x1001010210001,[.raw 2 0x1f77dfd 29 0x13501320127060a3605340a2f052e052d052c0527021f061e021d0f15]⟩,⟨2,0x29f824b83d1c8feef38,0x1001000121100,[.raw 2 0x1f7f75f 27 0x134026432062b0129642701fa240a1f3c1e321d0a183c0d029315]⟩,⟨2,0x11c0af0b8f3963ab6f54,0x1001000210001,[.raw 2 0x1f7fdfd 27 0x13502012a0129022802261e21018e1e1e1a0a140a130a0e02ca15]⟩,⟨2,0x15d753ecc7c14cc52bc,0x1001000111002,[.raw 2 0x1f7f57f 25 0x1350203041931192c012b012a32240a200a1f0a1e141b6413]⟩,⟨2,0x5cd69975971b2e3ccc6,0x110111001112,[.raw 2 0x35d5f57 29 0x12a0129022802261e2101841f0a1e1e1a0a140a130a0e02ca17013502]⟩,⟨2,0x1ca05f9975e5e124976,0x1101000210001,[.raw 2 0x177fdfd 12 0x1350131012f060127020604]⟩,⟨2,0x449da73e5aa7ddc16f4,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,0x5e040de4a2ee833f804,0x110101000211,[.raw 2 0x35ddff5 25 0x53605340a33052d052c061f021d02190a1101340132012706]⟩,⟨2,0x744db53a99c88000160,0x110100200100,[.raw 2 0x35dffdf 29 0x13302322d01280a210a1f141e1e1a3e190a160a12140d01d20301cd17]⟩,⟨2,0x2519272ad5d463b64a2,0x2001101111000,[.raw 2 0x3f5d57f 10 0x12d020131012f012c06]⟩,⟨2,0x24a0230ffb2265bc096,0x110111020011,[.raw 2 0x35d5ff5 27 0x6432062b0129642701fa240a1f3c1e321d0a183c0d029315013402]⟩,⟨2,0x252525e5ab4106eee6,0x2010010000111,[.raw 2 0x3df7fd5 10 0x12c020131012f012d06]⟩,⟨2,0x39bbda79f1fc0366b3a,0x2010010001111,[.raw 2 0x3df7f55 12 0x12c02030401330131012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1011.length) := [(0x90b255cb3045bb88992,3,38),(0x3a0f2353810e77ef36e,3,40),(0x53da6e9354f8bfe59c4,3,41),(0x12388d0e02a57ab7450a,3,43),(0x3377662a020d05c70c3c,9,25),(0x46a8b7eef1822728ad8,13,14),(0x1015070726cf3887184,14,16),(0x4e20c5f32446368e8,14,44),(0x7a552172a2c05916fd8,15,44),(0x18d20fada9bccdda987e,15,47),(0x2b81b0556d11b59f38,16,16),(0x8e742fcb4ad065f5874,16,47),(0x21323bd61867125004dc,16,54),(0x13a932ef1b65308eac1c,18,44),(0xf5c0a82baa579ee1494,18,45),(0x9a7e11a7f6aa01e1a68,20,24),(0x539106339c7bf2608c3a,20,44),(0x14353d55d14f61f1dd9a,20,45),(0x40bb74fa03f6e7c38b4,21,24),(0x129558d185f3aff11724,21,29),(0xb1c436ad75e0ac68a8,22,24),(0x12b4e8863d2136e59618,22,44),(0x4555d4dae38ed018898,23,29),(0x3d933f3deb5e8749736,23,45),(0x11eca1696dfbcc9e24e,24,38),(0x11d8b4e3977bba133b4,24,40),(0x93be777d7e22ecaa00,24,43),(0x34ddd01f7be78d7a56a,24,44),(0x1033a93b44c720dd98d0,24,45),(0x78dfcc36ed02e9fefa8,25,25),(0x35e0f20b0eef0dffec8,25,27),(0xc81e0d21b35480b7f6e,25,50),(0x1867ba568aa130a798fa,25,53),(0xc71d7679f487aaabac6,26,45),(0x2ce3ce1d25d2d0fd3ac6,26,52),(0xa9a7400011bb41e2758,27,44),(0x1ff97255140268a42f4,27,45),(0xf2cca584b4c11f29d54,28,45),(0x10358accd59341c43c8,29,29),(0x619f0973131e18d928,29,32),(0x231a2e6a6d632203a1e,29,38),(0xe9396445de7cc56f26,29,40),(0xba960e36b4fab25858,29,41),(0x22660525a84b076dfc,29,42),(0x1ea29ed87d2c9947b34,29,43),(0x1722b17a2e762aaef252,29,45),(0x92c5264a661df92e374,30,30),(0x206fd85600a335152ec,31,32),(0xb928356cd1a14f219e,31,38),(0x334a90608c4d651310,31,43),(0x1f1e7cd67ae2b94b706,31,44),(0xc4c6de232506e63bd72,32,51),(0x295ca730174468e8bea0,33,54),(0x11379213e80efb674d,38,38),(0x5487f87bbd095b5f04c,38,52),(0x454594784b0d2af6521,39,40),(0x3a007e8a82dd2b613f4,40,44),(0xd5462b4ce7a002b21b,40,49),(0x37abe0e108b1efaa475,41,47),(0x4549f8f0bdf98974572,41,50),(0x398ec7db6bb8ca516cb,41,52),(0x1314339f769421ebb42,41,53),(0x7c71e8f41456ad9414,41,54),(0x524f95bb2729d5964b,42,44),(0x29aea291988f7236eb,42,45),(0xaff84164a079b0e17b2,43,44),(0x4bf1b0e9d364a819740,43,45),(0xc9ea609d0adf32dacc2,43,47),(0xcbb22e6e902c5f981ed,43,50),(0xf3d370ae78b3cff4c8,43,52),(0x236215714753f03158c,43,53),(0x3617dfa9d368495ef4a,43,54)]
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
theorem conclusion : AffineWireTree.Solves t1011 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1011

namespace W113Vega13.C08.N1014
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1014
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1014.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x190ad9d2fd05a5eb5df66,0x1101021010011,[.raw 2 0x177ddf5 6 0x13102013602]⟩,⟨2,0x89a6db07cf3dc4b528e2,0x1121001010011,[.raw 2 0x177ddf5 29 0x23380535053414330f2d142c06200a1d021604150210100d3c19013602]⟩,⟨2,0x33ddfc1055f08bcba378,0x1101001011012,[.raw 2 0x177dd77 11 0x138021936012b012a1907]⟩,⟨2,0xf4d24028df7219d162b2,0x1201011010001,[.raw 2 0x1f75dfd 10 0x1320201380133012706]⟩,⟨2,0xa16533889d335957467a,0x20110101100,[.raw 2 0x3fd775f 29 0x1360223380535053414330f2d142c06200a1d021604150210100d3c19]⟩,⟨2,0x346cdad191173a14e6c0,0x1001010210001,[.raw 2 0x1f77dfd 29 0x13601350131060a3805340a33052e052d052c0527021f061e021d0f15]⟩,⟨2,0x3808841d992e11a3c0e,0x1001011210001,[.raw 2 0x1f75dfd 30 0x37365032372e022b012a022632232a1914170a1501eb1501380133012706]⟩,⟨2,0x1b9de98ec644030a72c6a,0x1001000210001,[.raw 2 0x1f7fdfd 25 0x135021938032a022902280326282101b41e281a0a1403a913]⟩,⟨2,0x85c10249f58a7d3d43f8,0x1001000110002,[.raw 2 0x1f7f5ff 27 0x135021938032a022902280326282101aa1f0a1e281a0a1403a915]⟩,⟨2,0x71877622d08442ab4aae,0x1001000121100,[.raw 2 0x1f7f75f 27 0x1340264366431062b012901fa240a1f3c1e321d0a183c0d029315]⟩,⟨2,0x1633f49d5d49b945009a2,0x1001000111200,[.raw 2 0x1f7f57f 19 0x134021937012b012a141f0a1e0a1b0a0d4b0f]⟩,⟨2,0xa3ef532f4632d1216dca,0x110111001112,[.raw 2 0x35d5f57 27 0x1938032a022902280326282101aa1f0a1e281a0a1403a915013502]⟩,⟨2,0x86085b93f71f87470b5a,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,0x6b87442487eeac53e836,0x110100201100,[.raw 2 0x35dff5f 23 0x12f0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x4e4cba9c64e02c44036e,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x25d0588654cc94ecd9a4,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x44dff695f4ad30e2f3f0,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x23869f72a91f5dc2222,0x110111000211,[.raw 2 0x35d5ff5 19 0x1937012b012a141f0a1e0a1b0a0d4b0f013402]⟩,⟨2,0x86620c6f7dc6aa3d5ef2,0x110111020011,[.raw 2 0x35d5ff5 27 0x64366431062b012901fa240a1f3c1e321d0a183c0d029315013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1014.length) := [(0x6651fa0f920703b69672,3,41),(0x1a23096c2988cc986436,3,43),(0x6503f872431631bc75ec,9,25),(0x19cb55e531a4468e3050,13,13),(0x30960f463ee42d6a81c82,13,50),(0x241c7bbac0346cef7e1ae,13,56),(0x48a708eba1b0db8022f0,14,14),(0x44e9e3884f841812b9ee,14,56),(0x196c99d08bafbfe8bb25a,15,44),(0x7b0bcf03d807c402ea92,15,47),(0x237e36b2b4a966c17e804,15,56),(0xfad8e52423d97b2ea08,16,16),(0x1eeebdb57c408b5879628,16,44),(0x2da39ead964472690c39a,16,47),(0xdba4235cf0ce627c5c5a,17,52),(0x2654fcac971bd4dee9c5c,17,55),(0x1447322027a1ba30d9cf4,17,56),(0xc15ea6e92644fc87d184,18,56),(0x791ef263c54419d6d4354,20,44),(0x14dd20d35346e47fb607e,20,45),(0x507f110cadad991892a0,20,55),(0x472b68d5a0632e3366d8,21,24),(0x129ccd270a9036e427534,21,29),(0x1074b22993adf7ad5149a,22,50),(0x1c54123945a612dd13f0,24,32),(0x454db8e4639c67b3818,24,38),(0x3b7eb4a5761608800322,24,40),(0x19b51ea28a760ac948cce,24,44),(0x28ec1e9069e083765b678,24,45),(0x112ff5930f92a222fb2a4,24,46),(0x9f6c55b9e88d793c3ac4,25,25),(0x8c6aa5dae877c924a328,25,27),(0x23c2f809831828cc97e82,25,53),(0x17a86ed89eee8749890a2,26,45),(0xd5a897e78ec777c891de,26,50),(0x4476e8d8fc49fcfdd8316,26,52),(0xcf17dfab500e997b47e6,26,53),(0x3e2706b9b1e179cec7514,27,44),(0x1bd18efd2309e1248bd02,27,45),(0x65228540668c8ba7c4b8,27,55),(0x2235b65dc5b0a7a9d86c0,28,45),(0x7c496e62d121920dbd50,29,29),(0x973ee72b6d1e29552de4,29,32),(0x4306bc35be8978c18918,29,38),(0x102210efbc00feb49624,29,40),(0x70aece62ae38e8a0dc4,29,41),(0x21e6b41554bb40ab5440,29,42),(0x26ee7cc6900f6603bcde,29,43),(0x26439dc0dc1b5ea93c132,29,45),(0x9c0bff49aace73e0b112,29,55),(0xde40e7bba221c9deb3e0,30,30),(0x30cbd6734ba039b2613be,30,51),(0x17ef128562e53150ef55c,32,51),(0x949456a014e77d7dc23a,33,51),(0x6e39e19650a343279c22e,33,56),(0x70405319617110a7905e,38,52),(0xbe117f940daea3271e9,38,55),(0x3fc0a570401bcd5c74d1,38,56),(0x11a6bebd4d88e590751e,39,40),(0x7c75620697a27cb6d350,40,44),(0x53d9d74290c2871e5b0a,40,54),(0x2ee967ce70bdc3d3f186,41,47),(0x20c9ee1dcbdbbb14c86f,41,50),(0x537fee57340ed8cbf76c,41,53),(0x7423cb1c069fb524b686,41,56),(0x4b759017415302607693,42,52),(0x110609613f50ae28a626f,43,44),(0x44138cf30eefd0af7c73,43,45),(0x12e150362158648588e9f,43,47),(0xa37d96861a5822cd35a2,43,50),(0x228b28230b7c7669969f,43,52),(0x2b9388b3a18e1049ff9e,43,53),(0x628dea30b6a8ad78746e,43,56)]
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
theorem conclusion : AffineWireTree.Solves t1014 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1014

namespace W113Vega13.C08.N1016
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1016
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1016.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x59ee88a1f6f2d2bd088864,0x1000210100100,[.raw 2 0x1ff77df 29 0x13902012614210a1f0a1e5c1d0a1c141a14141412140d02e80301ff17]⟩,⟨2,0x21c721ebbaf8225a9729aa,0x1000210101100,[.raw 2 0x1ff775f 28 0x139020304012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x6ed97a09b2b2f18893750,0x10110200110,[.raw 2 0x3dd7fd7 12 0x138020104012e020b020306]⟩,⟨2,0xfeefbf8d60e6b4a7fa20a,0x110100200100,[.raw 2 0x35dffdf 29 0x13302322d01280a210a1f141e1e1a3e190a160a12140d01d20301cd17]⟩,⟨2,0x12f632c2a99e98e45420e,0x1021011010011,[.raw 2 0x1f75df5 21 0x5360534052d052c021f021d0219040d0a11012f02]⟩,⟨2,0x80c5bc421e8318adbbe48,0x1201011011011,[.raw 2 0x1f75d75 8 0x131020304013302]⟩,⟨2,0x2f07f718d18d2c7b4b8eba,0x210100100100,[.raw 2 0x3ddf7df 8 0x133020131020304]⟩,⟨2,0x282c893da385467a9df33c,0x1000110200100,[.raw 2 0x1fd7fdf 32 0x139020f34018c2306210c1e201d081c061a02190616061202100a0d78035f1b]⟩,⟨2,0x3db4ed636d3af48d0f1c80,0x1001000210001,[.raw 2 0x1f7fdfd 24 0x13502012a012801260f21471e0f1a05140513050d01a513]⟩,⟨2,0x45731692ba7065983cf070,0x1001000110002,[.raw 2 0x1f7f5ff 20 0x13502012902260a214c1f0a1a0a160a1301a50f]⟩,⟨2,0x171abc8fece28da8bb584a,0x1001010210001,[.raw 2 0x1f77dfd 14 0x1350132012706012f0206020106]⟩,⟨2,0x26c26a5ece82868fb7a84,0x1001010210011,[.raw 2 0x1f77df5 12 0x1350131012706012f020604]⟩,⟨2,0xa6dbeff0e8e07dea318c2,0x110111000102,[.raw 2 0x35d5fdf 41 0x323901af3801c83301af32322e01962d092b0128032601be1f0a1d0a1b500e03db1b01350203020106]⟩,⟨2,0x8e71613ffb0bdf6f1d65e,0x110111001102,[.raw 2 0x35d5f5f 39 0x193901c836323401c83201e12f192e01c82d0a2b0328022601f01f0a1b5a0e04a61b0135020104]⟩,⟨2,0xccd6a275f72d42f6b8488,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x205c8f6ff65af61a3d9fae,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x18e4940a93fd6615e9921c,0x110200100100,[.raw 2 0x35ff7df 23 0x1330205390531052d052c021f041d021902181e030a13]⟩,⟨2,0x424a11948ddc866da160e,0x111001210001,[.raw 2 0x357ddfd 25 0x5360535053214230220041d021c020e0f1101390203020106]⟩,⟨2,0x7869f6e8d63ff4c1d4132,0x111001010211,[.raw 2 0x357ddf5 21 0x1934012b02200a1e0c1d021a0c0e1e0f0139020304]⟩,⟨2,0x7169f7dc9527ace6f6392,0x111001210011,[.raw 2 0x357ddf5 29 0x12a02b62314200a1e481d0a1c141a0a160a13140d01cd150139020304]⟩,⟨2,0x1081fde378ad95ace44b9e,0x110111200011,[.raw 2 0x35d5ff5 19 0x5390a2f021f021d0419020d0a03050f013402]⟩,⟨2,0x3d7c2adaace6171e100964,0x1001000211100,[.raw 2 0x1f7fd5f 19 0x1340205390a2f021f021d0419020d0a03050f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1016.length) := [(0x17f3efba8e6df87f8d460c,3,38),(0x3386cd86115ee92e0de8f6,3,43),(0x37cd05632bc326067aaf70,13,14),(0x3713db53decee12c0688f0,13,31),(0xccbdcccf2c41539258154,14,14),(0x2d0424d0b41f63a46bfc18,14,16),(0x9740716ee38fa59624d8,14,19),(0xb6c1e943896cc063d324c,14,23),(0x12435a14c0aa2212a35f58,14,31),(0x2db600d407d4e4b0bc30a,14,43),(0x4d6b75cc4bb894c5688f72,14,44),(0xc8a70d50ea8586d6c1002,14,49),(0x2a0df08ef285160b4180fc,15,44),(0x1952e9af4581c23de7b8ac,16,16),(0x26ddafb2666f33e2fb356,16,43),(0x38dadd10fc8607ea685738,17,17),(0xb983b26dc277181978b4,17,33),(0xdf366026905e0689916e8,19,25),(0x15b971102686427b2556c4,20,21),(0x195c5b24a989554a687488,20,30),(0x3c5c24378dd2406c534b8,20,43),(0x721346d03b8cc61bcaf1c,21,29),(0x169ed4ec98c420dce2e156,21,45),(0x151c6a69b69b79a3f2fda4,22,57),(0x3a89539fcc2db1590bf84,24,25),(0x469e08452aa3f30ab52acc,24,35),(0x17198d65b532492a60a0bc,25,25),(0x166b7b134c1be37b7ab1e,25,41),(0xc341668c9d578ef5506,25,42),(0xc86a9ec91da1c281fb664,26,44),(0x2f121e972100fcfc482a76,26,52),(0x136fa37c879ef5e3855d3e,26,53),(0x2d5757e81fd290badcc8da,27,44),(0x2c2fea5141b2c2b49377ce,27,46),(0x8279da49e2d196facb4308,28,29),(0xae8dc5e239352849f3a7e,28,45),(0x6bfc5fbc9b9cc0a1d1d458,29,29),(0x4e8005416c52d29a1b72a4,29,30),(0xce78bcb2a1180486b1d50,29,33),(0x5bde10b9efec2ec48e4f4,29,42),(0x3393e7c079db619e42252,29,43),(0x68bd76ae640bbf2afc696,30,38),(0x76279c4889e7f6673d886,30,45),(0x5a90c494acfdd1aefd89b8,30,55),(0x149feeed33f29c7506648,31,38),(0xccb4a0f04a082d80cb4e,31,40),(0x53f29f75cb896de3799bc,31,44),(0x13de7213ef99649439b1f2,32,47),(0x1fc6094a243e1f7dded57c,33,33),(0x3dee7f77b3ccb58fa6de0,35,38),(0x21834ec5e2ac8230be4b3c,35,41),(0xd3b097e7f6f7f4410a469,38,44),(0x5e591622b3c48fdd87a20,38,52),(0x83d65525b652357f8c52c,38,57),(0x54f85bb8ffb50124096b4,40,44),(0x8cd0e7951c31893a8dedc,40,50),(0x7f6f46ec784d547203549,40,52),(0xa31340595fb63ed5ef4ff,40,57),(0x3b603bb7a34335e6f5e88,41,50),(0x22205dfdc6ad1703f1d1b0,41,52),(0xc62232592075aeb0d814e,41,57),(0x980626b2b07cd30d50c8c,42,52),(0x37473228ebc11ff5ba0d6,42,53),(0x944c7951942f6849d3f60,42,57),(0x11e1bbb7e14714702751b4,43,44),(0xc240b556215ff2dbe60e2,43,45),(0xda6bd84777f9e48a930fc,43,47),(0x12fabd3634cf6f26d1d1d5,43,50),(0x16fe5d8eaae8296a6c6939,43,53),(0x1e5f835ff4fa8b6aedd05,43,57)]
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
theorem conclusion : AffineWireTree.Solves t1016 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1016

namespace W113Vega13.C08.N1017
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1017
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1017.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x66656382b56ad734294e,0x1000100121100,[.raw 2 0x1fdf75f 10 0x1300201390138013106]⟩,⟨2,0xd2d20ee3896a9ade5a,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0x1fe33f6ea54757a92078,0x20110101100,[.raw 2 0x3fd775f 14 0x13602013901330131012d012c0a]⟩,⟨2,0x426f34ca321f2ccec66e,0x1001000210001,[.raw 2 0x1f7fdfd 24 0x13502012a012801260f21471e0f1a05140513050d01a513]⟩,⟨2,0x3b3b814b0001edf36d6c,0x1001000111002,[.raw 2 0x1f7f57f 21 0x1350203041937012b012a141f0a1e0a1b0a0d4b0f]⟩,⟨2,0x55e646ec94b87d068332,0x1001000110002,[.raw 2 0x1f7f5ff 20 0x13502012902260a214c1f0a1a0a160a1301a50f]⟩,⟨2,0x817af8044476ac7dd2ae,0x1020110100100,[.raw 2 0x1fd77df 26 0x503819370f330f32372d502c012a012801261010019115013902]⟩,⟨2,0x20f65b8e92416f78cdc,0x111011020011,[.raw 2 0x3575ff5 10 0x1390138013106013002]⟩,⟨2,0x26cfeb9f33261921a89c,0x1001010120100,[.raw 2 0x1f777df 12 0x13801340131060139022404]⟩,⟨2,0x1d68cee1e4d4d70408e0,0x1201011010001,[.raw 2 0x1f75dfd 8 0x13202012f020104]⟩,⟨2,0x850f1454b73c7b6a092,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,0x360f3e7ce83adb25cb79,0x110111000211,[.raw 2 0x35d5ff5 19 0x1937012b012a141f0a1e0a1b0a0d4b0f013402]⟩,⟨2,0x920e764151d13c5688a,0x110101021011,[.raw 2 0x35ddf75 12 0x13902240401380134013106]⟩,⟨2,0x49186285a67d48225ff,0x110111020011,[.raw 2 0x35d5ff5 31 0x193832366431062b0128192701fa240a1f3c1e321d0a183c0d029319013402]⟩,⟨2,0x499e8575c4c7836e65c,0x110111000201,[.raw 2 0x35d5ffd 37 0x1af38193701af3301af32192e01962d072b0128012601a01f0a1b460e0390190134020104]⟩,⟨2,0xe0339cc5127e5b09486,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x264e3b080cf1bd993932,0x1121001010001,[.raw 2 0x177ddfd 14 0x13901330132012d012c0a012702]⟩,⟨2,0x216547b3fee40e461392,0x1121001010011,[.raw 2 0x177ddf5 14 0x13901330131012d012c0a013602]⟩,⟨2,0x14ccd3c4fa36a1f0af40,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x3201165134b72af1d32,0x2110010000101,[.raw 2 0x35f7fdd 12 0x132012f012c06012d020104]⟩,⟨2,0x1948e2ec9a8400f5ef24,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1017.length) := [(0x114790ee28d358c6d988,13,16),(0xdf6223b1672c4774a274,13,50),(0x40cce837de35940fa854,13,57),(0x39409c8130c197388fa8,14,14),(0x693421e7f50b4f1f5bfc,14,24),(0x10dade857241aa923f08,14,33),(0xb8016de2859a853fd6a8,14,44),(0x7bf1ec076b1acf6570c8,14,49),(0x9f36922d68f0ae824c2,14,55),(0x5daf68888966a5e3fd8,15,44),(0x1cc883d50ac6b1d13b78,16,16),(0x1dfa9d487286544da2bf0,16,35),(0x5ae8801e5e0d502164a,16,43),(0x9f7ae852119ade352fde,16,44),(0x1873b2c30b8a8a6fd98a,16,51),(0xc7387d8f9931efb2e824,16,52),(0x1fb4ec5c5650334a49c,17,31),(0x17e29e22f86dc05970342,17,55),(0x85920da96fa2ce671993,18,52),(0x1dfc322b1777c268b5aa,19,51),(0x3c7d3e377d7c22854c88,19,52),(0x29c030457c603a14e454,20,25),(0x9a9ce1b8fc586239a92,20,44),(0xa98c316a62a1bdd28f8c,20,52),(0x4b211c491de2b06d234c,20,56),(0x19f0a3c5fa66361d6504,21,45),(0x7b751da7f0b84e4a4590,22,44),(0x508903bd162bed91a36,22,45),(0xb82185e5e17144d435d2,22,50),(0x7b5e3d34c47b5eed393,23,52),(0x3fbecd9390a29cc9ae8,24,25),(0x162e3bec1c5c2ece01838,24,35),(0xeb0c023b764d28efb2,24,46),(0x7dd54d1c02018dd6eb09,24,52),(0x7107fab772cfde83a3d2,24,53),(0x59c405dfffd84febc80c,24,57),(0x2dc4fbcfba13bcf192ec,25,25),(0x6c90ea07708ae5cf02e0,25,37),(0x33d528cd83329b66b66,25,42),(0x148b14c4858f01c1c67a,25,51),(0x7047cee1aee1649b2b22,25,53),(0x636b3b9323a9a0edc9f6,26,45),(0x48e68533d2a9aa72b0fa,26,50),(0x1038060c19fb7c36f6e60,27,45),(0x266900cc466e09c7ecc2,28,45),(0x1f64cd663423df125496,28,50),(0x563cf19f50cdf43136fc,29,29),(0x95b12299dda576e3522c,29,31),(0x9b2107c2e7fbca1f600,29,33),(0xccddf2856080142c86,29,40),(0x9898154f6d31f42fcc,29,43),(0xc2835397d72c76db8f8e,29,57),(0x33441b82c8185315344,30,51),(0x2e44b623d7abfee2dc08,31,51),(0x13958e4909485aa37cf4,32,49),(0x13bad9720425ce87273a,33,44),(0x731bb71880ce895da53e,33,52),(0x26e44cdaf0ce35b5050,38,50),(0x35fa6ff8640356c8acc,41,51),(0xcd4f9cba0dee6e59c9d,41,52),(0x163f69922b1a5ef34ee1,41,53),(0x16ec9ec021c262a877e1,42,51),(0x91ab1c84091ad45907b,42,55),(0x1cf68ff94274d5f68c99,43,44),(0xaa11cd3d5e3f9ad36ae,43,45),(0x10a6ee5786c9352d0df2,43,47),(0x13cf408d5a42aadc8b59,43,50),(0x78abab714f93fac2a73,43,52),(0x13fd3bf688b4aeb60105,43,53),(0x690841e4a9d378b20c54,50,57),(0xc7b411bd5f54c82f8c9a,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1017 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1017

namespace W113Vega13.C08.N1018
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1018
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1018.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3273e971f7e933120,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x12e0219371933012b0c1e021d021a0a180c1028013713]⟩,⟨2,0x178dfbda5f80da8624,0x2000100111100,[.raw 2 0x3fdf55f 14 0x13002013701330131012d012c0a]⟩,⟨2,0x7cd0e4a1c3f4d6fec,0x1000100111200,[.raw 2 0x1fdf57f 25 0x1300205370a3405330532052c021f021e021d021b02190a15]⟩,⟨2,0x1ce69610c5f62cf72,0x2111011000011,[.raw 2 0x3575ff5 14 0x13701330131012d012c0a013002]⟩,⟨2,0xd1381d2309cb4a84,0x110110201100,[.raw 2 0x35d7f5f 39 0x2ac3702933602c53302933202932f0b2b01280a1f781e0a1a78186e100a0f07841b012e020104]⟩,⟨2,0x9639de6f3f1fc1e2,0x10110201100,[.raw 2 0x3dd7f5f 12 0x136020131012f012e020108]⟩,⟨2,0x62ff41e11d549d7b2,0x1001000110002,[.raw 2 0x1f7f5ff 20 0x13502012902260a214c1f0a1a0a160a1301a50f]⟩,⟨2,0xf0371de093a632138,0x1001000210001,[.raw 2 0x1f7fdfd 22 0x13502012902260a210a1f421e0a1a0a160a1301a511]⟩,⟨2,0x79650f11772565814,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020131012f012e06]⟩,⟨2,0x88bb15034b1d65644,0x1201011010001,[.raw 2 0x1f75dfd 8 0x13202012f020104]⟩,⟨2,0x41cb3d90870291b9a,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,0x395e2048cc32111a,0x1001011210001,[.raw 2 0x1f75dfd 28 0x37365032372e022b012a022632232a1914170a1501eb15012f020104]⟩,⟨2,0x1c6e94f84bb54e1a2,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,0x852859c02a319fae0,0x1101021010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x4e20718eabe46402c,0x1101021010011,[.raw 2 0x177ddf5 6 0x13102013602]⟩,⟨2,0x194070009ef00ec50,0x1020100110100,[.raw 2 0x1fdf5df 28 0x1936323432336430192d7d2c0329022614201e1d0a19019617013702]⟩,⟨2,0x11c2caaf34189e1da,0x110111002011,[.raw 2 0x35d5ff5 8 0x137022404013402]⟩,⟨2,0x65a4140d1ce90180c,0x2110111000011,[.raw 2 0x35d5ff5 16 0x13701330131012d012c02240c013402]⟩,⟨2,0x110f1c1f20ba720f0,0x1001101211000,[.raw 2 0x1f5dd7f 29 0x12d0214372d330a310a2c012b0a23021f061e081a06190410020e2819]⟩,⟨2,0x876a858a518bfbe50,0x110010200111,[.raw 2 0x35f7fd5 29 0x14372d330a310a2c012b0a23021f061e081a06190410020e2819012d02]⟩,⟨2,0x1e1cb2a5cbcf8618c,0x2110010000111,[.raw 2 0x35f7fd5 10 0x131012f012c06012d02]⟩,⟨2,0xbd1bdddedcea6b782,0x1020010000111,[.raw 2 0x1ff7fd5 21 0x12c0205370a2f052d0220021d02190218020d0a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1018.length) := [(0x736c0a2f5793ac054,1,41),(0xa11d77f12702ce1b6,3,43),(0x5b13288647a9d6f30,13,13),(0x9a2ae8e5ee8712858,13,16),(0x6937d97d78e77e420,13,44),(0x1450c8774c77b6ae0,13,52),(0x7a98825c2b95559ee,13,55),(0x106e357abc83a7e13a,14,44),(0x35bcb8dbf94d067e44,14,49),(0x8e4f08961a6de22a8,14,50),(0x12174e1a2d8ab3426c,16,16),(0x6235aefd8029742b4,16,43),(0xce666b510a2a69804,16,51),(0x18bf68b705e96dcb1c,16,52),(0x4d7e7888167223e10,17,17),(0x7b149c611d11af86e,17,45),(0x33e10202ee9cab8b6,18,49),(0xc49b9ed811b0036d0,19,49),(0x2f4351208902d57914,19,52),(0x5784ee39aa3c68600,20,24),(0x313b71c072071302c,20,25),(0x42a3f043f1209cace,20,29),(0x1e4e8319e189303da,20,39),(0x1ce7ddd8046b9b8a14,20,44),(0xa282bf7cedfeca5c8,20,54),(0x17175294ddfc33da2a,21,55),(0x264cf6b1df7373eaa6,22,44),(0x8d967f0a82d848c02,22,55),(0x513635e590292a7e0,23,29),(0x5bfb62900ed514ff8,24,24),(0x31cab366261d55aca4,24,44),(0x4f02b057bb6bba164a,24,45),(0xcdbf10f3e6c5ccf36,24,53),(0x28ecfa400145f38acc,24,54),(0x1726c372d974c92f0,25,25),(0x192bf88c9f3eb13e72,25,45),(0x190ce9a2f1b1bee79a,25,53),(0x2e0e8cc5c089effb68,26,55),(0x40fda834bb7c437b8,27,29),(0x1e5066efbcebc963ce,27,45),(0x17162e173c818e40c4,27,53),(0x296d164dd330af6c0,28,29),(0x20d8fb99905ccd6c0,29,29),(0x594803e7f7d0eba8e,29,30),(0x122b6c80307bcbca00,29,31),(0x128daa322e891bdb34,29,32),(0x13d7428023e21dfaf7,29,39),(0x340b65daf41366c3b,29,43),(0x50339f99c26209894,29,54),(0xb5406a80fd83c85ca,30,45),(0x16845456ec7ab0d2a2,30,51),(0x37fc9406125ba3480,31,47),(0x397d813ea069684a4,31,53),(0x926390746a1693fe6,31,55),(0x133bc782de089ed34,33,55),(0x6b8a60027a30c2d64,36,43),(0xfed239ebd82c4ecb,38,45),(0x3ad466d36a88267f9,38,53),(0x468aad928a7fbf286,38,55),(0x19c0e235d6a8cb43a,40,55),(0x1c41abfb2eb33fdb5,41,53),(0x13462f505e00e5ae0,41,55),(0x2167f10d26c48a1d9,42,51),(0x48566d7580dc0f657,43,44),(0x8e80d97fca7270cc1,43,45),(0x35fbd02f06bd45a2f,43,47),(0xb3a086ad960a01db4,43,50),(0xc65398aebefaaaf6d,43,53),(0x1beae8f898e7d27e0,43,55),(0xad5dc71ae093a2920,49,53)]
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
theorem conclusion : AffineWireTree.Solves t1018 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1018

namespace W113Vega13.C08.N1020
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1020
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1020.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4031f,0x110110201110,[.raw 2 0x35d7f57 24 0x19636192f062b012901fa22781e0a1a3c1003c211012e02]⟩,⟨2,0x23fab,0x110112001110,[.raw 2 0x35d7f57 6 0x13502012e02]⟩,⟨2,25451,0x110110201100,[.raw 2 0x35d7f5f 12 0x132012f012706012e020104]⟩,⟨2,43639,0x110110200110,[.raw 2 0x35d7fd7 29 0x19360f3532330531052c012b061e021d121902180a103717012e020304]⟩,⟨2,75170,0x1001002110001,[.raw 2 0x1f7f5fd 6 0x12e02013502]⟩,⟨2,0x231f2,0x2001101111000,[.raw 2 0x3f5d57f 10 0x12d020131012f012c06]⟩,⟨2,61239,0x2110010000111,[.raw 2 0x35f7fd5 10 0x131012f012c06012d02]⟩,⟨2,0x3aac8,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1020.length) := [(3261,0,0),(4308,0,1),(5594,0,2),(6313,0,3),(6281,0,4),(6438,0,5),(6785,0,6),(5639,0,7),(6090,0,8),(5141,0,9),(5928,0,10),(6088,0,11),(6840,0,12),(3485,1,1),(6889,1,2),(6170,1,3),(5335,1,4),(5827,1,5),(6225,1,6),(6988,1,7),(6724,1,8),(7181,1,9),(6638,1,10),(5324,1,11),(5259,1,12),(0xf94e0,1,44),(0x8261a,1,45),(0x1b89db,1,50),(0x303cd9,1,51),(63931,1,53),(0x6386f,1,54),(3335,2,2),(5972,2,3),(5453,2,4),(5950,2,5),(5561,2,6),(5712,2,7),(5782,2,8),(6355,2,9),(5932,2,10),(7216,2,11),(5990,2,12),(2977,3,3),(6047,3,4),(5974,3,5),(5967,3,6),(5994,3,7),(5950,3,8),(5946,3,9),(5988,3,10),(5978,3,11),(5973,3,12),(0xb57f9,3,15),(0x1f339,3,16),(52902,3,18),(0x39eed,3,30),(0x334c8,3,43),(0x258b06,3,48),(0x25edb8,3,50),(0x17bd81,3,51),(0xeca5a,3,53),(0x4ecd4f,3,54),(3342,4,4),(6565,4,5),(6016,4,6),(5720,4,7),(5691,4,8),(5686,4,9),(6083,4,10),(6265,4,11),(6191,4,12),(3020,5,5),(6273,5,6),(6068,5,7),(6000,5,8),(5411,5,9),(6234,5,10),(5022,5,11),(5416,5,12),(2790,6,6),(5640,6,7),(5493,6,8),(5726,6,9),(5831,6,10),(6613,6,11),(6331,6,12),(3229,7,7),(6155,7,8),(6878,7,9),(5969,7,10),(6219,7,11),(6362,7,12),(2951,8,8),(6661,8,9),(5864,8,10),(6614,8,11),(6362,8,12),(3798,9,9),(5931,9,10),(5975,9,11),(6143,9,12),(3054,10,10),(5970,10,11),(5830,10,12),(2621,11,11),(5340,11,12),(15734,11,29),(0x323d0a,11,44),(0x24bcd6,11,47),(0xa6b4c,11,52),(0x160841,11,54),(3052,12,12),(3644,13,43),(0x98d1e,13,44),(0xce9ab,13,54),(13838,14,43),(0x194c4,14,48),(83695,15,29),(0x2124f,15,44),(0x471bf,15,52),(0x1a2a1,16,29),(0xb1034,16,44),(0x2c602,16,47),(0x75d25,16,52),(0x4de86,17,29),(0x466af,17,52),(67406,18,29),(0x1f59e,19,29),(0x3ee50,24,52),(0x7a89d,25,44),(23607,26,44),(89214,26,52),(0x99d62,27,52),(0x1ecfb,29,31),(9947,29,33),(28042,29,43),(0x4841b,29,50),(0xc0d50,29,51),(0x8ff3f,29,53),(0x6e30a,29,54),(0x4edcb,30,44),(43160,31,45),(0x6196e,31,53),(0x47af88,35,54),(0x3f375d,36,47),(0x219f65,36,52),(273,38,43),(1196,40,43),(16581,42,52),(0x1f62d,43,44),(44935,43,45),(21022,43,46),(87732,43,47),(994,43,50),(12921,43,52),(0x350d3,44,51),(0x2a2d95,44,54),(59984,45,45),(0x46ebb,45,46),(0x120310,47,47),(0x120200,47,48),(0x18baa6,47,53),(0x63c1a,47,54),(0x12843b,48,50),(0x1b79a,49,50),(0x17eb9a,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(8304,![1,-2,2,0,-1,-2,2,0,4,1,-1,-4,-1]),(754,![3,-29,9,0,5,-8,10,18,6,10,15,-40,-33]),(22309,![3,-4,-3,0,-2,0,-3,1,0,3,1,2,2]),(300,![17,-13,8,0,-15,-15,-4,-11,-1,6,-18,40,27]),(1811,![8,-20,-2,0,-7,-21,11,12,40,20,-7,-33,19]),(674,![9,10,-14,0,-16,12,-19,-10,-18,7,-5,40,17]),(685,![15,-5,-40,0,2,-2,-1,28,12,29,-7,-22,29]),(521,![40,-31,-19,0,15,10,7,-19,-14,-40,-4,-7,5])]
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
theorem conclusion : AffineWireTree.Solves t1020 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1020

namespace W113Vega13.C08.N1022
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1022
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1022.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x33f7409,0x110110201110,[.raw 2 0x35d7f57 8 0x135022204012e02]⟩,⟨2,0xcccdc65,0x1101001210001,[.raw 2 0x177ddfd 23 0x536053405330a321423021d02130412020e1913012702]⟩,⟨2,0xe2ecf72,0x1001010121100,[.raw 2 0x1f7775f 26 0x1340132012706019636019635062b01290a21781d3c1002c50f]⟩,⟨2,0x9636534,0x110112001110,[.raw 2 0x35d7f57 6 0x13502012e02]⟩,⟨2,0x7b44c6d,0x110110201100,[.raw 2 0x35d7f5f 12 0x132012f012706012e020104]⟩,⟨2,0x4932b27,0x110101020011,[.raw 2 0x35ddff5 26 0x19636019635062b01290a21781d3c1002c50f01340132012706]⟩,⟨2,0x72f1096,0x2001101111000,[.raw 2 0x3f5d57f 10 0x12d020131012f012c06]⟩,⟨2,0x85bcc2,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1022.length) := [(0x9ef0f,0,0),(0x13d93f,0,1),(0x13dc2d,0,2),(0x13dba7,0,3),(0x13daa0,0,4),(0x13dbc9,0,5),(0x13e040,0,6),(0x13d6b2,0,7),(0x13dc77,0,8),(0x13d866,0,9),(0x13d8d3,0,10),(0x13da17,0,11),(0x13dd26,0,12),(0x9eafb,1,1),(0x13d8d6,1,2),(0x13db8e,1,3),(0x13d933,1,4),(0x13dec2,1,5),(0x13ddfd,1,6),(0x13e12d,1,7),(0x13dfe2,1,8),(0x13dcc7,1,9),(0x13db78,1,10),(0x13d7d4,1,11),(0x13dcdf,1,12),(0x67c3e464,1,50),(0x9ee30,2,2),(0x13dba1,2,3),(0x13da1d,2,4),(0x13da64,2,5),(0x13de87,2,6),(0x13daa1,2,7),(0x13dee4,2,8),(0x13daa3,2,9),(0x13dbb8,2,10),(0x13d7c8,2,11),(0x13dd55,2,12),(0x9edce,3,3),(0x13dbaa,3,4),(0x13dba3,3,5),(0x13dbb1,3,6),(0x13dba4,3,7),(0x13db8d,3,8),(0x13db97,3,9),(0x13db95,3,10),(0x13dba1,3,11),(0x13dbb0,3,12),(0xcbefa00,3,13),(0x6d83d4bb,3,15),(0x3052ab0c,3,33),(0x2385d99,3,38),(0x1bbef37f,3,44),(0x1e7a5d69,3,50),(0x4fc1df2c,3,53),(0x9edc9,4,4),(0x13dcff,4,5),(0x13dbc6,4,6),(0x13de16,4,7),(0x13dd13,4,8),(0x13dcdc,4,9),(0x13dbb7,4,10),(0x13d9bd,4,11),(0x13db90,4,12),(0x9ede4,5,5),(0x13d763,5,6),(0x13dc07,5,7),(0x13d9a4,5,8),(0x13dd03,5,9),(0x13dd28,5,10),(0x13de3e,5,11),(0x13dacb,5,12),(0x9ee53,6,6),(0x13d2c0,6,7),(0x13db19,6,8),(0x13d7e2,6,9),(0x13db1d,6,10),(0x13dc2f,6,11),(0x13dde8,6,12),(0x9f211,7,7),(0x13d88d,7,8),(0x13e208,7,9),(0x13e081,7,10),(0x13df7f,7,11),(0x13d798,7,12),(0xc2f44d16,7,44),(0x9eb58,8,8),(0x13da35,8,9),(0x13da5e,8,10),(0x13e0b0,8,11),(0x13da15,8,12),(0x9ef70,9,9),(0x13dcf9,9,10),(0x13dd73,9,11),(0x13d96e,9,12),(0x406eec32,9,53),(0x4227825c,9,54),(0x9ed9b,10,10),(0x13dd80,10,11),(0x13d9f5,10,12),(0x9eb19,11,11),(0x13dc93,11,12),(0xbafe7983,11,44),(0x15affbe35,11,47),(0x9edc3,12,12),(0x7a89faa,13,24),(0xb3ad157,13,44),(0x45c067f,13,55),(0xba5a33a,14,29),(0x318d59,14,43),(0x23ccc0a3,14,50),(0x442b572,15,47),(0xd43d9f4,16,29),(0x644e975,16,44),(0x1736670c,18,50),(0x123654da,20,51),(0x2f93ec43,23,52),(0x7ee496c,24,35),(0x39366a3,24,37),(0xa6d8fc8,24,44),(0x1770a139,24,45),(0x53aecfc,24,51),(0x178bab80,24,52),(0x17a7661b,24,53),(0x1b55a9e3,25,52),(0xfca8833,27,52),(0x64bfa7e,28,51),(0x118285fc,29,29),(0x20c737c8,29,45),(0x24ccc9dc,29,47),(0x11cdd9bc,29,50),(0xeb78c6,29,51),(0x353b295,29,53),(0x41b832c3,29,54),(0x43900bc,29,55),(0x14b4008b,31,50),(0xb9bd4e6,31,52),(0x634c6a7,33,47),(0x511c1ed,35,55),(0x1ad119e8,36,47),(0x3abf84e4,39,44),(0xb7295e,43,44),(0x26a0615,43,45),(0x2d9af12,43,47),(0x421cd7c,43,50),(0x100436b,43,52),(0x2e42b5,43,53),(0x5ed3a8,43,55),(0x2acb0c77,44,44),(0x49fc45ef,44,47),(0x751a866a,44,52),(0x3ad6b8f,44,53),(0x2a33cd97,45,51),(0x1715140e,46,50),(0xf7b15b2,47,47),(0x3aadc614,47,48),(0x5816c304,47,50),(0xc1fb049,47,51),(0x4e8f2a4a,47,53),(0x1647f72b,50,52),(0x23e4b78b,50,54),(0x6c158288,51,52),(0x110b4ffd,52,54),(0x48086bba,52,55),(0x2f358812,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(893,![16,-17,22,0,-9,-16,40,-34,10,-26,-17,-17,11]),(0xbfdf1,![17,4,-5,0,-7,1,14,-40,2,-17,-11,4,19]),(0x1069f9,![2,-40,-21,0,-14,10,13,12,39,2,5,-40,18]),(0x36a62,![19,4,0,0,13,3,14,-33,-1,-40,-27,4,3]),(57049,![14,20,-9,0,9,-12,-40,-14,-1,3,12,20,19]),(0x4557bd,![1,-1,1,0,-2,1,-2,4,-1,-3,-1,-1,3]),(0x217525,![33,-7,-20,0,0,8,2,-40,6,-19,-7,-7,11]),(0xc7081,![14,25,-1,0,16,-15,-40,-15,-24,10,19,25,-6]),(0xc153c,![0,11,19,0,16,-28,21,-40,-4,-22,-6,14,9]),(0xbda0c,![13,37,-19,0,3,-10,-29,-31,16,13,40,-26,-5])]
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
theorem conclusion : AffineWireTree.Solves t1022 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1022

namespace W113Vega13.C08.N1023
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1023
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1023.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1d80f0ec367fbc42dc,0x1101001210001,[.raw 2 0x177ddfd 23 0x536053405330a321423021d02130412020e1913012702]⟩,⟨2,0xab997be50997bc8716,0x1001001211001,[.raw 2 0x1f7dd7d 12 0x12e02030401330131012706]⟩,⟨2,0x10e68f3d5e6d050848a,0x110110200100,[.raw 2 0x35d7fdf 14 0x1330132012706012e0203020106]⟩,⟨2,0x10fd9e94560cd76b4c4,0x10110201110,[.raw 2 0x3dd7f57 23 0x127020536053405330a321423021d02130412020e1913]⟩,⟨2,0x1edf28db5b7e53c5c22,0x1001002110001,[.raw 2 0x1f7f5fd 6 0x12e02013502]⟩,⟨2,0x1e7372de3a5c125d1e8,0x1000110121100,[.raw 2 0x1fd775f 29 0x193619350530012b021f021916180a10020f3c1301370131012f020108]⟩,⟨2,0x18d0ccdeaf5399f3198,0x110101020001,[.raw 2 0x35ddffd 40 0x2ac37019636019635193302ac3203a92f062b01280784240a21781d3c0d06871901340131012706]⟩,⟨2,0xc6eb16917119618b12,0x110101020011,[.raw 2 0x35ddff5 26 0x19636019635062b01290a21781d3c1002c50f01340132012706]⟩,⟨2,0xdbcc1e0346bd411958,0x1020110101100,[.raw 2 0x1fd775f 20 0x132012f012d012c01270a01370131012f020108]⟩,⟨2,0x85261077ea9b7d9158,0x110111000211,[.raw 2 0x35d5ff5 11 0x1935012b012a1907013402]⟩,⟨2,0x28ec8356b6960a281e,0x1121001010001,[.raw 2 0x177ddfd 25 0xa37053605340a320f2f041d020e040d1e0c0a031915012702]⟩,⟨2,0xe4166647f02a581f6,0x2101101111000,[.raw 2 0x375d57f 10 0x131012f012d06012c02]⟩,⟨2,0xe134ef6d5dfabf3ec,0x1021011010011,[.raw 2 0x1f75df5 35 0x3a93702933502932d03a92c0b2b0626782101e6193c1701e61403900d0b9117012f02]⟩,⟨2,0xbb08560eb3f3394c90,0x1001000110201,[.raw 2 0x1f7f5fd 11 0x1934012b012a1907013502]⟩,⟨2,0x1a080b8b559ca04e74,0x2010010001111,[.raw 2 0x3df7f55 12 0x12c02030401330131012d06]⟩,⟨2,0xe59b2a989e1ce7258a,0x2110010000111,[.raw 2 0x35f7fd5 10 0x131012f012c06012d02]⟩,⟨2,0x2e0f8cbe84aeae1eb2,0x121001010011,[.raw 2 0x377ddf5 20 0x1370131012f0201080132012f012d012c01270a]⟩,⟨2,0x10338aef130c7bc15e,0x1020010001111,[.raw 2 0x1ff7f55 29 0x12c02030405370a3305320a2f0a2d0a23041e061d02190418040d1417]⟩,⟨2,0x283c13ddbf7a5bc266,0x121101110000,[.raw 2 0x375d5ff 29 0x5370a3305320a2f0a2d0a23041e061d02190418040d1417012c020304]⟩,⟨2,0x37cc69a64b5031ebbe,0x121101111000,[.raw 2 0x375d57f 27 0xa370a32192f142d14230a22081e0a1d0618060d1e032317012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1023.length) := [(0x32503e0eda2d877f3c,3,40),(0x782e77837bc822200a,3,41),(0x827ce6a0a6c1315c3a,3,43),(0x290112929351ac5511c,13,47),(0x2413892067748bf63c,14,18),(0xb2b70f973b96e96c64,14,29),(0x361e2987c8940be8c02,14,44),(0x2e3eb346c7d43381822,14,50),(0x408943b1e3dad80db0,15,44),(0x95a8262901f1fb74d4,16,22),(0x1cd08e8b325231b86a,16,43),(0x22aca2bbd486115322,16,44),(0x2f3470f96ed7baeb1ee,16,51),(0x255b9e65d08348b11a4,16,52),(0x425e97060e4d55d890,17,31),(0x19950c5fd2694524fb8,17,36),(0x404075323f23848818,18,18),(0x1f1e3a023f25a20e4d6,18,50),(0x47c087d5a3a58a28c92,18,52),(0x1e3fa73a528cbce4996,18,54),(0x756be39f395472f304,19,19),(0x5e9c12d0206d9ac13c6,19,52),(0x30b4915d4fc56838e4,20,47),(0x3d5f7166980b20613e,20,51),(0x46608ad22d5e5bc39c,20,55),(0x2adc273a54eb9f48bfa,22,44),(0x22ba1552ba9cbf8f1dc,23,45),(0x3d55b1117f62ffa4ec,23,52),(0x3886c1f7078b3e3f0e0,23,55),(0x17d2ea8d816e46d59ec,24,25),(0x2ba66572a6ff215b0f0,24,30),(0xec4401c4dd5c6270b0,24,47),(0x1296f5edaef61de4a12,24,51),(0xd9e6e5b89e273afd228,24,52),(0xb5d7e8cf26ea5767f8,24,54),(0x1496d8b716170a80b20,24,55),(0x1a40e2bc806bbb4ded0,25,25),(0x541451b291434805a9e,26,50),(0x321fc9510401dc090bc,27,45),(0x2ed1368d47de6e11544,29,29),(0xd64e0876c78166594,29,43),(0x5c7f4c3b59d84b9d6d0,29,47),(0xddf524f21e2f90f28,29,52),(0x1e189447c0756c02c10,29,54),(0x190195803a2837f5bd0,29,55),(0xfeeb1fa1b0277d08e,31,38),(0x14623a811222b92272,31,50),(0x5c6d8295275ca8cfbbc,31,52),(0x5f1299122eae7fd216c,31,53),(0x17e21fe61e4b9eef6de,31,55),(0x71915dfc7de973994c,32,44),(0x525c96dc0a394baf5e,33,51),(0x31aaf64833259d6e3c,38,50),(0x6a6cfb0358db238131,38,51),(0x6ce3c297cba829b633,40,44),(0x5cef62034525ca656b,40,47),(0x4cc658d56a78d13e2f,40,50),(0x1a0e90c96804ddb13d,41,47),(0x2232432ddc56ff1838,42,45),(0x1cb3e4af383bc680c5,42,47),(0x154280f1abe0d790c9,42,50),(0x30eebc775fe4c16c39,42,51),(0x34b413e40bbca80dfb,42,52),(0x84a7630457c6fafbf7,43,44),(0x4fc5c410f23c2e83aa,43,45),(0x74ce2b8527a9b4dfe7,43,47),(0x890ec3269e436f8c34,43,50),(0x2bf9bf8068c9eface4,43,52),(0x974dc7de0f1838fb5,43,53),(0xe7862cf2a373e50250,45,55),(0x11af1ff002f3ffe3e6,48,51)]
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
theorem conclusion : AffineWireTree.Solves t1023 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1023

namespace W113Vega13.C08.N1030
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1030
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1030.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x10d37871466d176f41311c,0x1000010121110,[.raw 2 0x1ff7757 34 0x13902030201067d367d3202932f01962d7d2c072b01280126781d3c1b0a0e02c517]⟩,⟨2,0x38ff1ea8bea4f5d7955d0a,0x1000010121100,[.raw 2 0x1ff775f 25 0x13902030401290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x3309b4cfcec2e3b064cc42,0x1001010120100,[.raw 2 0x1f777df 38 0x1380203903a01af3602de2f01af2e072b02283223642101e61f01a01d01960d03900306b919]⟩,⟨2,0x126323891b8a6e9c404016,0x1001010121100,[.raw 2 0x1f7775f 25 0x13502193a1e34052c012b02210c200c1d0213080e020d4115]⟩,⟨2,0xaf4bc7dfff99cbca43ecc,0x2100100111000,[.raw 2 0x37df57f 14 0x13a0132012f06012c0209020606]⟩,⟨2,0x1465a393f980647e235ccc,0x1000020110100,[.raw 2 0x1fff5df 10 0x1390201340209020306]⟩,⟨2,0xc4ba045de594bf6478260,0x1000020111100,[.raw 2 0x1fff55f 10 0x1390203040134020904]⟩,⟨2,0x63c6aa2dea9e6e4904784,0x1001020110100,[.raw 2 0x1f7f5df 8 0x138020134020304]⟩,⟨2,0x2eced5b46a02934d43074a,0x1000200111100,[.raw 2 0x1fff55f 8 0x130020134020904]⟩,⟨2,0x25360d5f7f4a18b81153c,0x1001200111100,[.raw 2 0x1f7f55f 8 0x130020904013402]⟩,⟨2,0x346782a2a8b8a4f5c836f8,0x2101101110000,[.raw 2 0x375d5ff 12 0x1330131012d06012c020304]⟩,⟨2,0x148f8850cab5a0a1db1368,0x1001200111010,[.raw 2 0x1f7f577 29 0x13a0209041937193632331932192e192c012b01261e1f0a1d0a1b4b17]⟩,⟨2,0x368f050a55868677477954,0x1000210101100,[.raw 2 0x1ff775f 23 0x1370201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x276d1f5e448d94e79d16a0,0x110101020011,[.raw 2 0x35ddff5 25 0x193a1e34052c012b02210c200c1d0213080e020d4115013502]⟩,⟨2,0x15c422f3b9049abc3ef62,0x2000110101100,[.raw 2 0x3fd775f 27 0x13702373a3236372f052e022b0221161d021602112a0e060d4117]⟩,⟨2,0x68a5dfcd3effa8d045362,0x121101011001,[.raw 2 0x375dd7d 39 0x7d367d3202932f01962d7d2c072b01280126781d3c1b0a0e058a0302c51901360133012c020108]⟩,⟨2,0x207eda9bcf8621c96673de,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0x44697c25ffb09d40b5975c,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x7234150b012ecdfb83026,0x1020010000111,[.raw 2 0x1ff7fd5 30 0x12c02193a018c36018c2f0326141e4c1d1e1c0a1a0a160a110a0d01f017]⟩,⟨2,0x1fde9ac064e5f4b6f1ab4,0x2000100111010,[.raw 2 0x3fdf577 30 0x13a0219377d36643201fa2f7d2d642c072b01280126321b018c0e02ac17]⟩,⟨2,0x881936ad9d5beb5fe9ad8,0x120101111000,[.raw 2 0x37dd57f 40 0x3903a05ee3602f734079d2f01af2e072b0228322301fa20501f01a01d01960d09b019012c020904]⟩,⟨2,0x26525391c0aa10c6c4984e,0x121101111000,[.raw 2 0x375d57f 30 0x193a018c36018c2f0326141e4c1d1e1c0a1a0a160a110a0d01f017012c02]⟩,⟨2,0xc4a8478c942f67741db24,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,0x48f2cd8a042d627d5257c,0x110100200100,[.raw 2 0x35dffdf 27 0x13302053a0f360221041f021e021d041a061904160412020d1e17]⟩,⟨2,0x1c39b97b8422c8ffe2235a,0x110110200100,[.raw 2 0x35d7fdf 14 0x1380134012f06012e0203020106]⟩,⟨2,0xb73789ba142594fa6b1c4,0x110110200110,[.raw 2 0x35d7fd7 12 0x1330131012706012e020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1030.length) := [(0x8022a910a0c0135b59fd4,3,40),(0x2c6c3bdd506f0643742434,3,41),(0x26c218257b89d43a93b0cc,14,31),(0x1791c03ac813fee66712c6,14,50),(0x84dfb28cebfb098780345c,14,57),(0x82cea41f5e6389c68516e2,15,58),(0x732ed4da6baa413dfaf1b4,16,57),(0xef09d76715a3d202702b8,16,58),(0x36b461305910c04b921584,17,17),(0xa8f37c619ba12abddc650,17,31),(0x4f137ac1f7ad8d8935c036,17,50),(0x657c14803cae053fedf0c6,17,55),(0x12537c78fa212c6c9ea642,17,57),(0x53c55e1d831c3b1f83a692,17,58),(0x8278b3cfc1a0625c4ebbce,19,58),(0x551b94616387a6869f495c,20,35),(0x6d8f5cebffc01f5e6a73f8,20,54),(0x25b4f723e2867d27ffdfe0,22,22),(0x26304d6a9b03fa7f932d4,22,43),(0x290b3129222e34593c7686,22,44),(0x15c53358d0d6db976efa24,24,25),(0x237a85fdda49370e94baf44,24,35),(0x336db70cd866764f5a6252,24,54),(0xbfc1ba5c4b9c64ddd4098c,24,55),(0x97d8bbf2272fdf1671c8,24,57),(0x4f890dc43f758456b2af54,25,25),(0x3181ce477e45f38c6f0b00,25,27),(0x2172ff54380bdcd95be834,25,29),(0x943beb4a95420ac8619cd8,25,45),(0x170adfc06cdca78fbcd3f0,26,54),(0x191fac2770ce9d0ccf05a2c,27,51),(0x177c3c5dcb1e5bafcb4fcd4,27,54),(0x8a710a38b81fd80215bd78,27,55),(0xb9c77ad179c1a61a094560,29,29),(0xceb42e26180b9f0beee2a6,29,46),(0x810db29a2ce0732b87168,31,31),(0x57a9a391d096f376b1636a,31,46),(0xb534d36283fe795b3d50a,33,46),(0xb862bc9bceb941552386d2,33,47),(0x46ef6d377152b444da6ee2,33,50),(0x213469d1edba1ffd2a361c,33,58),(0xb0ade6e9e53bd60413d96,35,38),(0xf3c482200fa4e77c28a5a,38,51),(0x18c5766ee7bf8906bcd519,38,54),(0x1604a4e49d8f2e933461d7,38,55),(0xa0c8245018673863bcc1,40,43),(0x31c77a1576131cca0c156d,41,47),(0x166b831a1ffd2ccb283dc,42,51),(0xdc8f1de76e14c23c90aea,42,54),(0x1676e7754c088f3d983e0,42,55),(0x2b8791280a931310e780,43,43),(0x17b5c248636882e2d3924,43,44),(0xc00b9b112b0b8dc083183,43,46),(0x1d500badf7360817595f60,43,47),(0x82f07dfd6c4d06fffb9c9,43,50),(0xd7808212770a2b978671e,43,51),(0x61ec438753431015da5af,43,52),(0x3529593c48d27f9db4f66e,43,54),(0x12a3a6069328c87fe3ffd3,43,55),(0x9c65a07e2961759453fbf,43,58),(0x1c1bd2c0f33751a236bef7b,44,44),(0x831c7980349a57aef4150,45,46),(0xdc37599ac36333d1dc6499,46,46),(0x13f8b6309d04823f34fee0e,49,50),(0xa6f43bc5078031410197c1,50,57)]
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
theorem conclusion : AffineWireTree.Solves t1030 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1030

namespace W113Vega13.C08.N1031
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1031
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1031.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5cb95,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13002013a020104]⟩,⟨2,50268,0x1000100111210,[.raw 2 0x1fdf577 8 0x130020104013a02]⟩,⟨2,0x1fee5,0x1000210101100,[.raw 2 0x1ff775f 23 0x1370201290a21201d051c051b051a05140511050d6913]⟩,⟨2,34408,0x1000010120100,[.raw 2 0x1ff77df 29 0x1390205360421041f141d041c041a0414021202110210040d46033719]⟩,⟨2,36556,0x1000010121100,[.raw 2 0x1ff775f 25 0x13902030401290a21201d051c051b051a05140511050d6913]⟩,⟨2,11520,0x1000010121110,[.raw 2 0x1ff7757 27 0x1390203020106193a1937192f192d022b01280126281d0a0e6413]⟩,⟨2,61665,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,43851,0x2110010000101,[.raw 2 0x35f7fdd 12 0x132012f012c06012d020104]⟩,⟨2,14467,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,639,0x121101010001,[.raw 2 0x375ddfd 29 0x193a1937192f192d022b01280126281d0a0e64130136012f012c020108]⟩,⟨2,20239,0x121101010011,[.raw 2 0x375ddf5 27 0x1290a21201d051c051b051a05140511050d69130136012f012c06]⟩,⟨2,56879,0x121101011001,[.raw 2 0x375dd7d 39 0x323a19324b2f4b2d192c032b022801260a1f461d0a180a0e02de0301c81b01360133012c020108]⟩,⟨2,7628,0x110121001011,[.raw 2 0x35ddf75 8 0x134020304013802]⟩,⟨2,88915,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,9550,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,52830,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1031.length) := [(6642,0,0),(15040,0,1),(14968,0,2),(14963,0,3),(13088,0,4),(14997,0,5),(15156,0,6),(15033,0,7),(14996,0,8),(15134,0,9),(15069,0,10),(15085,0,11),(14998,0,12),(7239,1,1),(14478,1,2),(14505,1,3),(15052,1,4),(14513,1,5),(14512,1,6),(14479,1,7),(14496,1,8),(14524,1,9),(14447,1,10),(14469,1,11),(14518,1,12),(0x4ae1c,1,37),(0x2319bb,1,44),(0xbfc29,1,45),(0x66dbb,1,50),(0x8a702,1,55),(0x24f279,1,56),(0x7a008,1,58),(7353,2,2),(14536,2,3),(15148,2,4),(14557,2,5),(14544,2,6),(14239,2,7),(14510,2,8),(14496,2,9),(14231,2,10),(14561,2,11),(14630,2,12),(7262,3,3),(14979,3,4),(14527,3,5),(14493,3,6),(14521,3,7),(14527,3,8),(14505,3,9),(14481,3,10),(14483,3,11),(14514,3,12),(0x1cb232,3,15),(0x287b5,3,16),(0x45120,3,20),(0xeefb7,3,23),(0x1e7c85,3,25),(0x27c06e,3,39),(0xfa1d2,3,44),(0x3789a,3,55),(7219,4,4),(14839,4,5),(14546,4,6),(14313,4,7),(14854,4,8),(14422,4,9),(14713,4,10),(15311,4,11),(15378,4,12),(7273,5,5),(14567,5,6),(14558,5,7),(14541,5,8),(14593,5,9),(14514,5,10),(14474,5,11),(14479,5,12),(7442,6,6),(14549,6,7),(14592,6,8),(14830,6,9),(14463,6,10),(14489,6,11),(14392,6,12),(7617,7,7),(14557,7,8),(14717,7,9),(14966,7,10),(14228,7,11),(14227,7,12),(78503,7,47),(7276,8,8),(14590,8,9),(14483,8,10),(14473,8,11),(14486,8,12),(7421,9,9),(14585,9,10),(14407,9,11),(14350,9,12),(0x10c1c2,9,45),(7412,10,10),(14328,10,11),(14329,10,12),(7294,11,11),(14581,11,12),(28431,11,43),(0x907e0,11,54),(7315,12,12),(44997,12,43),(14692,13,43),(81575,13,54),(0x7567a,14,35),(74621,14,51),(0x39651,14,54),(0x32904,15,47),(0x67714,16,35),(0x66ae4,16,47),(0x26f41,17,54),(0x62942,18,35),(0x4736e,19,35),(0x4e37e,24,47),(0x4f06a,25,57),(0x34009,26,51),(0x88387,29,39),(27192,29,43),(0xd18bb,29,51),(0xaf925,29,54),(0x8425d,29,55),(0xca81d,29,57),(21080,31,47),(0x52f20,33,51),(0x226ad,33,55),(35160,34,43),(0x2b9668,34,57),(0x5bd72,35,37),(0x16b56d,35,44),(0x10a91c,35,45),(57325,35,46),(0x6234f,35,50),(0x62e0c,35,52),(0x5f21f,35,55),(0x4ebc9,39,46),(0x4fa89,39,47),(54924,39,55),(2032,43,43),(0x1cc95,43,45),(22729,43,47),(0x32e34,44,44),(55224,44,52),(0x22bf24,44,57),(0x169f44,46,58),(0x1caae4,47,57),(0x202953,48,54),(0x3fea6,51,58),(0xeb2dd,52,57),(18248,53,54),(0x5fb4b,53,55),(0x2d4167,54,57),(0x3f0f5f,55,57),(0x193c61,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2989,![1,0,2,0,-2,1,1,-3,1,4,-4,4,2]),(0x36ea4,![2,0,2,0,-3,-3,-1,2,-4,0,3,2,1]),(186,![10,0,31,0,-22,10,40,-37,10,28,-38,12,6]),(4110,![4,0,-8,0,-40,4,13,27,4,18,16,-9,-13])]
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
theorem conclusion : AffineWireTree.Solves t1031 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1031

namespace W113Vega13.C08.N1032
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1032.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3f71fd42db88122,0x2000100111100,[.raw 2 0x3fdf55f 14 0x130020139013601330131012c0a]⟩,⟨2,0x1e71fd40c53de9e,0x2000100111110,[.raw 2 0x3fdf557 16 0x1300201040139013601330132012c0a]⟩,⟨2,0x2412adf797e1cc6,0x1002010110100,[.raw 2 0x1ff75df 6 0x13802013902]⟩,⟨2,0x7975b27752e608,0x1000210101100,[.raw 2 0x1ff775f 26 0x13702012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x118ecb718d1067a,0x1000210101110,[.raw 2 0x1ff7757 30 0x1370201044b391937193632331932192e192c042b0426281d0a1b019617]⟩,⟨2,0xa1ecbe2c773ba6,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x15fe321ed0352e8,0x1020010000111,[.raw 2 0x1ff7fd5 35 0x12c021939028e3601c32f0426322314200a1e018a1d321c141a0a140a111e1003a41b]⟩,⟨2,0x44e3732fdf10ae,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,0x3ee7469f9c73ca,0x210100101110,[.raw 2 0x3ddf757 8 0x12f020104013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1032.length) := [(0x3f0892020a5bd2,1,40),(0xa3e6c25cabd3ae,1,41),(0x2b3ba6f835c633c,3,13),(0x421df612fd00c88,3,16),(0x25818c2fe140fe4,3,40),(0x8a7963af70f320,3,41),(0x19ca12fd7b302cac,14,35),(0x27799be296187bc,14,50),(0x158713fef5b5366,16,47),(0x2e71235b7a43b0,17,25),(0x2e9be5cd84fae4,17,35),(0x808e255aa59d42,17,46),(0x3f690e12b746692,17,55),(0x3ef454963dfe00,18,35),(0x4c117b739487af6,20,51),(0x3aa2ddc38f9c780,20,54),(0x220122064e71888,21,55),(0x3b21d2c62fc588,24,25),(0xddddbb64d0684,24,43),(0xab44e9c26330a02,24,51),(0x5439a90fff91e10,24,54),(0xc4528b1f9f295b6,24,55),(0x7b5b41baee912d2,24,57),(0x298d3f15f0174c,25,27),(0x15a640c7c0d68c4,25,32),(0x20b92d8bfa5f9f0,25,39),(0x5a767734d5220e,25,43),(0x1713c0ba5daf5a2,25,48),(0x1af59925c047ce0,25,55),(0x2ce259046aa1816,25,56),(0x4da817d9a2f1444,26,55),(0x3c556a469fb6954,26,57),(0x808e255aa59d42,27,46),(0x58148b04c3a1e2c,27,51),(0x3011cfb7dadcc3c,27,54),(0x904668dbd68b1b8,27,57),(0x290a0bb3f8a5d12,28,54),(0x23342b3e6341338,29,39),(0xfb85e9d1ed661e,29,43),(0x3d00afe18bcdb22,29,45),(0x3949cdacd7e9b18,29,51),(0x1fd2bfdc7b7ce20,29,54),(0xddddbb64d0684,30,43),(0x495559d4476a2ac,30,51),(0x687643fa7115f48,30,54),(0x41cc9de4b8941b2,30,55),(0x380f4ac18644320,31,44),(0xa19c48cbc6a7166,32,51),(0x181f97713d92b44,32,54),(0x639982c6319cff0,32,55),(0xc066532fc16c8e8,32,57),(0xc64c295e9a70e6,33,51),(0xe46ab67e085b04,33,54),(0x6c94824e57e9858,33,55),(0x199cc0acfded6f4,35,40),(0x470c53149faca8,35,42),(0x6629bf836cdf0e,38,54),(0x41f519cdbc070,39,43),(0x550abf6564b9521,39,57),(0x6ba7fab280157,40,43),(0x327ebd71bd9d3,41,43),(0x44faeffe2e5c33,41,47),(0xe11de8bfe1260f,42,55),(0x314797e33e578,43,43),(0x493bb07c8bd911,43,45),(0x2473c1681d78bf2,43,47),(0x27cc114455c91a,43,51),(0x16eb1ea8db9bfc9,43,54),(0x16ccda2000f204d,43,55),(0x8c263ae3cfaa7d0,44,44),(0xda546511283e35,44,50),(0x8c263ae3cfaa7d0,44,53),(0x1c8cc31b4ef311c,46,57),(0x141635d629e0925,48,49),(0x587013f05ea3491,48,55),(0x15c621f37fdbfe5,53,57)]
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
theorem conclusion : AffineWireTree.Solves t1032 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1032

namespace W113Vega13.C08.N1033
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1033
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1033.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x12c5bca98d406aed52d8c,0x2000100111100,[.raw 2 0x3fdf55f 16 0x130020138013601330131012c02090c]⟩,⟨2,0x405f09501bd756eb9654,0x1001200111100,[.raw 2 0x1f7f55f 8 0x130020904013402]⟩,⟨2,0x27af08f028a263a291a,0x1001010121100,[.raw 2 0x1f7775f 31 0x1350219380f360534143314311e30142c012b02200a1e141d0219040d3c1b]⟩,⟨2,0x801755e9b4c1b8fef4ce,0x1001010121110,[.raw 2 0x1f77757 32 0x1350201047d386437643619347d337d32192d7d2c062b012632205a1d029319]⟩,⟨2,0x57b7c4ab31697c0b1314,0x1001010110102,[.raw 2 0x1f775df 11 0x1935012b012a1907013802]⟩,⟨2,0xd94c0ac942ae2e6a1e4,0x2101101110000,[.raw 2 0x375d5ff 14 0x1330131012d0601380135012c06]⟩,⟨2,0x9841d50bdc6e15d59f42,0x110101001012,[.raw 2 0x35ddf77 11 0x138021935012b012a1907]⟩,⟨2,0x128d520fb4155149dfb0,0x110101020001,[.raw 2 0x35ddffd 32 0x7d386437643619347d337d32192d7d2c062b012632205a1d0293190135020104]⟩,⟨2,0x1cc0fadfdbbf9c291e78,0x110101020011,[.raw 2 0x35ddff5 31 0x19380f360534143314311e30142c012b02200a1e141d0219040d3c1b013502]⟩,⟨2,0x308077d8e8e287b8548,0x110121000011,[.raw 2 0x35ddff5 6 0x13402013502]⟩,⟨2,0x11f38219a7793871dc3a,0x110201010001,[.raw 2 0x35fddfd 34 0x7d386437643619347d337d32192d7d2c062b012632205a1d02931901370209020106]⟩,⟨2,0x3bab49ac490ae522a4c8,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913013702]⟩,⟨2,0x7eb95bae225a80b0e8d6,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x5527d8f1bf613f39c54,0x2010010001111,[.raw 2 0x3df7f55 14 0x1380135012c0601330131012d06]⟩,⟨2,0x18acf8e0da662be07b02,0x1000210101100,[.raw 2 0x1ff775f 23 0x1370201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x1297dbb6610e60749ba2,0x1000100211100,[.raw 2 0x1fdfd5f 10 0x1300201340223020906]⟩,⟨2,0x13d500ea0acb8d614ba8,0x120101010001,[.raw 2 0x37dddfd 38 0x7d386437643619347d337d32192d7d2c062b012632205a1d0293190136012f012c020902010a]⟩,⟨2,0x35d59198137b6a914974,0x1021010000111,[.raw 2 0x1f77fd5 28 0x12c02090401963802ac367d33192f062b012946203c1d3c1002c513]⟩,⟨2,0x3ca81557da526c92a05a,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,0x13d3a7b724e95e0ed6e,0x1001011210001,[.raw 2 0x1f75dfd 13 0x1936012b012a1907012f020104]⟩,⟨2,0x359c93afb91c1df45378,0x120101111000,[.raw 2 0x37dd57f 28 0x1963802ac367d33192f062b012946203c1d3c1002c513012c020904]⟩,⟨2,0x9406cbc5468ef89012e,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0xdcd70d714bd6cbe70f6,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0xd01bc1b9519e93f0718,0x1001211010011,[.raw 2 0x1f75df5 21 0x5370531052d052c021f041d021902180a11012f02]⟩,⟨2,0xf55636cc3227cfadd4,0x120101110000,[.raw 2 0x37dd5ff 37 0x19384b360534503314311e30142c012b02200a1e141d0219040d3c1b01380135012c020908]⟩,⟨2,0xc53a321361b42d884e0,0x2110011000001,[.raw 2 0x35f5ffd 18 0x138013601330132012c0a01300209020106]⟩,⟨2,0x1718be5db00243abfd10,0x110101200001,[.raw 2 0x35ddffd 35 0x1c83819371936323402de3301c82e012b06283223321f0a1b321902f7190135020104]⟩,⟨2,0x2aada75a8adda2d38878,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,0x6b110607bbac2d5c9b8e,0x110100200100,[.raw 2 0x35dffdf 27 0x13302193823360821081e121a12190417041604140812080d5a17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1033.length) := [(0x579068d7e6d566b9fcf8,1,42),(0x5898a7d6c83fab660742,3,40),(0x63d1fd12e590800593ee,3,41),(0x1e67da2252419ee70800,13,43),(0xd30562b49d979570688a,13,50),(0x10078f8d1472a7b6d2cd0,14,14),(0x148b9164c791c765fca0,14,16),(0x7dab5fe6d846c287a1f8,14,44),(0x4af66a50513bef1dab64,16,47),(0xa8da93145c992f9ff754,16,49),(0x1b78fda228ac460962e,16,53),(0x403824f8a0cf8e510934,17,17),(0x7984cea7fd2f70e935c4,17,25),(0x78696c93e4ab4bb5ca3a,17,48),(0xf0106372622fac66d2d4,17,49),(0x42fa9145736ef4296590,17,55),(0x471f0fa4686565eef4d8,20,51),(0x526d007b351ab9d59b2c,21,25),(0x18c8975e48fe5e53e8e3e,22,44),(0x67bc782963efc02587d8,24,24),(0x9a7eac7de7b1dc3f9fe4,24,25),(0x208e55bae5103adbd84bc,24,55),(0x7ab42f7d48c7e5ab9b00,25,25),(0xc919051bc99c0e62bc14,25,27),(0x570cdc32c100c79f3214,25,33),(0x14f9ccb372b4004218f54,26,35),(0xb67bca9b4ebeec4ce3d8,26,49),(0xa197175eae75b5544a42,26,50),(0x284ae4f6db3275bf6720,27,39),(0x3bdf4b6bf1a779889aac,27,51),(0x6e8434cdbd8c00e6069c,27,54),(0xfc6697bb8e140f0b3246,27,56),(0xa8b0851a46e222063f94,29,29),(0x469896103f25f30fc26,29,43),(0xe3aee2d0334cb59e96ea,29,45),(0x3dcd09b0866bbda950,30,30),(0x9141143ffe49b3014380,30,47),(0x68565d434caa5e0bf838,31,47),(0x66b3bd1e2a2f42d382e,31,56),(0xf7b5c8255f6b896e803a,32,55),(0x195c2e05964897f9e6f1e,33,51),(0x2987f4e76441680434694,33,55),(0x204f02aa59e2dd08b4fee,33,56),(0x217fff76da170dd6b58a,34,43),(0x6370720d71e7ddb9c58c,38,51),(0x3a21e348ee415b916b81,38,54),(0x6080a1f8001beb0a6351,38,56),(0x129f58e08d31a4ccd78,40,43),(0x2b4d39e50b064ee8642,40,47),(0x303387d8b724658ede6,40,54),(0xc4b0e1df48b1251dc12,40,56),(0x7c6ae2aa7f531019e1d,41,47),(0x10c61c716908eb62e357,41,53),(0x88322e1023da2b622b28,42,51),(0x7318297fc2f7c2455022,42,54),(0x719405102e63e9be7d5,42,56),(0x7005a26a725af00ec0f,43,44),(0x2047171be0c673422507,43,45),(0x27251ed1f3322288af7a,43,46),(0x1c69ca44b7e7c4aa6c4f,43,50),(0xac34d015ce12144d1a5a,43,51),(0x62959ad0471cc23890d0,43,54),(0x789da36a3e2ffe942dee,43,56)]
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
theorem conclusion : AffineWireTree.Solves t1033 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1033

namespace W113Vega13.C08.N1034
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1034
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1034.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1bdb9,0x1000100121100,[.raw 2 0x1fdf75f 10 0x1300201370135013406]⟩,⟨2,54637,0x2001101111000,[.raw 2 0x3f5d57f 10 0x12d020131012f012c06]⟩,⟨2,0x1acbf,0x1001010121100,[.raw 2 0x1f7775f 10 0x1350201370134013006]⟩,⟨2,88091,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x12e020131012f012706]⟩,⟨2,32953,0x1101001210001,[.raw 2 0x177ddfd 10 0x131012f012e06012702]⟩,⟨2,0x2ff13,0x110101020011,[.raw 2 0x35ddff5 10 0x1370134013006013502]⟩,⟨2,27823,0x110121000011,[.raw 2 0x35ddff5 6 0x13402013502]⟩,⟨2,94665,0x2010010000111,[.raw 2 0x3df7fd5 10 0x12c020131012f012d06]⟩,⟨2,51483,0x2110010000111,[.raw 2 0x35f7fd5 10 0x131012f012c06012d02]⟩,⟨2,68092,0x1020110101100,[.raw 2 0x1fd775f 27 0x1e360534193319300a2f052d232c01280a1f02180a143c17013702]⟩,⟨2,36483,0x121101110000,[.raw 2 0x375d5ff 35 0x19377d36193501af33012904260a200a1e501d141c14190a140a1302931b012c020304]⟩,⟨2,46198,0x110110200100,[.raw 2 0x35d7fdf 14 0x1350134013306012e0203020106]⟩,⟨2,56559,0x110110201100,[.raw 2 0x35d7f5f 12 0x1350134012f06012e020104]⟩,⟨2,22781,0x1000200111100,[.raw 2 0x1fff55f 8 0x130020134020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1034.length) := [(4372,0,0),(9761,0,1),(9198,0,2),(10305,0,3),(9818,0,4),(9190,0,5),(10785,0,6),(9910,0,7),(10554,0,8),(8963,0,9),(10707,0,10),(8785,0,11),(9222,0,12),(5328,1,1),(10095,1,2),(9179,1,3),(9501,1,4),(10231,1,5),(9248,1,6),(9595,1,7),(9355,1,8),(10430,1,9),(9150,1,10),(10156,1,11),(16813,1,12),(0x3e1ee,1,14),(0xcdc5c,1,44),(0x30e36,1,45),(0x17c878,1,50),(0x109f4b,1,52),(0x59cae,1,55),(4006,2,2),(9712,2,3),(9844,2,4),(9644,2,5),(9361,2,6),(10176,2,7),(10364,2,8),(9395,2,9),(10973,2,10),(9051,2,11),(9236,2,12),(4281,3,3),(9663,3,4),(9383,3,5),(9645,3,6),(9942,3,7),(9189,3,8),(9467,3,9),(9827,3,10),(9621,3,11),(9951,3,12),(0x18a90b,3,30),(0x2494e,3,32),(0x1f44cb,3,35),(63242,3,43),(0x9347a8,3,44),(0x64473d,3,50),(0x18dd66,3,51),(0x131bf1,3,52),(0x275d6,3,55),(4737,4,4),(9466,4,5),(9779,4,6),(10048,4,7),(9642,4,8),(9542,4,9),(9699,4,10),(9897,4,11),(9756,4,12),(4675,5,5),(10415,5,6),(10102,5,7),(10026,5,8),(9419,5,9),(10229,5,10),(9407,5,11),(9450,5,12),(3939,6,6),(9527,6,7),(8989,6,8),(10474,6,9),(8904,6,10),(10620,6,11),(10161,6,12),(4389,7,7),(9482,7,8),(9997,7,9),(9175,7,10),(9625,7,11),(9896,7,12),(4439,8,8),(10227,8,9),(8705,8,10),(10371,8,11),(10192,8,12),(4682,9,9),(10448,9,10),(9126,9,11),(9347,9,12),(13215,9,14),(0x1d20e7,9,35),(0x54445,9,55),(4028,10,10),(10818,10,11),(10339,10,12),(4222,11,11),(9281,11,12),(0x24d563,11,44),(4680,12,12),(0x43ce5,13,47),(6050,14,43),(92366,14,53),(0x5cd16,16,51),(0x21d2e,17,51),(0x196f6,18,54),(0x3ee00,19,54),(11300,20,31),(0x60037,20,51),(42486,24,31),(83650,24,35),(0x6e361,24,51),(0x9de4c,24,54),(22943,25,54),(0x1c911,26,54),(14056,27,47),(0x64a7c,27,54),(38761,29,29),(68670,29,50),(0x34978,29,51),(42079,29,52),(0x28f1b,29,55),(0x78f2b,31,45),(0x8f545,31,51),(0x30fa4,31,54),(0x1eb1f,33,51),(0x3ae02,34,44),(76793,35,44),(0x83170,35,48),(0xa82f9,39,44),(7127,42,54),(4130,43,44),(47293,43,45),(37613,43,47),(23443,43,50),(0x955eb,44,44),(0x8d153,44,52),(0x7723e,44,55),(0x9064a,46,50),(0x5a56e,46,53),(0x84fd0,47,49),(0x9c223,47,50),(0xf6d37,47,51),(0xac8bc,47,52),(0x3dd11,47,55),(0x5d30c,52,54),(0x279a26,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(66,![9,-1,-40,0,2,8,-36,11,2,5,14,4,-2]),(230,![30,-15,25,0,-3,14,-30,-7,-26,21,-40,35,17]),(61372,![1,2,-2,0,1,3,1,-4,0,-1,-1,-1,0]),(635,![14,22,-16,0,9,32,9,-40,-2,-5,-12,-12,-4]),(78977,![1,0,-4,0,-1,1,0,1,1,0,3,-4,-3]),(77484,![1,1,-2,1,2,1,-4,2,-3,-1,1,3,-1]),(555,![13,-3,3,-11,19,16,-17,-40,-13,10,-7,-19,9]),(60329,![2,2,-2,0,0,-3,2,-4,1,0,3,3,-2]),(23,![13,-40,-3,13,7,-11,-1,1,-3,-14,1,0,4]),(12455,![13,-4,1,-40,-7,-9,1,14,-15,-4,5,-1,7])]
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
theorem conclusion : AffineWireTree.Solves t1034 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1034

namespace W113Vega13.C08.N1041
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1041.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x198b63de19e32,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13702013c0209020306]⟩,⟨2,0x22d98292aeebe,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13002013c020904]⟩,⟨2,0xc2c3b74b95b2,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013c02]⟩,⟨2,0x4f4656ad50be,0x1001010120100,[.raw 2 0x1f777df 27 0x13902053b053a0a34052d052c0a2302210220061d28030a011417]⟩,⟨2,0x59c5cb211dca,0x1001010121100,[.raw 2 0x1f7775f 25 0x13502053b053a0a34052d052c0a2302210220061d0a011415]⟩,⟨2,0x12724e631f3c,0x1000010121100,[.raw 2 0x1ff775f 26 0x13b02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x85bad2a49838,0x1101021010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x69ac3b670474,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,0x2e546af8911c,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,0x258833cfa1b8,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x12e020131012f012706]⟩,⟨2,0x98a033767dd8,0x110101020011,[.raw 2 0x35ddff5 25 0x53b053a0a34052d052c0a2302210220061d0a011415013502]⟩,⟨2,0x27fdaea433b8,0x110101021011,[.raw 2 0x35ddf75 27 0x53b053a0a34052d052c0a2302210220061d28030a011417013902]⟩,⟨2,0xb1eb5451fcd2,0x110100200100,[.raw 2 0x35dffdf 29 0x13302322d01280a210a1f141e1e1a3e190a160a12140d01d20301cd17]⟩,⟨2,0x39b1ee603d1e,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,0x8bd86ff05522,0x110110200100,[.raw 2 0x35d7fdf 12 0x133020704012e0203020106]⟩,⟨2,0xe3c7d964d674,0x110012000111,[.raw 2 0x35f7fd5 6 0x13c02012d02]⟩,⟨2,0x39f0be42322a,0x2110010000111,[.raw 2 0x35f7fd5 10 0x131012f012c06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1041.length) := [(0xce94ebd86f4dc,1,1),(0x2e1649fe1ef28,1,17),(0x2076cda5b1b34,1,29),(0x9bf8923af4374,1,45),(0x7a926c3858424,3,18),(0x16e5f550d21bc,3,19),(0x36a839f1731f4,3,21),(0x16f352657742c,3,33),(0x100fb56847f72,3,41),(0x5f5869aaf788,3,43),(0x6173054f86104,3,55),(0x18f30a1d90b0e,3,58),(0x187b32a111348,9,24),(0x9a78a0913c31c,9,25),(0x8a84a00e38f0,9,40),(0xec18eb927fe0,13,29),(0x9c94d44b80a9c,13,35),(0x525cbd9246bf0,13,44),(0x4c187a6ab0560,13,47),(0x137bb3663484,14,14),(0x522f5a98c7bcc,14,35),(0x12435684a1ace,14,54),(0x13baca096d2a8,14,58),(0x1e721eca8a1f0,16,47),(0x29575f09733b4,19,35),(0xa1719853f688,20,29),(0x48f85e707160,20,57),(0x2d1fc4d308aa4,20,59),(0x101b596429074,24,24),(0x15327aaa0520,24,51),(0x15490f21db67c,25,25),(0xaa66deafccbc,25,27),(0x3a5b9175c250,25,43),(0x18410eaaf368a,25,52),(0x19f9ad5dc8604,27,51),(0x2cfc27914466,27,52),(0x3a73dc143b5bc,28,51),(0x1e70496b75c2c,29,29),(0x2e71a50d27130,29,35),(0x24d3cd68f38ee,29,39),(0x35ea4bc780164,29,44),(0x1548e3ac543b50,29,45),(0x3c313fa77127e,29,51),(0x133934115cb7d2,29,58),(0x7f6229e6a5752,29,59),(0x3267cac3e1726,30,51),(0x184aaa243688,31,31),(0xeac39ea55c42,31,46),(0x44cd06d15aebc,35,44),(0xc4447f215d5ee,35,45),(0x2c386736daab68,35,48),(0x2a2180199d64,35,55),(0x61803cf41f136,35,58),(0x8da1cf323add2,39,39),(0x1f33cedc0a0,39,40),(0x757e9415df1c,39,43),(0x103e59b5a5f2a,39,45),(0x6e8f5c4fda12,43,45),(0x81e9b75536a6,43,47),(0x458174e8f64e,43,52),(0x4dd604336120f,44,53),(0x2527daa1a3f16,44,58),(0x55564fd38e76e,44,59),(0x48baac7f310d6,45,45),(0x252ca9210ebbe7,45,59),(0x669be3e11567c,46,50),(0x4feeaef98c2ad,46,56),(0x20c3e25dee66e,47,55),(0x3ca7ebb123a92,47,58),(0x9ee9f746c0ef1,51,57),(0x1ec442789fb8f,53,58),(0x3edd791befbd6,54,58),(0x2262c24dba3bc,56,60),(0x2a52a401fb36f6,58,59),(0xe849137554bc7,59,59)]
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
theorem conclusion : AffineWireTree.Solves t1041 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1041

namespace W113Vega13.C08.N1042
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1042.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x2ca6cca0b5c76e853bc,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13c021937012b012a141f0a1e0a1b0a0d4b0f]⟩,⟨2,0x1d1b8b7ab4c0d7e921c,0x2001100111000,[.raw 2 0x3f5f57f 27 0x13c02053b0a3a052e052d0a2c0a230221021f061e080e020d1917]⟩,⟨2,0x28aebd1cb04c66d80d6,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13c02492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0xe08a6223ab65554826,0x1001010120100,[.raw 2 0x1f777df 27 0x13902053b053a0a34052d052c0a2302210220061d28030a011417]⟩,⟨2,0x2c05c91f4bc3054c5c,0x1001010121100,[.raw 2 0x1f7775f 25 0x13502053b053a0a34052d052c0a2302210220061d0a011415]⟩,⟨2,0xf66f29b45315413f06,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x12e020131012f012706]⟩,⟨2,0x299844b783ea74d6bb6,0x1000200110100,[.raw 2 0x1fff5df 10 0x1370201340209020306]⟩,⟨2,0x4a7b2832606d41f626e,0x1001020110100,[.raw 2 0x1f7f5df 8 0x139020134020304]⟩,⟨2,0x11ab26bb7a6ed525e2a,0x1000010121100,[.raw 2 0x1ff775f 26 0x13b02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x19e2476d2f218b18d6,0x1101000210001,[.raw 2 0x177fdfd 14 0x13c013601320223080127020604]⟩,⟨2,0x156d046a0810fddf874,0x1101001210001,[.raw 2 0x177ddfd 25 0xa3a05330f320f2e3c23041d021306120411040e3715012702]⟩,⟨2,0xd2be97e5a0f55a5616,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,0x10cd6c295e627554396,0x1201011011011,[.raw 2 0x1f75d75 8 0x131020304013302]⟩,⟨2,0xabc28d378fcc79e9e2,0x2101101110000,[.raw 2 0x375d5ff 12 0x1330131012d06012c020304]⟩,⟨2,0x12af6b619c20d97b0dc,0x1001001110002,[.raw 2 0x1f7d5ff 10 0x12e0201360207020306]⟩,⟨2,0x3715d402042b17bbe0,0x110101021011,[.raw 2 0x35ddf75 27 0x53b053a0a34052d052c0a2302210220061d28030a011417013902]⟩,⟨2,0x9225039222b209ddea,0x2110011000101,[.raw 2 0x35f5fdd 14 0x132012f012c020608013c020104]⟩,⟨2,0x1ffba0efa5ee8d82f1e,0x110011020111,[.raw 2 0x35f5fd5 21 0xf3b0539012b02210a1e061d080e020d1911013c02]⟩,⟨2,0x31dae04e151a265cb2,0x10110201110,[.raw 2 0x3dd7f57 25 0x127020a3a05330f320f2e3c23041d021306120411040e3715]⟩,⟨2,0x1c446af4adf7d01da,0x210100100100,[.raw 2 0x3ddf7df 8 0x133020131020304]⟩,⟨2,0x2a9f0b2a91bd6ed22f4,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,0x154baf5741a51b575a0,0x110100200100,[.raw 2 0x35dffdf 29 0x13302322d01280a210a1f141e1e1a3e190a160a12140d01d20301cd17]⟩,⟨2,0x1cbd4e2db60b3adce,0x1000010211100,[.raw 2 0x1ff7d5f 17 0x13b02053c0a2f021f021d0419020e050d]⟩,⟨2,0x27887383e72e210308,0x2001100111010,[.raw 2 0x3f5f577 14 0x13c0201040132012f012c020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1042.length) := [(0x1243bc95ebf68d10d68,3,40),(0x261f5293f777076c262,3,41),(0x6fbae0dba1c2c45899c,13,14),(0x34571b7299f31773c4c,13,29),(0x17520838551ccace050,13,44),(0x27cdba2d979fa267cb2,13,47),(0x4cd5f2c924889bb2ad0,13,53),(0x877fae4d1edffe706c,14,22),(0x4785a69327b4cc03c4,14,26),(0x1f89ed0b1c8eafc40e,14,43),(0x1ead3b83d2dc108f3be,14,59),(0x2e0fb9ab67cba59cf56,15,44),(0x2d759c686d632ef64f4,15,59),(0xbc66c74ea9df33244fa,16,54),(0xabcc40ffb46e5dcb53c,16,59),(0x23b070c433e59773bc,17,17),(0x1e8d876851ccadd460e,17,46),(0x5ccaadb7f70d4a60dc0,17,58),(0xaa5fd7bff3323426934,19,35),(0x218127f01ba09b425d8,19,60),(0x890630dcb1c2cc5650,20,29),(0x2ea6366bcdeb8df4a8e,22,44),(0x7cb180c48f8b3c6fdfe,22,59),(0x21240c77926c587e984,24,25),(0x1b9d101656f00d75ec0,25,25),(0x4446ba59c01b9958d44,25,27),(0x3503e25e2d29f720b44,26,44),(0x39a1c2d68656703381c,26,46),(0x31c0a1af174c4d7a6ea,26,59),(0x399b6b88398db301fb6,26,60),(0x296000d5a5fc232b6c2,27,39),(0x93108457061a53e5cd4,27,51),(0xcf81c75e5d194544dee,27,52),(0x84dcfeb3eb2a704b88,27,60),(0x297d1457c2a4357840,29,29),(0x2eb64dd831c54645bb8,29,32),(0x2f23e1fecd25f14d1e,29,41),(0x3dd3caabac729287b98,29,44),(0x5c3b87ef871a52689e,29,45),(0x1c2a3741b1cbf7d36d4,30,31),(0x78fa50f0d38f762844,30,45),(0x2255a8ff8026e6ae278,31,31),(0x5fdc83c65d4dd3286c,32,33),(0x4a05e50f761925ef62,32,44),(0x100999660117e7c4818,33,33),(0x1713be4e023cfff948fc,33,35),(0x174b540cd9d1b16732a,33,45),(0x5aa071528fecf3a9036,33,46),(0x52f23aef4380247ffce,33,58),(0x1969d6441b7e07e2a6e,35,38),(0xc89eca2a83f41e3d12,35,41),(0x2b65d146e261878c030,35,42),(0x1879cecd32179bdabbe,35,43),(0x3b943cfaffacb6e0e,38,44),(0x12702fb8df34edcb0d,38,47),(0xdbead863b407693213,38,51),(0x9bea5d5c79df6ac37e,38,59),(0x7f1d8c3fbd9d7fdd2d,38,60),(0x62a3562509c6fb4da3d,39,39),(0x962f1801ec00115b0,41,47),(0x2373ceffd7666a90823,41,60),(0xae6ba73f5112ddea45,43,44),(0x607d31ce780042317c,43,45),(0x165f91108c245b8b81,43,47),(0x10d5d710f102bf076bc,43,50),(0x8ee8f542f5bef682aa,43,51),(0x18e7ac843699167c76f,43,52),(0x18ffa3bf66b68249356,43,60)]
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
theorem conclusion : AffineWireTree.Solves t1042 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1042

namespace W113Vega13.C08.N1044
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1044
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1044.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,52262,0x1000100120100,[.raw 2 0x1fdf7df 10 0x13702013c0207020306]⟩,⟨2,0x2f799,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002013c020704]⟩,⟨2,77585,0x1000200111100,[.raw 2 0x1fff55f 8 0x13002013b020704]⟩,⟨2,99627,0x1001010120100,[.raw 2 0x1f777df 28 0x13902413c283a19342d2d142c012b14270a21101e02100182035a17]⟩,⟨2,72051,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,32764,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,6354,0x1001020110100,[.raw 2 0x1f7f5df 8 0x139020134020304]⟩,⟨2,26312,0x1101001210001,[.raw 2 0x177ddfd 25 0x53c053a05330a320a2e1e23021304120211020e2315012702]⟩,⟨2,37820,0x110101020011,[.raw 2 0x35ddff5 29 0x193c193a0534192d192c012b02210220121e0c1d021902103c19013502]⟩,⟨2,72009,0x121001010011,[.raw 2 0x377ddf5 12 0x13c02012f012d012c020708]⟩,⟨2,35316,0x110101001211,[.raw 2 0x35ddf75 10 0x1360206020306013902]⟩,⟨2,27514,0x2110010000111,[.raw 2 0x35f7fd5 10 0x131012f012c06012d02]⟩,⟨2,93460,0x2101101110000,[.raw 2 0x375d5ff 12 0x1330131012d06012c020304]⟩,⟨2,53622,0x110110200110,[.raw 2 0x35d7fd7 12 0x1330131012706012e020304]⟩,⟨2,98782,0x110110001112,[.raw 2 0x35d7f57 10 0x1360207020306012e02]⟩,⟨2,20064,0x110210000111,[.raw 2 0x35f7fd5 8 0x136020704012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1044.length) := [(16271,0,0),(32504,0,1),(32491,0,2),(32613,0,3),(32572,0,4),(32592,0,5),(32492,0,6),(32665,0,7),(32568,0,8),(32651,0,9),(32726,0,10),(32505,0,11),(32529,0,12),(16329,1,1),(32811,1,2),(32570,1,3),(32494,1,4),(32560,1,5),(32750,1,6),(32395,1,7),(32578,1,8),(32523,1,9),(32338,1,10),(32695,1,11),(32727,1,12),(16414,2,2),(32550,2,3),(32625,2,4),(32442,2,5),(32671,2,6),(32224,2,7),(32458,2,8),(32446,2,9),(32379,2,10),(32764,2,11),(32810,2,12),(16262,3,3),(32596,3,4),(32562,3,5),(32569,3,6),(32544,3,7),(32550,3,8),(32544,3,9),(32551,3,10),(32572,3,11),(32554,3,12),(0x87e35,3,15),(0x2364b,3,16),(0x11ad9a,3,44),(0x377e4,3,49),(0x33b49,3,58),(16280,4,4),(32636,4,5),(32656,4,6),(32625,4,7),(32572,4,8),(32663,4,9),(32472,4,10),(32529,4,11),(32517,4,12),(16263,5,5),(32446,5,6),(32581,5,7),(32552,5,8),(32549,5,9),(32710,5,10),(32555,5,11),(32525,5,12),(16241,6,6),(32381,6,7),(32458,6,8),(32521,6,9),(32656,6,10),(32719,6,11),(32767,6,12),(16376,7,7),(32649,7,8),(32612,7,9),(32787,7,10),(32464,7,11),(32406,7,12),(16257,8,8),(32575,8,9),(32710,8,10),(32523,8,11),(32587,8,12),(16308,9,9),(32607,9,10),(32528,9,11),(32520,9,12),(16284,10,10),(32411,10,11),(32317,10,12),(16334,11,11),(32710,11,12),(16348,12,12),(0xdaac9,13,35),(0x25928,13,60),(6098,14,44),(5513,14,53),(0x55e2e,16,35),(0x42b31,17,45),(85114,17,51),(0x59430,22,35),(6080,24,51),(0x47450,25,35),(0x47286,26,35),(0x2e0d6,29,35),(32440,30,47),(14419,30,51),(85237,30,58),(0x584d2,30,59),(0x1ecb1,31,45),(82292,31,47),(0x2b788,31,56),(0x21b34,31,58),(0x57b83,32,51),(54376,32,58),(0x42c22,33,35),(0x66fdd,33,47),(2724,35,41),(23042,35,43),(0x11bf47,35,44),(0x7f2ac,35,45),(0xc5159,35,58),(0xb593e,35,60),(0x9466e,39,59),(8296,40,60),(50920,43,45),(14054,43,50),(739,43,52),(10989,43,56),(4573,43,58),(27626,43,59),(0x82ea1,44,44),(0xdba95,44,53),(0xcacbd,44,54),(0x60ada,44,56),(0x4f9cd,44,58),(0x236cd,45,54),(0xb167b,45,60),(46344,46,56),(0x3d443,46,57),(0xf52a1,47,53),(0x1cb7b,47,54),(17041,47,56),(0xb5adb,47,58),(71255,48,50),(0x2c0c5,50,54),(0x7749f,50,55),(40375,50,56),(0x3792e,50,58),(0x8b535,51,51),(0x1f5bc,51,55),(0x13e6e0,51,56),(59520,51,57),(0x11d49e,52,60),(0x89fe8,56,57),(93712,57,57),(0x352eb,57,59),(0x5622b,58,58),(0x1521ff,58,60),(0x12b0f2,59,60),(21579,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(914,![15,-28,-40,0,1,10,-19,34,10,9,27,-24,-29]),(467,![14,-16,14,0,-23,21,40,14,21,2,-39,-8,-22])]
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
theorem conclusion : AffineWireTree.Solves t1044 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1044

namespace W113Vega13.C08.N1045
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1045
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1045.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,55846,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,77647,0x1000200111100,[.raw 2 0x1fff55f 8 0x13002013b020704]⟩,⟨2,0x28f1f,0x1000200110100,[.raw 2 0x1fff5df 10 0x13702013b0207020306]⟩,⟨2,0x18daa,0x1001010120100,[.raw 2 0x1f777df 21 0x13902053a0534052c0420041d021928030a010f11]⟩,⟨2,67930,0x1001010121100,[.raw 2 0x1f7775f 21 0x13502053a0534052c0420041d02190a030a010f11]⟩,⟨2,41610,0x1001010110200,[.raw 2 0x1f775ff 10 0x1390201360206020306]⟩,⟨2,4100,0x1001010111200,[.raw 2 0x1f7757f 8 0x135020136020604]⟩,⟨2,74476,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013c02]⟩,⟨2,73176,0x110201010011,[.raw 2 0x35fddf5 25 0x53a0534052c0420041d02190a030a010f11013c013b013506]⟩,⟨2,43714,0x2001101111000,[.raw 2 0x3f5d57f 10 0x12d020131012f012c06]⟩,⟨2,79409,0x1000210101100,[.raw 2 0x1ff775f 26 0x13c02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,57345,0x2101101110000,[.raw 2 0x375d5ff 12 0x1330131012d06012c020304]⟩,⟨2,44717,0x110110200100,[.raw 2 0x35d7fdf 12 0x133020704012e0203020106]⟩,⟨2,38192,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,12730,0x110110201110,[.raw 2 0x35d7f57 10 0x131012f012706012e02]⟩,⟨2,4576,0x110210000111,[.raw 2 0x35f7fd5 8 0x136020704012d02]⟩,⟨2,55019,0x2110010000111,[.raw 2 0x35f7fd5 10 0x131012f012c06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1045.length) := [(11594,0,0),(22502,0,1),(22481,0,2),(23031,0,3),(23194,0,4),(23055,0,5),(23029,0,6),(23056,0,7),(23103,0,8),(23099,0,9),(23023,0,10),(23007,0,11),(22995,0,12),(11594,1,1),(23229,1,2),(23051,1,3),(22582,1,4),(23027,1,5),(23097,1,6),(22966,1,7),(23035,1,8),(22999,1,9),(23007,1,10),(23049,1,11),(23123,1,12),(0x16965c,1,45),(0x18d6a1,1,58),(0x43a246,1,59),(0x1d1913,1,60),(11654,2,2),(23056,2,3),(22515,2,4),(23035,2,5),(23132,2,6),(22945,2,7),(23023,2,8),(22952,2,9),(23044,2,10),(23088,2,11),(23166,2,12),(0xe91de,2,35),(11457,3,3),(23013,3,4),(22911,3,5),(22912,3,6),(22909,3,7),(22899,3,8),(22922,3,9),(22906,3,10),(22904,3,11),(22904,3,12),(61292,3,32),(0x738f2,3,33),(50324,3,43),(0xab319,3,44),(0x2c7cf6,3,52),(0x160757,3,58),(11575,4,4),(23028,4,5),(23061,4,6),(23058,4,7),(23052,4,8),(23073,4,9),(23057,4,10),(23033,4,11),(23031,4,12),(0x33ab61,4,35),(11460,5,5),(22876,5,6),(22959,5,7),(22901,5,8),(22925,5,9),(22886,5,10),(22869,5,11),(22872,5,12),(11498,6,6),(22787,6,7),(22846,6,8),(22808,6,9),(22854,6,10),(22916,6,11),(23030,6,12),(0x10911c,6,51),(0x39571e,6,59),(0x31a484,6,60),(11506,7,7),(22919,7,8),(22997,7,9),(22931,7,10),(22847,7,11),(22787,7,12),(11435,8,8),(22933,8,9),(22934,8,10),(22903,8,11),(22880,8,12),(11477,9,9),(22884,9,10),(22858,9,11),(22814,9,12),(0x62b8b,9,45),(0x26c4f,9,59),(11471,10,10),(22938,10,11),(22862,10,12),(11481,11,11),(22916,11,12),(11519,12,12),(0x243006,12,35),(0x285dd,13,47),(0x30ce1,13,54),(21262,14,14),(31190,14,51),(59438,14,60),(0x82b27,15,35),(0x2b189,17,45),(0x1c722,20,35),(78469,22,35),(0x12004f,26,35),(0x4641a,29,35),(24769,29,60),(0x558a6,30,47),(0x24407,30,59),(0x2123b,30,60),(0x42e9c,32,58),(0x6c87f,32,60),(0xbae09,33,35),(41938,33,60),(0x153415,35,44),(0x4edc2,35,53),(0x837dc,35,55),(11474,39,46),(36041,39,58),(0x8bf6b,39,59),(0x416c9,39,60),(28,40,43),(64521,43,45),(4879,43,50),(16672,43,52),(99555,43,59),(0x121de4,44,53),(0x4991c,44,56),(0x105198,44,58),(0x406f5,44,60),(0xa464e,45,45),(49840,45,46),(0xd0412,45,53),(0x38eb8,45,55),(41362,45,58),(0xbaec1,46,52),(0xa3a8f,47,47),(9907,47,52),(0xb71ad,47,58),(0xd1694,48,58),(0x1f393,50,51),(0x133204,50,57),(76100,51,51),(0x11d87f,51,59),(0x1da93,52,53),(0xfb8a8,53,60),(0x916a7,57,59),(0x1602cf,57,60),(0x9e080,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(653,![14,-20,-33,0,3,11,-37,38,11,26,6,-12,-40]),(0x2bd54,![1,0,-4,0,3,0,4,-2,0,3,-2,3,-2])]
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
theorem conclusion : AffineWireTree.Solves t1045 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1045

namespace W113Vega13.C08.N1046
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1046
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1046.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x38c54e7,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x13702013a01360132020308]⟩,⟨2,0x1322ac3e,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13002013a0136013206]⟩,⟨2,0x8341e47,0x110110200110,[.raw 2 0x35d7fd7 12 0x1330131012706012e020304]⟩,⟨2,0x35db0fd,0x1101021010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x93e464,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,5583,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913012f02]⟩,⟨2,0x158f41d,0x110100200100,[.raw 2 0x35dffdf 29 0x13302322d01280a210a1f141e1e1a3e190a160a12140d01d20301cd17]⟩,⟨2,0x44d4bce,0x1101201010001,[.raw 2 0x177ddfd 10 0x1360132012d06012702]⟩,⟨2,0x546f05c,0x210100100100,[.raw 2 0x3ddf7df 8 0x133020131020304]⟩,⟨2,0x848ef4,0x110110001112,[.raw 2 0x35d7f57 10 0x1360207020306012e02]⟩,⟨2,0x31131c3,0x2010010001111,[.raw 2 0x3df7f55 12 0x12c02030401330131012d06]⟩,⟨2,0x41931dc,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x629dc8b,0x1001010110200,[.raw 2 0x1f775ff 10 0x1390201360206020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1046.length) := [(0xd1c4b,0,0),(0x1a38f4,0,1),(0x1a39eb,0,2),(0x1a3a81,0,3),(0x1a3727,0,4),(0x1a3bba,0,5),(0x1a3ec3,0,6),(0x1a3868,0,7),(0x1a3d9d,0,8),(0x1a421e,0,9),(0x1a3752,0,10),(0x1a3c86,0,11),(0x1a3948,0,12),(0xd1f73,1,1),(0x1a3a73,1,2),(0x1a3a3d,1,3),(0x1a37e5,1,4),(0x1a3cfa,1,5),(0x1a3d17,1,6),(0x1a393e,1,7),(0x1a3b23,1,8),(0x1a3736,1,9),(0x1a3810,1,10),(0x1a39b0,1,11),(0x1a3ba8,1,12),(0x44c00540,1,44),(0x26c87af1,1,56),(0xd1da0,2,2),(0x1a3a34,2,3),(0x1a3665,2,4),(0x1a3dd9,2,5),(0x1a3ded,2,6),(0x1a397f,2,7),(0x1a3b50,2,8),(0x1a3c70,2,9),(0x1a3625,2,10),(0x1a3a0f,2,11),(0x1a3a57,2,12),(0xd1d0a,3,3),(0x1a3a63,3,4),(0x1a3a1f,3,5),(0x1a3a45,3,6),(0x1a3a29,3,7),(0x1a3a4d,3,8),(0x1a3a33,3,9),(0x1a3a4f,3,10),(0x1a3a53,3,11),(0x1a3a1f,3,12),(0x1f18a5e,3,18),(0x8278202,3,23),(0x7d91e7b1,3,36),(0xe2983a,3,42),(0x1b987226,3,46),(0x3a68a3de,3,50),(0x5e34f3a,3,55),(0xd21bc,4,4),(0x1a3502,4,5),(0x1a33ef,4,6),(0x1a3b90,4,7),(0x1a3909,4,8),(0x1a3625,4,9),(0x1a4163,4,10),(0x1a3a11,4,11),(0x1a3bca,4,12),(0xd1d7b,5,5),(0x1a3895,5,6),(0x1a3ec9,5,7),(0x1a377d,5,8),(0x1a384e,5,9),(0x1a3abb,5,10),(0x1a3847,5,11),(0x1a3b23,5,12),(0xd1c62,6,6),(0x1a3d5d,6,7),(0x1a383d,6,8),(0x1a39f5,6,9),(0x1a3c0c,6,10),(0x1a39c4,6,11),(0x1a3871,6,12),(0xd1bd6,7,7),(0x1a3b91,7,8),(0x1a3abf,7,9),(0x1a3584,7,10),(0x1a3914,7,11),(0x1a3ac8,7,12),(0xd1c2c,8,8),(0x1a36f0,8,9),(0x1a3cb3,8,10),(0x1a3a7d,8,11),(0x1a39a5,8,12),(0xd1d0e,9,9),(0x1a3b04,9,10),(0x1a3abc,9,11),(0x1a3747,9,12),(0xd1cda,10,10),(0x1a3b1e,10,11),(0x1a397e,10,12),(0xd1dbf,11,11),(0x1a3968,11,12),(0x876b46a,11,55),(0xd1e00,12,12),(0x2a72399,16,51),(0x1180a95,24,29),(0x67ab2d9,24,35),(0x1dd4524,24,51),(0x734ca7a,26,51),(0xdf8548,29,43),(0xaca0e78,29,45),(0x8e73355,29,47),(0xfbbc7a5,29,51),(0xd17b78,29,52),(0x97f921b,29,54),(0x1392c726,29,56),(0x9199659,30,45),(0x6c99de2,30,47),(0x1aad12e,31,35),(0x36160d7,31,46),(0x4e45069,32,34),(0x1aa75f6,32,47),(0x16cdab41,33,47),(0x92626ca,33,51),(0x466f465,34,43),(0x329b067a,34,51),(0xe3a0ece,34,54),(0x53f4203a,34,57),(0x48997331,34,58),(0x5c4504b4,35,50),(0x789c537f,35,54),(0x226e0286,35,55),(0x19ccddb2,39,51),(0x876a16,40,54),(0x1672b28,43,44),(0x9d1a948,43,45),(0x1ad17b2,43,50),(0x52c3f8,43,51),(0x1606a28,43,52),(0x3c5f812,43,56),(0x804ff4b,44,49),(0x2daa3c72,44,53),(0x14c91970,44,54),(0x180deb53,44,58),(0x683ef02a,45,53),(0x3dea1438,45,57),(0x2446bdc3,45,58),(0x23320f20,46,50),(0x48b811b9,47,56),(0xb484c77,48,50),(0x4e42e7e6,50,54),(0x3828db6,50,58),(0xf032ef0,51,51),(0xfbcefa8,51,54),(0x21a205af,52,54),(0x2dab6f40,52,58),(0x5da19de,53,56),(0x3ad38ff4,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(70432,![28,-4,10,0,-40,16,24,-4,9,15,-27,-4,-16]),(0x14c44a,![17,-9,-1,0,-40,-3,25,2,9,23,9,-9,-15]),(58430,![1,0,-3,0,1,2,1,1,2,-4,0,-4,-4]),(0xc08f0,![28,-6,18,0,-21,-14,-21,29,-40,-34,24,-7,5]),(0x7afb6,![30,-40,-10,0,27,-23,-15,-15,1,13,5,10,-17]),(0xd808b,![1,14,-9,0,40,-3,-21,-25,17,-34,-22,9,17]),(0x29187,![1,12,-22,0,4,13,15,3,33,-6,-5,-31,-40]),(0x4ee4203,![0,1,1,0,-4,0,3,0,0,3,-1,2,1]),(0x6c663,![1,-12,-11,0,40,-5,-26,4,-3,-26,10,-17,-6]),(0xe12f2,![15,25,25,0,-15,-29,-30,14,-39,1,40,18,4]),(0x5a0a9,![31,-18,-10,0,-32,3,8,24,5,11,4,-17,-40]),(0x991fc,![3,-19,-12,0,-1,31,40,-30,10,-2,-40,2,1]),(0x483aa,![40,-16,-4,0,37,-9,-29,-18,1,-32,-11,-8,-14]),(0x519ff,![1,-24,33,0,-21,34,-23,35,-40,-24,-30,-19,33])]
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
theorem conclusion : AffineWireTree.Solves t1046 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1046

namespace W113Vega13.C08.N1048
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1048
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1048.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x46142,0x1000200111100,[.raw 2 0x1fff55f 8 0x130020134020904]⟩,⟨2,80452,0x1001010121100,[.raw 2 0x1f7775f 24 0x13502019639019637062b01290a213c1e3c1d3c0d02c511]⟩,⟨2,60913,0x1001200111100,[.raw 2 0x1f7f55f 10 0x1360135012d06013402]⟩,⟨2,48628,0x1201011010001,[.raw 2 0x1f75dfd 8 0x13202012f020104]⟩,⟨2,0x31650,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,74019,0x1101021010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,44654,0x1001010211001,[.raw 2 0x1f77d7d 12 0x13a02070401330206020106]⟩,⟨2,58214,0x110101000112,[.raw 2 0x35ddfd7 10 0x136020604013a020704]⟩,⟨2,93058,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,896,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,37213,0x110100201100,[.raw 2 0x35dff5f 23 0x12f0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,12591,0x110100201110,[.raw 2 0x35dff57 10 0x12f020104012e020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1048.length) := [(37848,0,0),(75446,0,1),(75781,0,2),(75489,0,3),(75480,0,4),(75671,0,5),(75857,0,6),(75395,0,7),(75311,0,8),(75566,0,9),(75417,0,10),(75521,0,11),(75352,0,12),(37693,1,1),(75344,1,2),(75544,1,3),(75794,1,4),(75444,1,5),(75683,1,6),(0x9f288,1,7),(75543,1,8),(75796,1,9),(75547,1,10),(76011,1,11),(75569,1,12),(0x6c624,1,35),(0x26a1da,1,44),(0xd4b6e,1,45),(0xa5c17,1,47),(0x242a03,1,50),(0xa25d5,1,51),(38327,2,2),(75481,2,3),(75436,2,4),(75924,2,5),(77002,2,6),(74575,2,7),(74673,2,8),(75495,2,9),(74934,2,10),(75673,2,11),(75108,2,12),(37787,3,3),(75593,3,4),(75545,3,5),(75586,3,6),(75606,3,7),(75580,3,8),(75606,3,9),(75550,3,10),(75655,3,11),(75575,3,12),(61013,3,51),(30914,3,58),(37717,4,4),(75517,4,5),(74987,4,6),(75646,4,7),(75807,4,8),(75351,4,9),(75785,4,10),(75243,4,11),(75855,4,12),(37872,5,5),(76124,5,6),(75269,5,7),(75214,5,8),(75583,5,9),(75292,5,10),(75563,5,11),(75322,5,12),(38354,6,6),(74492,6,7),(74770,6,8),(75077,6,9),(75014,6,10),(74926,6,11),(75197,6,12),(38216,7,7),(76301,7,8),(75658,7,9),(76046,7,10),(75537,7,11),(75773,7,12),(38083,8,8),(75797,8,9),(75952,8,10),(75914,8,11),(75754,8,12),(37674,9,9),(75718,9,10),(75088,9,11),(75699,9,12),(0x74040,9,24),(0x2e594b,9,25),(0xc97de,9,27),(49456,9,44),(0x16f779,9,57),(37915,10,10),(75776,10,11),(75743,10,12),(37404,11,11),(75924,11,12),(0xb3439,11,57),(37936,12,12),(0x8e0f9,13,53),(29023,13,57),(0xe7eb7,13,58),(1125,14,24),(2830,14,43),(0x26962,14,50),(0xfbc5a,14,53),(0x36492,14,54),(0x3a017,15,58),(0x35896,17,45),(37019,17,57),(22931,20,29),(20741,20,43),(14115,25,25),(54541,25,29),(0xaa9ca,26,57),(0xb1384,29,35),(10149,29,37),(0x62930,29,45),(29554,29,51),(0x7e38c,29,57),(0x4d2f1,30,58),(0x512c9,31,56),(75307,31,58),(0x60294,32,57),(0x6c2f8,33,51),(0x2fd9b,33,57),(0x3429f,33,58),(0x1811c4,35,51),(0x14135d,35,56),(0xe9324,35,57),(0x1bb95c,35,58),(0x2d188,36,58),(31190,43,45),(0x1a88d,43,50),(33959,43,51),(37114,43,57),(47639,43,58),(0x31232,44,44),(0x56055,44,49),(0x1c2f1,44,53),(0x38d16,44,54),(0xafa95,44,56),(0xe3b30,44,58),(0x6a754,45,48),(0xa5423,45,53),(0x27378,45,54),(0x9a4f8,45,55),(9991,46,56),(0x1b5085,48,58),(83920,49,50),(0x6d535,50,53),(35705,50,54),(0x1fd193,51,53),(0x12075a,51,54),(0x1cba04,53,56),(0x2319a3,53,58),(0x5fac1,56,56),(0xccad4,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(47039,![2,-1,-1,0,-2,1,0,3,1,1,-1,-2,-4]),(1045,![19,-15,-11,-1,-17,14,4,29,6,10,-6,-22,-40]),(629,![8,-3,37,-1,-9,14,40,-30,-26,-6,-18,-6,-13]),(63298,![0,2,-1,0,0,3,0,1,0,-3,-4,2,0]),(629,![3,20,14,4,-20,6,-21,-6,9,-23,6,-40,10])]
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
theorem conclusion : AffineWireTree.Solves t1048 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1048

namespace W113Vega13.C08.N1050
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1050
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1050.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x188ba,0x1000200110100,[.raw 2 0x1fff5df 10 0x1370201340209020306]⟩,⟨2,90065,0x1000200111100,[.raw 2 0x1fff55f 8 0x130020134020904]⟩,⟨2,0x1f207,0x1001200110100,[.raw 2 0x1f7f5df 10 0x1370209040134020304]⟩,⟨2,54494,0x1001010121100,[.raw 2 0x1f7775f 24 0x13502019639019637062b01290a213c1e3c1d3c0d02c511]⟩,⟨2,43907,0x1001010111200,[.raw 2 0x1f7757f 8 0x135020136020604]⟩,⟨2,80354,0x110201010011,[.raw 2 0x35fddf5 26 0x19639019637062b01290a213c1e3c1d3c0d02c511013b020904]⟩,⟨2,42979,0x1001210101100,[.raw 2 0x1f7775f 26 0x13b020904019639019637062b01290a213c1e3c1d3c0d02c511]⟩,⟨2,54717,0x1000210101100,[.raw 2 0x1ff775f 23 0x13b0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,72934,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913013b02]⟩,⟨2,68533,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,81944,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,47394,0x110101020011,[.raw 2 0x35ddff5 24 0x19639019637062b01290a213c1e3c1d3c0d02c511013502]⟩,⟨2,40629,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,37095,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,53102,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,3820,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1050.length) := [(9133,0,0),(17439,0,1),(18823,0,2),(17987,0,3),(17622,0,4),(17196,0,5),(17137,0,6),(18592,0,7),(17212,0,8),(17323,0,9),(18581,0,10),(18994,0,11),(18140,0,12),(9220,1,1),(16846,1,2),(17964,1,3),(18251,1,4),(19119,1,5),(19120,1,6),(17285,1,7),(19131,1,8),(18876,1,9),(17178,1,10),(16481,1,11),(17359,1,12),(0x2f87c,1,50),(0x1d2cce,1,51),(0x17cf07,1,57),(9549,2,2),(17929,2,3),(17524,2,4),(16682,2,5),(16902,2,6),(19491,2,7),(16668,2,8),(17094,2,9),(19062,2,10),(19227,2,11),(17591,2,12),(8965,3,3),(17977,3,4),(17937,3,5),(17967,3,6),(17979,3,7),(17895,3,8),(17967,3,9),(17966,3,10),(17944,3,11),(17960,3,12),(0x3fc0a,3,44),(9048,4,4),(18522,4,5),(18346,4,6),(17438,4,7),(18482,4,8),(18340,4,9),(17533,4,10),(17365,4,11),(17933,4,12),(9610,5,5),(19105,5,6),(16347,5,7),(19226,5,8),(18850,5,9),(16782,5,10),(16561,5,11),(18298,5,12),(9475,6,6),(16453,6,7),(19087,6,8),(18714,6,9),(16924,6,10),(16879,6,11),(18477,6,12),(9511,7,7),(16393,7,8),(16703,7,9),(19107,7,10),(20000,7,11),(18642,7,12),(9610,8,8),(18844,8,9),(16800,8,10),(16591,8,11),(18302,8,12),(9304,9,9),(17108,9,10),(17065,9,11),(18379,9,12),(0xd93da,9,29),(31083,9,43),(0x165c77,9,58),(9443,10,10),(19311,10,11),(18003,10,12),(9605,11,11),(17082,11,12),(0xd8a66,11,35),(0x506ee,11,51),(8330,12,12),(0x503c6,13,35),(10941,13,43),(0x3f56f,13,47),(0x1a918,13,53),(49144,14,14),(67967,14,17),(0x51b6c,14,35),(95881,14,58),(0x4ba9b,14,59),(0x42a5f,15,35),(0x6b637,15,57),(0x214f9,16,35),(51585,16,47),(0x6200d,16,53),(3481,17,17),(88511,17,46),(72059,19,35),(0x5b108,22,35),(0x24f03,23,35),(0xb5d5d,26,35),(33402,26,57),(0xd5e03,27,35),(0x2d685,27,57),(0xb80c4,30,57),(0x63c99,32,57),(0xad6c8,32,59),(0xde5be,33,35),(37542,33,50),(0x1bb56,33,57),(20008,34,43),(27038,35,41),(0x45b55,35,44),(0x3a9de,39,50),(43750,40,53),(11472,43,45),(10837,43,47),(43350,43,50),(33595,43,51),(0x1c3b8,43,57),(0x95931,44,44),(0x2f627,44,47),(0xbb776,44,54),(0xb134c,44,59),(0x1175ae,45,46),(0xf3fe2,45,54),(0x717cc,45,59),(0x510b2,46,55),(0xa3b3f,47,48),(0x104c51,47,51),(65183,47,55),(0x7465a,48,48),(0xe457b,48,50),(93122,48,55),(0xb7dd1,50,53),(0x56f89,50,54),(0x19c4e,50,58),(77290,51,51),(0x87e8f,51,58),(0x80517,53,55),(0x176509,53,59),(0xba6fe,54,57),(0x3b7f7,57,58),(0x6af54,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1594,![9,-21,-7,0,-2,6,11,25,6,9,5,-21,-40]),(137,![23,-2,-24,0,5,6,-40,-7,6,2,-3,-4,-1]),(5,![22,-29,35,0,-13,-37,-33,40,-37,-26,31,40,-4])]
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
theorem conclusion : AffineWireTree.Solves t1050 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1050

namespace W113Vega13.C08.N1051
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1051
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1051.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2b8ad,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002013b020704]⟩,⟨2,33089,0x1000200110100,[.raw 2 0x1fff5df 10 0x1370201340209020306]⟩,⟨2,3542,0x1001200110100,[.raw 2 0x1f7f5df 10 0x1370209040134020304]⟩,⟨2,0x194f4,0x1001200111100,[.raw 2 0x1f7f55f 8 0x130020904013402]⟩,⟨2,1476,0x110101001012,[.raw 2 0x35ddf77 11 0x139021935012b012a1907]⟩,⟨2,60255,0x110101020011,[.raw 2 0x35ddff5 24 0x19639019637062b01290a213c1e3c1d3c0d02c511013502]⟩,⟨2,76366,0x1001010111200,[.raw 2 0x1f7757f 8 0x135020136020604]⟩,⟨2,47971,0x1021011010011,[.raw 2 0x1f75df5 12 0x13b012d012c020708012f02]⟩,⟨2,78884,0x110112000110,[.raw 2 0x35d7fd7 8 0x13a02012e020304]⟩,⟨2,66540,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,33761,0x110112001110,[.raw 2 0x35d7f57 8 0x13a020304012e02]⟩,⟨2,42778,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913012f02]⟩,⟨2,0x23491,0x121001010011,[.raw 2 0x377ddf5 12 0x13b02012f012d012c020708]⟩,⟨2,27039,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,49358,0x2101101110000,[.raw 2 0x375d5ff 12 0x1330131012d06012c020304]⟩,⟨2,52393,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1051.length) := [(13278,0,0),(25994,0,1),(25884,0,2),(26021,0,3),(27096,0,4),(26572,0,5),(26913,0,6),(25648,0,7),(26903,0,8),(26736,0,9),(26062,0,10),(26408,0,11),(26359,0,12),(44504,0,57),(13724,1,1),(27340,1,2),(27162,1,3),(25482,1,4),(26428,1,5),(26053,1,6),(27408,1,7),(25915,1,8),(26616,1,9),(27152,1,10),(26396,1,11),(26521,1,12),(13519,2,2),(26988,2,3),(25770,2,4),(26525,2,5),(26263,2,6),(26924,2,7),(26132,2,8),(26998,2,9),(27144,2,10),(26366,2,11),(26391,2,12),(13443,3,3),(25851,3,4),(26499,3,5),(26314,3,6),(26902,3,7),(26164,3,8),(26837,3,9),(26950,3,10),(26378,3,11),(26421,3,12),(0x1166f1,3,16),(0x10bef4,3,44),(0x50b41,3,49),(13664,4,4),(26403,4,5),(26641,4,6),(25860,4,7),(26858,4,8),(25892,4,9),(25764,4,10),(26582,4,11),(26483,4,12),(13185,5,5),(26317,5,6),(26665,5,7),(26351,5,8),(26211,5,9),(26479,5,10),(26526,5,11),(26516,5,12),(13089,6,6),(26585,6,7),(26416,6,8),(25909,6,9),(26295,6,10),(26599,6,11),(26650,6,12),(0x162650,6,56),(13257,7,7),(26342,7,8),(27494,7,9),(27132,7,10),(26194,7,11),(26259,7,12),(13292,8,8),(26082,8,9),(26120,8,10),(26567,8,11),(26601,8,12),(12760,9,9),(26630,9,10),(26698,9,11),(26613,9,12),(32019,9,43),(2734,9,58),(13435,10,10),(26400,10,11),(26483,10,12),(13206,11,11),(26461,11,12),(13178,12,12),(27454,12,35),(0x6d322,13,35),(0x46b00,13,59),(11844,14,17),(49124,14,44),(45537,14,45),(0x42cbb,14,48),(51339,14,53),(0x488c0,14,56),(0x1e40b,15,35),(0x22438,15,57),(0x3c90b,16,35),(0x2552c,16,47),(38170,16,59),(36261,17,45),(0x5b33f,17,46),(0x5d2f9,20,35),(24233,21,57),(0x927ca,22,35),(63656,24,51),(10132,25,57),(0x4b69c,26,57),(14591,30,57),(9459,31,56),(29148,32,50),(0x8c755,32,57),(77851,33,47),(0x52153,33,51),(0x569ea,33,57),(48290,34,43),(0xf3ff0,34,59),(7988,35,40),(21873,35,41),(24475,35,43),(80314,35,44),(0x17d165,35,54),(0x2c3f0,39,50),(2554,40,57),(69009,43,45),(588,43,51),(20276,43,57),(0x75b45,44,44),(91690,44,47),(0x8856f,44,50),(0xabdb5,44,54),(96686,44,56),(0x7c24c,45,46),(0x55224,45,54),(0x28821,46,56),(0xa92e8,47,47),(0x1af86,47,48),(0xfced2,47,50),(0x11de26,47,55),(88178,47,56),(0xaaadf,47,58),(0xd40f2,48,50),(0x20fbbc,48,53),(30990,49,59),(0xb2f64,50,53),(0x30b20,50,58),(0x218672,50,59),(0x35ef9,51,54),(0xba1b1,51,56),(0x4c905,51,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(78259,![1,-3,-2,0,-1,1,1,4,1,1,2,-3,-4]),(498,![11,-4,-25,0,6,-8,-40,-10,-9,16,33,-1,10]),(2012,![21,-10,7,3,-5,-11,-19,29,-11,-40,-5,9,9]),(558,![23,-40,-31,-25,37,-1,11,-29,18,-15,-28,4,1])]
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
theorem conclusion : AffineWireTree.Solves t1051 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1051

namespace W113Vega13.C08.N1052
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1052
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1052.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,59197,0x1000100120100,[.raw 2 0x1fdf7df 12 0x13702013801310127020308]⟩,⟨2,0x24309,0x1000100121100,[.raw 2 0x1fdf75f 10 0x1300201380131012706]⟩,⟨2,8683,0x1121001010001,[.raw 2 0x177ddfd 8 0x138020c04012702]⟩,⟨2,132,0x111211000011,[.raw 2 0x3575ff5 8 0x134020904013002]⟩,⟨2,29696,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913012f02]⟩,⟨2,98496,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,24470,0x1201011010001,[.raw 2 0x1f75dfd 8 0x13202012f020104]⟩,⟨2,41685,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,8074,0x1101021010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,27218,0x121001010011,[.raw 2 0x377ddf5 16 0x13802010401350134012f012d012c0a]⟩,⟨2,54029,0x110110200110,[.raw 2 0x35d7fd7 12 0x1330131012706012e020304]⟩,⟨2,42734,0x1001201111000,[.raw 2 0x1f7d57f 10 0x12d0201360135013406]⟩,⟨2,22787,0x110110200100,[.raw 2 0x35d7fdf 14 0x1350134013306012e0203020106]⟩,⟨2,28740,0x1020110101110,[.raw 2 0x1fd7757 23 0xa2d0f2c0a270221022002190217041408102313013802]⟩,⟨2,32013,0x1001010121100,[.raw 2 0x1f7775f 12 0x13502013801340130020108]⟩,⟨2,11169,0x1020110100100,[.raw 2 0x1fd77df 18 0x13501340133012d012c0a01380203020106]⟩,⟨2,8112,0x1020110100110,[.raw 2 0x1fd77d7 31 0x2d370a340a33052d282c012905270e1e041912140210040d5a190138020304]⟩,⟨2,0x1fe33,0x110101020001,[.raw 2 0x35ddffd 12 0x13801340130060135020104]⟩,⟨2,15892,0x2101101110000,[.raw 2 0x375d5ff 12 0x1330131012d06012c020304]⟩,⟨2,79896,0x110110001112,[.raw 2 0x35d7f57 12 0x13601350134020308012e02]⟩,⟨2,19776,0x121101110000,[.raw 2 0x375d5ff 23 0xa380533052d021e021d0219021802100a11012c020304]⟩,⟨2,32781,0x110101000211,[.raw 2 0x35ddff5 8 0x136020604013502]⟩,⟨2,13509,0x1000200111100,[.raw 2 0x1fff55f 8 0x130020134020904]⟩,⟨2,62065,0x110210000111,[.raw 2 0x35f7fd5 10 0x1360135013406012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1052.length) := [(64,0,0),(104,0,1),(184,0,2),(207,0,3),(208,0,4),(187,0,5),(233,0,6),(91,0,7),(215,0,8),(213,0,9),(117,0,10),(174,0,11),(195,0,12),(69,1,1),(149,1,2),(188,1,3),(160,1,4),(198,1,5),(196,1,6),(151,1,7),(178,1,8),(205,1,9),(152,1,10),(139,1,11),(209,1,12),(0x4fc35,1,25),(0x8c331,1,34),(0xf9b59,1,52),(0x963e7,1,54),(194,2,2),(129,2,3),(72,2,4),(175,2,5),(349,2,6),(129,2,7),(141,2,8),(279,2,9),(75,2,10),(22,2,11),(75,2,12),(60,3,3),(188,3,4),(171,3,5),(140,3,6),(183,3,7),(125,3,8),(192,3,9),(177,3,10),(144,3,11),(169,3,12),(0x4a275,3,13),(0x76ea7,3,15),(0x7f5b6,3,31),(0x14ab5b,3,35),(64098,3,43),(0x7e4e0,3,44),(0x78dc5,3,47),(0xa8192,3,49),(0x5beff,3,54),(105,4,4),(133,4,5),(103,4,6),(193,4,7),(171,4,8),(135,4,9),(231,4,10),(212,4,11),(171,4,12),(71,5,5),(131,5,6),(215,5,7),(171,5,8),(120,5,9),(197,5,10),(164,5,11),(177,5,12),(166,6,6),(154,6,7),(159,6,8),(212,6,9),(82,6,10),(109,6,11),(84,6,12),(39,7,7),(231,7,8),(94,7,9),(174,7,10),(273,7,11),(176,7,12),(62,8,8),(170,8,9),(115,8,10),(144,8,11),(175,8,12),(69,9,9),(170,9,10),(161,9,11),(124,9,12),(0x259c8,9,30),(61948,9,44),(0x964ea,9,53),(0xd7737,9,55),(67,10,10),(179,10,11),(252,10,12),(77,11,11),(179,11,12),(69,12,12),(0x1b8660,12,56),(14658,14,53),(57957,17,17),(88213,17,55),(0x3b7c5,18,56),(3850,20,44),(0x6f2c5,25,35),(0x4ee79,29,35),(0x3567a,29,51),(0x5cade,29,56),(0x1ac02,30,47),(30870,30,52),(40903,30,54),(0x358d4,32,47),(76600,32,51),(0x4075e,32,54),(0x1e86e1,34,35),(0x158d4a,34,44),(0x5c877,35,44),(0x4cb70,35,45),(99901,35,46),(0x2ac83b,35,50),(0xad2ef,35,54),(0x32cb9,36,51),(0x28490,39,50),(0x87a86,39,51),(50435,39,52),(14037,43,45),(31138,43,47),(36997,43,50),(0xcbe21,44,44),(0xc7c8a,44,47),(0x9667f,44,50),(0x30a96,44,53),(0xc8f11,45,53),(0xec9d4,45,56),(17355,46,53),(29912,46,55),(0x987ad,47,47),(0xa73e2,48,51),(0xb5313,49,54),(75225,50,53),(0x5202b,50,56),(0x1c03c4,52,56),(13797,53,53),(0x27570,54,56),(0x23d79,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(551,![3,-1,40,0,-15,-1,30,-7,-1,13,-16,-15,-13]),(872,![8,7,24,0,14,-2,-4,-27,-15,-22,-31,40,35]),(23271,![1,-2,1,0,-1,2,-2,1,-4,2,0,-1,2])]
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
theorem conclusion : AffineWireTree.Solves t1052 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1052

namespace W113Vega13.C08.N1053
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1053
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1053.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4a9f3,0x2000100111100,[.raw 2 0x3fdf55f 14 0x13002013701330131012d012c0a]⟩,⟨2,31661,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,60072,0x1101021010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,64917,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,45472,0x110110201110,[.raw 2 0x35d7f57 23 0x19371933012b0c1e021d021a0a180c1028013713012e02]⟩,⟨2,31228,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020131012f012e06]⟩,⟨2,64263,0x110121000011,[.raw 2 0x35ddff5 6 0x13402013502]⟩,⟨2,60881,0x110100201110,[.raw 2 0x35dff57 29 0x12f020104193719331932322e192c012b01260a1e14190a180a176417]⟩,⟨2,0x2b005,0x2010010000111,[.raw 2 0x3df7fd5 10 0x12c020131012f012d06]⟩,⟨2,72664,0x110210000111,[.raw 2 0x35f7fd5 27 0x14372836143414331431142c012b081e021b101802104117012d02]⟩,⟨2,7554,0x110110201100,[.raw 2 0x35d7f5f 12 0x1350134012f06012e020104]⟩,⟨2,79505,0x1101201010001,[.raw 2 0x177ddfd 10 0x1360132012d06012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1053.length) := [(4013,0,0),(10377,0,1),(8903,0,2),(8714,0,3),(8716,0,4),(9583,0,5),(9384,0,6),(9621,0,7),(8481,0,8),(9740,0,9),(7784,0,10),(8292,0,11),(9673,0,12),(3376,1,1),(8745,1,2),(8936,1,3),(9144,1,4),(7677,1,5),(8434,1,6),(0x23306,1,7),(9323,1,8),(7587,1,9),(9760,1,10),(9720,1,11),(7604,1,12),(0x850c4,1,25),(0x71131,1,32),(5680,1,38),(0x309a0b,1,44),(0xc4f78,1,50),(0x2e7c15,1,51),(0x750c9,1,52),(4509,2,2),(9109,2,3),(8715,2,4),(8711,2,5),(8727,2,6),(8518,2,7),(8877,2,8),(8605,2,9),(8887,2,10),(9205,2,11),(8890,2,12),(0x27f681,2,45),(4460,3,3),(8872,3,4),(8976,3,5),(8280,3,6),(8879,3,7),(8596,3,8),(8522,3,9),(9108,3,10),(9192,3,11),(8541,3,12),(0xcaa96,3,52),(4640,4,4),(8903,4,5),(8664,4,6),(9147,4,7),(8361,4,8),(9206,4,9),(8696,4,10),(8540,4,11),(9173,4,12),(0x16fe62,4,55),(4108,5,5),(8833,5,6),(8178,5,7),(9177,5,8),(8395,5,9),(9144,5,10),(9192,5,11),(8438,5,12),(4651,6,6),(8653,6,7),(9229,6,8),(8602,6,9),(8606,6,10),(8900,6,11),(8123,6,12),(0x63828,6,45),(4187,7,7),(9224,7,8),(8439,7,9),(9353,7,10),(8843,7,11),(8158,7,12),(4888,8,8),(8653,8,9),(8678,8,10),(8444,8,11),(7960,8,12),(4267,9,9),(9202,9,10),(9082,9,11),(8347,9,12),(4595,10,10),(8366,10,11),(9503,10,12),(4607,11,11),(9745,11,12),(4388,12,12),(0x52b95,13,54),(0x4cd00,13,55),(0x30077,15,55),(27986,16,43),(34665,16,44),(53713,16,48),(0x355d4,20,55),(0x1d05c,21,55),(0x1d540,23,55),(45971,24,44),(0x929c9,24,48),(30078,25,29),(0x188cb,25,35),(6491,25,43),(18121,25,46),(0x222b4,25,53),(0x5cf68,25,55),(0x537b3,26,55),(0x1c8a6,29,44),(0x5b1d8,29,48),(39705,29,52),(0x2b5db,29,54),(14269,30,44),(0x6adf5,31,51),(0x25121,31,55),(0x33517,32,54),(52886,33,51),(0x617a8,33,55),(47120,34,43),(0x16a3e1,34,48),(0xb47fe,34,53),(0xe8c44,35,50),(0x89b10,35,52),(0x227cc,35,54),(0x25a28,39,39),(0x84765,39,44),(0x153a70,39,51),(0x84bd1,39,55),(960,43,43),(35788,43,44),(0x1cef4,43,45),(7897,43,49),(35377,43,50),(40772,43,52),(2093,43,54),(0x1190e6,44,44),(0x52d36,44,47),(49289,44,51),(0x1baf3d,44,53),(0x2d602,44,55),(16082,45,46),(0x13c9a0,45,48),(0xf67af,45,53),(0x666b5,46,54),(0x79b4a,48,51),(0x14cf46,48,52),(0x48d12,50,54),(0x2a980,51,53),(69355,52,53),(0x4dce3,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(706,![10,4,4,5,-7,3,-10,-14,-12,-1,-17,40,29]),(182,![29,-40,-9,20,10,-30,5,-25,21,-8,2,3,-6]),(630,![19,2,15,-3,-17,6,24,-23,-5,-4,-40,34,10]),(986,![5,-1,-7,-6,-10,0,24,5,40,-3,-13,-18,-30]),(228,![12,-15,-2,40,24,-12,-12,5,7,14,-26,-3,-3]),(1315,![17,-40,-29,-40,8,4,23,17,-27,40,-16,-24,20]),(1461,![31,-40,-2,-15,9,-14,-13,-18,-4,-24,20,18,-30])]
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
theorem conclusion : AffineWireTree.Solves t1053 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1053

namespace W113Vega13.C08.N1056
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1056
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1056.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x3eb01,0x1000200111100,[.raw 2 0x1fff55f 8 0x130020134020904]⟩,⟨2,50118,0x110110200110,[.raw 2 0x35d7fd7 12 0x1330131012706012e020304]⟩,⟨2,48975,0x1001200111100,[.raw 2 0x1f7f55f 8 0x130020904013402]⟩,⟨2,24115,0x210100100100,[.raw 2 0x3ddf7df 8 0x133020131020304]⟩,⟨2,0x2869d,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,27759,0x1101201010001,[.raw 2 0x177ddfd 12 0x13501320130020908012702]⟩,⟨2,0x1c19a,0x110201000011,[.raw 2 0x35fdff5 26 0x13502012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,8303,0x110201001011,[.raw 2 0x35fdf75 40 0x1350203040390377d3602f73301fa317d3001fa2c152b102a0a290f2601a01904ba180a0f0b911b]⟩,⟨2,21279,0x111211000011,[.raw 2 0x3575ff5 8 0x134020904013002]⟩,⟨2,7026,0x101101110200,[.raw 2 0x375d5ff 16 0x13701360132012f012e0a012c020304]⟩,⟨2,12318,0x110110000112,[.raw 2 0x35d7fd7 18 0x13601350132012f012c02090c012e020304]⟩,⟨2,14709,0x110110001112,[.raw 2 0x35d7f57 18 0x13601350132012f012c020902030e012e02]⟩,⟨2,37299,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,90969,0x1201011011011,[.raw 2 0x1f75d75 8 0x131020304013302]⟩,⟨2,36835,0x2101101110000,[.raw 2 0x375d5ff 12 0x1330131012d06012c020304]⟩,⟨2,19896,0x101101111002,[.raw 2 0x375d57f 31 0x1437053614351932322f052d012b021f121906180212140950031e1b012c02]⟩,⟨2,8978,0x110210000111,[.raw 2 0x35f7fd5 16 0x13601350132012f012c02090c012d02]⟩,⟨2,50522,0x2110010000111,[.raw 2 0x35f7fd5 10 0x131012f012c06012d02]⟩,⟨2,3498,0x111101001210,[.raw 2 0x355df77 31 0x13702030464337d327d307d2c062b012a01fa23281f0a1e2819321801fa17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1056.length) := [(11517,0,0),(24367,0,1),(24438,0,2),(23452,0,3),(22916,0,4),(23598,0,5),(23472,0,6),(23270,0,7),(23414,0,8),(23312,0,9),(23220,0,10),(23283,0,11),(23451,0,12),(11580,1,1),(23149,1,2),(23351,1,3),(24179,1,4),(23453,1,5),(23513,1,6),(23277,1,7),(23299,1,8),(23393,1,9),(23191,1,10),(23420,1,11),(23468,1,12),(0x1af503,1,44),(0x7ab4c,1,50),(11580,2,2),(23319,2,3),(24120,2,4),(23555,2,5),(23542,2,6),(23246,2,7),(23275,2,8),(23388,2,9),(23102,2,10),(23355,2,11),(23443,2,12),(11790,3,3),(23447,3,4),(23635,3,5),(23622,3,6),(23616,3,7),(23652,3,8),(23653,3,9),(23589,3,10),(23642,3,11),(23637,3,12),(0xbbf4d,3,15),(0x5cc02,3,16),(0x51df9,3,33),(56699,3,41),(29257,3,44),(0xb3358,3,49),(0xa7465,3,51),(0xacdee,3,53),(11761,4,4),(23059,4,5),(22968,4,6),(23716,4,7),(23537,4,8),(23424,4,9),(23906,4,10),(23363,4,11),(23169,4,12),(11965,5,5),(23905,5,6),(23357,5,7),(23483,5,8),(23577,5,9),(23197,5,10),(23632,5,11),(23814,5,12),(11974,6,6),(23468,6,7),(23553,6,8),(0x2254d8,6,9),(23310,6,10),(23599,6,11),(23749,6,12),(11790,7,7),(23719,7,8),(23610,7,9),(23856,7,10),(23737,7,11),(23737,7,12),(11780,8,8),(23717,8,9),(23815,8,10),(23686,8,11),(23662,8,12),(11790,9,9),(23694,9,10),(23627,9,11),(23593,9,12),(0x57d24,9,32),(23602,9,35),(8339,9,43),(0x26d52a,9,55),(12064,10,10),(23619,10,11),(23459,10,12),(11816,11,11),(23598,11,12),(0x10a664,11,44),(0x82b76,11,47),(0x1da46,11,50),(11736,12,12),(23333,20,43),(80181,20,55),(0x10ffb3,24,35),(86108,24,44),(0x43321,24,45),(92202,24,50),(0xa48e0,25,35),(0x56eb8,25,53),(0x5c1d6,25,55),(0x51f65,26,35),(3632,26,44),(39372,27,55),(0x28221,29,50),(0x26dcb,29,53),(69230,30,47),(0x62912,30,53),(0x27583,30,55),(0x1d8b5,32,47),(72823,35,43),(0x1b80b2,35,47),(0x361b12,35,53),(0x2a112,35,54),(0x79d23,35,55),(51936,37,55),(1176,40,43),(18985,43,45),(73712,43,50),(0x27f0b,43,53),(0x89027,44,44),(0xa717e,44,47),(0x109917,45,48),(0x1e55f,45,53),(27412,45,54),(0x33c2b,47,48),(0x6f41c,47,50),(0xaa228,47,51),(0x1d95c5,47,53),(0xc4e02,47,54),(0xc1acc,47,55),(0x84837,48,50),(0x12fdfd,48,51),(0xe1df0,50,53),(0x353d1,50,54),(0x92e38,50,55),(0x2f481,51,54),(0x89775,52,55),(0x40d3c,53,53),(0x11ba80,53,54),(0x1cdcdd,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(18614,![2,-3,1,0,-2,1,3,3,1,1,0,-4,-4]),(329,![11,16,18,0,-34,28,21,-19,-14,-7,-40,7,14]),(2179,![3,2,-9,0,-9,13,-1,35,13,12,-1,-15,-40]),(398,![16,-2,14,0,-40,33,36,-19,-7,2,-27,-19,6]),(591,![24,-10,6,0,-17,-6,-1,17,-40,18,16,26,0])]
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
theorem conclusion : AffineWireTree.Solves t1056 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1056

namespace W113Vega13.C08.N1057
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1057
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1057.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x3beaa,0x1000200111100,[.raw 2 0x1fff55f 8 0x130020134020904]⟩,⟨2,82926,0x1001200111100,[.raw 2 0x1f7f55f 8 0x130020904013402]⟩,⟨2,46126,0x111211000011,[.raw 2 0x3575ff5 8 0x134020904013002]⟩,⟨2,57959,0x110211000011,[.raw 2 0x35f5ff5 8 0x134020130020904]⟩,⟨2,0x1ccb0,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,26586,0x110100201100,[.raw 2 0x35dff5f 26 0x12f02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x1b050,0x110101000112,[.raw 2 0x35ddfd7 10 0x1350202040137020904]⟩,⟨2,38320,0x1001010211001,[.raw 2 0x1f77d7d 12 0x13702090401330206020106]⟩,⟨2,12659,0x1001010211011,[.raw 2 0x1f77d75 12 0x13702090201060133020604]⟩,⟨2,9624,0x1201011010001,[.raw 2 0x1f75dfd 8 0x13202012f020104]⟩,⟨2,77686,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,4090,0x1101021010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,42647,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,30817,0x2101101110000,[.raw 2 0x375d5ff 12 0x1330131012d06012c020304]⟩,⟨2,7876,0x110101001012,[.raw 2 0x35ddf77 26 0x135020304019633019632072b012a0126461a3c183c1502c511]⟩,⟨2,13275,0x2010010000111,[.raw 2 0x3df7fd5 10 0x12c020131012f012d06]⟩,⟨2,8620,0x2010010001111,[.raw 2 0x3df7f55 12 0x12c02030401330131012d06]⟩,⟨2,3011,0x2110010000111,[.raw 2 0x35f7fd5 10 0x131012f012c06012d02]⟩,⟨2,23216,0x110101200100,[.raw 2 0x35ddfdf 12 0x13302060401370209020106]⟩,⟨2,34996,0x101101111002,[.raw 2 0x375d57f 18 0x13601350132012f012e020902030e012c02]⟩,⟨2,5539,0x1101201010001,[.raw 2 0x177ddfd 12 0x13501320130020908012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1057.length) := [(2188,0,0),(4356,0,1),(5054,0,2),(4523,0,3),(3860,0,4),(4711,0,5),(4105,0,6),(3993,0,7),(4238,0,8),(3915,0,9),(4934,0,10),(5142,0,11),(4727,0,12),(2155,1,1),(4575,1,2),(4511,1,3),(4582,1,4),(4677,1,5),(4594,1,6),(3881,1,7),(4468,1,8),(4086,1,9),(4219,1,10),(4831,1,11),(4797,1,12),(0x79707,1,14),(0x24230c,1,35),(15303,1,38),(0x434bb,1,44),(0xbec63,1,45),(1728,2,2),(4471,2,3),(4700,2,4),(4291,2,5),(5564,2,6),(3941,2,7),(4624,2,8),(4320,2,9),(4398,2,10),(5133,2,11),(3669,2,12),(0x63703,2,47),(0x458e0,2,53),(2234,3,3),(4486,3,4),(4490,3,5),(4512,3,6),(4454,3,7),(4482,3,8),(4463,3,9),(4475,3,10),(4506,3,11),(4466,3,12),(0x13cede,3,13),(0x9951e,3,16),(0x79941,3,25),(0x7b9da,3,26),(0x4ce89,3,32),(0x31f9b,3,35),(7626,3,38),(0x17d7a9,3,48),(0x48dfb,3,54),(0x10608d,3,55),(2422,4,4),(4578,4,5),(3919,4,6),(5764,4,7),(4753,4,8),(5904,4,9),(4313,4,10),(3074,4,11),(4654,4,12),(1837,5,5),(4483,5,6),(5140,5,7),(4760,5,8),(4424,5,9),(4643,5,10),(4416,5,11),(4364,5,12),(1879,6,6),(4907,6,7),(4432,6,8),(0x5d51de,6,9),(4312,6,10),(4349,6,11),(5363,6,12),(0x19b8b,6,53),(1543,7,7),(4441,7,8),(4813,7,9),(3732,7,10),(4268,7,11),(5292,7,12),(2213,8,8),(4623,8,9),(4014,8,10),(4067,8,11),(4965,8,12),(0xa0ecf,9,9),(3843,9,10),(2989,9,11),(5512,9,12),(0x864ca,9,14),(0xaa9b4,9,29),(0x52945,9,30),(0x263a02,9,35),(0x19c1bb,9,53),(2601,10,10),(5063,10,11),(4130,10,12),(2824,11,11),(4064,11,12),(1575,12,12),(30653,13,24),(5854,13,43),(0x6c5d0,14,53),(0x23970,17,47),(26451,20,32),(26587,20,43),(85692,20,54),(0xdaaab,24,35),(2908,24,38),(43767,24,47),(0x1d611,24,51),(30780,25,35),(0x37f22,27,53),(0x66655,29,35),(0x2ba2e,29,50),(0x1f45b,29,53),(0x350db,29,55),(0x234c5,32,45),(0x777a3,32,47),(0xcff81,32,53),(0x19027a,35,44),(0x2ce05,35,53),(0x11a35c,35,55),(15840,43,45),(4254,43,47),(59550,43,50),(2891,43,51),(45427,43,53),(12092,43,55),(0x36007,44,53),(0x9bb7f,45,48),(52097,45,54),(0x5fa23,47,48),(0x65560,47,54),(0x64da1,48,50),(0x4a5e1,50,54),(0x1f3da9,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(417,![9,-16,-15,0,22,-14,-24,1,-9,10,40,-13,-9]),(0x1f860,![1,1,-2,0,-1,1,-1,3,1,1,0,-1,-4]),(1500,![25,8,4,0,-31,-10,1,-9,-11,-40,24,36,-20]),(1042,![15,9,-5,0,-11,-40,-7,37,12,-4,27,8,-24]),(2715,![14,-4,-40,0,21,-7,33,-24,4,1,1,16,-20]),(2348,![13,15,-6,0,-20,5,15,22,2,10,0,-1,-40]),(27108,![2,-1,-4,0,3,4,2,-3,-3,-4,-2,1,-2]),(532,![28,10,4,0,-7,-23,-12,12,-17,-40,13,0,4])]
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
theorem conclusion : AffineWireTree.Solves t1057 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1057

namespace W113Vega13.C08.N1058
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1058
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1058.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1ef46f6f4d795ef2a,0x2000100111100,[.raw 2 0x3fdf55f 10 0x1300201360131012706]⟩,⟨2,0x146702bf80f80e2de,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,0xe7d83b25addcec8,0x1201011011011,[.raw 2 0x1f75d75 8 0x131020304013302]⟩,⟨2,0x2b03bc8c87293c28,0x1101021010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x22063c14d05fa557a,0x110201000011,[.raw 2 0x35fdff5 26 0x13502012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x11a3e45ec0ce3f70,0x111211000011,[.raw 2 0x3575ff5 8 0x134020904013002]⟩,⟨2,0x85aa6437409e0730,0x1001010110102,[.raw 2 0x1f775df 26 0x19633019632072b012a0126461a3c183c1502c5110135020304]⟩,⟨2,0x7b7318f7d2757b9c,0x1001010111102,[.raw 2 0x1f7755f 23 0x1932192f192e012b01260a1f141a0a180a164b13013502]⟩,⟨2,0x2d7f137ad8b270a6,0x1121001010001,[.raw 2 0x177ddfd 21 0x4b361930012b01260a200a1d0a1a140d6411012702]⟩,⟨2,0x2deebd6c321eff0,0x2111011000011,[.raw 2 0x3575ff5 10 0x1360131012706013002]⟩,⟨2,0x660331f4bd42381a,0x110101001012,[.raw 2 0x35ddf77 26 0x135020304019633019632072b012a0126461a3c183c1502c511]⟩,⟨2,0x67bb4acf74de998,0x2111011000001,[.raw 2 0x3575ffd 12 0x13601320127060130020104]⟩,⟨2,0x4300f1c11c470eba,0x2010010000111,[.raw 2 0x3df7fd5 10 0x12c020131012f012d06]⟩,⟨2,0xac0ef2321ca4f0a,0x2010010001111,[.raw 2 0x3df7f55 12 0x12c02030401330131012d06]⟩,⟨2,0x380ad7da513b04c0,0x2110010000111,[.raw 2 0x35f7fd5 10 0x131012f012c06012d02]⟩,⟨2,0xe9532c79cdee4f8e,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1058.length) := [(0x3ebd642e130803080,1,13),(0x382fbb4336d987610,1,16),(0x2241c7cf68cdbc6fc,1,18),(0x110c446c00db7f22,1,40),(0x93b2914345515120,2,25),(0x86a55e5dcdf5e7b20,3,13),(0x1f6e9949376ce2b6c,3,15),(0xe940104d662fd738,3,16),(0x1b260045a89980e6c,3,26),(0x43b2b4f9354fbb610,3,33),(0x547c57ffcc22f476,3,40),(0x84b16470ce95eadc,6,25),(0x4fabd670bd52c789c,6,27),(0x56a7fc1fc3a6407d4,9,25),(0x1df98145d42d20f8c,9,30),(0xe70fdd7746500fb8,9,32),(0x10fcbec8900853d90,13,13),(0xef48904fdd98b98,13,29),(0x96862567cc62ea0,13,34),(0x25ff5f432555f2c0,13,43),(0x53a8e0a66b4dacce2,13,54),(0x482b064362a4af64,14,14),(0xc68b2a797ae0676,14,44),(0x8f584d5cb2cf619e,14,54),(0x2cba6933db07f4cc,16,35),(0xdfeeb1c14f2db68,16,43),(0x22be2457b6e8219c,17,17),(0x2f3f3b438c90b9d98,17,35),(0x1429c061df5b5432c,17,48),(0x1b36d1a91982c1fbc,19,35),(0xb57b74e93dc59212,20,44),(0x43bd7776b0f50a6f0,21,35),(0x8d209134b7efb11a,22,44),(0x44281a751eec67cc,24,38),(0x261086b0fdf73ca,24,43),(0x8d209134b7efb11a,24,44),(0x30e44df8b32ecf19c,24,45),(0x18387bcc33a5b5588,24,54),(0x8ab2d1e0a7b281c,25,26),(0x22d88645ddce8d18,25,32),(0x7085152accd42e78,25,35),(0x1c5e2993ba038ff08,26,30),(0xc07ec0883243b204,26,35),(0xc7079db08b5dd416,26,44),(0xe89ed785f1666ecc,26,50),(0x4967fe6cd915135a0,26,54),(0x395685584786270c,27,30),(0x43bec9b6083bada0,27,53),(0x480f4d7482076c,29,29),(0x25a4812df98057e02,29,45),(0xef3632abb016b732,29,53),(0x660ffe466b5e0972,29,54),(0x1dec4260c6def7358,30,35),(0x27d5eb385ea963c4e,30,47),(0x61293dfbcdf19b2c,30,53),(0x1de72e2d66942f21e,30,54),(0x23b1d3d0873849712,32,45),(0x3682ef0fa8bc52c3e,32,47),(0x211860bc3bd72b7aa,32,53),(0xe6fab715fadf43d8,32,54),(0x311e823193c4276f4,33,35),(0x35f5b2e3fc9bb3a60,33,53),(0x1644e545ef9a424fe,33,54),(0x6ff0e6a71097fa6e,34,43),(0x1808ed664d7941dc1,39,39),(0x1ed9bb35f9fd6e1,43,43),(0x5a841569dd425e42,43,45),(0x47d3b69e150e0080,43,47),(0x17d091b6f51d279,43,51),(0x913576542640b52,43,53),(0xa3a7a93080ea475,43,54),(0x3692b16c454df7935,44,51),(0xdabe46fc51e56a95,48,48),(0x656ce72dac586c48,49,49),(0x3692b16c454df7935,50,51),(0x216a9cc9bf52655cd,51,51)]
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
theorem conclusion : AffineWireTree.Solves t1058 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1058

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve1058 : AffineWireTree.Solves t1058 goal := N1058.conclusion
theorem solve1057 : AffineWireTree.Solves t1057 goal := N1057.conclusion
theorem solve1056 : AffineWireTree.Solves t1056 goal := N1056.conclusion
theorem solve1055 : AffineWireTree.Solves t1055 goal := AffineWireTree.combine t1055 l1055 goal solve1056 solve1057
theorem solve1054 : AffineWireTree.Solves t1054 goal := AffineWireTree.combine t1054 l1054 goal solve1055 solve1058
theorem solve1053 : AffineWireTree.Solves t1053 goal := N1053.conclusion
theorem solve1052 : AffineWireTree.Solves t1052 goal := N1052.conclusion
theorem solve1051 : AffineWireTree.Solves t1051 goal := N1051.conclusion
theorem solve1050 : AffineWireTree.Solves t1050 goal := N1050.conclusion
theorem solve1049 : AffineWireTree.Solves t1049 goal := AffineWireTree.combine t1049 l1049 goal solve1050 solve1051
theorem solve1048 : AffineWireTree.Solves t1048 goal := N1048.conclusion
theorem solve1047 : AffineWireTree.Solves t1047 goal := AffineWireTree.combine t1047 l1047 goal solve1048 solve1049
theorem solve1046 : AffineWireTree.Solves t1046 goal := N1046.conclusion
theorem solve1045 : AffineWireTree.Solves t1045 goal := N1045.conclusion
theorem solve1044 : AffineWireTree.Solves t1044 goal := N1044.conclusion
theorem solve1043 : AffineWireTree.Solves t1043 goal := AffineWireTree.combine t1043 l1043 goal solve1044 solve1045
theorem solve1042 : AffineWireTree.Solves t1042 goal := N1042.conclusion
theorem solve1041 : AffineWireTree.Solves t1041 goal := N1041.conclusion
theorem solve1040 : AffineWireTree.Solves t1040 goal := AffineWireTree.combine t1040 l1040 goal solve1041 solve1042
theorem solve1039 : AffineWireTree.Solves t1039 goal := AffineWireTree.combine t1039 l1039 goal solve1040 solve1043
theorem solve1038 : AffineWireTree.Solves t1038 goal := AffineWireTree.combine t1038 l1038 goal solve1039 solve1046
theorem solve1037 : AffineWireTree.Solves t1037 goal := AffineWireTree.combine t1037 l1037 goal solve1038 solve1047
theorem solve1036 : AffineWireTree.Solves t1036 goal := AffineWireTree.combine t1036 l1036 goal solve1037 solve1052
theorem solve1035 : AffineWireTree.Solves t1035 goal := AffineWireTree.combine t1035 l1035 goal solve1036 solve1053
theorem solve1034 : AffineWireTree.Solves t1034 goal := N1034.conclusion
theorem solve1033 : AffineWireTree.Solves t1033 goal := N1033.conclusion
theorem solve1032 : AffineWireTree.Solves t1032 goal := N1032.conclusion
theorem solve1031 : AffineWireTree.Solves t1031 goal := N1031.conclusion
theorem solve1030 : AffineWireTree.Solves t1030 goal := N1030.conclusion
theorem solve1029 : AffineWireTree.Solves t1029 goal := AffineWireTree.combine t1029 l1029 goal solve1030 solve1031
theorem solve1028 : AffineWireTree.Solves t1028 goal := AffineWireTree.combine t1028 l1028 goal solve1029 solve1032
theorem solve1027 : AffineWireTree.Solves t1027 goal := AffineWireTree.combine t1027 l1027 goal solve1028 solve1033
theorem solve1026 : AffineWireTree.Solves t1026 goal := AffineWireTree.combine t1026 l1026 goal solve1027 solve1034
theorem solve1025 : AffineWireTree.Solves t1025 goal := AffineWireTree.combine t1025 l1025 goal solve1026 solve1035
theorem solve1024 : AffineWireTree.Solves t1024 goal := AffineWireTree.combine t1024 l1024 goal solve1025 solve1054
theorem solve1023 : AffineWireTree.Solves t1023 goal := N1023.conclusion
theorem solve1022 : AffineWireTree.Solves t1022 goal := N1022.conclusion
theorem solve1021 : AffineWireTree.Solves t1021 goal := AffineWireTree.combine t1021 l1021 goal solve1022 solve1023
theorem solve1020 : AffineWireTree.Solves t1020 goal := N1020.conclusion
theorem solve1019 : AffineWireTree.Solves t1019 goal := AffineWireTree.combine t1019 l1019 goal solve1020 solve1021
theorem solve1018 : AffineWireTree.Solves t1018 goal := N1018.conclusion
theorem solve1017 : AffineWireTree.Solves t1017 goal := N1017.conclusion
theorem solve1016 : AffineWireTree.Solves t1016 goal := N1016.conclusion
theorem solve1015 : AffineWireTree.Solves t1015 goal := AffineWireTree.combine t1015 l1015 goal solve1016 solve1017
theorem solve1014 : AffineWireTree.Solves t1014 goal := N1014.conclusion
theorem solve1013 : AffineWireTree.Solves t1013 goal := AffineWireTree.combine t1013 l1013 goal solve1014 solve1015
theorem solve1012 : AffineWireTree.Solves t1012 goal := AffineWireTree.combine t1012 l1012 goal solve1013 solve1018
theorem solve1011 : AffineWireTree.Solves t1011 goal := N1011.conclusion
theorem solve1010 : AffineWireTree.Solves t1010 goal := AffineWireTree.combine t1010 l1010 goal solve1011 solve1012
theorem solve1009 : AffineWireTree.Solves t1009 goal := AffineWireTree.combine t1009 l1009 goal solve1010 solve1019
theorem solve1008 : AffineWireTree.Solves t1008 goal := AffineWireTree.combine t1008 l1008 goal solve1009 solve1024
end W113Vega13.C08

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C08 FlatVega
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 8 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = true
      rw [pair1]
      exact decide_eq_true h1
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
    have v0 : Valid t0 x := CanonicalCaseTable.valid 8 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 5255 := eval_mask w 5255 l0 (by decide +kernel)
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 5255 (by decide)
    have e1 : evalLinear l1 x = signedMass w 3207 := eval_mask w 3207 l1 (by decide +kernel)
    have v565 : Valid t565 x := by
      refine push_valid 38 t1 ⟨negLinear l1, true⟩ x v1 ?_
      change 0 < evalLinear (negLinear l1) x
      rw [evalLinear_neg, e1]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e565 : evalLinear l565 x = signedMass w 3470 := eval_mask w 3470 l565 (by decide +kernel)
    have v643 : Valid t643 x := by
      refine push_valid 38 t565 ⟨negLinear l565, true⟩ x v565 ?_
      change 0 < evalLinear (negLinear l565) x
      rw [evalLinear_neg, e565]
      exact neg_pos.mpr (hneg 3470 (by decide))
    have e643 : evalLinear l643 x = signedMass w 4819 := eval_mask w 4819 l643 (by decide +kernel)
    have v911 : Valid t911 x := by
      refine push_valid 38 t643 ⟨negLinear l643, true⟩ x v643 ?_
      change 0 < evalLinear (negLinear l643) x
      rw [evalLinear_neg, e643]
      exact neg_pos.mpr (hneg 4819 (by decide))
    have e911 : evalLinear l911 x = signedMass w 4412 := eval_mask w 4412 l911 (by decide +kernel)
    have v912 : Valid t912 x := by
      refine push_valid 38 t911 ⟨l911, false⟩ x v911 ?_
      change 0 ≤ evalLinear l911 x
      rw [e911]
      exact hpos 4412 (by decide)
    have e912 : evalLinear l912 x = signedMass w 6867 := eval_mask w 6867 l912 (by decide +kernel)
    have v913 : Valid t913 x := by
      refine push_valid 38 t912 ⟨l912, false⟩ x v912 ?_
      change 0 ≤ evalLinear l912 x
      rw [e912]
      exact hpos 6867 (by decide)
    have e913 : evalLinear l913 x = signedMass w 6865 := eval_mask w 6865 l913 (by decide +kernel)
    have v914 : Valid t914 x := by
      refine push_valid 38 t913 ⟨l913, false⟩ x v913 ?_
      change 0 ≤ evalLinear l913 x
      rw [e913]
      exact hpos 6865 (by decide)
    have e914 : evalLinear l914 x = signedMass w 4827 := eval_mask w 4827 l914 (by decide +kernel)
    have v1008 : Valid t1008 x := by
      refine push_valid 38 t914 ⟨negLinear l914, true⟩ x v914 ?_
      change 0 < evalLinear (negLinear l914) x
      rw [evalLinear_neg, e914]
      exact neg_pos.mpr (hneg 4827 (by decide))
    exact solve1008 x (fun j => hw.nonneg _) (weights_mass w hw) v1008
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := W113Vega13.PhysicalCase.solution
