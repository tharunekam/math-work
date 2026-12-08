import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
def t1748 := AffineClosure.positive t1747 l1747
def l1748 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t1788 := AffineClosure.negative t1748 l1748
def l1788 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,1,-1,-1,1,-1]
def t1789 := AffineClosure.positive t1788 l1788
def l1789 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t1790 := AffineClosure.positive t1789 l1789
def l1790 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t1791 := AffineClosure.positive t1790 l1790
def l1791 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1792 := AffineClosure.positive t1791 l1791
def l1792 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t1793 := AffineClosure.positive t1792 l1792
def t1794 := AffineClosure.negative t1792 l1792
def t1795 := AffineClosure.negative t1791 l1791
def t1796 := AffineClosure.negative t1790 l1790
def l1796 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1797 := AffineClosure.positive t1796 l1796
def l1797 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1798 := AffineClosure.positive t1797 l1797
def l1798 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1799 := AffineClosure.positive t1798 l1798
def t1800 := AffineClosure.negative t1798 l1798
def t1801 := AffineClosure.negative t1797 l1797
def t1802 := AffineClosure.negative t1796 l1796
def l1802 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1803 := AffineClosure.positive t1802 l1802
def t1804 := AffineClosure.negative t1802 l1802
def l1804 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t1805 := AffineClosure.positive t1804 l1804
def t1806 := AffineClosure.negative t1804 l1804
def t1807 := AffineClosure.negative t1789 l1789
def l1807 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1808 := AffineClosure.positive t1807 l1807
def l1808 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1809 := AffineClosure.positive t1808 l1808
def l1809 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1810 := AffineClosure.positive t1809 l1809
def l1810 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,-1]
def t1811 := AffineClosure.positive t1810 l1810
def t1812 := AffineClosure.negative t1810 l1810
def t1813 := AffineClosure.negative t1809 l1809
def t1814 := AffineClosure.negative t1808 l1808
def t1815 := AffineClosure.negative t1807 l1807
def l1815 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t1816 := AffineClosure.positive t1815 l1815
def t1817 := AffineClosure.negative t1815 l1815
def l1817 : Linear 13 := ![1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1818 := AffineClosure.positive t1817 l1817
def l1818 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1819 := AffineClosure.positive t1818 l1818
def l1819 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1820 := AffineClosure.positive t1819 l1819
def t1821 := AffineClosure.negative t1819 l1819
def l1821 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1822 := AffineClosure.positive t1821 l1821
def t1823 := AffineClosure.negative t1821 l1821
def t1824 := AffineClosure.negative t1818 l1818
def t1825 := AffineClosure.negative t1817 l1817
end W113Vega13.C00

namespace W113Vega13.C00.N1793
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1793
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1793.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 3 → CachedRows.Data := ![⟨2,0x8625a,0x110101020001,[.raw 2 0x35ddffd 8 0x133020134020104]⟩,⟨2,0x65973,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,34419,0x1002010111100,[.raw 2 0x1ff755f 6 0x13402013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1793.length) := [(2144,0,0),(2363,0,1),(3279,0,2),(3317,0,3),(3931,0,4),(3123,0,5),(2845,0,6),(2926,0,7),(2505,0,8),(2614,0,9),(3220,0,10),(3499,0,11),(2742,0,12),(1720,1,1),(2942,1,2),(3071,1,3),(2752,1,4),(3224,1,5),(3542,1,6),(3409,1,7),(3619,1,8),(3632,1,9),(3459,1,10),(3036,1,11),(2904,1,12),(0x3a8820,1,53),(1692,2,2),(3196,2,3),(3197,2,4),(3136,2,5),(2999,2,6),(2777,2,7),(2992,2,8),(3056,2,9),(3143,2,10),(3176,2,11),(3442,2,12),(0x224cb,2,39),(1499,3,3),(3119,3,4),(3121,3,5),(3233,3,6),(0x7026ee,3,7),(3056,3,8),(3190,3,9),(3268,3,10),(3205,3,11),(3091,3,12),(1779,4,4),(3076,4,5),(3029,4,6),(3079,4,7),(2882,4,8),(3019,4,9),(3205,4,10),(3354,4,11),(2707,4,12),(0xa8fad,4,53),(1606,5,5),(3156,5,6),(3231,5,7),(3149,5,8),(3196,5,9),(3172,5,10),(3159,5,11),(3209,5,12),(1643,6,6),(3619,6,7),(3363,6,8),(3421,6,9),(2898,6,10),(2993,6,11),(3033,6,12),(2114,7,7),(3318,7,8),(3687,7,9),(3020,7,10),(3035,7,11),(2193,7,12),(1801,8,8),(3428,8,9),(3174,8,10),(2933,8,11),(3310,8,12),(1486,9,9),(3029,9,10),(3012,9,11),(3381,9,12),(1366,10,10),(3039,10,11),(3739,10,12),(0x291a64,10,53),(1590,11,11),(3248,11,12),(1853,12,12),(35859,13,53),(0x2d629,14,16),(48626,14,18),(0x397e6,14,22),(0x5ab17,14,25),(18407,14,26),(0x26e56,14,28),(83425,14,34),(0xd6aff,14,35),(0xc9df6,14,43),(0x66ef5,14,45),(0x935ac,14,47),(0x3f0ed,14,50),(61971,16,31),(78522,16,32),(6126,16,33),(0xa260d,16,43),(0x3b061,16,45),(71381,16,47),(0x1e69de,22,35),(0x5dc75,22,43),(0x6c620,22,45),(0x970e6,22,47),(0xc1a2e,24,35),(1533,24,39),(0x55f98,25,31),(0x1b7101,25,43),(0x15ce1a,25,45),(0xb5f69,25,47),(15153,26,47),(4519,29,39),(99103,29,53),(0x1167fc,31,34),(0xeee6f,31,35),(36937,31,42),(0xd0e25,31,48),(0x4176b,32,34),(9208,32,39),(51559,32,48),(0xa680d,32,53),(27501,33,39),(0xaa829,33,53),(0x265fa5,34,43),(0x412cfd,34,45),(0xbde36,34,47),(0xf5a9e,34,52),(0xa6a15,35,36),(0x264ab,35,44),(0x196437,35,46),(0x38a1d4,35,51),(0x1d0c2d,35,53),(0x44f4be,36,47),(34857,39,43),(15448,39,44),(16851,39,45),(21042,39,51),(0x193d4,39,52),(13151,41,47),(1444,42,43),(27517,42,45),(22462,42,47),(0x1eea4f,43,46),(0x4defa,43,48),(0x90335,43,53),(0x12c7c4,45,46),(0x3ce18,45,48),(0x49e09,45,49),(0xfcabf,45,53),(0x114e05,46,47),(0xa92af,47,48),(91585,47,49),(0x1c1c40,47,53),(88834,51,51),(0x23935c,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(50136,![0,2,-1,0,1,0,-2,3,0,4,-4,3,-4]),(1797,![1,13,-8,3,2,0,8,40,1,12,-22,-6,-25]),(0x34d1a,![2,1,2,3,0,-1,-1,0,-1,-1,-4,-2,3]),(627,![10,0,-3,1,-8,0,-4,7,0,40,-17,-5,-25]),(933,![2,17,9,14,4,-2,-7,22,-4,-10,-40,-9,19]),(2499,![40,-22,3,3,21,0,-12,-5,-26,-14,-4,9,-11]),(470,![27,24,-15,11,-3,-1,-18,38,-1,38,-35,-9,-40]),(0x1feb1,![0,0,3,2,0,0,-1,1,-1,-1,-4,-1,3]),(1688,![4,-4,-31,-19,3,4,10,-9,10,11,40,8,-33])]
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
theorem conclusion : AffineWireTree.Solves t1793 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1793

namespace W113Vega13.C00.N1794
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1794
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1794.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x725e1,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12e0205350533052b0a24041f021b0219020e0f11]⟩,⟨2,48654,0x110101020001,[.raw 2 0x35ddffd 8 0x133020134020104]⟩,⟨2,0x387dc,0x120101010001,[.raw 2 0x37dddfd 8 0x133020135020304]⟩,⟨2,0x2de7e,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,60975,0x1001010121100,[.raw 2 0x1f7775f 8 0x134020133020104]⟩,⟨2,2504,0x1001010121110,[.raw 2 0x1f77757 8 0x134020104013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1794.length) := [(25903,0,0),(51076,0,1),(51027,0,2),(51679,0,3),(51390,0,4),(50499,0,5),(50275,0,6),(50168,0,7),(50650,0,8),(51104,0,9),(50800,0,10),(51491,0,11),(51760,0,12),(0x2610f0,0,35),(0x99a0d,0,45),(25824,1,1),(50943,1,2),(51713,1,3),(51117,1,4),(50718,1,5),(51303,1,6),(50597,1,7),(50673,1,8),(50060,1,9),(51410,1,10),(51073,1,11),(51698,1,12),(0x27d01a,1,51),(25488,2,2),(50915,2,3),(51032,2,4),(51047,2,5),(51022,2,6),(51060,2,7),(51020,2,8),(51047,2,9),(50997,2,10),(50962,2,11),(50929,2,12),(26084,3,3),(51447,3,4),(50365,3,5),(50733,3,6),(50016,3,7),(50355,3,8),(50228,3,9),(51198,3,10),(51355,3,11),(52357,3,12),(0x193e8,3,13),(55147,3,14),(0xffcfe,3,16),(0x7dd6d,3,25),(0x11f5fb,3,34),(0x21d427,3,36),(25565,4,4),(50679,4,5),(50662,4,6),(50509,4,7),(50855,4,8),(51007,4,9),(50975,4,10),(51332,4,11),(51500,4,12),(25725,5,5),(51295,5,6),(51637,5,7),(51380,5,8),(51387,5,9),(50977,5,10),(50761,5,11),(50327,5,12),(25931,6,6),(51589,6,7),(51243,6,8),(50380,6,9),(51423,6,10),(50634,6,11),(50566,6,12),(26010,7,7),(51605,7,8),(51365,7,9),(51063,7,10),(50576,7,11),(49833,7,12),(0xeef9f,7,51),(25671,8,8),(51316,8,9),(50918,8,10),(50722,8,11),(50243,8,12),(26242,9,9),(50362,9,10),(51015,9,11),(50281,9,12),(25654,10,10),(50867,10,11),(51148,10,12),(0x8e0c2,10,35),(25594,11,11),(51463,11,12),(0x33484,11,26),(0x1a3ca1,11,43),(0x2a43ac,11,47),(0x15298a,11,52),(26274,12,12),(0xd1835,12,43),(0x2bd6b,13,35),(0x47ba6,13,46),(0x1b6ef,13,49),(0x1d97a,13,50),(31870,13,51),(0x10e288,14,35),(0x364e7,14,44),(0x3e724,14,45),(0xbe0f1,14,46),(40383,14,49),(0x6caf3,15,35),(7681,16,33),(80867,16,45),(0x38c08,16,52),(40436,18,43),(0x5f32e,19,45),(0x2afe9,20,35),(0x3bca0,21,35),(0x7cfba,23,35),(1510,25,39),(0x448d6,25,49),(0x2c194,26,35),(0x2e15b,26,45),(75783,26,49),(10177,29,39),(0xa9e0e,29,51),(94613,30,31),(26962,30,51),(0x92f56,31,35),(0x1decd5,31,36),(0x30b57,31,45),(72444,31,51),(95644,31,53),(0x299be,32,36),(0x147a7b,33,35),(0x24783,33,36),(0x87850,33,49),(56179,35,42),(0x39b5bf,36,43),(0x27900d,36,47),(0x75ec5,36,52),(20993,39,43),(18724,39,47),(4694,39,52),(12063,42,43),(21922,42,45),(31003,43,45),(0x40496,43,46),(0xc8bd2,43,48),(0x43da8,43,49),(0x137174,43,50),(53879,43,51),(25443,44,44),(0x8d415,44,45),(0x1b01fb,44,46),(0x173ffd,45,46),(0x34a01,45,48),(0x20bfb,45,49),(0x6a6e4,46,46),(0x159f14,46,47),(0x472dd,47,48),(0x18f5c8,47,50),(0x32ed6,48,53),(0x92970,49,51),(0xb5bf5,49,52),(96977,49,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(881,![23,18,-2,35,14,-20,-13,-32,-20,-19,3,13,40]),(0x30908,![1,-3,1,2,0,-1,1,-2,-1,-1,0,-1,4]),(713,![21,-23,0,-7,10,-1,-32,-8,-1,40,-22,9,-2])]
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
theorem conclusion : AffineWireTree.Solves t1794 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1794

namespace W113Vega13.C00.N1795
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1795
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1795.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3fe64,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e0207040134020204]⟩,⟨2,0x34a4e,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b02058a3402c52f0329102810271e2102a21901a01602a2150baa13]⟩,⟨2,80622,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,92964,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e0201340207020206]⟩,⟨2,0x2a6c9,0x110201000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,1598,0x111211000011,[.raw 2 0x3575ff5 8 0x130020704012c02]⟩,⟨2,57189,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,11514,0x110201000111,[.raw 2 0x35fdfd5 10 0x134020204012e020704]⟩,⟨2,91899,0x110211000111,[.raw 2 0x35f5fd5 10 0x1340207020206012e02]⟩,⟨2,13083,0x1011011200011,[.raw 2 0x1d75ff5 29 0x58a3402c52f0329102810271e2102a21901a01602a2150baa13012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1795.length) := [(28472,0,0),(57610,0,1),(59844,0,2),(59622,0,3),(59484,0,4),(60023,0,5),(58028,0,6),(57616,0,7),(60005,0,8),(57947,0,9),(57213,0,10),(58676,0,11),(58239,0,12),(28848,1,1),(59390,1,2),(59046,1,3),(59152,1,4),(59643,1,5),(58184,1,6),(57978,1,7),(59651,1,8),(58629,1,9),(57535,1,10),(58932,1,11),(58111,1,12),(28699,2,2),(57958,2,3),(58307,2,4),(58035,2,5),(59231,2,6),(59394,2,7),(58052,2,8),(59005,2,9),(59873,2,10),(58617,2,11),(58427,2,12),(0x41d150,2,52),(28987,3,3),(58117,3,4),(58296,3,5),(59136,3,6),(0x81766e,3,7),(58277,3,8),(59349,3,9),(59382,3,10),(58332,3,11),(58441,3,12),(0x23649b,3,13),(0x45f37,3,14),(0x140d82,3,31),(0x1b05b,3,32),(0x1706fd,3,43),(0x90f816,3,44),(0x4729f,3,51),(28913,4,4),(58446,4,5),(59278,4,6),(59858,4,7),(58405,4,8),(59247,4,9),(59336,4,10),(57672,4,11),(58599,4,12),(28589,5,5),(58830,5,6),(59102,5,7),(57182,5,8),(58999,5,9),(59692,5,10),(59222,5,11),(59775,5,12),(29033,6,6),(57852,6,7),(58849,6,8),(58501,6,9),(57920,6,10),(59510,6,11),(58961,6,12),(28612,7,7),(59140,7,8),(57899,7,9),(57601,7,10),(59648,7,11),(58767,7,12),(0x6628e,7,50),(28601,8,8),(59025,8,9),(59715,8,10),(59267,8,11),(59781,8,12),(28828,9,9),(58442,9,10),(58763,9,11),(58706,9,12),(0x150b9f,9,47),(0x8f9f1,9,49),(28575,10,10),(59144,10,11),(58432,10,12),(28614,11,11),(57973,11,12),(0xcf0d5,11,45),(28630,12,12),(0x5a77e,12,47),(0x189ee,13,49),(0x194a0,13,50),(0x28c46,14,24),(66766,14,26),(0x8fdd0,14,35),(0x1754e4,14,43),(0x91225,14,45),(0x7056b,14,47),(0x31419,14,50),(0x24642,15,47),(1526,17,45),(0x528fa,17,47),(42555,22,32),(0x9c188,22,35),(0x47b71,22,45),(0x276a1,22,47),(0x4542e,24,35),(17814,24,39),(77329,24,43),(0x54877,24,44),(0x6a8a3,24,47),(0xdb628,25,35),(27882,25,49),(658,26,39),(0x45081,26,47),(0x6ddc4,26,52),(0x36199,29,45),(26263,29,51),(0x24837e,31,35),(68928,32,44),(0x1cf36,32,45),(46078,32,46),(0x5f5a6,32,52),(0x130267,33,35),(0x14f620,33,52),(39790,34,49),(0x960b1,35,44),(0x2295f8,35,46),(0xe768a,35,50),(0x23acfb,35,52),(8823,39,49),(29908,42,47),(0x272d3e,43,43),(89981,43,44),(0xdcf1b,43,45),(0x79790,43,46),(0x15c9e1,43,47),(0x776dd,43,50),(73517,44,45),(0x9d9b4,44,50),(0x5722d,45,45),(0x1743d8,45,46),(0x994c2,45,47),(0x7f13d,45,50),(0x9f52c,46,49),(0x15e995,46,51),(0xb83cf,47,47),(0x9aaeb,47,50),(63295,49,49),(0x213c6,49,52),(27080,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(815,![5,6,5,12,21,-28,-19,-23,-28,-7,-3,40,36]),(16543,![1,-2,-1,-2,1,0,-1,0,0,4,-1,3,-2]),(549,![14,-23,-13,-21,5,1,-12,1,1,40,-15,26,-19]),(62316,![0,1,-4,0,2,1,0,-1,1,-2,2,1,-3]),(1195,![0,5,-40,1,23,6,4,-14,6,-24,21,14,-26]),(1264,![40,28,-27,-21,-22,-30,18,31,-30,16,37,-8,11])]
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
theorem conclusion : AffineWireTree.Solves t1795 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1795

namespace W113Vega13.C00.N1799
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1799
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1799.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1a81a543ce4a3746a7978,0x1001010211000,[.raw 2 0x1f77d7f 19 0x134020f300f2b1e24142302210615020e140f]⟩,⟨2,0x10a92d925c310d4c8fc1a,0x1000200111100,[.raw 2 0x1fff55f 21 0x12c0205350a340f300a24021f021e041b020d1411]⟩,⟨2,0xec7636d8ae5617d32a42,0x1002010111000,[.raw 2 0x1ff757f 8 0x134020130020204]⟩,⟨2,0x10683bdc9d470ad0fd00,0x1001010210001,[.raw 2 0x1f77dfd 21 0x1350205330a30052d052c0a230420041f02100f11]⟩,⟨2,0xf43a249e6c1430d51ed4,0x1000100211100,[.raw 2 0x1fdfd5f 21 0x12c020a3505340f301e23021f041e021b020d1411]⟩,⟨2,0x5ae31cab94a23cc3c5cc,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013602]⟩,⟨2,0x4a99001da346bb91f568,0x110101012001,[.raw 2 0x35dddfd 6 0x13602013302]⟩,⟨2,0xaa80ff4d55376fa1885c,0x111011200011,[.raw 2 0x3575ff5 21 0xa3505340f301e23021f041e021b020d1411012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1799.length) := [(0x21183b89bdfef6b32a65b0,4,48),(0x85f4bd39f01356371f93e,7,48),(0x931653312fe9bd3a0430,12,32),(0x27be86872dd5a0d41ba0,13,22),(0x1ababdb5291596f44c38,13,46),(0x80e8a92cd19470473162,13,48),(0x1a63727442500eed0ba98,13,50),(0x38bf0a69fa09bc00ac54,13,51),(0x4990f4012d50a4ddf7484,13,54),(0x732163a4748245d3c5a8,14,14),(0xc6349e6f5e3ae67f7c60,14,16),(0xb00b35bf5ad7a36f304,14,17),(0x297077cd0a86bba69738,14,21),(0x5ecb20320f89a9e9c318,14,22),(0x98199253daa141465f70,14,32),(0x24e2d308c139768e6de10,14,35),(0xfffbfbbcf8caae96d4c,14,39),(0x7cc8b20547c2b70946a,14,42),(0x2296683f23829d59c87d8,14,50),(0xaf27188b72038aabf534,15,31),(0xae55d536b8c08161cc26,15,48),(0x32971fef84bde0113cb1a,15,51),(0x190b66faf72d77236318,16,29),(0x20f0d174b2652e88cd29c,16,33),(0xaa9010013c2efb90f08a,16,45),(0xfc8db455bf7ecda42e6e,16,47),(0x1c414e7ac34064ca0ea2,17,44),(0x13c049313d61b36d1000,18,35),(0x27aa9b76cc3672749e04,21,31),(0x14af166fcd9f597a651dc,21,51),(0x463be0c77fc12569a45c,21,52),(0x1682814803b9ed28b1d0,22,25),(0xc554fc346a96dc3dc88,22,30),(0x17692d02c6c0e6185f88,22,35),(0x31daa99eb358e4169ceb8,22,36),(0x2d73308112bcd236c20e,22,43),(0x5c7d4ff70850cccd89d0,22,49),(0x87b70f3aaf562f3371ac,22,52),(0x839a240920f0bad5d420,22,53),(0x15ca1815e61a0a41ae318,23,52),(0x92dd693dc99357dd072c,24,50),(0x2846a288ffd5e5899704,25,31),(0x3b6acf70e3a6e3a3ef590,25,48),(0x961bdae185d562d5c88,25,50),(0x1be8cceded04436de140e,25,51),(0x48c259c5e6d07569a182c,26,35),(0x85cbb4272fdadd1711892,27,48),(0x19083c0af4a50d0623220,27,51),(0x6501ce901d492d781a618,28,36),(0x2d5585c4f04fb4c11c45c,29,35),(0xb60c53a4872871a8973e,30,48),(0x1d7e909dd0c83daa893e0,31,31),(0x27522da58febc756daa8,31,32),(0x11a11d92e331c83f6f3f4,31,53),(0x1c086087132e014aff76,31,54),(0x2f9e1b07bb480ffe9692c,32,48),(0x1870d9ac9a2a593fcd87c,32,50),(0x50b4a142ac6fa045dbca0,33,35),(0x130865f82ede4c2435880,33,36),(0x6e648f323292950aaed6e,33,50),(0x13fb0a6b24f0b1809454a,33,52),(0x516474b4e10bf8d62162,35,38),(0x6cdb6a5572fc89c4535a,35,39),(0x106bfce89f0cb62f5fcf0,35,40),(0x2a5f0d37d7da2bc33638,35,41),(0x12f3b4acbadcedb7bcd4,35,42),(0xb658ce3f459c8d34e0c6,36,38),(0x995bce87feb61d4375c,36,39),(0x1fdd96aeb1365a46ba02,38,44),(0x1292909b42a3e97b5189,39,43),(0x99d9d6bc048ff6cfa3d,39,53),(0x135ff6245d0e2f302078,40,52),(0x23952f8df9428f58c08,40,53),(0x293ee461c5bc75f47e78,41,51),(0x1563df2eaefa63fb790f,42,43),(0x5dac8a73fd83c4091c27,42,53),(0x2b138bec239df1eaff7cc,44,49),(0x137022e8e1e207af0eecf,44,54),(0x31aa3bc02ba7b1da6f716,45,51),(0x2585454fae592d0c93ca3,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x8ec13a404e61621922c4,![1,4,-1,1,3,-2,-1,-1,-2,-2,-1,2,2]),(0xb222399461848a5394,![5,-37,-29,-1,40,12,12,-35,12,-19,4,14,-22]),(0x1002f1e17f5eb68f6b8,![20,14,11,22,-20,-1,7,11,-1,-31,30,25,-40])]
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
theorem conclusion : AffineWireTree.Solves t1799 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1799

namespace W113Vega13.C00.N1800
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1800
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1800.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x8d55c95cfc3337165b0,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053605350a240220041f021d020e0a0f]⟩,⟨2,0x4c075f617ef109a9d0c,0x1001020111000,[.raw 2 0x1f7f57f 19 0x13402053605350a240220041f021d020e0a0f]⟩,⟨2,0x7c906714c8b08163528,0x1001010121000,[.raw 2 0x1f7777f 19 0x13402053605350a2404210220021d020e0a0f]⟩,⟨2,0x11d2766fec882686ac8,0x1000200111100,[.raw 2 0x1fff55f 19 0x12c0205360535053405300525061f041d0f0f]⟩,⟨2,0x334d877101c0bfc35b4,0x1001010211000,[.raw 2 0x1f77d7f 19 0x134020f300f2b1e24142302210615020e140f]⟩,⟨2,0x7dfe7014441b40346b6,0x1000100211100,[.raw 2 0x1fdfd5f 21 0x12c020a3505340f301e23021f041e021b020d1411]⟩,⟨2,0x55873745e3b2543aee6,0x1001010210001,[.raw 2 0x1f77dfd 21 0x1350205330a30052d052c0a230420041f02100f11]⟩,⟨2,0x626136a857b0a959304,0x1001010200110,[.raw 2 0x1f77fd7 21 0x13602013201310130012b02240223040a02030211]⟩,⟨2,0x410511ae9cb9112dc22,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x132020536052f052b0a22041f021e021d02100f11]⟩,⟨2,0x6d4ebc267af249c940,0x100101211001,[.raw 2 0x37ddd7d 21 0x13201310130012b022402230203020f0136020a04]⟩,⟨2,0x118860a00d3d1e7b4a,0x110101211001,[.raw 2 0x35ddd7d 21 0x13201310130012b02240223040a02030211013602]⟩,⟨2,0x534269737fd8e00cca0,0x1001020100110,[.raw 2 0x1f7f7d7 8 0x136020131020a04]⟩,⟨2,0x18c410aa8eaf79bae6a,0x111011200011,[.raw 2 0x3575ff5 21 0xa3505340f301e23021f041e021b020d1411012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1800.length) := [(0x12b0cd05e22d6861002c,3,13),(0x2ada735f83896a623c8,3,15),(0x8250b8a00cc03ac0ca0,13,14),(0x46a4ee5128eafeb8ff0,13,18),(0x6e1b4637f3ac0d28140,13,22),(0x66ec9acd2a2d7342a28,13,33),(0x1ad1ed5902682545daae,13,46),(0x738bb8a2050fe1c0274,14,16),(0x13b70e09277422a3864,14,18),(0x3367182acdeceb7f2c08,14,35),(0xe93edd77d314840bda,14,40),(0x1533fc8c0f0376897e,14,41),(0xe6cee3052ef443a5cda,14,45),(0x3b3f5ea0899b6f04d90,15,22),(0x37b6fdba016d7d3039e,15,46),(0x89b26de6ecaea887472,15,48),(0x17c627efc903f3ca42c4,16,33),(0xc0bf97e764cb5d14dce,16,43),(0x4165e1049550c7d338,16,47),(0x1a51d9ff9112375b274e,16,52),(0x76cfc21dbf7b974dc44,17,44),(0x81553796573bdcb77dc,18,44),(0x288acd45c371bb0b8ae,18,50),(0x62bc715430809af9c9c,20,35),(0x40ac2eae6ef687e46ae,20,52),(0x5c5a3eda737a96fd22e,21,48),(0xb8d4c2a3c5fb861c70,22,22),(0x1b05d245e79cfef47480,22,36),(0x8391380eeb70c5988e,22,41),(0xa4db73a510bbce6a4bc,22,44),(0x5475c626f7c6a1a728,22,47),(0x97826380cdf16fbf392,22,53),(0x10d625aaf0e2fd8b490c,23,35),(0x8459c081aad1f8cfedc,23,50),(0xd639c5216efe256a5c0,23,52),(0x117efb97dc5cd162e70,23,53),(0x3994049e1643de1e322,26,46),(0x829f70f97ba7c429378,26,50),(0xf47f39583e532c4aec,27,35),(0x16a03ab02de9edadf470,27,36),(0x24458c6291de09e461c4,27,48),(0x752d900d6cd636ab3ec,27,50),(0xdf7404d39bf135c8a48,28,44),(0x145e541a96afc5a453c,29,29),(0x1d9c54cce549629e658,29,32),(0xb858b2d5809d3455546,29,45),(0x1ed130cca0a1615ff4c,30,31),(0xdae4d26e9eb429b17b0,31,31),(0x617541256b5f2339924,31,35),(0x916b447cbf8084cf90,31,40),(0x1db4f889b478bd46f6,31,42),(0x6a8ce8c29e2ec2a6644,31,53),(0x222c61828635ea095c8,32,32),(0x4ee748066ad2ea25d8,32,33),(0x67905112652b993060,32,39),(0x107a4f30377b813f3e2,32,40),(0x86c7d18a93938f3028a,32,48),(0xfa28738043363423cc,33,33),(0xccd11ea16aa3275ec84,33,45),(0x2a8b8ed4857430b8469a,33,50),(0x4b1e8b9ae3bf7c0d552,35,38),(0x1310475dd4f2dd3b66,35,40),(0xeef512eaaf0b97b976,35,42),(0x399fe8a4da94a2bcf2a,36,38),(0x534c08c87e1d7f0bd02,36,39),(0x16f7b90450638ef032b,38,48),(0x58d1ed8e700ee4b72,39,44),(0x15746c78a45471f9db1,39,47),(0x12c7613cb7998f14b56,39,52),(0x3c3da3c4a66a5358d7c,39,54),(0x7bf339924ea18b0f35,40,43),(0x797c6e5a23c67461b3,40,49),(0x1537c84d523693f4cad,40,50),(0x14565199e46226bc4d6,40,53),(0x212ccf91a46ba663348,41,43),(0x3b398cf701773688aa2,41,48),(0x5d760ce3a55ae480c7a,41,52),(0x1e441b4065dea5a2358,42,53),(0xc5ba1e73be8d246ca7,42,54)]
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
theorem conclusion : AffineWireTree.Solves t1800 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1800

namespace W113Vega13.C00.N1801
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1801
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1801.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1c1bd387f3fce0,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0x48f6f057f3b380,0x1002010111000,[.raw 2 0x1ff757f 23 0x13402053505320530052c052b021d041b0216020e0f13]⟩,⟨2,0x3da081509fa36c,0x1001010211000,[.raw 2 0x1f77d7f 19 0x134020f300f2b1e24142302210615020e140f]⟩,⟨2,0x55fef3832ef04c,0x1001010112000,[.raw 2 0x1f775ff 8 0x134020135020004]⟩,⟨2,0x6ec31d5f270f3e,0x1000100211100,[.raw 2 0x1fdfd5f 10 0x12c0201300223020706]⟩,⟨2,0x308e3973723c90,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x132020135020704]⟩,⟨2,0x1abfcf7bc51884,0x111011200011,[.raw 2 0x3575ff5 10 0x1300223020706012c02]⟩,⟨2,0x3f0764763dfa6,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1320201350222020706]⟩,⟨2,0xd5fe7bde28c42,0x110101002110,[.raw 2 0x35ddfd7 8 0x135020134020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1801.length) := [(0xed50bc13c14cc0,0,13),(0xd030baad5f168,0,14),(0x380853a7f6e268,0,18),(0x167ef1b1607a0b0,3,13),(0x49533b1e4b34e86,4,46),(0xdf062884af7c906,4,48),(0x7abf225f27e0aa,4,53),(0x15784b397695992,7,46),(0x76924c219c7e32,7,48),(0x5ee93c18eaf780,11,13),(0x220bc970fca0028,12,13),(0x2eaf9fb0c53874,12,33),(0x43b6872c387b58,13,33),(0x24f6c36c08f389c,13,35),(0x95653235aa4e4,14,14),(0x213e5a42f26718,14,22),(0x78ce142e5f23bc,14,44),(0xbf21b18d8fe74,14,50),(0x2dab1816edcc48,15,22),(0x532f8a725ef7c,15,35),(0x6a69bf6b405d7c,15,50),(0x4060e15dee301a,15,53),(0x6961f45a9b089c,16,43),(0xc1940f1c3f1250,17,35),(0x427a9384e0f9c8,17,36),(0x1236d65ad7c0d4,18,36),(0x4d19e31c5003c8,18,44),(0xcd4b093f3bdfec,19,35),(0xdfeacf57ce2bf0,20,35),(0x1b0badccdc9600,21,22),(0x8302ce8d6766a,21,43),(0x5a03ad400bf04,21,50),(0x42df86b56cbd4a,21,51),(0x12eb489b28b3c4,22,25),(0x813365c8f1aa08,22,34),(0x64af109edf3b68,22,35),(0x138267d77bb2d54,22,36),(0x1510040d764f4,22,42),(0x3fead7101680e8,22,49),(0x49c60d61248b22,22,52),(0x1ec5ce4330bf7e,23,43),(0x5c38a004568b26,23,52),(0x3d0e3eda3bb6d6,24,52),(0x9322f6dc737826,25,48),(0x769e4cb6a6bb1c,25,53),(0x17cd3b0b45a350,26,34),(0x81b1e3992b6938,26,35),(0x709f48438384fc,26,44),(0x3398131d59dbba,26,50),(0x4b8eb5cdb46128,26,52),(0x15b62c92a1f4e,27,39),(0x1148095b8fbf3c,27,42),(0x12a94d879b02108,27,48),(0x8f053d82b81646,27,52),(0x10b7e1ad5b2f528,28,36),(0x184aa96712b614,28,44),(0x2cc4e4e58045d8,30,52),(0x7e8c55608c9acc,31,31),(0x14ba1a7598b31e,32,48),(0x2182f28e8a4d26,32,50),(0x236a9eff2e42b8,32,53),(0x2418b559a24ccb4,33,35),(0xa29a4b1bf4e874,33,36),(0x8f8cf539bf02e8,33,44),(0x6abf12287c70e,34,38),(0x25657017141c4,34,39),(0xdba7a7a7efc40,35,39),(0x1caff9fd1f523e,35,40),(0x77abd4dd7ac3a,35,41),(0x183230fc04caa32,36,53),(0x78e45615ed684,40,52),(0x9bd49b8a9b5,41,52),(0x7c03f6f1f41d3,42,43),(0xcf51d1ba2b57c,42,50),(0xbfafe95c69c98,42,52),(0x12577a89fcc5de,43,44),(0x5f3299da08e750,47,48),(0x64b3bb4163e0c4,47,53),(0xb3a8badedc0cd,49,49),(0x8727a3020de905,50,50)]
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
theorem conclusion : AffineWireTree.Solves t1801 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1801

namespace W113Vega13.C00.N1803
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1803
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1803.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,11408,0x1001010111002,[.raw 2 0x1f7757f 8 0x135020304013402]⟩,⟨2,0x1f268,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020704013402]⟩,⟨2,0x314cc,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0x58e6f,0x1001010110002,[.raw 2 0x1f775ff 8 0x135020134020304]⟩,⟨2,0x4800c,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e020134020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1803.length) := [(44371,0,0),(88582,0,1),(88220,0,2),(89272,0,3),(88375,0,4),(87206,0,5),(87582,0,6),(87304,0,7),(87198,0,8),(87808,0,9),(87930,0,10),(88694,0,11),(89174,0,12),(43951,1,1),(87920,1,2),(88374,1,3),(88939,1,4),(87948,1,5),(87410,1,6),(87348,1,7),(87828,1,8),(87866,1,9),(87594,1,10),(88086,1,11),(88708,1,12),(44041,2,2),(87778,2,3),(88720,2,4),(88121,2,5),(87555,2,6),(87513,2,7),(88068,2,8),(88041,2,9),(88029,2,10),(0x1e036d,2,11),(88229,2,12),(0x218a10,2,35),(0x37af53,2,46),(45107,3,3),(88387,3,4),(87026,3,5),(87869,3,6),(87549,3,7),(86993,3,8),(87427,3,9),(87059,3,10),(88649,3,11),(89509,3,12),(0x142b1a,3,13),(74579,3,14),(0x43fba4,3,44),(0x9c534,3,45),(44136,4,4),(87045,4,5),(87469,4,6),(87071,4,7),(87251,4,8),(88117,4,9),(88915,4,10),(88901,4,11),(88811,4,12),(0x4b8161,4,35),(0x21b18a,4,48),(44259,5,5),(88896,5,6),(89051,5,7),(88711,5,8),(88350,5,9),(88690,5,10),(87738,5,11),(86774,5,12),(44373,6,6),(89154,6,7),(88708,6,8),(88036,6,9),(87400,6,10),(87358,6,11),(87320,6,12),(44833,7,7),(88963,7,8),(88094,7,9),(87518,7,10),(87188,7,11),(86786,7,12),(0x7e992f,7,35),(0x1da504,7,48),(0x886cc,7,51),(44387,8,8),(88360,8,9),(88530,8,10),(87628,8,11),(86882,8,12),(44093,9,9),(88166,9,10),(87814,9,11),(87690,9,12),(0xfd59f,9,53),(43954,10,10),(87590,10,11),(87890,10,12),(44124,11,11),(88950,11,12),(6435,11,43),(0xecb3b,11,45),(44805,12,12),(0x19f1ef,12,43),(99633,12,45),(0x23b9c8,12,47),(5634,13,22),(27453,13,32),(42993,13,33),(0x9b3af,13,44),(72746,13,45),(0x3c85d,13,46),(0x8efe2,13,50),(62064,13,52),(0x224b4,14,35),(0x1d6e4,14,43),(0x27ac7,14,45),(0x21fdc,14,46),(0x5b1b0,14,47),(0x270a3,14,50),(0x86df7,14,51),(0x286fc,16,43),(0x2823c,16,45),(0x86f6f,16,47),(0x38561,16,49),(0x236f1,22,45),(87853,22,47),(50388,22,49),(0x69fb9,24,35),(0x719a6,24,46),(68664,29,29),(0x1c28c,29,45),(0x25934,31,49),(45103,32,35),(27014,32,53),(0x709e4,33,36),(0xbe6e1,35,43),(0x13d0cd,35,44),(0x1f3260,35,45),(0x14d63e,35,47),(0x2c300,35,49),(0x1c11bd,35,53),(0xb0493,36,49),(0x2c792e,36,51),(26500,39,43),(4639,39,49),(30384,39,51),(83506,39,53),(3068,40,47),(1543,40,49),(0x84d7f,43,46),(0x177deb,43,48),(0xd662a,43,53),(0x178c3a,44,44),(0xf5061,44,50),(0x1e4df1,45,46),(0xbaad3,45,48),(0x16d95a,46,47),(0x4dd0b,46,49),(0xaa7fc,46,53),(0x113323,47,48),(0x9893d,47,49),(0x55551,47,50),(0x3fe82,47,51),(0x1a01f,47,53),(0xf56c3,48,53),(0x1c00e,49,49),(0x2427c,49,53),(0x77b30,51,53),(0x155789,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(795,![28,15,5,35,23,-29,-22,-34,-28,-9,-5,21,40]),(534,![8,-6,-17,40,-21,-2,24,29,-5,-11,-29,-3,4]),(35627,![4,1,-1,1,0,-1,-3,2,2,-2,2,-2,-3]),(721,![10,-28,-17,-6,35,26,-19,-10,13,-7,-40,-24,7])]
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
theorem conclusion : AffineWireTree.Solves t1803 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1803

namespace W113Vega13.C00.N1805
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1805
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1805.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2875a,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020704013402]⟩,⟨2,0x55081,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0x238c2,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e020134020704]⟩,⟨2,9514,0x1000210111100,[.raw 2 0x1ff755f 8 0x12c020704013002]⟩,⟨2,0x1cad4,0x110201000111,[.raw 2 0x35fdfd5 8 0x13402012e020704]⟩,⟨2,89396,0x1001012110001,[.raw 2 0x1f775fd 8 0x132020704013502]⟩,⟨2,0x1e471,0x110102001110,[.raw 2 0x35dff57 8 0x135020132020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1805.length) := [(1936,0,0),(780,0,1),(3081,0,2),(2582,0,3),(1527,0,4),(2677,0,5),(1956,0,6),(4113,0,7),(2694,0,8),(3132,0,9),(2024,0,10),(2603,0,11),(1394,0,12),(1759,1,1),(1389,1,2),(1978,1,3),(3281,1,4),(2385,1,5),(2998,1,6),(1355,1,7),(2388,1,8),(2032,1,9),(2256,1,10),(2615,1,11),(2850,1,12),(0x1214a3,1,35),(1356,2,2),(3097,2,3),(2136,2,4),(2505,2,5),(2320,2,6),(3558,2,7),(2531,2,8),(2195,2,9),(1939,2,10),(2806,2,11),(1799,2,12),(0x63c89,2,34),(0x4a4d5,2,46),(0x3170ec,2,54),(1199,3,3),(1837,3,4),(2681,3,5),(2160,3,6),(2491,3,7),(2696,3,8),(2786,3,9),(2838,3,10),(2129,3,11),(1982,3,12),(1261,4,4),(2606,4,5),(2601,4,6),(1452,4,7),(2593,4,8),(2567,4,9),(3147,4,10),(1974,4,11),(2383,4,12),(0x5a801a,4,48),(0x112307,4,54),(1047,5,5),(2211,5,6),(2362,5,7),(2075,5,8),(2172,5,9),(2048,5,10),(2554,5,11),(2970,5,12),(1245,6,6),(1496,6,7),(2225,6,8),(2431,6,9),(2930,6,10),(2327,6,11),(2821,6,12),(1820,7,7),(2330,7,8),(3027,7,9),(1649,7,10),(1986,7,11),(2687,7,12),(0x137963,7,46),(0x196b1,7,50),(1037,8,8),(2182,8,9),(2045,8,10),(2563,8,11),(2954,8,12),(1048,9,9),(1900,9,10),(2695,9,11),(2470,9,12),(1431,10,10),(3355,10,11),(2434,10,12),(860,11,11),(2265,11,12),(799,12,12),(0x1fd288,12,47),(0xbde6a,13,35),(54785,13,49),(71488,14,22),(60964,14,26),(0xeaadd,14,35),(0x209c8,14,43),(0x55d5e,14,44),(0x5a07e,14,46),(0x9543a,14,47),(0x27533,14,49),(0x599b7,14,51),(0x30c17,15,51),(0x689d7,20,35),(62428,22,32),(0x8a787,22,43),(18544,22,47),(0xe16f3,24,47),(96974,24,50),(27133,24,54),(89771,25,35),(245,25,43),(0x9ed95,25,47),(2652,25,48),(0x1b071,25,50),(0x9148f,26,35),(0x9432a,26,36),(87151,27,35),(0x4ad0e,29,35),(0x114bf4,31,35),(0x1c656,32,46),(62685,33,34),(17356,33,36),(0x446f6,34,49),(0x77cdf,34,50),(20689,35,36),(0x1e490,35,41),(0x1a35a6,35,44),(0x4909b,35,49),(0xfda6a,36,43),(0x1c2320,36,49),(0x3e0fd,36,50),(0x19c57,36,53),(0x336bc,37,49),(19293,37,50),(15292,39,43),(6878,42,50),(0x87120,43,45),(0xdc013,43,53),(0xf9272,43,54),(0xa1993,44,47),(0x2d64f,44,48),(0x5223f,44,53),(0xe292e,44,54),(0xa02d4,45,50),(10860,45,54),(0x78e6a,46,47),(0x26d2c,47,47),(0x4c264,47,49),(0x55abf,47,50),(0x4eb04,47,51),(0x203ec1,47,54),(96057,49,49),(0x58fb3,49,54),(0x2bdd4,50,51),(0x173978,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(328,![6,11,7,21,20,-32,-12,-28,-32,-16,0,25,40]),(1566,![17,14,6,34,14,-16,3,-20,-16,-40,18,-10,25]),(3016,![11,-5,-15,2,4,-4,12,-2,-4,4,40,16,-30]),(75,![40,-40,31,25,-18,0,-14,30,0,-2,-6,3,-9]),(273,![18,-40,13,-14,-28,14,0,25,14,16,-19,-12,-1]),(407,![6,5,-40,-7,16,-7,4,35,-7,24,-16,38,-39]),(1146,![7,1,-9,-22,21,-7,-6,-23,-7,21,-40,-3,31]),(348,![22,-14,-4,-20,-15,7,-10,40,7,30,-25,-2,-17]),(648,![2,-8,17,-1,3,-5,-12,-10,-5,0,-39,-5,40]),(357,![2,26,25,-29,-26,5,-19,-23,5,32,30,-40,10])]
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
theorem conclusion : AffineWireTree.Solves t1805 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1805

namespace W113Vega13.C00.N1806
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1806
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1806.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x4d68ae2be848e3f4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020b04]⟩,⟨2,0x324a966c63d18b8c,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020c04]⟩,⟨2,0x1e74d2f27536f242,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020136020b04]⟩,⟨2,0x1ce2318ab1945b6a,0x1001200111000,[.raw 2 0x1f7f57f 25 0x12e020a3605340531052b1e240a22021e021b040e020d1915]⟩,⟨2,0x21aefedd9d9be26a,0x1001012110001,[.raw 2 0x1f775fd 8 0x132020704013502]⟩,⟨2,0x94594138a118fde,0x110102001110,[.raw 2 0x35dff57 8 0x135020132020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1806.length) := [(0xd77f48372a66e3b4,3,13),(0x10c9360f2d302ed48,3,33),(0x22d45d7e269b96d4,12,13),(0x305489229daaceb8,12,22),(0x19b0605a2a787df4,13,13),(0x193bc2900503bd128,13,35),(0x240b761f1edc9da2,13,44),(0x2d3cafcaa25bdf20,13,46),(0x20d2324f606aefd0,14,14),(0x1965955f31410006,15,49),(0x317a746126034f06,16,44),(0x26c0eaa83560cf2,16,47),(0x144c051573687b2e,18,47),(0xb7c5c19cdd2e8790,20,34),(0x53bd8bf5027119e0,20,35),(0x2b5dd9815b311f8e,20,46),(0x13ccc0bacab8620,20,49),(0x137607c09628915e0,21,35),(0x282bc4b0255a5468,21,49),(0x4fda51bd4d7543c,22,44),(0x3102cb46d28f67f0,23,34),(0xb6797d7b3f472c24,24,34),(0x1092bf0838814ccec,24,35),(0x1082a638f20690e6,24,46),(0x3c9cb584bdb05934,24,49),(0x50ff5cb378d66fe,24,50),(0x3e8d422bbefa907c,25,34),(0x3798d47af1bcd160,25,35),(0x12620f75827adaee4,25,36),(0xc5f645cb8a95878a,25,46),(0x8677dc0a82cacd0,25,50),(0x3a292851d3d348,26,40),(0x71fe8b28a11168c,26,44),(0x58ce604d7ec1ac5c,26,46),(0xbd6d76103bae244,26,50),(0x1f59539cc2f065e4,29,29),(0x10721f9b6e92a45cc,29,36),(0x64dec6da34f9f9f2,29,43),(0x264f19081ba59216,29,46),(0x10c11e6ecec4bd50,29,53),(0x36d6217065e3e730,30,36),(0x16ca8eec9f35923c,30,43),(0xaa4f84b207ecc6,30,49),(0x2930e42193dbc070,31,34),(0x69d294e4d3417ac4,31,49),(0x3bd40b03a5facc74,32,36),(0xf62e82c9a61f884,32,43),(0xaa49ed0dae5422,32,49),(0x5a6f10d74e0dde14,33,34),(0xec1c06749b0008d8,33,35),(0x4d8c8e24a83ad7b8,33,36),(0x102e1ad692c181fa,33,43),(0x7cb77345b814f74e,33,44),(0xa489d23354211460,33,46),(0xc407ce033e1fb40,33,49),(0x51e85a12d29213e,34,38),(0x6fc59b579b1487a,34,41),(0x7d4e405e40c55c0,35,38),(0x6d46f5121b3c5fc,35,41),(0x265698d96e8ca0354,36,43),(0x2767036de9c6d49ae,36,47),(0x3c9446ed3a10d31cc,36,54),(0x5c8aab73f4b74d,38,43),(0x1d09a1b7e05918ca,38,46),(0x1145832cc2f26bd8,39,54),(0xb36b44f534284a,40,44),(0x25d2e7692c2871f,40,47),(0x1cbc791c630f6eb,40,51),(0x1b434ae65b4b09c,40,54),(0x2425fa2a6f3622,41,46),(0x96e54a1afb93eb8,41,49),(0x3b536b80d60fe1e,42,49),(0x645fc73830e1f93,42,54),(0x3db3db85cf11e8e3,43,45),(0x20900dbb63f81218,43,53),(0x4036710f81606abc,43,54),(0x7138ffea9bec05dd,44,47),(0x7f141463b64efc66,44,49),(0x305619c9801402ff,46,54),(0x62bba7903aa227a5,47,48),(0x19859042b7b35cc6,47,52),(0xf9909f04f0a593a7,48,54),(0x19e1bb6832fad91b,49,54),(0xe5544396cf96355,50,51),(0x3ffd865eb4821f87,53,53),(0xf45ba302e1ef1a1e,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1806 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1806

namespace W113Vega13.C00.N1811
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1811
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1811.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x1e1c3,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0x4db85,0x110101021001,[.raw 2 0x35ddf7d 27 0x135020536193314320f2d052c041d061a041902150210020e2817]⟩,⟨2,0x67498,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12e0205360a24041f021b0215020d0f0d]⟩,⟨2,41048,0x1000100211100,[.raw 2 0x1fdfd5f 10 0x12c0201300223020706]⟩,⟨2,94216,0x1001001110021,[.raw 2 0x1f7d5fd 8 0x12d020004013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1811.length) := [(8601,0,0),(17270,0,1),(17181,0,2),(17317,0,3),(17241,0,4),(17030,0,5),(16989,0,6),(17057,0,7),(17050,0,8),(17128,0,9),(17056,0,10),(17388,0,11),(17401,0,12),(9249,1,1),(16975,1,2),(17357,1,3),(16767,1,4),(17212,1,5),(16493,1,6),(17683,1,7),(17214,1,8),(16834,1,9),(16266,1,10),(17418,1,11),(17193,1,12),(8629,2,2),(17154,2,3),(17190,2,4),(17103,2,5),(17202,2,6),(17096,2,7),(17131,2,8),(17209,2,9),(17317,2,10),(17181,2,11),(17232,2,12),(8695,3,3),(17320,3,4),(16888,3,5),(16818,3,6),(16929,3,7),(16863,3,8),(17058,3,9),(16866,3,10),(17652,3,11),(0xfce49,3,12),(0x23edd0,3,13),(0x6aba1,3,36),(8736,4,4),(16929,4,5),(17100,4,6),(16761,4,7),(16885,4,8),(17217,4,9),(17302,4,10),(17506,4,11),(17647,4,12),(8788,5,5),(17570,5,6),(17576,5,7),(17570,5,8),(17235,5,9),(17331,5,10),(16554,5,11),(16441,5,12),(8972,6,6),(17338,6,7),(17598,6,8),(17451,6,9),(17831,6,10),(16411,6,11),(16396,6,12),(8874,7,7),(17596,7,8),(17139,7,9),(17043,7,10),(16623,7,11),(16450,7,12),(8807,8,8),(17247,8,9),(17329,8,10),(16570,8,11),(16429,8,12),(8645,9,9),(17480,9,10),(16984,9,11),(16999,9,12),(0x9b153,9,45),(0x25199b,9,54),(8946,10,10),(16688,10,11),(16823,10,12),(9066,11,11),(18283,11,12),(9238,12,12),(0x119eef,12,46),(0x13229e,12,51),(26636,13,22),(29572,13,26),(0x9b389,13,35),(0x597c6,13,44),(7657,13,45),(0x1ffe2,13,46),(0x28e55,13,53),(5376,14,22),(35499,14,25),(28782,14,26),(64629,14,29),(13540,14,35),(0x102dec,14,46),(0x23efd,14,47),(0xf21f9,14,51),(0x2f4a2,14,53),(7048,14,54),(0xc96d0,15,35),(0x7ad32,16,35),(0x522a1,17,35),(0x778f3,18,45),(0x289b4,20,49),(0x36cf7,21,49),(0x12afd2,22,35),(0x348f9,22,49),(34685,23,50),(0x39774,24,45),(0x31625,25,25),(0x3b27e,25,45),(0x80532,25,49),(0x82147,25,50),(0x4f8dc,25,54),(39236,26,36),(0x1cf3e,26,45),(0x27bf4,26,54),(0x2eca7,27,45),(0x6aba0,27,54),(0x1188bc,29,35),(0x3344c,29,37),(0x1f3e0,29,45),(0x6697d,29,48),(0x21f1d,29,49),(54856,29,54),(26882,31,36),(0x91a29,31,50),(0x5ae67,31,54),(23838,32,49),(0x5b00a,33,36),(51652,35,38),(80507,35,42),(0x4bdf26,35,44),(0x1dacf2,35,46),(0x16d911,35,51),(0x2e7ba0,36,52),(48353,39,50),(1909,40,45),(868,40,52),(50271,40,53),(2029,42,50),(0x32a71c,44,46),(0xe7107,44,50),(0x3e2ea,45,48),(4956,45,49),(0x20385,45,51),(0x83c6e,45,54),(0x262ce4,46,46),(0xb255c,46,47),(0x278f69,46,50),(0x278c23,46,51),(0x19d7b4,47,48),(0x105ebc,47,49),(0x6f468,48,51),(22979,48,54),(0xf270e,49,50),(0xda8c6,49,51),(0x1d72b6,49,54),(0x3f210,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(852,![8,12,0,18,11,-22,-29,-18,-22,-8,-19,36,40]),(112,![0,40,-7,1,-15,8,-13,21,8,-9,-25,-3,-11])]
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
theorem conclusion : AffineWireTree.Solves t1811 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1811

namespace W113Vega13.C00.N1812
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1812
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1812.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x45ed3,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c0205360a33053205311423021f061d020d0f11]⟩,⟨2,69144,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013601330130022402230a]⟩,⟨2,43773,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,10643,0x100200111100,[.raw 2 0x37ff55f 12 0x12b02013601330130022408]⟩,⟨2,0x26902,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053314240a23041f021d021b020e0f0f]⟩,⟨2,0x43718,0x110101021001,[.raw 2 0x35ddf7d 27 0x13502193319320f2d0a2c052b0a22041d041a06190215040e2817]⟩,⟨2,59041,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x12e02053314242823041f021d021b020e0f0f]⟩,⟨2,96779,0x1001001110021,[.raw 2 0x1f7d5fd 8 0x12d020004013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1812.length) := [(7252,0,0),(14557,0,1),(14205,0,2),(14311,0,3),(14379,0,4),(14448,0,5),(14295,0,6),(14554,0,7),(14479,0,8),(14502,0,9),(14299,0,10),(14502,0,11),(14183,0,12),(7578,1,1),(14366,1,2),(14022,1,3),(14380,1,4),(14689,1,5),(13928,1,6),(14825,1,7),(14706,1,8),(14561,1,9),(13326,1,10),(14583,1,11),(13864,1,12),(7378,2,2),(14368,2,3),(14370,2,4),(14359,2,5),(14548,2,6),(14309,2,7),(14355,2,8),(14258,2,9),(14328,2,10),(14263,2,11),(14596,2,12),(7284,3,3),(14373,3,4),(14333,3,5),(14633,3,6),(14241,3,7),(14294,3,8),(14344,3,9),(14945,3,10),(14266,3,11),(14556,3,12),(0x2e879,3,14),(0x3a922,3,16),(7199,4,4),(14470,4,5),(14427,4,6),(14435,4,7),(14450,4,8),(14415,4,9),(14357,4,10),(14380,4,11),(14318,4,12),(7223,5,5),(14140,5,6),(14495,5,7),(14423,5,8),(14460,5,9),(13966,5,10),(14559,5,11),(14347,5,12),(7349,6,6),(14077,6,7),(14149,6,8),(14239,6,9),(15088,6,10),(14281,6,11),(14834,6,12),(0x115819,6,50),(7303,7,7),(14511,7,8),(14491,7,9),(13829,7,10),(14594,7,11),(14165,7,12),(7209,8,8),(14428,8,9),(14001,8,10),(14582,8,11),(14335,8,12),(7253,9,9),(14225,9,10),(14512,9,11),(14280,9,12),(0x11294d,9,45),(8034,10,10),(14155,10,11),(15040,10,12),(7212,11,11),(14035,11,12),(0xe1c94,11,45),(0x189a8a,11,53),(0x2b32ac,11,54),(7325,12,12),(0x49b1a,12,54),(0x147050,13,35),(0x379ce,13,46),(0x61d1e,13,54),(33917,14,26),(0x2014c,14,29),(0xb4df6,14,43),(0x3ced9,14,51),(0x70aa7,16,43),(0x9cbe0,18,51),(7201,22,39),(0x4d84a,23,35),(83916,24,36),(0x3c3a3,25,43),(0x680ea,25,45),(0x2dc8d,25,51),(0x763b5,27,35),(67582,27,45),(0x19f2cb,29,36),(7664,29,39),(0x71ce7,29,48),(0xc2d16,29,49),(0x9c96c,31,35),(0x17a09e,31,36),(62415,31,50),(22051,31,51),(0x86eba,32,48),(0xdc389,33,35),(0xa656a,33,46),(0x11e7d1,34,45),(67237,35,40),(0x19b32,35,41),(11726,35,42),(0x5baaeb,35,44),(0xbc3dd,35,49),(0x73ac7,35,52),(53805,35,53),(0xaf751,36,43),(0x1eb5f0,36,49),(0x26f390,36,51),(0x1e434d,36,52),(0x26d70f,36,54),(44024,37,54),(12150,39,43),(29537,39,50),(20448,39,51),(4483,41,45),(20798,42,43),(0xf48a4,43,43),(0x6d941,43,46),(0x29ed6,43,49),(0x56547,43,51),(0x26987,44,44),(0x5ddda,44,46),(0xd192d,45,46),(0x81aa4,45,48),(0xed264,45,49),(0x27fc9,45,50),(40497,45,51),(0x96c22,46,46),(0x70200,46,47),(0x126d11,46,50),(0x1055b2,46,51),(0x8839d,46,52),(0x6d4a9,47,48),(0x4ae6c,47,49),(0x994a9,48,51),(0x27bce,49,49),(0x147c82,49,50),(0x18cdbe,49,51),(0x43b00,49,53),(0x698f6,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(30403,![1,1,0,1,2,-3,-3,-2,-3,-1,-1,4,4]),(489,![9,14,0,14,17,-28,-26,-16,-28,-8,-10,37,40]),(1273,![6,28,-3,-13,1,10,-19,15,10,6,-40,9,-18]),(2890,![20,-3,-40,7,2,0,-8,6,0,15,20,14,-16])]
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
theorem conclusion : AffineWireTree.Solves t1812 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1812

namespace W113Vega13.C00.N1813
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1813
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1813.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x3f3c8,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,71740,0x1001010200110,[.raw 2 0x1f77fd7 21 0x13502013401310230012f012c0224042302000211]⟩,⟨2,0x2bcc8,0x1001010100210,[.raw 2 0x1f777f7 8 0x135020134020004]⟩,⟨2,0x58641,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053314240a23041f021d021b020e0f0f]⟩,⟨2,66241,0x110101011201,[.raw 2 0x35ddd7d 8 0x134020004013502]⟩,⟨2,61554,0x1001001110021,[.raw 2 0x1f7d5fd 8 0x12d020004013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1813.length) := [(6907,0,0),(14009,0,1),(13992,0,2),(13810,0,3),(13834,0,4),(14142,0,5),(13858,0,6),(14087,0,7),(14113,0,8),(13976,0,9),(13921,0,10),(13887,0,11),(13734,0,12),(0x8076f,0,35),(7023,1,1),(13941,1,2),(13897,1,3),(13937,1,4),(13910,1,5),(13997,1,6),(13936,1,7),(14007,1,8),(13987,1,9),(13990,1,10),(13980,1,11),(13879,1,12),(6930,2,2),(13769,2,3),(13896,2,4),(14099,2,5),(14026,2,6),(13981,2,7),(14190,2,8),(13964,2,9),(13837,2,10),(13989,2,11),(13742,2,12),(6906,3,3),(13834,3,4),(14189,3,5),(13850,3,6),(14289,3,7),(14184,3,8),(14066,3,9),(14091,3,10),(13907,3,11),(13566,3,12),(0x41091,3,13),(0x41438,3,35),(0x975f4,3,43),(0xc483b,3,45),(0x178e1d,3,47),(0x103995,3,50),(0x25f26,3,51),(0x2583b,3,53),(6935,4,4),(14154,4,5),(13864,4,6),(14143,4,7),(14083,4,8),(14038,4,9),(14031,4,10),(13899,4,11),(13740,4,12),(6896,5,5),(14105,5,6),(13681,5,7),(13737,5,8),(13890,5,9),(13840,5,10),(14028,5,11),(14434,5,12),(6946,6,6),(14015,6,7),(14060,6,8),(13942,6,9),(13863,6,10),(13913,6,11),(13814,6,12),(6954,7,7),(13663,7,8),(14004,7,9),(14170,7,10),(14014,7,11),(14345,7,12),(0x101ff8,7,49),(6864,8,8),(13831,8,9),(13839,8,10),(14021,8,11),(14402,8,12),(7014,9,9),(14093,9,10),(13953,9,11),(14079,9,12),(7156,10,10),(13960,10,11),(13947,10,12),(0xb5c75a,10,35),(6966,11,11),(13865,11,12),(6659,12,12),(0x8fd35,12,43),(0x2beccf,12,46),(0x9184c,12,51),(0x1df1c,13,26),(0x373cd,13,35),(0x8a05e,13,44),(0x22bd3,13,45),(0x2a423,13,46),(33963,13,47),(60030,13,50),(0x149a22,14,35),(0xbcb38,14,46),(0x8cf20,14,47),(0x312c1,14,50),(0x23747,16,35),(0x136ef4,18,35),(8970,19,49),(0x1f5a94,22,36),(64090,22,46),(18109,22,47),(0x1bf4d,22,51),(0x35d55,23,35),(0x14d777,24,35),(26095,25,43),(17580,25,49),(45670,26,36),(45952,26,45),(0x3ca47,28,49),(21253,29,40),(0x3d971,29,45),(0x65287,29,47),(0xbd2d3,29,48),(0x34cbf,29,49),(0x49dd8,29,53),(20727,30,49),(21777,31,49),(0x3bd9b,33,35),(0xe2c99,33,36),(0x317bd,33,49),(45199,34,46),(58534,35,40),(0x1b7163,35,44),(29478,35,48),(0x487e2,36,44),(0x1f54d5,36,49),(0x8a858,36,51),(0x54aa89,36,52),(68309,40,44),(39523,40,51),(9318,40,52),(46846,41,49),(3440,43,45),(75508,43,48),(0x3b4d1,43,53),(0x228f2b,44,46),(56504,45,45),(0x206ba,45,50),(0x80895,45,51),(91173,45,53),(0x191e7d,46,46),(0xe1cfa,46,47),(0x529f5,46,50),(0x139909,46,53),(0x56d1a,47,47),(0xd2c21,47,48),(0xc8a52,47,49),(0x29df9,47,53),(0xf0118,48,51),(0x196ea,49,49),(0xa75a4,50,53),(0x7f592,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(10423,![1,1,1,2,1,-3,-3,-2,-3,0,-2,4,4]),(2013,![15,2,12,24,15,-25,10,-22,-25,-6,0,6,40]),(456,![3,1,19,-15,-7,13,9,-24,13,-17,-40,0,3])]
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
theorem conclusion : AffineWireTree.Solves t1813 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1813

namespace W113Vega13.C00.N1814
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1814
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1814.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x22cdc,0x1000200111100,[.raw 2 0x1fff55f 25 0x12c020534053205310a30052f0525021f021d041b02191915]⟩,⟨2,0x1dca2,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020134020a020606]⟩,⟨2,43616,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x12c020f340a310f300a2f05255023021f041e041d081b020d2d17]⟩,⟨2,0x4f51e,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053314240a23041f021d021b020e0f0f]⟩,⟨2,0x429e0,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13402012a012901280127012614214620141a01af11]⟩,⟨2,5943,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013402]⟩,⟨2,71938,0x1002010111100,[.raw 2 0x1ff755f 8 0x133020304013002]⟩,⟨2,16170,0x1001001110021,[.raw 2 0x1f7d5fd 8 0x12d020004013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1814.length) := [(19042,0,0),(38747,0,1),(37967,0,2),(38119,0,3),(38414,0,4),(37827,0,5),(37749,0,6),(38260,0,7),(38129,0,8),(38220,0,9),(38345,0,10),(38443,0,11),(38029,0,12),(0x38060,0,45),(18896,1,1),(38512,1,2),(38132,1,3),(38441,1,4),(38028,1,5),(38404,1,6),(37799,1,7),(37674,1,8),(38181,1,9),(37958,1,10),(38100,1,11),(38676,1,12),(18644,2,2),(37668,2,3),(38795,2,4),(38190,2,5),(37696,2,6),(37553,2,7),(38169,2,8),(38692,2,9),(38464,2,10),(39104,2,11),(37598,2,12),(18866,3,3),(38626,3,4),(38313,3,5),(38012,3,6),(37599,3,7),(38062,3,8),(38660,3,9),(38262,3,10),(38718,3,11),(0x400fee,3,12),(0x1c8637,3,14),(0x6f8a6e,3,36),(10274,3,40),(0x1f1198,3,44),(0x27e700,3,47),(0x3e5407,3,49),(19269,4,4),(37545,4,5),(37645,4,6),(38258,4,7),(37743,4,8),(37890,4,9),(37773,4,10),(38183,4,11),(38797,4,12),(19303,5,5),(38493,5,6),(38581,5,7),(38671,5,8),(38046,5,9),(38250,5,10),(37878,5,11),(37952,5,12),(19186,6,6),(38593,6,7),(38739,6,8),(38185,6,9),(38710,6,10),(38064,6,11),(37648,6,12),(0x74d0f,6,35),(18869,7,7),(38238,7,8),(38603,7,9),(38571,7,10),(38447,7,11),(37855,7,12),(19215,8,8),(38223,8,9),(38236,8,10),(37828,8,11),(38109,8,12),(18878,9,9),(37947,9,10),(37821,9,11),(38544,9,12),(19152,10,10),(37548,10,11),(38402,10,12),(0x10c699,10,47),(18818,11,11),(38820,11,12),(18849,12,12),(0x1ab26,12,46),(0x426fe,12,51),(0x99baf,13,46),(23814,13,47),(41811,13,49),(17292,13,51),(0x15e4ce,14,35),(0x3eed1,14,44),(0x404d6,14,45),(0xa1f3b,14,46),(0x201cd,16,47),(55517,16,49),(28576,18,45),(57021,18,47),(0x70d94,22,52),(7105,23,45),(0x2e50d,24,52),(95468,25,50),(0x88a4d,25,52),(35613,26,45),(82512,26,52),(19349,28,45),(0x4e467,29,36),(792,29,39),(24497,29,45),(0x5229d,29,48),(0xad442,29,49),(5201,29,50),(0x4fbb4,29,52),(28382,30,47),(0x31c13,31,47),(74912,31,50),(0x1b239,31,52),(0x196e5,32,32),(1301,32,47),(0x53ad8,32,50),(12134,33,39),(0x26971,33,45),(0x6c38d,33,47),(94942,33,49),(0xe6f46,33,52),(6931,35,38),(18608,35,39),(33498,35,40),(0x10a113,35,44),(0x464e65,35,46),(0x7c5f3,35,47),(0x2a506e,35,49),(0x23c78d,36,49),(37798,39,43),(22455,39,51),(8580,40,47),(0x1a0ec,40,51),(0x141f54,44,46),(0x4e770,45,45),(11154,45,46),(0xf0c27,45,47),(0x3fbbe,45,51),(0x274c95,46,46),(15250,46,49),(0xa9be8,47,48),(0x1c946,49,49),(0x35d46,49,50),(0x6210d,50,51),(0x117eb4,50,52),(0x48b15,51,52),(0xb2a1f,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(305,![14,-4,0,10,11,-17,-22,-24,-20,-7,-5,38,40]),(413,![6,-9,40,28,-18,-5,7,21,-3,-22,-21,-28,28]),(666,![16,15,15,13,38,-35,-40,-21,-33,-3,-21,28,30]),(81230,![1,1,0,2,0,1,1,-1,0,-4,1,-2,2]),(648,![16,16,-22,-20,12,-21,13,1,-10,2,40,-1,-2]),(115,![26,-40,6,-17,11,13,29,-28,-18,13,-8,-8,12])]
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
theorem conclusion : AffineWireTree.Solves t1814 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1814

namespace W113Vega13.C00.N1816
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1816
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1816.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x1169e6b7,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e0207040134020004]⟩,⟨2,0x140919b3,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0x41054f0,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e0201340207020006]⟩,⟨2,0xd1e0bdc,0x110201000110,[.raw 2 0x35fdfd7 27 0x134020a310530052f0a2e0a240a22021904180216020e14001417]⟩,⟨2,0x4666810,0x1001210111001,[.raw 2 0x1f7757d 27 0xa310530052f0a2e0a240a22021904180216020e14001417013402]⟩,⟨2,0x9300b9,0x111211000011,[.raw 2 0x3575ff5 8 0x130020704012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1816.length) := [(0x188576,0,0),(0x311140,0,1),(0x310ee6,0,2),(0x310f6f,0,3),(0x310fc9,0,4),(0x311083,0,5),(0x311266,0,6),(0x311100,0,7),(0x3110b7,0,8),(0x3110ae,0,9),(0x311026,0,10),(0x3110a8,0,11),(0x310d92,0,12),(0x1887c1,1,1),(0x310f5a,1,2),(0x310fdf,1,3),(0x310d89,1,4),(0x311100,1,5),(0x310f3a,1,6),(0x31130c,1,7),(0x311130,1,8),(0x311244,1,9),(0x311096,1,10),(0x310ef4,1,11),(0x310cf2,1,12),(0x1887d6,2,2),(0x310f33,2,3),(0x3111a1,2,4),(0x311083,2,5),(0x311126,2,6),(0x310e4f,2,7),(0x311078,2,8),(0x310f82,2,9),(0x31102c,2,10),(0x310ff6,2,11),(0x311049,2,12),(0x16a258ac2,2,34),(0x240f5e0,2,40),(0xe6cd0aac,2,46),(0xbda60ac9,2,51),(0x18869b,3,3),(0x31103a,3,4),(0x3110fe,3,5),(0x310fd9,3,6),(0x31109e,3,7),(0x3110ea,3,8),(0x311340,3,9),(0x310e5b,3,10),(0x31104d,3,11),(0x310e0a,3,12),(0x344681b0,3,13),(0xed03d26,3,25),(0x3450e12e,3,34),(0x256ebf63b,3,36),(0xec525a2,3,50),(0x77cd56e6,3,52),(0x188657,4,4),(0x3111e6,4,5),(0x3111ee,4,6),(0x311107,4,7),(0x3111d0,4,8),(0x310d6e,4,9),(0x3112d7,4,10),(0x310d57,4,11),(0x310edd,4,12),(0x188750,5,5),(0x310f48,5,6),(0x310e34,5,7),(0x310e7e,5,8),(0x310eed,5,9),(0x310f21,5,10),(0x3110e0,5,11),(0x3112c8,5,12),(0x1886a3,6,6),(0x310f12,6,7),(0x310f4e,6,8),(0x31107a,6,9),(0x310d3f,6,10),(0x311107,6,11),(0x3112f8,6,12),(0x1887ba,7,7),(0x310e23,7,8),(0x31112c,7,9),(0x31107d,7,10),(0x311173,7,11),(0x310fbe,7,12),(0x50c87eb,7,47),(0x188741,8,8),(0x310ee4,8,9),(0x310f22,8,10),(0x3110f5,8,11),(0x3112c9,8,12),(0x1886a3,9,9),(0x3114dd,9,10),(0x310f4f,9,11),(0x310e42,9,12),(0x1c4bab9b,9,13),(0x57d4e785,9,34),(0x87623a84,9,35),(0x7d8a8bf,9,49),(0x18844f,10,10),(0x311294,10,11),(0x311271,10,12),(0x18874c,11,11),(0x310e55,11,12),(0x2ca8a517,11,45),(0x1886d2,12,12),(0x18ae556f0,12,35),(0x5047b2b2,12,43),(0x19e8a41,13,26),(0x3e5169d5,13,35),(0x407a66d,13,45),(0x1db05d22,13,46),(0x132a81d,13,49),(0x19f2c3fa,14,24),(0x65a945a,14,26),(0xe523140,14,44),(0x4fe24fc,14,45),(0x33e2264,14,46),(0x4cbf24ad,14,47),(0x539eef8,16,47),(0xc9da72d,18,49),(0x790c660,19,35),(0x28ec91d2,20,35),(0x30e559,20,49),(0xacd99,21,35),(0x135960cb,22,47),(0xe478ce2,22,49),(0x1f21cb4b,23,35),(0x933e2b2,23,49),(0x1e7c63,24,40),(0x31866ad5,24,46),(0xa23e270,24,47),(0x10b9c36c,24,51),(0x150cc61,25,29),(0x20e1ecb8,25,46),(0x4510d0c,25,47),(0x284ed4d0,26,35),(0x6e900f,26,40),(0x5f2a4ac,26,52),(0xcb21c46,29,51),(0x19bc733c,29,52),(0x35ecdd6d,32,34),(0x90fab25,32,36),(0x349f0d9b,33,35),(0x7ea231a,33,52),(0xbcdff6,34,45),(0x226e16a2,34,47),(0x1fdd84d,35,37),(0xdf937e,35,38),(0x583f535,35,39),(0x35c6c193,35,47),(0x273d4d8,36,43),(0x82e4ee4,36,47),(0x78a617,39,49),(0x1261c0,40,43),(0xd63747,40,45),(0x25cd22c,40,49),(0x205c64f,42,47),(0x2b6582f7,43,51),(0x8ebf67a3,44,46),(0x14f686d4,45,51),(0x1d006197,45,52),(0x10f67afb6,46,47),(0xf7c1645,46,49),(0x1f79a9c8,46,52),(0x8907eebf,47,49),(0x21b5b247,48,49),(0x744390,49,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x226721,![0,8,8,25,9,-17,9,-17,-17,-27,-2,2,40]),(0x85f86,![33,-4,17,14,21,-14,-29,-21,-14,-20,-10,6,40]),(0x2de8d,![18,-25,15,16,-31,11,11,5,11,-38,40,-27,0]),(0x152458,![36,7,-40,-17,13,-7,8,-29,-7,15,40,0,-10]),(0x7ddcf,![7,-26,23,9,11,2,3,-24,2,-38,-1,-8,40]),(0x21b1b8,![26,-18,10,-15,-4,5,-16,11,5,30,-40,-4,17]),(0x81f2bef,![1,0,-3,-3,3,0,1,-4,0,2,0,1,0])]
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
theorem conclusion : AffineWireTree.Solves t1816 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1816

namespace W113Vega13.C00.N1820
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1820
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1820.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x6d1d0,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0x549aa,0x110101021000,[.raw 2 0x35ddf7f 25 0x137020a350a320a2c052b0a22041d041a06190215040e1915]⟩,⟨2,74443,0x1001001110021,[.raw 2 0x1f7d5fd 10 0x1350133012d06013202]⟩,⟨2,0x203fc,0x110110001120,[.raw 2 0x35d7f5f 10 0x1320201350133012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1820.length) := [(6325,0,0),(12623,0,1),(12612,0,2),(12542,0,3),(12502,0,4),(12527,0,5),(12607,0,6),(12726,0,7),(12607,0,8),(12755,0,9),(12616,0,10),(12692,0,11),(12529,0,12),(0x56668,0,14),(6326,1,1),(12539,1,2),(12675,1,3),(12561,1,4),(12573,1,5),(12526,1,6),(12625,1,7),(12569,1,8),(12766,1,9),(12639,1,10),(12659,1,11),(12536,1,12),(6301,2,2),(12582,2,3),(12668,2,4),(12595,2,5),(12677,2,6),(12536,2,7),(12623,2,8),(12413,2,9),(12604,2,10),(12548,2,11),(12671,2,12),(0x20a30,2,42),(6359,3,3),(12569,3,4),(12654,3,5),(12465,3,6),(12602,3,7),(12586,3,8),(12787,3,9),(12592,3,10),(12634,3,11),(12557,3,12),(0x12959b,3,14),(0x92cb6a,3,34),(0x7d7ef,3,50),(6320,4,4),(12627,4,5),(12683,4,6),(12616,4,7),(12615,4,8),(12519,4,9),(12518,4,10),(12586,4,11),(12629,4,12),(6315,5,5),(12624,5,6),(12568,5,7),(12612,5,8),(12513,5,9),(12603,5,10),(12575,5,11),(12642,5,12),(6374,6,6),(12531,6,7),(12602,6,8),(12274,6,9),(12593,6,10),(12489,6,11),(12730,6,12),(0x2b6a4c,6,34),(0xfacbd,6,50),(6305,7,7),(12556,7,8),(12709,7,9),(12614,7,10),(12604,7,11),(12541,7,12),(6317,8,8),(12513,8,9),(12615,8,10),(12563,8,11),(12620,8,12),(6612,9,9),(12655,9,10),(12781,9,11),(12312,9,12),(0x149175,9,50),(6325,10,10),(12624,10,11),(12605,10,12),(6317,11,11),(12533,11,12),(0x1d64c,11,22),(99258,11,35),(0x22b89f,11,44),(0x143111,11,45),(6372,12,12),(0x29597f,12,35),(0x7f8b5,13,35),(0x315eb,13,46),(0x241c1,14,14),(96661,14,43),(0x186d02,14,44),(55541,14,45),(46637,14,51),(0x58aa4,14,52),(0x2a4e8,14,54),(0x3fd0b,15,35),(5461,16,35),(0xa53d2,19,35),(0x1b4d8,21,49),(26525,22,39),(0x23a37,22,51),(47703,23,55),(0x7b839,24,35),(13116,24,49),(0x3f6a2,25,45),(0x2f391,25,46),(0x6aac1,25,48),(68774,25,49),(23087,25,55),(10106,26,42),(84027,26,46),(0x8dd89,26,49),(41643,26,51),(18121,27,39),(0x7caa1,27,48),(0x731a5,27,49),(0xac886,29,35),(9096,29,39),(0x64ff6,29,49),(68141,32,49),(0x2c56b,33,46),(15779,33,49),(43747,35,42),(0x8c4fa,35,46),(0x1220ae,35,48),(0x257ef6,35,53),(0x1323fb,36,43),(18261,36,45),(28860,39,43),(17376,39,53),(55284,39,55),(82634,40,55),(23503,42,43),(327,42,45),(10573,42,54),(0x9b4ac,43,51),(0x2cfae,43,52),(0x43b664,44,46),(92838,44,49),(0x2572a1,44,51),(0x4808b,45,45),(0x761ac,45,46),(0xdd2dd,45,49),(0x1e5f2d,46,50),(0x3a07e0,46,53),(0xe0c44,46,55),(0x2495f,47,48),(0x70398,47,55),(0x1fffea,48,48),(0xa2617,48,55),(0x108cd4,49,50),(0x207fd5,49,53),(0x18d773,50,51),(62275,50,52),(0x17ddf0,51,52),(0x15b30c,51,53),(0x2b9d6f,51,55),(0x79be6,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(61774,![1,3,0,1,2,-2,-2,-3,-2,-1,-2,3,4]),(2172,![9,10,-11,11,-5,-5,-21,7,-5,40,2,11,-18])]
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
theorem conclusion : AffineWireTree.Solves t1820 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1820

namespace W113Vega13.C00.N1822
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1822
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1822.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x10f37f665978128c,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0xfbdeb924fda7fb4,0x1000100211100,[.raw 2 0x1fdfd5f 10 0x12c0201300223020706]⟩,⟨2,0x3188ffc5ac28bda,0x1001001110021,[.raw 2 0x1f7d5fd 23 0x5380533052d052c052b021d04190215020e0f13013202]⟩,⟨2,0x7069ed410438276,0x1001001112001,[.raw 2 0x1f7d5fd 8 0x138020604013202]⟩,⟨2,0x523e80aa2e3ce38,0x110101011200,[.raw 2 0x35ddd7f 6 0x13602013702]⟩,⟨2,0x93cad289b848b0c,0x1001000112001,[.raw 2 0x1f7f5fd 8 0x138020132020604]⟩,⟨2,0x1182ab6058e7d68,0x110110001120,[.raw 2 0x35d7f5f 23 0x1320205380533052d052c052b021d04190215020e0f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1822.length) := [(0x3c8dc706070c58c,9,25),(0x4aae579a4a26a3c,13,13),(0x4966fd571e6b2b8c,13,35),(0x3882b1d468a26bc0,13,36),(0x1501d5be81b4e5f2,13,45),(0x188226b1843f254,13,49),(0x132fb4330b583272,13,50),(0x3bb5dcf0d20f5a,13,51),(0x3d32f2dd6a3c758,13,54),(0xd439dc8457ecec,13,56),(0xa034d31617304e0,14,14),(0x20b8314c1c147f86,14,44),(0x45b2e31aa72a30bc,14,56),(0x11ebf41cd33f7190,15,45),(0x22943f0233e13144,15,50),(0x2df08ab5bb5900c8,15,56),(0xa819af79018b9a2,16,45),(0x16f44a23b8146af0,16,50),(0x66cc2edeaf215f8,19,35),(0x10e0b0fb709c7f80,19,56),(0x5bce4a48f295fce,21,56),(0x5747053cb703e66,23,47),(0x41effe6531f59530,24,35),(0x274eb3e5075a0e,24,39),(0x1dd35cc9fd9bddbc,24,46),(0x1589fcf0f1a98df4,24,48),(0x2847d1f2247e61e,24,49),(0x73f4ef59513a2cc,25,27),(0x13e55ff074126840,25,35),(0x41496d6791f41c,25,38),(0x3bf59b544455a72,25,43),(0x19c8224742cd1f9e,25,46),(0x175eb0943d23ca88,25,47),(0x23ba331629303cd4,25,48),(0x298f04b8dba2de5a,25,49),(0x151b13a306017ba,26,56),(0x3f991ebf6c2586ea,27,48),(0xc51f2be06cca0a,27,49),(0x3a708d709032ba20,29,35),(0x196a596c954e983a,29,46),(0x16c42721a35381f0,29,47),(0x15285e405332d5d2,29,48),(0x1bddd86ef25b23f8,29,49),(0x8cf9fc3dbfe53aa,31,47),(0x1a1531d9cf7fb02,31,50),(0x39ae7cbbddae030,32,45),(0x1ae3f0bdd3518a8,32,47),(0x1e82045074050d48,33,56),(0x51bc5e9e3999da74,34,46),(0x2286eb3af848fb8,34,48),(0x92b2c8a2e10e25a,35,39),(0x3dee784e7feebfa,35,41),(0x5496f0323599c4e,35,42),(0x2e6c1398fd40ae72,35,46),(0x1d5a125ded461c5a,36,43),(0x42011512766a636,37,43),(0x38c8f954c2eb1312,37,53),(0x720bc954d0e7ae7f,37,54),(0xcfad6e914626f2,39,44),(0x24670bb2e15607b,39,50),(0x1c280c784e9e252,39,53),(0xafd3a01ee8c6ae,39,54),(0x19f9d99832a6d7e,40,50),(0x1c487a6177e6759,40,56),(0xcaa86cca966293,41,50),(0x62a7df8f5fc913,41,56),(0x15ed8b0133371cd,42,50),(0x4872089d29a47cf,43,46),(0x30d91498e4326950,43,51),(0xb5bf93bb29317a7,44,45),(0x186db074206fa65b,45,45),(0x4e98945466eb56a,45,49),(0x35b7e36ba3ec43a4,45,51),(0x16039d0a40dd677d,45,54),(0x2674ed384a1a823,47,47),(0x2674ed384a1a823,47,49),(0x15a31a701eb6439a,47,51),(0x51d833dee9d0c66,47,54),(0x2e1da31480c12d15,49,50),(0x2738152594ca5764,49,53),(0x43591a43f236950b,49,54),(0x143d275c7baefe3e,50,51),(0x4de06a08b3a690ce,51,54),(0x3d278f8415272fd,53,56),(0x56b41cd3fe0486cb,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1822 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1822

namespace W113Vega13.C00.N1823
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1823
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1823.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x100d1d60,0x1000200111100,[.raw 2 0x1fff55f 15 0x12c020138013701310230012f020b]⟩,⟨2,0x9099247,0x1000100211100,[.raw 2 0x1fdfd5f 17 0x12c020138013701310230012f0423020d]⟩,⟨2,0xc3ecfe5,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12e020538053514240a23041f021d021b020e1411]⟩,⟨2,0x756f624,0x110101011200,[.raw 2 0x35ddd7f 6 0x13602013702]⟩,⟨2,0xadda33d,0x1001020111001,[.raw 2 0x1f7f57d 6 0x13402013802]⟩,⟨2,0x410b113,0x1001001110021,[.raw 2 0x1f7d5fd 10 0x1350133012d06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1823.length) := [(0x444d9,0,0),(0x8865a,0,1),(0x8818d,0,2),(0x883fc,0,3),(0x88806,0,4),(0x883e0,0,5),(0x8841a,0,6),(0x886b5,0,7),(0x883b6,0,8),(0x87e26,0,9),(0x8814d,0,10),(0x8848c,0,11),(0x88167,0,12),(0x44261,1,1),(0x882ed,1,2),(0x88408,1,3),(0x885bc,1,4),(0x883ef,1,5),(0x88430,1,6),(0x88505,1,7),(0x88425,1,8),(0x881b8,1,9),(0x88331,1,10),(0x88492,1,11),(0x882f3,1,12),(0x44291,2,2),(0x88456,2,3),(0x88273,2,4),(0x88424,2,5),(0x88499,2,6),(0x882fe,2,7),(0x8848e,2,8),(0x88641,2,9),(0x8857a,2,10),(0x883ff,2,11),(0x88550,2,12),(0x441f5,3,3),(0x883ca,3,4),(0x88419,3,5),(0x8834e,3,6),(0x883d9,3,7),(0x8841f,3,8),(0x88582,3,9),(0x88471,3,10),(0x88460,3,11),(0x88459,3,12),(0x1a0a2253,3,13),(0x2197bb388,3,36),(0x4433b,4,4),(0x883b6,4,5),(0x88338,4,6),(0x885ad,4,7),(0x883d8,4,8),(0x8813c,4,9),(0x88277,4,10),(0x884ee,4,11),(0x88221,4,12),(0x44221,5,5),(0x88412,5,6),(0x88422,5,7),(0x88433,5,8),(0x884c1,5,9),(0x8846b,5,10),(0x88420,5,11),(0x8844f,5,12),(0x4410c,6,6),(0x8836b,6,7),(0x88402,6,8),(0x88728,6,9),(0x884bf,6,10),(0x884d4,6,11),(0x88465,6,12),(0x4428c,7,7),(0x883f2,7,8),(0x88271,7,9),(0x88304,7,10),(0x88483,7,11),(0x882f6,7,12),(0x44208,8,8),(0x884ad,8,9),(0x88443,8,10),(0x88404,8,11),(0x88433,8,12),(0x44315,9,9),(0x88633,9,10),(0x8827c,9,11),(0x886ff,9,12),(0x1517b9f,9,35),(0x44299,10,10),(0x8838b,10,11),(0x8858c,10,12),(0x441ef,11,11),(0x883e5,11,12),(0x135aef92,11,22),(0x1a608798,11,24),(0x26c716e,11,54),(0x442d8,12,12),(0x5c0e07a,12,43),(0x178eed89,12,45),(0x28700f8d,13,35),(0x19b0487b,13,44),(0x11c1caa6,13,45),(0xbc9bd78,13,47),(0x26540521,13,52),(0x123c14bf,13,54),(0x1a4f3c43,14,35),(0xcb800d6,14,44),(0xa5c06d1,14,46),(0x378d3a91,17,35),(0x11a205d3,20,35),(0x6969c3,22,50),(0x11f2784c,23,35),(0x2125c99,23,50),(0x5fdd436,24,35),(0xc286505,24,37),(0xb5ba424,25,29),(0x4dbc425,25,49),(0xe731bab,25,50),(0x276f4353,26,35),(0x2666817,26,37),(0x4f36e4,26,40),(0x2cc9b9d,27,48),(0x177e56b0,27,56),(0xdc75091,29,37),(0x31585419,29,48),(0x2a93965d,29,49),(0x2a800a0,29,56),(0xbea4ca9,30,50),(0x135801e,31,50),(0x3371e0c3,34,52),(0xe641d1,35,38),(0x8adab32,35,41),(0x25ea0d9b,35,45),(0x7465f209,35,54),(0x83e95a79,35,56),(0x2e6ae41e,36,43),(0x156161,36,45),(0x43ced50,36,49),(0xe180394,36,52),(0x171fd56b,36,54),(0x16d42328,37,54),(0x102b383,39,43),(0xb73c8e,39,50),(0x7dd3c3,40,45),(0xdc84e6,40,54),(0xb46c120,43,45),(0x20137c0f,43,46),(0x7fdf017,43,47),(0x39118917,43,51),(0x7dcf127,43,52),(0xbab67df,44,45),(0x452224b5,44,46),(0x1defcedd,44,49),(0x4f72513b,44,51),(0xab893153,45,46),(0x102de9c4,45,47),(0xdc7315a,45,49),(0x4a6183c3,45,51),(0x3ffb65ae,46,47),(0x5c78f0cd,46,50),(0xcc66487f,46,53),(0x53d89bb3,46,54),(0x13e7ee81,47,49),(0x5dd20085,47,51),(0x2d3e82ef,48,50),(0x1fd2df2f,49,49),(0xe7b87ad,49,54),(0x16598115,49,56),(0x286470a6,50,51),(0x1fecb310,50,52),(0x217930b,50,55),(0x14271299,51,53),(0x1efae45e,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x13dba4,![2,8,10,20,15,-26,-9,-21,-26,-11,-3,25,40]),(0x98399,![20,6,-2,-15,-5,-3,-40,-4,-3,39,3,16,-6]),(0x63649,![40,16,-17,-4,25,-3,-7,16,-3,-33,-18,6,-20])]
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
theorem conclusion : AffineWireTree.Solves t1823 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1823

namespace W113Vega13.C00.N1824
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1824
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1824.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x542c1,0x1000200111100,[.raw 2 0x1fff55f 25 0x12c020536053205310a30052f0525021f021d041b02191915]⟩,⟨2,0x347e7,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b0214362333192f0f250a240220021d0a191815020d5515]⟩,⟨2,0x3e130,0x1001010110102,[.raw 2 0x1f775df 6 0x13502013302]⟩,⟨2,0x1a90b,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013602]⟩,⟨2,925,0x111211000011,[.raw 2 0x3575ff5 25 0x536053205310a30052f0525021f021d041b02191915012c02]⟩,⟨2,11877,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13602012a012901280127012614214620141a01af11]⟩,⟨2,64348,0x1011011200011,[.raw 2 0x1d75ff5 25 0x14362333192f0f250a240220021d0a191815020d5515012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1824.length) := [(2376,0,0),(5218,0,1),(4963,0,2),(5166,0,3),(5232,0,4),(4825,0,5),(4657,0,6),(4958,0,7),(5420,0,8),(6105,0,9),(4838,0,10),(5648,0,11),(4914,0,12),(0x104030,0,47),(3002,1,1),(3881,1,2),(5374,1,3),(5200,1,4),(5239,1,5),(5659,1,6),(5620,1,7),(5434,1,8),(5051,1,9),(4874,1,10),(4010,1,11),(4992,1,12),(3352,2,2),(4394,2,3),(4728,2,4),(5568,2,5),(4686,2,6),(4839,2,7),(5031,2,8),(5782,2,9),(5273,2,10),(6169,2,11),(4727,2,12),(0x1893c,2,39),(0x8cd04d,2,54),(2818,3,3),(5260,3,4),(5002,3,5),(5727,3,6),(5199,3,7),(5439,3,8),(5106,3,9),(4872,3,10),(4386,3,11),(5292,3,12),(0x9cf3d,3,14),(0x17fd73,3,36),(0x244a0f,3,50),(2306,4,4),(5462,4,5),(5945,4,6),(5709,4,7),(5608,4,8),(5325,4,9),(5206,4,10),(3868,4,11),(4850,4,12),(2312,5,5),(4056,5,6),(4600,5,7),(4847,5,8),(5243,5,9),(5259,5,10),(6537,5,11),(5245,5,12),(2137,6,6),(4327,6,7),(4933,6,8),(5244,6,9),(4755,6,10),(6455,6,11),(5913,6,12),(2336,7,7),(4895,7,8),(4993,7,9),(5062,7,10),(6176,7,11),(5292,7,12),(2173,8,8),(3898,8,9),(5270,8,10),(5538,8,11),(6200,8,12),(1669,9,9),(5403,9,10),(5137,9,11),(6265,9,12),(2639,10,10),(5848,10,11),(4746,10,12),(0x2799f,10,47),(1833,11,11),(4116,11,12),(2083,12,12),(0x3f377,13,35),(11026,13,47),(0x38f43,13,49),(66789,14,24),(0x23933,14,31),(0x7b866,14,32),(0x8f676,14,44),(0x90f21,24,35),(0x2e6e8,24,37),(1134,24,38),(26103,24,40),(0x83d38,24,51),(27094,25,47),(0x1a555,26,37),(17427,26,38),(348,26,40),(0x907a2,26,54),(0x1f662,29,32),(9111,29,35),(0x71388,29,45),(13986,29,46),(0x60563,29,47),(0x6add2,29,49),(0x8c263,29,51),(0x4beb8,29,54),(0x190bd,32,32),(12766,32,38),(1896,32,43),(0x1e4f0,32,50),(2015,33,39),(16573,33,40),(0x4df55,33,46),(0xb1dea,33,51),(0x2df8f,33,54),(0x2c96c0,35,44),(0x532b9,35,45),(0xfacbc,35,47),(0x17cdde,35,49),(0x55c29,36,49),(45931,38,43),(8040,38,50),(14417,39,53),(32599,40,45),(37180,40,47),(0x6df2b,43,43),(0x74e58,43,44),(0xdc9bc,43,49),(0x2afa8,43,50),(0x237741,44,44),(0xef417,44,45),(0xd84a2,44,47),(24092,44,49),(0x7dfa1,45,45),(0x6591a,45,46),(0x123010,45,47),(0xf5d2d,45,51),(0x6f9ee,45,54),(0xfcebf,46,49),(0x119116,46,50),(0xe9c8a,46,53),(0x4065f,47,47),(0x1b0293,47,51),(0xb5c62,47,54),(401,48,50),(0xe6dc5,49,51),(0x5d306,49,54),(0x23209,50,50),(78313,50,51),(0xb2eae,51,53),(61250,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(9465,![0,1,0,1,2,-3,-2,-2,-3,-2,-1,4,4]),(804,![1,11,2,14,22,-27,-25,-23,-26,-21,-5,37,40]),(224,![23,-9,10,-5,-1,19,17,7,-21,-40,5,-20,15]),(1214,![7,-18,23,19,8,-20,3,-23,-16,-2,-15,11,40]),(71663,![2,0,2,1,-3,0,3,3,-1,-2,3,-4,2]),(228,![21,4,19,7,-34,-1,28,26,-8,-21,27,-40,21]),(657,![2,-29,40,-23,-14,18,-8,1,-5,6,12,18,-15])]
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
theorem conclusion : AffineWireTree.Solves t1824 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1824

namespace W113Vega13.C00.N1825
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1825
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1825.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0xc3d90a5337c9f48,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0x662a030b5eff524,0x1000210111100,[.raw 2 0x1ff755f 8 0x12c020704013002]⟩,⟨2,0x7bc92cf6c5b6970,0x1001010112001,[.raw 2 0x1f775fd 8 0x134020135020204]⟩,⟨2,0x6e2e3b26ed88e20,0x110101002110,[.raw 2 0x35ddfd7 8 0x135020204013402]⟩,⟨2,0x33b43952446a90,0x111201000011,[.raw 2 0x357dff5 8 0x13002012c020704]⟩,⟨2,0x1807abcf93721e4,0x111211000011,[.raw 2 0x3575ff5 8 0x130020704012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1825.length) := [(0xa944cad7dd0b1a8,0,47),(0x627d59f5cf07df88,2,34),(0x51b0cae22e2df80,2,40),(0x76dde2b6bbc4c04,2,42),(0xb24a7e715636ccb4,2,53),(0x2530f7ed4223438,4,22),(0x4e85a76941d1f300,4,52),(0x19e6e9f5610f555a,4,53),(0xeae4dd3a6e6f4,13,13),(0xa46a21f73459d20,13,14),(0x1e94495bbb1b38bc,13,35),(0x2af2a9dbc1ab6ac6,13,44),(0x5f0ead55c1c36f4,13,47),(0x33262fd26289522,13,52),(0x1b07906898a1ef38,13,53),(0x9b4ba07b2cdcc0,14,25),(0x5fac0fa033278e8,14,26),(0x5c7a4f7a55958a0,14,33),(0x2e040a9d5ec54b48,14,35),(0x3b8462191c0e9af0,14,44),(0x1fbec97405cf8ac,14,45),(0x8b4f8832ea807d4,14,49),(0x90b06b14ed631c4,14,50),(0x14406ffbb44eec00,15,35),(0x154d72485d9dd850,16,35),(0x1c3eabe4368ba94,18,43),(0x18ea632762bfe9c,18,47),(0x3edea2c0a49914,19,47),(0x1cf78b07016c4d8,20,35),(0x192b9bebe6165b8,21,24),(0x1c0de155b0799d0,21,50),(0x219f7e8d4a672d4,22,43),(0x22391ffc80e4ff0,22,47),(0xf619029e8a100,24,24),(0x66de476173f9a80,24,27),(0xd4bca9bdb665a40,24,34),(0x1bde7c8901b53d84,24,35),(0x349cd2f3fe18f8,24,42),(0x43233763d592fa,24,53),(0x3c8a1e5a3d8ce18,25,32),(0x1eaebf0af8f997c,25,43),(0xb0486666d6c084,25,50),(0x28f96f3394061d88,25,53),(0xdc5742211447968,26,34),(0x838b17c3470038,26,43),(0x551481d0f142cf0,27,27),(0x1b8ce22ff62106dc,27,35),(0xe21d13d2e17b7f0,29,29),(0x26fc0fde8d122ca0,29,35),(0xf5d5c0c52f7464,29,47),(0x499c2db4e024e20,29,49),(0xdd41035de013618,29,52),(0x18edc1d6b741efa0,32,34),(0x83d152b45792488,32,36),(0x20f63111d383e0,32,42),(0x13ca5eb688aa5c0,32,45),(0x77bfa3b4d43ebd4,32,46),(0x376b24da235eaee2,32,53),(0x22aae35842032f0,33,34),(0x1943ea1e8bc2aaec,33,35),(0xad28437157ac954,33,44),(0x17a53112991a858,33,52),(0x140933f30b2899bc,34,49),(0x2773637c9e8c0d2,35,42),(0x4b6d0813b9ae1f68,35,45),(0x3599c74928499a,39,50),(0xaeab2aeca35c9a,40,47),(0xef3bb959c8224a,40,49),(0xa7ae0522ffa05a,42,45),(0x1ae9214aa41e436,42,47),(0x10777db7f48ad7a,42,49),(0x2c44b4b93b446c4e,43,44),(0x1fb8b03eb3a42ab6,43,52),(0x848f4f0497034478,44,44),(0x16f869b28bbc10a4,44,45),(0x39ab3babc0ebfd48,44,47),(0x168057b4dbb6b150,44,49),(0x3afc83cdce4a3b,44,52),(0x326585fbfa36c653,44,53),(0xa4c080d8b0d1a1e,45,45),(0xfb8ed84f54434a7,45,53),(0x562037bd212af8a,46,49),(0x25a3fe6381fdf686,47,52),(0x9a26019085c76a,50,50),(0x627e1a3a944a2f21,50,53),(0x1d1339f8a56dc7f4,52,52)]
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
theorem conclusion : AffineWireTree.Solves t1825 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1825

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve1825 : AffineWireTree.Solves t1825 goal := N1825.conclusion
theorem solve1824 : AffineWireTree.Solves t1824 goal := N1824.conclusion
theorem solve1823 : AffineWireTree.Solves t1823 goal := N1823.conclusion
theorem solve1822 : AffineWireTree.Solves t1822 goal := N1822.conclusion
theorem solve1821 : AffineWireTree.Solves t1821 goal := AffineWireTree.combine t1821 l1821 goal solve1822 solve1823
theorem solve1820 : AffineWireTree.Solves t1820 goal := N1820.conclusion
theorem solve1819 : AffineWireTree.Solves t1819 goal := AffineWireTree.combine t1819 l1819 goal solve1820 solve1821
theorem solve1818 : AffineWireTree.Solves t1818 goal := AffineWireTree.combine t1818 l1818 goal solve1819 solve1824
theorem solve1817 : AffineWireTree.Solves t1817 goal := AffineWireTree.combine t1817 l1817 goal solve1818 solve1825
theorem solve1816 : AffineWireTree.Solves t1816 goal := N1816.conclusion
theorem solve1815 : AffineWireTree.Solves t1815 goal := AffineWireTree.combine t1815 l1815 goal solve1816 solve1817
theorem solve1814 : AffineWireTree.Solves t1814 goal := N1814.conclusion
theorem solve1813 : AffineWireTree.Solves t1813 goal := N1813.conclusion
theorem solve1812 : AffineWireTree.Solves t1812 goal := N1812.conclusion
theorem solve1811 : AffineWireTree.Solves t1811 goal := N1811.conclusion
theorem solve1810 : AffineWireTree.Solves t1810 goal := AffineWireTree.combine t1810 l1810 goal solve1811 solve1812
theorem solve1809 : AffineWireTree.Solves t1809 goal := AffineWireTree.combine t1809 l1809 goal solve1810 solve1813
theorem solve1808 : AffineWireTree.Solves t1808 goal := AffineWireTree.combine t1808 l1808 goal solve1809 solve1814
theorem solve1807 : AffineWireTree.Solves t1807 goal := AffineWireTree.combine t1807 l1807 goal solve1808 solve1815
theorem solve1806 : AffineWireTree.Solves t1806 goal := N1806.conclusion
theorem solve1805 : AffineWireTree.Solves t1805 goal := N1805.conclusion
theorem solve1804 : AffineWireTree.Solves t1804 goal := AffineWireTree.combine t1804 l1804 goal solve1805 solve1806
theorem solve1803 : AffineWireTree.Solves t1803 goal := N1803.conclusion
theorem solve1802 : AffineWireTree.Solves t1802 goal := AffineWireTree.combine t1802 l1802 goal solve1803 solve1804
theorem solve1801 : AffineWireTree.Solves t1801 goal := N1801.conclusion
theorem solve1800 : AffineWireTree.Solves t1800 goal := N1800.conclusion
theorem solve1799 : AffineWireTree.Solves t1799 goal := N1799.conclusion
theorem solve1798 : AffineWireTree.Solves t1798 goal := AffineWireTree.combine t1798 l1798 goal solve1799 solve1800
theorem solve1797 : AffineWireTree.Solves t1797 goal := AffineWireTree.combine t1797 l1797 goal solve1798 solve1801
theorem solve1796 : AffineWireTree.Solves t1796 goal := AffineWireTree.combine t1796 l1796 goal solve1797 solve1802
theorem solve1795 : AffineWireTree.Solves t1795 goal := N1795.conclusion
theorem solve1794 : AffineWireTree.Solves t1794 goal := N1794.conclusion
theorem solve1793 : AffineWireTree.Solves t1793 goal := N1793.conclusion
theorem solve1792 : AffineWireTree.Solves t1792 goal := AffineWireTree.combine t1792 l1792 goal solve1793 solve1794
theorem solve1791 : AffineWireTree.Solves t1791 goal := AffineWireTree.combine t1791 l1791 goal solve1792 solve1795
theorem solve1790 : AffineWireTree.Solves t1790 goal := AffineWireTree.combine t1790 l1790 goal solve1791 solve1796
theorem solve1789 : AffineWireTree.Solves t1789 goal := AffineWireTree.combine t1789 l1789 goal solve1790 solve1807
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
    have v1748 : Valid t1748 x := by
      refine push_valid 38 t1747 ⟨l1747, false⟩ x v1747 ?_
      change 0 ≤ evalLinear l1747 x
      rw [e1747]
      exact hpos 5816 (by decide)
    have e1748 : evalLinear l1748 x = signedMass w 4284 := eval_mask w 4284 l1748 (by decide +kernel)
    have v1788 : Valid t1788 x := by
      refine push_valid 38 t1748 ⟨negLinear l1748, true⟩ x v1748 ?_
      change 0 < evalLinear (negLinear l1748) x
      rw [evalLinear_neg, e1748]
      exact neg_pos.mpr (hneg 4284 (by decide))
    have e1788 : evalLinear l1788 x = signedMass w 2521 := eval_mask w 2521 l1788 (by decide +kernel)
    have v1789 : Valid t1789 x := by
      refine push_valid 38 t1788 ⟨l1788, false⟩ x v1788 ?_
      change 0 ≤ evalLinear l1788 x
      rw [e1788]
      exact hpos 2521 (by decide)
    exact solve1789 x (fun j => hw.nonneg _) (weights_mass w hw) v1789
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
