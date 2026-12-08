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
def t1826 := AffineClosure.negative t1788 l1788
def l1826 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t1856 := AffineClosure.negative t1826 l1826
def l1856 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1857 := AffineClosure.positive t1856 l1856
def l1857 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t1858 := AffineClosure.positive t1857 l1857
def l1858 : Linear 13 := ![-1,1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1859 := AffineClosure.positive t1858 l1858
def l1859 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1860 := AffineClosure.positive t1859 l1859
def l1860 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1861 := AffineClosure.positive t1860 l1860
def l1861 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1862 := AffineClosure.positive t1861 l1861
def t1863 := AffineClosure.negative t1861 l1861
def t1864 := AffineClosure.negative t1860 l1860
def t1865 := AffineClosure.negative t1859 l1859
def l1865 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1866 := AffineClosure.positive t1865 l1865
def l1866 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1867 := AffineClosure.positive t1866 l1866
def t1868 := AffineClosure.negative t1866 l1866
def l1868 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1869 := AffineClosure.positive t1868 l1868
def t1870 := AffineClosure.negative t1868 l1868
def t1871 := AffineClosure.negative t1865 l1865
def t1872 := AffineClosure.negative t1858 l1858
def l1872 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1873 := AffineClosure.positive t1872 l1872
def l1873 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1874 := AffineClosure.positive t1873 l1873
def l1874 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t1875 := AffineClosure.positive t1874 l1874
def t1876 := AffineClosure.negative t1874 l1874
def l1876 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1877 := AffineClosure.positive t1876 l1876
def t1878 := AffineClosure.negative t1876 l1876
def t1879 := AffineClosure.negative t1873 l1873
def l1879 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1880 := AffineClosure.positive t1879 l1879
def t1881 := AffineClosure.negative t1879 l1879
def t1882 := AffineClosure.negative t1872 l1872
def l1882 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1883 := AffineClosure.positive t1882 l1882
def l1883 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1884 := AffineClosure.positive t1883 l1883
def l1884 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t1885 := AffineClosure.positive t1884 l1884
def t1886 := AffineClosure.negative t1884 l1884
def l1886 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t1887 := AffineClosure.positive t1886 l1886
def t1888 := AffineClosure.negative t1886 l1886
def l1888 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1889 := AffineClosure.positive t1888 l1888
def l1889 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1890 := AffineClosure.positive t1889 l1889
def t1891 := AffineClosure.negative t1889 l1889
def t1892 := AffineClosure.negative t1888 l1888
def t1893 := AffineClosure.negative t1883 l1883
def t1894 := AffineClosure.negative t1882 l1882
def l1894 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1895 := AffineClosure.positive t1894 l1894
def l1895 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1896 := AffineClosure.positive t1895 l1895
def l1896 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1897 := AffineClosure.positive t1896 l1896
def t1898 := AffineClosure.negative t1896 l1896
def t1899 := AffineClosure.negative t1895 l1895
def t1900 := AffineClosure.negative t1894 l1894
def l1900 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t1901 := AffineClosure.positive t1900 l1900
def l1901 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t1902 := AffineClosure.positive t1901 l1901
def t1903 := AffineClosure.negative t1901 l1901
def l1903 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1904 := AffineClosure.positive t1903 l1903
def t1905 := AffineClosure.negative t1903 l1903
def t1906 := AffineClosure.negative t1900 l1900
def t1907 := AffineClosure.negative t1857 l1857
def l1907 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,1,-1,-1]
def t1908 := AffineClosure.positive t1907 l1907
def l1908 : Linear 13 := ![-1,1,-1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t1909 := AffineClosure.positive t1908 l1908
def l1909 : Linear 13 := ![1,1,1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t1910 := AffineClosure.positive t1909 l1909
def t1911 := AffineClosure.negative t1909 l1909
def t1912 := AffineClosure.negative t1908 l1908
def l1912 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1913 := AffineClosure.positive t1912 l1912
def l1913 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t1914 := AffineClosure.positive t1913 l1913
def t1915 := AffineClosure.negative t1913 l1913
def l1915 : Linear 13 := ![-1,1,-1,1,-1,-1,1,1,1,-1,1,1,-1]
def t1916 := AffineClosure.positive t1915 l1915
def l1916 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1917 := AffineClosure.positive t1916 l1916
def l1917 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1,1]
def t1918 := AffineClosure.positive t1917 l1917
def l1918 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1919 := AffineClosure.positive t1918 l1918
def t1920 := AffineClosure.negative t1918 l1918
def t1921 := AffineClosure.negative t1917 l1917
def t1922 := AffineClosure.negative t1916 l1916
def t1923 := AffineClosure.negative t1915 l1915
def l1923 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t1924 := AffineClosure.positive t1923 l1923
def l1924 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1925 := AffineClosure.positive t1924 l1924
def t1926 := AffineClosure.negative t1924 l1924
def t1927 := AffineClosure.negative t1923 l1923
def t1928 := AffineClosure.negative t1912 l1912
def t1929 := AffineClosure.negative t1907 l1907
def l1929 : Linear 13 := ![1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1930 := AffineClosure.positive t1929 l1929
def l1930 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1931 := AffineClosure.positive t1930 l1930
def l1931 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1932 := AffineClosure.positive t1931 l1931
def t1933 := AffineClosure.negative t1931 l1931
def t1934 := AffineClosure.negative t1930 l1930
def l1934 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t1935 := AffineClosure.positive t1934 l1934
def l1935 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1936 := AffineClosure.positive t1935 l1935
def l1936 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t1937 := AffineClosure.positive t1936 l1936
def t1938 := AffineClosure.negative t1936 l1936
def t1939 := AffineClosure.negative t1935 l1935
def t1940 := AffineClosure.negative t1934 l1934
def l1940 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1,1]
def t1941 := AffineClosure.positive t1940 l1940
def t1942 := AffineClosure.negative t1940 l1940
def t1943 := AffineClosure.negative t1929 l1929
def l1943 : Linear 13 := ![1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1,1]
def t1944 := AffineClosure.positive t1943 l1943
def l1944 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1945 := AffineClosure.positive t1944 l1944
def t1946 := AffineClosure.negative t1944 l1944
def t1947 := AffineClosure.negative t1943 l1943
def l1947 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1948 := AffineClosure.positive t1947 l1947
def t1949 := AffineClosure.negative t1947 l1947
def t1950 := AffineClosure.negative t1856 l1856
def l1950 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1951 := AffineClosure.positive t1950 l1950
def l1951 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1952 := AffineClosure.positive t1951 l1951
def l1952 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t1953 := AffineClosure.positive t1952 l1952
def t1954 := AffineClosure.negative t1952 l1952
def l1954 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1955 := AffineClosure.positive t1954 l1954
def l1955 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t1956 := AffineClosure.positive t1955 l1955
def l1956 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1957 := AffineClosure.positive t1956 l1956
def t1958 := AffineClosure.negative t1956 l1956
def l1958 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t1959 := AffineClosure.positive t1958 l1958
def l1959 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1960 := AffineClosure.positive t1959 l1959
def t1961 := AffineClosure.negative t1959 l1959
def t1962 := AffineClosure.negative t1958 l1958
def t1963 := AffineClosure.negative t1955 l1955
def t1964 := AffineClosure.negative t1954 l1954
def t1965 := AffineClosure.negative t1951 l1951
def l1965 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t1966 := AffineClosure.positive t1965 l1965
def t1967 := AffineClosure.negative t1965 l1965
def l1967 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t1968 := AffineClosure.positive t1967 l1967
def l1968 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t1969 := AffineClosure.positive t1968 l1968
def t1970 := AffineClosure.negative t1968 l1968
def t1971 := AffineClosure.negative t1967 l1967
def t1972 := AffineClosure.negative t1950 l1950
def l1972 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1973 := AffineClosure.positive t1972 l1972
def l1973 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t1974 := AffineClosure.positive t1973 l1973
def t1975 := AffineClosure.negative t1973 l1973
def t1976 := AffineClosure.negative t1972 l1972
end W113Vega13.C00

namespace W113Vega13.C00.N1862
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1862
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1862.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x1da19d6d,0x1001010210001,[.raw 2 0x1f77dfd 27 0x138020a310530052e0a2d052b0a2304200a1f021e021202101917]⟩,⟨2,0x1ae511bb,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0x12231bc,0x110101201110,[.raw 2 0x35ddf57 27 0xa310530052e0a2d052b0a2304200a1f021e021202101917013802]⟩,⟨2,0x1f1e91c,0x110110201100,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1862.length) := [(0x4c2fd,0,0),(0x98eb4,0,1),(0x98f7f,0,2),(0x98ffa,0,3),(0x98541,0,4),(0x994a8,0,5),(0x9920a,0,6),(0x99467,0,7),(0x99054,0,8),(0x9935d,0,9),(0x99037,0,10),(0x98f2a,0,11),(0x98b74,0,12),(0x4c75a,1,1),(0x98db3,1,2),(0x98e3e,1,3),(0x98f38,1,4),(0x98ee4,1,5),(0x98e5f,1,6),(0x98ede,1,7),(0x98e11,1,8),(0x98e4f,1,9),(0x98f42,1,10),(0x98e81,1,11),(0x98dc3,1,12),(0x4c723,2,2),(0x98e38,2,3),(0x98e7e,2,4),(0x98f40,2,5),(0x98ef0,2,6),(0x98f9f,2,7),(0x98e59,2,8),(0x98f54,2,9),(0x98e43,2,10),(0x98e24,2,11),(0x98d3f,2,12),(0x4c722,3,3),(0x98fc3,3,4),(0x98e5b,3,5),(0x98e44,3,6),(0x98e6f,3,7),(0x98e58,3,8),(0x98e5c,3,9),(0x98e5d,3,10),(0x98e44,3,11),(0x98e24,3,12),(0x5647712b,3,13),(0x4573eb09,3,31),(0xcccb4726,3,36),(0x61c577,3,40),(0x9810fc5,3,47),(0x79f88f07,3,53),(0x4c268,4,4),(0x9958c,4,5),(0x991a8,4,6),(0x995bd,4,7),(0x990d2,4,8),(0x993f0,4,9),(0x98fee,4,10),(0x98e8c,4,11),(0x989b2,4,12),(0x4c4a2,5,5),(0x98c59,5,6),(0x988ed,5,7),(0x98d79,5,8),(0x98a7e,5,9),(0x98df2,5,10),(0x98f2d,5,11),(0x9939d,5,12),(0x4c6f4,6,6),(0x98c72,6,7),(0x98e21,6,8),(0x98d35,6,9),(0x98dce,6,10),(0x98e9c,6,11),(0x99047,6,12),(0x4c431,7,7),(0x98d50,7,8),(0x98a26,7,9),(0x98e50,7,10),(0x98f82,7,11),(0x99440,7,12),(0x14c8d98e,7,45),(0x1f149016,7,48),(0x4c70b,8,8),(0x98d88,8,9),(0x98ef1,8,10),(0x98ec7,8,11),(0x98f59,8,12),(0x4c5d2,9,9),(0x98e1a,9,10),(0x98f21,9,11),(0x992bf,9,12),(0x4c6dc,10,10),(0x98e1e,10,11),(0x98dd9,10,12),(0x4c705,11,11),(0x98ce1,11,12),(0x4c44c,12,12),(0x50539d23,12,45),(0x571d4e,13,18),(0x657261f6,13,35),(0xaea8b5b,13,46),(0x30c386ed,13,48),(0x26455d0,13,52),(0xab00fc0,14,31),(0x1bc7a34e,14,52),(0x2e90875,14,56),(0x548b231,18,29),(0x14c4c89,18,32),(0x13aacc,18,33),(0x51bb055,18,47),(0x18bbf717,18,55),(0x1139041d,24,35),(0x1a3b1fe6,24,48),(0x56069a,24,52),(0x3e394fd7,29,35),(0x2eef8ecc,29,48),(0x6b9cbff,31,32),(0x2490548c,31,35),(0x20ce0c9,31,39),(0x1d27401f,31,47),(0x32ea0e99,31,48),(0x87d57d8,31,49),(0x80086ff,32,36),(0x1c71fb7,32,39),(0x228d1beb,32,46),(0x73f28df,32,48),(0x2fdbaecd,33,46),(0x573b08b,35,43),(0x33ee8362,35,55),(0x762feae,36,49),(0x1b8eb0e,38,45),(0x21c001f,38,51),(0x124cb5,39,39),(0x42396de,39,43),(0x9afaad,39,44),(0x2b298af,39,45),(0x2b9b4cf,39,49),(0x2eae2e0,39,55),(0xa5e485,40,43),(0x3a80332,40,44),(0x1c7d3c,40,45),(0xe8f6b38,43,48),(0xe4edc48,43,51),(0xbbbe710,43,52),(0x77bab896,44,45),(0x20e729a,44,46),(0x78be86c1,44,51),(0x12cac8cb,45,46),(0x8596443,45,47),(0x103eb1b3,45,51),(0xb31d15d,45,52),(0xf607367,45,55),(0x3e60984,45,56),(0xcb78cb,46,47),(0x299c2873,46,49),(0x151ececf,46,52),(0x5833675,46,53),(0x54d16a2f,46,55),(0x576aa656,46,56),(0x1531af59,47,48),(0x13b9a5c,47,51),(0x462f41bf,48,53),(0x8799775d,48,55),(0x82c1801,49,51),(0x7f470ff,51,51),(0x742baa7,51,53),(0x2d19a558,51,55),(0x51a08f9,52,53),(0x47c9f914,52,55),(0x3b80fc51,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5ca29,![3,13,6,0,-35,20,5,35,22,32,-40,-19,-39]),(0xa8091,![40,-17,24,0,2,-15,10,-8,-2,10,-28,-3,22]),(0x9833353,![4,0,-1,0,-2,-1,-1,4,0,3,-3,-1,2]),(0x2cf1eb0,![4,0,1,0,4,-4,-1,-4,0,-3,-1,1,4]),(0x4fb76,![40,5,12,1,40,-39,-13,-40,-4,-26,-9,6,40]),(0x8bd126b,![3,-3,0,2,-2,-2,-1,1,4,-1,2,1,-2])]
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
theorem conclusion : AffineWireTree.Solves t1862 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1862

namespace W113Vega13.C00.N1863
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1863
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1863.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x55445,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0x4bca3,0x1001010112001,[.raw 2 0x1f775fd 6 0x13602013802]⟩,⟨2,69972,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b020a3405310a30052f052d0525041f06191411]⟩,⟨2,0x229d7,0x110101001120,[.raw 2 0x35ddf5f 8 0x138020135020004]⟩,⟨2,0x1f62e,0x110110201100,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1863.length) := [(9478,0,0),(18297,0,1),(18726,0,2),(18184,0,3),(18422,0,4),(18296,0,5),(18611,0,6),(18210,0,7),(18456,0,8),(18558,0,9),(17927,0,10),(18553,0,11),(18924,0,12),(9343,1,1),(18235,1,2),(18527,1,3),(18571,1,4),(18413,1,5),(18378,1,6),(18351,1,7),(18297,1,8),(18273,1,9),(18942,1,10),(18436,1,11),(18393,1,12),(9628,2,2),(18243,2,3),(18097,2,4),(18415,2,5),(18575,2,6),(18390,2,7),(18533,2,8),(18680,2,9),(17679,2,10),(18833,2,11),(18658,2,12),(0x1f3b56,2,46),(9431,3,3),(18776,3,4),(18360,3,5),(18179,3,6),(18313,3,7),(18334,3,8),(18205,3,9),(18733,3,10),(18617,3,11),(18409,3,12),(0x1a0a34,3,53),(9451,4,4),(18228,4,5),(18235,4,6),(18081,4,7),(18252,4,8),(18139,4,9),(18763,4,10),(18615,4,11),(18633,4,12),(0x1df4f7,4,46),(9351,5,5),(18582,5,6),(18835,5,7),(18632,5,8),(18649,5,9),(18450,5,10),(18148,5,11),(18121,5,12),(9319,6,6),(18619,6,7),(18614,6,8),(18629,6,9),(18206,6,10),(18206,6,11),(18459,6,12),(9524,7,7),(18767,7,8),(18756,7,9),(18511,7,10),(18099,7,11),(17958,7,12),(0x7f4da,7,35),(0x339d75,7,48),(9356,8,8),(18653,8,9),(18240,8,10),(18196,8,11),(18213,8,12),(9377,9,9),(18105,9,10),(18329,9,11),(18348,9,12),(9815,10,10),(18206,10,11),(18115,10,12),(9528,11,11),(18775,11,12),(48290,11,29),(69374,11,32),(0x2a003,11,44),(0x52901,11,55),(9609,12,12),(0x60e8b,13,35),(0x56dcc,13,46),(96068,13,56),(57913,14,24),(60824,14,26),(6867,14,42),(0x62e6c,14,43),(0x42ba1,14,44),(54774,14,49),(0x2e9cb,14,51),(0x9c5ec,14,52),(0x3295b,14,53),(0x7a40e,14,54),(12212,18,29),(0x122dc9,24,35),(0x370ee,24,46),(0x6180b,24,52),(0x1dd18,24,54),(33762,25,54),(0x2a0e4,27,48),(0x1fca4,27,54),(0x7696f,29,35),(0x1b6e2,29,36),(1106,29,39),(26737,29,40),(59931,29,46),(0xa9547,29,48),(19216,29,53),(0x1c821,29,54),(0x1ad58,31,47),(0x23a7c,31,49),(0x91baf,32,35),(0x6ea60,32,36),(12721,32,39),(3368,32,40),(0x3419d,32,46),(0x66274,32,51),(0x1c0d7,33,51),(0x26f43f,35,36),(0x899c7,35,47),(0x158b2f,35,53),(0xca7b0,35,56),(0xd0b1c,36,46),(0x15839c,36,55),(0x347d8a,36,56),(11104,39,49),(38632,39,55),(26994,40,43),(34020,40,52),(35256,40,55),(53011,40,56),(0xe9266,43,46),(73202,43,49),(0x2690b,43,52),(0x785bf,44,45),(0x1bd31f,44,46),(0xf4943,44,51),(0x87c51,45,45),(0x42dd9,46,52),(15134,47,50),(0x2ca5bd,48,55),(0x2251d,50,50),(0x11bd52,50,56),(0x3d4bd,51,55),(0x98bca,51,56),(0x5feab,52,53),(0xb3f4b,52,54),(5838,52,55),(0x6da50,53,55),(0x4d22f,53,56),(0x12a420,54,54),(0xa9ca0,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(762,![12,8,0,16,28,-28,-16,-40,-27,-22,5,31,38]),(669,![20,-14,29,-12,-11,-2,8,-4,5,11,-40,9,15]),(85331,![4,0,-1,-2,1,0,-4,0,0,2,0,0,-2]),(1028,![27,5,-24,-23,3,0,23,-12,5,-5,7,-40,28]),(610,![3,-40,-20,35,23,-5,-2,11,30,-6,-13,-6,8])]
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
theorem conclusion : AffineWireTree.Solves t1863 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1863

namespace W113Vega13.C00.N1864
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1864
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1864.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3d0a33d8c5f8,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e0207040137020204]⟩,⟨2,0x31bdde4014e0,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b02058a3702c52f0329102810271e2102a21901a01602a2150baa13]⟩,⟨2,0x752f033d19c,0x1001010111002,[.raw 2 0x1f7757f 8 0x136020137020204]⟩,⟨2,0xa6cd96d0180,0x110201000111,[.raw 2 0x35fdfd5 10 0x137020204012e020704]⟩,⟨2,0x22f7271c0208,0x110211000111,[.raw 2 0x35f5fd5 10 0x1370207020206012e02]⟩,⟨2,0x46f16017a50,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e0201370207020206]⟩,⟨2,0x14937e7fb850,0x1001010111102,[.raw 2 0x1f7755f 8 0x136020204013702]⟩,⟨2,0x7f5ff8ed880,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x23861663de0,0x110101001121,[.raw 2 0x35ddf5d 10 0x1370203020206013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1864.length) := [(0x115d61b5b1e74,2,49),(0xada2be26e80,2,53),(0x3d5705c023104,2,55),(0x76ec6b20408,3,6),(0x8700806ff3d50,3,7),(0x2260c45790da0,3,13),(0x71d134374c,3,38),(0x70421f5120238,3,44),(0x3e5f19bda388,3,51),(0xcbc1aff62e0c,3,53),(0x3aea406c55768,4,55),(0x632468699d68,6,31),(0x124b325abb460,9,53),(0x32a4edb54d0,13,13),(0x92c3539f7a8,13,29),(0x35328a56620,13,43),(0x26ff4ff2293c,13,45),(0x5e66dea03fa4,13,46),(0x1e3db24b5bdc,13,54),(0x316757516088,14,14),(0x16107075f940,14,24),(0x188fea12c642c,14,43),(0x356cea1a2804,14,44),(0x97602af221ba,14,47),(0x11116d0f09d0,14,51),(0x390616612b14,14,53),(0x18d8d199ae36,15,47),(0x1dce37961220,21,35),(0x253379c26c50,24,24),(0x4d02b6070e58,24,35),(0x57cf9a796cc,24,39),(0x503efc81782,24,47),(0x3d36b67bf80c,24,52),(0x51e0cd4f6488,24,53),(0x130676bd33e8,25,25),(0x156692f56f80,25,27),(0x836db67a17f8,25,49),(0x25b84be93904,25,54),(0x299bc3595618,25,55),(0x1fdbd31c20e0,26,35),(0x2f0978ed1f9c,26,47),(0x3a8a3abbf0e0,26,52),(0x24d1e9568544,26,53),(0x2c2080292814,27,47),(0x881decd4a2,28,47),(0x298946af1876,29,47),(0x3a5470872260,31,31),(0x20f633db66a00,31,35),(0x57695d1a2c14,31,52),(0x221a2fdbf18,32,35),(0xb0fecdfecaa4,32,45),(0xe6fa1b7c45c8,32,46),(0x42f499d84c0a,32,47),(0x3b3a6b610400,32,49),(0x27e60694a23c,32,55),(0x76cc94c7f330,33,35),(0x657742d36df4,33,43),(0x249569749c80,33,51),(0x6140044e19fc,33,55),(0x444275f276cc,35,52),(0x22bffcfddbc,38,45),(0xa2d2197471e,38,54),(0x17c49334e02,40,45),(0x2081daf10e,40,47),(0x6e5a8a29b14,40,54),(0x62a04f0cbce,42,47),(0x268e88d9244f2,43,43),(0x54c652437552,43,44),(0x17726d7251ae,43,45),(0xe94835a136bb,43,47),(0xd21323b9a984,43,54),(0xd2d8ca669f6,44,45),(0x482dd5eb9402,44,54),(0x72c0affd917e,45,45),(0xcd59dc1b043c,45,51),(0x197ea9e8f05c6,45,54),(0xee25022ff6b9,47,52),(0x3805451a3cd6,49,53),(0x7ef29ba3d9c,53,54),(0x6dc98152ee4c,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1864 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1864

namespace W113Vega13.C00.N1867
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1867
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1867.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x14536c747ffdd5b74084,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12e0205370532041f021d0219020e0a0d]⟩,⟨2,0x5306a4cfb95cd9c7a34,0x1000200110100,[.raw 2 0x1fff5df 10 0x1370201300207020306]⟩,⟨2,0xf817001518c5831a41c,0x1001010111200,[.raw 2 0x1f7757f 8 0x138020136020004]⟩,⟨2,0x1351f2d7dff81922aa6c,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b0219360196340196304b2f322d02290327141f46191415029315]⟩,⟨2,0x4c92438a8954063acd4,0x110101000120,[.raw 2 0x35ddfdf 10 0x1360201350203020006]⟩,⟨2,0xcfd99b07d8f2b114f04,0x110101001120,[.raw 2 0x35ddf5f 10 0x1360203040135020004]⟩,⟨2,0x3eef61ba7722822c268,0x110101000210,[.raw 2 0x35ddff7 8 0x136020138020004]⟩,⟨2,0x3ce10b060b693a62824,0x1002010111100,[.raw 2 0x1ff755f 6 0x13802013002]⟩,⟨2,0x652462184be18a26978,0x110211000111,[.raw 2 0x35f5fd5 17 0x5370532041f021d0219020e0a0d012e02]⟩,⟨2,0x13ce06b8cdc86fd9cbe0,0x1001010110021,[.raw 2 0x1f775fd 10 0x1350200040136020304]⟩,⟨2,0xaca30a4af0ca28fe6c0,0x110110201100,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1867.length) := [(0x3ce4fec54966429f1384,3,51),(0x15d65721c4dc05ed0d0,13,13),(0x4d39430152b16ae1a20,13,18),(0x3399f6d3b1c38637c08,13,29),(0x219479910b667aa9dee8,13,35),(0x4b9247a406d1b0ae3ca4,13,46),(0x11de1a25c3c53d62fb24,13,51),(0x17d6c362ae2b936d1eb0,14,14),(0x7398c498c3d9f4237688,14,43),(0x8b1cc76772054cd5fbc,14,46),(0x1da293e55df8a8ac2370,14,47),(0x136e48e6f9a253f9560,14,53),(0x95da4b5e5b55ae395c0,14,56),(0x161c87156bcc789594b0,15,35),(0x4504400fabaa2e189b98,17,46),(0x206f674b69bcbca3fa0,18,43),(0x3fc0506f986341ba6d8,18,51),(0xa26a2141de98b37e398,18,55),(0x19c33d6121e6bc06672a,20,52),(0x141dba1314896056c37a,23,52),(0x38734ae38e94bfa79128,24,35),(0x2dfa9af3506f7cfbcb54,24,48),(0x1adb598a2e0e55e936c8,25,25),(0x3ba4472d3ad7d455630,25,29),(0x546065df139566b3d54,25,45),(0x15cb4382f8354b6f5d4,25,47),(0x14fa804ac04d9c75fe70,25,48),(0x1c517a38118ef02587f2,25,52),(0x2fd7ff3b91df61b900f4,25,54),(0x199360a2b206489df6ce,26,52),(0x146336e0d7eee09dbe04,27,48),(0xd9563f744d81122adf4,27,50),(0xc360f4b91ab70671318,27,52),(0x9fd7bd853a54418525c,28,52),(0x37865b258eb3fef661dc,28,53),(0xfe8e6134b15502cd540,29,29),(0x41d8cf3729737aca5610,29,35),(0x136ec89d2050c58d168,29,40),(0x3e9896a5251896f370,29,52),(0x79fc1d69064178ea9b8,29,55),(0x4af218cd8bc0e47fc84,30,52),(0xa5a620c4bd537a4a398,31,31),(0x2f346414f39f1bced8a0,31,35),(0x1ff65f595513a0749ec,31,40),(0x438995c295f112780b4,31,52),(0x6183ab60837634a7e2ec,31,54),(0x13770afef7563b029398,32,36),(0x1963abd50ff26a9674c,32,40),(0x14bee838d07cfc8fbe64,32,46),(0x3e400c32b47434dc57c,32,51),(0x3f327d345cc9179a7328,33,35),(0x168ad17244f471c28b4,33,40),(0x3ac499d972a9879ce468,33,46),(0x32ac5e703d12e5462f5c,33,51),(0x430927a80cccace73a,33,52),(0x8abf6da3781c753e8cc0,34,56),(0x1b0766a4580b622179c,35,38),(0x100d26641e8b3566c34,35,40),(0x38ec25f9dd1939f26f8,35,41),(0x6aafdceb6a44e06e04c,38,46),(0x32e21278e8d9e537a94,38,48),(0x3b2a41572b165ffa3a3,38,52),(0x396cad6920929bb58fa,39,54),(0xe5b360059c09b66512,40,43),(0x43a5b9f2f77939af574,40,56),(0xab1bd12d2fc874b190,41,52),(0x24a87068ccffa6ae506,42,47),(0x9d8860bbba878d329ee0,43,43),(0x1c6abb9fdbd13d3e8380,43,51),(0x2fb17521a9eaff57caa4,44,46),(0x201d151fced683240c08,44,51),(0xc1877a83e6593c315d8,46,55),(0x7336b47cb0706d552e4,46,56),(0xe3017200af94d93abe5,47,52),(0x33dd6d4c5e7912cf6264,48,55),(0x4e62180cd60be16688,49,49),(0x31a1995803293ce92050,49,53),(0x2946862310d4f8a38e04,49,55),(0x2ae8a9f1cee13a9fbe8,49,56),(0x9629faeea796ec94492,51,51),(0xe9d406228467f6ec349c,53,56)]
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
theorem conclusion : AffineWireTree.Solves t1867 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1867

namespace W113Vega13.C00.N1869
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1869
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1869.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xc795522761284,0x1001010111120,[.raw 2 0x1f7755f 25 0x5360535052f052d052b021f041a0218020e0a030f15013802]⟩,⟨2,0x198db29909108,0x110101000120,[.raw 2 0x35ddfdf 10 0x1360201350203020006]⟩,⟨2,0x306192f5e96d2,0x1001010110120,[.raw 2 0x1f775df 10 0x1350202040138020304]⟩,⟨2,0x1c8894b0941382,0x2000100111000,[.raw 2 0x3fdf57f 22 0x13902022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0xc5254eddd85b0,0x110101001120,[.raw 2 0x35ddf5f 10 0x1360203040135020004]⟩,⟨2,0x581245593f77e,0x1001200110100,[.raw 2 0x1f7f5df 12 0x13702090401380207020306]⟩,⟨2,0xe337410dc152,0x1001210110100,[.raw 2 0x1f775df 31 0x1af374b35192f192b03280226461b141a0a1932180a0e0293170138020304]⟩,⟨2,0xc1ca77f95962,0x2111011000111,[.raw 2 0x3575fd5 22 0x22a0128012701261421141a3c0e0a0d01af11013902]⟩,⟨2,0x4656d10f428c4,0x2110011000111,[.raw 2 0x35f5fd5 21 0x53905360534052b021f0219040e020d0a11012e02]⟩,⟨2,0x65ae8587fd554,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x319dd1a50ef10,0x110201001011,[.raw 2 0x35fdf75 31 0x13802030401af374b35192f192b03280226461b141a0a1932180a0e029317]⟩,⟨2,0x4f8fe44a93b8a,0x1001010110021,[.raw 2 0x1f775fd 10 0x1350200040136020304]⟩,⟨2,0x6a16b0b7fe4a0,0x1011011200011,[.raw 2 0x1d75ff5 29 0x58a3802c52f0329102810271e2102a21901a01602a2150baa13012b02]⟩,⟨2,0x10e645ba474e0,0x1011010200011,[.raw 2 0x1d77ff5 12 0x1350134013006012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1869.length) := [(0x661a02b7c28a,3,39),(0x75826ece84be,3,40),(0x8548f22b876b8,13,14),(0x2664b82194cb4,13,17),(0x222954aec8908,13,18),(0x828ebff037890,13,26),(0xa5e4d6af37b84,13,28),(0x594c50c8f8b88,13,35),(0x69558c360a4e8,13,45),(0x7d2370708e40,13,52),(0xe79a7cc31f014,14,26),(0x3c9856fa745948,14,35),(0xb4e30dfd0584,14,43),(0x19770b9031bfba,14,45),(0x2a0e971cabb918,14,51),(0x6741e75ffb35c,14,55),(0x25a86a334e0a0,14,57),(0x4bd91c52a37238,15,35),(0x20becc14df5a92,17,43),(0x2bef23b7c05a8,20,32),(0x327776e86bc20,20,47),(0xef559599f874,21,25),(0xb05d169c3d228,22,31),(0x5bafec0d27f88,22,32),(0x288c9804fa8ce,22,47),(0xe199d3d57768,23,47),(0x705a9f6c936e,24,39),(0x819b9aad3d02,24,40),(0x11936586399b9a,24,43),(0x11e9eafd7fcc52,24,46),(0x1fc62a5c25a78,24,49),(0x1f103e7a2e777c,24,50),(0x3f5b2c4441dfa6,24,57),(0xb5d5cb45cf2a0,25,25),(0xc268110550820,25,28),(0x29fe9f69d73e4,25,29),(0x1842efd77892,25,40),(0x2675980962b6e,25,45),(0x1e577294492f24,25,49),(0x642fb11eb8b0b0,26,35),(0x1c3e5c806fe226,26,43),(0x2c94c0f0567062,26,47),(0x4d0a1c71cb04,26,49),(0x543e06a72822c,26,51),(0x132e3b188a214c,26,57),(0x124132a940b30,27,31),(0x1e0bdd25c5fcc,27,32),(0xc7ed91d4492c,28,33),(0x462bfefa189b4,29,32),(0x34c25f62a5934,29,33),(0x9de358093e3cc,31,31),(0x15a2b1bcf7a3c,31,32),(0x10b9b289e4650,31,48),(0x3e5cb13106248,31,52),(0x3e5cb13106248,31,54),(0x42d7b405d3ecc,31,56),(0xb34b6241baa6,32,39),(0xf681ec2ffac6,32,40),(0x32aca5699352e,32,51),(0x162daab6230290,32,56),(0x13efabb504c810,33,35),(0x17d50ee14a11a4,33,47),(0x240dc090481f2,33,49),(0x1263e74af1e378,33,51),(0x372975cd4c921e,33,57),(0x42a3febbde0bc,35,38),(0x17391ca2aabcc,35,42),(0x2043968a23fe4,38,47),(0x3a2fc2ab53ac,40,47),(0x187fc8e6a0671,41,47),(0xf475f1229d75,42,47)]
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
theorem conclusion : AffineWireTree.Solves t1869 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1869

namespace W113Vega13.C00.N1870
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1870
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1870.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3bcf331d92a4f971c8,0x1000210111100,[.raw 2 0x1ff755f 8 0x12c020704013002]⟩,⟨2,0x40700d1d491a9c09e4,0x1000200110100,[.raw 2 0x1fff5df 10 0x1370201300207020306]⟩,⟨2,0x3d10586cc7bd62d842,0x1000210110100,[.raw 2 0x1ff75df 10 0x1370207040130020304]⟩,⟨2,0x4e870d298ae15d526c,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b02058a3802c52f0329102810271e2102a21901a01602a2150baa13]⟩,⟨2,0x105717d528e545f5362,0x110101000120,[.raw 2 0x35ddfdf 10 0x1360201350203020006]⟩,⟨2,0x1240e65d1415ff6944e,0x1000100111200,[.raw 2 0x1fdf57f 6 0x12c02013902]⟩,⟨2,0x10fb2800212f4483d70,0x110101001120,[.raw 2 0x35ddf5f 10 0x1360203040135020004]⟩,⟨2,0x52ce1479fdc1b8b326,0x1002100111000,[.raw 2 0x1fdf57f 6 0x12e02013902]⟩,⟨2,0x8c38011a1247f42e54,0x1001200111000,[.raw 2 0x1f7f57f 23 0x12e021e3905382337053201291a1f021b0219020d4613]⟩,⟨2,0xd2589eb066c033da3c,0x1001010111120,[.raw 2 0x1f7755f 27 0x539053605350533052f0a2d052b021f041a04180a031417013802]⟩,⟨2,0x53c05e791f17aadb58,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x978b49eadd000952d0,0x112011000111,[.raw 2 0x35f5fd5 6 0x13902012e02]⟩,⟨2,0x3dc5acd9e92b58f5c8,0x111011000211,[.raw 2 0x3575ff5 6 0x13902012c02]⟩,⟨2,0x75453253c32c7a7c08,0x110201001011,[.raw 2 0x35fdf75 23 0x1380203047d390196371935042901280a1b641802930f]⟩,⟨2,0x8dd0345592ea66067c,0x1001010110021,[.raw 2 0x1f775fd 10 0x1350200040136020304]⟩,⟨2,0x3b7b4301e0ecd77568,0x1011010200011,[.raw 2 0x1d77ff5 12 0x1350134013006012b020604]⟩,⟨2,0x5f10e0ba324371e002,0x1011011200011,[.raw 2 0x1d75ff5 29 0x58a3802c52f0329102810271e2102a21901a01602a2150baa13012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1870.length) := [(0x14d92a7ba6310fe9564,3,31),(0xd6aedb9e6485a6c4,3,39),(0x16ad9f7a52b5e99bc8,6,39),(0x944b384143281dfc1a,6,40),(0xd3db488d542271ce08,13,13),(0x3596e0053844a0d3b8,13,18),(0xa9352adf7f979a8478,13,26),(0x5540c1c3e982bef64a0,13,35),(0xc26ef1f21a120231d0,13,43),(0x1e4343bffb8acbdc9ea,13,45),(0x4a69090c7c0fbeb52ee,13,46),(0x172f442fb27d06074a0,13,52),(0x5bad177acb6449a744,14,14),(0x10db2bab1c78ee03bec,14,35),(0x1aa6b5b840fac98dad4,14,51),(0x283a3dfb986601c90e,14,53),(0x21e5890328fef14917c,15,35),(0x187cc331611ea57a66c,15,52),(0x1dd0b260c8c799ad2c,16,32),(0x456c443b871a84c45c,16,45),(0x2d42b33f6d251bf74bc,17,43),(0x104f3874b3e052e22e6,17,45),(0x15dfcc9b174301c3ac4,21,47),(0xb254963e493046a6e,21,52),(0x289812f45338b2fb8,22,54),(0xcba81dbe4858ef6f28,23,47),(0x15b0e7113b18cc81ee,24,39),(0xfb4e022483d8697d6a,24,46),(0x21c04b500418cb4339a,24,50),(0x19d5f83f79351f4746,24,56),(0x15a89b2006e5cf1560,25,25),(0x1c5118f8348238eb9c,25,29),(0x181c1432032ce38344,25,40),(0x14fd761b7f61e5753cc,25,45),(0x2a8cdfc7b597b76c95e,25,49),(0x1d03a531f6ab4d7a2d8,25,56),(0xb93544796ff648644b4,26,35),(0x150d7e2f5fc382c93e0,26,43),(0x1c6e9521a804f5e58e2,26,47),(0x846e856393e2759b7e,26,51),(0x4db873765ca750052,26,55),(0x20030d2553cfd37396e,30,52),(0x10251f4b9765b20780,31,31),(0xecd028ab22280eb574,31,47),(0x1e6456740d49ba22368,31,54),(0x445d644f9297ff3dd7c,32,46),(0xd6611ed64479eeff30,32,51),(0x26fa26e76def4e7bb76,32,53),(0x8e975c0ef5ae8f50496,32,56),(0x763f361640bcd4182,33,40),(0x3d91353ff49c8e5a6a,33,43),(0xc4e5bb0e8ab45a6fd2,33,46),(0x2ffb71e43566d1e6854,33,47),(0x1dfd6e8badad5e012ec,33,51),(0x228cfc20f92da8cbcdc,33,56),(0x7b668ec468a0a9e258,35,38),(0x73593d938bf97d8d1d,38,43),(0x4ccac2d8d6e7f46bcc,38,47),(0x942c3209c1b360ec5,38,52),(0x2c46db029230450bb5,39,54),(0x3a32f001827c61ba7,39,57),(0x15c9f8ca8d9251d095,42,47),(0x738d74d75c033a7a87,42,57),(0x66bf34de120961e177,43,43),(0xeb5702c6d3005d212e,43,44),(0x349ceb0461c1516d2fb,43,51),(0x3966b972067013a30f2,44,51),(0x1a031cfd13451b91ec9,45,51),(0x616f7cb9ba1f110fa9,47,52),(0x1ba580ddb3430345a1,49,57),(0x5ca1703cdd3b720ea61,50,57),(0x34825750c81d981b486,51,51),(0x15e7a58ef48936113dd,55,55),(0xf89ae5954cadec757b5,56,57)]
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
theorem conclusion : AffineWireTree.Solves t1870 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1870

namespace W113Vega13.C00.N1871
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1871
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1871.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x27713241d240b7809ebad7dc1e28,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e0207040136020004]⟩,⟨2,0x1e1da6d4f9afa117e204a878f9a8,0x110101001120,[.raw 2 0x35ddf5f 12 0x1370136012c060135020004]⟩,⟨2,0x1426def0d2c4a5457d479f621d98,0x1001010111021,[.raw 2 0x1f7757d 25 0x5370535053405330a2e052b021f021d021a04190f15013602]⟩,⟨2,0x1d996affa5a4901a5147abdf6fe0,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b0219360196340196304b2f322d02290327141f46191415029315]⟩,⟨2,0xa0d10c5b2964d60c5b71a2630d0,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0x1094a3bc6c8669a37fd6988f72e8,0x110211000111,[.raw 2 0x35f5fd5 21 0x5360534052b0a24021f041b0219020d0f11012e02]⟩,⟨2,0x4a33425e1996b4f087f3660e438,0x110110201100,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩,⟨2,0x56337ce48527373d3ea55c42ed8,0x1001010110021,[.raw 2 0x1f775fd 12 0x13502000401370136012c06]⟩,⟨2,0x4a33425e1996b4f087f3660e438,0x1011011200011,[.raw 2 0x1d75ff5 28 0x19360196340196304b2f322d02290327141f46191415029315012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1871.length) := [(0xd86e8117da9f727029297d02b40,2,40),(0x11ed3e193238d1e3fbcaf7aa92a38,2,48),(0x26e6fb4ef235167f0e9044a776f8,2,53),(0x1a8231716cc6eb7b10154dd5b000,6,53),(0x5824d63452fe6b85e89f8ea4e300,11,24),(0x742033abfde8d6adea56be41a030,13,35),(0x2ac7543f5e68d0b582e94d9e7910,13,43),(0xb33253f39f4d2241b29e94a47708,13,46),(0x5cc660cc12885fc1b796836bd478,13,55),(0x5d14784877e7d58d823e36a1750,14,14),(0x695e7f98614e64d700fb22775f0,14,24),(0x2449716f7f3ac207bf2b57d1a70,14,27),(0x16758997ffb39c4e43a539856550,14,29),(0x1a995ddb3bfb6194e1e4724e1558,14,43),(0x24220b989288eff3ff58d44577f0,14,52),(0x8d1d2e53563e5d574eebb4b08e98,14,53),(0x23e08c7ccfcceb720ddb39f22ab8,18,47),(0xa4f2615e43ac0d2136200b1c4f90,24,35),(0xca2bf102521ed7d35c09718e28,24,40),(0xb5a3c653e2bbfacecb95bd87edf8,24,46),(0x2358064db7a8164518894fb98590,24,48),(0xbdf10c8eaa3ffd1c057c3a69b18,24,51),(0x3e068a717de340b6c569bfa79f86,24,52),(0x9f110e126561b5a0dbf07fe01548,24,53),(0x4212748e55b2d2bcbb28de3b9190,24,54),(0x361bd7271a525dc3385c2025e430,25,29),(0x4acba19c9d42cdb65dfe820d9700,25,35),(0x876c3e4fdcf8f70f6b176c7d350,25,43),(0xdacbd7ebbfd5589abca8ca23aa0,25,46),(0x1a777b805a0ac01e9f4421b43806,25,52),(0x1218a0b2884c71522b5a9f9174a0,26,35),(0x2024001d7446ffb27249c73cf2d8,26,51),(0x2442f0313e5ac91dbfe60b3ad7a2,26,52),(0xd0dbc4f492c2d1387c545009358,29,55),(0x2683898465eb7102d0b8cbbcd0a0,31,35),(0x79dbaf4ec6ddf243843339f1dec4,31,52),(0x1126e7c94dbef88d2b7a22b6db48,31,54),(0x274a07be6bd6374aeb1224bd2578,31,55),(0x1b356043cc8da0adb432c9a48150,32,35),(0x6a0c3f3d52e443308a63c05cf0,32,40),(0xabb9af04b2f2da1b99e55372d440,32,46),(0x585c49ea4a69d44cef633dd268d0,32,48),(0x24a8af6201cb2036076e56f3b498,32,51),(0x24ad30b49f71c205dbe87c672098,32,53),(0xe0826c7be4dfccf557f589765f8,32,55),(0x33e6fb768a375612180ad5a5d80,33,36),(0x28aeeeea02506e4dd21fb51b3a8,33,40),(0x2c9edc8122c24cd257c99242ec68,33,46),(0x314d3f45759e7d6dc7d1ecb4bc60,33,51),(0x6e2da1cc1866fce48939405d9e0,33,53),(0x51cbaa950e55db89713a17069ad0,33,54),(0x3ca1b3250a3035750923dca42f0,35,38),(0x35326227f8675508a2de720e8650,36,45),(0xb40bf744deea866f8985271ffb98,36,47),(0xe76702f041c6138ec82241cd0fb0,36,55),(0x8f2a508dc789f064d2e815fa31a,38,52),(0x5c9f861e74c8ec09270ba01e19,39,52),(0xf76c97ff0fb31357917d27481c,40,45),(0x120b95fed2039190223284ea7b8,40,47),(0xd8a509ea3c40e14adee0c126fe20,43,43),(0x6dfcc1f52aba88c5abbd463fc280,43,45),(0x6bda717e08f9698ad0269d51e094,43,51),(0x4cb637718e94868763405788c4f8,43,55),(0x4c69834e2024ab88840d94bba62c,44,51),(0x815b9fdc00dc9fc282ca9e5091fd,45,52),(0xf3b71270583a9a7bebd24eec4418,45,53),(0x228fb390791fc93e01c85cfff4e4,47,48),(0x563cfa28bf472ae46a6bb570ccd9,47,52),(0x5a5b756564d43189b01746cd180,47,54),(0x396abaad45ad45b69f1362171d70,47,55),(0x20e5644cc08ff38a046e5d172064,50,55),(0x277bafe6a6f84b42d7d65711f7df,52,52),(0xec4b840e62b09b90ab9812b9826d,52,53),(0x4c5f91a28c20728dd5d9fc19f873,52,55),(0xff489f820f2021d823ef4866c1ac,53,55),(0x57abb8654dd920688bba405752a4,54,54),(0x43d4128e23d5d186ea0010ea5164,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x169ca3a670b93e942473f7ed10,![14,15,-29,-40,16,4,13,19,-27,25,-17,-25,34]),(0x413f6a9d3a559887a132506340,![30,19,-9,-21,27,13,5,-40,-26,-31,20,-7,-5]),(0x2d763ce70aeeed748f2f5e1eb0,![10,-6,24,-9,10,-27,-33,-3,-11,13,16,40,3]),(0x12b94a8074705db89c54d5b63660,![0,1,2,-3,-1,1,-2,1,0,1,2,-2,-4]),(0xeeda142cebc7e9b61a4e71f40,![37,20,-30,-14,-2,-12,5,33,-40,22,16,-27,36])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1871 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1871

namespace W113Vega13.C00.N1875
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1875
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1875.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xcb314d248b3016254,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e020538052b0a24021f021d0219040e0a0f]⟩,⟨2,0x11d25ef206259a1b35,0x1001010110002,[.raw 2 0x1f775ff 30 0x13702373655351e3337313c303c2d1e2c1e2b012720215a1f0a13029819]⟩,⟨2,0xa053b078603b6afdc,0x100100211100,[.raw 2 0x37dfd5f 30 0x12b021938019634019630322f4b2d02290327141f3c1914150a0d029317]⟩,⟨2,0x78ea1d212af759cd6,0x20110101100,[.raw 2 0x3fd775f 27 0x1380205360f350a330f310f2d052c052b0221061d0412120d3217]⟩,⟨2,0x7ee8ccd0d30ae6e19,0x1001010210001,[.raw 2 0x1f77dfd 32 0x137026e360191356e313c30782d3c2b022736210a20019c1e1413181003db19]⟩,⟨2,0x199f605a9dfd0bcca,0x110101001112,[.raw 2 0x35ddf57 30 0x373655351e3337313c303c2d1e2c1e2b012720215a1f0a13029819013702]⟩,⟨2,0x2f9371cd9d04c67e8,0x1101001210011,[.raw 2 0x177ddf5 23 0x533052d052b0a23021d021902130212020e0f13013802]⟩,⟨2,0x202752fe29fc4a7e0,0x110101201100,[.raw 2 0x35ddf5f 12 0x1350132012d060137020104]⟩,⟨2,0xbbf1d7314c7380ae,0x1121001010011,[.raw 2 0x177ddf5 27 0x5360f350a330f310f2d052c052b0221061d0412120d3217013802]⟩,⟨2,0x6d212fc89976113a,0x110101001102,[.raw 2 0x35ddf5f 8 0x135020137020104]⟩,⟨2,0x2f1341fdeb31ac03c,0x110211000111,[.raw 2 0x35f5fd5 19 0x538052b0a24021f021d0219040e0a0f012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1875.length) := [(0x5beda3af1cbef7941a,3,44),(0x428a8a1bc47797500,13,18),(0x1f025f3344e313854,13,28),(0x105b446f0665533376,13,33),(0x2440f374c3cd3aea9,13,39),(0x9e6cd8a64944eeab2,13,43),(0xce1d2551402db6c04,13,46),(0xa92e0526f44439954,13,49),(0x63cfb98cc1a6203be,13,53),(0x291c614fa0a26e7ee8,13,54),(0x1a230ed53f719ac0,14,16),(0x1a230ed53f719ac0,14,26),(0x8bcefb0fe410f2580,14,29),(0x525f3bd483c2ca03c,14,31),(0xbcf05e484cf80a5de,14,33),(0x317dfb35dd30d41,14,39),(0x437a504899dea1116,14,43),(0xb8ab5a5f965329380,14,51),(0x7612f916c83006fa4,16,24),(0x71e651ddb26268082,16,43),(0x6f02f03e07914c5c0,18,24),(0x181e3383961efb3fe6,20,45),(0x295a14b5ead69eaa2,21,45),(0x2513c11e156971250,21,56),(0x6e0fa44f14bebb78,23,54),(0x649a90bf66d0dc768,24,35),(0x166a7179de47ff498,24,39),(0x1f8fbc241125afb4,24,40),(0xfd3aaf837119ccee,24,42),(0x14d7f1f01faccd946c,24,48),(0x1d273b0153e516a29c,24,49),(0x105dd4da11a8aba46,24,51),(0xed41635b62b8103d4,24,53),(0x330e8ed9f64c15943c,24,54),(0x8d2f9c169432450c0,25,25),(0xa2a6bab7664b05060,25,43),(0x6fc10b361ff76dfcc,25,55),(0x11390bef5a49035c4e,25,56),(0xa0c49ef6d1ed74760,26,51),(0x529bf326d325794bd,26,55),(0xf4e4eb89ed9c32ed6,27,55),(0xd858b188097909126,27,56),(0x881699fd3638144ac,28,45),(0x2436d9408452228f3,28,55),(0x365678850f9f6816c,29,32),(0xcb1e9e17ca6b44b80,29,33),(0x2e9fe06890617c5c0,29,45),(0x8461ef91efa2df46d,29,55),(0xcfc33ef721dfbeea4,31,31),(0x86367a1026ace0de8,31,32),(0x108697118ddd71c884,31,51),(0x8cb1c9c86f012bc,32,39),(0x3ada634257f093852,32,46),(0x1483e91a2af2a2126,33,33),(0x2773236aa69ea277,33,39),(0x170f9c7b39ccad386c,33,44),(0x31ae5e3fb51bc3e274,33,46),(0x1724379526ce4870e,38,43),(0x14a795b91df2425ca,38,45),(0x1a989c6c31b3e3328,39,43),(0x14bbf9a9a96970559,39,45),(0x1667b1d0a5f84bf3e,39,56),(0x1265cac5a9eff13b4,40,47),(0x10012554b36266bc,40,54),(0x1046155c5ec1c9bac,41,54),(0x998e30cc8698f34,41,56),(0xc3f3c419d7b4192e,42,45),(0xf31c670582cb74c0,42,47),(0x4742c60ad0b5985aa4,43,43),(0x1b8d49ee9852ba4408,44,47),(0x240f210e8836b1a479,44,54),(0x213f20ba601c42a5ab,46,53),(0x2bde84115ca749a9f,46,54),(0xa6272c670c3f7fd7b,47,49),(0x180c8e994d078f681c,47,52),(0x136c5b7e8571c5a30f,55,55),(0x32efb52f6c008d3b0f,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t1875 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1875

namespace W113Vega13.C00.N1877
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1877
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1877.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x310566145e3a38,0x1001010110002,[.raw 2 0x1f775ff 30 0x137020f390f382836373537310f300f2d0f2b01271a21421f0a1301be19]⟩,⟨2,0x16d796e61d863e,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b02053905340a30052f021e04190215020e0f11]⟩,⟨2,0x88f21eb192022,0x1001010210001,[.raw 2 0x1f77dfd 33 0x137021e391e38503655356e311e301e2d1e2b02272a210a2001841e141302e31b]⟩,⟨2,0x125982e40685a6,0x1001010210011,[.raw 2 0x1f77df5 12 0x13702010401350132012d06]⟩,⟨2,0x30c595aaeeb41a,0x2000100111000,[.raw 2 0x3fdf57f 22 0x13902022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x19d80b9721e010,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13802013202]⟩,⟨2,0x9a12cb216b7b0,0x110101201110,[.raw 2 0x35ddf57 33 0x1e391e38503655356e311e301e2d1e2b02272a210a2001841e141302e31b013702]⟩,⟨2,0x272468f8d7fc6a,0x110101001112,[.raw 2 0x35ddf57 30 0xf390f382836373537310f300f2d0f2b01271a21421f0a1301be19013702]⟩,⟨2,0x61d9e91e228c6,0x2010110101100,[.raw 2 0x3dd775f 12 0x13901350131040708013802]⟩,⟨2,0x6d6cb72e0fe50,0x2111011000111,[.raw 2 0x3575fd5 22 0x22a0128012701261421141a3c0e0a0d01af11013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1877.length) := [(0x9bde9300474ce,3,56),(0x2c03864dceb7e4,7,32),(0xa376ed8a82e78,7,42),(0x1a345cf062b0ec,13,29),(0x97c54e415e41c,13,32),(0x43b0d111eb5b4,13,39),(0xe6270ccd99894,13,47),(0x1bd7f8b3b25fe4,13,49),(0x3d7d7d647efa1c,13,53),(0x7f79af854e2310,13,54),(0x100f432acfd2e4,13,57),(0x21b2b3218ff464,14,14),(0x322ae14e8b7730,14,26),(0x151a033b0f6e18,14,33),(0x410e6f2d55c990,14,43),(0x21ac5227df0718,14,47),(0x21b211d940f2f4,14,51),(0x45875a26c4b56,15,43),(0xfec2dd3b08310,17,43),(0x158ef0b038e998,18,47),(0x1662271bfec8aa,21,45),(0x2d6cdd6947eb14,21,47),(0xc99f46de12968,22,24),(0x2d545b2c15718c,24,29),(0x2175b0a42b684,24,30),(0x1479c1e33e9b44,24,31),(0x5aff97ec9b37e,24,39),(0x15c3fa6ae053d8,24,43),(0x5342ab5670219a,24,48),(0x2e85ae543ba54a,24,49),(0x6717746b3344e8,24,53),(0x86be58c474b352,24,54),(0x99582ed1b69bd4,24,57),(0x519b907e29190,25,25),(0x2e2df5dc7dcf08,25,29),(0x382ee65666a4c,25,32),(0x4a17fd9a50fb3c,25,55),(0xe1614674054b2,25,57),(0x42ac2315068ea8,26,43),(0x361c8175d97706,26,47),(0x7fe76524049c,26,51),(0x19055022e344a4,27,31),(0x229193d40af9d0,27,45),(0x2960387e23e574,29,32),(0x144316a687f8ec,29,33),(0x8dd1fb0dd21d70,29,53),(0x7fe76524049c,29,54),(0x1b7bcd1e092d2e,29,56),(0x13d81b2c079c54,31,31),(0x45f95b45af3dc,31,38),(0x49584406480d1e,31,53),(0xfcd85bc7ce0e2,31,54),(0x7466dbf5e03d0,32,32),(0xdc1a14bb35d24,32,36),(0x2ec24aae71a2a,32,38),(0x19d68f0487c03e,32,57),(0xe69c8840e11c,33,33),(0xc5cf4b3d8fb3da,33,46),(0x1ddeaef428fa6,33,47),(0x41b2f726ad932a,33,49),(0x7f972aec8402e6,33,51),(0x13e37ad2abc6d0,33,53),(0x70f86d14c2960,38,43),(0x166f3d072d65a,38,45),(0x17147908a1984,38,47),(0x2834e0a52721a,39,45),(0x14186cb762301,40,43),(0x2bd99a6aff610,40,47),(0xd798dfbaff0a,41,45),(0xfba4cfb16a4b,42,43),(0x50956de407790,42,45),(0x5694025628be7,42,47),(0x80fb373a1519a7,43,43),(0x39d85ab508349c,43,51),(0x230dcf5b36eeca,45,49),(0x7c12280cb03e7b,53,57),(0x817b684f91f66d,55,55),(0x914e9c809ba61b,55,57),(0x8584a2c20826ad,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1877 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1877

namespace W113Vega13.C00.N1878
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1878
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1878.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xd2566d5cee8a3968e8,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e020139022404]⟩,⟨2,0x540521f2c77e97f6986,0x1001010110002,[.raw 2 0x1f775ff 32 0x137021e385536733555313c303c2d1e2c1e2b01272c217e1f0a130c1002f21b]⟩,⟨2,0x19b4d8ddde2e9e5f82a,0x1002100111000,[.raw 2 0x1fdf57f 6 0x12e02013902]⟩,⟨2,0x7f36ff6b9a96326600,0x1000100111200,[.raw 2 0x1fdf57f 6 0x12c02013902]⟩,⟨2,0xfc6785bda7577b580c,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b020a3405310a30052f052d0525041f06191411]⟩,⟨2,0x1f15a0af2d8dbeb136c,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0x17bf0239e5a09cfff72,0x1000210111100,[.raw 2 0x1ff755f 8 0x12c020704013002]⟩,⟨2,0x1ae194d37fa193222c0,0x1001010210001,[.raw 2 0x1f77dfd 32 0x137026e360191356e313c30782d3c2b022736210a20019c1e1413181003db19]⟩,⟨2,0x7a25f1fabaf608e394,0x1001000111002,[.raw 2 0x1f7f57f 8 0x136020139022404]⟩,⟨2,0x68d52e24053f0f28f0,0x210110101100,[.raw 2 0x3dd775f 6 0x13202013802]⟩,⟨2,0x2c3c1559a0d709bd2b2,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13802013202]⟩,⟨2,0x38f763cbfbe75b3de8,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x1370135012d060132020104]⟩,⟨2,0x13f4546c09a6b26c7bc,0x110110201100,[.raw 2 0x35d7f5f 19 0x13202053605350531052d022106190213140f]⟩,⟨2,0x37ec155fbe1b1571bfe,0x110101001112,[.raw 2 0x35ddf57 32 0x1e385536733555313c303c2d1e2c1e2b01272c217e1f0a130c1002f21b013702]⟩,⟨2,0xa2521099d49efb24fc,0x1000100211100,[.raw 2 0x1fdfd5f 10 0x12c0201300223020706]⟩,⟨2,0x4c43e07c59d84e29a0,0x110101201100,[.raw 2 0x35ddf5f 12 0x1350132012d060137020104]⟩,⟨2,0x8838ea606964d71024,0x111011000211,[.raw 2 0x3575ff5 6 0x13902012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1878.length) := [(0x88054b17be5fe1e7c8,4,39),(0x3d72688d168c9f5fd78,13,33),(0x19a8c93d2d2d8c8161e,13,45),(0x239c254801da6d0e58a,13,46),(0x4006a5ba44e457b3c5a,13,49),(0x532d7264a932f54e8f8,13,53),(0xb5b960ded03e7568956,13,54),(0x5e0b1987a33ccb26358,14,51),(0x3aa2b055c4ef8036e80,15,43),(0x66aeaf79c349a3af2a,15,54),(0x2deb237378f8ea1931c,16,24),(0x29a51326836609cdcc8,16,32),(0xc6b8b54d5cd2d96bfe,16,43),(0x33d2c13a214bec8782e,16,47),(0xa1675b95cbfad5646e,17,54),(0x33e736aa45739461442,17,56),(0x31796cf26bfa3324b0,18,47),(0x2996de42ac39b894,19,54),(0x2a29a306d9c63f026a2,20,45),(0x29a73f4bd5a05583e7e,22,45),(0x7ea334350169fe5458,24,39),(0x1861558a3b9492d87a,24,46),(0x6d680b7a82a0558df62,24,48),(0x603ef516fc0d914cd56,24,49),(0xb0bb4d18442a83273da,24,53),(0x11a298351f50b7c7819a,24,54),(0x7c9eac3d738a61f54,25,29),(0x139ad5c69a60876df34,25,54),(0x84ef21e08582cc0c062,25,55),(0x11b92a7061af3c6d5e4,26,45),(0x3635e6152239655dde0,26,49),(0x12bf65f47efea1ae650,26,51),(0x548d03176616aaea10,26,54),(0x104e80415f3daa10a98,27,31),(0x1b052d3f1461024e790,29,32),(0x13227ff85f548800810,29,33),(0x68b697fb85c753baa92,29,53),(0xa56479d5487f2b4988,29,55),(0x4eca12d7a0e15ac94c,29,56),(0x87e6f4c4d3fb04865c8,29,57),(0x42102b631d2b28ff43c,30,57),(0x300ebee96386a5908c0,31,31),(0x6d13a2a572a486e52c,31,38),(0x957df1c5dcfdd2b09a,32,43),(0x221fbeb0bdd753456f2,32,47),(0x1940fed5a695cf53c02,32,51),(0x1b11eaa4642a31d880,33,33),(0x1f29a4b1325e2a90ec,33,39),(0x19ca4f0146df9620b674,33,46),(0x2a17a5c5674286fe47a,33,49),(0x2cf03d58f379efa46ea,33,51),(0xbf5aebfd67f82d21fe8,33,53),(0x1bd40533db431331498,33,56),(0x331b9b9455227e0f2c,38,44),(0xd16963ddf15920f94a,38,45),(0x269b371986e1c1545,39,43),(0x83a70ad4cf43008ff1,40,43),(0xe1db8253a57316947e,40,47),(0xb01286dd6b5caeac77,40,55),(0xd804222396d76c514e,41,45),(0x183d3fce1e3f035520,41,55),(0x2b00390d9be1ba739f,42,43),(0x97f2153a748c932ae6,42,47),(0xbbddc7ee133d3bb3cf,42,57),(0x44616c8837af2d1d34a,43,43),(0x42073a37972c7aaf3d1,44,44),(0x81684c3b6f5f450a6b,44,47),(0x8b644220cdc499041db,44,51),(0x7e52331e81a73a2c5e4,46,56),(0x1bae9a63c780b8af41f,47,52),(0x1864731058fb4d63e6,48,57),(0x92ea2becc0506c10e74,49,56),(0xf51b440745a5ee51d93,51,51),(0x7e03f5d91f1b03abcb4,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1878 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1878

namespace W113Vega13.C00.N1880
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1880
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1880.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x641faf64132d7ad47b698,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0x5bfa18b915059bdeadaa4,0x1002010111100,[.raw 2 0x1ff755f 6 0x13802013002]⟩,⟨2,0x2fa6093e31009c333d5e0,0x1001010112001,[.raw 2 0x1f775fd 8 0x136020704013702]⟩,⟨2,0x75eed08762ed4d6f6dcbc,0x110110201100,[.raw 2 0x35d7f5f 19 0x13202053605350531052d022106190213140f]⟩,⟨2,0x250c4c06ea5ddfe4668b0,0x1001000112001,[.raw 2 0x1f7f5fd 8 0x136020137020704]⟩,⟨2,0x64e06dedf42b70dca72ac,0x110101002110,[.raw 2 0x35ddfd7 8 0x137020136020704]⟩,⟨2,0x3f3d30d07d208c9dbb234,0x1000100211100,[.raw 2 0x1fdfd5f 10 0x12c0201300223020706]⟩,⟨2,0x218723f21bc45c51601e8,0x1001001210011,[.raw 2 0x1f7ddf5 19 0x53605350531052d022106190213140f013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1880.length) := [(0x11a21dbd0c53fec839660,2,39),(0x14429fee8af7c19939a2c,4,39),(0x54ed867472828da761690,11,32),(0x8b2a968b166fd168dc4,13,40),(0xf33b4ff7751c36aa71c58,13,47),(0x1bd16b0cdfb7c5e032ea90,13,54),(0x16cc9daee7541e8e85e554,13,55),(0x48a99ed13262e9a052ba8,14,16),(0x1d8d22ee2725e87ce9f30,14,36),(0x4028574ffb863e943408,14,42),(0x6a9a9ed8345de4da24c48,14,51),(0xe05f5adbfc6f9b7f5fad4,14,54),(0x12e738a80d9fc873841e8,16,43),(0x31f1d5f5d0a470b428904,16,49),(0x1ee34e99509ccdea89884,19,49),(0xfc10dff7218e47cde8b8,23,25),(0x5c8039546545671c12ed8,24,35),(0x552dd1c09150c9126454,24,42),(0xd3774c0867171f2ac2558,24,52),(0xdca8aa5615f384473b3c,24,53),(0x1bcf454419c8533afe62c4,24,54),(0x176946e88cf3f96668390,25,25),(0xdd205bb507085c28b6b0,25,27),(0x14368ad4583a3fe86e050,25,31),(0x44a41b36b416584ee6784,25,48),(0x41e4e140399f40a835cc8,25,53),(0x88a1f491d2bc3dbb95360,25,54),(0xb5b9fafd5e62477161c9c,26,54),(0x1b08d8746e3f0a90b338,27,42),(0xc20e2dc6b16428ef90284,27,48),(0xd6667d9461404a4d687c,29,40),(0x1067bbebedcdc44ce694,29,41),(0x3856fd9465d44e5341e54,29,43),(0x298a26e47bdd0915727a0,29,46),(0x4de6729aa9624c28a3978,29,48),(0x796a43aa5fddae49535b4,29,50),(0x9665c0dbd4c425133fa9c,29,54),(0xe086f9f89ab30bfc3a484,30,55),(0x144e9a553417d8a963a734,31,45),(0x35ba14ced3a44429ab104,31,47),(0xe058938a23c983a028420,31,52),(0x1cee797a28b3d28826e2c,31,56),(0x3000d2f25ea777fdf4fd0,32,36),(0x6ec9a934db30c001d44c,32,39),(0xe80a4a76ee704f87211bc,32,46),(0xa32da6f8b03d0dde1fc80,32,51),(0x948f5879606ce78285930,33,36),(0x8e5e0af59b47f0d33a04,33,45),(0x18b4e4d8c1c790efaa70,35,40),(0x2540d1c880f1b81ba84f8,36,38),(0x3bc0255e101ede1e646428,36,45),(0x229188d03f5660efc01dc,36,49),(0x4dc5eee704d610fe304c28,36,55),(0x684333fd5707d999ac90,36,56),(0xc7184005744e8ed70ee9,39,43),(0xa515b56af9abdfd6eeb6,39,52),(0x2bb9b7857adb5da76c9d0,39,56),(0xfb48bd8a033a1418b068,40,43),(0x25222451c9792c8f8cb2,40,47),(0xbe3fd89ad1e297fb8bba,40,52),(0x7605f8bc0209c95228ac,40,53),(0x8492e395c0624bc256e2,41,54),(0x1e3a037750ff87e224d0,42,49),(0x186a97ab10b6c2d1258c,42,56),(0xb5becd95cc3a78d8ac889,43,43),(0x14dca9731ca5924e7221d9,43,46),(0xa02f1501c7f11644d8be5,43,48),(0x6886891682b2760e54b3f,43,49),(0x18bebdc9f4dbaaf2e78a6b,43,51),(0x1648eabeb30faf60712d5e,43,53),(0x156cd2c9c701679a2d28d0,44,51),(0x44473d436ec74b103ad002,44,54),(0x29bf08210c269a515e481a,45,45),(0x153abdc82d00361d835c1a,45,55),(0x241486571fbf1862fe1e78,47,50),(0x86c796fb1ab8955880754,48,56),(0x7ec150879a7c3bdf0cec8,50,50),(0xe4db52d31cb1e100b2ba6,51,51),(0x822f1cf1b0e3a2a8283bc,51,53),(0x657433d71388ed2c2dbfa,51,55),(0x28357f263425a1cf61cf6,51,56),(0xec9efbfc5ef94cad0c93c,52,54),(0x63764264808fc514a2840,54,54),(0x420fb7953ee6773b551ba,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1880 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1880

namespace W113Vega13.C00.N1881
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1881
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1881.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x55dc60de4fa6bba,0x110211000111,[.raw 2 0x35f5fd5 10 0x1380207020206012e02]⟩,⟨2,0x8d4aabb30de6b6,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e0201380207020206]⟩,⟨2,0xcf092be57f2f2b0,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e0207040138020204]⟩,⟨2,0x6dd4c140f75fd66,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b02058a3802c52f0329102810271e2102a21901a01602a2150baa13]⟩,⟨2,0x902755213e82f98,0x110110201100,[.raw 2 0x35d7f5f 19 0x13202053605350531052d022106190213140f]⟩,⟨2,0x4a10b0253c62694,0x110101002110,[.raw 2 0x35ddfd7 8 0x137020136020704]⟩,⟨2,0x2c09321a9e2abe6,0x1001010111102,[.raw 2 0x1f7755f 10 0x1360207020206013802]⟩,⟨2,0x43d156470bed702,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x54c5a0ee8231ba6,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0xb329dffc8f77e4,0x110102001101,[.raw 2 0x35dff5d 8 0x13502012d020704]⟩,⟨2,0x16f572770d06eca,0x1001001210011,[.raw 2 0x1f7ddf5 19 0x53605350531052d022106190213140f013202]⟩,⟨2,0x39cd833fe743fb0,0x1011011200011,[.raw 2 0x1d75ff5 29 0x58a3802c52f0329102810271e2102a21901a01602a2150baa13012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1881.length) := [(0x2e0c5958f6fa7a5c,2,49),(0x4d37c1e99e703d56,2,56),(0x192160e80e13b014,3,13),(0x6f8c6e857eafb9a,7,51),(0x78ff7b9f9a93584,13,13),(0x27be8350d481ab8,13,14),(0x487b66f048bc58,13,39),(0x3cb4ac625da9f62,13,51),(0x34b7e11482cddd4a,13,54),(0x24739dae9e3b9cf0,13,55),(0x5fbd07fde5589f0,14,16),(0x1f95e78fac88ecc,14,24),(0x1d93f2b6b3c40,14,39),(0x19d6e0f4fbc107a2,14,43),(0x535e8c90e4d06c,14,47),(0x1061bfb9f6915bd6,14,50),(0x29ef28430e01e04,14,51),(0x221138551e6294c,15,24),(0x18f002d0fb34f60c,15,47),(0x9d785a5604793d6,15,54),(0x747bedeb1229226,21,45),(0x1003234fdaeca300,21,47),(0x12541e11e6de6da,23,45),(0x1a8e8acd07bdbf20,24,35),(0x23c9ff184de5f10,24,38),(0xa154801a2f698e,24,40),(0xecd0891b8ebdf6,24,43),(0x343927bf535067a,24,44),(0x17ee57f6c86fd462,24,45),(0x1094ce06e676c7e8,24,51),(0x1117357bbd399450,25,25),(0x57a6decf30d7528,25,31),(0x2df906917fa3d2,25,47),(0x1192bdf6accd3d86,25,49),(0x3fff7af5a1efe92,25,52),(0xe9bd85fd9c26030,25,53),(0x1b5ddf43256804b4,25,54),(0x2feb4ce877707f66,25,55),(0xd9484148296f84a,26,52),(0x5ebe870e5618d4a,30,47),(0xbe20376fc5decf6,31,45),(0x10b0cae9fb9e3038,31,47),(0x5b0e65408544054,31,51),(0x30b70f74a68d5c40,31,52),(0x22dd206912039b3e,31,55),(0x1abda9538bed66,32,39),(0x8cf9a8c9e74156,32,45),(0x6ab2d6341765fe2,32,47),(0xba868b4a9c07018,32,48),(0xe8fa78902443ba,32,54),(0x10eb0d243f4e3876,32,55),(0x2fed169cfd130c22,32,56),(0x1f3e52133dce8128,33,35),(0x85a98bb64b4fa8a,33,45),(0x2ec399c1aa47661e,33,56),(0x12f875debd451cea,35,52),(0x166c44261a477992,36,54),(0x2865050197e5b6b,38,43),(0x8361a1353fa721,38,45),(0x113d94b3de3f10e,38,47),(0x21c5afe8a2e0d0e,38,54),(0x118a69c6635be49,38,55),(0x491034c333eeff,39,45),(0x10e428fb06c837e,40,54),(0x57c6b8ddc8191e,42,47),(0x502eb91a2e7cc9cf,43,43),(0x13a342f8bb422149,43,44),(0x3574f83494e5e019,43,51),(0x2af0656dc342732f,43,54),(0x41315391df692783,43,55),(0x67af59b96352d6df,44,54),(0x5daf833944ea1123,44,55),(0x1b33192098947526,45,55),(0x229c278fd2eca1b,47,50),(0xac03422dc239a44,47,52),(0x2dd0c6b09c3f741c,51,55)]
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
theorem conclusion : AffineWireTree.Solves t1881 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1881

namespace W113Vega13.C00.N1885
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1885
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1885.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,2677,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,958,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12e020004013602]⟩,⟨2,0x550ee,0x1001200111000,[.raw 2 0x1f7f57f 28 0x12e0255390f3755360a33032a0a230a222a1f0a1b1c1a061901c817]⟩,⟨2,0x23cc1,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b02323901fa34323101fa307d2f4b2d03290727321f018c191e1503f417]⟩,⟨2,70569,0x1001010121100,[.raw 2 0x1f7775f 8 0x138020139020104]⟩,⟨2,94806,0x110211000110,[.raw 2 0x35f5fd7 8 0x13602012e020004]⟩,⟨2,30700,0x1001010121110,[.raw 2 0x1f77757 8 0x138020104013902]⟩,⟨2,74527,0x120101011001,[.raw 2 0x37ddd7d 10 0x1390203040131020704]⟩,⟨2,0x1d4be,0x110101020001,[.raw 2 0x35ddffd 8 0x139020138020104]⟩,⟨2,5836,0x1021010101110,[.raw 2 0x1f77757 10 0x1310207020306013902]⟩,⟨2,86989,0x110110201100,[.raw 2 0x35d7f5f 25 0x1320205390a35053305310530052e0a2d052b021a08191415]⟩,⟨2,17919,0x1001001210011,[.raw 2 0x1f7ddf5 25 0x5390a35053305310530052e0a2d052b021a08191415013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1885.length) := [(4566,0,0),(9502,0,1),(8589,0,2),(9840,0,3),(10084,0,4),(8986,0,5),(9350,0,6),(9412,0,7),(9462,0,8),(10004,0,9),(9331,0,10),(9856,0,11),(9068,0,12),(4523,1,1),(10005,1,2),(9386,1,3),(8980,1,4),(9526,1,5),(9836,1,6),(8652,1,7),(9260,1,8),(9330,1,9),(9069,1,10),(8888,1,11),(9876,1,12),(3474,2,2),(10137,2,3),(11041,2,4),(8284,2,5),(8891,2,6),(10311,2,7),(10014,2,8),(10589,2,9),(9756,2,10),(11049,2,11),(7839,2,12),(4929,3,3),(9380,3,4),(9381,3,5),(9840,3,6),(9108,3,7),(8926,3,8),(8691,3,9),(8795,3,10),(9074,3,11),(9952,3,12),(0x1726c6,3,25),(0x48e6ed,3,36),(0x24e5e,3,39),(12278,3,40),(72057,3,45),(0x469a6e,3,51),(0x67148f,3,57),(4298,4,4),(9953,4,5),(9928,4,6),(8546,4,7),(8703,4,8),(8540,4,9),(8735,4,10),(8268,4,11),(10630,4,12),(4518,5,5),(9051,5,6),(9907,5,7),(9790,5,8),(9922,5,9),(9738,5,10),(10001,5,11),(8596,5,12),(4738,6,6),(9910,6,7),(9375,6,8),(9218,6,9),(9289,6,10),(9798,6,11),(8986,6,12),(4327,7,7),(9400,7,8),(9235,7,9),(9171,7,10),(8548,7,11),(10028,7,12),(4657,8,8),(8904,8,9),(9460,8,10),(8903,8,11),(9645,8,12),(4232,9,9),(9297,9,10),(8606,9,11),(10051,9,12),(4791,10,10),(8973,10,11),(9545,10,12),(4173,11,11),(10516,11,12),(0x37ae53,11,43),(0xf7500,11,45),(0x1c08c5,11,47),(11439,11,55),(0x2c1f6,11,56),(0x63389,11,57),(4221,12,12),(0x59aab,14,43),(0x77951,14,46),(0x19bd8,18,45),(0x49478,22,35),(0x74a26,24,35),(0x496ec,25,35),(0x885d6,25,45),(36006,25,49),(0x212a6,25,52),(56012,25,53),(0x6cac7,25,56),(28096,25,57),(0x5e4f5,26,35),(1942,26,39),(0xaf2ff,29,35),(0xd84d9,31,35),(0x9656a,31,43),(87468,31,47),(0x4646d,31,54),(38377,31,55),(0x1aa52,33,35),(0xb69e5,33,36),(0x2f8aa8,35,53),(0x13cd34,35,55),(0x1982ea,35,56),(0x9474f,35,57),(0x6513d,36,43),(0x71f53,36,45),(0x10f1fa,36,47),(21297,36,56),(7503,39,44),(14938,39,47),(33628,39,49),(3238,40,47),(48716,40,49),(21848,40,56),(49110,40,57),(0x67b65,43,43),(0xa8a43,43,45),(0x159e13,43,46),(0x49fc8,43,51),(0x66287,43,54),(0x257cc,45,45),(0x16f7e8,45,46),(0x11a7b9,45,48),(0xb65e0,45,51),(35933,45,57),(0x1b65df,46,46),(0x419f8,46,51),(0x179b9b,46,53),(0x2753f6,46,56),(0xd5dec,46,57),(69096,47,51),(62888,47,53),(0x45402,48,55),(0xe2426,48,57),(0x6669c,51,53),(0x7cada,51,56),(0x4649b,53,55),(0x922be,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(45189,![1,-1,1,1,1,-3,-1,-2,-3,2,-1,4,3]),(8559,![2,-4,1,1,0,2,-2,4,-3,-1,2,0,0]),(6,![6,-23,40,-8,-30,17,18,-33,-6,-6,-10,-30,30]),(786,![18,-8,8,-8,-1,-13,-37,-40,-20,26,3,20,26]),(443,![13,10,6,40,25,-16,21,-8,-16,-11,-27,7,11]),(317,![21,5,40,-14,-23,16,-3,2,-17,-36,-5,-23,20])]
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
theorem conclusion : AffineWireTree.Solves t1885 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1885

namespace W113Vega13.C00.N1887
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1887
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1887.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x51d7d8f94a0c50342c02,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12e0205370532041f021d0219020e0a0d]⟩,⟨2,0x305a336d69d503063444,0x100121100,[.raw 2 0x3fdf75f 22 0x13a0202290128012701261421141a0a0e3c0d01af11]⟩,⟨2,0x49b12d5ef682212329e2,0x100111200,[.raw 2 0x3fdf57f 22 0x13a02012a01290128012701261421141a460e01af11]⟩,⟨2,0xa11f457584ce34c0d336,0x200111100,[.raw 2 0x3fff55f 33 0x13a021933643002932e082901280127019624501f0a19780e0a0d01960702de19]⟩,⟨2,0xa6d088270a95b5a2f9b4,0x110110201100,[.raw 2 0x35d7f5f 21 0x13202053a053505330531052d021d061902120f11]⟩,⟨2,0x5a51c162195b5f91f52a,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x12e02053705321423041f021d0219020e0a0f]⟩,⟨2,0x4d049dbaac4e63bb14a,0x1110010001121,[.raw 2 0x15f7f5d 12 0x13302013a0130012d020708]⟩,⟨2,0x294a58fb6147fd6d7658,0x1001010101210,[.raw 2 0x1f77777 23 0x13902143a0f37193505320a23021d041b02190c0d1913]⟩,⟨2,0x2ea32006cc1cabb4f514,0x1001001210011,[.raw 2 0x1f7ddf5 21 0x53a053505330531052d021d061902120f11013202]⟩,⟨2,0x98c22b56f8a68f5d3ca,0x1001012110010,[.raw 2 0x1f775f7 8 0x12d020704013502]⟩,⟨2,0x394102fb72bcafa28742,0x1001011110020,[.raw 2 0x1f755ff 12 0x12d020704013a0133013006]⟩,⟨2,0x1985292c8a48536e1b0c,0x110100001121,[.raw 2 0x35dff5d 12 0x13a0133013006012d020704]⟩,⟨2,0x1cc96e07e6c51476f036,0x1101110020,[.raw 2 0x3f5d5ff 12 0x13a0130012d020708013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1887.length) := [(0xad8db5c1eaac91a9aa2,3,41),(0x1026dcb8963e3360692e,13,39),(0x1970d976792af12827e8,13,40),(0x9a87d68f9b2479c9bdca,13,45),(0x2101711b3d8da9c74552,13,47),(0xb2a03135b06e72e74a0,13,49),(0x4eadeae406ab4b00a078,14,35),(0xa98395a832b5a700ad4,14,39),(0x3f4953e61703e33ac80a,15,46),(0xd3d7cab13fd358a097c,16,29),(0x30151f89382e12c56e38,16,46),(0x8fb12e4441926a958b1a,16,51),(0xad4371c59b48c124ec8,17,35),(0xeeed8c21ff2e069b1ce8,17,46),(0x337d70e474a25656516c,18,18),(0x22292f6a600c5468129e,18,51),(0x3f7601cce413e8973e52,18,53),(0x27329ab69ed6f0f0ab70,19,53),(0x220abeca74fb0b0fdcec,21,25),(0xd7dea2affd320e6353c,21,31),(0x298a374d4d9a7f095fca,21,57),(0x2243963dc4c17f2e3ecc,22,25),(0x4c3369c3cccdd62b8c5c,22,51),(0x11eabe731e55b1e29e8a,22,57),(0x84e47bbae25ddd75f478,23,25),(0x14a3dd16443672f9cbf1a,23,45),(0x54a8f3cb9ee525e19022,23,53),(0x1181c53b4509f80fda4aa,23,58),(0x17d10085886667ca4b408,24,35),(0x292799493f16b5cfb18,24,39),(0x95bc13351952821d21c0,24,49),(0xa9fd0be6be57512e0774,24,52),(0x4063bbe726d1d06cb26c,25,25),(0x546def6a139e325deb5c,25,29),(0x6dfc21700d921446ca8a,26,45),(0x27b629b91eed7d11c458,26,52),(0xd93a74da9155d0eed10,27,40),(0x2a0a3a596cc181c379be,27,52),(0xa7223ad927dec2401fa4,28,36),(0x1582edfb9402f36c6a2c,29,30),(0x39274400fdf5d63f6e,29,40),(0x51dbdd5b1c77893ca0a,29,41),(0x83286a4722b20e967aa4,30,58),(0x198726f54cfec5793d44,31,31),(0x54efcc87b71b2ac60620,31,32),(0x77b05b457b69db90f9f0,31,33),(0x1641cae3f1033b1d2596,31,45),(0x9d44bb7534842933d890,31,52),(0x39f7532affa31deea74a,31,53),(0x2519d024f1657f15707a,32,43),(0x213650239258a10f1c64,33,36),(0x3287c11565f753a03836,33,45),(0xc9f09803e69b9bd66356,33,46),(0x3be106568586ddb52ce2,35,38),(0x2206182fc276f654b68c,35,42),(0x255249c0d35fec63243b,38,48),(0x169bc92cc50218039972,38,50),(0x248f4f08314c99fa87c4,38,58),(0xbe29ed2594ed96444a8,39,47),(0xc2223e268b3d11f37a5,39,51),(0xa0a01f62d93be35db36,39,54),(0x3613da2da1fb0163d9a,39,55),(0x1d4cc00bb94ed5a47870,39,58),(0x28979f59830aa16848c6,40,47),(0x6083ebf1b5e836c10c,40,49),(0x1851f34a04d03f5145e4,40,50),(0x312c8b490b854b41941c,40,51),(0x45291155f61ceaab00e,40,54),(0xed2c44f286617771b5f,40,55),(0x22a13ce7b21bd3d6c1b0,40,58),(0x96019fdefcd23fedc54,41,47),(0x9cf7242e154ced44292,41,48),(0x42665ecb1f2740ebd940,41,58),(0x2848fff166ea0024ac49,42,48),(0x2455b58ae7cbfd6675e,42,50),(0x244211751d616996bb6,42,53),(0x18f48f8edcff2eb486a7,42,57),(0x141d00193d8f69b9b7ce3,43,49),(0x2589b2f19ababb61b76e,51,51)]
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
theorem conclusion : AffineWireTree.Solves t1887 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1887

namespace W113Vega13.C00.N1890
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1890
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1890.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x9ad7724e7c5af6106bc4,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12e0205370532041f021d0219020e0a0d]⟩,⟨2,0x21197ef99e982ae0c2c1e,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013a02]⟩,⟨2,0xf89eb737ca6ad6b0ca4e,0x1001010211001,[.raw 2 0x1f77d7d 36 0x13c0202933701d7365f353c3102cf30782d3c2b022a04a62322210a20601e181004d81b]⟩,⟨2,0x9ab9e068af049914ee74,0x1001020111001,[.raw 2 0x1f7f57d 6 0x13c02013602]⟩,⟨2,0xb17b71b536d870d6392,0x110121000110,[.raw 2 0x35ddfd7 6 0x13602013c02]⟩,⟨2,0x145d5b7eb5fe8519858a,0x110101200110,[.raw 2 0x35ddfd7 36 0x2933701d7365f353c3102cf30782d3c2b022a04a62322210a20601e181004d81b013c02]⟩,⟨2,0x49d667462fccfed502,0x1001010110200,[.raw 2 0x1f775ff 23 0x13b020a3505330a300a2d052c052b0221061f02161913]⟩,⟨2,0x29ab40f9aec098aebe98,0x1001010110210,[.raw 2 0x1f775f7 8 0x13b020104013502]⟩,⟨2,0x923d9d7d4702f9833464,0x1001012110010,[.raw 2 0x1f775f7 8 0x12d020704013502]⟩,⟨2,0x5b9b6e9f48c4b767a28,0x110110200110,[.raw 2 0x35d7fd7 12 0x136022204013c0135012d06]⟩,⟨2,0x5f9ab96be3be44347cae,0x110110201100,[.raw 2 0x35d7f5f 21 0x132020a3505330531052e052d052b021d08190f11]⟩,⟨2,0x215ebf16cb0493a26054,0x1001001210011,[.raw 2 0x1f7ddf5 21 0xa3505330531052e052d052b021d08190f11013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1890.length) := [(0x18d3b57ec1467bb756a8,3,16),(0x25fb1aca516a9e748b48,3,41),(0x888311a1ce06c0109f290,13,35),(0xe7ac98b5677c83d70484,13,45),(0x3105d3a36146a7a767d28,13,51),(0x1a8ab63b8a3517176d662,13,53),(0x4e810839cfb09bd09ad0,13,60),(0xca962b6d647b562abb58,14,53),(0x1cf8601f0f5b8edc8d44,15,35),(0x3d94be811f0cb9b865964,15,46),(0x338da09f43527cb459ac,15,53),(0x9a0cf4fb7b6a45c4cbd4,16,43),(0x4dd6da8e23859910b68c,16,45),(0x828c17448644a4c2a0ea,16,47),(0x3297239b3e941927d4bc,16,53),(0x8e90bef5a0ec1632bac8,16,57),(0x9c9b87899e7fdb0e06d0,17,46),(0x966bf15fba8a6cdaac4,18,29),(0x1a0585b2925b5739bad8,18,43),(0xe54b7e402ff434f8a14,20,35),(0xe8869730b9936c08b358,24,35),(0x1730915a446a956378700,24,46),(0xf0d0cdd2c04cb413d21e,24,52),(0x1de94a820d2f3d1fa17ae,24,55),(0x7ee12f31e68e8c68e9dc,25,25),(0x34221a72a567276579ff0,25,46),(0x33a0b5c2e15cff7f696e,25,47),(0x16038444a10b915ff9284,25,60),(0x95d3f4d27230710810c,26,52),(0xfc6cb61e21877fac3b52,26,55),(0xe1ca933656962e3ef1c,26,60),(0xd2145ec7f5fd5d07974e,27,48),(0x94ed3f6c27c5f1014f70,27,55),(0x21e782084f8c452c27fac,28,55),(0x2731648862c14305203a,29,40),(0x22fce2371032b3274358e,29,48),(0x7bcef2ca28376673e3ee,29,55),(0x8f4939f6b2188fdee0c,30,30),(0x11724f64820854474d758,30,31),(0xedf276ffdecb8020feb8,31,36),(0x715c5e10d83b06e46564,31,45),(0xdede0b449fbba453c156,31,52),(0x1ff6921ae90dfcae090b4,31,53),(0x28567a102e0f122d2ef10,32,36),(0x5410514b7b50acb531e,32,43),(0x9eb43ad6b8b84170c026,32,48),(0x157007cc8effac1704b18,33,35),(0x3dfbe8723b9732463644,33,36),(0x14803a0c550e0e4a4e796,33,45),(0x5737d520f36a6ee40b0be,33,46),(0x1317e25448ccde11fc8e4,33,48),(0x532f16815e25772783a4,33,51),(0x9a29908b750631695dac,33,58),(0xadf84e50cf46a8e0c370,35,38),(0x603298685585ea07d47,38,46),(0x362fcc01897886e5fb82,39,43),(0x58a772b25df247565d17,39,45),(0x2e4af0bb5337b0d814e2,39,47),(0x3cf39c25606145063a8,39,49),(0x2a442134ce603a912bac,39,54),(0x75c1dea340cc2fa9125,39,57),(0x16fda28fbaf54f74f83,40,43),(0x1519da35c1b68bd8284b,40,47),(0x1807ccfe863774f187a1,40,56),(0xadde2877deb8fd8a425,40,57),(0x7cad0d3d55a3621cf26,40,59),(0x18b02a84055ef5a7349,42,43),(0x42fd051b789ab98ad262,42,57),(0x39afe264f605da6e315f,42,59),(0x410dce3e6de45a10531c,43,49),(0x201d080940e7641d50468,43,53),(0xc09b49d9d0c10a6b0faa,47,58),(0x8ca675134a402581f11c,48,54),(0xba14dacf0749480dbd05a,48,59),(0xbbd3f0b098469143f2dc,49,50),(0x24aec9e7ef5a7d91f1747,50,50),(0x714c8945c6fec2d5bf73,51,51),(0x147334b457a218e9475ba,53,54),(0x28a8f34a0aa7ffc73a457,56,58),(0x31709d3ae111abf2e8e4e,59,60)]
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
theorem conclusion : AffineWireTree.Solves t1890 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1890

namespace W113Vega13.C00.N1891
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1891
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1891.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x14c73079bb0063f9fc,0x1001210111001,[.raw 2 0x1f7757d 10 0x12e0207020006013c02]⟩,⟨2,0x2982793dc5959471a0,0x1001010111201,[.raw 2 0x1f7757d 8 0x138020004013c02]⟩,⟨2,0x50efc046177d801a98,0x1001010111200,[.raw 2 0x1f7757f 8 0x13802013c020004]⟩,⟨2,0x47a36a3a8a0e74aff4,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013a02]⟩,⟨2,0x70a07197e290f4be28,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013a02]⟩,⟨2,0x13e8d4301b45d8bde4,0x110201000110,[.raw 2 0x35fdfd7 10 0x13c02012e0207020006]⟩,⟨2,0x36e1c90f36c5bf96bc,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12e0205370532041f021d0219020e0a0d]⟩,⟨2,0x821722d889850890a0,0x110110201100,[.raw 2 0x35d7f5f 21 0x132020a3505330531052e052d052b021d08190f11]⟩,⟨2,0x59d0b0f25bccc77f18,0x110101001210,[.raw 2 0x35ddf77 10 0x13c020304013b020004]⟩,⟨2,0x2826e0a14a7c1ffa80,0x1001012110010,[.raw 2 0x1f775f7 8 0x12d020704013502]⟩,⟨2,0x9ecfc193f375dd4b4,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x12e02053705321423041f021d0219020e0a0f]⟩,⟨2,0x1bc8f24880d0a92e30,0x110102001101,[.raw 2 0x35dff5d 8 0x13502012d020704]⟩,⟨2,0x16f517744beb36873c,0x1001001210011,[.raw 2 0x1f7ddf5 21 0xa3505330531052e052d052b021d08190f11013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1891.length) := [(0x8bbdd118df422137d4,13,47),(0x952309d60edab2dd48,13,51),(0x6f5390c41f8e5d4e70,13,57),(0xfa55826e92767921c,14,43),(0x8ac9473d7ed22c61ac,14,51),(0xd091820de4193788,14,57),(0x4fa9e6d2638bf38d8c,14,59),(0x1f4d5d1d603dbaca208,15,35),(0x6d6469d9350aed17d8,15,43),(0x114a47a52d0a6e029e8,15,46),(0x7bbbf3c5be5bad32c4,16,47),(0x28ceafd2c8f506d12c,17,43),(0x691cf919145aeb38d4,17,46),(0x4133bca7be6a17ee70,17,51),(0xcaa8aeee0fed47a28,18,43),(0x840f06528283a675b0,19,53),(0x493ce97338019d64f0,20,35),(0x9244f497a19255b0a8,22,34),(0x164562b48a546f7fa,22,40),(0x2ebcd7d3f1840eca9c,22,43),(0xf3a60e8b136932f8c4,22,59),(0x5f29f2e41b7005a12c,23,46),(0x164647909bafd304d0,23,52),(0x1691906c6bf8bd92c68,24,34),(0x4370a8067e9d853030,24,35),(0xb259e28c4c5c889dc4,24,52),(0xbc5bebc4f669fd4db8,25,25),(0x30da92cade6dd89f78,25,45),(0x13a663d5712ab1bd82c,25,46),(0x4cea94ef11332f1a0c,25,57),(0x110e321f9dbe9980438,26,34),(0x345d8e460faf21d750,26,35),(0xd89267409d817e6260,26,46),(0x45d8c66204aaa261d8,26,48),(0x1085d9974416d16ddc,26,52),(0x3924ad19bbcf0c0d50,27,34),(0x32dc32bb351957d384,28,43),(0x24fe0d4b43eae48c80,28,51),(0x12b3f6a60c28731b70,29,40),(0x18e3915c225bae78e4,29,58),(0x29c115d072510fbf60,30,31),(0x1af73067cc9b26c3ae0,30,60),(0xe38d94f2a246e60c8,31,31),(0xaf4b2b3185c5461e8,31,32),(0xda2404fbfa7a9aead8,31,35),(0x7a711fcc370329eac,31,40),(0xd5080e381f32203ea4,31,45),(0x1e521177238da97ce40,31,52),(0xab8c22042f9d169e34,31,53),(0x69878a69f158762c60,32,36),(0x1232b9b27015b2d50,33,35),(0x152b5e7a0e35ad646,33,40),(0x1a5c4838831150d47fc,33,46),(0x48b58888152b9d6d14,33,51),(0x1adcd962670ddcfbc,35,38),(0x6da4b5a7a769dedc,35,39),(0xffdf152a5b38413cc,35,41),(0x13a21a6c21dbd38a68,38,46),(0xed9ad28abcc65e484,38,57),(0x1da3e529e30afa308,39,47),(0x335061e0e69b70d1c,39,60),(0xc5ebd1f9186ead760,40,43),(0x27c60bbffa6332b353,40,47),(0x6318c51883750751,40,53),(0x27f15addd2ff999ead,40,56),(0xab8b23a6dcd69b154,40,59),(0xe45d834a50bcd0639,40,60),(0x1ee58d5269ffa3ecfe,41,53),(0x5e13a377b2f0d75ac,42,43),(0x173452253234ea2486,42,46),(0x10d6f7524d177f41cc,43,49),(0xa01efba2efc3d00474,45,45),(0x1bdd8f3e3461fbb1d48,46,55),(0x57a2c2b81da7abd684,48,55),(0x38721ca10a0fdc7540a,48,59),(0xa51b5ce4dafdab7612,50,59),(0xb41de3f44772e735c4,51,51),(0xfa6ee19c6ecb5bae9c,57,59),(0xdb67b856535b0e233c,59,59)]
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
theorem conclusion : AffineWireTree.Solves t1891 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1891

namespace W113Vega13.C00.N1892
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1892
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1892.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1f4f827b97664947c4,0x1000210111100,[.raw 2 0x1ff755f 8 0x138022404013002]⟩,⟨2,0x856a4dad1bd1d694ce,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013a02]⟩,⟨2,0xfd55493b65c67624b8,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013a02]⟩,⟨2,0x1515d5b98fc09a3be,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b027d3b323601af34323101af307d2f032902280527018c19501504a617]⟩,⟨2,0xe04c24a5d1a6025ef4,0x1002010111100,[.raw 2 0x1ff755f 6 0x13802013002]⟩,⟨2,0x77d308d906db30a44c,0x110110201100,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩,⟨2,0x7b76fec588d6beb632,0x110211000111,[.raw 2 0x35f5fd5 17 0x5370532041f021d0219020e0a0d012e02]⟩,⟨2,0x5a5c7389eca861da94,0x110102001101,[.raw 2 0x35dff5d 8 0x13502012d020704]⟩,⟨2,0x6f541a183460a9a4f0,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12d020004013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1892.length) := [(0x415bd98d0205f70a2a,7,47),(0x7915801a9a421ab4e4,13,46),(0x2b302f8a06ddf578c,14,45),(0x6012bade89ca74e0ae,17,59),(0xa468823072fa6cb6dc,18,35),(0x2217e394696704e8cc,18,45),(0x5bf5fc3b17cfd3648e,18,53),(0x84348fd892c938d0ec,19,35),(0x173b90569fde991aa8,19,46),(0x114c1d7437ad26786,21,57),(0x188cd612a1102a3dd6,22,54),(0x56b4893576d6d7df2c,23,59),(0x268456dec7fc54a9080,24,35),(0x43bb9a127c6e582820,24,52),(0x266f76a0bbfe4b0fcc8,24,55),(0x3c8e3d2e705f8cd1226,24,57),(0x19f8b37a28d3d63e5a4,24,59),(0x102b877ff8e2ea64130,25,25),(0x39690548a34df6b718,25,29),(0x6c060c89d709968a20,25,31),(0x711d7cb64ae8e05da4,25,45),(0x173ba20f1509e0ab3b2,25,49),(0xb7a48d72cd37ec25a0,25,53),(0x4495a1d90418a7cda50,25,59),(0x26b4c7df723c223232c,26,35),(0x1f46ea7134da74946,26,39),(0x48edcedd54ddde08ea,26,45),(0x4d700af14041df650c,27,59),(0x2181cd7cdde392f4ad8,28,55),(0xdb59360a631d757a8,29,40),(0x439cec7f66190b81c0,29,46),(0x18c71dbdae2a77740da,29,50),(0x14f278bf1744cee7900,29,58),(0x1d7a8c53527f294235c,29,59),(0x4ea9885e66a8f0038c,30,55),(0x26671bbe40130af6b7a,31,50),(0x23d4c742693b50ccc44,31,52),(0x7899cdc0bc34f37636,31,57),(0x153b6205b445783500,32,50),(0x5950e8b629c9e11f4,32,55),(0x2d7266b79fa246226,32,57),(0x100b03261193c191028,32,59),(0xab8d67bc6b65c642f0,33,35),(0x368933235b46aa93c62,33,46),(0xfd394c38c1fbc4f7d8,33,57),(0x26b52659446d0a92e02,33,59),(0x20be78e913629cdd754,35,51),(0x35f73122eee8cd3f72,37,49),(0x959226d04012f8f7c,38,57),(0x418df54a6e5049e63d,38,59),(0x23505c41830a0fd7e3,39,43),(0x221c0ed75532652e20,39,49),(0x14d128bc4719340d4c,39,53),(0x2a0dae4a2af20a7086,39,56),(0x32bfd5c363b6a16a53,40,43),(0x338d04dd68bb83ab87,40,47),(0x6fb4fc19187da6c60,40,53),(0x65c590c99e5254df7f,40,56),(0xd1f863b75279b56ce,41,46),(0x1ac04e1f9f650931ab,41,59),(0x10b17f054d5480e66eb,43,43),(0x192c3afcec156578a8,43,46),(0x1ec52be7d2d02f1c89e,43,49),(0x175200d84764066954d,43,50),(0x14db8adfcb52b38e7f2,43,53),(0x262f40419e3ab4fe010,43,59),(0x6ed13e19d819ea398e,44,57),(0x366787f32cb55539a8a,45,51),(0x2c4ae521f0eae79240a,46,55),(0xf1b3dd2150095be07a,47,47),(0x128ec8e0f0cea9d7a2e,47,50),(0x3397d1886cb52b7011c,49,50),(0x1b85f24eb0a380e93f7,49,58),(0x67b704916cfcda9cec,50,52),(0x13df8c6c355d0a6571f,50,55),(0x4d4581f54e89dbfaf01,51,51),(0x2b67df1ce8bb1b2885e,51,53),(0x28b86802c4ac024ff79,53,57),(0x14704b5a5d462acf849,53,58),(0x1ef51db36a76fca8d2d,55,55),(0x14e858ab9ee0954e5f,56,57),(0x4fdfecc2df13fba5b9,56,58)]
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
theorem conclusion : AffineWireTree.Solves t1892 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1892

namespace W113Vega13.C00.N1893
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1893
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1893.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x29469420aff8,0x1001210111000,[.raw 2 0x1f7757f 27 0x12e0207040a38053705350531052b0221021f021b0219020e1415]⟩,⟨2,0x1ef1bfa4eb4,0x1001200111000,[.raw 2 0x1f7f57f 30 0x12e0223383c373c363c343c2b012a01290a213a1f301b1819180d028919]⟩,⟨2,0x291d773a8c18,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b02058a3802c52f0329102810271e2102a21901a01602a2150baa13]⟩,⟨2,0x87f1c59000c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x3f468534ae,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x67ad1a8dc96,0x110102001101,[.raw 2 0x35dff5d 8 0x13502012d020704]⟩,⟨2,0x60e1d9983c2,0x110201000111,[.raw 2 0x35fdfd5 27 0xa38053705350531052b0221021f021b0219020e1415012e020704]⟩,⟨2,0x15c025c39faa,0x110211000111,[.raw 2 0x35f5fd5 30 0x23383c373c363c343c2b012a01290a213a1f301b1819180d028919012e02]⟩,⟨2,0xda7b53a515e,0x110201001011,[.raw 2 0x35fdf75 27 0x1380203041e370a2f0a2b05250a220c1b06191018020e040d3715]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1893.length) := [(0x260cf10421d40,2,56),(0x24fc6988da3f0,3,7),(0x126d99f8abe0c,3,13),(0xa0d79df9d04c,3,43),(0x363df7cfbf348,3,44),(0xc74307b65096,3,51),(0xb80163225f8e,3,54),(0x93a598c6aeea,3,55),(0x32d2dceb659a,4,46),(0x36b918aa6af6,4,49),(0x9e8af0de8cde,4,56),(0x757ad3249d4,13,29),(0x32ebf88400b4,13,43),(0x2c9954069b08,13,45),(0x1034baa772dc,13,47),(0x2ca8bdf9e56,13,49),(0x43201beb87e,13,51),(0x6321c9debf8,14,24),(0x16e88310baf8,14,26),(0x6eebfe8c6a82,14,43),(0x1fe36d75786a,14,45),(0x20c4bcc884ac,14,47),(0x124faa8cb07a,14,54),(0x1c525e7e0028,14,55),(0x169fc532f5c,15,47),(0x67255c6bb0a,17,45),(0xc9a3915d4b8,17,47),(0x2ab9d1e32f82,18,47),(0x1ec43acc11be,21,47),(0x38fe62c9c0e,23,47),(0x121cf1d0b114,24,24),(0x3d54762f3674,24,35),(0xed3d1cfad2,24,38),(0x143b772f9a4,24,39),(0x2077fa10b9b2,24,45),(0x1ae8622ad0cc,24,52),(0x2b1b60d1e6fa,24,54),(0x118bd9b4eac0,25,25),(0xaf8030f6a760,25,35),(0x119a264c9f4,25,39),(0x20ae17c7791a,25,46),(0xc1e9ccfc7c4,25,47),(0x7b6d777b074a,25,56),(0x11b14105d95e,26,45),(0x47588149ef82,26,47),(0x25a0936c76,26,51),(0x1445bbfc2e6,26,55),(0xd264c1b7e0,29,35),(0x1e269e134858,29,43),(0x1a5d2c2d8cca,29,45),(0x1e7c37922cd4,31,31),(0x13c54279ab5c4,31,35),(0x169fc532f5c,31,52),(0xbd799fa4c1e,31,54),(0x7cf1b0b89006,32,46),(0x854f17eed5e,32,49),(0x38809f8845ac,32,56),(0xaec2c8eef34c,33,35),(0xebd8aa76e98,33,47),(0x1ae8622ad0cc,33,51),(0xbf5c114b3192,33,56),(0x128b14ca30dc8,35,49),(0x1b1536511bbe,35,52),(0x999c8b5cc774,35,53),(0x26b4c42e438a,35,55),(0x5da005fb37c,38,47),(0x419e8551dae,41,47),(0x1872f3e1960fe,43,43),(0xaf6ae248b5ff,43,45),(0x4ee982002b42,43,51),(0x5c1ec0eeb020,43,53),(0x1bbf3aad3cab,45,45),(0x22829efbed00,45,46),(0x7acda2ceca99,45,53),(0x4571e541d65f,45,55),(0x5c5c8625c8c8,49,54),(0x11c46850fd1e,53,54),(0x388f6cff666,53,55),(0x2ee77086deb4,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x14764a4cc244,![0,2,0,0,-1,2,0,0,0,-2,2,-4,-2])]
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
theorem conclusion : AffineWireTree.Solves t1893 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1893

namespace W113Vega13.C00.N1897
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1897
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1897.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,69226,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b02193601af3401af304b2f4b2d02290327141f4619141502ac15]⟩,⟨2,0x3c46c,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,92800,0x1001200111000,[.raw 2 0x1f7f57f 23 0x12e0205360534052b0a24021f021d021b0219020e0f13]⟩,⟨2,21229,0x1002010111100,[.raw 2 0x1ff755f 6 0x13902013002]⟩,⟨2,98647,0x110110201100,[.raw 2 0x35d7f5f 23 0x13202053805350530052d0a2c0a23021d061902161413]⟩,⟨2,76674,0x210110101100,[.raw 2 0x3dd775f 6 0x13202013802]⟩,⟨2,0x3b7f8,0x1001000111201,[.raw 2 0x1f7f57d 8 0x13a020004013602]⟩,⟨2,2747,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12e020004013602]⟩,⟨2,63953,0x2010110101100,[.raw 2 0x3dd775f 10 0x1360134012e06013802]⟩,⟨2,8766,0x110102001101,[.raw 2 0x35dff5d 8 0x13502012d020704]⟩,⟨2,75362,0x1001012110010,[.raw 2 0x1f775f7 8 0x12d020704013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1897.length) := [(2820,0,0),(4943,0,1),(5701,0,2),(5802,0,3),(5747,0,4),(6797,0,5),(7658,0,6),(6490,0,7),(6634,0,8),(6681,0,9),(7499,0,10),(5290,0,11),(5206,0,12),(2916,1,1),(6916,1,2),(6347,1,3),(5390,1,4),(6450,1,5),(6363,1,6),(6737,1,7),(6543,1,8),(6454,1,9),(6722,1,10),(5679,1,11),(5975,1,12),(0x7b2cf,1,53),(3304,2,2),(6223,2,3),(6312,2,4),(5958,2,5),(5906,2,6),(6044,2,7),(6002,2,8),(5862,2,9),(5727,2,10),(6606,2,11),(6948,2,12),(3033,3,3),(6299,3,4),(6499,3,5),(6443,3,6),(6279,3,7),(6283,3,8),(6387,3,9),(6082,3,10),(6377,3,11),(5555,3,12),(2911,4,4),(6782,4,5),(6499,4,6),(6733,4,7),(6611,4,8),(6788,4,9),(6848,4,10),(5829,4,11),(4869,4,12),(0x7cec93,4,46),(99910,4,55),(2883,5,5),(5851,5,6),(5956,5,7),(5829,5,8),(5696,5,9),(6131,5,10),(6780,5,11),(7067,5,12),(2936,6,6),(6012,6,7),(6045,6,8),(5985,6,9),(5984,6,10),(6159,6,11),(7040,6,12),(2951,7,7),(5930,7,8),(5853,7,9),(5840,7,10),(6833,7,11),(6658,7,12),(0x3c7696,7,35),(2952,8,8),(5811,8,9),(6070,8,10),(6539,8,11),(7067,8,12),(2820,9,9),(6184,9,10),(6757,9,11),(7379,9,12),(0x12fd5b,9,46),(2725,10,10),(6645,10,11),(6322,10,12),(3063,11,11),(4801,11,12),(0x1b5d8e,11,58),(2395,12,12),(0x611ef,13,52),(0x98b2c,13,55),(78544,19,46),(34199,20,46),(0x2a91f,21,46),(0xdb981,24,35),(0x987cc,24,46),(0xb0c84,24,52),(0x1e6d7,25,25),(77255,25,29),(0x46a9f,25,34),(0x27597,25,35),(81404,25,48),(0x1ab93,25,52),(0x1f8a8,25,55),(0x55828,25,56),(59077,26,46),(23804,27,46),(109,29,40),(86334,29,46),(0x236a0,29,52),(96456,29,53),(0x67b98,29,55),(0x82293,31,35),(0xc6a7b,31,52),(34702,32,46),(67057,32,55),(930,33,40),(33846,33,46),(15589,33,55),(0x20d10,33,56),(20261,34,45),(0x165c43,35,44),(0x59ef7,35,47),(0x1fbfa,35,51),(0x19bcf0,35,54),(0xbcf3e,35,57),(0xc6648,36,36),(0xd2a57,36,43),(0x1f29e4,36,45),(0x178b3e,36,47),(0x2daf8a,36,51),(0x2db8f4,36,53),(5382,36,55),(44485,39,43),(17368,39,49),(33745,40,43),(10302,40,49),(2523,40,55),(4764,40,58),(0x34d64,43,43),(22662,43,45),(30662,43,51),(0x33f2b,43,53),(0xeaa33,43,55),(0x70b73,44,56),(0xa8613,45,46),(0x126e96,45,52),(30562,45,56),(4940,46,49),(0xd9bd4,47,52),(40111,47,55),(0x19840d,48,58),(0x953c8,49,50),(71964,51,53),(0x8940f,52,55),(0x34e1a6,52,58),(0x38f97c,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(570,![8,1,20,-14,-32,21,3,11,23,34,-15,-37,-40]),(4789,![40,-15,-9,-19,12,-3,-16,-16,-4,10,3,4,-5]),(435,![40,24,-5,3,18,-14,-22,-14,-10,-11,-27,16,27]),(400,![14,-33,-40,19,40,3,5,4,-12,-14,25,36,-25]),(632,![40,-12,-18,-12,-7,3,24,-5,7,8,5,-32,3]),(95,![17,-33,20,40,-19,-14,-39,24,-2,-7,32,-17,28])]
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
theorem conclusion : AffineWireTree.Solves t1897 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1897

namespace W113Vega13.C00.N1898
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1898
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1898.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x19ff7438,0x1000200111100,[.raw 2 0x1fff55f 23 0x12c02193a0f37142e05250a22021d0e1b0219020d3713]⟩,⟨2,0x798e177,0x1001200111000,[.raw 2 0x1f7f57f 23 0x12e020a3a05360534052c052b0221041b0219020e1413]⟩,⟨2,0x5a32e44,0x100100211100,[.raw 2 0x37dfd5f 26 0x12b027d3a32343230192f7d2d0428012714192816321502ac15]⟩,⟨2,0x7d82367,0x1002010111100,[.raw 2 0x1ff755f 6 0x13902013002]⟩,⟨2,0x20307ad,0x110211000111,[.raw 2 0x35f5fd5 23 0xa3a05360534052c052b0221041b0219020e1413012e02]⟩,⟨2,0x2f5b2b,0x2101001010011,[.raw 2 0x377ddf5 10 0x1380201360134012e06]⟩,⟨2,0x4e4b2fa,0x1001001210011,[.raw 2 0x1f7ddf5 23 0x53805350530052d0a2c0a23021d061902161413013202]⟩,⟨2,0x14a6897,0x1001012110010,[.raw 2 0x1f775f7 8 0x12d020704013502]⟩,⟨2,0x425a43e,0x110102001101,[.raw 2 0x35dff5d 8 0x13502012d020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1898.length) := [(0x22076,0,0),(0x44355,0,1),(0x44207,0,2),(0x44412,0,3),(0x4430a,0,4),(0x44226,0,5),(0x4440a,0,6),(0x4439d,0,7),(0x4426b,0,8),(0x44101,0,9),(0x44128,0,10),(0x44225,0,11),(0x44210,0,12),(0x22029,1,1),(0x4431c,1,2),(0x44063,1,3),(0x440eb,1,4),(0x4438b,1,5),(0x43fed,1,6),(0x4418c,1,7),(0x44206,1,8),(0x442aa,1,9),(0x44451,1,10),(0x44290,1,11),(0x4420f,1,12),(0xd02d0a5,1,53),(0x220a3,2,2),(0x44173,2,3),(0x44261,2,4),(0x440f9,2,5),(0x4429f,2,6),(0x441c4,2,7),(0x44262,2,8),(0x443be,2,9),(0x442ad,2,10),(0x44266,2,11),(0x44271,2,12),(0x21e14,3,3),(0x43f60,3,4),(0x44200,3,5),(0x43eb0,3,6),(0x43f33,3,7),(0x4427f,3,8),(0x447ed,3,9),(0x4468e,3,10),(0x44229,3,11),(0x44216,3,12),(0x186c9015,3,51),(0x709635c1,3,52),(0x29d873e0,3,56),(0x22025,4,4),(0x4433d,4,5),(0x44054,4,6),(0x44143,4,7),(0x442b6,4,8),(0x444f9,4,9),(0x443fe,4,10),(0x4419f,4,11),(0x441b8,4,12),(0x18cd75977,4,46),(0x4ac17b22,4,55),(0x2202c,5,5),(0x4431e,5,6),(0x441a2,5,7),(0x44204,5,8),(0x4436b,5,9),(0x4420f,5,10),(0x4428e,5,11),(0x442dd,5,12),(0x21f5f,6,6),(0x44039,6,7),(0x441db,6,8),(0x44483,6,9),(0x44570,6,10),(0x442c5,6,11),(0x44270,6,12),(0x22043,7,7),(0x441e3,7,8),(0x444de,7,9),(0x4447f,7,10),(0x4428c,7,11),(0x4429f,7,12),(0x220ed,8,8),(0x441c6,8,9),(0x4427e,8,10),(0x442cb,8,11),(0x442b6,8,12),(0x21df2,9,9),(0x43ed7,9,10),(0x44296,9,11),(0x44259,9,12),(0x21f4f,10,10),(0x441f5,10,11),(0x44222,10,12),(0x220ed,11,11),(0x441c1,11,12),(0x220dd,12,12),(0x4d2ccbb7,13,35),(0xe8bd1ed,14,55),(0xd8c44ec,15,55),(0x78a8fde,21,55),(0x90b1f943,24,35),(0x6ff6c0b,25,35),(0x1a0c7d71,25,45),(0xfb5fedf,25,46),(0x143b279c,25,49),(0x29c741a,25,51),(0x26dbc5f7,25,58),(0x3b03ccc,26,51),(0xd7b33c5,26,53),(0x20dccca3,26,58),(0x1734c994,27,55),(0x5924597b,29,35),(0x28d92943,29,46),(0x236f0489,29,58),(0x280aa9ea,31,35),(0x10633fef,31,58),(0x2c94192,32,46),(0x20d229a,32,55),(0x359f0adb,33,35),(0x16f91006,33,46),(0xe342020,33,53),(0x766d1af,33,56),(0x3204fd43,33,58),(0x6811178f,35,45),(0xcc8c336a,35,55),(0x53db24f,39,43),(0x4931dc3,39,44),(0x4c1366,39,47),(0x204e8db,39,49),(0x35826df9,43,45),(0x1cf31aa0,43,46),(0x75c0d7d,43,47),(0x7f254a8,43,51),(0x303779a,43,52),(0x1f496d7,43,55),(0x4c4b4033,43,56),(0x47637841,43,58),(0x45c5d447,44,45),(0x167f5264,44,46),(0x1793295d,44,47),(0x4a6a6f70,44,51),(0x2d0d0d0d,44,52),(0x2f813e33,44,53),(0x2cd5aa7b,44,56),(0x1b46e7b,45,46),(0x24f8928f,45,47),(0xce3787bc,45,52),(0x178ae527,45,53),(0x73616b5c,45,56),(0x187febbd,45,58),(0x37224e11,46,47),(0x2d85e92b,46,52),(0x1943c4ad,46,56),(0xa130fa3a,46,57),(0x2563c747,47,53),(0x90fcdeeb,47,58),(0x1263d15b,49,49),(0xbbedaa,49,52),(0x2771549,49,55),(0x3ff59f72,51,52),(0x4b51f2e4,51,57),(0x1e7be044,52,53),(0x1324355b,52,54),(0x21b59354,52,56),(0x3e684451,52,57),(0x65082e,55,58),(0x5948abe,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x61c3928,![1,0,-1,1,4,-3,-2,-3,-3,-2,1,3,3]),(0x29e11,![12,-4,-10,8,40,-30,-19,-25,-31,-18,15,33,32]),(0x5df63,![13,-14,-4,-40,-19,0,-26,-20,0,36,29,0,0]),(0x56c36,![39,14,17,8,-17,-5,-10,-15,-5,10,-40,-2,11]),(0x39eb17,![13,-38,30,8,-8,40,-32,5,-6,-39,9,3,-5])]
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
theorem conclusion : AffineWireTree.Solves t1898 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1898

namespace W113Vega13.C00.N1899
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1899
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1899.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3ee0fc0c61ad058c4,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e0207040139020204]⟩,⟨2,0x29813259ff01ad40,0x110201000111,[.raw 2 0x35fdfd5 10 0x139020204012e020704]⟩,⟨2,0x1aa8ac01d9949c388,0x110211000111,[.raw 2 0x35f5fd5 27 0x5390a360a340a2b14240221021f081b0419020e020d2317012e02]⟩,⟨2,0x39760e7398e81e560,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b02058a3902c52f0329102810271e2102a21901a01602a2150baa13]⟩,⟨2,0x62d5f3c5a1f76b18,0x1001200111000,[.raw 2 0x1f7f57f 27 0x12e0205390a360a340a2b14240221021f081b0419020e020d2317]⟩,⟨2,0xbc8a5d2e34af45f4,0x2110011000111,[.raw 2 0x35f5fd5 10 0x1380136013406012e02]⟩,⟨2,0xca94d5a52c0ec9d8,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x23f68de2693577708,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x162a52628e6f64ac4,0x110102001101,[.raw 2 0x35dff5d 8 0x13502012d020704]⟩,⟨2,0x7cafed3127892fa8,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13802013202]⟩,⟨2,0x1da8173307743f20,0x110110201100,[.raw 2 0x35d7f5f 23 0x132020539053805350531052d052c021c021a06191413]⟩,⟨2,0x421a8ee9331b62e0,0x210110101100,[.raw 2 0x3dd775f 6 0x13202013802]⟩,⟨2,0xbfbdae2938cb007c,0x1011011200011,[.raw 2 0x1d75ff5 29 0x58a3902c52f0329102810271e2102a21901a01602a2150baa13012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1899.length) := [(0x2071394b5f3506a8ec,2,57),(0x2b680905f63b7d040,3,32),(0xa6fa123d83da57e0,3,38),(0x43f78ad772e561670,3,51),(0x155b815c19356a8b4,13,46),(0x7abb3d1d84816b22e,13,47),(0x1f91d9489f5aab17c,13,49),(0xb2cb0de15f01fe074,13,55),(0x2f64c92fe7ba5fd50,14,43),(0x21e1dd3776e09d3c2,14,47),(0x126efcd95910d553c,14,49),(0x70098967ff8d3c58,14,55),(0x81665721f6e3bdfc,15,55),(0x42bbccf378f872148,18,47),(0x1731cd9573d74f10e,19,47),(0x5d6a91b9e087cece,20,47),(0x13686f3e59567f980,20,54),(0x28fd79be397163494,21,45),(0x459fd716817da3cd8,21,47),(0xae791298a94eb1588,22,35),(0xf64b85c027f9b618,22,47),(0x43a7900b0aa7b290c,22,54),(0x2e6389460ad919588,23,45),(0x28036d2dd8fa20d70,23,47),(0x83f6842a7427bf30,24,24),(0x42d97526e2668a80,24,38),(0x52aa45f05bc359b58,24,45),(0x70bf63b67d6981d40,24,47),(0xa8cf78b6688d2c90,24,51),(0xc5e339a00a58522c,24,54),(0x518672e27be841118,24,56),(0xf3e5451b1418fb98,25,25),(0x12469c40ef777360,25,39),(0x331a49416e1bc5e70,25,45),(0x2f8303f864c94ecf0,25,46),(0x11666e161aaebad14,25,49),(0x8a0c853b386688478,25,52),(0x49db5756fbdfbcc88,25,55),(0x111fa85651f9cc8a9c,25,57),(0x202f0bf16d3f257f8,26,52),(0x2dd9eb8be2cfb567c,26,54),(0x76027c54521569bd0,29,35),(0x22d2a8d8a1ac320e,29,47),(0x27a490c98931d0be8,31,35),(0x3e1b85c3540fcc604,31,43),(0x55fa03828845326b0,31,52),(0x82595d7794fef3310,31,55),(0x19ec2f9a003779b10,32,43),(0x1fceefd587b880310,32,44),(0x123c63adc5db0976c,32,45),(0x1fc47274329076f4c,32,49),(0x888291128c815c94c,32,57),(0xb76ff2ac9dcf7f830,33,35),(0x720b468d1e6b12a90,33,45),(0x58a0c9393d70c45d2,33,47),(0x329c293d5b0cb844c,33,51),(0x245895ef589b6db8c,33,53),(0x18eed628a3e0cdf944,33,57),(0xda44eafeedf72ef6,38,43),(0x40b32b90fb71defe,38,44),(0x1cb42f4b1b6d0e28,38,45),(0x2049ab3039bc28c4,39,54),(0x2b6e40030f3bff1f,40,47),(0x10d3b02932211257b2,43,43),(0x761bee0a78c3ae17a,43,51),(0x62d5e842cfc8471fc,43,55),(0x13339c4b6ee1023d4c,43,56),(0xa8bbeb906406a61bc,44,44),(0xc5a9105a2588b9041,44,47),(0x11bcd9ad99e799fa76,44,51),(0x3d453cc371d7dc4c6,44,53),(0x148ecb7579870ed438,44,55),(0x3e6a788a9cd8a8b4e,51,51),(0x722d630eaf5feb4e,51,56),(0xa5cf49ffb8546b852,52,55),(0x1100a597e19080af0,53,53),(0x688a0d3c467c8f38c,54,55),(0x12149125e168bd6dbc,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1899 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1899

namespace W113Vega13.C00.N1902
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1902
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1902.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xb13d95cf4f4c8a854e,0x100100211100,[.raw 2 0x37dfd5f 33 0x12b02323819370196347d30642d0229012802270a1f321914150a14140d02931b]⟩,⟨2,0x134055c4cd0d0b4ab50,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0x6cbc833991c0e0ae16,0x1000100211100,[.raw 2 0x1fdfd5f 19 0x12c0205370f320f301e23021b0619020d190f]⟩,⟨2,0x14d64220e747650cae4,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12e02053905360a240a22041f021b0219020e1411]⟩,⟨2,0x12c1ebc92b31cd03e50,0x20110101100,[.raw 2 0x3fd775f 23 0x1380205350533052e052d052c0a23041d020e040d0f13]⟩,⟨2,0xf07a61ca585bd05a86,0x10110201100,[.raw 2 0x3dd7f5f 23 0x138020533052d052b0a23021d021902130212020e0f13]⟩,⟨2,0x1bafdc50d9c7022b7e,0x1001100211000,[.raw 2 0x1f5fd7f 23 0x12e02053905360a2428230a22041f021b0219020e1413]⟩,⟨2,0x36a30578491fc13bf0,0x110211000111,[.raw 2 0x35f5fd5 21 0x53905360a240a22041f021b0219020e1411012e02]⟩,⟨2,0xc6bf2398f9f7607aba,0x110102001101,[.raw 2 0x35dff5d 8 0x13502012d020704]⟩,⟨2,0x32b1c3b5f1fe77ba8a,0x110101020100,[.raw 2 0x35ddfdf 21 0x13a02053805370a330a2e052b021d021a06190f11]⟩,⟨2,0x18b17dccc5f11bc202,0x1001012110010,[.raw 2 0x1f775f7 8 0x12d020704013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1902.length) := [(0x13e0f5936e30578ae1c,11,26),(0x3a920ae33552689b730,13,55),(0x156f347dcd5544f90fe,13,58),(0x2eb95b25580aed05ef2,15,55),(0x1c5d813f652c7aab9e6,16,43),(0x1a2aeb84ac16782363c,16,45),(0xeced389f9cd3604244,16,58),(0x74803c31c7a801b8fa,17,46),(0x11d3bf1edf599f5d9c6,18,43),(0xc5a0d30c45ec12d4e6,19,43),(0x1a3507099a5d68ff5ea,19,55),(0x108020ef02f1f68b58e,20,45),(0x33a5c116881fd046cc,22,53),(0x38917643660703148e,23,45),(0xc3a1dd605d22463aa2,23,46),(0xa352a55570c59f92b14,24,35),(0x2900875f2456b13de8c,24,46),(0x22f41dbd2bb6ceb9e7c,24,49),(0xd25d8507b5eed6a928,24,51),(0x30a3c8874f059a3c34,25,25),(0x42eb5cc1c29b87ce40,25,29),(0x772c55fa7fc57aa7dec,25,35),(0x4cb150f00cffe3dcbc0,25,36),(0xcf81dd84c5de678c2,25,40),(0x42af74bad72e68e4270,26,36),(0x163343d8991f509fa8,26,39),(0xd911f7bd5fcacd23bc,26,46),(0x27a944e35ef33511d3e,26,48),(0xa0f7c9840d87d9d2f0,26,55),(0xdcaccda839b8dbdcaa,27,43),(0x2c9d722320cdbd4ab8,29,29),(0xfbd50c0c7b79dfa3b6,29,48),(0x313a1c4e224101d052c,29,56),(0xd86a86c35bb750288c,30,56),(0x3cb3e956feae382fac4,31,35),(0x3b16a38501852b06b0e,31,43),(0x1ea716be739ec03efea,31,45),(0xa7dd2eb1917f23698e,31,53),(0x2da8dd695165fef77ce,31,55),(0x453b78c7bb8baf7cb70,31,56),(0x60bac469051e89a69c8,33,36),(0xb53a8771caecf02954,33,46),(0x8ab7b77e53e274744a,33,53),(0x17797ebb90995e9f3c8,33,55),(0xa39049204762af4f438,36,45),(0x723b35e644d355dddc4,36,58),(0x215dc01d0961313a9,39,43),(0x99cdc4e0c27cbce14,39,44),(0x3c6b4a01eabd7f739,39,45),(0x1e5322772eb969bb4c,39,49),(0x4cc5f63c76fd8d20d4,39,53),(0x153140b40f099c81ca,40,43),(0x96f91d4e6ff44a0a02,40,44),(0x23e57d0e34a2d2e62d,40,55),(0x3e67891c14ef305b7,40,58),(0x1adfa1dfae81b6b540,41,55),(0x34faed91e397089187,41,56),(0x4266bfc902e53f3edc,42,43),(0x1c251349faa32f6600,42,45),(0x216df196d1cfe0e1ed,42,56),(0x4814e30a8ae8a83d9e9,43,43),(0x246d1131925229b967c,44,45),(0x871b902eb3e8d0e1f9,44,46),(0x5d947193a319ea462a,44,47),(0x10b9ebaa4799e1fe6aeb,44,51),(0xa07620762334444bc0,44,53),(0x6e462c04107262901db,45,46),(0x5820b99f165e9a55123,46,46),(0xc8113a45861a0edc304,46,58),(0x19cc94a440e067ec7be,47,47),(0x36d6203c4782c46fa84,47,51),(0x104cd67f4804b473f01,48,56),(0x7e66f4c86c584bb1eb,49,49),(0x5417565fb40b15bebe0,49,53),(0x210e0edd3984d4eb395,51,51),(0x3198e7514df39fbcd8e,52,56),(0x2d08f316909f8aa6596,53,53),(0xaaaf82e91d527439cb,54,58),(0xa7b1bec624d0ff0c84,55,57),(0x5f846c5c512c610180c,56,56),(0x2518bfc01adbd54e893,58,58)]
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
theorem conclusion : AffineWireTree.Solves t1902 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1902

namespace W113Vega13.C00.N1904
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1904
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1904.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1e49a4853167d45c6ddc,0x2000110101100,[.raw 2 0x3fd775f 23 0x13b02053905350a330a2e0a2d0a23041d020e040d1413]⟩,⟨2,0xba53044613b0739e84c,0x100100211100,[.raw 2 0x37dfd5f 30 0x12b02323a4b38643464307d2d022902280127141f141928151e0d029319]⟩,⟨2,0x937437bbdf3c6c98728,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12e02053905360a240a22041f021b0219020e1411]⟩,⟨2,0x242939ae33b667cff18,0x10110201100,[.raw 2 0x3dd7f5f 23 0x138020533052d052b0a23021d021902130212020e0f13]⟩,⟨2,0x6edaf5ee91a3e7873c,0x1011011200011,[.raw 2 0x1d75ff5 30 0x323a4b38643464307d2d022902280127141f141928151e0d029319012b02]⟩,⟨2,0x8b1d3c7748f1518ceb4,0x110101010102,[.raw 2 0x35ddddf 6 0x13902013a02]⟩,⟨2,0x37113205d7a31f694b4,0x111011200011,[.raw 2 0x3575ff5 19 0x5370f320f301e23021b0619020d190f012c02]⟩,⟨2,0x4ef15bd179e9e54da88,0x1001012110010,[.raw 2 0x1f775f7 23 0x53b05370a36052f0f2d052b06190218020d1913013502]⟩,⟨2,0x59d1209d9e5d33fb514,0x110102001101,[.raw 2 0x35dff5d 23 0x13502053b05370a36052f0f2d052b06190218020d1913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1904.length) := [(0x2c54aff65b272bde880,13,13),(0x4466e9aec9e2e10a588,13,25),(0x5e2dfd4348056cb5e100,13,35),(0xe3e060dcc1a2acbe830,13,43),(0x1eabae01a7216029f48,13,45),(0x17cf66bc18d1443b1e0,13,47),(0x21eb55ea82229427f994,13,55),(0xc88b15e1202e0c09060,14,14),(0x6c8dce606f3b4012bb0,14,29),(0xf026b29871d568115f0,14,46),(0x81083d026bf75bb57d4,14,49),(0x16782b65b0a989d9a640,15,43),(0x3609217321804ac7960,15,55),(0xfdad4322fcd6a74c18,16,26),(0x12121cd378963295e408,16,43),(0x188bf8184e7b1f78530,16,45),(0xbb0ae01d4e59ef63c44,16,55),(0x1b5181ec077a2b8923e4,17,43),(0xbf53cdc62ccca32f28,18,43),(0x6590db0e4afa9697e08,19,43),(0x1ee78fb91092e9b5b180,20,45),(0xcebb082cee21fc8728c,20,53),(0x9e5a1672e4a4d8b7960,20,56),(0xb43f1b35b835a290eb4,22,45),(0x2b652ebf563ed091d14,22,56),(0x154fc16df4f21bd036f8,23,35),(0xc450544a2ad8d76b88,23,56),(0x6415b9bf44c1bd0a1c,24,40),(0x1671c015c6c44eee70f0,24,46),(0x12ddff4ed12812805a8,24,48),(0x112a23627f93b7215a80,24,49),(0xffae24be5857fa0f334,24,59),(0x286f9545b10aa382df8,25,25),(0x74aa2a0b06a06e3ea8,25,35),(0x78c947d7eff0ec6c6a4,25,52),(0x966afe0ebafccd424bc,25,55),(0x2dc8decf755c7c3a4c90,26,35),(0x622c925728d73a9a24,26,39),(0x93e553eb81575973d0,26,40),(0x1a8ac73adca40ad806f8,26,48),(0x5a6efc4d2dea107570c,26,50),(0x640b1d059caafa3d83c,26,51),(0x1eb930905528189dbec,26,55),(0x607362e3cc652a0523c,26,58),(0x1fc09809c1b62c70639c,27,43),(0x13e3a6f3021ddb3d96ae,28,53),(0xbd76406eb08518366d8,29,43),(0x70abe4c10f33f223d50,29,45),(0x1019b3df441fe7eb6cea,29,53),(0x147ac03576fde9bbb36c,29,56),(0x14c8d072b5e4de23ebc,29,57),(0x187eae1c0b4711ba58,30,55),(0xb435015b9ad6da32b8,31,45),(0x23cd454da6792183f4e0,31,56),(0x2e1f4c390ff636c326c,32,51),(0xa98c06fced97d6b5e1a,32,53),(0x9a550c913d5dce26984,32,58),(0xa4434027ff6c6a41ca0,33,45),(0xd932326c80df43af0b6,33,53),(0x1117efb6fccc23772084,33,55),(0x140be5c3425e35bdaecc,33,59),(0x118877afac0acd86c46,38,51),(0x1b2f86cde87c5c63514,39,45),(0x264327cfd0af1ec5dd3,39,53),(0x24d63d8a80c04ac3a7a,40,45),(0x9c6b0ba51bb5f0365e,40,47),(0x77ab3b7358f294c4e8,40,55),(0x48f33e3ed5065caa26c,41,45),(0x158c75088cbee2e06f8,41,53),(0x303e4d6b766d4dc2ee,41,55),(0x13ff4ae2d55ae4fd41c,41,56),(0x5eeff6be80b9a7e70,42,45),(0x4b9c5d011264e99cd,42,53),(0x563c43a4f5b522ce80e,42,56),(0x14bf181f4df0c7f462e2,47,47),(0xba454035f1ba181de0e,47,51),(0xdb627d653c8a55b9ee6,47,52),(0x123623112dd99dad232c,47,59),(0x17a7426f91cc154a327c,49,53),(0x25ab203e917a1916c61a,51,51),(0x1b36e618c51f48826234,56,56),(0x4feb39963282561c122,56,58)]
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
theorem conclusion : AffineWireTree.Solves t1904 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1904

namespace W113Vega13.C00.N1905
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1905
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1905.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x29be95d9eb15e6ab8584,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0xf86d26cab97ef0ed854c,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013b020704]⟩,⟨2,0xb0b264eb2bb842dcb148,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12e02053905360a240a22041f021b0219020e1411]⟩,⟨2,0x461817ce8fb8e474ce78,0x100100211100,[.raw 2 0x37dfd5f 30 0x12b02323a4b38643464307d2d022902280127141f141928151e0d029319]⟩,⟨2,0x4f0f2edda21530336f42,0x20110101100,[.raw 2 0x3fd775f 23 0x13802053b053505330531052d052c021d0212060d1413]⟩,⟨2,0x224895417c38f4c72f2,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13802053b0533052d052b0a23021904130212020e1413]⟩,⟨2,0x7b1542c4ccb875ef5d96,0x110110201100,[.raw 2 0x35d7f5f 21 0x132020a3b053a0a350531052d0a2c081902131911]⟩,⟨2,0x3d3a95f747508c75a492,0x110211000111,[.raw 2 0x35f5fd5 21 0x53905360a240a22041f021b0219020e1411012e02]⟩,⟨2,0x2417e177521b2c8c894,0x1001000111021,[.raw 2 0x1f7f57d 10 0x13b013a012c06013602]⟩,⟨2,0xf658f73c21cb3cbe94e,0x110101010102,[.raw 2 0x35ddddf 6 0x13902013a02]⟩,⟨2,0x54076fe60a306326c47e,0x1001012110010,[.raw 2 0x1f775f7 8 0x12d020704013502]⟩,⟨2,0x1ec926756050b27303ea,0x1101001210011,[.raw 2 0x177ddf5 23 0x53b0533052d052b0a23021904130212020e1413013802]⟩,⟨2,0x1935a20814897f7600d8,0x111011200011,[.raw 2 0x3575ff5 19 0x5370f320f301e23021b0619020d190f012c02]⟩,⟨2,0x3b4dc1787360eefaf546,0x110102001101,[.raw 2 0x35dff5d 8 0x13502012d020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1905.length) := [(0x3a214e5bcd7b4b8da32c,13,13),(0x412b548ddc0417106576,13,47),(0x17f3c0af520cc526102a,13,55),(0x3059ef7596ae1768fbfa,14,46),(0xe3fcfefd24b60ba42ec8,14,49),(0x1ef5f1565e0a183c35f84,14,58),(0x788a20aba602091f07cc,15,43),(0x73834e7bc3ae743a283c,15,55),(0xc6d31e0272807d91f7b4,16,43),(0xf951882305ee15169aa4,17,53),(0x7851f408d73b6402a6d2,18,43),(0x48c0c5477a0f2dd482e0,18,45),(0xbf4b0bb525ed1d62fd8,19,45),(0x64fa01c921d3e7d12e9e,19,59),(0xcdcba76435ec25e60f18,20,45),(0x2df21f672af9c37f50ec,20,53),(0x67f820de862c42617e1c,23,59),(0x29f5a0c80c256da8a7a4c,24,35),(0x84ee577ff3311cbd69c,24,40),(0x4a45214d3f6b6b1ca3c2,24,43),(0x1650ce8a8721d2c1e5c02,24,46),(0x20a03d1be4ef15a8d3c88,24,49),(0x5cee79e36aa8d1fe52bc,24,53),(0xb5387b4d14511cdc7a84,25,25),(0x1ec950c5a131d67bf28f0,25,36),(0x35ac11ca9f64997863dc,25,52),(0x4ed35c000d23ff79123e,25,56),(0x97004313cdf1e9f91194,25,58),(0x234c4ac8d04d93cc656e8,26,36),(0x54dc5b4c04447e800f2,26,39),(0x108bd1241d3c7fe68c388,26,46),(0x11faad4b8e43ac23392,26,48),(0x4306ca9d3778a977088e,26,53),(0xfa8bd7acdfd2144095f8,26,58),(0xa1e7e5a3a080a4e78dca,27,43),(0x8047b221e01ab948f0da,27,56),(0x3facd801ccca8d05d792,29,43),(0xa8c2df42a742d74ebe44,29,53),(0xdd1d16dd7a78d0abd058,29,59),(0x12c7f8dae3066af24198,30,31),(0x31f112a58b5f459b8748,31,31),(0x2c8cb2cf371b38e04ca8,31,45),(0xa84b51f6591772e6ad1a,31,55),(0x2aee859ee53d5bf94fd0c,31,56),(0xdaed7f65c608b61e8d08,31,59),(0x991ef0f1d475defe635c,32,44),(0x3301a196cc82c1c2e2e6,32,46),(0xf97d3022e0ae5a129af4,32,51),(0xc188b2ba840d5162c36c,32,58),(0xcd708dac5f568d2a1cee,33,43),(0xa6a3638a7b8aa5b23be2,33,45),(0xf38735bd5045b8f75d8e,33,53),(0xcc11edf27c5ab2398e0e,33,58),(0x52f705acc2224b816ed68,36,59),(0x2956dc75af4c5e5d2f27,38,44),(0xd20ec12e7d2dcdbed18,38,51),(0xf112d48be8e9bcfb4ae,39,44),(0x149e389a7e3048a828a0,39,45),(0x232f24c5d27f7161c714,39,59),(0xf3911eb42097352dbc1,40,43),(0x1815973a64a1d00a5cd3,40,45),(0xf42dca6f7913bf0544e,40,47),(0xc6332293468ded9e519,40,55),(0x1780f44a91437092fe6f,40,59),(0x257d5469f9a3dd019bbd,41,55),(0x3544ce8202b13ae02201,41,56),(0x18ea48e4617807798d83,41,59),(0x25ad35cdb419482ecccf,42,43),(0x1735398d268a3537f5a9,42,45),(0x1fbfab46b9e26ae6ee1d,42,56),(0x132e46747aa2a6b6fbba,43,51),(0x12814a23934d63718f78f,45,51),(0x13ec6c5a3b59f4b578441,47,47),(0x124088a1c6a50cdfc2c98,49,53),(0x2f89328a1c17b3529a60b,51,51),(0xa0f2e0f4012f0325b155,52,52),(0x1fb41b63e90a195098bf7,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1905 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1905

namespace W113Vega13.C00.N1906
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1906
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1906.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4c32c2ce1c6b7aeafc,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0x5b4f0efe97dbd6e6a6,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b0219390a3823341430232d012901280a1f061d04191415040d5f19]⟩,⟨2,0x3a3974a8f155c3d08,0x110211000111,[.raw 2 0x35f5fd5 23 0x5360534052b0a24021f021d021b0219020e0f13012e02]⟩,⟨2,0x79c07487d710acc9de,0x1001200111000,[.raw 2 0x1f7f57f 23 0x12e0205360534052b0a24021f021d021b0219020e0f13]⟩,⟨2,0x8b7ecdbce04cf8812a,0x20110101100,[.raw 2 0x3fd775f 23 0x138020a3505330531052e052d052b021d0219060d0f13]⟩,⟨2,0x1dd7c693306908a106,0x10110201100,[.raw 2 0x3dd7f5f 23 0x138020533052d052b0a23021d021902130212020e0f13]⟩,⟨2,0x15429048135a982da8,0x1001010112010,[.raw 2 0x1f775f7 8 0x139020404013502]⟩,⟨2,0x49a79a5ddf1aef0210,0x120101001101,[.raw 2 0x37ddf5d 21 0x1350205390a380531052c052b021d0219060d0a11]⟩,⟨2,0x3141e8f32fbd839e52,0x110102001101,[.raw 2 0x35dff5d 19 0x1350205390536052d022004190218020d0f0f]⟩,⟨2,0x114f2d8a7aaad8263e,0x110101002101,[.raw 2 0x35ddfdd 8 0x135020139020404]⟩,⟨2,0x297b16015d532877b6,0x111011002011,[.raw 2 0x3575ff5 6 0x13702012c02]⟩,⟨2,0x2b70ae0ef1cdd62152,0x1011011200011,[.raw 2 0x1d75ff5 29 0x19390a3823341430232d012901280a1f061d04191415040d5f19012b02]⟩,⟨2,0xf957708aa4e2bf5f0,0x1021010110010,[.raw 2 0x1f775f7 21 0x5390a380531052c052b021d0219060d0a11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1906.length) := [(0x14f4a12965e41e02ecc,2,29),(0x19a2efcb2433c823cc,4,40),(0x875dc57e2d616ea2b4,11,24),(0x50ec8d82e8e9782ff4,13,24),(0x4315c5d58fe03edc8c,13,26),(0x1068a12632da5bc80ec,13,33),(0xd56a3a6beff71007a2,13,47),(0x84a3f4a82495abba6,13,57),(0x17c930405e404771c4,14,14),(0x332aabf2390b84b3e4,14,26),(0x5646f5b2288aa8d48,14,29),(0x15b1237ccf464f1c0e,14,43),(0xce0712abf070646d2,14,57),(0x5b12af1586038c801e,15,43),(0x1caffc685c7b371d66,20,45),(0x104d48135c40d638ece,21,56),(0x2901514d0020ec8ea0,22,56),(0x6919a339b7b0442da4,24,29),(0x419d0d13eecb825794,24,35),(0x7bcc324859e3fb47c,24,40),(0x1a93a2ce1d49f30095a,24,43),(0x192ebb656f1cae4f1bc,24,49),(0x8ff4fafb2b90e0b32a,24,53),(0x12b6738461466015d7e,24,57),(0x767b7f5a1d88535f3c,25,25),(0x4f85c5e25b70638a70,25,29),(0xf1546b6d900f4d0710,25,35),(0x177be38f3759877e644,25,56),(0x3024070c761fa2d4,26,40),(0x3ce8271ea8b7977d66,26,48),(0x5a9b1bbb8cc6b53fd6,26,50),(0x14062969569f1e41b34,26,57),(0x4e76834173446f6a1c,28,56),(0x509364e7e24559372c,29,33),(0x6eb43df673707eb04a,29,45),(0x7dea23aed02535032e,29,55),(0x125a8ceace0d182b69c,29,56),(0xa16fab80f1803d6760,30,56),(0x2099e0873381b39e068,31,35),(0x11a709270275cae62aa,31,43),(0x928cbc5f3909d3cd54,31,49),(0xfdbd0e0b4541791e12,31,56),(0x22bec7921e485bfa76,32,51),(0x1c01303e24213a26c4,32,53),(0x25018b134e91e4fc90c,33,36),(0x16737def15b26fa6b2,33,48),(0x3672726a350545a096,33,49),(0x22c7eb430a444015c,33,51),(0x14487932e6d88f35c94,33,53),(0xad55cc5d85c1cd2822,33,54),(0x1dd865e0f6456f74cd8,33,57),(0x6d0ead52ba827e8c14,36,45),(0x1026d297ee7fabd6ad2,36,47),(0xe136d877bdabd555d,38,44),(0x191e48d5eda2238111,38,57),(0x523ad668d5d079545,40,43),(0x46f5cddda8a2c6506,40,47),(0x19f94743d5c4c16b8,41,45),(0x164d2df957a63f9269,41,55),(0x13ff108cb2be67be9,41,56),(0x10c59994a62cb87de9,42,43),(0x1c137656353efab7ac,42,45),(0x308f68bdd2a3bdbc3a8,43,43),(0x120e0dada21c3cc654,43,51),(0x26b58bbe6f708ac7a0c,44,44),(0x28ffa95436aa009f54f,44,47),(0x18479a486e5b8cf134a,44,51),(0x18c88cc35045d801f0,44,53),(0xa6df34263994a614cd,44,57),(0x34226e4cf200c53e2cd,45,46),(0x1316a54f7b1239f9d55,45,48),(0x4eda700a9b2c0df9e2,45,51),(0x5e172d374b5d9c34e3,47,51),(0x151b72f411775474161,51,57),(0x94615c7e8cb07a3c68,52,52),(0x115606795a3079afa1,54,54),(0xf4ae6acb212efe6333,54,57),(0x1797776b67489c076c4,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1906 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1906

namespace W113Vega13.C00.N1910
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1910
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1910.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 3 → CachedRows.Data := ![⟨2,0xdca81,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,80098,0x1001010101020,[.raw 2 0x1f7777f 23 0x136020a37052b1e240a2304210420061d0215040e1913]⟩,⟨2,16093,0x110110201100,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1910.length) := [(14873,0,0),(29514,0,1),(29578,0,2),(28288,0,3),(28008,0,4),(27961,0,5),(27546,0,6),(28545,0,7),(27971,0,8),(28324,0,9),(28872,0,10),(27482,0,11),(27996,0,12),(0x184349,0,45),(14898,1,1),(28992,1,2),(28226,1,3),(28533,1,4),(27831,1,5),(27519,1,6),(28673,1,7),(27707,1,8),(27922,1,9),(28861,1,10),(27553,1,11),(28262,1,12),(14723,2,2),(28220,2,3),(27779,2,4),(28300,2,5),(27907,2,6),(28620,2,7),(28159,2,8),(28865,2,9),(28632,2,10),(27578,2,11),(28173,2,12),(0x1bd82d,2,36),(14257,3,3),(28565,3,4),(28529,3,5),(28616,3,6),(28438,3,7),(28577,3,8),(28474,3,9),(28451,3,10),(28651,3,11),(28552,3,12),(0x1c5e1,3,40),(0x2b1958,3,51),(14542,4,4),(28359,4,5),(28534,4,6),(28435,4,7),(28374,4,8),(27920,4,9),(28483,4,10),(28797,4,11),(28682,4,12),(14398,5,5),(28913,5,6),(28364,5,7),(28831,5,8),(28764,5,9),(28210,5,10),(28862,5,11),(28513,5,12),(14590,6,6),(28321,6,7),(28953,6,8),(28780,6,9),(28129,6,10),(29175,6,11),(28690,6,12),(0x680b0,6,33),(0x693ce6,6,36),(0x3fe547,6,44),(0x1b761,6,51),(14222,7,7),(28393,7,8),(28357,7,9),(28490,7,10),(28366,7,11),(28359,7,12),(14434,8,8),(28834,8,9),(28249,8,10),(28902,8,11),(28552,8,12),(14518,9,9),(28262,9,10),(28587,9,11),(28313,9,12),(14345,10,10),(28172,10,11),(28397,10,12),(14634,11,11),(28767,11,12),(14308,12,12),(0x1cc49,13,23),(55372,14,31),(0x7d702,14,43),(0x62bec,14,44),(0x20438,15,54),(0x2046b,17,54),(5908,18,44),(0x2d15f,18,45),(79037,18,51),(85655,19,54),(0x5a424,21,35),(0x1b811,21,36),(80524,22,35),(93451,23,32),(0xa6678,23,35),(0xc5519,24,54),(41791,25,29),(19478,25,31),(0x274d6,25,36),(5654,25,40),(0x85f51,25,48),(0x5ef6b,25,53),(0x7fbf2,25,54),(0x8d54a,26,35),(0x3541f,26,54),(0x83ca7,27,31),(63724,27,32),(43432,27,36),(13387,27,48),(0x6e0b9,27,54),(21620,30,54),(50902,31,31),(0x9f95c,31,48),(20942,31,49),(0x25c96,31,52),(0x55b92,31,53),(3036,32,35),(25919,32,40),(10664,32,42),(6502,32,43),(0xaf42a,32,48),(0x66813,32,52),(0x8dac9,32,54),(0x6c3b0,33,35),(21824,33,40),(0xb552a,33,54),(0x257b6,35,38),(48008,35,39),(0x22b24,35,44),(0x3144b,35,45),(0x39df66,35,51),(0x3f8e98,36,43),(0x125f71,36,44),(0x222f8a,36,52),(0x3e866e,36,53),(76240,37,43),(25093,40,43),(51996,40,44),(46364,40,53),(76879,40,55),(1596,42,54),(0x1cff8e,43,48),(0x26ff1,43,52),(0x18972,43,54),(0x2f734e,44,44),(0x3148bc,44,51),(0x4249c,45,54),(0xcc8a6,48,49),(0x96b21,48,50),(0xbe34e,48,52),(0x197658,48,53),(0x1b68c8,48,55),(0x14ce3f,50,53),(0x87b5e,52,52),(0x1fa9fb,52,53),(0x97f60,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2061,![12,-24,34,-3,-39,16,9,-2,16,40,-8,-7,-11]),(0x1db56,![1,1,-1,-1,0,1,-1,2,1,0,-3,1,-4]),(51,![7,8,-14,-11,4,12,-9,17,12,-4,-26,8,-40]),(464,![40,37,30,-6,-9,-18,-30,4,-18,-9,14,-31,-12])]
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
theorem conclusion : AffineWireTree.Solves t1910 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1910

namespace W113Vega13.C00.N1911
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1911
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1911.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 3 → CachedRows.Data := ![⟨2,0x899276f4b70807d64a59d3cfa,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0x89d1b848a779b32afa87c6c40,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x12c020537053605350f3214303223021f061b0819040d0a0b2817]⟩,⟨2,0x2b858c998268d0945006c6156,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b0205370530052f0a24041902160215020e0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1911.length) := [(0x106c5d8c486c9c9100f34ca648,2,18),(0x43bb4d9fa8e2a434b8c66fc50,2,23),(0x2981f3d5dbd77cf1971e247d8,2,42),(0x5c7494a4344f46c13218802fd4,2,48),(0x54c49104afe896a980d76d88e8,2,54),(0x4e023e29d698b69b9b62f882d0,2,55),(0x37b29a5113c2ba9aae68546678,3,13),(0xb866699b53f585df0c9c498d8,3,32),(0x47c8a03fb8fa882b445bf0464,3,47),(0x1dc71b7d9f238f9ae325a3a98,6,13),(0x3aa2ed66d331cf63d78518a1c,6,14),(0x108fd427b36c52fdb941c79d52,6,51),(0x3826b323a7dc4b1837bc1846c,13,25),(0xd424736f3b67f49f4af33230,13,33),(0x29002228ec2d7386e9cb64978,13,43),(0x1d9602dd62199db45e80879c,15,43),(0xc1ab2879bfd04f0b8b58b9c84,18,35),(0xf823a64546f6d5c8392b57362,18,44),(0xfb906d24179e105954982470,19,35),(0x536a9c9cf0195ff7464169b4c,20,35),(0x2ee985aa73c9321b86e2c080a,20,53),(0x47738d18a5d88ded11968fc,22,31),(0x37ede3cfafd4d1102e51ea1c8,22,44),(0x477461cfbaade16186ad7d0b4,23,31),(0x15613f85865c62c0445aa8720,23,35),(0xfad0e7aa9d61028b5f8f4a90,23,45),(0xa84c773332ca97eaaa8cc0cf0,23,53),(0x1298d262440a8f7b00ef6a5288,24,35),(0x68d1c37315de81a0932c785d6,24,54),(0x22f76b4ebabf0f46b321d7354,25,31),(0x8e2a0cec6e5a5e15dbd6fc0,25,32),(0x28222c8177555b188beba5104,25,33),(0x365e9ca0f7c819e1ff092913a,25,45),(0x16704a080f23d5eda6d2a45d6,25,47),(0x7fb528b05133a02992539d020,25,52),(0xde0c29ecdc6fd77d1a5655542,26,54),(0xb894e2f2bfe524574c67e93a8,27,31),(0x152c494f7be5719ccb2a7a492,27,43),(0xa62dabdd447b74ccf5fa935b8,29,35),(0x5a4e8f5166196bed1665a8a42,29,43),(0xdf372ca2c7ea9b5c02a5642a2,29,52),(0x11fa33b5e59275cef274818ada,29,53),(0x3dc060a0a9e964236a02def2,31,42),(0x143850f088691c7533ba640484,31,43),(0x13f0c00f600b14524da91a23c6,31,44),(0x104a591daf34659bd2fe197c56,31,48),(0x104a1ea053a14cfc4a8a17b106,31,53),(0x51d4360bed2adb8d323629a26,31,54),(0xdc366e8d45e79286ebfb5d4ca,31,55),(0x75c851923d1d3cc85f3719826,32,44),(0x52e68765088903c4f98df380c,32,51),(0x6f3e6c970147512fe6f767e9a,32,54),(0x1a7ff32f706097f434a67ff18,33,44),(0x844d010fbc7039af0daff4510,33,51),(0x8ebec61a2fbaf60aab95f032a,33,54),(0x1239bc37128c4348f26467f7a,35,40),(0x1d5a09e0e2d8993a783ed2812,35,42),(0x233131c520f45734d23be83be6,35,51),(0x1f99302a3ece8173690948e388,36,45),(0x389946feb07c34808fc00d5766,36,52),(0x18f92bc8c8aa808a6b26426dbc,36,53),(0xa1932534bd137119e48704b7,40,43),(0x5b24b5ad2d3332b7d7ea81cf,40,45),(0xb8961cb84660186a17190729,40,52),(0x47651578461dc789db6310ff,41,43),(0x10ab8624963bdf23d859c25a,41,52),(0x18ab4f2646c9605e3b78f3bad,41,53),(0xefc24863f156afcd1c71c33e,42,52),(0x99e5d8853c99a5589c382cfd,42,53),(0x15349941c6325ae22501e4d8d,43,51),(0x337545fb13c05d2ba6c3e6937,44,55),(0xfabdd877d2ce971c6e4374314,45,48),(0x614db36ff663da379e175628b,45,54),(0x19b5c9ffb0491ca62990b85470,45,55),(0x7898ef8f421540eb5f3762219,46,53),(0x3ef3fb91beacb5867bc41dbf8,52,53),(0x1744b4d8eafd1838ad24d7ea44,52,55),(0x16d0cad99c6236b0b2dbb9258,53,54),(0x195cc69e51dabd0457defe8ae0,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x22c6c908045962254c29df998,![3,0,3,-1,-2,2,2,1,-3,-4,3,-4,4]),(0x11f2842a567f6022107ef84,![26,-37,15,29,-14,-15,-3,-17,-28,27,-10,40,40]),(0x8b0c07b20624ef0c8114624,![4,-1,40,-6,-17,4,6,-7,5,36,-11,-23,-23]),(0x8d99ce0004f526ad4030f8,![4,25,-9,-21,11,18,14,40,25,-33,-23,-29,-30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1911 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1911

namespace W113Vega13.C00.N1914
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1914
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1914.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4b233a2c7a4e56c604,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12e0205380536053305320a24021f041b04191411]⟩,⟨2,0x6957370f81af94a538,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c0205380a350534052b021f0219020e040d0f11]⟩,⟨2,0x3f22eb3baebe399ffe,0x110201000110,[.raw 2 0x35fdfd7 10 0x13802012e0207020006]⟩,⟨2,0x201eabeb10ab551ab8,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0x147f3bf6c1cc11d18c,0x110201000111,[.raw 2 0x35fdfd5 10 0x138020004012e020704]⟩,⟨2,0x301a08de7e07c9c4ce,0x120101011001,[.raw 2 0x37ddd7d 8 0x137020131020704]⟩,⟨2,0x28dd98c1ecdf777a54,0x1001010111021,[.raw 2 0x1f7757d 21 0x53505340a330a2e052b021f061902160f11013802]⟩,⟨2,0x1f0f25fb1b254b3766,0x110211000111,[.raw 2 0x35f5fd5 21 0x5380536053305320a24021f041b04191411012e02]⟩,⟨2,0xc16df5c42d9abcaa,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12d020004013202]⟩,⟨2,0x397278964ffba5ae8c,0x110110201100,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩,⟨2,0x126d641ae7df853566,0x111211000011,[.raw 2 0x3575ff5 8 0x130020704012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1914.length) := [(0x26fe12787455f67c248,3,13),(0x1da877780931f818f68,3,16),(0x23ee9eb1250afdbf6a,13,55),(0x2a6369823a783238,14,25),(0x131bea13ad869dee6a8,14,34),(0xb6bf84458b10112df4,14,36),(0x5c06711a13b681162,14,40),(0x86d623704bb43afc4,14,42),(0x1681fb09e4197de34,14,44),(0x18432d9a63fd835ecf6,14,46),(0x91d89c77ecb7025e04,14,51),(0x3fd8578f4c2f49b9be,15,55),(0x2a9e86d748fa283a6,17,51),(0x7b3a9a36e595a58348,18,44),(0x4bf3c8993973750bea,18,45),(0x398a4e73c74d8928cc,19,35),(0x55dc2c5ffe1dbf7f00,20,35),(0x5b302435b57c02adca,22,43),(0x8d74f84a4b3a74d964,23,35),(0x40d50cc455bdb6aea0,23,53),(0x16b63fc8fbf37ef968,24,35),(0x16f72a29cb26ffc850c,24,46),(0x1a31421b1cce5a9e0,24,48),(0x21af7d1c548f21bdaa,24,49),(0x6211aea63fd9f2a5ee,24,50),(0x2c9a5ecbc184c4deac,25,25),(0x8418b47d454bb1bde0,25,31),(0x207f36fa03555589d4,25,48),(0x755d336eb61d2ac00e,25,55),(0xcaaf98ca07565ad74c,26,35),(0xccb1654b383f4cad0,26,51),(0x7bf23b64c2d98540f8,27,56),(0x191fc6cf3226e1deae,28,43),(0xa2ada153df5f48858a,30,56),(0x23f1bc554a43627dc,31,31),(0xe80595ec95ab18f180,31,36),(0x374f4d89522f8f463c,31,43),(0x428e1e5fb3f91c2360,31,50),(0x1553ef96b03d649c63a,31,53),(0x12600ecc6f3436cd286,31,56),(0x119b6f724b661690438,32,36),(0x1ed705bc1ae52fcaa08,32,46),(0x112f4d29fb34d33e476,32,51),(0xea71507773e1d024dc,33,35),(0x52239842f9fa4e742a,33,43),(0x46b223b3eb7eeaf5bc,33,51),(0x9f39201b5e685b740,34,54),(0x205500eb22bd61664c,35,38),(0xed3a87cd3327717d2,35,39),(0x1f05e02916dc67bd0,35,40),(0x286a6f8bdc216033fe,35,41),(0xf21d7ae129539f324,36,53),(0x254eacb7a11370fb7,40,45),(0x80695878602a6fe06,40,53),(0xc1653e5628446e9e2,40,55),(0xcc67a7a13d989ded8,41,52),(0x1612b2405aab620c07,41,53),(0x32f9ce87b97a5768c,41,56),(0xe083ed737ace826a4,42,43),(0x9b500b556c0b07adf,42,53),(0xdc54a7c79aa83eb32,42,56),(0xce4f563c2481a0950a,43,43),(0x28a87b57375849a67d,43,48),(0xa2c3874a1dc49bc61,43,50),(0x1d1c2f41cd27cbf9,43,54),(0x96bb2d3c2aa8c07135,43,55),(0xc1469b8cc028d1f920,45,45),(0x7b90af44d74244fd12,45,46),(0xc0be2d6ca5d2a0620c,45,51),(0x16da1849713ac22f1,45,52),(0x52f3cd562c0891628b,46,53),(0x13c819922e76704f08c,48,52),(0x457d222801a51ff11d,48,53),(0x3313e5cca8f1b5a200,48,54),(0xac40d85f78369270f1,50,53),(0x2a11de0bd417a17e97,50,56),(0xe7bff48ca1d1bae3f1,51,51),(0x17fb29f4d6be29794dd,52,55),(0x15a9044a2134661d6f,53,53),(0x851cbedabd14cf29db,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1914 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1914

namespace W113Vega13.C00.N1919
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1919
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1919.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xbd965f95d2e212f48a,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c02053c0a350a340220021f0219020e020d0f11]⟩,⟨2,0x17b4a3091f0cd387612,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053c05360a24021f021e041b0219140f]⟩,⟨2,0xe72fb8e795856e3fc4,0x1000200111100,[.raw 2 0x1fff55f 31 0x12c02193c193b7d39643819351934019630012a03290128641b0a19039019]⟩,⟨2,0x14f3d45eca97102c408,0x2001100111000,[.raw 2 0x3f5f57f 8 0x12e02013c020604]⟩,⟨2,0xd5b44f202adc1a37dc,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020a3b05390538053705310a300a2302190615020e1415]⟩,⟨2,0x151bc8c2de06003b506,0x120101011001,[.raw 2 0x37ddd7d 8 0x137020131020704]⟩,⟨2,0xc4e20288150931d866,0x110211000111,[.raw 2 0x35f5fd5 19 0x53c05360a24021f021e041b0219140f012e02]⟩,⟨2,0x1256e49ff200913a71a,0x2110011000111,[.raw 2 0x35f5fd5 8 0x13c020604012e02]⟩,⟨2,0x28dd6563610434bed0,0x110110201100,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩,⟨2,0xfdfe441d9eaa322f2e,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12d020004013202]⟩,⟨2,0xc85e3d36fed172ce8e,0x1021010100110,[.raw 2 0x1f777d7 8 0x131020704013702]⟩,⟨2,0x55731136f17608408a,0x1002010111100,[.raw 2 0x1ff755f 6 0x13a02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1919.length) := [(0x6a9698b9de3ceeb38f0,3,60),(0x228b528a0a4a03e219e,13,55),(0x23fd7b93ab3703e07e8,13,56),(0xcb6ea4b10897104f368,14,35),(0x145cf3324f0e6f4b79a,14,52),(0x1533ae2a70700ebadaa,14,60),(0x2f42c7855ee12f4526c,15,35),(0x1166b087df168504cec,15,43),(0xd470248738bd61c56,17,43),(0x4de86a8d2af51bdf30e,17,60),(0x1f0296cd3a920458ae2,18,43),(0x287c5224a75a6c1c1fe,18,44),(0x5af7b08c9e4d8a471e8,18,45),(0x1813e415ce79894a60e,18,52),(0x5889be57c380c483a8,18,58),(0x16b50e54dcb4dca932,19,52),(0x3365c14ec0adef5134,21,25),(0x28420ac86f9b93de54,21,49),(0x1c23dd3618d61f8e910,22,25),(0x132607b70052f7d665e,22,44),(0xebeb8a3ef712e5e73c,22,60),(0x6fd2314b8101e822f4,23,45),(0x115f507478cec49ab8c,23,49),(0x2bc8b0e2a3195530d24,24,43),(0x1df5e94e73236ec5062,24,49),(0x27018386203d41c24fe,24,57),(0x25c89a51c6cb3b9fdf6,24,59),(0xfeb58db9be0c329d54,25,25),(0xc2b71df408049d43d4,25,29),(0x2f9feccadbd857bb5c8,25,31),(0x2c04e776d68cc4e4438,25,45),(0x74274d19b61aaeb8ac,25,48),(0x20e184f479ef3f985d4,25,55),(0xf36e2f97f0e60c56c4,26,35),(0xfb5742bd7b0618b3fa,26,49),(0x14b71c0bfc139961b6a,26,60),(0x966ab1fc8f1b3090bc,27,50),(0x25d3a5e87810aec9734,28,43),(0x22ba4ca5c912ba5d1c,29,31),(0x24868a435354168a490,29,52),(0xf980868c1abfbbca40,30,31),(0x5cd0366d7b6ed9b974,31,32),(0x4d6ed184e33657c020,31,43),(0x871bf84defe326449c,31,49),(0x30c74635dbf487a869e,31,50),(0x24dd11466f1d6477980,31,52),(0x2020703890cebfa46e8,31,53),(0x1b06f6d381a23b41046,31,54),(0x1b4050bfd54ee18bb0c,31,59),(0x3ed36d2f2902d3a64c,31,60),(0x5429d0b7b00d9a8d00,32,59),(0x615c3bf007b6b9b54f8,33,35),(0x2ef0f36fc84d2338a8e,33,45),(0x22fe77486ab1350b838,33,51),(0x3600940d57d43cf6186,33,55),(0x33c66b68785d7708fd2,33,57),(0x142c8c88e65612a6b86,33,59),(0xffa5d16ef990f404f0,33,60),(0x5d4704ab151914cd08,35,38),(0xb94f9ff335288b9c0,35,40),(0x383fd673ccea137dbc,35,42),(0xe29426a3a5a9fde2c,39,44),(0x88ae78b8f785fd72d1,39,49),(0x18efec07946045cbda,39,52),(0xe3bcc7a4df84665a5,39,60),(0x324b6bddeaad6a5ff1,40,53),(0x3eb5b18676219e945e,41,53),(0x6e700090bc5c0d772,42,43),(0x22e0b4272f3ca5a1c3,42,49),(0x2d500046abf202e786,42,52),(0x4a0692922edfa874a3,42,53),(0x1152f651a4e4a75a640,43,43),(0x114c6b2f37d423952c7b,46,58),(0x2848e5dee6a364059a,48,52),(0x3579c1151397186b2f9,48,54),(0x5b7a5775a5525935d6,48,58),(0x5965055c6096533ddd7,51,51),(0x29ca4edb28283b61c7,53,59),(0x37b598cdff64d4a32f,54,57),(0x14e2180250ce76b661a,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1919 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1919

namespace W113Vega13.C00.N1920
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1920
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1920.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0xecf91a3aa21fb702,0x1000200111100,[.raw 2 0x1fff55f 21 0x12c02053b0539053805320f30061b0219020d1911]⟩,⟨2,0xb097d5ff5af730fa,0x1000100211100,[.raw 2 0x1fdfd5f 21 0x12c02053905380a320f302823041b0419020d1911]⟩,⟨2,0x91e52acc209336ac,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020a3b05390538053705310a300a2302190615020e1415]⟩,⟨2,0x4b9428eec6844e28,0x120101011001,[.raw 2 0x37ddd7d 8 0x137020131020704]⟩,⟨2,0x7534f16cccec1420,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13c02013302]⟩,⟨2,0x384a876e756a1f2e,0x110110201100,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩,⟨2,0x1b268892624d8e7c,0x1021010100110,[.raw 2 0x1f777d7 8 0x131020704013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1920.length) := [(0x2bba45629e3dbfdd8,13,35),(0xa32bfe5240e6a82e,13,57),(0x137135ab2fcdd324,13,59),(0x1927a953405c97a3e,14,60),(0x9f52978e2658cada,18,43),(0x12892d207c2e7d9fe,18,44),(0xe3c8736139347ece,18,49),(0x118ae4ba18bee274,18,52),(0x15b9f99b216689b20,18,58),(0x87570728ac40c990,20,35),(0xc23707a7ca0f3e44,21,60),(0x38512637336d8014,22,31),(0x19312a471d3eec79a,22,49),(0x3d4542250a53a62ec,24,35),(0x1f02fe40da598fea0,24,57),(0x43fe97269c7841ac,25,25),(0x93339dfcd8c70e6c,25,31),(0xf3c6dd200184b70a,25,46),(0x22810f677738ba396,25,48),(0xfabdac2dcf9b064c,25,56),(0x593f57628a24d9e8,25,60),(0x19057763b89d3a684,26,35),(0x7d9fe0087dc4d28,26,57),(0xf7cb10c268c24a1c,26,59),(0x4f4b9c6c4ad03ef8,27,31),(0x498163ad89f9064,27,35),(0x94301ae4c912308a,27,60),(0xcf52d1480f672a14,29,35),(0x14aa9c1198f82a942,29,57),(0x10ba7463af3360e0c,31,34),(0x208b5d8421771224,31,42),(0x5f830843a4980472,31,48),(0x67dc09bc4d2e79f6,31,53),(0x1b2864f984838e9a,31,56),(0x29304c1663f59fcf8,31,60),(0x20b523b7b6e029c0,32,57),(0x174570623117d7c18,33,35),(0x1ba0754ade0a02832,33,48),(0xb499b79873da72b4,33,51),(0x5c24bea9370b5516,33,56),(0x140530346458243e4,33,57),(0x2293024d9c5703662,33,59),(0x19b74ebc4bf537b0,35,41),(0x4c6022bed276416,39,58),(0x10d1d22db386c335,40,43),(0x339d8a840ab7afd,42,43),(0x208a4108ed02bb47,42,49),(0x2e56ef37286c01834,43,43),(0x59fa6f856c8b881df,43,48),(0x1e358835c343391e9,43,51),(0x98f0336a3e02023c,43,52),(0x156c4dd06f08584aa,43,56),(0x2a2f6f08fca77967e,43,57),(0x892f91b404c9877e,45,45),(0x33a5fe29a00f2ed,45,46),(0x36d3c651c7957faba,45,55),(0x2e7fd9e1fd5259a3d,45,59),(0x191fb7905d451c26e,46,52),(0xa9c1c1a5d4e7eb2,46,57),(0x9d29d7773ef94f9e,46,58),(0x1e9f41bbed3e6a4fa,47,59),(0x2fd8cfedd1dafb37,48,49),(0x558910d8bee7491ab,48,52),(0x7b3ab969db0b7330b,48,53),(0x3ede988c696b4f134,48,54),(0x46cae628ea090cac1,48,58),(0x70b6e9817f671689,49,56),(0x302381bfe7e2dffd9,49,60),(0x10fda696b7b9c079e,50,50),(0x7dd599c1a8878465,50,53),(0x4c8f96d72f49a9c9b,51,51),(0x30ee3ebcb1e129b5,52,52),(0x3268e78a9963f9d80,52,56),(0x1314b0cdfa659eaa1,52,57),(0x35da7311dcaba088f,53,56),(0x1708917b17a1c4f6a,53,57),(0x38b3997c6aaa8385d,53,59),(0x66d4b2b67be7c3e3,54,55),(0x49c2b0ef1e68a1a85,54,56),(0x1d5464afb8c60e4ed,55,55),(0x146fadfd4c095f666,55,57),(0x29af5b2f2c2eb751c,56,58),(0xb898a4105a0290d5,57,58),(0x1ba9f3456bc86836c,58,60),(0x15ddc95de5a669f27,59,59)]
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
theorem conclusion : AffineWireTree.Solves t1920 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1920

namespace W113Vega13.C00.N1921
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1921
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1921.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x9041c3bbe3176909be8708,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02013b020704]⟩,⟨2,0xc6af2c435f35b290c74018,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0xcaf816c9e5ce5f74e8d354,0x1000100211100,[.raw 2 0x1fdfd5f 23 0x12c02053905350a320f301e23021b0619020e0a0b1913]⟩,⟨2,0x7ec499f1f8e4b6c306a920,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e02013b0224020706]⟩,⟨2,0xc893fe5d531ff0526f48f8,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e02013b020704]⟩,⟨2,0xbaf7472977084c9b2e6eb6,0x110101002110,[.raw 2 0x35ddfd7 10 0x13b0139012c06013802]⟩,⟨2,0x6cd9278c8023feab5061ba,0x110101000112,[.raw 2 0x35ddfd7 8 0x13b022404013802]⟩,⟨2,0x2479b20fc4dfc007c5c34c,0x110201000111,[.raw 2 0x35fdfd5 10 0x13b022404012e020704]⟩,⟨2,0x12691a60894e92fbdec9694,0x110110201100,[.raw 2 0x35d7f5f 23 0x13202023b0138013701330330022d042c022302190613]⟩,⟨2,0x53ba729e5f7093955a985c,0x1001010112001,[.raw 2 0x1f775fd 10 0x13802013b0139012c06]⟩,⟨2,0x5f4617967b67aeceffbed2,0x1001010111002,[.raw 2 0x1f7757f 8 0x13802013b022404]⟩,⟨2,0x23d87636854346f4c9cd2c,0x1001010111200,[.raw 2 0x1f7757f 8 0x13a02013b022404]⟩,⟨2,0x2749149fedb13dcd259574,0x120101011001,[.raw 2 0x37ddd7d 8 0x137020131020704]⟩,⟨2,0x7e05bf3794764526500ac,0x112011000111,[.raw 2 0x35f5fd5 8 0x13b020704012e02]⟩,⟨2,0x29cfc9d2aa56ef284ec2b8,0x110211000111,[.raw 2 0x35f5fd5 10 0x13b0224020706012e02]⟩,⟨2,0x46e41aba7afa5cad1c8fa4,0x1001001210011,[.raw 2 0x1f7ddf5 23 0x23b0138013701330330022d042c022302190613013202]⟩,⟨2,0x30fb0b2bd84a9205e52748,0x111011200011,[.raw 2 0x3575ff5 23 0x53905350a320f301e23021b0619020e0a0b1913012c02]⟩,⟨2,0xc048510fa585eb29e2a596,0x1021010100110,[.raw 2 0x1f777d7 8 0x131020704013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1921.length) := [(0x2255cd691f697e67b6d80d0,13,35),(0x17d12a4bd1b4dc23a392b66,13,46),(0x1288a554664049d8ec1f5be,13,55),(0x47ad3b29e01aadd92dc568,14,14),(0x59d8a940782b25d4ac95248,14,35),(0x153aec61fd3e54308edcf4,14,49),(0xe40673b0ece690dd8a1924,15,46),(0x1bc04ae64f25e349a30ee28,16,35),(0x9d878e0c932ac87c4eed56,16,58),(0x7657a5e5ed841b05eb4f74,17,45),(0x65c9bc575712f942ef4820,17,51),(0x7b63d4e2c084c9963d2f52,18,43),(0x1f939e88a69e6263a53c0fc,18,44),(0x1034adf89dc18d341ebd20c,18,45),(0x6507b0aeb49e7937e2dc48,18,52),(0x16f6d2b08aaf9326a534cfe,18,58),(0xd2db559cbc16e6836e8768,20,35),(0xacbd08f91631b0c69ba926,21,57),(0xa2c08205578fe92303fb30,22,25),(0xee7707d52453934d308126,22,43),(0x103066a0423e697c7986e00,23,25),(0x752fe28f4a54aa8028e250,23,57),(0x344821b8a7c26a755209a54,24,34),(0x2313f1a650eb27b25940324,24,35),(0x183bd7a11ea5eca76d96838,24,49),(0x3c98463ea6b5259bf7fd5c,24,53),(0x42044df04bf2a8ae235af8,25,25),(0xd1fcddf5174032ba22b438,25,31),(0x80727c8155e035f15f1c7c,26,44),(0x3ce03bf841b7d8c5f6f07a,26,45),(0x2d4b735ced20df7fd3d46c8,26,49),(0xcd58e5f967d436768ec85a,27,50),(0x1e43a87ac96d05324057584,28,43),(0x6d9172ef99648d96818030,29,31),(0x6b33fa678f13b7c7cd2f6c,30,49),(0xf288a3d3113e5d84f202a0,30,57),(0x107d21852a1a284d32810a4,31,49),(0xef2e4416f87e6c35926990,31,53),(0x596f5fd058d9f72a5d1f428,32,36),(0x245fbef1be0a02a20c4a54e,32,51),(0x938ff57c9e142ed5c0a96c,32,57),(0x64c4a789d70626e8e09970,33,35),(0xabbc4efec8a18e24c8c0b2,33,43),(0x104bf78197aa693c3076420,33,55),(0x2cb26935d5551ed9a0670de,33,57),(0xcd4b4d414fd99809dc24c,34,38),(0xdd91f1c82c09f974a081e,35,39),(0x1bb9361e330baa654dc0a8,36,38),(0x121217556da73f241fd695,38,43),(0x1f6542688cb3f6d43d91e1,38,46),(0x55d834eb19444bb279a2cf,38,49),(0x226b5104a2aae4b30a409c,38,50),(0x397ea1926d3f8459265b10,38,57),(0x374647e02e709cc5baf7e,39,52),(0x160916fa385798424fea14,40,43),(0x1969406855cc6d3f13419b,40,47),(0x2490d7f8cd22842ed814d5,40,53),(0x2c65c33ce767a9d32571ba,40,56),(0x35036cd50f94c69e60bfe1,40,58),(0x1c599f4383c8af11c9e150,41,53),(0x123209d6aef08f0e0a8948,41,57),(0x68f01adaf632d19784e53d,41,59),(0x2d97b53f929961e99e59ee,42,50),(0x526d2d64bde5c34aecd989,42,59),(0x27e536864b65944534f5ea,43,49),(0x5eda730e6a04ad5e62961d0,45,45),(0x4a1f25ef8eadb9fab72fde7,45,51),(0x586e8c685a4212fd2f9d98,46,58),(0x61c20dba6961a1dad09322,48,54),(0xe3f47559f50269a8ce39,50,50),(0x89c24256b7c2a4fb5bd838c,51,51),(0x3735ef377c000c222346530,51,58),(0xcc6787af28968ad91f01d8,52,59),(0x4b01fc2f815e5d82de1bc8,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1921 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1921

namespace W113Vega13.C00.N1922
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1922
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1922.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xa02200c271af2b99c376,0x2000100111100,[.raw 2 0x3fdf55f 29 0x12c022d3a1e39323805340531142e052d0a2514230210260e0a0d6e19]⟩,⟨2,0x1d2fdeaab83fbcc273d3e,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b022d3a1e39323805340531142e052d0a2514230210260e0a0d6e19]⟩,⟨2,0x29722b51707c85fbe6f4,0x1000200111100,[.raw 2 0x1fff55f 25 0x12c02323a7d3901963819346430192f012a04296e1b039013]⟩,⟨2,0x694b4fbad66a4b5cb966,0x1001200111000,[.raw 2 0x1f7f57f 25 0x12e02053a05360531052b0a24041f021b0219020e14071415]⟩,⟨2,0x4ab2eacbfd686fa9823a,0x100100211100,[.raw 2 0x37dfd5f 26 0x12b024b3a1939192f192d0129032801271e191e16321501e115]⟩,⟨2,0x5fbe064e4897e83881a2,0x110211000111,[.raw 2 0x35f5fd5 25 0x53a05360531052b0a24041f021b0219020e14071415012e02]⟩,⟨2,0x47423431d72caf8a0846,0x111201000011,[.raw 2 0x357dff5 8 0x13002012c020704]⟩,⟨2,0x185e0194cdf50eb07b56,0x110201000111,[.raw 2 0x35fdfd5 29 0x13a020204193a0f391e380a340a2f0f2e0525041916180210020f4617]⟩,⟨2,0x8bda136933e5b54338fe,0x2111011000011,[.raw 2 0x3575ff5 29 0x2d3a1e39323805340531142e052d0a2514230210260e0a0d6e19012c02]⟩,⟨2,0x6b79a2badfcc51df7062,0x120101011001,[.raw 2 0x37ddd7d 8 0x137020131020704]⟩,⟨2,0xd29d546975965427bcb2,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x784ce93880ae90af0b58,0x110101000012,[.raw 2 0x35ddff7 8 0x13a020138020204]⟩,⟨2,0xd1a17984c037d5c5b464,0x1001010111002,[.raw 2 0x1f7757f 8 0x13802013a020204]⟩,⟨2,0x3029230cb564b0105a50,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12d020004013202]⟩,⟨2,0x1632003c5ac877792650,0x1011011200011,[.raw 2 0x1d75ff5 26 0x4b3a1939192f192d0129032801271e191e16321501e115012b02]⟩,⟨2,0x275d477d2041b3705ea0,0x120101010101,[.raw 2 0x37ddddd 10 0x1360201390138013106]⟩,⟨2,0x5916073df9225c0fb6a,0x1021010100110,[.raw 2 0x1f777d7 8 0x131020704013702]⟩,⟨2,0x204c66fa360349615a46,0x1021010101010,[.raw 2 0x1f77777 10 0x1390138013106013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1922.length) := [(0xeefb4fe9b06d8b6dccf8,2,39),(0x4cdb0890d89346e8be34,2,42),(0x333f56c334285e56f4040,3,13),(0xb180ceabfa2d845c0b8,3,38),(0x27dbd042962bb6d59b564,13,45),(0x315ec4a27aba9165f320,13,46),(0x436b5e59cce8a099f9a,13,51),(0xd554bd58669116fc9204,13,52),(0x4f49d2839ad8da5953e08,13,55),(0xff1df98e1b29539f3c0a,13,56),(0x6888de53820b2cb0af90,13,57),(0xb51eff75ace287ff3c90,13,58),(0x112707f3d2efeb4f2ce08,14,14),(0x2f9fb8251e271cda0e716,14,48),(0x1ff12a9ec8d4644afe58,14,52),(0x41ffb5c0b13af298bc6e,15,43),(0x6f36cae44b17d03ae7f0,15,44),(0x6428b91690a990790d66,16,43),(0x18f61087bbf94ce2622f6,18,43),(0x21fb9ebb1f6587cbf5010,18,45),(0x378520da12b95900bdec,18,47),(0x528363b2909c2d6a25ca,19,45),(0x80e281f314e685fd56d4,19,52),(0x1c4103bf328b716c26a,20,44),(0xbba2d94f732888a8ed4,21,53),(0xa2de8122e3d8163d9a6c,21,57),(0xda79031f1c85eaa54648,22,25),(0x4fdba2eab1383d2fad08,22,32),(0x19cc91e4eda207a24a1a0,22,45),(0x4c4763df42b94a448158,23,32),(0x8dd85eecc688df8d718e,24,46),(0x7e749dc8d07bfbf1385c,24,49),(0xcc84bd1a9cf72b58e7c2,24,58),(0x3af332b35ec292ffbe4c,25,49),(0x141de41843ace9c8cdf16,25,58),(0x5a674e8427e7bf6b0723c,26,35),(0x499238149086bbf014fa,26,45),(0x4217d3d34af01cf88f42,26,49),(0x3b06e511b8ac76c81950,26,51),(0x3fd2269c8ddb8dff6b190,26,55),(0x9a0acf2317d90412bfa6,28,44),(0x2f3c0a3d3107ce883f6a,29,52),(0x3ced3b77f67acbde2e94,30,32),(0x16c753bfccf014351f44e,30,53),(0x41760ca00ee5129d7974,31,53),(0x1d581402c1f35d0b78808,32,43),(0x155657dd5dfc3abc1256a,32,46),(0x3378591ffb096cf6f366,32,50),(0x2fc7dfd42e24bec266ec,32,53),(0x220562c6dbe5301dda714,32,58),(0x3e3df3ebe3e3079f609f4,33,35),(0xb9f500c4bd8dc45a157a,33,45),(0x2ab9ef16feb42d4c3f644,33,56),(0x1e3c4eca79ce585a12020,33,57),(0x5cdc1fc9f7cf19f3d3148,33,58),(0x24c13cab7e5290468028,35,41),(0x20d794ed36ec1d568d23,38,44),(0x2295a57e3e08390ede94,38,55),(0x20702561ac4ef0d02020,38,56),(0x86944a7ff727117d517,38,57),(0x3d5b493fc3b81cf4d379,39,44),(0x37102345933b63cbe76,39,45),(0xb7db9a30d80d9185de5,39,47),(0x355d0a8a13a77aa84aff,39,57),(0x26f9265c4d535c2f4bf5,40,44),(0x132c76b7b5a2dd26cb5d,40,47),(0x2203773973adc8b64a2e,40,53),(0x315a270b1727f8668459,41,57),(0xac57c04f8fc80ca084d,42,52),(0x2b807a49ed35eb175cd3,42,53),(0x186a254e8858c8f57efc8,44,46),(0x575ca9aed05129a512b13,51,51),(0x6481bc4f41032e2c1eef7,54,58)]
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
theorem conclusion : AffineWireTree.Solves t1922 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1922

namespace W113Vega13.C00.N1925
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1925
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1925.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x67b6a,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0x3302a,0x100101211000,[.raw 2 0x37ddd7f 34 0x13a024639503555330532019631032a019624361b3819041830160215160f02e31b]⟩,⟨2,0x2fe6b,0x1001010211001,[.raw 2 0x1f77d7d 25 0x138020f3a0536053414311e241423021f021e041b020e1915]⟩,⟨2,31394,0x120101011001,[.raw 2 0x37ddd7d 8 0x137020131020704]⟩,⟨2,0x1b43b,0x110110201100,[.raw 2 0x35d7f5f 25 0x13202053a0a39053705330a300f2d052c021f061902161915]⟩,⟨2,26980,0x1001001210011,[.raw 2 0x1f7ddf5 25 0x53a0a39053705330a300f2d052c021f061902161915013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1925.length) := [(9748,0,0),(19570,0,1),(19672,0,2),(19628,0,3),(19525,0,4),(19768,0,5),(19839,0,6),(19931,0,7),(19779,0,8),(19738,0,9),(19862,0,10),(19736,0,11),(19393,0,12),(9184,1,1),(20484,1,2),(18484,1,3),(18694,1,4),(20465,1,5),(20737,1,6),(20421,1,7),(20693,1,8),(19899,1,9),(20244,1,10),(18776,1,11),(18576,1,12),(9552,2,2),(20520,2,3),(20406,2,4),(19240,2,5),(18963,2,6),(19243,2,7),(19004,2,8),(19565,2,9),(19342,2,10),(20320,2,11),(20374,2,12),(9243,3,3),(18737,3,4),(20388,3,5),(20671,3,6),(20325,3,7),(20644,3,8),(19873,3,9),(20214,3,10),(18772,3,11),(18641,3,12),(0xa66499,3,36),(0x13d3f3,3,51),(9341,4,4),(20279,4,5),(20581,4,6),(20397,4,7),(20523,4,8),(19878,4,9),(20290,4,10),(19010,4,11),(18697,4,12),(9610,5,5),(19056,5,6),(19197,5,7),(19076,5,8),(19572,5,9),(19333,5,10),(20197,5,11),(20395,5,12),(9398,6,6),(19062,6,7),(18830,6,8),(19544,6,9),(19195,6,10),(20393,6,11),(20633,6,12),(9556,7,7),(19059,7,8),(19510,7,9),(19251,7,10),(20125,7,11),(20429,7,12),(0x536bd,7,46),(0x11885d,7,55),(9433,8,8),(19539,8,9),(19247,8,10),(20417,8,11),(20614,8,12),(9823,9,9),(19507,9,10),(19801,9,11),(19947,9,12),(9610,10,10),(20024,10,11),(20280,10,12),(9481,11,11),(18968,11,12),(9306,12,12),(0x6edd7,14,31),(0xe8abb,14,35),(0x1982d,14,49),(5777,14,53),(0x4004d,20,49),(25121,21,53),(0x6fcbb,24,35),(0x1bbaf,24,49),(0x1979c,25,25),(0x3feca,25,31),(0xa5f14,25,44),(0x1ed55,25,46),(96694,25,53),(90876,25,57),(39363,30,31),(66633,31,35),(48719,31,37),(2169,31,39),(0x64b2d,31,47),(70205,31,48),(0x41c00,31,49),(0xafde7,31,50),(0xcf849,31,52),(0x3f1a1,31,53),(0x44fd0,32,58),(26405,35,46),(0x22c81f,35,47),(0x14c64c,35,52),(0x12b0e8,35,55),(0xbb429,36,44),(0x277c65,36,49),(0x255da,36,52),(0x60142,36,53),(0x2fb148,36,55),(0x69911,36,59),(41684,39,43),(48264,39,44),(1886,39,49),(26372,39,52),(12523,40,43),(41802,40,44),(52636,40,52),(24819,40,53),(67405,43,55),(0x23a6f,44,46),(0xcf531,44,48),(0x15cc14,44,51),(0x958a2,44,58),(0x7596a,45,45),(0xda366,45,46),(63400,45,51),(0x6e617,45,52),(0x840a0,46,49),(0xfa34a,46,51),(0x222026,46,54),(0x277829,46,59),(0x6eda7,47,47),(0x2c941,47,49),(0x3676f,47,58),(0x1aad9b,48,52),(0x19e3b0,48,53),(0x78574,48,54),(0x147fc7,48,59),(0x2d81f,49,49),(0x52ae2,49,50),(0x88c04,49,51),(0x61523,49,52),(0x1587f5,51,55),(0x606e8,51,57),(0xa2e73,51,58),(0x1094db,51,59),(0xdcb6c,52,55),(0xe7052,52,58),(0x624ea,53,56),(0x264f3,54,58),(26326,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1a6ef,![2,4,-2,0,-1,1,-4,2,2,2,-1,-3,-3]),(70840,![4,0,2,-2,1,-1,0,-2,0,-1,-2,-2,2]),(400,![40,-2,19,-15,6,-6,5,-21,5,-12,-21,-24,17]),(482,![5,40,-26,38,33,-24,-33,-24,-32,-7,-19,28,36]),(1083,![19,5,3,-10,-9,-19,-8,-8,-11,10,40,3,-1])]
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
theorem conclusion : AffineWireTree.Solves t1925 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1925

namespace W113Vega13.C00.N1926
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1926
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1926.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x458f1ed66d2795e3ca76,0x1001200111000,[.raw 2 0x1f7f57f 25 0x12e02053b05360531052b0a24041f021b0219020e14071415]⟩,⟨2,0x2e8314a2664bf869a0a6,0x1000200111100,[.raw 2 0x1fff55f 35 0x12c0202de3b01e1384b350196340129032806270a1f01961b1e141e0d01fa0704d819]⟩,⟨2,0x2d0ac38012c30c4eafc,0x1001210111000,[.raw 2 0x1f7757f 27 0x12e0207040f3b053905360531052d052c052b061f021b020e1915]⟩,⟨2,0xf72b5abb937396e8840,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b02058a3b02c52f0329102810271e2102a21901a01602a2150baa13]⟩,⟨2,0x23b621456d91d02751a0,0x1000100211100,[.raw 2 0x1fdfd5f 25 0x12c02053b0538053505340a320a301423021e0419040e1415]⟩,⟨2,0x17cfb87028d03902e09c,0x100101211000,[.raw 2 0x37ddd7f 34 0x13a024639503555330532019631032a019624361b3819041830160215160f02e31b]⟩,⟨2,0x1e7eb934e8eee31d1f0,0x110101000112,[.raw 2 0x35ddfd7 25 0xf3b053905360531052d052c052b061f021b020e1915013802]⟩,⟨2,0xcd202046deb16bfd98e,0x110201000111,[.raw 2 0x35fdfd5 27 0xf3b053905360531052d052c052b061f021b020e1915012e020704]⟩,⟨2,0x150950426057b8f517d4,0x1001010111002,[.raw 2 0x1f7757f 25 0x138020f3b053905360531052d052c052b061f021b020e1915]⟩,⟨2,0x136d8a51a7ebbcea1e14,0x110101001012,[.raw 2 0x35ddf77 10 0x13b0203040139020704]⟩,⟨2,0x13daf61278a2038b2246,0x1001001210011,[.raw 2 0x1f7ddf5 19 0x53b05390a2d0221041902160212140f013202]⟩,⟨2,0x12347a36c93a51b8315a,0x111011200011,[.raw 2 0x3575ff5 25 0x53b0538053505340a320a301423021e0419040e1415012c02]⟩,⟨2,0x54c469fad9f864570d8,0x1001000110102,[.raw 2 0x1f7f5df 10 0x13902013b0207020306]⟩,⟨2,0x2ab9e7162aad656598c,0x1001010110102,[.raw 2 0x1f775df 10 0x139020704013b020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1926.length) := [(0xf5a39e4f9ab3714aa050,3,13),(0x8a554b4894b1baff19a4,13,45),(0x1fe8723ea788e7bbf550,13,49),(0x4bce34ee5ef78fa9b780,13,55),(0x3c371ecaa094cd558afc,13,58),(0x45f7e482efcb40cb8c2,14,42),(0x2dbf411d785309423f5e,14,57),(0x38bafa9cb9b35ec3ccd2,14,59),(0x4ce951b63c7296ee0ec,16,47),(0x2210d8726113cefd84d0,16,53),(0x249f81566bc1c2dc5b32,17,51),(0x1e6028a955f4087789ac,17,58),(0x450ff06f419efc17e314,18,43),(0xa5a4e88534abcf86444,18,44),(0x730daf1b7749e60e1c10,18,45),(0x17548effee6bf77f7f28,18,51),(0x260d7a817cee2fc6984,19,52),(0x2b446e792fd6fac9858,20,35),(0x54e1e6ad6923a6c0d84,20,53),(0x6cf5d482f41253544e8,21,25),(0x25efbee2fffb14ba257c,22,44),(0x9ef6cf97f714dd773d64,22,45),(0x4407092c8fdd1e23b8fe,22,47),(0x4c8e0968a4270c0fe85c,22,57),(0x6aab37c016e3a1c1498c,24,35),(0x10885f58f8f1409c3bc,24,39),(0x107ccb5a1ac76a902d48,24,49),(0x346f0135064447f381ce,24,59),(0x327c26dfb74e86655b70,25,31),(0x2f4eec922dea973414e2,25,45),(0x3ed3be12305ed2078e94,25,59),(0x871be85f3e53c81f424,26,35),(0x86fd8725d223e0404e,26,51),(0xb8db598d0051d5513bc,27,31),(0x21fcee816f7f1d07d84e,27,52),(0x5e3a1be36aca1f11099a,27,53),(0x1a3a30493115b04db2ae,29,52),(0x253e004835eb163f3c44,30,31),(0x4398201257645957d050,31,50),(0x80d1315d20272751bd06,31,53),(0xc459ca3c2f3b697268ae,31,59),(0xf2cf5e99ac13020ea3e,32,46),(0x11e1e8b34ffc67bf5d4,32,47),(0x3710b19cb5221986e3a0,32,59),(0x34b9c867b79349ea9298,33,35),(0x1bbbc7fda4c4527f6540,33,45),(0x1d7214cd2be64b494cb4,33,47),(0x1ac12dd056e7d42df2fc,33,51),(0x3a87af85d16a40b9df5c,33,56),(0x3953643c0bd137e8bbec,33,58),(0xa5f00660f126aa875d9c,33,59),(0x16cdbd27d0bef399ddfa,35,41),(0x849a3148c1d1250f702,38,58),(0x5df0eef3a5ff1f91663,39,43),(0x780712dfdf3bded4d30,39,44),(0xcf94a8727ad0856e16,39,47),(0x77f3386435700ecb25d,40,44),(0xa166fcc89c689016741,40,47),(0x74e53eb609c6282f192,40,52),(0x4dd88e2a45d31a2ef15,40,57),(0x974bbf145f517f69df9,41,52),(0xe57a0686b06eb0efcc9,41,53),(0x482eb6c156c244fa593,42,52),(0x8d0d0493c09f87e3dcc,42,53),(0x69cdc73f3dbd89860cb4,44,46),(0x54981d36b2395e034811,44,47),(0x38ee6cc35d81ceb855fb,46,47),(0x15fbfd99ab050ddffa1e,46,51),(0x33a393fc2bfc48428bc3,47,47),(0x13b8f8426d5ae020b0c,47,49),(0x796a49df2d5028a6a42f,47,51),(0x118758c58d4f9d7a1b0ac,51,51),(0x81ebbf5e4385d64bd536,51,58),(0x54faeb46133afeca97ca,54,59),(0x11ed6d7f5325c1b57b599,55,56),(0xc8a10dc69e2e07025e6,55,58),(0xa03c9ad2e5278133bc96,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1926 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1926

namespace W113Vega13.C00.N1927
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1927
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1927.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xbfacf4da217e6a28f74,0x1001200111000,[.raw 2 0x1f7f57f 25 0x12e02053a05360534053214240a23041f021b0219020e1415]⟩,⟨2,0x76a5254dc0191c92160,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c02053a05360a350f341423041f060d0a071911]⟩,⟨2,0x32f3ff0bcd357ea3a40,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013a020604]⟩,⟨2,0x178c9bbebe0830a189a,0x100100121100,[.raw 2 0x37df75f 12 0x12b02013a0137012d020708]⟩,⟨2,0x330db0a32e1b7688fb2,0x110101021001,[.raw 2 0x35ddf7d 12 0x13702013a012d012b020708]⟩,⟨2,0x37acf0f0fbb28187dc4,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12d020004013202]⟩,⟨2,0x1e8056b19f846ebab7a,0x110211000111,[.raw 2 0x35f5fd5 25 0x53a05360534053214240a23041f021b0219020e1415012e02]⟩,⟨2,0x97c3fdde82e01f1d66,0x1001010120110,[.raw 2 0x1f777d7 12 0x13a012d012b020708013702]⟩,⟨2,0xd740b7e4eab0eb3f6,0x111211000011,[.raw 2 0x3575ff5 8 0x130020704012c02]⟩,⟨2,0x7f7e2112bb4ce946e,0x1021001010011,[.raw 2 0x1f7ddf5 10 0x13a0137012d06013202]⟩,⟨2,0x20007a915b9af4115de,0x1021010100110,[.raw 2 0x1f777d7 8 0x131020704013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1927.length) := [(0x5909b6ab4c845111210,3,13),(0x11fcbbb2eb9017e777b8,3,16),(0x209beeb8ed04a367068,3,51),(0x16809802a181b58bc4f0,13,35),(0xb21d36be971eada08c,13,46),(0x221edf30b46b3135d8a,13,52),(0xb6b538c6b7923d0f5ee,13,56),(0x20c522ae64dc1492ce88,14,46),(0x658dba9fe83d1df853a,16,52),(0xea0a51de47c2c9aea8,17,51),(0xa026ac750553c49a5aa,18,44),(0xed9a8c51ed942738d5a,18,45),(0x25b5d1b0e62992b4fbe,18,57),(0x787781f2179d2ea4b4,18,58),(0x6419d7fc34e7794208,19,45),(0x16e121be2dc27af37b6c,21,35),(0x1b313975b19a2088060,22,43),(0x5240f40a9eb3eaae014,22,44),(0x4b0ab8e0eb79dfd5e74,23,43),(0x3e3ecfd254cafb3fa40,24,34),(0x92a51bc3c9f7fe52620,24,36),(0x11b738feb04eaed29cec,24,43),(0x5670aeba2b39abc6648,24,46),(0x270bbfb137bf66efafa,24,49),(0x7a008d923c4bc273c78,24,50),(0x534359b0abb74b9cdfc,25,25),(0xd42357eef92bb62d850,25,31),(0xb48e8148de31beb938,25,45),(0x2810172cb8e2801907c,25,52),(0x5444fbf13f2738c2bb2,25,53),(0xe820d342916e65c516e,25,58),(0x7bab21b562053896490,26,35),(0x2e461b1c81f17805018,26,36),(0x328ddf21bd37a188bba,26,43),(0x5fff32e4300708d4138,26,44),(0x5e3ab02924f5510ae32,26,45),(0x120fdfab0dee477d550,31,31),(0x1b8fbacd15d11c10d60,31,32),(0x3dfcf301d4146d572bd4,31,36),(0x3701d902b55ce0ac812,31,43),(0x153a6fec5d8e6de95c0,31,45),(0xb7e065602796fc5cdd2,31,49),(0xc494fb0807dab3e557c,31,52),(0x9da571eba4be8ce9f4e,31,53),(0x22e04d55f157228f17fc,32,36),(0x1ba247e0ea1f928d4370,33,35),(0x1649733451fa88fd77e,33,45),(0x100679dcc2025c7cad84,34,57),(0x313ca22376ab1c2e1e6,35,38),(0xaf618a64711622aec2,35,40),(0xa8a475c00f2942b394,35,41),(0x1dea38ac88df764574a,35,42),(0x129ece090666d60330ce,35,58),(0x5122b7c4c92a244fceca,36,53),(0x66e905e033ad7fbff0e,36,57),(0x5aae6d86d5179a42b1,38,51),(0x87f203e0bada010b6e,39,44),(0x34040476f1a78ca9d0,39,47),(0xe5166aac3b4d8f2d9f,39,58),(0xb50f2b53fd237e73f1,40,47),(0xb87402972a86f2e7b1,40,52),(0x14312b5e78d9320e26a,40,53),(0x529c9bfa40da6ffcc1,40,58),(0x174199587dee4f6298f,41,52),(0x97c29fd1b36ddfc7c,42,57),(0x5c30ed2fcce645f8f2,42,58),(0x3455b41d13d51ec2891,45,45),(0x3c4d891653a6f8e51d59,45,46),(0xce925afcd4362239efa,45,51),(0x3b92f4ab45dbd4a00eba,46,47),(0x7c3a1cae90bb6bf32f8,46,52),(0x2322ae5fb50d359a0f4c,46,57),(0x1517ef9a9e856087b11d,48,53),(0x740df50778267899dc8,50,53),(0x1e92e0412c357a7cf02a,51,51),(0x17a680ac31ca2ab71ddd,51,55),(0xddd4fef43e7e62032bc,51,56),(0x56cdbbf40fb1e09dcb2,52,52),(0x1454576de8ad4914e49a,52,55),(0x14df4acf870bb4ac1fb6,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1927 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1927

namespace W113Vega13.C00.N1928
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1928.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1dd2de02a6192db8,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12e020537053605320a24041f021d0219020e0f11]⟩,⟨2,0x27721e3db2a85da0,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02053705360a350a340a23041f060d140f]⟩,⟨2,0x6b125a11c4c3ac,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0x800c3074ac083a0,0x110211000111,[.raw 2 0x35f5fd5 21 0x537053605320a24041f021d0219020e0f11012e02]⟩,⟨2,0x10234b2d1d5fffc8,0x1001010100210,[.raw 2 0x1f777f7 8 0x137020136020304]⟩,⟨2,0x5e254bda48e1d8,0x110101011201,[.raw 2 0x35ddd7d 8 0x136020304013702]⟩,⟨2,0x35fa2d78f59f928,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12d020004013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1928.length) := [(0xb2f98f700d87b4f0,3,13),(0x288ef9eb85a3f850,3,29),(0x1f91b0f92364f8,3,40),(0x6afb0353057c68,3,41),(0xfe240aad6f651874,3,44),(0xbe4f33fbc16edf80,3,46),(0x63fa96cae56a0748,3,47),(0x385e1525a789fe90,3,49),(0xe7c64fb90feb0980,6,36),(0xa273a7d3e4464c0,13,13),(0xf436dcd1ca2d70,13,25),(0x1575e1dfeb0509a0,13,51),(0xc667286d5ccac07c,14,35),(0x611002775d3e6370,14,36),(0x9cd3641c1b801fa4,14,46),(0x18479e5bb264b494,15,35),(0x5fac195b8a4e358,16,35),(0x41a1048c043048ec,18,35),(0x23d97369226f5f58,18,44),(0x26bed819b2fa5aa8,20,35),(0x52cb15921c5f328c,23,35),(0x5e5a06036177c18,23,53),(0x2a65e83ad4302d48,24,46),(0x7997e75734ae7c0,24,48),(0xdeaec51f23882d0,24,49),(0x290e013c3401e20,24,50),(0x234d47dcd721600,25,25),(0xcfd198ec17108c8,25,31),(0x2023d55a5bd79e88,25,36),(0x14229486db784628,25,51),(0x1c1f278e6d966a28,25,52),(0x19934f6c39bf59e0,25,53),(0x27a1a5ab0e5f5ba0,31,31),(0x793cd3941adc5ba8,31,36),(0x137fd342e71f7058,31,43),(0x3e9fa016b09086a8,31,44),(0x4a1b556e1f5826c,31,51),(0xf83d4c8e745d4a0,31,55),(0x31a26fdffc3f7ee0,32,36),(0x2b6b92f78da7f4,32,44),(0x9c0dc022ee79114,32,46),(0x43d9ad9c2e3cc90,32,47),(0x71c80218840da38,32,49),(0xc5fe9f35ef268c0,32,51),(0x16c37748b13e8730,32,55),(0xb621ee9eaee89f54,33,35),(0x11aa305e12a659a8,33,36),(0x2241a2ba5e60b16,35,38),(0x7de97af28081a72,35,40),(0xf0ea9da5daa142,35,42),(0x5a2dd8cd1d733b24,36,43),(0x17bb5b0071f84615c,36,52),(0x2402268d464e41f3c,36,53),(0xa4832e13eacd2464,36,54),(0x10bccd992276734,39,43),(0x570c3009def874,39,44),(0x7ea50ccc33c7ae,39,53),(0x1911619c0f71e60,40,45),(0x19de5fe35fc39c,40,47),(0x36919d89c5a6a7e,40,52),(0x37ea7bc8a942c88,40,53),(0x1285503100a3a1f,41,53),(0x67451535862770e0,43,46),(0x32023019e92cd758,43,50),(0x1d235fa648cc8f88,43,55),(0xa91c35f4cfbd4254,44,44),(0xd770fa33ba8e34c,45,45),(0x54a13d914aee2618,45,46),(0x9daa01ad9e07450,45,51),(0x74c1a9b604b94d4,45,52),(0x38a12e6ffdfc36c5,46,53),(0x74c45d986c5780a,47,52),(0x5c708955b9ac9116,48,52),(0x36f26a7275ad3bc8,48,53),(0x2fe94dc77ef628c,49,55),(0x33168a198e82500c,50,53),(0x16c707efb79a6a50,50,54),(0x1919172315930a04,51,51),(0x26ca339285d45f30,52,52),(0x4320f58d02701e79,52,53),(0x23a307d403613753,53,53),(0x49e5b1ce0bf19162,53,55),(0x20b772d4a8a67800,54,55),(0x72d84c7340cf8be0,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1928 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1928

namespace W113Vega13.C00.N1932
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1932
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1932.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x68dc3,0x1001010211001,[.raw 2 0x1f77d7d 23 0x13802053505340a3105301e241e230420021e041b1913]⟩,⟨2,0x2b2a7,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053714240a23041f021d021b020e0f0f]⟩,⟨2,0x5bbf2,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,17892,0x1002010111100,[.raw 2 0x1ff755f 8 0x137020304013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1932.length) := [(58883,0,0),(0x1cbdd,0,1),(0x1cb7e,0,2),(0x1cb61,0,3),(0x1cba4,0,4),(0x1cb6a,0,5),(0x1cb78,0,6),(0x1cbdd,0,7),(0x1cb8a,0,8),(0x1cbc9,0,9),(0x1cb77,0,10),(0x1cb6d,0,11),(0x1cbc2,0,12),(58837,1,1),(0x1cbf7,1,2),(0x1cbe6,1,3),(0x1cbed,1,4),(0x1cb91,1,5),(0x1cb81,1,6),(0x1cb54,1,7),(0x1cbc3,1,8),(0x1cb4a,1,9),(0x1cbb2,1,10),(0x1cbba,1,11),(0x1cb67,1,12),(58900,2,2),(0x1cc03,2,3),(0x1cb9d,2,4),(0x1cb9f,2,5),(0x1cb9e,2,6),(0x1cb5b,2,7),(0x1cbd1,2,8),(0x1cb59,2,9),(0x1cbc3,2,10),(0x1cbc1,2,11),(0x1cb66,2,12),(58823,3,3),(0x1cb7e,3,4),(0x1cbb5,3,5),(0x1cbaf,3,6),(0x1cba5,3,7),(0x1cb91,3,8),(0x1cba8,3,9),(0x1cb95,3,10),(0x1cb9f,3,11),(0x1cb9c,3,12),(0x973d7,3,29),(0x5adf2,3,35),(0x10cfa24,3,36),(0x2b92b0,3,47),(0x1d81a7,3,53),(58798,4,4),(0x1cb88,4,5),(0x1cb88,4,6),(0x1cc05,4,7),(0x1cb90,4,8),(0x1cbfe,4,9),(0x1cb74,4,10),(0x1cb7a,4,11),(0x1cbfa,4,12),(58859,5,5),(0x1cbd4,5,6),(0x1cbb7,5,7),(0x1cbb1,5,8),(0x1cbc6,5,9),(0x1cbbc,5,10),(0x1cbc4,5,11),(0x1cbc4,5,12),(58851,6,6),(0x1cbb9,6,7),(0x1cbb7,6,8),(0x1cbac,6,9),(0x1cbc5,6,10),(0x1cbc1,6,11),(0x1cbb0,6,12),(58829,7,7),(0x1cba8,7,8),(0x1cba3,7,9),(0x1cbb0,7,10),(0x1cbac,7,11),(0x1cb9b,7,12),(0xe9afd,7,49),(58829,8,8),(0x1cb97,8,9),(0x1cbb1,8,10),(0x1cbab,8,11),(0x1cb9b,8,12),(58839,9,9),(0x1cba7,9,10),(0x1cba7,9,11),(0x1cbbc,9,12),(0x6ac1b,9,35),(58849,10,10),(0x1cbc0,10,11),(0x1cb9f,10,12),(58840,11,11),(0x1cb9f,11,12),(58830,12,12),(0x130c5a,13,35),(0xb152e,13,46),(4025,14,25),(60075,15,49),(4342,16,49),(44214,17,35),(0xdd888,20,35),(60046,23,35),(0x25caa,24,49),(0xb705b,24,53),(11834,25,40),(43554,25,49),(1235,26,40),(8674,29,29),(0x112a77,29,36),(0x1e4a0,29,45),(0x72b5a,29,46),(0x8fba9,29,48),(56968,29,51),(23062,29,56),(39362,31,32),(0x109ab5,31,47),(0x7d90e,31,48),(0x38c09,31,50),(0x22d0b,31,52),(0xf1c76,31,53),(0x235c3,32,36),(3429,32,39),(0x1d189,32,45),(0x5560c,32,46),(0x7f057,32,47),(0x20729,32,52),(0x3ef52,32,53),(0x13514a,33,35),(4063,33,40),(12613,33,47),(80760,35,38),(84011,35,39),(0x10cc98,35,45),(0xa385b,35,46),(0x14b362,35,52),(0x11c4ab,35,53),(0x556f4,36,43),(0x13ce5a,36,52),(0x49b3a,36,55),(4407,40,43),(18215,40,44),(42263,40,55),(0xbe1d6,43,45),(54088,43,46),(0x8635a,44,46),(0x137767,44,47),(0x7d897,44,49),(0x22b69b,44,53),(0x179eff,44,56),(0xeac14,45,47),(0x24432,45,49),(0xaa81e,45,51),(0x111c8b,45,53),(0xe4389,46,47),(0x7ddac,46,49),(0x2c77c,46,53),(0xc5a38,46,55),(0xfdaa8,47,48),(0xadd09,47,49),(0x1e383,47,52),(0x83819,47,53),(0x1bc165,48,52),(0x346613,48,55),(0x31284,49,52),(0x8bedd,49,53),(0xc5bfc,49,55),(0xdde96,50,50),(45262,50,55),(0x3de8c,51,56),(0xfa368,55,56),(0x187645,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3185b,![2,-1,0,1,2,-2,-1,-3,-2,-1,1,2,4]),(29475,![0,4,-3,4,1,0,1,-2,0,-2,4,-2,-1]),(0x2c610,![4,-1,0,-1,0,1,-1,0,1,0,1,-2,0])]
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
theorem conclusion : AffineWireTree.Solves t1932 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1932

namespace W113Vega13.C00.N1933
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1933
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1933.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,68945,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e0207040138020004]⟩,⟨2,0x3dc78,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12e020538053605320a24041f021d0219020e0f11]⟩,⟨2,11264,0x1001210111001,[.raw 2 0x1f7757d 10 0x12e0207020006013802]⟩,⟨2,49580,0x1001010111201,[.raw 2 0x1f7757d 8 0x136020304013802]⟩,⟨2,0x25b3a,0x1001010111200,[.raw 2 0x1f7757f 10 0x1370203040138020004]⟩,⟨2,97502,0x110201000110,[.raw 2 0x35fdfd7 10 0x13802012e0207020006]⟩,⟨2,49759,0x110101000210,[.raw 2 0x35ddff7 8 0x138020136020304]⟩,⟨2,0x34531,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,24908,0x1000210111100,[.raw 2 0x1ff755f 8 0x12c020704013002]⟩,⟨2,76246,0x110110201100,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1933.length) := [(24490,0,0),(50203,0,1),(48934,0,2),(47601,0,3),(48788,0,4),(48627,0,5),(47458,0,6),(47689,0,7),(48608,0,8),(49195,0,9),(50026,0,10),(48230,0,11),(49000,0,12),(0x72b7a,0,25),(13099,0,40),(0x516b6,0,47),(23519,1,1),(48139,1,2),(50218,1,3),(49701,1,4),(49073,1,5),(49347,1,6),(49354,1,7),(49218,1,8),(49130,1,9),(47697,1,10),(50181,1,11),(47977,1,12),(23491,2,2),(49976,2,3),(50172,2,4),(49544,2,5),(50396,2,6),(48123,2,7),(49692,2,8),(48524,2,9),(48614,2,10),(49260,2,11),(47310,2,12),(23415,3,3),(47893,3,4),(48404,3,5),(47699,3,6),(48362,3,7),(48364,3,8),(49775,3,9),(48901,3,10),(47975,3,11),(49885,3,12),(0xa155f,3,13),(0x54760,3,25),(0x19ac28,3,35),(0xf7c7d6,3,36),(0x286d9a,3,46),(0x2f1e1e,3,47),(0x2746ea,3,51),(0xa5d90,3,53),(23872,4,4),(48318,4,5),(47802,4,6),(49205,4,7),(48294,4,8),(48572,4,9),(49276,4,10),(48072,4,11),(50186,4,12),(24232,5,5),(48110,5,6),(49211,5,7),(48396,5,8),(49026,5,9),(49306,5,10),(48957,5,11),(49225,5,12),(23984,6,6),(49553,6,7),(48080,6,8),(49756,6,9),(48910,6,10),(49216,6,11),(49280,6,12),(0xbdeea,6,35),(0xba152,6,52),(23988,7,7),(49170,7,8),(49188,7,9),(48637,7,10),(48405,7,11),(48407,7,12),(0x95cba,7,55),(24184,8,8),(49003,8,9),(49272,8,10),(48919,8,11),(49168,8,12),(23371,9,9),(49900,9,10),(47826,9,11),(49437,9,12),(0x720b6,9,47),(23118,10,10),(48792,10,11),(49420,10,12),(0x17c848,10,35),(23380,11,11),(50432,11,12),(23234,12,12),(0x6ae3b,13,35),(0x54fc4,13,46),(0x9b569,14,46),(0x4da85,14,47),(0x63a0d,16,35),(0x1c5b5,17,35),(0x67580,20,35),(5155,21,52),(7348,22,40),(8167,22,43),(19461,22,51),(72489,22,52),(0x22174,22,55),(0x28b0e,23,35),(12166,25,25),(75336,25,29),(0x1521ae,26,35),(16816,28,52),(5252,29,40),(29484,31,43),(0x1ee44,31,50),(62922,31,56),(34200,32,34),(0xe199d,32,36),(88586,32,46),(0x1e125,32,51),(0xe8742,33,35),(0xb8a9a,33,46),(0x253c3,33,51),(21840,33,53),(0x3b9c0,34,55),(0x26dec,35,38),(0x5231d,35,45),(0x14df53,35,53),(40534,36,48),(0x11854b,36,56),(16471,40,43),(19851,40,44),(47476,40,46),(44391,40,47),(30242,40,54),(0x1b31d2,43,48),(0x17cbe0,44,46),(0x142285,44,51),(0x39732,44,53),(0xe1b01,45,46),(0x131323,46,46),(0x3f2e3f,46,55),(0x8c5ed,47,48),(72964,47,51),(0xbbc19,47,52),(82791,48,52),(96061,49,51),(93538,50,50),(0x264f6,50,55),(0x30829,51,54),(0xdfa4f,51,55),(0x6f9be,55,55),(64875,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(80748,![1,-1,0,-2,-3,3,-1,3,3,1,1,-3,-4]),(519,![3,-17,17,-10,-1,-9,-25,10,-9,40,-21,31,-8]),(824,![40,5,-7,-3,9,1,-27,-18,1,0,11,-5,3]),(579,![26,-20,11,10,-10,4,8,18,4,-11,-40,-16,37]),(346,![21,-35,-36,40,31,15,27,-1,15,-1,-14,26,-37]),(442,![14,-12,19,27,-14,-15,-10,39,-15,-28,40,22,-1])]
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
theorem conclusion : AffineWireTree.Solves t1933 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1933

namespace W113Vega13.C00.N1937
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1937
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1937.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1f9b3,0x1000210111100,[.raw 2 0x1ff755f 8 0x12c020704013002]⟩,⟨2,0x33bf1,0x1002010111100,[.raw 2 0x1ff755f 6 0x13902013002]⟩,⟨2,0x38428,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,90196,0x1001100112000,[.raw 2 0x1f5f5ff 6 0x12e02013a02]⟩,⟨2,0x20953,0x110011002111,[.raw 2 0x35f5fd5 6 0x13a02012e02]⟩,⟨2,89474,0x100101211001,[.raw 2 0x37ddd7d 10 0x1380206040131020704]⟩,⟨2,12278,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12d020004013202]⟩,⟨2,0x19155,0x110110201100,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1937.length) := [(6729,0,0),(12346,0,1),(12798,0,2),(13617,0,3),(12811,0,4),(12722,0,5),(13042,0,6),(13210,0,7),(12766,0,8),(12234,0,9),(12395,0,10),(13007,0,11),(12935,0,12),(6792,1,1),(13374,1,2),(12553,1,3),(12449,1,4),(13008,1,5),(12342,1,6),(13092,1,7),(12918,1,8),(13250,1,9),(12765,1,10),(11719,1,11),(12783,1,12),(7126,2,2),(13541,2,3),(12161,2,4),(12418,2,5),(12190,2,6),(13313,2,7),(12302,2,8),(12918,2,9),(12076,2,10),(11820,2,11),(14090,2,12),(7152,3,3),(12440,3,4),(12633,3,5),(12845,3,6),(13706,3,7),(12657,3,8),(11977,3,9),(11893,3,10),(12469,3,11),(13369,3,12),(6566,4,4),(12794,4,5),(13133,4,6),(12329,4,7),(12866,4,8),(12779,4,9),(13168,4,10),(13602,4,11),(12452,4,12),(0xc5607,4,46),(0x4a3619,4,55),(6695,5,5),(12998,5,6),(13199,5,7),(13431,5,8),(12658,5,9),(12992,5,10),(12347,5,11),(11644,5,12),(6571,6,6),(12750,6,7),(13076,6,8),(12494,6,9),(12905,6,10),(13259,6,11),(12261,6,12),(6979,7,7),(13216,7,8),(12302,7,9),(12240,7,10),(11686,7,11),(12379,7,12),(0x221853,7,44),(0x1437d7,7,55),(6745,8,8),(12572,8,9),(12979,8,10),(12432,8,11),(11531,8,12),(6756,9,9),(13211,9,10),(12709,9,11),(13125,9,12),(6702,10,10),(13158,10,11),(12281,10,12),(7332,11,11),(13187,11,12),(7653,12,12),(0x2529a4,12,35),(2245,13,47),(0x5eaa9,13,55),(0x418de,13,56),(0xb7a77,14,35),(46480,14,44),(0x24c08,14,47),(0x1d0db,21,35),(0x1f2df,21,47),(0x2d06c,22,35),(0x7ec3a,22,36),(0x30b18,22,43),(0x29e9d,22,44),(18223,22,45),(0x3bd7d,22,58),(0xa1c64,23,35),(0x49489,24,35),(0x2a28b,24,47),(37994,25,25),(50141,25,29),(8198,25,33),(0x1f3c2,25,35),(0x20fac,25,45),(20474,25,47),(52436,25,49),(0x42702,25,58),(0x6378e,26,35),(86065,26,47),(11118,29,35),(0x62ead,29,55),(14947,31,47),(5556,32,40),(0x1fb5c,32,46),(26578,32,50),(0x50621,32,53),(0x2a886,32,55),(0x41249,32,56),(0x16cf74,33,35),(0x4c8de,33,47),(0x42c30,33,53),(98467,35,36),(0x6e62b,35,53),(0x783fa,35,54),(0x6caff,36,46),(0x5864c,36,55),(279,39,44),(42775,40,43),(15340,40,44),(1179,40,52),(0x1accc5,43,46),(5060,43,55),(0x5d74f,43,56),(0x11df2b,44,47),(0xccd56,44,51),(0x191100,44,53),(0x608bb,46,54),(0x108b11,47,47),(0x71ae7,47,49),(0x1326b2,47,57),(0xfb093,49,50),(0x56833,49,52),(0x983a7,49,53),(0x1d168,49,55),(0x50322,49,56),(0x206125,50,58),(0xbe7c5,51,57),(0x3516e,51,58),(71901,52,56),(0x3736b,53,56),(0x13c0b5,53,57),(0x10b9df,53,58),(0x1decd,54,55),(0x4f292,55,58),(0x5e15e,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(478,![6,-18,3,5,7,-23,0,-22,-23,1,-3,34,40]),(1287,![20,0,26,40,-14,-4,-3,28,-4,-19,-26,-19,17]),(0x22e0d,![2,0,-1,1,2,-2,2,-1,-2,-2,-1,0,4]),(28021,![0,1,-3,-2,2,-2,-1,-3,-2,4,1,3,0]),(664,![20,-32,-40,11,19,13,26,2,19,-28,3,31,-39])]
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
theorem conclusion : AffineWireTree.Solves t1937 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1937

namespace W113Vega13.C00.N1938
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1938
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1938.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x44e12e70f39a1e70,0x1001010112100,[.raw 2 0x1f775df 6 0x13902013702]⟩,⟨2,0x51a5d7a73275f988,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0x490e5d6a244bc27c,0x1000210111100,[.raw 2 0x1ff755f 8 0x12c020704013002]⟩,⟨2,0x1e56c3f972b1e85c,0x1002010111100,[.raw 2 0x1ff755f 6 0x13902013002]⟩,⟨2,0x306a6ffa1e785de8,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b02053a0a370532052f04190415020e0f0f]⟩,⟨2,0x39e0901eb84fe56c,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13a02012a01290128012701261421461f141a01af11]⟩,⟨2,0x12bc6399bdf1b54c,0x1001210110000,[.raw 2 0x1f775ff 10 0x13a0207040137020204]⟩,⟨2,0x4353b5e98af86b8,0x110101001012,[.raw 2 0x35ddf77 6 0x13702013602]⟩,⟨2,0x813d5c0f96def4c,0x110201001111,[.raw 2 0x35fdf55 10 0x137020204013a020704]⟩,⟨2,0x2726e8966dbc64f4,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013a02]⟩,⟨2,0x44c4bb15e080790,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12d020004013202]⟩,⟨2,0xa3492d7aab1cf08,0x110110201100,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1938.length) := [(0x115276721321b8c754,4,55),(0x5942058ea1608b48,7,28),(0x118ce3b420757f0,13,13),(0xaf4402b66686750,13,14),(0x8b2544f3cf6da49e,13,47),(0x9186ea17204e05b8,13,51),(0x129357199161da58,13,53),(0x3f0f3e789775bf88,14,35),(0x3867fed3671c7210,14,43),(0x567edd57d9213ac0,14,52),(0xa8a08f39e4b4da60,15,35),(0x6365266fd30ab6d0,15,57),(0x79f0d1c4350cdda8,16,35),(0x2dc28203838cfc00,17,35),(0x3038d90de5eaad28,21,25),(0x6976fc838e14d1bc,21,58),(0x1bd38cf6e1840428,22,31),(0x583877cb1ec16168,22,36),(0x150bfbfecf8aee3c,22,49),(0xdefc88f10296840,22,50),(0x11837c7b5d83a060,23,25),(0x26d16374d94c7698,23,36),(0x2b8e3a3a10b462fa,23,47),(0x126a8bf00d6e16ed0,24,35),(0x3699d4a2e2a6ca46,24,47),(0x99ba30b36bd2230c,24,50),(0xa02c107ba9ff46f8,24,57),(0xd689a143f0e39050,24,58),(0x1e2cbb29ab425920,25,25),(0xa7bda0284a4cdab0,25,44),(0x80a780842a847b1c,25,47),(0x139ee050844d1b4e0,26,35),(0x12487950d6fac8c30,27,35),(0x25c8f5ee4f24c508,27,50),(0xcbd65edd25a754f0,27,58),(0x2f196e7481787326,29,47),(0x5342189e8cdd94f0,29,55),(0x79fdc3f5ae000804,29,58),(0x16185d58173199d50,31,31),(0xbe39e4287eff6918,31,49),(0x626e5c0f6d3863e2,32,47),(0x150bfbfecf8aee3c,32,51),(0x2e07a8bf102245cc,32,53),(0xb920c2cdf4a704b8,32,55),(0x8c6093aaf4cda79c,32,58),(0x41cf766d6ba85e098,33,35),(0x229645f517809048,33,51),(0x23fd5401b86046ac0,33,58),(0x11c064bae1439d0c,35,39),(0x1b47ecdbdacc2efc,35,40),(0x4fda93f7d2c59d8,35,41),(0x1f1632a81da0a328,35,42),(0x1cb78161e328f6c6c,36,55),(0x2397eca39090020,38,58),(0xce7af4eb945cbc,39,43),(0x6f9316880863fb6,39,49),(0x6337fa7963f34a4,39,54),(0xb169237173f11f8,40,43),(0x16fe5ac73e6971f0,40,44),(0x1eab3e2d54c347de,43,51),(0xc7d19beace213556,43,55),(0x2c80cb87d5be58ea,43,56),(0x16b48814c6d852001,44,47),(0x2de80d20d080f5b88,44,51),(0x3bd9d5347f381e83a,44,53),(0x3fc19b68fe2a342f,45,47),(0x131168dc6447ad457,46,47),(0x9624f92019cb67d4,46,54),(0x56876533d8dffb2,47,47),(0x941f5f5744297530,47,57),(0x138931ec6a06bb69,47,58),(0x2af91c745ac0c01a,49,50),(0x3515404187c4270c,49,55),(0x6fe0a353eba1ddde,51,56),(0x1876db07eec9ec246,51,57),(0xf1ae7203c0e46a70,52,52),(0x104fccddaa1d47f32,52,56),(0xf4f01cc0cd8f1a20,53,57),(0xa38ef62a95aa289e,54,55),(0x13142142a40649aae,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1938 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1938

namespace W113Vega13.C00.N1939
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1939
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1939.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xa770786f951d0e76,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e0207040139020204]⟩,⟨2,0x107bcbce5a796f4ce,0x1000210111100,[.raw 2 0x1ff755f 8 0x12c020704013002]⟩,⟨2,0x21247b9b906ce044e,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0x1925a1c2e5f290440,0x100100211100,[.raw 2 0x37dfd5f 24 0x12b024b391937322f01290228022728191416321501e113]⟩,⟨2,0x4540e0e63e9fe1e76,0x1001010111102,[.raw 2 0x1f7755f 8 0x136020304013902]⟩,⟨2,0x10b7a14ca104a3902,0x110211000111,[.raw 2 0x35f5fd5 27 0x14391436053505340a310a2404200c1f021b020d28072817012e02]⟩,⟨2,0x38e4fa4c816f37f46,0x1001200111000,[.raw 2 0x1f7f57f 27 0x12e0214391436053505340a310a2404200c1f021b020d28072817]⟩,⟨2,0x103ab1c4157b7a746,0x110201000111,[.raw 2 0x35fdfd5 10 0x139020204012e020704]⟩,⟨2,0x10312df2e4d49d2c2,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0xe70a251ce545cc7a,0x110101001012,[.raw 2 0x35ddf77 6 0x13702013602]⟩,⟨2,0x613d89a9e3953930,0x111211000011,[.raw 2 0x3575ff5 8 0x130020704012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1939.length) := [(0x218e030afc6ea2a5d0,3,13),(0xadbc6c4791701912,3,40),(0x16e64cbd2be1354bd4,3,43),(0x88bc7e883768eda81e,3,44),(0x334d86c486e062a9ac,3,53),(0x15f64791c8dfff4adc,3,56),(0x73859e8cf4176f1c8,6,25),(0x852bccb926a91eecc,7,49),(0x13d1c6e4f11568780,13,13),(0x2b3dbe79c4b48a2a4,13,45),(0x8c752a5cf5ee4d2e8,13,46),(0x100df5748cf6a7e26,13,51),(0x486741150119865c2,13,56),(0x8d43b4ade1a601c0a,14,43),(0xf2b0c2c06744fe56,14,44),(0x14dff779b439e6f52,14,47),(0xe34536a52de11036,14,49),(0x725e6882a64f2499e,14,53),(0x1c3b352414a13f5b4,15,35),(0x734950c9e487a9e0,17,43),(0x255bcb3f57ae4e73c,18,44),(0x5491d5db00f9e1500,18,47),(0x3397026a376327502,18,54),(0x1b3561c921c615230,20,35),(0xc3f39621c4620348,21,35),(0x560e9eca83c3abc7e,21,47),(0xf0e46aabe2ee5eac,22,47),(0x1c8b9c1b7e8c6f648,22,54),(0x169a3c8cf0404eac,23,35),(0x4b2848139b2486bd0,24,24),(0xf96e07639f8236d4,24,32),(0x6989a93886683f570,24,35),(0x4991c4e94efb3e42,24,38),(0x26f220860a5e6884,24,39),(0xdc61d432e4a1ba38,25,28),(0x3488c893e1925504,25,33),(0x4ad2cd96714d944e,25,44),(0x3bfa7e7d1731dad2,25,45),(0x1eeb4d367d9a3ddf6,25,49),(0x35a35048eee9e3626,25,55),(0x2dc8d332732d53f560,26,35),(0xf17fb192c480684c,26,53),(0x9922c5c3f496653a8,31,31),(0x17db1e1eb8a6baab60,31,35),(0x161f0e24769c648,32,39),(0xb1f33705e88d58c52,32,46),(0x3d74935338258c32,32,50),(0x5164063250bfd0a4a,32,53),(0x2f0531ec3fc3b23d6,32,56),(0x9eb0867476399032c,32,57),(0x13d9ed7243a02dec78,33,35),(0x13a7364dd2c0135264,33,47),(0x49d866c0b106ff720,33,53),(0x1514b8019b958979c,33,56),(0xc961ef95b49311dd4,33,57),(0x476dd553312cd713c,35,38),(0x11e8228cd3dac31c0,35,42),(0xaf8872b2396c7af5,39,47),(0x4dddba800697b0f,40,45),(0x63075cc8a084c83c,40,47),(0xb28259e9e1ce9,40,52),(0x746341dde4952cd,42,47),(0xa0903c107d9af63d9,43,43),(0x6a1fb53473de5945f,44,44),(0x154ada8ce2e885e2,44,45),(0xb71a1595b4bb9b978,44,51),(0xd99be1568840ef4d1,44,53),(0xfa0facf2d2b5f2e4,45,49),(0x55cb8cd1fdc1628ab,45,53),(0x1e96bffa45e2cbb2d,46,52),(0x1b7de51a1a3823ad8,46,54),(0x1b246b0a53a9f6bab,47,51),(0xbd75e41801309320e,48,52),(0xbf9b0be9010e3485,49,54),(0x5e670e528e9a2992e,52,56),(0x17b1806b2082c6dd1d,52,57),(0x745938a84e3db9b29,53,54),(0x6541909ad50139db6,54,55),(0x1b5ce465445cb099b7,54,57)]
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
theorem conclusion : AffineWireTree.Solves t1939 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1939

namespace W113Vega13.C00.N1941
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1941
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1941.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x49b5d,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0x521e8,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201380137013606]⟩,⟨2,58682,0x1001010110102,[.raw 2 0x1f775df 6 0x13602013702]⟩,⟨2,0x1b5d2,0x1001010110201,[.raw 2 0x1f775fd 10 0x1360201380137012b06]⟩,⟨2,0x2e9ef,0x110201001110,[.raw 2 0x35fdf57 14 0x1380137012b0601390136013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1941.length) := [(21490,0,0),(42135,0,1),(41629,0,2),(42115,0,3),(43109,0,4),(42722,0,5),(42725,0,6),(42376,0,7),(42740,0,8),(42723,0,9),(42927,0,10),(42573,0,11),(42229,0,12),(21463,1,1),(43318,1,2),(42858,1,3),(42026,1,4),(42389,1,5),(42412,1,6),(42655,1,7),(42337,1,8),(42390,1,9),(42208,1,10),(42430,1,11),(42910,1,12),(21934,2,2),(43078,2,3),(41586,2,4),(42320,2,5),(42426,2,6),(42655,2,7),(42180,2,8),(42032,2,9),(42024,2,10),(42274,2,11),(43250,2,12),(21401,3,3),(42106,3,4),(42448,3,5),(42536,3,6),(42589,3,7),(42418,3,8),(42260,3,9),(42338,3,10),(42426,3,11),(42856,3,12),(0xa4198,3,14),(0x4cc444,3,34),(0x38700,3,49),(0x52374,3,50),(0x89788,3,51),(0x23eb78,3,57),(21609,4,4),(42738,4,5),(42688,4,6),(42357,4,7),(42790,4,8),(42814,4,9),(42932,4,10),(42636,4,11),(42114,4,12),(21300,5,5),(42527,5,6),(42550,5,7),(42621,5,8),(42669,5,9),(42615,5,10),(42589,5,11),(42355,5,12),(21231,6,6),(42601,6,7),(42569,6,8),(42694,6,9),(42550,6,10),(42676,6,11),(42380,6,12),(21261,7,7),(42522,7,8),(42393,7,9),(42529,7,10),(42457,7,11),(42673,7,12),(21324,8,8),(42649,8,9),(42665,8,10),(42593,8,11),(42365,8,12),(21284,9,9),(42778,9,10),(42490,9,11),(42398,9,12),(21364,10,10),(42682,10,11),(42248,10,12),(21257,11,11),(42564,11,12),(14348,11,47),(21369,12,12),(8929,13,57),(16374,14,24),(71026,14,26),(0x2e7c7,22,49),(0x2c767,22,54),(0x55631,24,35),(8746,24,40),(0x3ade4,24,48),(0x3ed7b,24,50),(0xa4f52,25,35),(8050,25,40),(0x2bf03,25,48),(52399,25,49),(0x1d534,25,50),(15403,26,40),(0x1026d6,29,35),(12383,29,40),(0x75463,29,43),(0x336d1,29,46),(0x3b8fc,29,52),(0x540d4,29,55),(7460,31,35),(2115,31,40),(0x8b786,31,48),(0x49211,31,50),(0xb494a,32,34),(0x5839e,32,35),(0x59590,32,48),(592,32,50),(0xa1094,32,57),(0x1a084,33,34),(0x103e77,33,35),(0x73108,33,46),(0x5838d,33,48),(0x3597f,33,51),(0x193e7,33,53),(0x65e23,33,57),(0x10b43a,34,54),(0x20cbc,35,43),(0x1aafdc,35,44),(0x8971e,35,49),(0x3ee09b,35,56),(0x3760d,35,57),(28555,40,47),(6402,40,54),(0x58ccf,43,43),(0x115492,43,47),(0x687f6,43,51),(0xa0eb7,43,55),(0x78078,44,46),(17014,44,49),(0x2a074,44,51),(0x17c34b,44,53),(0x6ca1e,44,55),(78540,44,57),(0xe2c10,45,57),(0x106890,46,47),(0x1db1e2,46,54),(0x548fc,46,56),(96185,47,52),(0x68f96,47,53),(0x12f872,47,55),(0x70a74,47,57),(0x44c22,48,54),(0x15ea2d,48,56),(0x911fc,49,56),(0x72eb8,50,54),(0x11ddf3,50,56),(0x4df1c,52,52),(88646,52,55),(0x684c8,53,56),(0x50685,54,54),(0xb19fb,54,57),(0x8df65,55,56),(0x5e929,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(84712,![0,2,0,-1,-3,3,0,2,3,1,-1,-4,-4]),(1003,![24,-40,15,6,-26,0,24,7,11,11,5,-6,22]),(84,![32,-9,31,21,11,-16,-40,28,-5,40,-26,34,-32]),(1532,![24,-22,-40,-17,28,8,5,-5,10,13,16,5,-18])]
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
theorem conclusion : AffineWireTree.Solves t1941 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1941

namespace W113Vega13.C00.N1942
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1942
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1942.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x25da7b46fd7059a70c,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e0207040139022404]⟩,⟨2,0x580d84609a021847da,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0x3b50a92a96b13b85be,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020139020704]⟩,⟨2,0x1aa0a74eb542c7510,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e0201390224020706]⟩,⟨2,0x6df991afca45aa9bb8,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201380137013606]⟩,⟨2,0xa0462891e060bc8fe8,0x110201000111,[.raw 2 0x35fdfd5 10 0x139022404012e020704]⟩,⟨2,0x29c119c7deabd96456,0x1001010110201,[.raw 2 0x1f775fd 10 0x1360201380137012b06]⟩,⟨2,0x11cf75d9f8a70e00c4,0x110211000111,[.raw 2 0x35f5fd5 10 0x1390224020706012e02]⟩,⟨2,0xc0b9cf1506beade92,0x1001010110102,[.raw 2 0x1f775df 6 0x13602013702]⟩,⟨2,0x34a554520755c7d20,0x112011000111,[.raw 2 0x35f5fd5 8 0x139020704012e02]⟩,⟨2,0x4b6a4b7e380ab3b1c4,0x110110201100,[.raw 2 0x35d7f5f 25 0x132020f390a370531052e142c0a23021d0e190212020d2315]⟩,⟨2,0x13c97d2e8d62d654ec,0x110101001210,[.raw 2 0x35ddf77 10 0x1380137012b06013602]⟩,⟨2,0xcfdfa3581a1c23b12,0x1001001210011,[.raw 2 0x1f7ddf5 25 0xf390a370531052e142c0a23021d0e190212020d2315013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1942.length) := [(0x47a2af0a142506cd72,3,40),(0x4d7e41b71d098290a84,3,53),(0x1ad7c6caa94f3247d3e,7,57),(0x179280f63c10b4afa0,13,13),(0xcf0d20649e6fe14a3c,13,43),(0xcca8b29adb1eb94b98,13,44),(0x4c11a1baffeb94d5d6,13,51),(0x9712fea7b5d4b848b0,13,55),(0x9c3aedc514fc2891f0,15,47),(0x189897434aa4b86b02,17,47),(0x9eb81e29f52112c770,18,47),(0xdcf82f8fff40f0120,22,22),(0x1fe0c2f336412f4bc0,22,35),(0x6b8024d5cd1eaefd7c,22,49),(0x99e1f61871dce428c4,24,35),(0x3e2cdd84fd037bd220,24,46),(0xd2b0d206577490e0e8,24,50),(0x3edac1c1a708e57792,24,52),(0x60eeb04a469ae07030,25,25),(0x5efad01af1f70c7744,25,35),(0x38a989956ed92bf52c,25,47),(0x3044632b4ea374ef60,25,49),(0x1a72c3b54423923110a,25,55),(0xa2d94cefa811885d66,25,57),(0xca703d5fda414da078,26,35),(0x380894b6f8ec709a24,26,47),(0x50385bc66cf125ace8,29,34),(0x537349f4826090ecc2,29,43),(0x2078df77ffdab6e14c,29,55),(0x1147c866ec6276e3100,31,35),(0xb9412db419174543d8,31,49),(0xe9907730b523cd6fa4,31,50),(0xefd13fe3e0e1dec8e2,31,55),(0x2811c636328bf779090,32,34),(0xed7c359b7ff448a404,32,36),(0xc1191e2a885a5c7186,32,46),(0x7678e9850cc0f528c0,32,52),(0xfb00101f811137ec96,32,55),(0x1097ef1c71407cc2f9c,33,34),(0xc5ba8f8156ab014df0,33,35),(0x40d339a4a8645e7adc,33,46),(0x15436e3d33b650e7b92,33,55),(0x763fe7d2e841fb58de,34,44),(0x18200862615dd951942,34,54),(0x42e0a5204e74afa4d34,34,57),(0x3b212eba6916f8df65c,35,36),(0x10a97fad0972019677c,35,44),(0x362546e398bb68b2d62,35,56),(0x19dc95115d41f62aee,38,47),(0x96e474071d2108a7f,38,52),(0x10e387f23f0641112c,39,56),(0x3d3ee94f66e7ed79,40,40),(0x20b884052c59b7788,40,52),(0x75be69d5dcacab4e4,40,57),(0x2b5b9c95e73d46cd2de,43,44),(0xa2a44931892f237cd1,43,47),(0x14877483b8725eaec0a,43,51),(0x9ab070d122f3267309,43,52),(0x46ccc360135908a383,43,53),(0x1796ff5a6fa23dd0479,44,45),(0xf87dd1ce181eb03dd3,44,47),(0x1260479201508fad273,44,51),(0x29c719557a2fb036169,44,53),(0x7c8162fe11bf94806,46,52),(0x1b2dca14be3023ed010,46,54),(0x41b6e4e1d85ea1dba5,46,56),(0x15c413df6002a071456,48,57),(0x2710599f3ef7a682de,49,54),(0x89106bf4d1d0f84bfb,50,50),(0x1070fb0b0598423544b,50,56),(0x1212aa83a33e8258eb5,50,57),(0x128cb95f65831076f8d,51,51),(0x26b3b135a84e1c132ad,51,57),(0x1c7e727fb93a07f3b79,52,57),(0x285f8be6b1cf5d23a4,53,53),(0x17fe58c344bd2f8620a,53,57),(0xe3e29bce467f71065a,54,55),(0x99bd77013379ac9a87,55,56),(0x1b4860ff2e03e05151,55,57)]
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
theorem conclusion : AffineWireTree.Solves t1942 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1942

namespace W113Vega13.C00.N1945
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1945
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1945.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5bf1702c8197319da74114e,0x1000200111100,[.raw 2 0x1fff55f 21 0x12c02053705360532021d041b0219020d0a070f11]⟩,⟨2,0x28befee1a8d0a4b4c29d901a,0x1002010111100,[.raw 2 0x1ff755f 6 0x13802013002]⟩,⟨2,0x1aa789e66772cb554294c982,0x2000100111100,[.raw 2 0x3fdf55f 17 0x12c020537053605320219040e040d0f0d]⟩,⟨2,0x3000cd6a968f4f25691917a4,0x200100111100,[.raw 2 0x3fdf55f 17 0x12b020537053605320219040e040d0f0d]⟩,⟨2,0x10b84353f42702eeadcd3984,0x1001010112100,[.raw 2 0x1f775df 8 0x138020136020004]⟩,⟨2,0x3b3316aaf7d83a3d175f4f4,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b02233723361e32142f1e241423021f061d14192415100d6e17]⟩,⟨2,0x116dba00b0226f820b4b309e,0x1000100211100,[.raw 2 0x1fdfd5f 23 0x12c020537053605321e23021d041b0219020d0a070f13]⟩,⟨2,0x11760f20176a2d5252fae18c,0x1001001210011,[.raw 2 0x1f7ddf5 21 0x537052d052c0a230221021d0419020e0f11013202]⟩,⟨2,0xcbb02cb105f216dadde8c6c,0x110110201100,[.raw 2 0x35d7f5f 21 0x132020537052d052c0a230221021d0419020e0f11]⟩,⟨2,0x6b6dfa75c468da985ddc7de,0x110101002010,[.raw 2 0x35ddff7 8 0x136020138020004]⟩,⟨2,0x1d51aea7cf83edb5707715b0,0x110101002011,[.raw 2 0x35ddff5 8 0x136020004013802]⟩,⟨2,0x303e9120fd623464f9f84b8,0x1011011200011,[.raw 2 0x1d75ff5 27 0x233723361e32142f1e241423021f061d14192415100d6e17012b02]⟩,⟨2,0x5691ccdb74f4d3c4177caa2,0x111011200011,[.raw 2 0x3575ff5 23 0x537053605321e23021d041b0219020d0a070f13012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1945.length) := [(0x47f79892d217d246e52f442,0,40),(0xf3b43a7087c67deaa6e0816,4,40),(0x872c3ee78917cbc475ef7c4,13,13),(0xcd209daca9d225534b591be,13,47),(0x581e1fbf430f8d830edc7190,13,51),(0x394fe6107fc0577797f4d168,13,54),(0x18bcf465957d7282ee8a0374,14,14),(0x1649fa5ac1d191d09e24ead4,14,31),(0x35ee03a262abdabcc4afe0a4,14,55),(0x20f4be9b0e813533edf09aba,15,54),(0x50795aadc1e9f013eb889984,15,55),(0xb634216bda803d5b8208c08,16,32),(0x17b71816b27ac936235c43e,16,56),(0x2fa793a7cda8aeeecb79166,17,44),(0x8a58e4c011038fc419e50b0,18,43),(0x12e669483377b8633fd3b98,19,35),(0x1eebe1c49670274da6601da,20,49),(0x7101ea50a69061c862946e4,21,21),(0x123b9382dec0203961b657ac,21,25),(0x4060ec4017385007bdcb700,21,27),(0x27830fed1c39e0f7a3cb03bc,21,31),(0x15e62b496b70b6d603960866,21,55),(0x4caecaf8273b54ee3ac7990,22,25),(0x225f5f23aeda683a430cfd82,22,43),(0x9e05d7abe77c86940c043dc,24,49),(0x359fb07609c8085d2458274c,24,50),(0x1a3be2cab1e3964b8ced17ee,24,54),(0x2854d03ed6b681aa7740509e,24,55),(0x1c01ce225969d872338e26d8,25,25),(0x76bab77ed91884388cfc588,25,28),(0x2b5a4aad1ca57028ff1fcc00,25,29),(0x31a25f18cfde7491ea42887c,25,33),(0x159169cdb9d3876c263e122a,25,45),(0x609af63dc49bb89881a0179a,25,54),(0x648db47a5d6b0cdde1fdaf7e,25,55),(0x7738c1edb97e5e0dd8232284,26,35),(0x252f80770e282a0d30eae02c,26,44),(0x205f6c257fb60162a2e1e05e,26,51),(0xb57a36814bc82214349cee4,26,53),(0x1af29c194e865188ff97169a,26,55),(0x3315d042f6ad898adb842c,27,50),(0x2fd9e067267f8aea5c8ffb10,27,54),(0x1a30039cb0bca989da93020a,27,55),(0x5f43914f7f680bff44f3f588,28,36),(0xd099e24807b5770225f5ae6,28,43),(0x1d68e15929dceee33de11a78,29,29),(0xb72f24807adf396bef6c4d8,29,32),(0x3e2201d11c7d49cfaa8a3a8,29,40),(0x17978e0056a4f18dae6ed2a,29,41),(0x3a20095c85a88ee2bfb23bc,30,32),(0x926407aa25250249b502032,30,49),(0xd9bcb93a330dd38b9825e50,31,31),(0x82137f7c5944905941ccf10,31,32),(0xe8d69ebb66b7c5bd87de06,31,42),(0x115a1abf5d07d513fa042684,32,34),(0x3da5c24e2ce609dffd0f5738,32,36),(0x25350be3737e4dbef986862,32,42),(0x86d3608c36847da2bab4294,32,43),(0x226f16259df3d18bced68258,32,55),(0xf373ffd715f8eff9d880edb8,33,35),(0x3a48c9c2fa07573ae50fedc,33,40),(0x455a158181281f1698d28f0e,33,44),(0x35566c82040aa94185bfc4b4,33,51),(0xd391f734fac8d47af3cba50a,33,54),(0x470532ca6b03f154c555927c,33,55),(0x91ba49a9002de1eb16e08a8,35,38),(0x55bcebacae271ab8927d038,35,41),(0x1ad9b83d13124197b3317a4,38,54),(0x274302b9f1b392e650a29c3,39,43),(0x1f91cab046f964ac3f57f1e,39,44),(0x8d8f032bd9753c42fc1b7a9,39,56),(0x12c8395cac8815120302f74,40,43),(0xd9e050da7005c3808c90fbb,40,56),(0x3f20a6729e8990a5ea7262,41,47),(0x41046b5db1326df02f6666e,41,54),(0x20f31fc744c1796aa7ecdab,42,49),(0x6347ba64517d303338a02141,47,47),(0x432cabe779671b279f042a84,50,50),(0x71994d8dedb58b5fe1ce5cb,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1945 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1945

namespace W113Vega13.C00.N1946
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1946
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1946.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x8b4321091f10,0x1001210111000,[.raw 2 0x1f7757f 25 0x53805370536052f052b02190618020d0a070f130138020204]⟩,⟨2,0x50bfb45d6b90,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x9c4d1f6ac170,0x2000100111100,[.raw 2 0x3fdf55f 17 0x12c020537053605320219040e040d0f0d]⟩,⟨2,0xbdb2a7a1260c,0x200100111100,[.raw 2 0x3fdf55f 17 0x12b020537053605320219040e040d0f0d]⟩,⟨2,0x5c6a7a605fa4,0x110201000111,[.raw 2 0x35fdfd5 25 0x138020204053805370536052f052b02190618020d0a070f13]⟩,⟨2,0x1170bd2731c84,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x60def1aefe12,0x1211011000011,[.raw 2 0x1d75ff5 17 0x537053605320219040e040d0f0d012b02]⟩,⟨2,0xfd71edff6a6,0x1011011200011,[.raw 2 0x1d75ff5 24 0x32387d36322f022a0329052846193216641503a913012b02]⟩,⟨2,0xd4188d85a00,0x1001001210011,[.raw 2 0x1f7ddf5 21 0x537052d052c0a230221021d0419020e0f11013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1946.length) := [(0x6004ea252ac0,2,49),(0x420bd7de75900,2,54),(0x4212f1736b378,2,56),(0x6973a8cfee958,3,13),(0x21e8d84541668,3,14),(0x12b485c9bad18,3,23),(0x38bf684dbc770,3,25),(0x2bf41ad1d2d0,3,38),(0x11c79ae4f8e14,3,44),(0x8a4ad9d9e7008,3,51),(0x114ea6bfb1a38,4,29),(0xa9875408c714,4,54),(0x633e8dc5c5004,4,55),(0x13207038850f8,6,24),(0x1301e6cdecea0,7,49),(0x1301e6cdecea0,7,55),(0xddedb6b99ad8,13,13),(0x222abd1829c8,13,45),(0x45a1327bfe30,13,47),(0x4f6ec25dd470,13,52),(0x5cc1d3751600,14,14),(0x3c2b0333b5c0,14,24),(0x266d7ef679c8,14,25),(0x3f055f2a5fa0,14,26),(0xe2dfd1f5b38,14,51),(0x240aaed7d854,14,53),(0xdfe331e4ebd0,15,47),(0x1407cc9d33240,16,35),(0x3dd4c49cbbee,18,43),(0x6368edd8f3b0,22,31),(0xde56951df18,23,32),(0x261e979a7190,23,47),(0x32c71202e86c,24,38),(0x428db4bddd4,24,40),(0x83084e82f83c,24,44),(0x19ddffda01960,24,54),(0x2a3c73de5b50,25,28),(0x6edb85d5dac0,25,29),(0x310d27395cc8,25,32),(0x894d7aa0838,25,33),(0x20e8da5851a68,25,35),(0x4f4dbbc1ccf0,25,45),(0xc6caa9d28530,25,47),(0x99b243d76a24,25,54),(0xad411ca70160,25,55),(0x8b8603836390,26,32),(0x7186353f7f78,26,35),(0xc14774f24d24,26,44),(0x233e081dec00,26,54),(0x1e0a2b10d80,26,56),(0x841037696740,28,32),(0x2a8f33044a88,29,32),(0x20cbff2ed808,30,32),(0x30a8b5425e80,31,31),(0x18dd220db890,31,47),(0x202e12176de8,32,34),(0x323104f4b8f4,32,43),(0x58a274e562ac,32,46),(0xc90643429470,32,50),(0x14a2e7bd6816c,32,54),(0xc085fd981a4,32,55),(0x88a3729ee3818,33,35),(0x2291d1724cc,33,40),(0x17a225d44faac,33,44),(0x13e0e2bc05904,33,54),(0x6372445c13bac,33,56),(0x3efeff0ae3c,35,41),(0x5f8bfb26ad18,35,42),(0xc5c3e9861a,40,47),(0x198e23361e10d,43,44),(0xa571db1b6fc3,43,51),(0x2b6d1667b548,43,53),(0x150c200483b9,43,54),(0x1881e7b497a0,43,55),(0x7a04c4b3ba7b,43,56),(0x3a092828b890,44,47)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1946 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1946

namespace W113Vega13.C00.N1948
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1948
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1948.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x250da9ee7985ba89bec,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0x734b7b3a8befc0ddb0,0x1000210111100,[.raw 2 0x1ff755f 8 0x12c020704013002]⟩,⟨2,0x4817f8180749206688,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e0205371e240a23021f061b020e0a00190f]⟩,⟨2,0x10aee7323397942d2e0,0x110211000111,[.raw 2 0x35f5fd5 19 0x5371e240a23021f061b020e0a00190f012e02]⟩,⟨2,0x1ad234fa4d52b313260,0x120101011001,[.raw 2 0x37ddd7d 8 0x138020131020704]⟩,⟨2,0x125656905b5e241308,0x111201000011,[.raw 2 0x357dff5 8 0x13002012c020704]⟩,⟨2,0x11f0f0e25efcc47768,0x110110201100,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1948.length) := [(0x87c6df919dca181292c,0,55),(0x697902a5d82520744c,2,40),(0xf3df82d28fc4325d20,3,13),(0xf30f93e8f1b8bead4b0,3,34),(0x63aec7b611bd783228a,3,51),(0x83ee8d5de76c63534de,3,53),(0x3415238bd1f83a913c8,6,34),(0xf567dc0b1107cbb5c6,13,43),(0x38f27d0f77c0cdec67c,13,56),(0x314556954da54686a24,14,35),(0x1f20b02702a33f664e4,14,43),(0x377b310056e08824ec,14,44),(0x1e8db56437649035d80,14,49),(0xa0001ea25aef275640,14,51),(0x2a5eb841be2ce556fb0,14,53),(0x2e65736a4a0b40c7f90,15,35),(0x291e5e42d87d57054c,16,35),(0x1350daf17b48ce41ec,17,35),(0x2b3b839a027fccbc994,17,46),(0x1331ef5d6796e588368,18,49),(0x346e4f2a885467c60d8,19,35),(0x1abf19399b0de85491c,20,35),(0xa9f80c5551f9a6ac4e,20,54),(0x575e3ed2edf0db996c,22,47),(0x87047b71332c3d8448,22,49),(0xaf7f1d52cc4f44df12,22,54),(0xc8ce73e50394358aa8,23,49),(0x344f7791bbbe7751d50,23,55),(0xcb317e347b13408cf4,24,49),(0x353514a509fb495e944,24,50),(0x170de62b1b389ea9af6,24,54),(0x10db8377c2550771d18,25,25),(0xe5e2d6db57f96ee830,25,27),(0x42961fae83fd4870d0,25,29),(0x4aba065baecd56c090,25,31),(0x12e91c61fc176c58044,25,52),(0x13f8911dafc45058550,25,55),(0x31bd6028f3b771001c4,25,56),(0x1063b407f9485747338,26,34),(0x22c7029a05fdc219c4,26,40),(0x1538cce6a4cf4dfbbae,26,43),(0x215a262fd38cdd65b8,26,46),(0x22381430e636906a850,26,51),(0x23630e6d97eefe9e0a0,27,27),(0x1380964b5ade92a21c,27,50),(0x3d0e57af7db8d2b0d6e,27,54),(0x3919548327f70f90ae4,29,35),(0x229ba5ab18c9036bc58,29,43),(0x83bf5c514e03c532d4,29,52),(0x111b3dbe6a9ad773b22,29,54),(0xfb5433ab10f12fd290,29,56),(0xa7d673593155ee44118,31,34),(0x115c02d851a3063f500,31,55),(0x3f668bc3201e6c0abb4,32,34),(0x204ab33344d00926c7c,32,54),(0x9afd9056b27cd4a414,33,34),(0xd5fd7e0df9871445d4,33,35),(0x253a541370e6806dfe4,33,54),(0x2abe9c903837bda293e,34,55),(0xf7871397885977a4d2,35,42),(0x6fad5429524f308b4e,35,49),(0x3220dba654531758172,35,51),(0xeb7e6a12aa450c7ad4,35,53),(0x148c3c55dec48efdd9,38,54),(0x5a766509f1e95cd08a,40,44),(0xcc1cbd56b52309be8,40,49),(0x5d358acb7af21da82,40,55),(0x80b2bca842b51b9ee2,40,56),(0x2cd47e2921d948e3d41,43,45),(0x3cbb03024f84af62347,43,52),(0x7079425484a3348735c,43,56),(0x4f4ac9d6d63405d864,44,44),(0x3705a7b4b5db506d90,44,46),(0x2307977758ef3a0ef72,44,51),(0xfa93ca559b83bd1bcb6,44,53),(0x3b97707d10311c39daa,45,46),(0x217df26f8e069d81f0f,45,51),(0x6220f42e06da48035ce,46,47),(0x2f7d99b371b7fd7a505,47,53),(0x23402907681ff0e1e7c,48,52),(0x57dc3ba3db8164acd71,51,55),(0xce0cd1881894dc0d7,51,56),(0xe374a303bef210abde,53,55),(0x20055af40869a8df235,53,56),(0x6138445555ec38024e2,54,55)]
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
theorem conclusion : AffineWireTree.Solves t1948 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1948

namespace W113Vega13.C00.N1949
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1949
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1949.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x247a6,0x1000210111100,[.raw 2 0x1ff755f 8 0x12c020704013002]⟩,⟨2,0x482ce,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,35906,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e0205371e240a23021f061b020e0a00190f]⟩,⟨2,0x1f4e5,0x110211000111,[.raw 2 0x35f5fd5 19 0x5371e240a23021f061b020e0a00190f012e02]⟩,⟨2,55986,0x110101011021,[.raw 2 0x35ddd7d 27 0x143605330a2f0a2b0a240821041d04190217020d1e002317013802]⟩,⟨2,88222,0x1001010110121,[.raw 2 0x1f775dd 25 0x5380537052c0a22021d021a02190218020e14000f15013602]⟩,⟨2,0x21433,0x1001010200110,[.raw 2 0x1f77fd7 29 0x138020a36052f052b01282824282306210620021d061c021932003719]⟩,⟨2,78518,0x110101211000,[.raw 2 0x35ddd7f 39 0x3a93601af2f01af2b0329112801c82401c8230196221e21028e20281d64190881190138020004]⟩,⟨2,31852,0x110101211001,[.raw 2 0x35ddd7d 29 0xa36052f052b01282824282306210620021d061c021932003719013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1949.length) := [(0x76830,0,0),(18956,0,1),(18922,0,2),(17884,0,3),(17596,0,4),(19213,0,5),(19002,0,6),(16366,0,7),(17926,0,8),(17802,0,9),(18326,0,10),(18924,0,11),(17480,0,12),(0x196569,0,14),(0xee915,0,29),(0x59827,0,31),(0x75f029,0,35),(0x10773a,0,43),(98163,0,51),(0x635d7,0,52),(0xc98d9,0,54),(0x302eeb,0,55),(9590,1,1),(17614,1,2),(18443,1,3),(18208,1,4),(17948,1,5),(18636,1,6),(17756,1,7),(18382,1,8),(18847,1,9),(18058,1,10),(18792,1,11),(17687,1,12),(8373,2,2),(18934,2,3),(18911,2,4),(17388,2,5),(17739,2,6),(19234,2,7),(18843,2,8),(19996,2,9),(18905,2,10),(17839,2,11),(19157,2,12),(0xd0181,2,34),(0x120382,2,36),(46887,2,40),(0xb3ff0,2,50),(0x56cc6,2,53),(0x7514c6,2,54),(0x2cca3c,2,56),(9064,3,3),(18058,3,4),(18763,3,5),(18516,3,6),(17936,3,7),(18123,3,8),(17741,3,9),(18292,3,10),(18464,3,11),(18111,3,12),(0x9cc9a,3,13),(0x4aa017,3,34),(0x383cd6,3,36),(50552,3,40),(0x11419b,3,51),(0x81328,3,54),(0x59785,3,56),(9019,4,4),(18879,4,5),(18436,4,6),(18047,4,7),(18216,4,8),(17909,4,9),(18440,4,10),(18256,4,11),(18164,4,12),(8798,5,5),(17988,5,6),(19189,5,7),(18689,5,8),(19172,5,9),(18437,5,10),(18109,5,11),(18824,5,12),(9184,6,6),(18494,6,7),(18530,6,8),(18777,6,9),(18224,6,10),(18426,6,11),(17999,6,12),(64191,6,29),(8596,7,7),(17909,7,8),(17696,7,9),(18757,7,10),(18375,7,11),(18783,7,12),(9040,8,8),(17777,8,9),(18216,8,10),(18536,8,11),(18298,8,12),(8293,9,9),(17739,9,10),(18723,9,11),(17899,9,12),(9103,10,10),(18248,10,11),(18714,10,12),(9210,11,11),(17734,11,12),(9347,12,12),(5032,13,23),(0x9a544,13,35),(21944,14,31),(0x1afe63,14,35),(0x115cac,14,44),(0x329f5,14,47),(0x29966,14,55),(8540,21,43),(35552,23,29),(0x3884c,23,46),(0x1ea69,23,47),(19818,23,49),(0xc8d73,24,35),(39395,24,44),(0x2d0ea,24,46),(2818,24,47),(0x882b7,24,51),(0x49139,24,53),(22027,25,25),(3124,25,26),(0x258cf,25,44),(0x5bb1c,25,47),(5167,28,29),(16388,29,31),(69579,29,35),(0x4e582,29,43),(19995,29,52),(0x2f922,29,55),(41591,32,40),(0x21a02,32,43),(26587,33,40),(0x3126bf,35,36),(37586,35,40),(0xa91be,35,43),(0x30dbad,35,44),(0xa472d,35,55),(0x1a9b92,35,56),(35529,40,47),(0x8b48d,43,44),(0x5d80a,43,45),(0xec509,43,47),(60909,43,49),(0x1d67cd,44,44),(20276,47,53),(0x77733,47,56),(34682,51,55),(0x22aec,53,55),(0x1ad8f3,54,55),(0x129f90,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1039,![3,-10,-4,6,23,-15,8,-20,-14,-11,-15,26,40]),(31971,![3,0,4,-1,0,0,-1,4,0,-4,-2,-1,1]),(1843,![26,0,36,-6,5,1,-7,40,-4,-37,-18,-8,8]),(216,![38,-12,-38,17,19,-30,-16,40,16,37,5,-13,16]),(0x2374c,![1,0,3,-1,-4,1,-1,4,1,1,0,0,-4]),(1048,![10,36,-18,0,-11,-1,20,-40,-1,8,-10,24,-38]),(19102,![4,2,-1,2,3,-2,-2,3,-2,-2,0,1,-1]),(1211,![16,-16,-20,-40,37,14,12,8,14,24,-35,-6,-5])]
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
theorem conclusion : AffineWireTree.Solves t1949 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1949

namespace W113Vega13.C00.N1953
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1953
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1953.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x5eec1,0x1001200111000,[.raw 2 0x1f7f57f 23 0x12e0205360a350a22081f021e041b0219020e020d1913]⟩,⟨2,0x28ddc,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,18212,0x1000200110100,[.raw 2 0x1fff5df 10 0x1350201300207020306]⟩,⟨2,6757,0x110101020001,[.raw 2 0x35ddffd 10 0x1360201340203020106]⟩,⟨2,63150,0x110101021001,[.raw 2 0x35ddf7d 10 0x1360203040134020104]⟩,⟨2,0x1e985,0x120101010001,[.raw 2 0x37dddfd 10 0x1360201310207020306]⟩,⟨2,65395,0x1001010121110,[.raw 2 0x1f77757 10 0x1340203020106013602]⟩,⟨2,8168,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12d020004013202]⟩,⟨2,0x2648b,0x110110201100,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1953.length) := [(2982,0,0),(6835,0,1),(8193,0,2),(6376,0,3),(6674,0,4),(7618,0,5),(6240,0,6),(7202,0,7),(7601,0,8),(8328,0,9),(7058,0,10),(6473,0,11),(8621,0,12),(0x52b33,0,45),(3537,1,1),(7228,1,2),(7003,1,3),(6975,1,4),(7549,1,5),(6591,1,6),(8091,1,7),(7626,1,8),(7715,1,9),(7817,1,10),(7142,1,11),(6986,1,12),(2950,2,2),(8725,2,3),(7421,2,4),(7158,2,5),(8198,2,6),(6372,2,7),(7173,2,8),(6144,2,9),(9080,2,10),(8321,2,11),(6863,2,12),(2687,3,3),(7186,3,4),(7585,3,5),(6815,3,6),(0x2d3cbb,3,7),(7410,3,8),(8569,3,9),(5609,3,10),(0x848f50,3,11),(8342,3,12),(0x1f1a0b,3,35),(0x4198be,3,36),(33671,3,39),(0x1911c,3,40),(0x6e3a89,3,46),(0x4b5dc0,3,53),(3465,4,4),(7512,4,5),(6810,4,6),(6952,4,7),(7507,4,8),(7596,4,9),(7802,4,10),(7083,4,11),(7865,4,12),(3632,5,5),(7407,5,6),(7675,5,7),(7304,5,8),(7119,5,9),(7352,5,10),(7455,5,11),(6820,5,12),(3146,6,6),(7744,6,7),(7441,6,8),(8188,6,9),(7201,6,10),(6610,6,11),(8539,6,12),(3126,7,7),(7678,7,8),(6877,7,9),(8271,7,10),(7672,7,11),(6533,7,12),(0x250cf,7,51),(3675,8,8),(7185,8,9),(7260,8,10),(7437,8,11),(6779,8,12),(3195,9,9),(8405,9,10),(8268,9,11),(6400,9,12),(2150,10,10),(6357,10,11),(7710,10,12),(3300,11,11),(8135,11,12),(0x30185e,11,43),(0x49c4a,11,44),(0x2c4401,11,47),(0x1bb1f,11,49),(0xeb167,11,51),(0x5e484,11,54),(3763,12,12),(0x12a6c8,14,35),(0x8db27,14,43),(0x35078,14,45),(0x1f486,14,51),(25195,16,35),(0x3014f,18,45),(56860,18,52),(0x64388,22,35),(0x7fcc9,23,35),(0x6a43c,24,35),(25501,25,26),(93161,25,33),(0x349ae,25,35),(0x344fd,25,45),(0x33779,25,51),(0x20cec,25,52),(0x505b1,26,35),(0x4b6c6,26,36),(0x76b51,31,31),(0x1a1162,31,35),(0x66fc5,31,43),(0x73fbb,31,45),(0xc54e9,31,47),(71848,31,51),(0x5d1c9,33,36),(1858,33,40),(0x2a9f9,34,45),(0x9a292,34,51),(17426,34,54),(0x14d4cf,35,43),(0xedd65,35,44),(0x1dd02f,35,52),(0x327664,36,43),(49022,36,49),(0x13afba,36,51),(0xc5f8f,36,52),(27654,39,44),(31436,39,49),(9768,39,52),(21411,40,47),(39310,40,49),(11199,40,52),(38743,40,54),(87019,43,45),(0xca1a1,43,48),(0x9adcf,43,49),(0x28baf,43,53),(0xb9167,43,54),(0x19a64e,45,46),(0x49e0b,46,49),(0x277abc,46,52),(0x5b58c,46,54),(0x1dc73,47,54),(49331,48,51),(0x7cca9,50,54),(0xe80a5,51,54),(23964,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(121,![5,-28,14,9,3,-10,12,-19,-14,-1,-4,2,40]),(29537,![1,-1,-1,-1,-3,1,-3,-4,0,3,2,1,0]),(82,![4,-4,-12,40,-2,-7,-11,16,-1,-12,28,6,4]),(0x1a354,![1,-1,0,2,1,-1,-1,-1,-1,-1,0,0,4]),(2461,![14,-9,2,16,10,-8,-7,-12,-8,-11,-3,-2,40]),(783,![25,14,12,3,22,-9,17,21,-9,-5,-40,2,-12]),(1049,![6,-7,-15,1,11,-7,-8,-17,-7,40,-9,18,-4]),(726,![32,10,-40,33,8,-4,32,-23,-4,-34,37,30,-30]),(46,![12,-40,5,7,6,-8,-10,38,-8,3,19,8,-9])]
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
theorem conclusion : AffineWireTree.Solves t1953 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1953

namespace W113Vega13.C00.N1957
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1957
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1957.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x84c2ce93b3aba0e482,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12e0205350532041f021d0219020e0a0d]⟩,⟨2,0x21a5e65535cb627ca6,0x100100121100,[.raw 2 0x37df75f 23 0x12b0205390f38053505310a2f041f021d0215020d1413]⟩,⟨2,0x3c046dd059f6e3e56c,0x1000200110100,[.raw 2 0x1fff5df 23 0x13502053905370a36053305320a30052e061f040d0f13]⟩,⟨2,0x94d66d50976f3accc,0x1002010101110,[.raw 2 0x1ff7757 10 0x1360201390134013006]⟩,⟨2,0x395acf9d137900b3c,0x1001010102110,[.raw 2 0x1f777d7 6 0x13602013902]⟩,⟨2,0xdc3d187ff21677ef0,0x120101011001,[.raw 2 0x37ddd7d 10 0x1390201380132013106]⟩,⟨2,0x37d9f475100c8fef06,0x110101021001,[.raw 2 0x35ddf7d 8 0x139020134020104]⟩,⟨2,0xcf59b5c3e60769c,0x1002010111100,[.raw 2 0x1ff755f 10 0x1390136013406013002]⟩,⟨2,0x17eefec601b5cc1fb0,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13802013202]⟩,⟨2,0x1195cfdd2da3afdf90,0x1001011020011,[.raw 2 0x1f75ff5 27 0x138020a3905340a320a31052f0f2b0a2204210220021d020f2317]⟩,⟨2,0x291e54bd60aa9c37ec,0x110120101100,[.raw 2 0x35df75f 6 0x13202013802]⟩,⟨2,0x1173e0eada4ce85ac8,0x110110201100,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩,⟨2,0xaba90471062a6abde,0x120110101100,[.raw 2 0x37d775f 10 0x1320201390138013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1957.length) := [(0x1f9fd71d209f1b8a0,13,43),(0x11da45f39d8441dbf3c,13,54),(0x1fe52ba95c46c0a6da,13,55),(0x15abb2c670f8e7aeade,13,57),(0x85a5424e962af881e,14,43),(0x3bdbe114876c583bc,16,43),(0x637a813c43bc64bf4a,16,54),(0x2b39a01d99e5f706f6,16,55),(0x6bc4705bb69b40c434,16,57),(0xb50fbe462868565e0,17,43),(0x12f9b3f9a2e463e9bf2,18,43),(0x212cedb3b3374f4dc,18,47),(0x151766061bf590c51cc,18,49),(0x3430476b36b42ebac4,18,52),(0x1bc989e45b52b50274,18,55),(0x9b0ff9f8affabe8cda,18,56),(0x7310d4190de863d190,18,57),(0x189cf3be69bfbd44d6,19,43),(0xbdc052667387aa0730,21,35),(0x707608611caf4610,22,25),(0x33460a524300ba4460,22,35),(0x53383ae3c722aba5ac,22,36),(0x10478d485d84ceaaea,22,51),(0x8d8a12fa08bd5b7210,23,35),(0x8482a4d513cf64aa14,24,35),(0x345a071739b2e44664,24,43),(0x284f29b89f556ce320,24,55),(0x2358f6d07e58b02dbc,25,31),(0xa1f0c58ff2c94a519c,25,51),(0x8a29e1a0e15fd5bd7c,25,55),(0x635cffad4b4e75d45e,25,56),(0x379fe6fbc7ae182632,26,54),(0x7d3ae75401d2e5b68c,27,35),(0x41ea912dd26f1d40b6,27,43),(0xc346570edc4a92f40,29,31),(0x29b7f84f6288a2e63a,29,48),(0x637709153010c66342,29,51),(0x337cd4c1c197f8d6d4,30,31),(0x760ae4e5b2f28935e0,31,31),(0x16f2dbea6bc03fbfed8,31,34),(0x16dd9d68ea0e6f19fac,31,35),(0x93139277f6200f0f88,31,36),(0x329d8e01261148ae54,31,43),(0xd221f625b3dbd1cbe,31,47),(0x16e2a6048eeda7a9a7a,31,51),(0x31a9f4461a482dfac8,32,36),(0x4a04c5ec39a890094c,33,35),(0x10afcac78b96c07e7b8,33,36),(0xa20a951201bbe6378a,34,51),(0xf0be2e1c629745f1d4,35,53),(0x852f3913a17218c0c6,35,56),(0x397148a33afa998d1c,36,47),(0x6edaf69d29e4e02db,38,46),(0x4ccfbaef43cf3174,38,55),(0x930f3793cbb23a4a8,39,43),(0x131ac8b2a2dc71f75f,39,46),(0x5ea8a58674ca3d0b5,39,49),(0x1469326883186ddc1,39,52),(0x84bb0da3bbd275623,39,53),(0xa6bf89b4d681209e,39,55),(0x138ff7da7e8489257,40,49),(0x6ad0705901a5b7723,40,52),(0x2caf761a57783730d,40,55),(0xd8510f5751f4529a0,40,57),(0x147eb25dc05d7dea7,42,49),(0x94614b667bb61f043,42,51),(0x22172c0fc39f8fac,42,52),(0xfbc0afbf04d2c9b140,44,44),(0xbd1466388fef6ceef5,44,45),(0x107c9a6c844fb9da8ce,44,55),(0x130366834b5b445de90,45,56),(0x41ad23a01eecf9a007,46,46),(0xe8e46a84dfa57ceba5,46,47),(0xf77c1c80c5897a02cd,47,48),(0xab3ce6a3725097dd19,48,52),(0x91812971f13bcfcad0,51,51),(0x23006473afcc769a27,53,54),(0x53b5754de783963877,53,55),(0x973f32da8dd994afed,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1957 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1957

namespace W113Vega13.C00.N1960
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1960.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x5f6bc4479f69d5590337c,0x1001010211000,[.raw 2 0x1f77d7f 33 0x13b0201d23501a030072a03a42332223c214a1f141e141c0a190a160a1302cf19]⟩,⟨2,0x2fba6162ff8970a12d1b0,0x1001010121000,[.raw 2 0x1f7777f 21 0x13b023c3501293c232c21021f021d161b0c0d7311]⟩,⟨2,0x665618504e08ecb40fb0,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c02053b05340a23041f041d020d0a0d]⟩,⟨2,0x1d9bd9f7be0c350cdeed6,0x100100121100,[.raw 2 0x37df75f 8 0x12b020138020a04]⟩,⟨2,0x104a0173fb1fe05cc2d04,0x1001020111000,[.raw 2 0x1f7f57f 17 0x13b0205350532041f021d0219020e0a0d]⟩,⟨2,0x7ec26868a16ab83ab749c,0x1001200110000,[.raw 2 0x1f7f5ff 26 0x13b0135013006012a01290128012701261421461f141a01af11]⟩,⟨2,0x1c4878accd170e59df7c,0x1000100210100,[.raw 2 0x1fdfddf 23 0x13502053b053705360a301423041f021e021c020d0f13]⟩,⟨2,0x1ff8a71d1d4be4f79066,0x2101110000,[.raw 2 0x3fdd5ff 8 0x13302013a020b04]⟩,⟨2,0x4fc12b28d8e1fa945312,0x1101210000,[.raw 2 0x3f5ddff 12 0x13302013a02240223020b08]⟩,⟨2,0x8ce2466f386f2b2f1956,0x1010010201111,[.raw 2 0x1df7f55 12 0x13a02240223060133020b04]⟩,⟨2,0x221732e5a7ec67f4d0bc8,0x110120101100,[.raw 2 0x35df75f 6 0x13202013802]⟩,⟨2,0x800f2ffad57a874b4f42,0x110100121100,[.raw 2 0x35df75f 8 0x12b020a04013802]⟩,⟨2,0x1baf4e3c1d2927c9f7224,0x1012010001111,[.raw 2 0x1df7f55 8 0x13a020133020b04]⟩,⟨2,0x68b5790e0f776e030814,0x1110210001111,[.raw 2 0x15f7f55 10 0x13a0224020b06013302]⟩,⟨2,0x16f2cb92192d9c5287cc,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12d020004013202]⟩,⟨2,0x17f7b8cc4846d68baf700,0x111011200011,[.raw 2 0x3575ff5 21 0x53b0a320f301e23021f021b0419020d1411012c02]⟩,⟨2,0xb1f0bbfe8c527c9b2554,0x110101200111,[.raw 2 0x35ddfd5 33 0x1d23501a030072a03a42332223c214a1f141e141c0a190a160a1302cf19013b02]⟩,⟨2,0x18937204b85bd2fb2152,0x110121000111,[.raw 2 0x35ddfd5 17 0x5350532041f021d0219020e0a0d013b02]⟩,⟨2,0xa97488f45563c7be1e34,0x1001201010011,[.raw 2 0x1f7ddf5 10 0x1380130012c06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1960.length) := [(0x2ce0c093e8a0343b4948,13,13),(0x5f180b25716e98d458bd4,13,18),(0xad766fb497b24680b7d50,13,49),(0x14d8249a869a47a9c4898,14,14),(0x2ae16701462282ae182c,14,39),(0x8a1a6312cc53042da9e0,16,22),(0x227eb2ca438e2d163702c,16,33),(0x3f1a23c829c91ccf2157e,17,43),(0xc24fea172d084eca3c908,17,53),(0xd7094f2b7aaa93083824,18,25),(0x2078b3cf53cdd806cb68,18,29),(0x97ff81a031ffdbcbce8,18,32),(0x288238785a6579b3bcce4,18,43),(0x2b4b2bb1ebb6a64f2245c,18,45),(0xfb96f6a97c9b49adc78c,19,29),(0x5c0dac7b893cc039cfa70,20,35),(0xb011142bedc47754fe5fe,20,53),(0xa0c6478839ed19d2f970,21,31),(0x1eca9a3f14915e2034224,22,22),(0x30a1280f86575cadf4dbc,22,25),(0x26cefd81701689e8a428c,22,31),(0x155f097cc1c1df1eb1b7c,23,25),(0xc84e91403eeef925e1b24,23,35),(0x15d7118d6d11ec60c6b68,25,25),(0x33d6b75d165a55436a144,25,45),(0x253c1cf9aacd467c2baf4,25,48),(0x5540fb4c4472256c9001c,26,35),(0x6034ed9c69a1f88de7bde,26,49),(0x98e1d50d8ee51144d27fe,26,53),(0x2fb7bc3291398e761b508,27,49),(0x3f426c2abc66995c8d0dc,28,53),(0x33d449776114cc667b7c,29,29),(0x26f34f16fed7b9b35d3c2,29,45),(0xc6bed7b3974c8d2be4248,30,31),(0x12739608215642106814c,31,40),(0x10209998d52d4f7373c08,32,58),(0x625a45e5ae37bf3bbf734,33,33),(0x168984f15851951755ead0,33,35),(0x72f31b350c1450e788fe,33,40),(0xbaf49a402c343c5538dc,33,44),(0x1469bec8e75753bca1ece,33,45),(0x69b2cd70b0e668a3ea63e,33,49),(0x1560e7a693173a0cf83c0,35,38),(0x206868dac778ca9afe1a4,35,39),(0x5cf2fe5783f7c8e14186,35,40),(0x1b8f822ed54576fe9ea7c,35,41),(0x7766c0b2c242bf74c25a,35,42),(0x57004b063712ad0d602,36,40),(0x22c99c6e1138247572a45,38,48),(0xb8b45078138800e656dc,38,49),(0x548c1c2cdc02be13a783,38,53),(0x19e6b77fc61b8c67619d3,38,59),(0x18d4e50c372ce5b0f4ac8,39,53),(0x5ec5872a48171da61060,39,56),(0x171c618d5748132237996,39,59),(0x329887f94de08bb54a45,40,44),(0x17f1511b346e2c6845b3,40,47),(0x189ee87beca3cd2d80998,40,53),(0x454512b645f10a1836d6,40,55),(0x22037a72040d3d760fa6,40,56),(0x6208f4d62f180774f39,40,58),(0x162adcc641a7531eebeb8,40,59),(0x13df394a9fc3aee836701,41,48),(0x514d06781621defa5856,41,55),(0x12f22d2439d800cf00a18,41,58),(0x14b0ed98a628e99591ca5,42,43),(0x1b70e16b49377136245df,42,48),(0x6a9d07596a8cf8601460,42,51),(0x273d2a6aa62968d790e3,42,53),(0x97b57ef1ac7ba53eb850,42,59),(0x4a6ee4ac5984688ebc1f,43,43),(0x75a8350593283fb750298,48,51),(0x660cb3459e016dca668c1,51,51)]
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
theorem conclusion : AffineWireTree.Solves t1960 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1960

namespace W113Vega13.C00.N1961
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1961
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1961.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x16ea560976da04df3472,0x1001010111002,[.raw 2 0x1f7757f 6 0x13702013b02]⟩,⟨2,0xdb3736ea23801d38316,0x100100121100,[.raw 2 0x37df75f 10 0x12b02013b0138012f06]⟩,⟨2,0xd727668de505388d854,0x1001010110200,[.raw 2 0x1f775ff 8 0x13402013b020304]⟩,⟨2,0x2d8871278b41132caf0,0x1001010111200,[.raw 2 0x1f7757f 8 0x134020304013b02]⟩,⟨2,0x1313959563949ef5b4ae,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053b05350532041f021b0219020d0f0f]⟩,⟨2,0xb5d894f4b9a5320c66c,0x1101210000,[.raw 2 0x3f5ddff 12 0x13302013a02240223020b08]⟩,⟨2,0xc318c4f777db48c1e9c,0x1000200110100,[.raw 2 0x1fff5df 23 0x1350205370536053305320a30052e061f040d0a030f13]⟩,⟨2,0xab3e8cd531b81c41e0e,0x1000100210100,[.raw 2 0x1fdfddf 25 0x135020a370536053305320f301e23041f021e040d14031415]⟩,⟨2,0x867062bbaa4299ed6b6,0x2101110000,[.raw 2 0x3fdd5ff 8 0x13302013a020b04]⟩,⟨2,0x14b68330fde62ecb48a,0x1201110000,[.raw 2 0x3f7d5ff 10 0x13302013a0224020b06]⟩,⟨2,0x2a8fc1b8bb97e2428aa,0x110100121100,[.raw 2 0x35df75f 10 0x13b012f012b06013802]⟩,⟨2,0xbe2e241db47736170da,0x110120101100,[.raw 2 0x35df75f 6 0x13202013802]⟩,⟨2,0x2f15c0281f09fdf67ea,0x1110210001111,[.raw 2 0x15f7f55 10 0x13a0224020b06013302]⟩,⟨2,0xc0bb86f0ce13c28550,0x110110201100,[.raw 2 0x35d7f5f 10 0x13202013b0137012d06]⟩,⟨2,0xd325bfd956302b9dbe,0x1012010001111,[.raw 2 0x1df7f55 8 0x13a020133020b04]⟩,⟨2,0x76f9823c9f4992f5668,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x13b0137012d06013202]⟩,⟨2,0x5c47959910aaf1f461c,0x110101200110,[.raw 2 0x35ddfd7 10 0x13b0132012d06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1961.length) := [(0x2870ce04881fb41721a0,3,13),(0x1b399bba23c1044bd384,12,33),(0x86db60e60166e885b48,13,33),(0x445fa967e3dd3cad2e44,13,35),(0x3c2f1d90fba2947f2,13,40),(0x38b5dafe068d404c892,13,47),(0x385b110de24a663c0af6,13,49),(0xf575b70d03ded0b64e4,14,14),(0x3f7e5497fe54e9107520,14,43),(0xec8c0f7b6f6f6fddc,14,52),(0x2125c8185511df8fb372,15,43),(0x4587c7f644a1a514677c,15,46),(0x39fcfa1c5c08fad2f62,15,49),(0x4386b1d0cd4ae88f85c,16,33),(0x7a46f9922be0dd1d40c,16,44),(0x68dcb433ea85308c960,16,58),(0x7342819b90ef02a0d48,17,46),(0x1729518c3d1ccd58ae40,18,43),(0x777c0096871472484b6,18,44),(0x130994ccfe6ddc7e998a,18,47),(0x809b6438817976c9e26,18,53),(0x53e25c373d9abaf0664c,20,35),(0x447cf591aaa71db29f14,22,36),(0x1d8ef3782bc0d015bc4,22,53),(0xbf6d8c592296977db28,22,55),(0xce2e71ff93179d915e4,22,57),(0x5764b46fd99d69a95b80,24,35),(0x16954327cb91a1f8e426,24,49),(0x137c984b1874ff3eeac2,24,57),(0x17780451493181aebf24,25,31),(0x24212184ad96ed03a7ba,25,46),(0x233c6021699c8e565f84,25,55),(0x4dcd1cd0a8fa09d65e5c,26,35),(0x37e1b8fbbdfda6458370,26,46),(0xd0d34a235e3d638212a,26,49),(0x191e1200834979c52954,26,55),(0xa1122f1a52b15028c2,27,48),(0x1ab516abe869588de064,27,50),(0x6eb3d672edbf6ebbeb8,29,29),(0x10d1d176a688eab5cce8,29,34),(0x4a41e21d460f1716bc,29,40),(0x4fdb48d0ba238eeda,29,41),(0xa98c9c3b1c2dfc09d68,29,48),(0xa4871ae2d3098cea6cc,29,59),(0xc7fff4a141f4662db40,30,31),(0x3096b49ba1ab5cbe15c,30,36),(0x5c81eecc0e26c24de78,31,31),(0x49b73990196ce30e9500,31,36),(0x170d63fb7a53bcf0b780,31,51),(0x334bf28c5999a5d723a0,32,46),(0x323d92f6089985615f9c,33,35),(0x42687895b09ffd76fac8,33,36),(0xc8c47b48a3a68c6919a,33,45),(0x216d4dda7563b1563f6,39,47),(0x3170bb71abdbf5495ce,40,43),(0x535f0ce3c65ff266beb,40,47),(0x8ee243d1795ad90080a,40,56),(0x120e536361dea1729ee,40,58),(0x213f62d0c4172ca2e81,41,48),(0xec6ccc51cba918b7b6,41,58),(0x24e2c971179da780b26,42,51),(0x299a3b971307c0782f5,42,53),(0x14f60b23bc4a0d782a1,42,55),(0x12510f55ec612cb12e1a,43,53),(0x59f639591bf2dca6414,44,44),(0x30e44628401f40e40fac,45,45),(0x4c24322b54561bfca21d,45,56),(0x16ce20d44d63814b04f9,46,53),(0x85090e3b825d18fa1c46,48,52),(0x4bc0db9572d5a5d66652,50,50),(0x6d598e46a88ff18c94af,51,51),(0xb53d2233a226fb49806,51,57),(0x18469f15b336cb99abb5,53,58),(0x49c70617c86d4098103,55,57),(0x1bd01718d16d202c5db5,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1961 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1961

namespace W113Vega13.C00.N1962
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1962
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1962.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x196bf9204b5fce078862,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053a0a350a220a1f041b0215040d190f]⟩,⟨2,0xa93bbb18d6660815b64,0x100100121100,[.raw 2 0x37df75f 8 0x12b020138020a04]⟩,⟨2,0x1270f0cae52b8e020caa,0x1001010211001,[.raw 2 0x1f77d7d 17 0x137021e3a1e31012a0a21021f0a1e370d]⟩,⟨2,0x9017d48251a63851930,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13902013a020a0203020008]⟩,⟨2,0x1094d578cd5c93487eb0,0x1000200110100,[.raw 2 0x1fff5df 23 0x135020537053605330a30052f052e081f020d0a0b0f13]⟩,⟨2,0x1a04852ded294f1dda8,0x110101210001,[.raw 2 0x35dddfd 10 0x13a020a020006013602]⟩,⟨2,0x15c601672b07d1aca06,0x110101200110,[.raw 2 0x35ddfd7 17 0x1e3a1e31012a0a21021f0a1e370d013702]⟩,⟨2,0x3f7b6f6fc29ce40afb8,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12d020004013202]⟩,⟨2,0x2c26501943897b61ff4,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13802013202]⟩,⟨2,0x149f9334b2a10acd724,0x110120101100,[.raw 2 0x35df75f 6 0x13202013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1962.length) := [(0x122dc5661316a0c0d6ec,3,15),(0x1510edc09d6901d0008,3,16),(0x155312a96bf18a428e,3,39),(0x404e47b10cddff47146,3,41),(0x298d27fdef6177d34df8,12,33),(0xa3ca6d4c92ee2b381d8,13,18),(0x69cfa1e0949cb2f2a18,13,33),(0x2576868e2f9fd10e352,13,44),(0x1780056522be463fa696,13,46),(0x65c8671fe4c2c1806b0,14,14),(0x16e87cd5dae6f83837ac,14,43),(0x2308ab55a2c2bd17cb28,14,55),(0x10cc1d30ab5816e4bb2a,15,49),(0x6366117bd222c30cdc8,16,33),(0x5e90ac7ccb1f03dd2c4,16,47),(0xdfdb8a4c6b233a73da6,16,54),(0x4099f226ea828a980d6,16,56),(0x1cd6fa8502eb13b5aed6,17,44),(0x4927033fac7c20c11c8,17,46),(0x3300b8c2a29a2d87b18,18,44),(0x6989d220a40d347652c,18,47),(0x109547180585e2acc048,18,53),(0xbcdc83647f608951f64,21,55),(0x2a3720d9db387b62878,22,22),(0xb1dbf3e486b36efb694,22,29),(0xd6b7dffa877d7c6c6d4,22,51),(0x1420183ef6c67e981cde,22,52),(0x1a0b547719c72195d8f8,22,53),(0x23011994fadae3ffa60,22,55),(0xebf1afdd078001708f2,22,56),(0x1391d56e55efdb668b40,23,35),(0x12657f7a208c9b43b98,23,47),(0xf14875f3d02767d342,23,49),(0x20526d693aa45cbc79f4,23,55),(0x123fa7a79365d469c06c,24,34),(0x565ac35f558c954ff9c,24,35),(0x643ddf345765acec8a,24,49),(0x111caf3cfc342f95bed2,24,58),(0x5a10a92b99c76d114b4,25,29),(0x3407dc8af142e7099e8,25,51),(0x4d39dbb92db0ffa4b9c,26,53),(0x14b69e9474a2979288ec,27,34),(0x27f67962df60e3297598,27,58),(0x56f17abbeb63d518f6c,29,31),(0x3d41981efe3be0b1d8,29,40),(0x8572402b8d56561fe,29,41),(0x2993dd5657ded538c8c0,29,48),(0x132670ca4581bcd3d144,30,31),(0x5f7efdc03df6f4f814,30,49),(0x13c81a9eb1578209a590,31,31),(0x234acedd68fdb2d44e18,31,35),(0x862f6ececf2294122ae,31,50),(0x35c666b7ec1f5f8efda2,31,51),(0xb3474bd0677fb068f84,32,36),(0x250a9e3ea6c7ce984b28,33,35),(0x1571e0ba186d5a1cc30,33,40),(0x4284df7a9b2c4553934,33,44),(0xc2f67517fd34b092562,33,45),(0x2d6a6d936fe3f096096,38,49),(0x62add4d2fc248648846,38,58),(0x20f6730ed9c7d6dccd3,39,47),(0x2b7f050ae97253d47e2,39,49),(0x12846c18c24253148fc,39,54),(0x1fc65751d5bc224aba8,40,47),(0x12730b05429b81f6f28,40,49),(0x1c75e838debb2ebd945,40,52),(0x29b22c6367611785430,40,55),(0xa0c82dc675294cf0f8,41,47),(0xb8dc0188bc60f2495,41,49),(0xd5dd87d4bc87fe67db,41,51),(0x6ce319bf3d23694e9b,42,47),(0xe8a15d641fee34643,42,52),(0x91cab22979c64b4894,42,55),(0x2f9e7492b6754e7adf29,43,46),(0x294ebd1716751dd103a4,44,44),(0x576aecd3b6b777bf4d94,45,45),(0x2f4516c6344cb95e9d2d,48,51),(0x9a52efadf35c1a9be6ec,48,52),(0xebeef30e09644cc98e7,51,51),(0x2c4009d4d4f1429c87b,51,58),(0x2a7fcb9eb6f48aec44d4,53,55),(0x2d6dbfdd6c6f46a3910c,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1962 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1962

namespace W113Vega13.C00.N1963
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1963
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1963.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1d6fceb4a7ead8674,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12e0205380535041f021b0219020d0a0d]⟩,⟨2,0x1a3255fd16ad26694,0x1000200110100,[.raw 2 0x1fff5df 23 0x135020537053605330a30052f052e081f020d0a0b0f13]⟩,⟨2,0x15de7177245d1490,0x1000100210100,[.raw 2 0x1fdfddf 27 0x135020a37053605330f30052f1e23061f021e020d0a0b0a031417]⟩,⟨2,0x155c6bde930a278dc,0x1001010211001,[.raw 2 0x1f77d7d 23 0x1370205380a350530052d0a23021f041e021d020e0f13]⟩,⟨2,0x2cdaac217de881e0,0x1002010111100,[.raw 2 0x1ff755f 8 0x134020304013002]⟩,⟨2,0x166c9ab3a0fddd702,0x110100201100,[.raw 2 0x35dff5f 22 0x13802012a01290128012701261421141a461901af11]⟩,⟨2,0x183c4351d387035c,0x1002010110100,[.raw 2 0x1ff75df 8 0x134020130020304]⟩,⟨2,0x6d921b43173a225e,0x110101200110,[.raw 2 0x35ddfd7 23 0x5380a350530052d0a23021f041e021d020e0f13013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1963.length) := [(0x49ceb21c6f048f4a8,3,13),(0x19ed1fb94a741f3d0,3,33),(0x2eb8acbddbac144e,3,40),(0x239bc0c9d017f7c2,3,41),(0x376e94d44b78d606,12,47),(0x128a55dc323841f4,13,13),(0xae69ba1d1f302168,13,14),(0x2bc8474a58d87854,13,18),(0xae63557c9cb1814c,13,33),(0x1bdbd77419ee794,13,40),(0x28218cc5bd81d3510,13,44),(0x4837f1b5fdf1fd072,13,45),(0x2be02ff29ae9782aa,13,56),(0x1185cee36f01ec1c,14,14),(0x7b0ec4f683acbe94,14,35),(0x22609e044bdb20a7a,14,44),(0x2c5877103c60ab38,14,47),(0xaf3255bb4191eb3a,14,53),(0xebc78fd47784b7e8,14,55),(0x99fb5d4288e7cda4,16,33),(0x4740cc36760ab9fe,16,43),(0x99b26fbd8ad5bb6a,16,47),(0xb40fee77afbe8ad2,16,51),(0x1e25e799b52e1f542,16,56),(0x19bac31f2a0c224a6,17,53),(0xabb70b585f6de144,18,55),(0xe35c310c1135550,20,51),(0x31fa54cb1fb2a82,21,46),(0x1493a8e6b8bf7233a,22,53),(0x206cdc5f533142f2,22,55),(0xf4a95554bb58a60c,23,55),(0x167ce0b53424ec12c,24,35),(0x7fd8b0a219611768,24,56),(0x952fb77513fbdb14,25,29),(0x2460ae621923f3098,25,31),(0xcc1747de4a292d96,25,46),(0x3d967695ed94a01ba,25,51),(0x37e9697b2a2b2b204,25,54),(0x24700b04d62fb6ef0,26,55),(0x147fbdd0b61032418,27,56),(0x123dc7857ad6c0ebc,29,29),(0x109512ec00211bf44,29,31),(0x1ded2f07af82381c6,29,48),(0x1e2370429df8b24b4,29,55),(0x29ebb6bb8257b0e3a,29,56),(0x1ecca1f921d429320,30,31),(0x24555ee45b50f5f6,30,54),(0x1492cf3774e6df50c,31,31),(0xccedaa95d4d8d98c,31,35),(0x443be07653b7ac1c,31,43),(0x229d882fb9955a796,31,51),(0x1d21dbd1f86c1db40,32,46),(0x2110404df763d3e90,33,35),(0x41c7285f995ada6a4,33,36),(0x27bce17754c196566,33,45),(0x899de0598a39756a,33,46),(0x453c27407390ba512,33,56),(0x3cf513f15a43bd2,38,49),(0x3c5da66e2fbb71c8,38,56),(0x4d5891cec71b7eb6,39,43),(0x639ecd5b89e4e6cf,39,45),(0x1fcbc2c3ead01485,39,47),(0x1a63e59798859602,39,49),(0x1a54fd8d1ec4fdaf,39,52),(0x5b5323ddd31a84f5,39,56),(0x9ce8952269582f6,40,47),(0x1b8565dc1b4524e8,41,51),(0x2d602edb7d44f2d3,42,52),(0xf6bb4e5ccaacdc8,42,54),(0x7cf1d3fbcf3ea45,43,48),(0xaa95b127d14b2e46,43,56),(0x79478f33b1e459244,44,44),(0x919e769be54032277,44,45),(0x1ee0fb74ec1ae5c01,45,45),(0xc3c5e2bb3fd35376,45,53),(0x13106334192f1948f,48,51),(0xf93148ef63f82ddc9,48,52),(0xa9d4a70710587342,49,54),(0x1a6ca9210d52f15ee,51,51),(0xbb20e19ae710159,51,54),(0x308df887685cfde,53,54),(0xca4df6c7bf0ba6fdf,53,55),(0x2b7e863a9ac9ddb7a,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1963 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1963

namespace W113Vega13.C00.N1964
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1964
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1964.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1ca22,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e0207040137020004]⟩,⟨2,13930,0x1001210111001,[.raw 2 0x1f7757d 10 0x12e0207020006013702]⟩,⟨2,0x2fd8c,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0x46352,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12e0205350532041f021d0219020e0a0d]⟩,⟨2,28527,0x1001010111201,[.raw 2 0x1f7757d 10 0x1340203020006013702]⟩,⟨2,0x1f582,0x1001010111200,[.raw 2 0x1f7757f 10 0x1340203040137020004]⟩,⟨2,95851,0x110101000210,[.raw 2 0x35ddff7 10 0x1370201340203020006]⟩,⟨2,19293,0x110201000110,[.raw 2 0x35fdfd7 10 0x13702012e0207020006]⟩,⟨2,0x1ba1d,0x110110201100,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1964.length) := [(14009,0,0),(29941,0,1),(29225,0,2),(29840,0,3),(30083,0,4),(29598,0,5),(30868,0,6),(29359,0,7),(29546,0,8),(31368,0,9),(29512,0,10),(30552,0,11),(28564,0,12),(57697,0,13),(0x3e4eb,0,25),(0x3dac7b,0,34),(895,0,40),(0x171355,0,46),(14728,1,1),(29840,1,2),(29572,1,3),(29470,1,4),(30354,1,5),(29414,1,6),(30142,1,7),(30330,1,8),(29209,1,9),(30310,1,10),(29102,1,11),(29945,1,12),(14565,2,2),(29467,2,3),(30139,2,4),(29717,2,5),(30517,2,6),(29516,2,7),(29723,2,8),(30976,2,9),(29556,2,10),(30341,2,11),(28885,2,12),(14425,3,3),(29874,3,4),(29934,3,5),(29816,3,6),(30116,3,7),(29954,3,8),(30053,3,9),(29974,3,10),(0xaef7f,3,11),(29745,3,12),(0x22c305,3,13),(87283,3,16),(0xf5e9ae,3,36),(0x9b854,3,43),(0x515368,3,46),(0x213e8c,3,47),(0x205414,3,53),(0x27a40,3,55),(14341,4,4),(30415,4,5),(29556,4,6),(30746,4,7),(30406,4,8),(29268,4,9),(30274,4,10),(28986,4,11),(29311,4,12),(14640,5,5),(30213,5,6),(29342,5,7),(29304,5,8),(30006,5,9),(29578,5,10),(30104,5,11),(30158,5,12),(14300,6,6),(30252,6,7),(30200,6,8),(28442,6,9),(30144,6,10),(29016,6,11),(31103,6,12),(14257,7,7),(29338,7,8),(30635,7,9),(29252,7,10),(31356,7,11),(29495,7,12),(0x4cfbe,7,47),(14664,8,8),(30004,8,9),(29619,8,10),(30147,8,11),(30166,8,12),(14831,9,9),(29174,9,10),(30248,9,11),(29998,9,12),(15086,10,10),(29374,10,11),(30719,10,12),(14557,11,11),(29791,11,12),(0x1e3fc9,11,47),(0x313b0,11,52),(14162,12,12),(0x139d4a,12,35),(20947,13,22),(0xeacf8,13,35),(0x263e2,13,44),(0xdaaae,13,46),(4786,13,47),(0x1cedf,13,51),(0x31fa2,13,52),(0x24aaa,14,43),(0x9e7c6,14,46),(0x567a3,14,47),(0x3cc95,16,35),(38909,16,43),(19030,16,44),(0x7cdd1,17,35),(0x1c097,22,43),(0x267be,22,47),(0x3cf9e,23,35),(0xfaf28,24,35),(0x242fb,25,49),(0x69e72,26,35),(5259,26,40),(89987,27,47),(269,29,40),(0x3fb2c,31,35),(49944,31,43),(12846,31,47),(0xb8477,32,36),(0x13915c,33,35),(0x53e48,33,36),(0x234f8,33,46),(0x110e25,34,51),(24277,35,38),(39186,35,39),(0x8e7e0,35,46),(0x18335c,35,54),(0x8fe43,36,51),(6960,39,43),(14965,40,43),(14886,40,47),(18942,40,51),(9518,40,52),(2305,40,53),(0x1467e8,43,48),(72867,43,55),(0x249b7f,44,46),(0x126e60,46,46),(0x3438c,46,51),(0x2d78a2,46,52),(0x5ae06,47,47),(0x9b79a,47,48),(0x1bb18,47,54),(0x8c9e9,48,51),(0x621e9,52,54),(0x317be,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(60925,![1,-2,2,0,1,-2,0,-2,-2,0,0,3,4]),(275,![12,-15,16,-2,-8,-4,-16,29,-4,40,-32,14,-15]),(130,![40,-17,14,-3,-20,19,-32,19,19,-32,9,-19,14]),(3877,![0,7,9,40,-10,-1,3,-2,-1,-4,-7,-1,0]),(863,![19,12,10,8,29,-15,-13,-25,-15,-17,-10,15,40]),(34281,![2,-1,-1,0,3,-1,-4,2,-1,3,2,3,-3]),(1189,![15,-8,21,-4,-9,-5,-20,40,-5,10,-17,-23,20]),(0x281c4,![1,1,-4,-2,2,-1,2,0,-1,4,-2,-2,1]),(646,![9,12,-37,-23,21,-9,21,-4,-9,40,-24,-17,7]),(1743,![40,20,-3,5,-12,-14,27,18,-14,-15,11,7,-14])]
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
theorem conclusion : AffineWireTree.Solves t1964 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1964

namespace W113Vega13.C00.N1966
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1966
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1966.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x10ce3713eaa17c43a9e,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c02013601350134020008]⟩,⟨2,0x8dfd2e0ab9682469ec,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053414240a23041f021d021b020e0f0f]⟩,⟨2,0x6f343e2a5465a7121a,0x1001010111200,[.raw 2 0x1f7757f 12 0x1350134012c060136020004]⟩,⟨2,0xd8ad257c872d8a1f4,0x1001010111201,[.raw 2 0x1f7757d 12 0x1350134012c020008013602]⟩,⟨2,0x4717c5452f5dd12252,0x110201000110,[.raw 2 0x35fdfd7 10 0x13602012e0207020006]⟩,⟨2,0x1c6440151220e9331a,0x110101000210,[.raw 2 0x35ddff7 12 0x1360201350134012c020008]⟩,⟨2,0x10a92ab6332eb36d94,0x110101000211,[.raw 2 0x35ddff5 12 0x13602000401350134012c06]⟩,⟨2,0x10e2b0e74b57f188a2,0x110110201100,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩,⟨2,0x1cffff57921ad5c68e,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12d020004013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1966.length) := [(0x4cc098786dbe49e16c,0,22),(0x3ddd8f16b668cf71a2,0,40),(0xe80c82ae1a01244906,3,45),(0x6d007fa08ff700bec8,13,13),(0x1724fc9e48b95d7593c,13,35),(0x4cd7ced53a593bc2df2,13,44),(0x1b218939cfaafab0526,13,46),(0x280f40463de8c18d46e,13,53),(0x2e7ce2cc81125748ea,13,54),(0x202e9202ab3a1c768c,14,14),(0x2ba1bfe91ac6cd2d710,14,35),(0x70b82a3d698bcc2cae,14,43),(0x36633b7b7c8a89c90a,14,49),(0x99201f20756d07c8,16,32),(0x3bf2ccc949a202e0c9c,16,35),(0x178bd048679e8e6298,16,43),(0x3b0df789325ff093f2,16,44),(0x37c83947c8e95b7eb6,16,47),(0xcac3379c3eed77e514,18,35),(0x56195a1864eaf31dcc,21,35),(0x3a54eec1ed014263a4,21,53),(0x1054a0688ac246765ec,23,35),(0xcc7d7c67f300a2a874,24,34),(0x44da6f57a529d50cd2,24,46),(0xeece10892fef38150,25,25),(0xf807cc36f74ef52dc0,25,35),(0x4f98cdda87b997f46,25,46),(0x6a06344684de2d1218,25,51),(0xd147a3e2b8d9b4409c,26,35),(0x1a9131b18f35b6956,26,40),(0x135153efe1fb159b4f2,26,44),(0x1ee0ebf484c29fc4fce,26,46),(0x22b61c2fc593ca98da8,27,34),(0x5eda95922dd5ab5cc,28,36),(0x24f3bcdd2b954816a,29,40),(0xf4d20c7f4a83370de,29,46),(0xf1a471039fedbcbb88,31,31),(0x7a53b3b2c9f621c59c,31,36),(0x277c7b129c19f66d384,32,36),(0x1ca3e0f1fd51c8e0b00,32,46),(0x657c7a303a65cfaedc,32,53),(0x64589bd82d43e446dbc,33,35),(0x3f38040ecf0ed78ccdc,33,36),(0x13f4a285b6221d72ee,33,43),(0xab2fdcb3c3a2dc28ec,33,44),(0x15658f50b0b97349d62,33,46),(0x290867200389012558,33,53),(0x885f14f85f40aebde,34,40),(0x861cfff17a15145068,34,51),(0x14854be1b837fc676c,35,39),(0xcaa771875c4ce2b4cc,35,44),(0x24c24211f903b528324,36,51),(0x1bd398869402a710bc,38,46),(0x103e1682cf0ad3cf56,38,53),(0x9d3052e2286f2edc,39,47),(0xd9525249acea7c402,40,43),(0x10ce62d7be22ef7a05,40,47),(0x2d15986025e8862e2,40,51),(0x14a96ad5db196e8b55,40,52),(0x2bb1eb9e242962a72,41,51),(0x1d662065a704e6b9b3,41,53),(0xa21664e5ef175e9a0,42,51),(0x7a61743b0c0ad691e,42,52),(0xe3b85f6ab7e3101fb,42,53),(0x2afcca381026a0ee8f8,43,44),(0xd311a34b2dcb4b2be9,43,46),(0x4f67120549f1a5ad49,44,45),(0x2f109f1e75fb2341bc7,44,47),(0x3b4dbafc9686729e46,44,53),(0x130cbf6ebc2516fa65,45,45),(0x5097067e733b00c64b,45,47),(0x9505666b74a6a44cd7,46,51),(0x5be7f577e025884b48,46,52),(0x27ab7401dc77824a0,48,51),(0xc5ac9c9825b0826a3b,48,52),(0xa12e0cfce676018c96,49,52),(0xe172e6b7f677a18e8c,50,50),(0xe7c0521bb9ea353b6b,50,51),(0x1842dfc40c515d39715,50,52),(0xd2ab3d24ae817bac9a,51,51),(0x109237bb9c02bad13f0,53,54),(0x109922b1f756d120e9d,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1966 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1966

namespace W113Vega13.C00.N1969
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1969
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1969.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x312f327cf3d7eb9a54d96,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053414240a23041f021d021b020e0f0f]⟩,⟨2,0xc583f266620734db2d3a,0x1001010112001,[.raw 2 0x1f775fd 6 0x13602013802]⟩,⟨2,0x2211831c62ecf604e1d82,0x1002010111001,[.raw 2 0x1ff757d 10 0x1360201380134013006]⟩,⟨2,0xd5d32c279a479e5ee54a,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201370132013006]⟩,⟨2,0x202fef585afc79a2c5f46,0x1000100211100,[.raw 2 0x1fdfd5f 19 0x12c0205350f320f301e23021b0619020d190f]⟩,⟨2,0xa55cea954cc6981b1482,0x100100121100,[.raw 2 0x37df75f 8 0x12b020137020a04]⟩,⟨2,0x12f8f40b72643e7a94cfc,0x1001010110021,[.raw 2 0x1f775fd 8 0x137022204013802]⟩,⟨2,0x5ac166cf72886aad9d2a,0x1001010110200,[.raw 2 0x1f775ff 8 0x134020138020004]⟩,⟨2,0x1161190839c4b81cf7676,0x110101001120,[.raw 2 0x35ddf5f 8 0x138020137022204]⟩,⟨2,0x41993757c13e7678227e,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13702013202]⟩,⟨2,0x6b8a0f456018df3bc1d0,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x12e02053414242823041f021d021b020e0f0f]⟩,⟨2,0x1565491cfabc950fb9ef8,0x110110201100,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩,⟨2,0x328ff82d6711d8b49db4,0x110100101120,[.raw 2 0x35df75f 8 0x138022204013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1969.length) := [(0x17a55faf4e8c0a84b0380,11,33),(0x16a946fabc865acfd5bb4,13,18),(0xa77b6037f20c9b8c4248,13,33),(0xb2f3ee2f7939f1e87879c,13,35),(0x1c61ccfd09ed9fcdcaf4,13,40),(0x5e5f8161db4b7090c82b2,13,44),(0x2abe83fb7164073eb9644,13,46),(0x334a65c506aa70d2d4df4,13,49),(0x53f26f9138fd1a619443c,13,54),(0x19037d5fc833ea63aee70,14,14),(0x3dc89a54c3e6de4973088,14,43),(0x966ace1924b0a7b6d572,14,46),(0x21ac276dd884db2a4c43a,14,53),(0x24b1e18d2f4da180d8fd4,14,54),(0x4329c75417cb90247284c,15,49),(0xd038b08542b5663f8c98,16,32),(0x8a56fd12ddb389051462,16,47),(0x30d3d1fe3eafa2630ee16,16,53),(0x4ad261fb9251ffe0f1b1e,16,56),(0x8acefa08a7f6a25bdd74,17,54),(0x253a31223bfdaa8da2e9e,18,43),(0x4d10a6a7f5e0872c1ac6c,18,44),(0x21a298d1acc95f9c6a1c6,18,47),(0x8dfdfd315882f3fb6830,18,49),(0x622d025207b07d8bd24c,18,54),(0xe023b7efe80aac512bb0,19,49),(0x7f37a288f28b23a1e20c0,20,35),(0x37273c3621a7ab514a2a4,22,36),(0x138c2aaa25e57e3f5e35c,24,34),(0x9e8ed7a0f970c506ee7d8,24,35),(0x4845a2672a600a0780538,24,49),(0x3cb20edb9f24d3fca8c88,24,54),(0x47de09e8a925c4e9f628,25,25),(0x3118ccd13c75292c1ea34,25,35),(0x1d53aa2055c70a4ef875e,25,51),(0xfa795de2f0f85d351974,25,53),(0xb90d8f8a3a7a62d59d8a,25,54),(0x22246b2e4f0929ee2fcc4,26,35),(0x494ee564601d32c42fb60,26,36),(0x1e5486e401c32786aaa28,26,46),(0xb8ac8f28acd67ec8fac2,26,49),(0x16e3c3163f78aefc8d9b4,27,34),(0x123a0ca9ab8ce7e6f55b0,27,36),(0x11427b23b0984d22d5732,27,48),(0x1b97e5604b2345447529c,27,50),(0x1cfe6e4f00d64a4d143dc,29,29),(0xb03c6fa9a1707c45b3a4,29,36),(0x3d910f32486680b4c7a6c,29,48),(0x10b735309f855a4a8e4738,31,36),(0x27b2b0bacfac26f182706,31,51),(0x7a762014cf96e53c7d264,32,36),(0x344f6d3202d0a11eb4fe,32,43),(0x5fd612657e6f47c5ae030,33,35),(0x883a8b3559cacad87c8,33,40),(0x890b8290a6e6a3cb1438,33,46),(0x922a267263d2720c5bdce,34,52),(0x79c8d29662f8f4d25a72,35,39),(0xfe8c32c4709c57eb1c6ec,36,53),(0x49d6fd0e024d3c031742,38,46),(0x38b2d4187c77baaec69,39,53),(0x6cfb2605f8d7163ebf43,40,43),(0x6572d4098ffef69dfaf4,40,47),(0x60c2434ca645b7cfb123,40,53),(0x3490f3eccf865b2d7790,40,55),(0x516d4bf47761d21dcefa,40,56),(0x17cf59909e6ef3ab6057,42,43),(0x7d31df5e6575e2965eba,42,51),(0x3d7ec0d88a76fe75fd50,42,52),(0x903d3a2f987f4c9867f,42,53),(0x303a4783cc1365b0e9194,43,43),(0x41cd747cf18139fb433f2,43,44),(0x137e9f5a9cbc07b07d9b9f,44,46),(0x13aa2867d1bde2f276c48,44,54),(0x65548e4bedf25c68e1eae,45,45),(0xbe80e51373339e353ad1,45,53),(0x14e51ca7cbe5be797f45e3,48,52),(0x3da9d9928173b71080d30,50,50),(0x4495ad908fb18e496205d,50,51),(0x4aaade2568e1ce40b4049,51,51)]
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
theorem conclusion : AffineWireTree.Solves t1969 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1969

namespace W113Vega13.C00.N1970
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1970
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1970.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0xbd25f11f8ac44aa952a,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013801350131022402060a]⟩,⟨2,0x11595fe34070719bbc924,0x1000100211100,[.raw 2 0x1fdfd5f 19 0x12c020f3805350f301e23061e021b020d190f]⟩,⟨2,0x1f4fbd9c319fd27c34dca,0x1001010210001,[.raw 2 0x1f77dfd 27 0x138020a310530052e0a2d052b0a2304200a1f021e021202101917]⟩,⟨2,0x59adbbb87fc3aa04351a,0x100100121100,[.raw 2 0x37df75f 8 0x12b020137020a04]⟩,⟨2,0x1b66ddd3dd20ea7819632,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053414240a23041f021d021b020e0f0f]⟩,⟨2,0x6d1f686c304f68c6244c,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x12e02053414242823041f021d021b020e0f0f]⟩,⟨2,0x505a827e0b5f48644ece,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13702013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1970.length) := [(0x79118edffc2999ead284,0,26),(0x2eeb9ce33f4b4a9aa5fc8,3,13),(0x7696b34214bc6599c300,12,13),(0xbc2f42baedf0ac273840,12,47),(0xe54912af8f7fa23388f4,13,18),(0x56d376ccf9ed68c05254,13,33),(0x4e9f024e98f011a7764a0,13,35),(0x15b623d7bfcbbbcc0e8,13,40),(0x29776e238b8df03bf8562,13,44),(0x7fe752c1afb83ebdf930,13,45),(0x6c4bed990508c12627cc,13,49),(0x5033c594029fcb18bfd0,14,14),(0xa23e88a41ba3b1be3858,14,35),(0x23e3dad2714456393fbd4,14,53),(0x6171f231604fc8a88b2a,15,44),(0x13517a1466d53708c8898,15,49),(0x22597c494817b9a97904,16,32),(0x3b14372503089d3e30ec,16,47),(0x3de87a891278ddc1d8,16,53),(0x10f90d48b1322eb2f74c6,17,44),(0x167ab484bc41aa4a8d29a,18,43),(0x1a276c8591f9864914ff8,18,44),(0x1be0c9e381dd7c6db79c4,18,47),(0x786272999e9cad0d0cd0,18,52),(0x12b9cf9b6518ebce5de98,18,54),(0x2022651ab41a9beb91344,18,55),(0xcc77ddb01b78f00a0c6,22,54),(0x855e128a4a762d1ada7e,22,55),(0x1f0d42c65d7ac7dd41836,22,56),(0x55408a2bd7b2b56fd80e0,24,35),(0x65dd113633459f6f29c4,24,36),(0x1e94ed21447d1960a28,25,25),(0xa93ba523d9692cee937c,25,31),(0x56fa7d9b4c48e49e71fc,25,49),(0x856fb30c7a459e5edf90,26,35),(0x10dd54d40a5f3fa70708c,26,36),(0x14e9db8fb73b76aa797c0,26,44),(0x15daeb4daf6cc83a58a32,26,49),(0x57f3b940254d1a4bcdd8,27,36),(0x501344478ac6b7cccc6e,27,56),(0x43665922a01ad9ba941a,28,44),(0xc45edb6a7c7df4790bb0,29,29),(0xf68363c5cc171423e808,29,33),(0x23cee633590c2cc65e538,29,36),(0x15311f07052952d834a14,30,31),(0x4d45534b29e4444115530,30,36),(0x13e5b98c112e15ec7c17a,30,51),(0x9dd1f81a26bb05c7c794,31,31),(0x12e64da5eef933bb1aae,32,45),(0x946a0e207be8221235c,33,33),(0x88ce418d6dfbdec04746c,33,35),(0x3be2d32341abb699104,33,40),(0x363dcb4b2e034c87c83f4,33,46),(0x328a2a067ca842c4ba86,33,53),(0x293ae69f94ea773cbcbc,33,54),(0x35d80a5cc048968cdaa4,35,38),(0x31f8920dbb7dd3ec8ca8,35,39),(0x65be76a0fc7d058165e0,35,55),(0x58d1b93a0ddeb9da6ffe2,36,47),(0xd97cbad463f26f303d,38,44),(0x1b1387fb463849a88db9,38,46),(0x8c38d59006e91bccf40,38,49),(0x6cb1210e86b5f3fb11a9,39,43),(0x2dd8f209389371c951dc,39,45),(0x22db1651952888fb454b,39,47),(0x4efcd37ec9318df0ad71,39,49),(0x4a3648423945b1edde53,39,53),(0x52d8d95702e925d574b,40,47),(0x20d85f6757e7e7eb838d,40,49),(0x110fd955bfed3038b608,40,53),(0x15f5a4b6420191f612f7,40,55),(0x73c14b8921c70a4b06e,41,49),(0x71fffbaa6d3508d2b4c2,41,53),(0x3b6d92a0d053de7959ab,42,43),(0x32995716acf363d6899e,42,51),(0x8257b5951722cf82b8f,42,56),(0x3586d14a82a5c5f745f25,44,53),(0x2f78a3377f9c8a49af141,45,45),(0x130b25bc5a57f8b469a3c,45,47),(0x2ea9cb918fd4160b62920,45,49),(0x16bb8fb2f84c22fd2ea76,47,49),(0x97d01863a3771eb03fe6c,48,52),(0x39993ac200cafa79772c2,48,56),(0x17cb4a36f3a06e0b570e1,51,51),(0x6ab5dcbfd6b56404f6fc0,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1970 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1970

namespace W113Vega13.C00.N1971
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1971
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1971.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4d9870f942b094c4,0x1000100211100,[.raw 2 0x1fdfd5f 19 0x12c0205350f320f301e23021b0619020d190f]⟩,⟨2,0x46cecdc2533b63ec,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053414240a23041f021d021b020e0f0f]⟩,⟨2,0x32908d1ff2d67bf2,0x1001010211001,[.raw 2 0x1f77d7d 27 0x13602053705330531052d052b14240a23021f021e021d040e0f17]⟩,⟨2,0x12b9db69f0282dec,0x1001020110100,[.raw 2 0x1f7f5df 8 0x134020135022404]⟩,⟨2,0xbab3ef28f99874,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013702]⟩,⟨2,0x3b3bc1be44561864,0x110100201100,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩,⟨2,0x8f09d66ad14f612,0x110101200110,[.raw 2 0x35ddfd7 27 0x53705330531052d052b14240a23021f021e021d040e0f17013602]⟩,⟨2,0x1297e0e4c940348,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12d020004013202]⟩,⟨2,0x1502db60aa7fc00,0x110110201100,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩,⟨2,0x1de87d57aa91858,0x110121001011,[.raw 2 0x35ddf75 8 0x135022404013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1971.length) := [(0x9a51664eef1c3384,12,33),(0x2114a3dabb4b3c90,13,13),(0x1637dfd4d7acebfec,13,44),(0x4b41fb735bdcb3d6,13,45),(0x6f875e7a680ca02,13,46),(0x10414467653e482d8,13,53),(0x34e48046028c2a44,13,55),(0x833e6520d84cb60,14,14),(0x252e2ccfbef4e184,14,35),(0x758caaa75f1307a,14,43),(0x104200d92bf75e7a,14,49),(0x57c33e4577f9eaa0,14,54),(0x1aabd9c05764faf2,14,55),(0x9f49c20a125d970c,15,55),(0x7caf6bae06fda2c,16,33),(0x353020ef74eb91c,16,44),(0x24ae1a8b954b29a,16,51),(0x2eb25fe381d868,16,55),(0x1cf58ceb21e79e0a,18,44),(0x1d4d19581af01aa4,18,54),(0x43892edb489aa00,20,51),(0x4b0a341017c8400,20,55),(0x157487b652b9fe0a,22,44),(0x210d9bf28286eaa4,22,54),(0x123af38d5a42572,23,54),(0x1907c5c0c5ab82b8,24,25),(0x6d1050c954406974,24,55),(0x3ce31a1a9227dfc4,25,26),(0x31d3a2c69416c3f0,25,31),(0x91866983c8851b00,25,51),(0xcb8f2c360eecc89c,26,36),(0x371011e74cf8d7f2,26,46),(0x43892edb489aa00,26,49),(0x443f70a951b35d50,27,34),(0x2a5ec5fdb8cbfee4,27,51),(0x27ff165084045de2,29,29),(0x899132c4b065f1e,29,34),(0x16b707ecbacbfe86,29,36),(0x23f7b15f1909a629,29,48),(0x13b62e4eb703f2b1,29,51),(0x415072e7ac9b19bc,29,54),(0x80fa6ac5cbf61ffe,29,55),(0x36201d3c73cd6334,30,31),(0x479d3af5c71e02f8,31,31),(0x27e4541cc084a124,31,36),(0x16cbe4387f11c500,31,51),(0x3bf7c4f931d04170,31,55),(0x9caf3ebde88993c,32,36),(0x5093c4118d3db03e,32,46),(0x71dc130a3393dc50,33,36),(0x7e43a7baeabde412,33,45),(0xcf37ba5199a96e4,33,53),(0xbad16763f9c4f508,33,55),(0x10d4613eecb6827b2,35,44),(0x3a9ff8ac92947200,36,47),(0x220d563a24ece894c,36,51),(0x9aa881253dc9cd,38,45),(0x51f89c5b65370c8,39,43),(0x3802a72944f9840,39,44),(0x1707ab82dbed6b88,39,45),(0x45b5a97729ee977,39,47),(0x1183a9bc65e8651,39,49),(0x1365552bd5fdf1dc,39,55),(0xa0d2c860c9fea3,40,53),(0x1f7d1a3ce788993,41,51),(0xa9317bdcf3ed5db,41,53),(0xcc1bc0cf9cd900,42,43),(0xac0d6c561febab9,42,52),(0xabf2ce05bc50cbb,42,53),(0xd371404bf7272a04,44,45),(0xca99f3106899d218,44,53),(0x18d941bb2990082b1,44,54),(0x11fc773bbcd6bf6e,45,45),(0x12c28d0405f2100,45,47),(0x12c28d0405f2100,46,47),(0x7c5f743cfdf035ea,46,52),(0x508c75941f245599,46,54),(0x1819631ec7142fa33,48,52),(0x1f92bf9e3fdb974c,49,52),(0x5bb3425cf53be81,51,51),(0x2e9aadeedf4b135c,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1971 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1971

namespace W113Vega13.C00.N1974
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1974
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1974.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1f56eb531f303fa1b8,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0x20312764cedb75ea74,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e0207040136020004]⟩,⟨2,0x13db2d9b8cc3eb54d8,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e0201360207020006]⟩,⟨2,0x356701cb3ce74696c,0x1000210111100,[.raw 2 0x1ff755f 8 0x135022404013002]⟩,⟨2,0x8c6f376fb085fdb3c,0x110201000110,[.raw 2 0x35fdfd7 10 0x13602012e0207020006]⟩,⟨2,0xf3e8a063b0a9be4c,0x1001010111201,[.raw 2 0x1f7757d 8 0x135020004013602]⟩,⟨2,0x3396bfbba18086354,0x110101000210,[.raw 2 0x35ddff7 8 0x136020135020004]⟩,⟨2,0xa0369f339965d1f84,0x1001010111200,[.raw 2 0x1f7757f 8 0x135020136020004]⟩,⟨2,0x6932158eb2e4cbcc4,0x110101000211,[.raw 2 0x35ddff5 8 0x136020004013502]⟩,⟨2,0x11df7cf32440f07dd4,0x1000100211100,[.raw 2 0x1fdfd5f 10 0x12c0201300223020706]⟩,⟨2,0xc88462536d57fccc0,0x110110201100,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1974.length) := [(0x5de0c8aec1b625818,0,40),(0x5c0144e632bde100c,3,41),(0x84b6a86a8461a818,3,42),(0x5e033b4373648905f0,7,51),(0xc9a7820dfffeca9e8c,12,53),(0x8c5f73efb579c1c68,13,13),(0x4380dc0a2015337d8,13,14),(0x9cf9ef306aebbeea0,13,32),(0x2068c1a6c7afafb21c,13,43),(0x10b62b9d81899ead3c,13,45),(0x86643e9852a73feca4,13,46),(0x305a3b9b2e240e4c92,13,47),(0x6d236068cfd6ae68c,13,53),(0x46d0efdafba1cead0,14,26),(0xa34086bd4cd25c5174,14,35),(0x134307e4fefcf044dc,14,43),(0x2959b1f7419b15cd50,14,44),(0x2d96f7af8d1a89b1c,14,45),(0x1bdcfc0eacc603c98,14,47),(0x46cc9d16d80111bc00,15,52),(0x766f4df3a9e5bf1f9c,16,35),(0xbada0416ad55e7e2a,16,52),(0x8acb91816a916cbe74,16,53),(0xae33de0695c7ac494,18,46),(0x3277c5f5b7862db9c,19,35),(0xe6348a48159a504,22,22),(0x1a2c9199ea0c68d8b0,22,34),(0x3307e9aab03f5b9d34,23,35),(0x1f3f9956d4328e4838,24,35),(0x1c2b96b30462d9e728,24,47),(0x3c0fe400a2f86cff0,25,25),(0x2ebd3ecc299442f158,25,35),(0xd16de4eb1cd003eb0,25,51),(0x9a0314e8507bd01ffe,25,52),(0x85c3e0b3102004c3fc,25,53),(0x96087ae81b98724b0,26,35),(0x4c4f7c6c8fb272fc38,27,34),(0x853532cbf59af8734,27,50),(0x3fe1db4d88ceb868c4,27,51),(0x102a9b0a63daaf8e58,28,34),(0x57e1fa6112e635a348,29,34),(0x65ac5344d37490c,29,40),(0x3277c5f5b7862db9c,29,43),(0x240e9d09346a05934,29,51),(0x2556e0f06ca0504ba0,31,35),(0x4305c3b0946eb986dc,31,50),(0x21a451778846b92744,32,46),(0x387e2cdd9f5d1f839a,32,52),(0xa3a25a79d637efb028,33,35),(0x62a5c13e1b85f74c5e,33,52),(0xc91d08b2ec0aa88e30,34,51),(0xb5e0cf5944741e26e,35,41),(0x378ed1394fca7dd9c,35,42),(0x18249013aafcbf317c6,35,44),(0x16425fd22850a5b543e,36,52),(0x160467d5825f4ff7,38,47),(0x14034842ed885f3c7,39,47),(0x3555a38c1948bfb,40,40),(0x50f5c72cf1de1c7e0,40,43),(0x32d563305bb2de8c1,40,47),(0x9beeda8afaf5367d4,40,53),(0x125b8ba622682f1a0,41,51),(0x20383c19bd6c8f114,41,52),(0x1fb934dd7809feca5,42,47),(0x1e2ce919e787a39d,42,52),(0x4dfdd09d39a035511d,43,43),(0x7e2b6ee64acf72506,43,44),(0x2b34de0e838fedd672,43,46),(0x7b43eb3a0eb0e7935e,43,49),(0xbc9147cf0db75a0350,44,44),(0xa5bb2af99464a7548,44,45),(0xa87826fce8e9eff42c,44,46),(0x2b1629673999f2384e,44,52),(0x86e3400b710743b15,45,45),(0xd7c44f488830c6ca9,46,46),(0xb704a0dc3bb8194a92,46,53),(0x2cec2e16d0e841fae8,47,49),(0x230bc95c3d14ca66ec,50,50),(0x4f8ec25b798312a306,51,51),(0x33b652ec1e4a1d2bd5,52,54),(0x1fb68d1651068cb718,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1974 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1974

namespace W113Vega13.C00.N1975
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1975
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1975.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x6c75e,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,19427,0x1002010111100,[.raw 2 0x1ff755f 6 0x13502013002]⟩,⟨2,0x1ebee,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b0205360a34053305320531052f0a2404190215040e0f15]⟩,⟨2,0x3b457,0x1001010211001,[.raw 2 0x1f77d7d 25 0x1360205340a330a310a2b14240a23021f021e040e020d0f15]⟩,⟨2,0x28eb9,0x110110201100,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1975.length) := [(10392,0,0),(21992,0,1),(22030,0,2),(22233,0,3),(20903,0,4),(21798,0,5),(21638,0,6),(22045,0,7),(21120,0,8),(21150,0,9),(21616,0,10),(21321,0,11),(21375,0,12),(10406,1,1),(21848,1,2),(21345,1,3),(21597,1,4),(21411,1,5),(20630,1,6),(21220,1,7),(21804,1,8),(21607,1,9),(21710,1,10),(21557,1,11),(21986,1,12),(0xb8134,1,51),(10108,2,2),(20701,2,3),(22339,2,4),(21124,2,5),(22655,2,6),(21092,2,7),(21615,2,8),(21754,2,9),(21042,2,10),(21680,2,11),(20795,2,12),(10363,3,3),(22136,3,4),(21115,3,5),(21865,3,6),(21016,3,7),(21798,3,8),(21826,3,9),(21313,3,10),(21663,3,11),(21316,3,12),(0x3e62a5,3,36),(10387,4,4),(21769,4,5),(21054,4,6),(21949,4,7),(21342,4,8),(21263,4,9),(21807,4,10),(21410,4,11),(21784,4,12),(0x2de349,4,52),(10687,5,5),(21649,5,6),(21268,5,7),(21659,5,8),(21687,5,9),(21428,5,10),(21587,5,11),(21473,5,12),(9978,6,6),(21483,6,7),(21713,6,8),(21445,6,9),(21993,6,10),(21420,6,11),(22451,6,12),(0x372a8,6,49),(10584,7,7),(21753,7,8),(21718,7,9),(21436,7,10),(21605,7,11),(21526,7,12),(0x1b238c,7,47),(0x241e3e,7,49),(0x5abdf4,7,51),(0x674277,7,52),(10637,8,8),(21361,8,9),(21428,8,10),(21408,8,11),(21337,8,12),(10708,9,9),(21557,9,10),(21464,9,11),(21534,9,12),(0xfefa2,9,51),(10646,10,10),(21510,10,11),(21209,10,12),(10746,11,11),(21540,11,12),(0x14c3bb,11,44),(10502,12,12),(0x19512,13,35),(0x45373,13,47),(0x33634,13,49),(0x76c1b,13,52),(0x4426f,13,54),(79892,14,14),(22642,14,22),(23501,14,24),(3235,14,25),(0x349c5,14,26),(0x4f497,14,31),(6035,14,39),(0x67f6a,14,43),(0x3825b,14,44),(0x4a129,14,49),(0x39cdd,14,51),(0x7b68d,14,53),(98147,16,33),(0x39062,16,44),(92849,22,25),(0x100bd8,24,35),(0x4e406,24,54),(64884,25,26),(36577,25,31),(0x24845,25,53),(77912,25,54),(5859,26,36),(84797,26,54),(63333,27,51),(42479,29,48),(0x3bfe3,29,50),(17249,30,49),(0x38286,31,37),(16647,31,39),(527,31,42),(0x75528,31,50),(0x40b25,31,54),(6326,32,39),(11435,32,50),(0x3904c,33,34),(8261,33,39),(0x8d40c,33,46),(0x8e3f3,33,52),(0x3b691,33,54),(0x15c382,35,46),(0x6f5c4,35,47),(0x7d511,36,49),(0x31e3b5,36,53),(90961,37,43),(49690,37,49),(0xef19f,37,53),(40674,39,43),(50514,39,49),(9747,40,43),(846,40,49),(0x41725,43,50),(0x9b8bb,43,52),(0x1ab8e4,44,45),(0x1b276c,44,46),(0x39147,44,54),(0x18d35,45,45),(0x80984,46,53),(37766,47,47),(0x74da3,47,49),(0x636a2,47,50),(0x19478,47,51),(0x16ea19,48,51),(0xde192,49,51),(0x11f140,49,52),(0x687f4,51,52),(0x7b0b3,52,53),(0x76976,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x25e4c,![1,2,0,-1,-1,0,-3,2,1,3,0,0,-4]),(2982,![25,4,2,0,-12,4,10,4,5,-8,-7,-40,5]),(856,![40,-37,-1,-27,15,-14,-35,-24,23,14,8,6,23]),(3026,![15,11,-40,-24,24,-11,36,-11,3,8,-13,5,-21])]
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
theorem conclusion : AffineWireTree.Solves t1975 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1975

namespace W113Vega13.C00.N1976
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1976
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1976.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x111b4c6d1b67df4,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e0201350207020206]⟩,⟨2,0xf8898528e30c2c,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e0207040135020204]⟩,⟨2,0xe503d01324f32e,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020130020704]⟩,⟨2,0x10ce18702ef430,0x1000210111100,[.raw 2 0x1ff755f 8 0x12c020704013002]⟩,⟨2,0xd18a3756f26d22,0x100100211100,[.raw 2 0x37dfd5f 24 0x12b024b351934322f01290228022728191416321501e113]⟩,⟨2,0x1155ba2fdd45f40,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x28cf8ab3fe3616,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0xc6f0c858363da,0x110201000111,[.raw 2 0x35fdfd5 10 0x135020204012e020704]⟩,⟨2,0x1b5f369ec150ec,0x110211000111,[.raw 2 0x35f5fd5 10 0x1350207020206012e02]⟩,⟨2,0x82a3cb584b9a6,0x110110201100,[.raw 2 0x35d7f5f 8 0x13202012d020004]⟩,⟨2,0xe69c19a875f68,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12d020004013202]⟩,⟨2,0xa99404f303acc,0x111011200011,[.raw 2 0x3575ff5 10 0x1300223020706012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1976.length) := [(0xcc432c15efb3d30,3,13),(0x87d2c0027d470,3,23),(0x34da37de3de024c,3,24),(0x2877e1409d92e28,3,25),(0x196f720c0c94f58,3,32),(0x90d25aa7a84da2,3,38),(0x79d84a55d42f2,3,40),(0x26820981e965e84e,3,44),(0x1e2c509eb6a8878,6,25),(0x97c4464b9d3160,13,13),(0x3fa5beab88428c,13,14),(0x4f9c864889698c,13,18),(0x867b8175b051d8,13,26),(0x1a4237d3ff125a4,13,35),(0x305b24d25a99016,13,43),(0x1c043ea56ddccc8,13,46),(0x1e76558eed3abfe,13,47),(0x36c3a35c483d4e,13,51),(0x1897eb8bba89ac,14,14),(0x5c27e60e625650,14,17),(0x51f75f630f5564,14,24),(0x462a34fcb47b5c,14,26),(0xe6d82fb9a1dd46,14,43),(0x1e2f3162eca32b4,14,44),(0xf1597cf03dc0d0,14,45),(0x3abe72d49ce8d0,16,35),(0x13b4d6551e72c6,16,47),(0xf05831037d9c9a,17,44),(0x16fe301f1df810c,18,43),(0xa750d2c805d1e,19,47),(0x1dd75329bcf2a70,20,35),(0x14ea1a5900ba3c,20,47),(0x5422dcc696b1b6,20,51),(0x8f2ece579abe2c,21,35),(0x2db27fa210e8208,22,35),(0x26cd7ffe6388524,23,35),(0x1268d715dffc6b0,23,44),(0x1445f15d967fc58,23,47),(0x5422dcc696b1b6,23,51),(0x3e362513c6dc4,24,38),(0x1947ebcf4bde6e0,24,47),(0xf7b774f935d00,25,25),(0x12e4807ca5b5b64,25,35),(0x54a45a75cc71e4,25,45),(0x2a5da035938b1a,25,51),(0x2399a42ca5fdb96,25,52),(0x1fc8777b8bd94c0,26,52),(0xc8d7acdbaed516,26,53),(0x2c4f9603c6dabb6,27,51),(0x794ff0ec025822,29,43),(0x223f975622434d8,31,31),(0x3d036fa50d49c70,31,35),(0xb7a25d0e99e24a,31,43),(0xe18191670209c0,31,50),(0x606c9791abe8c,31,51),(0x505c42483e6a66,31,53),(0x14cbd2d38990dc0,32,46),(0x9b2ba943494dbf0,33,35),(0x5537266fe2f1b8,33,46),(0x216dbe7130c6ea0,33,47),(0x54a45a75cc71e4,33,49),(0xa7e642c23607b42,33,53),(0x183671fc397af0,35,41),(0x5a4718e618c2b4,35,42),(0xc617bba12ea398,35,52),(0xa337efbd4578a,38,44),(0x2d40bc70c46518,39,43),(0x24d6d9901bb9b9,39,47),(0x1c7d669300bb07,41,47),(0x2a3a36e23fbbbe,41,51),(0x2ad14e64f6748c,42,47),(0x689638df2e6a8c0,43,43),(0x5145069d2869ed0,44,44),(0x2e0619b6aff70b8,44,45),(0x1caa7b05660c884,44,47)]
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
theorem conclusion : AffineWireTree.Solves t1976 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1976

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve1976 : AffineWireTree.Solves t1976 goal := N1976.conclusion
theorem solve1975 : AffineWireTree.Solves t1975 goal := N1975.conclusion
theorem solve1974 : AffineWireTree.Solves t1974 goal := N1974.conclusion
theorem solve1973 : AffineWireTree.Solves t1973 goal := AffineWireTree.combine t1973 l1973 goal solve1974 solve1975
theorem solve1972 : AffineWireTree.Solves t1972 goal := AffineWireTree.combine t1972 l1972 goal solve1973 solve1976
theorem solve1971 : AffineWireTree.Solves t1971 goal := N1971.conclusion
theorem solve1970 : AffineWireTree.Solves t1970 goal := N1970.conclusion
theorem solve1969 : AffineWireTree.Solves t1969 goal := N1969.conclusion
theorem solve1968 : AffineWireTree.Solves t1968 goal := AffineWireTree.combine t1968 l1968 goal solve1969 solve1970
theorem solve1967 : AffineWireTree.Solves t1967 goal := AffineWireTree.combine t1967 l1967 goal solve1968 solve1971
theorem solve1966 : AffineWireTree.Solves t1966 goal := N1966.conclusion
theorem solve1965 : AffineWireTree.Solves t1965 goal := AffineWireTree.combine t1965 l1965 goal solve1966 solve1967
theorem solve1964 : AffineWireTree.Solves t1964 goal := N1964.conclusion
theorem solve1963 : AffineWireTree.Solves t1963 goal := N1963.conclusion
theorem solve1962 : AffineWireTree.Solves t1962 goal := N1962.conclusion
theorem solve1961 : AffineWireTree.Solves t1961 goal := N1961.conclusion
theorem solve1960 : AffineWireTree.Solves t1960 goal := N1960.conclusion
theorem solve1959 : AffineWireTree.Solves t1959 goal := AffineWireTree.combine t1959 l1959 goal solve1960 solve1961
theorem solve1958 : AffineWireTree.Solves t1958 goal := AffineWireTree.combine t1958 l1958 goal solve1959 solve1962
theorem solve1957 : AffineWireTree.Solves t1957 goal := N1957.conclusion
theorem solve1956 : AffineWireTree.Solves t1956 goal := AffineWireTree.combine t1956 l1956 goal solve1957 solve1958
theorem solve1955 : AffineWireTree.Solves t1955 goal := AffineWireTree.combine t1955 l1955 goal solve1956 solve1963
theorem solve1954 : AffineWireTree.Solves t1954 goal := AffineWireTree.combine t1954 l1954 goal solve1955 solve1964
theorem solve1953 : AffineWireTree.Solves t1953 goal := N1953.conclusion
theorem solve1952 : AffineWireTree.Solves t1952 goal := AffineWireTree.combine t1952 l1952 goal solve1953 solve1954
theorem solve1951 : AffineWireTree.Solves t1951 goal := AffineWireTree.combine t1951 l1951 goal solve1952 solve1965
theorem solve1950 : AffineWireTree.Solves t1950 goal := AffineWireTree.combine t1950 l1950 goal solve1951 solve1972
theorem solve1949 : AffineWireTree.Solves t1949 goal := N1949.conclusion
theorem solve1948 : AffineWireTree.Solves t1948 goal := N1948.conclusion
theorem solve1947 : AffineWireTree.Solves t1947 goal := AffineWireTree.combine t1947 l1947 goal solve1948 solve1949
theorem solve1946 : AffineWireTree.Solves t1946 goal := N1946.conclusion
theorem solve1945 : AffineWireTree.Solves t1945 goal := N1945.conclusion
theorem solve1944 : AffineWireTree.Solves t1944 goal := AffineWireTree.combine t1944 l1944 goal solve1945 solve1946
theorem solve1943 : AffineWireTree.Solves t1943 goal := AffineWireTree.combine t1943 l1943 goal solve1944 solve1947
theorem solve1942 : AffineWireTree.Solves t1942 goal := N1942.conclusion
theorem solve1941 : AffineWireTree.Solves t1941 goal := N1941.conclusion
theorem solve1940 : AffineWireTree.Solves t1940 goal := AffineWireTree.combine t1940 l1940 goal solve1941 solve1942
theorem solve1939 : AffineWireTree.Solves t1939 goal := N1939.conclusion
theorem solve1938 : AffineWireTree.Solves t1938 goal := N1938.conclusion
theorem solve1937 : AffineWireTree.Solves t1937 goal := N1937.conclusion
theorem solve1936 : AffineWireTree.Solves t1936 goal := AffineWireTree.combine t1936 l1936 goal solve1937 solve1938
theorem solve1935 : AffineWireTree.Solves t1935 goal := AffineWireTree.combine t1935 l1935 goal solve1936 solve1939
theorem solve1934 : AffineWireTree.Solves t1934 goal := AffineWireTree.combine t1934 l1934 goal solve1935 solve1940
theorem solve1933 : AffineWireTree.Solves t1933 goal := N1933.conclusion
theorem solve1932 : AffineWireTree.Solves t1932 goal := N1932.conclusion
theorem solve1931 : AffineWireTree.Solves t1931 goal := AffineWireTree.combine t1931 l1931 goal solve1932 solve1933
theorem solve1930 : AffineWireTree.Solves t1930 goal := AffineWireTree.combine t1930 l1930 goal solve1931 solve1934
theorem solve1929 : AffineWireTree.Solves t1929 goal := AffineWireTree.combine t1929 l1929 goal solve1930 solve1943
theorem solve1928 : AffineWireTree.Solves t1928 goal := N1928.conclusion
theorem solve1927 : AffineWireTree.Solves t1927 goal := N1927.conclusion
theorem solve1926 : AffineWireTree.Solves t1926 goal := N1926.conclusion
theorem solve1925 : AffineWireTree.Solves t1925 goal := N1925.conclusion
theorem solve1924 : AffineWireTree.Solves t1924 goal := AffineWireTree.combine t1924 l1924 goal solve1925 solve1926
theorem solve1923 : AffineWireTree.Solves t1923 goal := AffineWireTree.combine t1923 l1923 goal solve1924 solve1927
theorem solve1922 : AffineWireTree.Solves t1922 goal := N1922.conclusion
theorem solve1921 : AffineWireTree.Solves t1921 goal := N1921.conclusion
theorem solve1920 : AffineWireTree.Solves t1920 goal := N1920.conclusion
theorem solve1919 : AffineWireTree.Solves t1919 goal := N1919.conclusion
theorem solve1918 : AffineWireTree.Solves t1918 goal := AffineWireTree.combine t1918 l1918 goal solve1919 solve1920
theorem solve1917 : AffineWireTree.Solves t1917 goal := AffineWireTree.combine t1917 l1917 goal solve1918 solve1921
theorem solve1916 : AffineWireTree.Solves t1916 goal := AffineWireTree.combine t1916 l1916 goal solve1917 solve1922
theorem solve1915 : AffineWireTree.Solves t1915 goal := AffineWireTree.combine t1915 l1915 goal solve1916 solve1923
theorem solve1914 : AffineWireTree.Solves t1914 goal := N1914.conclusion
theorem solve1913 : AffineWireTree.Solves t1913 goal := AffineWireTree.combine t1913 l1913 goal solve1914 solve1915
theorem solve1912 : AffineWireTree.Solves t1912 goal := AffineWireTree.combine t1912 l1912 goal solve1913 solve1928
theorem solve1911 : AffineWireTree.Solves t1911 goal := N1911.conclusion
theorem solve1910 : AffineWireTree.Solves t1910 goal := N1910.conclusion
theorem solve1909 : AffineWireTree.Solves t1909 goal := AffineWireTree.combine t1909 l1909 goal solve1910 solve1911
theorem solve1908 : AffineWireTree.Solves t1908 goal := AffineWireTree.combine t1908 l1908 goal solve1909 solve1912
theorem solve1907 : AffineWireTree.Solves t1907 goal := AffineWireTree.combine t1907 l1907 goal solve1908 solve1929
theorem solve1906 : AffineWireTree.Solves t1906 goal := N1906.conclusion
theorem solve1905 : AffineWireTree.Solves t1905 goal := N1905.conclusion
theorem solve1904 : AffineWireTree.Solves t1904 goal := N1904.conclusion
theorem solve1903 : AffineWireTree.Solves t1903 goal := AffineWireTree.combine t1903 l1903 goal solve1904 solve1905
theorem solve1902 : AffineWireTree.Solves t1902 goal := N1902.conclusion
theorem solve1901 : AffineWireTree.Solves t1901 goal := AffineWireTree.combine t1901 l1901 goal solve1902 solve1903
theorem solve1900 : AffineWireTree.Solves t1900 goal := AffineWireTree.combine t1900 l1900 goal solve1901 solve1906
theorem solve1899 : AffineWireTree.Solves t1899 goal := N1899.conclusion
theorem solve1898 : AffineWireTree.Solves t1898 goal := N1898.conclusion
theorem solve1897 : AffineWireTree.Solves t1897 goal := N1897.conclusion
theorem solve1896 : AffineWireTree.Solves t1896 goal := AffineWireTree.combine t1896 l1896 goal solve1897 solve1898
theorem solve1895 : AffineWireTree.Solves t1895 goal := AffineWireTree.combine t1895 l1895 goal solve1896 solve1899
theorem solve1894 : AffineWireTree.Solves t1894 goal := AffineWireTree.combine t1894 l1894 goal solve1895 solve1900
theorem solve1893 : AffineWireTree.Solves t1893 goal := N1893.conclusion
theorem solve1892 : AffineWireTree.Solves t1892 goal := N1892.conclusion
theorem solve1891 : AffineWireTree.Solves t1891 goal := N1891.conclusion
theorem solve1890 : AffineWireTree.Solves t1890 goal := N1890.conclusion
theorem solve1889 : AffineWireTree.Solves t1889 goal := AffineWireTree.combine t1889 l1889 goal solve1890 solve1891
theorem solve1888 : AffineWireTree.Solves t1888 goal := AffineWireTree.combine t1888 l1888 goal solve1889 solve1892
theorem solve1887 : AffineWireTree.Solves t1887 goal := N1887.conclusion
theorem solve1886 : AffineWireTree.Solves t1886 goal := AffineWireTree.combine t1886 l1886 goal solve1887 solve1888
theorem solve1885 : AffineWireTree.Solves t1885 goal := N1885.conclusion
theorem solve1884 : AffineWireTree.Solves t1884 goal := AffineWireTree.combine t1884 l1884 goal solve1885 solve1886
theorem solve1883 : AffineWireTree.Solves t1883 goal := AffineWireTree.combine t1883 l1883 goal solve1884 solve1893
theorem solve1882 : AffineWireTree.Solves t1882 goal := AffineWireTree.combine t1882 l1882 goal solve1883 solve1894
theorem solve1881 : AffineWireTree.Solves t1881 goal := N1881.conclusion
theorem solve1880 : AffineWireTree.Solves t1880 goal := N1880.conclusion
theorem solve1879 : AffineWireTree.Solves t1879 goal := AffineWireTree.combine t1879 l1879 goal solve1880 solve1881
theorem solve1878 : AffineWireTree.Solves t1878 goal := N1878.conclusion
theorem solve1877 : AffineWireTree.Solves t1877 goal := N1877.conclusion
theorem solve1876 : AffineWireTree.Solves t1876 goal := AffineWireTree.combine t1876 l1876 goal solve1877 solve1878
theorem solve1875 : AffineWireTree.Solves t1875 goal := N1875.conclusion
theorem solve1874 : AffineWireTree.Solves t1874 goal := AffineWireTree.combine t1874 l1874 goal solve1875 solve1876
theorem solve1873 : AffineWireTree.Solves t1873 goal := AffineWireTree.combine t1873 l1873 goal solve1874 solve1879
theorem solve1872 : AffineWireTree.Solves t1872 goal := AffineWireTree.combine t1872 l1872 goal solve1873 solve1882
theorem solve1871 : AffineWireTree.Solves t1871 goal := N1871.conclusion
theorem solve1870 : AffineWireTree.Solves t1870 goal := N1870.conclusion
theorem solve1869 : AffineWireTree.Solves t1869 goal := N1869.conclusion
theorem solve1868 : AffineWireTree.Solves t1868 goal := AffineWireTree.combine t1868 l1868 goal solve1869 solve1870
theorem solve1867 : AffineWireTree.Solves t1867 goal := N1867.conclusion
theorem solve1866 : AffineWireTree.Solves t1866 goal := AffineWireTree.combine t1866 l1866 goal solve1867 solve1868
theorem solve1865 : AffineWireTree.Solves t1865 goal := AffineWireTree.combine t1865 l1865 goal solve1866 solve1871
theorem solve1864 : AffineWireTree.Solves t1864 goal := N1864.conclusion
theorem solve1863 : AffineWireTree.Solves t1863 goal := N1863.conclusion
theorem solve1862 : AffineWireTree.Solves t1862 goal := N1862.conclusion
theorem solve1861 : AffineWireTree.Solves t1861 goal := AffineWireTree.combine t1861 l1861 goal solve1862 solve1863
theorem solve1860 : AffineWireTree.Solves t1860 goal := AffineWireTree.combine t1860 l1860 goal solve1861 solve1864
theorem solve1859 : AffineWireTree.Solves t1859 goal := AffineWireTree.combine t1859 l1859 goal solve1860 solve1865
theorem solve1858 : AffineWireTree.Solves t1858 goal := AffineWireTree.combine t1858 l1858 goal solve1859 solve1872
theorem solve1857 : AffineWireTree.Solves t1857 goal := AffineWireTree.combine t1857 l1857 goal solve1858 solve1907
theorem solve1856 : AffineWireTree.Solves t1856 goal := AffineWireTree.combine t1856 l1856 goal solve1857 solve1950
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
    have v1826 : Valid t1826 x := by
      refine push_valid 38 t1788 ⟨negLinear l1788, true⟩ x v1788 ?_
      change 0 < evalLinear (negLinear l1788) x
      rw [evalLinear_neg, e1788]
      exact neg_pos.mpr (hneg 2521 (by decide))
    have e1826 : evalLinear l1826 x = signedMass w 4691 := eval_mask w 4691 l1826 (by decide +kernel)
    have v1856 : Valid t1856 x := by
      refine push_valid 38 t1826 ⟨negLinear l1826, true⟩ x v1826 ?_
      change 0 < evalLinear (negLinear l1826) x
      rw [evalLinear_neg, e1826]
      exact neg_pos.mpr (hneg 4691 (by decide))
    exact solve1856 x (fun j => hw.nonneg _) (weights_mass w hw) v1856
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
