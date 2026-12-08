import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
def t2 := AffineClosure.positive t1 l1
def l2 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t3 := AffineClosure.positive t2 l2
def l3 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t17 := AffineClosure.negative t3 l3
def l17 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t18 := AffineClosure.positive t17 l17
def l18 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t19 := AffineClosure.positive t18 l18
def l19 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,1,1,1,-1]
def t20 := AffineClosure.positive t19 l19
def l20 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t21 := AffineClosure.positive t20 l20
def l21 : Linear 13 := ![-1,1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t22 := AffineClosure.positive t21 l21
def l22 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t23 := AffineClosure.positive t22 l22
def l23 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t24 := AffineClosure.positive t23 l23
def t25 := AffineClosure.negative t23 l23
def t26 := AffineClosure.negative t22 l22
def l26 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t27 := AffineClosure.positive t26 l26
def l27 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t28 := AffineClosure.positive t27 l27
def l28 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t29 := AffineClosure.positive t28 l28
def t30 := AffineClosure.negative t28 l28
def t31 := AffineClosure.negative t27 l27
def l31 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t32 := AffineClosure.positive t31 l31
def t33 := AffineClosure.negative t31 l31
def t34 := AffineClosure.negative t26 l26
def l34 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t35 := AffineClosure.positive t34 l34
def t36 := AffineClosure.negative t34 l34
def l36 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,1,1,1,-1,1,-1]
def t37 := AffineClosure.positive t36 l36
def t38 := AffineClosure.negative t36 l36
def t39 := AffineClosure.negative t21 l21
def l39 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t40 := AffineClosure.positive t39 l39
def l40 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t41 := AffineClosure.positive t40 l40
def l41 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t42 := AffineClosure.positive t41 l41
def l42 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t43 := AffineClosure.positive t42 l42
def t44 := AffineClosure.negative t42 l42
def t45 := AffineClosure.negative t41 l41
def l45 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t46 := AffineClosure.positive t45 l45
def t47 := AffineClosure.negative t45 l45
def l47 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t48 := AffineClosure.positive t47 l47
def t49 := AffineClosure.negative t47 l47
def t50 := AffineClosure.negative t40 l40
def l50 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,-1,-1,1,1]
def t51 := AffineClosure.positive t50 l50
def t52 := AffineClosure.negative t50 l50
def t53 := AffineClosure.negative t39 l39
def l53 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t54 := AffineClosure.positive t53 l53
def l54 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,1,-1,1]
def t55 := AffineClosure.positive t54 l54
def l55 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t56 := AffineClosure.positive t55 l55
def l56 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t57 := AffineClosure.positive t56 l56
def t58 := AffineClosure.negative t56 l56
def l58 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t59 := AffineClosure.positive t58 l58
def t60 := AffineClosure.negative t58 l58
def t61 := AffineClosure.negative t55 l55
def l61 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t62 := AffineClosure.positive t61 l61
def t63 := AffineClosure.negative t61 l61
def l63 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t64 := AffineClosure.positive t63 l63
def t65 := AffineClosure.negative t63 l63
def t66 := AffineClosure.negative t54 l54
def l66 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t67 := AffineClosure.positive t66 l66
def t68 := AffineClosure.negative t66 l66
def l68 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t69 := AffineClosure.positive t68 l68
def t70 := AffineClosure.negative t68 l68
def t71 := AffineClosure.negative t53 l53
def l71 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t72 := AffineClosure.positive t71 l71
def l72 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t73 := AffineClosure.positive t72 l72
def t74 := AffineClosure.negative t72 l72
def l74 : Linear 13 := ![-1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t75 := AffineClosure.positive t74 l74
def t76 := AffineClosure.negative t74 l74
def t77 := AffineClosure.negative t71 l71
def l77 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t78 := AffineClosure.positive t77 l77
def t79 := AffineClosure.negative t77 l77
def t80 := AffineClosure.negative t20 l20
def l80 : Linear 13 := ![1,-1,-1,-1,-1,1,1,1,-1,1,-1,1,-1]
def t81 := AffineClosure.positive t80 l80
def l81 : Linear 13 := ![-1,1,1,-1,-1,1,1,-1,1,-1,-1,1,1]
def t82 := AffineClosure.positive t81 l81
def l82 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t83 := AffineClosure.positive t82 l82
def l83 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t84 := AffineClosure.positive t83 l83
def t85 := AffineClosure.negative t83 l83
def l85 : Linear 13 := ![-1,-1,1,-1,-1,1,1,1,1,-1,-1,-1,1]
def t86 := AffineClosure.positive t85 l85
def l86 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t87 := AffineClosure.positive t86 l86
def l87 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t88 := AffineClosure.positive t87 l87
def t89 := AffineClosure.negative t87 l87
def t90 := AffineClosure.negative t86 l86
def t91 := AffineClosure.negative t85 l85
def l91 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t92 := AffineClosure.positive t91 l91
def t93 := AffineClosure.negative t91 l91
def t94 := AffineClosure.negative t82 l82
def l94 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t95 := AffineClosure.positive t94 l94
def t96 := AffineClosure.negative t94 l94
def l96 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t97 := AffineClosure.positive t96 l96
def l97 : Linear 13 := ![1,1,-1,1,-1,-1,-1,1,-1,1,1,1,-1]
def t98 := AffineClosure.positive t97 l97
def l98 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t99 := AffineClosure.positive t98 l98
def t100 := AffineClosure.negative t98 l98
def t101 := AffineClosure.negative t97 l97
def t102 := AffineClosure.negative t96 l96
def t103 := AffineClosure.negative t81 l81
def l103 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t104 := AffineClosure.positive t103 l103
def t105 := AffineClosure.negative t103 l103
def l105 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t106 := AffineClosure.positive t105 l105
def l106 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t107 := AffineClosure.positive t106 l106
def t108 := AffineClosure.negative t106 l106
def t109 := AffineClosure.negative t105 l105
def t110 := AffineClosure.negative t80 l80
def l110 : Linear 13 := ![-1,-1,1,-1,-1,1,1,-1,1,-1,1,-1,-1]
def t111 := AffineClosure.positive t110 l110
def l111 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t112 := AffineClosure.positive t111 l111
def l112 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t113 := AffineClosure.positive t112 l112
def t114 := AffineClosure.negative t112 l112
def l114 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t115 := AffineClosure.positive t114 l114
def t116 := AffineClosure.negative t114 l114
def t117 := AffineClosure.negative t111 l111
def l117 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t118 := AffineClosure.positive t117 l117
def t119 := AffineClosure.negative t117 l117
def t120 := AffineClosure.negative t110 l110
def l120 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t121 := AffineClosure.positive t120 l120
def l121 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t122 := AffineClosure.positive t121 l121
def t123 := AffineClosure.negative t121 l121
def l123 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t124 := AffineClosure.positive t123 l123
def t125 := AffineClosure.negative t123 l123
def t126 := AffineClosure.negative t120 l120
def l126 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t127 := AffineClosure.positive t126 l126
def l127 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t128 := AffineClosure.positive t127 l127
def t129 := AffineClosure.negative t127 l127
def l129 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t130 := AffineClosure.positive t129 l129
def l130 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t131 := AffineClosure.positive t130 l130
def l131 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t132 := AffineClosure.positive t131 l131
def t133 := AffineClosure.negative t131 l131
def t134 := AffineClosure.negative t130 l130
def t135 := AffineClosure.negative t129 l129
def l135 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t136 := AffineClosure.positive t135 l135
def t137 := AffineClosure.negative t135 l135
def l137 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,1,-1]
def t138 := AffineClosure.positive t137 l137
def t139 := AffineClosure.negative t137 l137
def t140 := AffineClosure.negative t126 l126
def l140 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t141 := AffineClosure.positive t140 l140
def t142 := AffineClosure.negative t140 l140
def l142 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,-1]
def t143 := AffineClosure.positive t142 l142
def t144 := AffineClosure.negative t142 l142
end W113Vega13.C08

namespace W113Vega13.C08.N24
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t24.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3ac585aa91b611f1c,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x1d5de1baa880b15c2,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,0x245824f59a2932348,0x120101010001,[.raw 2 0x37dddfd 16 0x1360134012f02030801310209020306]⟩,⟨2,0x4f61db9074ca21fe6,0x120101011001,[.raw 2 0x37ddd7d 14 0x1360134012f0403080131020904]⟩,⟨2,0x1fa8c003ef64d5586,0x121101010001,[.raw 2 0x375ddfd 21 0x193632341932192f012b012864094b0f0131020304]⟩,⟨2,0x1d8db9190487261c,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,0x309222390ce41d114,0x110020000101,[.raw 2 0x35fffdd 21 0x1360205350534021902180217021402130a030a11]⟩,⟨2,0x999ce239aefc674a,0x1021010101110,[.raw 2 0x1f77757 16 0x131020902030601360134012f020308]⟩,⟨2,0x166d94d0c32e32d0e,0x1021010100110,[.raw 2 0x1f777d7 14 0x13102090401360134012f040308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t24.length) := [(0x2baf4bc63fc5940c4,3,18),(0x10876eadd40b0624d8,3,24),(0x1f3bb65e613990e8e,3,40),(0x2b33c88de8d5f1f748,3,51),(0x60f9aca16278bd44c,9,18),(0x1e797c83337b64b54,9,19),(0x7217c33bde1f1b57c,9,31),(0xa58bc469c3eeb7c2,9,42),(0x19500b8b8cb3525356,9,48),(0x49350c0abf8363646,15,53),(0x9a2dbbfd1970ea0,16,53),(0x22588563e01172740,17,17),(0x48286f547b682dd80,17,18),(0xe81d18a845a655c0,17,19),(0x10c14240e0bc284f0,17,29),(0x105f2a2e757cead44,17,34),(0x55427883f65e7f34,17,43),(0x1ae269885a61cc100,17,45),(0xe30c45e6e55a16fc4,17,46),(0x3b067cb86292311bc,17,48),(0x319c9e9ba5c01964a,17,51),(0xb9fad12a8008a4586,17,52),(0x24448bda4ae1fd660,17,54),(0x25fece95a38aedcf18,18,35),(0x12b984a17dbb9f356,18,43),(0xcf242f9e9e460c28c,18,44),(0x93dcfbb8164a4d3fc,18,50),(0x77193ccfc2dcff2da,18,52),(0x4ffb08fcfc78874b8,19,35),(0x5f62c008914c01fb4,19,44),(0x934a6b8cc52c1f0,20,25),(0x23eed268ad3103b5c,21,25),(0x9d89b7f596ccb6a52,21,53),(0x6f8ad790ef6325c3c,22,54),(0x385aa88c54f3d4750,23,24),(0x5138bb2287377ab54,23,47),(0x89ff847fc3572ee2a,23,52),(0x296d09846b01a3fa8,24,39),(0x2f036baf6c6029fe,24,43),(0xd005e904b2d510fd0,24,47),(0xe4b3a7ed38fb317b0,24,53),(0x60fb81a0de4d346c,25,25),(0x7a79e3b2a0c45252,25,43),(0x296d09846b01a3fa8,25,44),(0x38a595b3e5867d29c,25,47),(0xa00b16733579df6ea,25,50),(0x2ff53c95521efee5e,26,53),(0xf1e3bb3d7b7838aa,27,52),(0x17da5cb22ab3827b0,29,29),(0x12096a9db57319cac,29,52),(0x296d09846b01a3fa8,30,53),(0x2a38cd08922a2e9e2,31,49),(0x16ec684c0ba8460a4e,31,52),(0x6650f49b0bf7e1092,31,53),(0x54df3460cc2c2fbae,32,54),(0xb546a092029d90be,33,54),(0x11afbd9cc3626d90c,35,42),(0x18e0982ef265b82852,35,48),(0x4b47c5fd2c04579a,36,43),(0x1ed5139af4b14f69fe,36,49),(0xb48703b92745719c,38,48),(0xa2517a0f6aea617b,40,47),(0x8d7dece61b136c86,42,44),(0x53bc2854e4fa8d10,42,49),(0xb19d9bd7c9eec483,42,53),(0x169b5d4fcaf15258,43,43),(0x1754bb9814cea221d,43,46),(0x1a1b6a7cea8f300c5,43,52),(0x30e951b7f2f7e1182,43,53),(0x100835462f873b697,43,54),(0x9e4ea84a5d4b361cc,44,45),(0x679097cb0b8419f24,44,46),(0x35df5aa7a12341367,44,54),(0x4280e455a346ac4fe,46,50),(0x8a4dbb5e643d36f86,47,52),(0x57fd210eceeea50cc,48,49),(0xc704c177932dc1429,48,51),(0x33d37a95111565f8f,48,54),(0x960b768b306c0ec73,50,54),(0xa0d5596bb3bedb7a1,52,52)]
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
theorem conclusion : AffineWireTree.Solves t24 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N24

namespace W113Vega13.C08.N25
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t25.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x9aeae,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x45ad5,0x121101011001,[.raw 2 0x375dd7d 17 0x19341932012b012832093203320d013102]⟩,⟨2,30880,0x1020010100110,[.raw 2 0x1ff77d7 17 0x1310219341932012b012832093203320d]⟩,⟨2,49180,0x1001010121101,[.raw 2 0x1f7775d 34 0x7d3501c82d122b032601fa231e1a019618501701821632125011320e058a19013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t25.length) := [(829,0,0),(3088,0,1),(2487,0,2),(2345,0,3),(2947,0,4),(3214,0,5),(2221,0,6),(2221,0,7),(2767,0,8),(1052,0,9),(1768,0,10),(2137,0,11),(2102,0,12),(544,1,1),(2624,1,2),(2530,1,3),(2686,1,4),(1887,1,5),(1754,1,6),(2579,1,7),(3024,1,8),(2518,1,9),(3081,1,10),(2174,1,11),(2094,1,12),(811,2,2),(1557,2,3),(3530,2,4),(2131,2,5),(3743,2,6),(2825,2,7),(2349,2,8),(3745,2,9),(2299,2,10),(1948,2,11),(1439,2,12),(1740,3,3),(1810,3,4),(3143,3,5),(2613,3,6),(2191,3,7),(2364,3,8),(1460,3,9),(2541,3,10),(2859,3,11),(3558,3,12),(0x44b29,3,17),(23302,3,43),(0x276a03,3,52),(0x11c147,3,54),(771,4,4),(2683,4,5),(1940,4,6),(2411,4,7),(1445,4,8),(3163,4,9),(2747,4,10),(2057,4,11),(2309,4,12),(262,5,5),(2385,5,6),(1765,5,7),(3196,5,8),(2310,5,9),(3037,5,10),(3247,5,11),(2615,5,12),(611,6,6),(2595,6,7),(2932,6,8),(2187,6,9),(2554,6,10),(2620,6,11),(2569,6,12),(0xcb460,6,46),(894,7,7),(2772,7,8),(3415,7,9),(2354,7,10),(3381,7,11),(2267,7,12),(442,8,8),(3487,8,9),(2429,8,10),(2410,8,11),(3332,8,12),(1411,9,9),(1842,9,10),(1917,9,11),(1078,9,12),(0x43dee,9,43),(0x171a4b,9,50),(0x14de47,9,53),(0x65335,9,54),(809,10,10),(2743,10,11),(2748,10,12),(872,11,11),(2757,11,12),(0x2341de,11,50),(1512,12,12),(0x23a17,14,50),(0x6a9f4,17,35),(0x9069e,17,45),(0x1b149,17,51),(0x4e920,17,52),(74579,18,32),(25084,18,43),(0xdfe85,18,49),(0x7a03a,18,52),(15223,21,25),(12226,23,49),(29345,24,39),(8582,24,43),(34025,24,44),(0x29508,24,47),(0x7f006,24,52),(0xf6225,24,53),(0x4efea,24,54),(38709,25,43),(0x432b2,25,44),(0x7bc22,25,47),(0x10a984,25,49),(0xdad35,25,50),(0x619ac,25,53),(0x9098c,25,54),(0x20ee9,26,52),(0x55ed1,29,35),(0x4afbe,32,45),(0x565c7,32,46),(0x6b538,32,51),(0x234e5,34,43),(0x6732e,34,53),(0x17cbad,34,54),(0xb5f46,35,35),(0x208a7c,35,48),(0xa93c3,35,50),(0x20fd25,35,51),(0x1b23dc,35,52),(36030,35,53),(0x16d028,36,49),(60152,37,44),(20707,37,50),(10068,38,44),(9981,38,48),(31275,38,50),(0xa6761,39,53),(3297,40,43),(19728,40,47),(18486,40,49),(0x1bf10,40,54),(2111,43,43),(70362,43,46),(21590,43,51),(21032,43,52),(0x1b8b0,43,53),(0x21e06f,44,45),(0x1f860c,44,46),(0xe9ed6,44,51),(0x635e0,45,49),(0xd6844,45,50),(0xd70c5,45,53),(0x158a7b,46,49),(0x61167,46,53),(0x23ae5b,46,54),(0x28edb6,48,52),(0x8118a,48,53),(0x1cdcf2,49,53),(0x1188f5,50,51),(0x128561,50,52),(0x19003b,51,54),(60724,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1149,![4,-31,-32,7,-3,1,22,38,15,2,39,-40,-16]),(1711,![11,-4,-28,33,-10,10,-3,-14,-1,-40,6,10,31]),(103,![40,-15,5,5,-23,-30,-3,-15,-22,36,26,14,15]),(4258,![5,22,-39,-2,30,-28,40,-17,2,8,-8,13,-8]),(1362,![0,22,-14,-8,-17,38,21,11,-40,19,-7,-11,15]),(265,![40,14,10,-2,32,-32,-18,32,-38,-31,-21,-36,8])]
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
theorem conclusion : AffineWireTree.Solves t25 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N25

namespace W113Vega13.C08.N29
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t29.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x6ee1a861f7a985da9bee,0x110020000101,[.raw 2 0x35fffdd 19 0x1370205380534021e0219041802120a010a0f]⟩,⟨2,0x599996a7621216b7da74,0x110020001101,[.raw 2 0x35fff5d 19 0x1370203040534052e04190217021402110a0d]⟩,⟨2,0x1b826ca2ec543713df270,0x110101001102,[.raw 2 0x35ddf5f 21 0x1360205350533052d0a22021d061902180a030f11]⟩,⟨2,0x27a86339a39c20c9944ce,0x120101010001,[.raw 2 0x37dddfd 21 0x193719363234192f012b01284b0d01310209020306]⟩,⟨2,0x30bc1af666323a6de7b0,0x121101010001,[.raw 2 0x375ddfd 23 0x5380a370534052f041d021c021802110f110131020304]⟩,⟨2,0x13ae203b439ce8b518b0,0x1001010121101,[.raw 2 0x1f7775d 19 0x1937012b0126141a0a170a160a114b0f013402]⟩,⟨2,0x4205b18bb094829a13c2,0x1001021110001,[.raw 2 0x1f7d5fd 25 0x5380a370534052f0a2304190218021702110f13012e020304]⟩,⟨2,0x40c529238a03f1c75746,0x1001021111001,[.raw 2 0x1f7d57d 23 0x19381937012b01263223141914170a1164036413012e02]⟩,⟨2,0x23afb0a8488e0d72abd24,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x2ada3781d0f05b140394,0x1020010100110,[.raw 2 0x1ff77d7 27 0x131021938193719341932012b0126141d0a1c0a180a1264036417]⟩,⟨2,0x9eae5d51ba3cf24f838c,0x1021010100110,[.raw 2 0x1f777d7 17 0x13102090419361934012b01283203320b]⟩,⟨2,0x7170421d1c33347ce55e,0x1021010101110,[.raw 2 0x1f77757 21 0x1310209020306193719363234192f012b01284b0d]⟩,⟨2,0xc6b150a90df8e69ecc3e,0x1021011001011,[.raw 2 0x1f75f75 35 0x1380201e1377d35643401fa3101962e062b012603f422019620641d2818641104f119]⟩,⟨2,0x161b7fa25a92e3a31f84,0x110120001110,[.raw 2 0x35dff57 25 0x12e02030405380a370534052f0a2304190218021702110f13]⟩,⟨2,0x27d47ddcf878474e779c,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t29.length) := [(0x16ae3fcaef58b2f2d06e,3,38),(0x1a797211ce6255a1f5d3c,3,43),(0x17dcf43ecd02322395eba,9,42),(0xd6ad492c961f040771c4,15,54),(0x163ceb2e113098b491fa,16,44),(0x139fec14aaa038caec1b0,16,54),(0x498fce3591ac6cdc9838,17,17),(0x33f1377f77d88308728,17,18),(0x16356e3a1983adfc85dd4,17,19),(0x7fb7eb59bf0ca85be854,17,29),(0x123a3317a6d9b68b2bc14,17,33),(0x3b3235221332b64e19c4,17,43),(0x4b5e9168433ce4d7fe3b4,17,46),(0x2b44482c47f8b8c106b78,17,51),(0x52b6339d2db37141f0a8,18,22),(0x3a6d328a39dc22c16e30,18,32),(0x642f0f937519ac8a3d850,18,35),(0x25b29959e29682c2f222,18,43),(0x13db17e016922de7cef96,18,49),(0xa775f46e144590c2d638,18,53),(0xbc3b07dcc9f7b53a4b90,18,56),(0x3c878b9a87ce05eef3492,19,51),(0x26504e225b0568c0eddc6,19,52),(0x23c8a58ab061598bb2a26,19,56),(0x2cb7854ff22b34acb3da,20,51),(0x197b20456a37cc741d1b0,21,25),(0x1372a59fc029d6feb2b6c,21,46),(0x18b6fd42fcd63ff896382,21,55),(0x5919c2fe6e2683475d604,22,51),(0x14c5365077e9ec89bf7bc,23,24),(0x438743a3b894c0877ef62,23,52),(0x317efc94267bfbd97089c,23,56),(0x11ef43da54d8900fc4280,24,30),(0x29323c4d1476b3d72724,24,32),(0x19447328a604f9d4f5434,24,36),(0x130440cb0131d1292c8b2,24,52),(0x11cddaecc9ac832439426,24,54),(0xb150b18e8b2fbb1f9dcc,25,25),(0x1358dcce567b08df81af4,25,29),(0x5a09cd08df27dd51404e,25,43),(0x22458e6955b2d5c175428,25,49),(0x319e034ba9055a01ae696,25,53),(0x3913568ccfd4b0258ebee,26,55),(0x2802e8e1a8464df83495c,27,52),(0x33f17b9e73e6e1ddd256,27,56),(0x51347ee50f50b924d5e4,29,29),(0xde5c786dd3e21d730310,30,32),(0x877b9d3f614ad4ed2a,30,43),(0x2709e41178789570380e6,30,49),(0xbcf3e9ab31da983ae202,30,50),(0x22cebcc5b93cc12acff62,30,52),(0x33e09c0e86d1dbd629b2,30,53),(0xd11bc62fad37e905d438,30,55),(0x1e95225a2c4f1e5c616ae,31,49),(0x338a2e509c1beadc6e5f8,31,50),(0x2e78d0d3f63b7b3e95dee,31,52),(0x4958d6bf970147f17f12,32,55),(0x48fbf382b00d5e52ce058,33,52),(0x53378ec0c25898f098caa,33,55),(0x11c342f4d309fe3185fd4,35,42),(0x69705e5664bd5428c0ee,35,43),(0x1de74a6a2a79f25507da,36,43),(0x10ca18e93d23aa17dd0,38,54),(0xa9287de4f35c1b26b1b,40,53),(0x1123ec8aaaffb5a033d9,40,54),(0xb1c5af33dcb46151c16,41,52),(0x1e805c424a4b1f7624a,41,56),(0xb41a8d5802eaeb48e84,42,52),(0x129b396710f80ccfcac,42,56),(0x116778a538011babb5069,43,52),(0xf0384c84ae1ee6f95648,43,55),(0xbdd9ea291e4eccfd52b92,44,46),(0x222497732f72d0b89c33e,44,51),(0x143b0fead1cf7b0361bb6,46,49),(0x2bbafc4794a9fd061cedc,48,51),(0x236d2aa0ef513e6493d2,51,51),(0x2002fddbedbe3c0c3ced3,56,56)]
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
theorem conclusion : AffineWireTree.Solves t29 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N29

namespace W113Vega13.C08.N30
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t30.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x116cde8608c97677f6cdc,0x1010010000211,[.raw 2 0x1df7ff5 12 0x12c02013802090206020308]⟩,⟨2,0x10895f8f8c7bad3e2195e,0x1010010001211,[.raw 2 0x1df7f75 12 0x12c02030401380209020606]⟩,⟨2,0x88361ff4ffa5ab1bac96,0x1011010001211,[.raw 2 0x1d77f75 12 0x12c02090203060138020604]⟩,⟨2,0x2630b9cfd3a78d722db26,0x110101001102,[.raw 2 0x35ddf5f 21 0x1360205350533052d0a22021d061902180a030f11]⟩,⟨2,0x8a3cf13afc69fa9e48e2,0x110020001101,[.raw 2 0x35fff5d 19 0x1370203040534052e04190217021402110a0d]⟩,⟨2,0x230cab67b324caaba0a92,0x120101010001,[.raw 2 0x37dddfd 21 0x193719363234192f012b01284b0d01310209020306]⟩,⟨2,0x43e67866df84b539972,0x121101010001,[.raw 2 0x375ddfd 21 0x193732341932192f012b012864094b0f0131020304]⟩,⟨2,0x4c591a143a49ea880814,0x121101011001,[.raw 2 0x375dd7d 17 0x19341932012b012832093203320d013102]⟩,⟨2,0x88599fc6fcd9da546ea2,0x1010011000211,[.raw 2 0x1df5ff5 12 0x12c02060401380209020306]⟩,⟨2,0x53def41d21b7e04adef6,0x1020010100110,[.raw 2 0x1ff77d7 17 0x1310219341932012b012832093203320d]⟩,⟨2,0x77226072a568b7d11014,0x1021010100110,[.raw 2 0x1f777d7 17 0x13102090419361934012b01283203320b]⟩,⟨2,0xc2d02044c768e9b9f99e,0x1021010101110,[.raw 2 0x1f77757 21 0x1310209020306193719363234192f012b01284b0d]⟩,⟨2,0x199e90494b3fe094cf6b6,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x53de1cd8942e2aa31344,0x1001200111001,[.raw 2 0x1f7f57d 10 0x135020304012e020604]⟩,⟨2,0x54f684b7c059aa60f9c2,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,0x4ebf2c9d02eae6f3beba,0x1001010121101,[.raw 2 0x1f7775d 19 0x1937012b0126141a0a170a160a114b0f013402]⟩,⟨2,0xd31cc1d9b223789ae096,0x110011000112,[.raw 2 0x35f5fd7 10 0x12d0206040135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t30.length) := [(0x23a3456d6dc645159cc18,3,38),(0x1b578b5635aa0f6e81c2a,3,40),(0x13e4bbc8d7fd301d9d482,3,43),(0x5a97a8d55da2a390816b0,9,22),(0x3837b79f9d522c25ccbc,9,38),(0xd1b624055b0122ecc374,9,41),(0x8af4b6af767b762cd51e,9,42),(0x70ae2d8fbab0659209e4,13,25),(0xec8c6bbf9ee13a84620,14,14),(0x33813ff8a93b0f363f18,14,17),(0x14ca1c6256b966e32294,14,56),(0x61550d382ae104d9a510,17,17),(0x6a62f046aff84c0bb3fc,17,29),(0x1492ebfe89eb0d92942d6,17,51),(0x3afd7778aa1cacd6d40cc,17,52),(0x3a5018c7d62b94b008f6e,17,56),(0x17550123571fd2ceabdd0,18,35),(0x5073405412d6653f01a,18,43),(0x47817302bbd0822a9de1e,18,44),(0x258d286c53b749cf42476,18,53),(0x2759dd44c3d6be7df1a80,19,35),(0x534a872eab3a0a8c965ee,19,51),(0x29cf94424a219ad0db50,20,30),(0x1f66b6b074d7627d6c926,20,39),(0xfc53730167a8a9a609c2,20,55),(0x231c59780ebf1378fdba0,21,25),(0x3430604eeaf8175f520cc,21,46),(0x15a9b8b453dde53b1a788,21,55),(0x62ba440d011f01adc2b4,22,25),(0x6e8fdf598962e7e04eb38,22,55),(0x2c3a5a36339234e7ccf0,23,23),(0x8ca636865d5096002740,23,24),(0x521e244e064a948b843f2,23,52),(0x572d360896dbfd0e8f70,24,24),(0x3df4a19a51a834052318,24,31),(0x3dda8c4cb13fafb10602,24,39),(0x13b55612524e57a61ef58,24,54),(0x151da2fee7d2b6dd7515c,24,55),(0x12fac71f66b123293fd10,25,25),(0x44ca70a0aaa99a4be2b8,25,29),(0x5514d27883577e65c588,25,40),(0x2a8957b37f7c555dd59c,25,43),(0x2efdc9654a0536175b4d0,25,49),(0x6beed389d1e7468192ef8,25,53),(0x5d3bdfae6a361e3c0a038,26,51),(0x1d94aed0de64b13b7de5e,26,55),(0x42b43bc39e1f9980206c,27,50),(0x5fccb40512316b7065ed2,27,52),(0x12e3e6d2154b4554cf400,29,29),(0x2a39f45029a0e8a7098,29,38),(0x1c37c4ca06a49a5248ee8,30,32),(0x149d4bf93543b26081b0a,30,44),(0x1103fabc2b869f9aae512,30,49),(0x2e0139ffe5dff893d7824,30,50),(0x529521a657854c5c61cf8,30,52),(0x8698585d1aeefdc2633e6,31,44),(0x215ea9291b5929fc61016,31,52),(0x1b98b433751b9f130efa4,32,55),(0x5448c06b49265e46c904,35,41),(0x5bc274c3f004c8e508c6,35,42),(0xfc2c51ede6048c733c7,38,39),(0xb9f9b277a2c10fa48e30,38,46),(0x515c8366bda7d3f7a168,38,56),(0x8bf5b5debc717f9a2009,40,54),(0xf69b9ff10ccee7da7e6,42,51),(0xf1a491e518bdf2c08b,42,55),(0x1ba5f68e379dffac2aa09,43,52),(0x1394bafb93097f10dbd37,43,55),(0xb82094648313c3e8a09,43,56),(0x1a37978d9566f2dd144ae,44,46),(0x538aa04fd6be0a6c1f9cb,44,56),(0xd52b87bfc685599355bf0,48,51),(0x2bcf88e1ddb183bf21f9c,51,56),(0x555dd775f7e5078cc8cb9,52,56)]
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
theorem conclusion : AffineWireTree.Solves t30 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N30

namespace W113Vega13.C08.N32
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t32.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0xa31cc,0x110010000112,[.raw 2 0x35f7fd7 30 0x12d022d385f375a362835372f022b50230220121814170416161201f519]⟩,⟨2,0x1daba,0x120101011001,[.raw 2 0x37ddd7d 17 0x19361934012b01283203320b0131020904]⟩,⟨2,71419,0x1021010100110,[.raw 2 0x1f777d7 17 0x13102090419361934012b01283203320b]⟩,⟨2,0x21ebf,0x121101011001,[.raw 2 0x375dd7d 17 0x19341932012b012832093203320d013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t32.length) := [(1095,0,0),(1273,0,1),(1036,0,2),(2589,0,3),(2803,0,4),(1837,0,5),(1476,0,6),(1701,0,7),(1835,0,8),(1828,0,9),(1822,0,10),(1672,0,11),(1542,0,12),(1113,1,1),(2250,1,2),(1043,1,3),(501,1,4),(2058,1,5),(2162,1,6),(1894,1,7),(2022,1,8),(1929,1,9),(1951,1,10),(2098,1,11),(2464,1,12),(725,2,2),(1476,2,3),(21,2,4),(2489,2,5),(1783,2,6),(1251,2,7),(2434,2,8),(1937,2,9),(2091,2,10),(2144,2,11),(3167,2,12),(669,3,3),(2337,3,4),(1562,3,5),(1797,3,6),(1216,3,7),(1569,3,8),(1699,3,9),(1600,3,10),(1982,3,11),(2211,3,12),(68636,3,43),(0x22ac59,3,44),(0x26dc20,3,49),(0x4c6ad7,3,52),(0x2d3e38,3,55),(1411,4,4),(1929,4,5),(1279,4,6),(634,4,7),(1962,4,8),(1731,4,9),(1734,4,10),(1965,4,11),(2580,4,12),(775,5,5),(2058,5,6),(2257,5,7),(1556,5,8),(1787,5,9),(1719,5,10),(1724,5,11),(1315,5,12),(896,6,6),(1778,6,7),(2068,6,8),(0xf4877,6,9),(1917,6,10),(1826,6,11),(2034,6,12),(0x9a02c,6,25),(0x2b36d,6,29),(0x14d55b,6,44),(0x356189,6,49),(511,7,7),(2269,7,8),(1818,7,9),(1897,7,10),(2085,7,11),(3043,7,12),(785,8,8),(1804,8,9),(1741,8,10),(1747,8,11),(1326,8,12),(898,9,9),(1780,9,10),(0x161e5d,9,11),(1781,9,12),(0x9d454,9,27),(0x23f09,9,30),(0x1be06f,9,56),(890,10,10),(1791,10,11),(1713,10,12),(856,11,11),(1403,11,12),(0x2778a,11,43),(0x363aab,11,49),(0x2159da,11,50),(0xc4bba,11,55),(0x6dfa2,11,56),(80,12,12),(36907,17,18),(0x37793,17,29),(0x1129f6,17,35),(0x9d44c,17,46),(24657,17,51),(0x640f1,17,52),(53463,18,35),(0x3650e,18,52),(24568,18,56),(0x377e8,19,52),(0x51227,24,46),(0x61760,24,51),(26614,25,43),(0x127c2c,25,49),(0x787cb,25,50),(0x19a84,25,54),(0x76d7d,25,55),(0x2e499,25,56),(0x69144,27,52),(40394,29,52),(0x186c3,31,52),(0x1b342,32,46),(0x39fec,32,51),(0x20e961,34,35),(0xd25a3,35,35),(20619,35,42),(0xb8a35,35,45),(0x170823,35,48),(0x18d59d,35,50),(0x2b99bd,35,51),(0x2545dd,35,53),(0xedab5,35,54),(4652,38,44),(13037,38,53),(46615,38,54),(3545,40,43),(885,40,44),(10354,40,49),(29450,40,54),(0x22afa,40,55),(17238,40,56),(37751,43,45),(63056,43,46),(60137,43,52),(20232,43,56),(0xde99a,44,45),(0x1aa40c,44,46),(0xcb375,45,49),(0x194d6a,45,50),(0xb4527,45,52),(40066,45,54),(0x2ea245,46,49),(0xf080a,46,50),(0x5641c,46,52),(0xf1bb8,46,54),(0x1e3592,46,55),(0x3d109,46,56),(0xcb096,48,52),(0xe6795,49,51),(0xe4f78,50,51),(0x123ff6,51,54),(0xc5418,51,55),(0x3e2f3,51,56),(0xa59fd,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2320b,![0,4,3,1,1,-2,-2,-3,-2,0,-3,4,2]),(1925,![4,-10,-30,-10,-23,13,-6,-31,13,0,2,9,40]),(717,![24,-18,14,-40,4,-15,18,1,-15,-1,-7,9,7]),(941,![21,-24,-20,18,40,-7,-14,-17,-7,-5,-6,-4,-6])]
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
theorem conclusion : AffineWireTree.Solves t32 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N32

namespace W113Vega13.C08.N33
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t33.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x63905,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,8386,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,0x35c58,0x1010010000211,[.raw 2 0x1df7ff5 12 0x12c02013802090206020308]⟩,⟨2,42261,0x1001201111001,[.raw 2 0x1f7d57d 8 0x12f020304012e02]⟩,⟨2,90856,0x110101001102,[.raw 2 0x35ddf5f 21 0x1360205350533052d0a22021d061902180a030f11]⟩,⟨2,0x1a898,0x120101011001,[.raw 2 0x37ddd7d 17 0x19361934012b01283203320b0131020904]⟩,⟨2,14238,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,34225,0x100100111200,[.raw 2 0x37df57f 12 0x138020304012c0209020606]⟩,⟨2,73277,0x1021010100110,[.raw 2 0x1f777d7 17 0x13102090419361934012b01283203320b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t33.length) := [(36078,0,0),(73677,0,1),(72059,0,2),(72267,0,3),(74962,0,4),(73356,0,5),(72375,0,6),(72338,0,7),(73355,0,8),(72894,0,9),(71438,0,10),(72491,0,11),(73156,0,12),(36435,1,1),(73178,1,2),(73054,1,3),(72991,1,4),(72779,1,5),(73528,1,6),(73622,1,7),(72656,1,8),(72914,1,9),(73250,1,10),(72527,1,11),(73016,1,12),(0x28ce43,1,52),(36595,2,2),(72299,2,3),(73199,2,4),(73713,2,5),(72546,2,6),(73744,2,7),(73672,2,8),(72915,2,9),(72436,2,10),(72033,2,11),(73457,2,12),(36373,3,3),(73663,3,4),(73474,3,5),(72916,3,6),(73217,3,7),(73548,3,8),(0x22fe6c,3,9),(72364,3,10),(72665,3,11),(73554,3,12),(0x266b42,3,39),(74196,3,40),(0x2ef62,3,43),(0x1b060d,3,44),(34476,3,45),(0x125d9d,3,46),(0x323319,3,49),(0x37df01,3,51),(0x291b33,3,52),(36520,4,4),(71913,4,5),(73011,4,6),(71528,4,7),(71914,4,8),(72875,4,9),(73728,4,10),(74421,4,11),(72064,4,12),(36420,5,5),(73219,5,6),(73136,5,7),(72866,5,8),(73117,5,9),(73967,5,10),(73552,5,11),(72733,5,12),(36887,6,6),(73829,6,7),(73256,6,8),(73126,6,9),(72363,6,10),(72336,6,11),(74053,6,12),(0xa03f6,6,39),(0xa2e9c,6,46),(0x1304b3,6,49),(0x28d321,6,52),(36988,7,7),(73143,7,8),(73111,7,9),(73154,7,10),(72682,7,11),(73889,7,12),(36470,8,8),(73128,8,9),(74014,8,10),(73597,8,11),(72747,8,12),(36571,9,9),(73124,9,10),(0x2c612f,9,11),(73145,9,12),(94278,9,17),(0x33551,9,27),(0x9a7d9,9,30),(0x551fc2,9,35),(0x17277b,9,45),(0xf3749,9,50),(0x46bdd,9,51),(0x183e85,9,52),(0x2e6267,9,55),(35937,10,10),(72452,10,11),(73804,10,12),(36476,11,11),(72922,11,12),(0x285a9b,11,44),(36509,12,12),(0x5452e,16,35),(0x65e83,17,35),(0x1d3e4,17,51),(42267,18,29),(0x1cad2,18,55),(0x1f415,20,25),(0x97e58,24,35),(10364,24,45),(0x1106f7,24,46),(0x1e88b,24,54),(824,25,25),(45096,25,29),(14127,25,40),(0xbd034,25,44),(0x2c6ed,25,49),(0x32d02,25,52),(0x189bf,25,53),(0x29787,25,55),(33066,29,29),(11260,29,40),(0x3a4a5,30,35),(4195,30,43),(0x6fc03,31,52),(0x2d543,32,46),(65208,35,37),(55020,35,42),(0x2a58dd,35,45),(0xaae81,35,50),(0x2cd51,35,51),(0x133060,35,56),(8530,37,43),(5410,38,45),(3317,39,40),(53977,39,52),(1151,40,43),(17084,40,44),(27482,40,54),(71202,40,55),(7260,43,51),(0x2e6c43,44,45),(0x174c3f,44,46),(0x1948bf,45,52),(0x16d04a,46,49),(0x28396d,46,50),(0x676db,46,54),(0x102b2f,46,55),(0x15c945,50,51),(0x2b78e,50,52),(0x192782,51,55),(0x175070,51,56),(0x23dbf0,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1080,![8,23,0,-2,-26,-1,-12,-31,-1,0,-22,25,40]),(94375,![1,-2,-4,0,-2,2,0,0,2,0,3,-2,1]),(827,![28,-16,-28,0,40,-8,-15,-32,-8,0,-5,18,-15]),(531,![18,13,-23,8,11,-17,40,16,-17,0,-13,-14,22]),(472,![40,-10,24,24,-36,-23,17,-4,-23,0,40,25,-18])]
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
theorem conclusion : AffineWireTree.Solves t33 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N33

namespace W113Vega13.C08.N35
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t35.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1e11b,0x110101000112,[.raw 2 0x35ddfd7 12 0x1300201370136012f020308]⟩,⟨2,0x32c9c,0x110101001112,[.raw 2 0x35ddf57 12 0x13002030401370136012f06]⟩,⟨2,35109,0x120101011001,[.raw 2 0x37ddd7d 16 0x1370134012f02030801360132013106]⟩,⟨2,0x1c8bf,0x120101010001,[.raw 2 0x37dddfd 16 0x1370134012f06013601320131020308]⟩,⟨2,73201,0x121101011001,[.raw 2 0x375dd7d 17 0x193619343232012b01283203320d013102]⟩,⟨2,0x299e8,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,72233,0x1021010100110,[.raw 2 0x1f777d7 16 0x136013201310601370134012f020308]⟩,⟨2,32228,0x1021010101110,[.raw 2 0x1f77757 16 0x1360132013102030801370134012f06]⟩,⟨2,54332,0x1020010101110,[.raw 2 0x1ff7757 16 0x1310203040137013601340132012f0a]⟩,⟨2,0x1be82,0x110011000112,[.raw 2 0x35f5fd7 10 0x12d0206040135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t35.length) := [(4714,0,0),(9026,0,1),(7989,0,2),(8179,0,3),(8206,0,4),(7652,0,5),(7980,0,6),(6920,0,7),(7382,0,8),(9252,0,9),(8069,0,10),(9012,0,11),(9329,0,12),(4558,1,1),(8557,1,2),(8263,1,3),(8382,1,4),(7851,1,5),(8095,1,6),(7422,1,7),(7681,1,8),(8814,1,9),(7655,1,10),(8814,1,11),(8399,1,12),(0x1baa2,1,17),(0x951fc,1,44),(0x72706,1,49),(0x158897,1,51),(0x2c8b88,1,55),(4439,2,2),(8208,2,3),(8377,2,4),(8309,2,5),(8291,2,6),(8574,2,7),(8316,2,8),(8030,2,9),(7760,2,10),(8087,2,11),(7413,2,12),(0x119e96,2,51),(4120,3,3),(8173,3,4),(8256,3,5),(8202,3,6),(8218,3,7),(8181,3,8),(8286,3,9),(8236,3,10),(8259,3,11),(8317,3,12),(0xaae24,3,17),(0x14e9e0,3,37),(0x1f8a1,3,38),(0x1c3459,3,49),(0x1bd2df,3,51),(4128,4,4),(8219,4,5),(8232,4,6),(8247,4,7),(8204,4,8),(8271,4,9),(8145,4,10),(8196,4,11),(8074,4,12),(4223,5,5),(8349,5,6),(8811,5,7),(8646,5,8),(7704,5,9),(8362,5,10),(7864,5,11),(7703,5,12),(4136,6,6),(8493,6,7),(8371,6,8),(8063,6,9),(8257,6,10),(8084,6,11),(8038,6,12),(0x215af,6,23),(0x3f94f,6,25),(29421,6,40),(63562,6,42),(0x16a3f4,6,47),(0x26d053,6,49),(0x34f390,6,53),(0x267852,6,55),(4825,7,7),(9113,7,8),(7103,7,9),(8379,7,10),(7355,7,11),(6938,7,12),(4374,8,8),(7583,8,9),(8402,8,10),(7669,8,11),(7606,8,12),(4519,9,9),(8041,9,10),(8941,9,11),(9093,9,12),(0x1c7c0,9,29),(0x240b97,9,48),(4297,10,10),(8039,10,11),(8488,10,12),(4421,11,11),(8984,11,12),(0x181333,11,50),(4867,12,12),(84693,13,50),(0x109920,14,54),(0x18f83,17,17),(14818,17,18),(1593,17,33),(0x11e33c,17,34),(0x3de0e,17,46),(0x11bbaa,17,48),(0x56773,17,51),(0x160b7d,17,52),(0x2c998,17,55),(0x80ab1,18,35),(9645,18,43),(0xa1d9f,19,35),(0x70b1c,19,44),(97200,19,52),(0x2be32,20,55),(0x9c3a2,22,35),(14201,22,54),(0x2c600,24,46),(69244,24,48),(0x782c5,25,35),(0xfb90b,25,52),(50280,25,54),(0x39d25,27,50),(60125,29,50),(0x94d79,29,52),(0x396f1,30,44),(0x18cc9,30,52),(0x480a3,31,50),(0x10ce0b,31,52),(0x59e5e,32,46),(14187,32,48),(67568,33,50),(0x30f96,34,35),(0x18c4a8,35,35),(31482,35,42),(0x11977a,35,44),(3836,35,49),(64375,35,53),(0xe4819,39,52),(17315,43,51),(0x1b0fe,43,52),(60192,43,54),(0x25ff3,43,55),(0x25377c,44,48),(0x6ca84,44,51),(0x75e35,45,50),(0x2f4f5c,46,49),(0xa98bf,46,50),(0x94e97,47,54),(0x6ff42,48,52),(0xf827e,48,55),(0xd867b,49,55),(0x20635,50,51),(0x217af,52,53),(0xef33d,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1149,![3,37,40,-1,8,-4,0,0,-7,4,-31,7,-33]),(32,![37,21,-10,1,0,-17,-7,-40,-24,30,-5,25,35])]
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
theorem conclusion : AffineWireTree.Solves t35 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N35

namespace W113Vega13.C08.N37
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t37.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x840b4,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,29401,0x110010000121,[.raw 2 0x35f7fdd 8 0x12d020137020304]⟩,⟨2,24417,0x110101000121,[.raw 2 0x35ddfdd 8 0x130020136020304]⟩,⟨2,0x2d3c1,0x121101011001,[.raw 2 0x375dd7d 17 0x193619343232012b01283203320d013102]⟩,⟨2,25442,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x12f02012e020304]⟩,⟨2,0x23c2d,0x1010020000111,[.raw 2 0x1dfffd5 10 0x12c0201380206020306]⟩,⟨2,1620,0x1001010121101,[.raw 2 0x1f7775d 31 0x19331932062b012601c823141f141a46180a17141614121e0e01e119013402]⟩,⟨2,46509,0x1020010100110,[.raw 2 0x1ff77d7 17 0x13102193619343232012b01283203320d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t37.length) := [(23456,0,0),(45316,0,1),(45346,0,2),(45717,0,3),(45677,0,4),(44876,0,5),(46323,0,6),(45526,0,7),(44966,0,8),(46166,0,9),(45535,0,10),(45706,0,11),(45892,0,12),(22746,1,1),(45209,1,2),(45620,1,3),(45408,1,4),(46301,1,5),(46096,1,6),(46512,1,7),(46317,1,8),(44902,1,9),(45700,1,10),(44731,1,11),(44906,1,12),(22815,2,2),(45559,2,3),(45670,2,4),(46107,2,5),(45705,2,6),(46019,2,7),(46077,2,8),(45158,2,9),(45473,2,10),(45150,2,11),(45104,2,12),(22758,3,3),(45733,3,4),(45541,3,5),(45555,3,6),(45555,3,7),(45565,3,8),(45588,3,9),(45550,3,10),(45553,3,11),(45574,3,12),(0x1e4aa,3,15),(79102,3,28),(0x32c36,3,32),(74319,3,33),(0xaa489,3,34),(0x1bde6b,3,39),(0x42d3e,3,40),(0x516a0,3,43),(0x9ca61,3,45),(0x16fff4,3,46),(81284,3,50),(0x1d48c5,3,51),(22746,4,4),(45601,4,5),(45853,4,6),(45750,4,7),(45597,4,8),(45631,4,9),(45565,4,10),(45588,4,11),(45569,4,12),(22691,5,5),(44651,5,6),(44844,5,7),(45329,5,8),(45800,5,9),(45690,5,10),(46349,5,11),(46065,5,12),(22811,6,6),(44986,6,7),(44715,6,8),(46337,6,9),(45492,6,10),(46215,6,11),(46139,6,12),(0x1bf06a,6,20),(0x3989fc,6,49),(22360,7,7),(44844,7,8),(46192,7,9),(45586,7,10),(46501,7,11),(46242,7,12),(22616,8,8),(45920,8,9),(45666,8,10),(46363,8,11),(46159,8,12),(22716,9,9),(45521,9,10),(45002,9,11),(45152,9,12),(0x211f6,9,25),(0x20d8e9,9,39),(0x247fde,9,50),(22827,10,10),(45537,10,11),(45649,10,12),(22317,11,11),(44876,11,12),(0x35ca23,11,35),(22542,12,12),(0x270da,17,35),(0x4833b,17,51),(0x957c0,17,52),(98510,18,35),(0x2edde,18,52),(0x2a5d0,18,55),(0x80083,19,35),(0x237c1,24,45),(78434,24,52),(0x1d2be,25,29),(7701,25,43),(0x2e49d,25,44),(0x37dcf,25,50),(0x44959,25,52),(0x5b86d,25,55),(67479,27,35),(0x1d57e,28,35),(11075,29,43),(85174,29,50),(17029,30,32),(1425,30,43),(0x1fd04,30,50),(0x60a82,30,52),(51218,31,32),(0x5802b,31,44),(0x4ccb6,31,52),(0x7cfed,31,55),(0xed860,32,45),(0x49969,32,46),(28886,32,51),(40924,35,42),(46215,35,43),(0x7f86f,35,50),(19270,35,56),(58721,37,43),(0xd0307,39,51),(0x1242d0,39,54),(77792,40,55),(7777,43,45),(3374,43,51),(0x1989a,43,52),(47382,43,54),(23710,43,56),(0x22688e,44,45),(0x108d88,44,46),(0x987cd,44,54),(0x11af88,44,56),(0xc2c0e,45,50),(0x21df9,45,55),(0x121d21,48,51),(0x276188,50,52),(6104,50,54),(0x12bf34,50,56),(0x16915b,51,55),(0x7c980,52,53),(0x118ab9,52,55),(0x2d907,52,56),(0x1573a7,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(19050,![1,3,-1,0,-2,1,-1,-3,1,-2,-4,3,3]),(1190,![14,-14,-40,0,-18,13,-5,4,13,-7,25,-13,14]),(2377,![1,-1,-3,0,2,1,0,-3,1,4,0,2,-3]),(1043,![37,40,-20,0,5,-29,28,9,-24,6,3,-8,0]),(78910,![3,0,-3,0,-3,2,-1,-4,2,-3,0,0,4]),(1055,![6,-35,-21,0,-4,31,27,38,32,-26,0,-40,-29]),(4474,![40,-20,-9,0,8,-18,20,-2,-14,16,-6,0,4])]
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
theorem conclusion : AffineWireTree.Solves t37 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N37

namespace W113Vega13.C08.N38
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t38.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0xcc303ad19bea3029c1fe88,0x110010000211,[.raw 2 0x35f7ff5 19 0x12d0205380537053202200219041802110f0f]⟩,⟨2,0x487591cf70bd0f896fa44c,0x110010000112,[.raw 2 0x35f7fd7 32 0x12d023238413737352832012b052728230620041c04182a171612640301dc1b]⟩,⟨2,0x3c99cd37d8cde981692840,0x1001200111001,[.raw 2 0x1f7f57d 10 0x135020304012e020604]⟩,⟨2,0x1a81c4c24921ee245df0d4,0x1001100111002,[.raw 2 0x1f5f57f 10 0x135020304012d020604]⟩,⟨2,0x21503d4f665e879f091afc,0x121101011001,[.raw 2 0x375dd7d 17 0x193619343232012b01283203320d013102]⟩,⟨2,0x5064c739c19334e10abed4,0x1020010100110,[.raw 2 0x1ff77d7 17 0x13102193619343232012b01283203320d]⟩,⟨2,0x113a76ce1a564988ea040c,0x1001010121101,[.raw 2 0x1f7775d 31 0x19331932062b012601c823141f141a46180a17141614121e0e01e119013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t38.length) := [(0x11478a5f6157067516d26b8,3,29),(0x3dc47c8bd2d16b36e2c37c,3,43),(0x62fd855a00968d542a6468,6,24),(0x29c6d4e27776d93bf7fcec,6,38),(0x27f627ead332f5918b30e,6,43),(0x33345c71d76265c7c24614,9,38),(0xa631230de454e8bc94390,13,29),(0x34ac11f2b56da4dd8c6f6,13,50),(0xa894f7ff6647a6eb6a7c8,13,56),(0x7f7fcef25c0f7860701d90,14,50),(0x514eecd5fb5e7a47bb654c,15,56),(0x30fef439aa57b4eadf7bf0,16,46),(0x441bc6c35b242e71a39a36,16,51),(0x433043343bf47db331e8ee,16,56),(0x16efcc3bdb30be849f9798,17,17),(0x2e0e2cb1dcb6ef77c652c98,17,35),(0x1833f402bd92f615d5f842,17,46),(0x434f8607bcf5c98e8ca200,17,50),(0x175261fd1fca4b472e073c8,17,51),(0x1335b3a0e21e73065bee88c,17,52),(0x20099a2a4e0a80d9e86200,18,29),(0x1cf56a99e35790f4dadc80,18,35),(0x6b3d90db67c226d1d904b8,18,51),(0x7d46b5c9645b98bb6a5ac,18,52),(0x157467e7961b0d8eea5254c,18,53),(0x6982de0ce7533033448688,18,56),(0x14357ad2d6ff8dac528db4,19,35),(0x38520bdd56deb1bd6ce90,19,51),(0xe49d52e171158711d51c6,20,45),(0x5d1ae5b4d119b89b0cc1cc,20,54),(0x143e0c7130ee218bebbc21e,21,54),(0xcb254157161546da42ad62,22,45),(0x6b29066ea7d94962d807bc,22,51),(0x403394271410375c2464ea,22,54),(0x18c86224000c4f748b3f1c,23,25),(0x2a6c598df9596aba7897cc,23,39),(0xcdcf51e2e7edb0d107acc2,23,54),(0x8c02cfb62aee3119b852f4,24,24),(0x5db1139c323c797b4c474,24,27),(0xeb17b92341f698be51198,24,30),(0xe2809256a09a445375c140,24,52),(0x774e4fc88a4fcb8364166,25,38),(0x20399fd4533882139134a,25,40),(0xf20edaa97d9178bb193df4,25,44),(0x1af649b6ce4f710eb01cde,25,56),(0x4510fd9ada34ea762d7b08,26,52),(0x1682355ee66dbb71bda6f2,26,56),(0xc4bc4ec117f68976dabde,27,43),(0x85b6ea0d37406ed79a88fe,27,50),(0x419acdd2ec320d2ff610a8,29,29),(0x622457106443e0f0362100,29,51),(0xb52b15afb31da03d5f6dc,30,56),(0x1051d8f1737edc27d7f31e8,31,39),(0x9990b781f03b3afcac74a4,31,52),(0x134ad3ad9e52968dc6a5676,31,56),(0x1a5a386c1e38e17ef7fbc8,32,32),(0xaa0a64037ceb0c8447e50e,32,46),(0x44df3640b73cac8160f178,33,52),(0x1e560b354f16c2874c19626,33,54),(0x34e5aae5073ecbf4995691a,34,51),(0x1bef7aa70148fbab11dcf8,35,42),(0x3932725efac84549f9ad22c,35,53),(0x19f79aa47da12faeae1a76,38,39),(0x2d9619a1907469099856,38,43),(0x7eab1ebebf74519f8eb8f,38,50),(0x14a5c2977c6dbdfd887507,38,56),(0x15d62ed7e8bb7ecc17a1e2,39,40),(0x5deb6a9f52df4e509dcf,40,40),(0x1559018b0c40e47b5b694,40,43),(0x76b92b5b467600d52528f,40,56),(0x80a7dc4f5b82c7ae1aac9,42,45),(0x1b740cf4d16361b8938f02,42,46),(0x3c9b77b1b37457d236b0e8,43,45),(0x18183a8f886bdd0fcfa1e,43,46),(0x150a5e176aebb1825f16f2,43,50),(0xedf6fd9fa0e764ae39ce7,43,51),(0xc2f0ac42141230aa88344,43,52),(0x50ed0f9085655622e7333,43,54),(0x73592ef06a8c565ebedd71,45,53),(0x179553e3d22677c014cdfe0,45,56),(0x786c6eaa285f51c345dcde,49,49),(0x2363ec99f505c8f5bc1cc4,51,51),(0x10d1f85ca359c2be6380dfe,51,53),(0xe10cfe8e140e844a4ef7d9,51,56),(0xc0969972d18823cd7a4497,53,53)]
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
theorem conclusion : AffineWireTree.Solves t38 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N38

namespace W113Vega13.C08.N43
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t43.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1339c96f9c95e8ce179584,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x1dde7f33babc5888c378b2,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,0x4f0ebece24ddfbe9a4574,0x2110010001110,[.raw 2 0x35f7f57 6 0x13302012f02]⟩,⟨2,0x9ce4b8a8b95a67a51975e,0x110120000110,[.raw 2 0x35dffd7 25 0x12e02193719361934022b02263223141914170a1264037d15]⟩,⟨2,0x22342901dee720aafe7826,0x1020010100110,[.raw 2 0x1ff77d7 19 0x1310205370535041d021c021802120a030a0f]⟩,⟨2,0x173a2717a3e300fbcd4e12,0x1021011000011,[.raw 2 0x1f75ff5 33 0x1360214380a352d3305320f2e012b018c222e20141d101802140a12041101821b]⟩,⟨2,0x3fbf3b9908df4cf6827220,0x10010001211,[.raw 2 0x3df7f75 27 0x1380205351931052f232e022b022a01260a230c1d0c193a117317]⟩,⟨2,0x24aa59ae10d88b554e07a,0x10010001112,[.raw 2 0x3df7f57 19 0x13802032b022a012919250a13141214117d0f]⟩,⟨2,0x1b1b0140eb6dc4e2fe484,0x1001010101102,[.raw 2 0x1f7775f 25 0x13402143705360f31012b28240220101d0213061202102d15]⟩,⟨2,0x8a8c83b20505b82ba30c6,0x120100111100,[.raw 2 0x37df55f 33 0x14380a352d3305320f2e012b018c222e20141d101802140a12041101821b013602]⟩,⟨2,0xc309a888bc7a41051f448,0x121101011001,[.raw 2 0x375dd7d 19 0x5370535041d021c021802120a030a0f013102]⟩,⟨2,0x5338dca4364ca13f9bbf2,0x110101010012,[.raw 2 0x35dddf7 25 0x143705360f31012b28240220101d0213061202102d15013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t43.length) := [(0xd9689b45f034b2b31839a,1,38),(0x524675edc9bda31d8e802,1,43),(0xf287edc98f19babd652d6,3,38),(0x54336bf97713d2b1aa176,3,40),(0x1553f309c5180fe3804ba8,3,43),(0x21528f0322fafb4b562394,13,29),(0x7333c4d351c10e5517646,13,51),(0x189f44524cc878b14704b8,14,25),(0x3b2be0cfe0eff8d93ba2da,14,51),(0x4444ef810fb6eb7efcb6ae,16,46),(0x3740f2d7088acc4ef6a8e8,16,49),(0x600fcc295f203428d0cfa,16,53),(0x139750eea07b3e0e7e087c,17,17),(0x1380c74142f1d8a0e53f18,17,25),(0x2465244d2cb3dd63d676dc,17,29),(0x184396fcf5c0e340e79d88,18,29),(0x11edb4947c2a5769b7d72,18,40),(0x1c82f6d2976a6d23e802c4,18,53),(0xbac66fdf73d7c4267fe34,19,46),(0x76894300226734cf3ac8ea,19,49),(0x1c379186eda81e1ed09704,19,51),(0x124c297501871246fbed6,19,53),(0x99cbf620d679ed4e35a1c,20,24),(0x26167b12eb721225a9c374,20,25),(0xef18d71c24e39caa3b4c,20,43),(0x1c1874da337f997f9ac604,20,46),(0x2961676efc3d03bbea31da,20,52),(0x1e9fa09b7eba13ae519f60,20,53),(0x472985c5e1c46bb760b88e,20,55),(0x2175c58bc39f19ab1fac42,21,55),(0x17ab4f4b6a0d5c2054f82a,21,56),(0x2a4d73a667c58426feaec,22,25),(0x1b3faa555670e8b8d6b93e,22,53),(0x1759f009ab442560ce9700,23,29),(0x15c03aba177e468125cd26,23,53),(0x1216c3420444c149bdf7a0,24,26),(0x59d61a2d9fb7b6d09b1bc,24,30),(0x4fcc0d22162b635d9b314,24,32),(0x1119a801572bed5d24af8,24,33),(0x455d7ca0ef0278f83594e,24,38),(0x31f36463fc28a1055fd2e,24,41),(0x12b25fef724c6a13b8a9c,24,42),(0x59101be5d7aa8f57b231c,25,33),(0x1beeaa3850b3a7d27dda4,25,42),(0x4c8ce3dc7d9112d75ef14,25,43),(0x1f77d8079a904a505d58b8,26,46),(0x19aebe1eaba9c7c6c25c30,26,49),(0xf12de10e4ca255eab488c,26,51),(0x1a511f17d8978a8f99184,26,53),(0x5b52f41fed4458d33e8f58,26,55),(0x4219181c26e0ee96f985f0,27,29),(0x5e5e80d2d2397c5e241ff2,27,56),(0x5c57b86b3e15dcf30f7c,29,31),(0xb7edc1f3797f60c89f6c,29,43),(0x5ac4222029e697bfdcccb0,30,35),(0x1dbe768f40cffdb5eb21a2,31,49),(0x103e9f0435eaca8e9b5300,31,53),(0x10e289d83b4f821837c088,32,32),(0x12401c71f896ca8088a48,32,40),(0x1d2006797f3b8732871a64,32,55),(0x420e0ff5a6ce15f51fde2c,33,35),(0xc544ef3a01acf877d30322,33,46),(0x9b1452b3d24dd40d58572,33,55),(0x1efa588d0c05098078278,35,38),(0xb7cac56144ee9dcf7f856,35,42),(0x140eb73b83f024694765d2,35,43),(0x2a7b24a4c564d74ac2fdc,36,40),(0x3b05a39ac9be391662e2a,38,39),(0x84f88e909789edbf39b41,38,55),(0x2004032831bf7f8620d5f,39,40),(0x6fe044c8d63dd0cfd9ca8,39,43),(0x23efec7bba2ce4398675b,40,47),(0xe4c335e18d560fdcbc9be,40,56),(0x934dd487a42fd5314bb9b,42,49),(0x6591c42d12866631fb97,43,43),(0x27eb17762df1864d2434a,43,49),(0x3b0095bcd5e19da83a4ef,43,51),(0x61697ca0076e6163fe72d,43,56),(0xda9de923652c10a0c7f8e,51,51),(0x2c2e3b9f0fba0e8da15b4f,56,56)]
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
theorem conclusion : AffineWireTree.Solves t43 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N43

namespace W113Vega13.C08.N44
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t44.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2051bba26a24b877e3abb4,0x1020010100110,[.raw 2 0x1ff77d7 19 0x1310205370535041d021c021802120a030a0f]⟩,⟨2,0x3953ec6319e1db28a3d65e,0x1001010101102,[.raw 2 0x1f7775f 25 0x13402143705360f31012b28240220101d0213061202102d15]⟩,⟨2,0x264ff048c38a23c98d2e3c,0x210010000111,[.raw 2 0x3df7fd5 8 0x12d020138020304]⟩,⟨2,0x452907870b62faae8a29ba,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c020138020304]⟩,⟨2,0x3dda6232dcaeb60f8d5d8,0x2010010001111,[.raw 2 0x3df7f55 8 0x12c020304013802]⟩,⟨2,0x3d552bf93cd6441b162f5e,0x121101011001,[.raw 2 0x375dd7d 19 0x5370535041d021c021802120a030a0f013102]⟩,⟨2,0x1b1313554aff6845248b76,0x1021011000011,[.raw 2 0x1f75ff5 31 0x136020a35193305320f2e012b64221e200c1d081802140212041128035a1b]⟩,⟨2,0x2b69ad7b1a979e744667a2,0x110120000110,[.raw 2 0x35dffd7 25 0x12e02193719361934022b02263223141914170a1264037d15]⟩,⟨2,0x1f9409acbaae4830362f36,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x8e2dc45212f4775ed4a08,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,0x25cb45e88929ab1ff43b38,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t44.length) := [(0x95260421b9f1cdd609caa,1,40),(0x27daba0163703dba5ec66f0,1,51),(0x44a72bb97217656eaec62,13,43),(0x919d47dc1d77d71c99558,17,24),(0x38cfe4d8b60d63ab5a0314,17,25),(0xbe8c57a238a9b837c1108,17,56),(0xb2b8b43ac800b4c30fb2e8,19,51),(0x126b2a2bba6bc3ee1630b8,20,24),(0x2a63f17ab2dcffd5b33f6c,20,25),(0x3aa56b36b4bd6d4f932988,20,35),(0x8f65c98d6a7f05a5f42fdc,20,46),(0x8662ce7a0041a24bedd1f2,20,53),(0xf268ae556c9883eefd4af4,20,55),(0x13cbbf26a2010c9de7ec64,21,24),(0xa48fdae88e2d311f8bd54,21,25),(0xa8c533b7995bcf41f37578,21,35),(0x2def6407be840624ee4ac6,21,55),(0x2d20f9d9770cd222037674,22,35),(0x2793785bbda65a8c9ef0a,22,43),(0x41c9fb372c1eb2f737587e,22,55),(0x115abde20a23fd5d0ec420,23,24),(0x3d41ac8039863691c88c2c,23,29),(0x3e394f88fa237e0fbc42c4,24,26),(0xc76b99379f8e8eaa80aa0,24,27),(0x1a37c65eda26710a3ffb40,24,29),(0x23ae688e7eda3a867707f8,24,33),(0x3f8ad058a789471e4f2ca,24,38),(0x3ff77a27f7ff5a2f723e4,25,25),(0xea548e1b7be4417ca1570,25,26),(0x3190d2c1235b6e7a430d10,25,29),(0x1fb371acdf826bbb7deec8,25,49),(0x23552a9c18962148f1076e,25,54),(0xa893480806086077915718,26,35),(0x2f5990ca34c6786d5dd828,26,49),(0x5d20e3127784b54b90cc,26,51),(0x1065a7534943fe2e3a1e3c,26,55),(0x4ac972b9f1092a428097a4,27,29),(0x9abddb74f7ec413b9eddce,27,55),(0x5f56d24fb9f4e2c8b1e3ec,29,29),(0x2275de7efd7f27ef88de,29,40),(0x4e57226b7826368137ada,29,43),(0x34195d289efcb250b4d338,29,52),(0x2c3758bb0fa4826cfe76de,29,53),(0x2c3aaa8e96f8c89f36605e,29,54),(0x3bfd5967b255f97b043b8,30,43),(0xe40c4aa37381d61cf372,30,55),(0x1ffc61fcc9acc6c256c00,31,43),(0xf6cb19e13b347ff7cd4a5c,31,49),(0x3bb86bd7e12b713bc6f1a6,31,55),(0x544eadd0913b0de3d2f8,33,43),(0xae52c7414adc784b3e49e2,33,46),(0x66992616f6099c8eb91254,33,51),(0x280cdcd01940ff100c79f2,33,55),(0xc5c714fa57167972884e38,35,48),(0x5a5a13e3842b81dfebb7e,36,51),(0x100b885f3d9f18fa90aa63,38,55),(0x54c04d3e6e28be1bc9185d,39,39),(0xf0881a6d94654cf4c11bf,39,40),(0x3a5cbea0550aa68e2b257,39,43),(0x5bc87d7af9670dbb6fa0f9,39,53),(0x993567306cc3f5131cb1,40,43),(0xec62b8f5a1ac3651bc1d2,40,44),(0x5936c8a2c2081d6ccd97,40,48),(0x7aa1ba0ff564d7ef93ac3,40,52),(0x1160ee5558709ed7177191,42,49),(0x985fefa51d3be372f059,43,43),(0x461b511f553eeaa6a734a,43,44),(0x2f9f603cc0b43ac4261df,43,53),(0xe5a52dc6e28a84fa6249b,43,54),(0x274eed1fdbc2b68b70e1b3,43,55),(0xbc518ca546145f9ac9605f,44,46),(0x7815a48f8d3fee067495c2,44,49),(0x13988edb65cf9c0c4ae559,46,46),(0xa540d20f2eef96b285cc1,48,49),(0x56c0ef1d660f8c872e56a5,48,51),(0x2507f52e834620bb5d701f4,48,56),(0x4b0fdc521deb6bba406f0b,49,52),(0x5efe884238477fa23fe3c7,51,51),(0xd0c9103143ff504f63ff6a,52,54),(0xfa7819a47c6f675daf7418,54,54),(0x116d38aa25a98b8b44096a1,55,55)]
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
theorem conclusion : AffineWireTree.Solves t44 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N44

namespace W113Vega13.C08.N46
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t46.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x50b429f5d0710eb009ea,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x6bef59f714d1181a2de,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,0x192ffa123e67202225c0,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,0xddd1755e3a3ee2c25a04,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,0xa23df79215c725808b5a,0x1021011000011,[.raw 2 0x1f75ff5 29 0x1360205371e330a320a2e012b50221c20081d0818021402120a035019]⟩,⟨2,0x8108bc0ad262b098bbd4,0x1021011001011,[.raw 2 0x1f75f75 38 0x13602030402c5377d356433193103db2e062b0126058a23642201be20641d28183c1104f11b]⟩,⟨2,0x215b4b03c2233e2a4722,0x2110010001110,[.raw 2 0x35f7f57 6 0x13302012f02]⟩,⟨2,0xe96d0e5b1508b3f0d034,0x10010000112,[.raw 2 0x3df7fd7 27 0x13802022a0129012802261e210a1e1e1a0a14018e120a0d02ca15]⟩,⟨2,0x3d34e2fc43db53a0f230,0x10010000211,[.raw 2 0x3df7ff5 26 0x13802022a012903261e210a1e1e1a0a1414127a110a0d02ca15]⟩,⟨2,0x1575ed1de452b36a3b2a,0x10011000211,[.raw 2 0x3df5ff5 34 0x1380206041937143437330532192e012b6e22141d021a0c1802123411280301871b]⟩,⟨2,0xaf7192004d72c1d464e6,0x1001010101102,[.raw 2 0x1f7775f 29 0x13402053619330530012b50241e230420021e1a1d0419021214064619]⟩,⟨2,0x59f6557753d932d9a27a,0x110110000210,[.raw 2 0x35d7ff7 30 0x12e025a38323605342d2f022b5a2302210220021902163a1101b4036419]⟩,⟨2,0x1e0b181f0595bf9e33fa,0x110101010012,[.raw 2 0x35dddf7 29 0x53619330530012b50241e230420021e1a1d0419021214064619013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t46.length) := [(0xe7b314fcf9076be6d214,3,38),(0x15d1042bac55126dfe8de,3,40),(0x1bc6a23de68c148a69ea,3,42),(0x9ee08ceb74db768bfd30,9,17),(0xd2be93cde7ad89914878,9,25),(0x2a2e35ef6bfc3bc8db08,13,29),(0x963f77ee96bdbc206514,13,51),(0x47c3e558987c201314f0,14,20),(0xc529dba7c2cd2500f88e,14,54),(0x4d15d9c3444c83762636,15,56),(0x1121618a8404db7e68b7c,16,51),(0x76b76ed6be6f27800d4,17,29),(0x1ca77c2af4a3a4c47f2e4,17,35),(0x94667848af1aa083952a,18,55),(0x1e6a10c86d8bdf9217bc,20,25),(0x60b38df50e8364d5f1c8,20,31),(0x255b92f15fbc85d77de,20,42),(0x234d6da676240664c791e,20,46),(0x1e123aa150752079684a,20,51),(0x19e869d2e0f1aa5fba908,20,52),(0x15f5b8b083bf96393ffc,21,24),(0x12a25c21c125ed4439954,22,25),(0x7c068bda29e73a823032,23,55),(0x28cc2ae9efe2ad23f79c,24,24),(0x11ab0a4e7a9d55dc1241c,24,25),(0x39e19d2ff04808107b28,24,26),(0x1497e4d5545eaa5bfe53c,24,30),(0x13d3d79ecd7f1f012ce0,24,32),(0x5cb328e70322f3fe90,24,33),(0x11ad8b7f730d43acf252,24,38),(0x7f0a442f47e028064a2,24,43),(0xfc4440506bcc2ae1f2c4,24,49),(0x330b623bbbd454e82892,24,56),(0x19f6c7b199a5e4624a384,25,29),(0x208c2a318f3c34bf56a14,25,35),(0xad951c65a934aa0d804,25,38),(0xe691950a0abb2e084eac,26,35),(0x3bbd0dd47390998f6eaac,26,51),(0x268a5600d1a5977225778,26,56),(0xcd25042bdcf0bd618f2a,27,49),(0x2773f03f2166e755bc0e,27,51),(0x1f86c57a0fd0cf2b2e98,29,30),(0xc921d785f5be2ab21f98,29,31),(0x15b8b112c0bd37e4f1a0,29,38),(0x18204ade2df0adf71b74,29,41),(0x999ab038e25bdc969bc,29,42),(0xd0e317445d5af134fefe,29,46),(0x1d7d243d41f6132f4044,29,51),(0xb32a44b02ef09db59bc4,30,32),(0x6817099e68bc75d071c68,30,35),(0x148c1e2f50d41e9f7c526,30,51),(0x27be1b4fe3595bbce0ea2,30,56),(0x1c2beffeb768db224db08,31,56),(0x363e98dfc4e075243814,32,32),(0x2af735282a33b3615734,32,34),(0x56ca8e32d49a5506c02,32,40),(0x2ba39607edf02810792,32,43),(0x894f88f26bc431583c4c,32,46),(0x145e4e45f0a30ed1a3474,33,35),(0x18e53989714b7c772d390,33,46),(0x22a97bb36d1d3c856026,33,51),(0x5977b331dbc078ed9cb4,35,42),(0x48b95149f1e69cbba33e,35,43),(0xaeab730bc2a9897a0a2,36,40),(0x6a1019805e1782343a7b,38,56),(0x1b9fce8b5d1206a93988,39,43),(0x1e089bd9bdb1431f36b6,40,49),(0x47d0c9bec65f40b681a7,40,55),(0x28aeb05f188ab43c4775,41,51),(0x14502d8fbffa908fbe40,42,54),(0x1bacddcc908cfb4080e,42,56),(0x8fd0713b7f7400dbd2,43,43),(0xb3c4df7529cb46eaa8e,43,46),(0x4b28ecbd75a182eafd82,43,56),(0x50fdce3298578246d9fa,45,49),(0x1845aeedf794856ac212,46,49),(0x94d5f2a8a8b7f8b667a5,52,54)]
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
theorem conclusion : AffineWireTree.Solves t46 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N46

namespace W113Vega13.C08.N48
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t48.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1e988,0x2010010000111,[.raw 2 0x3df7fd5 6 0x12c02013802]⟩,⟨2,0x25d24,0x1001010101102,[.raw 2 0x1f7775f 29 0x13402053619330530012b50241e230420021e1a1d0419021214064619]⟩,⟨2,0x2b405,0x1021011000011,[.raw 2 0x1f75ff5 21 0x13602053905370a331e2202210a20041d04181e11]⟩,⟨2,0x37dfd,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,19639,0x110010001112,[.raw 2 0x35f7f57 8 0x139020104012f02]⟩,⟨2,29096,0x1020010100110,[.raw 2 0x1ff77d7 25 0x131021939193819361932012b01280a201e1d0a1864036415]⟩,⟨2,0x1ec10,0x121101011001,[.raw 2 0x375dd7d 25 0x1939193819361932012b01280a201e1d0a1864036415013102]⟩,⟨2,8123,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,0x1a789,0x110120000110,[.raw 2 0x35dffd7 25 0x12e021939193819361934012b01260a201e190a1764036415]⟩,⟨2,22495,0x110101010012,[.raw 2 0x35dddf7 29 0x53619330530012b50241e230420021e1a1d0419021214064619013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t48.length) := [(1805,0,0),(2191,0,1),(1600,0,2),(2217,0,3),(2857,0,4),(2297,0,5),(3566,0,6),(2803,0,7),(3381,0,8),(3773,0,9),(3408,0,10),(3351,0,11),(3173,0,12),(1736,1,1),(3129,1,2),(2506,1,3),(1722,1,4),(2662,1,5),(3175,1,6),(2976,1,7),(3070,1,8),(3452,1,9),(3159,1,10),(3144,1,11),(3306,1,12),(0xeb82e,1,25),(66922,1,38),(44384,1,40),(0x2fdb9d,1,51),(0xc8739,1,56),(2032,2,2),(3679,2,3),(2548,2,4),(3742,2,5),(2567,2,6),(3399,2,7),(2623,2,8),(2512,2,9),(2521,2,10),(2523,2,11),(2826,2,12),(1352,3,3),(3439,3,4),(2811,3,5),(2032,3,6),(2088,3,7),(2928,3,8),(3175,3,9),(1696,3,10),(3790,3,11),(3725,3,12),(0x1664a2,3,24),(0x6f7118,3,35),(61506,3,43),(0xda8d7,3,46),(0x9c8be,3,51),(0x1bcd0,3,53),(0x3c77e0,3,54),(0x1ce66d,3,57),(1818,4,4),(3440,4,5),(2779,4,6),(3078,4,7),(3141,4,8),(2928,4,9),(2542,4,10),(2921,4,11),(2950,4,12),(1709,5,5),(1325,5,6),(2684,5,7),(2547,5,8),(2682,5,9),(1632,5,10),(2945,5,11),(3908,5,12),(2009,6,6),(2161,6,7),(2956,6,8),(3665,6,9),(3407,6,10),(3654,6,11),(2511,6,12),(0x218fa,6,29),(0x1085f2,6,35),(93381,6,43),(0x503a7,6,49),(1363,7,7),(2458,7,8),(3172,7,9),(2275,7,10),(2876,7,11),(3642,7,12),(1413,8,8),(2433,8,9),(3012,8,10),(3020,8,11),(2441,8,12),(1069,9,9),(3770,9,10),(1991,9,11),(1496,9,12),(0x1933de,9,25),(1558,10,10),(3526,10,11),(3178,10,12),(1247,11,11),(1407,11,12),(994,12,12),(20385,17,25),(0x77e7b,17,46),(0x362bb,17,54),(0x21cda,20,25),(0xd1527,20,46),(26901,20,54),(62634,23,49),(0x18a88,24,25),(0x5eb52,24,35),(0x5fe8c,24,36),(63423,24,39),(3156,24,51),(0x3b7d3,24,53),(0x6578b,24,57),(0x36250,25,29),(10083,25,43),(0x4e213,25,44),(0xb9ee2,25,49),(29666,25,51),(88265,25,55),(55672,29,31),(18933,29,43),(0x776ac,29,46),(22018,29,54),(0x554d2,29,57),(0x244c6,30,49),(0x3ecb0,32,39),(0x2d97b,32,46),(55371,32,52),(740,32,54),(0x55914,33,46),(0x312954,35,48),(0x153091,35,52),(0x138c92,35,53),(18377,36,43),(29074,36,49),(1819,38,39),(4214,39,40),(0x3cbb3,39,51),(1220,40,43),(137,43,43),(43978,43,46),(15270,43,54),(8955,43,56),(40342,43,57),(0x83a6b,44,51),(0x3605f,44,56),(0x118270,46,48),(0x178333,46,53),(0x123cbf,48,51),(0x384a9,49,52),(0x2000e6,49,57),(0x629d0,50,54),(0x99d2f,51,52),(0x9c7bf,53,54),(0xc808f,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(691,![14,3,-40,0,-16,13,-26,-12,19,-19,5,11,20]),(465,![20,-1,-20,-1,3,-40,40,-33,13,11,18,40,-22]),(52909,![1,1,-3,0,0,0,-1,-2,4,-3,0,-2,4]),(472,![11,10,-9,32,-2,25,11,25,-7,-36,22,-40,-40]),(51541,![1,-1,-1,4,1,-4,-1,2,2,2,0,-1,0]),(512,![40,2,-14,4,36,-29,-2,-34,-20,-27,5,25,-17]),(1540,![28,21,-28,-40,-30,-30,31,12,-2,25,37,-14,-2])]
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
theorem conclusion : AffineWireTree.Solves t48 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N48

namespace W113Vega13.C08.N49
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t49.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x7e987,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x1de99,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,78665,0x2010010000111,[.raw 2 0x3df7fd5 6 0x12c02013802]⟩,⟨2,67442,0x1001010101102,[.raw 2 0x1f7775f 29 0x13402053619330530012b50241e230420021e1a1d0419021214064619]⟩,⟨2,70373,0x1021011000011,[.raw 2 0x1f75ff5 29 0x1360205371e330a320a2e012b50221c20081d0818021402120a035019]⟩,⟨2,11581,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,63091,0x120100111100,[.raw 2 0x37df55f 29 0x5371e330a320a2e012b50221c20081d0818021402120a035019013602]⟩,⟨2,67792,0x110101010012,[.raw 2 0x35dddf7 29 0x53619330530012b50241e230420021e1a1d0419021214064619013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t49.length) := [(3096,0,0),(6601,0,1),(6749,0,2),(6528,0,3),(7194,0,4),(6760,0,5),(6173,0,6),(5946,0,7),(6853,0,8),(6241,0,9),(6292,0,10),(7553,0,11),(6479,0,12),(3242,1,1),(6797,1,2),(6599,1,3),(6649,1,4),(6778,1,5),(6704,1,6),(6885,1,7),(6772,1,8),(6670,1,9),(6574,1,10),(6301,1,11),(6350,1,12),(3295,2,2),(6692,2,3),(6444,2,4),(6387,2,5),(6831,2,6),(6952,2,7),(6374,2,8),(6822,2,9),(6828,2,10),(6284,2,11),(6845,2,12),(0x756ad1,2,35),(3361,3,3),(6538,3,4),(6710,3,5),(6637,3,6),(6666,3,7),(6652,3,8),(6631,3,9),(6633,3,10),(6635,3,11),(6655,3,12),(0x60117,3,23),(0xd4466,3,30),(0xcdfd1,3,32),(0x76f501,3,39),(0x34c7a,3,40),(0x24c42d,3,50),(54581,3,51),(0xb8600,3,52),(0x6712b1,3,53),(0x15630b,3,54),(0x96900a,3,56),(3010,4,4),(6477,4,5),(7249,4,6),(7421,4,7),(6549,4,8),(7043,4,9),(6990,4,10),(5533,4,11),(6546,4,12),(3191,5,5),(6682,5,6),(6537,5,7),(6377,5,8),(6736,5,9),(6820,5,10),(6823,5,11),(7069,5,12),(3092,6,6),(6078,6,7),(6632,6,8),(6286,6,9),(6295,6,10),(7410,6,11),(6581,6,12),(0x2694bb,6,53),(0x29c97,6,54),(3007,7,7),(6524,7,8),(6238,7,9),(6290,7,10),(7663,7,11),(6673,7,12),(3158,8,8),(6703,8,9),(6769,8,10),(6761,8,11),(7078,8,12),(3194,9,9),(6346,9,10),(7181,9,11),(6581,9,12),(0x2bc48,9,32),(743,9,40),(15887,9,43),(0x3a0623,9,46),(0x2d9850,9,51),(0x2a3cc3,9,54),(3196,10,10),(7086,10,11),(6461,10,12),(2512,11,11),(6484,11,12),(0x134953,11,57),(3103,12,12),(3192,17,35),(0x62346,18,29),(0x74673,18,57),(0x35145,19,35),(30341,20,25),(0x23c5c,20,35),(50567,22,35),(77183,23,29),(45238,24,31),(0x2c2fc,24,45),(0x2fd4e,24,52),(0x238a1,25,29),(0x1598de,25,39),(0x55e66,25,53),(0x1bf72,25,57),(55412,28,29),(0x32c01,28,35),(4795,28,43),(0x363cd,29,30),(61597,29,31),(22113,29,43),(77761,29,48),(0x4a78a,29,50),(0x4a092,29,52),(0x70037,32,35),(0xed9ae,32,46),(1113,32,53),(0x12bca5,35,39),(32672,35,42),(0x1afb19,35,47),(0x2ed607,35,50),(0x326d1,35,55),(0x5902e,35,57),(40540,38,39),(61843,39,43),(0x38f85e,39,46),(0xc6ee4,39,51),(0x1bc06,39,56),(1486,40,43),(97053,40,53),(16283,40,55),(0x1903a,40,57),(0x1908b,43,46),(63290,43,54),(12744,43,55),(0x32c88b,45,51),(0x4bacc0,46,50),(0x3da692,46,53),(0x611877,46,57),(0x178fa8,48,51),(0xb8f1c,50,54),(0x9ec1a,51,52),(0xbb3ca,51,57),(0x3abac,52,54),(0x50bc9,53,56),(0x20799e,54,57),(0xddcd3,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(30139,![2,0,-4,0,-3,2,-2,-1,2,-2,1,2,2]),(1604,![17,-14,-3,0,-27,13,18,25,13,12,8,-40,-13]),(14901,![3,-4,-3,0,-4,3,0,-2,3,0,1,0,0]),(690,![34,-40,-34,0,-37,34,0,-23,34,3,9,5,3]),(464,![40,18,-28,0,-29,-34,28,27,-34,25,30,-35,36])]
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
theorem conclusion : AffineWireTree.Solves t49 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N49

namespace W113Vega13.C08.N51
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t51.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x322a0,0x1010010000211,[.raw 2 0x1df7ff5 10 0x12c0201360209020606]⟩,⟨2,78376,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12c0209040136020604]⟩,⟨2,0x2e4c1,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x232bc,0x121101011001,[.raw 2 0x375dd7d 21 0x537053505320220061d02170a0914030f11013102]⟩,⟨2,0x31dcf,0x1001010101102,[.raw 2 0x1f7775f 19 0x134020537052c14240a230221081d0a06140f]⟩,⟨2,0x1dd1e,0x110120000110,[.raw 2 0x35dffd7 28 0x12e02193719351932012b012632231e191417320932060196037d17]⟩,⟨2,21046,0x1001021111001,[.raw 2 0x1f7d57d 28 0x193719351932012b012632231e191417320932060196037d17012e02]⟩,⟨2,35031,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t51.length) := [(13730,0,0),(27230,0,1),(28045,0,2),(27769,0,3),(26497,0,4),(27114,0,5),(26477,0,6),(27162,0,7),(27593,0,8),(27092,0,9),(28374,0,10),(27588,0,11),(26985,0,12),(13874,1,1),(27518,1,2),(27984,1,3),(26775,1,4),(27448,1,5),(27491,1,6),(26964,1,7),(27738,1,8),(27378,1,9),(28221,1,10),(27837,1,11),(26709,1,12),(23743,1,35),(0x20ada2,1,46),(0x604a7,1,51),(0xc6d3c,1,53),(0x248ca7,1,55),(13020,2,2),(26731,2,3),(27688,2,4),(28510,2,5),(27762,2,6),(28084,2,7),(27100,2,8),(27800,2,9),(27220,2,10),(25710,2,11),(27649,2,12),(0x41bcb,2,46),(0xeb82d1,3,3),(27924,3,4),(27666,3,5),(28096,3,6),(28012,3,7),(26497,3,8),(0x3f3bae,3,9),(26423,3,10),(26909,3,11),(28287,3,12),(0x3826af,3,25),(0x1b3cfa,3,29),(0x3e958,3,35),(82299,3,38),(0xe8d68,3,39),(0x325e30,3,46),(0x28ff05,3,53),(0xc1726,3,55),(14026,4,4),(26251,4,5),(27201,4,6),(27268,4,7),(28066,4,8),(26051,4,9),(27568,4,10),(28516,4,11),(27513,4,12),(13728,5,5),(27026,5,6),(26859,5,7),(28197,5,8),(27812,5,9),(28049,5,10),(27938,5,11),(26453,5,12),(13925,6,6),(26773,6,7),(28326,6,8),(26883,6,9),(27931,6,10),(28659,6,11),(26680,6,12),(0x121f0e,6,24),(0x6742f,6,32),(0xa5ea6,6,35),(0x643dd,6,39),(0x3f958c,6,46),(0x13cdda,6,49),(0x72db4,6,51),(13712,7,7),(27704,7,8),(27339,7,9),(27413,7,10),(27705,7,11),(27462,7,12),(13535,8,8),(28334,8,9),(25953,8,10),(26798,8,11),(27742,8,12),(0x1879f3,9,9),(28528,9,10),(27142,9,11),(26582,9,12),(0x26ac8,9,25),(0x78d15,9,35),(0x8d3e9,9,46),(0x79b26,9,51),(13260,10,10),(26912,10,11),(27813,10,12),(13437,11,11),(27929,11,12),(13870,12,12),(0x26855,17,25),(0x31e08,17,46),(0x32986,17,51),(1809,20,25),(16053,20,35),(7291,20,43),(0x946e3,20,46),(63430,22,25),(0x4379b,24,35),(80625,24,46),(50318,24,51),(0x3181f,24,55),(0x7b676,25,29),(0xb2847,25,44),(0x20e00,25,49),(0x85f76,25,50),(0x3f450,25,51),(0x67000,25,53),(0x3a800,29,29),(14747,29,31),(0x4bd54,29,36),(13275,29,42),(0x274cd,29,45),(0x9e3a6,29,46),(0xb2c14,29,53),(0x23352,29,55),(2807,30,43),(0x4fe5e,30,49),(0x4627d,31,49),(0x9e7dc,31,53),(30841,35,44),(0x3bf72,36,55),(8717,37,43),(95614,39,51),(0x1ff0f,39,53),(94896,39,55),(3320,42,53),(48041,43,46),(34241,44,46),(0xb9bf0,44,55),(0x5b210,45,53),(0xd0db1,46,49),(0x23ee0a,48,51),(0x27c7d4,49,52),(0x65bfa,49,55),(0x90ede,51,52),(0x15a80a,51,54),(0x3ceaa,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(81041,![1,1,-2,-1,-3,0,0,-2,3,-1,-2,1,4]),(410,![3,8,40,-9,0,-13,-1,-11,-18,23,-30,27,6]),(728,![13,15,13,-5,-40,27,-7,-4,2,32,16,-19,-22]),(1027,![21,26,-16,11,-8,-12,5,-15,-40,-11,29,20,3]),(615,![9,-8,2,-40,3,0,-5,-12,0,-14,7,2,-10]),(2846,![20,-20,8,4,-4,-13,-40,14,-16,-1,2,-21,20]),(2358,![24,20,-38,-33,27,31,32,20,-38,26,-40,-38,26])]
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
theorem conclusion : AffineWireTree.Solves t51 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N51

namespace W113Vega13.C08.N52
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t52.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x65954,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x305ae,0x1010010000211,[.raw 2 0x1df7ff5 10 0x12c0201360209020606]⟩,⟨2,0x21181,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,41971,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,70128,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12c0209040136020604]⟩,⟨2,58408,0x100100121100,[.raw 2 0x37df75f 35 0x13602643701fa3502c533032b0826322001be1d01e6190a182817281403f40303c219]⟩,⟨2,40615,0x1001010101102,[.raw 2 0x1f7775f 30 0x1340205352333012b0182243c2302210420021f2a1d0619021228066919]⟩,⟨2,39181,0x110101010012,[.raw 2 0x35dddf7 30 0x5352333012b0182243c2302210420021f2a1d0619021228066919013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t52.length) := [(4105,0,0),(8361,0,1),(7752,0,2),(8058,0,3),(7814,0,4),(8252,0,5),(8539,0,6),(7602,0,7),(8643,0,8),(8483,0,9),(8093,0,10),(8429,0,11),(9277,0,12),(4429,1,1),(8939,1,2),(8221,1,3),(7989,1,4),(8190,1,5),(8238,1,6),(7654,1,7),(7715,1,8),(0x14b660,1,9),(7433,1,10),(8769,1,11),(8395,1,12),(0x28c893,1,51),(4869,2,2),(8279,2,3),(8253,2,4),(8038,2,5),(8582,2,6),(8065,2,7),(7199,2,8),(8220,2,9),(7352,2,10),(8829,2,11),(7708,2,12),(4123,3,3),(8065,3,4),(8232,3,5),(8241,3,6),(8244,3,7),(8236,3,8),(8215,3,9),(8249,3,10),(8256,3,11),(8249,3,12),(0x7f09d,3,23),(0x11a3e5,3,24),(0x3aecd,3,25),(0xfb60f,3,27),(0x28b56c,3,28),(0x45675,3,30),(0x359403,3,37),(0x394bb9,3,39),(0x5aed5d,3,53),(0x726b6,3,55),(4378,4,4),(7982,4,5),(8595,4,6),(8583,4,7),(7976,4,8),(8609,4,9),(8371,4,10),(8027,4,11),(7666,4,12),(4149,5,5),(8169,5,6),(8119,5,7),(8429,5,8),(8038,5,9),(8227,5,10),(8165,5,11),(8492,5,12),(3719,6,6),(8603,6,7),(7523,6,8),(8386,6,9),(8217,6,10),(8107,6,11),(7092,6,12),(0x431d5,6,25),(0x1bd9e9,6,49),(0x208de0,6,54),(0x1b75e,6,55),(4499,7,7),(8306,7,8),(8301,7,9),(8815,7,10),(7705,7,11),(7709,7,12),(4426,8,8),(8138,8,9),(8838,8,10),(7799,8,11),(8445,8,12),(3654,9,9),(7931,9,10),(8019,9,11),(7986,9,12),(0x9f904,9,49),(0xa1755,9,54),(0x148ea7,9,55),(4511,10,10),(7527,10,11),(8084,10,12),(4376,11,11),(8296,11,12),(4288,12,12),(97810,14,29),(29355,15,29),(73924,17,35),(0x48e65,18,29),(2921,19,29),(88851,20,25),(0x3d970,22,25),(32070,24,30),(0x1e6c1,24,35),(0xdab61,24,46),(0x1b190,25,25),(68522,25,29),(29958,25,32),(6979,25,38),(0x892f0,25,39),(12054,25,43),(0xf1cd4,25,51),(0x6477a,25,53),(34019,25,55),(0xb533d,27,49),(0x363d0,29,35),(15176,29,40),(16783,29,42),(20051,29,43),(0x5b3a0,29,45),(0x37e13,29,52),(0x32012,29,53),(0x86477,29,54),(0x2f96e,30,49),(1411,32,39),(0x962dd,32,46),(0x1c0a36,35,49),(0x217ca8,35,51),(0x2f9626,35,54),(0x477c81,35,55),(0xab7c8,36,53),(4259,37,43),(2400,38,54),(9826,38,55),(63592,39,43),(0x65b15,39,46),(0x1bab0,40,49),(16849,40,55),(29076,43,46),(0x77cf9,45,49),(0xb8d03,45,51),(0xa9337,45,53),(0x19a61,45,55),(0xe31ef,46,49),(0x60b54,46,51),(0x3e9004,46,55),(0x132c29,49,54),(0x21b71a,51,51),(0xfe71b,51,52),(0x446641,51,54),(0x1c421c,51,55),(0xd556a,52,53),(0x6e1dd,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(97255,![3,1,-2,0,-3,1,-2,-3,2,-1,-1,1,4]),(3,![29,15,-16,0,-29,10,-21,-35,16,-6,-13,15,40]),(339,![3,-27,-40,0,0,5,-8,15,28,-2,31,-24,7]),(545,![32,2,-1,1,6,2,-40,5,-14,-7,0,-5,-29]),(628,![9,-1,-2,0,11,-7,14,-1,5,-40,-10,-5,0]),(0x6c4b1,![1,4,-1,0,-1,-4,2,1,0,0,3,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t52 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N52

namespace W113Vega13.C08.N57
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t57.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x10c742bcbef56d4b527bc,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0xe48d5174d23be5636f7e,0x10010001112,[.raw 2 0x3df7f57 19 0x13902032b022a0128192514130a1214117d0f]⟩,⟨2,0xef1648eb96c5fb2aff84,0x111021000011,[.raw 2 0x357dff5 27 0x138020f3423330531012b64240c20021e0c191c18021702115a17]⟩,⟨2,0xdde8d20070ce41412cb4,0x10010001211,[.raw 2 0x3df7f75 26 0x1390219383231192f322e032b022a01260a1d0a195011019615]⟩,⟨2,0x16a2a9b18ab9742eee3e,0x2110010001110,[.raw 2 0x35f7f57 6 0x13302012f02]⟩,⟨2,0x1009d34c3ff9c8f1998d6,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,0x3d6a659abb8ddc941128,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,0x1f1476c7360dce75972e,0x1000120111100,[.raw 2 0x1fdf55f 27 0xf3423330531012b64240c20021e0c191c18021702115a17013802]⟩,⟨2,0xf6c8efe7c783c1fb378c,0x1021010101100,[.raw 2 0x1f7775f 35 0x13702193901c8333230062b0128058a2401fa231e2001d21d28190a1201c80604a619]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t57.length) := [(0x106ddc82bc22851c5d342,3,38),(0xd296e4e183a231efc6c6,3,40),(0x9fc794c51f5930dd7704,3,43),(0x1078915576543a379756c,6,27),(0x995033a5a80502ca504a,6,38),(0x1d4fba4c64ab5c0d1670,13,32),(0x1e53b8282fc1d04267f06,14,49),(0x1c0de105c8da521ef71c4,14,51),(0xe90b9984c43ddb43a0b2,14,53),(0x200d983c21be598d8762c,15,49),(0x85f2acc838a6aebcf1e4,17,29),(0xd6f93f33a08909aefae4,17,32),(0x10496408953968da404ac,17,49),(0x10496408953968da404ac,17,53),(0x2235a655aa4b2e7a70e4e,17,56),(0x331a6beb3078fc838f34,19,32),(0x3a978c13c8b273080830,19,35),(0x8361cb39f465c128540,20,25),(0x1f15818fab9933063ceb0,20,46),(0x1bdc62a9b14b752737bc,21,25),(0x1be4dcb12014996f4800,21,51),(0xe38809287c6fe6f02ba0,21,56),(0x1cc2b0a954069faf601c,23,29),(0x15dfedb78222db9107268,24,24),(0x1dd9ba22b7b9c5bf7494e,24,49),(0x13711b106c73ea4db2a8,24,53),(0xe56a93cc802ba990c008,24,54),(0x1986e70893cbd9a6fee7e,24,57),(0x10fab84b879859fd8828,25,25),(0x2ec5dcef4ceac31f75c8,25,26),(0x89ac07261d15fc557fc,25,27),(0x21535d23b269853a9ee64,25,29),(0x8d653d363866b17c0ae0,25,54),(0x2b01b229bbad173c67c68,25,57),(0x4665327622f4371c67b38,26,49),(0x40161ed535c31a6c04dc,26,51),(0x1d5c24019e4762da2323c,26,57),(0x5ac4e78f0751e0414a18,27,54),(0xb445c87da64f28d0abd4,29,30),(0x665ac1711d17f93f2984,29,31),(0x401b3078437cb31b0ec58,29,36),(0x1cc0ad334307ba4bb000,29,38),(0x29fa1841829c30e92812,29,43),(0x2c3fe712d05ad61d7f0ce,29,45),(0x152632e8a431d7f156158,29,46),(0x412386eebf121f1f84,29,52),(0x315725270413fb39d203e,30,49),(0xe9242795c80c1c46c0ba,30,53),(0x4628886c56055269c27c,30,54),(0x2a6d9cd35213501a228d0,30,57),(0x3feb9460913ef8277df4,31,32),(0x1b210f6dea46a219ecc0c,31,49),(0x5b2a69bff2b5200693774,31,57),(0x18e452fd24a061db879ac,32,36),(0x57c85eb53d971ef9610,32,38),(0x1988386855ea3a810fda,32,43),(0xb1252982705ffd191f5e,32,46),(0x13186c4423fc1aa681738,32,51),(0x2304d0f99a83d57bf7088,33,46),(0x1a12cab9410340e4238e2,33,51),(0x13e494b317e6d7a11556,35,42),(0x27f3c2782a8997bad870,36,38),(0x2af3c2c2a719f743ff92,36,40),(0x3f3045d658937ec5067a,36,43),(0x49a3c848dd9cf02b91c5,38,49),(0x32e84d6f6c44ff6ba66f,38,53),(0x188f723470a174f98f92,38,54),(0x7df666031fb58358e40a,38,57),(0x7ab16b1f76ced8694,40,40),(0x5c8718b6e928651e7056,40,47),(0x2bb377fa08439a762406,40,55),(0x223778c34562322ac979,40,57),(0x1cf1d9621a6f1a7bee98,42,49),(0xb54aa7d1b8bd6b9d516,42,51),(0x89d3019ce7a8b3740,43,43),(0x368f4d4f80e73b3201cb,43,49),(0x20894f086ae2a880e804,43,51),(0x67139778fb7331c6603,43,54),(0x666635d117f0d3279c6e,43,57),(0x15e63a0d00eaaeb249644,45,51),(0x28980bd065b467993cbfb,45,53),(0x27773b16e28f9c99f8abe,46,54),(0x10e564c8ab3f4181e6d90,48,56)]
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
theorem conclusion : AffineWireTree.Solves t57 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N57

namespace W113Vega13.C08.N59
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t59.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xe2872e572ad7f10a1c50,0x210010000111,[.raw 2 0x3df7fd5 8 0x12d020139020304]⟩,⟨2,0xc555571636dd584918f4,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c020139020304]⟩,⟨2,0x331a429fd359db0f32248,0x2010010001111,[.raw 2 0x3df7f55 8 0x12c020304013902]⟩,⟨2,0x26b9e27edb98503c71100,0x1010020000111,[.raw 2 0x1dfffd5 17 0x12c020a3a053805350220061802120a0d]⟩,⟨2,0x2c4d2b7a1d255262d31d8,0x120101010011,[.raw 2 0x37dddf5 33 0x1963a019633019631062b012904d82446213c2001f01d3c193c12068717013702]⟩,⟨2,0x576a119c86cb8dd812fd4,0x110021000011,[.raw 2 0x35fdff5 24 0x13a02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x1bd6d2ad00d0f76b8e64c,0x110021001011,[.raw 2 0x35fdf75 30 0x13a02030419391931322e032b022a01260a1d0a193c180a150a11019617]⟩,⟨2,0x342238e238854447f64a4,0x1001010101102,[.raw 2 0x1f7775f 33 0x1340201963a019633019631062b012904d82446213c2001f01d3c193c12068717]⟩,⟨2,0x17158261079134e432a20,0x1021010101100,[.raw 2 0x1f7775f 33 0x1370201963a019633019631062b012904d82446213c2001f01d3c193c12068717]⟩,⟨2,0x13425a51e3f3ec157e808,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x1c129c66646c962bc6c,0x2101101110000,[.raw 2 0x375d5ff 8 0x13902012c020304]⟩,⟨2,0x13cc6716c37a6e8f95c10,0x110120000110,[.raw 2 0x35dffd7 27 0x12e02193a193719361934012b01260a2014190a170a1264036417]⟩,⟨2,0x2ffd44c0dd63817ce224,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t59.length) := [(0x2ce46c35af7c9dadefe14,3,38),(0xb2219b045a9cebbf0cec,3,40),(0x96386665ab19d6114ca8,3,42),(0x45e8ec039d1cde05890d8,3,43),(0x67c20f665844200904,6,38),(0x2b4a6a29c518b8e3acd68,13,58),(0x17a85d414b7da05c41fb8,14,25),(0xa71d795b416c53f36e6c,14,49),(0x22a04859f7a0fb5d7d7ac,14,51),(0x3b605e1ea0b7a76745590,14,53),(0xe3b4648632cd3ffb08fc,14,57),(0x9802088b7425532f1258,17,17),(0x2acf2286504937f8ba1c8,17,51),(0x12a833b594d6dad5bda0,18,19),(0x405547d310720c18de7e0,18,35),(0x3d0335047212dcb395e28,18,53),(0x23d79134b3c369ca42f60,19,35),(0x1ed1a140e9a8cf50e6db4,19,51),(0x3b1eca8d592b2c996f058,19,57),(0x373d14a50c03a4d998d08,20,20),(0x87df9239b38d62c6a11b0,20,24),(0x1a3b72fb9a2bf1443178,20,39),(0x640882e18147445d6dc,20,43),(0x183d20154c47d6b0a8f48,20,50),(0x112fcf41fbbe0861ee6e0,21,25),(0x4a937557789b3f1bb018,21,58),(0x137466807a9ceb7c689be0,22,35),(0x141a436c99b5a6b851dd8,22,51),(0x530eea9dd1364e43fd858,22,58),(0x7929106204fd4c4dd150,23,23),(0x9d74752bf4c3c729d780,23,29),(0x27ffcf23bccb347c997c,23,44),(0x952cb7cdd5b82d2ad9bc,23,54),(0x44238613f937dab59688,24,32),(0x17c68c91c5bfd38b41e90,24,43),(0x2dc70fbd702dde4a5eeb0,25,58),(0x1f669c40e2fdb502b4050,26,35),(0xaf1aa71ab099a822b147c,26,49),(0x3b83476df8f20d6cf6e4,26,55),(0x16c87c222136c23903d88,26,58),(0x46c066d2b969af7321418,27,29),(0xb80820264a082a051b9f8,27,49),(0x7271f177a7ff365487bc,28,53),(0x20091742f9b9d3bcd8114,28,58),(0x14c653a1d9d35d33692e0,29,31),(0x65c968572919775bcefc,29,40),(0x348674539b3729da9178,29,41),(0x11c6c05099a0e30f0dacc,29,43),(0x158dd84ea27bc4e7e5328,29,46),(0x6efd30518a2538d606d04,31,49),(0x2cbc14373ee2c5b9f6034,31,55),(0x1dfe6802f5af5863fd308,32,32),(0x1bab46ac8a9f453dde60,32,33),(0x6b9a31ed487a46867788,32,39),(0x401cb0790c2748bde10f4,32,54),(0x8abadab2e7436230baf46,33,51),(0x8338d6380abbc81afc80,33,54),(0x1241a6c8901cc3f7777074,33,58),(0x191cf13468da452a2af40,36,43),(0x105c5c6e3851c693d1d42,38,39),(0x69895c97ec0c70159d66,38,44),(0x39b2439d723e5d1bbcd4,38,48),(0x298fe8bd489587ed3be4,39,40),(0x4dfb4c056ddc2f4f21288,39,55),(0xa89921aa7b27ddf21fc8,40,44),(0xf3671ebf174338ddc68,40,48),(0x150731395c663d9c6203e,40,52),(0xaeda7d5260b527abd164,40,58),(0x46d0917665d9757a49c2,41,58),(0x6c566112b4e444d94c2,42,49),(0x76bfd059b589da0d3e35,42,51),(0x225b5f91f5291def628a,42,53),(0x1504b159c188d5e5095f4,43,49),(0x18fd86aca01d50a64832,43,51),(0x577121fc7c87dfd8fea8,43,54),(0x20d1bdf75537ea316e6e,43,55),(0x33c411bb47c303a4c23e,43,57),(0x456d3221b2bef8c1a5f46,47,54),(0xbaebac9e15f735d47649,48,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t59 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N59

namespace W113Vega13.C08.N60
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t60.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,99586,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d02013a020604]⟩,⟨2,0x1d294,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,9944,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013a02]⟩,⟨2,0x35a8f,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c020139020304]⟩,⟨2,93829,0x112011000011,[.raw 2 0x35f5ff5 6 0x13802013a02]⟩,⟨2,0x19548,0x1001010101102,[.raw 2 0x1f7775f 33 0x1340201af331930062b0128058a2402ac230a210a2001c81d141901fa06048d17]⟩,⟨2,9923,0x110100121100,[.raw 2 0x35df75f 31 0x503a4b334b2e052d032b0196224020021d201c021a0210020f01f019013602]⟩,⟨2,0x191c9,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,0x1c89a,0x120101010011,[.raw 2 0x37dddf5 33 0x1af331930062b0128058a2402ac230a210a2001c81d141901fa06048d17013702]⟩,⟨2,23863,0x1021010101100,[.raw 2 0x1f7775f 33 0x1370201af331930062b0128058a2402ac230a210a2001c81d141901fa06048d17]⟩,⟨2,0x18719,0x1001011020011,[.raw 2 0x1f75ff5 31 0x13602503a4b334b2e052d032b0196224020021d201c021a0210020f01f019]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t60.length) := [(2014,0,0),(3630,0,1),(3476,0,2),(3577,0,3),(3706,0,4),(3424,0,5),(3264,0,6),(3496,0,7),(3424,0,8),(3504,0,9),(3669,0,10),(3780,0,11),(3613,0,12),(1845,1,1),(3626,1,2),(3597,1,3),(3606,1,4),(3540,1,5),(3576,1,6),(3662,1,7),(3570,1,8),(3596,1,9),(3575,1,10),(3578,1,11),(3657,1,12),(0xb9a51,1,51),(1904,2,2),(3605,2,3),(3684,2,4),(3476,2,5),(3760,2,6),(3681,2,7),(3573,2,8),(3527,2,9),(3744,2,10),(3551,2,11),(3468,2,12),(1845,3,3),(3639,3,4),(3545,3,5),(3551,3,6),(3672,3,7),(3592,3,8),(3646,3,9),(3563,3,10),(3652,3,11),(3747,3,12),(0x19bee4,3,25),(0x386c32,3,35),(0x421670,3,36),(92200,3,40),(0x2685e,3,43),(0x2bf607,3,46),(0x3b6789,3,51),(0x72ed1,3,52),(0x530179,3,56),(0x86608,3,57),(2042,4,4),(3206,4,5),(3482,4,6),(3698,4,7),(3530,4,8),(3574,4,9),(3461,4,10),(3482,4,11),(3597,4,12),(2120,5,5),(3966,5,6),(3481,5,7),(3923,5,8),(3799,5,9),(3652,5,10),(3603,5,11),(3634,5,12),(2047,6,6),(3628,6,7),(3862,6,8),(3678,6,9),(3693,6,10),(3426,6,11),(3343,6,12),(0x83df2,6,29),(0xf6c7f,6,39),(0x1624f1,6,49),(0x1bfaba,6,53),(0x3e859,6,55),(1870,7,7),(3587,7,8),(3669,7,9),(3520,7,10),(3585,7,11),(3669,7,12),(1927,8,8),(3752,8,9),(3495,8,10),(3488,8,11),(3656,8,12),(1882,9,9),(3459,9,10),(3540,9,11),(3772,9,12),(1951,10,10),(3711,10,11),(3325,10,12),(1895,11,11),(3650,11,12),(2008,12,12),(0x457a2,18,35),(60914,20,54),(89881,20,55),(42769,25,29),(722,25,43),(0x82979,25,44),(0x7b381,29,35),(0x1493b9,29,36),(22335,29,43),(0x826d0,29,46),(0x2d33d,29,51),(68602,29,52),(0x123110,29,56),(0x9bdc3,29,57),(0x54e0e,32,44),(0xbe217,34,54),(0x2897f,35,35),(0x1d9ef,35,51),(0xfebe5,35,53),(0xc6c67,35,56),(0x204a03,35,57),(9200,36,43),(0x1b31e,36,54),(0x2a808,36,55),(0x3c55d,39,39),(8322,39,43),(12644,39,54),(0xe72d4,39,55),(0x20ff5,39,56),(64697,40,44),(24622,40,52),(8782,40,54),(233,43,43),(49321,43,44),(18393,43,56),(11659,44,46),(0x83645,44,49),(0x6edfa,44,51),(0x8ce84,44,53),(0x36001,44,55),(0x1ac36a,44,56),(0x1a6009,45,49),(0x136dc1,46,49),(0x5f72f,46,54),(0x1bb45b,48,51),(0x85a03,48,55),(80947,48,56),(0xffcd3,49,52),(0x1027ba,49,54),(0x33360,49,55),(0x2298e,50,53),(13513,50,56),(0x5f824,51,52),(0xf2516,51,58),(0xa4cf5,52,53),(0x3ef65,52,55),(0x8b07b,52,56),(0x8f91a,54,56),(0x48ca1,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(478,![30,0,-40,-2,-37,36,-27,-22,6,10,-7,25,33]),(46720,![3,-3,-3,0,0,0,-2,3,3,0,3,-4,-2]),(223,![20,3,-1,11,20,-40,-39,8,-24,-8,-8,11,17]),(74428,![1,-3,0,0,3,0,0,-4,2,-3,0,0,0]),(2458,![17,-3,9,-6,-19,-3,0,-9,-21,-21,40,21,-29])]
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
theorem conclusion : AffineWireTree.Solves t60 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N60

namespace W113Vega13.C08.N62
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t62.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x18ca2eb8d430c846634bfa,0x110010000211,[.raw 2 0x35f7ff5 10 0x12d0201380209020606]⟩,⟨2,0x2d7660c8517fb73b4b4bba,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x5ef5e1215b0a95fc9d78d6,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,0x14d114c3c89af6f8b1d0a8,0x2110010001110,[.raw 2 0x35f7f57 6 0x13302012f02]⟩,⟨2,0x14ce310b3cae48bd7e989c,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0206040138020904]⟩,⟨2,0x8d67bbf8dc2459fdf1bb0,0x1000100121100,[.raw 2 0x1fdf75f 35 0x1380201af3901963601af3501fa2d022b05280c26019623641d2819140e140d03a919]⟩,⟨2,0x20f4d0277937f0564d13e0,0x110100121100,[.raw 2 0x35df75f 31 0xf3837330f32192e022b018c222c200c1d0a1c0c1804140411019619013602]⟩,⟨2,0x6377619eae421ef8a88cec,0x10010001211,[.raw 2 0x3df7f75 28 0x139021931322f4b2e022b012a012632230a1d0a1946110a0e019617]⟩,⟨2,0x272ed827fe20d7e1ddc948,0x10010001112,[.raw 2 0x3df7f57 19 0x13902032b022a0128192514130a1214117d0f]⟩,⟨2,0x5853090b0cb91e7ef24604,0x1021010101100,[.raw 2 0x1f7775f 35 0x13702193901c8333230062b0128058a2401fa231e2001d21d28190a1201c80604a619]⟩,⟨2,0x50425166a655bae2e460e,0x1001001111201,[.raw 2 0x1f7d57d 12 0x13801360132022308012e02]⟩,⟨2,0x2e33d9a9e81fb715371946,0x1001011020011,[.raw 2 0x1f75ff5 31 0x136020f3837330f32192e022b018c222c200c1d0a1c0c1804140411019619]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t62.length) := [(0x1a52e49bf09953be1adf72,3,38),(0x12166ce7a57022bda72278,3,43),(0x167d6cbad783b166685fdc,6,27),(0x1870e6426d39d510c6ab7c,6,30),(0x11a425eccef109ab8ab456,6,38),(0x27f2bcf49666c40f15f404,14,29),(0x6bb5241e4872ddf759d50,14,32),(0x16152d9eb7fa201eab0ce2,14,49),(0xb2b3d3fc922d0eb59ab450,14,51),(0x5cfb9f240b66601cf51df6,14,53),(0x425587503be99acabf030c,15,51),(0xbf2e11d67c6a0ff366e8,16,55),(0x13160bfbe0885592c8996c,17,32),(0x5073e234926cfcabd3b882,17,49),(0x5d4820d9f6c2acde7e502e,17,55),(0x27aa1d028cca3f834dba38,18,29),(0x82315603aac891f920448,20,25),(0x83b671868d9b480cc3ae60,20,35),(0x6b3bfd02f8b3c6db28e02,20,38),(0x184516c7cf04d05deded438,20,46),(0x78da07d0abf0e2d3c9469e,20,52),(0x6e78365e63d265b95c70b2,21,57),(0x4b4c91c5047cb5205e712c,22,35),(0x7ff11a7190b0eb3b918e3e,22,51),(0x3f43ccb0255d43d0f597fe,22,55),(0x27abb4bc72d9f17d33f80,23,40),(0x45f2f8d7f5a5ad06bcb148,23,57),(0x4191637b0130e21aeab188,24,25),(0x3c1440330e8af0bc751a48,24,54),(0x5a9931ba10aafccd1bdba8,24,55),(0xea5c181f683f380d3eaec,25,25),(0x5995721baa0280bfe02180,25,29),(0x7f694bccb108fc5815ae9a,25,54),(0x9776bf940d3b3febdc3950,25,57),(0xf2524e5f6af8ede8b1b156,26,49),(0x1afd232f718a72549863a4,26,55),(0x1bb02f8994b977af415718,27,29),(0x9365aed534b9f767f38e30,27,49),(0xb1851b935ba21062731e4,29,31),(0x575e2858f49af9fef912a,29,38),(0x3b754ea16a2fd214ac51c,29,40),(0xdc92d350c00a4750d6c6,29,42),(0x7d528411a3b645411100e,29,43),(0x4a5dec13ad38cf45f097de,29,45),(0x389f086b1e2904b383150e,29,46),(0x91d9883c539c4fb0507a6,30,44),(0x14c040a2ca6e4a46a9ac1e,30,49),(0xc54e40672ad1917a0056ea,30,54),(0x882a7cdaf3fd25037e9c8e,30,57),(0x24731eb4e235aa24fe8b6a,31,49),(0x1673dccdf3891122665bae0,31,57),(0x4d825773d83d18051a07c0,32,32),(0x25f3ab42484bc7d29cd21a,32,48),(0x441599977d02d2e8cc734a,32,51),(0x2739c45bb6e857edd76c60,33,35),(0x12294dd072f8a976b7ce2d8,33,46),(0x137f8e5ab8bf8456584408,33,51),(0x1a24e2be513899a50b4ba6,35,42),(0xcf0479997af4af75b1253,38,51),(0x14b08c5372392634f2c78b,38,53),(0x2dc66f50200cc88e44241,38,54),(0x32922c3567236da1b3ca3,38,55),(0x131a834bee21ca9c537d75,38,56),(0x15e02e01fdf910ba12cdfb,38,57),(0x2d78aab2ab4854848cbf,40,40),(0x13d77f3bcb9084d20653e3,40,47),(0x9673c72fa9143b8f39ae7,40,50),(0x7ba3c4320547d08ba9c68,40,54),(0x14c58578877301934b226c,40,55),(0x94fdf14e47066443d1d95,40,56),(0x1a7d477f8f385d253d1cb2,40,57),(0x8835f9ef74b7628360464,41,57),(0x471408ce0bf2b49c608c0,42,49),(0x548be824965a806cfa58,42,57),(0x13e6de14fd43d72af7910f,43,51),(0x80e612c27b410d8c9bef0,43,56),(0x2ba69b0e1df87ddb1e5eac,43,57),(0x33833a307d5f37130a7420,45,56),(0x11a9aefbda414de17fa1803,46,54),(0x1d9b39b08c81bb81aafb84,51,51)]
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
theorem conclusion : AffineWireTree.Solves t62 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N62

namespace W113Vega13.C08.N64
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t64.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x338ff3d02f00d2cdbc0,0x110010000211,[.raw 2 0x35f7ff5 10 0x12d0201380209020606]⟩,⟨2,0x21c9b34d7363878c4110,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0xa145a5a09a413696070,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,0x83f683f547b900f880,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0206040138020904]⟩,⟨2,0xa81ee7db1f4b51195f0,0x1021011000011,[.raw 2 0x1f75ff5 31 0x13a020f3837330f32192e022b018c222c200c1d0a1c0c1804140411019619]⟩,⟨2,0x1a8b47c532d46acc9ce0,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c020139020304]⟩,⟨2,0x20707a71fb13a974470,0x111011000211,[.raw 2 0x3575ff5 10 0x12d0209020606013802]⟩,⟨2,0x4583a7da5d0e6b629e0,0x1001001111201,[.raw 2 0x1f7d57d 12 0x13801360132022308012e02]⟩,⟨2,0x20bb408ecc3e9fadf20,0x1001011020011,[.raw 2 0x1f75ff5 31 0x136020f3837330f32192e022b018c222c200c1d0a1c0c1804140411019619]⟩,⟨2,0x132699a97d97dddecb90,0x1000100121100,[.raw 2 0x1fdf75f 15 0x13802193a1935192d012b0126190b]⟩,⟨2,0x1315828723de97853b0,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13802012d0209020606]⟩,⟨2,0x48b645d781a84d18040,0x2000100111100,[.raw 2 0x3fdf55f 30 0x13802733a37390a361e3505342d330f32552d01280a230c120a06018719]⟩,⟨2,0x3b286bdeb2290b37ca0,0x120100111100,[.raw 2 0x37df55f 31 0xf3837330f32192e022b018c222c200c1d0a1c0c1804140411019619013a02]⟩,⟨2,0xc55434b1e2a6b896a40,0x1001010101102,[.raw 2 0x1f7775f 29 0x13402053a19330530012b50241e230420021e1a1d0419021214064619]⟩,⟨2,0x1144a38bd259dee97890,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,0xd8fe0edf10628c6a530,0x120101010011,[.raw 2 0x37dddf5 29 0x53a19330530012b50241e230420021e1a1d0419021214064619013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t64.length) := [(0xa2927c4d162954c29920,3,30),(0x22e2ec77c5b05b8ab9d0,3,39),(0x179ed50f4cb25e5a66b0,3,40),(0xc701562c31be8bdd240,3,43),(0x5a080d262e81dd6a45f0,9,51),(0xca09f7b4165bfa68c76,13,53),(0x2533fe123e4998d494d0,14,51),(0x28ddd148ababc05ffb08,14,53),(0x14cde71876def58e0d00,16,35),(0x33a3c72c64fc7472c36,17,53),(0x2d63da68ed08e9a38500,18,29),(0x38fbca6325d4b74cd1a0,18,34),(0x9e3202727c2027a5ec0,18,35),(0x1177304528b002375c7a,18,53),(0x36d29e6ef1a9b69118c0,19,35),(0x28a7e96cf4c5e5398e80,21,46),(0x2643bd3e3d4153909de0,22,35),(0xdf9816bc037291da320,22,58),(0x177c9c6cc057112070fe,23,53),(0x1e174f198a5749d921f0,24,39),(0x20e3dc527f7c0de0e9d0,25,55),(0x238cfb3b990b75e37230,25,58),(0x487ce76a914213e7c8b0,26,51),(0x3bced3ec9f8db29b7710,27,58),(0x2b017d616e582a8946c0,28,35),(0x159374c6e812dfdd8100,29,30),(0x39dc9e8117caa788d8c0,29,35),(0x1061e445e3f4ba0bfc0,29,40),(0x46b6ae88b28bcdbdf70,29,45),(0x8522ced7a4604a274500,29,46),(0x4984729b9eb65420f50,29,51),(0x4e327997ef34c4f8c210,29,58),(0x4955b00b9f65ae0c9910,30,39),(0x3ab24583766d561e2e00,30,55),(0x4176811d987d3f5be40,32,32),(0x1baeed021af5f257280,32,43),(0x1b4cef53c19b000c46f0,32,45),(0x1d06abddc0a2eae0fe70,32,46),(0x81aae335411ae64cea00,33,35),(0xf8a906f87e099335a40,33,46),(0xc9c39366602426a339a0,34,34),(0x8857699cee35c294c10,35,42),(0xb63dc84db4b69a2570,35,43),(0x1b1c8e069ad0dff1290,38,39),(0x7476fb747bd5e09a5,38,53),(0x4f10d5cb02cdbf1a3c0,38,56),(0xc5b94eb75a965ed5a0,39,40),(0x5756949123f4a23b360,39,43),(0xc4dfc3617440e9bf6ef0,39,46),(0x9b01dd6690b9a1c94538,39,54),(0x6625407d473ddbbd9a80,39,55),(0x6499162b671637a7b8,40,43),(0x1d998305a31918851b0,40,52),(0x7a768e7c7f919d6ebe0,40,56),(0xd1be126710a17b3a958,40,58),(0x8835dd751e91653b20,43,43),(0xba1a1e670a060685618,43,46),(0x806ce5ffc993d6b5264,43,53),(0x12d482ecbbbdb6a40278,43,58),(0x315f65fd97fbb7abf308,44,51),(0x193d1df166537673b758,45,49),(0x5deeeb66fbb9bbce4fe0,45,55),(0xae056a5e41f41f1a7b98,45,56),(0x4d1f6261180985d38430,45,58),(0x2f6efa1ce24240c5e9b8,46,50),(0xa2a350fe0e7fbc078ea8,48,51),(0x4f69822dff82bca729a0,49,54),(0x3e97900129ad64a2f5d8,51,51),(0x4d2c07f0fa77e96ee1c8,52,55),(0xcc6b8baba5aac675270,52,56),(0x52efa0b724b7a0e139a5,53,54),(0x1e1e5dda4d745411c828,53,56),(0x1106cd9133b38daa3fd0,54,56),(0x6fd3512629bf8af58ec0,55,58),(0x9a96b33849864a1f108,56,57),(0x1f291c24545871c41228,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t64 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N64

namespace W113Vega13.C08.N65
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t65.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x54718,0x1010010000211,[.raw 2 0x1df7ff5 10 0x12c02013a0209020606]⟩,⟨2,0x1c738,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,41876,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,14528,0x1001201111001,[.raw 2 0x1f7d57d 8 0x12f020304012e02]⟩,⟨2,41907,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13802012d0209020606]⟩,⟨2,61598,0x1001010121100,[.raw 2 0x1f7775f 37 0x13a013701360601af331930062b0128058a2402ac230a210a2001c81d141901fa06048d17]⟩,⟨2,21373,0x100100121100,[.raw 2 0x37df75f 23 0x13a02193737361931052c0128082102200c1d0a033713]⟩,⟨2,0x24e7a,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,34407,0x1001010101102,[.raw 2 0x1f7775f 33 0x1340201af331930062b0128058a2402ac230a210a2001c81d141901fa06048d17]⟩,⟨2,12450,0x1001001111201,[.raw 2 0x1f7d57d 12 0x13801360132022308012e02]⟩,⟨2,53328,0x1001011020011,[.raw 2 0x1f75ff5 21 0x136021e3a1937012b0c200c1d02160a10020f3c11]⟩,⟨2,80514,0x120101010011,[.raw 2 0x37dddf5 33 0x1af331930062b0128058a2402ac230a210a2001c81d141901fa06048d17013702]⟩,⟨2,24441,0x101101011201,[.raw 2 0x375dd7d 10 0x13a0136013206013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t65.length) := [(12402,0,0),(25463,0,1),(27077,0,2),(26281,0,3),(27722,0,4),(25654,0,5),(26871,0,6),(27302,0,7),(26123,0,8),(26360,0,9),(26384,0,10),(25446,0,11),(25137,0,12),(12950,1,1),(26665,1,2),(26197,1,3),(26829,1,4),(26132,1,5),(26504,1,6),(26669,1,7),(26250,1,8),(26395,1,9),(26270,1,10),(25818,1,11),(25732,1,12),(12856,2,2),(26152,2,3),(25027,2,4),(26796,2,5),(26020,2,6),(25571,2,7),(26346,2,8),(26381,2,9),(26226,2,10),(26797,2,11),(26887,2,12),(13098,3,3),(26252,3,4),(26322,3,5),(26256,3,6),(26167,3,7),(26257,3,8),(26338,3,9),(26186,3,10),(26251,3,11),(26268,3,12),(17256,3,23),(0x1717b3,3,25),(90447,3,31),(0x3067d,3,40),(52968,3,43),(82688,3,44),(0x34a67d,3,45),(0x12fe01,3,46),(0x3af6ad,3,55),(12571,4,4),(26812,4,5),(25233,4,6),(25094,4,7),(26433,4,8),(26020,4,9),(25972,4,10),(27036,4,11),(27645,4,12),(12812,5,5),(26667,5,6),(26835,5,7),(26092,5,8),(26037,5,9),(26470,5,10),(25966,5,11),(25568,5,12),(13156,6,6),(25773,6,7),(26292,6,8),(26445,6,9),(26265,6,10),(26675,6,11),(26542,6,12),(0x2356d2,6,35),(0xe0312,6,39),(0x16cbb3,6,46),(0xd09b3,6,53),(0x1c2b98,6,55),(12660,7,7),(26340,7,8),(26296,7,9),(26040,7,10),(26868,7,11),(27123,7,12),(13099,8,8),(26160,8,9),(26231,8,10),(26184,8,11),(26108,8,12),(13068,9,9),(26386,9,10),(26348,9,11),(26107,9,12),(13071,10,10),(26345,10,11),(26336,10,12),(12827,11,11),(25450,11,12),(12672,12,12),(0x1d409,18,25),(83862,18,29),(3467,18,43),(0x27acd,20,54),(7189,23,35),(60078,25,25),(75349,25,29),(0xa7c90,25,44),(0x4b3f3,25,52),(0x2405f,25,54),(84447,29,29),(0xd60f9,29,35),(48538,29,37),(19818,29,40),(0x887fb,29,45),(0x3090e,29,46),(0x21040,29,51),(97052,29,52),(97510,29,53),(31709,30,54),(0x32d51,30,55),(0x6adbf,32,53),(0x530c3,35,36),(23949,35,40),(0x49154,35,47),(0x1742f2,35,55),(5428,35,56),(1771,36,54),(0x420f0,37,54),(0x1ed93,39,45),(0xbf122,39,46),(68021,39,51),(0x43dd1,39,54),(0x2e863,39,55),(186,40,43),(48753,40,44),(11498,40,52),(32480,40,56),(0x13dea6,44,45),(0x1ae58f,45,49),(0x8ec7d,46,53),(0x90ca3,46,54),(0x1c2953,46,55),(0x12adb3,48,51),(24487,49,50),(0x8dc45,49,52),(0xa5960,49,53),(85980,49,54),(0xbfb9f,49,58),(0x1f67f5,51,52),(0x1586e2,51,53),(0xda5ee,51,54),(0xa8784,51,56),(0xff869,51,58),(0x5fd1a,52,55),(0x60ca8,53,53),(0xa908a,53,54),(0x3a65c,53,55),(0x53699,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(38353,![4,2,-3,0,-4,2,-2,-3,0,0,-1,2,3]),(232,![38,17,-25,-1,-40,19,-17,-30,4,0,-5,23,32]),(1017,![35,-6,-22,9,-4,9,-8,17,12,-5,22,-40,-24]),(24,![0,0,19,3,-40,12,38,6,-3,20,15,9,-20]),(2898,![14,29,10,9,-8,-40,2,10,-10,-35,16,13,-5])]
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
theorem conclusion : AffineWireTree.Solves t65 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N65

namespace W113Vega13.C08.N67
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t67.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xcd48d9507a351d4deda760,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x2a0e0cd640b29a75fa1612,0x2110010001110,[.raw 2 0x35f7f57 6 0x13302012f02]⟩,⟨2,0x5022e8584eacb38709d29e,0x120101011001,[.raw 2 0x37ddd7d 13 0x1938012b012819070131020904]⟩,⟨2,0x4f06a39dee6f6e04e8e628,0x1021010100110,[.raw 2 0x1f777d7 13 0x1310209041938012b01281907]⟩,⟨2,0x5154a47f7601856abeeeda,0x110100121100,[.raw 2 0x35df75f 13 0x1938012b012632221909013602]⟩,⟨2,0x50171b1d4d3935fb499be6,0x110101001120,[.raw 2 0x35ddf5f 8 0x138020136022204]⟩,⟨2,0x764a44b29fcbb202c54c2,0x1001010100112,[.raw 2 0x1f777d7 17 0x137013401310209081938012b01281907]⟩,⟨2,0x69e750cc3a6ec574cf3a5e,0x1010010000121,[.raw 2 0x1df7fdd 6 0x12c02013502]⟩,⟨2,0x48e1a6955f1bee864c5ef4,0x110101001210,[.raw 2 0x35ddf77 21 0x138020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x2bded825d5e98ec6da21c8,0x1020010100110,[.raw 2 0x1ff77d7 13 0x131021938012b012832091909]⟩,⟨2,0x1076b8e03cc003833a7098,0x110100101120,[.raw 2 0x35df75f 8 0x138022204013602]⟩,⟨2,0x66e5e35102806906f5c9e,0x1001010110021,[.raw 2 0x1f775fd 8 0x136022204013802]⟩,⟨2,0x181d4d721ef78019f2fa36,0x111101011002,[.raw 2 0x355dd7f 17 0x1938012b01283209190901370134013106]⟩,⟨2,0x782c622931e9fa5067e08,0x1001011020011,[.raw 2 0x1f75ff5 13 0x136021938012b012632221909]⟩,⟨2,0xdbf8826d5983a52915d2c,0x111101001210,[.raw 2 0x355df77 17 0x138020904193719341931012b0126190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t67.length) := [(0x666d41939e4826dee9758e,3,43),(0x86e3f2aea34e5276b5ea66,14,51),(0x165ec4c78dced27eb0604,16,24),(0x8a7fb413455d42e6241dbc,17,17),(0x4145d4b9f924546624bd1c,17,19),(0x7554ca79c779574a296bd4,17,34),(0x907c7ba62020956ad671fc,17,35),(0x5e5da5446c647eb7cba578,17,45),(0x19f1030bcafdf7b86ea7da4,17,46),(0xb198415330746f25d6c74e,17,49),(0x175c073592662631ab97f08,17,51),(0x26b55a1ac678e17fad5afc,18,49),(0x15f077b61fb798043dd4be,20,45),(0x12f685d878c335aae569ece,20,46),(0x16ddad088ce532e71793380,20,52),(0x4947f5dc6126f8a1973558,21,35),(0x2667595a7ae9d98b3ee646c,21,46),(0x2e73a8e97a894230b296e8,22,24),(0x34235406652c8ebc2a2d768,22,35),(0xa11bdbf58f0e860bd001c,22,46),(0x6ff2d93819083a0f94c0c6,22,51),(0xdb4db0f72ed9dff700f8a,23,40),(0x5cfe0f2536349b02ada88,24,27),(0x51acb5117601ec9211f448,24,30),(0x1785743d0a902af9791938,24,39),(0xcdeefb9924be2ec7b0d8a,24,40),(0xc82d8811f3c4200ef944,24,41),(0x3b4dd9d5702b598d16b88,24,43),(0x880ce28009ab51ccdae4e8,25,25),(0x1a537ee4653e626b833dda4,25,47),(0xa31085c40e7e1c6476740,26,46),(0x11d91519121b86ddfd63d78,26,51),(0x7b88768b86fa072006af0,27,51),(0x732ae00de81f9c078ab29a,28,56),(0x5d9d13f2f98f4413a31344,29,31),(0x2c00b95bc942ed89cbf06,29,38),(0xede9ae4c813a365e0aeb6e,29,50),(0xb7d0218974b5f06ebfc342,29,51),(0x747fdfdc4bd69ce5aaf794,29,52),(0x126493272790288e86074f6,29,53),(0x847fcf94080ec8b132c24e,29,54),(0x1e1bd40dbaa134a39ff8f7c,30,56),(0xf25f73b6afbec578f7d4d2,31,49),(0x185565d70732542f94f45a,32,43),(0x1ba92129ce22e1fb222328a,33,46),(0x86ca14be1d88f875064fea,33,51),(0xcb19a64d47fe3841c66b8,35,38),(0x5f66bcf9fb64799e59e0a8,35,42),(0x1d87fd3f81f4e26bf32fa4,35,43),(0x37b0fbb2d28086e3b9fb7d,38,39),(0x1399de86d505d428f410d4,38,45),(0xb543d97ddcb6ed3312bb,38,52),(0xd71b0faa5050a17dece93,38,53),(0x4f3616a5483a6f6b52e97,38,55),(0x1e1822033ce53de3bb758,38,56),(0xa1a559d875b0554bfc63,40,40),(0x136c30d0b7fcad1240b75,40,43),(0xfc79c1490815e701529e5,40,44),(0xc6f0bc581355fb5b434b3,40,50),(0x49908829ae259bebbeaec4,40,56),(0xee9451a408fa2df458f4,41,52),(0xbbada2e9d58a5a9920cbb,41,54),(0x3b8ce79e9ccfa05e89904,42,49),(0x703fd16f41fee7fd9801,43,43),(0x2e457ae39d6c57082ca534,43,45),(0x250046f3837c6214dca44e,43,46),(0x5d2eca26c000c6adebb8e,43,51),(0x15ed11a62deaa76e024ec1,43,52),(0x2043c62d045cb61fe6e7c6,43,53),(0x1d727894a24c318605a1525,44,46),(0x836dd7c1a0e3a2406c4a93,44,53),(0x25962baae3c7505be90b77a,44,55),(0xe6f28c3e8090cdc50cd237,45,49),(0xb8814a7045574d34db1eb1,45,51),(0x1a080f26f642e4bd2ad086,46,54),(0x5a37cd6d5117634df6235a,49,52),(0xe9622827e72817423204b,54,55)]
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
theorem conclusion : AffineWireTree.Solves t67 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N67

namespace W113Vega13.C08.N69
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t69.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x7d2ff74f6f9d84f01a06a,0x1010010000112,[.raw 2 0x1df7fd7 19 0x12c0205390a3705350a34061c02180211140f]⟩,⟨2,0xb7c030372d3179ccf98484,0x1010020000111,[.raw 2 0x1dfffd5 15 0x12c020f390535021c061802110a0b]⟩,⟨2,0x3501444628bc5948a6a7a6,0x110101000112,[.raw 2 0x35ddfd7 8 0x130020138020304]⟩,⟨2,0x18c6566f71d543cc7c1dc4,0x100101010021,[.raw 2 0x37dddfd 10 0x1370201310209020306]⟩,⟨2,0xf5973abc0785caecea38a,0x101101010021,[.raw 2 0x375ddfd 10 0x1370209040131020304]⟩,⟨2,0x1ced700d812aef3100336e,0x101101211001,[.raw 2 0x375dd7d 19 0x5390a3705350a34061c02180211140f013102]⟩,⟨2,0x54bc29951d5ac0fe88426,0x111021000011,[.raw 2 0x357dff5 29 0x1390209041e370f3423332331012b28240c20021e1c180e1702115a17]⟩,⟨2,0x9f6d3e415d2c5d1b23c38,0x100101011021,[.raw 2 0x37ddd7d 10 0x1370203040131020904]⟩,⟨2,0xe0109fe1499260e3c22d3c,0x110021000011,[.raw 2 0x35fdff5 26 0x13902012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x1d6d713bdff816f817cfa4,0x110021001011,[.raw 2 0x35fdf75 32 0x13902030419383231192f322e022b012a01260a1d0a1b0a1932181411019619]⟩,⟨2,0xbefd62097df539b06ebd8,0x1001020111001,[.raw 2 0x1f7f57d 10 0x138020304012e020604]⟩,⟨2,0x944ffe580bf984a33f436,0x101121011001,[.raw 2 0x375dd7d 31 0x69390f3705360a3505331e32012b081d2c180a12061114093c03411b013102]⟩,⟨2,0x83088ba5bb9cba980dfd3c,0x1001010101102,[.raw 2 0x1f7775f 21 0x134021e371931052c0128082102200c1d0a033711]⟩,⟨2,0xcbd94d8c47450f920a7f0,0x110120000110,[.raw 2 0x35dffd7 10 0x12e0201380206020306]⟩,⟨2,0x2cca2d47cd99c3a56f3920,0x1010010200110,[.raw 2 0x1df7fd7 19 0x1310205390a3705350a34061c02180211140f]⟩,⟨2,0x14d1469e629f5d7e60e98a,0x1010010100120,[.raw 2 0x1df77df 10 0x1310201370209020306]⟩,⟨2,0x6142ac1eabd83f07dc90e,0x1010010101120,[.raw 2 0x1df775f 10 0x1310203040137020904]⟩,⟨2,0x2b49a032b5108c874eab8,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x111717931d3632e9ffeb2c,0x100101021011,[.raw 2 0x37ddf75 15 0x1370203041931012b012632091909]⟩,⟨2,0x2eda00f3b85916d3bae534,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t69.length) := [(0x49e971a8f3e19a4ca37a14,3,27),(0x478b3376ac6af30cad918c,3,38),(0x2ae71d7591c0019398a4be,3,43),(0x32b024cf558cf802a1166c,6,27),(0x33281d4ad80522e5ca50fa,6,42),(0x21d4dbd25573178535aad4,13,55),(0x42c338ea116361da38b9c,14,17),(0xfaa3487b327205f6af8a4,14,25),(0x197ede5cd6156464b0692c,17,17),(0x2040dedc9305cf6b25cf20,17,18),(0x2bb72de4b3dc017dafba50,17,19),(0x2f8d145ef83c84e4daeb2,17,42),(0x73d95c7b752a762779c0e,17,55),(0xdc48725ea7fd73d33c414,18,18),(0x103ad527a25580b0895d8,18,25),(0x160b9d5d8be440bdadf69f4,18,55),(0xc9feb2cee92453d53dbbc6,19,51),(0x35d298e778ec2d3829ceb4,19,57),(0x1d23221ef4e949d5dbfea60,20,24),(0x1c5d4007b408215ace1fdc,20,29),(0x1c2882aabc9641ea6e562c,20,39),(0x1287385d5367438130b3e,20,43),(0x1eb08fb2190611bf0877b6,20,46),(0x134747142289f48b6b553a,20,50),(0xdcbfb6b0c83836b19166c,21,29),(0xba9d374f03532a9970a140,21,53),(0x3b63dd7046f55ad96db7e88,22,35),(0x1ead18b3371d90fbc82c6,22,52),(0xb21d392dbd9c332baa7604,22,57),(0x131acd226fe35a64704340,23,29),(0x91cbf70163127c67fc99c8,24,32),(0x2ae6630da8dac4491b51ee,24,43),(0xedf0313238a9636d8e23d6,24,44),(0x644b4b0f67d6e845fe6502,24,47),(0x197b29b188e8a1f2414fe0,25,25),(0x3ce270141dde0b30d4ff64,25,35),(0x94efc105e26cc387222e6,25,43),(0x18c139feb8f8f5379bde80,26,35),(0x8cc19a88d92a4285b85cee,26,49),(0x12897ad1c5518a814b0e0aa,26,51),(0x5befda62a3f91b477f05c0,27,29),(0x1d37775a3172b8fbaaeb04,27,44),(0x19323c1d27eb5bf0434de30,27,49),(0x8acd01458b3c52c8d0cba,28,57),(0x51016faf3c1714b8741788,29,29),(0x45ecfc3288925f8eca0f34,29,31),(0xeccad8c3f91618d6f9170,29,38),(0x28c5ab605189a2259c141c,29,39),(0xcae8620bf4ac654d28e9a,29,41),(0x14aa8418b70fcf8ee847ea,29,43),(0x92096ae7a2e750544aa610,30,51),(0xc777bb3489dae6e8d8d02,31,44),(0x413d26f0e710f77c6594b8,31,51),(0x3a6a2ac30df62021b775a0,32,32),(0x148201b83680d7b3ed214,32,43),(0x1fdb811e2f790eef050d48,32,46),(0xc484f024771972732a1c76,33,51),(0x35e757caa8d1a982ed8f6,33,55),(0x1ed41717d3fa4f4144e1b1c,33,57),(0x12db151d0b78f98db60e60,35,38),(0xc11db4619720618d930d0,38,39),(0x7261d928d0de3f6eca5e,38,43),(0x1cab83aff108ae804ae47a,38,57),(0x706f7441268bf68dbde2,40,43),(0x2a291f65b3bb4cc25c4567,40,52),(0xc6dc953971c970ffe3bca,40,53),(0x159d66ee79ba429614fddd,40,57),(0x1add86a65f5dc5a54f0d01,41,57),(0x74289146ed359ca5e0a36,43,47),(0x6cb78c2860ad423a4679a,43,53),(0xbaa4a64081d2ddaee24f8d,44,55),(0xcbde7256931b9fb72244b6,51,55)]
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
theorem conclusion : AffineWireTree.Solves t69 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N69

namespace W113Vega13.C08.N70
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t70.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x726b4354be1527cfd8,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020139020604]⟩,⟨2,0x65841b79a70f03e6d6,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x749942af5945d765c4,0x110101001112,[.raw 2 0x35ddf57 8 0x130020304013802]⟩,⟨2,0x5714c805604ab4a26a,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13802012e0206020306]⟩,⟨2,0x266a33da4433a0b21e,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13902012d020604]⟩,⟨2,0x30d241958677830018,0x1010010000121,[.raw 2 0x1df7fdd 6 0x12c02013502]⟩,⟨2,0xb998a936107cf7f1c,0x1001021110001,[.raw 2 0x1f7d5fd 10 0x138020604012e020304]⟩,⟨2,0x7a7b3ca71d61cc5102,0x1010010101120,[.raw 2 0x1df775f 10 0x1310203040137020904]⟩,⟨2,0x9157aa9dc9a74d10a,0x110120001110,[.raw 2 0x35dff57 10 0x12e0203040138020604]⟩,⟨2,0x154b11ffe6a6a6ea10,0x1011010101120,[.raw 2 0x1d7775f 10 0x1310209020306013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t70.length) := [(0x1ad7c2f5045b2ad9704,3,29),(0x103931b90532e68eb0,3,32),(0x8084fff8844c3c6382,3,38),(0x8a342e686e8c06376da,3,39),(0x674aaf2bde176aaa68,3,40),(0xf67448fc4061bfad3ba,3,44),(0x1c27d123368535c1ed4,3,45),(0x14badda3741af693d34,3,46),(0x303b50a5b72cfe7943e,3,50),(0x39f4e6079737178c972,3,51),(0x14ed8102eab32543870,6,20),(0x10645bc0e029aa945e4,6,37),(0x31b3c5d9380c8c56ae0,6,46),(0x7b31a53c892689065a,6,53),(0x3ec2cb6b2114ae62540,9,29),(0x245fc5fa9b15ed33a8,9,32),(0x1cccef4647c37f79cf8,9,51),(0xf2233d0c14c20127f6,9,54),(0x429dbb57059faeec4f0,9,57),(0x4ed2298e92dd70d624,17,17),(0x78fa2cee97ad634f4c,17,29),(0xd56efd3e4c00ec550,17,53),(0xbe272ce44b1e81d250,17,55),(0x9b142cae1b5a7127b2,20,46),(0x4140f2ab20e0af3e50,20,54),(0x12913fc98f200d85070,22,35),(0x3bba596a6c02041e60,24,32),(0xbe7ee28a2b87b80684,24,57),(0x338fe4e4a03f85b4e,25,40),(0x122930c0c34e99d6c4,29,35),(0x10b3ec88dc97e88e1c,29,38),(0x1427cbbda3ff8d2c6a,29,43),(0x1724b6db451b4e1ce04,29,45),(0x4a534b4de749e359b0,29,50),(0x2bcc9f00c66f7e27a0,29,52),(0x195321402646c0fb4,29,53),(0x641abd6188dc003f9a,29,54),(0x122e34592a8a7f2f178,29,55),(0xb6ab11650f606963fe,30,50),(0x2a202ec4269d57e94,32,32),(0xb67bf10dfde8b00da2,32,39),(0xad712ab90f2db91c4,32,57),(0x5aee91af27d7d9680e8,35,35),(0xbd768a6798121bdc,35,40),(0x9d6c9b6420f1044a36,35,44),(0x15dba35e135433dabaa,35,47),(0x1329d24df5f1af44f90,35,49),(0xdf312ea219a237d6e,35,50),(0xc6863a8355f1a3166de,35,51),(0x62ef6c54f45729b7e3e,35,57),(0x3ec9e54a14f0d50aa1,37,54),(0x354916c38ec1c313da,38,49),(0x1ddf3b0d465d6cf5,38,54),(0x3fa61f8a8763e2d,40,43),(0x765a5072bd50be90,40,44),(0x4216c4f55b4d5f800,40,52),(0x50d595e431b3624fa,40,54),(0x67210104da2fa576b,42,55),(0x321004eae6d72bfe,43,43),(0xc0573ac09b6f29428,43,56),(0x11050439e20d9392221,44,45),(0x33ce799c082da9ca453,44,46),(0xae597de143fa4e1fd3,44,51),(0x39dfa511658abfa0085,45,49),(0x4249d56a141d5e74c5b,46,49),(0x36bcd03b9074c17502e,46,50),(0x1eca183bb15e8013a61,46,57),(0x13efc0e0bc0e52f59f8,48,55),(0x9b67452685ce1ec202,49,52),(0x2dfbb2b57619278ec04,49,53),(0x46a2b793aef09830fa9,49,54),(0x109a1a0302c01f1c96d,49,55),(0x51e624c003287f9467,50,50),(0x43a39b5e1a0d89fdc73,50,51),(0xdf889f5490b6d489d,50,55),(0x15b1f9af69b92e0acaf,51,51),(0x242b24be2948493d6f7,51,52),(0x84124d6733975f65c91,51,55),(0x710f06e8f19f7be7bae,51,57),(0x8922e7fc8d6f6a68a9,53,57),(0x1350a5550a73dd7f29c,54,54),(0x8bd9cd36dd94cf8191,54,56)]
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
theorem conclusion : AffineWireTree.Solves t70 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N70

namespace W113Vega13.C08.N73
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t73.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x83d2d,0x1010010000211,[.raw 2 0x1df7ff5 10 0x12c0201370135013406]⟩,⟨2,53629,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,0x47feb,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,0x1b3ab,0x110101010012,[.raw 2 0x35dddf7 25 0x19638019631062b012902ac240a21781d3c1202c511013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t73.length) := [(14896,0,0),(30009,0,1),(30786,0,2),(28496,0,3),(29698,0,4),(30731,0,5),(29935,0,6),(29105,0,7),(30653,0,8),(28802,0,9),(30031,0,10),(29256,0,11),(29864,0,12),(14989,1,1),(29778,1,2),(29997,1,3),(30405,1,4),(29749,1,5),(30714,1,6),(30121,1,7),(29728,1,8),(30423,1,9),(29748,1,10),(30283,1,11),(29902,1,12),(14860,2,2),(30132,2,3),(30613,2,4),(29427,2,5),(29541,2,6),(29854,2,7),(29688,2,8),(29918,2,9),(29647,2,10),(30148,2,11),(30113,2,12),(15284,3,3),(29351,3,4),(30591,3,5),(31701,3,6),(30684,3,7),(30017,3,8),(30948,3,9),(30489,3,10),(30168,3,11),(29335,3,12),(0xeff31,3,23),(0x1c6fa,3,31),(15060,3,40),(0x736a2,3,45),(0x6852b5,3,46),(0x94cbb9,3,52),(0x19b5fa,3,54),(14850,4,4),(30159,4,5),(29961,4,6),(29581,4,7),(30164,4,8),(29564,4,9),(29950,4,10),(29661,4,11),(29836,4,12),(14893,5,5),(29009,5,6),(30249,5,7),(29745,5,8),(29923,5,9),(30238,5,10),(29816,5,11),(29844,5,12),(14849,6,6),(30951,6,7),(29019,6,8),(31231,6,9),(29969,6,10),(30566,6,11),(29728,6,12),(15331,7,7),(29843,7,8),(30817,7,9),(30348,7,10),(30166,7,11),(29547,7,12),(14997,8,8),(29657,8,9),(29804,8,10),(29992,8,11),(30548,8,12),(15643,9,9),(30149,9,10),(30520,9,11),(29672,9,12),(0x1e09e,9,24),(0x4e7e0,9,47),(15181,10,10),(29762,10,11),(29557,10,12),(15244,11,11),(30421,11,12),(15578,12,12),(76929,13,56),(4261,15,25),(0x70315,15,56),(24551,16,25),(50508,17,24),(2678,20,23),(61828,20,24),(0x3a9a3,20,25),(15725,20,40),(22093,20,43),(0x90555,20,46),(78189,20,52),(0x2c447,20,55),(0x97406,20,56),(18223,21,29),(0x28650,22,29),(25090,23,44),(95633,24,24),(57570,24,25),(45503,24,46),(80000,24,47),(0x215df,24,53),(0x9ec99,24,54),(0x5c8a9,24,55),(0x2700c,24,56),(0x1abc7,25,26),(13733,25,27),(1998,25,29),(47545,25,31),(81718,25,39),(2094,25,41),(15513,25,43),(0x5a7fa,25,44),(0x39876,25,51),(0x2a709,27,29),(0x3ec4b,29,30),(0x472ac,29,39),(25828,29,43),(0x295cb,29,45),(0x7a04e,29,52),(0x7addd,29,53),(0xb0eda,29,54),(23781,36,43),(0x83025,36,56),(15847,38,53),(14924,38,56),(39228,39,40),(0x5a15b,39,49),(0xc636b,39,56),(3310,40,43),(39988,40,44),(23642,40,48),(11471,40,52),(99204,43,44),(11367,43,49),(43801,43,51),(75989,43,56),(0xcab42,44,44),(0x27d828,44,46),(0x62ae9,44,52),(0x869ae,44,56),(0x11f7e8,46,49),(0x152961,48,49),(0x175640,48,51),(0x45935c,49,52),(0x242df1,49,53),(0x11aaaa,49,54),(0xf0211,49,56),(0x1560ad,51,52),(0x26e50e,51,53),(0x11d23a,53,55),(0x4b039,55,56),(0xf45df,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1433,![13,-15,-12,11,4,21,-2,10,-7,-6,25,-27,-40]),(552,![28,10,-12,29,11,-29,-40,8,-20,6,-6,6,2]),(93145,![4,-1,-1,2,-4,0,2,-1,1,0,1,0,2]),(30991,![1,-2,4,-3,-1,-4,0,3,-1,2,2,-2,0]),(1432,![30,-19,-1,-35,9,8,-33,-26,18,-40,-4,-14,18])]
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
theorem conclusion : AffineWireTree.Solves t73 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N73

namespace W113Vega13.C08.N75
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t75.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x43a26,0x1010010000211,[.raw 2 0x1df7ff5 10 0x12c0201370135013406]⟩,⟨2,56004,0x1010010000112,[.raw 2 0x1df7fd7 30 0x12c0241393c364b350a343c32032b0220021e041c041b32192012019b19]⟩,⟨2,93520,0x101101211001,[.raw 2 0x375dd7d 30 0x41393c364b350a343c32032b0220021e041c041b32192012019b19013102]⟩,⟨2,0x1e58b,0x110101021100,[.raw 2 0x35ddf5f 21 0x1370203040539053805330a22021d021a06190f0f]⟩,⟨2,0x1f837,0x1001010101102,[.raw 2 0x1f7775f 33 0x1340201af331930062b0128058a2402ac230a210a2001c81d141901fa06048d17]⟩,⟨2,86418,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x36723,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,10638,0x1001100110002,[.raw 2 0x1f5f5ff 10 0x13802012d0206020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t75.length) := [(12457,0,0),(24920,0,1),(25533,0,2),(24971,0,3),(25771,0,4),(25008,0,5),(25063,0,6),(24590,0,7),(24598,0,8),(25769,0,9),(25533,0,10),(24464,0,11),(23431,0,12),(12528,1,1),(24595,1,2),(25006,1,3),(24723,1,4),(24838,1,5),(24937,1,6),(25036,1,7),(25184,1,8),(24693,1,9),(24607,1,10),(25434,1,11),(25665,1,12),(0x151643,1,51),(54596,1,57),(11977,2,2),(24982,2,3),(23429,2,4),(25287,2,5),(24984,2,6),(25419,2,7),(25906,2,8),(23803,2,9),(24579,2,10),(25229,2,11),(26730,2,12),(12469,3,3),(24937,3,4),(24995,3,5),(24951,3,6),(24974,3,7),(24951,3,8),(24925,3,9),(24943,3,10),(24931,3,11),(24996,3,12),(0x238d0,3,15),(0x2b87db,3,25),(0xaa466,3,26),(0x7be5b,3,30),(0x21948d,3,35),(0x1cdba,3,39),(0x1ccb2,3,40),(12185,3,43),(0x2be0c4,3,45),(0x185f19,3,51),(12400,4,4),(24457,4,5),(25037,4,6),(24521,4,7),(25806,4,8),(24762,4,9),(24397,4,10),(26126,4,11),(25728,4,12),(12694,5,5),(24955,5,6),(25233,5,7),(24984,5,8),(24813,5,9),(25335,5,10),(24307,5,11),(24879,5,12),(12466,6,6),(24969,6,7),(24950,6,8),(0x3262a,6,9),(24928,6,10),(24916,6,11),(24968,6,12),(7602,6,14),(0x64be7,6,22),(0xab044,6,29),(46732,6,38),(0x4a76d,6,39),(0xfe721,6,45),(0x11369f,6,46),(0x14910c,6,49),(0x16c4b5,6,51),(0x19f3d2,6,55),(0x8e4ac2,6,57),(12694,7,7),(24839,7,8),(24565,7,9),(24984,7,10),(24678,7,11),(25416,7,12),(12112,8,8),(25660,8,9),(25411,8,10),(24368,8,11),(23697,8,12),(12579,9,9),(24917,9,10),(25390,9,11),(25068,9,12),(0x6daa9b,9,49),(0xb454b,9,57),(12676,10,10),(24473,10,11),(24864,10,12),(12850,11,11),(24750,11,12),(12393,12,12),(0x9e2ca,12,53),(0x26f63,17,57),(55367,18,29),(24390,20,24),(6133,20,43),(0x667fd,20,53),(0x190603,20,57),(0x2092f,23,29),(0x1ca52,24,25),(0xaa80a,24,51),(27003,24,53),(637,24,54),(0x4f436,25,25),(0x7c911,25,29),(39095,25,31),(0x2aeee,25,36),(0x3f839,25,39),(2560,25,43),(0xba65d,25,44),(0x167b6b,25,47),(0x5aafd,25,48),(0x20c91,25,56),(74185,29,29),(21213,29,43),(0x262de,29,47),(0xb57b3,29,48),(0x3a286,29,50),(0x86b19,29,57),(0xe13cc,35,44),(0x9c9b2,36,36),(0x165ecb,36,56),(21187,38,53),(0x91cf3,39,49),(0x4997e,39,55),(11745,43,44),(53879,43,49),(66953,43,51),(0x3433a,43,57),(0xecfc5,44,44),(0x93afa,44,54),(0xddf9a,44,57),(0x799a4,45,49),(0xa948c,46,49),(0x2d6b74,48,51),(0xa4cd8,48,56),(0xe40bb,49,53),(0x542c5,49,55),(0x19ca3,49,57),(0x3a959,50,57),(0xb575a,51,52),(0x72eb1,51,53),(0xca5d4,53,55),(0x1e986,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(734,![25,-12,-40,0,-30,1,0,0,30,-19,-9,15,34]),(773,![29,-20,-6,0,-19,23,0,-4,16,10,33,-40,-35]),(0x1ed62,![2,0,-4,0,3,-2,0,-3,1,4,0,3,-3]),(538,![17,0,-38,0,33,-23,0,-34,12,40,-2,33,-31])]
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
theorem conclusion : AffineWireTree.Solves t75 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N75

namespace W113Vega13.C08.N76
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t76.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x47af3,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x5ddb9,0x1010010000211,[.raw 2 0x1df7ff5 10 0x12c0201370135013406]⟩,⟨2,0x1d605,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,81053,0x110101021100,[.raw 2 0x35ddf5f 35 0x1370203044b383235643401af334b2e062b012801fa22321d01961914181414039019]⟩,⟨2,25293,0x1001010210011,[.raw 2 0x1f77df5 35 0x4b383235643401af334b2e062b012801fa22321d019619141814140390190136020604]⟩,⟨2,39665,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013602]⟩,⟨2,16987,0x1001201111001,[.raw 2 0x1f7d57d 8 0x12f020304012e02]⟩,⟨2,38617,0x110101010012,[.raw 2 0x35dddf7 35 0x193901af331930062b012804d82401fa2314200a1f01be1d141901c80603f419013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t76.length) := [(1098,0,0),(6122,0,1),(6639,0,2),(4535,0,3),(6353,0,4),(4933,0,5),(4427,0,6),(3555,0,7),(4455,0,8),(5746,0,9),(3934,0,10),(7453,0,11),(5299,0,12),(1846,1,1),(4213,1,2),(5071,1,3),(4753,1,4),(5625,1,5),(5439,1,6),(5138,1,7),(6503,1,8),(4786,1,9),(5411,1,10),(3886,1,11),(5434,1,12),(2021,2,2),(5245,2,3),(4402,2,4),(5963,2,5),(5773,2,6),(5500,2,7),(5200,2,8),(4457,2,9),(5854,2,10),(3846,2,11),(4788,2,12),(0x1e3405,3,3),(5075,3,4),(5375,3,5),(5229,3,6),(4874,3,7),(5008,3,8),(5438,3,9),(4929,3,10),(5425,3,11),(5188,3,12),(11667,3,24),(0x11bee9,3,25),(64231,3,38),(0x1a55c7,3,39),(0x2f0db,3,40),(0xe73d4,3,44),(0xcadf5,3,45),(0x7835f5,3,46),(0x1ae32b,3,51),(0x314d78,3,52),(2443,4,4),(4380,4,5),(4816,4,6),(5398,4,7),(6232,4,8),(4697,4,9),(4831,4,10),(4398,4,11),(5870,4,12),(1755,5,5),(4721,5,6),(6441,5,7),(5291,5,8),(6320,5,9),(5406,5,10),(5170,5,11),(5081,5,12),(2307,6,6),(5427,6,7),(4302,6,8),(0x17ac67,6,9),(5277,6,10),(5882,6,11),(4717,6,12),(0x5d494,6,24),(0x35500,6,25),(0x64335,6,29),(0x9318a,6,39),(0x5ba40,6,46),(0x414f6,6,53),(1986,7,7),(3744,7,8),(5827,7,9),(5009,7,10),(6326,7,11),(4640,7,12),(1839,8,8),(4288,8,9),(3923,8,10),(6358,8,11),(5644,8,12),(2010,9,9),(6478,9,10),(4109,9,11),(3477,9,12),(0x280aeb,9,46),(13141,9,55),(2589,10,10),(6124,10,11),(4647,10,12),(1369,11,11),(4794,11,12),(2666,12,12),(15394,18,29),(11535,20,25),(0x274d3,20,35),(3042,20,40),(8310,20,43),(0x52f61,20,45),(59816,20,46),(0x625fe,20,53),(18655,20,55),(71479,23,29),(7007,23,49),(7406,24,25),(0x5aa9f,24,51),(0x628b8,25,29),(0x547c3,25,36),(0x27496,25,39),(0xcd599,25,44),(0x4c0ec,25,48),(19121,25,55),(0x41e25,25,57),(0x1b034,27,29),(0x3254c,29,31),(35471,29,43),(0x3fd27,29,47),(0x88b8d,29,50),(0x37331,29,52),(0x7c994,29,53),(0xdf789,29,54),(0x36930,31,49),(96564,36,57),(8374,38,39),(20626,39,40),(0x3866e,39,51),(23694,40,44),(56935,40,57),(19233,43,49),(70353,43,51),(0x15c1f2,44,45),(0x12b78a,44,46),(0x1bd48,44,54),(0x29dfaa,46,49),(0x1a0f40,46,55),(0x1de8de,48,51),(0xab1b5,49,50),(0x1bf546,49,52),(0x140f5e,49,53),(0x1a5691,50,51),(0xe79ff,51,53),(0x192812,51,57),(0x19c20,53,55),(0xd2c7c,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(227,![23,9,-13,-4,-27,-6,-10,-19,30,-15,-27,17,40]),(116,![34,-32,-27,4,-18,17,25,17,28,-18,25,-40,-9]),(373,![40,24,-2,20,-2,-30,-38,18,-24,-12,14,-11,-7]),(1472,![40,-8,-25,0,-18,1,-28,-3,23,-10,-11,-5,13]),(85276,![2,1,0,0,0,1,0,-2,-4,-4,1,1,0]),(596,![6,-40,12,2,-12,19,14,-20,16,-2,30,-15,-19]),(428,![16,18,11,9,-10,-29,11,40,9,-30,21,-23,-23]),(29,![28,13,-16,-3,17,-17,-29,-22,15,-35,-33,-2,40]),(1191,![36,-24,-12,3,-1,-3,3,19,13,-3,15,-40,-8]),(983,![40,3,-18,0,-12,-18,-8,1,7,-8,-15,-10,34]),(531,![33,-15,17,0,-20,-8,4,18,-8,-12,40,-27,-31]),(127,![13,7,-19,0,16,30,9,-21,-27,-40,-3,-2,-8])]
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
theorem conclusion : AffineWireTree.Solves t76 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N76

namespace W113Vega13.C08.N78
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t78.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x25b6b,0x111021000011,[.raw 2 0x357dff5 27 0x138020f3423330531012b64240c20021e0c191c18021702115a17]⟩,⟨2,77860,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,74377,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,6611,0x1000120111100,[.raw 2 0x1fdf55f 27 0xf3423330531012b64240c20021e0c191c18021702115a17013802]⟩,⟨2,0x36541,0x110101000112,[.raw 2 0x35ddfd7 11 0x130021937012b01261907]⟩,⟨2,0x34622,0x1010010000121,[.raw 2 0x1df7fdd 6 0x12c02013502]⟩,⟨2,64915,0x110120000110,[.raw 2 0x35dffd7 13 0x12e021937012b012632061909]⟩,⟨2,63748,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013602]⟩,⟨2,20617,0x110100201100,[.raw 2 0x35dff5f 23 0x1360201290521051e0a1a2019051705150511050d6913]⟩,⟨2,98077,0x1001010101102,[.raw 2 0x1f7775f 33 0x13402193701af333230062b012804a62401c8231e2001b41d1e1901c80603db17]⟩,⟨2,2229,0x110100210100,[.raw 2 0x35dfddf 30 0x1fa3619350196317d2e0c2b012a0626321d281932110293150137020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t78.length) := [(3396,0,0),(6506,0,1),(5951,0,2),(6700,0,3),(6503,0,4),(7006,0,5),(7231,0,6),(7421,0,7),(5785,0,8),(7270,0,9),(5710,0,10),(5849,0,11),(7672,0,12),(3426,1,1),(6559,1,2),(6668,1,3),(6523,1,4),(6334,1,5),(6587,1,6),(6943,1,7),(6279,1,8),(6902,1,9),(6108,1,10),(6207,1,11),(7012,1,12),(0x1a0884,1,51),(3662,2,2),(6567,2,3),(6494,2,4),(6062,2,5),(6034,2,6),(6027,2,7),(7213,2,8),(6271,2,9),(7173,2,10),(7091,2,11),(5649,2,12),(0x150350,2,51),(0x31dfaf,3,3),(6720,3,4),(6281,3,5),(6282,3,6),(6583,3,7),(6443,3,8),(6426,3,9),(6425,3,10),(6481,3,11),(6663,3,12),(0x17c6ad,3,32),(74493,3,40),(0x3977dd,3,56),(3504,4,4),(6065,4,5),(6225,4,6),(6848,4,7),(6378,4,8),(6647,4,9),(6301,4,10),(6470,4,11),(7089,4,12),(3837,5,5),(7450,5,6),(6621,5,7),(6230,5,8),(6806,5,9),(6262,5,10),(6122,5,11),(6415,5,12),(3725,6,6),(6958,6,7),(5848,6,8),(7114,6,9),(5804,6,10),(5728,6,11),(6790,6,12),(0x5d545,6,17),(40414,6,24),(0x131609,6,25),(0x252e6d,6,29),(0x20e7c,6,32),(0x1f8b7a,6,35),(21108,6,38),(3404,6,41),(80702,6,42),(0x276211,6,46),(0x5ab757,6,49),(0x2c2ee,6,53),(0x1785b5,6,54),(3744,7,7),(5421,7,8),(7327,7,9),(5225,7,10),(5365,7,11),(7664,7,12),(3867,8,8),(5615,8,9),(7869,8,10),(7700,8,11),(5168,8,12),(3743,9,9),(5386,9,10),(5431,9,11),(7122,9,12),(0x1e78f8,9,36),(0x119fa0,9,51),(0x27ae40,9,53),(4060,10,10),(7929,10,11),(5098,10,12),(3891,11,11),(5324,11,12),(4124,12,12),(0x456a1,14,29),(64237,14,54),(94751,17,29),(0x3dec6,17,46),(0x28098,17,49),(52821,17,51),(0x512fc,17,53),(0x7e378,17,54),(0x3772a,20,46),(0xb7521,24,49),(0xd313a,25,29),(0x4f5df,25,49),(0x5dd3f,25,51),(0x4ef92,25,54),(22027,25,55),(0x7b04b,29,36),(0x39fdf,29,37),(40010,29,43),(44831,29,44),(8995,29,45),(0xb601d,29,46),(0x14b3cb,29,54),(55311,32,55),(12507,35,40),(0x10826e,35,49),(0x15b0df,35,51),(0x216bb3,35,55),(804,38,43),(21650,38,44),(22486,38,54),(23676,40,55),(0x18c70,43,49),(34637,43,54),(12546,43,55),(3792,43,56),(0xc8267,44,46),(0x5a493,44,51),(0x1600d2,44,53),(0x4662c,44,56),(96312,45,51),(0x1a8963,46,49),(0x7074f,46,50),(0x1b4f82,46,54),(0x435a8,47,54),(0x2ccd4,47,56),(0x19081f,48,51),(81495,49,49),(0x7626d,49,51),(0x158fa7,49,52),(0x1617cf,49,54),(0x92b6d,49,55),(0x47892,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(48447,![0,1,2,-2,-3,0,0,-3,0,1,-4,4,3]),(66698,![2,-1,-4,0,0,1,0,-1,0,-4,1,2,3]),(136,![18,-14,-40,2,3,11,-3,-9,-4,-39,13,15,27]),(0x1e1c3,![2,-1,0,-1,-2,-2,0,1,4,0,0,-2,1]),(1160,![2,-12,-7,-9,-22,40,31,-6,2,7,4,-3,-19]),(2407,![26,10,-20,1,6,9,19,31,-36,26,-40,-36,37])]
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
theorem conclusion : AffineWireTree.Solves t78 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N78

namespace W113Vega13.C08.N79
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t79.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1b275080990f80d576,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13802012d0209020606]⟩,⟨2,0x31b967e8f8e4d4fa34,0x110010000211,[.raw 2 0x35f7ff5 10 0x12d0201380209020606]⟩,⟨2,0x67b6463ce0990afc0,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x8eafeae0850b877a,0x1000101111200,[.raw 2 0x1fdd57f 10 0x138020604012d020904]⟩,⟨2,0x18e82d62946bb7c63c,0x110101000112,[.raw 2 0x35ddfd7 11 0x130021937012b01261907]⟩,⟨2,0x14a5da5ca05a6b8778,0x110100201100,[.raw 2 0x35dff5f 23 0x1360201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x43f471b7473c9d6d0,0x110101201100,[.raw 2 0x35ddf5f 34 0x13602060432370f3319310a2e0f2d022b6422101d041a24191a180a130e0d01af1b]⟩,⟨2,0x18c4ff20792997c330,0x1010010000121,[.raw 2 0x1df7fdd 6 0x12c02013502]⟩,⟨2,0x14cbf4be6d2b898488,0x1001010210011,[.raw 2 0x1f77df5 34 0x32370f3319310a2e0f2d022b6422101d041a24191a180a130e0d01af1b0136020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t79.length) := [(0x125314e802649c3d30,3,20),(0x199cd9c4a63d8646a0,3,40),(0x5a58a453865f64c4,3,43),(0x2c1cf45126d1d20df8,6,13),(0xc84b2ad3736f9adb94,6,27),(0x4b0f919821f25781ac,6,30),(0x184aeaaddb1eeb49be,6,38),(0x715436350d8d8f09e,6,40),(0x53d55306d8fad6c5a,6,41),(0xb83eb787ad9dff9e6,6,43),(0x12e67e79f360216128,13,29),(0x3264a2d5b70830d0d0,13,55),(0x4a051babdaee0fd644,14,51),(0x4a7164cb86fb1e3bd8,14,54),(0x9334173f63c4395bfc,14,55),(0x3c65667657a65b34,15,29),(0x6c30c748f728d2560,16,29),(0xf243512b571feef60,17,17),(0x2d8668e7e7b462b910,17,29),(0x222092f5b91ed24784,17,49),(0x30ce8b29172b446c9a,17,51),(0xc07d7735232882430,18,29),(0x18e0c83363a3cb7b44,18,54),(0xf4720db9e00b9eb20,20,24),(0x1d6af5352dd9e1a60,20,38),(0x8706854762ed29504,20,53),(0x2802060e0930b45362,22,51),(0xbc8a9a821ac9d400,24,24),(0x5d742b66ef9259f2dc,25,44),(0x7f7d375cebd2d7218,25,55),(0x260260e15ee33d5594,26,29),(0x7bcab97ecee55c204,27,29),(0xf21b201376e915314,27,49),(0xa166f92e8c4e9943e,27,54),(0x2d7c581fe128082e50,28,29),(0x1e3dea8799281f94ee,28,54),(0xf16923c00a5992d40,28,55),(0xb8bea8ec62877052c,29,30),(0x136cdcb25a0486f4a0,29,31),(0x53b859d2a6aaf92e,29,40),(0x8af6aaafe209a5798c,29,45),(0x6eca3c374ded9a780,29,53),(0xc02112bfe9a5689f0,30,44),(0x846543673671bf2354,30,55),(0x8d5395ab6000bb148,31,49),(0x38a6b0ec41cd4307d4,33,51),(0x11e24ac4fad363b273e,35,51),(0x22c60e9ee6e5f41d54,35,55),(0x154641236dfb39a8554,35,56),(0x34819964b1ee05c86,38,39),(0x2eeb6496f7831515c,38,49),(0x7ac61560711b363f9,38,54),(0x344f6656cf2aca510,38,56),(0x6506931aeef57c162e,39,39),(0x7c01f4d3e669096a,40,43),(0x2ce29d1a2db0bb92c,40,44),(0x54007e6fc500400cc,40,54),(0x1c51a265af70e0787,42,54),(0xbedcb90c6a3901ca6,43,44),(0x1869d0e1028560942,43,49),(0x23112ce72756a375d,43,51),(0x527981eddda46fec8,43,54),(0x10419ae402c78863c4,43,55),(0x7819577dc2fc9f306,43,56),(0x13dd3adc572f9c5d25c,44,46),(0x7675c455811453c46,44,53),(0x1098339139e51ea30cf,45,54),(0x52550802fcbc4cdc48,45,55),(0x5f2a9544706f7cb22e,45,56),(0x55eaf523eddae122c,46,47),(0x4520c4fe8a1e3bc00a,46,48),(0xc3a8decfdcfdf56e46,46,50),(0x5f1f9a392db0caa9ec,46,56),(0x1f914f409dae87e312,48,51),(0x4d91c85e278d9d7500,49,50),(0x51d70e510eaa940aac,49,53),(0x6518739a20a7b0b041,50,51),(0x221576555522d69bf4,50,53),(0x107dfffb2d1466eb727,51,56),(0x16494e38b08d85f4f2,53,55),(0x12a6ffb82f4ecdbf466,53,56),(0x4ec36bc6b75141c2e,54,54),(0xc52152b0bb27e42650,55,55)]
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
theorem conclusion : AffineWireTree.Solves t79 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N79

namespace W113Vega13.C08.N84
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t84.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x29f0b34374a06121e260,0x111001020011,[.raw 2 0x357dff5 33 0x136027d377d356431192c092b042601fa240a200a1901a0180a0f03f403039019]⟩,⟨2,0xb80ca1a29ce4b8576be,0x1010010000112,[.raw 2 0x1df7fd7 29 0x12c023734022b32270221021e161d021c021a02181812141164037319]⟩,⟨2,0x180818cf51483cddf0b2,0x1010010001112,[.raw 2 0x1df7f57 28 0x12c02030432342d332d2e022b0220141c021b021816131211019615]⟩,⟨2,0x21c6538c71a7c05b342e,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x460dcc477ad8a5043958,0x110021000011,[.raw 2 0x35fdff5 26 0x13702012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x125115224ca40e6f491c,0x110021001011,[.raw 2 0x35fdf75 34 0x1370203043235193401af317d2e0d2b0b2a0726501d321902981828110a0e058a19]⟩,⟨2,0x1775045724f14f7761c,0x1000110121100,[.raw 2 0x1fd775f 33 0x7d377d356431192c092b042601fa240a200a1901a0180a0f03f403039019013602]⟩,⟨2,0x17b7017d41945a1938ea,0x101101210001,[.raw 2 0x375ddfd 28 0x32342d332d2e022b0220141c021b0218161312110196150131020304]⟩,⟨2,0x161df6069701893974c8,0x1010010200110,[.raw 2 0x1df7fd7 29 0x131023734022b32270221021e161d021c021a02181812141164037319]⟩,⟨2,0xe36a6c21f49218f7fdc,0x1010010201110,[.raw 2 0x1df7f57 28 0x13102030432342d332d2e022b0220141c021b021816131211019615]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t84.length) := [(0x2707a76c7edc0601f9d4,1,14),(0xfde0ed3a6deba9db24,1,26),(0x6f6e0332fc231271fd28,3,26),(0x2988cb957a69a21424e2,3,38),(0x255275795ee4d75c8efc,3,40),(0x23f7c96814036030a38a,3,42),(0x23a9ef7db3df537ef650,13,55),(0x27dbc51b18235d547758,14,53),(0x10f7611d807a8289a1e4,14,55),(0x174bebfc96ea96796cfc,15,53),(0x2a9744870b42597758e,16,43),(0x6154ce928ec59932f02,18,43),(0x3c3cb1b29818f5d164be,18,53),(0x30fd974ef749f7e19608,18,55),(0x2a761357cfd681c23390,19,53),(0x4caa5c010403f728da2c,20,24),(0x55011f4762a02810bc82,20,39),(0x142644ee0a6bedb67ea4,21,29),(0x4f1854283d25a0a0597e,21,49),(0x4869b8e15934fcf3e4e6,21,54),(0x2c9a2dda323b9f74d57a,21,55),(0x43d74ad37dba1a50c7c,22,25),(0x3371766fa17680b50b58,22,54),(0x1076ccfd33ae252d5f5c,24,24),(0x72d2b532532fad6bf5a,24,43),(0xaa1d19ffc36b20d6f4a4,24,44),(0x97edd96f1ad5f05bf964,24,51),(0x10573a80d7a73b74d9d4,25,26),(0x22301f5ebeec09d4509c,25,29),(0xcd20e2b013c7ab84ec4,25,45),(0xc66f226b23d15b44d0e,25,51),(0xab9393cf1e7805eb1cf0,26,44),(0x1c51c8245c8ff06dd94,26,49),(0x59c5c985ebe8cc6a9b1c,27,44),(0x69f204e9b4a611ce39a,28,55),(0x1ff1965b72e0f32dee8,29,29),(0x2968d31feb5bf4aaca4,29,41),(0x19d65628f10ca1f849c,29,42),(0x2149bc55a9cbf8727bc2,29,49),(0x76fe03ae5996ec93d56,29,52),(0x1b5e181987e7bd3228f0,29,54),(0x16363de12c619a3b87e0,30,44),(0xcaa688f2ec187a9f238,31,53),(0xa771e39b90984ab890,32,32),(0x8b20f373161d747de00,32,39),(0xea871378199be0a0468,32,44),(0x5ab853497871e6a87656,32,45),(0x21b258134268499bf748,32,46),(0x135a09111b71100b61b0,32,49),(0x2bf56ae9c63788bb7370,32,55),(0x13fb8d25c8584018bdc0,33,33),(0x25f1c42b06ab3d488fb4,33,44),(0xb0121adee109c2d44cc,33,46),(0x8ff9d869dd9e641b3454,33,54),(0x4fd26218e82393316a8c,33,55),(0x5c996410c9592b3e72,37,43),(0x3a95961c96fb53653e8,38,39),(0x180c8c3404a16f5377,38,43),(0x26455c4688332226156,38,44),(0x59afef70f8ddcd66b03,38,51),(0x68d918643a4662bf6c,38,53),(0x720d1715f48cf03c2e9f,39,54),(0x7bb28924756b11d371,40,43),(0x778d51382124958a467,40,51),(0x7e78286e7ebead92ad6,40,53),(0x9752ac70e0fbc9bd72e,40,55),(0x3276c5cad19469c1698,42,53),(0xeec5e23e5350c5a5697,42,55),(0x6a2cd2149979643c245,43,46),(0x1a89eba0223072b3c8c,43,49),(0x4cc265e4830dced9f22,43,52),(0x1f7fc9a3ce723c49d70,43,53),(0x5481a39d175b9b73f50d,44,46),(0x1035625142a4fb0e74b0,45,49),(0x230928d84266ca7cbb54,46,47),(0x55587707066c099204b7,46,49),(0x1af291029f89fcf34d61,46,53),(0x5d19b4a1cb0fd5466a90,47,52),(0x1f182bab7ed7ebbd3a8a,49,49),(0x2414eee307e54706bf9b,51,51),(0x1e4419022352c3a07295,51,52),(0x347a818e0846b0a24b22,53,53)]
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
theorem conclusion : AffineWireTree.Solves t84 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N84

namespace W113Vega13.C08.N88
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t88.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2ae05,0x1010010000112,[.raw 2 0x1df7fd7 29 0x12c023734022b32270221021e161d021c021a02181812141164037319]⟩,⟨2,57554,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x38f7e,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020137020604]⟩,⟨2,38132,0x112011000011,[.raw 2 0x35f5ff5 15 0x13a01360134012e0203020b013702]⟩,⟨2,26486,0x1021011000011,[.raw 2 0x1f75ff5 25 0x13a0219391937192e012b2d221e20011c011a01102d034b15]⟩,⟨2,26604,0x111002011011,[.raw 2 0x357fd75 8 0x136020304013802]⟩,⟨2,76263,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,22081,0x110120001110,[.raw 2 0x35dff57 23 0x12e020304193a19381934032b03261e190a160a127d11]⟩,⟨2,0x22642,0x120100111100,[.raw 2 0x37df55f 25 0x19391937192e012b2d221e20011c011a01102d034b15013a02]⟩,⟨2,95711,0x1001010100102,[.raw 2 0x1f777df 14 0x1370134012c0601360224020306]⟩,⟨2,23913,0x110101011012,[.raw 2 0x35ddd77 14 0x136022402030601370134012c06]⟩,⟨2,83428,0x1010010200110,[.raw 2 0x1df7fd7 29 0x131023734022b32270221021e161d021c021a02181812141164037319]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t88.length) := [(6384,0,0),(15357,0,1),(16266,0,2),(15965,0,3),(15410,0,4),(17400,0,5),(15212,0,6),(15414,0,7),(16812,0,8),(15282,0,9),(15385,0,10),(15741,0,11),(15477,0,12),(7182,1,1),(16218,1,2),(15461,1,3),(16251,1,4),(16640,1,5),(15423,1,6),(14443,1,7),(15315,1,8),(14494,1,9),(15644,1,10),(15980,1,11),(14562,1,12),(0x86743,1,13),(31268,1,32),(0x1438f3,1,36),(26499,1,40),(1113,1,43),(0x9c52c,1,58),(7374,2,2),(15416,2,3),(15650,2,4),(14484,2,5),(16476,2,6),(16618,2,7),(15532,2,8),(15972,2,9),(15827,2,10),(14305,2,11),(15349,2,12),(0x158122,2,49),(7727,3,3),(16011,3,4),(15397,3,5),(15429,3,6),(15426,3,7),(15458,3,8),(15393,3,9),(15463,3,10),(15429,3,11),(15368,3,12),(0x1fad0,3,13),(0xbabf9,3,15),(0x388a2,3,21),(0x10ec76,3,22),(14088,3,23),(18598,3,26),(0x6d9cb,3,27),(0x7a4ec,3,28),(23080,3,38),(92507,3,41),(0x3196e,3,43),(0x158556,3,52),(6241,4,4),(14680,4,5),(16796,4,6),(16582,4,7),(14814,4,8),(16776,4,9),(16553,4,10),(16329,4,11),(16625,4,12),(6914,5,5),(16002,5,6),(16210,5,7),(14836,5,8),(16448,5,9),(15935,5,10),(15447,5,11),(16397,5,12),(7445,6,6),(13960,6,7),(15708,6,8),(14650,6,9),(14745,6,10),(16303,6,11),(15879,6,12),(0x2dbd03,6,49),(7261,7,7),(15568,7,8),(15080,7,9),(14391,7,10),(16379,7,11),(15645,7,12),(7301,8,8),(15832,8,9),(15829,8,10),(16055,8,11),(15721,8,12),(7481,9,9),(14903,9,10),(15445,9,11),(14825,9,12),(7462,10,10),(16082,10,11),(15870,10,12),(0x159c1b,10,46),(7016,11,11),(14588,11,12),(6950,12,12),(0x131d2c,12,46),(66894,13,44),(44,18,43),(0x2c6cb,20,46),(43390,20,52),(57558,21,46),(0x44b47,22,46),(0x32cc3,23,46),(26428,24,24),(0xa3859,24,49),(37236,24,56),(0x95991,25,55),(0x2630f,26,49),(0x443f3,27,46),(11491,29,29),(0x2c0f8,29,35),(8326,29,43),(0x2317b,29,46),(0x621df,29,52),(3859,31,43),(0x74003,33,46),(12279,34,58),(0xbccf9,35,49),(82670,36,43),(26964,38,51),(2660,39,43),(0x2a48f,39,49),(31913,40,51),(1830,43,43),(34648,43,46),(9602,43,48),(21179,43,51),(30626,43,52),(55235,43,57),(0x13e7bb,44,52),(0xc311b,44,58),(0x2e7104,45,49),(0x95ee5,46,55),(0x461fd,46,58),(0x34fa2,48,57),(0x16fd7b,49,51),(68628,49,56),(20616,50,52),(0xbb9e5,51,52),(0x3f819,51,57),(0x50f5a,52,52),(62006,52,58),(0x3d997,53,53),(0x6fc6f,53,57),(43388,54,57),(0x1eb7b,55,56),(0x2836b,55,58),(54903,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(603,![11,6,-40,0,-10,24,-26,-9,6,0,18,14,-3]),(924,![15,-1,22,0,-16,-12,-20,-24,-19,4,-14,40,32]),(42,![12,-40,13,0,-24,13,16,1,-27,-7,23,10,-31]),(198,![4,-31,2,0,-7,-2,-40,39,4,29,-23,-10,-4]),(1408,![32,25,-24,0,-35,-40,26,29,-16,26,19,-9,14])]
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
theorem conclusion : AffineWireTree.Solves t88 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N88

namespace W113Vega13.C08.N89
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t89.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x31ff8,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,6931,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,39586,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020137020604]⟩,⟨2,0x20f73,0x110010001211,[.raw 2 0x35f7f75 12 0x12d02030401380137013606]⟩,⟨2,0x18d04,0x1010010000112,[.raw 2 0x1df7fd7 29 0x12c02193a19340f33041f041e0e1d081c081a04170e1204113c035f19]⟩,⟨2,61664,0x111001020011,[.raw 2 0x357dff5 31 0x136022d3a32382d31022b5a240221021928180210020f120d01be03019619]⟩,⟨2,76661,0x100100111200,[.raw 2 0x37df57f 10 0x13a02012c0209020606]⟩,⟨2,69969,0x200100111100,[.raw 2 0x3fdf55f 8 0x13a020139020604]⟩,⟨2,18233,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,70307,0x1001010101102,[.raw 2 0x1f7775f 14 0x1370134012c0203080136022404]⟩,⟨2,92276,0x1000110121100,[.raw 2 0x1fd775f 31 0x2d3a32382d31022b5a240221021928180210020f120d01be03019619013602]⟩,⟨2,15968,0x110101011012,[.raw 2 0x35ddd77 14 0x136022402030601370134012c06]⟩,⟨2,0x1a1c5,0x1010010200110,[.raw 2 0x1df7fd7 29 0x13102193a19340f33041f041e0e1d081c081a04170e1204113c035f19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t89.length) := [(4754,0,0),(9641,0,1),(10295,0,2),(9737,0,3),(9716,0,4),(9500,0,5),(9771,0,6),(9690,0,7),(9554,0,8),(9941,0,9),(9410,0,10),(10076,0,11),(9964,0,12),(4899,1,1),(9776,1,2),(9780,1,3),(10101,1,4),(9687,1,5),(9574,1,6),(9641,1,7),(9745,1,8),(9722,1,9),(9641,1,10),(9603,1,11),(9897,1,12),(39079,1,38),(0x2f4cc5,1,57),(4312,2,2),(9776,2,3),(9590,2,4),(10221,2,5),(9722,2,6),(9833,2,7),(10222,2,8),(9279,2,9),(10603,2,10),(9119,2,11),(9083,2,12),(0x1064a3,2,46),(0x29a9c9,2,49),(4876,3,3),(9677,3,4),(9749,3,5),(9729,3,6),(9748,3,7),(9699,3,8),(9732,3,9),(9724,3,10),(9737,3,11),(9746,3,12),(0xbbc64,3,15),(0x169d19,3,21),(0x11377e,3,23),(0xa0cbf,3,24),(0x16296a,3,25),(0x13fba0,3,27),(0xfc4e7,3,32),(0x71f4f,3,39),(0x1f550,3,43),(0x200d41,3,44),(0x528a6,3,56),(5586,4,4),(9694,4,5),(9135,4,6),(9368,4,7),(9591,4,8),(9819,4,9),(9233,4,10),(8907,4,11),(10452,4,12),(4769,5,5),(9811,5,6),(9716,5,7),(9524,5,8),(9957,5,9),(9380,5,10),(10102,5,11),(9972,5,12),(5018,6,6),(9921,6,7),(9831,6,8),(9710,6,9),(10005,6,10),(10033,6,11),(9423,6,12),(0x2755e,6,25),(80280,6,44),(0x37e58d,6,46),(0x2a8608,6,49),(0xaded7,6,56),(4921,7,7),(9756,7,8),(9765,7,9),(9846,7,10),(10004,7,11),(9556,7,12),(4743,8,8),(9958,8,9),(9387,8,10),(10129,8,11),(9952,8,12),(4799,9,9),(10024,9,10),(9390,9,11),(9545,9,12),(4656,10,10),(10562,10,11),(9894,10,12),(4857,11,11),(8984,11,12),(4912,12,12),(0x407cc,13,44),(33517,13,51),(7729,17,53),(36281,24,25),(47379,24,46),(0x7e9c6,24,49),(0x63f7f,24,56),(43541,25,29),(11094,25,32),(3072,25,38),(48576,25,44),(0x93904,25,51),(25368,25,55),(0x32e36,25,56),(0x27ac8,26,49),(0x1bb33,29,29),(0x1cfe8,29,52),(0x2925a,29,54),(0x2e6ca,32,46),(64207,32,52),(0x6b562,35,49),(39990,36,43),(0x28f57,36,44),(0x67f8a,36,54),(0xd47f6,39,46),(0x9e210,39,49),(78445,39,56),(39010,40,51),(13638,43,44),(19456,43,51),(2587,43,56),(22686,43,57),(0xb9dab,44,44),(0x29dff2,44,46),(0xde477,44,49),(0x1e5d7c,44,52),(0x52888,44,53),(47992,44,54),(58754,45,49),(0x192394,46,51),(0x3758b,46,54),(0x135dcd,46,55),(17999,46,58),(0xd50be,49,51),(1918,49,52),(0x148304,49,54),(0x8edfb,51,52),(0x80450,52,55),(0x53125,53,53),(0x300f3,53,54),(0x2e193,53,57),(0x62b3c,54,56),(52808,57,58),(0x582de,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(49870,![1,1,-1,0,0,1,0,-3,-1,-4,0,3,2]),(601,![18,1,-40,0,1,18,-3,2,18,-16,29,-27,-19]),(38986,![1,-2,1,0,0,1,-4,0,-1,0,0,1,-2]),(1669,![1,-10,5,0,-40,1,17,11,3,-1,14,23,-19])]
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
theorem conclusion : AffineWireTree.Solves t89 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N89

namespace W113Vega13.C08.N90
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t90.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x200dc,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x31a75,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020137020604]⟩,⟨2,0x1cacd,0x1010010000112,[.raw 2 0x1df7fd7 21 0x12c0205390534052e021d021c021a04120a030f11]⟩,⟨2,45733,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12c0209040139020b04]⟩,⟨2,0x2a3c6,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,60543,0x111002011011,[.raw 2 0x357fd75 8 0x136020304013802]⟩,⟨2,0x23e71,0x1010010200110,[.raw 2 0x1df7fd7 21 0x1310205390534052e021d021c021a04120a030f11]⟩,⟨2,28930,0x1000112100100,[.raw 2 0x1fd77df 8 0x138020136020304]⟩,⟨2,64418,0x1000112101100,[.raw 2 0x1fd775f 8 0x138020304013602]⟩,⟨2,28196,0x100101111200,[.raw 2 0x37dd57f 10 0x139020b04012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t90.length) := [(6632,0,0),(14274,0,1),(14307,0,2),(13643,0,3),(13216,0,4),(13452,0,5),(13469,0,6),(13642,0,7),(13653,0,8),(13675,0,9),(13691,0,10),(13523,0,11),(13476,0,12),(6528,1,1),(13424,1,2),(13714,1,3),(14326,1,4),(13601,1,5),(13417,1,6),(13502,1,7),(13532,1,8),(13491,1,9),(13493,1,10),(13667,1,11),(13687,1,12),(39648,1,38),(6692,2,2),(13504,2,3),(14361,2,4),(13529,2,5),(13510,2,6),(13612,2,7),(13474,2,8),(13549,2,9),(13451,2,10),(13306,2,11),(13529,2,12),(6832,3,3),(13559,3,4),(13689,3,5),(13724,3,6),(13690,3,7),(13692,3,8),(13733,3,9),(13695,3,10),(13718,3,11),(13689,3,12),(0x49da2,3,21),(0x1d784,3,23),(0x1f26c,3,26),(0x34196,3,27),(0x31848,3,31),(0x18dfd,3,38),(0x2d849a,3,39),(0x2197d,3,43),(0x50770,3,52),(0x1db08,3,54),(0x5f44e,3,57),(6605,4,4),(13590,4,5),(13629,4,6),(13524,4,7),(13601,4,8),(13425,4,9),(13591,4,10),(13635,4,11),(13556,4,12),(0x699e5,4,49),(6862,5,5),(13737,5,6),(13845,5,7),(13779,5,8),(13888,5,9),(13776,5,10),(13619,5,11),(13714,5,12),(6612,6,6),(13823,6,7),(13742,6,8),(14142,6,9),(13540,6,10),(14084,6,11),(14025,6,12),(0x1928c4,6,49),(6767,7,7),(13692,7,8),(13475,7,9),(13697,7,10),(13993,7,11),(13839,7,12),(6857,8,8),(13699,8,9),(13709,8,10),(13824,8,11),(13779,8,12),(6619,9,9),(13786,9,10),(13996,9,11),(13794,9,12),(6832,10,10),(13924,10,11),(13830,10,12),(6676,11,11),(13497,11,12),(6799,12,12),(0x9d643,12,20),(0x7a4fe,12,53),(72554,12,55),(24083,13,20),(26466,13,29),(0x8318e,13,44),(14992,13,50),(0x1881f,13,55),(0x3b388,13,57),(0x209ee,15,44),(0x4d7fc,20,46),(0x33657,20,52),(0x30d4d,21,46),(0x2d5d5,22,46),(0x33f44,23,44),(94153,24,24),(0x33de8,24,44),(0x1da3d,24,52),(0x2db4c,24,56),(4140,25,38),(3269,25,43),(0x2dd95,25,44),(78140,25,49),(88409,25,52),(5422,25,57),(5218,26,44),(0x2e968,26,46),(0x7096f,26,49),(0x428c0,27,46),(0x589f3,27,49),(1532,29,38),(2398,29,40),(17489,29,43),(0x4e150,29,46),(0x52e6f,29,52),(56303,32,46),(0x53cf0,33,46),(14028,38,46),(26101,38,49),(48590,38,57),(18456,39,43),(0xd6a9e,39,44),(0x95ff9,39,49),(77412,39,52),(258,40,43),(3123,40,44),(39008,40,52),(32613,40,57),(14968,43,56),(17371,43,57),(78280,44,44),(0x171025,44,45),(0x12118f,44,52),(0x10a935,46,49),(0x8879c,46,54),(0x1454d6,46,57),(0x215ee,49,49),(7179,49,56),(0xdac5c,49,57),(0x61a55,51,52),(99229,52,52),(0x53541,52,57),(0x30765,53,53),(0x4999b,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1596,![11,-11,10,0,-6,11,-19,-24,-8,-26,-15,40,21]),(44691,![3,-3,-4,0,-1,3,-4,-1,3,-2,4,-2,-2]),(166,![5,4,2,0,-7,5,40,-13,-1,-36,11,-5,-12])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t90 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N90

namespace W113Vega13.C08.N92
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t92
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t92.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x42f5fa91a8e7cac470,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020137020604]⟩,⟨2,0x2eaf9726c6182e908,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x125af98ac8a8c1a4,0x1010010000112,[.raw 2 0x1df7fd7 30 0x12c025f3832345f33022b141f281e021d021c021a14183c12141101fa19]⟩,⟨2,0xca901df4809319948,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013702]⟩,⟨2,0xadf0920ee0290a444,0x1001011020011,[.raw 2 0x1f75ff5 23 0x1390219383237192e192d012b0128322228200a107d13]⟩,⟨2,0x6cc1e12a59d8bed18,0x1001010101102,[.raw 2 0x1f7775f 14 0x1370134012c0203080136022404]⟩,⟨2,0x1fd1a7d14a4d1a958,0x110120001110,[.raw 2 0x35dff57 21 0x12e0203041939193719341931012b01283206320f]⟩,⟨2,0x1676c9dfb960317e8c,0x1010010200110,[.raw 2 0x1df7fd7 30 0x131025f3832345f33022b141f281e021d021c021a14183c12141101fa19]⟩,⟨2,0x60451809d6ec669c4,0x1010010201110,[.raw 2 0x1df7f57 28 0x13102030432342d332d2e022b0220141c021b021816131211019615]⟩,⟨2,0x20a5b0a9e2f111388,0x101101211001,[.raw 2 0x375dd7d 30 0x5f3832345f33022b141f281e021d021c021a14183c12141101fa19013102]⟩,⟨2,0x3791700ad65ffc23c,0x111001010012,[.raw 2 0x357ddf7 14 0x1360201370134012c022402030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t92.length) := [(0x116ff435ed5d83aa1a8,3,27),(0x5966c49231879464f0,3,29),(0x34d8dc8a61001b8c,3,38),(0x20440582382b657fab2,3,39),(0x1e58057c2737fdd68e,3,40),(0xce66a5f6f2ed1f7e0,3,43),(0x14b98deecc34e511ba8,3,46),(0xd8d803630627e682d8,3,52),(0x254a0d3d62013e95e6,3,57),(0x167d09247c570fe4eb4,6,6),(0x1626b7f46cc20cfd966,6,54),(0x98cdf3712390067f0,9,32),(0x16cac097663721befe4,12,53),(0x50894f202dfd493a26,13,44),(0x22720aa65bae7381c,16,44),(0x350670a1c6bbf54c02,16,56),(0x11052f66301725e64c,18,52),(0x63238775c6bb1e2a48,18,56),(0x11c8290b44d64d204,20,38),(0x65c74b759ae1260,20,43),(0x1fa5329b5a7cf4a7e0,20,46),(0x202a273ab003e6f6ea,20,49),(0x5cc5f506cde3de6050,20,57),(0x4c3d62a364e100b132,24,49),(0x142e96cba1a36792f8,24,57),(0x41c77ce762299bc60e,25,44),(0x332b7557625ef321d6,27,49),(0x75db62aa6b344fe68,29,32),(0x1a0a0662a9d03bef0,29,43),(0x6ddf9b839ffb7b2ffc,29,46),(0x16875b6944443e23cc,29,52),(0x991523deb93ed5efa,29,56),(0x177abde64cef7b0210,29,57),(0x44b017eb51d21c67a6,30,44),(0xfd429682ef8b2cd38,32,46),(0x14fe7d761c030d5c0c,32,49),(0x7f92aaf6658b376aa,32,51),(0x3aa30deb17a1efc56,32,57),(0x13ac44879c85bc1a2d8,36,36),(0x393b240f2a85dc0be6c,36,44),(0x1879add5fbd885424f4,36,52),(0x1c582ba68d9299bcca,36,53),(0x1fd5dddcc6a19832b8,36,57),(0x1361883f1d033571c,38,49),(0x559635d383945264,38,51),(0x24beb97a7a87c08c8,38,55),(0xe6a4b7071742c25710,39,49),(0x741ddc1cf83efce75e,39,57),(0x3c66616077de567ec,40,44),(0xc91ab246e821f0825,40,51),(0x17de17c2ef866899d,40,53),(0x28f14565b193ce59,40,57),(0x36a17ef1299f4299e,42,56),(0x311d5c152193720ff,43,44),(0x3c01cedd733e7963,43,49),(0x3b7f1ff370f4378f1,43,56),(0x100a8f1665813e4ed97,44,44),(0xb8801db31952e0621f,44,46),(0x18fb75bb225ae14c6a,44,49),(0x20b00ee3fa26162e96f,44,52),(0x1caffe51a8fee6c64c1,44,56),(0x998558fef0d546e091,46,47),(0x9c027b3226f982f10b,46,50),(0x124be753ed91625e379,46,51),(0x135bb85f9b4cdc415a,46,53),(0x4779bc5c3cb5425fec,46,55),(0x1b956bf963017438ce,48,52),(0x2e0a19209c8e7408fa,48,56),(0x5dddb715187a4c042e,49,50),(0x771e567f68981a4e03,49,54),(0xe54dcc50e6494d1ea,50,52),(0xed28f440cc31538074,51,52),(0x7f0e2a09d17be53a68,51,57),(0x7445294ff874e4d636,52,52),(0x525a001f63bdba18e0,52,53),(0xa736acd47af469f3ba,52,56),(0x46a6964e7aa10b8c4d,53,53),(0x2b18e18d6094c2d605,53,56),(0x40edb46611f5636a6e,54,54),(0x5dbc647b37fdaf5da,56,56),(0x73b16ae164c9c486e2,57,57)]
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
theorem conclusion : AffineWireTree.Solves t92 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N92

namespace W113Vega13.C08.N93
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t93.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,59163,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,20377,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,0x7f5fe,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020137020604]⟩,⟨2,3362,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013702]⟩,⟨2,30801,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,28316,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13702012d020604]⟩,⟨2,20783,0x1000110101102,[.raw 2 0x1fd775f 14 0x1370134012c022402030a013602]⟩,⟨2,92379,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013902]⟩,⟨2,25827,0x111001010012,[.raw 2 0x357ddf7 14 0x1360201370134012c022402030a]⟩,⟨2,931,0x101101211001,[.raw 2 0x375dd7d 30 0x5f3832345f33022b141f281e021d021c021a14183c12141101fa19013102]⟩,⟨2,0x2fef0,0x1010010200110,[.raw 2 0x1df7fd7 30 0x131025f3832345f33022b141f281e021d021c021a14183c12141101fa19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t93.length) := [(6829,0,0),(15043,0,1),(15590,0,2),(14932,0,3),(15677,0,4),(13847,0,5),(15878,0,6),(15534,0,7),(14845,0,8),(16142,0,9),(15642,0,10),(14638,0,11),(15295,0,12),(8405,1,1),(14359,1,2),(14900,1,3),(14268,1,4),(15161,1,5),(16131,1,6),(15183,1,7),(14794,1,8),(15273,1,9),(14192,1,10),(15644,1,11),(15686,1,12),(0x81587,1,13),(7529,2,2),(14991,2,3),(14797,2,4),(15488,2,5),(14136,2,6),(14317,2,7),(14959,2,8),(14199,2,9),(15014,2,10),(15169,2,11),(14688,2,12),(7527,3,3),(14959,3,4),(15003,3,5),(14960,3,6),(15001,3,7),(14999,3,8),(14980,3,9),(14983,3,10),(15005,3,11),(14978,3,12),(0xdb091,3,13),(94539,3,20),(0xbf46c,3,23),(0x1865f4,3,25),(0x18db12,3,27),(0x11f2a5,3,29),(0x2d7750,3,39),(43187,3,40),(0x1ecd4,3,43),(0x4a3b4d,3,44),(0x116ae8,3,46),(0x107f5e,3,56),(7284,4,4),(15402,4,5),(15045,4,6),(15365,4,7),(14664,4,8),(14295,4,9),(15205,4,10),(14795,4,11),(14102,4,12),(6971,5,5),(16169,5,6),(15487,5,7),(14625,5,8),(16083,5,9),(15748,5,10),(14922,5,11),(15152,5,12),(7178,6,6),(14452,6,7),(15053,6,8),(14024,6,9),(13304,6,10),(15204,6,11),(15067,6,12),(60702,6,29),(0x8bd8b,6,44),(0x3fcf36,6,46),(0x3e9ca6,6,49),(7878,7,7),(15352,7,8),(14530,7,9),(13999,7,10),(13987,7,11),(14409,7,12),(7661,8,8),(15370,8,9),(15255,8,10),(14768,8,11),(15135,8,12),(6993,9,9),(13893,9,10),(15231,9,11),(15011,9,12),(0x11ac2b,9,49),(7291,10,10),(14941,10,11),(14720,10,12),(8014,11,11),(15816,11,12),(7856,12,12),(0x15b501,12,56),(0xd3753,13,44),(0x10e5bd,13,51),(0x6942a,13,53),(0x6e5a3,13,56),(0x26a63,20,25),(1000,20,43),(0x76e94,20,46),(0x232cb,20,49),(0x200d2,21,49),(0xd2b73,24,49),(0x1e438,25,29),(40167,25,39),(0xbdf7a,25,44),(0x3a4a2,25,51),(62110,25,52),(28650,29,43),(0x6a8f8,29,46),(0x3fd46,29,49),(0x32f05,29,52),(74759,31,44),(0x4981d,32,49),(0x21050,33,49),(0x56d2a4,36,44),(0x685b0,36,51),(0x140912,36,52),(5944,38,53),(32722,38,56),(74018,39,49),(11037,40,44),(10533,40,51),(15546,40,57),(19465,43,44),(0x158250,44,44),(0x3e3d9d,44,46),(0x1f6e90,44,49),(0x37d0d6,44,52),(0x344a0f,44,56),(0x36dca,45,56),(0x4b343,46,47),(0x2b996,46,50),(0x232eeb,46,51),(0xcd368,46,53),(0xa3c2c,46,55),(0x113dc9,46,56),(0x13ae62,46,57),(0x19ec8,49,54),(0x13e753,51,52),(0x515db,52,52),(57686,52,53),(0x10c94e,52,56),(0x4b2c2,53,56),(0x330af,56,56),(0x118bb4,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(30604,![1,0,2,0,-1,1,-1,-3,-2,-2,-3,4,2]),(137,![25,11,-25,0,-40,24,-21,-5,11,-6,-23,22,7]),(15662,![2,-1,-1,0,-1,2,2,2,-3,-2,0,0,-4]),(24,![18,-9,-7,0,-5,17,23,19,-28,-20,4,-2,-40]),(340,![7,-40,15,0,3,7,-34,-27,0,-18,16,5,-9]),(1121,![39,-10,-16,0,-15,38,-36,-19,3,-40,-23,7,-14]),(1688,![2,-28,-3,0,13,-6,-17,32,16,0,3,-40,-21]),(447,![18,-8,-8,0,-29,7,40,25,-26,-8,19,8,-31])]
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
theorem conclusion : AffineWireTree.Solves t93 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N93

namespace W113Vega13.C08.N95
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t95.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xceb123ce8ad1fcda408b6,0x1000210101100,[.raw 2 0x1ff775f 26 0x13602012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x9d3da1f3210c7cf244216,0x1000120101100,[.raw 2 0x1fdf75f 17 0x13602053705340221021d0218040d0a0d]⟩,⟨2,0x412a0583d2e8a14c7031c,0x1010010000112,[.raw 2 0x1df7fd7 17 0x12c02053705340221021d021804120a0d]⟩,⟨2,0x38de3e2ca1ffb58caf8ba,0x1010010001112,[.raw 2 0x1df7f57 28 0x12c02030432342d332d2e022b0220141c021b021816131211019615]⟩,⟨2,0x9432e8aefb7ad2a76811a,0x1010010000211,[.raw 2 0x1df7ff5 17 0x12c02053705340221021d021804110a0d]⟩,⟨2,0x52e84fd748fb00b4842c8,0x1000110201100,[.raw 2 0x1fd7f5f 23 0x13602053705341e2306200a1d021a04160413040d1e13]⟩,⟨2,0x6a8327011314f2e30d32c,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x169ca287855b513bb6284,0x111001010211,[.raw 2 0x357ddf5 19 0x1937012b02200c1d021a0a110c0e1e0f013602]⟩,⟨2,0x3f72d5f32bdc3757bd6c,0x111021010011,[.raw 2 0x357ddf5 17 0x53705340221021d0218040d0a0d013602]⟩,⟨2,0x1e8019cf21a7ff05750a8,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,0x693b46932c19f8f49fea,0x1101101010201,[.raw 2 0x175ddfd 32 0x3db36322c162b012a0128141f01d21d14180a1301f01101d20e04bf17013702]⟩,⟨2,0x3d67c1f3a3964ae67c22,0x101101110002,[.raw 2 0x375d5ff 28 0x32342d332d2e022b0220141c021b021816131211019615012c020304]⟩,⟨2,0x3e46d2abd54cfd6488e64,0x101101111002,[.raw 2 0x375d57f 17 0x53705340221021d021804120a0d012c02]⟩,⟨2,0x767fefcdf061af147af52,0x10020101110,[.raw 2 0x3dff757 27 0x137023c360f34052e012b121d02180811040e100d0a061e032317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t95.length) := [(0x18984f2ea3816c912d07c,3,38),(0xf7d3064872be1d3fb681c,3,40),(0x186dca68374340aab1350,3,41),(0x3c38228e49574395f43aa,3,42),(0xd9735a185cc508c282ee,3,43),(0x21c25a3b67dc2e56dc6a8,6,38),(0x399a187dc7ebed52012a4,12,43),(0x16b9474838ae60002ce7b8,13,14),(0xe33635aef233bfa9b993c,13,17),(0x34ff8ae62760ea4f139e0,13,25),(0x1b259a438c52978fb7b48,13,43),(0x173bb138d6dce4644cba6,13,52),(0x1fd1b60b049488059a4d08,13,55),(0x3dfa56d9ee36b5151d08,14,14),(0xd595bed744057ca5f4e8,14,26),(0x155dcfdef748ae39b4cf0,14,33),(0x54c26ffd253d2a608c20,15,17),(0x3bf8178c36598e075d5c8,16,17),(0x66b31018c07f616006ac,16,43),(0x463abf169c3acfb9afb98,16,53),(0x1ff0f186e828296217d70,17,19),(0x55da22debb1e787cdb088,17,26),(0x4b579bb2bc42a94cdc24,17,30),(0x755539cecdc3d22f82260,17,31),(0x2befcd15a97b8a3ddfcd8,17,33),(0x198b3934408af5b1cae98,17,38),(0xb32cfc9cf8010f8049e2,17,41),(0xb13f47d2f1a634b1546c6,18,53),(0xfb15ef35c2b1766326f0,20,24),(0x13cbc803038ae6a420da,20,43),(0x4aa9d2a012862fa56ad0e,20,52),(0x1f40700041e2df92a7aba,20,55),(0x451743de2896459b4937c,21,24),(0x46cd5b7648e284d138718,21,46),(0x8c082ce02808aa87a6c62,22,55),(0x1527978a123619f2db288,24,24),(0x19338c4258a63cb40fb80,24,29),(0x35c4e14adc5243f456af8,24,32),(0x3e6a144bd0870bf015160,24,49),(0x2a300afac903dffd53c3c,24,51),(0x1c522495b6c101ed49c70,25,25),(0x609b74d95778f30988d0,25,40),(0x2b13655d58553d967ea04,26,26),(0x7754e95a28cef97bb3840,26,33),(0x1cc55b971e13e001ce152,26,44),(0x306944658a490847f9860,26,49),(0xec1da475a4674d5df237a,26,55),(0xa875f72b05022ccbd2f06,27,44),(0x71d06a4cac56cf979904e,27,49),(0x18bfc244cc8e33145e980a,27,55),(0xd6f3c56f64373fc57e2e8,28,29),(0xebafdab6e2747d1a00ee4,29,29),(0xa54acd188e4dbfd924478,29,32),(0x157b207097ba15bab95c06,29,51),(0xf1fdd88ac721f5d8addc6,29,52),(0x3d918a55bc85e759e536c,31,32),(0x1f9be47481e4e72698c50,31,33),(0xfa07d0c48bc4eda2449ee,31,44),(0x5fde30db0227ae6d297b8,32,46),(0x7354faef17076378bb39e,33,45),(0x1c05e0b759ec9e7c1a5e62,33,55),(0x40a47b9f0dace47b5c84,38,54),(0x4951681ed36705c6a298b,38,55),(0x330fe461f6bcf73b3e36,40,43),(0x2b9588e82d31062a6262c,40,52),(0x2c1183ace1aa9e774b95,40,53),(0x18c3dc0e2f2d55e1f4b8c,40,54),(0x165c72bd44865cd219013,40,55),(0x4c34a1b88d802c1bb45c,41,53),(0x1acc79a1bb7eb72aca657,41,54),(0x25bf0b121ab2690d7625b,41,55),(0x3cafe53f0045ff1fb0c5,42,44),(0x3957f5da4d9f6a2bf3b4,42,53),(0x179e48bc8b5134ddaf79,42,54),(0x234795494974953165dd8,43,49),(0x8b4d9c7232bd99062dc72,44,52),(0x1e8b24f1f010ca20005617,47,52),(0x2e8ff76492eda4f7e7359c,49,52)]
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
theorem conclusion : AffineWireTree.Solves t95 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N95

namespace W113Vega13.C08.N99
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t99.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xa586439076b0a49f8d20,0x211010001011,[.raw 2 0x3d77f75 11 0x139021935012b01261907]⟩,⟨2,0xb9bfaea2c42b1838e5c8,0x111020001011,[.raw 2 0x357ff75 27 0x1390232361935192e192c022b02260a200a1d14190a1864064b17]⟩,⟨2,0x88768f06bf5e7954c8d18,0x210011000011,[.raw 2 0x3df5ff5 27 0x13a02283905371e362331052e022b0a220c1d0414261102103717]⟩,⟨2,0x25e42f9db73afebdb3170,0x1010010000112,[.raw 2 0x1df7fd7 30 0x12c025f3905345f33042b021f2a1e041d041c041a02182c12281101d719]⟩,⟨2,0x64bf599e28077570b9d8,0x1010010001112,[.raw 2 0x1df7f57 28 0x12c02030432342d332d2e022b0220141c021b021816131211019615]⟩,⟨2,0x5a70ddeb95af2a33e0588,0x110021000011,[.raw 2 0x35fdff5 24 0x13a02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x98c93c9aeee6fbdabb1d0,0x110201010011,[.raw 2 0x35fddf5 33 0xf3a0a350a31012b322402210620161d02190210040d0a0c2803461b0136020904]⟩,⟨2,0xd93d22bf9334f95af798,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x108a32b5b59a2dbe4c0e0,0x1000120111100,[.raw 2 0x1fdf55f 23 0x3236012b02210a2002190c1802100a0d28013713013802]⟩,⟨2,0x482d26841892b8fad8990,0x110011000012,[.raw 2 0x35f5ff7 29 0x13a02053905370a36193505331932052b06180c161a14081212115a19]⟩,⟨2,0x258410c2d039fbcc36e8,0x110011001012,[.raw 2 0x35f5f77 33 0x13a0203040f3905370f3605353c330532642c012b5a22101d0c18021626115a1b]⟩,⟨2,0x13546a74616430615dd98,0x1101201011001,[.raw 2 0x177dd7d 15 0x13702030401330131012e01270209]⟩,⟨2,0x1d0d71d844018b53b2ed8,0x10210100110,[.raw 2 0x3df77d7 15 0x1330131012e012702090137020304]⟩,⟨2,0x159b809b6135851fbe930,0x11010200011,[.raw 2 0x3d77ff5 37 0x1390133013106053a50364635052c032b0421202004190212261104101e0d018c0301a51b]⟩,⟨2,0x24c416cef5ba1c825e0c0,0x11010201011,[.raw 2 0x3d77f75 17 0x139013301310203081935012b01261907]⟩,⟨2,0x3a1ce8129dcf9c07d76b0,0x1001100111102,[.raw 2 0x1f5f55f 29 0x53905370a36193505331932052b06180c161a14081212115a19013a02]⟩,⟨2,0xebe40426f9ced52793b0,0x10010100112,[.raw 2 0x3df77d7 17 0x133012d012c01270223020b0137020304]⟩,⟨2,0x40fbdf0db901be4619a80,0x2010010100110,[.raw 2 0x3df77d7 8 0x131020137020304]⟩,⟨2,0x8d7e56f618b22cfe0c2c0,0x1010020001111,[.raw 2 0x1dfff55 19 0x12c0203040a3a05360a23041d04180211050d]⟩,⟨2,0x1d5669b6c61592ae2dea0,0x101121110000,[.raw 2 0x375d5ff 19 0xa3a05360a23041d04180211050d012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t99.length) := [(0x46d8520a22c59b698a670,1,40),(0x4a5c82a25424bb822c470,3,38),(0x4a686522cec2b06bc7000,3,42),(0x209f4f74c5e417ab550,13,26),(0x7664172c3257f5bcfdb88,13,57),(0x23a1c47f91ae32a840410,14,17),(0x85d5c859ce0c3bc632a0,14,25),(0x1a3e66f6f72c3c1a95800,16,32),(0x6f8a8bc2ce970faee6de,16,43),(0x8f08902f78478e99c8a20,17,17),(0x4035c37916126c691eae0,17,29),(0x7dfaf5805b30dd896086,18,43),(0x93db109e958b34b9a0e38,18,53),(0x252e168e6eb4759960c50,19,29),(0x5c93eb92a94d23d1d6d8,19,43),(0xd281ed720d67875114ee0,19,53),(0x6ba8e6ff14076fbecaeb0,20,24),(0x1c475df7272ff6f0f1300,20,32),(0x5c81766f0a5ed246652d0,20,46),(0x4164d767d0d21a77b148,20,51),(0x73c9fdce18ced533d69f8,20,52),(0x25bf2a922f9b4206374b0,21,25),(0x245203da99b6ad7dc26d0,21,57),(0x169e9767eba417648a6a0,22,25),(0x10138764ede7558b25b00,22,32),(0x5a0894202a0b73a6f77e,23,43),(0x1f9117014449e06eaaf28,23,58),(0x678f28d39d0ab551c200,24,24),(0xfa5cffff3ccc327faf98,24,43),(0x5933510e8b2287a041d68,24,49),(0xaeeb611bfbc72148e1458,24,51),(0x11cd3791762ce831ea09c0,24,54),(0x3ab6993f93d98a115744,25,43),(0x1fdeae74c0377623900f8,25,44),(0xa92c22c3ab2e12b592240,26,29),(0x1dd76e05411585ac9e0c,26,43),(0x129d88647225b80f7cb5b8,26,49),(0xd4fb8d3723499171e5c40,27,29),(0x2c1b5e549f8de1de262450,27,49),(0x1fc8bcf4b37698a7d9ef0,29,30),(0x68f61e4bc6f7ede6d7990,29,31),(0x2ed9ab99ea1e5bc8e68,29,42),(0xeee2cf71ebe197f388740,29,51),(0x29439a805d3baf9bdb428,29,52),(0x372b7095035fe1d7e3c18,29,53),(0x3815e061727e0dda3f9e,30,43),(0x9c23bc8ff81d0c03ce780,30,44),(0x64535ee6ab3365d97c4a,31,43),(0x60b0af05d5faaa7f50800,31,58),(0x414670c6d58912c5c0ad0,32,32),(0x13786d3075622d2fc29b8,32,53),(0x1dec83edca75c0d6dc610,33,57),(0x50103604ece33c331cfe0,33,58),(0xea5f5bfac78f3ebdcf0,35,38),(0x9a09d19bd7eb8d75a4d8,35,40),(0x31c58fabd69ebba98ab8,35,41),(0x1ee7db45ff63aab5eabd8,35,42),(0x22f523e3fb1361a43f8d4,38,51),(0x31fa7efbcfabfd5556ee4,38,54),(0x108ebb08383f86d780ce0,38,57),(0x1984a6c7a6a3ddbfd90730,39,39),(0x8d3435ecf693fcf234f4,40,46),(0x2293ae4cd2a344496e49c,40,51),(0x1c276f677c5bffbed6870,40,57),(0x25460a7a366226583bf4,40,58),(0x1490ef8ff7d05714f5b0,41,43),(0x20a4b19d006c8d1669f4,41,51),(0xdf4ad382d052b1bb7bc8,41,58),(0xe9d1928a12dbdf1fa558,42,58),(0xb6fc36a4b8257d1325f,43,43),(0x99f72d2979981c49be41,43,52),(0xc40b8dfe730c3966a7e6,43,57)]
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
theorem conclusion : AffineWireTree.Solves t99 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N99

namespace W113Vega13.C08.N100
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t100.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xbaa83feb568c8c9dc8,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d02013a020604]⟩,⟨2,0xca79c6423662e6b46,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013a02]⟩,⟨2,0x2c9ba417a32f21c1bc,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x9364de106de1f49eb8,0x1010010000112,[.raw 2 0x1df7fd7 30 0x12c025f3905345f33042b021f2a1e041d041c041a02182c12281101d719]⟩,⟨2,0x326be18b55d76e243a,0x1010010001112,[.raw 2 0x1df7f57 28 0x12c02030432342d332d2e022b0220141c021b021816131211019615]⟩,⟨2,0x91de653754b45fa12,0x112011000011,[.raw 2 0x35f5ff5 6 0x13802013a02]⟩,⟨2,0x16db5ebd6e0448afa,0x1000120110100,[.raw 2 0x1fdf5df 35 0x293360196357d3101962e192c112b01290b260a20321d3c19461803c2190138020304]⟩,⟨2,0x62d7fd651b57bd7b2a,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13a02013802]⟩,⟨2,0x9bdb0a281a39f14e18,0x1000210101100,[.raw 2 0x1ff775f 23 0x1360201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x95740e65e312c4068,0x1001201111001,[.raw 2 0x1f7d57d 8 0x12f020304012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t100.length) := [(0x57788af30535b1ba8a8,1,29),(0x7ee4679a276da6a910,1,38),(0x3c6bbbe46919ae21218,1,55),(0x2d25e1011e4bd316784,1,58),(0xff456cdde9f6e54168,3,15),(0x13c248a89c28a23a100,3,24),(0x7fb51ec94d30cc3aaf4,3,26),(0x14db671847bffb21940,3,27),(0x2000fc3fc0d68f9e9ac,3,30),(0x59bbdc173d3a4927f28,3,31),(0x90c17d9dcd5375ef7a,3,41),(0x14b1f41e76f4dcebfc,6,25),(0x538492e82523a475fd6,6,46),(0xe402ac60fbf56d1650,6,56),(0x3ca8d3d889688587f6,13,51),(0x2c1232e555c5ba2446,14,49),(0x532f2467b997aeb348,17,49),(0x10640049ad2e6437f0c,18,35),(0x52230ce26982f9ef8,18,43),(0x246b635809c33963a0,18,53),(0xa5eca139cedd3c34a,19,43),(0x1086abe692c89174d4,24,25),(0x8decc9152506d4e818,24,54),(0x2dbfd373b7208bea28,25,25),(0x9be8391a55ac124c,25,43),(0x4b315f3efcaa52ed12,25,44),(0x1bc525df09bb8568616,25,51),(0x1e765265e1b7bfe5e2,25,54),(0x4288b19d66c582aec04,26,49),(0xba5a7f16e60eb01720,29,32),(0x428a0580dbbadd1bb54,29,35),(0x1b8ac6d08f8e325e668,29,39),(0x10bdbb724e9235cdcc,29,43),(0x10df03fd68d8e20da92,29,46),(0x1761333bf97dda5b408,29,51),(0xf2f60b46a222873fca,29,52),(0xbed72cacd19633f798,29,53),(0x4083e281104f03a04ee,29,57),(0x210008eaedc789682ce,30,49),(0x17ddc59b410d0980a4a,30,54),(0xbf29598873a4e001a,31,43),(0xe6f04d2ee2eb08ba3e,31,49),(0x27d115c070bfb688f8,32,32),(0x391dcfdaedca59b956,32,39),(0xc14eaab955d1934b8,32,44),(0x7a3ee5eb80f0c4a1e8,32,46),(0x6d5fe45f97b49710be,32,51),(0xc82dbc7fd1374dcdcc,32,57),(0x9bdfc14ea727a9ccf2,33,49),(0x5ef55834e435e06a0a,35,40),(0x146e0788c53600a8d96,35,44),(0x17e33a66c8c0e6f198,36,43),(0x1cdfce0007f2c61ad52,36,51),(0xf363becc933df051a,38,46),(0x260621567b0ce1ee4,39,54),(0x21a01dedc0730f8088,40,51),(0x77d072989318b058c,40,54),(0x1614eb147874183028,41,54),(0xc32cf44ef844e523,43,43),(0x1efd739ff89563f7be,43,44),(0x2bacddcdb29349697e,43,53),(0x22fe4185f46ba1ad6d,43,54),(0x3751c8a924abbd4c8,43,55),(0x59a8d67a46e917d4db,43,57),(0x6703609c06c601b59b6,44,46),(0x13fca71f497cd7cb2c2,44,52),(0xccb61c09d3ed1a08,44,53),(0x21c98ec16ee41b12c4c,44,56),(0x3a61346f7c7bd739b6b,45,49),(0x134d5498efcd99c18e1,46,47),(0x56e0a5a91e55ac55c61,46,51),(0x362a908b6e9c12df19e,46,58),(0x265dcd2c91a6c74ddd2,49,52),(0x2a8d1721c36cf52862,52,54),(0x2657aea6f846905dfa5,52,57),(0x41b5d5d80f3a103f1c0,53,53),(0x6f4d2f82b380ab9c4cf,53,57),(0x1174b411a5c66384a15,54,54),(0x4d494007263661e0e84,54,57),(0xb1f2e8895e570bef83,56,56),(0x3b068f5cf38c72e3781,57,57),(0xc2d3570b907bd982e9,58,58)]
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
theorem conclusion : AffineWireTree.Solves t100 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N100

namespace W113Vega13.C08.N101
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t101.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x24b0e,0x110010000211,[.raw 2 0x35f7ff5 10 0x12d0201390209020306]⟩,⟨2,98990,0x110010001211,[.raw 2 0x35f7f75 10 0x12d0203040139020904]⟩,⟨2,69903,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,46946,0x111021010011,[.raw 2 0x357ddf5 27 0x4638142e012b1220021e0a1d0a1a08190a18140d28035f17013602]⟩,⟨2,0x4783c,0x1010010000112,[.raw 2 0x1df7fd7 29 0x12c023734022b32270221021e161d021c021a02181812141164037319]⟩,⟨2,0x19c7d,0x1000120110100,[.raw 2 0x1fdf5df 38 0x2933903db3601e13501e13103f42e262b012a092912266e1901c818140f09e2190138020304]⟩,⟨2,0x30679,0x1000210101100,[.raw 2 0x1ff775f 26 0x13602012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,37090,0x1201001110001,[.raw 2 0x1f7d5fd 10 0x137022304012e020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t101.length) := [(4939,0,0),(6099,0,1),(5928,0,2),(6759,0,3),(6497,0,4),(6870,0,5),(6329,0,6),(6356,0,7),(6757,0,8),(5611,0,9),(6397,0,10),(7165,0,11),(6864,0,12),(4075,1,1),(7325,1,2),(7074,1,3),(6987,1,4),(7381,1,5),(6274,1,6),(6328,1,7),(7404,1,8),(7203,1,9),(6080,1,10),(7622,1,11),(7348,1,12),(0x18e88b,1,13),(0x4db09,1,24),(9602,1,38),(0x165e92,1,55),(4207,2,2),(7045,2,3),(6325,2,4),(5740,2,5),(7433,2,6),(7416,2,7),(5765,2,8),(7343,2,9),(7269,2,10),(7337,2,11),(8210,2,12),(3458,3,3),(6791,3,4),(6905,3,5),(6938,3,6),(6867,3,7),(6959,3,8),(6964,3,9),(6907,3,10),(6937,3,11),(6905,3,12),(0x1c40b,3,15),(0xd2360,3,21),(52284,3,28),(90485,3,29),(0x50540,3,32),(0x404477,3,39),(0x29c1c,3,41),(0x513034,3,45),(0x105ae0,3,48),(0x346c78,3,49),(0x31ccb4,3,51),(4609,4,4),(7328,4,5),(6470,4,6),(6841,4,7),(7221,4,8),(7324,4,9),(6582,4,10),(6462,4,11),(6301,4,12),(4264,5,5),(6152,5,6),(6191,5,7),(8519,5,8),(6834,5,9),(6264,5,10),(6798,5,11),(5690,5,12),(3940,6,6),(7757,6,7),(6205,6,8),(7222,6,9),(7920,6,10),(6540,6,11),(7159,6,12),(3858,7,7),(6212,7,8),(7223,7,9),(7825,7,10),(6319,7,11),(6976,7,12),(4287,8,8),(6857,8,9),(6319,8,10),(6859,8,11),(5717,8,12),(3797,9,9),(7152,9,10),(6810,9,11),(7045,9,12),(4021,10,10),(6292,10,11),(6847,10,12),(3835,11,11),(7543,11,12),(4145,12,12),(0x3029b3,12,35),(0x1ac6e,13,35),(0x4c89b,13,51),(20645,13,53),(0x2486f,17,49),(2615,18,43),(4474,22,43),(2247,23,43),(2028,24,43),(0x4eb78,24,49),(73615,24,53),(0x18acd,24,54),(56824,24,57),(0x36c2d,25,50),(0x23e11,25,51),(0xbe503,25,54),(0x18b98,25,57),(0xcf64d,26,49),(72508,29,32),(0x243407,29,35),(13400,29,43),(0x1bc56e,29,46),(0x13a0f0,29,51),(0x397e3,29,53),(0x8b1af,29,54),(2212,31,43),(0x26817,32,35),(0x2e107,32,46),(0x15ac85,35,36),(82156,35,40),(0x1a9c09,35,46),(0x1844c3,35,49),(0xa901e,35,53),(0x229009,35,56),(43298,38,54),(993,40,43),(17614,40,51),(4685,40,54),(2489,43,43),(5270,43,45),(1228,43,50),(64417,43,54),(27157,43,55),(20081,43,56),(0x24f25f,44,46),(0x2b7f7,44,52),(0x1ea1de,44,56),(0x32b813,45,49),(0x1f504,45,56),(0xe3d23,46,49),(0x12910d,46,50),(0xdf573,46,51),(0x17fcf4,46,54),(0x97cfd,46,57),(0x2165c2,49,51),(0x59f38,49,52),(0x71b27,49,54),(0x290c25,49,57),(1673,50,56),(0xa50d3,51,56),(0x17bf01,54,54),(0x60da2,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(42161,![2,1,-2,0,-2,2,-2,-3,0,-2,-1,4,1]),(50173,![2,-2,-4,0,-2,4,0,3,-2,4,-1,-2,-2]),(1145,![40,5,3,0,-30,-7,-11,-16,-7,-19,-16,21,18]),(271,![26,-40,-26,0,-29,8,18,16,8,-17,28,-22,-27]),(73109,![1,1,-3,0,1,4,-2,-2,4,-1,-2,0,-3]),(63,![7,14,-30,0,13,40,-25,-23,40,-6,-23,2,-27])]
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
theorem conclusion : AffineWireTree.Solves t101 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N101

namespace W113Vega13.C08.N102
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t102.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,3371,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0206040138020904]⟩,⟨2,49401,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,0x40e7c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13802012d0209020606]⟩,⟨2,0x277cc,0x110010000211,[.raw 2 0x35f7ff5 10 0x12d0201380209020606]⟩,⟨2,0x30a8a,0x1010010001112,[.raw 2 0x1df7f57 28 0x12c02030432342d332d2e022b0220141c021b021816131211019615]⟩,⟨2,0x30fd1,0x1000210101100,[.raw 2 0x1ff775f 23 0x1360201290a21201d051c051b051a05140511050d6913]⟩,⟨2,57617,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913013602]⟩,⟨2,5852,0x1101001211001,[.raw 2 0x177dd7d 17 0x137022302030601330131012e01270209]⟩,⟨2,56204,0x1201001111001,[.raw 2 0x1f7d57d 10 0x1370223020306012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t102.length) := [(5218,0,0),(11540,0,1),(11413,0,2),(11212,0,3),(10436,0,4),(11276,0,5),(11382,0,6),(11276,0,7),(11293,0,8),(11404,0,9),(11302,0,10),(11344,0,11),(11314,0,12),(5488,1,1),(11055,1,2),(11057,1,3),(11545,1,4),(11046,1,5),(10978,1,6),(11079,1,7),(11036,1,8),(11000,1,9),(11040,1,10),(11022,1,11),(11079,1,12),(0xafb13,1,13),(0xaa721,1,14),(0x114f13,1,29),(4029,1,40),(0x4f7ec,1,44),(0x123385,1,55),(5524,2,2),(11139,2,3),(11395,2,4),(11103,2,5),(11023,2,6),(11099,2,7),(11078,2,8),(11025,2,9),(11091,2,10),(11105,2,11),(11107,2,12),(5599,3,3),(11228,3,4),(11142,3,5),(11120,3,6),(11152,3,7),(11143,3,8),(11102,3,9),(11154,3,10),(11150,3,11),(11136,3,12),(0x4dd9c,3,15),(0x1d16e,3,20),(0x1fef2a,3,21),(0x491dc,3,24),(0x188cb4,3,27),(0x1bc242,3,36),(0x1884a9,3,37),(41960,3,38),(0x3fb6ae,3,39),(2618,3,41),(0x4a981,3,43),(0x3c530b,3,46),(0x1c3329,3,51),(5233,4,4),(11284,4,5),(11430,4,6),(11282,4,7),(11317,4,8),(11390,4,9),(11338,4,10),(11320,4,11),(11278,4,12),(5571,5,5),(11126,5,6),(11133,5,7),(11145,5,8),(11126,5,9),(11123,5,10),(11097,5,11),(11117,5,12),(5530,6,6),(11116,6,7),(11103,6,8),(0x86a84,6,9),(11048,6,10),(11110,6,11),(11122,6,12),(49489,6,46),(0x4937bf,6,49),(0x1105a2,6,52),(5561,7,7),(11140,7,8),(11114,7,9),(11128,7,10),(11116,7,11),(11118,7,12),(5565,8,8),(11105,8,9),(11120,8,10),(11112,8,11),(11124,8,12),(5501,9,9),(11080,9,10),(11128,9,11),(11122,9,12),(0x271870,9,49),(0x529aa,9,52),(5550,10,10),(11098,10,11),(11130,10,12),(5548,11,11),(11118,11,12),(5553,12,12),(0xc1127,13,35),(0x29498,13,51),(0x1a46f7,16,35),(84660,20,52),(50195,23,52),(0x192c0,24,25),(0x50397,24,49),(0x9cc8c,24,54),(0x1bb58,25,29),(1500,25,43),(0x4dc6b,25,49),(54199,25,51),(0x3b883,25,52),(0xc4ef3,25,54),(0xd115d,25,56),(51804,26,29),(0x2a55f,26,49),(0x1abc14,29,35),(20713,29,43),(0x45661,29,45),(0x223840,29,46),(0x22c99b,29,51),(0xca182,29,52),(0x815ab,29,56),(0x3475c,32,46),(0x91ecd,32,54),(0x10a738,34,35),(17949,34,43),(0x2d222,35,46),(0x3ebd5,35,49),(0xeba3d,35,54),(0x226390,35,56),(25117,38,51),(1396,40,43),(25108,40,56),(1134,43,43),(13457,43,49),(60840,43,54),(0x1111fe,44,44),(0x14d021,44,46),(0x225baf,44,52),(33923,44,53),(0x1ef6f6,45,49),(0x50056,45,53),(0x184226,46,49),(0x91fdc,46,50),(0x9376c,46,51),(0x39bf74,46,54),(0xcfce2,46,56),(0x3129d7,49,51),(0x11ba07,51,52),(0x117e1a,52,52),(0xda15c,52,54),(61854,52,55),(0x8933c,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(400,![8,5,-34,0,15,11,-25,-2,-4,-40,-11,27,9]),(24763,![3,1,2,0,-4,0,-3,-4,-1,2,-1,3,2])]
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
theorem conclusion : AffineWireTree.Solves t102 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N102

namespace W113Vega13.C08.N104
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t104.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xf3addba32e05e46c0,0x1010010000112,[.raw 2 0x1df7fd7 27 0x12c02053605353734022b3c270221161d021a1a12181150037317]⟩,⟨2,0x45cf98adad76eaaf4,0x1010010001112,[.raw 2 0x1df7f57 28 0x12c02030432342d332d2e022b0220141c021b021816131211019615]⟩,⟨2,0x3dcc2fd5a4b2143a8,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x132e12c9d0dcdf4be0,0x110021001011,[.raw 2 0x35fdf75 33 0x13602193401e131322f01e12e0f2b0d2a0726501d461902c01850110a0e06a019]⟩,⟨2,0x3a09e17c3d6e597b0,0x1001120110100,[.raw 2 0x1f5f5df 33 0x193401e131322f01e12e0f2b0d2a0726501d461902c01850110a0e06a019013602]⟩,⟨2,0x136284079ab675704,0x121101011001,[.raw 2 0x375dd7d 31 0x19367d35643201280426322414210a20501d3212320c01960302f719013102]⟩,⟨2,0xd68480f2eea628ac,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,0x3e26f5159b4ca0b8c,0x1020010100110,[.raw 2 0x1ff77d7 31 0x1310219367d35643201280426322414210a20501d3212320c01960302f719]⟩,⟨2,0x18a78b49840ea7ff8,0x1010010201110,[.raw 2 0x1df7f57 28 0x13102030432342d332d2e022b0220141c021b021816131211019615]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t104.length) := [(0x25694d056451a688940,1,12),(0x36fed532fa68f1b968,1,13),(0x45eb4eec7aca6c0870,1,29),(0xe1a10f302ecb5a48,1,38),(0x2368d61334151746c,1,40),(0xbd1213f2608747730,2,29),(0x43e9e0a122f03df848,2,49),(0xae48ce7fb147ae4f0,3,13),(0xb07683138de8dd828,3,38),(0x1c84d87915cda0d8c,3,43),(0x78be2d289376ab6d14,3,46),(0x3268e19ab70110a14c,3,52),(0x23ab45883efb70e370,6,29),(0xdc6d45dc2018ec53ac,6,44),(0x1d6fc550c5d472f050,6,48),(0x537ad2d23d7747b6c,12,43),(0x5916722e97125a17c,12,46),(0x19dc6b6a80327aaed0,12,51),(0xdb769698e38d0c5c4,12,52),(0x45f47a9a124d7561c,14,54),(0x4368d1fc2299f5790,17,35),(0x17d6a07cb29a4ecaac,17,44),(0x7d9712c2b66e23172,17,49),(0x12cee8016067a79d0,17,53),(0x191f76a62f5a671a40,17,54),(0x21233f58be57898978,18,34),(0xb3c95483cf0209b60,18,52),(0xe8b478f9a8040b4ac,18,54),(0x8bfe6d0a793033e30,20,24),(0x470b8adef2914b58,20,25),(0x795e2a0a5e88b140,20,43),(0x309d125b46d4329e60,20,46),(0xea2211af8b2810d0c,20,53),(0x67fc87adc5710fb38,22,53),(0x11971fb14fd473580,24,43),(0x1eb9049c41726f76c0,24,51),(0x25c37a16644687150,25,29),(0x172e958c338e9a7c10,25,34),(0x565750ec7c7353b08,25,36),(0x1de3540eaf6373fbb0,25,44),(0x1d2a43fd5967163a2,25,46),(0x1250e2775ceac15148,25,51),(0x23529a562f1db04c96,26,49),(0x5827bd6a563690694,26,53),(0x1d47207bdd414bb6a2,27,49),(0x78e9df044a43b2878,29,32),(0x10e4242655dd3e1558,29,33),(0x1510919f43d7aabb00,29,35),(0xefe5f9b1bde4ad2ae,29,46),(0x1d0151a6c24f01de98,29,51),(0x39df1c267a346a6e90,29,52),(0xeebb655b20c770ec4,29,53),(0x9819d974cfeabd3fc,30,49),(0x10f80cd630b19c620,32,32),(0x8b808c708e37b8cf8,32,35),(0x45117d0e79f4a01b8,32,45),(0x1534efe2d9c2656068,32,49),(0x740e92f1595185384,32,53),(0x1c65aa29155633e74c,32,54),(0x1701066e0069a8f32c,33,46),(0x888e6df1c3076398e,33,49),(0x90be9b6444fa8cf30,34,34),(0x3bfdb820c96b336ed0,34,36),(0x2070c9afa1dc09578,36,43),(0x8f9e447d18c19118a,36,46),(0x21baef4b9803ea1dcc,36,51),(0x4af0aa2b2c9d23908,36,52),(0x3622a2f65c65a944cc,39,49),(0x215811a5f3bd3f93a,40,51),(0x2d4a6340b294f3da1,43,46),(0x10edc34cd79d0d254,43,53),(0x6c9e3164d5d8b19032,44,45),(0x163783159fba78a2fe,44,46),(0x2cd5344534c49bf72,45,54),(0x134f5d10fbbff262fb,46,47),(0x129407219b41d69eed,46,53),(0x4cb0207d8cb817824,47,51),(0x21b631d585556b3c3,49,50),(0x2adb5d1a9c08ef3c43,49,51),(0x3d54c905cf8f18b8a1,49,52),(0x5b4134077062eefc3c,52,54),(0x1bb14e1c1777d0c12a,53,53),(0x1d4c0614e5de51b182,54,54)]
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
theorem conclusion : AffineWireTree.Solves t104 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N104

namespace W113Vega13.C08.N107
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t107.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x460d7b575fbe6fd06b5038,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x333736c3244253114cb63c,0x110010000211,[.raw 2 0x35f7ff5 23 0x12d02373819361e31052f012b32240221021822113c13]⟩,⟨2,0x1e32ff095accd4ef38b07c,0x110010001211,[.raw 2 0x35f7f75 10 0x12d0203040136020604]⟩,⟨2,0x8889d40193a5e1abfe3cac,0x1010010000211,[.raw 2 0x1df7ff5 29 0x12c0214380a360f34142e012b0a270a230420021d1611140314012819]⟩,⟨2,0x2ef71d4a6b3c514e9aa11c,0x1010010000112,[.raw 2 0x1df7fd7 27 0x12c0205353734022b37270221021e161d021a1a1216115a037317]⟩,⟨2,0x2c3cd8c958ccd07d56f29c,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,0x4ddae6551de9f6bcf8d418,0x110120001110,[.raw 2 0x35dff57 33 0x12e02030401963701af34019631192c0e2b09265a1946170a150a123c1104bf17]⟩,⟨2,0x2c869bfb1d6888a82fb22c,0x110011001211,[.raw 2 0x35f5f75 10 0x12d0206020306013602]⟩,⟨2,0x607f43d0c2e426c1fa9104,0x11011001012,[.raw 2 0x3d75f77 29 0x138020a3605340a310530052e0a2d052c012b0a240812061104101919]⟩,⟨2,0x37e435fccddb09aa6a7b0,0x110110000210,[.raw 2 0x35d7ff7 25 0x12e021e381933372c012b32230220021a0212201128033715]⟩,⟨2,0x54de1c41935b9ff8d25d44,0x1010010200110,[.raw 2 0x1df7fd7 27 0x1310205353734022b37270221021e161d021a1a1216115a037317]⟩,⟨2,0x98ceeeace12f34b96fad4,0x1010010201110,[.raw 2 0x1df7f57 28 0x13102030432342d332d2e022b0220141c021b021816131211019615]⟩,⟨2,0x3e4ef3d6d756e4cf055494,0x1020010100110,[.raw 2 0x1ff77d7 25 0x131020a370f3505320a2e02210420041d081202110a031e15]⟩,⟨2,0x38e501e734b2eb2a929b78,0x1002100110100,[.raw 2 0x1fdf5df 8 0x136020138020b04]⟩,⟨2,0xa23565beb2edef100d164,0x1201110001,[.raw 2 0x3f7d5fd 10 0x13302012e020c020306]⟩,⟨2,0x285e2fa0f9b73760ada8dc,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x12f02012e020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t107.length) := [(0x2afb82e30749c68dd8df818,1,13),(0x99960c6f0984318687ef38,1,14),(0x2d78abae17a1ad35bf33f8,1,38),(0x6cdf5a77f4bc53f1c98370,3,40),(0x1a0e2c9ab125d179233de8,13,17),(0x2d9354260261ee996a4880,13,26),(0x3ec8252d292b3bd0e07a18,13,33),(0x13472e966917d7567a26028,13,35),(0x3f117d1b0661b0fc7cddc,13,43),(0x3d26acc174f4e99185878c,13,48),(0xb1306d96b459cd34533a04,13,54),(0x24c91badd7332170d1abc,14,43),(0x4c3efb5a2e05c7c5fc84f0,14,44),(0x323524d01111def5c5e9e8,14,45),(0x2cc91bc9cb7c8c3e9ecfbc,16,52),(0xa084be974a9e463884f598,17,17),(0x4ecc7e65afa42e618f9bb0,17,29),(0xb163580c09d333979ecee4,17,46),(0xa1713d250c6ebc5f6f960c,18,52),(0xfd819656f18f952a3333a0,19,44),(0xd25b93551909cde2b09fc,20,43),(0x2346d2515ccd5a4163cd648,20,46),(0x20aafad97c76185ac2ffd8,20,52),(0x20216ca5c46734cd60ca58,23,36),(0x733cc7157b1c6bdf80cab8,24,24),(0x56b387c5d57e12fc1b8c98,24,32),(0x50a5ac03e19e4388732fe8,25,29),(0xc416fc645dc07f9fd290,25,32),(0x1cccf313359dcd0b7bfe08,25,33),(0x402fbab9a969abbb8b20f0,25,44),(0xbcd5b1457098b5e7c3160,25,49),(0xe6bd22417b08f332393c9c,25,54),(0x7b02e4379e7f248ae43f20,25,55),(0x61e9278211e7513772490,26,46),(0x23f365f33f4b940d91b6b9c,26,49),(0xb2437ecaa3ae47afe7ddc,27,49),(0x99396ffdde90986e779d70,28,46),(0x3655d2e5a0629a90db3108,29,30),(0xd41f74603f414ffc97438,29,31),(0x4229409a9d307b447a15b0,29,32),(0x6b7884b17d01dda136d90,29,43),(0xbf8d6f149cfe9d5ad93a8c,29,46),(0xdea217453420218b731b88,29,52),(0xbd81127bd89f4b6ac292a,30,43),(0x1d88403c2c9da48625c2268,30,49),(0x6d58e3fe02e8a5de9822b4,30,53),(0xc9cd0dca3426e9a0c900,30,54),(0x508e2e816d7b452647f1ac,30,55),(0x11d771a3f423d00a05154,31,43),(0xb292c0286c21c07f269570,31,44),(0xa9c7116be8db3206c43de0,31,49),(0x5bb56e5893a11aeb1e3a80,32,32),(0xcdc6ab92069ef6b8c4a00,33,33),(0x21c3ea550a902abafb286f4,33,46),(0x12255153c20db0a51a1178,36,40),(0x3f9175e2b94d8860753,38,43),(0x19ffb4ee2ee38110638976,38,46),(0x2bd26ed679b23848c2f76e,38,49),(0xb9ecd4b93b8acc6ff8fb6,38,54),(0x4029db85feeb4812fd35c6,38,56),(0x189e6b230cf7d182f76b2,40,43),(0x3037a1e00d13d5b39a1ee,40,51),(0xcf9721d83bf4322db0ac2,40,52),(0x7c2bfb5e54147be53e26c,40,56),(0x90b3a9cdbd4e26a6be13,41,43),(0x138d71c69d6accaa2ecd60,41,54),(0x776e6276f2cbcf061aaf6,42,44),(0xbf93ead8615408df52fbc,42,46),(0x1c819d0b59056a5200579c,42,49),(0x3c13886dc668a65e49a7e5,43,44),(0xa01fdb26aa6265b58adb0,43,46),(0x1ac6b968a493b6e64a18dd,43,53),(0x116b638d1ca08423e4290c,43,56),(0xb0d84e07462c5c0b356598,44,52),(0x23a706fb4ab7eae3b788e0,52,54),(0x299a9049ce9aeb0deebbd5c,56,56)]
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
theorem conclusion : AffineWireTree.Solves t107 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N107

namespace W113Vega13.C08.N108
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t108.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2e7ba,0x110010000211,[.raw 2 0x35f7ff5 10 0x12d0201360206020306]⟩,⟨2,66139,0x110010001211,[.raw 2 0x35f7f75 10 0x12d0203040136020604]⟩,⟨2,0x3f464,0x1010010000112,[.raw 2 0x1df7fd7 27 0x12c0205353734022b37270221021e161d021a1a1216115a037317]⟩,⟨2,43011,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,82094,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,25809,0x2011011000011,[.raw 2 0x3d75ff5 8 0x137020138020304]⟩,⟨2,32581,0x2011011001011,[.raw 2 0x3d75f75 8 0x137020304013802]⟩,⟨2,67498,0x1021011000011,[.raw 2 0x1f75ff5 23 0x13702053805360535052d0a220620021d021014031413]⟩,⟨2,43700,0x120100110100,[.raw 2 0x37df5df 31 0x14380a360a3505340a310a2e052d052c14220c20061d021c2d190137020304]⟩,⟨2,54838,0x110120001110,[.raw 2 0x35dff57 33 0x12e02030401963701af34019631192c0e2b09265a1946170a150a123c1104bf17]⟩,⟨2,53538,0x1020010100110,[.raw 2 0x1ff77d7 25 0x131020a370f3505320a2e02210420041d081202110a031e15]⟩,⟨2,44693,0x1020010101110,[.raw 2 0x1ff7757 25 0x1310203040a380a370a35053405320a240220061d02111413]⟩,⟨2,30593,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x12f02012e020304]⟩,⟨2,5940,0x1001021111001,[.raw 2 0x1f7d57d 26 0x19371934192c022b02263223141914170a1101c8037d15012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t108.length) := [(2414,0,0),(6602,0,1),(6673,0,2),(6443,0,3),(5561,0,4),(8232,0,5),(6708,0,6),(6122,0,7),(6914,0,8),(5870,0,9),(6724,0,10),(6115,0,11),(6704,0,12),(3137,1,1),(6137,1,2),(6389,1,3),(6595,1,4),(6290,1,5),(6392,1,6),(6452,1,7),(6448,1,8),(6378,1,9),(6392,1,10),(6257,1,11),(6146,1,12),(0x260f8e,1,13),(0xa4ede,1,32),(0x194a7,1,40),(0xaa91f,1,52),(7750,1,55),(2529,2,2),(6352,2,3),(7025,2,4),(6165,2,5),(6939,2,6),(7084,2,7),(7106,2,8),(6459,2,9),(6772,2,10),(5509,2,11),(4856,2,12),(0x55d6e,2,29),(0xf200d,2,49),(0x77a99,2,55),(3189,3,3),(6433,3,4),(6349,3,5),(6381,3,6),(6378,3,7),(6356,3,8),(6413,3,9),(6362,3,10),(6351,3,11),(6368,3,12),(0xe72d4,3,15),(0x1eea68,3,21),(0x22d02,3,22),(0xb0bae,3,24),(0xed36a,3,29),(0x1e178a,3,39),(0x219fd,3,43),(0x25f101,3,44),(0xa9bb9f,3,49),(2904,4,4),(6894,4,5),(6507,4,6),(6202,4,7),(6363,4,8),(6331,4,9),(6465,4,10),(6626,4,11),(6926,4,12),(2023,5,5),(5712,5,6),(6765,5,7),(5771,5,8),(7106,5,9),(5909,5,10),(7130,5,11),(6375,5,12),(3094,6,6),(6246,6,7),(5864,6,8),(6592,6,9),(6150,6,10),(6777,6,11),(6806,6,12),(87979,6,29),(0x3e55a4,6,49),(0x7721b,6,53),(2964,7,7),(5997,7,8),(6234,7,9),(6215,7,10),(6620,7,11),(7104,7,12),(2827,8,8),(6540,8,9),(5972,8,10),(7093,8,11),(7263,8,12),(3070,9,9),(6520,9,10),(6103,9,11),(6368,9,12),(3078,10,10),(6711,10,11),(6787,10,12),(2807,11,11),(5516,11,12),(2411,12,12),(0x60596,12,46),(0x39e2d,13,44),(0x91b59,13,51),(9063,16,43),(0x5fa80,17,53),(0x326d8,20,25),(0x118873,20,46),(0x6ee9e,25,44),(0x9b9d7,25,54),(72717,29,32),(0x72f1a,29,35),(0x28cdf,29,45),(0x2335b,29,46),(0x4dcbd,29,51),(0x5c439,29,52),(48323,29,53),(0x5d177,32,46),(0x55794,32,49),(0x52ac6,32,53),(0xf9940,33,46),(49498,34,43),(0x1e6485,35,44),(0xcf2d4,35,45),(0x17dbbf,35,46),(0xe9aaa,35,48),(32170,35,49),(43667,36,43),(0xc6d12,36,51),(0x1a7220,36,52),(0x17e7ef,36,53),(1890,43,43),(22184,43,44),(15313,43,46),(0x1c7f4,43,49),(7825,43,53),(0x3ff20c,44,46),(0x1f82e6,44,55),(0x62912,45,55),(0x51baf,46,47),(0x884f1,46,49),(0x17c483,46,54),(0x130e68,49,49),(0x2ea402,49,52),(0x364ff2,49,54),(0x36406,50,53),(0x8b9c2,51,55),(0x57a66,52,52),(0x12f912,52,53),(0xe1f01,53,53),(0x8c35f,53,55),(57365,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(98939,![3,0,-3,0,-2,2,-4,-1,2,-1,-1,2,1]),(43,![25,1,-33,0,-17,22,-40,-5,19,-14,-10,16,13]),(850,![23,4,36,0,-5,-38,-22,-13,-34,12,-18,35,40]),(36561,![3,1,0,0,-1,1,3,-1,-3,-4,2,1,-2]),(854,![1,3,0,0,0,-2,1,2,2,-3,-2,-4,4]),(444,![31,-4,-25,0,14,-40,-1,19,4,13,0,-1,-25])]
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
theorem conclusion : AffineWireTree.Solves t108 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N108

namespace W113Vega13.C08.N109
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t109.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1c9d5,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,13331,0x1011011000211,[.raw 2 0x1d75ff5 10 0x12c0209020606013702]⟩,⟨2,98849,0x1010010000112,[.raw 2 0x1df7fd7 29 0x12c0214370f3514341433053202210c1e0c1d081a181202111e035a19]⟩,⟨2,98096,0x110010000211,[.raw 2 0x35f7ff5 10 0x12d0201360206020306]⟩,⟨2,0x2fd6f,0x110010001211,[.raw 2 0x35f7f75 10 0x12d0203040136020604]⟩,⟨2,30309,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12c0209040137020604]⟩,⟨2,30131,0x110011001211,[.raw 2 0x35f5f75 10 0x12d0206020306013602]⟩,⟨2,11858,0x1011011020011,[.raw 2 0x1d75ff5 25 0x5350531052c041d02190218020d0a0c14060a030f15013702]⟩,⟨2,0x1a9e0,0x100100121100,[.raw 2 0x37df75f 25 0x1370205350531052c041d02190218020d0a0c14060a030f15]⟩,⟨2,28307,0x110120001110,[.raw 2 0x35dff57 32 0x12e020304193532341931192f192c022b02261e190a170a11320c3206019619]⟩,⟨2,0x1e90e,0x1020010100110,[.raw 2 0x1ff77d7 23 0x131020a350532052e0220041d04120a0c0a060a031413]⟩,⟨2,7624,0x121101011001,[.raw 2 0x375dd7d 23 0xa350532052e0220041d04120a0c0a060a031413013102]⟩,⟨2,58456,0x1010010200110,[.raw 2 0x1df7fd7 29 0x1310214370f3514341433053202210c1e0c1d081a181202111e035a19]⟩,⟨2,15876,0x1010010201110,[.raw 2 0x1df7f57 34 0x13102030403db3703db3403db330e2b052a0e26641d5a1c5a1b01e61332120cf217]⟩,⟨2,59784,0x1001021110001,[.raw 2 0x1f7d5fd 32 0x193532341931192f192c022b02261e190a170a11320c3206019619012e020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t109.length) := [(4507,0,0),(9972,0,1),(9826,0,2),(9888,0,3),(10872,0,4),(8991,0,5),(10544,0,6),(10540,0,7),(10572,0,8),(9869,0,9),(9985,0,10),(9341,0,11),(10979,0,12),(4920,1,1),(9972,1,2),(9986,1,3),(9952,1,4),(9806,1,5),(9984,1,6),(9882,1,7),(9810,1,8),(9923,1,9),(9992,1,10),(9986,1,11),(0x5da713,1,12),(0x146743,1,13),(0x8ded8,1,37),(51816,1,40),(0x1a9d3c,1,46),(5072,2,2),(0x24d989,2,3),(10052,2,4),(10290,2,5),(10142,2,6),(9849,2,7),(9766,2,8),(10050,2,9),(9961,2,10),(9778,2,11),(9252,2,12),(0x21d1f0,2,49),(4967,3,3),(9925,3,4),(9944,3,5),(9914,3,6),(9930,3,7),(9926,3,8),(9935,3,9),(9907,3,10),(9921,3,11),(9942,3,12),(0x490f2,3,13),(0x33867,3,21),(0x2f4c3,3,24),(0x19515f,3,27),(46871,3,38),(0x201b4,3,43),(0x77ea74,3,44),(0x376656,3,46),(0x7991b,3,54),(4478,4,4),(10939,4,5),(9230,4,6),(9152,4,7),(9112,4,8),(9905,4,9),(9971,4,10),(10705,4,11),(8853,4,12),(4323,5,5),(10539,5,6),(10535,5,7),(10474,5,8),(10044,5,9),(9857,5,10),(9373,5,11),(11120,5,12),(4976,6,6),(9166,6,7),(8832,6,8),(9947,6,9),(10387,6,10),(10749,6,11),(9045,6,12),(0xb7f8e,6,29),(0x8eb48,6,49),(0x80791,6,52),(4572,7,7),(9175,7,8),(10133,7,9),(10070,7,10),(10886,7,11),(9459,7,12),(4633,8,8),(10254,8,9),(9941,8,10),(10934,8,11),(9788,8,12),(5020,9,9),(9675,9,10),(9613,9,11),(9778,9,12),(5007,10,10),(9691,10,11),(9811,10,12),(4415,11,11),(10465,11,12),(4531,12,12),(0x850e6,13,44),(0x85ed3,13,51),(54868,18,53),(78533,20,25),(93893,20,53),(37910,22,46),(0x18ac6,23,53),(0x87af8,24,49),(14848,25,29),(31741,25,39),(0x5c5da,25,44),(47206,25,48),(0x2ddd0,25,51),(0x54738,25,54),(0x19757,26,49),(31847,28,53),(7442,29,43),(0x7ecfa,29,44),(0x8b65e,29,45),(0x21e29,29,46),(0x1f0e6,29,52),(58194,29,53),(22905,29,55),(0x2a109,31,49),(0x3e86e,31,53),(0x2a0e5,32,49),(0x29ad4,33,46),(65408,33,49),(0x1d255,34,53),(0xb820e,35,46),(0xd91d1,36,44),(0x5c1c0,36,53),(0x2bcbb,39,49),(15876,40,53),(50131,43,44),(0x279aaa,44,46),(0x2bf5a1,44,49),(0x288da0,44,52),(0xe70e0,46,48),(0x1074e1,46,50),(0xbfb4b,46,51),(0x246c42,46,54),(45454,48,52),(0x29111,49,55),(0x1b33f,51,52),(0x4e0b3,51,53),(21628,52,53),(0x559ea,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(458,![33,2,-40,0,-25,16,-18,11,24,-25,-9,-4,4]),(586,![18,0,6,0,9,9,15,-14,-25,-40,10,8,-26]),(85193,![3,0,2,0,0,-3,-4,-3,-1,-1,-1,2,4]),(147,![27,2,21,0,3,-29,-40,-30,-13,-9,-12,20,36]),(43684,![4,0,-1,0,-4,4,-3,-2,-2,-1,0,3,-3]),(45,![40,1,-13,0,-40,39,-29,-24,-21,-6,1,27,-33]),(6,![8,8,-3,0,-6,-7,40,0,-17,-14,24,1,-9]),(526,![19,6,-31,0,-9,17,8,29,40,-29,-14,-33,-10]),(524,![40,-13,23,0,-16,-33,-6,4,-5,-21,-16,-1,27])]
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
theorem conclusion : AffineWireTree.Solves t109 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N109

namespace W113Vega13.C08.N113
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t113.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x361a47cf22ecf4448de3692,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x8fd42e9e262f1d997dc2c62,0x110010001211,[.raw 2 0x35f7f75 19 0x12d0203040535052c021d0219021804110a0d]⟩,⟨2,0x70e3b9abf37fd862e4b92ce,0x110120001110,[.raw 2 0x35dff57 21 0x12e02030405360535041902180212020d0a030a0f]⟩,⟨2,0x2e45ae39bf10d02e4515d64,0x1010010000112,[.raw 2 0x1df7fd7 10 0x12c020133020b020306]⟩,⟨2,0x3c319013d8dba3d3f93323e,0x1000110121100,[.raw 2 0x1fd775f 23 0x53705360531142402190618021114030f110137020904]⟩,⟨2,0xc620b7bd0ad527963cff06,0x121101011001,[.raw 2 0x375dd7d 19 0x5360535041d02180212020d1e030a0f013102]⟩,⟨2,0x239b2e10016e995111ca72,0x101101110002,[.raw 2 0x375d5ff 10 0x133020b04012c020304]⟩,⟨2,0x13e1d36c8d74da4412379de,0x101101111002,[.raw 2 0x375d57f 10 0x133020b020306012c02]⟩,⟨2,0x15e44bf2d85358425f239ca,0x1001110120100,[.raw 2 0x1f577df 37 0x1936193501963101962e0b2b0a2a06263c1d3c19028418141332110a0e04f11b0137020304]⟩,⟨2,0x13fbaabb11acb5ca46cf784,0x1020010100110,[.raw 2 0x1ff77d7 19 0x1310205360535041d02180212020d1e030a0f]⟩,⟨2,0x1167180eca5afe6db024fbe,0x101101210001,[.raw 2 0x375ddfd 10 0x133020b040131020304]⟩,⟨2,0x22ec3f4fd66a38fd5d23312,0x101101211001,[.raw 2 0x375dd7d 10 0x133020b020306013102]⟩,⟨2,0x18a952388d51158799219ec,0x120001011011,[.raw 2 0x37fdd75 27 0x137020304053605350531052c0525021d0418021402120a090f15]⟩,⟨2,0x2c4588ac109144964879868,0x110001021011,[.raw 2 0x35fdf75 37 0x1370203041936193501963101962e0b2b0a2a06263c1d3c19028418141332110a0e04f11b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t113.length) := [(0x9b0d72ff83a18d8544239b4,1,16),(0x21aacd5115c03286e66ae22,1,40),(0xf475a59c847a3c3f66e80f2,3,38),(0x8eeef034d483951740f2034,3,41),(0x52ed68faf363ea75d76d82,3,42),(0xc317bd39fe76e9c3f15f62c,3,43),(0x38bf3a40adda2ae2693c6b0,6,24),(0x3f12bcc23180b34541fed3c,9,13),(0x345895026fd0d86401c47a0,9,14),(0x1cae9175d2a380008e37242,9,40),(0x398a612a28d4e60369a42c8,13,25),(0x626576fa023d83ee635999a,13,53),(0x9379a2cd8bd73738f3fd5cc,13,55),(0x3d49dbeb44c637194b89720,14,14),(0x14b15ac749e6471aa6e5dec,14,24),(0x923611d5927a0f4294f6700,14,25),(0xf1fb18da6ffc5f7f8c4020,14,26),(0x3dc9a95de185a2a39fd68c,14,35),(0x1a2c4a8137e86c3200e23d0,14,49),(0xfd71b51734bff7f7c81854,16,17),(0xdad8d13ae003e3bb7d8c40e,16,45),(0x6eaba97a8d848b873ba24c4,17,17),(0x17f956680f51f1208ae09300,17,46),(0x5337529c3fa606cdbfa6318,17,49),(0xac79b330ff807bdb01799cc,17,52),(0x1cb693bc8a16bdb5e02f676,17,54),(0x1f6641f238160ad4bc6736,17,55),(0x22659d3f670ac7bd83f9b30,18,18),(0x3ddc3722330a83080e9aad4,18,19),(0x9064692fb53dcc963eaf024,18,34),(0x452bf63e9cfed3a4923afec,19,35),(0x1ffc4cb9466fd5b8592607ea,19,55),(0x476d658863fc982f060b95c,20,45),(0x3415a344b33ecce0652a37e,21,54),(0xc999410ea40516a38e6bb30,21,55),(0xbcdf4526c2d87493f629124,22,35),(0xb86102805c91d906d78529a,23,54),(0x131b34043abf2912d3dcacc,24,24),(0x1736d808fa792d6332389f40,24,25),(0x40174891b682e36a700abe,24,38),(0x5715510fa9cf4aa2f0c8ee6,24,46),(0x95ccfbcfcce047fd3306b4a,24,53),(0xdc0627f3eac56fcf7ade40,24,54),(0x67d77f83435c4986ec80360,25,25),(0x403665e3a04c1a95ef4050,25,29),(0x3636263474ad9937b52138,25,31),(0x5e49220f5495bd87d53836,25,43),(0x5cd8604811c31243870a9b2,25,52),(0x1aa53f515bf7fd329f84e568,25,53),(0x56fa48b552058a614b0b0e4,25,55),(0xb32a521e5817ed8043e8aa2,26,49),(0x30a11b7ae1bf1bd99a7705e,26,54),(0x2e9b3c8b9faa62bd91aeece,27,53),(0x40bb6c6dc4b41087553ed14,29,29),(0x14917c744ae3834c3b555828,29,35),(0x1a0f133be74ad785863e67e,30,52),(0x7eb8e045a3604ac10edaf54,30,53),(0x3afb69fed8f2bfe4722450,31,53),(0x27eda02017333658a51758,33,35),(0xbdeaa64ff2d42d6740331ae,33,46),(0x6c3a0e7271b8b404b9a8192,33,54),(0x1cce574f74b6f39645efccc,35,42),(0xd7194b41ff025b9fe65090e,35,52),(0x86c38072767fed4128324d,37,43),(0x232aee8125f625e6ab0dc,38,43),(0x288a984f53836265c74c4e,38,44),(0xd8aad29356c89f74937142,38,52),(0x16568a361854640584b4014,38,53),(0x6295a877747497dd3e03a2,38,54),(0x9de8a18a0f3a4785494e4a,40,53),(0xda26f87151365bf2c8a48d,41,53),(0x372db11c3a9addceb97fc25,42,46),(0x27d7cc2ccee3be7bb23eaa7,43,46),(0x1bcc1f4b554a7f2d871aa1f,43,54),(0x16f94f9d27aea67680bf56b,43,55),(0x216e0c050f6a36f92fed8a27,46,52),(0x103ab9d6be8826532aa02a74,46,53),(0x5db83099ff5d9f465a839d7,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t113 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N113

namespace W113Vega13.C08.N115
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t115.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1e2510365f2e188,0x110010000112,[.raw 2 0x35f7fd7 33 0x12d02193732351e340532142c012b0a1d16190c1702162a122809018c0301871b]⟩,⟨2,0xafd95ce15a254,0x110120001110,[.raw 2 0x35dff57 25 0x12e020304193719361935012b01261e190a120a0d32034b13]⟩,⟨2,0xb364ef51bd18a4,0x110010001211,[.raw 2 0x35f7f75 19 0x12d0203040535052c021d0219021804110a0d]⟩,⟨2,0x2603a1a678d6384,0x1000210101100,[.raw 2 0x1ff775f 25 0x13802030401290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x6bf5f9dd222dc0,0x1010010000112,[.raw 2 0x1df7fd7 10 0x12c020133020b020306]⟩,⟨2,0x17480db33c75f8,0x101101111002,[.raw 2 0x375d57f 10 0x133020b020306012c02]⟩,⟨2,0x439d8179e34770,0x111201011011,[.raw 2 0x357dd75 29 0x12614210a1f0a1e5c1d0a1c141a14141412140d02e80301ff17013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t115.length) := [(0x2886991884815a8,1,13),(0x919c9548ab2a28,1,16),(0x4eeca3281eb8ae0,1,18),(0x2a773416e0c1d8c,1,29),(0x824e7ff612ec78,1,30),(0x14ef22056ef0ba38,3,20),(0x88df66aeda9774,3,21),(0xa5e853aaee204ec,3,25),(0x812727f2ae80040,3,27),(0x94425d7099172bc,3,29),(0x4964eb94e835e50,3,30),(0x12fc1f9229d1762,3,38),(0x237fe523881ce9a,3,41),(0x3d3c1b1f52806d2,3,43),(0x40280423b84a9aa,3,49),(0x116a25c62db0eb10,3,53),(0x1213c0367c256398,9,9),(0xcc42666d908ae8,9,14),(0x1e619bb492d5e0,9,38),(0x896078c0b42263c,9,53),(0xbc6d37ed1fabe0,13,26),(0x152820e204b8e04,13,53),(0x428e864d08db10,14,14),(0x350d900ebaa10,14,17),(0xbb4eae8b38e5c8,14,25),(0x2a1271054a40c0c,14,45),(0x284d893f9a849d0,14,46),(0x1bdbec3b755e530,14,52),(0x1b062da971bd9e8,15,35),(0x12c34fe327f0b10,16,35),(0x415ba3a5d209c0,17,17),(0x68ae0f4741b3a20,17,35),(0x2f144359a45a2d8,17,46),(0x2ca445d5049baec,17,52),(0x68c7ffdc136688,18,56),(0x12096cfd803d328,19,35),(0x1f8ed6b69262e80,20,35),(0x34516de86983b0,22,29),(0x2a7c4c446439350,22,35),(0x3dd8f5752e50908,24,25),(0xb12971effb5004,24,46),(0x202e2f9df275860,24,52),(0x3f0bb10fbe88166,24,54),(0x197eb65501886e0,25,25),(0x123d05812df6998,25,44),(0x3445fc9b5bc91e0,25,49),(0xd7b51e68a61d3c,25,52),(0x6139bfd3f938dc4,25,53),(0x3bad0b1bd4a653e,25,54),(0x9aa9d09569a2080,26,46),(0x172b4fd6f68250,26,53),(0x6c4a9fe6af8dde0,29,29),(0xefda8a590e731b0,29,35),(0x35477b5d0515f4,29,43),(0x253b7ddced1f2fe,29,45),(0x1b0b84bbdae0330,29,51),(0x13f5e7d38064d94,29,53),(0xe504b57c71492b8,29,56),(0x3d0298fc58ae38,32,35),(0x2adbf99c76d9b58,33,35),(0x14ec0a5e99abc80,35,42),(0x125135eb76c8770,35,43),(0x6215a7af65cf3e4,35,52),(0xba3ab289e7dff20,36,44),(0xa43b109995ebe0,36,56),(0x307e09152acd4,38,52),(0x64cb6e33265562,38,53),(0x34e452350bce30a,39,53),(0x236ad60038c5c,40,44),(0x824ba8b103dad6,40,56),(0x3d68ecc167fa1c,43,49),(0x13137b0b6b4cfb9,44,54),(0x4777784c22531f6,45,46),(0x6704c08daf97ed2,45,53),(0x44538e136a28c0,45,54),(0x2f13b0db6b9175a,46,46),(0x861cf1c300d48f2,46,52),(0x130d93fc7870230c,46,53),(0x262c5dce5b46e5e,49,56),(0x212e9072b9ab354,52,53),(0x43de3c68d339a72,52,54),(0x2c9e0ebbf1ea2b4,52,55),(0x134ef60c0ae0b91,53,54),(0x3bbafa01d8d7832,54,54),(0x936273d5c259842,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t115 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N115

namespace W113Vega13.C08.N116
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t116.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x27fd5,0x110010000112,[.raw 2 0x35f7fd7 25 0x12d0205380537053505340533052c0219021706120a031415]⟩,⟨2,0x341f2,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,0x1a41d,0x1010010000112,[.raw 2 0x1df7fd7 10 0x12c020133020b020306]⟩,⟨2,89733,0x110120001110,[.raw 2 0x35dff57 25 0x12e020304193719361935012b01261e190a120a0d32034b13]⟩,⟨2,87466,0x110010000211,[.raw 2 0x35f7ff5 19 0x12d020535053405320419021804110a030f0f]⟩,⟨2,0x33229,0x1020110100100,[.raw 2 0x1fd77df 19 0x193719351931192e012b0128320c320f013802]⟩,⟨2,6838,0x121101010001,[.raw 2 0x375ddfd 25 0x193719361935012b01261e1d0a120a0d32034b130131020304]⟩,⟨2,96084,0x121001011011,[.raw 2 0x377dd75 19 0x13802193719351931192e012b0128320c320f]⟩,⟨2,3595,0x101101211001,[.raw 2 0x375dd7d 10 0x133020b020306013102]⟩,⟨2,22000,0x1010010201110,[.raw 2 0x1df7f57 10 0x1310203040133020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t116.length) := [(43796,0,0),(87149,0,1),(87125,0,2),(87460,0,3),(87626,0,4),(87519,0,5),(87507,0,6),(87576,0,7),(87476,0,8),(87518,0,9),(87541,0,10),(87519,0,11),(87555,0,12),(43800,1,1),(87611,1,2),(87535,1,3),(87151,1,4),(87514,1,5),(87522,1,6),(87509,1,7),(87520,1,8),(87521,1,9),(87487,1,10),(87521,1,11),(87506,1,12),(0x78b96,1,13),(0x47947,1,37),(47712,1,40),(43810,2,2),(87564,2,3),(87110,2,4),(87523,2,5),(87522,2,6),(87503,2,7),(87528,2,8),(87515,2,9),(87517,2,10),(87544,2,11),(87522,2,12),(0x118adef,3,3),(87436,3,4),(87395,3,5),(87411,3,6),(87404,3,7),(87420,3,8),(87402,3,9),(87435,3,10),(87427,3,11),(87375,3,12),(0x1bbc93,3,13),(58839,3,20),(0x2cda75,3,24),(0x4575e2,3,25),(4158,3,40),(0x6dd830,3,49),(0x1f0e7f,3,52),(0x46b47e,3,53),(0x8d0d48,3,54),(0x2daa06,3,56),(43816,4,4),(87502,4,5),(87517,4,6),(87554,4,7),(87478,4,8),(87528,4,9),(87530,4,10),(87506,4,11),(87547,4,12),(43710,5,5),(87407,5,6),(87397,5,7),(87423,5,8),(87384,5,9),(87386,5,10),(87401,5,11),(87409,5,12),(43704,6,6),(87383,6,7),(87416,6,8),(87409,6,9),(87400,6,10),(87402,6,11),(87394,6,12),(0x3c395,6,52),(43702,7,7),(87382,7,8),(87382,7,9),(87397,7,10),(87369,7,11),(87393,7,12),(43709,8,8),(87415,8,9),(87414,8,10),(87406,8,11),(87382,8,12),(43711,9,9),(87393,9,10),(87395,9,11),(87367,9,12),(43702,10,10),(87397,10,11),(87378,10,12),(43701,11,11),(87392,11,12),(43700,12,12),(12545,13,43),(0x4b5f1,13,44),(14504,13,55),(64228,17,29),(0x4c1b3,17,35),(0x671cb,17,46),(0x15985e,17,49),(0x6b9b5,17,56),(0x666fe,18,35),(0x24c17,20,25),(24381,20,46),(87900,20,53),(0xb523d,22,46),(0x38e61,24,25),(0x62e80,24,54),(0x2c0e7,24,56),(0x60755,25,25),(0x8e494,25,29),(0x1ed776,25,49),(0xa30b9,25,53),(0x1154c8,25,54),(0x59749,25,56),(0x72915,26,46),(55819,26,54),(23799,29,46),(9966,29,53),(0x22fb3,32,46),(0x67f5d,34,46),(0x197d7,34,53),(0x193c4a,35,36),(0x90396,35,44),(0x82d02,35,48),(0x1b6ca2,35,52),(0x8b080,35,55),(0x22083,36,55),(1055,38,44),(0x80efe,39,53),(620,40,43),(66792,40,53),(9302,43,49),(3184,43,53),(32707,43,56),(0xc7fa8,44,49),(0x542c0,44,53),(0x5a51a,44,54),(0x14f81e,45,46),(0x166200,45,49),(0xe1f91,45,54),(0x114c48,45,56),(0x10fa97,46,48),(0x2eebe,46,50),(0x1edf03,46,52),(0x22aff0,46,53),(0x1cd899,46,56),(0x123514,49,53),(0x15fde5,49,54),(0x13aeb0,49,55),(50172,52,52),(22240,52,54),(0xde621,53,54),(0x18c787,53,56),(0x12aa9e,54,56),(0x19c25e,55,56),(0x258891,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1c8d6,![3,0,-4,0,-2,3,-3,-2,2,-2,1,1,1]),(78103,![1,2,3,0,-1,1,2,-3,-2,-2,-2,4,2])]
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
theorem conclusion : AffineWireTree.Solves t116 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N116

namespace W113Vega13.C08.N118
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t118.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,77067,0x110010000211,[.raw 2 0x35f7ff5 19 0x12d020535053405320419021804110a030f0f]⟩,⟨2,0x25e98,0x110010001211,[.raw 2 0x35f7f75 19 0x12d0203040535052c021d0219021804110a0d]⟩,⟨2,0x44643,0x110010000112,[.raw 2 0x35f7fd7 35 0x12d0201af367d3532327d2c062b01280a190a1832170a166e1201960901c80303c21b]⟩,⟨2,37834,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,45126,0x110210000110,[.raw 2 0x35f7fd7 35 0x12e0201af367d3532327d2c062b01280a190a1832170a166e1201960901c80303c21b]⟩,⟨2,69127,0x1010010000112,[.raw 2 0x1df7fd7 10 0x12c020133020b020306]⟩,⟨2,0x2549e,0x110100201100,[.raw 2 0x35dff5f 26 0x13702012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,53350,0x120100101100,[.raw 2 0x37df75f 19 0x137020535052c021d02190218040d14030a0f]⟩,⟨2,0x1cd04,0x1010010200110,[.raw 2 0x1df7fd7 10 0x131020133020b020306]⟩,⟨2,11324,0x101101211001,[.raw 2 0x375dd7d 10 0x133020b020306013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t118.length) := [(2538,0,0),(4737,0,1),(5809,0,2),(5034,0,3),(4708,0,4),(5005,0,5),(5294,0,6),(4475,0,7),(5455,0,8),(4570,0,9),(5447,0,10),(4815,0,11),(4630,0,12),(2612,1,1),(4891,1,2),(5073,1,3),(5561,1,4),(6244,1,5),(5437,1,6),(4847,1,7),(5281,1,8),(4655,1,9),(4784,1,10),(4550,1,11),(4884,1,12),(0x30e203,1,35),(2501,2,2),(5046,2,3),(5894,2,4),(4662,2,5),(4927,2,6),(5048,2,7),(4785,2,8),(5199,2,9),(5031,2,10),(5319,2,11),(5185,2,12),(2601,3,3),(0xbe8a84,3,4),(5201,3,5),(5194,3,6),(5228,3,7),(5228,3,8),(5184,3,9),(5249,3,10),(5238,3,11),(5181,3,12),(0xc598d,3,13),(80678,3,15),(0x1e0ee3,3,21),(0x9d7d1,3,23),(0x2066e,3,38),(0x516d6,3,39),(0x395140,3,44),(0xb1f3e,3,49),(0x518e5,3,52),(0x1fc7a2,3,53),(2443,4,4),(5096,4,5),(5252,4,6),(4756,4,7),(5039,4,8),(4938,4,9),(5073,4,10),(5055,4,11),(4943,4,12),(2645,5,5),(4813,5,6),(6056,5,7),(4767,5,8),(5768,5,9),(4679,5,10),(5325,5,11),(5657,5,12),(2465,6,6),(5773,6,7),(4867,6,8),(0x26a64,6,9),(5005,6,10),(5459,6,11),(5514,6,12),(2498,7,7),(5787,7,8),(4875,7,9),(5347,7,10),(4425,7,11),(4661,7,12),(2565,8,8),(5574,8,9),(5186,8,10),(5288,8,11),(5364,8,12),(2443,9,9),(5379,9,10),(4819,9,11),(4844,9,12),(0x18a76a,9,13),(0x432c17,9,35),(30021,9,38),(0x23ec31,9,46),(0x36cf7,9,52),(2697,10,10),(5432,10,11),(5306,10,12),(2868,11,11),(5288,11,12),(0x29ff5,11,29),(0x2b0e7,11,44),(2565,12,12),(32915,13,43),(0xbe987,13,44),(0x2f698,13,45),(0xfc761,13,53),(0xc5b27,13,54),(0xea0e6,14,46),(0x1b262,17,29),(0x7ad4b,17,49),(0x34c97,18,29),(0xa9148,21,46),(0x348b2,24,25),(10084,24,29),(0x50543,24,46),(0x47de3,24,49),(0x28029,24,52),(0x44172,24,53),(0x4ae3a,25,25),(0xb3338,25,44),(0xd4ec1,25,46),(0x2b9b5,25,52),(0x8df3c,25,53),(35631,26,46),(0x1a214,26,49),(15753,29,31),(0x22d1d,29,36),(6105,29,38),(0x82504,29,45),(23662,29,55),(0x61825,32,46),(33252,33,46),(43082,35,43),(0x1814b9,35,44),(0x7a4c1,35,52),(0x1de034,35,53),(14,37,43),(0xe2cae,39,46),(596,40,43),(12406,40,44),(1497,40,52),(56461,43,46),(27384,43,49),(9765,43,53),(0xaaa02,44,45),(54871,44,49),(0x117887,45,45),(60222,45,49),(0x402ec,45,52),(0x81ad8,45,55),(0x2e809a,46,52),(0x14b6fe,46,53),(0x5c75e,48,49),(0x98365,49,50),(0x8ec5c,49,53),(0x31176,52,53),(0x95ca5,53,53),(0x67997,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(34300,![1,2,-1,0,-3,1,0,-3,1,-2,-1,4,4]),(1451,![26,2,-40,0,-18,13,-15,9,31,-13,5,-29,-16]),(215,![21,-40,7,0,1,-24,0,-21,8,-10,19,9,-6]),(1683,![10,-10,-1,0,-1,-9,5,29,12,13,5,-40,-23]),(60,![23,37,-12,0,12,-29,-28,40,-28,32,-18,16,24])]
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
theorem conclusion : AffineWireTree.Solves t118 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N118

namespace W113Vega13.C08.N119
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t119.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x91a4f7b,0x1010010000112,[.raw 2 0x1df7fd7 10 0x12c020133020b020306]⟩,⟨2,0xcbeec2d,0x110010000112,[.raw 2 0x35f7fd7 27 0x12d0214370a36193505340532012b06170416061416121e034617]⟩,⟨2,0xde6e759,0x110010000211,[.raw 2 0x35f7ff5 36 0x12d0201dc376e3601f53555345532022b1820181a361818172c1601b01101960304fb1b]⟩,⟨2,0xc7317d6,0x1010010200110,[.raw 2 0x1df7fd7 10 0x131020133020b020306]⟩,⟨2,0x9bf8194,0x110102101100,[.raw 2 0x35df75f 10 0x135020b020306013702]⟩,⟨2,0x1a80d95,0x101101211001,[.raw 2 0x375dd7d 10 0x133020b020306013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t119.length) := [(0x36726,0,0),(0x6d633,0,1),(0x6d33e,0,2),(0x6cf72,0,3),(0x6d63e,0,4),(0x6cddb,0,5),(0x6d389,0,6),(0x6cd5c,0,7),(0x6cfe9,0,8),(0x6cb05,0,9),(0x6ccce,0,10),(0x6d1d8,0,11),(0x6d27c,0,12),(0x367aa,1,1),(0x6d14d,1,2),(0x6d083,1,3),(0x6cdbb,1,4),(0x6d1b8,1,5),(0x6d07c,1,6),(0x6cd83,1,7),(0x6d00a,1,8),(0x6d044,1,9),(0x6cf2b,1,10),(0x6d4b7,1,11),(0x6d375,1,12),(0x150b008,1,38),(0x18d451df,1,49),(0x364a9,2,2),(0x6d07d,2,3),(0x6d2c7,2,4),(0x6d384,2,5),(0x6ceb9,2,6),(0x6d416,2,7),(0x6d4ff,2,8),(0x6ce7a,2,9),(0x6cef4,2,10),(0x6cc19,2,11),(0x6cede,2,12),(0x368b5,3,3),(0x6cf73,3,4),(0x6d167,3,5),(0x6d153,3,6),(0x6d182,3,7),(0x6d14e,3,8),(0x6d152,3,9),(0x6d168,3,10),(0x6d165,3,11),(0x6d17a,3,12),(0x87ed48d,3,13),(0x4b9508c,3,15),(0x9b8c5214,3,21),(0x1dbaeb90,3,28),(0x8e32ae5,3,38),(0xd0f32119,3,39),(0x6b9a1c5,3,40),(0xc4ae559,3,43),(0x715cb48f,3,44),(0xb9bac2e,3,49),(0x940fc5f5,3,52),(0x6258df59,3,53),(0x36663,4,4),(0x6d037,4,5),(0x6cb0f,4,6),(0x6d24b,4,7),(0x6ce54,4,8),(0x6d761,4,9),(0x6d51a,4,10),(0x6cd89,4,11),(0x6cac7,4,12),(0x36805,5,5),(0x6d3f6,5,6),(0x6ce74,5,7),(0x6cfef,5,8),(0x6cf5a,5,9),(0x6d00b,5,10),(0x6d4e4,5,11),(0x6d478,5,12),(0x367c0,6,6),(0x6d115,6,7),(0x6d346,6,8),(0x6d09a,6,9),(0x6d04b,6,10),(0x6d268,6,11),(0x6d1f7,6,12),(0x36941,7,7),(0x6cd71,7,8),(0x6d652,7,9),(0x6d54e,7,10),(0x6cf60,7,11),(0x6ce78,7,12),(0x36756,8,8),(0x6d0d9,8,9),(0x6d0cd,8,10),(0x6d64c,8,11),(0x6d493,8,12),(0x369b2,9,9),(0x6d3f5,9,10),(0x6c9bc,9,11),(0x6cbee,9,12),(0x18c611ec,9,13),(0x159810f2,9,32),(0x2ea7317,9,38),(0x1d1d63d,9,43),(0x541a4ecc,9,49),(0x149252f2,9,52),(0x789eb5c3,9,53),(0x369e2,10,10),(0x6cb8a,10,11),(0x6ccec,10,12),(0x369ff,11,11),(0x6d59d,11,12),(0xcb4480f,11,17),(0x36ae7,12,12),(0xe4061e6,13,44),(0x1c2fb7b4,13,45),(0x8113859,13,53),(0x17858c74,13,54),(0x1306502,14,52),(0xc1b64e5,15,46),(0x63e9317,17,49),(0xf98e3a2,17,52),(0xaf31122,20,55),(0x4563728b,21,46),(0x81cb2c4,22,46),(0x27186b0,23,46),(0x2dac784,24,25),(0x6bc49f,24,29),(0x30322479,24,35),(0x261f6155,24,46),(0x5edd8f,24,54),(0x174ce9d0,24,55),(0x53b1c5,26,40),(0x251b551c,26,49),(0x3e9294,29,43),(0x1ae6b389,29,45),(0x27e379cd,29,55),(0x15b4c343,31,46),(0x1433906,32,46),(0xe4526ec,34,35),(0x2d173164,35,44),(0x7cb87ec7,35,45),(0x335f3e6e,35,48),(0x2acd5ab8,35,50),(0x24cf63e8,35,51),(0x7b9e8fb4,35,52),(0x6b994db8,35,53),(0x10d990d,38,53),(0x1f04c4,40,43),(0x95c65,40,45),(0x12c4cb5,40,46),(0x1e01f57,40,51),(0x2e634eb,40,53),(0x249598,40,54),(0x424be25,40,55),(0x52252,43,43),(0x2a59ff2,43,44),(0x34ccd49,43,46),(0x46d26f,43,49),(0x30031aa,43,53),(0x70dc5a1,44,46),(0x4b4d1aa7,44,55),(0x31cbdb6b,45,45),(0x1d591e99,45,49),(0x4270c0e0,46,50),(0xbdb42344,46,52),(0x69c338df,46,53),(0x214b117,49,52),(0x7eb5b4fd,49,53),(0x4645ddaa,49,55),(0x8fa19f,52,52),(0x2f5e33d3,53,53),(0x5984ce92,53,55),(0x36456dc0,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6ab90,![16,21,-2,0,-28,15,13,-29,16,-40,-33,40,39]),(0xc5866,![28,0,-40,0,-27,27,-25,21,29,-1,-3,-20,-14]),(0x8877b,![27,-24,23,0,-40,1,-12,-11,-17,30,17,21,1])]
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
theorem conclusion : AffineWireTree.Solves t119 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N119

namespace W113Vega13.C08.N122
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t122.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2bf419734c29b78,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x9ada46ca81b4e44,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,0x67184f119b1518c,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,0x8071dbc488e4fb7c,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,0x1a72906fe3dc4540,0x1010010000112,[.raw 2 0x1df7fd7 10 0x12c020133020b020306]⟩,⟨2,0x5616a8be4052d26c,0x10010000211,[.raw 2 0x3df7ff5 20 0x1360203260a210a1f0a1a0a161413381101a50f]⟩,⟨2,0x2f695bc46ad82cc8,0x1010010200110,[.raw 2 0x1df7fd7 10 0x131020133020b020306]⟩,⟨2,0x2ba123ff705ccc58,0x1010010201110,[.raw 2 0x1df7f57 10 0x1310203040133020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t122.length) := [(0x7105d5974369d300,1,13),(0x6c916b57b02dcd0c,3,38),(0x109d96f40a022d24,3,40),(0x7ea48b618320010,3,43),(0xb2b2002631d8178,6,21),(0x78a9740e85163a58,6,25),(0x4c51d393657b29f0,6,26),(0x4d62dada140f6008,6,31),(0x23beb2e53590f3f8,6,38),(0x2c6d465d2204ed90,13,17),(0x43ce4989225b3b8,13,20),(0x1fd47d01f6ef0a10,13,25),(0xc76c7b7b632bfc8,13,30),(0x15144e29e22974c0,13,32),(0x7d2b03512ba5618,13,35),(0x1df48e43110960c4,13,39),(0x5a6705ca9af9eb84,13,49),(0xdf2e8fe898e436c,13,52),(0x18d049d1f64b9ec64,13,54),(0x8bfe1837067fd994,13,55),(0x24f47edff1c71cd0,17,17),(0x76c8390679b1cf2c,17,46),(0x7d4ae410d89740d8,17,49),(0x3b291149fcf14828,17,52),(0x3e0e344de7b8460,19,55),(0xbd2e2fec30a180,20,32),(0x3db6b12d93e928,20,38),(0x15fd329d02f5fe9c2,20,54),(0x1778ec111ffcade4,23,54),(0xb4fb333e7ff0298,24,32),(0x9a1c5d5967b62cc,24,38),(0x4139dbc66b55a248,24,49),(0x373effc3816a93b0,25,25),(0x239c09b206f609d8,25,32),(0xd2372c68d8394,25,38),(0x178c7e3b4a1196218,25,46),(0x2a9059984897f280,25,52),(0x3060334da10b08d0,25,54),(0x34e9e24272850cb8,25,55),(0x15682e3410ba2080,26,32),(0x9d3c12004912478,26,46),(0x4ae48ec7ee013280,26,49),(0x91d4a65b5f770480,26,55),(0x278a8d2277e2cec0,29,32),(0xa157bb1c14b7630,29,38),(0xbf47261e6c94e0,29,40),(0x3cc83232a99e3d20,29,44),(0x4387cf9e5e2733a4,29,46),(0x263631cd08244f38,29,53),(0x5e59ca3fe4784820,29,55),(0x3f2c9a735e9d9b58,30,32),(0x89b9940bcc2aa238,30,46),(0xa0f4c77bd3a16f38,30,49),(0x3082e44c76b6b110,30,52),(0x1088202119c795b86,30,54),(0xe4a1de07e4640a7c,30,55),(0x6db75c37754847d8,31,54),(0xa9a6d119f2d80f8,32,33),(0x3a75dca26145d8,32,38),(0x2fb8701a8ad8af8,32,41),(0x8881aa19b06030,32,52),(0x5c9c68c0de23734,33,49),(0x1dfab53926ec6ea4,33,52),(0x1705a889c2ae1774,33,55),(0x80191dd28d912a,38,39),(0x9db9884d9937f3e,38,49),(0xa744bc83a15677a,38,51),(0x920c52b42c3b8ae,38,54),(0x1c59ac5874b261543,39,54),(0x8a2beac0e20b8e4,40,51),(0xef246725766592,40,54),(0x2c50a97183cc51d5,43,54),(0x2526a3682795f988,45,52),(0xf77a5a7f06e6f918,46,46),(0x2c17c9b9c6f3e66,46,49),(0xda569c752b6167c8,46,52),(0x1317502ea21c03464,46,55),(0x97f47d7ea80b98d0,49,52),(0xaf6186ef427d4c8,49,53),(0x8bd937d56360ef2a,49,55),(0x69fc09a3d2aa9534,52,53),(0x5b9a46c7d6cb60da,52,55),(0xb3999e57d4a21bc,55,55)]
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
theorem conclusion : AffineWireTree.Solves t122 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N122

namespace W113Vega13.C08.N124
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t124.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x5d4dbb8d06ce969bdc,0x1010010000211,[.raw 2 0x1df7ff5 23 0x12c02053805370536052e0a23021d0218061114030a13]⟩,⟨2,0x5dda46d7fd09a677584,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x3290b013a92618c4734,0x10010000211,[.raw 2 0x3df7ff5 26 0x13602022a012903261e210a1e1e1a0a1414127a110a0d02ca15]⟩,⟨2,0xa144d41bba10a66bd90,0x10010000112,[.raw 2 0x3df7fd7 27 0x13602022a0129012802261e210a1e1e1a0a14018e120a0d02ca15]⟩,⟨2,0x99ebebe289e61e7ec74,0x1010010001211,[.raw 2 0x1df7f75 23 0x12c020304053805370536052e0a23021d021806110a11]⟩,⟨2,0x55e136ac727c3c386f4,0x111011000012,[.raw 2 0x3575ff7 29 0x1380219374b3614340f31052c012b081802161e1212110a1028034119]⟩,⟨2,0xecbcdbcee32b3841910,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,0xbd9f912a2f6de3a8b94,0x1010010200110,[.raw 2 0x1df7fd7 27 0x131020538053705350f330a2e052d0a23021c0412041128031917]⟩,⟨2,0x732f2bdec22e0bd9258,0x1000100111102,[.raw 2 0x1fdf55f 29 0x19374b3614340f31052c012b081802161e1212110a1028034119013802]⟩,⟨2,0x2f2bbcb235b07bb720c,0x1101010011012,[.raw 2 0x1777d77 10 0x1350201370132013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t124.length) := [(0x4dc88bb5dd75fbb80c8,3,22),(0x7ba88a0baa25172a1d4,3,38),(0xc063e0dad86b324bcc0,3,40),(0x3d7fea53b830faef8b0,3,42),(0x40c2da7d99f3a8895bc,3,43),(0x7f37ea31664bfe6f4e,9,38),(0x57af73e179aed693868,13,29),(0x35f3364b3c7761d7ab8,13,49),(0x37bc2efd077a1fc6654,13,52),(0xb6f74a5f43df0bc6f8,13,56),(0x315d0673a911f2aaa40,14,25),(0x7704cba8db7495cf6f4,14,52),(0x15dd7191c17ac6008b8,16,17),(0x4151e4db86d2591198,16,35),(0xb15e450b9b9fa008ef8,16,53),(0x34f8a65adbbf52ac898,17,17),(0x99695f1aa0d632db670,17,30),(0x13faa720b4593bd5b578,18,18),(0x75d6ea3913988043548,18,55),(0xfbb0b13778a0a3adc94,19,49),(0x2fc2694b1c7ba830f20,20,24),(0x2685c2f9f2b26113f78,20,25),(0x17e75eb9574a36ed83e,20,38),(0xe489fe7d71d17a42a60,20,46),(0xca21ae86b7a1a8919ec,20,54),(0xb15e450b9b9fa008ef8,21,46),(0x3d43fd3198db70e6d4,22,53),(0x45e95b5774627c62838,22,54),(0x1cd7a53acdb581b3460,22,55),(0x38005c84a75cc210538,23,24),(0x32bbb940f1ca863b4b8,24,24),(0x95efa569b92d57ed1c,24,38),(0x1610123aff37fa6dfb60,24,55),(0xf97e7cdddd29f48de4,25,38),(0xaa657ff18ed14e2dda4,25,54),(0x1a0c6b80053fd589eadc,25,56),(0x72a52a388a60acd7890,26,46),(0x1ad5cccb5b22c4334350,26,49),(0x1ae48f234d40305c7834,26,52),(0x1736222382ee0af9005c,26,54),(0x13b0b53d94babf4d2838,27,54),(0x8a55e54845ef4a6a328,28,55),(0x621755ad02c3d8c642,29,38),(0x370c0e110d2fbac094,29,40),(0x2333cc2746540fe210,29,43),(0x1a0ae0e41fcd3b795e0c,29,46),(0x71993d4c03b4a19e3d4,29,55),(0xc870436b8c2fa1aa45c,30,46),(0x22c5cbbc2a2104550d24,30,49),(0x1bce012a7acd5fd75fc0,30,52),(0x1fa9890d5128d39480c,30,53),(0x12a6514b5ca5d99f5250,30,54),(0x37147f481110405b4e0,31,35),(0x24d6e0d4d5ecfc50bc0,31,52),(0x12f76434f8f29b9ad6dc,31,54),(0x416117e9220d206a958,32,32),(0x90e32368d9e1c0b028,32,38),(0xc201ee0e0dc56e54d88,32,46),(0x915e9c3fccc631de054,33,46),(0xfadf774b469f95f58d4,33,49),(0x1fdc652d8148998e70,34,40),(0x1c794748a2b6c962a6e,35,38),(0xf0de4787d7c212e808,35,40),(0x3f8a544534cbc702f0,35,41),(0x1a870abbe63c64684e,38,51),(0x10f0afe813e50a8e01b,38,52),(0x292d630fa7a3f5f30c5,38,56),(0x93e3fcc24d5ce34e10,40,52),(0x5961e93dff202cbc196,40,54),(0x3716c5d5d1a95524c34,40,55),(0x85b4530847467f5d28,41,49),(0x4c8aa3af6d3551ef92,41,54),(0x20efe106c76ddd19e0,42,46),(0x2bddfcbcdd384c83228,42,49),(0xc32654350607a85144,42,52),(0xb4fa7e708da58916f2,42,55),(0x35d9063ed6913866cc6,43,49),(0x1d990253f390c57d450,43,52),(0x312c09ab4b461cbff8,43,54),(0x2398620c4915e3bf7e,43,55),(0x9df82c77ce663304cc,43,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t124 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N124

namespace W113Vega13.C08.N125
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t125.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3096d71f10c03129814,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0xb170581631503055f4,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,0xa0072533e8ab1a5eac,0x111010000211,[.raw 2 0x3577ff5 10 0x12d0209040138020604]⟩,⟨2,0xe8a7cd53956d55aff0,0x111011000211,[.raw 2 0x3575ff5 10 0x12d0209020606013802]⟩,⟨2,0x4fac858a07901090c0,0x1010010000112,[.raw 2 0x1df7fd7 10 0x12c020133020b020306]⟩,⟨2,0x712b1b8dfd4824f828c,0x10010001211,[.raw 2 0x3df7f75 31 0x13602030419336431642e072b052a022619251e1d1e1901b4110a0e02de17]⟩,⟨2,0x11a96bd36fa29dc6cb0,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0206040138020904]⟩,⟨2,0x8044ac47cbae7626454,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,0x471428a193221758c4,0x1100100111200,[.raw 2 0x17df57f 12 0x138020b0401360209020606]⟩,⟨2,0x5b92893584cd3875af8,0x1000100121100,[.raw 2 0x1fdf75f 30 0x13802643664351933322e01280426019623321d0a1901c8063203019617]⟩,⟨2,0x8c681071890efbb507c,0x1010010200110,[.raw 2 0x1df7fd7 10 0x131020133020b020306]⟩,⟨2,0xa844c9b61558f4c948,0x1101101110200,[.raw 2 0x175d5ff 31 0x19336431642e072b052a022619251e1d1e1901b4110a0e02de170136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t125.length) := [(0xb9bf29d265ab9189478,1,13),(0x4043c5adbd6a0e4ad08,3,13),(0xce33d5c9dfed76db0e8,3,14),(0x25dc4c5a760abbe492f8,3,21),(0x19f15842fd8fabc4ac0,3,23),(0x1f08e9779bf424b5c38,3,26),(0x8cc0e7659a638c69328,3,38),(0x4f1f8faf56b96fccb64,3,40),(0x243c78d88442ddbe2d4,3,43),(0x34e01412da20d77d240,6,30),(0x27297d17da0b6c1f1f8,13,13),(0x1ced09f660f72942460,13,29),(0xb6b25d7c3e79c5c2a04,13,49),(0x34ca41fbf5983ff9eac,13,52),(0x4f563908b379d3bd9ba,13,54),(0xc4fab83802114274bc,14,14),(0xa88b6b34d0ac28a6a8,14,29),(0x237b1bf5e797ca425a0,14,30),(0x87900a02766a0e3ced4,14,49),(0x1beae7bcfadc819ae80,16,17),(0x9339de0b73abc8e2d8,16,29),(0x1215bb56054b9a908318,16,35),(0x6363092b03991e3c5f4,17,17),(0x1f348e7ad5112b5c6fc,17,29),(0x11604e04d9c484902004,17,49),(0x151487db9c26573fd08,20,24),(0x21e86a221bdc5503b68,20,25),(0x960d381866c46dc5a8,20,38),(0xa435912aee476d7ed90,20,46),(0x1da0f56caebe6f75651e,20,54),(0x4606a48355960852b80,21,46),(0x538b59d7b919dbca54e,21,54),(0x67916fa74c3c6800a4,24,24),(0x179eb2c95ea85dce2c,24,38),(0x2baa85ba6cc649677b8,25,25),(0x482f572102f69373e20,25,29),(0x7d19f17e4665fac2f8,25,30),(0xda13a119f79987b5d8,25,38),(0x229f3ba6396a2fa5a20,25,39),(0x3c0072817b1dc68066c,25,46),(0xaf0102cd3b04b470f20,25,49),(0x24847cde0068aa63256,25,54),(0xafb7137755b8bc392e4,26,46),(0x74d1b72aebd867bbd10,26,49),(0x6501703d6c3e5568ff6,29,37),(0x85e9412eaf4c22eb32,29,38),(0x229f718883b55e51ae,29,42),(0x8222ad8d268d5ada8c0,29,46),(0x10c77e55d844db40e314,30,46),(0x6d5533caa614889edb4,30,49),(0x67e5fac78b429670e08,30,52),(0x162f6cae46c8d7e09cf4,30,54),(0x5b4d33444e1ba88f48,31,35),(0x32ea9f98538a4ba0766,31,54),(0x1132e64053038933bcc,32,32),(0xbc8cff4bde60a1f24c,32,46),(0x1c564e9964eb85b95fc,32,49),(0x4eba9a847c2aeba2c64,33,46),(0x94865a6de9eb404bac,35,40),(0xdb1e5875a094949bb4,35,41),(0x178313525bfc0cb2cdc,35,42),(0x378c7babf46962552b10,35,52),(0xc11bc45ff319f12f3,38,38),(0x5079865ab708721770,38,39),(0xf6849f43521575967e,38,46),(0x52bcf3f4ee4e392512,38,49),(0x10b0e784985940dee22,38,55),(0x149ef79742292c7c9f0,40,51),(0xdf03fd245a41e6c571,40,54),(0x79846e033114080ebc,40,55),(0x98edb1009fd85fed34,41,46),(0x1927851fd93712c6185,41,54),(0x2b3848bd77a265f5332,43,54),(0x420ba7f04287bb0e4,43,55),(0xd3ca0feb5e80466e6bd,44,54),(0x2675e1f43eaa11b59534,46,52),(0xc0de0d6c9c6090f89ca,49,52),(0x3427f5bee1ea3a49090,51,55),(0xab6d3ac9b751a10b69a,52,52),(0x8d220cb7ed41846184c,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t125 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N125

namespace W113Vega13.C08.N128
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t128.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x423d5,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,45085,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,0x38b00,0x1010010000112,[.raw 2 0x1df7fd7 25 0x12c020537053514330a2e052d0a2302200612021128031915]⟩,⟨2,29091,0x210010000111,[.raw 2 0x3df7fd5 6 0x12d02013602]⟩,⟨2,94885,0x2010010000111,[.raw 2 0x3df7fd5 6 0x12c02013602]⟩,⟨2,0x1d296,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,48616,0x101101211001,[.raw 2 0x375dd7d 25 0x537053514330a2e052d0a2302200612021128031915013102]⟩,⟨2,0x26e87,0x110001020011,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t128.length) := [(44963,0,0),(89882,0,1),(89776,0,2),(89879,0,3),(89915,0,4),(89904,0,5),(89858,0,6),(89938,0,7),(89939,0,8),(89857,0,9),(89959,0,10),(89688,0,11),(89772,0,12),(45035,1,1),(89970,1,2),(89912,1,3),(89873,1,4),(89850,1,5),(90090,1,6),(89786,1,7),(89857,1,8),(89903,1,9),(89627,1,10),(90050,1,11),(90116,1,12),(4804,1,38),(21801,1,40),(0x4c401,1,49),(0xc6b95,1,52),(0x181aa5,1,54),(45218,2,2),(89876,2,3),(89731,2,4),(89744,2,5),(89959,2,6),(89600,2,7),(89602,2,8),(89966,2,9),(89527,2,10),(90692,2,11),(90280,2,12),(0x499672,2,46),(0x2dd5ab,2,49),(0xf3ac4,2,55),(44931,3,3),(89898,3,4),(89895,3,5),(89874,3,6),(89896,3,7),(89867,3,8),(89893,3,9),(89850,3,10),(89855,3,11),(89914,3,12),(0x1536ba,3,15),(0x66fca,3,20),(0x72550,3,21),(24950,3,22),(0x461af,3,28),(0x42198,3,31),(0x1e074c,3,36),(37856,3,39),(12983,3,40),(1660,3,43),(44976,4,4),(89915,4,5),(89906,4,6),(89967,4,7),(89950,4,8),(89872,4,9),(89944,4,10),(89669,4,11),(89797,4,12),(44963,5,5),(89865,5,6),(89966,5,7),(89961,5,8),(89868,5,9),(89965,5,10),(89688,5,11),(89800,5,12),(45029,6,6),(89897,6,7),(89788,6,8),(89912,6,9),(89641,6,10),(89960,6,11),(90121,6,12),(0xa525f,6,24),(9898,6,40),(0x1334aa,6,44),(0x1d325,6,46),(0x260b16,6,49),(0x15ff65,6,52),(33395,6,53),(44991,7,7),(90033,7,8),(89875,7,9),(89993,7,10),(89570,7,11),(89748,7,12),(45047,8,8),(89798,8,9),(90131,8,10),(89298,8,11),(89539,8,12),(44953,9,9),(89801,9,10),(90024,9,11),(90003,9,12),(0x3f681b,9,35),(45159,10,10),(89303,10,11),(89375,10,12),(45576,11,11),(90626,11,12),(45265,12,12),(53121,14,56),(43309,16,56),(84622,17,52),(43414,17,54),(0x1b2db,18,56),(0x28255,19,56),(36585,21,55),(84333,21,56),(0x73cbf,22,56),(0xadf67,24,44),(71415,24,46),(40263,25,25),(0x1b489,25,36),(8442,25,40),(0x23a63,25,52),(64188,26,49),(0x26647,26,55),(0x4511e,27,55),(0x3afbe,28,56),(0x351ad,29,54),(0x19e65,30,56),(0x263c2,31,55),(0x227fa,31,56),(83819,32,46),(0x2ecea,33,55),(0x36dc1,35,46),(0x71904,35,49),(0x3c446,35,52),(77465,36,36),(0x93fbb,36,51),(48312,39,46),(0x56bad,39,49),(0xeff2d,39,55),(8152,40,48),(62000,40,51),(0x34523,44,46),(0xc4dc1,44,55),(0x1826ef,45,49),(0x1bb4d1,45,52),(0x77a78,45,55),(0x483ee,45,56),(0xbb153,46,49),(0xe0f7a,46,51),(0xc1595,46,52),(0x8bed4,48,54),(0x57215,48,55),(0x9afd3,48,56),(0xebce0,49,51),(64591,50,53),(0x51141,51,53),(0x46fce,51,54),(0x57a5a,51,55),(0x59b4c,55,55),(0xa3283,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x18caa,![2,1,-4,0,-3,2,-2,-2,2,-1,0,2,3]),(1498,![6,-9,-25,0,6,6,-7,10,18,-5,22,-40,-27]),(222,![3,40,-18,0,12,5,38,12,6,0,-32,-31,25])]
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
theorem conclusion : AffineWireTree.Solves t128 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N128

namespace W113Vega13.C08.N132
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t132.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xa92755760804726678e20,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x5a7bfa02f3b8c6f3e99be,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,0x1422e68afe4e9380a4b768,0x210010000111,[.raw 2 0x3df7fd5 6 0x12d02013602]⟩,⟨2,0x9c001bec390599c24b336,0x1010010000112,[.raw 2 0x1df7fd7 25 0x12c02053905350f33052e0a23021e021d0412021114031415]⟩,⟨2,0xf113c78ffcd987b1d2f02,0x110020001101,[.raw 2 0x35fff5d 23 0x13902053b0a36053405330a2e021e061902180a060f13]⟩,⟨2,0x1650da01a6a4a9bc2bd826,0x1021010000011,[.raw 2 0x1f77ff5 26 0x13b02012a0229012802261e2166200a1e141a0a160a11029815]⟩,⟨2,0xc6852642571a7e69b5230,0x1021010001011,[.raw 2 0x1f77f75 29 0x13b020304053a1e31052f1e2e022b022a01262e200c1d0c190c117317]⟩,⟨2,0x7e1156c6f6bd26c9ea5b4,0x1001021110001,[.raw 2 0x1f7d5fd 19 0x53b053a02200419021702110a0d012e020304]⟩,⟨2,0x336b3a9361d3d42e924f6,0x1021011001011,[.raw 2 0x1f75f75 20 0x13b0206020306013a013601340133012e02230c]⟩,⟨2,0x5f6a61f5f53cb02e74ae,0x1001021111001,[.raw 2 0x1f7d57d 19 0x53b053902200419021702110a030a0f012e02]⟩,⟨2,0x41edbf39ac09e25b02168,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x12f02012e020304]⟩,⟨2,0x9b8dbd7ab942a03407d32,0x110120001110,[.raw 2 0x35dff57 19 0x12e020304053b053a02200419021702110a0d]⟩,⟨2,0x5afcbfb7938a40f5cbfd4,0x100101110102,[.raw 2 0x37dd5df 33 0x193a05381933053114300f2d022b282414230c1e061904131811411b013b020304]⟩,⟨2,0x9236649b68c38a23ab962,0x100101111102,[.raw 2 0x37dd55f 29 0x53805330530052d012b0a241423041f041e021208110a031919013b02]⟩,⟨2,0x6937df026967405a2a484,0x1011010000012,[.raw 2 0x1d77ff7 29 0x13b02053805330530052d012b0a241423041f041e021208110a031919]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t132.length) := [(0x77018beaf1dde07cd06c6,1,38),(0x47b73b186b5b9195e427e,1,40),(0xbcd816a929603a1d95558e,1,53),(0xe45b0812ab7d9bb8ed67a,3,38),(0x1874875860f9632f2d412e,3,40),(0xfbcf6767889c8719602b0,3,42),(0xa15925cde2185c924a2220,6,25),(0x15864f3e3f6c429ea9492,13,43),(0x11acad92df898e2fcde234,16,35),(0xca41834186592610b46e,16,43),(0x835e5b55003f7d500a92,18,59),(0x925a531b1fd274934eb4c,19,19),(0x3732da834a297b52cbb8e0,19,34),(0x1f3de034ff1b9e845ec75c,20,46),(0x20b3979dbf63c53422aa08,21,25),(0x46c9f4ecde666a545d6f10,21,46),(0x1dd558bd83a37c594073be,22,46),(0x117ad318581fc756a601a,22,59),(0x2a83c64605970d19ca3f5a,23,59),(0x132bd1f31bfd30e0a63f00,24,25),(0xca3ef483ae8696dfe9840,24,39),(0x2a02810c9cc53a36c5076,24,44),(0x1a310ab8091fc41046492e,24,46),(0x130f0d3348f354b37cf9ba,24,56),(0x2be4fa1994a3f4676284e2,25,39),(0xdf0ee7f37dc190900364,25,43),(0x7159435f3b833abfbb7ecc,25,51),(0x460cf42f5264ffe3f20876,25,52),(0x1f84161f7ec9bb32f1edde,25,55),(0x2efa35b700cf953f0fa07c,25,57),(0x1e8fcd59c96de6d86732ae,25,59),(0x3a509cfd73b2826abde844,26,35),(0x173c0620f11e89170b3e82,26,46),(0x12f4f5ed721cb73bc93bf2,26,52),(0xc318ad267a29c80d24c60,26,53),(0xc023c11f0d8a592160f3c,27,46),(0x374c6bbfe44b3c13160e8,29,29),(0x5b2d20f60cdb322cb1a4,29,43),(0x8078be80911a38189d9fc,29,48),(0x32a5c2116c368b127a2fec,30,32),(0xa267c16bef63182586e76,30,39),(0x22f1fb943773e112f7218,30,43),(0x1af3570666b3efdaa8c6cc,30,52),(0x4490650d36fe5f7916dc1c,31,46),(0x5fa5b33fa51cde3639340,32,35),(0x4311149964b4eef516c9ca,32,39),(0x4f353c6f7af2fa614890a,32,43),(0x2eea435dd71c4d3c07e356,32,46),(0x3260f1bc6b20c64fcbf6e6,32,51),(0x20be6380de97405054ef60,32,58),(0x86d566fade457608e0a1e,33,46),(0x3dec4aaf771d213c42924c,34,34),(0x2b536f6e0c36f735f456c,35,49),(0x549bb956b6fbf31f74866c,36,36),(0x2eb24e3ed9be5e94e6700,36,43),(0x508dfa29b3970a746698d0,36,51),(0x3b8114c9e2d9f2a60587,38,44),(0x5a2e73dde8f8dcc83a384,39,39),(0x1751502da8aab3988608eb,39,46),(0x42b9840bde188d36d4fb,40,43),(0x3b2a12a152e15140e0e4b,40,51),(0x26fce3979374415930d1d,40,59),(0x71995fe841b2103807640,42,46),(0x40e75740fe345a218e9d1,42,59),(0xb96b0d98d6c5923a5ec,43,43),(0x6b954cd1d8a407903aa73,43,46),(0x4e53a6d6c0ad913fc8ba,43,52),(0x17dce359c2802a11a154,43,53),(0x385b65aad5a5c586d7391,43,59),(0x2f25a9fb27479cd781eb56,44,53),(0x3824bbfe1edb8383712a0b,44,55),(0x7bb57d31370851db390188,48,54),(0xf50c6f1e364549dced78e,49,57),(0x17a65067d6ec0da095e25,51,52),(0x111b4ad0c8fa7eeace4c9d,52,53),(0x372555acd32969585c1553,55,55),(0x282ba28c62cdb990ca646,58,58)]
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
theorem conclusion : AffineWireTree.Solves t132 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N132

namespace W113Vega13.C08.N133
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t133.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1002c478,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x9c7c61d,0x1010010000112,[.raw 2 0x1df7fd7 31 0x12c021e3b0539053814370f35233305321e22021e041d021c0c1232034b1b]⟩,⟨2,0xb8d8062,0x1010010000211,[.raw 2 0x1df7ff5 8 0x12c02013b020904]⟩,⟨2,0xa4abf4,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12c020904013b02]⟩,⟨2,0xab71f30,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,0x17e16ac,0x1020010101110,[.raw 2 0x1ff7757 16 0x131020304013a01370136013401330a]⟩,⟨2,0x9638000,0x1000120111100,[.raw 2 0x1fdf55f 21 0x53b0a390536053405311424041906181411013702]⟩,⟨2,0x55d39,0x1001201111001,[.raw 2 0x1f7d57d 8 0x12f020304012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t133.length) := [(0xe55de,0,0),(0x1cb24d,0,1),(0x1ca9ac,0,2),(0x1cad22,0,3),(0x1ca5c2,0,4),(0x1caeab,0,5),(0x1cab25,0,6),(0x1ca8cc,0,7),(0x1cad63,0,8),(0x1caa14,0,9),(0x1ca8ad,0,10),(0x1cb382,0,11),(0x1cb288,0,12),(0xe5507,1,1),(0x1cacc3,1,2),(0x1cabe1,1,3),(0x1ca933,1,4),(0x1caa6c,1,5),(0x41635bea,1,6),(0x1caa43,1,7),(0x1cabe2,1,8),(0x1ca973,1,9),(0x1cab7a,1,10),(0x1cabbd,1,11),(0x1cad29,1,12),(0x404a7fe1,1,44),(0x93cc50ea,1,52),(0x3adf2195,1,53),(0xf824cc96,1,54),(0x141ccb927,1,55),(0xa71fb5c3,1,57),(0xe56e5,2,2),(0x1cabb0,2,3),(0x1cacdb,2,4),(0x1caaad,2,5),(0x1cae33,2,6),(0x1cac46,2,7),(0x1caae4,2,8),(0x1cade1,2,9),(0x1caaef,2,10),(0x1cac30,2,11),(0x1cac4c,2,12),(0x3bdc70fd,2,46),(0x317210fc,2,49),(0x286b53f7,2,55),(0xe55b6,3,3),(0x1cad39,3,4),(0x1cab75,3,5),(0x1cab75,3,6),(0x1cab84,3,7),(0x1cab82,3,8),(0x1cab69,3,9),(0x1cab77,3,10),(0x1cab7c,3,11),(0x1cab82,3,12),(0x3c08bb8a,3,22),(0x4e36e2c2,3,23),(0x165c548e,3,28),(0x1b8c76b6,3,31),(0x457f1ce,3,33),(0xc1c8627,3,38),(0xf494507,3,39),(0x14b1e12,3,41),(0x85f6f35,3,43),(0x125ad1caa,3,51),(0xe55f4,4,4),(0x1cac6e,4,5),(0x1cae89,4,6),(0x1cb073,4,7),(0x1cacd9,4,8),(0x1caef2,4,9),(0x1caf8d,4,10),(0x1ca88e,4,11),(0x1ca93b,4,12),(0xe577d,5,5),(0x1ca9b8,5,6),(0x1ca7db,5,7),(0x1cabf5,5,8),(0x1ca96a,5,9),(0x1caf00,5,10),(0x1cac01,5,11),(0x1ca8d9,5,12),(0xe56a0,6,6),(0x1cae71,6,7),(0x1caad0,6,8),(0x1cadb1,6,9),(0x1cadf4,6,10),(0x1ca77d,6,11),(0x1ca863,6,12),(0x6d901580,6,46),(0x46dd051c,6,49),(0x66e3189,6,55),(0xe595c,7,7),(0x1cabb4,7,8),(0x1caefd,7,9),(0x1caa71,7,10),(0x1ca6bc,7,11),(0x1caa7e,7,12),(0xe561a,8,8),(0x1caacf,8,9),(0x1cab54,8,10),(0x1cab69,8,11),(0x1cabc4,8,12),(0xe5748,9,9),(0x1cac97,9,10),(0x1ca842,9,11),(0x1ca9cd,9,12),(0xd9e7a1bf,9,46),(0xe5773,10,10),(0x1cab01,10,11),(0x1ca745,10,12),(0xe578c,11,11),(0x1cae78,11,12),(0x7bc302a7,11,52),(0xe58a8,12,12),(0x2e45658,15,52),(0x2f708a4,19,52),(0x49ebcc,20,43),(0x5a0b7df,24,29),(0x15c1b4ff,24,49),(0x7da74b7,24,52),(0x13d111c,25,29),(0x22d86802,25,49),(0x295cfaeb,25,51),(0x75d5056,25,52),(0x33c0ce8,25,57),(0x3120acca,26,49),(0x5edb293,26,52),(0x10bfbfd6,27,49),(0x19815b20,29,35),(0x1921f0ee,29,51),(0x1d3adf2,29,52),(0x1c482aaa,30,52),(0x184f3a8d,31,49),(0x1ef1fb6,32,46),(0x23b5542,32,52),(0xe538be,34,43),(0x17594890,34,52),(0x2b805a64,35,46),(0x19e5f643,35,48),(0xc127756a,35,54),(0x6e99404f,35,55),(0x2ae52dc,36,43),(0x3431019d,39,46),(0x3a7cd154,39,49),(0x21295e39,39,55),(0x2cd0f,40,43),(0x4fc61ba,40,51),(0x6e180,43,43),(0x1773f4f,43,44),(0x22b669e,43,52),(0x442b46,43,56),(0xa95d41,43,57),(0x377eda40,44,55),(0x8b40a3d,46,50),(0x6619d122,46,51),(0x38dbfa0d,46,52),(0x11c6a500,46,57),(0x38b9c3e0,46,59),(0x1286d87d,48,55),(0xb9e8a54,49,51),(0x535d279e,49,58),(0x2f2736b1,49,59),(0x9c5692a,50,55),(0xaba23ac,55,55),(0x57215fd3,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x40b2ab,![2,2,0,0,-3,1,-1,-3,0,-1,-2,4,4]),(0x5c43e,![19,18,1,0,-26,7,-14,-31,2,-8,-18,40,36]),(0x5ba95,![19,-14,-40,0,2,23,-35,1,19,-23,11,-9,-8]),(0x82864,![40,19,-10,0,-23,4,-22,-26,1,-29,-15,24,20]),(0x41f69,![3,14,-40,0,7,20,6,22,36,-26,-6,-26,-11]),(0xdb5e1,![7,5,4,0,-3,-40,-2,40,3,9,-37,-10,33]),(0x4b28b,![36,-40,9,0,-6,-14,-24,8,0,-10,19,-30,-16])]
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
theorem conclusion : AffineWireTree.Solves t133 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N133

namespace W113Vega13.C08.N134
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t134.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,38828,0x110010001112,[.raw 2 0x35f7f57 8 0x139020104012f02]⟩,⟨2,0x579ca,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x4817f,0x1010010000112,[.raw 2 0x1df7fd7 25 0x12c02053905350f33052e0a23021e021d0412021114031415]⟩,⟨2,0x1b18e,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,12069,0x121011000011,[.raw 2 0x3775ff5 14 0x13702013901360134013301310a]⟩,⟨2,0x206c7,0x1020100111100,[.raw 2 0x1fdf55f 14 0x13901360134013301310a013702]⟩,⟨2,51154,0x1020010100110,[.raw 2 0x1ff77d7 14 0x13102013901370136013401330a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t134.length) := [(2625,0,0),(7041,0,1),(7279,0,2),(6028,0,3),(5380,0,4),(6226,0,5),(6184,0,6),(6405,0,7),(5523,0,8),(5999,0,9),(5945,0,10),(5758,0,11),(6425,0,12),(2328,1,1),(4968,1,2),(5993,1,3),(7313,1,4),(6421,1,5),(4963,1,6),(5468,1,7),(7556,1,8),(5474,1,9),(5624,1,10),(6339,1,11),(5192,1,12),(0x7f6ea,1,52),(0x118207,1,54),(0xb19a7,1,55),(2350,2,2),(5971,2,3),(7163,2,4),(6363,2,5),(4993,2,6),(5570,2,7),(7086,2,8),(5600,2,9),(6180,2,10),(6003,2,11),(5288,2,12),(0x21c825,2,46),(0x5f5948,2,49),(3100,3,3),(5952,3,4),(6182,3,5),(6174,3,6),(6253,3,7),(6175,3,8),(6193,3,9),(6251,3,10),(6222,3,11),(6187,3,12),(0x265b8,3,38),(0x179c27,3,39),(0xcc14e,3,51),(0x33be3b,3,55),(2566,4,4),(6690,4,5),(5892,4,6),(6795,4,7),(5045,4,8),(5795,4,9),(6071,4,10),(5234,4,11),(6813,4,12),(1937,5,5),(8118,5,6),(5003,5,7),(6027,5,8),(7547,5,9),(6707,5,10),(7439,5,11),(5521,5,12),(2064,6,6),(6703,6,7),(7333,6,8),(4893,6,9),(5679,6,10),(5550,6,11),(6135,6,12),(0x4aebd9,6,46),(0x243474,6,49),(2465,7,7),(7252,7,8),(6684,7,9),(6334,7,10),(7383,7,11),(5218,7,12),(2044,8,8),(6696,8,9),(6504,8,10),(5486,8,11),(7488,8,12),(2640,9,9),(5722,9,10),(5749,9,11),(6422,9,12),(0x44d3c2,9,46),(2740,10,10),(6307,10,11),(6308,10,12),(2476,11,11),(6911,11,12),(0x446e3d,11,35),(2539,12,12),(0x4b80f,13,51),(0x2da8b,13,57),(0x5410a,17,52),(0x1fdd7,19,52),(0x254f2,20,58),(0x9e57a,21,57),(0x81d9c,21,58),(3218,23,43),(0x3ead8,23,57),(0x7a7db,23,58),(7717,24,43),(0xa8e23,24,49),(7772,24,58),(11670,25,39),(0x71171,25,44),(91644,25,52),(0x3361d,25,58),(76750,26,49),(33502,26,52),(0x2c6fe,26,57),(68616,26,58),(51920,27,57),(0x5d33a,28,57),(0x86aa4,28,58),(0x355d3,30,52),(21189,30,58),(0x30ed8,32,44),(47236,32,51),(0x44961,32,52),(0xc531d,35,48),(0x196d58,35,49),(0x1c2bdb,35,52),(97426,35,53),(0x1e54a5,35,54),(0x337c99,35,55),(0xd0646,36,52),(650,38,43),(6717,38,51),(57155,39,43),(0x108eaa,39,46),(546,40,43),(20796,40,51),(36769,40,58),(16540,41,58),(18489,43,49),(43581,43,51),(40320,43,55),(2569,43,56),(0x4403e,44,46),(0x170a6d,45,52),(0x1d726,45,54),(0xe8d3f,45,55),(0x176477,46,49),(0x98fd8,46,50),(0x5b1d4,46,51),(0xb5003,46,52),(0x137a9c,46,55),(0x373fc,48,53),(0xab09a,48,55),(0x13ad90,49,51),(0x18d83e,51,54),(0x1c11c0,51,55),(0x15229e,52,53),(0xf6bf8,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(315,![11,10,-10,0,-15,11,-15,-24,1,-17,-12,40,30]),(169,![10,-15,-40,0,-3,23,-31,-1,25,-9,22,-16,-14]),(35770,![1,-1,-2,0,1,0,1,3,2,-1,1,-4,-2]),(0x1e4ed,![0,2,1,0,0,-4,1,3,-2,3,-1,-1,2]),(0x21c51,![0,1,1,0,0,0,-1,-2,-1,-1,-3,4,3]),(1081,![3,-31,-13,0,9,31,-40,0,34,-27,-23,0,-9]),(989,![13,-18,-12,0,29,-40,16,-40,32,16,4,35,-34])]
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
theorem conclusion : AffineWireTree.Solves t134 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N134

namespace W113Vega13.C08.N136
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t136.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x15618d58,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0xfeee499,0x1010010000112,[.raw 2 0x1df7fd7 25 0x12c020537053514330a2e052d0a2302200612021128031915]⟩,⟨2,0x8d14fd,0x1110010001112,[.raw 2 0x15f7f57 10 0x12c020b020306013302]⟩,⟨2,0x6fdf6a8,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,0x64f8220,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,0x86fca4b,0x1010010200110,[.raw 2 0x1df7fd7 25 0x131020537053514330a2e052d0a2302200612021128031915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t136.length) := [(0x4049a,0,0),(0x80887,0,1),(0x80bab,0,2),(0x80ef6,0,3),(0x80d8c,0,4),(0x81405,0,5),(0x80eaf,0,6),(0x80da5,0,7),(0x80ec7,0,8),(0x80eb5,0,9),(0x8118b,0,10),(0x80f10,0,11),(0x80e9b,0,12),(0x40585,1,1),(0x8131e,1,2),(0x80e9b,1,3),(0x808ab,1,4),(0x80efe,1,5),(0x80e6c,1,6),(0x81026,1,7),(0x80e9c,1,8),(0x80f0c,1,9),(0x8103e,1,10),(0x80aa1,1,11),(0x80ca6,1,12),(0x13d7c71,1,38),(0x896f9341,1,55),(0x406bc,2,2),(0x80e19,2,3),(0x80c64,2,4),(0x80c08,2,5),(0x80cb7,2,6),(0x80e39,2,7),(0x80f57,2,8),(0x8108b,2,9),(0x80aab,2,10),(0x80fe4,2,11),(0x80ef9,2,12),(0x406a8,3,3),(0x80e62,3,4),(0x80d12,3,5),(0x80d22,3,6),(0x80d0b,3,7),(0x80d24,3,8),(0x80d0b,3,9),(0x80d43,3,10),(0x80d48,3,11),(0x80d0b,3,12),(0x3caa6ed2,3,20),(0xe19bc4a,3,21),(0x17e9dadd,3,24),(0x40a72dbd,3,25),(0x103283eb,3,38),(0x68c5f0aa,3,39),(0x143c401ec,3,49),(0x6ef6298d,3,51),(0x19a1a4e83,3,55),(0xf5421b32,3,58),(0x407e1,4,4),(0x80f10,4,5),(0x80f7f,4,6),(0x80eb8,4,7),(0x80d8d,4,8),(0x80eb3,4,9),(0x80f4d,4,10),(0x80dc4,4,11),(0x80e6a,4,12),(0x403c4,5,5),(0x80c7b,5,6),(0x81007,5,7),(0x80ee5,5,8),(0x80c53,5,9),(0x80a95,5,10),(0x80be2,5,11),(0x80e35,5,12),(0x405a1,6,6),(0x80fe7,6,7),(0x80e96,6,8),(0x80e60,6,9),(0x80b70,6,10),(0x80bd3,6,11),(0x80d73,6,12),(0x404ee,7,7),(0x80b35,7,8),(0x80bcc,7,9),(0x81055,7,10),(0x80e22,7,11),(0x80ad6,7,12),(0x4056c,8,8),(0x80b41,8,9),(0x80efe,8,10),(0x80e87,8,11),(0x80d4f,8,12),(0x406f2,9,9),(0x80c72,9,10),(0x80e51,9,11),(0x80d3c,9,12),(0x3f5897e7,9,13),(0x12b95ad,9,38),(0xe1263706,9,46),(0xf9bad8a0,9,49),(0xec57f80,9,55),(0x4057c,10,10),(0x80cd9,10,11),(0x80e95,10,12),(0x405b8,11,11),(0x80cdc,11,12),(0x405be,12,12),(0x10aa8b21,13,56),(0xaaed0d5,13,57),(0x1ede0d77,13,58),(0xe84dc4,14,35),(0x31e596e8,14,46),(0x20c0eebe,17,49),(0x131bae95,17,52),(0x1f273928,17,55),(0x90e8481,20,46),(0x16d2999d,24,46),(0xabc81f3,24,52),(0x35e9007,25,52),(0xe2b1de,27,52),(0x18bf01f,29,32),(0x114b08a,29,38),(0x8b45ffd,30,52),(0x484a08e,31,52),(0x6579ad,32,43),(0x1426bc8c,32,46),(0x1e99bdff,32,52),(0x55c27f3,32,56),(0x36c878,32,57),(0xcc0ec35,35,38),(0x6765ee33,35,44),(0x11fcde3bf,35,45),(0x79d3fdc4,35,46),(0x31e41b16,35,49),(0x19138238,35,53),(0x2493436a,35,55),(0x14ee98,38,43),(0xed53f4,38,46),(0x1302848,38,56),(0x25aba30,38,57),(0x34121f8,38,58),(0x1755014,39,43),(0x1b67f,40,43),(0x5aacb1e,43,49),(0x1528f0c,43,51),(0x32c88e3,43,55),(0x7c7656,43,56),(0x1b2278e,43,57),(0x27bb96c,43,58),(0x81b92c6d,45,52),(0x29886027,45,53),(0x3b6c9cdc,45,55),(0x4e11a547,46,46),(0x86ee57c5,46,49),(0x11df5463,46,50),(0x29b0240e,46,52),(0xad2ed122,46,58),(0xa0b029a,49,51),(0x4dc808ba,49,56),(0xa1766f6e,49,57),(0xfe66dc25,49,58),(0x1c2dcfac,51,52),(0x8e62ba14,51,55),(0x7b496501,52,53),(0x87af661,52,55),(0x1e6ccf1e,52,58),(0x13aaa021,53,58),(0x37421e09,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7a02e,![3,-10,-40,0,7,18,-2,14,23,-17,27,-26,-21]),(0x16b21ba,![1,0,1,0,-1,-3,2,4,2,-1,-3,-4,1]),(95338,![9,15,-34,0,-9,20,-15,-32,12,-17,4,40,18]),(0x19884f,![8,1,40,0,-8,-19,15,-4,-30,-2,-10,9,13]),(0x1d4a0b,![5,-34,15,0,3,-19,-4,31,9,8,-1,-40,-12]),(0x563a3,![32,4,-14,0,1,-33,40,-25,15,-12,23,-4,-29]),(0x62020,![29,26,-23,0,8,-40,-16,23,14,5,-39,9,24])]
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
theorem conclusion : AffineWireTree.Solves t136 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N136

namespace W113Vega13.C08.N138
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t138.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x4f192,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,29920,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,0x4ec52,0x1010010000112,[.raw 2 0x1df7fd7 29 0x12c024b3b05355033032b021f201e041c021a20122011018c0301a517]⟩,⟨2,86764,0x1000101111102,[.raw 2 0x1fdd55f 30 0x3c335f2c012b6e2432230420021f041902122411280601b4035a19013b02]⟩,⟨2,0x22fe5,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,52871,0x1001201111001,[.raw 2 0x1f7d57d 8 0x12f020304012e02]⟩,⟨2,40483,0x1000101110102,[.raw 2 0x1fdd5df 29 0x3c335f2c012b6e2432230420021f04190212241128065a17013b020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t138.length) := [(20995,0,0),(43139,0,1),(43257,0,2),(42399,0,3),(42086,0,4),(42367,0,5),(42420,0,6),(42310,0,7),(42310,0,8),(42273,0,9),(42272,0,10),(42473,0,11),(42421,0,12),(21211,1,1),(42272,1,2),(42336,1,3),(42891,1,4),(42400,1,5),(42281,1,6),(41935,1,7),(42135,1,8),(42232,1,9),(42019,1,10),(42974,1,11),(42700,1,12),(0xa9552,1,49),(0x149777,1,52),(21001,2,2),(42343,2,3),(42961,2,4),(42552,2,5),(42113,2,6),(41783,2,7),(42289,2,8),(42210,2,9),(42147,2,10),(42810,2,11),(42570,2,12),(0x5323df,2,49),(21268,3,3),(42385,3,4),(42526,3,5),(42525,3,6),(42541,3,7),(42540,3,8),(42542,3,9),(42530,3,10),(42533,3,11),(42536,3,12),(0x389da,3,21),(0x1edbd9,3,25),(0x17f37e,3,32),(0x119694,3,39),(0x481f1,3,40),(11547,3,43),(0x121e69,3,49),(0x170cea,3,51),(0x116779,3,52),(21110,4,4),(42427,4,5),(42322,4,6),(42376,4,7),(42478,4,8),(42335,4,9),(42488,4,10),(42101,4,11),(42213,4,12),(21177,5,5),(42679,5,6),(42701,5,7),(42400,5,8),(42557,5,9),(42409,5,10),(42586,5,11),(42568,5,12),(21208,6,6),(42416,6,7),(42648,6,8),(42541,6,9),(42630,6,10),(42493,6,11),(42497,6,12),(0x4bf6c,6,39),(0x51dd18,6,46),(0x33047c,6,49),(0xb2051,6,52),(0x73a7d,6,55),(21420,7,7),(42964,7,8),(42733,7,9),(43098,7,10),(41763,7,11),(42091,7,12),(21328,8,8),(42676,8,9),(42768,8,10),(42047,8,11),(42265,8,12),(21303,9,9),(42747,9,10),(42268,9,11),(42368,9,12),(0xfaada,9,46),(21462,10,10),(41791,10,11),(42147,10,12),(21921,11,11),(43296,11,12),(21477,12,12),(0x82d9a,13,51),(0x3faba,13,59),(0x2ffe0,14,59),(60686,17,32),(0x980e1,17,52),(0x1c22a,17,59),(2024,19,59),(18701,23,57),(0xc2a3a,24,49),(0x2e410,25,48),(18291,25,49),(0x8b0c2,25,51),(0x366b2,25,52),(48065,25,59),(0x36618,26,52),(0x4954a,26,59),(49997,27,59),(0x57a1d,30,52),(40715,32,32),(8426,32,43),(12935,32,46),(0x3b005,32,48),(41687,32,50),(0x821be,32,51),(0x54229,32,52),(34821,32,56),(64124,32,58),(0x6ddec,32,59),(0x30f55,33,59),(0xf0b69,35,36),(0x1a482c,35,46),(0x3a01a8,35,49),(0x337782,35,54),(0x33ae5c,35,55),(24998,36,43),(0x18d6f1,36,51),(0x44f35,36,57),(0x2f075,36,58),(6159,37,43),(20027,38,48),(0xe412a,39,46),(1639,40,43),(4909,40,51),(73371,40,57),(94986,43,49),(29904,43,55),(40,43,59),(0x2642f,44,57),(0x1962fe,45,52),(0x88bfa,46,46),(0x1a65ba,46,49),(0x402a5,46,50),(0x90d2a,46,51),(0xa115f,46,52),(0x8a6c8,46,55),(0x2b6e2,48,58),(1802,49,52),(0x92da4,51,58),(0xe6ddb,52,53),(0x3641f,52,55),(0x582d2,55,55),(0x46b96,55,57),(0x62e10,57,57),(0x55aef,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2122,![4,19,14,0,-7,2,-2,-25,-15,-9,-23,40,23]),(1221,![10,-7,-40,0,-10,32,-28,-37,19,-5,14,2,-1])]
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
theorem conclusion : AffineWireTree.Solves t138 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N138

namespace W113Vega13.C08.N139
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t139
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t139.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x28b81,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x403b5,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d02013b020904]⟩,⟨2,0x38f50,0x1010010000112,[.raw 2 0x1df7fd7 31 0x12c022d3a28370a355a330a32232d022b0a23161e12121011019603018c19]⟩,⟨2,0x3287c,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13b013a012d06013702]⟩,⟨2,36649,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,4686,0x1001201111001,[.raw 2 0x1f7d57d 8 0x12f020304012e02]⟩,⟨2,88518,0x1010010200110,[.raw 2 0x1df7fd7 31 0x131022d3a28370a355a330a32232d022b0a23161e12121011019603018c19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t139.length) := [(15041,0,0),(29554,0,1),(30466,0,2),(30441,0,3),(30736,0,4),(30024,0,5),(31283,0,6),(30562,0,7),(30076,0,8),(31019,0,9),(30761,0,10),(30458,0,11),(30530,0,12),(15330,1,1),(30864,1,2),(30425,1,3),(29826,1,4),(30356,1,5),(30767,1,6),(30444,1,7),(30362,1,8),(30689,1,9),(30523,1,10),(30446,1,11),(30526,1,12),(0x160783,1,52),(0x3be12a,1,58),(14949,2,2),(30474,2,3),(29808,2,4),(30970,2,5),(29603,2,6),(30390,2,7),(30954,2,8),(29897,2,9),(30179,2,10),(30410,2,11),(30428,2,12),(15156,3,3),(30475,3,4),(30286,3,5),(30313,3,6),(30310,3,7),(30273,3,8),(30298,3,9),(30305,3,10),(30319,3,11),(30272,3,12),(0x15284f,3,15),(0xe6797,3,22),(0xb7402,3,23),(0x155164,3,27),(0xe1a10,3,32),(9090,3,38),(95495,3,40),(0x1f0f4d,3,47),(0x36824,3,51),(15302,4,4),(30482,4,5),(30399,4,6),(30490,4,7),(30516,4,8),(30415,4,9),(30465,4,10),(30432,4,11),(30450,4,12),(14968,5,5),(30895,5,6),(30326,5,7),(29946,5,8),(30663,5,9),(30463,5,10),(30338,5,11),(30278,5,12),(14599,6,6),(30211,6,7),(30817,6,8),(29540,6,9),(29930,6,10),(30237,6,11),(30203,6,12),(0x27fbce,6,46),(0x78c75,6,52),(0x15011d,6,55),(15127,7,7),(30320,7,8),(30231,7,9),(30247,7,10),(30338,7,11),(30298,7,12),(14971,8,8),(30643,8,9),(30447,8,10),(30312,8,11),(30318,8,12),(14882,9,9),(30038,9,10),(30277,9,11),(30201,9,12),(15088,10,10),(30307,10,11),(30255,10,12),(15152,11,11),(30302,11,12),(15105,12,12),(0x7bfb3,17,49),(95,20,43),(0x2cb56,20,46),(0x360f3,21,49),(0x3ac1c,23,46),(0x6e93b,24,49),(0x41471,24,55),(0x1a495,24,57),(0x2beb9,25,39),(82739,25,49),(0x62280,25,51),(0x23a13,25,52),(5706,25,55),(0x62f98,26,49),(0x1854f8,29,35),(0x1d33d,29,46),(0x3a1dd,29,59),(65754,30,49),(0x2c358,30,52),(0x4f426,31,49),(0x2833b,32,39),(16183,32,43),(0x2c2cc,32,44),(7843,34,43),(0x58de1a,35,36),(8612,35,44),(0x1d3e80,35,49),(0x1295c1,35,52),(0x1ca1c1,35,55),(68983,35,58),(68913,36,43),(0xfbd97,36,46),(0x256e02,36,51),(40957,36,57),(51974,38,57),(4609,39,40),(8376,39,43),(0x6c719,39,55),(1041,40,43),(21478,40,51),(36295,40,57),(0x1ac32,43,44),(10983,43,50),(9960,43,51),(3044,43,52),(19366,43,56),(74501,43,58),(0x14e1d5,44,46),(0x49680,44,57),(0x2b3a1d,45,49),(0xe172b,45,52),(0x4319a5,45,55),(0x363e8,45,58),(0xe957c,46,46),(0x18c763,46,50),(0x1da2a9,46,51),(0x1bed67,46,52),(0x9aecd,48,58),(0x112c7c,49,56),(0x1cb8cf,49,59),(18163,51,52),(0x2d9417,51,55),(0x3dc6a,51,58),(0x19d5b7,52,55),(0x9d271,52,57),(0x59566,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1d09a,![1,2,2,0,-2,0,1,-3,-1,-2,-3,4,3]),(54994,![3,1,-3,0,0,2,-4,0,2,-3,-1,0,0]),(123,![31,10,-33,0,-2,22,-40,-3,21,-27,-13,-2,-3]),(0x54f80,![3,4,-1,0,0,-3,2,2,-1,0,0,-2,0])]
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
theorem conclusion : AffineWireTree.Solves t139 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N139

namespace W113Vega13.C08.N141
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t141.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x41655,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,70390,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,94315,0x110010000211,[.raw 2 0x35f7ff5 10 0x12d0201370209020606]⟩,⟨2,0x18af0,0x1010010000112,[.raw 2 0x1df7fd7 25 0x12c02053805350f33052e0a23021e021d041202111e031415]⟩,⟨2,1941,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0206040137020904]⟩,⟨2,36895,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13702012d0209020606]⟩,⟨2,0x384d6,0x1000100121100,[.raw 2 0x1fdf75f 21 0x137020538052e0220021d0419020d0a0914030a11]⟩,⟨2,20692,0x1001201111001,[.raw 2 0x1f7d57d 8 0x12f020304012e02]⟩,⟨2,0x25f1b,0x1010010200110,[.raw 2 0x1df7fd7 25 0x13102053805350f33052e0a23021e021d041202111e031415]⟩,⟨2,20769,0x101101211001,[.raw 2 0x375dd7d 25 0x53805350f33052e0a23021e021d041202111e031415013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t141.length) := [(903,0,0),(670,0,1),(1183,0,2),(1338,0,3),(816,0,4),(1608,0,5),(636,0,6),(1142,0,7),(809,0,8),(1023,0,9),(1599,0,10),(1550,0,11),(679,0,12),(492,1,1),(1741,1,2),(1158,1,3),(1156,1,4),(1799,1,5),(45358,1,6),(340,1,7),(1048,1,8),(1465,1,9),(1161,1,10),(2070,1,11),(1197,1,12),(0xa84ba,1,13),(0x138526,1,36),(0x5b16c,1,46),(0x3230a,1,52),(0xc731e,1,54),(0xd3e10,1,56),(1027,2,2),(1171,2,3),(1119,2,4),(674,2,5),(1666,2,6),(500,2,7),(838,2,8),(1554,2,9),(809,2,10),(1930,2,11),(2007,2,12),(600,3,3),(1315,3,4),(1225,3,5),(1223,3,6),(1217,3,7),(1216,3,8),(1217,3,9),(1218,3,10),(1218,3,11),(1234,3,12),(0x45a8a,3,13),(0x1430c7,3,21),(0x87786,3,22),(0x500a0,3,23),(0xe6b00,3,27),(0xa9fe8,3,28),(72059,3,38),(0x6493e,3,39),(0x19f2b,3,40),(24215,3,41),(54513,3,43),(0x42d84a,3,52),(710,4,4),(1516,4,5),(1144,4,6),(1370,4,7),(1467,4,8),(1213,4,9),(1243,4,10),(1026,4,11),(1091,4,12),(331,5,5),(1381,5,6),(1886,5,7),(1507,5,8),(1006,5,9),(1039,5,10),(604,5,11),(1527,5,12),(747,6,6),(1105,6,7),(1341,6,8),(1467,6,9),(1231,6,10),(1232,6,11),(1302,6,12),(0x1446e5,6,46),(0x445d75,6,49),(981,7,7),(1771,7,8),(1215,7,9),(1812,7,10),(423,7,11),(323,7,12),(939,8,8),(1297,8,9),(1405,8,10),(460,8,11),(870,8,12),(715,9,9),(1136,9,10),(1053,9,11),(1460,9,12),(0x5bf838,9,49),(756,10,10),(629,10,11),(941,10,12),(1168,11,11),(2202,11,12),(839,12,12),(1206,14,43),(0xaef21,16,35),(0x2c1bb,17,49),(28182,18,29),(0x2d096,20,25),(9450,20,32),(0x88150,20,35),(295,20,43),(0x4f859,20,46),(8189,24,51),(50854,25,25),(0x35d7f,25,29),(0x7a138,25,36),(0x30259,25,39),(10538,25,40),(0x248df,25,44),(0x9e7a2,25,49),(78142,25,51),(0x1e2b5,25,52),(0x25655,29,29),(72115,29,34),(0x3ead8,29,35),(0x25c9b,29,37),(11742,29,40),(35163,29,49),(4922,29,53),(0x40c34,29,56),(0x2999cb,35,36),(0x8c2c9,35,44),(0xa61bd,35,48),(0x8bed0,35,49),(0x13987b,35,52),(0x7ce5d,35,55),(9955,37,43),(0x15b977,39,46),(40779,40,51),(8416,43,44),(15587,43,49),(1022,43,53),(0xf504d,44,46),(0x18e40,45,49),(0x5d228,46,48),(0xadb99,46,49),(0x1e0720,46,50),(0xfc9f7,46,51),(0x1f67ce,46,52),(0xff20c,46,55),(0x12df68,49,52),(0x225384,49,56),(63487,51,53),(91303,52,52),(37691,52,53),(0x6d9e6,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(298,![14,21,13,0,-26,12,-11,-32,-4,-3,-30,40,21]),(231,![10,-13,-40,0,0,16,-15,23,18,-2,23,-31,-29]),(578,![27,32,-11,0,5,-40,10,24,1,-8,-10,-22,19]),(907,![6,-12,-3,0,-5,-7,13,29,17,11,13,-40,-16]),(650,![5,-13,-40,0,16,13,-8,35,21,-19,6,-26,-23]),(1411,![40,-6,-4,0,-10,-12,-14,1,-22,-12,6,10,-7])]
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
theorem conclusion : AffineWireTree.Solves t141 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N141

namespace W113Vega13.C08.N143
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t143.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2dfb6,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,19934,0x110010000211,[.raw 2 0x35f7ff5 10 0x12d020139020c020606]⟩,⟨2,99552,0x1010010000211,[.raw 2 0x1df7ff5 10 0x12c020139020b020606]⟩,⟨2,28118,0x1010010000112,[.raw 2 0x1df7fd7 10 0x12c020133020b020306]⟩,⟨2,0x3935e,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13702012d0209020606]⟩,⟨2,481,0x1201101111000,[.raw 2 0x1f5d57f 6 0x13602012d02]⟩,⟨2,42578,0x1010010201110,[.raw 2 0x1df7f57 10 0x1310203040133020b04]⟩,⟨2,35324,0x1001201111001,[.raw 2 0x1f7d57d 8 0x12f020304012e02]⟩,⟨2,0x2caab,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,0x264ef,0x1010010200110,[.raw 2 0x1df7fd7 10 0x131020133020b020306]⟩,⟨2,8620,0x1000101111200,[.raw 2 0x1fdd57f 10 0x137020604012d020904]⟩,⟨2,2852,0x1100111200,[.raw 2 0x3f5f57f 10 0x13902012c020b020606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t143.length) := [(3747,0,0),(9236,0,1),(8961,0,2),(8428,0,3),(9235,0,4),(8100,0,5),(8128,0,6),(8332,0,7),(9352,0,8),(9616,0,9),(7588,0,10),(7437,0,11),(8221,0,12),(3837,1,1),(8014,1,2),(8411,1,3),(7691,1,4),(8579,1,5),(8970,1,6),(8968,1,7),(7716,1,8),(7362,1,9),(9267,1,10),(8972,1,11),(8685,1,12),(0x3ff0a,1,46),(3619,2,2),(8450,2,3),(8770,2,4),(9450,2,5),(7255,2,6),(7971,2,7),(7799,2,8),(7902,2,9),(9626,2,10),(9172,2,11),(7570,2,12),(4233,3,3),(8493,3,4),(8454,3,5),(8437,3,6),(8420,3,7),(8473,3,8),(8441,3,9),(8441,3,10),(8451,3,11),(8447,3,12),(0xaccd4,3,13),(0x38c21,3,25),(0x2268f,3,26),(0x147898,3,27),(39187,3,38),(0x182e77,3,39),(0x16bc92,3,44),(0x26b8cd,3,45),(0x48130b,3,49),(0x21a87a,3,52),(0xd670f,3,57),(3541,4,4),(8106,4,5),(9859,4,6),(9087,4,7),(7802,4,8),(7337,4,9),(8591,4,10),(9068,4,11),(9566,4,12),(3738,5,5),(9850,5,6),(9107,5,7),(9040,5,8),(8753,5,9),(7513,5,10),(7693,5,11),(9280,5,12),(2799,6,6),(6838,6,7),(8256,6,8),(0x219106,6,9),(9096,6,10),(9093,6,11),(6819,6,12),(0x984ab,6,44),(0x2c12d9,6,46),(0x2099e2,6,49),(0x6102a,6,50),(3648,7,7),(8261,7,8),(8862,7,9),(8488,7,10),(9079,7,11),(7775,7,12),(3708,8,8),(7318,8,9),(9373,8,10),(9702,8,11),(8494,8,12),(3430,9,9),(9481,9,10),(9520,9,11),(8913,9,12),(0x34376,9,44),(0xa2fda,9,49),(3514,10,10),(7616,10,11),(8993,10,12),(3380,11,11),(8322,11,12),(3603,12,12),(59191,13,44),(61974,13,48),(0x2345e,13,49),(0x19a38,13,55),(0x4c95a,13,56),(53338,13,57),(57603,14,14),(0x38647,14,35),(0x889ba,14,46),(30961,20,25),(16205,20,35),(589,20,43),(64922,21,46),(47413,22,46),(1917,25,29),(0x5ca00,25,44),(3109,25,46),(0xad18e,25,49),(0x24b4d,25,57),(7392,29,29),(2634,29,39),(0x4fd5b,29,44),(0x8d66a,29,46),(3320,29,49),(0x45b83,30,46),(66316,34,43),(0x168fab,35,49),(0x1aad3c,35,50),(0x214d81,35,52),(0x2f332a,35,54),(0x4b88e,36,57),(0x8e224,37,45),(29310,38,44),(8686,38,48),(5569,38,55),(35632,38,56),(27948,38,57),(0x3ed9a,39,46),(22180,40,57),(0x44ea0,44,44),(0xe7b43,44,45),(0xa8f7f,45,46),(0x1cdfe6,45,49),(0x21f603,46,49),(0xdb381,46,52),(0x229aeb,46,57),(0x97526,49,49),(0x12b9cb,49,57),(43803,51,51),(90544,52,52),(0x3732c,52,53),(0x97664,52,55),(64871,52,57),(0x1b6ca,53,55),(0x4aa5c,54,57),(31767,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1287,![1,19,20,0,-15,-3,-13,-35,-13,7,-30,40,26]),(1241,![18,-2,10,0,-37,4,-5,0,-6,40,13,-9,-14]),(60,![17,-10,-33,0,6,31,-40,-20,-24,-17,32,30,-22]),(51,![29,-27,1,0,-40,-7,40,22,-24,-40,15,21,27])]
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
theorem conclusion : AffineWireTree.Solves t143 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N143

namespace W113Vega13.C08.N144
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t144.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,25633,0x110010000211,[.raw 2 0x35f7ff5 10 0x12d0201370209020606]⟩,⟨2,0x5f242,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,83491,0x1010010000112,[.raw 2 0x1df7fd7 10 0x12c020133020b020306]⟩,⟨2,8387,0x1001100111200,[.raw 2 0x1f5f57f 10 0x137020904012d020604]⟩,⟨2,0x2a135,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13702012d0209020606]⟩,⟨2,0x198e2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x137020139020904]⟩,⟨2,30546,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,11863,0x1001201111001,[.raw 2 0x1f7d57d 8 0x12f020304012e02]⟩,⟨2,0x281ac,0x1010010200110,[.raw 2 0x1df7fd7 10 0x131020133020b020306]⟩,⟨2,9099,0x101101211001,[.raw 2 0x375dd7d 10 0x133020b020306013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t144.length) := [(1971,0,0),(3486,0,1),(3518,0,2),(3862,0,3),(3911,0,4),(3898,0,5),(3947,0,6),(3935,0,7),(3903,0,8),(3884,0,9),(3908,0,10),(3828,0,11),(3872,0,12),(2050,1,1),(4140,1,2),(3877,1,3),(3309,1,4),(3811,1,5),(4005,1,6),(3827,1,7),(3732,1,8),(3898,1,9),(3810,1,10),(4022,1,11),(4034,1,12),(2151,2,2),(3874,2,3),(3054,2,4),(3739,2,5),(4145,2,6),(3962,2,7),(3449,2,8),(4041,2,9),(3891,2,10),(3997,2,11),(4261,2,12),(0x1e12a0,2,46),(1898,3,3),(3867,3,4),(3756,3,5),(3781,3,6),(3746,3,7),(3772,3,8),(3773,3,9),(3764,3,10),(3777,3,11),(3744,3,12),(0x33fbf,3,13),(0x84903,3,14),(0x8b858,3,20),(0xffb49,3,21),(0xc8d67,3,23),(16042,3,26),(16153,3,27),(0x3a25a,3,31),(0xe2dd0,3,33),(96333,3,38),(0x1d074,3,41),(0x24dcb2,3,52),(2494,4,4),(4200,4,5),(2968,4,6),(3763,4,7),(4356,4,8),(3281,4,9),(3879,4,10),(3507,4,11),(3372,4,12),(1955,5,5),(3389,5,6),(3771,5,7),(3822,5,8),(3491,5,9),(3776,5,10),(3549,5,11),(3688,5,12),(2430,6,6),(3720,6,7),(3614,6,8),(4455,6,9),(3723,6,10),(4327,6,11),(4025,6,12),(0x4c574,6,25),(69271,6,29),(0x2dafcf,6,46),(0x605994,6,49),(38722,6,53),(2021,7,7),(3678,7,8),(3775,7,9),(3876,7,10),(3444,7,11),(3779,7,12),(2142,8,8),(3635,8,9),(3736,8,10),(3675,8,11),(3317,8,12),(2239,9,9),(3889,9,10),(4171,9,11),(3820,9,12),(0x6e61f,9,25),(0x1d9b03,9,44),(0x319cc4,9,46),(0x278353,9,49),(1918,10,10),(3648,10,11),(3713,10,12),(2238,11,11),(3929,11,12),(2121,12,12),(0x2c82c,14,29),(0x2700c,16,35),(12732,17,29),(0x8bb19,20,35),(1103,20,46),(4026,24,56),(0x1c3bd,25,39),(0x38914,25,44),(0x4b602,25,49),(84443,25,50),(0x2cb7a,25,51),(0x1e1eb,25,52),(56049,25,55),(0x3f384,25,56),(48451,29,32),(0x4e878,29,49),(0x3d59e,29,55),(7648,29,57),(0xcc9b0,34,35),(0x418d0,35,37),(59512,35,42),(0x4cfa0,35,44),(0x3bb41,35,48),(0x11b7b9,35,49),(0x187a45,35,50),(0x12733d,35,52),(0x90a3a,35,55),(24741,38,49),(0x10047c,39,46),(1862,40,43),(44683,40,51),(57279,40,56),(36552,43,49),(43230,43,56),(12926,43,57),(0x17a979,44,46),(40314,44,53),(0x76f26,45,45),(0x7f809,45,57),(0x277477,46,49),(0x13bc2f,46,50),(0x13a75e,46,51),(0x15145f,46,52),(0x14422f,46,55),(0x8144d,46,56),(0x28f22,48,53),(0x59174,49,52),(0xad897,49,53),(8152,51,53),(0x6d920,51,57),(0x501eb,53,56),(71789,54,56),(0x51835,55,56),(0x3adbd,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3079,![1,2,1,0,-3,1,-1,-3,0,0,-3,4,2]),(1992,![10,-11,-6,0,-8,-3,10,31,14,9,13,-40,-18]),(679,![2,0,-15,0,25,10,-16,-6,23,-40,-15,-14,-8]),(2819,![3,-3,-27,0,12,-15,25,-22,40,28,-5,31,-40]),(1410,![2,10,16,0,-39,-13,40,-1,-13,17,-5,19,19])]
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
theorem conclusion : AffineWireTree.Solves t144 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N144

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve144 : AffineWireTree.Solves t144 goal := N144.conclusion
theorem solve143 : AffineWireTree.Solves t143 goal := N143.conclusion
theorem solve142 : AffineWireTree.Solves t142 goal := AffineWireTree.combine t142 l142 goal solve143 solve144
theorem solve141 : AffineWireTree.Solves t141 goal := N141.conclusion
theorem solve140 : AffineWireTree.Solves t140 goal := AffineWireTree.combine t140 l140 goal solve141 solve142
theorem solve139 : AffineWireTree.Solves t139 goal := N139.conclusion
theorem solve138 : AffineWireTree.Solves t138 goal := N138.conclusion
theorem solve137 : AffineWireTree.Solves t137 goal := AffineWireTree.combine t137 l137 goal solve138 solve139
theorem solve136 : AffineWireTree.Solves t136 goal := N136.conclusion
theorem solve135 : AffineWireTree.Solves t135 goal := AffineWireTree.combine t135 l135 goal solve136 solve137
theorem solve134 : AffineWireTree.Solves t134 goal := N134.conclusion
theorem solve133 : AffineWireTree.Solves t133 goal := N133.conclusion
theorem solve132 : AffineWireTree.Solves t132 goal := N132.conclusion
theorem solve131 : AffineWireTree.Solves t131 goal := AffineWireTree.combine t131 l131 goal solve132 solve133
theorem solve130 : AffineWireTree.Solves t130 goal := AffineWireTree.combine t130 l130 goal solve131 solve134
theorem solve129 : AffineWireTree.Solves t129 goal := AffineWireTree.combine t129 l129 goal solve130 solve135
theorem solve128 : AffineWireTree.Solves t128 goal := N128.conclusion
theorem solve127 : AffineWireTree.Solves t127 goal := AffineWireTree.combine t127 l127 goal solve128 solve129
theorem solve126 : AffineWireTree.Solves t126 goal := AffineWireTree.combine t126 l126 goal solve127 solve140
theorem solve125 : AffineWireTree.Solves t125 goal := N125.conclusion
theorem solve124 : AffineWireTree.Solves t124 goal := N124.conclusion
theorem solve123 : AffineWireTree.Solves t123 goal := AffineWireTree.combine t123 l123 goal solve124 solve125
theorem solve122 : AffineWireTree.Solves t122 goal := N122.conclusion
theorem solve121 : AffineWireTree.Solves t121 goal := AffineWireTree.combine t121 l121 goal solve122 solve123
theorem solve120 : AffineWireTree.Solves t120 goal := AffineWireTree.combine t120 l120 goal solve121 solve126
theorem solve119 : AffineWireTree.Solves t119 goal := N119.conclusion
theorem solve118 : AffineWireTree.Solves t118 goal := N118.conclusion
theorem solve117 : AffineWireTree.Solves t117 goal := AffineWireTree.combine t117 l117 goal solve118 solve119
theorem solve116 : AffineWireTree.Solves t116 goal := N116.conclusion
theorem solve115 : AffineWireTree.Solves t115 goal := N115.conclusion
theorem solve114 : AffineWireTree.Solves t114 goal := AffineWireTree.combine t114 l114 goal solve115 solve116
theorem solve113 : AffineWireTree.Solves t113 goal := N113.conclusion
theorem solve112 : AffineWireTree.Solves t112 goal := AffineWireTree.combine t112 l112 goal solve113 solve114
theorem solve111 : AffineWireTree.Solves t111 goal := AffineWireTree.combine t111 l111 goal solve112 solve117
theorem solve110 : AffineWireTree.Solves t110 goal := AffineWireTree.combine t110 l110 goal solve111 solve120
theorem solve109 : AffineWireTree.Solves t109 goal := N109.conclusion
theorem solve108 : AffineWireTree.Solves t108 goal := N108.conclusion
theorem solve107 : AffineWireTree.Solves t107 goal := N107.conclusion
theorem solve106 : AffineWireTree.Solves t106 goal := AffineWireTree.combine t106 l106 goal solve107 solve108
theorem solve105 : AffineWireTree.Solves t105 goal := AffineWireTree.combine t105 l105 goal solve106 solve109
theorem solve104 : AffineWireTree.Solves t104 goal := N104.conclusion
theorem solve103 : AffineWireTree.Solves t103 goal := AffineWireTree.combine t103 l103 goal solve104 solve105
theorem solve102 : AffineWireTree.Solves t102 goal := N102.conclusion
theorem solve101 : AffineWireTree.Solves t101 goal := N101.conclusion
theorem solve100 : AffineWireTree.Solves t100 goal := N100.conclusion
theorem solve99 : AffineWireTree.Solves t99 goal := N99.conclusion
theorem solve98 : AffineWireTree.Solves t98 goal := AffineWireTree.combine t98 l98 goal solve99 solve100
theorem solve97 : AffineWireTree.Solves t97 goal := AffineWireTree.combine t97 l97 goal solve98 solve101
theorem solve96 : AffineWireTree.Solves t96 goal := AffineWireTree.combine t96 l96 goal solve97 solve102
theorem solve95 : AffineWireTree.Solves t95 goal := N95.conclusion
theorem solve94 : AffineWireTree.Solves t94 goal := AffineWireTree.combine t94 l94 goal solve95 solve96
theorem solve93 : AffineWireTree.Solves t93 goal := N93.conclusion
theorem solve92 : AffineWireTree.Solves t92 goal := N92.conclusion
theorem solve91 : AffineWireTree.Solves t91 goal := AffineWireTree.combine t91 l91 goal solve92 solve93
theorem solve90 : AffineWireTree.Solves t90 goal := N90.conclusion
theorem solve89 : AffineWireTree.Solves t89 goal := N89.conclusion
theorem solve88 : AffineWireTree.Solves t88 goal := N88.conclusion
theorem solve87 : AffineWireTree.Solves t87 goal := AffineWireTree.combine t87 l87 goal solve88 solve89
theorem solve86 : AffineWireTree.Solves t86 goal := AffineWireTree.combine t86 l86 goal solve87 solve90
theorem solve85 : AffineWireTree.Solves t85 goal := AffineWireTree.combine t85 l85 goal solve86 solve91
theorem solve84 : AffineWireTree.Solves t84 goal := N84.conclusion
theorem solve83 : AffineWireTree.Solves t83 goal := AffineWireTree.combine t83 l83 goal solve84 solve85
theorem solve82 : AffineWireTree.Solves t82 goal := AffineWireTree.combine t82 l82 goal solve83 solve94
theorem solve81 : AffineWireTree.Solves t81 goal := AffineWireTree.combine t81 l81 goal solve82 solve103
theorem solve80 : AffineWireTree.Solves t80 goal := AffineWireTree.combine t80 l80 goal solve81 solve110
theorem solve79 : AffineWireTree.Solves t79 goal := N79.conclusion
theorem solve78 : AffineWireTree.Solves t78 goal := N78.conclusion
theorem solve77 : AffineWireTree.Solves t77 goal := AffineWireTree.combine t77 l77 goal solve78 solve79
theorem solve76 : AffineWireTree.Solves t76 goal := N76.conclusion
theorem solve75 : AffineWireTree.Solves t75 goal := N75.conclusion
theorem solve74 : AffineWireTree.Solves t74 goal := AffineWireTree.combine t74 l74 goal solve75 solve76
theorem solve73 : AffineWireTree.Solves t73 goal := N73.conclusion
theorem solve72 : AffineWireTree.Solves t72 goal := AffineWireTree.combine t72 l72 goal solve73 solve74
theorem solve71 : AffineWireTree.Solves t71 goal := AffineWireTree.combine t71 l71 goal solve72 solve77
theorem solve70 : AffineWireTree.Solves t70 goal := N70.conclusion
theorem solve69 : AffineWireTree.Solves t69 goal := N69.conclusion
theorem solve68 : AffineWireTree.Solves t68 goal := AffineWireTree.combine t68 l68 goal solve69 solve70
theorem solve67 : AffineWireTree.Solves t67 goal := N67.conclusion
theorem solve66 : AffineWireTree.Solves t66 goal := AffineWireTree.combine t66 l66 goal solve67 solve68
theorem solve65 : AffineWireTree.Solves t65 goal := N65.conclusion
theorem solve64 : AffineWireTree.Solves t64 goal := N64.conclusion
theorem solve63 : AffineWireTree.Solves t63 goal := AffineWireTree.combine t63 l63 goal solve64 solve65
theorem solve62 : AffineWireTree.Solves t62 goal := N62.conclusion
theorem solve61 : AffineWireTree.Solves t61 goal := AffineWireTree.combine t61 l61 goal solve62 solve63
theorem solve60 : AffineWireTree.Solves t60 goal := N60.conclusion
theorem solve59 : AffineWireTree.Solves t59 goal := N59.conclusion
theorem solve58 : AffineWireTree.Solves t58 goal := AffineWireTree.combine t58 l58 goal solve59 solve60
theorem solve57 : AffineWireTree.Solves t57 goal := N57.conclusion
theorem solve56 : AffineWireTree.Solves t56 goal := AffineWireTree.combine t56 l56 goal solve57 solve58
theorem solve55 : AffineWireTree.Solves t55 goal := AffineWireTree.combine t55 l55 goal solve56 solve61
theorem solve54 : AffineWireTree.Solves t54 goal := AffineWireTree.combine t54 l54 goal solve55 solve66
theorem solve53 : AffineWireTree.Solves t53 goal := AffineWireTree.combine t53 l53 goal solve54 solve71
theorem solve52 : AffineWireTree.Solves t52 goal := N52.conclusion
theorem solve51 : AffineWireTree.Solves t51 goal := N51.conclusion
theorem solve50 : AffineWireTree.Solves t50 goal := AffineWireTree.combine t50 l50 goal solve51 solve52
theorem solve49 : AffineWireTree.Solves t49 goal := N49.conclusion
theorem solve48 : AffineWireTree.Solves t48 goal := N48.conclusion
theorem solve47 : AffineWireTree.Solves t47 goal := AffineWireTree.combine t47 l47 goal solve48 solve49
theorem solve46 : AffineWireTree.Solves t46 goal := N46.conclusion
theorem solve45 : AffineWireTree.Solves t45 goal := AffineWireTree.combine t45 l45 goal solve46 solve47
theorem solve44 : AffineWireTree.Solves t44 goal := N44.conclusion
theorem solve43 : AffineWireTree.Solves t43 goal := N43.conclusion
theorem solve42 : AffineWireTree.Solves t42 goal := AffineWireTree.combine t42 l42 goal solve43 solve44
theorem solve41 : AffineWireTree.Solves t41 goal := AffineWireTree.combine t41 l41 goal solve42 solve45
theorem solve40 : AffineWireTree.Solves t40 goal := AffineWireTree.combine t40 l40 goal solve41 solve50
theorem solve39 : AffineWireTree.Solves t39 goal := AffineWireTree.combine t39 l39 goal solve40 solve53
theorem solve38 : AffineWireTree.Solves t38 goal := N38.conclusion
theorem solve37 : AffineWireTree.Solves t37 goal := N37.conclusion
theorem solve36 : AffineWireTree.Solves t36 goal := AffineWireTree.combine t36 l36 goal solve37 solve38
theorem solve35 : AffineWireTree.Solves t35 goal := N35.conclusion
theorem solve34 : AffineWireTree.Solves t34 goal := AffineWireTree.combine t34 l34 goal solve35 solve36
theorem solve33 : AffineWireTree.Solves t33 goal := N33.conclusion
theorem solve32 : AffineWireTree.Solves t32 goal := N32.conclusion
theorem solve31 : AffineWireTree.Solves t31 goal := AffineWireTree.combine t31 l31 goal solve32 solve33
theorem solve30 : AffineWireTree.Solves t30 goal := N30.conclusion
theorem solve29 : AffineWireTree.Solves t29 goal := N29.conclusion
theorem solve28 : AffineWireTree.Solves t28 goal := AffineWireTree.combine t28 l28 goal solve29 solve30
theorem solve27 : AffineWireTree.Solves t27 goal := AffineWireTree.combine t27 l27 goal solve28 solve31
theorem solve26 : AffineWireTree.Solves t26 goal := AffineWireTree.combine t26 l26 goal solve27 solve34
theorem solve25 : AffineWireTree.Solves t25 goal := N25.conclusion
theorem solve24 : AffineWireTree.Solves t24 goal := N24.conclusion
theorem solve23 : AffineWireTree.Solves t23 goal := AffineWireTree.combine t23 l23 goal solve24 solve25
theorem solve22 : AffineWireTree.Solves t22 goal := AffineWireTree.combine t22 l22 goal solve23 solve26
theorem solve21 : AffineWireTree.Solves t21 goal := AffineWireTree.combine t21 l21 goal solve22 solve39
theorem solve20 : AffineWireTree.Solves t20 goal := AffineWireTree.combine t20 l20 goal solve21 solve80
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
    have v2 : Valid t2 x := by
      refine push_valid 38 t1 ⟨l1, false⟩ x v1 ?_
      change 0 ≤ evalLinear l1 x
      rw [e1]
      exact hpos 3207 (by decide)
    have e2 : evalLinear l2 x = signedMass w 3462 := eval_mask w 3462 l2 (by decide +kernel)
    have v3 : Valid t3 x := by
      refine push_valid 38 t2 ⟨l2, false⟩ x v2 ?_
      change 0 ≤ evalLinear l2 x
      rw [e2]
      exact hpos 3462 (by decide)
    have e3 : evalLinear l3 x = signedMass w 3214 := eval_mask w 3214 l3 (by decide +kernel)
    have v17 : Valid t17 x := by
      refine push_valid 38 t3 ⟨negLinear l3, true⟩ x v3 ?_
      change 0 < evalLinear (negLinear l3) x
      rw [evalLinear_neg, e3]
      exact neg_pos.mpr (hneg 3214 (by decide))
    have e17 : evalLinear l17 x = signedMass w 3399 := eval_mask w 3399 l17 (by decide +kernel)
    have v18 : Valid t18 x := by
      refine push_valid 38 t17 ⟨l17, false⟩ x v17 ?_
      change 0 ≤ evalLinear l17 x
      rw [e17]
      exact hpos 3399 (by decide)
    have e18 : evalLinear l18 x = signedMass w 5286 := eval_mask w 5286 l18 (by decide +kernel)
    have v19 : Valid t19 x := by
      refine push_valid 38 t18 ⟨l18, false⟩ x v18 ?_
      change 0 ≤ evalLinear l18 x
      rw [e18]
      exact hpos 5286 (by decide)
    have e19 : evalLinear l19 x = signedMass w 3917 := eval_mask w 3917 l19 (by decide +kernel)
    have v20 : Valid t20 x := by
      refine push_valid 38 t19 ⟨l19, false⟩ x v19 ?_
      change 0 ≤ evalLinear l19 x
      rw [e19]
      exact hpos 3917 (by decide)
    exact solve20 x (fun j => hw.nonneg _) (weights_mass w hw) v20
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
