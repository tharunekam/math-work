import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
def t3089 := AffineClosure.negative t1 l1
def l3089 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t3090 := AffineClosure.positive t3089 l3089
def l3090 : Linear 13 := ![1,-1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t3091 := AffineClosure.positive t3090 l3090
def l3091 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t3941 := AffineClosure.negative t3091 l3091
def l3941 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3942 := AffineClosure.positive t3941 l3941
def l3942 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3943 := AffineClosure.positive t3942 l3942
def l3943 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3944 := AffineClosure.positive t3943 l3943
def l3944 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3945 := AffineClosure.positive t3944 l3944
def l3945 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t3946 := AffineClosure.positive t3945 l3945
def t3947 := AffineClosure.negative t3945 l3945
def l3947 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t3948 := AffineClosure.positive t3947 l3947
def l3948 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t3949 := AffineClosure.positive t3948 l3948
def t3950 := AffineClosure.negative t3948 l3948
def t3951 := AffineClosure.negative t3947 l3947
def t3952 := AffineClosure.negative t3944 l3944
def t3953 := AffineClosure.negative t3943 l3943
def l3953 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t3954 := AffineClosure.positive t3953 l3953
def l3954 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,-1]
def t3955 := AffineClosure.positive t3954 l3954
def l3955 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3956 := AffineClosure.positive t3955 l3955
def l3956 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3957 := AffineClosure.positive t3956 l3956
def l3957 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t3958 := AffineClosure.positive t3957 l3957
def t3959 := AffineClosure.negative t3957 l3957
def t3960 := AffineClosure.negative t3956 l3956
def t3961 := AffineClosure.negative t3955 l3955
def l3961 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3962 := AffineClosure.positive t3961 l3961
def l3962 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t3963 := AffineClosure.positive t3962 l3962
def l3963 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t3964 := AffineClosure.positive t3963 l3963
def t3965 := AffineClosure.negative t3963 l3963
def t3966 := AffineClosure.negative t3962 l3962
def t3967 := AffineClosure.negative t3961 l3961
def t3968 := AffineClosure.negative t3954 l3954
def l3968 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t3969 := AffineClosure.positive t3968 l3968
def t3970 := AffineClosure.negative t3968 l3968
def t3971 := AffineClosure.negative t3953 l3953
def l3971 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t3972 := AffineClosure.positive t3971 l3971
def l3972 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t3973 := AffineClosure.positive t3972 l3972
def l3973 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t3974 := AffineClosure.positive t3973 l3973
def t3975 := AffineClosure.negative t3973 l3973
def l3975 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3976 := AffineClosure.positive t3975 l3975
def l3976 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3977 := AffineClosure.positive t3976 l3976
def t3978 := AffineClosure.negative t3976 l3976
def t3979 := AffineClosure.negative t3975 l3975
def t3980 := AffineClosure.negative t3972 l3972
def l3980 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3981 := AffineClosure.positive t3980 l3980
def l3981 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3982 := AffineClosure.positive t3981 l3981
def l3982 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,1,-1,1,-1]
def t3983 := AffineClosure.positive t3982 l3982
def l3983 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t3984 := AffineClosure.positive t3983 l3983
def t3985 := AffineClosure.negative t3983 l3983
def t3986 := AffineClosure.negative t3982 l3982
def l3986 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t3987 := AffineClosure.positive t3986 l3986
def t3988 := AffineClosure.negative t3986 l3986
def t3989 := AffineClosure.negative t3981 l3981
def t3990 := AffineClosure.negative t3980 l3980
def l3990 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3991 := AffineClosure.positive t3990 l3990
def l3991 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3992 := AffineClosure.positive t3991 l3991
def t3993 := AffineClosure.negative t3991 l3991
def t3994 := AffineClosure.negative t3990 l3990
def t3995 := AffineClosure.negative t3971 l3971
def l3995 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3996 := AffineClosure.positive t3995 l3995
def t3997 := AffineClosure.negative t3995 l3995
def l3997 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3998 := AffineClosure.positive t3997 l3997
def l3998 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t3999 := AffineClosure.positive t3998 l3998
def l3999 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t4000 := AffineClosure.positive t3999 l3999
def t4001 := AffineClosure.negative t3999 l3999
def t4002 := AffineClosure.negative t3998 l3998
def t4003 := AffineClosure.negative t3997 l3997
end W113Vega13.C00

namespace W113Vega13.C00.N3946
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3946
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3946.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x5c7c9bbf4fa8e073ec24,0x110101020001,[.raw 2 0x35ddffd 19 0x12f02053205300220021a0219021802140a0f]⟩,⟨2,0x23f2ca9a0f43c7030b20a,0x210101010001,[.raw 2 0x3ddddfd 27 0x12f0232344b324b30192b022a0327322332220a191e1814166417]⟩,⟨2,0x21043226009c37dc7ed46,0x100101011002,[.raw 2 0x37ddd7f 21 0x1340205310530052f0a2202180216041502140f11]⟩,⟨2,0x18c4b442f7aca98fc4c64,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x21da576a1b10c81a5d40,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x3ee4d98be223bd6006ca,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1d40f81bec6e04d85ff6,0x1201010101110,[.raw 2 0x1f77757 27 0x32344b324b30192b022a0327322332220a191e1814166417012f02]⟩,⟨2,0x3fd9624b1f1197987202,0x1001010121110,[.raw 2 0x1f77757 19 0x53205300220021a0219021802140a0f012f02]⟩,⟨2,0xadf231994df85fe2b3e4,0x110020001110,[.raw 2 0x35fff57 25 0x1320201e12f0b2a022902261421141a5a195a186e1703f413]⟩,⟨2,0x5b6168fdca1a5a6fc5ea,0x210010001110,[.raw 2 0x3df7f57 36 0x1320202de3004a62f01af2b162a082602de220a1a4619018c184615501302a21209fb19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3946.length) := [(0xf9ce9d0d5929a22ca356,10,42),(0x6be9a4b46d2bd7585f4c,12,16),(0x3db36975a3dc3f0471a0,12,39),(0x13bf10ed812333c62c96,12,40),(0x854e661e7ba6652dc8c,13,24),(0xf087a8fdd665f77665a8,13,48),(0x8505a050d2a91c029126,13,52),(0x6d9d1348f379a1e3eee4,14,14),(0x177fedebf1215d30c6ff0,14,48),(0x2a67769589106530b8d4,15,22),(0x287257b979dfc6e5a620,16,16),(0x3c721665742cb8a0002c,16,20),(0xa3eccfc6e225e3a1f208,16,32),(0x150b3acd2651c43d772da,16,45),(0x25f20a96be82d1c06b0a8,16,48),(0x2032cb71febd2019ca28,17,26),(0x5974b51e2eac58b5a520,18,35),(0x2d3dbc028a8d3d7c6bda,18,43),(0x4cb362ae244ced49f9ac,19,32),(0x141533fc6da1eb602ec66,19,48),(0x20deefae303cb5c1d8f0,20,30),(0x211b394c4976efc04d86,20,38),(0x46f2e187839d661aebc64,20,52),(0x133720b792210f8dfc1a8,21,21),(0x1f99f5071c24c51263c0,21,42),(0x562852ee5ff3ce187eac8,22,35),(0x281dbdd72479a4ee7850,22,38),(0x10700f895fef14228efe,22,40),(0x426bdc65a1e1c8bea92d6,22,50),(0x3799ebe9a5bc965913bc,23,32),(0x20160ff6c4f2f602822ac,24,25),(0xc539dfacbc85c7feee2c,24,26),(0x5c0fdf81b1245211720,24,27),(0x1ce19e95eb91df093c5d0,24,31),(0x8b7b1356ecf6a82ba0,24,38),(0x9147c01a57e150470ca6,24,39),(0x42df8469e7ee9b893562,24,41),(0x4d06da2a3ddf8200f83c,25,27),(0x4c3629808088d588c0b0,25,28),(0xf68cc6785c397c920ac,25,29),(0xb154d13a799eee09ff60,25,30),(0x15de0534fefa9793c40ac,25,33),(0x36d02850b3e8a085f41c,25,41),(0x106e4b2cb3475a5bd470,25,42),(0x39ac91f9f335efcd686d4,26,43),(0x2f12bb85e6a52a8a7f012,26,48),(0x756f53722609287adecc,26,50),(0xfb457454e9644e9e033a,27,48),(0xc2131c59505c09139a10,27,50),(0x35bce28ee18114259c18,29,29),(0x37b493fb18236a9ca8d2,29,39),(0x190d5bac4faaa397ccc0,29,44),(0x103d66f6ffc0111fa0c9e,29,47),(0x62bb54a385b002dedeee,29,52),(0x5e6ad871aacbef83a044,30,32),(0x280e6e30607904da0a0d6,31,48),(0x47c2547eb23b054371d1e,31,50),(0x1670c5027dadd8e0a8e6,32,42),(0x40021b4f0791f2f6b94b8,32,43),(0x21875144597b6e9352390,32,52),(0x629a88210aefa044b42a,33,50),(0x4e5502f12855be5c3216a,33,52),(0x98b15a57532169a974b2,35,42),(0x36df53de929a0df3300e,36,39),(0x31646a2b7ac05e875c7,38,49),(0x7d647e0cc000094eac38,38,52),(0x192ae5e36e02f37df7eb,39,43),(0x6235e7478bc75f44bd84,39,45),(0x625dcf8618f1ba43564,39,46),(0xa2afaa5777a0a9e13974,39,47),(0x292003e5a8cad8bc7b12,39,48),(0x43d6c52825fd53e5b18,39,49),(0x3f6c5f22ea7aea32c396,39,50),(0x37e0225b813b1657e68b,40,47),(0x2eedd91b27808cae1eed,40,48),(0x3334e1edc7014458c2fa,40,50),(0x50dce4edb9232b851120,40,52),(0x59b401cb9d21b5d0b6d3,41,45),(0x5468a5963e492d957f88,41,50),(0x586a818807ba1a8831b6,42,45),(0x879c6e245386096ec3c,42,48),(0x2e32ffea68774da0c2e7,42,50)]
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
theorem conclusion : AffineWireTree.Solves t3946 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3946

namespace W113Vega13.C00.N3949
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3949
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3949.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2eedacd15b9e2a,0x120101011001,[.raw 2 0x37ddd7d 8 0x12f020304013402]⟩,⟨2,0x32a32383a6652c,0x120101010001,[.raw 2 0x37dddfd 25 0x12f02053505340532052d0a2302190218041602140a091415]⟩,⟨2,0x24fe8f6d6f7230,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201360134012c06]⟩,⟨2,0x19c901e0e3ffde,0x2100101011001,[.raw 2 0x37ddd7d 6 0x13602013402]⟩,⟨2,0xe2090e6c6b1dc,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201360134012b06]⟩,⟨2,0x5de2c950cfb0c,0x1001010121110,[.raw 2 0x1f77757 19 0x53205300220021a0219021802140a0f012f02]⟩,⟨2,0x19b74d21f87804,0x1021010101110,[.raw 2 0x1f77757 25 0x53505340532052d0a2302190218041602140a091415012f02]⟩,⟨2,0x25a52d4a46915e,0x210010001110,[.raw 2 0x3df7f57 29 0x1320232347d3001af2f7d2b072a0328141932181e151e135a1203a917]⟩,⟨2,0x1c1dce22cbe0a6,0x110020001110,[.raw 2 0x35fff57 25 0x1320201e12f0b2a022902261421141a5a195a186e1703f413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3949.length) := [(0x238196b9638428,14,22),(0x99392cc2cb5f4,17,22),(0x4c92b828255750,18,24),(0x5243e22e213b5c,18,35),(0x6ed72160dac02e,18,47),(0x53133aa305fe80,18,48),(0x46b7be10cc8428,19,48),(0x47938e4454c6dc,20,24),(0x1f8692c6b0f0b4,21,23),(0x591f3d1728a88a,21,49),(0x2734d2dde6da1e,21,51),(0xfa7d36d7b0a564,22,35),(0x3dae2d47964e,22,38),(0x25d0ce467207c,22,39),(0x63fe70566d17e,22,42),(0x1f6f0ec2478bbe,22,47),(0x24965f6cb9b5b4,23,24),(0x1cb40a6126e5a8,23,32),(0xeb28c2cd221df8,23,35),(0x24a16b120e447e,23,47),(0x231fd8e089228,23,52),(0x3d14c7c878cfc6,23,53),(0x457c3a6e177b94,24,25),(0x1cfb0127245668,24,29),(0x4187cb4351d754,24,31),(0x143ec2132af5b0c,24,36),(0xd26b5b91cf9f92,24,44),(0x84823fa472a570,24,45),(0x903d36388b272,24,50),(0x4c6555c5d60994,24,54),(0x1baf4a021f3170,25,25),(0x36ff3ea2263290,25,27),(0xd160d952fc7fc,25,29),(0x1cee6fada67520,25,33),(0x280a3d7b10c864,25,36),(0x2b94e5579cce6,25,41),(0x9c736f74ffe1b6,25,47),(0x92e9c5b2ee6fde,25,51),(0xf673ef57f602,26,39),(0x337941b848edfa,26,43),(0x6050e662eb98e,26,49),(0x1266e19fa6a19a,26,50),(0x336a9f6eecbe8,26,54),(0x1072bf768b9b52,27,48),(0x2ddc5748264932,28,47),(0x953ad37d5276c,29,29),(0x50eb9fad89efc,29,39),(0xa1abab05a300ae,29,47),(0x1374e4da1bd07c,29,48),(0x5129df6f6ebcb0,29,50),(0x7a0923dfd445a,29,53),(0xdb0c3fc085430e,31,47),(0x7f4ed64bab387c,31,48),(0xecf8bd5ac5307a,31,50),(0xe8086dfb818bc,31,53),(0x2ea2621729c51c,32,36),(0xb307bc242464e0,32,43),(0x7da2f3cc7160fc,32,51),(0x71fc7b5571e3ac,32,54),(0x5f01c81df6ed0c,33,47),(0x46d27d827950cc,33,50),(0x48c8053181ad48,33,54),(0x2f7fc9811c8e6,35,42),(0x1a6c2d58a14c38,35,49),(0x5bf48a4378265c,36,53),(0xab5bf2b63fe20,39,45),(0xc56a233fad9cf,40,50),(0xa428c336ca596,41,45),(0x47ecad78fb7bb,41,50),(0x1f1403f0e0b803,42,45),(0x37a6c721318028,43,43),(0x4e4e43ce663ace,43,48),(0x4bb0f0aebb7df3,43,49),(0x8e658fce8615c6,43,52),(0x7c02a6bf386c3,44,48),(0x2ea95374afcd97,45,47),(0x48da4db5d849f8,46,50),(0x5c1a016e820169,48,49),(0xe7161a5f6afa6e,48,54),(0x896d36f3189a22,49,54),(0x134e2edd5990d5,50,54),(0xe0f6164ad176b6,52,54),(0x5b634120fc908e,53,54)]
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
theorem conclusion : AffineWireTree.Solves t3949 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3949

namespace W113Vega13.C00.N3950
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3950
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3950.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x15691b16c474df4,0x120101011001,[.raw 2 0x37ddd7d 8 0x12f020304013402]⟩,⟨2,0x5c5c1d196aecf8,0x110101020001,[.raw 2 0x35ddffd 19 0x12f02053205300220021a0219021802140a0f]⟩,⟨2,0x286f4dad16c708,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x45c5b5153399c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2a5bee13af35cc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xd04aeee57095dc,0x110020001110,[.raw 2 0x35fff57 25 0x1320201e12f0b2a022902261421141a5a195a186e1703f413]⟩,⟨2,0x44ef647dbb0fdc,0x210010001110,[.raw 2 0x3df7f57 29 0x1320232347d3001af2f7d2b072a0328141932181e151e135a1203a917]⟩,⟨2,0x5b477f043be54,0x1001010121110,[.raw 2 0x1f77757 19 0x53205300220021a0219021802140a0f012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3950.length) := [(0x3084d90ddb0cb8,0,35),(0x1c58f1a364d9738,2,18),(0x7a264b57b718b0,2,23),(0xea70e6f88a7c90,3,24),(0x206f057f1b59a40,6,22),(0x276fc493452330,6,26),(0x29897283e42bc68,6,46),(0x964c5b40e79468,14,22),(0x383b1690fc0afc,16,43),(0x667b62c11beea4,16,50),(0xdb40aaebf4d870,17,48),(0x72f6353d77670,18,26),(0x2e1d8be7e323d00,18,35),(0x12062b4b98b82f0,18,46),(0xfbd3194544cd74,18,50),(0x2cc8703783e2048,18,53),(0x29e4b509cadb2a8,18,54),(0x14b8379df070ed0,19,48),(0xbfc65f0797b070,20,36),(0x1d5fe9183f2aa2c,21,49),(0xd752ad5efb04d8,21,51),(0xa4af5ed3b7418,22,42),(0x1b7c20bbd478a8,22,49),(0x1597c701355e478,23,24),(0x9949fa419de620,23,25),(0x10788269a946988,23,35),(0x224cb5fd66bdf00,23,47),(0xb4a9bfbf18af78,23,48),(0xad7c3f23d953dc,23,52),(0x144431867e68cc0,23,53),(0x275073ab652f494,23,54),(0x96ed1a4baccaf8,24,25),(0x4bfcafc60a12a0,24,29),(0xfd64f4366ddaf8,24,31),(0x37d05e1f98f4b0,24,44),(0x43095538b9e822c,24,45),(0x5a1eaaf503ed50,24,48),(0x801b3a8a9dd1a8,25,25),(0xb7adab22c74b38,25,31),(0x2670312b45b004,25,33),(0xdb84b3e04b1bae,25,45),(0xe0e619bd221ea8,25,47),(0x1ea5212567bf38,25,48),(0x2b312495c7e5ac8,25,51),(0x1197c3f358766,26,39),(0x1e0dce7b9d89f54,26,43),(0x222cde411581a0,29,47),(0x828453fc2fbed8,29,48),(0x126ea44b6e72108,29,50),(0x3b064f8ab833a8,31,35),(0xd824a0de23cdc4,31,47),(0x2b2145630bf51cc,31,48),(0x1018190313adab4,31,50),(0xfabedbadd8fa70,31,53),(0xbfc65f0797b070,32,36),(0x4d2a8ae993150c,32,49),(0x17691fa4b0f5060,32,51),(0x11620317fcd66d4,33,43),(0x3b20940d53c1232,33,47),(0x179b7f46a9adfe4,33,50),(0x4a2e96f4fa60a0,36,39),(0xa80ce357272dac,36,43),(0x4699326a1f8ed50,36,53),(0x56537c809b723c0,36,54),(0x46e5908a65ed90,39,45),(0x15f819dfe82207,39,46),(0x6ffb15eeedffc,39,48),(0x29b6dd5d3ed4e0,39,54),(0xb0382e41a07b4,40,50),(0xe34f314ba976e,41,45),(0x480dc3e521e6d6,42,45),(0x72c8a00bd0d158,43,43),(0x18c2fb0a77bcc2,43,45),(0x13541b310cd506a,44,47),(0x2adc411200c233a,44,54),(0x4f2e8d6b755a483,45,47),(0x14eef1997c5408c,45,48),(0x2b0ec4af5910124,45,54),(0x2a2218103c0b5a8,46,50),(0x80a0bacdd34132,47,47),(0xb8094d806bab2c,48,48),(0xe6ab3269d1a3f2,48,53),(0x48e85cfc3bca52e,50,50),(0x56635632f8e980,51,54)]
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
theorem conclusion : AffineWireTree.Solves t3950 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3950

namespace W113Vega13.C00.N3951
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3951
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3951.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,91968,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f0203040135020c04]⟩,⟨2,0x5620a,0x120101011001,[.raw 2 0x37ddd7d 8 0x12f020304013402]⟩,⟨2,29030,0x110101020001,[.raw 2 0x35ddffd 19 0x12f02053205300220021a0219021802140a0f]⟩,⟨2,3334,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,70988,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x20215,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,12380,0x1021010101110,[.raw 2 0x1f77757 8 0x134020304012f02]⟩,⟨2,39064,0x1001010101112,[.raw 2 0x1f77757 10 0x135020c020306012f02]⟩,⟨2,37705,0x1001010121110,[.raw 2 0x1f77757 19 0x53205300220021a0219021802140a0f012f02]⟩,⟨2,0x386ed,0x110020001110,[.raw 2 0x35fff57 25 0x1320201e12f0b2a022902261421141a5a195a186e1703f413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3951.length) := [(7853,0,0),(15657,0,1),(15536,0,2),(15781,0,3),(15718,0,4),(15661,0,5),(15701,0,6),(15656,0,7),(15760,0,8),(15686,0,9),(15702,0,10),(15749,0,11),(15695,0,12),(8017,1,1),(16154,1,2),(14957,1,3),(15786,1,4),(15462,1,5),(15565,1,6),(15921,1,7),(15973,1,8),(15789,1,9),(15366,1,10),(15373,1,11),(15364,1,12),(7990,2,2),(14965,2,3),(15794,2,4),(15479,2,5),(15451,2,6),(15974,2,7),(16089,2,8),(15819,2,9),(15353,2,10),(15325,2,11),(15264,2,12),(8568,3,3),(15475,3,4),(16250,3,5),(16022,3,6),(15347,3,7),(15069,3,8),(15527,3,9),(16344,3,10),(16293,3,11),(16535,3,12),(0x322f88,3,43),(0x58034f,3,47),(0x16087e,3,48),(0x39191,3,50),(7871,4,4),(15569,4,5),(15622,4,6),(15713,4,7),(15796,4,8),(15662,4,9),(15595,4,10),(15631,4,11),(15514,4,12),(7969,5,5),(15782,5,6),(15581,5,7),(15442,5,8),(15671,5,9),(15941,5,10),(15909,5,11),(16010,5,12),(7883,6,6),(15623,6,7),(15579,6,8),(15694,6,9),(15858,6,10),(15832,6,11),(15865,6,12),(0x10adc8,6,22),(0x3f2151,6,47),(0xa9277,6,48),(7902,7,7),(15815,7,8),(15750,7,9),(15566,7,10),(15555,7,11),(15539,7,12),(7975,8,8),(15689,8,9),(15425,8,10),(15437,8,11),(15296,8,12),(7863,9,9),(15660,9,10),(15641,9,11),(15695,9,12),(7990,10,10),(15946,10,11),(16082,10,12),(7962,11,11),(16047,11,12),(8119,12,12),(0x1713e5,12,36),(0x12798d,12,48),(0x1abce2,12,50),(0x178ec6,12,53),(54259,13,50),(19389,14,22),(21955,14,25),(0x95210,14,52),(0x3a26e,15,50),(36206,16,50),(68655,17,29),(0x2d986,18,22),(0xb5d83,18,24),(0x26b8c,18,25),(0x1f44b,18,32),(29559,18,35),(0x13de1b,18,47),(0x566e2,18,48),(0x858e5,18,50),(0x7be11,18,52),(0x56e6f,19,48),(89600,20,50),(0x3a91f,21,36),(0x3e1b8,21,53),(0x98972,22,36),(27680,22,39),(0x6aa17,23,24),(0x5b1e2,23,25),(0x24735,23,47),(0x28604,23,50),(0xeb231,23,52),(0x54367,24,25),(89932,24,29),(0x1846e4,24,36),(0x217ca,24,44),(0x128bfd,24,45),(0xb9bc8,24,50),(0xc72f2,25,36),(14124,25,39),(0xf4275,25,45),(0x10ecb6,25,47),(0x6c8ff,25,48),(0x7bdaf,25,53),(0x85803,26,50),(0x7bcbe,29,47),(0x7d29f,29,50),(0x2153a,30,47),(0x75a76,31,47),(0xa781c,31,48),(0x96697,31,50),(0x14ae73,32,36),(0x4a11a,32,53),(0x1b46bf,35,43),(0xf8b02,35,48),(0x1ab07c,35,53),(0x1751ef,36,45),(0x296ac7,36,47),(0x1045c0,36,48),(0x20ec2d,36,52),(0x109501,37,45),(0x20663,39,45),(7738,39,52),(4737,40,45),(7859,40,50),(0x3461e,43,43),(0x15b7e9,43,45),(0x14f488,45,47),(0xa9e1c,45,48),(0x9322b,45,53),(0x5cab5,48,48),(0x9ff7b,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1106,![19,-15,40,-4,0,4,13,-7,-19,-14,-5,1,6]),(25059,![1,2,-1,2,2,2,-1,-1,0,-4,-3,0,-1]),(1473,![2,-20,-22,40,-6,15,9,-10,-18,-3,18,17,24])]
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
theorem conclusion : AffineWireTree.Solves t3951 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3951

namespace W113Vega13.C00.N3952
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3952
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3952.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xeefb49f67dbc2ca21c,0x110101002111,[.raw 2 0x35ddfd5 8 0x12d020004013302]⟩,⟨2,0x302355dba2917062c0c2,0x110121000111,[.raw 2 0x35ddfd5 25 0x2331012a01265a240a2104200e1f121b0e19040e7315013302]⟩,⟨2,0x73c25361215b50a57e6,0x110101020011,[.raw 2 0x35ddff5 25 0x5320530052f1e240a230221061d02190a0a19130133020204]⟩,⟨2,0xb70fd8eb8d4a475bfea,0x1001020111000,[.raw 2 0x1f7f57f 25 0x133022331012a01265a240a2104200e1f121b0e19040e7315]⟩,⟨2,0x338438e4a855f6ff0194,0x1001010121000,[.raw 2 0x1f7777f 21 0x13302053105300a2402210220021d021802150a11]⟩,⟨2,0x3e577978f11ad7d2d5a,0x110021000111,[.raw 2 0x35fdfd5 21 0x1310206040a330a24011d011b0118011401120a0f]⟩,⟨2,0x1e644417edeb8eb288f6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x73fac7cdecba50a680a,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020533053105300a240a22021d0419021802160f13]⟩,⟨2,0xb3738557dccd612f5de,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201330224020206]⟩,⟨2,0x60b7436f51491fa5080,0x210101001110,[.raw 2 0x3dddf57 28 0x12d0203903301c8317d304b2f7d2e7d2b0d2a022832191e1202c515]⟩,⟨2,0xab84847dd180f88386,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x7a5984866b00bd6e6916,0x120101011000,[.raw 2 0x37ddd7f 23 0x133012f012d0605310a22021d0218021604150a0c0f0f]⟩,⟨2,0x57469e6bd0cafc06136,0x110101021000,[.raw 2 0x35ddf7f 25 0x133012f012d060531052b021d021a0219021802150a0c0a11]⟩,⟨2,0x678710e1172d9d4efbc,0x1001010120111,[.raw 2 0x1f777d5 25 0x531052b021d021a0219021802150a0c0a110133012f012d06]⟩,⟨2,0x1dcf4ddc88414a578f52,0x120101010001,[.raw 2 0x37dddfd 19 0x12f0205330532053002200216021504140f0f]⟩,⟨2,0x2f5f71811c200f751f94,0x110101020001,[.raw 2 0x35ddffd 19 0x12f02053205300220021a0219021802140a0f]⟩,⟨2,0xfebeb809b6d70df3208,0x1001010110021,[.raw 2 0x1f775fd 23 0x533053105300a240a22021d0419021802160f13012d02]⟩,⟨2,0x29a629f9d34c149924c0,0x1021010110001,[.raw 2 0x1f775fd 23 0xf3305310f2f0a22021d0218021604150a0c0f13012d02]⟩,⟨2,0xc661ee28580e6c7c828,0x110020000111,[.raw 2 0x35fffd5 26 0x131024b33642d01290127032632240a1d1e191418321701c815]⟩,⟨2,0x29e0b93aa39fffc9feaa,0x210010000111,[.raw 2 0x3df7fd5 23 0x13102019633192f7d2d042901270a1332123211029311]⟩,⟨2,0x50d697a1b3962b0d9852,0x210010001110,[.raw 2 0x3df7f57 27 0x1320232337d3001af2f7d2b072a0329321832151413641203a915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3952.length) := [(0x41e609f86eba5e76efd8,12,31),(0x166285b2e11527935624,14,18),(0x8e78bad4460f91f3de0,14,29),(0x30b3e21c1b6055ae75e6,14,48),(0x39e726d5e3f0a2fa52a0,14,49),(0x3ceb012f1f257ade7b5c,15,18),(0x1642dd312af26ece1ab0,15,48),(0x24f37bb273c85a9522c0,16,22),(0x14c03fc3a84a5125a564,16,26),(0x4bcd10a9136d7f8e8b90,16,45),(0x408cb178a7fb3dddae14,17,20),(0x374d81d4eb57c58e8238,17,29),(0x5c840ee1d2b6ff7ae130,17,43),(0x2e89b343c0480a841f2c,17,48),(0x29196a316288322e7df4,18,20),(0x22d563969c2a8e14efa0,18,21),(0x47879aa57129a9cd433c,18,22),(0x2131221b3e8ece6a5de4,18,32),(0xe4abd8a408f391ef5560,18,48),(0x44a73893001d935f2950,19,32),(0x36f7aacaf3b9a2750ed8,19,43),(0x71130bef671c938b4aca,19,48),(0xaf5c9b4269f01654ec0,20,23),(0x2444e4bbdffc78502d4c,20,31),(0x2fe9487fe4f3d41947a,20,39),(0x824083404b9d3c14f8,20,42),(0x416190c1318379faf14,21,31),(0xb154e7fdfd07d51bb7c,21,39),(0x45f81b24ff07dac610e,21,42),(0xa85c79ff036c9063058,22,40),(0x4dd373a809d567e22da,22,42),(0x5bc90c4bb2dae1ac224,22,43),(0x76abf13de8d54044ca82,22,49),(0x16b69f097ff6fd3d164,24,24),(0xe619afa2a4af5626b4a,24,39),(0x2596bc3cc0662d050ab0,24,51),(0x18cc3dc50b01cd8f9050,25,25),(0x166e70aafb99ac25ebbc,25,29),(0x1b56fbe8ea38df4b9e6,25,41),(0x64a268a1d1edaf71044,25,42),(0x83189709bc28356840c4,26,49),(0xc724de6404c98be2c268,26,51),(0x1570908fba301f1070c,27,29),(0xcdea0ee6e431a98bc96,28,47),(0x57c18f18607d7005226,28,51),(0x4668f3f4e593d21b39c,29,42),(0x31c89fd79b9c9b374cd2,29,47),(0xba90b52bc069fd6567c,31,49),(0xf9ef8cb67424ba76e6a4,31,50),(0x2aaaf1b7b18c7cbddb0,32,32),(0x6096bc96d67b80508cb0,32,43),(0x49309a5614775df3b594,33,36),(0x11836d2fe99efe3141c82,33,47),(0x9e3ab3df3ccb01ea0ba8,33,48),(0x1b5bbf79ab826318d9ea,36,38),(0x2c4a38156834c5c5316,36,39),(0x14e946a5b1bba39f33f,38,43),(0x3bdeba4d3866fefb170,38,45),(0x9d007f8a4756c4328c,39,42),(0x4dbda9aa639038db7f,39,43),(0x3ff7f6fbbdc7c61bf23,39,45),(0x268e87fe2c3f4f2fd8ed,39,47),(0x2162247c31dc106f4f86,39,49),(0x1f386a0b16bb43f1928f,40,47),(0x44c45bd8441455e60d8,40,49),(0x490fac53372261e1a3d,40,51),(0x8db4540431ef2d403e2,41,45),(0x13d579c4d4f563bbb1ba,42,45),(0x8f4d192c29776847722,42,48),(0x290fcd6772fd14544e70,46,48)]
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
theorem conclusion : AffineWireTree.Solves t3952 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3952

namespace W113Vega13.C00.N3958
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3958
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3958.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1cb10e317c718fb55dc6,0x110001020011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x608129280b34b157c7da,0x110101020001,[.raw 2 0x35ddffd 27 0x12f020a370a350533053105300a2d1e23021a0c18041402101917]⟩,⟨2,0x5ae1a1bbb30bac7e97bc,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020132020304]⟩,⟨2,0xf20572546f08f818c0c,0x100100121100,[.raw 2 0x37df75f 8 0x12b020135020a04]⟩,⟨2,0x1c1621789ef3a11795da,0x110001010012,[.raw 2 0x35fddf7 10 0x137020134020c020906]⟩,⟨2,0x45acce0bad34cd6a1b5e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x35ab3bd585fb50e205e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x92a9699a543f0a69126,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x11cf9412ee91b6e38104,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x47eec418508f55ec6bdc,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135022204]⟩,⟨2,0x40564b5050c17db37560,0x1101001010012,[.raw 2 0x177ddf7 8 0x130020134020a04]⟩,⟨2,0x2846a225ee6bcb8ec36,0x1001010121110,[.raw 2 0x1f77757 27 0xa370a350533053105300a2d1e23021a0c18041402101917012f02]⟩,⟨2,0x556d519891f6ee3074,0x1001010120011,[.raw 2 0x1f777f5 8 0x135022204013602]⟩,⟨2,0x187fad9809842ad30c8,0x10110101102,[.raw 2 0x3dd775f 8 0x134020a04013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3958.length) := [(0x1ab0d04a943fff0f66e4,3,40),(0x1f1714b834ebe1d736830,6,29),(0x55843f2ef242ce5da6d8,12,16),(0xcf11df35c7c36749c12,12,40),(0x4e52e648804f231f2ee0,14,20),(0x809b04dc3a1fdc53efc,14,24),(0xbc048eb4975b5a8f7cfc,14,49),(0x2ac21f977921672ed36c,14,51),(0x1d2030ddc533b6736c84,16,17),(0x18592068caff4407f3d8,16,22),(0xd17a9e74225131c59cb2,16,45),(0xaf6c744f7287390b1ed2,17,43),(0x14e93ea87de4af1ea8ba,17,51),(0x110b4c39e7886408450,18,20),(0x5a4955fcb909defd8cc4,18,22),(0xb7e4e0968989e6f88f28,18,55),(0x2e574b6228e6a510bbc4,19,35),(0xafe4eb2551f963d42c0,20,40),(0x9765ec40095e0f83496a,20,47),(0xa1ad989423c1d7f66d1c,20,52),(0x4e473e85ff4e2fed6c8,21,39),(0x30a83dbb02833bc3435c,21,44),(0x5b4e18f4e4cffbc7fdf0,21,49),(0x55e16724c92cd3abfe0,22,39),(0x114e54264f09d6b4af6,22,48),(0x3a14bb968bce76ad39e8,22,49),(0x33e40fd4381069dd3242,23,44),(0x408b3b081bdf9eaaa890,23,51),(0x147bcd70fb01a8af7788,24,24),(0x2b6c15885f7a271ce8d8,24,25),(0x142c131974c647e5655c,24,39),(0x638be976d4e0ad9b200,24,42),(0x755203f0606d16975276,24,48),(0xbbbd71251f650faa890,24,49),(0x58a68001053faf2cfe6,24,52),(0x1f35a65ba03c0c4e6198,25,25),(0x4cd47066907d155a580,25,39),(0xbc5efd55b06a97e22ae,26,48),(0x8c828e8179fc678015e,26,51),(0x900281c39e5a933c7ed6,26,52),(0x21fc830de4acf6a7bf16,28,55),(0x51be9d20955d17fe75c,29,39),(0xc01617b28de923a3675a,29,45),(0x10f59577a6a37ff8a6f6,29,47),(0x644f1a54bd431e9453f4,30,35),(0x3e9a73b2f4323c877794,30,52),(0x1e8b8c4c802678de352c,31,51),(0xc847790e19061dc903b4,32,34),(0xbe76ce796175ffe1d60c,32,52),(0x7fbc1fc254b30d730770,32,55),(0x4898076a4da9eb3e1900,33,45),(0xa91520cf32b1097d051e,33,49),(0xf668db38a86fe8008ce,35,41),(0x63b448c9a615e957c4,35,42),(0x2a918d12267e2e86a6e,38,44),(0xec0f5746fb85887d192,38,47),(0x260e4061050d81d11b4,38,51),(0x12c157470f7130ab48b6,38,52),(0x45350781c4945a1a6e7,38,53),(0x2c72c4182eca2a2bbec7,39,45),(0x13dbf9a4e93177d2eee6,39,50),(0x1c692421a17267b09f,39,51),(0x32ae720f9d1b178a48f,39,52),(0x1c1a38b0f8ecb13ab90,39,53),(0x60145c352b4bf951074,39,54),(0x2bf7889e06f2bd9650e,39,55),(0xdfdd0c7737af40289ac,40,45),(0x19dfcf90d56f9e1c137a,40,47),(0xc53011957a4e4c53113,40,50),(0xf6c672aad0686b51043,40,53),(0x1355af44fc613cb3dcdc,40,54),(0x3fb04c3707157dac212,40,55),(0x5a749505999a947cba0,41,50),(0x551f7bb7a0aed4fc749,41,52),(0x1ad1173f6f5a113693b4,42,55),(0x2133eea79290a88a18e2,43,43),(0x471b3dcb6e0fec38fc09,43,52),(0x319cd244b3aa155d9a64,51,51)]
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
theorem conclusion : AffineWireTree.Solves t3958 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3958

namespace W113Vega13.C00.N3959
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3959
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3959.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x34ed9cb22950b49613c,0x110101010002,[.raw 2 0x35dddff 27 0x12f0214370f340533053114300a2d0a23041a04190a1602102d17]⟩,⟨2,0xc8381a5d2c9bd5e0b580,0x110201010001,[.raw 2 0x35fddfd 8 0x12f020137020104]⟩,⟨2,0x67fba380b78e0b77b464,0x110102010001,[.raw 2 0x35dfdfd 12 0x12f0201370135012d022308]⟩,⟨2,0x484ad54f3ac20ca2e1b0,0x100100121100,[.raw 2 0x37df75f 8 0x12b020135020a04]⟩,⟨2,0x90f43dd65280fc381b34,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1d2c281835fcbce2a608,0x1001010101112,[.raw 2 0x1f77757 27 0x14370f340533053114300a2d0a23041a04190a1602102d17012f02]⟩,⟨2,0x60e9d6628607097341f4,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135022204]⟩,⟨2,0x346f5a4724cc5ea8130,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3741dc4139270bb43230,0x110100201110,[.raw 2 0x35dff57 14 0x12d02220401370135012f022308]⟩,⟨2,0x1a68ea032b23194df08,0x110100101120,[.raw 2 0x35df75f 8 0x12d022204013502]⟩,⟨2,0xa5681032b12b841c3e8,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x44057d80e8dba72d45c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1e41f27b1890b2d3cd6c,0x1011011020011,[.raw 2 0x1d75ff5 8 0x135020a04012b02]⟩,⟨2,0x1dc972d9bed965b63c0e,0x1001010110021,[.raw 2 0x1f775fd 8 0x135022204012d02]⟩,⟨2,0x671633a1267d0816d8e,0x1001210110001,[.raw 2 0x1f775fd 12 0x1370135012f022208012d02]⟩,⟨2,0x4a615be518f9df4443a8,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020132020304]⟩,⟨2,0x132b8af7afd1df8d0d70,0x10110101102,[.raw 2 0x3dd775f 8 0x134020a04013002]⟩,⟨2,0x4533afeab124c47b9e38,0x1101001010012,[.raw 2 0x177ddf7 8 0x130020134020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3959.length) := [(0xc5ba2294b83e07452560,3,22),(0x29b213ee47a2f9039a78,3,40),(0xcadcaa73d049ff49ad10,6,29),(0x776d26bbe90b28073b20,12,16),(0x104d1ad57808263ecff80,12,20),(0x891330fe207f3ef5bd7a,13,45),(0x19fbf56ab6b59c389798,13,51),(0x1743ba7b95558f1dbabf8,13,55),(0xc4fca5155885c158f68,14,20),(0x3d486368c1e47be208f6,14,45),(0x109001b0970b3b98136a0,14,49),(0x24077b144b2c3ed74860,14,51),(0x22aac839808f5f1b99d0,15,36),(0xc888f93df90084be6a2,15,45),(0xebdbcd6dd154fbd1e398,15,48),(0x8f8a634a1efccb41100,15,51),(0x1af67f555ea70a4baf28,16,24),(0x6229c429a5a887914836,16,45),(0x6d8304e0f341dd80fd84,16,46),(0x2d002148ed1c0b8b5960,16,49),(0x28dfea051d2fa7ff2ef4,16,54),(0x17706a95230b0743cc3f8,17,34),(0x726b9cf6b303968f74d8,17,51),(0x1dc8a60bc870b56d28e6c,18,54),(0xe1efc42844d03c25f840,19,35),(0x67797c5b2a6c60cfaaf8,20,35),(0x259e4f337ca77e307cdc,20,39),(0x588925651c999ed974,20,40),(0xc470e7b166bb383739c0,20,52),(0x9903444cb28e895e4a0,22,22),(0x93dfafbe27dd11fe56a8,22,35),(0x129b5dac27d754ed7bd4,22,40),(0x660cd5873c7ad23a6b4c,22,49),(0x76e98d7786fa50ada098,22,52),(0x418c38230ed4fb66a050,23,49),(0x2513be2d8ecd6ebd3140,24,24),(0x6ad44b4be5f455763058,24,25),(0xf84e768310bceeb96c4,24,39),(0xfa66c87d1a7548fe9578,24,43),(0x8dd095b987a9705b9358,25,25),(0x85d8f967d81da81d454,25,39),(0xccec6fe66c21f6808d94,25,43),(0x2cf72da427a4935499a8,26,43),(0x55e406ac459011e72254,26,49),(0x1955569ce2a8fb7fd6e8,28,35),(0x50e1c855bb75492b8408,28,47),(0x822a65b77fbd96d770,29,38),(0xe989b84d51ba9dae3e0,29,39),(0x666535901da6a56fe76c,29,47),(0x9e978ec32aa69aff07dc,29,53),(0x4413514612dd76dd5978,31,49),(0x1c5a7967cd47e7c9868d0,32,34),(0x3bddaba184969b64d74,32,39),(0x255ad590daa6088d75998,32,52),(0x8e70dd42e55e7683a17e,33,45),(0xeeca41e627f0fbe7d1a0,33,49),(0x993e97e3d67e8cf89f8c,33,51),(0x1b5b1445a86f1648a1e0,35,39),(0x4bf2460227849b8401c,35,42),(0x28dbc08af2491ace0ab8,36,38),(0xbacfe75b4d46e133e1c,38,51),(0x21a1df5cd6cadb2f7020,38,52),(0xf7da4854d094db58ec,39,44),(0x5457b6fa08f94f9d301,39,45),(0x1759c00e10c82d31390,39,49),(0x5956a394cba44f44a4f6,39,54),(0x3f105df9720774d9fe1,40,45),(0x2da8d80e96a9fae3fff6,40,47),(0x10133c42aafd7eb683c,40,52),(0x378480b480b2a9ce69b8,40,53),(0x11d12e87e977e72933e4,41,45),(0x206607ebfdc815480ec2,43,43),(0xdb15201c1aa07ad04bf4,44,53),(0x3ddf562abf3b94eb2530,46,46)]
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
theorem conclusion : AffineWireTree.Solves t3959 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3959

namespace W113Vega13.C00.N3960
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3960.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2b9675314aefbc50f9d8,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020136020a020606]⟩,⟨2,0x1cd88bbf5569c6f2da0f8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x290985334e7a373fc9e8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xc58188a739322a26fd88,0x100100121100,[.raw 2 0x37df75f 8 0x12b020135020a04]⟩,⟨2,0x1c32f3ca404afad9a714,0x210101010001,[.raw 2 0x3ddddfd 27 0x12f020a36053314310f30052b012714230818021102101e031e17]⟩,⟨2,0x17c28206a6487556d72a4,0x110201010001,[.raw 2 0x35fddfd 21 0x12f023736372d01270a1f0a1a20180a140a136911]⟩,⟨2,0x9a9106f78ebf38144b68,0x110201000011,[.raw 2 0x35fdff5 26 0x136012f012d06012a01290128012701261421141a461801af11]⟩,⟨2,0x11e3aaa3ad51eaef42fb4,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135022204]⟩,⟨2,0x2a1fd4aa4049e1308b88,0x210101001110,[.raw 2 0x3dddf57 32 0x12d02019636193201af31019630322f642b072803260196233c180a0d01fa17]⟩,⟨2,0x1fa201aa55916a041b90,0x1001010100112,[.raw 2 0x1f777d7 10 0x136020204012f020304]⟩,⟨2,0x46105b07769693c9652c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x50f9072d87e044f68f94,0x1001010101112,[.raw 2 0x1f77757 27 0xa36233423300a2d01270a230c1a04180e16020e0a034b17012f02]⟩,⟨2,0x2d65f4b20e0fe264f354,0x1001210101110,[.raw 2 0x1f77757 21 0x3736372d01270a1f0a1a20180a140a136911012f02]⟩,⟨2,0x9c5300023e0404f09f50,0x1001210110001,[.raw 2 0x1f775fd 29 0x18236193519341932692f322e012a042901280a1a481801e617012d02]⟩,⟨2,0x53063ef90cf9c09c45c,0x100101211100,[.raw 2 0x37ddd5f 10 0x12b0206040136020a04]⟩,⟨2,0x41a96825b25ea9b96d78,0x1001011200011,[.raw 2 0x1f75ff5 10 0x136020604012b020a04]⟩,⟨2,0x347d96b672f6c1652cf8,0x1011010200011,[.raw 2 0x1d77ff5 10 0x136020a04012b020604]⟩,⟨2,0xb01e3a576449b18d4cc0,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020132020304]⟩,⟨2,0xc2b6acf4b7cefd954918,0x1101001010012,[.raw 2 0x177ddf7 8 0x130020134020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3960.length) := [(0x56ffee688c0b24b42788,3,40),(0x3610a864709ae1d325eb8,6,29),(0xc09f64370d6c1b659740,10,39),(0x5e05efdb3d5d1e9eb154,10,40),(0x2bca38e4aa1e1c5ddf3b8,12,15),(0x3f3a227ac3e1848b9490,13,14),(0x94c57697da32f9d40ea8,13,45),(0x7316c08abc1aab175348,13,51),(0x1a8b3ba9f68b66796f42c,14,45),(0x14d0c51a538e94c0f0770,14,46),(0x233f52b601754b221f6b8,14,49),(0x304937489176a3222b18,14,51),(0x47b3da8a3c564f8831e0,15,17),(0x24f26bf25652a762b770,15,24),(0x3701284c455d270cce90,15,46),(0x78962a8ff20abb2edb60,15,48),(0x9c4d520fd0d2acc64eb8,16,22),(0xc03fa8cdf47b56bc08bc,16,46),(0x15265fb23c54f2ff8478,17,49),(0x54ade0e56b46d495cbcc,17,51),(0x86c3e640c9713632b580,18,46),(0x306e9ecf1c7017d41178,20,21),(0x7b4fab029405db314dfc,20,52),(0xaf9761236c7302823888,21,44),(0x37ae394bc6ce7462dfdb4,21,54),(0x1fb96387f5baae7a09b8,22,22),(0x312407d0d438ca3c51a4,22,40),(0xc0bd4fb8c00e547b46a8,22,49),(0xa9cf389187122e3aca04,22,52),(0x125f510d94a8ef4667528,23,49),(0x8245ca1ba7d802127098,24,25),(0x316cdf5bc36827b8f9ad0,24,35),(0x3576c640e0020075c4d0,24,38),(0x62bb5b24335c1d043004,24,39),(0x25c79c17c99487bdd900,24,40),(0x4730ba84601f4a09dc1c,24,43),(0x13f5a18b17ccf74bb73ec,24,49),(0x94ac83fea0f3e35e0a88,25,25),(0x539ab0734fc21b65cc48,25,29),(0x254a2414867141b288f5c,25,54),(0x49f110c2615e93cc64cc,26,48),(0x44c5bb814725e4d2727c,27,47),(0xf501f37d46df0d81650,29,39),(0xac53e2b51c7c30075740,29,47),(0x8727db21335535816d98,29,52),(0x1baafd50328bf8565c474,29,53),(0x1791017213e5375c3b80,31,46),(0x1737826d78d45d5ee7e54,31,49),(0x25af71285be06ef982e48,32,32),(0x33f8982a26cab27d8cf4,32,39),(0x55894048fc71e77ac3e,32,40),(0x3e26cd746c7aaf413074,32,50),(0x2721bf8d483cf6163272c,32,52),(0x2282a6beef0f27a50d900,32,54),(0x54bf7f518f52d67462,38,38),(0x191130d1f3b4b772c17,38,40),(0x8cf29a890dabaa7cd6,38,44),(0x2ac1b984fc9f0b3fdeba,38,47),(0xef8bf916e671ab9dd8e,38,51),(0x2b36de95fb4ac119d06a,38,52),(0x10575c9eb64a6b46bbc1e,38,54),(0xcd26c7420d04cb81cc4,39,44),(0xc67cde7e1351d80547b2,39,45),(0x5db2e109da23d5eabc2,39,47),(0x6ce6115919ba4969319e,39,53),(0x5dcef840d322048e2911,40,45),(0xe6b88c9d6ffdd0c109f,40,46),(0xc3c6a15a71db5e02dc12,40,47),(0x263443465dc678c5b158,40,51),(0xb7ccab60f3f91afadf87,40,53),(0x1d58ad65c3ae953a0aa8,41,45),(0x8720148efbe0e609796,42,47),(0x2292ab5259a27d700543c,43,43)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3960 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3960

namespace W113Vega13.C00.N3964
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3964
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3964.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x68c629b46792a16d378,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x48e44e72b0a4f2af2888,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,0x5c4e7bede6aa09849014,0x100101011002,[.raw 2 0x37ddd7f 25 0x1380205370a320f31053014220218061606150414020d2315]⟩,⟨2,0x103c318efa659b9aff3a,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x130020135020704]⟩,⟨2,0x71f6910917ad3425570,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020132020304]⟩,⟨2,0x67129ff5a4a9836df2,0x110010001112,[.raw 2 0x35f7f57 8 0x131020304013202]⟩,⟨2,0x9fcdb197c59cbebce76,0x10110101102,[.raw 2 0x3dd775f 8 0x134020a04013002]⟩,⟨2,0x9c4c8f60415e737f38c,0x1101001010012,[.raw 2 0x177ddf7 8 0x130020134020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3964.length) := [(0x2274b1f81cd60a4b5580,3,15),(0x8326b50bb79e1a7404c,12,29),(0x1b1332a3d6643066d644,13,20),(0x197410e1d78019befeb0,13,46),(0x52aec6a1ab6c7307e00,14,29),(0x34e031ba8f706ee05fb4,14,49),(0x1a3af10257ec6bb0cdc,15,15),(0x3726c3bd3f4e993a3198,15,49),(0x3c39049bcebdebaa97da,15,53),(0x25fe43c3808354b0588c,15,54),(0x65af27c964126230265c,15,56),(0x19e4c5ba0eea4e2add00,16,24),(0x672b0ef2ee32792b420,16,43),(0x685b6ce019ffe7fa77ee,16,56),(0xa3cc347bf8645c37698,18,24),(0x2194610f08ca436a933e,19,45),(0x419b0b6b568fdcae78e,20,48),(0x29100b1e19354b67121c,20,56),(0x1db027cf14b93558bc,21,21),(0x4325c861dcb92357c80c,21,25),(0x2b40417f07cf39f65090,21,48),(0x3c0f58401ac4a7b0b958,21,49),(0x2b64d73d6b78b71b3ccc,21,53),(0x9d2ff49bc674ab3337e2,21,55),(0x401eaeb8b0258ea0d6d6,22,48),(0x5d1abe6b76ea8ebef154,22,49),(0x8f50a9a0ad2f153097a8,22,53),(0x15e749274c0ffb10c344,23,24),(0xe4e47b70cd122b7f7a4,23,45),(0x3accec37fc50bc74d10c,24,25),(0xcdc23a698977635f60c,24,30),(0x16a4dd04e9eb6c85fa50,24,32),(0x4425891038290c34b1b8,24,33),(0x2ccbd9145cd48502eec,24,38),(0x35818350752b4b70b00,24,39),(0x17afac30deab3d54e88,24,40),(0x1bfa1f5625f4e2201fec,24,51),(0x3eb4cdef445c0dd6dc48,25,25),(0x2b52380d6b7224d2d42,25,42),(0xa5508102251e607f72f0,25,52),(0x10eb747c9f4521cfcb4e,25,55),(0x12368331f4c82eca38a,26,53),(0x1d2145cc0a503c54babe,26,55),(0x5ef72b2210863be85e2,27,55),(0x198459f4fbf565ef7a16,28,55),(0x5929dff59b57bc001524,29,35),(0x37039d04ba9b059dff8,29,38),(0x2eee497978ec2f748320,29,45),(0x234337462bf0ffa942,29,54),(0xd47d4598acf571bd526a,29,56),(0x513bef82f19b66af15c,30,43),(0x5a693925b656d353743a,30,45),(0x3451a7176b46f960e07e,30,53),(0x6ccb3e09b2533244bb2,30,55),(0x2f26df687050776bb144,30,56),(0x18eff73aa0e3465e5286,31,45),(0x1424af23cc907203b530,31,51),(0x3fe8bc54fc039c09c42,31,55),(0x4d5e16ae1d97d0069d84,32,49),(0x282a795fe8247ea5b4bc,32,53),(0x1570d77b0d31aa2d4abc,32,56),(0x1a249ff6a20e7dcb782c,33,51),(0xa16b3e72edbc4693e,33,55),(0xcad9ea9cb2ada72a588,33,56),(0x5b7090d1c434626d608,35,42),(0x23a33812599c37d44c0,36,38),(0x46760e7eb5fcc4bd4a,36,39),(0x4e0fab4ba7ec0224587,38,46),(0x2993dcfb3db30d8e669,38,49),(0x421b485061d71010b0a,39,52),(0xe192c33d26477f89e6,40,53),(0xcfbafb723d147e6957d,41,45),(0x463397156544b3d7fe,41,55),(0xe1bc92c75d4735793b,42,48),(0x14901b269b6f367a4f0,42,49),(0x204b80453463b55c971,42,53),(0x98fedc185da4563838a,42,55),(0x2bb99216678e9b1e0db,43,43),(0x4936079911294082e1c9,48,48),(0x27efc464a978daacc933,49,49),(0x61c439a48933bc194763,51,52),(0x59ca9f7d7f53fde1cb59,52,52),(0x310b8360da609d11949d,52,55),(0x130aa806c0a8bfcb4a56d,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3964 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3964

namespace W113Vega13.C00.N3965
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3965
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3965.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2de9956a5ba0b637cc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x408632468ceaf97bc4,0x120101010001,[.raw 2 0x37dddfd 8 0x12f020138020304]⟩,⟨2,0x25efc860b15d5eeb86,0x110101010002,[.raw 2 0x35dddff 12 0x12f02013801340133020c08]⟩,⟨2,0x1b15d5e1600a79f02,0x110101011002,[.raw 2 0x35ddd7f 12 0x12f02030401380134013006]⟩,⟨2,0x8b88a367b5b541e9e,0x101001011021,[.raw 2 0x377dd7d 8 0x133020138022404]⟩,⟨2,0x2c11992594a8236804,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,0xfdb9097544fb9ac56,0x110101011200,[.raw 2 0x35ddd7f 10 0x1360201380134013006]⟩,⟨2,0x24d9a4a99af77b0ab4,0x210110101100,[.raw 2 0x3dd775f 8 0x135020704013002]⟩,⟨2,0x2de877e6a91093d5e,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x168ba25dfd9067163e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xfd1a588520829baa8,0x1010110100120,[.raw 2 0x1dd77df 8 0x138022404013302]⟩,⟨2,0x2123ac27d08cb0cba4,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020132020304]⟩,⟨2,0x3335aa948604b856,0x1110101010200,[.raw 2 0x15dddff 12 0x137020c0401380134013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3965.length) := [(0x12727a6390607bc965c,3,31),(0xefcc09b33a397e634,3,40),(0x26dbb9383a7c82e61e,4,52),(0xc31b7866143d8c960,6,29),(0x15ddacee4e0346a7b4,10,52),(0x211d26f25e6a5a33c,12,14),(0x2b3cf9fd9993a89724,12,16),(0x10e1ffe8bdc25b8fabe,12,48),(0x3208c7240a2ea3a5e4,12,49),(0x2a022975672176dd80,12,53),(0x166bfe0fbe34a335e,13,47),(0x9e132dede2c5ed27c,13,52),(0x528191b36c46a9432e,14,49),(0x6118d3b857e3d9e1bc,14,54),(0x189459346d0bea6908,14,55),(0x24f1d6bd0050e29078,15,52),(0x91e0c56ed8af99960,16,24),(0x1c2caf593949de3d38,18,35),(0x5497eaf7eb0c071d10,19,45),(0xfb794dcfa716810e,20,39),(0x10438145e381810e1e,20,52),(0x19f5511974b63ce9c,22,38),(0xa4e529d8c48b933da,22,39),(0x29937476158afbd08,22,40),(0xb145e1d0ad6eafb1f6,22,48),(0x63047e8b8d27ac9e02,22,49),(0x800412d05a1f638338,22,52),(0x53fa4f40530fba08c,23,29),(0x1f1f452ccface002e6,23,51),(0x562e2990fa365abb0c,24,25),(0x1a7b42600223391eb4,24,36),(0x5eaad1182412d2990,24,39),(0x4b5ef8d34ff5ae52e,24,40),(0x4643fe064d6c5ae28,24,41),(0x6698531ba878b8c0ac,24,47),(0x1ed6d6e71d3069b184,24,48),(0x5cdf8db47a73e4da60,25,25),(0x4410c3bd32ff85d74,25,29),(0x25dd3815de2c4f8fc,25,39),(0x13d76c24b59b00fcfe,25,43),(0x247272ba5df847c47a,25,45),(0x80c48f4a9b338a0a28,25,47),(0xa53be9e843ad9616ae,25,52),(0x27e2a305f14517fb6c,25,53),(0x363818711d5c655ace,26,51),(0x2ba7eae60bfb0fe6e,27,54),(0xe8baf0d6fe94c3178,29,36),(0x6d95f4616e33ded0,29,39),(0x123762f3255d360d0e,29,45),(0x37490c340b3d956d76,29,55),(0xd34fc31cc62f4d2bc,30,45),(0x35b0c623b42f0d391a,31,54),(0x9081e6f70d43e91510,32,36),(0x4b058a3117e0aa2392,32,43),(0x345a2e32f0292330d0,32,45),(0x1e801ff2195c55921a,32,51),(0xbb2c872ab94fb9eed2,32,52),(0x8f9a0d032606bee1b2,35,53),(0x3617c67da381832,36,41),(0x1575eab163291913d18,36,43),(0x97e767eaa3d60dd58,38,45),(0x50b80f39efeb03d8b,38,47),(0x2914535b44a005638,39,45),(0x4f0ffab2a334df023,39,50),(0xad416504cd5a6fe3e,39,55),(0xfc7bb5d49f6ee0f22,39,56),(0x4ffca3632ddd9aceb,40,47),(0x184d6c6cb68b0aa24b,41,45),(0x1317808b6ec276b2fb,41,47),(0xb1b81e8444981cae,42,45),(0xff3c0d1048053f5e5c,43,43),(0x87842277e1f39cb1f9,43,50),(0xf1e152300786544ba4,48,48),(0x35eeaab69df6dc6d19,48,56),(0x90913a1054a8968ed0,49,52),(0x2dabf86ce8cef6af1d,49,54),(0xabcc2af707e1db1a22,51,54),(0x201e3a6bba57d8d42c8,52,56),(0xb8d56eb1be0e0c082,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3965 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3965

namespace W113Vega13.C00.N3966
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3966
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3966.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x5231d1020e1bc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x55c83f9eaaf5e,0x110201010001,[.raw 2 0x35fddfd 29 0x12f020a3719340a312330142d0a2b01270a24021d08190e1812144119]⟩,⟨2,0x111fe66661954,0x110101010002,[.raw 2 0x35dddff 27 0x12f020a372334053128300a2d01270a230a1a06180e1602154b17]⟩,⟨2,0xdbe368b60e0e,0x210101010001,[.raw 2 0x3ddddfd 30 0x12f0201c8374b3601c83101c8307d2b0d270226019623141a3c1802c515]⟩,⟨2,0x18355b34d63b2,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x130020135020704]⟩,⟨2,0x1b00a81952846,0x210110101100,[.raw 2 0x3dd775f 8 0x135020704013002]⟩,⟨2,0xd27e3656dab0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x12a729db3034,0x110101012100,[.raw 2 0x35ddddf 6 0x13602013702]⟩,⟨2,0x359effb6de136,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,0x12a5276f49be4,0x1201010101110,[.raw 2 0x1f77757 30 0x1c8374b3601c83101c8307d2b0d270226019623141a3c1802c515012f02]⟩,⟨2,0x1f949c4a63ab6,0x110010000112,[.raw 2 0x35f7fd7 10 0x1310201370136013206]⟩,⟨2,0xb28547174844,0x10110101102,[.raw 2 0x3dd775f 8 0x134020a04013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3966.length) := [(0x2c1e1e64e3608,4,52),(0x2a82b0544d17a8,10,52),(0x255f6e61bdcf0,12,13),(0x24a2110cd9aec,12,22),(0x13a1b609a11570,12,46),(0x25fb2b28b87f8,13,24),(0x17beadfa91ca2,13,48),(0xb60e4be0136,13,54),(0x706453915cb2a,14,49),(0xa44921801137a,14,54),(0x2b84926c03da,14,55),(0x4ae8bca603dfe,15,55),(0x1295ae6cfcc2,17,47),(0x5f9a473902d9e,18,47),(0x1b3347c8fcfe,19,45),(0x26d4580c89f8,20,39),(0x3b399a16cb528,20,48),(0x25c660b018720,20,52),(0x35e17e3a12d2,21,45),(0x661e4d39da88,22,38),(0x85c459bab0aa,22,39),(0x2ff11c9335ae,22,40),(0x7b8ca65caa0ea,22,48),(0x94d415dd07808,22,52),(0x190708928f574,23,25),(0x2888c5032f08e,23,47),(0x4ae8bca603dfe,23,51),(0x158c9ff1228fc,24,24),(0x817c103ff4658,24,25),(0x499e77da80b8,24,30),(0xbb30e7adc58ec,24,36),(0xfefb62b6330c,24,39),(0x42b56b97bffc,24,40),(0x19f2c24f8a06,24,41),(0xaf9480875a25c,24,43),(0x4706316258ef4,25,25),(0x2983266a20f20,25,32),(0x5e6e027ec57e,25,39),(0x1bff2c82d07ea,25,43),(0x934aa2f2df84,25,45),(0x54e5f8ce4cc0,25,47),(0x1ec62d51ac1c6,25,51),(0x10cf0ddede67d4,25,52),(0x3fe290dd1afa,25,53),(0x7d6a33d9460a6,26,45),(0x6ed8f0ce0ddc,26,47),(0x65ae7e968803a,26,55),(0xc322cb5528a,29,38),(0x7bc748fdf7e,29,39),(0xf7f61ceb5fcac,31,54),(0x45869b89312a4,31,55),(0xbd5d54e4204,32,36),(0xed19fb479d9e6,32,43),(0xa2c91394584ee,32,45),(0xef2b76f2026fa,32,52),(0x29398cf72853c,32,53),(0x200b049dd8578,32,55),(0x7784fc991b84,33,48),(0x5eaeaa72102,33,51),(0x12829286abe48,33,55),(0xe576f7c309c00,34,52),(0x2da72db0bc2a2,35,50),(0x5b952aa02034e,36,43),(0x54cfb57178c8,38,45),(0x1046a81563ee3,39,45),(0x3c70a2b937ba,39,54),(0x21d87ece17ba,40,46),(0x898b0e37e5d8,40,47),(0x3c6361ad1965,40,54),(0x1fddc7655030f,41,45),(0x7219413203e9,42,45),(0xab161d64cc185,43,43),(0x152bf5480a6b2,43,50),(0xd32f2b0b36db,46,48),(0x11dd983bbd95a8,48,48),(0x16249a59523ff4,49,52),(0x42b25007b2f60,49,55),(0x1133dde064602e,54,55)]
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
theorem conclusion : AffineWireTree.Solves t3966 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3966

namespace W113Vega13.C00.N3967
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3967
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3967.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xa858ea66d4d8b8254,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1edba4251f3bb1ed6,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020136020404]⟩,⟨2,0x66cc3ad2075816dd8,0x210101001110,[.raw 2 0x3dddf57 32 0x12d02019636193201af31019630322f642b072803260196233c180a0d01fa17]⟩,⟨2,0x1662ea781f98ad28,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x130020135020704]⟩,⟨2,0x6159861e4dd1c1e02,0x110201010001,[.raw 2 0x35fddfd 21 0x12f023736372d01270a1f0a1a20180a140a136911]⟩,⟨2,0x146a550cf7056a464,0x110101010002,[.raw 2 0x35dddff 27 0x12f020a36233423300a2d01270a230c1a04180e16020e0a034b17]⟩,⟨2,0x11d8e0f4837934c1c,0x210101010001,[.raw 2 0x3ddddfd 27 0x12f020a36053314310f30052b012714230818021102101e031e17]⟩,⟨2,0x4edf372dd3bce4016,0x110201000011,[.raw 2 0x35fdff5 26 0x136012f012d06012a01290128012701261421141a461801af11]⟩,⟨2,0x5b0619b3bf30b79a8,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,0xd74a9091251d9944,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f0203040136020204]⟩,⟨2,0x9bf9c07ff0add038,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x2702d3508b9343096,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1e44ed05065df95c,0x1001010110021,[.raw 2 0x1f775fd 8 0x136020404012d02]⟩,⟨2,0xc9d7e403cbe6ae74,0x1001210110001,[.raw 2 0x1f775fd 22 0x5a365a2f192e012a02290a1a2e180a17018c11012d02]⟩,⟨2,0x51a3f73ba0cffee0,0x1001210101110,[.raw 2 0x1f77757 21 0x3736372d01270a1f0a1a20180a140a136911012f02]⟩,⟨2,0x775bb59d13410f8a,0x1001010100112,[.raw 2 0x1f777d7 10 0x136020204012f020304]⟩,⟨2,0x166a142e2310f7ad0,0x1001010101112,[.raw 2 0x1f77757 27 0xa36233423300a2d01270a230c1a04180e16020e0a034b17012f02]⟩,⟨2,0x3cc4f6c7f1670b95a,0x1101001010012,[.raw 2 0x177ddf7 8 0x130020134020a04]⟩,⟨2,0x45af08b9938edb6ae,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020132020304]⟩,⟨2,0x1c7581daa6dee063c,0x1011010200011,[.raw 2 0x1d77ff5 10 0x136020a04012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3967.length) := [(0x8f31fe8aadfbe65ac,3,22),(0x305d40b9de5b99a4,3,38),(0x2c603928e2c2ed13c,3,40),(0x2d0a5a0caa7b983b68,6,29),(0x2bd60297f3b9e2de4,10,39),(0x617c184ff66ca2230,12,15),(0x3f0f3c2e73ac64d10,12,22),(0x16d776b1f6185452c,13,14),(0x4cd130953de6a5f0c,13,23),(0x557ffa85f673a7232,13,51),(0x7e2965d4bdd0e4a64,13,52),(0x5ad2598ec51087358,14,20),(0x9f77a3f67dca89f4,14,22),(0x413e3767591e691a,14,40),(0x1b3fbcfe700a10bd6,14,46),(0x15ec82a37ecf22e720,14,49),(0x7e243ec26c63d9d0a,15,46),(0x557ffa85f673a7232,15,48),(0xea87ddd318de7484,16,22),(0x22dacf089d9270418,18,48),(0x3404c1b7e275965a0,18,49),(0x24c1ee5dfb3d5611a,18,51),(0x45ae21ceb7813a378,19,35),(0x4a6917fccdd8c1c0a,20,49),(0x136ecc983a82a38ba,21,44),(0xd9d965cc052b9ab12,21,54),(0x3a6a2380c993747c0,22,31),(0xf89c96a891441d6a,22,40),(0xa28f8d8509d0edac,22,45),(0x1a800e03b4c063c9c,22,49),(0x166fa385fa2acfd22,23,49),(0x5524eddfca44a0dec,24,25),(0x139b1a285de9ec170,24,30),(0x1d37392ff18100b26,24,38),(0xb9700cbb969823d2,24,39),(0x1583c8fd52789cb88,24,40),(0xd059e2cf32217816,24,43),(0x4e096158191123150,24,52),(0x2119833f5805db6582,24,54),(0x8c90c21c1d7dd19c0,25,25),(0x63f29906e73cdf2f4,25,32),(0xc50386e191290406,25,38),(0x7a786aee53d92e8f0,25,52),(0x138168eef17fc44020,26,53),(0x4568c9691bdce169e,27,47),(0x85dcd0dab65c34f0,30,32),(0x2381c3e206e91a6e,31,49),(0x617c184ff66ca2230,32,36),(0x3deec6faec2e9d22,32,39),(0xf739f2b19836c177e,32,43),(0x148a38c16fd1d0ca6c,32,52),(0x1bd618fa8d732ddd94,32,53),(0x13173f93ca2c2d93aa,32,54),(0x8da39d2ab2fca3ab8,33,49),(0x7fd69315550a7554,33,51),(0x40ab6da1316c46963,38,45),(0x63ede97c423228b0,39,45),(0xa1f15aeb79ac1509,39,47),(0x5f1ce883eea1915,39,49),(0x1273b22cbe464ecb9,40,45),(0x4fdc8b2cd40c83ebd,40,47),(0x315a69ce00482c3b,40,48),(0x1ff5a4c555429d55,40,51),(0x12ef54c142bf98d40,41,45),(0x69a37d28ca923015,41,47),(0xf71134a13abcd74d,42,45),(0x4321d9d7e12a2059,42,47),(0x181b0d1deea9a4b,46,48),(0xb0b4fdaca7da850f1,48,48)]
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
theorem conclusion : AffineWireTree.Solves t3967 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3967

namespace W113Vega13.C00.N3969
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3969
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3969.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x448a85,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x18df3c39,0x110101020001,[.raw 2 0x35ddffd 25 0x12f020a340a310a2d052b0a23041a06190818021414031915]⟩,⟨2,0x1cd9e35,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xfbca20d,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x89812b,0x110010001112,[.raw 2 0x35f7f57 8 0x131020304013202]⟩,⟨2,0x106341d6,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3969.length) := [(0x2ac57,0,0),(0x54eed,0,1),(0x54ec4,0,2),(0x55769,0,3),(0x551b0,0,4),(0x54d9e,0,5),(0x55070,0,6),(0x5516d,0,7),(0x55065,0,8),(0x54d40,0,9),(0x55291,0,10),(0x551b0,0,11),(0x54d0f,0,12),(0x2aa7f,1,1),(0x556f5,1,2),(0x55290,1,3),(0x5504d,1,4),(0x54e33,1,5),(0x54c59,1,6),(0x55154,1,7),(0x54fd8,1,8),(0x55139,1,9),(0x54b82,1,10),(0x55301,1,11),(0x54f50,1,12),(0x2ab56,2,2),(0x54ca2,2,3),(0x54df0,2,4),(0x54ea1,2,5),(0x54dd2,2,6),(0x55603,2,7),(0x54ac4,2,8),(0x5565e,2,9),(0x54c2d,2,10),(0x54fa4,2,11),(0x5531f,2,12),(0x2aa35,3,3),(0x552f3,3,4),(0x551dc,3,5),(0x55259,3,6),(0x55448,3,7),(0x54fe0,3,8),(0x54e7d,3,9),(0x54e3b,3,10),(0x54cc6,3,11),(0x551e0,3,12),(0x3a116fab,3,25),(0xbfb0c4e9,3,47),(0x164d0d9a,3,48),(0xb79f1602,3,50),(0x9101154d,3,51),(0x2a924,4,4),(0x551c1,4,5),(0x551d4,4,6),(0x54ea7,4,7),(0x553dd,4,8),(0x54df3,4,9),(0x55061,4,10),(0x551a2,4,11),(0x54f6b,4,12),(0x2aa45,5,5),(0x552d4,5,6),(0x54d18,5,7),(0x555db,5,8),(0x54d89,5,9),(0x552bf,5,10),(0x55132,5,11),(0x55102,5,12),(0x2a95a,6,6),(0x54d4d,6,7),(0x55476,6,8),(0x54ded,6,9),(0x554ef,6,10),(0x55176,6,11),(0x55021,6,12),(0x2a8c2,7,7),(0x54ee9,7,8),(0x550df,7,9),(0x55178,7,10),(0x5534b,7,11),(0x54e5a,7,12),(0x2082683d,7,50),(0x2aaa0,8,8),(0x54e4d,8,9),(0x54fac,8,10),(0x54e30,8,11),(0x552d7,8,12),(0x2aa53,9,9),(0x551cf,9,10),(0x553d3,9,11),(0x54fdd,9,12),(0x2ac0d,10,10),(0x54e13,10,11),(0x5530c,10,12),(0x2a6fd,11,11),(0x5533d,11,12),(0x2a7f0,12,12),(0xa9f7455d,12,49),(0x14e7c96,12,51),(0x779845c,18,51),(0x32d4f43,18,52),(0x8c39c60,21,49),(0x35a31a59,22,36),(0x9b9d36,22,38),(0x23d6b97,22,39),(0x12625a7,22,40),(0x12cf4743,22,43),(0xbe1bb88,22,47),(0x1fe65cee,22,49),(0x27e1a388,22,51),(0x10520d04,24,25),(0xf052dd7,24,35),(0xcf89ef8a,24,36),(0x30d383f,24,39),(0x301a34d1,24,44),(0x23d64dc7,24,51),(0x13b3734e,24,53),(0x26d8d4b8,25,34),(0x794afde,25,36),(0x154d94c,25,39),(0x75da6d5,25,44),(0x2fdbaef8,25,49),(0x26e8ab49,25,51),(0x1144da3,26,39),(0x1270a9a,29,35),(32357,29,39),(0x34369112,32,36),(0x101079c,33,39),(0xe63a545,33,49),(0x6ea1be,34,38),(0x20c5efbf,34,43),(0x3fb10927,34,47),(0x2ab61ead,35,43),(0x97dee430,35,45),(0x14773697,35,46),(0x8fa3acd,35,47),(0x1d53223e,35,48),(0x59b7b7a5,35,49),(0xc7ce7d7b,35,50),(0x3f53f04c,35,51),(0x102ffdf43,36,45),(0xa27299b8,36,47),(0xa159bcdf,36,50),(0x61b67cfa,36,51),(0xf6816514,36,52),(0x72d3bf3,39,45),(0x53d178,39,50),(0xdd6af8,39,51),(0x15bf03a,39,52),(0x24de103,40,45),(0x16a0b5,42,52),(0x3b983ce3,43,43),(0x1c8eb44b,43,45),(0xb7e473e,43,50),(0x9bc2411,43,51),(0x83e2883a,44,45),(0xc716eba8,44,47),(0x2206bda3,44,50),(0x4a49036,44,52),(0x1a6360ed,45,47),(0x2eb8ca97,45,48),(0x7c78e934,45,49),(0x1e17d24f,45,51),(0x683acd5,47,49),(0xb3b861c,47,52),(0x1190667,48,49),(0x323beaea,48,52),(0x10f61869,49,51),(0x31a85577,50,52),(0x7af5d458,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xc42d9,![25,-26,-17,16,-5,2,14,5,-6,-12,40,-9,0]),(0xf20d9,![19,18,-18,37,22,20,4,-1,23,-40,-34,-16,0]),(0x4be92d2,![1,0,-1,0,-1,-2,0,0,-1,-1,3,1,4]),(0x186dfa,![18,29,40,12,-14,-33,-29,29,-38,15,-21,4,-8]),(0xf0883,![40,-9,-22,24,14,-11,0,2,3,-9,-3,0,-14]),(0x188615,![19,21,-31,-32,13,17,20,29,-19,16,-25,-40,29])]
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
theorem conclusion : AffineWireTree.Solves t3969 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3969

namespace W113Vega13.C00.N3970
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3970
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3970.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x44db4d375842b197e,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020132020304]⟩,⟨2,0x178fc66714a1c294,0x110010001112,[.raw 2 0x35f7f57 8 0x131020304013202]⟩,⟨2,0x56b3cceb68fddde4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1b161d628ddbf4be,0x120101011001,[.raw 2 0x37ddd7d 10 0x12f0203040135020904]⟩,⟨2,0x50e3e1bc07cf8382,0x110101021001,[.raw 2 0x35ddf7d 21 0x12f0203040a350533052b021d02190418020e0a0f]⟩,⟨2,0x1bc961a60409e4c42,0x120101010001,[.raw 2 0x37dddfd 23 0x12f0205350534052d052c0a230418041602140a031413]⟩,⟨2,0x1d8d22856afe870da,0x110101020001,[.raw 2 0x35ddffd 17 0x12f02053505340533021e041a04180f0d]⟩,⟨2,0x91133d5de291719e,0x101001021011,[.raw 2 0x377df75 19 0x133025035502f01290a212a180a150a0f690f]⟩,⟨2,0x256736cca0075fdc,0x101001011021,[.raw 2 0x377dd7d 24 0x1330205d5350b2a04290784242821461d6e186e1407e811]⟩,⟨2,0x1b9baf399097c7af2,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201350132012c020308]⟩,⟨2,0x471aecf6a2663892,0x101101210001,[.raw 2 0x375ddfd 12 0x132012c012b060135020304]⟩,⟨2,0x4c15345eb6da31d0,0x1001010121110,[.raw 2 0x1f77757 17 0x53505340533021e041a04180f0d012f02]⟩,⟨2,0x4615cb65d5eef9c8,0x1010010201110,[.raw 2 0x1df7f57 12 0x1350203040132012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3970.length) := [(0x24cd1a36aa15fdb9a,3,40),(0x1d6a8c3401d185546,13,45),(0x408ba269faa9411b4,14,49),(0x175209b49bbcb5840,14,51),(0x250a48ff3af5619d4,15,36),(0x109c15439427bd4be,16,51),(0x33ea8a2cf43378de6,17,43),(0x3d7d992e5ec90294a,17,48),(0x8a4d54869c5d832a0,17,49),(0x35da3c20b7fdeb95c,18,43),(0xc322c1cbaf65f34c,18,48),(0x1a77c9b87c241bab2,18,51),(0x2d202793594477d58,18,52),(0x5cbd61bc85c0c071e,18,53),(0x1007bfec777e3eb34,19,43),(0x43e6580ef0ba7a68e,19,51),(0x1394fd35edeae7b68,20,25),(0x54e5a9b4b57a5eb0,20,36),(0x106e5dbedc655f6c2,20,47),(0x1f597ba6a5cb60a70,20,48),(0x3ef7300d8844c8d8,20,49),(0x3775b07416ebeb1bc,21,44),(0x50afdb2f09f25b4a8,21,49),(0x12d7e0bb8a36851dc,22,25),(0xcc3c90ba4d71678,22,35),(0x53ab6db521c4b3de,22,39),(0x3171b5dac00a7042,22,40),(0x147a9aed37fb53d78,22,49),(0x2753751cf34f66ae,22,53),(0x1a7ea7603a1badd2c,23,25),(0x793545812c0949840,23,47),(0x12617ac738224c21a,23,51),(0x838fcd4b7dadeb6c,23,52),(0x1ccf9fb9eebe41878,24,24),(0x3ffc7a0f7b3280f48,24,25),(0x2b19b18aff7299af0,24,31),(0xd512475ebf8b44b4,24,39),(0x238ef1a091202dba,24,41),(0x7b01f3f97d7f4346,24,44),(0x4571f6e6865eead66,24,49),(0x2660e4423971cf8d4,25,25),(0x165c7f467ac368e4,25,29),(0x45f78a0cbb21c430,25,33),(0x3582363f52ddfc726,25,45),(0x255c11562b839319c,25,50),(0x632fdd8fd413829b4,26,36),(0x13f8830fa14619e5c,27,47),(0x11788072cc2b1ee50,29,36),(0x6d330fd5cc29befc,29,44),(0x84e5cc0064547ef0,29,48),(0x1e17954a5b2edad42,30,45),(0x3eeba38daeed92d5e,31,45),(0x508098894e7a0ca74,31,51),(0x786880b76b9ceae0e,31,53),(0x16c6db0e1782c4d00,32,36),(0x1d8884514ad4c16c0,32,49),(0x36abd7ae25f1864c8,33,49),(0x104fecd10ab0a34c0,33,51),(0xd71323ea64d0df470,36,52),(0x68f0890242268299,38,45),(0x7324962d3c97869a,38,47),(0x2bae70095ac96de8,38,50),(0x12da8af98098c35e3,39,45),(0x9cd3221bda06d5a,39,46),(0x1728f84c2978204b5,39,50),(0x3c35f0e66d67744,39,51),(0x4a6a0d16e604d1a7,40,45),(0x117b44c80a9481005,40,50),(0x963cffaff02d6fd1,41,45),(0xc2b2424effcd9ea6,41,47),(0x2875515c5c4f8add,42,45),(0x45e7193d15341bf4,42,47),(0x5cb207b64a43cd1e,42,51),(0xf9684a15e63f6b9d,42,53),(0x1302f4f382a62d7e5,43,43),(0x1f6724e8c423501ce,43,46),(0x273bba5dd7f98ac4,43,50),(0xfd7375007dd890c3,48,48),(0x20e24bd45f829ecfa,48,52)]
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
theorem conclusion : AffineWireTree.Solves t3970 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3970

namespace W113Vega13.C00.N3974
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3974
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3974.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x5133cfbe405dfe3c,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020132020304]⟩,⟨2,0x1181edf24fc8d814,0x1010010001112,[.raw 2 0x1df7f57 10 0x135020132012c012b06]⟩,⟨2,0x4de94967a601a16,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3434eaef5caf29f0,0x110101020001,[.raw 2 0x35ddffd 25 0x12f02053605350530052d052c052b0a230219061802140a15]⟩,⟨2,0x256a0447a2eea44e,0x200100111100,[.raw 2 0x3fdf55f 22 0x12b02323519334b304b2c012a022802270a0d019611]⟩,⟨2,0x3d7689815e7923a,0x1001010121110,[.raw 2 0x1f77757 25 0x53605350530052d052c052b0a230219061802140a15012f02]⟩,⟨2,0x706bc0a1371a76e,0x110001021011,[.raw 2 0x35fdf75 19 0x1360203040533052b021d02190418020e0a0d]⟩,⟨2,0x138030d63b1586ac,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020133020304]⟩,⟨2,0x1105117667ead26a,0x121001011011,[.raw 2 0x377dd75 10 0x1360209020306013302]⟩,⟨2,0x492065b76f3c06e,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x130020133012c012b020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3974.length) := [(0x3182079ef77066a0,3,22),(0x2515b927f17a411e,3,40),(0x54cb41bcf0a840c6,13,45),(0xaced0dda6127040,14,24),(0x10a27549ee59b3a6,14,48),(0x542643789adccd16,14,53),(0x2f7a9278d943de5e,16,43),(0x168aa83419b517a6,16,53),(0xa79c09e32a11278,17,25),(0x11038f662fcf4368,17,49),(0xd2b8cff96e56680,18,20),(0x7dabb7da6315a472,18,54),(0x14722b09ca13f9cc,19,43),(0x1f8c9d09052d1480,20,23),(0x150b45ec43f7a8ce,20,43),(0x4d7ff8f4d736cd82,20,50),(0x1a53a8ba42c57d4,21,25),(0x6162b213244ccc84,21,43),(0x67bbe7e386b2daa2,21,44),(0xd941985c76b74cb6,21,49),(0x878e3f4cc2ea0948,22,36),(0x12ec9b40e02379c,22,43),(0x20ce7730519385e,22,53),(0x43c326e0a0a54e8,23,24),(0x97cf2913ba4c94c,23,25),(0x123cef64021366,23,44),(0x3dac2481f23f8446,23,54),(0x22cbfc508a2dc862,24,25),(0x631788c6dbc12c8,24,27),(0x5a738e3f7b6180fc,24,31),(0x8e2c7321cd0838,24,39),(0x69767c565b55443a,24,44),(0xc705ea01ab58570,24,48),(0x25a819502a274456,25,25),(0xb5b098d8f225f6,25,26),(0xab2d017b1e1e690,25,27),(0xb840436f98fd586,25,31),(0x3a945ffc798ed763,25,45),(0x4213bd0c4aec6265,25,50),(0x231ac8c29fb85f4,26,39),(0x20c7dddc905ab346,26,43),(0x96d5e6434e8147c,26,45),(0x1b66e8edcfa06c0c,26,48),(0x3b6b5a38092103e,27,39),(0x6f7990fbfc120d1e,28,54),(0x9b1c328e9b8f84,29,39),(0x4b3c0f69cba8ec08,29,44),(0x26e5845a19f7c926,29,47),(0x1ac6e2a10a591536,30,45),(0x12d8f7e4a5fc9780,30,53),(0x393760314ae536,31,39),(0x2cf4616f689748c,31,53),(0xc717afb2270904bc,31,54),(0x3a59a12c9e7b061a,36,51),(0x111f8d93c3018f5,38,44),(0x62ee06a7d198091,39,43),(0x1e546cab4136da1e,39,45),(0x20f80890595af045,39,50),(0x1485c64e16f79cb,39,52),(0x49b713169e90240,39,53),(0x965e235b36039e,40,47),(0xefc351083593d9a,40,50),(0xdfd65aea92211e,40,53),(0x1c751d602ccf47d,41,45),(0x3b9b777c1ead073,41,50),(0x43c3768acf44354,42,43),(0x12b9faf46ce47f0,42,53),(0xb7a17ab5b91e3be,42,54),(0xc5c6bb20aac12308,43,43),(0x7c72d377f3f4b16c,43,48),(0x183cd7a5550558b2,44,45),(0x64e97346054b952b,44,52),(0x1b4988f421fcb0ee1,45,49),(0x82fc334300f53caa,47,47),(0x3eacd3143e9fa770,47,54),(0xf6a33b2354b0b27c,48,48),(0x561ac3d394925e86,48,49),(0x8541d6fb1547c30,49,51),(0x3e0eb71d12027a0,49,53),(0x3427c37fe4f06940,50,54)]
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
theorem conclusion : AffineWireTree.Solves t3974 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3974

namespace W113Vega13.C00.N3977
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3977
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3977.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x84c64d5e2164364558,0x1001010120110,[.raw 2 0x1f777d7 27 0xa3819370a350a310a3032230a22081d0a1916182315012f020304]⟩,⟨2,0x124816c60e4a4a1f516,0x1010010001112,[.raw 2 0x1df7f57 10 0x135020132012c012b06]⟩,⟨2,0x1433225e9d0e0e4f818,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020132020304]⟩,⟨2,0x1029235efb0080a1a72,0x110101020001,[.raw 2 0x35ddffd 19 0x12f020538052d0a23021d021a021904180a0f]⟩,⟨2,0x5951c18ab15e17433a,0x110101021001,[.raw 2 0x35ddf7d 27 0x12f0203040a3819370a350a310a3032230a22081d0a1916182315]⟩,⟨2,0x11e9e93bdb3994fe802,0x110201010001,[.raw 2 0x35fddfd 8 0x12f020136020104]⟩,⟨2,0xba90d8e3d5d12d5bae,0x200100111100,[.raw 2 0x3fdf55f 22 0x12b02323519334b304b2c0129022802270a0e019611]⟩,⟨2,0xc61878d8caf9159380,0x1000120111100,[.raw 2 0x1fdf55f 27 0xa3805370a350533052f0f2b0a2402200619081804171e17012c02]⟩,⟨2,0x570c1817c179e1f564,0x111021000011,[.raw 2 0x357dff5 27 0x12c020a3805370a350533052f0f2b0a2402200619081804171e17]⟩,⟨2,0x11a6124aa3024a7e5a0,0x2110010001110,[.raw 2 0x35f7f57 6 0x13802013202]⟩,⟨2,0x3eaf37ebe13f490430,0x1201010101110,[.raw 2 0x1f77757 27 0x14381e3614300a2d142c192b14230a220619021602142317012f02]⟩,⟨2,0x87ad640795a8a51d86,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020133020304]⟩,⟨2,0x3aecd6c963fd768418,0x2101001011011,[.raw 2 0x377dd75 8 0x130020304013302]⟩,⟨2,0xa7607386b74f449c66,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x130020133012c012b020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3977.length) := [(0x1c413008b5a527f8350,3,38),(0xf368fdf351a43d3dd2,3,40),(0xdb11369cd9fbc0488e,3,42),(0x2c20fa283817de11bbe,13,55),(0xdcbcb81b4f9a6ee89c,14,49),(0x1258e285967eb1ca6f4,14,53),(0x1d93fd69e2b1d1a212e,15,43),(0x5adea78981ba21fcd7e,16,55),(0xc9ed6a9c1f96e037f0,17,25),(0x687ee8b61bc62c2794,17,49),(0x3bcf2ce79768a373d8,18,53),(0xfcdcd44a90987c42ec,18,56),(0x28819619e38e693720,19,24),(0xc7bae00e7629e7ee90,19,25),(0x2aa247d8e617badce38,19,43),(0x3701b7f12bdba590a4,20,25),(0x2fc922aa3eb9effafd4,20,54),(0x1a3b006f41ebb56f9f8,21,25),(0x29cf9f6e5131acc8b96,21,43),(0xe235cd6672109cf1e8,21,44),(0x8dff4ae796c85dc888,22,24),(0x1c2d368283a740c955a,22,49),(0x4e46a1fb78f3c923ba,22,53),(0x1734778b47d31ffbbd4,23,25),(0x161b5537caa1e7d60a8,23,29),(0x41c930524ab5adf2f90,24,25),(0xbc6eadcc7e291d6f44,24,31),(0xab3b2fd736a2b17a51c,24,36),(0x7d75b9a07949e067c,24,39),(0x3d3ff3f4c1a2ee99332,24,54),(0xcdf33fdfc29c62d64,25,25),(0x22c18430ce57c500d0,25,26),(0x146b513f6b86a2e8b1c,25,27),(0x83c22063c589e4a46c,25,28),(0x2a1d851f9e96f1c770,25,30),(0x6a6a4de76067a517c,25,41),(0x1ad3a7e12fa2ad6c84,25,42),(0x11900f2a37e20690a42,26,49),(0xdec6aaa0e4f2e7676,26,53),(0x6a253ada003d2459992,26,56),(0x79166a39c1574a88040,27,55),(0x3f0d9a2ad5c6d76a10,27,56),(0x4b7db1e7586df9adbc,28,47),(0x3bb975b21558da9e60,29,30),(0xae41f0ad6cfd5d5220,29,31),(0x2fd4a58b383943c9c2,29,40),(0x267d2bc0701cea8a70,29,42),(0x3f0d9a2ad5c6d76a10,29,44),(0x13bc93bfcbe42fbf06,29,49),(0x323c6e6c046ebd43034,29,54),(0x15eaa7da232f2c4eec,31,32),(0x96b2491a0b9c065c148,31,35),(0x584c5a099c0dc5bf8d4,31,53),(0x1b957893145c9e7a384,32,43),(0x654525a52c3635c410,32,49),(0x438112e2a19e071b98,33,43),(0x1213a994239a09e39c,33,49),(0xc2bc35571f7e28911a,35,40),(0xde37fcddc797a59d80,35,42),(0x2384aa5c4a56701d2d,38,44),(0x3e472d1332117919ff,38,45),(0x553c26e9d775583c18,38,49),(0x29f28ddd7065f08612,38,53),(0xa8a5f83e21b019c2ae,38,54),(0x325a90628a09c92bc,39,45),(0x3ad4bc4ade0e3ec37d,39,48),(0x96a85416bc2a428f2,39,53),(0x958db06c022bc835d,39,55),(0x6dbee1a2c823221cb1,40,47),(0x53eb679016d7e112c8,40,53),(0x147753ef2d0c506975,41,43),(0x15fee4ea9aa61c2bb6,41,55),(0x4d9ccb62c08bcf6449,42,53),(0x93172e9db38ce4805ed,48,48),(0xe997157df902bddce1,48,56),(0x3ecee47d098cc03cb98,50,56),(0x1896f8c32cd3c19c905,54,56)]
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
theorem conclusion : AffineWireTree.Solves t3977 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3977

namespace W113Vega13.C00.N3978
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3978
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3978.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x3665c7aace7af42d7fa16,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020133020304]⟩,⟨2,0x147e8b023318cc056184a,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x130020133012c012b020308]⟩,⟨2,0xb5dece7fea03fbeb416a,0x211011001011,[.raw 2 0x3d75f75 12 0x12c02030401330130012b06]⟩,⟨2,0x3e44ccb89f07376b8bbfe,0x110101000210,[.raw 2 0x35ddff7 25 0x1370205380a350530052e052c052b142306180217020e0f15]⟩,⟨2,0x145a86bf99818a3a60ec,0x110101001210,[.raw 2 0x35ddf77 23 0x12d020538053505320a310530052f14230818020e0f13]⟩,⟨2,0x42dbc0b8ed4a20b7b3d2e,0x110201010001,[.raw 2 0x35fddfd 8 0x12f020136020104]⟩,⟨2,0x122b310e4a590891a03e8,0x1001210101110,[.raw 2 0x1f77757 8 0x136020104012f02]⟩,⟨2,0x2f5168cd54ea16833b1c0,0x100100111200,[.raw 2 0x37df57f 31 0x12b021e381e3705362d350a3405331430142c0126142304190618020e281b]⟩,⟨2,0x8b694ada198dc39e0e38,0x1001010101112,[.raw 2 0x1f77757 27 0xa38193619350f300a2d0f2c142b0a230a22061904161e17012f02]⟩,⟨2,0x123c9a9eb69ec4fe7713c,0x200100111100,[.raw 2 0x3fdf55f 22 0x12b02323519334b304b2c0129022802270a0e019611]⟩,⟨2,0x27daac8aeb9d41a410722,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b024b387d35323319304b2f192c022808270196231e1d3c191e1601e119]⟩,⟨2,0x38d0ba41e2d1e0ab465a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x64eab240ac23308e9d0a,0x1011011200011,[.raw 2 0x1d75ff5 31 0x4b387d35323319304b2f192c022808270196231e1d3c191e1601e119012b02]⟩,⟨2,0x2581ecf1e69d24748f72b,0x2010110101100,[.raw 2 0x3dd775f 8 0x133020304013002]⟩,⟨2,0x278cf5409586aa46fc59d,0x210110101100,[.raw 2 0x3dd775f 12 0x133012c012b020308013002]⟩,⟨2,0x157f7eb4249c8b8f5995e,0x1110010000112,[.raw 2 0x15f7fd7 32 0x1c83501c83302f73102ac30192b0128012703261e121e1003db150138020304]⟩,⟨2,0xfe97917a04157ad05756,0x1001010100112,[.raw 2 0x1f777d7 29 0xf380f371e360f3514311430142314220619021802162317012f020304]⟩,⟨2,0x3b838f214ff190cb4da14,0x1001010110201,[.raw 2 0x1f775fd 23 0x538053505320a310530052f14230818020e0f13012d02]⟩,⟨2,0x36471aea1214387a2e85a,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020132020304]⟩,⟨2,0x1b26edc5a11e0bdc944ca,0x1010010001211,[.raw 2 0x1df7f75 29 0x13502323832370530192c462b01263223081d081914180811120e5f19]⟩,⟨2,0x1396b1be4c79693ba1f52,0x1101001010012,[.raw 2 0x177ddf7 16 0x13002013801350133012c012b02030c]⟩,⟨2,0x215190b81e931682cc172,0x111011000012,[.raw 2 0x3575ff7 10 0x12c0201350132012b06]⟩,⟨2,0x3d8d83dad85027eac544,0x1000100111102,[.raw 2 0x1fdf55f 10 0x1350132012b06012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3978.length) := [(0xcb1fe46a2785278666b4,3,38),(0x3ac9f3a539818b84dc4d4,3,40),(0x36df459d8447f416edd2b,13,48),(0x2ad630862d2bb39bda0c,14,29),(0xdfea1254f0b9c810664fe,15,43),(0x1c552b20668d5d5b0b9c8,15,48),(0xc5d093005eab35fffd34a,16,53),(0x8285b45f151c346c18c20,17,43),(0xc39e9a6e9dfeb29f9920,18,25),(0x70a87fc576175da5b8cf6,19,43),(0x3eb338d3eb3e081364fb7,19,48),(0x9e6e61aa6a5462d09460,20,35),(0x11b08c85d36a11ee4bd4,20,51),(0xc6d2c46f3900249503fe6,20,54),(0x5315a7230c9ab5f425e20,21,44),(0x9d2e395ead184711990e4,22,24),(0x4dd3bc255b7123abc67fc,22,25),(0x7be05c3751122a02c324c,22,53),(0x12e734d80999d6729ded4,23,29),(0xcd62e533d7f696d9a784,23,35),(0x682d2d8df2bfbbce7d7e8,24,25),(0x4f6b0e5808f593cf4330,24,39),(0x796ae6b6f94b06783ab2,24,40),(0x34bba4934a48bcbeb0b0,24,41),(0x182433dc6ff6379e2be8e,24,48),(0x2c1db3bf2daffb9cb98c,25,25),(0x302dec9cff4ee2b3fcc08,25,28),(0x158cc6cb90fd48e5c6d54,25,39),(0x1fa293b980d384003ac4,25,40),(0x6c6b5f725c1f3fba23ab8,26,49),(0x1d791e6476bc77c0c49a8,26,53),(0x50b86e0a6546db4e0074c,27,35),(0x34a4b7b45b46bf152a86c,27,49),(0x26e91e558935fddde31e8,27,53),(0x3dd1a0b22e5748111264c,29,31),(0x5a1adef959b0e80857f2,29,39),(0xed1ee2b94bd43913176a,29,40),(0x2df7add652c8d2a9591e,29,42),(0x545099ee457263330fa8e,29,51),(0x9a21aa8f86a7ae35d54a0,30,35),(0xcc86f8494545fceded7f0,31,35),(0x1a2ecf7e9e1ba78ae93b8,31,47),(0x2f6f20c38c72a8deec262,31,53),(0x1a2ecf7e9e1ba78ae93b8,31,55),(0x8d85c9b1193a89c3b83c4,32,36),(0x339b8dba198e243ad436,32,39),(0x1b1f3521438699c38e36,32,40),(0x36895ebda226d16518eda,32,44),(0x8c8cd0cb3ffdb1c12cf4,32,54),(0x5fceeca4eec29f0e531e6,33,53),(0x287001934956fe0dcebb6,34,38),(0x44dc613ea041282b58ac,35,39),(0x2104e383b7a0354bdad80,35,41),(0x2524dbb3387ae0c2fb12e,36,38),(0xe5e16c3bf43da5c2ac76,38,44),(0x196d79a6722f9041245f8,38,54),(0x2776b432b3db223238ece,39,45),(0x159e2e7637ab6d60dc68c,39,55),(0x162d6c74883e0838a6f6,40,45),(0xa83dacdf90adfdb74888,40,47),(0x2177d343b0259b7160be8,40,53),(0x20f59c4a7bcce1f516a9,40,56),(0x169b941003f8021f96bef,41,53),(0x10043eba242d75ffd2d7e,41,54),(0x2b91b67026f59200d909d,41,56),(0x4d5f3f80e57a0d2da60c,42,43),(0x224d5cebf43f2c5e2722e,42,53),(0xb2f638fdf3134fd212df,42,55),(0x288ad0cc58384692ac8a82,48,48)]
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
theorem conclusion : AffineWireTree.Solves t3978 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3978

namespace W113Vega13.C00.N3979
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3979
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3979.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xb6088bafeae89daba16,0x200100111100,[.raw 2 0x3fdf55f 22 0x12b02323519334b304b2c012a022802270a0d019611]⟩,⟨2,0x9b879c30936697cabc6,0x110201010001,[.raw 2 0x35fddfd 8 0x12f020136020104]⟩,⟨2,0x1f92ef5e65612426cd8,0x210101001110,[.raw 2 0x3dddf57 14 0x12d02013701330130012c012b0a]⟩,⟨2,0x18c02827d3ff04de2ba,0x110101000112,[.raw 2 0x35ddfd7 10 0x1320131012d06013702]⟩,⟨2,0x9cf8d2b01b4354a3db0,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013702]⟩,⟨2,0x18ac259fb3df85ad88e,0x110201001110,[.raw 2 0x35fdf57 27 0x12d020a370f360533053105300a2f0a240a22041d041902181417]⟩,⟨2,0x324f25ee0eb3318f1c8,0x1001210101110,[.raw 2 0x1f77757 8 0x136020104012f02]⟩,⟨2,0x2229321c6ff121b8af8,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x33098c272c7bd298a70,0x1001010111002,[.raw 2 0x1f7757f 10 0x1370201320131012d06]⟩,⟨2,0x4acec07e0c44e144266,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020133020304]⟩,⟨2,0x36f24ffe36a62154a90,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x130020133012c012b020308]⟩,⟨2,0xfabae78561ada603d8,0x111011000012,[.raw 2 0x3575ff7 10 0x12c0201350132012b06]⟩,⟨2,0x3bc8feb0e20cd9a47a,0x1000100111102,[.raw 2 0x1fdf55f 10 0x1350132012b06012c02]⟩,⟨2,0x65432a21487e40c9a68,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020132020304]⟩,⟨2,0x1972c08ed36b2538dee,0x1010010001112,[.raw 2 0x1df7f57 10 0x135020132012c012b06]⟩,⟨2,0x8aa943e93cd77ff812,0x101101110002,[.raw 2 0x375d5ff 10 0x132012c012b06013502]⟩,⟨2,0x1337d69b82fd8f9b7e,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020304013102]⟩,⟨2,0x27c31566ebd6f65a71a,0x210110101100,[.raw 2 0x3dd775f 12 0x133012c012b020308013002]⟩,⟨2,0x1ff81f010f1de5e0f3e,0x2010110101100,[.raw 2 0x3dd775f 8 0x133020304013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3979.length) := [(0x2c472048269ed64da5a4,2,16),(0x525f73e467cda1d83c,2,39),(0x1f1740d9fd57e8d45d8,3,38),(0x19aad1a91dc9bfe76d74,6,29),(0x1caf0bde7a272516bc6,9,39),(0x16ba01242076d3c77e9a,13,45),(0x236d47221fb4ae4b880,13,53),(0x1f9fbd5ffefeb5504bf2,13,54),(0xbf3210906bb606f4eb0,14,29),(0x1380e7db549f8f14d22,14,43),(0x65c1d38f0bca782c884,14,49),(0x148087c06d3eb49102ac,14,53),(0x1ae786af04d352e1fc0,16,35),(0x9eb094b12a4f018b082,16,48),(0xaacdfa8e2fb5a89b6d8,16,53),(0xa1da4ab26a3bc20a348,17,34),(0x7605822bf80f96214b8,17,43),(0x597f8f35b7dabbc0f80,18,24),(0x69613f56576936df154,18,32),(0x6ec552764e3042bdb24,18,43),(0x1819aa99c1d1eeb2bb58,18,47),(0x3401e109377b93bf318,18,48),(0x4b7b42da41f5bd4323c,18,53),(0xbcd57e5a4abf74dc9f8,20,54),(0x55e0ec510a69e10c8f4,21,29),(0x251943005117b019574,22,24),(0x116104cb2b1217e12b52,22,43),(0x7530e3691f43f0b255c,23,29),(0xbbe0f8e9f6ed06c46c,24,25),(0x183c2d8014cf058a97fc,24,34),(0x4a359baf8a8326b8f8,24,39),(0x7c912d271e18358e1fc,24,44),(0x8b1ef4cb7f42519c7de,24,54),(0x68d63dd030749e1e10,25,38),(0x1703c929328b60c9e68,25,39),(0x891c17f0d69854f0908,25,44),(0x1ad25cee67604ceec464,26,35),(0x6275dd94b9e1d8e720,26,39),(0x1135625d19d6eb0f9ec,26,48),(0x2eb16f175a239481e52,26,49),(0x9d4593717ac17f7924,26,53),(0x4b938d8033c84f978a,26,55),(0x5d3360e678de8f8ed8c,27,49),(0x3ada034b9b27c576c3c,28,47),(0x7b9abf6b585ee45e30,29,39),(0xd4ab490897073cf32,29,40),(0x138789e596b6e2c6df9c,29,47),(0x16c2df3f5504cab42b4,30,35),(0x123bbe7353e33e737ea0,31,35),(0x8b071572f5f34ed5b4a,31,47),(0x2812dfd0c2df9de1f890,32,34),(0x4ad53095568d11e646ac,32,36),(0x907c19d1c73673a14a0,32,43),(0x13a4eb0dfc05745c7318,32,44),(0xb49b65abcc7a7d6c874,33,49),(0x2f1f2c5b0fb6118da0c,33,53),(0x16c33bbf67ec2098a78,35,41),(0x10daa77bcb3b9bd803a,38,44),(0x9a4114a143801de19c,38,45),(0x4222aedaa014e17795,38,54),(0x41e12a7b0fb9fc79c0,39,43),(0x68213890309a2d93063,39,45),(0x16277261ad9c4686f2d,39,50),(0x82a28bb286041df883,40,50),(0x279526e1ad19c8521c1,40,53),(0x3b27dd032e05e40cf6b,40,55),(0xa796544787dad63cb5,42,49),(0x54718a379dc9fb0311b,46,53),(0x4dfd940fc6d80754e44f,48,48),(0x2397d7aa31b4072097f,50,51),(0x267164ecf72989cebf42,51,54),(0x10cb9c96c0e37c8ccab4,52,53)]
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
theorem conclusion : AffineWireTree.Solves t3979 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3979

namespace W113Vega13.C00.N3984
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3984
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3984.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x355003444c4d79a9206,0x2010110101100,[.raw 2 0x3dd775f 8 0x133020304013002]⟩,⟨2,0xae6e738447ca73f2306,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x15fd76ce70cbc518be56,0x110101000210,[.raw 2 0x35ddff7 21 0x136020539053405310530052e1423061804170f11]⟩,⟨2,0x2b1b1e2f77a7fdb2d4e,0x210110100100,[.raw 2 0x3dd77df 12 0x133012c012b060130020304]⟩,⟨2,0x1c6312ad05022e9670c,0x210110101100,[.raw 2 0x3dd775f 12 0x133012c012b020308013002]⟩,⟨2,0xeb5ea95b99ebf8e5eca,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020133020304]⟩,⟨2,0xec73b05681e7cb8362,0x2101001011011,[.raw 2 0x377dd75 8 0x130020304013302]⟩,⟨2,0x1879ab14013c810d65a,0x1001010111201,[.raw 2 0x1f7757d 21 0x539053405310530052e1423061804170f11013602]⟩,⟨2,0x22f071c48f5131b8fe6,0x210010001111,[.raw 2 0x3df7f55 10 0x1310203040135020c04]⟩,⟨2,0x40d575c579df036907a,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020132020304]⟩,⟨2,0x2d5a73e4c8d5c871542,0x110010001112,[.raw 2 0x35f7f57 8 0x131020304013202]⟩,⟨2,0x4df253a82b65826a14,0x1010010201111,[.raw 2 0x1df7f55 10 0x1340224022306013502]⟩,⟨2,0x1151db2ffef8ce710b4,0x1012010001111,[.raw 2 0x1df7f55 6 0x13402013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3984.length) := [(0x2410193941987cc643a,1,40),(0x2d41d0c2c044e5d71ad0,3,13),(0x7545f88dc8185c8cbf8,3,33),(0x2acc887a7d759c12690,3,38),(0xc5906aa08aa2ce02e24,3,39),(0x1208b313ff0d000e04,3,41),(0x5045a2dca08c5b0a2c4,4,40),(0x231af82e1fce24f37a2,13,49),(0x3c4c3aca3f9f1c86578,13,52),(0x2a2e0ba3ab8f274f308,16,24),(0x7db1ab85ef987c451ea,16,43),(0x3b7582994c8678dfde6,16,46),(0x1e359dfa03a06937be2,16,47),(0x1da30060b05e7cd5fcda,16,57),(0x18c4b7598178e467c772,18,43),(0x4370f070f0f81f0f438,18,48),(0x40f779d5be085a65510,19,57),(0x20c8444e57414661f58,20,22),(0xbb4f5bb45e1f3352b18,20,24),(0xbfc670aea8b61420ca6,20,51),(0x8da97ff487df0875308,22,24),(0x94c38616e5ce8d2c8bc,22,29),(0x2eb3da2a85734f8dafe8,22,34),(0x2048973f259a214793c8,22,36),(0x568d2f0ec0aa1430462,22,43),(0x1349edd6c82711dd5a28,23,29),(0x1b73f478794fff8da5bc,23,34),(0x4c52bcd496002ede4be,23,54),(0xf2503625ee8c72d818,23,55),(0x9edbf3da94e2a33250,24,29),(0x3154c18fc3084f493404,24,34),(0x19e54894ebd7f0eee84,24,40),(0x135de2b4f305efd2e2b8,24,51),(0xe1b5f60dff0ac989cb4,25,35),(0x1d39c56e88aa5b71a2,25,38),(0x230014a40298eec91ee,25,39),(0x7e39370318a95aad936,25,43),(0x1103a5a4734467894d24,25,44),(0xa45feca9a8fef1d370,25,56),(0x120a783b6fe53547f36a,26,43),(0x230276c0e9bfcf042812,26,49),(0x36e42d11104b7392acc,29,32),(0x1a58e5e1a58ea2a805a,29,38),(0xd9e38790fb0ffed528,29,40),(0x2f8f50175895bed7136,29,51),(0x267e8848614b54f09bde,29,57),(0x6b16b999778f5c984e4,30,35),(0x1dcf848c335d5656a24,30,57),(0xd0431760b984444a700,32,34),(0x6aa8c2591661415fa68,32,55),(0x137cff8fdc3856cc2768,33,35),(0x778f4f4d45ec72fbd0e,33,57),(0x35c5fd0d4f01b000ab2,34,50),(0x39abd9b79db4b74fd64,34,51),(0x56d78bb6f76d27c9ca,35,41),(0x19951e017d65e879ba64,35,43),(0x8a7460baaaf68cd3af2,36,40),(0x6afa328048fbb100bf,38,47),(0x9baf1cf418508734f7,38,48),(0x2e3b02e7729ff024be8,38,55),(0xfcaceec51a4f07b47c,39,45),(0x996e26f826d5e06c6c,39,47),(0x38cc4fd5ef470659800,39,57),(0x6e2f9952fa0c1f6d4c,40,46),(0x6d7f0981fc67ec3c0a,40,48),(0x20ba403b05e04331586,40,52),(0x2df61bb2581a476aeef,41,57),(0xaa1750bf23a93ef76c,42,47),(0x6bc490c525da0b64ae1,43,43),(0x74519623ebf382ce5ea,44,54),(0x166b725da9086b373d5e,46,49),(0x3b6ebfc8e2f58c2cbd6,47,49),(0x489cc97c2bb59c976294,48,48),(0x76e6483a5d765d19b07,51,51),(0x41ee515f36ee869d3500,52,52),(0x37254cffd8cedc2b2ec9,54,56),(0x3fafd390a3246d86065e,55,57)]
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
theorem conclusion : AffineWireTree.Solves t3984 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3984

namespace W113Vega13.C00.N3985
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3985
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3985.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x5a0c18657cefdb0dfc10,0x120101010001,[.raw 2 0x37dddfd 12 0x12f02013901360134022308]⟩,⟨2,0x26775723a9b1bda61d9c,0x110201011001,[.raw 2 0x35fdd7d 31 0x12f0203041e39373823330a310a301e241422061a0a190816041402104619]⟩,⟨2,0x46bb6951b36ac7054b58,0x120101000110,[.raw 2 0x37ddfd7 12 0x1360201390134012f022308]⟩,⟨2,0x2a20cf63b0ab13ba9a90,0x110201000110,[.raw 2 0x35fdfd7 8 0x136020139020004]⟩,⟨2,0x98d4c7e165d7b942cf8,0x110201001110,[.raw 2 0x35fdf57 10 0x12d0201390132013106]⟩,⟨2,0x76e3f6cc631a6352f964,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x327f7bf0b4421d6e1bd0,0x1001210100110,[.raw 2 0x1f777d7 31 0x1e39373823330a310a301e241422061a0a190816041402104619012f020304]⟩,⟨2,0x177c4fa964e5c15e694,0x1001210110001,[.raw 2 0x1f775fd 10 0x1390132013106012d02]⟩,⟨2,0x1f16a448732b81d185c0,0x1001210111001,[.raw 2 0x1f7757d 8 0x139020004013602]⟩,⟨2,0x234f147ee048e50da250,0x210010000111,[.raw 2 0x3df7fd5 10 0x131020135020c020306]⟩,⟨2,0x14038de3176ef854f93c,0x210010001111,[.raw 2 0x3df7f55 10 0x1310203040135020c04]⟩,⟨2,0x2a787ba52591a97c71e8,0x110020000111,[.raw 2 0x35fffd5 8 0x131020139020604]⟩,⟨2,0x95f714bb209ae1ecd70,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020133020304]⟩,⟨2,0xdcdf934a9fcf16f6cb4,0x102101110000,[.raw 2 0x37dd5ff 6 0x13502013402]⟩,⟨2,0x15bf3d7cf2f81cab8bc8,0x210110101100,[.raw 2 0x3dd775f 12 0x133012c012b020308013002]⟩,⟨2,0x22c16ae25030f625b0a4,0x2010110101100,[.raw 2 0x3dd775f 8 0x133020304013002]⟩,⟨2,0xa1869d066c630cd1838,0x101001210011,[.raw 2 0x377ddf5 23 0x5380531052b1423041d041902120a030f110133020304]⟩,⟨2,0xb74ba0372725daa18cc,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020132020304]⟩,⟨2,0x153184d8b72afe130cc,0x110210001110,[.raw 2 0x35f7f57 6 0x13702013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3985.length) := [(0x1a3ec5cbe92ffc7c2a2c,3,38),(0x223e8cf6bce4b06a8868,6,29),(0x25c7a55c5c214dffbd88,13,23),(0x4f78705d7d01a4ea7078,13,31),(0x3b73ecfd6399d06b713e,13,48),(0x3d9b87b2a55b02f26154,13,56),(0x143fe0c866df0bd0dd6c,14,48),(0x7e3c359c1618c04d175c,14,52),(0x16a0f62f490a57806d4e,15,48),(0x6c8bc7fbdebbd5452f28,15,49),(0x1af6b4406b6bcf8bbef4,15,56),(0x12eb2473a7b105fa4b98,16,24),(0x16e112bc67a6592d4500,16,26),(0xef8b3d66970dd8bcb0,16,33),(0x3b6ca5c84e2952c5814c,16,43),(0x15ccb7f6eb69f6f5bedc,16,45),(0x21ed718b21db1176aaa6,16,48),(0x71f16c3c4beb198e1884,16,52),(0x175e618f007268687ce58,17,34),(0x297aff923eeec15432ea,17,48),(0x862d5bd3c2f8cff71174,17,57),(0x62ad33ceaa1916179cd8,18,32),(0x481754add811b25c3138,18,35),(0x190fdb607bfe32d8ad04,18,48),(0x103eabe010ef4d9e9d64,20,56),(0x8cc58313005e9caa238,21,51),(0xef20b73d500f5256a41c,21,57),(0x13089c1c0daedc6254a0,22,24),(0x5ef376ba2a967a87730,22,25),(0x97bf4f54e0d06027be8,22,51),(0x5b190496e65d1a2075c,22,52),(0xf4ea17f5c9fcdb558e00,23,57),(0xc2172c6bd9df1c796610,24,34),(0xf21880ea0ee6c376f28,24,39),(0x5298cbb07363074eca8,24,40),(0x2c8e4e7ebb06008eb64,24,41),(0xa81804c6914d0b02920,25,25),(0x15fd12a051c5708713c,25,38),(0x35c4f2d4941986eb1bc,25,39),(0xd2f94a8d75fb35d1aad8,26,35),(0x803e9aa5b9a12e82138c,26,49),(0x2e6f542a995bc2f6f5bc,27,49),(0x4e4e1c2d80bb04b67300,28,35),(0x31d74422da76d2d09f38,29,32),(0x1af6b4406b6bcf8bbef4,29,56),(0x9aa2558c07812fa5e9a8,30,35),(0x7b9e81f130dd96c1598,30,45),(0x13cb3318b853b35373bf8,31,35),(0x1f3eb5faba253fac5e40,31,55),(0x62d2eec3878cd12e60a8,32,34),(0x23e49cb124c0ff8dc1f48,32,36),(0x86be44e02cd5619cc0c,32,44),(0x137d76f6c1d1f49425d8,32,45),(0x418022517d67e8222e34,32,53),(0x66ab176cc53634fe324,33,55),(0x109a397bc99129d46b54,34,38),(0x19d85565713891bde5c4,35,39),(0xd6caea137978ea0c900,35,40),(0xe86b7ebff6c73805530,35,42),(0x1483d4a9de5478dc3108,36,38),(0x1af9bb0c54922c4a7d3,39,48),(0x1c77b11f367300a44ed6,39,52),(0x36047e7227acd044495c,39,54),(0x1c1494e606f60b4f7fa,40,46),(0x1ae9b5b706812e82e8b8,40,47),(0x1eca990d174e175b3306,40,52),(0x667638cf2a682c5b7fe,41,49),(0xc08230248859001940,42,49),(0xbe7211b7c835b9f404,42,51),(0x2d4b9548549dca2bd5aa,43,43),(0x26b5fe16fa09e63274bc7,48,48),(0xde31e392232a759d3ac,50,51),(0x2ebf65f6158e63be5a4a,56,57)]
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
theorem conclusion : AffineWireTree.Solves t3985 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3985

namespace W113Vega13.C00.N3987
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3987
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3987.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x87fc4690785918b348,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020132020304]⟩,⟨2,0x89f5f3194b65886a02,0x210010000111,[.raw 2 0x3df7fd5 10 0x131020135020c020306]⟩,⟨2,0x4251839af069e66c00,0x210010001111,[.raw 2 0x3df7f55 10 0x1310203040135020c04]⟩,⟨2,0x17862d7b1b5b6b41a0,0x110210001110,[.raw 2 0x35f7f57 6 0x13702013202]⟩,⟨2,0xb11d67f5b70aa7f20e,0x120101000110,[.raw 2 0x37ddfd7 8 0x136020138020904]⟩,⟨2,0x30108b29dd3b5a2522,0x102101110000,[.raw 2 0x37dd5ff 6 0x13502013402]⟩,⟨2,0xd95ccbca72ad8f52b8,0x110101020001,[.raw 2 0x35ddffd 25 0x12f020a390a3705340a300a2d1e23021a04190c1802141915]⟩,⟨2,0x4d1d0f389a470254ac,0x1012010001111,[.raw 2 0x1df7f55 6 0x13402013502]⟩,⟨2,0x42b576ca08ac43ca86,0x110010201110,[.raw 2 0x35f7f57 8 0x137022304013202]⟩,⟨2,0x151415e3fd026ce798,0x1001101210001,[.raw 2 0x1f5ddfd 8 0x132020137022304]⟩,⟨2,0xbc54caa7dfb8fb5b8c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xef9ba73278bebc54c,0x1021010111001,[.raw 2 0x1f7757d 8 0x138020904013602]⟩,⟨2,0x19bd4b90d60812d108,0x110001020011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x214f3b630273cb45c4,0x110001021011,[.raw 2 0x35fdf75 31 0x139020304503905360a350f3305320f310a30032a021d0219501802157319]⟩,⟨2,0x7258be0fb969a4586,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x130020133012c012b020308]⟩,⟨2,0x4a285e1d4c4b6b8192,0x120001010011,[.raw 2 0x37fddf5 10 0x1390201330209020306]⟩,⟨2,0xb86015eca9ad05880,0x121001010011,[.raw 2 0x377ddf5 10 0x1390209040133020304]⟩,⟨2,0x528027a526f667f356,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3987.length) := [(0x78f4371f094dffc1ec,3,38),(0x105908201725deedec,3,39),(0x3c1ef3b6549061e2cc,3,40),(0x44b4cbe1b557bceba8,13,49),(0x13759c629ba87bc53b8,14,52),(0x23e3b537a998f2ad0ba,14,55),(0x3fd9839dd4c4d87308,14,57),(0x2f78a9b70615dbdf98,16,26),(0x12c10d37fb64e8a0d8c,16,43),(0x1ec9677ea49bd4c46c,16,57),(0xa1b96d78377e261370,17,34),(0x373d6f5fe2a599e898,17,43),(0x11dc0d092daf8fac470,17,48),(0x45d3d3b9d0760f5210,18,20),(0x7c582a94412f278a18,18,43),(0xb08773d3c6a01f2976,18,57),(0x1e90a916475e54b8020,19,35),(0x927355b7aa764509a,19,43),(0x3126f483a4b63a1350,20,23),(0x4eb7defb79f5623a54,20,31),(0x2120c10f1fc9c07c7c,20,35),(0x1cdb4c9c77d87ccd00c,20,49),(0x4ae0a43fc5bb9ada7c,21,44),(0x5da9b14194fbc3398c,21,55),(0x103b56a0b91fe017308,22,56),(0xf0ade9af4c265c7664,23,24),(0x7b018d891dfc59736,23,39),(0x263c82f9d864f50c0,23,44),(0x231a3534f4a002f260,24,30),(0xbd5a89ac81e62bc1fc,24,31),(0x751d6e6bf10d709bc,24,42),(0x48625a75392a121dc0,25,25),(0x2936510c7c487b9964,25,26),(0x3ad3514754dd3a4890,25,27),(0x5aaab7487c114c402c,25,31),(0x56d96acb2519b76e94,25,44),(0x13cb3c3a40052e0b0b8,26,35),(0x1de4ded6a1acf6ed92,26,43),(0x36701a51c1fe05bafe,26,48),(0xb5b55e2c02d3941bde,26,49),(0x3d9e25b87642a0bb40,29,32),(0x425a5f5c8444482a58,29,35),(0x12a3dccf605c88f3a28,31,44),(0x57f39b9c78676528b4,31,52),(0xdd2ec31d08297275cc,31,55),(0x12a3dccf605c88f3a28,31,56),(0x2fee97d2691e71f9430,31,57),(0x178f0fa238d72fa0bd0,32,34),(0x1239410964baca4aa2c,32,55),(0xaa47c982444b0e7374,33,35),(0x36fb8cf746579120,33,39),(0xaf6b40d53a7a78cd06,33,48),(0x63cf9dbc9a45e4f15c,33,49),(0x5a220eafb784a49f4,33,56),(0x15652ca6fcc2a47c9a0,33,57),(0x12ceb640b76ba35b60,36,38),(0x1bed94574d6a168e5e,38,49),(0x243a1f8b02aa65b197,39,43),(0x468ecc6cca1dd48e06,39,45),(0x5ff1cb82c3b9739d4,39,46),(0x41ca29040963da5156,39,50),(0x3b9a77b0e134dc4b9b,39,52),(0x20477520813c733d76,40,45),(0x25c2f99c4503fec1e6,40,47),(0x643f2b45d3f2e89b82,40,50),(0x3270ac765e81767a8c,40,52),(0x56a764d45a3d325cfc,40,57),(0x4fa718aa3edddd3d5,41,54),(0x25d0129de39da43dce,42,54),(0x1a1a7e9d97fb4757d2,42,57),(0x80eed3874e71be6687,43,43),(0x39bee672d4426b7697a,48,48),(0x8d0e56e55fa7492d50,53,53),(0x2fcba3b84e7e324f0,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3987 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3987

namespace W113Vega13.C00.N3988
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3988
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3988.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2844c6bbbea4d008d8ac4,0x210010000111,[.raw 2 0x3df7fd5 10 0x131020135020c020306]⟩,⟨2,0x1c5d726a9d5b50aabccf6,0x210101000110,[.raw 2 0x3dddfd7 14 0x13602013901380130012c012b0a]⟩,⟨2,0x2e1eec638d0e11609ce74,0x110201010001,[.raw 2 0x35fddfd 8 0x12f020139020104]⟩,⟨2,0x1ae4f6c42e8dcdc645dca,0x210101001110,[.raw 2 0x3dddf57 14 0x12d02013901380135013101300a]⟩,⟨2,0x255fca294854c9d52a486,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020132020304]⟩,⟨2,0x3ba2167a7a62f5c0ee3c,0x110210001110,[.raw 2 0x35f7f57 6 0x13702013202]⟩,⟨2,0xf9b5b34cd9d9471e5438,0x210101010001,[.raw 2 0x3ddddfd 12 0x12f02013901370130022308]⟩,⟨2,0x16ac07acbfa6dd410b1c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x40ebcfceabafa1e68844c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x17d56064da6f87ffc7d34,0x1201010111001,[.raw 2 0x1f7757d 14 0x13901380130012c012b0a013602]⟩,⟨2,0x185eda0ebd34a9420179c,0x2101001010011,[.raw 2 0x377ddf5 13 0x13002013901380133012d0209]⟩,⟨2,0x539b6b09ea3955d0de1e,0x1201001010011,[.raw 2 0x1f7ddf5 17 0x13002013901380133012d022c022b020d]⟩,⟨2,0x81e15870e3ba74ac3822,0x1012010001111,[.raw 2 0x1df7f55 6 0x13402013502]⟩,⟨2,0xea75eaaab3a2c2ef2c8e,0x1001210101110,[.raw 2 0x1f77757 8 0x139020104012f02]⟩,⟨2,0x6cf479bfc3efd0c209f6,0x1201010110001,[.raw 2 0x1f775fd 14 0x13901380135013101300a012d02]⟩,⟨2,0x14d5cbf170bac2c32bf62,0x2010110101100,[.raw 2 0x3dd775f 13 0x13901380133012d0209013002]⟩,⟨2,0x5609333e519e30dbeb6,0x1010010201111,[.raw 2 0x1df7f55 10 0x1340224022306013502]⟩,⟨2,0x94806e9c837afaba5da6,0x110010201110,[.raw 2 0x35f7f57 8 0x137022304013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3988.length) := [(0x3436a95b99195822e92ae,3,38),(0x14dd3288e31d9164b14ba,13,49),(0x27724063ff339fc25a186,13,52),(0x146148c718b24b8f968b8,14,29),(0x6f5609dcb73126360e1a,14,55),(0x8054db76acd721377c5c,16,24),(0x3b4d9357065da255cc276,16,48),(0x2ffe69e16a466e266a9d2,16,52),(0x3d5e5227e89b6bf0269bc,17,48),(0x15edce716ebd8c1a708a8,18,29),(0x14f052e6a68781e2af99e,18,47),(0x658cbaf9cf17763c6af0a,18,48),(0x457a31cc25284f9d19c74,18,56),(0xbb36940f3856c85d75a04,19,35),(0x24526699a33d978c27d0,19,48),(0x21f5de7fdec340f423f80,20,35),(0x50102d33455af67ac8e84,20,57),(0x4348742481b5fc32b6d8e,21,44),(0x336a90df0700092fefea,21,49),(0x4f489af9dacf186f40a2a,21,55),(0x2a60be3e2a4df49aa39ec,22,24),(0x4a3fe7a580f6900c04670,22,56),(0x10ebffa979a6e989636a8,23,29),(0x6866122689690e7cb1d8,23,35),(0x496356ab6f11c67acd864,23,53),(0x6befd441f63f8327399e8,23,56),(0x57ce678e68db68e2d022c,24,25),(0xb50009617a131d077cda4,24,34),(0x43a1bd4a0ece2891df30,24,42),(0x64c1dbd5310c92f813c72,24,57),(0xb40fdbe49bd323920a38,25,25),(0x6775506bc8288a26ac334,25,35),(0xb01079893967384f91a,25,38),(0x5738b1ec4b62aaf6d97ce,25,44),(0x37cec0f9d686a5da17978,26,35),(0x75a9ff3e31c5f9b5a31a,26,39),(0x90a7be5fe3e188b61ae5e,26,48),(0x2c92add10d27659957758,26,49),(0x5015030c2ee827b8ebd14,26,55),(0x53c3777cca7aa57267c6a,26,56),(0x3d14027495cc73a11f6,29,40),(0x715c265fbe425245378c,29,44),(0x821496133a8c2fa346f8,29,47),(0x57bf81f4e9861bba61728,29,57),(0x27a68b1e21695885a55c,30,35),(0x4a119020c9b6c2a175a08,31,56),(0x1c43fe5cde767d5327da18,32,34),(0x96b055d7c016ca8ca5a1c,32,36),(0x495ae3e0617d5737b6c8,32,43),(0x358933033cef42822694,32,55),(0x37584b481bd14c2e11e06,33,44),(0x45cbb9d980e797e4b728,33,48),(0xe3fc1199ceb2335f51e6,33,49),(0x211b41e62eb475fcf650e,33,55),(0x46804d7e4b09629fa7d3,38,45),(0x2856c110a295b3c9d290,38,49),(0x7582aed8167dcfb75ad3,38,57),(0x5c56fd8bb68ff5c4ad65,39,43),(0x61632a919ecad99f3cd3,39,52),(0xd5ee497dbcd9e7358f54,39,54),(0xfb263d2f92047c486a6,40,45),(0x701708ed63b3e083824d,40,47),(0x1c9ed175931db4f49e91,40,50),(0x7c32a1484a40dcc3706c,40,52),(0x4d8ecf6394575e289eee,40,54),(0x35dafd1b77ec6191b1cd,41,52),(0x7321814ef3a68ad4715d5,43,43),(0x5336d933644efd883fc44,48,48),(0x88cacd498250cdadbae1a,49,49),(0x9ca725e6b8b0c37d3d09f,49,52),(0x11fd2bbdf5551234774c3,50,56),(0x2f7e791cf0dcac3ab306d,51,52),(0x77a058f17ac92245e61a,51,57),(0xa655b546057fd4a551463,56,57)]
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
theorem conclusion : AffineWireTree.Solves t3988 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3988

namespace W113Vega13.C00.N3989
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3989
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3989.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xa38ee9f91eacb012ac,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020133020304]⟩,⟨2,0x12cc6e2dee9f9017e,0x2101001011011,[.raw 2 0x377dd75 8 0x130020304013302]⟩,⟨2,0x372547506fbf68d6e8,0x2010110101100,[.raw 2 0x3dd775f 8 0x133020304013002]⟩,⟨2,0x4a5b35c2cc76e07b90,0x110102000110,[.raw 2 0x35dffd7 10 0x1360201370207020306]⟩,⟨2,0x2beb921a58955b9292,0x110102001110,[.raw 2 0x35dff57 8 0x12d020137020704]⟩,⟨2,0x69f9821856f473f368,0x110101001210,[.raw 2 0x35ddf77 19 0x12d023c373c31192f012a0126141a1818550f]⟩,⟨2,0x28aff941d3a46d7140,0x1001010110201,[.raw 2 0x1f775fd 19 0x3c373c31192f012a0126141a1818550f012d02]⟩,⟨2,0x61e107b0564e118ec,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1330130012b06012c020304]⟩,⟨2,0x4851b1c1b177afbbc2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x12aa6ac2f4c16c0994,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020a370533052f052d0a2c04190216021402100a030f15]⟩,⟨2,0x1aa1146ccb146e8f4,0x100100111200,[.raw 2 0x37df57f 27 0x12b020a370f36193405330531052f052c04190418020e1e061e17]⟩,⟨2,0x22bc30dab7c0dd1d7a,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x130020133012c012b020308]⟩,⟨2,0x75e4f3e4e2f5a9068,0x210110100100,[.raw 2 0x3dd77df 12 0x133012c012b060130020304]⟩,⟨2,0x387f81d20ba58a0400,0x110010000211,[.raw 2 0x35f7ff5 15 0x131021e37052d01270a210c181e0b]⟩,⟨2,0x15a2822ad9137622ca,0x110010001211,[.raw 2 0x35f7f75 25 0x1310203040f370f3605330221021d02190818021504111913]⟩,⟨2,0x90f1a1b93dd599908,0x1011011200011,[.raw 2 0x1d75ff5 25 0xa370533052f052d0a2c04190216021402100a030f15012b02]⟩,⟨2,0x15b54e4ae75aa9420a,0x210010001111,[.raw 2 0x3df7f55 10 0x1310203040135020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3989.length) := [(0x32d4872debf1686d9a,1,39),(0x3186f31e352db17034,3,38),(0x5d4182011c8e97abc2,3,40),(0x1ca421fadbcbfcb730,3,41),(0x151ebcd0ce8e72fa1a,3,42),(0xb5ed7c5afb198f022,4,39),(0x321cbe7835fff134c4,4,40),(0x130aa6d15c09909a48,14,45),(0x462e8cbfe6c5e9d2ee,14,48),(0xf5d318490548ca1fc,16,32),(0x255d306d645fd70850,16,43),(0xa860307099d43edda8,16,46),(0x1445ba28519aa085d5e,16,49),(0x2a4bd7920bdc98ed516,16,55),(0xb9030859106ad9acf4,17,43),(0x55cffaa034b38acaf2,17,48),(0x71bcc2c79bd568bf08,19,43),(0x831b0fb2690e25dbd6,19,49),(0x2602bde62cd68fcff8,20,22),(0x66c43e7025b51ef988,20,24),(0x7cb3b64da03df04c92,20,46),(0x1129deb53f85d5ea6aa,20,51),(0x42615e0174043ccb22,20,52),(0x67b431bb5f9038cfa4,21,29),(0x428b6d13256afe279c,22,24),(0x6e8bc10c741fad7e0,22,36),(0x43789a3e145b8f3514,23,29),(0x8e80c6f53b7ce2f698,23,34),(0x2c3f4039cb7bd0f080,23,49),(0x22aae751619a181c56,23,55),(0x15c48511ac6d4e96cc,24,34),(0xd2617cd43fa77521c,24,40),(0xd83573984d309c3726,24,51),(0xe5a0e95990aa23be14,24,55),(0xaf16f9d78683f1f92c,25,35),(0x1bfcdcf14fbabed9d6,25,39),(0x6aa42bd18353802c2,25,40),(0x707303b0d5ba84170a,25,44),(0x41452441833c96a978,25,53),(0x16e18ca7958a5770e42,25,55),(0x7cefa89ba514dc4a64,26,34),(0xd7dc4542b19f06e4be,26,49),(0x53851a315cbee6b74,27,29),(0x1c454813da1c70b8b4,28,29),(0x20af3c62e0922af120,28,36),(0x8a38094c65fcf150ac,29,31),(0x8936f49d815475008,29,32),(0x15333417a44065dd98,29,38),(0x422eda2d0a75aa1a02,29,46),(0x5c2582c71050eec740,29,51),(0x289ce152423a4ead4d0,29,55),(0x16eede6e56c24b22ae,30,43),(0x1f29d235deb66bc2,30,49),(0xd9000558efcb716c98,31,49),(0x5c8cddfb53a4bf207e,31,55),(0x74ea79cc8af26668e0,32,43),(0xa60dd03eaf2efd4da,32,45),(0x2ebb114c4f98f66934,33,34),(0xd102f3447c781d9592,33,49),(0x14c46558994d6da0f6,36,39),(0x35c7add3696869d570,36,40),(0x4210b2c2eb513fdd6,38,45),(0x2b39bbaadf3d8be6,38,48),(0x749813ac45a5a47c4,39,43),(0x4c9c68fd6d91078b01,39,45),(0x65f6192ded1071fde,39,49),(0xbd528e77bb571f3eb,40,47),(0x11d0bb7662283dc540,40,52),(0x216d81a82aa25d02ac,41,49),(0x6af84ddd8d621fc8d,41,55),(0x81ba79249350a4421,42,45),(0x2a3eb4b98cf69f74d20,48,48),(0x8a5f9fb7a981b5b514,51,51),(0xe54967222ff650ef2c,52,52)]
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
theorem conclusion : AffineWireTree.Solves t3989 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3989

namespace W113Vega13.C00.N3992
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3992
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3992.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x92e9a7c94993c4f249b6,0x110101000112,[.raw 2 0x35ddfd7 10 0x1320131012d06013602]⟩,⟨2,0x14cc1cffe459defbf47ca,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013602]⟩,⟨2,0xc55c9eb54724f6202352,0x210010000111,[.raw 2 0x3df7fd5 23 0x1310219380f36053001270a2304180813041206113213]⟩,⟨2,0x13e015fa2946f7a1f1010,0x110020000111,[.raw 2 0x35fffd5 25 0x1310201e13802290b2702261421141a5a195a186e1703f413]⟩,⟨2,0x4f1084713aa83855ee6e,0x210101001110,[.raw 2 0x3dddf57 31 0x12d0201fa367d35643301af3101af30322b012a0228012701260a1001fa17]⟩,⟨2,0x16a2789aadf68d17990e2,0x120010000111,[.raw 2 0x37f7fd5 21 0x1310214380a3205300a2302180216021504140f11]⟩,⟨2,0x16d1c81387557e62fe2e6,0x110101020001,[.raw 2 0x35ddffd 23 0x12f02053805310530052d0a23021a0219041802140a13]⟩,⟨2,0x1845745d6cea58637d478,0x102101110000,[.raw 2 0x37dd5ff 6 0x13502013402]⟩,⟨2,0x37e7bbc35a9d63071cb0,0x1001020111001,[.raw 2 0x1f7f57d 25 0x13602053805350a330a3105300f2d052c021f041904180f15]⟩,⟨2,0x21553c81ddfc08aad6daa,0x120101011000,[.raw 2 0x37ddd7f 28 0x138020a35463323312330012a01263222181d181a2a16181501be17]⟩,⟨2,0x1e6977e74d9c3be32522,0x1001010111002,[.raw 2 0x1f7757f 10 0x1360201320131012d06]⟩,⟨2,0x35ceaba7bfb4a0903cb2,0x1012010001111,[.raw 2 0x1df7f55 6 0x13402013502]⟩,⟨2,0xabbfbf37cfb21c361374,0x100100121100,[.raw 2 0x37df75f 19 0x12b02053805370a340533021d0619020d0f0f]⟩,⟨2,0x9c354a12dd21362d0538,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x603770bedae857f8e814,0x1001010121110,[.raw 2 0x1f77757 23 0x53805310530052d0a23021a0219041802140a13012f02]⟩,⟨2,0x14e571b5e45dcb4b7a8a8,0x1201010110001,[.raw 2 0x1f775fd 31 0x1fa367d35643301af3101af30322b012a0228012701260a1001fa17012d02]⟩,⟨2,0x787b5551d194c7152043,0x2101001010011,[.raw 2 0x377ddf5 10 0x1300201360133012d06]⟩,⟨2,0xd26d204775efbf1ac1e3,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x1300201360133012d012c012b0a]⟩,⟨2,0x2156b6bb4bfa39e15e88,0x1011011020011,[.raw 2 0x1d75ff5 19 0x53805370a340533021d0619020d0f0f012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3992.length) := [(0xac1cab6708cff71a5468,2,39),(0x35b15b1173e1e1b77318,13,18),(0x2cd4e059395ff6b4f8037,13,48),(0x16551dbce8ae58f91122c,14,20),(0x517d571157d9b52c2b1c,14,29),(0x3a257bea953937d6bb7cc,14,48),(0xab04cf5debe9699f7934,15,43),(0x41df9db0e73c48b4e764,16,22),(0xed083930440590e03a38,16,26),(0x724e0116810229662e64,16,33),(0x2e93f401492f487027338,16,43),(0xaa6ed27c3a9bf750ac2c,17,24),(0xe7f4b4402594e737e100,17,29),(0x4b913bfc6cec52e50974e,17,43),(0x113bf023bf042ed564ad2,17,48),(0x7931ea5a922853caef74,18,22),(0x7c5116401af26496abdc,18,26),(0x10cb97a033123b003a20c,18,29),(0x3308655ff3f8562bac03a,18,48),(0x2ada4bdf6d1c820e2c930,18,51),(0x1107ef0c5332f96de6eb9,19,48),(0x1e3a4748247b180de1468,20,21),(0x4b69f3e884c9cbb0e7c0,20,31),(0x1a7fe1b197c6cdf14010,21,24),(0x172fb71381293b070dc,21,39),(0x14dc1270c5037815219e,22,40),(0x3bb2da26c2142cfb97372,22,54),(0x121b8f37f94afdd89c068,23,24),(0x10d811f7dc2ec93fd5b28,23,25),(0x9e6d5c5125cae251ee38,23,29),(0x210a8e4c2ac83f7bfdb0c,23,51),(0x4a0c7504b968410b4464,24,24),(0x831e3785fdde40300748,24,32),(0x1ec3581f1c8bb732dc90,24,39),(0x96ca881c73e72535c7c2,24,53),(0x1963671e9b5e965b59e64,25,27),(0xa2004331432ed802496c,25,31),(0x3b96dc02c4b480510d4a,25,39),(0x61dc355037340d324a,25,40),(0x16072f63e9dd13615280,25,44),(0x5e3e81845a4bd6ae6892,26,43),(0x12362e6ff2fe86ec1b85,26,48),(0xb9864f86b5c1e1abab84,28,51),(0x14b04ed628b6fa58248bc,29,31),(0x243f08cbc60be65359c20,29,32),(0x1a0a2d6b6f7fdcdc7524,29,39),(0x11b6fdd95af2709ea8ee,29,40),(0x3455f71e056b0deba32,29,42),(0x2a22c71ef4e6fa3370044,31,49),(0x1057d9bc4d591c493b768,31,51),(0x20ef777c196d25f5ade08,31,56),(0x406c48c7f9a3f5242b344,32,36),(0x2a4df6607c885acb05489,33,48),(0xe55faf034dc8a85df5dc,33,49),(0x6852a8069ab4fd93331b8,33,56),(0x11d34829451d17c5e03e,35,41),(0x8164947299fb310ad97c,36,38),(0x192022eae9ae8de19f8,38,45),(0xe533cd74ef12055af4a3,39,45),(0xb276e63cc391a1b05435,39,49),(0xc0d60434922927113066,39,50),(0x528be001c90b955258cb,39,51),(0x1a647413765471ca2703,40,47),(0x2606af3c6b80e507fcee,40,49),(0x1c8a06700c9778abcff5,40,51),(0x32131c343a4d4a3c21fe,40,52),(0x97ba630abd05d3c82caf,40,54),(0x811099eaa48c9d339a11,40,56),(0xaf02b81c1168c4d5417e,41,50),(0xafc88d0ee4bdb2020c1a,42,49),(0x1564075b2a5e7558b3a6,42,51),(0xb6c1b3a10e30079693d1,42,56),(0x1cfcfc6d0c664b42d2cca,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t3992 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3992

namespace W113Vega13.C00.N3993
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3993
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3993.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,10936,0x110101000112,[.raw 2 0x35ddfd7 10 0x138012f012d06013602]⟩,⟨2,0x2f72e,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013602]⟩,⟨2,51501,0x210101001110,[.raw 2 0x3dddf57 31 0x12d0201fa367d35643301af3101af30322b012a0228012701260a1001fa17]⟩,⟨2,0x251bc,0x110101010002,[.raw 2 0x35dddff 10 0x12f0201380136012d06]⟩,⟨2,0x27e96,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,65743,0x1001010101112,[.raw 2 0x1f77757 10 0x1380136012d06012f02]⟩,⟨2,0x1a29e,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,53813,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x1300201360133012d012c012b0a]⟩,⟨2,42339,0x210010000111,[.raw 2 0x3df7fd5 12 0x1310201360135012d020c08]⟩,⟨2,61673,0x2010110101100,[.raw 2 0x3dd775f 10 0x1360133012d06013002]⟩,⟨2,17417,0x2101001010011,[.raw 2 0x377ddf5 10 0x1300201360133012d06]⟩,⟨2,79588,0x110010000112,[.raw 2 0x35f7fd7 10 0x1310201360132012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3993.length) := [(5977,0,0),(12476,0,1),(13470,0,2),(12869,0,3),(12412,0,4),(13094,0,5),(12074,0,6),(13066,0,7),(13217,0,8),(13210,0,9),(12883,0,10),(12380,0,11),(12550,0,12),(6762,1,1),(13156,1,2),(12783,1,3),(12662,1,4),(13527,1,5),(12897,1,6),(12366,1,7),(12097,1,8),(12224,1,9),(11995,1,10),(12946,1,11),(13064,1,12),(5924,2,2),(12694,2,3),(13070,2,4),(12502,2,5),(13761,2,6),(12616,2,7),(12163,2,8),(12434,2,9),(12619,2,10),(13197,2,11),(12590,2,12),(6357,3,3),(12851,3,4),(12707,3,5),(12819,3,6),(12736,3,7),(12728,3,8),(12747,3,9),(12776,3,10),(12780,3,11),(12744,3,12),(0x398a76,3,35),(6306,4,4),(12954,4,5),(12457,4,6),(12850,4,7),(12913,4,8),(12903,4,9),(12737,4,10),(12639,4,11),(12760,4,12),(6577,5,5),(13392,5,6),(12258,5,7),(11854,5,8),(12045,5,9),(12036,5,10),(13209,5,11),(13113,5,12),(6006,6,6),(12629,6,7),(12902,6,8),(12703,6,9),(12448,6,10),(12512,6,11),(13142,6,12),(0x6d5cc,6,20),(0xc2063,6,29),(0x5f79e8,6,34),(6392,7,7),(13121,7,8),(12836,7,9),(13191,7,10),(12765,7,11),(12986,7,12),(6700,8,8),(13241,8,9),(13612,8,10),(12684,8,11),(12361,8,12),(6454,9,9),(13351,9,10),(12777,9,11),(12914,9,12),(0x25c92,9,45),(0x6d14d,9,54),(6809,10,10),(12489,10,11),(12507,10,12),(0x1522af,10,54),(6308,11,11),(12741,11,12),(6055,12,12),(0x2c242,13,45),(0x59f47,13,56),(33335,14,29),(0xc2db5,14,45),(7638,16,50),(0x229aa,16,52),(23982,16,56),(0x5d306,17,34),(0x1986d,18,34),(47114,18,43),(40327,20,45),(95363,20,47),(18557,22,24),(13807,22,43),(0x3f97a,24,35),(6734,24,39),(0x7291a,24,44),(0x2c579,24,49),(25198,25,39),(0x55367,25,44),(0x30b86,25,49),(57698,29,45),(0x69194,29,47),(0x4675a,29,49),(0x262d2,29,51),(70838,30,45),(11156,32,39),(0x5258b,32,45),(0x1979b,32,49),(938,33,39),(0x2521f7,34,43),(0x1b1acb,34,45),(0xa6f7b,34,51),(0x12e5b2,34,56),(0x24c6d5,35,36),(0x2c620,35,43),(0x149580,35,49),(0x68c69,35,56),(0x23b850,36,47),(39474,36,48),(0x145519,36,51),(0xacb89,36,52),(0x408a53,36,55),(14265,38,54),(6183,39,45),(81260,39,47),(1160,39,50),(87229,39,52),(402,39,55),(0x4cf9a,43,51),(0x4659c,44,44),(0xdaade,44,47),(0x4ec37,44,55),(0x11e813,45,45),(0x75936,45,49),(0xcdbd0,45,53),(0x140b35,46,54),(0x18ea0,47,48),(0x149813,47,54),(0xc6abc,48,48),(0x292a1,48,54),(0xc7665,48,55),(0xb63cf,49,49),(0x1b642,49,51),(0x1366a1,49,52),(30899,49,55),(43974,51,56),(0xa1536,52,54),(41514,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(659,![15,-6,8,0,3,-12,-13,-19,8,-19,3,7,40]),(611,![9,-37,-11,0,1,-37,-12,18,38,26,40,-10,-10]),(526,![31,6,-40,-1,11,-20,37,-3,-15,-9,4,17,-3])]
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
theorem conclusion : AffineWireTree.Solves t3993 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3993

namespace W113Vega13.C00.N3994
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3994
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3994.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x8c3a9bfb9ec8f3abe,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x39ce743a24e1da1468,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2bb9bdf9441fc9cf2,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020137020a020606]⟩,⟨2,0x834bbbae9eab31f8c,0x110201000011,[.raw 2 0x35fdff5 26 0x137012f012d06012a01290128012701261421141a461801af11]⟩,⟨2,0x117e3235f595d9d82,0x1001210100110,[.raw 2 0x1f777d7 39 0x1fa3723357d335a315a3002b12d372b032a241d2c190190180e15081402c51b0136012f012d06]⟩,⟨2,0x908b8ba6b05320042,0x1001210101110,[.raw 2 0x1f77757 21 0x3737372d01270a1f0a1a20180a140a136911012f02]⟩,⟨2,0x2fe52b178e709729c,0x1001010100112,[.raw 2 0x1f777d7 12 0x1370202040136012f012d06]⟩,⟨2,0xc05d5d29ed10300fa,0x1001010101112,[.raw 2 0x1f77757 12 0x1370134012b020608012f02]⟩,⟨2,0x221b3a804c769d7d2,0x210101010001,[.raw 2 0x3ddddfd 25 0x12f020f372836283128301e2d192b03271e23041a0c184115]⟩,⟨2,0x226599753431753b12,0x110201010001,[.raw 2 0x35fddfd 21 0x12f023737372d01270a1f0a1a20180a140a136911]⟩,⟨2,0x1ef8f55b7e95fb29ea,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020137020404]⟩,⟨2,0x2c3b0a5b02a97a864,0x110201001110,[.raw 2 0x35fdf57 22 0x12d025a375a2f192e012a02290a1a2e180a17018c11]⟩,⟨2,0x3f18548f79a66f27e,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013602]⟩,⟨2,0xcd20bc3a08b8db88,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x5192ad2107436b1a0,0x1001010112001,[.raw 2 0x1f775fd 6 0x13602012d02]⟩,⟨2,0x1602f83b91f60b7dac,0x1001210110001,[.raw 2 0x1f775fd 22 0x5a375a2f192e012a02290a1a2e180a17018c11012d02]⟩,⟨2,0xae85c64185bd574c0,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040137020604]⟩,⟨2,0xa40e607b9ee1aa154,0x1011010200011,[.raw 2 0x1d77ff5 10 0x137020a04012b020604]⟩,⟨2,0x26c559a012e09dd5e,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩,⟨2,0xad1da58d5cedec3d6,0x210010000111,[.raw 2 0x3df7fd5 12 0x1310201360135012d020c08]⟩,⟨2,0xb64d9c2ab002fd48a,0x210010001111,[.raw 2 0x3df7f55 12 0x1360131012d060135020c04]⟩,⟨2,0x194403284e87aa3210,0x2101001010011,[.raw 2 0x377ddf5 10 0x1300201360133012d06]⟩,⟨2,0xa1b06f961dde573a6,0x110010000112,[.raw 2 0x35f7fd7 10 0x1310201360132012d06]⟩,⟨2,0x20662d15d0d762022,0x2010110101100,[.raw 2 0x3dd775f 10 0x1360133012d06013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3994.length) := [(0x11f08ddbd24c5ba57e,3,38),(0x2c85258846d0d98034,13,14),(0x47d101ba993bd1070,13,18),(0xc4157417ce8511990,13,23),(0xb32f02cc6655c6300,13,24),(0x15f7210f7ee0ed50c0,13,31),(0x46f857ca788f721014,13,48),(0x18167ffecb962b5ffc,13,52),(0x9bea2489d191fef50,14,24),(0x1015136ef6370ea7c,14,29),(0x4433d9525f151a587a,15,43),(0x4c689a0d1089551e0,16,26),(0x14c0a70f4a3aaa5126,16,48),(0x29577424ae4fd1a7ec,16,52),(0x46728b7c2c0f164e2c,17,43),(0xd7f4755608c3bf716,17,48),(0x18cb1b3fa29fb8d78,18,32),(0x24fac4ea53d12c99c8,18,48),(0x13eb689d42b99b0bee,19,48),(0x52bcab91aae69f578,20,21),(0x252e108a6151115814,20,51),(0x1446cbb3e26541b7d0,21,24),(0xa6efbb299aee1a9a0,21,51),(0x3a81013985bcbb8a36,21,55),(0xdba1da6be5477786c,22,24),(0x18a8ccc7e3b9cce758,22,49),(0x1e54604699dc2dc64,23,29),(0x36e5785d2a5e70962,24,38),(0x7e48495086da80864,24,39),(0x5a3f49dae509fe522,24,40),(0x20df4bc5c2ad8f2dc,25,39),(0x1c86e59e083cef482,25,40),(0x40918a3babf2bec68,25,51),(0x5d78435a8fe374c2c8,25,53),(0x8daab0af469f6838e,25,55),(0x1d5986a9f72ffa68f6,26,51),(0x2b3f9ba46fd15f9d8a,26,54),(0x671c2f99fbf7921f90,26,55),(0x401a3ad222b9c49a8,27,44),(0x103a1ddb09968248a2,27,47),(0x4776939cc9f11cf94,28,32),(0x222e322c6d6102526,29,39),(0x1235292687b03673d2,29,50),(0xa0693ec08f52800e4,30,35),(0x28b7de8c28a73dd54,30,51),(0x28ac0fac8cf4455d14,31,49),(0x1c5da47dc16805dcb2,31,52),(0x156ff4db5fe4cee020,32,32),(0x4b17add6cfc2ff838,32,39),(0x398f450a35b2d6d94,32,40),(0x38b92b1871140ba378,32,43),(0x235370782c79262ea,33,39),(0x7b7f7acc33907d38,33,40),(0xda46f26cbd302909,38,43),(0x61d88a6953d6ba85d,38,45),(0x1e9c90fee879501a2f,38,55),(0xf958efb73e009f613,39,45),(0x7dd8eddcff6f7577,39,47),(0x36ad43b3343b09c3c,39,52),(0xb2c81d43d17d1b8c,40,45),(0x167db282169ade8b6c,40,47),(0xe707d5b5cb5e0d099,40,52),(0x24926b53ab5a6e106,40,54),(0x3c99099557d0fc7cd,41,45),(0x14e009d579757ef50,41,55),(0x21424f2be5d16fb90,42,45),(0x20ad80b0816d518c2,42,49),(0x12d94e9b4d14b4ec9,42,51)]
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
theorem conclusion : AffineWireTree.Solves t3994 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3994

namespace W113Vega13.C00.N3996
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3996
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3996.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x15a8d56d65f18d685a7a,0x120101011000,[.raw 2 0x37ddd7f 28 0x135023c3323312330012a01264622181d141a041826161c1501be17]⟩,⟨2,0x1abe1b126849c7f24dae,0x110101020001,[.raw 2 0x35ddffd 23 0x12f02053505310530052d0a23021a0219041802140a13]⟩,⟨2,0x191a1f728fcebb069fe4,0x110101021000,[.raw 2 0x35ddf7f 27 0x135021e331e311e30052b012a0a200c1d221a0c190c1802155a17]⟩,⟨2,0x106f61763c7f56387c96,0x100101211000,[.raw 2 0x37ddd7f 30 0x1340203043c3323312330012a01264622181d141a041826161c1501be17]⟩,⟨2,0x14a5b272622f014d5dac,0x210010001111,[.raw 2 0x3df7f55 36 0x131020304323501c8347d334b32029330062704260196220a1d1e181e1201c80903a919]⟩,⟨2,0x3ec2823c820e1cbc69e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x8d2780bb725bea92f78,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x102843acbc82384e1cdc,0x120010000111,[.raw 2 0x37f7fd5 21 0x1310214350a3205300a2302180216021504140f11]⟩,⟨2,0xb68bd1bc6fde5d82736,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020132020304]⟩,⟨2,0x101481ef453a5b60eee0,0x210010000111,[.raw 2 0x3df7fd5 30 0x131020196351934019630642b0627042632232819141832146e1203a917]⟩,⟨2,0xfcc035ef932b68105ea,0x110020000111,[.raw 2 0x35fffd5 25 0x1310201e13502290b2702261421141a5a195a186e1703f413]⟩,⟨2,0xf5ed599ac142b7ae45a,0x1001010121110,[.raw 2 0x1f77757 23 0x53505310530052d0a23021a0219041802140a13012f02]⟩,⟨2,0x412890cb6e8288d464a,0x1101001020011,[.raw 2 0x177dff5 21 0x13002053505340531052f052d0219041804160511]⟩,⟨2,0x5c2a763875bb77e4b8c,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x130020133012c012b020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3996.length) := [(0x495f11302697a26e31c,13,48),(0x6dd7fd9578c7a219c4c,14,25),(0x7a8436a787051ee5240,15,36),(0x35753a2ec6bdfcf8ce26,15,45),(0x11ac3e9ccec0e58d776a,15,48),(0x3961298f4570137fbe0,16,22),(0x191c45da6c90d13e3e64,16,26),(0xc5d9c4c230aff49c54e,16,46),(0x350c885e3d15d8d1a26a,17,48),(0x1324ad458cb7b595de6c,17,52),(0x43d0fe56c180337b3ac,18,29),(0xc12b9d9ac2bfe5340b4c,18,34),(0x14214e51b1b631d9f1c,18,35),(0x3bf175047e6dd2d1e948,18,53),(0x3a55decca23518aaa05c,19,48),(0x901af5d52cb2c6b52a4,20,24),(0xc16fd940eea89d7fc8,20,29),(0x6ed4b34e1119013369c,20,31),(0xad94d1adccc4f639cc,21,39),(0x305a2d213d85f7f7b244,21,52),(0xd6e8616e026df221b0,22,23),(0xdfec86341c59da75c6,22,39),(0x6652c1c2efd54c97cb0,22,40),(0x13652bc61758a4c65a4,22,41),(0x298ea4ae17dd906fa90,22,42),(0x39808108836cba5c0d8,23,24),(0x85cbdbe64fa047d1f74,23,25),(0x1af5bd59c237f5b2900,23,29),(0x13f21a1cbb362083f43e,23,51),(0x133456a7daeb36291084,23,53),(0x92e4ad69856d0aca234,24,24),(0x2c94b1849673c52b85d8,24,25),(0x22d9a6cfbb9d01c1eae0,24,26),(0x1a26cc6a4fde7724ee84,24,30),(0x4830e9d248df4a6e6ac,24,33),(0x212ccc713543176ab54,24,38),(0x483bc3e62b09cf02f5a,24,39),(0x14c3fb6ab4c6558aa8d6,24,53),(0x12490a7ab29a359a9d74,25,25),(0x5a5945dc68bff8414dc,25,26),(0x137b29e29ec570d6c9cc,25,27),(0x28a702a1181c51ab35a8,25,31),(0x10d1253d102fe8c7f9e,25,42),(0x34ce19d1b2307a7ce7dc,26,31),(0x2e8c6e56beb590c0024,26,39),(0x1e9b02d23c8a60a1a3f0,26,43),(0x23a2b3996ca92f2b0356,26,48),(0x9c08f910341481fa73a,26,52),(0x160e4ef40664741ad416,27,53),(0x65042cbde91b334affc,29,29),(0x1d9c3fca89206c70a13c,29,31),(0x4b3fa8ac39901a8da4,29,39),(0x6c86b235f802e9c1eac,29,45),(0x30dcac1eb167ac3122f0,30,49),(0xc2f98cde943969f2120,31,34),(0x6127f4a7af943139b6c,31,35),(0x47ce004341cb302c73d8,31,49),(0x29e0a4f3c60d1aa60726,31,51),(0x3398795150367cf763f6,31,53),(0x23587d399d81cb1aeed4,32,36),(0x4453ac19361dd49e83f8,32,52),(0xd6edada7b1a28221214,33,36),(0x198981a060853aee01ee,33,48),(0xa25f3bb6a56d86e1356,33,52),(0x39b8871bd0839f3705ae,33,53),(0xc4f8d01c30837919618,38,45),(0x1c7d915317087fec64d7,39,45),(0x1a026337c6c242852514,39,49),(0x19d6da4505c8746ddd85,39,50),(0x645435ffb7e56f97e96,40,47),(0x123937c9065c1dd6346,40,49),(0x1fe557c9dc2f94940ea,40,51),(0xdc4506ed5fc9dbbb533,40,53),(0x6a9720e45e50e85ef3a,41,45),(0x553d3e10b0464b3836,41,48),(0x89e7a8ef5798270fb79,41,50),(0x4d354520fc437bd9c3,42,51),(0x8f22e6fa7b10b9475b7,42,53)]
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
theorem conclusion : AffineWireTree.Solves t3996 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N3996

namespace W113Vega13.C00.N4000
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4000.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x9122cc0d53a6df38,0x110101010002,[.raw 2 0x35dddff 8 0x12f020135020304]⟩,⟨2,0x503ef7dd75b1cf8a,0x110101011200,[.raw 2 0x35ddd7f 6 0x13602013502]⟩,⟨2,0x696d0a265b0e00a4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x130d636a11d7cfba,0x101201010011,[.raw 2 0x377ddf5 10 0x1380201040133020304]⟩,⟨2,0x148b43d51ef2c5f0,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020133020304]⟩,⟨2,0x81b808825f9936c,0x210010000111,[.raw 2 0x3df7fd5 12 0x131020134020c0209020308]⟩,⟨2,0x2f2b5950e2150266,0x210010001111,[.raw 2 0x3df7f55 12 0x1310203040134020c020906]⟩,⟨2,0x2139b2741f4e18a,0x2010110101100,[.raw 2 0x3dd775f 8 0x133020304013002]⟩,⟨2,0x81c4c4a3f54ae70,0x1010210101100,[.raw 2 0x1df775f 10 0x1330203040138020104]⟩,⟨2,0x93a54600a30dd6c,0x1001010101112,[.raw 2 0x1f77757 8 0x135020304012f02]⟩,⟨2,0x37b779f0283dd0f0,0x101201010001,[.raw 2 0x377ddfd 10 0x1380201330203020106]⟩,⟨2,0x3190e7d5c38a012,0x2010110100100,[.raw 2 0x3dd77df 8 0x133020130020304]⟩,⟨2,0xb804d73c02e3012,0x100101211000,[.raw 2 0x37ddd7f 30 0x1340203042d35323319311930012632221c1d0a1a26161c15080f01be17]⟩,⟨2,0x7bee875329120aa,0x1011010200111,[.raw 2 0x1d77fd5 30 0x2d35323319311930012632221c1d0a1a26161c15080f01be170134020304]⟩,⟨2,0x153515b0d2f9a412,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4000.length) := [(0x165e1e0b7eb08b69c,3,13),(0x76e2a18c5b97d8ac,3,15),(0x5050881294fb126bc,3,26),(0xfb2ab23d622f5260,3,32),(0x57f99515cc4e264,3,33),(0x347baa6879ec9424,3,38),(0x9d9aecf6130ebb70,4,23),(0x1826d3f07380bfde6,4,55),(0x24342fb28d1f639fc,10,56),(0x2dfe9ce0c7ba3b90,13,25),(0x31e3f33c0b2e6688,13,31),(0x1947fe53f38dd6be4,13,36),(0x4b7c0fcefdf31620,13,48),(0xae2e94141565c8a,13,49),(0x3a1b0c5c0a202c1e,13,56),(0xf68e4b181b61d8c,14,24),(0x37964e93a6cfa1f6,14,48),(0x5911a642ea569314,14,49),(0x19ae97775b859f634,15,36),(0xd1ca8d564212c8c,16,25),(0x5ad75a6feaa123a4,16,45),(0x222d38be390af62,16,52),(0x6a862008d7fab5c2,17,48),(0x88d9e0c699e41558,18,35),(0xf07f8adc7a4a54a,18,43),(0x20121c871a436738,19,48),(0xac61f307c951e50a,20,45),(0x166381447910cecc,20,48),(0x45678a178294fff4,20,51),(0x70d9b4daf6874152,20,52),(0x2d4c960a4e73ae16,20,53),(0x32573e2f2a3b9f54,21,45),(0x30ab51c3ce36f9ac,22,22),(0x42429fb7777cc3e,22,39),(0xf300a7f1fe933dc,22,53),(0x68456035d1af3a4c,22,56),(0x3449596c51c7c6e4,23,29),(0xbce07c3e619cd48e,23,47),(0x27e9a3388d18081c,24,24),(0x8fe3bd191d712728,24,25),(0x862e6d5a5c7aebd4,24,35),(0x91aa3595357c80,24,40),(0x1112b26dd10ec120,25,36),(0x5d1f8c4031d1bfa,25,39),(0xb5b589ef7763e49c,25,44),(0xa378a8fc9eacc0a0,25,45),(0x2f65f151847be268,26,48),(0xe5f6d81051f224fe,26,49),(0x17277279905d19844,26,52),(0x912df561968cee0,29,31),(0x4ec9c6d383bdf700,29,45),(0x373ab2d5e157e6c2,29,53),(0x16af2e573f860530,29,55),(0xd0f1147b82e69068,29,56),(0x38c489c6b7151300,31,49),(0xca93c46ec33c58d4,31,54),(0xa092669dd4adfae6,32,52),(0x113cbd9a191272b34,33,52),(0x330436943cfecc320,35,53),(0x189db02a1fcd2215a,36,52),(0xcbdb2a3b4729262,39,46),(0x49c57c3399681ac,39,47),(0xb5633879c34feff,39,51),(0x31031e398d5297ed,39,54),(0xee7541a81c833e6,41,45),(0x92b3aef6db60ff,41,52),(0x2787afbaae77433c,43,43),(0x661c4f36fe1fb600,43,52),(0x6829809a0b6440a3,48,48),(0x37f8c32b2eaa04fe,48,55),(0x2a6b6f7b0358132f,49,49),(0x7dfa57aa3386240c,49,54),(0xe016ad3c87139026,50,52),(0x11ef0cfa75bf009af,52,52),(0x95cef0418b407fff,54,55),(0xecc1bc116615c231,54,56)]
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
theorem conclusion : AffineWireTree.Solves t4000 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4000

namespace W113Vega13.C00.N4001
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4001.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x27a41eb3c1cd5b04574,0x110101020001,[.raw 2 0x35ddffd 23 0x12f02053805310530052d0a23021d021906180a030a13]⟩,⟨2,0x397d12a7c5056530c2c,0x110101010002,[.raw 2 0x35dddff 8 0x12f020135020304]⟩,⟨2,0x5ed68f6a2829a95644e,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013502]⟩,⟨2,0x1ad0ab50c1fd04b9ad66,0x120101010001,[.raw 2 0x37dddfd 8 0x12f020138020904]⟩,⟨2,0x5686d59792f432c05e4,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020132020304]⟩,⟨2,0x6b0c1df42f140e9ab6a,0x210010000111,[.raw 2 0x3df7fd5 12 0x13102013801370134020908]⟩,⟨2,0x8b0e99fcc9d01e4290e,0x210010001111,[.raw 2 0x3df7f55 19 0x131020304013801370234013301300409020d]⟩,⟨2,0xdb128750fa3c379b366,0x200100111100,[.raw 2 0x3fdf55f 15 0x12b020138013701330130022c020b]⟩,⟨2,0x486c3c66b6638add416,0x1210010001111,[.raw 2 0x1df7f55 12 0x13801370131060134020904]⟩,⟨2,0x27955a9909646c14ce2,0x1001010100112,[.raw 2 0x1f777d7 8 0x13502012f020304]⟩,⟨2,0x445e4b98dc71909566e,0x101101210001,[.raw 2 0x375ddfd 10 0x132012c012b06013802]⟩,⟨2,0x4544d0bedbf08b91666,0x1001010121110,[.raw 2 0x1f77757 23 0x53805310530052d0a23021d021906180a030a13012f02]⟩,⟨2,0xc796d10fa8c01a4adbe,0x110101011200,[.raw 2 0x35ddd7f 6 0x13602013502]⟩,⟨2,0x2be308e1de6aba6584a,0x110101211000,[.raw 2 0x35ddd7f 10 0x134020a020306013502]⟩,⟨2,0x3c3dac0691fed6f2f70,0x1011010200111,[.raw 2 0x1d77fd5 30 0x2d35323319311930012632221c1d0a1a26161c15080f01be170134020304]⟩,⟨2,0x170cfc06e12027e6c60,0x1211011000011,[.raw 2 0x1d75ff5 15 0x138013701330130022c020b012b02]⟩,⟨2,0x2cfc6dee7691f74bb0c,0x110010201110,[.raw 2 0x35f7f57 10 0x138012c012b06013202]⟩,⟨2,0x115c78e4fb1260f2dba,0x1201001011011,[.raw 2 0x1f7dd75 12 0x1300203040133012c012b06]⟩,⟨2,0x4d5669d05bebae4e6bc,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020133020304]⟩,⟨2,0x6cdf0d20dda7d9b21a,0x1010010201110,[.raw 2 0x1df7f57 10 0x138020132012c012b06]⟩,⟨2,0x2d8d501777ab74f9af0,0x2010110101100,[.raw 2 0x3dd775f 8 0x133020304013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4001.length) := [(0xdcf2bf9ac482482b714,3,40),(0xeebb3458d0114e4d354,13,31),(0x38c82bc93311ac77a844,13,36),(0x14be4389b3ac02a92e8,13,45),(0x20cb755e6a5b72480650,13,55),(0x10797822fcf4d5b79f08,14,48),(0x5791c58b0ba98cbb37a,15,45),(0xc717e638eba33654fb4,16,24),(0x1250c16028f80fd8bbb6,17,52),(0x20f3ebdd3f3b6d34abb4,18,35),(0x316563ba71b9932a440,18,43),(0xc02c3e6d6af59bc9cfe,19,48),(0x307bbed614c6acee7410,20,45),(0x5f72ca02c74f0142610,20,51),(0x1941a327d41c24b5ed22,21,44),(0x1dfc9b0e88036d499f0,21,52),(0xec42b221c64a98e5f40,22,22),(0x415f1cef08ed0ee93e,22,39),(0x316563ba71b9932a440,22,49),(0xe7f909be96b6cdde530,23,24),(0x8fe9f26d57ff5bf5c8,23,25),(0x7d89cb06822132ea504,23,29),(0x6a247542b767d602652,23,54),(0x3977fd398daaa4a0d18,24,24),(0x1c960de4c27fd6a6a574,24,25),(0x6f04a309a36ed82c050,24,30),(0xb8aec45ff7b5789b16e,24,33),(0x695e4f5b38fe06f1bd,24,39),(0x11a5247eb44e3dc0d417,24,45),(0xc135cbdbeb289e820e0,24,56),(0x8e6679c149cfd771ec8,25,25),(0x463b937164be88a1cec,25,31),(0xd4a4259bdfb99c0aaa8,25,44),(0x1fb49bf7b96dd528cc6a,25,47),(0xb586ef03e23adae138a,25,49),(0x1d262f1d59c29e6c5a4,26,31),(0x434d645558d57ed9839c,26,49),(0x2d719dd5ae0870712878,26,52),(0x32f626b5878cb4dec79a,26,55),(0xf6cdfd68e2a0ffd3ec,27,29),(0x1438cfe692c888e592a0,27,44),(0x5e318aabbc99d065710,28,52),(0x134d3d585e5f67e02adc,29,31),(0xd3422124907487ad2e,29,39),(0xbdc0416123582d0f4e6,29,47),(0xc31ea86e444ad91c6d6,29,52),(0x9d834c5703f2d13e878,29,55),(0x24e9d6f7d1287ad47a6e,31,49),(0x4cf1e349bbad2b0912c6,31,54),(0x59e648cd901d3df17908,31,56),(0x21a131a2d8fe50c3433a,32,52),(0x295a5a36e6f3f5309b9a,33,48),(0x51f254782dd5058e3460,33,52),(0x404c071dfafaf08358e,38,45),(0x2a497b352b2e1643a1c,39,45),(0x2bb8c8f5f50c2704c4e,39,46),(0x1f4cd6d0f4af3d0a277,39,48),(0x29982f3bd467795fa96,39,50),(0x52e145fb294db2fa5f7,39,53),(0xdefa3b697873b65d48,40,46),(0x3c0d016111be876e403,40,47),(0x17c284d2557b55b975a,41,45),(0x28151999b001f59abb3,42,52),(0x2aa1c4961047eb7ccd0,42,56),(0x45ecd803bc00f3f126b,43,43),(0x20f7933a1407b521f253,48,48),(0x40e22c6323f956aa3fe,50,52),(0x41790efd86bfaff553bd,53,56),(0x3716045771ad67f10db3,54,55),(0x1596e396859fa7999e3e,55,56)]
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
theorem conclusion : AffineWireTree.Solves t4001 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4001

namespace W113Vega13.C00.N4002
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4002
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4002.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x70c43cab7733ecb1e976c,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020132020304]⟩,⟨2,0x9666cd6d726d47080a444,0x210010000111,[.raw 2 0x3df7fd5 12 0x131020134020c0209020308]⟩,⟨2,0x41f46e8e60f1156caf97c,0x210010001111,[.raw 2 0x3df7f55 12 0x1310203040134020c020906]⟩,⟨2,0x2def3a712744b24e52d84,0x120101010001,[.raw 2 0x37dddfd 12 0x12f020137020c0209020308]⟩,⟨2,0x492e90c5fdec889cf246c,0x120101011001,[.raw 2 0x37ddd7d 12 0x12f0203040137020c020906]⟩,⟨2,0x5c3ba3411b181a9b92aee,0x110101020001,[.raw 2 0x35ddffd 29 0x12f02503719345030192d01270a20281a2a180a14140d01a003019b17]⟩,⟨2,0xb1a113e9b2a450a90694,0x110101021001,[.raw 2 0x35ddf7d 30 0x12f02030402b13701b430012714211e1a7a181e1314110a0e280d02ca15]⟩,⟨2,0x288bc2538af9f77d79d10,0x110101010002,[.raw 2 0x35dddff 8 0x12f020135020304]⟩,⟨2,0xd4f19c4277c84d35c590,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013502]⟩,⟨2,0x79d3f58ca3ff2d8bace,0x1210010001111,[.raw 2 0x1df7f55 12 0x131020c0203060134020904]⟩,⟨2,0x63880cc6c9595567bb870,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x47b9382fef38b25fbdf4,0x100101210001,[.raw 2 0x37dddfd 14 0x1340200040137020c0209020308]⟩,⟨2,0x47631cbd670f4c2bf484,0x1001010120110,[.raw 2 0x1f777d7 30 0x2b13701b430012714211e1a7a181e1314110a0e280d02ca15012f020304]⟩,⟨2,0x2719cf6ccf74edf5020f4,0x1001010121110,[.raw 2 0x1f77757 29 0x503719345030192d01270a20281a2a180a14140d01a003019b17012f02]⟩,⟨2,0x2e644a45a8b5caed7b6b8,0x110010200110,[.raw 2 0x35f7fd7 31 0x2c5374b3402c53101fa2b02290d2701fa23019622500d058a130132020304]⟩,⟨2,0x72030537da7aa08c09ae,0x1001010100112,[.raw 2 0x1f777d7 8 0x13502012f020304]⟩,⟨2,0x2f06364113e223c40dc3e,0x110001020011,[.raw 2 0x35fdff5 28 0x1370130012f020308012a01290128012701261421141a461801af11]⟩,⟨2,0x37db23adc73ca27e99fb2,0x100101210000,[.raw 2 0x37dddff 22 0x13402012a01290128012701261421141a461601af11]⟩,⟨2,0x2c0c89d48009ca6810ba,0x1001110121100,[.raw 2 0x1f5775f 28 0x12a01290128012701261421141a461801af1101370130012f020308]⟩,⟨2,0x608c36ac27682d49184e,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b0201370132012c020c02030a]⟩,⟨2,0x75c9fdc1e8544ea31382,0x1021010100110,[.raw 2 0x1f777d7 12 0x137020c020906012f020304]⟩,⟨2,0x29cb33a4ea8ccd7560716,0x1101001020011,[.raw 2 0x177dff5 17 0x130021e37052f01280a210c180a031e0d]⟩,⟨2,0x562b2103cb27292d395a,0x110101011200,[.raw 2 0x35ddd7f 6 0x13602013502]⟩,⟨2,0xaef25d6fd5ea59c0ceec,0x101101210001,[.raw 2 0x375ddfd 14 0x132012c012b060137020c020306]⟩,⟨2,0x2940deaa47835cc91d414,0x1100100210100,[.raw 2 0x17dfddf 16 0x1330130012b0601370132012c040308]⟩,⟨2,0x27936c28192b7521f80,0x1100101210001,[.raw 2 0x17dddfd 14 0x134020c02000601370209020306]⟩,⟨2,0x14001f48a110632288010,0x121001010011,[.raw 2 0x377ddf5 16 0x1370130012f020902030a0133020304]⟩,⟨2,0x245e34eb67acd982dee82,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020133020304]⟩,⟨2,0x2163e66932c2e50f8fca,0x1020110100100,[.raw 2 0x1fd77df 14 0x1330201370130012f020904030a]⟩,⟨2,0x284774291b7283eb953b2,0x1001010100211,[.raw 2 0x1f777f5 6 0x13502013602]⟩,⟨2,0x28f895d3f019c2c3f9f4,0x2010110101100,[.raw 2 0x3dd775f 8 0x133020304013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4002.length) := [(0x118f158fd36bf8149befd8,13,31),(0xdc277620747e188b1154,14,14),(0x117c38b76269cbe3467a0,14,29),(0xf2db906c1e51b46c23526,16,46),(0x360359516a08eac1df27a,17,43),(0x15d92d039a64676a53542c,17,48),(0x70128dd592743e15b957e,17,52),(0x99f9661b17ea4744b2a0,18,18),(0x1520c1b165dbd66a09026,18,52),(0xa0d75958462385b4bd790,19,48),(0x3078d561f470757fa4f1c,21,44),(0xa5d1baa514d80786d47a,22,39),(0x16240b0bcece3a486ae66,22,40),(0x172108a7f2c215076615c,23,23),(0x61f52960c550dd999a984,23,24),(0x28794597fedbbf5ddc1ec,23,25),(0x43461d0fdac6157b10bc,23,27),(0x4c1fa032729357b7dd5ec,23,29),(0x11dcc680df395b6c9e050a,23,55),(0x23cb67b1df6dad0f82228,24,24),(0x72d77585a213ec847d854,24,25),(0x47410535fac9af4685a20,24,30),(0x72fcf32ad6a0afbf5174c,24,31),(0x40224756889d77031eae,24,38),(0x1182fceccb505d6295020,24,39),(0x7791a40eae42f1335bb0,24,42),(0x4c2f2fe0944522baf3c68,25,26),(0x155530a39cc3fbffca0cc,25,27),(0x2caeaa94fff172d496110,25,31),(0xf4eec4f95eef9b83ef190,26,49),(0x4bcfa00e76163c3b864c,27,44),(0x3078d561f470757fa4f1c,28,52),(0x2b3b327c5866f95a35f98,29,29),(0x621b32d3a40cd22b424,29,31),(0xd24e1df9b6a56a3ada,29,40),(0x5ea6cd6ad9e06611da254,29,47),(0x415daddb6dcd9ec2df344,31,31),(0x49ddf02b4512b1336b010,31,33),(0x8facccce95eadf49fc4b4,31,54),(0x17b27ddbf7ecdc6200c3fe,31,55),(0x98bbd49aed719c2ccc0ba,32,43),(0xc5e6458236cad419ae2e6,32,52),(0xb063b6797bc7fda01886e,33,48),(0xfe0f9fcfc9d3282809ac2,33,52),(0x13c0b8937ea2877fd04a6,36,38),(0x107ec7949984bc0241d7b,38,45),(0x11c4816644e2f2b3fee44,38,49),(0x4d101343c1c6a16d3e175,39,45),(0x232a9703498fa32a0177d,39,46),(0x2e9186441ae2d089365fb,39,50),(0x1371e78cc2b7b1ab0f3d1,39,53),(0xc55044a4c50f811432f0,40,45),(0x3c7ee475e3934cbef25c0,40,47),(0x40b0d49ab2e65d05b648e,40,50),(0xabded89d53f3158bd7da,40,55),(0x1ee581a312be257492b38,41,45),(0x24438e77ec313a567fa19,41,48),(0x1a6befa4f1d5c9728b713,42,45),(0x28da18f74f3adf9052b04,42,48),(0x61938d78d5220a2a240cd,42,55),(0xa654b84fc7ad214459564,43,43)]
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
theorem conclusion : AffineWireTree.Solves t4002 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4002

namespace W113Vega13.C00.N4003
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4003.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xef5ea49677d777c8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8435a8e959416860,0x110201010001,[.raw 2 0x35fddfd 21 0x12f023736372d01270a1f0a1a20180a140a136911]⟩,⟨2,0x9494371c701c560,0x110101011002,[.raw 2 0x35ddd7f 8 0x12f020304013502]⟩,⟨2,0x36b51544d1fee90,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020136020a020606]⟩,⟨2,0x177ff38655fe93e8,0x110201001110,[.raw 2 0x35fdf57 22 0x12d025a365a2f192e012a02290a1a2e180a17018c11]⟩,⟨2,0x4d41190044d70ca8,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020136020404]⟩,⟨2,0x4ab90cd41dd589d0,0x110201000011,[.raw 2 0x35fdff5 26 0x136012f012d06012a01290128012701261421141a461801af11]⟩,⟨2,0x2bbeda299f300038,0x210101001110,[.raw 2 0x3dddf57 33 0x12d0264361935193401af3101af30322f322b082802260196233222461801fa19]⟩,⟨2,0x8bca46405b06670,0x1001010100112,[.raw 2 0x1f777d7 8 0x13502012f020304]⟩,⟨2,0x1d607c8285119958,0x1001010101112,[.raw 2 0x1f77757 8 0x135020304012f02]⟩,⟨2,0x1928a15e4dda708,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1ec80a1b8dd9fb18,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040136020604]⟩,⟨2,0x11b00d2071306fa0,0x1001010110021,[.raw 2 0x1f775fd 8 0x136020404012d02]⟩,⟨2,0x3bfa6029406c2cf8,0x210010000111,[.raw 2 0x3df7fd5 12 0x131020134020c0209020308]⟩,⟨2,0x1a0ea7198a0f5e88,0x210010001111,[.raw 2 0x3df7f55 12 0x1310203040134020c020906]⟩,⟨2,0x12221134f1e45ca8,0x1011010200111,[.raw 2 0x1d77fd5 30 0x2d35323319311930012632221c1d0a1a26161c15080f01be170134020304]⟩,⟨2,0x18f09f4f267c57e0,0x100101210000,[.raw 2 0x37dddff 22 0x13402012a01290128012701261421141a461601af11]⟩,⟨2,0x439f113d9ed40600,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020133020304]⟩,⟨2,0x555034de9a80ba8,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x130020133012c012b020308]⟩,⟨2,0xb65c97139026b58,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020132020304]⟩,⟨2,0x24cb250f16f31328,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13602012a012901280127012614214620141a01af11]⟩,⟨2,0x661b9a825418248,0x1001011200011,[.raw 2 0x1f75ff5 10 0x136020604012b020a04]⟩,⟨2,0x262421cd7f5268,0x210110100100,[.raw 2 0x3dd77df 12 0x133012c012b060130020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4003.length) := [(0x5d5e074377d72120,3,38),(0xd00fb0c6e0421340,6,29),(0xf01d2ce9b95582e0,10,23),(0x368387e577d44628,10,39),(0x8c2c24d989a76d0,10,40),(0x3d20ad3c4f603920,13,14),(0x105c86a927b37130,13,23),(0xd48b036648b27c0,13,24),(0x742a8785850cf540,13,31),(0x54c09981fe4b468,13,44),(0x232ca31712bac446,13,48),(0x2e964183c9bf5b28,13,54),(0x3b54905cae442a70,14,29),(0x41265104c2c3f148,14,49),(0x41afcf133af03620,15,24),(0xc7d48046d890a60,16,26),(0x54c09981fe4b468,16,45),(0x55cb40ce4a10acf0,16,46),(0x9eeb7c17f373d2e8,16,48),(0x9eeb7c17f373d2e8,16,49),(0x31e53aa23f2fbc90,18,32),(0x5133295ce4ad361e,18,48),(0x2e81411e2a3f1e50,20,21),(0x8b354f2007e8490,20,22),(0x600b4ac29ce0e4c0,20,32),(0x7bc178cc961e66a8,21,51),(0xab061f234c886b58,21,52),(0x4beb56a19a870270,21,54),(0x3c937466269b05c0,22,22),(0x5bb64193df518f8,22,40),(0x232a034b5d556c40,22,51),(0x29cd536e3c5b6428,23,49),(0x681ff69edb77bc0,24,25),(0x20df75dc8ad20500,24,35),(0x7faf4ce81b8a9f8,24,38),(0x225e2a1b58d544f8,24,39),(0xe30855f99e3b670,24,40),(0x2fbbfa199b7f090,24,41),(0x8b647479396d1e30,24,52),(0x16c8866b17c57e240,24,54),(0x3489b422514448,25,38),(0xb38c9cf2c5810408,25,44),(0x139c761b6801309d0,25,52),(0x35f7534dcdb04b90,26,35),(0x191dcc9520737f68,26,43),(0x18048f408abfb488,26,52),(0xcfcc153c19b24628,26,54),(0xdb23275d9b77c80,27,47),(0x34da82c3f01a8d30,28,47),(0xdf281fc6059eed8,29,47),(0xa45d012ae4d04f78,31,49),(0x29bf7fd4f9f929e60,32,43),(0x54c09981fe4b468,32,51),(0xa4229e1a2bdf74b0,32,52),(0x2406153f821566a38,32,54),(0x15cb4f46c4b23d80,33,40),(0xc2f19dc00a79b950,33,45),(0x2fa2c5ad184392cc,39,45),(0x12d725bafdb8fdcc,39,47),(0xb710000c9bc2f3c,39,48),(0x9d818bd7bcbbf0,40,46),(0x3335585eeb2737f0,40,47),(0x8df094181dff37d,40,48),(0xe65f232279a0884,41,48),(0x1f62985b0bdc91e8,42,45),(0x2120bdd63dcba9991,48,48)]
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
theorem conclusion : AffineWireTree.Solves t4003 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N4003

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve4003 : AffineWireTree.Solves t4003 goal := N4003.conclusion
theorem solve4002 : AffineWireTree.Solves t4002 goal := N4002.conclusion
theorem solve4001 : AffineWireTree.Solves t4001 goal := N4001.conclusion
theorem solve4000 : AffineWireTree.Solves t4000 goal := N4000.conclusion
theorem solve3999 : AffineWireTree.Solves t3999 goal := AffineWireTree.combine t3999 l3999 goal solve4000 solve4001
theorem solve3998 : AffineWireTree.Solves t3998 goal := AffineWireTree.combine t3998 l3998 goal solve3999 solve4002
theorem solve3997 : AffineWireTree.Solves t3997 goal := AffineWireTree.combine t3997 l3997 goal solve3998 solve4003
theorem solve3996 : AffineWireTree.Solves t3996 goal := N3996.conclusion
theorem solve3995 : AffineWireTree.Solves t3995 goal := AffineWireTree.combine t3995 l3995 goal solve3996 solve3997
theorem solve3994 : AffineWireTree.Solves t3994 goal := N3994.conclusion
theorem solve3993 : AffineWireTree.Solves t3993 goal := N3993.conclusion
theorem solve3992 : AffineWireTree.Solves t3992 goal := N3992.conclusion
theorem solve3991 : AffineWireTree.Solves t3991 goal := AffineWireTree.combine t3991 l3991 goal solve3992 solve3993
theorem solve3990 : AffineWireTree.Solves t3990 goal := AffineWireTree.combine t3990 l3990 goal solve3991 solve3994
theorem solve3989 : AffineWireTree.Solves t3989 goal := N3989.conclusion
theorem solve3988 : AffineWireTree.Solves t3988 goal := N3988.conclusion
theorem solve3987 : AffineWireTree.Solves t3987 goal := N3987.conclusion
theorem solve3986 : AffineWireTree.Solves t3986 goal := AffineWireTree.combine t3986 l3986 goal solve3987 solve3988
theorem solve3985 : AffineWireTree.Solves t3985 goal := N3985.conclusion
theorem solve3984 : AffineWireTree.Solves t3984 goal := N3984.conclusion
theorem solve3983 : AffineWireTree.Solves t3983 goal := AffineWireTree.combine t3983 l3983 goal solve3984 solve3985
theorem solve3982 : AffineWireTree.Solves t3982 goal := AffineWireTree.combine t3982 l3982 goal solve3983 solve3986
theorem solve3981 : AffineWireTree.Solves t3981 goal := AffineWireTree.combine t3981 l3981 goal solve3982 solve3989
theorem solve3980 : AffineWireTree.Solves t3980 goal := AffineWireTree.combine t3980 l3980 goal solve3981 solve3990
theorem solve3979 : AffineWireTree.Solves t3979 goal := N3979.conclusion
theorem solve3978 : AffineWireTree.Solves t3978 goal := N3978.conclusion
theorem solve3977 : AffineWireTree.Solves t3977 goal := N3977.conclusion
theorem solve3976 : AffineWireTree.Solves t3976 goal := AffineWireTree.combine t3976 l3976 goal solve3977 solve3978
theorem solve3975 : AffineWireTree.Solves t3975 goal := AffineWireTree.combine t3975 l3975 goal solve3976 solve3979
theorem solve3974 : AffineWireTree.Solves t3974 goal := N3974.conclusion
theorem solve3973 : AffineWireTree.Solves t3973 goal := AffineWireTree.combine t3973 l3973 goal solve3974 solve3975
theorem solve3972 : AffineWireTree.Solves t3972 goal := AffineWireTree.combine t3972 l3972 goal solve3973 solve3980
theorem solve3971 : AffineWireTree.Solves t3971 goal := AffineWireTree.combine t3971 l3971 goal solve3972 solve3995
theorem solve3970 : AffineWireTree.Solves t3970 goal := N3970.conclusion
theorem solve3969 : AffineWireTree.Solves t3969 goal := N3969.conclusion
theorem solve3968 : AffineWireTree.Solves t3968 goal := AffineWireTree.combine t3968 l3968 goal solve3969 solve3970
theorem solve3967 : AffineWireTree.Solves t3967 goal := N3967.conclusion
theorem solve3966 : AffineWireTree.Solves t3966 goal := N3966.conclusion
theorem solve3965 : AffineWireTree.Solves t3965 goal := N3965.conclusion
theorem solve3964 : AffineWireTree.Solves t3964 goal := N3964.conclusion
theorem solve3963 : AffineWireTree.Solves t3963 goal := AffineWireTree.combine t3963 l3963 goal solve3964 solve3965
theorem solve3962 : AffineWireTree.Solves t3962 goal := AffineWireTree.combine t3962 l3962 goal solve3963 solve3966
theorem solve3961 : AffineWireTree.Solves t3961 goal := AffineWireTree.combine t3961 l3961 goal solve3962 solve3967
theorem solve3960 : AffineWireTree.Solves t3960 goal := N3960.conclusion
theorem solve3959 : AffineWireTree.Solves t3959 goal := N3959.conclusion
theorem solve3958 : AffineWireTree.Solves t3958 goal := N3958.conclusion
theorem solve3957 : AffineWireTree.Solves t3957 goal := AffineWireTree.combine t3957 l3957 goal solve3958 solve3959
theorem solve3956 : AffineWireTree.Solves t3956 goal := AffineWireTree.combine t3956 l3956 goal solve3957 solve3960
theorem solve3955 : AffineWireTree.Solves t3955 goal := AffineWireTree.combine t3955 l3955 goal solve3956 solve3961
theorem solve3954 : AffineWireTree.Solves t3954 goal := AffineWireTree.combine t3954 l3954 goal solve3955 solve3968
theorem solve3953 : AffineWireTree.Solves t3953 goal := AffineWireTree.combine t3953 l3953 goal solve3954 solve3971
theorem solve3952 : AffineWireTree.Solves t3952 goal := N3952.conclusion
theorem solve3951 : AffineWireTree.Solves t3951 goal := N3951.conclusion
theorem solve3950 : AffineWireTree.Solves t3950 goal := N3950.conclusion
theorem solve3949 : AffineWireTree.Solves t3949 goal := N3949.conclusion
theorem solve3948 : AffineWireTree.Solves t3948 goal := AffineWireTree.combine t3948 l3948 goal solve3949 solve3950
theorem solve3947 : AffineWireTree.Solves t3947 goal := AffineWireTree.combine t3947 l3947 goal solve3948 solve3951
theorem solve3946 : AffineWireTree.Solves t3946 goal := N3946.conclusion
theorem solve3945 : AffineWireTree.Solves t3945 goal := AffineWireTree.combine t3945 l3945 goal solve3946 solve3947
theorem solve3944 : AffineWireTree.Solves t3944 goal := AffineWireTree.combine t3944 l3944 goal solve3945 solve3952
theorem solve3943 : AffineWireTree.Solves t3943 goal := AffineWireTree.combine t3943 l3943 goal solve3944 solve3953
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
    have v3089 : Valid t3089 x := by
      refine push_valid 38 t1 ⟨negLinear l1, true⟩ x v1 ?_
      change 0 < evalLinear (negLinear l1) x
      rw [evalLinear_neg, e1]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e3089 : evalLinear l3089 x = signedMass w 3406 := eval_mask w 3406 l3089 (by decide +kernel)
    have v3090 : Valid t3090 x := by
      refine push_valid 38 t3089 ⟨l3089, false⟩ x v3089 ?_
      change 0 ≤ evalLinear l3089 x
      rw [e3089]
      exact hpos 3406 (by decide)
    have e3090 : evalLinear l3090 x = signedMass w 3357 := eval_mask w 3357 l3090 (by decide +kernel)
    have v3091 : Valid t3091 x := by
      refine push_valid 38 t3090 ⟨l3090, false⟩ x v3090 ?_
      change 0 ≤ evalLinear l3090 x
      rw [e3090]
      exact hpos 3357 (by decide)
    have e3091 : evalLinear l3091 x = signedMass w 4782 := eval_mask w 4782 l3091 (by decide +kernel)
    have v3941 : Valid t3941 x := by
      refine push_valid 38 t3091 ⟨negLinear l3091, true⟩ x v3091 ?_
      change 0 < evalLinear (negLinear l3091) x
      rw [evalLinear_neg, e3091]
      exact neg_pos.mpr (hneg 4782 (by decide))
    have e3941 : evalLinear l3941 x = signedMass w 6739 := eval_mask w 6739 l3941 (by decide +kernel)
    have v3942 : Valid t3942 x := by
      refine push_valid 38 t3941 ⟨l3941, false⟩ x v3941 ?_
      change 0 ≤ evalLinear l3941 x
      rw [e3941]
      exact hpos 6739 (by decide)
    have e3942 : evalLinear l3942 x = signedMass w 3207 := eval_mask w 3207 l3942 (by decide +kernel)
    have v3943 : Valid t3943 x := by
      refine push_valid 38 t3942 ⟨l3942, false⟩ x v3942 ?_
      change 0 ≤ evalLinear l3942 x
      rw [e3942]
      exact hpos 3207 (by decide)
    exact solve3943 x (fun j => hw.nonneg _) (weights_mass w hw) v3943
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
