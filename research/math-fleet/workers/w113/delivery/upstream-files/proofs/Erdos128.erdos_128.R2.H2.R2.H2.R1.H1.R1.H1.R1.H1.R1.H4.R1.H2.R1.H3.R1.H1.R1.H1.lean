import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
def t5985 := AffineClosure.negative t3089 l3089
def l5985 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5986 := AffineClosure.positive t5985 l5985
def l5986 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5987 := AffineClosure.positive t5986 l5986
def l5987 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5988 := AffineClosure.positive t5987 l5987
def l5988 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t5989 := AffineClosure.positive t5988 l5988
def l5989 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5990 := AffineClosure.positive t5989 l5989
def l5990 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t5991 := AffineClosure.positive t5990 l5990
def l5991 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,-1,-1,1,-1]
def t5992 := AffineClosure.positive t5991 l5991
def l5992 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5993 := AffineClosure.positive t5992 l5992
def l5993 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5994 := AffineClosure.positive t5993 l5993
def t5995 := AffineClosure.negative t5993 l5993
def t5996 := AffineClosure.negative t5992 l5992
def l5996 : Linear 13 := ![1,1,1,1,-1,-1,-1,-1,1,1,1,1,-1]
def t5997 := AffineClosure.positive t5996 l5996
def l5997 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t5998 := AffineClosure.positive t5997 l5997
def l5998 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t5999 := AffineClosure.positive t5998 l5998
def t6000 := AffineClosure.negative t5998 l5998
def t6001 := AffineClosure.negative t5997 l5997
def t6002 := AffineClosure.negative t5996 l5996
def l6002 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6003 := AffineClosure.positive t6002 l6002
def l6003 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t6004 := AffineClosure.positive t6003 l6003
def t6005 := AffineClosure.negative t6003 l6003
def t6006 := AffineClosure.negative t6002 l6002
def t6007 := AffineClosure.negative t5991 l5991
def l6007 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t6008 := AffineClosure.positive t6007 l6007
def l6008 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t6009 := AffineClosure.positive t6008 l6008
def l6009 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6010 := AffineClosure.positive t6009 l6009
def t6011 := AffineClosure.negative t6009 l6009
def l6011 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6012 := AffineClosure.positive t6011 l6011
def t6013 := AffineClosure.negative t6011 l6011
def t6014 := AffineClosure.negative t6008 l6008
def l6014 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t6015 := AffineClosure.positive t6014 l6014
def l6015 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6016 := AffineClosure.positive t6015 l6015
def t6017 := AffineClosure.negative t6015 l6015
def t6018 := AffineClosure.negative t6014 l6014
def l6018 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6019 := AffineClosure.positive t6018 l6018
def l6019 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t6020 := AffineClosure.positive t6019 l6019
def t6021 := AffineClosure.negative t6019 l6019
def t6022 := AffineClosure.negative t6018 l6018
def t6023 := AffineClosure.negative t6007 l6007
def l6023 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t6024 := AffineClosure.positive t6023 l6023
def t6025 := AffineClosure.negative t6023 l6023
def t6026 := AffineClosure.negative t5990 l5990
def l6026 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t6027 := AffineClosure.positive t6026 l6026
def l6027 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6028 := AffineClosure.positive t6027 l6027
def t6029 := AffineClosure.negative t6027 l6027
def l6029 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6030 := AffineClosure.positive t6029 l6029
def l6030 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,-1,1,1]
def t6031 := AffineClosure.positive t6030 l6030
def l6031 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t6032 := AffineClosure.positive t6031 l6031
def t6033 := AffineClosure.negative t6031 l6031
def t6034 := AffineClosure.negative t6030 l6030
def l6034 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t6035 := AffineClosure.positive t6034 l6034
def l6035 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t6036 := AffineClosure.positive t6035 l6035
def t6037 := AffineClosure.negative t6035 l6035
def l6037 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t6038 := AffineClosure.positive t6037 l6037
def t6039 := AffineClosure.negative t6037 l6037
def t6040 := AffineClosure.negative t6034 l6034
def t6041 := AffineClosure.negative t6029 l6029
def l6041 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t6042 := AffineClosure.positive t6041 l6041
def l6042 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6043 := AffineClosure.positive t6042 l6042
def t6044 := AffineClosure.negative t6042 l6042
def l6044 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6045 := AffineClosure.positive t6044 l6044
def t6046 := AffineClosure.negative t6044 l6044
def t6047 := AffineClosure.negative t6041 l6041
def l6047 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t6048 := AffineClosure.positive t6047 l6047
def t6049 := AffineClosure.negative t6047 l6047
def t6050 := AffineClosure.negative t6026 l6026
def l6050 : Linear 13 := ![1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t6051 := AffineClosure.positive t6050 l6050
def l6051 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6052 := AffineClosure.positive t6051 l6051
def t6053 := AffineClosure.negative t6051 l6051
def t6054 := AffineClosure.negative t6050 l6050
end W113Vega13.C00

namespace W113Vega13.C00.N5994
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5994
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5994.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xa808c46778110,0x1011010200111,[.raw 2 0x1d77fd5 29 0x5350f30052f0a2d0a220220021d0216081506140a0c23170134020304]⟩,⟨2,0x5b3cd6af6de04,0x110101020111,[.raw 2 0x35ddfd5 21 0x530052f0a2402210220021d021802150a11013602]⟩,⟨2,0xc3a6a1b16a420,0x1001010121100,[.raw 2 0x1f7775f 10 0x1360202040131022404]⟩,⟨2,0x69bb16344163c,0x100101211000,[.raw 2 0x37ddd7f 29 0x13402030405350f30052f0a2d0a220220021d0216081506140a0c2317]⟩,⟨2,0x34debfaa46154,0x200101111000,[.raw 2 0x3fdd57f 12 0x1340203040130020c020906]⟩,⟨2,0x34fbb6ffa9c74,0x1201101111000,[.raw 2 0x1f5d57f 31 0x1af364b347d2f0727032664241e211420141d1e146412141103a919013002]⟩,⟨2,0x41931dbc594c8,0x110020000111,[.raw 2 0x35fffd5 30 0x130024b3619344b2e0427012632240a2114200a1d0a1832170a1401c819]⟩,⟨2,0x1646945618d84,0x1200101111000,[.raw 2 0x1fdd57f 12 0x134020c0203060130020904]⟩,⟨2,0x40403fae34a3c,0x1211010001111,[.raw 2 0x1d77f55 25 0x5351432052d021f041d021804160412040e140c1415013402]⟩,⟨2,0x45ea58d7a0304,0x110121000111,[.raw 2 0x35ddfd5 34 0x1e13401fa3001e12e092a012603f4245a2101b41f01b41b5a15500f08fe17013602]⟩,⟨2,0x5273e2e781174,0x1001120111000,[.raw 2 0x1f5f57f 21 0xa360a24011d011b0118011401120a0f0130020604]⟩,⟨2,0x3914ae452e638,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4f14a7c2ffb5c,0x1100101010021,[.raw 2 0x17dddfd 10 0x12f0224040133020904]⟩,⟨2,0xf9436de11b0c,0x1101101010021,[.raw 2 0x175ddfd 19 0xa2f0a24011d011b0118011401120a0f013302]⟩,⟨2,0x13b1fed631dac,0x11010101120,[.raw 2 0x3d7775f 10 0x133020904012f022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5994.length) := [(0x2f66df30739e70,0,29),(0x1321c8bb44300,0,40),(0xc3d83192b9a4b4,0,54),(0x725114535ef8,2,39),(0x3c2b65da9e1388,2,50),(0xcc426e59aa0b0,3,18),(0x48441f5ab2308,3,40),(0x5d8273ee1697d8,3,45),(0x6c5b1255b11dfc,3,48),(0x540d6dd6f5b54,3,54),(0xdadbaf1b0d8,6,39),(0x44fccbe53a6720,6,50),(0x5ef957b102ab0,10,29),(0x1f402eea0b0b8,10,33),(0x6673f115f954d0,10,36),(0x772997085130c,10,51),(0x248a801c2d5938,12,22),(0x4cb24c6f0893b8,12,33),(0xbc8cbed8a06bb8,12,46),(0x5ed168e6cfa434,12,47),(0x884a756635558,12,48),(0x11d6828bb1b68d0,12,50),(0xa5c573d5323354,12,51),(0x1dce7298a9ae484,12,53),(0x3b0f46205c1f4,14,14),(0x28be794ec1ae90,14,36),(0xe257556964b38,14,46),(0x1221596ad1e9c,14,52),(0x19cf79b7f6deb0,17,50),(0x26b93518ea2c98,17,52),(0x7482d8c7009a0,20,21),(0x131af81fd5914,21,21),(0x23e7e0208720,21,29),(0xcdd61a640b1d0,22,29),(0xe75a69b1a014c,22,45),(0x20c894a17e9f4,22,47),(0x2424857123b808,22,48),(0xb5d7b93ae546c,22,51),(0x84f5013e18498,23,54),(0x9989b601580b8,24,24),(0x3258698fb78f8,24,36),(0xef54fef712fc,24,39),(0x7ddd98cfd1664,24,52),(0xa15e8803f9ab8,29,29),(0x2f252ea57b650,29,32),(0x13c1565de3638,29,33),(0x2bf845a790c340,29,36),(0xe47772b56587c,29,45),(0x17a43c43ca8254,29,47),(0x3bb6bee112268,29,49),(0xaa9de10771008,31,36),(0x9f5ba4fba1f68,31,50),(0x2aec41a5e99c30,32,36),(0x479bb3650cac,32,50),(0x14dd507e6475d8,33,36),(0x14b6ae2eae5374,33,51),(0x9d2834266c1a4,33,52),(0x11810bfe40314,36,38),(0x27808c61f68e0,36,40),(0x6674197e724044,36,53),(0x1348081c4f99e,39,46),(0x9572ef9feed8,39,52),(0x7292b8a1ade,40,46),(0x109f5e037acd7e,43,50),(0xd176d6b880cb4,43,53),(0x5fbff6dcf605c,45,46),(0x2731b0126a729e,45,54),(0x198a97bf663f6e,46,54),(0xb305407c9fae,47,47),(0x21f79ad77e7cb0,47,53),(0x16b0c6d48d4854,48,50),(0xe48c2b74faa8,48,54),(0x26f2a7694b74c5,50,50),(0x2461a8c07c9775,51,51),(0x5a46b4fc1551ba,51,53),(0x18b2a51aa6513c,52,53),(0x22017a644ab314,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5994 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5994

namespace W113Vega13.C00.N5995
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5995
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5995.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x20bee,0x110101000112,[.raw 2 0x35ddfd7 8 0x13602012d020304]⟩,⟨2,88233,0x1211010000111,[.raw 2 0x1d77fd5 12 0x130020c0209060134020304]⟩,⟨2,0x1d218,0x1011010200111,[.raw 2 0x1d77fd5 29 0x5350f30052f0a2d0a220220021d0216081506140a0c23170134020304]⟩,⟨2,43519,0x1011010201110,[.raw 2 0x1d77f57 12 0x133020c0209060134020004]⟩,⟨2,13993,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,63169,0x210010000111,[.raw 2 0x3df7fd5 12 0x130020134020c0209020308]⟩,⟨2,15641,0x1210010000111,[.raw 2 0x1df7fd5 12 0x130020c0401340209020306]⟩,⟨2,15088,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,95485,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,32543,0x101101210001,[.raw 2 0x375ddfd 12 0x1350134012c060133020c04]⟩,⟨2,8626,0x100101210001,[.raw 2 0x37dddfd 12 0x1340200040133020c020906]⟩,⟨2,0x1ee78,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013602]⟩,⟨2,87793,0x1101001010021,[.raw 2 0x177ddfd 19 0x12f021433052b1424021d021b02170414190f]⟩,⟨2,2965,0x100101211000,[.raw 2 0x37ddd7f 29 0x13402030405350f30052f0a2d0a220220021d0216081506140a0c2317]⟩,⟨2,79195,0x1201101111000,[.raw 2 0x1f5d57f 12 0x134020c0209020308013002]⟩,⟨2,2012,0x1010010201110,[.raw 2 0x1df7f57 12 0x133020c0401350134012c06]⟩,⟨2,71708,0x1100101010021,[.raw 2 0x17dddfd 10 0x12f0224040133020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5995.length) := [(3381,0,0),(6930,0,1),(7436,0,2),(6300,0,3),(6195,0,4),(7439,0,5),(6658,0,6),(6953,0,7),(6606,0,8),(7140,0,9),(6314,0,10),(6899,0,11),(6673,0,12),(0xea17e,0,50),(3436,1,1),(6918,1,2),(6884,1,3),(6673,1,4),(6755,1,5),(7032,1,6),(7265,1,7),(7158,1,8),(7088,1,9),(7134,1,10),(6537,1,11),(7107,1,12),(3310,2,2),(7338,2,3),(7297,2,4),(6807,2,5),(6607,2,6),(6839,2,7),(6915,2,8),(6705,2,9),(7637,2,10),(6411,2,11),(7227,2,12),(3290,3,3),(5615,3,4),(7629,3,5),(7065,3,6),(7677,3,7),(6599,3,8),(7947,3,9),(6199,3,10),(6501,3,11),(6891,3,12),(0x17c7c3,3,45),(0x77e8a,3,48),(0x70131,3,51),(0x4d5be,3,52),(3123,4,4),(6156,4,5),(7853,4,6),(7374,4,7),(7678,4,8),(7078,4,9),(5888,4,10),(7828,4,11),(6392,4,12),(3862,5,5),(6380,5,6),(7810,5,7),(6664,5,8),(7426,5,9),(7628,5,10),(5596,5,11),(7236,5,12),(3552,6,6),(6118,6,7),(6885,6,8),(6459,6,9),(6803,6,10),(7555,6,11),(6761,6,12),(0x2ee37,6,29),(0xf7409,6,50),(2966,7,7),(5835,7,8),(6893,7,9),(7008,7,10),(6512,7,11),(7183,7,12),(3336,8,8),(6421,8,9),(6473,8,10),(7704,8,11),(6799,8,12),(3553,9,9),(7654,9,10),(5942,9,11),(7352,9,12),(0x12f3fd,9,51),(3091,10,10),(6610,10,11),(7129,10,12),(0x3d707,10,22),(0x18d15,10,29),(0x7ec3b,10,36),(0xa0ccf,10,47),(0x61e66,10,48),(0x2b7b9,10,50),(0x13ccab,10,51),(0x1ae150,10,54),(4139,11,11),(6191,11,12),(3664,12,12),(0x3af11,12,24),(13225,12,32),(0xbe6c6,12,45),(0x507f18,12,46),(0x5f9e2e,12,50),(0x1d5be8,12,51),(0x807eec,12,53),(0x33968,14,29),(0xacc62,14,36),(0x26700,14,51),(0x29424,22,45),(0x2b495,22,46),(0x51c84,22,51),(0x218df,24,44),(0x2afba,24,47),(0x77ad4,24,51),(42599,24,52),(0x2d6dd,24,54),(80502,29,32),(346,29,33),(0x362b9,29,45),(0x6e52e,29,46),(0x54526,29,53),(0x5fe23,29,54),(0xc5de5,32,36),(4604,32,39),(46093,32,47),(0x27bd1,32,50),(0x66955,32,52),(8536,33,36),(85004,33,50),(0xa91b4,35,46),(52326,36,50),(0x838ea,36,54),(32906,40,45),(14897,40,46),(5570,40,49),(3787,40,50),(5378,40,53),(0xb2902,44,46),(0x13b718,45,47),(0xddcce,45,51),(79854,46,47),(0x225c3,46,48),(0x5886a,46,50),(91958,46,52),(0xc8e0e,46,54),(0xbdc88,48,50),(0x1aff4,49,51),(0x8f6a9,50,51),(0x1835a5,50,54),(0x5505e,51,53),(0x136e3b,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(641,![29,-21,-13,1,-12,-19,6,40,33,-10,26,-11,-6]),(715,![21,1,-24,40,39,1,-16,-22,-12,-19,27,-6,4]),(2335,![2,-11,-28,40,20,10,1,-8,-19,3,-7,10,-19]),(804,![40,-23,-10,-6,-9,1,-14,20,14,-20,11,1,-19]),(686,![8,5,5,20,-21,33,-19,15,-19,21,16,-40,16])]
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
theorem conclusion : AffineWireTree.Solves t5995 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5995

namespace W113Vega13.C00.N5999
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5999
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5999.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,49959,0x1011012000111,[.raw 2 0x1d77fd5 8 0x138020134020304]⟩,⟨2,0x51109,0x1011010200111,[.raw 2 0x1d77fd5 23 0x530052d052b021d0216041502140a0c0f110134020304]⟩,⟨2,63743,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b0205350534021d0217041602150a0c0a0f]⟩,⟨2,0x2803b,0x110101001112,[.raw 2 0x35ddf57 6 0x13702012d02]⟩,⟨2,9198,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13802012b02]⟩,⟨2,56362,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b0219364b354b2f192e012a0428322414160a141e0e01af15]⟩,⟨2,31751,0x1101001010021,[.raw 2 0x177ddfd 29 0x12f0205360534018733142b012a6e240a1f141d0c180a17141401a017]⟩,⟨2,0x2ccab,0x1001120111100,[.raw 2 0x1f5f55f 26 0x12a01290128012701261421141a461801af1101370135012d06]⟩,⟨2,2974,0x110020000111,[.raw 2 0x35fffd5 17 0x130020535052f02200218041702140a0d]⟩,⟨2,0x1a06b,0x101101010021,[.raw 2 0x375ddfd 12 0x1360134012e060133020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5999.length) := [(12776,0,0),(22602,0,1),(22506,0,2),(22109,0,3),(22837,0,4),(22305,0,5),(23014,0,6),(22795,0,7),(23527,0,8),(21357,0,9),(23964,0,10),(22915,0,11),(22703,0,12),(81554,0,29),(0x33e144,0,53),(12150,1,1),(23329,1,2),(21436,1,3),(22160,1,4),(23590,1,5),(22614,1,6),(22344,1,7),(22282,1,8),(22982,1,9),(23114,1,10),(22511,1,11),(23014,1,12),(11904,2,2),(23182,2,3),(22730,2,4),(23592,2,5),(22360,2,6),(22539,2,7),(22906,2,8),(22626,2,9),(22957,2,10),(21957,2,11),(23894,2,12),(12747,3,3),(23360,3,4),(22662,3,5),(22793,3,6),(23741,3,7),(23004,3,8),(22854,3,9),(22916,3,10),(22014,3,11),(23376,3,12),(0x991ae,3,24),(0x25dba9,3,45),(12368,4,4),(22946,4,5),(22895,4,6),(21547,4,7),(24282,4,8),(23410,4,9),(22732,4,10),(22448,4,11),(22128,4,12),(12040,5,5),(22039,5,6),(22147,5,7),(22506,5,8),(22772,5,9),(23182,5,10),(22216,5,11),(22736,5,12),(11830,6,6),(23253,6,7),(22981,6,8),(23437,6,9),(22958,6,10),(22787,6,11),(22631,6,12),(0x2da2c,6,53),(12400,7,7),(21597,7,8),(22547,7,9),(23268,7,10),(22956,7,11),(22963,7,12),(12417,8,8),(22826,8,9),(22156,8,10),(22812,8,11),(23592,8,12),(12294,9,9),(22570,9,10),(22516,9,11),(22038,9,12),(12561,10,10),(21281,10,11),(21880,10,12),(0xdc7ce,10,46),(12561,11,11),(22752,11,12),(12808,12,12),(0x6ab3d3,12,43),(0x357353,12,45),(0x6624c2,12,46),(0xe038c,12,47),(0x408109,12,48),(0x236073,12,51),(0x524b78,12,55),(0x32774b,12,56),(93623,18,24),(42040,20,24),(73043,20,56),(0x29d25,22,22),(0x5fd0a,22,45),(0x32d3a,22,47),(0x59ac7,22,48),(0x1b7a6,23,45),(42038,24,24),(8104,24,29),(0x1ad316,24,36),(0x91eb8,24,43),(0xafdb6,24,47),(0x77016,24,51),(0x3bfe4,24,52),(4708,24,54),(29137,29,43),(0x102f83,29,45),(0x60af3,29,46),(0x4a9b7,29,48),(0x385f4,29,51),(0x23833,29,54),(0x1cd632,32,36),(0x310af,32,46),(33803,32,50),(75150,32,51),(99952,33,52),(54663,33,53),(0xc1253,33,54),(0xa0641,36,43),(0x205ac3,36,45),(0x4fd4b,36,48),(0x6044b,36,50),(0x32ebed,36,54),(0x5b2fc4,36,56),(7019,38,50),(12168,40,50),(0x3a179,43,52),(0x1f0277,43,53),(0xdba7f,45,45),(0x140273,45,46),(0x5405e,45,54),(0x166955,45,56),(0x68b01,46,52),(0x104cf2,46,53),(0xc6a51,46,54),(0x52249,47,47),(0x12288d,47,56),(48035,48,50),(0x190af7,48,51),(17321,48,53),(0x247a5,48,54),(33746,48,56),(0x50084,50,52),(0x444bd,50,54),(0x1987d,51,54),(0x2bc558,51,56),(0x5b2ac,52,52),(0x3636e,53,55),(0x199fcc,53,56),(0xd8687,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(465,![21,-40,-19,37,7,-30,16,30,6,-8,10,3,-9]),(559,![40,1,21,4,5,6,-11,-14,28,-36,14,-19,36]),(692,![2,1,2,7,31,15,3,-18,5,19,37,-40,-36]),(1773,![4,16,-1,-19,-9,-29,40,7,15,32,3,-24,26]),(38,![17,17,2,-11,-37,5,-1,30,-40,-15,36,-12,-9]),(443,![35,3,-22,-40,7,-10,6,-15,10,-7,2,25,-26])]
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
theorem conclusion : AffineWireTree.Solves t5999 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5999

namespace W113Vega13.C00.N6000
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6000.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x18c32a37a454cc,0x1011010200111,[.raw 2 0x1d77fd5 23 0x530052d052b021d0216041502140a0c0f110138020604]⟩,⟨2,0xed43340af1b64,0x1211011000111,[.raw 2 0x1d75fd5 22 0x12a01290128012701261421141a460e01af11013802]⟩,⟨2,0x2bf2e9fac2218,0x110021000111,[.raw 2 0x35fdfd5 25 0x13002060405380535052d021d0418021702140a0c0a030f13]⟩,⟨2,0x13be9b22c5955c,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b0219364b354b2f192e012a0428322414160a141e0e01af15]⟩,⟨2,0x449b3d1c37da4,0x1211010000111,[.raw 2 0x1d77fd5 27 0x53805360a30052f052d02180214060e0a0c0a0a14150138020604]⟩,⟨2,0x92c3db5c9f2d4,0x100101211000,[.raw 2 0x37ddd7f 23 0x1380206040530052d052b021d0216041502140a0c0f11]⟩,⟨2,0xde1d574767a8,0x200100111000,[.raw 2 0x3fdf57f 22 0x13802012a01290128012701261421141a460e01af11]⟩,⟨2,0x2f1f106f0c6c8,0x1001020111001,[.raw 2 0x1f7f57d 23 0x12d02030405372335012a0a240821021d0c1814022311]⟩,⟨2,0x1421ad9ea04488,0x110101001112,[.raw 2 0x35ddf57 6 0x13702012d02]⟩,⟨2,0x4878816fe0380,0x110101021110,[.raw 2 0x35ddf57 17 0x535052f04210220021802140a0d012d02]⟩,⟨2,0x7d2e9ea8464ec,0x1001010120001,[.raw 2 0x1f777fd 17 0x12d020535052f04210220021802140a0d]⟩,⟨2,0x31b133c3928c0,0x1101001010021,[.raw 2 0x177ddfd 29 0x12f0219380a3701aa33022a782406210a1f181d18180a17141401c317]⟩,⟨2,0x1243cd21d2f26c,0x1001120111000,[.raw 2 0x1f5f57f 25 0x5380535052d021d0418021702140a0c0a030f130130020604]⟩,⟨2,0xc4ed6adb2abd4,0x1001120111100,[.raw 2 0x1f5f55f 26 0x12a01290128012701261421141a461801af1101370135012d06]⟩,⟨2,0x6d6a1fd5109d0,0x101101010021,[.raw 2 0x375ddfd 12 0x1360134012e060133020c04]⟩,⟨2,0xd6db002b6af08,0x1100101010021,[.raw 2 0x17dddfd 10 0x12f0224040133020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6000.length) := [(0xc76951c093fe0c,0,53),(0x30d2260fd7400f0,2,12),(0xc36a44285e7ed8,2,20),(0x3825df1785a530,2,51),(0xbc51c28101645c,2,53),(0x823cd67fd7d830,2,56),(0xa9f828c6cf1660,3,45),(0x1da5d505976510,9,46),(0x19f8c8f6a8ba20,10,22),(0x8151ff40de0900,10,33),(0xce3c122ac960c0,10,45),(0x785dd967786088,10,46),(0x91f628c5bce7bc,10,51),(0x3deb6c8b8b04cc,10,55),(0x48a4a4b44d33c0,12,22),(0x77d32335562478,12,24),(0xdee6e4487d1868,12,33),(0x1c7aa5c66d8578a,12,45),(0x25a09ee30b64034,12,46),(0x38b9e99af2ca30,12,48),(0x8d7f4ffe3ba78,12,50),(0xd0e5a04fd5de7c,12,51),(0xb26d97a0019ffc,12,54),(0x2bd4aa13b800ac,14,53),(0x130d69e6b13350,17,47),(0x8aa8785b58ef0,18,24),(0x2d87cdc5b0150,20,24),(0x2a0cf842f8914,20,45),(0x5cf0e7f61b858,21,29),(0xdf323ca9edbdc,21,50),(0xce02bae543500,21,51),(0xb8617bd4e6220,21,53),(0x8d7f48e4be0b0,22,22),(0x53b9323e7decae,22,45),(0x23ca7bbf68be78,22,48),(0x1df4e4c9f2afd8,22,50),(0x81eda6cdeea0,22,51),(0x186f447f78a548,23,29),(0xabbcda9989daa,23,45),(0x2abbcac92ac10,24,24),(0x56f866c0973e8,24,29),(0x6f65fcd71869c0,24,36),(0x1f6acfde47dba4,24,52),(0x2e633a2cbae8b4,24,56),(0x1025fe0e26c250,29,29),(0x4718d25dbad44a,29,45),(0x273dec4a36211c,29,46),(0x1999bbc9c0f20,32,33),(0x927cdce562d618,32,36),(0xd6689df4036c0,32,52),(0x1413bb1147d2ec,32,55),(0x7e1b614e57e6c8,32,56),(0xc035394ed7f00,33,36),(0x325c59a0efbf40,33,54),(0xb6663eb95629fc,36,54),(0x3ac5fa13eb4a,38,46),(0x14ed60adc7b7c,39,46),(0x67f966b5b74a,40,46),(0x5928a955b6823c,43,47),(0x40514762ab5b4a,45,45),(0xa0f1bdefbf9394,45,46),(0x49cef18bc6cfb,45,53),(0x57d668b784e0b5,45,56),(0xb60f1c6ba6fde,46,54),(0x51519a87627dec,46,56),(0x3394a91a413c38,47,47),(0x19217644232df6,47,48),(0x26a093fd9e2a70,47,50),(0x856992450aa02,47,52),(0xb9b1ba86a1cf0,47,56),(0x3a1e39b390caf0,50,54),(0x21d0efa70ed81c,51,54),(0x2479a601820ac4,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x864e7952c6660,![3,1,1,2,0,-2,-4,-1,2,-2,0,1,4]),(0x17dd9c8953a0,![21,-33,-21,31,-7,-31,0,40,1,-19,-2,27,-6])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t6000 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6000

namespace W113Vega13.C00.N6001
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6001.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x5d3f678576331c,0x1011010200111,[.raw 2 0x1d77fd5 29 0x1e370a300a2b012a0a240821061d021812160815140c37170134020304]⟩,⟨2,0x17ad63b801c8f8,0x1011010201110,[.raw 2 0x1d77f57 25 0x53705350532052f052e042008160614021119130134020004]⟩,⟨2,0x1f5065dc65b060,0x100101211000,[.raw 2 0x37ddd7f 29 0x1340203041e370a300a2b012a0a240821061d021812160815140c3717]⟩,⟨2,0xe8afdd9e12d86,0x1001010121000,[.raw 2 0x1f7777f 27 0x1370203041e370530052f012a142418210220041d021514022d15]⟩,⟨2,0x3db0920051ab72,0x1001010121100,[.raw 2 0x1f7775f 27 0x137020302020605350534052f052d14240421041d02160a0a1413]⟩,⟨2,0x32cce86c720924,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b0219364b354b2f192e012a0428322414160a141e0e01af15]⟩,⟨2,0x7e335f68c091a,0x110020000111,[.raw 2 0x35fffd5 17 0x130020535052f02200218041702140a0d]⟩,⟨2,0xc5d7e6e8b9dac,0x210010000111,[.raw 2 0x3df7fd5 17 0x130020535052f02200218021404120a0d]⟩,⟨2,0x41b4a9392e15a,0x211010000111,[.raw 2 0x3d77fd5 12 0x1300209040134020c020306]⟩,⟨2,0xea78bc9cd65a4,0x1211010000111,[.raw 2 0x1d77fd5 25 0x5370a360a30052f052d0214020f060e0a0c19130134020304]⟩,⟨2,0x2737ff6693cf02,0x110121000111,[.raw 2 0x35ddfd5 36 0x1e13401fa3001e12e092a012603f4245a2101b41f01b41b5a15500f08fe170137020304]⟩,⟨2,0x1191ee879c0438,0x110101020011,[.raw 2 0x35ddff5 27 0x5350534052f052d14240421041d02160a0a141301370203020206]⟩,⟨2,0x1bfb1278f1bf94,0x110101020111,[.raw 2 0x35ddfd5 27 0x1e370530052f012a142418210220041d021514022d150137020304]⟩,⟨2,0x1b5bb32533c9c6,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013702]⟩,⟨2,0x125b5f8899622c,0x1001010120000,[.raw 2 0x1f777ff 20 0x13702012a01290128012701265a21141a01af0f]⟩,⟨2,0x22461ca6372b4,0x1001120110100,[.raw 2 0x1f5f5df 23 0x1e37012a0a240821021d0c181402230f01350203020006]⟩,⟨2,0x322021970038e2,0x1001120111100,[.raw 2 0x1f5f55f 24 0x12a01290128012701261421141a461801af110135020004]⟩,⟨2,0x2a9af2c382ca3a,0x1201101111000,[.raw 2 0x1f5d57f 17 0x535052f02200218021404120a0d013002]⟩,⟨2,0x58a174dc7c578,0x11010201110,[.raw 2 0x3d77f57 12 0x1330209040134020c020006]⟩,⟨2,0x28fe093c26c012,0x101101010021,[.raw 2 0x375ddfd 12 0x1360134012e060133020c04]⟩,⟨2,0x81b3281f734ca,0x1100101010021,[.raw 2 0x17dddfd 10 0x12f0224040133020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6001.length) := [(0x252cc27a8759f4,0,29),(0x2245ea7b9630ca,0,40),(0x145ae3d964f0c9a,0,53),(0x2839d597455730,2,39),(0x4994e530cca240c,2,50),(0x3144ae0cce7ffe,3,40),(0x42dd23f51d31474,3,48),(0xc3e9330251ec70,6,52),(0x3023e7c8ebed4,12,20),(0x159aa696d1fe24,12,24),(0x2953edc2a3b7d60,12,26),(0x2dac69a0a7d3578,12,33),(0x7590bab9e8d6c,12,42),(0x303a5008b2dd2b4,12,54),(0x2e39a3930046250,14,36),(0x2ead0d59abd708,14,47),(0x1a2d366ebcecd8,14,50),(0x106123154f39488,14,53),(0x21ff4a0f77871c,17,17),(0xbc2b5a70c0b360,17,36),(0x1e5935c80db446,17,43),(0x61b1ad8b519888,17,47),(0x375ab4dd2acb4a,17,52),(0x10f8210b23008,18,18),(0xee18f76214498,18,23),(0x4f21c089da35b8,20,21),(0x1b11a7e75af7b4,21,21),(0xa457f0e1bbaec,21,22),(0x38d2f368516d80,21,29),(0x2e2a12955e14f6,21,47),(0x2545b3ef9bd5d0,21,55),(0x692216417ec164,22,22),(0xa578add590ac94,22,33),(0x9d8622c41c3abc,22,36),(0x780b9347ccc794,22,47),(0xdaa99ce7f31700,22,48),(0xbcbedff255c744,22,55),(0x1252c7ebe52e4f2,23,55),(0x1f8e7ffdea35438,24,36),(0x50112f8f97e72,24,39),(0xcbb294f309d88,24,43),(0x1ad8b8bd69d5ca,24,50),(0xa1a64b44613da2,24,52),(0x951ab406f91a5e,24,55),(0x1c3c15f1a73dc0,25,54),(0x505b15f5be3e74,26,55),(0x6b4a5dc3e4844c,29,29),(0x36e29a58be36fc,29,33),(0x2d3541f739a60,32,33),(0x2b737ac16e57230,32,36),(0x29630e3331e5a2,32,43),(0x35bd5fa84cd8f8,32,47),(0x3f39f92b5f529c,32,51),(0x77ad90fee067bc,32,52),(0xd6a096469440c,33,33),(0x14da718006f0f14,33,36),(0x879819769bcc7e,33,51),(0x7660ca25b78b82,33,54),(0x1d2d24b1c22a138,36,54),(0x5a176559cc517,40,46),(0x819475c017d418,45,47),(0x8d53bfddd7e073,45,49),(0x77af916b670a6f,45,55),(0x51946af221bd6,46,55),(0x1131dfd810f5dab,47,47),(0x7860cbcf698dd,47,54),(0xb7625e57abd3a6,51,54),(0x9a7afe4b7b0269,52,54),(0x4d6a460748d023,53,54),(0x218c3ab92a4d663,54,55)]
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
theorem conclusion : AffineWireTree.Solves t6001 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6001

namespace W113Vega13.C00.N6004
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6004
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6004.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xa5771bb173b0740ea,0x110101021001,[.raw 2 0x35ddf7d 23 0x137020536053305300a2f052b021d0418021502140a13]⟩,⟨2,0x42324049cbe9f1aca,0x1011010200111,[.raw 2 0x1d77fd5 23 0x530052d052b021d0216041502140a0c0f110134020304]⟩,⟨2,0x2f7e1890c0c9e4588,0x101101210001,[.raw 2 0x375ddfd 14 0x1380134012d0209080133020c04]⟩,⟨2,0x71bc7e4c1b615eb06,0x100101211000,[.raw 2 0x37ddd7f 23 0x1340203040530052d052b021d0216041502140a0c0f11]⟩,⟨2,0x93941db7bb9246a8,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b020f371e350f2f142d0a24021f021d04160a1408120e0e3217]⟩,⟨2,0x753ad71ae4876bee6,0x111001020011,[.raw 2 0x357dff5 31 0x1310205372d3605320530192b5a240821061f061a24180a16040f320c7d1b]⟩,⟨2,0x363671d8999e5678c,0x110101001112,[.raw 2 0x35ddf57 6 0x13802012d02]⟩,⟨2,0x22ed3e08efd8df412,0x110101021110,[.raw 2 0x35ddf57 17 0x535052f04210220021802140a0d012d02]⟩,⟨2,0x138e76b6198656c06,0x1001120111100,[.raw 2 0x1f5f55f 26 0x12a01290128012701261421141a461801af1101380135012d06]⟩,⟨2,0x1f2d1d10ceb4abba4,0x1201100111100,[.raw 2 0x1f5f55f 14 0x12b020c02090601380135012d06]⟩,⟨2,0x3ad18a4b889ac3aae,0x1100101010021,[.raw 2 0x17dddfd 10 0x12f0224040133020904]⟩,⟨2,0x68e2ba3b82e341412,0x210010000111,[.raw 2 0x3df7fd5 17 0x130020535052f02200218021404120a0d]⟩,⟨2,0x2c075e0f67a9be554,0x110020000111,[.raw 2 0x35fffd5 23 0x13002193719360a330a2f02270a1d061a0e180e173c13]⟩,⟨2,0x2620ee8a3e8675190,0x1001010120001,[.raw 2 0x1f777fd 17 0x12d020535052f04210220021802140a0d]⟩,⟨2,0x2c03b44226396a90,0x10110101120,[.raw 2 0x3dd775f 19 0x1433052b1424021d021b02170414190f012f02]⟩,⟨2,0x171e9ac4998766936,0x10110121100,[.raw 2 0x3dd775f 42 0x6b93701963607e83303a93001962d0429012804d82401aa2001f01d04ec1801aa153c0f0b911b012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6004.length) := [(0x6ce5879e6340b2fe0,2,25),(0x1343fde106ac247fa,2,39),(0x40c452c2b157ff311a,2,53),(0x2b591feceea21349ae,10,55),(0x52c4c3bda8d1d3b40,12,22),(0x28451e162c9b25c0d8,12,33),(0x3f0ecbf7395267e64c,12,55),(0x20790cb95ec5785d9c,14,36),(0x129bc1906cb575fa4a,14,56),(0x601c29b0e01e26c46,16,43),(0x34be70b0ac9fa0a4,17,36),(0xd516d558851f329b0,17,43),(0x2cab43df70c0c28cc,17,47),(0x11437951f73009feb0,17,52),(0x4680b37c8a1436ac,18,29),(0x5d077e0c9d12115dc,18,43),(0x3d09ac6f38be17224,18,48),(0x6881c6c65bcbfabb0,18,54),(0xb2a780ed88690c192,19,47),(0x229520b47b7ba8291e,20,56),(0x61ec7004847097ba0,21,29),(0x167d6e6d68822238a,21,51),(0x725cc7bf0222621d0,22,22),(0x70c94edb6e1679f8,22,29),(0x259e6cafd13f60658,22,45),(0x4ca333b7e11f41650,22,48),(0x5d326ecc43efb75bc,23,29),(0xd238b0e47267aa5b2,23,54),(0xe858c86ae471b4d60,24,24),(0x5e8c551e43e2b8050,24,25),(0x5f62ddd7dfff510e,24,39),(0x756da14639868c0a2,24,46),(0x57461c5530b95d126,24,47),(0x1f35885bd2674dbdaa,24,56),(0x1730f23c5d1f8adc0,25,29),(0x723fd208dd5b0858c,25,48),(0x15c96798b352e9f40,25,52),(0x11411e37fef73e7ac6,26,47),(0x11f4b31436d0b8734a,26,48),(0x8d7a0c90ccfa72ecc,27,52),(0x15855fd1a1e8510544,27,54),(0x1781d10adccb3ede4,28,29),(0x11d91727ef688f328a,29,44),(0x153c9a2d8cf9b1bee,29,51),(0x3315e18e991d58a326,29,56),(0xc5424f8bdd04dbafa,31,43),(0x14328ab438a396b5c,31,47),(0x226864973fdcd74798,31,48),(0x3024edae72ffbbbff8,32,36),(0x80f52fb92fbf605b0,32,52),(0x2619277ab20e3088,32,53),(0x11c2111e159c625660,32,56),(0xcd367cf61bf7fa0e8,33,47),(0x73c5239e541703ff0,33,52),(0x5cdc60ba8c34c2b72,33,53),(0xbb3c335e1475016b8,34,55),(0x27babc2e2534b3aa8,38,56),(0xabb061a030ebe635,40,45),(0x77138d9dba5bb33a,40,48),(0x9871053393f1c4aa,40,55),(0x17a76c7d24b0e4624,42,46),(0x9c4b54f26a64b1dc,42,51),(0xcc7b2634d6674ee4,42,54),(0xa210f080fa9bc287f,43,43),(0x341bc46f79c78c261,43,50),(0x11c48168542bceed04,45,54),(0x1ae53a2c317499f523,45,55),(0x2076245793c9b6a63d,46,52),(0xb078dfddc794762f8,47,47),(0xd8f4edce2e596b28,48,51),(0x4434494f02979263f,48,53),(0x9005328f098479754,48,54),(0x1669752103be2391e1,48,55),(0x16d978f3900b465030,50,55),(0x82219d6bb73e33ca,52,52),(0x1cb0d764c25c2f7b4b,55,55)]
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
theorem conclusion : AffineWireTree.Solves t6004 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6004

namespace W113Vega13.C00.N6005
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6005
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6005.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x144231728abd1c,0x110101021001,[.raw 2 0x35ddf7d 23 0x137020536053305300a2f052b021d0418021502140a13]⟩,⟨2,0x900f9a0e1e0d4,0x101101210001,[.raw 2 0x375ddfd 12 0x13402090200060133020c04]⟩,⟨2,0xb0f59badc62b4,0x1001010121100,[.raw 2 0x1f7775f 29 0x138020302020605370a3605340530052f142404210a1d041602101e15]⟩,⟨2,0x27a99bcbb2bee0,0x1011010200111,[.raw 2 0x1d77fd5 29 0x1e380a300a2b012a0a240821061d021812160815140c37170134020304]⟩,⟨2,0x1f63c413261e58,0x100101211000,[.raw 2 0x37ddd7f 29 0x1340203041e380a300a2b012a0a240821061d021812160815140c3717]⟩,⟨2,0x315bf87add694,0x1211010000111,[.raw 2 0x1d77fd5 12 0x130020c0209060134020304]⟩,⟨2,0x39727a60df05c,0x110101021101,[.raw 2 0x35ddf5d 10 0x1370202040138020104]⟩,⟨2,0x938686143592c,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b020f371e350f2f142d0a24021f021d04160a1408120e0e3217]⟩,⟨2,0x8b5f69037b018,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xc16e3cd4f11bc,0x1001010120110,[.raw 2 0x1f777d7 23 0x536053305300a2f052b021d0418021502140a13013702]⟩,⟨2,0x2eca3a4ffa9b0,0x11010201110,[.raw 2 0x3d77f57 12 0x1330209040134020c020006]⟩,⟨2,0x4ecaa16b77100,0x110101020111,[.raw 2 0x35ddfd5 27 0x1e380530052f012a142418210220041d021514022d150138020304]⟩,⟨2,0x2544143b010d7c,0x110101020011,[.raw 2 0x35ddff5 29 0x5370a3605340530052f142404210a1d041602101e1501380203020206]⟩,⟨2,0x5c9f64964a374,0x1001010121000,[.raw 2 0x1f7777f 27 0x1380203041e380530052f012a142418210220041d021514022d15]⟩,⟨2,0x276c45b3e6ad30,0x110121000111,[.raw 2 0x35ddfd5 26 0x64366430072a032932244621461f321b1e180390130138020304]⟩,⟨2,0xc07367e558970,0x1201101110000,[.raw 2 0x1f5d5ff 27 0x64386434022a01290227281d1412321101c80c0293130130020304]⟩,⟨2,0xacf83a0eb8168,0x1101101010021,[.raw 2 0x175ddfd 19 0xa2f0a24011d011b0118011401120a0f013302]⟩,⟨2,0x4081161a95624,0x1201100111100,[.raw 2 0x1f5f55f 12 0x12b020c0209060135020004]⟩,⟨2,0x279b5f23a99fc0,0x1001120111000,[.raw 2 0x1f5f57f 25 0xa3805320a24021d02180217021402120a030f130130020604]⟩,⟨2,0xbebd138d368b0,0x210010000111,[.raw 2 0x3df7fd5 17 0x130020535052f02200218021404120a0d]⟩,⟨2,0x4481418690874,0x10010101120,[.raw 2 0x3df775f 19 0x133020a2f0a24011d011b0118011401120a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6005.length) := [(0xaeb040e84d194,0,38),(0xb48d70a5185ec,0,40),(0xe6d0010717b654,0,54),(0x2f8af20c177790,2,39),(0x501aa051f0620,3,40),(0x40283de6e08d50,3,48),(0x370961bb735098,12,22),(0x171dbe3e48ddd0,12,26),(0x1677a45e65aa140,12,33),(0x1910eefb9e1998,14,31),(0x406c10f07f619e,14,47),(0x2cb51526fcbe18,17,36),(0x18b9ad30258f0,17,39),(0x275fc1642b9948,17,43),(0x4e53c1e8430c50,17,52),(0x1d9748ab8c8a18,18,32),(0x80c22e364e744,18,50),(0x43063875b5198,18,52),(0x276129602be7d0,18,53),(0x48de4c88b2581c,18,55),(0x6748326a9f2cb0,18,56),(0x44c63ed78d3ec2,19,47),(0xf4a20c2e3f5d8,20,20),(0xf3efc5dee0400,20,21),(0x225de416e43f70,20,29),(0xef4484ee0aad0,20,33),(0x651cc572533db0,20,36),(0x3d2853030cdf90,21,29),(0x129cdab97aed18,21,36),(0x341c14591c4f48,22,22),(0x12fabf2dd3a0d0,22,33),(0x3532433d5d61e0,22,36),(0x7b3e1edc644ec0,22,45),(0xe34abaca9d7c,22,47),(0x7b007c793f9cf8,22,48),(0x25772146dc126c,22,54),(0x32e14b0f096320,22,56),(0x1bc2e5e4f83b20,24,24),(0x52129a8eaf9e8,24,26),(0x2f6be44790808c,24,43),(0x2b1543b1431388,24,47),(0x2202428616d964,24,52),(0x8c21277fb22074,24,56),(0x5c67d68fb5c5dc,26,47),(0x6db8507b2dab80,27,52),(0x506137a47a63e4,27,53),(0xfa02095cbe200,27,54),(0x17abfa29275430,29,29),(0xaf2ad2173dca48,29,55),(0x407e8b600436c,31,48),(0x3b041c275c1f20,31,50),(0x2c04211aec48,31,53),(0x15996e496d22dc,31,55),(0x11d88baec9b50c,31,56),(0xdb70a0f65b5700,32,36),(0x9366348e3d91b0,33,34),(0x202526baa67ec8,33,43),(0x2995ad1b7c8e2c,33,48),(0x34e2c5b1eed9a8,33,50),(0x122f664adc1170,33,55),(0x125350973d5fa0,36,38),(0x36d3427c9b944,36,39),(0x657a724a329f,42,47),(0x2c4c5f7c364d64,45,47),(0x2e47c3b7a94a7f,47,47)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t6005 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6005

namespace W113Vega13.C00.N6006
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6006.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x38ddf75d81a,0x1211010000111,[.raw 2 0x1d77fd5 12 0x130020c0209060134020304]⟩,⟨2,0x37e90afc3a,0x210010000111,[.raw 2 0x3df7fd5 17 0x130020535052f02200218021404120a0d]⟩,⟨2,0x730fef42e5a,0x1001010101120,[.raw 2 0x1f7775f 27 0x1370203040a360535053014240a2206210a1d021602120a0c1e15]⟩,⟨2,0x91fe8e2294,0x1011010201110,[.raw 2 0x1d77f57 19 0x536053205310416041402110f0d0134020004]⟩,⟨2,0x1385ba81e8e,0x1011010200110,[.raw 2 0x1d77fd7 12 0x137020a0401340203020006]⟩,⟨2,0x2b29508bafa,0x211010000111,[.raw 2 0x3d77fd5 12 0x1300209040134020c020306]⟩,⟨2,0xe17c33fa16,0x110101011021,[.raw 2 0x35ddd7d 21 0x53605320a240221041d021602120a030a11013702]⟩,⟨2,0x71bc3c7f052,0x100101211000,[.raw 2 0x37ddd7f 34 0x13402030428371e30282d012a1e2404210c20161d061826161015040f3c0c01871b]⟩,⟨2,0x79c7268868a,0x110101010021,[.raw 2 0x35dddfd 27 0xa360535053014240a2206210a1d021602120a0c1e150137020304]⟩,⟨2,0xfe68e91a1c,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b02143505320530052d061d0417041602140612080e1e0c2317]⟩,⟨2,0x292bc5a58da,0x110021000110,[.raw 2 0x35fdfd7 23 0x1350202040532052d0a24021d02180217021602120a11]⟩,⟨2,0x69901044c,0x1201101111000,[.raw 2 0x1f5d57f 17 0x535052f02200218021404120a0d013002]⟩,⟨2,0x16155e57fae,0x101101210001,[.raw 2 0x375ddfd 12 0x13402090200060133020c04]⟩,⟨2,0x9bab061c1c4,0x1001120111100,[.raw 2 0x1f5f55f 24 0x12a01290128012701261421141a461801af110135020004]⟩,⟨2,0x17b165fe138,0x110101021110,[.raw 2 0x35ddf57 17 0x535052f04210220021802140a0d012d02]⟩,⟨2,0x3754ee5e22,0x111021000011,[.raw 2 0x357dff5 31 0x12c021936053205300a2b32240621021f021a141806160212020f140c411b]⟩,⟨2,0x390b1490d32,0x111001020011,[.raw 2 0x357dff5 31 0x131021936053205300a2b32240621021f021a141806160212020f140c411b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6006.length) := [(0x469f97c8bae,0,40),(0x3979190a48a0,0,45),(0x11cec050573a,0,46),(0x7e17ef52c8,2,31),(0xb0ef2c948b4,2,53),(0xe42ea4a9e4,3,26),(0x15d4fdf86654,3,32),(0x7e9b763a4e,3,40),(0x2f5e912aefee,3,43),(0x5c2dc06279a2,3,45),(0x46de7a655b22,3,50),(0xa869b6c5ba2,9,54),(0x8c294a8483c,12,18),(0x14d0529c63c8,12,22),(0x1d268ca94aaa,12,24),(0x4318d0ae0d4,12,26),(0x42aab35c76a0,12,33),(0x16022ce535aa,12,47),(0x31ccba35434,14,22),(0x3c6aa9266650,14,36),(0x1256941349ec,14,47),(0xb73b86c34,14,48),(0x43d067a9094,14,50),(0x1d46f65b40e6,14,53),(0x4487a32fcc8,14,54),(0x1e2effc52b4,14,55),(0x8445010896,15,24),(0x3b39fdfbb64,17,32),(0x4691ab2a35e,17,43),(0xe53ba73e12,17,51),(0xce1471dcdd0,17,52),(0x7f8dac2b4d0,17,54),(0xd6cfa57f68,18,32),(0x57f738bc6a4,18,33),(0x379f9e8dcc8,18,45),(0x149b267c6778,18,47),(0xdc897891526,18,50),(0xa38d77903b4,18,54),(0x308e8eb91c8,20,22),(0x120eb1b960,20,29),(0x2b913665f74,22,22),(0x9410faf547a,22,55),(0x18a98a314ac,23,29),(0x34a3a466464,24,24),(0xce323085864,24,29),(0x4645b3d656,24,33),(0x673f16e0ed7e,24,36),(0x2da66b11f0,24,40),(0x17cc93c68a69,24,45),(0x108c1bacad7,24,46),(0xdf83aebdf8a,24,47),(0x4f9c9ee8ae1,24,50),(0x53bb4b65581,24,54),(0x11a1a10df6e0,29,29),(0x1103baf292ec,29,36),(0x13fa601b801e,29,54),(0x46361c01cdc,31,32),(0x4dc9491b4224,32,36),(0xa50cb3b870,33,33),(0x3c4d70af66f4,33,36),(0x453b5830970,33,43),(0x9410faf547a,33,47),(0xc734cee2886,33,48),(0x911dfb78d2a,33,50),(0x20404758b54,33,54)]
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
theorem conclusion : AffineWireTree.Solves t6006 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6006

namespace W113Vega13.C00.N6010
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6010
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6010.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,7415,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2f455,0x210010000111,[.raw 2 0x3df7fd5 32 0x1300201e13701af3601af2f01af2b0728102702261421461d14135a1204f117]⟩,⟨2,52910,0x110020000111,[.raw 2 0x35fffd5 26 0x1300264373236322e032702263224141e1e1d0a18321701e115]⟩,⟨2,0x2752f,0x1001010121100,[.raw 2 0x1f7775f 10 0x1370202040131022404]⟩,⟨2,48276,0x1201101111000,[.raw 2 0x1f5d57f 32 0x1e13701af3601af2f01af2b0728102702261421461d14135a1204f117013002]⟩,⟨2,83420,0x110101020111,[.raw 2 0x35ddfd5 30 0x18c3601a530192f032a3c210a204c1d141914180a15140f028917013702]⟩,⟨2,48190,0x210010001110,[.raw 2 0x3df7f57 32 0x1320201af3601af2f01e12d01af2b102a072802261421461d14135a1204f117]⟩,⟨2,92753,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,10353,0x110021000111,[.raw 2 0x35fdfd5 23 0x1360130012c060f37052c1424021d041802140212140f]⟩,⟨2,0x20a52,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,9623,0x110101001112,[.raw 2 0x35ddf57 6 0x13502012d02]⟩,⟨2,92929,0x11010101120,[.raw 2 0x3d7775f 10 0x133020904012f022404]⟩,⟨2,65725,0x1101101210001,[.raw 2 0x175ddfd 32 0x1af3601af2f01e12d01af2b102a072802261421461d14135a1204f117013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6010.length) := [(4693,0,0),(9475,0,1),(10865,0,2),(11883,0,3),(11647,0,4),(10503,0,5),(10589,0,6),(10393,0,7),(11180,0,8),(9611,0,9),(10317,0,10),(10242,0,11),(11487,0,12),(5088,1,1),(10626,1,2),(11522,1,3),(11206,1,4),(11038,1,5),(10656,1,6),(9936,1,7),(11545,1,8),(10740,1,9),(10215,1,10),(10093,1,11),(10329,1,12),(6024,2,2),(9789,2,3),(9630,2,4),(10665,2,5),(10086,2,6),(10910,2,7),(10260,2,8),(11319,2,9),(9709,2,10),(10667,2,11),(11375,2,12),(4843,3,3),(10153,3,4),(10030,3,5),(10971,3,6),(11192,3,7),(9319,3,8),(10553,3,9),(17475,3,10),(10516,3,11),(10896,3,12),(5226,4,4),(10183,4,5),(10928,4,6),(10992,4,7),(9751,4,8),(10268,4,9),(11458,4,10),(10651,4,11),(10515,4,12),(5387,5,5),(10661,5,6),(10476,5,7),(10650,5,8),(11272,5,9),(10571,5,10),(10530,5,11),(10268,5,12),(5429,6,6),(10466,6,7),(10665,6,8),(10612,6,9),(10768,6,10),(10149,6,11),(10589,6,12),(5341,7,7),(10637,7,8),(9982,7,9),(10303,7,10),(10463,7,11),(11334,7,12),(5131,8,8),(11506,8,9),(10985,8,10),(11022,8,11),(9622,8,12),(5892,9,9),(9818,9,10),(10123,9,11),(10232,9,12),(5477,10,10),(10523,10,11),(10108,10,12),(0x1d0b3e,10,53),(5899,11,11),(9582,11,12),(6411,12,12),(0x1e7561,12,29),(0x480c3,12,43),(0x210ba1,12,52),(0x18d35b,12,54),(16577,18,28),(46913,18,32),(0x3b338,18,45),(0x1cddb,18,54),(3455,20,32),(44966,20,48),(49816,22,35),(69056,22,36),(1703,22,40),(0x270e3,22,54),(0x40692,22,55),(8321,23,51),(17188,24,42),(0x96d8a,24,51),(0x314fc,27,51),(17081,29,29),(0x68c38,29,35),(0x6c2cd,29,36),(6693,29,40),(0x38d4d,29,44),(0x29690,29,47),(0x1d6ff,29,50),(0xa7ecf,32,36),(853,32,39),(0x2ccef,32,43),(75731,32,47),(0x29006,32,51),(0x419ae,32,55),(0x81701,33,36),(0x3f7f2,34,36),(0xff02a,34,54),(0x1ffd2f,35,52),(0xe13b9,35,53),(0x724f8,36,43),(0x194e17,36,45),(0xdd9e3,36,48),(0xe0339,36,49),(0x131c6e,36,51),(0x3e23b3,36,52),(0xb31e6,36,54),(0x47a57,37,52),(15334,39,43),(3635,39,45),(61298,39,48),(4930,39,52),(83372,39,54),(15571,42,51),(0x8aa88,43,51),(12690,43,54),(0xfdda7,44,51),(0xf4cf7,44,52),(0x29470,45,47),(0xf9745,45,51),(0x13a116,45,55),(0x3e374,47,48),(0xa8e4a,48,50),(0x75fac,48,51),(0x8a1d4,48,55),(0x133f1a,50,52),(0x7b312,50,54),(0x66dce,51,51),(0xe5f86,51,54),(0x1054e0,52,55),(0x93d04,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(420,![24,-7,-36,27,25,-14,8,9,-15,-40,24,-4,6]),(70847,![1,-2,4,0,-1,-2,-2,2,-2,-3,-2,2,4]),(117,![14,-24,40,-3,-10,-15,-18,22,-18,-26,-20,18,40]),(664,![40,29,-11,-40,-25,-10,1,15,-31,13,17,11,-9]),(613,![40,-4,-23,32,13,0,-1,3,-6,-24,-2,-6,-11]),(0x2f904,![0,1,1,1,1,2,-1,-4,-1,0,0,1,0]),(570,![8,-25,40,8,-14,-9,-10,12,3,-28,-27,26,15]),(563,![3,1,9,12,4,2,8,4,-8,8,-9,-36,40])]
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
theorem conclusion : AffineWireTree.Solves t6010 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6010

namespace W113Vega13.C00.N6012
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6012
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6012.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x5dbdc808edd9f5b0f58,0x210010001110,[.raw 2 0x3df7f57 28 0x1320232371936192f4b2d192b022a022901260a1d28120a1101af17]⟩,⟨2,0x6d4e1aadbaf13616b5c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13802012b020604]⟩,⟨2,0x2d1d4b7c77b75d570c6,0x110010001210,[.raw 2 0x35f7f77 12 0x1320201370136012d020908]⟩,⟨2,0x2d7486956a935a4caea,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020136020904]⟩,⟨2,0xca9290481e9e707db0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x10207503d87e4c7bafe,0x110101001112,[.raw 2 0x35ddf57 6 0x13502012d02]⟩,⟨2,0x33e3396c2a83321890,0x110101021110,[.raw 2 0x35ddf57 32 0x1a53601be32192f032746211e204c1d14191e180a140a10140d02bb19012d02]⟩,⟨2,0x204d483664b4cc3da18,0x110101000112,[.raw 2 0x35ddfd7 8 0x13702012d020304]⟩,⟨2,0x242b710476b1960a844,0x1001010120001,[.raw 2 0x1f777fd 32 0x12d0201a53601be32192f032746211e204c1d14191e180a140a10140d02bb19]⟩,⟨2,0x3312e9327796c47261c,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x50d3e84ae54f7dc540,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x22895fbb21442be5c16,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x8ddefd79763f818a5c,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013802]⟩,⟨2,0x2ad5b5315931196a794,0x1001010121100,[.raw 2 0x1f7775f 14 0x1360132012d0209080131022404]⟩,⟨2,0xf0e9bbd45e53875fa2,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013702]⟩,⟨2,0x29fa27e6cc2387bd80c,0x1101001010021,[.raw 2 0x177ddfd 19 0x12f021433052b1424021d021b02170414190f]⟩,⟨2,0x1f9789690602197f3b0,0x110101020011,[.raw 2 0x35ddff5 14 0x13102240401360132012d020908]⟩,⟨2,0x19fa4a5fe57ac57e29a,0x10010201110,[.raw 2 0x3df7f57 28 0x1330232371936192f4b2d192b022a022901260a1d28120a1101af17]⟩,⟨2,0x26b3462ef7e4f2f4cb4,0x10010101120,[.raw 2 0x3df775f 19 0x133020a2f0a24011d011b0118011401120a0f]⟩,⟨2,0xd6acc99923c0ae0796,0x10110101120,[.raw 2 0x3dd775f 19 0x1433052b1424021d021b02170414190f012f02]⟩,⟨2,0x1169f489872e7aa767c,0x10110121100,[.raw 2 0x3dd775f 23 0x53805330532052d0a240420021d021802170a13012f02]⟩,⟨2,0x424dff4e2c97b5abf0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6012.length) := [(0x1cc59f2224471ac2fa,0,40),(0x60c73234f38db8d0908,3,32),(0x1db8a161633da80a2b4,3,38),(0x4ece6c427df54ea296a,3,40),(0x85e4b9c681651405510,10,29),(0xadeb54f083cf5538d24,12,33),(0xdd16f2c31f1bd0df70e,12,43),(0x3ee08eb1a5c1bfe0e6c,14,36),(0x58fa7e342c80f55999a,15,43),(0x48a9cc71e054b10cda2,16,55),(0x889d57d59b60a46fa9c,17,54),(0x41cb4a6b2ebb7898574,18,32),(0xfe84e32d038dba9120a,18,56),(0xb15f125d0e3c8fee624,19,47),(0x5644ef8dfe3598fa34a,19,54),(0x61e57a3b02b5dc8c7ee,19,56),(0x6254284746be57f4a56,20,45),(0x5b2b06d20ec022cad1e,20,55),(0xb12336f6e50d222240e,20,56),(0x260e60f2c277a443eec,21,29),(0xb856b1939d382961794,21,36),(0x2b8f9764b8a24490244,21,50),(0x9c502027c42d37e1e9e,21,51),(0xb28a34e0c64ecce550,23,40),(0x6455c8b18cdbaf8b258,23,51),(0xb030381d0640fae0b42,23,56),(0xe7274f3754b1ad7436,24,39),(0x215a7a53a70463d3538,24,45),(0x2dd483f50a5e80a6112,24,54),(0x31055e8aac799ffd342,25,46),(0x77ffebd3396501310ca,25,51),(0x39b7c025e07f5ce023e,26,45),(0x3a944fd9386e38a7586,26,50),(0x5cb0714954f6f93bd32,26,51),(0x5b4540a0b401efd8faa,26,54),(0xa5878d19524bc58b66e,26,56),(0x73ed8377b4e6bb40ac,27,39),(0x8028b689d99347436c8,28,36),(0x149738f414f75b2c67e,28,51),(0x57f80df4cd4dc5f5f4,28,56),(0x1cbc3f0ac90deb0de50,29,29),(0xf51b59558debe99904,29,32),(0x29a91d747e30952c4,29,40),(0x4eb786e23ce6fdce40,29,41),(0x2575d2c35548cffada4,29,45),(0x3d66f6d84a24b360690,29,49),(0x6ee82ca41fd4e3e254a,29,55),(0x11523d9e158388be9a78,30,51),(0x74dde62a9b6a9247b84,30,54),(0x12bb0fec324b43c20012,31,56),(0x3059e80e668934d8c68,32,33),(0x1bd8bf7458940148ab8c,32,36),(0xaadcafb3bb865333ed4,32,50),(0x103e1609816910e49c84,33,36),(0x3b47e48e3c671cf054,33,45),(0x7fe65ec0d6e034c998e,33,50),(0x1d491c76f41db922c94,36,49),(0xda7e1a75ba720e1cf5,38,51),(0x5f690846bc70c37cb4,39,46),(0xabdbee22c56bd0e53d,39,54),(0x114472088932ecc99fc,39,55),(0x13c995ab8d4a78daf28,40,46),(0x13f964a61a6a90a9d1e,40,51),(0x6f2c4c08888ca52a94,40,52),(0x916d6b90cfa6843f0a,40,53),(0x2abd92565744bf80ca,41,51),(0x6ca48462a82ed4ea22,41,54),(0xec18ad6150dcc9f0a7c,43,54),(0x9260f434934352c1477,47,47),(0x32d2a372b1eef2c6f71f,48,52)]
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
theorem conclusion : AffineWireTree.Solves t6012 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6012

namespace W113Vega13.C00.N6013
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6013
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6013.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x37c004105df954726,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020138020c020906]⟩,⟨2,0x26918d9356ab35ff2,0x110020000111,[.raw 2 0x35fffd5 28 0x130023238193619334b2e0228022701260a1d141814170a14019617]⟩,⟨2,0x16859ff4e737cdaa6,0x1210010000111,[.raw 2 0x1df7fd5 10 0x130020c040138020904]⟩,⟨2,0x145611539f5341300,0x1010010201110,[.raw 2 0x1df7f57 14 0x133020c0401380137012d020908]⟩,⟨2,0x1a2bbb289f9532e6a,0x110101000112,[.raw 2 0x35ddfd7 10 0x1370201380134012d06]⟩,⟨2,0x1d09e7cd85cb7162a,0x110101000211,[.raw 2 0x35ddff5 12 0x1370201360132012d020908]⟩,⟨2,0x3455d07de486629f8,0x100101211000,[.raw 2 0x37ddd7f 21 0x1380205370530052f0a2d02200216021504140f11]⟩,⟨2,0x4274b1a0995951e12,0x1011010200111,[.raw 2 0x1d77fd5 21 0x5370530052f0a2d02200216021504140f11013802]⟩,⟨2,0x8a7e2da81572ab5e,0x101101210001,[.raw 2 0x375ddfd 14 0x1380137012d0209080133020c04]⟩,⟨2,0x134fad5db52b17b3e,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x1091eb01aed52b856,0x110101001112,[.raw 2 0x35ddf57 6 0x13502012d02]⟩,⟨2,0x481000939bf2e115c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x497936adbb79688e2,0x1001010121100,[.raw 2 0x1f7775f 14 0x1360132012d0209080131022404]⟩,⟨2,0x166f4b1caa9f72f88,0x1101001010021,[.raw 2 0x177ddfd 19 0x12f021433052b1424021d021b02170414190f]⟩,⟨2,0x1ef13b18be9d99f6,0x110100121100,[.raw 2 0x35df75f 8 0x12b020a04012e02]⟩,⟨2,0x1b65248482970f354,0x10110101120,[.raw 2 0x3dd775f 19 0x1433052b1424021d021b02170414190f012f02]⟩,⟨2,0x22a182fa1a953d0,0x10010101120,[.raw 2 0x3df775f 19 0x133020a2f0a24011d011b0118011401120a0f]⟩,⟨2,0x1988d91aea9698c14,0x111001020011,[.raw 2 0x357dff5 23 0x1310214360f320f2d2824021f021a02190a18040f3213]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6013.length) := [(0x4c6c8583c64f236e,10,46),(0x1c0bba3ca843573dd4,12,26),(0x251d34009c980eb16c,12,33),(0x11e27d98b0af729592,12,47),(0x37485ba97eef2aaec,13,50),(0xba722204561dc83e0,14,36),(0x25b4a713e95a1cdb2,14,46),(0xa9599a1ab20441f00,14,50),(0x4057bfa0d3a50267c,15,45),(0xa2e3bdccef25c6ae,16,45),(0x274b9115b6ff64292,16,48),(0x72fca3686fd1ad900,16,52),(0x8d02519a41a50714,16,54),(0xcf0c7f778c79591ae,20,45),(0x1c6403abe44259dd4,20,54),(0x875f9582787ff203e,20,55),(0x2f679208e8fe372d0,21,29),(0x8415dc63fc12aced4,21,36),(0x5b27274468ef91c26,21,46),(0x445e4670544bc6c3e,21,51),(0x43425d9e266ab461c,22,29),(0xd5e8acd58b858cf8a,22,36),(0x2985a9c002b3b4824,22,45),(0x16743fb04dcf4b7cdc,22,51),(0xa85a02885381cea24,22,52),(0x531f1befa7dba85c,23,40),(0x6a4beda9f32fa64bc,23,45),(0x13d3ffb3642101a88,24,39),(0x3b7224ddfce0cc2da,24,45),(0x7cf349455ee26cbd4,24,51),(0x9df6938702ad67aca,24,54),(0x2a2b041905ddcf9fe,26,45),(0x8154129acdcc7f072,26,50),(0x5283530755509e7ca,26,51),(0x2f672e3cb8f094b92,27,51),(0x6dd25ff591aaed16c,28,36),(0xa263703359a149fbc,28,56),(0x5ffe00d4293c9ac6c,29,29),(0x6fb5cd6fe4901398,29,40),(0x64011706efb635d3a,29,47),(0x19f803a7d643c0838,29,49),(0xbab9d1ec933ee0ccc,29,51),(0xd283234a6b07ce2b2,29,52),(0x6b3ddb10948919066,29,54),(0x129249adcd271c80,31,40),(0x445fc52c33be5dbe2,31,50),(0x132ce3823ce9c04b82,32,36),(0xd47932a6d968d75a,32,47),(0x7e635eb4a3d420e32,32,56),(0x12e20cb5660f5ee6b6,33,36),(0x44db149723484597a,33,50),(0x74c551157d7ec6c36,33,51),(0x142b831d8edb73c4,33,52),(0x2f4e33b8402359ab,36,38),(0x949007435cab03c2,36,40),(0x10c2903f7942e881d2,36,48),(0x232e5e1d3cc9631f41,36,52),(0xeed04b6453af7a52,38,50),(0xe1ad0382f5a50419,38,51),(0x898948fcfbd43db4,39,50),(0x158d72c03ef24eaf9,39,54),(0x2881431c05a9900d7,39,55),(0x75bd78cc8ef126f4,40,46),(0x3f08aee36a5dfc48,40,48),(0x18a9b2108210adf86,40,52),(0xc3398acdb26c6e2f,40,55),(0x59065e47a2dd9b25,41,52),(0x78f959e2a2ea1ebf,42,54),(0xaeb9eb9cd4f5d41f0,43,43),(0x4c384acbdddb2abd5,43,54),(0x4f8358bf8eaddbe1c,46,46),(0xa4377e4195c0ec053,47,47),(0x51c1b459a498acde7,47,52),(0x6423673f2bbac0b9d,51,51)]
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
theorem conclusion : AffineWireTree.Solves t6013 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6013

namespace W113Vega13.C00.N6016
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6016
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6016.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2d8161d243cf74b4176,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13802012b020604]⟩,⟨2,0x14f281a4e5e4191a80e,0x110020001110,[.raw 2 0x35fff57 30 0x1320201e12e01e12d0e2a012901c8240a215a20281d3218018c1704bf15]⟩,⟨2,0x1f3fb97d852bf689386,0x210010001110,[.raw 2 0x3df7f57 30 0x1320201af2f03a92d112a032902de241e214620461d01aa12641106d215]⟩,⟨2,0xea470e1518a31c5186,0x200100111100,[.raw 2 0x3fdf55f 13 0x12b020137012f012c01250209]⟩,⟨2,0xa28dfbf912f9909a16,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x354e7f02e4a70fcf44,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x19bf88ebb9d0a21d37e,0x110101001112,[.raw 2 0x35ddf57 6 0x13502012d02]⟩,⟨2,0x772b02bcc323ce9ce2,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0xa9abd53784622e85d0,0x1211011000011,[.raw 2 0x1d75ff5 13 0x137012f012c01250209012b02]⟩,⟨2,0x4b05e1170f86a0ad78,0x1001010120001,[.raw 2 0x1f777fd 21 0x12d02053705330532052e0a240220041d04110a11]⟩,⟨2,0x75a06fefc331d1be50,0x1000110121100,[.raw 2 0x1fd775f 21 0x5370532052d142402200219041802110f11013102]⟩,⟨2,0xd4a7c6553c86fdc6bc,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013502]⟩,⟨2,0x10718539395b6f8a98c,0x1101001010021,[.raw 2 0x177ddfd 19 0x12f021433052b1424021d021b02170414190f]⟩,⟨2,0x412b6385127a735a32,0x10110121100,[.raw 2 0x3dd775f 27 0x53805370a360a33052e052d14240a20021d061802171417012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6016.length) := [(0xa5eb31df58009c92da,3,40),(0x1e807c8d4f3dd41a298,6,29),(0x1000ef518f3c915d8de8,12,25),(0x23df7c24681a1c9918f2,12,43),(0x2c76f4c8c6d6c469a92,14,55),(0x7cacd866de99791072,15,55),(0x2952b7bbabe29ae6a06,16,43),(0xb01a5fbc9f8883dd6c,17,36),(0x47559928c72cda2058,18,29),(0x2a2406e34d7817ccf00,18,32),(0x2cef8b872285bd7f5a,18,55),(0x1fe1d99a7c6aabc276a,18,56),(0x383a6f4234b97199f60,19,36),(0x2fa0a7ec89d1948abfc,19,47),(0x6c8047bc21965419274,19,56),(0x6abb86b64663e207fe,20,46),(0x3ed53334ca1b9add422,20,53),(0x26384b3a10beafdd1fa,20,56),(0xa3577e521d132216d0,21,29),(0x55eb9230e7688d9db98,21,36),(0xfb38b58c295847d8,23,38),(0x2225feadd015833d0c,23,40),(0x495303eae437223ad04,23,56),(0xace8e1f77856aeb76,24,39),(0x19059c3076996190748,24,53),(0x968c1a0e6088572e5a,24,54),(0x2a518d69ae40ad1fc84,24,55),(0x73661a81192273b1e8,24,56),(0x253111a5bebed70be5c,25,29),(0x280029a6d8a7d1318cc,25,45),(0xa86e102cf72387e27c0,25,51),(0x222749e287ed29d2d16,26,56),(0x5071f468d7d610a70c,27,39),(0x1d140c6584b06f924cc,27,55),(0x11e064b4a8eba4d098c,29,29),(0x19fd4bb2e450d850b18,29,31),(0x23457faaed6acef63c4,29,32),(0x6af0885e2f8c3f90,29,40),(0x1f1c1ffc0b2a32879a6,29,44),(0x6de7678bfdbe7440ad2,29,45),(0x4c85dafea51e03007cc,29,48),(0x328a40e050cdc1944e0,29,53),(0x54fd6351ba09d01c0ac,31,55),(0x35b20eb00af4813a08,32,32),(0x14424c2513f536f9e64,32,33),(0x11ffca0652180a6744a8,32,36),(0x139d54f7e494186dc20,32,43),(0x2558c6f22edb4b8ffac,32,47),(0x51c08a711e6d9654300,32,50),(0x929578aa44fb9103350,32,51),(0x2f3ede1f08f44149800,33,36),(0x2a0dd6f6045edbc83a,36,39),(0x3486c6d031ce36d7aa4,36,47),(0x2bc18f55a4f08052318,36,51),(0x7054d6b94976caae143,37,46),(0x9d9afdc343a8d189d7,38,51),(0x2d2acb93c0a83131af,38,53),(0x1ba14249489a852c19,38,54),(0x4ecf006541ca9552dd,39,43),(0x3b73967e71d96d5317,39,46),(0x1a0678917ea65b6545,39,53),(0x25c775b7eaefd14602,40,54),(0x528daee2e3372534e2,40,55),(0xa84a3ac998c57751d2,42,51),(0x4589206e10c4575d47e,43,47),(0xe265fa48b5e135b83f,45,46),(0xcfa2886ec42a8b8aeb0,45,51),(0x203b03f82e7aca41873,45,54),(0x74917c4a98373bdef3a,47,47),(0x24869684ed7bb06cb08,47,48),(0x544a6ba03c9633a645e,48,50),(0x53e16193e7e0fe79db4,48,51),(0xa989d8cc7106a605946,48,55),(0x4a3e1d97cf5682e4742,50,50),(0x6545446febe6ca8a0e7,52,55),(0x633379fc06b480ae62b,53,56),(0x8849a83182b928678e9,54,55),(0x424dae7daad8d49d9c2,54,56)]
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
theorem conclusion : AffineWireTree.Solves t6016 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6016

namespace W113Vega13.C00.N6017
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6017
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6017.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1eed92f6b76395668,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020138020c020906]⟩,⟨2,0x73055729ffb3bde0,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13402013802]⟩,⟨2,0xf470a71cb4a017e2,0x1011010200111,[.raw 2 0x1d77fd5 21 0x537052d052b0a22021d04150214020e0f11013802]⟩,⟨2,0x5235a3f4c4bf9fca,0x1211010000111,[.raw 2 0x1d77fd5 21 0x5370536052d0a2b021d0214060e0a0c0f11013802]⟩,⟨2,0x21e0bbab1dc502462,0x200100111100,[.raw 2 0x3fdf55f 13 0x12b020137012f012c01250209]⟩,⟨2,0xc05a4f071f17ee00,0x100101211000,[.raw 2 0x37ddd7f 21 0x138020537052d052b0a22021d04150214020e0f11]⟩,⟨2,0x15412f29a227ce220,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x14aa51787628b06b8,0x110101001112,[.raw 2 0x35ddf57 6 0x13502012d02]⟩,⟨2,0x2fedcf85565e969c,0x110020001110,[.raw 2 0x35fff57 30 0x1320201e12e01e12d0e2a012901c8240a215a20281d3218018c1704bf15]⟩,⟨2,0xc36812a2c4ba572a,0x1211011000011,[.raw 2 0x1d75ff5 13 0x137012f012c01250209012b02]⟩,⟨2,0x11acde070648a2818,0x111001020011,[.raw 2 0x357dff5 27 0x1310205380a370532052d052b1e24042004190a18020e0a0c1e17]⟩,⟨2,0x1959e0fb3b67d628,0x1000110121100,[.raw 2 0x1fd775f 27 0x5380a370532052d052b1e24042004190a18020e0a0c1e17013102]⟩,⟨2,0x421adcae1b270d14,0x1101001010021,[.raw 2 0x177ddfd 19 0x12f021433052b1424021d021b02170414190f]⟩,⟨2,0x24ac65e02584afda,0x1010010002111,[.raw 2 0x1df7fd5 8 0x137020138020904]⟩,⟨2,0x3514442d11dbb20,0x1001010120001,[.raw 2 0x1f777fd 21 0x12d02053705330532052e0a240220041d04110a11]⟩,⟨2,0x5e1340379e66c600,0x110120001110,[.raw 2 0x35dff57 28 0x193719365a32192b02276424101f1a1d1a180610019b15012d020604]⟩,⟨2,0x99df0d00e69d92f8,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013502]⟩,⟨2,0x819be54af1fe58b4,0x1000120111100,[.raw 2 0x1fdf55f 27 0x5380a370532052d052b1e24042004190a18020e0a0c1e17012c02]⟩,⟨2,0x616a21d9db36e442,0x10010101120,[.raw 2 0x3df775f 19 0x133020a2f0a24011d011b0118011401120a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6017.length) := [(0x1d48816d9586006b6,2,39),(0x6a7ef228fb619a4,9,39),(0x2f19a4714956229f4,12,25),(0x1b22581bdf0b62b9c,13,29),(0xd09089b893c8fbd6,13,55),(0x7b9a9001eedbcda10,14,36),(0x3efd2c1e067c8a51c,15,55),(0xdad7c3e028506c78,17,53),(0x32fc630cb8001854,18,18),(0x163b369463a6931cc,18,24),(0x1e083e2d0804b6f7e,18,55),(0x2a658fea95a6fd44e,19,43),(0x18153746a761af7a4,20,21),(0x10d919b2b05d99a98,20,24),(0x601b9bd960e10a11c,20,43),(0x125189e6dfbdefda0,20,51),(0x208fbaaf09411dab0,20,53),(0x59764d98f487000,21,29),(0x198e420840f1646bc,21,36),(0x67a63e6443f17fb44,21,51),(0x2674531b2d3d8cec4,21,56),(0x351cee9777d0339e4,22,29),(0x1383210b005057c2,23,40),(0x725efafa9a62e31c,23,45),(0x2785da4f1cdc18e0a,23,54),(0x222b7352a794b99c,24,42),(0x4f3ca338695f9600c,24,56),(0x293768ca69ea2aac0,25,29),(0xa8bcc2c432edad18,25,32),(0x8d12053003b2ef6ac,25,45),(0x17f5357271a78444,26,36),(0x7d47cf3ea0f2d588e,26,55),(0x638c3b9764230dabc,27,36),(0xdfa3142ff8b15a52,27,55),(0x9e04a4ef4f1e84e0,28,29),(0x1927bd1acdf2a5342,28,55),(0x7da8e8d515943dc,29,29),(0x88c931d0e4e3379c,29,30),(0x11dcbb8f7ae36b1d8,29,31),(0x1622d831ce655a1ec,29,33),(0x3e0998ce220e3aa,29,38),(0x104269dee0251f20,29,40),(0x29f806e4b17d10a6,29,41),(0x8ba0590f293c6fc8,29,51),(0x16c63a7c56d32a4aa,30,55),(0x1de50f6f2422137d2,31,54),(0x3814249fefd74a128,31,55),(0x95da559a3946a29b0,32,36),(0x3452231d61b326472,32,43),(0x101a1fb03ae276036,32,45),(0xc602d76aeaf47572,32,48),(0x1490506e6471601ce,32,51),(0xd5e0477c48cb7646,32,53),(0x14395f11ac019d06,32,54),(0xb40ad13e69f2e0c24,32,56),(0x47ef8fadde50211d0,33,36),(0xb8955781cbd37c62,33,55),(0x1019215f241cf1d3e6,36,45),(0x239cdaa785204acd,38,46),(0x1671bcdfde967df7,38,53),(0x58e0202ff0454e02,38,54),(0xb8121d47fad3b3d5,39,46),(0x79b08028cb1c80b5,39,53),(0x630567a4602e760e,40,55),(0x7eb77039e705073b,41,55),(0x2bd4f73919113cfe,42,46),(0x2c97bd5dae4f213b3,43,43),(0xdbd882c417301b1af,45,51),(0x2164a8fee5799fe11,45,56),(0x798ed1ba63e74c7db,47,47),(0x6e589b02efa4551b0,48,50),(0x36cf1db0c96cf8354,50,50),(0x53be557052ef779b,51,51)]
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
theorem conclusion : AffineWireTree.Solves t6017 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6017

namespace W113Vega13.C00.N6020
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6020
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6020.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2d08b,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020137020c020306]⟩,⟨2,6273,0x1210010000111,[.raw 2 0x1df7fd5 10 0x130020c040137020304]⟩,⟨2,0x2e030,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,92704,0x110101000112,[.raw 2 0x35ddfd7 8 0x13902012d020304]⟩,⟨2,90734,0x110101001112,[.raw 2 0x35ddf57 6 0x13502012d02]⟩,⟨2,28495,0x1010010201110,[.raw 2 0x1df7f57 10 0x133020c040137020004]⟩,⟨2,215,0x110121001110,[.raw 2 0x35ddf57 31 0x1963201962e092701260196240a2132205a1f0a1e1e1d1e18039017012d02]⟩,⟨2,27908,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,79710,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013902]⟩,⟨2,72446,0x1012010001111,[.raw 2 0x1df7f55 6 0x13402013702]⟩,⟨2,44606,0x1101001020011,[.raw 2 0x177dff5 35 0x12f02018c3801d7334b30192e4b2d022601c82428202e1d6a181a15060f140a02a21b]⟩,⟨2,0x18e69,0x1101001010021,[.raw 2 0x177ddfd 19 0x12f021433052b1424021d021b02170414190f]⟩,⟨2,43271,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,38720,0x11010101120,[.raw 2 0x3d7775f 10 0x133020904012f022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6020.length) := [(7186,0,0),(13769,0,1),(14329,0,2),(14205,0,3),(13957,0,4),(14304,0,5),(13513,0,6),(13745,0,7),(14206,0,8),(14220,0,9),(14093,0,10),(14381,0,11),(14109,0,12),(7649,1,1),(13735,1,2),(14045,1,3),(15115,1,4),(14008,1,5),(14507,1,6),(13682,1,7),(13674,1,8),(13229,1,9),(14005,1,10),(13759,1,11),(14690,1,12),(7177,2,2),(14215,2,3),(13834,2,4),(14112,2,5),(13492,2,6),(13985,2,7),(14282,2,8),(14290,2,9),(14252,2,10),(14416,2,11),(14122,2,12),(7062,3,3),(13996,3,4),(14139,3,5),(13766,3,6),(13954,3,7),(14150,3,8),(14194,3,9),(14128,3,10),(14264,3,11),(14207,3,12),(2187,3,32),(0x172891,3,56),(7427,4,4),(14090,4,5),(14352,4,6),(13712,4,7),(13748,4,8),(13430,4,9),(13991,4,10),(13832,4,11),(14522,4,12),(7861,5,5),(14436,5,6),(12892,5,7),(13934,5,8),(14835,5,9),(13708,5,10),(13798,5,11),(13349,5,12),(8064,6,6),(14662,6,7),(13822,6,8),(14290,6,9),(13775,6,10),(13166,6,11),(13379,6,12),(0xd4e77,6,29),(7861,7,7),(14317,7,8),(14091,7,9),(14317,7,10),(14076,7,11),(14062,7,12),(7157,8,8),(14309,8,9),(14227,8,10),(14340,8,11),(14023,8,12),(7472,9,9),(14012,9,10),(14098,9,11),(13266,9,12),(7127,10,10),(14323,10,11),(14338,10,12),(5747,10,43),(0x6708c,10,50),(0x237e70,10,52),(7302,11,11),(14461,11,12),(7531,12,12),(0x8183d,12,24),(0x21f5d,12,29),(0x39d06b,12,43),(0x3ffef7,12,46),(0x5a079,12,47),(0x279032,12,52),(0xf81fa,12,56),(5512,14,29),(0x610d0,14,36),(0x3b8d1,14,51),(10774,15,51),(69620,16,56),(67613,17,51),(0x2d907,18,32),(0x32a83,18,45),(3918,20,56),(20599,21,29),(0x9067a,21,36),(0x3ece4,21,46),(48380,23,56),(16976,24,39),(0x40b82,24,51),(0x49822,24,54),(0x7d204,24,57),(0x4f619,26,51),(0x334ac,29,32),(99742,29,35),(0x2e6f8,29,45),(0x373c5,29,47),(0x5d5ac,29,57),(0x1d010,31,51),(0xa7741,32,36),(85170,32,43),(0x233d53,35,51),(0x1c36c4,36,45),(0x5cc48,36,52),(0x132bf7,36,56),(0x273283,36,57),(21000,38,51),(17636,38,57),(9106,39,43),(16293,39,45),(52429,39,52),(80461,39,57),(48058,40,51),(22938,40,56),(0x219a6,43,51),(0x700d4,45,47),(0x5a2e6,45,51),(0x11e578,45,54),(0xaca56,45,56),(0x1bf4f0,46,54),(0x86407,46,56),(83955,46,57),(0x5e397,47,47),(0x26371,48,54),(0xa64ca,50,50),(0x418d2,50,51),(57540,50,52),(0x78ba7,50,56),(0x1cab6e,50,57),(26490,51,54),(75922,52,54),(0x946ae,52,56),(0x2fb0f,52,57),(0xab353,54,56),(0xfe48b,54,57),(0xaa132,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(774,![8,13,4,5,12,24,-20,-40,-5,-5,-4,4,8]),(187,![13,-40,15,6,-30,20,-19,-5,13,31,1,12,-22]),(209,![7,-4,10,5,-4,-31,-40,9,7,-15,12,21,26])]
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
theorem conclusion : AffineWireTree.Solves t6020 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6020

namespace W113Vega13.C00.N6021
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6021.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x40226,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,8122,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,50466,0x110021000111,[.raw 2 0x35fdfd5 30 0x130020604019139193601270196241c1d261812170a140a12081001d715]⟩,⟨2,6959,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x25e11,0x1001010121100,[.raw 2 0x1f7775f 10 0x1390202040131022404]⟩,⟨2,0x2732f,0x210010000111,[.raw 2 0x3df7fd5 25 0x1300219390f38052f01270a240220021d0613041208113215]⟩,⟨2,63215,0x1010010201110,[.raw 2 0x1df7f57 10 0x133020c040137020004]⟩,⟨2,2988,0x110101002111,[.raw 2 0x35ddfd5 6 0x13502013902]⟩,⟨2,0x1c50f,0x110101020111,[.raw 2 0x35ddfd5 21 0x530052f0a2402210220021d021802150a11013902]⟩,⟨2,92791,0x1012010001111,[.raw 2 0x1df7f55 6 0x13402013702]⟩,⟨2,19087,0x110101001112,[.raw 2 0x35ddf57 6 0x13502012d02]⟩,⟨2,19696,0x1101001010021,[.raw 2 0x177ddfd 19 0x12f021433052b1424021d021b02170414190f]⟩,⟨2,42288,0x11010101120,[.raw 2 0x3d7775f 10 0x133020904012f022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6021.length) := [(2030,0,0),(5446,0,1),(6314,0,2),(5475,0,3),(5928,0,4),(6289,0,5),(5800,0,6),(4781,0,7),(6121,0,8),(6160,0,9),(5388,0,10),(6456,0,11),(4686,0,12),(0x25ede1,0,36),(0x6d047,0,51),(2092,1,1),(5969,1,2),(7108,1,3),(6489,1,4),(7496,1,5),(5569,1,6),(5159,1,7),(5384,1,8),(5434,1,9),(4375,1,10),(5313,1,11),(6248,1,12),(2771,2,2),(5653,2,3),(5335,2,4),(4816,2,5),(5660,2,6),(6398,2,7),(5705,2,8),(5657,2,9),(6266,2,10),(5615,2,11),(5877,2,12),(0x155839,2,36),(0x22f5a,2,39),(0x4ef117,2,51),(0x198209,2,54),(1863,3,3),(4965,3,4),(5031,3,5),(5756,3,6),(5934,3,7),(6298,3,8),(6219,3,9),(6470,3,10),(5957,3,11),(5147,3,12),(0x1aacaa,3,45),(0x5b66c,3,56),(2853,4,4),(5997,4,5),(5824,4,6),(5355,4,7),(5697,4,8),(5674,4,9),(5846,4,10),(5594,4,11),(5588,4,12),(2962,5,5),(6148,5,6),(4627,5,7),(5357,5,8),(5338,5,9),(6478,5,10),(5589,5,11),(5197,5,12),(2780,6,6),(5742,6,7),(5647,6,8),(5648,6,9),(5406,6,10),(5398,6,11),(6014,6,12),(3035,7,7),(6125,7,8),(6168,7,9),(6040,7,10),(6591,7,11),(5123,7,12),(2780,8,8),(5507,8,9),(5744,8,10),(5577,8,11),(6122,8,12),(2762,9,9),(5733,9,10),(5564,9,11),(6123,9,12),(2356,10,10),(5442,10,11),(6364,10,12),(0x65e9a,10,53),(2531,11,11),(6579,11,12),(2198,12,12),(0x1418f9,12,24),(0x85944,12,29),(0x169319,12,33),(0x8b3b8,12,43),(0x1b6819,12,46),(0xcef4b,12,48),(0x12714b,12,51),(0x12da46,12,52),(0x3797e3,12,53),(88989,15,51),(0x268ab,18,32),(0x1b0ee,18,45),(13405,21,29),(0x2b9a3,21,36),(32813,21,46),(0x312d3,21,47),(0x284b5,21,50),(28776,21,51),(77202,21,57),(29411,22,32),(98026,22,48),(95447,23,36),(0x1d1d0,24,35),(9181,24,42),(0x566ea,24,51),(0x2483f,26,36),(0x66180,28,36),(2416,29,42),(446,29,54),(0x3b089,29,56),(0x453d7,31,51),(0xcf9a2,32,36),(8817,32,52),(0x3d783,32,53),(64081,33,51),(0x49f17,33,54),(56076,36,38),(0x7298a,36,49),(0x2fed6,36,50),(1395,36,51),(0x365c5,36,52),(0x61058,36,57),(0xc2f2d,37,52),(6002,39,45),(9264,39,48),(4856,42,46),(0xf273a,45,57),(14247,46,51),(0xb8d4c,46,54),(0x32cca,46,56),(0xb855e,47,56),(0x6ddfb,48,54),(4414,48,57),(0x1bc4d,50,52),(0xe8250,51,51),(0x7e8d2,51,52),(0x16b8d9,51,56),(23080,52,54),(0x69d8f,52,56),(0x83118,54,56),(0x3fffb,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(843,![18,-40,-4,18,-9,-12,-5,37,10,10,2,-14,-10]),(2025,![9,19,10,6,-13,-40,16,13,-9,-9,12,4,21]),(818,![26,27,-40,-20,1,-2,21,0,6,6,32,-23,-39]),(750,![12,13,2,-40,-15,14,-15,24,5,5,-16,-22,28]),(705,![8,21,-18,-8,16,40,6,-33,-9,-9,-6,-12,-5]),(726,![15,-40,4,38,9,24,-5,11,-10,-10,-26,-17,29]),(542,![40,20,-21,3,-1,-21,-1,13,-13,-13,18,-14,15]),(569,![0,15,11,-40,-11,10,-25,18,2,2,-26,-9,29])]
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
theorem conclusion : AffineWireTree.Solves t6021 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6021

namespace W113Vega13.C00.N6022
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6022
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6022.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1d885850f95c5ab393a,0x1001010100120,[.raw 2 0x1f777df 10 0x1380201310224020306]⟩,⟨2,0x592d0cefdf44c8a51f8,0x1001010101120,[.raw 2 0x1f7775f 10 0x1380203040131022404]⟩,⟨2,0x2cf2f39768c58be476e,0x1012010001111,[.raw 2 0x1df7f55 6 0x13402013702]⟩,⟨2,0x4c497a33ad71d33e5e0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3e30c52ac306d01902,0x110101001112,[.raw 2 0x35ddf57 6 0x13502012d02]⟩,⟨2,0x5621f174e9291b6e3a0,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020137020c020306]⟩,⟨2,0x4de46a0eef57cab7e0,0x1210010000111,[.raw 2 0x1df7fd5 10 0x130020c040137020304]⟩,⟨2,0x1b4f860d9da00bcf7a,0x1010010201110,[.raw 2 0x1df7f57 12 0x133020c0401370135012d06]⟩,⟨2,0x980847c4848bcf8462,0x110121001110,[.raw 2 0x35ddf57 31 0x1963201962e092701260196240a2132205a1f0a1e1e1d1e18039017012d02]⟩,⟨2,0x3b9e37bac7cd9c4fa62,0x110101011021,[.raw 2 0x35ddd7d 10 0x1310224020306013802]⟩,⟨2,0x253391fb22198b6d1b2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1a2ea939f11ba89656a,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x1704137f350012effac,0x1001020110001,[.raw 2 0x1f7f5fd 31 0x12d0201963201962e092701260196240a2132205a1f0a1e1e1d1e18039017]⟩,⟨2,0xba94222d0f62893de2,0x110101201110,[.raw 2 0x35ddf57 27 0xa3819351933052f012714240a230a20041d041304123217012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6022.length) := [(0x14b6d4781711680a0d22,2,51),(0x8ac9e57ef603507b9b4,10,23),(0x25a15264292f55a64ad4,10,31),(0xf8e08afce7d927ad814,12,17),(0xbfc4d80c10f6c5ba064,12,18),(0x24d4f2c8b2b6cfc07b8,12,24),(0xd77462bf5a4f3ee0064,12,26),(0x225fc620043e909eec84,12,33),(0x28bcb26f7be84c66443e,12,52),(0x7be5df4314dadce77d4,13,36),(0x1190d5bc0e3cefc4c34,14,14),(0x363f2534d84022193fc,14,29),(0x643e2a277345fb087c0,14,36),(0x681cf5e6fa3d80ff2c,14,39),(0x13734270e5e871e3930,14,44),(0x2e6aaa90e56cdaaa842,14,46),(0x2fe8b51778c8b92d156,16,52),(0x232d4045079660623bc,18,24),(0x511bef0297bda989ec4,18,32),(0x82ca63ae561a2dde9c,18,45),(0x11a42f9f9d28491f520,18,56),(0x708dc0150bf287626c,21,21),(0x541c4faa216fc54ba80,21,36),(0x5a4f961a5a270ea9e2c,21,51),(0x64c00acf12471ed23cc,21,56),(0x8234f14c3baf4af008,22,56),(0x1709a8c2f33744420400,24,36),(0xe8c7896d90cc105bc,24,39),(0x995867ba304d4fe6f2,24,40),(0xde68f9bc29e22214a9c,24,47),(0x193b13e81807bd4ff07e,24,51),(0x196428b73525ee674fc,24,54),(0x1b4653148bee62d0d68,25,45),(0x207c515c9d8d7e338da,25,52),(0x14ff2854bf9c5147f110,27,36),(0x4ced0e510fdf30a3990,29,29),(0x1ebe97e75a22859196,29,38),(0x639b36c24bb69819a0,29,40),(0xc57c33044853a45eb28,29,46),(0x84814e1ae1ff52da6e,31,46),(0xda20999d3a0468db0,32,39),(0x400e2be0ff6392dcb86,32,50),(0xfa38ec2af7c389f2618,32,51),(0x20b133cc083177e7734,32,54),(0x386eb26bdbdfdd3b5f2,32,55),(0x1217fc285c2f7ca14a4,32,56),(0x212e9c34ddec8237f9d4,33,36),(0x437d98358c30c21aae6,33,50),(0x259d54f720642a8784e,35,43),(0x224148220ec3a94254c,36,38),(0x90929280e7d5abbc3a,36,40),(0x4ce9b18c0196c261dea,36,45),(0x6cdc20be3f274939daa,36,46),(0x105bf2a587d9b1e45284,36,48),(0x9dcbf129fcf5228cf2,38,53),(0x273a8fc1bc40d23c14,38,54),(0xbf63b7cfea524e2e0,39,52),(0x22fc482808e63f6302,39,56),(0xd444f5baa34bdc7c75,40,45),(0xc66f737cc531793660,40,46),(0x5f0264cbb46033988d,40,48),(0x270826de6763cbab4cb,40,52),(0xc1b48443c50474ca3b,42,56),(0x62f46c77e09677f0ed6,45,48),(0x13b7454b486e604cc43b,45,51),(0x175d3c1d76828d9a82c,45,54),(0xbd560f678557adf52fc,46,46),(0x2569f63d0a3afeaff27f,46,48),(0xae471557a603192465b,46,52),(0x2e10f48458c9f9adf1a,47,47),(0x6d9a15b0f4a271016d1,48,48),(0xffb7dfaff10b0f2618f,48,50),(0x7276a484ed06744af40,48,51),(0x1fc738bb09b23d471bba,50,52),(0x15649db5ae05963e4ef2,50,53),(0x10b63bad0cdf402a8ca9,51,52),(0x45d0edd39437613baf6,51,53),(0x77e316ebfc725d550e4,56,56)]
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
theorem conclusion : AffineWireTree.Solves t6022 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6022

namespace W113Vega13.C00.N6024
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6024
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6024.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,74544,0x210010000111,[.raw 2 0x3df7fd5 25 0x130021935052f01270a2406210220021d0a12021114032315]⟩,⟨2,79379,0x110020000111,[.raw 2 0x35fffd5 25 0x1300214350a2e01270a2404210420021d02180a1714032315]⟩,⟨2,0x1ba37,0x1011020001111,[.raw 2 0x1d7ff55 14 0x134020135012c012b022402060a]⟩,⟨2,6719,0x110101020111,[.raw 2 0x35ddfd5 27 0x1e350530052f012a142418210220041d021514022d150135020304]⟩,⟨2,0x28fa7,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,99040,0x10010201110,[.raw 2 0x3df7f57 32 0x1330201af2f03a92d112a032602de241e214620461d1e1301aa12461106d217]⟩,⟨2,21795,0x1001121111000,[.raw 2 0x1f5d57f 25 0x14350a2e01270a2404210420021d02180a1714032315013002]⟩,⟨2,0x1ad2e,0x1201101111000,[.raw 2 0x1f5d57f 25 0x1935052f01270a2406210220021d0a12021114032315013002]⟩,⟨2,0x1c7f3,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013502]⟩,⟨2,0x2dcec,0x1001010121100,[.raw 2 0x1f7775f 14 0x1350134012b0206080131022404]⟩,⟨2,23246,0x210010001110,[.raw 2 0x3df7f57 32 0x1320201af2f03a92d112a032602de241e214620461d1e1301aa12461106d217]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6024.length) := [(978,0,0),(3227,0,1),(2676,0,2),(1300,0,3),(1839,0,4),(2118,0,5),(2019,0,6),(1928,0,7),(2528,0,8),(2522,0,9),(1712,0,10),(2092,0,11),(2412,0,12),(1075,1,1),(1295,1,2),(1811,1,3),(1956,1,4),(722,1,5),(2660,1,6),(4209,1,7),(1639,1,8),(1616,1,9),(3077,1,10),(1817,1,11),(2627,1,12),(764,2,2),(3077,2,3),(2632,2,4),(2114,2,5),(2386,2,6),(2603,2,7),(1786,2,8),(1826,2,9),(2825,2,10),(2296,2,11),(2112,2,12),(0x313fd,2,39),(0x4f3dc,2,50),(0x11894b,2,51),(1357,3,3),(2368,3,4),(3395,3,5),(2076,3,6),(824,3,7),(2759,3,8),(2813,3,9),(0x338ee1,3,10),(2500,3,11),(0x19ba5d,3,12),(0xd0a4e,3,22),(0x10c774,3,32),(0x1e694c,3,36),(0x20314b,3,48),(0xa02d7,3,52),(0x1d4f4a,3,53),(1084,4,4),(2442,4,5),(2277,4,6),(1911,4,7),(2479,4,8),(2486,4,9),(1824,4,10),(2320,4,11),(1970,4,12),(1238,5,5),(2618,5,6),(2437,5,7),(2137,5,8),(2173,5,9),(2474,5,10),(2408,5,11),(1768,5,12),(937,6,6),(1536,6,7),(2271,6,8),(2269,6,9),(2007,6,10),(2281,6,11),(2258,6,12),(0x8f6ec,6,51),(0x9a919,6,52),(605,7,7),(2458,7,8),(2436,7,9),(1685,7,10),(2090,7,11),(2673,7,12),(947,8,8),(1945,8,9),(2598,8,10),(2264,8,11),(2155,8,12),(956,9,9),(2629,9,10),(2260,9,11),(2123,9,12),(823,10,10),(2156,10,11),(2351,10,12),(0x1bbf8,10,46),(1127,11,11),(2026,11,12),(1198,12,12),(0x6daad,12,24),(0x1843dc,12,43),(0xb40e9,12,46),(0x172b35,12,47),(0x689e6,12,50),(0x3f963,14,51),(0xb9c7b,17,36),(0x35303,17,51),(0x2cc29,17,53),(0x50b56,18,36),(68806,20,32),(0x1fe11,20,35),(14126,21,24),(28325,21,29),(2209,21,39),(5357,21,51),(914,22,23),(33314,22,46),(0x1ad7d,22,53),(0x1b74a,23,53),(48943,24,32),(22,24,35),(10706,24,48),(32169,24,53),(0x1b250,25,51),(0x30f74,27,53),(0x9f765,28,36),(0x20e87,29,29),(0x131d9d,29,35),(0x9c623,29,36),(0xd7cb3,31,36),(2511,31,53),(0xeb01e,32,36),(2135,32,39),(60637,32,43),(0x640b5,32,47),(63371,32,50),(0x65702,32,51),(1800,33,39),(0x30626,35,43),(0x31335,35,51),(0x251bb2,35,54),(9911,36,39),(0x493027,36,51),(0x1e127b,36,52),(0x2c895d,36,54),(473,39,47),(626,39,53),(13649,39,54),(7088,42,43),(11808,42,46),(0xc0c6e,46,53),(9904,47,51),(0x79d48,48,50),(0xe259d,48,51),(0x8f241,50,52),(0xb1526,51,51),(0x2c209a,51,53),(35319,52,52),(0x3e28f,52,53),(0x1d05dc,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23736,![2,-4,-3,3,1,-2,1,4,-2,-2,3,0,0]),(160,![23,-38,-27,26,8,-21,15,40,-17,-17,27,-1,-2]),(370,![23,24,-35,13,32,17,-31,-40,-24,-24,19,8,12]),(46955,![2,-2,4,0,-1,0,-3,1,-3,-3,-4,4,2]),(2103,![16,40,-10,-38,-13,-30,-3,25,-7,-7,7,-11,18])]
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
theorem conclusion : AffineWireTree.Solves t6024 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6024

namespace W113Vega13.C00.N6025
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6025
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6025.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x25594f085c0318,0x1001010121100,[.raw 2 0x1f7775f 14 0x1350134012b0206080131022404]⟩,⟨2,0x24738dd3398b3e,0x1011020001111,[.raw 2 0x1d7ff55 34 0x1340202f736643501af2e642d03c22b082a022901c82446200a1d1e1b6e1703c219]⟩,⟨2,0xb3f147f34819,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x66e63ced348b8,0x110020000111,[.raw 2 0x35fffd5 17 0x130020536053502210417021402110a0d]⟩,⟨2,0x21e77a82db8b86,0x210010000111,[.raw 2 0x3df7fd5 17 0x130020536053502210214041202110a0d]⟩,⟨2,0xc0aefc03f6918,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013502]⟩,⟨2,0x512aa324b235a,0x110101020111,[.raw 2 0x35ddfd5 27 0x1e350530052f012a142418210220041d021514022d150135020304]⟩,⟨2,0xb8dbf06bf786f,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b0202c53602c53403902f102a102803271e1f1e163c0d06eb13]⟩,⟨2,0x23ab6dae32148e,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020a36053505330a24041d02170416061504120a0c1415]⟩,⟨2,0xaf8716d302672,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013502]⟩,⟨2,0x317ee74142eb4,0x1001121111000,[.raw 2 0x1f5d57f 17 0x536053502210417021402110a0d013002]⟩,⟨2,0x39a382f367600,0x1201101111000,[.raw 2 0x1f5d57f 17 0x536053502210214041202110a0d013002]⟩,⟨2,0xeb1c578fa63c6,0x10010101120,[.raw 2 0x3df775f 19 0x133020a2f0a24011d011b0118011401120a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6025.length) := [(0xc535a362da218,0,18),(0x49110d0bfafa4c,0,22),(0x120f1963f42fb6,0,40),(0x3554f175af7afa,2,39),(0x795faf74c4c08,2,42),(0x57d154fd6c5414,3,22),(0x22766caa7a6f0ac,3,32),(0x104cb0dc05f5a2,3,45),(0x9c465576aa8e7c,3,48),(0x5a1409de2f32a2,12,33),(0x31bc501ef011c9f,12,43),(0xa27a080fcb7445,12,46),(0x12a0cb64f000ff9,12,47),(0x230fecec2fbb4,14,43),(0x1bfea0db3ae,17,42),(0x4a2487eba06c4,18,28),(0xd77e006b60f28,18,29),(0x108a88d378cf98,18,52),(0x1c22b5b975ae,20,42),(0x82d73fe6818b8,21,29),(0xa73860fece4dcc,21,36),(0x3569417e4b4aac,21,47),(0x81e920ca6cd968,21,51),(0x4a6f5cece27676,22,46),(0x421c016a9e330,22,47),(0x37190bb8d3bd0,22,51),(0x3c069157fecee8,23,36),(0x314a1e37aeee78,23,52),(0x705342a2bf79c8,23,53),(0x6733374978788,24,36),(0xab2404a250b2,24,39),(0x1363e41fbf0fa,24,42),(0x4c89979b603f2,24,53),(0x3fc0f78cee60e,24,54),(0x56c28359afb1a8,26,36),(0xee76f75640caa,27,36),(0x48c25e48a45c,27,42),(0x7538cfeeed69a,27,54),(0xe07851b615d2a2,28,36),(0x347e35324cd5a0,29,29),(0x2f8196002d7dc,29,32),(0xdcc33bc97131a8,29,35),(0x100fdc00857bda,29,36),(0x1326a1603fb08e,29,47),(0xd8a3df4fd8698,29,53),(0x113b44620098c4,29,54),(0x16c5c817193b36,31,48),(0x5f6558ca836034,31,53),(0x52f7f1f4d617f4,31,54),(0x2d093393d3d22,32,43),(0xb95b53cd110ea,32,46),(0x6c9132437ff08,32,47),(0x65e1343095ff78,32,51),(0x1904fc451ad37d8,33,36),(0x27628edd8bd6b6,33,54),(0x381b8f7a711a3a,34,51),(0x40b6449c39b3ea,35,43),(0x24deec044880d,36,38),(0x174103cbdb86d9,36,39),(0x1a66f51b778378,36,51),(0x1ad8dd92c6396d2,36,52),(0x5afe4361172c,39,43),(0x2051324c4145c,42,51),(0xd7699f5d56908f,43,43),(0x245b64e7a68d19,43,47),(0xf6ad08416571fe,43,48),(0xb2162172276f49,43,50),(0x9c59a2169c21cf,43,53),(0x6dc0143634dfd2,43,54),(0x10e1b333d30094a,45,51),(0x60fbefc2c25939,45,52),(0x4b3ee9cb241c21,46,48),(0x68352ee32ec66a,46,53),(0x2decf4f296a7dd,47,47),(0x30b22beb249024,48,52),(0x1579fa62b0dc48c,50,52),(0x1c1e92889e655b,51,53),(0xc6584751e45a72,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t6025 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6025

namespace W113Vega13.C00.N6028
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6028
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6028.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2ce3922ce00747e8f82,0x120101011000,[.raw 2 0x37ddd7f 21 0x135020530052d052b021d0216041502140a0c0f11]⟩,⟨2,0x8ca12b25146fbf0dae,0x110101021000,[.raw 2 0x35ddf7f 29 0x135020a300a2f052d0a2b0a24021d041a02190418061502140a041919]⟩,⟨2,0x189f45408564f4bdd0a,0x110101001112,[.raw 2 0x35ddf57 6 0x13402012d02]⟩,⟨2,0x16dba6079e03ae71300,0x1001020110001,[.raw 2 0x1f7f5fd 33 0x12d024b3501963201962e09270126019624282114203c1f281e1e1b1e1803db19]⟩,⟨2,0x3c3c1a7dd5bc0d8bce,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x8ff4f1e05390a5060,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xf3576692461a052fae,0x1021010100111,[.raw 2 0x1f777d5 21 0x530052d052b021d0216041502140a0c0f11013502]⟩,⟨2,0x56521217464f0baa1a,0x1001010120111,[.raw 2 0x1f777d5 29 0xa300a2f052d0a2b0a24021d041a02190418061502140a041919013502]⟩,⟨2,0xae51387cabfd9e1b24,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8203088caeae257ac0,0x110101021100,[.raw 2 0x35ddf5f 25 0x1350202040532052f0a2d0a240a22021d021a041902141413]⟩,⟨2,0x21678d44a8fbb0d50c,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x86667735503f4560ae,0x210010001110,[.raw 2 0x3df7f57 24 0x1320202933301af2d0b2a04296e20281a46136e1205d511]⟩,⟨2,0x18220bc070766b014d4,0x1201101010001,[.raw 2 0x1f5ddfd 19 0x133023c32192b01293c230a220c1e0a165a0f]⟩,⟨2,0x461952093c98573548,0x110020000111,[.raw 2 0x35fffd5 25 0x1300201e13502290b2702261421141a5a195a186e1703f413]⟩,⟨2,0x17ac1f3a4d0216954b6,0x210010000111,[.raw 2 0x3df7fd5 27 0x1300201af357d2f322d7d2b07270326321932146412141103a915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6028.length) := [(0x38df3316e45bff3c40,2,39),(0x1147f307979650043f4,3,15),(0x794c956b1c295d1afe0,6,29),(0x14201e62684cd6c35ba,6,42),(0xbf0f820022bb8c08b4,13,43),(0xc41a3d3148f5468b70,14,29),(0x1ea4198fb3665305c98,15,47),(0x5418d69aa16201dda8,16,52),(0xc9652d67aa16064f1c,17,20),(0xbbbae3394e0f337084,17,29),(0x32eae26868288722e4,17,34),(0x2e69ae9122eaad80358,17,36),(0x299e8524794c0641572,17,43),(0x66aeeef9110d4aa2b0,17,47),(0x1c634bbf839ddbaa154,18,22),(0x1238360236b1d9b49d0,18,24),(0x9ce4bbc86aa1d7e864,18,29),(0x1417fcd6c765f84377c,18,47),(0x65f98780c554d27b4e,18,51),(0x66b7dafbb4dce3e49c,19,50),(0x3e188248571330c308,20,22),(0x8cd6f473c0feb805c,20,23),(0x36ea67716663917e90,20,24),(0x7f57c78ca3f46b25876,20,52),(0x19c0baa2f309d6df024,21,25),(0x82aa2839500e29ba98,21,39),(0x156fdd8abc6b2455ee0,22,22),(0x4296c3fc66a2e43f0,22,39),(0x145639d11172da9b4c,22,40),(0x2d5778388ce4056f3f0,22,45),(0x5104f1ac04f97a83c72,22,50),(0xa38a38338a135c157d2,22,51),(0x705939c0a27f913dfa,22,53),(0xa25cd7eeaaccb5876c,23,24),(0x133695c58d2b04e6bac,23,29),(0x1856016b964acd8ab18,23,45),(0x1934870a24ee76f7f54,23,48),(0x14bd01bfd3fe1d75f44,23,53),(0x17926ac5c79814a73c0,24,36),(0x49e39a79b4b6bbb870,24,39),(0x1a8e030b861f339bf84,24,46),(0x4df7a0914b8b6595c0,24,52),(0x147281013e592887ec4,25,25),(0x1a5d20403dbf91ae89c,25,29),(0xfdc26d9531d235184,25,32),(0x141b05158d85740afac,25,36),(0x2cabbdaf3229f16d014,25,43),(0x1e271a4e63c1692ce34,25,45),(0x17b7e6be416f7adbb74,25,48),(0x3196fd9b9f650d63ee8,26,36),(0x379d2655fef43e0db6,26,43),(0xbd264c909c3f1961c0,26,45),(0x6e3e22c66217608a150,26,50),(0x3e1c07fbc88cf91f58e,27,53),(0x7a4cd0780f0812f7c4,28,53),(0x63edb6eb5069162c74,29,31),(0x193c6d18fab618141a,29,39),(0x2cfc8b961a1d3391e0,29,44),(0x216f78519b7daeb416e,29,50),(0x5c79a859fcd88de3d60,31,36),(0x82c31acbff75e30b876,31,48),(0x4879a6b5f7c44bf5bba,32,43),(0x20640324fb7f6859864,33,43),(0x21d786ddc80fcbb81e0,33,47),(0xd84873482f8e047a1e,33,51),(0x4c9609e1ba81260ee5e,33,53),(0xdddd30efe986d2b256,36,38),(0x105633e3877944790,36,39),(0x88c220a445016dc620,39,43),(0x9906380f2a077a081a,39,48),(0x16754d8c6706d337c7,39,51),(0x1879e67467c2296bf9,40,50),(0x8973d63c973c0824d6,40,53),(0x32e80f5cee11c5676,41,50),(0x177b344e46caa0bae7,42,50),(0x1e03f63cb69cefd5d0d,43,47),(0x13c8748ccb4c5dce651a,47,51)]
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
theorem conclusion : AffineWireTree.Solves t6028 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6028

namespace W113Vega13.C00.N6032
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6032.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x203fc,0x110101001112,[.raw 2 0x35ddf57 6 0x13402012d02]⟩,⟨2,65008,0x110101021110,[.raw 2 0x35ddf57 25 0x5380537053605320a240420021d021802140a060a15012d02]⟩,⟨2,0x4a3b0,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,37326,0x110120001110,[.raw 2 0x35dff57 21 0xa320a24011d011b0118011401120a0f012d020604]⟩,⟨2,0x195c6,0x200100111100,[.raw 2 0x3fdf55f 13 0x12b0201370136012c01250209]⟩,⟨2,0x2c9f8,0x101001010021,[.raw 2 0x377ddfd 19 0x1380205370532052d14240220021506140f0f]⟩,⟨2,8511,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,68817,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,38709,0x210010001110,[.raw 2 0x3df7f57 26 0x1320201af3302932d0b2a04292821462046136e12281105d513]⟩,⟨2,58837,0x110020001110,[.raw 2 0x35fff57 30 0x1320201e12e01e12d0e2a012901c8240a215a20281d3218018c1704bf15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6032.length) := [(19146,0,0),(39229,0,1),(39017,0,2),(38225,0,3),(38928,0,4),(39065,0,5),(39071,0,6),(38821,0,7),(38675,0,8),(38761,0,9),(38558,0,10),(38888,0,11),(38811,0,12),(0x162976,0,36),(19343,1,1),(38784,1,2),(39134,1,3),(38830,1,4),(38696,1,5),(38731,1,6),(38807,1,7),(38879,1,8),(38808,1,9),(39066,1,10),(38820,1,11),(38787,1,12),(19187,2,2),(38757,2,3),(38978,2,4),(39021,2,5),(38978,2,6),(39106,2,7),(38699,2,8),(38598,2,9),(39256,2,10),(38813,2,11),(38398,2,12),(27471,2,36),(19165,3,3),(39028,3,4),(39151,3,5),(39116,3,6),(38949,3,7),(38701,3,8),(38669,3,9),(38670,3,10),(38959,3,11),(0xf9f8b,3,12),(0x18e91,3,39),(0x194130,3,51),(0xaddfd,3,54),(19355,4,4),(38740,4,5),(38811,4,6),(38746,4,7),(38868,4,8),(38990,4,9),(38811,4,10),(38874,4,11),(39092,4,12),(19328,5,5),(38637,5,6),(38733,5,7),(39004,5,8),(39009,5,9),(38780,5,10),(38800,5,11),(39089,5,12),(19323,6,6),(38718,6,7),(38975,6,8),(38962,6,9),(38792,6,10),(38807,6,11),(39020,6,12),(0x1103eb,6,29),(0x1bda7c,6,35),(0x2c643,6,36),(89616,6,39),(0x27b8dc,6,50),(0x1ba8f1,6,55),(19333,7,7),(39011,7,8),(39020,7,9),(38613,7,10),(38911,7,11),(39122,7,12),(19411,8,8),(38744,8,9),(38966,8,10),(38873,8,11),(38660,8,12),(19384,9,9),(38919,9,10),(38810,9,11),(38667,9,12),(19223,10,10),(38947,10,11),(39027,10,12),(0xd96a4,10,31),(0x310a5b,10,43),(0xfd7e8,10,52),(0xa5889,10,56),(19408,11,11),(38767,11,12),(19242,12,12),(0x17d8b6,12,52),(0x228818,12,56),(0xead10,14,36),(0xa41f3,17,36),(0x27b50,18,54),(27065,20,32),(0x7c5cf,20,48),(8464,20,51),(0x4fcbc,20,52),(63049,21,35),(85208,21,36),(6490,21,39),(0x599bd,22,54),(98723,23,29),(0x20950,23,36),(51885,23,54),(13197,24,39),(7007,24,40),(0x4c243,25,35),(29400,25,48),(89450,29,32),(13406,29,43),(57277,29,45),(0x525cd,29,48),(0x75ef6,29,56),(0x50baf,31,50),(40940,32,32),(0x74fc3,32,35),(0x143cb5,32,36),(6085,32,39),(0x48291,32,50),(0x22e4a,32,55),(0x47f82,32,56),(0x8b1d9,35,50),(0x524bf,35,55),(29237,36,38),(77059,36,42),(0x4cf10,36,51),(0x168e5c,36,52),(0xd76e0,36,55),(5123,39,52),(19309,39,54),(28650,40,46),(26381,42,55),(0x17504d,43,50),(0xb1763,43,55),(24124,44,46),(0x1dfd52,44,54),(41492,45,46),(0x12e49f,45,55),(0x71ebd,46,51),(0x91f8e,48,50),(0x343a9,48,55),(0x4d18a,50,50),(0x12eb8c,50,51),(0x12cfce,50,55),(0x53dde,51,55),(0x2a94a,52,54),(0x7a36f,53,54),(0x107533,54,56),(0x8f3e1,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(77813,![4,-2,-4,2,1,0,0,2,-1,-1,4,-1,-2]),(578,![40,-22,-37,21,7,1,-1,21,-8,-8,39,-13,-22]),(59232,![3,-2,2,4,-2,-3,-2,-2,2,2,0,0,3]),(273,![29,-15,23,40,-17,-26,-23,-17,18,18,-3,0,28])]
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
theorem conclusion : AffineWireTree.Solves t6032 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6032

namespace W113Vega13.C00.N6033
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6033
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6033.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4e61b,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0x4077a,0x110101001112,[.raw 2 0x35ddf57 6 0x13402012d02]⟩,⟨2,32044,0x1200100111100,[.raw 2 0x1fdf55f 10 0x138012f012b06012c02]⟩,⟨2,0x1953f,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,20199,0x210010001110,[.raw 2 0x3df7f57 26 0x1320201af3302932d0b2a04292821462046136e12281105d513]⟩,⟨2,79337,0x110020001110,[.raw 2 0x35fff57 30 0x1320201e12e01e12d0e2a012901c8240a215a20281d3218018c1704bf15]⟩,⟨2,40010,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013402]⟩,⟨2,23327,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802013102]⟩,⟨2,17544,0x121001010011,[.raw 2 0x377ddf5 6 0x13102013802]⟩,⟨2,98686,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6033.length) := [(24699,0,0),(48088,0,1),(47911,0,2),(50079,0,3),(49264,0,4),(48884,0,5),(49018,0,6),(48655,0,7),(48521,0,8),(48691,0,9),(49377,0,10),(48909,0,11),(48242,0,12),(0x8e2c6,0,29),(0x3601b,0,55),(24498,1,1),(48982,1,2),(48812,1,3),(49016,1,4),(48827,1,5),(49130,1,6),(48436,1,7),(48887,1,8),(48707,1,9),(48255,1,10),(49253,1,11),(48973,1,12),(24683,2,2),(49009,2,3),(49221,2,4),(48810,2,5),(48841,2,6),(47796,2,7),(49001,2,8),(49011,2,9),(48286,2,10),(49444,2,11),(48760,2,12),(0x281085,2,36),(24106,3,3),(48195,3,4),(48767,3,5),(47861,3,6),(49481,3,7),(48860,3,8),(49260,3,9),(49758,3,10),(47814,3,11),(48725,3,12),(48210,3,32),(0x1c8dca,3,51),(0x401095,3,54),(0x4a783,3,56),(24261,4,4),(48799,4,5),(48149,4,6),(48969,4,7),(48936,4,8),(49136,4,9),(49083,4,10),(48327,4,11),(48875,4,12),(24378,5,5),(48791,5,6),(48867,5,7),(48807,5,8),(48812,5,9),(48870,5,10),(48756,5,11),(48780,5,12),(24409,6,6),(49836,6,7),(48776,6,8),(48591,6,9),(48760,6,10),(48286,6,11),(49301,6,12),(0x3ae88,6,20),(0x1d1900,6,29),(0x566e6b,6,36),(48698,6,39),(0x1f63c,6,50),(24678,7,7),(48525,7,8),(48079,7,9),(48632,7,10),(49098,7,11),(48828,7,12),(24434,8,8),(48922,8,9),(48659,8,10),(48983,8,11),(48826,8,12),(24547,9,9),(48853,9,10),(49083,9,11),(48567,9,12),(24707,10,10),(48790,10,11),(48311,10,12),(24194,11,11),(49143,11,12),(24501,12,12),(945,12,31),(0x9dfcc,12,52),(0x50f29,12,53),(65825,14,50),(0x3c2d4,17,50),(0x45afa,20,48),(0x5a7ad,21,50),(0x28b6b,23,29),(0x43ea8,23,56),(0x60b6a,24,36),(2233,24,39),(72062,25,29),(54656,25,32),(0x26b9b6,25,35),(51329,25,45),(0x99800,25,51),(0x385fc,25,56),(67839,29,29),(0x21b1f,29,31),(86115,29,32),(0x99994,29,43),(0x257ff,29,46),(0xc66eb,29,48),(0x28aca,30,50),(0x8735c,31,50),(0x4896d,31,55),(0x39121,31,56),(38727,32,34),(0x95ba0,32,35),(0x1b3f53,32,36),(0xa9bd8,32,43),(0x868e6,32,50),(0x20943,34,54),(0x289603,35,36),(0x81c6e,35,46),(0x9c751,35,50),(0xa4f1b,35,54),(0x6cca6,35,56),(0x16fecd,36,45),(0x9623a,36,46),(0x11d6fd,36,54),(73181,39,43),(66308,39,46),(70555,39,52),(1181,39,53),(0x1a0727,43,50),(0x3aa1f,43,51),(0x16081f,43,54),(0x1e3851,43,55),(0x181c1d,43,56),(0x36f63,44,50),(0x19ae61,44,54),(0x5221c,45,45),(0x1dba51,45,50),(0x18a82,46,51),(0x404d1,46,55),(0x133721,48,55),(0x58d14,51,53),(0xb21eb,51,55),(0x9c330,52,54),(43575,52,55),(0x12cd38,52,56),(0xc3a84,53,54),(0x48652,53,56),(0x63ec5,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1121,![40,-23,-29,28,1,1,-4,15,-9,-2,33,-15,-17]),(23897,![1,0,0,2,-4,-2,1,0,2,3,-2,2,1]),(861,![7,-2,24,11,12,-1,-31,-40,9,27,13,2,-16]),(2373,![23,13,18,-40,-24,-2,-26,23,5,12,12,-28,10])]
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
theorem conclusion : AffineWireTree.Solves t6033 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6033

namespace W113Vega13.C00.N6036
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6036
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6036.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xd920351533f14c67902,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0x904757807fee44259b2,0x110101000112,[.raw 2 0x35ddfd7 8 0x13802012d020304]⟩,⟨2,0x74f683889c6d226e274,0x110101001112,[.raw 2 0x35ddf57 6 0x13402012d02]⟩,⟨2,0x48914285efe5703245a,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x6fcca39edb07de0566,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013602]⟩,⟨2,0x7c55cb29183b60125a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x67b1df658f06584de8,0x1001020110001,[.raw 2 0x1f7f5fd 31 0x12d0201963201962e092701260196240a2132205a1f0a1e1e1d1e18039017]⟩,⟨2,0x7e2e91831c264c1158,0x1001020111001,[.raw 2 0x1f7f57d 16 0x12d02030401370132012f022402060a]⟩,⟨2,0x2b6ae938a5962f585ac,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x15141f42ebb53ba2b94,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1bc13f6cf7a94d5afde,0x1201101110001,[.raw 2 0x1f5d5fd 24 0x2933301af2d0b2a04286e20281a6e13461205d511013202]⟩,⟨2,0x57856c8dfe0f2bfde2,0x1101001020011,[.raw 2 0x177dff5 21 0x12f020a39053705320a2402200418021702160a11]⟩,⟨2,0x8b334cf8121072c2192,0x110001020011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x20204dec3912cb0cb1a,0x1001021111001,[.raw 2 0x1f7d57d 16 0x12d020602030601370132012f022408]⟩,⟨2,0x39356ac40ac01269ffa,0x110020001110,[.raw 2 0x35fff57 30 0x1320203f4383237323302932d09290b2664240182195a1801dc1706eb15]⟩,⟨2,0x8efa3bda2a461db97f6,0x210010001110,[.raw 2 0x3df7f57 24 0x1320202933301af2d0b2a04286e20281a6e13461205d511]⟩,⟨2,0x305275ac4f4efc8cbf0,0x1102001010011,[.raw 2 0x17fddf5 8 0x12f020137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6036.length) := [(0x5bbb225797595e5cce2,3,38),(0xdff61ed339526054daa,3,40),(0xa8c7930fdf5a0baab24,6,39),(0xcd563d7367878aa3e14,12,18),(0x4a760ecb15f540918198,12,43),(0xb87edc9138d97100ac66,12,53),(0x3120592d917d261519c,14,20),(0x8897f4aac78fe729d5c,14,29),(0x49d8471e8c8dfdae228,14,36),(0x5b46d827bbe4cf6b794,14,50),(0x7087aa186f6519e987e,16,56),(0xa21d349dfaf9227d9a8,17,36),(0x2138bde6b9855083a22e,17,43),(0x1e506e653a824225f94,17,56),(0x762912d792cc27a7516,18,47),(0x2b19e2dd40bde56f0eee,18,54),(0xbc5f0796f87ed660cf4,18,57),(0x13b8bb81e6db46009b2,19,47),(0x40dd945a4b2cb04d7eb8,20,35),(0xf5f2f0267f67e623ae6,20,48),(0x8832c1a3ffa5f6b8ca6,20,51),(0x484449813c8070d1662,20,55),(0x1f78e8a78003b39b50a0,20,56),(0x6ec4809e4f58c94db90,21,29),(0x346b23ead81967dea0,22,22),(0x251a1c58090031c7bb2,22,45),(0x302cd443f746dda1f28,22,50),(0x31d5b473b30b12f7e40,22,55),(0x18e28a609677e5f95ec,23,23),(0x130d442be4a89a37965c,23,55),(0x2824e7771f9b967f76,24,39),(0x106df76e3143bdf82c0,25,25),(0x1447fae19f054593050,25,32),(0xb8d895dfaaa30801e20,25,35),(0xe1d171d48c729a85bb8,25,45),(0x221dd5eae4238d3d0c94,25,57),(0x130c4a7273a80d7b0d4,26,35),(0x11862ce862c3b4847baa,26,50),(0x18a35b152831f4752d24,26,57),(0x9243bcb0a9d218a7026,27,50),(0x44cf14c1b52aa570d68,27,54),(0xd6c3e70a14d0a8f8f92,28,57),(0x5cb271350fe8380c7ca,29,51),(0xa65ab503c5dd1a1fdca,29,56),(0x2035325d3b24aec847c,30,57),(0x1da96090896546e56874,31,36),(0x1e62373239803c0beb2e,31,54),(0xb2c6dc5d0ebb83b5f08,32,34),(0x53b900a62c656fe7e834,32,36),(0x6244e22ae2deaef9e74,32,43),(0x2999acf756ba6ca96e3a,32,57),(0xbe4d48e75125bc0e7bc,33,36),(0xd8b5ed4f52bbc336540,33,50),(0x136f36230671b44cc55e,33,56),(0x3ee609b429e7061baf4,36,38),(0x1ca9836084d98aac52f,38,50),(0x38e6898653d882678e9,39,43),(0x265844ae14a689e458b,39,46),(0x1c41131992ca9281a0,39,51),(0x7a1f4b3f9a2c145f42,39,55),(0x164028f33e67e9523cb,39,56),(0x10364184428723d8cd8,40,46),(0x2002611579b3dfb3c48,40,57),(0xb8d49e238fddb98abe,41,57),(0x17f3902efd3b8b72c08,42,57),(0xe547a26b7a9db8ad77b,43,57),(0x57d2d6097d3bee90509,47,47),(0x3522e556fc8cd7e7baa9,48,50),(0x7bd6523643d9ae3aac4,48,54),(0x3e549d27aa3000a3c014,48,57),(0x84a03df26a9912a59e,50,50),(0xdcd2ad3721647f3799e,51,51),(0xbeaef47005c6ba5d265,51,56),(0x2a612e970f8271c0f833,53,54),(0x1689e8d7c9d47cc8061f,55,55)]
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
theorem conclusion : AffineWireTree.Solves t6036 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6036

namespace W113Vega13.C00.N6038
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6038
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6038.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xa8434e1c872f166598,0x1001010100120,[.raw 2 0x1f777df 10 0x13a0201310224020306]⟩,⟨2,0x3886b27a622322feed0,0x1001010101120,[.raw 2 0x1f7775f 10 0x13a0203040131022404]⟩,⟨2,0xc62b15c24c62a9bf30,0x110101001112,[.raw 2 0x35ddf57 6 0x13402012d02]⟩,⟨2,0x2da28a3889aadeae056,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0x2dc61d86d24d79d438,0x110120001110,[.raw 2 0x35dff57 21 0x5390f320a24021f041d02180210140f012d020604]⟩,⟨2,0x1c99efc807e815d9610,0x110101011021,[.raw 2 0x35ddd7d 10 0x1310224020306013a02]⟩,⟨2,0x1913fd086a16785859e,0x210010001110,[.raw 2 0x3df7f57 26 0x1320201af3302932d0b2a04292821462046136e12281105d513]⟩,⟨2,0x1038ec5db0c74f448e4,0x110101000112,[.raw 2 0x35ddfd7 8 0x13802012d020304]⟩,⟨2,0xb4b2f6f491cdde26de,0x1001020110001,[.raw 2 0x1f7f5fd 31 0x12d0201963201962e092701260196240a2132205a1f0a1e1e1d1e18039017]⟩,⟨2,0x11468aa561597bf06e,0x1001020111001,[.raw 2 0x1f7f57d 31 0x12d020304143a0a380f370f3328320f2e052c05253c240620041d32062d19]⟩,⟨2,0xd3ce18c5790277eaf2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xeb325d36733846cd24,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x18fdf81a7a9abac5dd6,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x786c9db323dbedc50c,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013402]⟩,⟨2,0xe9088341f610fad14,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0xb68cd2fc0c9823f20,0x1011011000211,[.raw 2 0x1d75ff5 8 0x136020604012b02]⟩,⟨2,0xdc3279d78421570d70,0x1102001010011,[.raw 2 0x17fddf5 8 0x12f020137020304]⟩,⟨2,0x38b30ca36aeef9ed38,0x210110101100,[.raw 2 0x3dd775f 35 0x6439193801af3702de3201fa2b062a0e2802de2401c8231e201e1f1e1604d819012f02]⟩,⟨2,0xc23ac1a1c19882522,0x110201010011,[.raw 2 0x35fddf5 8 0x131022404013902]⟩,⟨2,0xb65a1dd761c7d28960,0x1001021110001,[.raw 2 0x1f7d5fd 21 0x12d02060405390f320a24021f041d02180210140f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6038.length) := [(0x1094e7638aad53be7be,3,38),(0x3085ede68ecabddfc22,3,40),(0x71d50502d0bc8b36ee,6,39),(0x57b0ec417ea683b35c,6,41),(0x12e9e765deaa2c39b468,12,18),(0xdbbcad128ad663a6528,12,26),(0x7c6fb698106e71b5358,12,27),(0x1d7f139858ce537baaf8,12,43),(0x16531e43d49e41fee00,13,50),(0xa0ffe928be3db5ac1c,13,51),(0x924c0955290e28fcc8c,14,36),(0x184d45b5c1daf57b3b6,14,47),(0x2e7ca7cf84ac2935530,14,50),(0x46abdb6e11e7c4268a,16,51),(0x190fc7d4f4b6706eb82,16,54),(0x29449cb5ca52a406cbc,17,35),(0x69d3fcbefd78c24211c,17,36),(0x3aabf8104006fea756,17,47),(0x16a66f6fb9a8c6cee90,18,24),(0x2cfdd91f19d17a94560,18,32),(0x40ee9433faf33609c6,18,46),(0x25119c89bee84463e96,18,50),(0x159c1d58c5ec3ba33da,18,54),(0x1c72c292eb8437ae3f4,19,54),(0x3f163674e6d027d1ae,20,51),(0x1df12111be9bd9d3970,21,25),(0x286967ac31bd6c48e12,21,58),(0x1079e3824977aef960c,22,22),(0x54e5642b57f66f9a902,22,45),(0xbba8dbedda90da07ac0,24,35),(0x8171379844f0a0bc370,24,36),(0x58db236aef4bf376e,24,40),(0xf2e0c16121eb116ff0,25,32),(0x1ffd87ca4bbceec0290,25,58),(0x5bb56911a7e18bf1158,26,50),(0x1b3977913bfcfe5f354,27,36),(0x2480848c13973d1c44c,27,50),(0x2565498e819563538d6,28,50),(0x25d5da2332de574dc0,29,40),(0x30bc5561128bf885310,29,44),(0x706fcbd792ef307ddda,29,46),(0x92d22cf2de2010a630e,29,51),(0x6497fed497ab55a51fa,29,55),(0xda7ecac844f2a29434,30,32),(0x13f57172ce8cad677a0,31,46),(0x2e7609b84496d0b5416,31,50),(0x386fdd736371f965a1e,31,54),(0xcbc1033a185e4cf38c,32,32),(0x26316c8d4583e12e8dc,32,36),(0x31e7b51453b06a4391c,32,56),(0x180c588d9b8d35e8ce1c,33,36),(0x442e708a42015599772,33,50),(0x12159b4fa085ac1e756,35,38),(0x255397391f7d69e1dee,35,58),(0x27e27f3d97ca42729f4,36,38),(0x4d552bb930ff8b9af6,38,50),(0x3323cf31f1c36d8576,39,43),(0x55aea4b472c7274194,39,50),(0x3c4e7e3e034f2666de,39,55),(0x51860dccef255887e7,39,56),(0xa81de13b77e08373fc,39,57),(0x23c002d842db609346,40,45),(0x1319713516d108e2bc4,40,46),(0x1e2b0a053c8e969ee6,40,50),(0x9ffceaac6e37a9cfb2,40,54),(0x623406954cea624d93,40,55),(0xc2e36acf09b6952638c,47,47),(0x1591f04f23cd8924d4,48,54),(0x7b5c283163400af2c22,52,54),(0xe491e0e9d84bc813d34,54,56),(0x1b2cdfd13597e02cc9e,56,56),(0x4075ebe46ae7b745246,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6038 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6038

namespace W113Vega13.C00.N6039
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6039
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6039.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x6ffcd4b54ed3cce1d42,0x110101011002,[.raw 2 0x35ddd7f 6 0x13a02013502]⟩,⟨2,0x7729d1c37f18e54d2c0,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0x78b813dd903c84b712e,0x1001010100112,[.raw 2 0x1f777d7 6 0x13502013a02]⟩,⟨2,0x78c5fbc5a6355e45cd0,0x110101001112,[.raw 2 0x35ddf57 6 0x13402012d02]⟩,⟨2,0x263cbe4ccc53fa6f9b8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb61167f463c1ccad60,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x9dc5685db1ee95e800,0x110101000112,[.raw 2 0x35ddfd7 8 0x13802012d020304]⟩,⟨2,0x2b7bf8a030ad9f9c78c,0x110120001110,[.raw 2 0x35dff57 21 0x5390f320a24021f041d02180210140f012d020604]⟩,⟨2,0x4e561413c368b3387ec,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x4fd4adaf0579cc586b4,0x1201001010011,[.raw 2 0x1f7ddf5 35 0x12f026439193801af3702de3201fa2b062a0e2802de2401c8231e201e1f1e1604d819]⟩,⟨2,0x393f77239178b3cdce6,0x1102001010011,[.raw 2 0x17fddf5 8 0x12f020137020304]⟩,⟨2,0x274aaa08eb0708680ee,0x210110101100,[.raw 2 0x3dd775f 35 0x6439193801af3702de3201fa2b062a0e2802de2401c8231e201e1f1e1604d819012f02]⟩,⟨2,0x39b148e267c96b7b984,0x1001020110001,[.raw 2 0x1f7f5fd 31 0x12d0201963201962e092701260196240a2132205a1f0a1e1e1d1e18039017]⟩,⟨2,0x1eb250dfccc558ab8fa,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0x407b9e7e57802acd75e,0x210010001110,[.raw 2 0x3df7f57 26 0x1320201af3302932d0b2a04292821462046136e12281105d513]⟩,⟨2,0x35723212fe21ce59ee,0x110020001110,[.raw 2 0x35fff57 34 0x1320201e1383237323302932e02932d0b2a092964246e2014195a1801dc1706eb19]⟩,⟨2,0x36b60678f25b40d60,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6039.length) := [(0x42b82dd2e2f8d119a1c,3,38),(0x63703b9768c213b11f4,3,40),(0x1d06ad73f085089cd3e0,6,29),(0x2e8ecd9b9ab8e52242a,6,39),(0x1f92dcace89c4fe1d24,12,18),(0x16391d5daac91f2cd910,12,26),(0xdd93cf5b2e0751b7994,12,31),(0x1dec025e5207a837f318,12,43),(0x3882844279a62e704d54,12,53),(0x2c1a1158e3213af5d24,14,25),(0x219f2451ab5a981ff00c,14,36),(0x37e998c98db53e669f4,15,50),(0x57dc99468450323d854,16,43),(0x248936873393c3b4742c,17,36),(0xd29bda4d639e618cc4a,17,47),(0x22fb52ec9551ee52cb8,18,24),(0x22b048eaf445f873490,18,46),(0x14c4970879956ae2b6ce,18,54),(0x41b3e6d8eb1aadccc0,19,47),(0x12128799856c5eb127e6,19,54),(0x11a493769b5f89125c20,20,51),(0x36457fd8c3e628680a0,20,56),(0x1484b96ec7f0cdb09860,20,57),(0x87155986ec785d673ce,20,58),(0x2423bd15ed1d4bf5ba4,21,25),(0x165a4d04fe4e503d7cd2,21,55),(0x5a2fd0e3f3f46f575e4,21,56),(0x133a3bbffa4e4bc8966e,22,50),(0xc74bf8d8b187e6d4e2c,22,54),(0x167b4c85ea5bd91ead74,24,35),(0x9c505d2f6ea0edab7f4,24,36),(0x1e699fe7c023c03b4fc,25,32),(0x34422a3efab194aff6fc,25,35),(0x7b64b882ec4be149c0,25,42),(0x5bd6717a957f13abc16,25,45),(0x168576a523da2e7a53bc,25,55),(0x59f9c67c84fd75c3dc8,26,36),(0xec258037f0766c11b3c,26,50),(0x1be5c292c43c2e25af3c,27,50),(0x44c91469bd8663dd70,29,29),(0x2e26054bd98f905b948,29,44),(0xfd837ae938571b74a46,29,51),(0x3022c9fad701b8f5674,29,52),(0xf5c7a1b8ec18ea26284,29,57),(0x175bd109f7d9e7f3501e,29,58),(0x21526e95e25ab2b4f4d0,31,36),(0x3f88b26b75b7d44b748,31,50),(0x637140b31a9209bed74,32,34),(0x357543f35bfefa7051e8,32,36),(0x10ab3840a39073add8e,32,39),(0x231946daa31c808c6b56,32,43),(0x1f71c697367ec47d12a8,32,53),(0x6692859720766a8ba80,33,36),(0x4a23f0f029a607f20c8,33,50),(0x93f1ff4eecf299ec66,36,38),(0xfd858e126050424a92,38,50),(0x9c08b2cb3bea8caa7f,39,43),(0xe05360992411867f82,39,49),(0x145fdf15f92af4011a6,39,52),(0x814d80b2ee7e2ababf,39,55),(0x15b37f4d94a322b8a50,39,56),(0x10824399f0e5d0414,39,58),(0x9fb4e4c0cfb42f0ae7,40,46),(0x2df10c75896e9d18f,40,50),(0xf53f103883d55b0413,40,58),(0xe3f6d06be4ccc7875c,42,46),(0xec8dadd7cbd9357009,42,50),(0xb92b6844304fff7fa10,43,47),(0x35f49eb689b46bcf8f59,47,47),(0x2a32ca99e3a3f766c7b9,47,53),(0x10a42bc09a339af88eab,48,54),(0x2fc6d3e3de753f8fafca,52,54),(0x1e3586683bde39343484,53,54),(0x54d4d556e0867ceb292,56,56),(0x29a5323d2cb0f34d7ee3,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6039 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6039

namespace W113Vega13.C00.N6040
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6040
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6040.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2da37,0x110101001112,[.raw 2 0x35ddf57 6 0x13402012d02]⟩,⟨2,0x382b4,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012b020604]⟩,⟨2,0x1be1c,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013602]⟩,⟨2,75913,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020604]⟩,⟨2,0x2af72,0x1001010121100,[.raw 2 0x1f7775f 10 0x1380202040131022404]⟩,⟨2,19961,0x110101020011,[.raw 2 0x35ddff5 10 0x1310224040138020204]⟩,⟨2,0x18c63,0x210010000111,[.raw 2 0x3df7fd5 27 0x1300232380f330a2f0227142406210a20041d06130e1204115517]⟩,⟨2,39678,0x210010101110,[.raw 2 0x3df7757 19 0x3c32192b01293c230a220c1e0a165a0f013302]⟩,⟨2,20744,0x1100201010011,[.raw 2 0x17fddf5 12 0x12f02240401380137013406]⟩,⟨2,35037,0x1102001010011,[.raw 2 0x17fddf5 10 0x12f0201380137013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6040.length) := [(9543,0,0),(19881,0,1),(21001,0,2),(19673,0,3),(19489,0,4),(20034,0,5),(19418,0,6),(19239,0,7),(19867,0,8),(19829,0,9),(19299,0,10),(19270,0,11),(19843,0,12),(0x1c00e0,0,50),(0x254268,0,56),(9864,1,1),(19232,1,2),(19780,1,3),(19894,1,4),(19564,1,5),(19651,1,6),(19636,1,7),(19523,1,8),(19646,1,9),(19734,1,10),(19797,1,11),(19608,1,12),(0xfb5f1,1,35),(9802,2,2),(20086,2,3),(19011,2,4),(20362,2,5),(19176,2,6),(19952,2,7),(19623,2,8),(19691,2,9),(20617,2,10),(18846,2,11),(19663,2,12),(0x2605a4,2,36),(0x2d63b2,2,50),(10005,3,3),(20081,3,4),(19781,3,5),(19374,3,6),(18996,3,7),(19723,3,8),(19700,3,9),(19543,3,10),(19554,3,11),(0x372c4f,3,12),(0x48a0ef,3,35),(0x23c879,3,36),(0x87cc8,3,50),(0x21db36,3,51),(0x381cd,3,55),(10358,4,4),(19114,4,5),(19581,4,6),(19075,4,7),(19551,4,8),(19471,4,9),(19402,4,10),(20397,4,11),(19321,4,12),(10081,5,5),(19365,5,6),(19638,5,7),(19760,5,8),(19734,5,9),(19958,5,10),(19007,5,11),(19777,5,12),(10017,6,6),(20034,6,7),(19649,6,8),(19609,6,9),(19609,6,10),(20016,6,11),(19676,6,12),(0x60ec8,6,32),(0x1cc87,6,39),(0xda514,6,43),(0x22cf0,6,51),(0xd4e74,6,55),(10096,7,7),(19748,7,8),(19712,7,9),(19493,7,10),(19566,7,11),(19861,7,12),(9842,8,8),(19652,8,9),(19840,8,10),(19571,8,11),(19660,8,12),(9832,9,9),(19812,9,10),(19553,9,11),(19652,9,12),(9721,10,10),(19311,10,11),(19839,10,12),(0x9f496,10,52),(10213,11,11),(19506,11,12),(9857,12,12),(60088,12,25),(0x34aae7,12,43),(0xe39f1,12,47),(0x1a7c71,12,52),(0xdfde4,12,53),(78259,14,56),(59091,18,29),(0xa05ac,18,54),(0x127f8a,21,36),(0x1cd46,21,56),(72867,22,29),(0x8e640,22,50),(0x2a697,22,55),(0x1d964,22,56),(0x2a480,23,36),(636,23,39),(14374,24,39),(0x6ece0,24,50),(0x49a06,24,56),(0x16f928,25,35),(9495,25,40),(0x4c073,25,51),(25090,25,55),(0x8a5ab,26,36),(75771,28,29),(0x7264c,28,36),(13238,29,29),(0x5df09,29,35),(0x2ebc1,29,44),(0x2b299,29,52),(2516,31,39),(0x68ccd,31,50),(0x3f85d,31,56),(8542,32,32),(89785,32,36),(0x5d3cc,32,43),(0x50943,32,50),(73701,32,52),(0x89e10,32,56),(0x46062,33,35),(0x152f44,33,36),(0x73727,35,46),(0x1010f6,35,50),(74480,36,38),(2015,36,39),(0x464fc,36,44),(0x3a041,36,55),(28374,39,43),(26827,39,46),(21719,39,48),(26448,40,52),(76049,43,50),(0x1a03a0,44,54),(0x11c33e,45,56),(13262,46,51),(0x5c70c,48,56),(0x186ce0,53,54),(99221,54,56),(0x4f220,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(935,![39,-12,-40,14,-6,0,-5,15,-6,-6,30,2,-8]),(489,![15,9,12,33,28,6,-24,-40,-1,-1,3,-4,-9]),(60712,![2,1,0,3,-2,-4,-1,0,2,2,-2,1,4]),(12655,![2,-1,4,0,-4,3,-1,1,1,1,2,-4,1]),(1538,![19,-9,40,3,-38,32,-14,8,6,6,18,-38,9])]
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
theorem conclusion : AffineWireTree.Solves t6040 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6040

namespace W113Vega13.C00.N6043
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6043
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6043.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x20a18,0x100101211000,[.raw 2 0x37ddd7f 23 0x13602053705330530052d052b021d0216041502140f13]⟩,⟨2,46833,0x110101211000,[.raw 2 0x35ddd7f 8 0x136020a04013502]⟩,⟨2,0x2d38b,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53705330530052d052b021d0216041502140f13013602]⟩,⟨2,8547,0x110121000111,[.raw 2 0x35ddfd5 26 0x3730372e032a6e24082116201e1f1e1b0819080f01cd15013802]⟩,⟨2,53108,0x110101002111,[.raw 2 0x35ddfd5 6 0x13402013802]⟩,⟨2,55174,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201370133012c06]⟩,⟨2,9251,0x1211010000111,[.raw 2 0x1d77fd5 23 0x5380a330f30052f052b02160414040e0a0a1413013602]⟩,⟨2,84126,0x110101001112,[.raw 2 0x35ddf57 6 0x13402012d02]⟩,⟨2,0x2bf39,0x1001010121100,[.raw 2 0x1f7775f 10 0x1380202040131022404]⟩,⟨2,71424,0x2101101010001,[.raw 2 0x375ddfd 6 0x13302013702]⟩,⟨2,25463,0x1201101111000,[.raw 2 0x1f5d57f 28 0x193819377d361933642f012704260a1d281432120a11029317013002]⟩,⟨2,1344,0x1001020111000,[.raw 2 0x1f7f57f 26 0x138023730372e032a6e24082116201e1f1e1b0819080f01cd15]⟩,⟨2,16781,0x1001010121000,[.raw 2 0x1f7777f 21 0x138020530052f0a2402210220021d021802150a11]⟩,⟨2,31398,0x210010000111,[.raw 2 0x3df7fd5 28 0x13002193819377d361933642f012704260a1d281432120a11029317]⟩,⟨2,86132,0x110020000111,[.raw 2 0x35fffd5 28 0x1300232383236642e03270226322414200a1d0a183217141401e117]⟩,⟨2,11512,0x1001010112000,[.raw 2 0x1f775ff 6 0x13802013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6043.length) := [(20081,0,0),(40393,0,1),(40172,0,2),(40283,0,3),(40371,0,4),(40554,0,5),(40546,0,6),(40202,0,7),(40316,0,8),(40417,0,9),(40394,0,10),(40233,0,11),(40157,0,12),(4542,0,55),(0xeb6ed,0,56),(20168,1,1),(40359,1,2),(40298,1,3),(40310,1,4),(40267,1,5),(40353,1,6),(40387,1,7),(40342,1,8),(40333,1,9),(40331,1,10),(40368,1,11),(40356,1,12),(0x1169cd,1,51),(20123,2,2),(40391,2,3),(40411,2,4),(40478,2,5),(40538,2,6),(40162,2,7),(40398,2,8),(40373,2,9),(40414,2,10),(40291,2,11),(40161,2,12),(0x1a6502,2,36),(0xdcd63,2,55),(0xdcb94,2,56),(20197,3,3),(40310,3,4),(40327,3,5),(40327,3,6),(40309,3,7),(40393,3,8),(40304,3,9),(40363,3,10),(40388,3,11),(40326,3,12),(0x1db96b,3,36),(0x2b55fe,3,48),(20035,4,4),(40263,4,5),(40079,4,6),(40615,4,7),(40268,4,8),(40363,4,9),(40273,4,10),(40396,4,11),(40592,4,12),(20053,5,5),(40062,5,6),(40568,5,7),(40274,5,8),(40249,5,9),(40222,5,10),(40421,5,11),(40561,5,12),(20032,6,6),(40638,6,7),(40319,6,8),(40310,6,9),(40244,6,10),(40491,6,11),(40665,6,12),(38024,6,39),(19974,7,7),(40375,7,8),(40350,7,9),(40452,7,10),(40213,7,11),(39985,7,12),(20183,8,8),(40318,8,9),(40330,8,10),(40391,8,11),(40394,8,12),(20154,9,9),(40335,9,10),(40346,9,11),(40345,9,12),(0x2a2877,9,36),(20137,10,10),(40397,10,11),(40469,10,12),(0x9865e,10,29),(0x49182,10,36),(0x481d9,10,47),(20150,11,11),(40210,11,12),(19985,12,12),(376,12,24),(0x16eb80,12,33),(0x30dd9,12,45),(0x149bca,12,46),(3003,14,50),(0x3f2da,17,50),(27662,17,51),(79983,19,51),(13165,20,36),(0x7da43,21,36),(0x4a050,22,29),(0x5e2aa,22,36),(0x5f1f8,22,45),(0xbfc63,22,55),(0x3621d,23,56),(38874,24,32),(0x3d819,24,36),(16450,24,39),(19212,24,43),(0x670d4,24,55),(0x320c7,24,56),(53495,25,51),(66278,25,56),(0x23c29,26,55),(54495,26,56),(64525,27,56),(54734,28,50),(94668,28,51),(24512,29,29),(0x190d3,29,36),(0x33998,29,45),(0x6478c,29,46),(0x67b60,29,48),(87223,29,51),(0x4e2af,29,52),(0x2ada1,31,50),(0xf6037,32,36),(1746,32,39),(0x1b8fb,32,43),(13015,32,47),(0x306d1,32,50),(50180,32,51),(0x50935,32,54),(7343,33,39),(0x2fef3,33,50),(38885,33,55),(0x2d53d,34,46),(0xdd115,35,50),(0x190707,36,52),(26246,39,51),(4375,40,46),(1611,41,51),(7388,42,46),(0x799be,43,56),(0x37a64,45,46),(0xfddb0,48,55),(63791,50,50),(0x74e0b,50,54),(0x211bcb,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x19b2b,![4,-1,-4,3,0,0,-1,-1,0,0,3,0,0]),(797,![8,30,11,7,9,10,-24,-40,-10,-1,-16,8,13]),(1295,![26,-5,21,-3,-24,-32,-38,40,-8,-4,-15,14,40])]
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
theorem conclusion : AffineWireTree.Solves t6043 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6043

namespace W113Vega13.C00.N6045
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6045
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6045.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x17f790967891f2c,0x110101011002,[.raw 2 0x35ddd7f 6 0x13902013502]⟩,⟨2,0x124a79a4fedf194,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5300a22021d0218021604150a0c0f0f013602]⟩,⟨2,0x61c4ea5e5e3fac,0x1001010200111,[.raw 2 0x1f77fd5 8 0x135020136020a04]⟩,⟨2,0xd99eb55cbcbcf4,0x110101001112,[.raw 2 0x35ddf57 6 0x13402012d02]⟩,⟨2,0x55dde7b096a272,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x7a854474dfb490,0x110101000112,[.raw 2 0x35ddfd7 8 0x13802012d020304]⟩,⟨2,0x88ced393d8b66c,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020136020c020906]⟩,⟨2,0x17dc7aa6033207a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xbcf3359f333ce8,0x101101210001,[.raw 2 0x375ddfd 12 0x1380136012d020908013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6045.length) := [(0x374731ca6f2e09c,3,57),(0x1b281370fb8b4d0,10,20),(0x29ed7de61a0892c,12,22),(0x9f4546c040509c,13,46),(0x194cdfc21a46ace,13,50),(0x1e12e04474e2f0,14,29),(0x47976028a7840f8,14,36),(0x59cb2f605ace18,15,36),(0x125926118d6d738,16,51),(0x9a8b6cd4ad5110,17,29),(0x74c2196b5452e4,18,24),(0x69bd1baa36b89c,18,45),(0x16065eb1f77d9a,18,50),(0x2e95875bc103184,18,51),(0x1326d10cab6320,20,32),(0x145a834f5a82708,20,50),(0x478e985746d46,20,51),(0xa0dd6381af37c4,20,55),(0x4155c402f4d8980,20,57),(0x1038a8f8a7d75e0,21,29),(0x339a15710253c4,22,24),(0x7d4555901582b0,22,29),(0x5ed6867ef905d0,22,50),(0x1528b1b428ea148,22,55),(0x12f33652e3e1c88,23,29),(0x432657cef407ce,23,45),(0x19b3bd2faeecc26,23,50),(0x105d2101502600e,23,51),(0x179901f7445acb0,23,57),(0x2ad5a1de20b8e0,24,29),(0x6be605eafd29230,24,36),(0x47fec38f4946f6,24,39),(0x1ea369cd699510c,24,47),(0x41f52d5b8651202,24,54),(0x4ca4642a5af4b62,24,55),(0x420defd44074a0,24,56),(0x3cf7593d7746022,25,45),(0x85a4382dac9220,26,29),(0x12db9c0ea939200,26,45),(0x2500895dea510e4,26,50),(0xbf596985bce42e,27,50),(0x7e5e078285a7a8,28,45),(0xf97904a562b498,29,31),(0x11732d23f434ef4,29,33),(0x56a717cd64c4e4,29,46),(0x1c0850f7309fe06,31,45),(0x1cdea91180345f4,31,50),(0x3f0a76c173e9724,31,51),(0xd0ccb1d64495c58,32,36),(0x2ecfd4760aa9a4,32,39),(0x524eadf480cba84,32,53),(0x587b94a6e902aa0,32,54),(0x3b12e8c2d29bb60,33,36),(0x4a3b9861e9d0b42,33,50),(0x157b12fd17fba2e,33,51),(0xc07863d4dd4f14c,36,46),(0x42bffa8fd82d716,36,48),(0x7822fa9cdd2d9e6,36,55),(0x3d69794065e27a,36,56),(0x1e7fa11b95,38,39),(0x50ebf472059a8,38,44),(0x3b4b474e8f578f,39,46),(0x29910e290fe41f,39,50),(0x69d55e0d50d923,39,56),(0x453b2b17c5046c,40,50),(0x263b3ddbf3f974,40,57),(0x11ae9d5cbca908,41,46),(0x2341b709747b,41,50),(0x6c29367a34de14,42,46),(0xf811ac8c0c499,42,50),(0x5f70777bc56ebb,42,56),(0x394cc1d5d150c32,43,47),(0x38bf0d538e9aed9,45,53),(0xb214d6111d5061,45,54),(0x3250156ad113bcc,46,46),(0x668864e27aa6300,47,47),(0x36b11055898461c,47,55),(0xdf1438c643c293,48,48),(0x2b5f820ba30b0bb,51,54),(0x9548f9c46cca65d,52,55),(0xaeedb28a3143264,53,55),(0x104d811756cd46e,54,57),(0x45917f0802af310,57,57)]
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
theorem conclusion : AffineWireTree.Solves t6045 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6045

namespace W113Vega13.C00.N6046
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6046
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6046.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x7fd87281aededbbe4,0x1211010000111,[.raw 2 0x1d77fd5 21 0x5390a3305320530021d0416020f020e0f11013602]⟩,⟨2,0x225a42d809c17898d2,0x1001010101120,[.raw 2 0x1f7775f 10 0x1390203040131022404]⟩,⟨2,0xc0a628b727b3bf42e,0x110101001112,[.raw 2 0x35ddf57 6 0x13402012d02]⟩,⟨2,0x1217874b0d3c248c28,0x1001010200111,[.raw 2 0x1f77fd5 8 0x135020136020a04]⟩,⟨2,0x43213d38bad339054,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5390538052d021d04160215020f0f0f013602]⟩,⟨2,0x4f78808d8611c3b14,0x210010001111,[.raw 2 0x3df7f55 16 0x1340132012d06013901360133020a08]⟩,⟨2,0x179b7176e52d672afc,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020136020c020906]⟩,⟨2,0xe71a74ba0d671fdb0,0x110101010021,[.raw 2 0x35dddfd 10 0x1310224040139020304]⟩,⟨2,0xc2cf6f00b1e459522,0x110101011021,[.raw 2 0x35ddd7d 10 0x1310224020306013902]⟩,⟨2,0x84a5cab6ce8cdfeba,0x110101211001,[.raw 2 0x35ddd7d 12 0x1360134012d020a08013902]⟩,⟨2,0x1cd99448594de6d8b2,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013402]⟩,⟨2,0x126f211723656d50,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0x599bbc9ed0be3ed70,0x1001020110001,[.raw 2 0x1f7f5fd 31 0x12d0201963201962e092701260196240a2132205a1f0a1e1e1d1e18039017]⟩,⟨2,0x1ffacd14f4467665ce,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4abb53bf0f2a8de30,0x100101211001,[.raw 2 0x37ddd7d 12 0x1360134012d060139020a04]⟩,⟨2,0x6102fc39b7cd32932,0x101101210001,[.raw 2 0x375ddfd 12 0x1380136012d020908013702]⟩,⟨2,0x938fda88f8f2e5110,0x100101211000,[.raw 2 0x37ddd7f 19 0x1360205390538052d021d04160215020f0f0f]⟩,⟨2,0x765a29ec6c7bb5fc6,0x111001010021,[.raw 2 0x357ddfd 10 0x1310201390224020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6046.length) := [(0x79e709427d15dd5d8,3,18),(0x5158d976aded4a0de,3,40),(0x8050cb22dd12e904cc,10,29),(0x536c784bfa87e77588,10,31),(0x106eb22ae7f35ffce4,10,40),(0x219f4ea066644c02b4,12,26),(0xb6bf718cf6ecc82eb0,12,33),(0xbee6c897a3ecc25e84,14,36),(0xb553eaaf78685208,14,40),(0x1d58ac7080e6481d8c,14,46),(0x167e5377067d90e10a,14,50),(0x21e591f3534e3ba924,14,55),(0x42f1ed9be00263178,15,50),(0x12c29ffa4d1984118,16,50),(0x19d98679788fd18760,17,47),(0x6d3ae7bdcb68f1be,17,54),(0x363f8432878bcbc91c,17,55),(0xa1a7ad47c0e43a1f4,18,24),(0x348921eeee025c85d2,18,50),(0x5eeac301880590042,18,51),(0x161cd11bf6fc229bc,21,21),(0x1677f8adc9cf52db04,21,36),(0x25a3b2ec4301be56a,21,39),(0x1c4edb3315f0b4864,22,40),(0x35fc665175cf9730f4,22,50),(0x26dfb83d6af255f722,22,54),(0x523647746a8f358296,22,55),(0x13280731322ffff94,23,40),(0x2868dc8bcef2d82fe2,23,45),(0x6ce5c26863ad350b4,23,51),(0x20bdb098150eebe408,24,29),(0x491d19fec35cd726e0,24,36),(0x4194002769e96e7f2,24,39),(0x1d5254bc304cb6b42,24,40),(0xefca2709e5c45b3de,24,47),(0x13cf104b9ccd9fd622,24,51),(0x7a84876ad4924fff76,24,54),(0xb74d9e727491690034,24,55),(0x45877694fac4632c42,25,45),(0x2cdcef854af0565c8e,26,45),(0x5f3eec3ec9e0e9ebc,26,50),(0x21e6254792388969c8,26,51),(0xcf1497607332230b0,27,36),(0x296a84ace3d6d3cf0,29,29),(0x3fe774b433e99ca5aa,29,46),(0x18f5a5f8a69e615b6a,29,51),(0x30db5dd2e65b29b64c,29,56),(0x1beb48771841eeb748,31,36),(0x346e6823b7d8cfc31c,31,46),(0x703ca87e0894188dda,31,50),(0x142969043e4e771028,32,36),(0x23f0ad15139624e674,32,45),(0xa3bc835cdba9a09572,32,54),(0x18a118c4e0736fd444,32,55),(0x9155a0b23dedcb4d40,33,36),(0x98c05fcd74f922246,33,45),(0x31fd2f8bdca1b42a54,33,50),(0x65e8c55c3682e8968e,33,51),(0x2b69524343267faba,36,38),(0xf6a8e123e095d4890e,36,56),(0xdfb80a6f082f80a8b,38,56),(0x6c261a267186a6f61,39,51),(0x1cbeef07532028777,40,46),(0x65523c45cf6746c42,40,50),(0xf773776f8e9e32cfb,40,51),(0xc1e4d019e1200bdc8,43,47),(0xe6f23bc3bd4e0b371,44,46),(0x3a58c08efb3a53c9f2,45,45),(0x160777ce6386d9a33f,46,48),(0xcb25d634eb045101ee,46,56),(0x8077dfaf1460aa149f,47,47),(0x8c0bf08d3f2d8d1df,48,55),(0x636e6d339fa78b7121,51,54),(0x28d2643d00ed3d14e7,57,57)]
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
theorem conclusion : AffineWireTree.Solves t6046 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6046

namespace W113Vega13.C00.N6048
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6048
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6048.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1afb460b292b9b612380da,0x110101011002,[.raw 2 0x35ddd7f 8 0x138020a04013502]⟩,⟨2,0xa61d7f239c7e5ca7640322,0x100101011002,[.raw 2 0x37ddd7f 21 0x138020530052d052b021d0216041502140a0c0f11]⟩,⟨2,0x2e5eb0620c66ee20601546,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1254e7aa4328a34763e59e,0x110101001112,[.raw 2 0x35ddf57 6 0x13402012d02]⟩,⟨2,0xe0d0b4888062db3d15686,0x1001010200111,[.raw 2 0x1f77fd5 8 0x135020136020a04]⟩,⟨2,0x45ec8194a159d800cec748,0x1011010200111,[.raw 2 0x1d77fd5 21 0x530052d052b021d0216041502140a0c0f11013602]⟩,⟨2,0x211c59b79320e94ebc679c,0x110101211000,[.raw 2 0x35ddd7f 8 0x136020a04013502]⟩,⟨2,0x3d5b5273dc13e66962a2ac,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x361c4c32258eb54ba67e8c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x29f6420bb27b35fedb9244,0x101201010001,[.raw 2 0x377ddfd 19 0x137020532142402200219021604140a0c0f0f]⟩,⟨2,0x127a8fc26cd6accf517a4a,0x1010210101110,[.raw 2 0x1df7757 19 0x532142402200219021604140a0c0f0f013702]⟩,⟨2,0x241dc56b6c6d8c02c1d04c,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0xe24ebd72f7fa5921ffcc0,0x210010101110,[.raw 2 0x3df7757 19 0x3c32192b01293c230a220c1e0a165a0f013302]⟩,⟨2,0xd9e2156045af823b0cbc2,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6048.length) := [(0x173bedd2c0308368b79a5e,10,40),(0x2536bbd8d56bfb65b17d110,12,16),(0x5711f1655bbd76eab9cbcc,12,18),(0x1390801f3ec7c072c7c1d4c,12,26),(0x8fa57bdc52a086d6f8d24c,12,33),(0xcec8f41a94c1537849e30,12,40),(0x523bba90daa33d7fb3524a,13,50),(0x9c52518f3156a567486f66,14,46),(0x1c65a689caba5aee03a0e,14,55),(0x44d6fe84f750a20f5d6fcc,15,36),(0x1e26b4a51eeaafced16926,17,47),(0x1fa19fc1b9e0860dbaaf54,18,24),(0xf00c6fff93a375bea34cba,18,56),(0x12def718c11368de5eb466,19,47),(0x4ef02a8bb0e037487d2c00,20,24),(0x31e3e71a7696a7035122a4,20,32),(0x5c7ab691b430d0ffda10,20,38),(0xc2e16a71d38fda3d9a7f62,20,46),(0xd358a4847ece3c489a23d4,20,50),(0x1bdfd7503fa48a5575e9a0,20,56),(0x22a27ec21cb4210138efd4,21,21),(0xbf91885af0e4a4c1264b0,21,25),(0x125ce3b5d774090f6e35cc,21,32),(0x77559911efc508c3d7394,21,42),(0xcbe0926a189860c9ce53ae,21,45),(0x43946cf30ea54a066c31da,21,48),(0x4fbe8d28628b9ba74ef5a8,22,24),(0x49fef8a789e3ca8bac5ca4,22,29),(0x13c1083d2e1b363130f1608,22,45),(0x7abb9d3c614875881aecf0,22,50),(0x7872d2b4cc0f55c0578e9c,23,29),(0x7c9fed687e696e6dc66228,24,25),(0x908bb66fdae58f6945a06,24,39),(0x792d8ae6872696e76ba08,24,40),(0x4628fb2c6508f4d77b3be6,24,50),(0x140a9c51b5cc2c12aabb52c,24,54),(0x1c0cdf296dfda867eed23ac,24,56),(0x3599bb3ea18553a08cce70,25,32),(0x263f7197b386974bd0e8,25,42),(0x30037a24aa82ca05085a10,25,45),(0x34b40e97e8c60d10974d10,25,48),(0x153d2dd831748366c6702e8,26,36),(0x3f8c65d472147ced5e7c60,26,45),(0xf24a4aaa74643fcd285998,26,47),(0xd8ddae2f85f55537eaa79e,26,50),(0x31768e90f660dafb62e324,27,46),(0x3a30f3c0dad46f7eeca600,27,50),(0x1c0c6f29e2c920aee1cc74,29,29),(0x32057ce81818a5896c8c10,29,31),(0x1807a3cf26218dfd58aa38,29,33),(0x646a7079a91c1a60c29fc,29,38),(0x11ff12c84e84281e0bb84,29,40),(0xcebc41580afdf02b5f4c92,29,44),(0x246b9ab1159a666fc7a374,29,46),(0xe4866655869835d28bcd80,29,56),(0xeb51189fc50f280dd388e0,30,36),(0xe0d42483022d0edcea543a,31,50),(0x45394d554e1db5c8537dc4,32,32),(0x12e608c75f25b06d0e262b8,32,34),(0xa8c2b8c50de6d775fe4cc,32,42),(0x5ab7aa64ce7a1c47986b7e,32,54),(0xb3bac5bccc99f415cdd2a8,33,36),(0x709b0d2ee8007fa0ad72ee,33,50),(0x45cdbf86b71fbe3846a308,33,56),(0x176de7b367f369828786ee,36,38),(0x4eaf0c8e481bee7430bba,36,40),(0x285223493d84bcc9fb791,39,51),(0x11c77b15270a87d9160863,39,55),(0x5a4b6ee1b89fb76520826,40,45),(0x2ce4d02c413fba7d8ff05e,40,50),(0x2649c09d1c76597a23087d,40,56),(0x256c8c48c53255c9308fd6,41,46),(0x26d43a0e3c5f5acc103c8,42,46),(0x2e3a425c119c9795d1943,42,47),(0x5657e1a9b2f0dc821923,42,55),(0x4971073ab84b38a8b1e78,43,43),(0xe43f297c1fd645cb1fe3b3,45,45),(0x4d1b2e70588878be6ce98,48,48)]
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
theorem conclusion : AffineWireTree.Solves t6048 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6048

namespace W113Vega13.C00.N6049
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6049.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,80949,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,23417,0x1211010000111,[.raw 2 0x1d77fd5 31 0xf38283314321930052f052d052b061d04180e160410020f0a0e411b013602]⟩,⟨2,56686,0x1001010200111,[.raw 2 0x1f77fd5 8 0x135020136020a04]⟩,⟨2,96013,0x1011010200111,[.raw 2 0x1d77fd5 27 0x2338053305301e2d052b012a0a240a21021d101604154b17013602]⟩,⟨2,0x362e7,0x110101001112,[.raw 2 0x35ddf57 6 0x13402012d02]⟩,⟨2,0x340a3,0x100101211001,[.raw 2 0x37ddd7d 10 0x1360134012d06013802]⟩,⟨2,0x1b406,0x1011010200110,[.raw 2 0x1d77fd7 10 0x1380201360134012d06]⟩,⟨2,12992,0x110101211000,[.raw 2 0x35ddd7f 8 0x136020a04013502]⟩,⟨2,10270,0x102101011001,[.raw 2 0x37ddd7d 8 0x137020304013802]⟩,⟨2,71122,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013402]⟩,⟨2,0x18dd8,0x211010000111,[.raw 2 0x3d77fd5 25 0x23385f3723325530012701260a1d0a1a181678130136020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6049.length) := [(6711,0,0),(15464,0,1),(15422,0,2),(13917,0,3),(15155,0,4),(14823,0,5),(14149,0,6),(13487,0,7),(14136,0,8),(14717,0,9),(14443,0,10),(13548,0,11),(14342,0,12),(6506,1,1),(13088,1,2),(14831,1,3),(13473,1,4),(14281,1,5),(14709,1,6),(15653,1,7),(14108,1,8),(13889,1,9),(14473,1,10),(14978,1,11),(14395,1,12),(6522,2,2),(14990,2,3),(13528,2,4),(14168,2,5),(14515,2,6),(15568,2,7),(14172,2,8),(14103,2,9),(14470,2,10),(14996,2,11),(14391,2,12),(0x35e47,2,29),(0x159272,2,54),(7016,3,3),(14517,3,4),(14386,3,5),(14518,3,6),(13884,3,7),(14638,3,8),(14231,3,9),(14231,3,10),(14305,3,11),(14369,3,12),(0x412fb1,3,36),(10133,3,40),(0xaee6f,3,45),(0xdc492,3,51),(0x2a5d77,3,55),(6796,4,4),(14169,4,5),(14832,4,6),(15155,4,7),(14236,4,8),(14075,4,9),(14346,4,10),(15023,4,11),(14349,4,12),(0x1c7098,4,50),(6763,5,5),(14196,5,6),(14186,5,7),(15219,5,8),(14132,5,9),(14139,5,10),(14987,5,11),(14358,5,12),(6929,6,6),(13994,6,7),(14475,6,8),(14852,6,9),(14290,6,10),(14137,6,11),(14363,6,12),(6534,7,7),(14998,7,8),(14515,7,9),(14213,7,10),(13971,7,11),(14362,7,12),(6413,8,8),(15340,8,9),(14539,8,10),(13791,8,11),(14359,8,12),(6486,9,9),(14362,9,10),(14990,9,11),(14355,9,12),(0x345efa,9,50),(7136,10,10),(14473,10,11),(14361,10,12),(0x4d952,10,20),(0x5f265,10,29),(0x1021e2,10,36),(0x27ab2,10,43),(0x8edc7,10,52),(0x271a7,10,56),(6771,11,11),(14368,11,12),(7173,12,12),(90282,12,17),(0x3d683,12,20),(86682,12,21),(0xd0faf,12,24),(0x81e06,12,26),(0x8d7f1,12,33),(0x1d62d0,12,46),(0xa57d4,12,53),(8518,13,50),(0x19651d,14,36),(0x4be21,15,50),(16241,17,50),(27408,20,24),(42492,20,45),(0x7461d,20,50),(0x3f8c8,21,29),(0xc1d75,21,36),(47102,21,50),(96031,22,45),(0x4fa54,22,50),(71450,22,54),(0x2c887,24,29),(0xa140b,24,36),(18593,24,39),(0x38576,24,54),(2139,24,56),(0x41df6,29,45),(0x4fa35,29,46),(0x23a12,29,50),(0x200e42,32,36),(88863,32,47),(0x47ee3,32,50),(0x4b490,32,54),(80359,33,36),(0x239b8,33,50),(70398,35,46),(5613,35,55),(0x43a34,36,46),(0x70082,36,52),(0x1654a1,36,55),(0x5db44,37,46),(1830,40,50),(35702,40,55),(0x6d595,44,46),(0xeebcf,44,55),(0x6fee3,45,45),(0x59b65,45,46),(0x43112,46,47),(0x17df6b,46,48),(0x91d56,46,56),(0xdab35,47,51),(0x3a19b,49,55),(0x2b61cf,50,52),(0x233655,51,52),(0x1bea1e,51,54),(0xc55b6,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(474,![30,-40,-37,13,-26,-1,13,37,-8,-14,3,19,0]),(31826,![2,0,0,1,3,2,-2,-2,-4,-4,-3,2,0]),(39,![32,10,-15,-19,13,-7,-35,2,3,-2,40,-15,0]),(1130,![3,0,4,-8,2,-12,6,-10,40,-40,-1,14,0]),(0x20837,![2,-3,-2,0,1,1,0,1,-4,-2,0,3,0]),(190,![1,-3,-22,28,28,4,-40,6,0,13,18,-21,0]),(944,![25,-3,-14,5,-8,-40,-14,-7,28,7,-10,26,0]),(97764,![1,0,0,-1,0,0,1,-1,1,-1,4,0,0]),(586,![12,5,-3,-7,5,-4,14,-9,7,-8,40,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t6049 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6049

namespace W113Vega13.C00.N6052
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6052
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6052.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,78342,0x1001010120110,[.raw 2 0x1f777d7 10 0x1340202020106013602]⟩,⟨2,0x254b9,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3220e,0x110101021001,[.raw 2 0x35ddf7d 10 0x1360201340202020106]⟩,⟨2,20772,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1d2a9,0x1001010121100,[.raw 2 0x1f7775f 12 0x13402030202060131022404]⟩,⟨2,0x1d446,0x210010000111,[.raw 2 0x3df7fd5 25 0x130021934052f01270a2406210220021d0a12021114032315]⟩,⟨2,2713,0x110020000111,[.raw 2 0x35fffd5 25 0x1300214340a2e01270a2404210420021d02180a1714032315]⟩,⟨2,24986,0x110020001111,[.raw 2 0x35fff55 32 0x136013501320130020946340f2e012a0127462406200e1d0e180a176e065f15]⟩,⟨2,68921,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013402]⟩,⟨2,22885,0x1201101110001,[.raw 2 0x1f5d5fd 24 0x2933301af2d0b2a04286e20281a6e13461205d511013202]⟩,⟨2,94669,0x110101020111,[.raw 2 0x35ddfd5 27 0x1e340530052f012a142418210220041d021514022d150134020304]⟩,⟨2,4578,0x1201101111000,[.raw 2 0x1f5d57f 25 0x1934052f01270a2406210220021d0a12021114032315013002]⟩,⟨2,9238,0x1001121110001,[.raw 2 0x1f5d5fd 30 0x1e12e01e12d0e2a012901c8240a215a20281d3218018c1704bf15013202]⟩,⟨2,4546,0x1001121111000,[.raw 2 0x1f5d57f 25 0x14340a2e01270a2404210420021d02180a1714032315013002]⟩,⟨2,6754,0x210010101110,[.raw 2 0x3df7757 19 0x3c32192b01293c230a220c1e0a165a0f013302]⟩,⟨2,64169,0x1201101010001,[.raw 2 0x1f5ddfd 19 0x133023c32192b01293c230a220c1e0a165a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6052.length) := [(8043,0,0),(16959,0,1),(17068,0,2),(16396,0,3),(16316,0,4),(16650,0,5),(16588,0,6),(16903,0,7),(16407,0,8),(16464,0,9),(16112,0,10),(16219,0,11),(16164,0,12),(0x23f16,0,50),(8007,1,1),(16501,1,2),(17506,1,3),(15270,1,4),(15894,1,5),(16104,1,6),(16740,1,7),(16174,1,8),(16100,1,9),(18417,1,10),(17199,1,11),(16686,1,12),(8446,2,2),(17843,2,3),(14872,2,4),(16142,2,5),(16114,2,6),(16596,2,7),(16056,2,8),(15986,2,9),(18859,2,10),(17223,2,11),(16296,2,12),(0x19ed7,2,39),(0x14231e,2,50),(8332,3,3),(15893,3,4),(16601,3,5),(16383,3,6),(16913,3,7),(16200,3,8),(16057,3,9),(16532,3,10),(16420,3,11),(15563,3,12),(0x13c51f,3,43),(0x1418b5,3,47),(8864,4,4),(16522,4,5),(16780,4,6),(16287,4,7),(17002,4,8),(17142,4,9),(15639,4,10),(16225,4,11),(17707,4,12),(8080,5,5),(16403,5,6),(16756,5,7),(16451,5,8),(16441,5,9),(16854,5,10),(16571,5,11),(16766,5,12),(8185,6,6),(16227,6,7),(16673,6,8),(16695,6,9),(16379,6,10),(16681,6,11),(17009,6,12),(0x55b1c,6,22),(0x415ec,6,29),(0x34729,6,34),(73173,6,36),(80374,6,42),(0x8801c,6,48),(0xae4cd,6,52),(7928,7,7),(16486,7,8),(16454,7,9),(17034,7,10),(16840,7,11),(16544,7,12),(8331,8,8),(16620,8,9),(16094,8,10),(16371,8,11),(16688,8,12),(8383,9,9),(15932,9,10),(16355,9,11),(16847,9,12),(7991,10,10),(16302,10,11),(14906,10,12),(8145,11,11),(15788,11,12),(8115,12,12),(8106,12,29),(0x1ca91,14,36),(0xafb70,17,36),(5995,18,20),(0x1a5ef,18,22),(0x31d38,18,32),(8993,18,47),(4880,20,39),(7500,21,42),(30753,21,44),(70485,21,48),(0x98735,21,53),(15741,22,35),(0x972e9,22,36),(0x4c44d,22,43),(0x771df,22,47),(0x206b0,22,50),(0x23e78,22,51),(0x77891,22,54),(20259,24,39),(62474,24,52),(0x18e57,27,36),(29531,29,32),(0x3bc33,29,35),(14547,29,39),(0x46cce,29,47),(2620,29,51),(0x8b481,29,54),(0x384de,31,36),(0x1b750,31,47),(0x8589a,31,50),(0x8fa28,31,52),(0xb1f4b,32,36),(18765,32,43),(0x9049c,33,35),(0xf511c,33,36),(26461,33,39),(7890,33,42),(0x1f58d,33,47),(0xf98c1,35,43),(0xbb9ce,35,51),(16251,36,38),(7173,36,39),(63700,36,49),(0x7bcfd,36,50),(0x123403,36,53),(12936,39,43),(0x1f859,43,43),(0x965a8,43,52),(0x3a93f,47,47),(0xdf7f7,47,51),(0x28325,47,53),(0x8de91,50,51),(0x133ee9,50,53),(0x2b5c66,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(377,![21,-30,-24,21,-12,-9,-21,-19,0,0,40,26,36]),(106,![8,28,-1,10,3,29,4,-40,8,8,8,2,-8]),(28512,![2,4,2,1,2,-4,-3,-1,-2,-2,-4,3,2]),(63746,![0,3,1,-2,-4,-3,3,0,2,2,1,2,1]),(44592,![4,2,-2,-2,1,-2,1,1,-3,-3,4,-1,-4]),(1795,![5,-27,-33,15,-9,-14,12,7,0,2,40,2,7]),(19581,![2,-3,2,4,2,0,-2,-1,-3,-2,-1,1,3]),(2836,![4,25,37,24,-40,0,-10,7,-12,-15,35,10,-21])]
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
theorem conclusion : AffineWireTree.Solves t6052 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6052

namespace W113Vega13.C00.N6053
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6053
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6053.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xe2905a5dbf8c808,0x1001010101120,[.raw 2 0x1f7775f 10 0x1360203040131022404]⟩,⟨2,0xb9d0d8af3c4b920,0x1001010100120,[.raw 2 0x1f777df 10 0x1360201310224020306]⟩,⟨2,0x2f5a0480a7ff464,0x110101011021,[.raw 2 0x35ddd7d 10 0x1310224020306013602]⟩,⟨2,0x430836fdb370e30,0x110101020111,[.raw 2 0x35ddfd5 27 0x5361e3405330530012a0a241a210220021d021528150134020304]⟩,⟨2,0xa788a2029b25a06,0x110101010021,[.raw 2 0x35dddfd 10 0x1310224040136020304]⟩,⟨2,0x6a18a94337a56f8,0x110020000111,[.raw 2 0x35fffd5 25 0x1300214340a2e01270a2404210420021d02180a1714032315]⟩,⟨2,0x6e8601119f6450e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x20a14093ebaeed0,0x1001020110001,[.raw 2 0x1f7f5fd 31 0x12d0201963201962e092701260196240a2132205a1f0a1e1e1d1e18039017]⟩,⟨2,0x3a4f5c6092e3a66,0x210010000111,[.raw 2 0x3df7fd5 25 0x130021934052f01270a2406210220021d0a12021114032315]⟩,⟨2,0x25b28d6f2a7a9aa,0x110021000111,[.raw 2 0x35fdfd5 25 0x1300206040a3405320a24021d02180217021402120a030f13]⟩,⟨2,0x4b51151552e4d5e,0x1001010120000,[.raw 2 0x1f777ff 20 0x13402012a01290128012701265a21141a01af0f]⟩,⟨2,0x569d7d23ce7ef5a,0x1001010121100,[.raw 2 0x1f7775f 12 0x13402030202060131022404]⟩,⟨2,0x387c17e71597036,0x110021001111,[.raw 2 0x35fdf55 23 0x13002060203060a340a24011d011b0118011401120a0f]⟩,⟨2,0x39e9faf5d17d34e,0x1001010120100,[.raw 2 0x1f777df 12 0x13402020401310224020306]⟩,⟨2,0x939d8d418a9e130,0x1201101111000,[.raw 2 0x1f5d57f 25 0x1934052f01270a2406210220021d0a12021114032315013002]⟩,⟨2,0x379fc2ae126d542,0x1001120111000,[.raw 2 0x1f5f57f 25 0xa3405320a24021d02180217021402120a030f130130020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6053.length) := [(0x5d18e27bd8f9608,3,40),(0x1da4f32657d60b90,6,48),(0x1fe7b56c844c5da8,10,23),(0x1060b782625f444,10,24),(0x31ad9f67609cdd30,10,29),(0x3efb8acac9f8f8,10,40),(0x172b8f416de02b28,12,17),(0x6471168185655624,12,22),(0x98efd5046b7eeb40,12,33),(0x3a83ba0286d9fe44,12,43),(0x1c774a0ae4f99300,12,47),(0x17ec5c5bac0f9142,13,51),(0x5ac7a740c1a67f68,14,36),(0x201ca513b06eeb1e,14,50),(0x14274c22c1f5e90,14,52),(0x4552727ea5c1b3c,16,22),(0x5b54f4c6c4a13d78,17,35),(0x4372d5d256f88e0,17,36),(0xf6226e4dde44d28,17,52),(0xe1ee16c6dcc8278,18,22),(0xafa1533c382b08e,18,50),(0xf739ce41db27e8,19,32),(0x4c75525999bb4fc,20,32),(0xceee617d3ff696,20,39),(0x64b9381b419f8f0,21,21),(0x7ea8afac8f4892,21,39),(0x15b5ab6ebec2ba,21,42),(0x226d4a23f9f2997c,21,44),(0x7b2c40cadae4c4,22,22),(0x11b52b1db508ec,22,23),(0x4087732f449aa250,22,35),(0x28e8c098350ee378,22,36),(0x14606907bc1e68c,22,39),(0x56b90381cea176,22,40),(0xe977f9589255b72,22,50),(0x318aed96606a36aa,22,52),(0x1a01f467b81617fc,23,52),(0x4f7252e1ead6fcb4,24,35),(0xa4581cb5dbaea858,24,36),(0xd0c796c8135d4,24,39),(0xbc23d0e405afee,24,40),(0x19af6a3757f033b0,24,52),(0x1369bff0620d8880,26,35),(0x7749d76e12d3bda,26,52),(0x15138330f70118b8,27,36),(0x31693d223d8f9c6,27,52),(0x11b223d85e4c0950,28,36),(0xc6f823544cef230,29,29),(0x1767e40102bd98e8,29,36),(0x5fcc734d95af28,29,51),(0x1727e54fedaa8e56,29,52),(0x1057fedbe2308b2e,31,50),(0x56b39e7fad7a370,32,33),(0x2b5e65f9c44e41e0,32,36),(0x1766b821e7254e2,32,39),(0xdac65c9ea63f6e,32,42),(0xff3dab642262ed4,32,43),(0x12a2bf9ad39d044e,32,51),(0x63efabe111f6a94,32,54),(0x307b9d1638831bd8,33,36),(0x725c07d494d9adc,33,50),(0x4bcd7837c69f328,35,43),(0x8692d65231dbb88e,35,48),(0xacdaa5d3cdf1c6,38,52),(0x3e8f805a78fff2a,39,51),(0x10dc5aed83b0393,39,52),(0x1f189e9289f5252,39,54),(0x5aacb4cbd4ce5c,40,51),(0x6f9e4749da5f27,40,52),(0x336c9c8241400fb,41,51),(0x2765c5a6b5c7fd4,42,52),(0x1586e888d29dbe0,47,47),(0x2c8e63dd8799e9e9,47,51),(0x3a5d63e509c1f108,48,50),(0x152f2dae33e8d5c0,49,51),(0x113ae554d261bfe0,54,54)]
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
theorem conclusion : AffineWireTree.Solves t6053 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6053

namespace W113Vega13.C00.N6054
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6054
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6054.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x13dd339b4b444b22c78,0x120101010001,[.raw 2 0x37dddfd 19 0x1350200040535053202190416021402110a0d]⟩,⟨2,0x2ea73c3b50bed2451d,0x110101020100,[.raw 2 0x35ddfdf 25 0x135020204053405320a24021d021a0219021602120a030a13]⟩,⟨2,0xc0cbcd3de541d779c2,0x210010000111,[.raw 2 0x3df7fd5 17 0x130020535053202190214041202110a0d]⟩,⟨2,0x440e5a83520eb1521b,0x110101020000,[.raw 2 0x35ddfff 20 0x13502012a012901280127012614215a1a01af0f]⟩,⟨2,0x8b4a2f3ed2d3a79a38,0x120101010000,[.raw 2 0x37dddff 22 0x13502012a01290128012701261421141a461601af11]⟩,⟨2,0xbb38636c465ef50b46,0x120101011000,[.raw 2 0x37ddd7f 19 0x1350203040535053002180416021502130a0d]⟩,⟨2,0x2776d55be652bf5c36,0x1001010121001,[.raw 2 0x1f7777d 12 0x12d02030401350202020106]⟩,⟨2,0x42741830a558283ece,0x1001020110001,[.raw 2 0x1f7f5fd 24 0x12d0237353732372e05271c21321f1c1e1c18060d01fa13]⟩,⟨2,0xc6514f1fcf5249fdb,0x110101020111,[.raw 2 0x35ddfd5 19 0x535053004210218021502130a0d0134020304]⟩,⟨2,0x9b84f54e80b59e72ea,0x1021010100111,[.raw 2 0x1f777d5 19 0x535053002180416021502130a0d0135020304]⟩,⟨2,0x3b3c88002aa0d3d9c8,0x1021010101110,[.raw 2 0x1f77757 19 0x535053202190416021402110a0d0135020004]⟩,⟨2,0x117b73a18482d4a186,0x110120000111,[.raw 2 0x35dffd5 23 0xa300a24011d011b0118011401120a0f01340206020306]⟩,⟨2,0x6c95996083bacbc4d0,0x110121000111,[.raw 2 0x35ddfd5 26 0x37353730052a1c21321f061b1c191618060f01c3130134020304]⟩,⟨2,0x8e41a822f50a7514e,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013402]⟩,⟨2,0x2593379046d7a63904,0x100100121100,[.raw 2 0x37df75f 25 0x12b021935142e04210219021802170a1602150214060d2315]⟩,⟨2,0xbe614b91037eaad65,0x110101020011,[.raw 2 0x35ddff5 29 0xf350532053014240421041d0419041602130212191501340203020206]⟩,⟨2,0x5af4f7c1fe0cefce28,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x165263d10d52daec4,0x1200101110001,[.raw 2 0x1fdd5fd 12 0x13302240223060132020904]⟩,⟨2,0x987e7885b2ed6e1850,0x1001020111000,[.raw 2 0x1f7f57f 26 0x13402030437353730052a1c21321f061b1c191618060f01c313]⟩,⟨2,0x73fbf4c84dc50a29be,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13402012a01290128012701261421461f141a01af11]⟩,⟨2,0x49c38c9b7a4df9fae0,0x1001010120000,[.raw 2 0x1f777ff 20 0x13402012a01290128012701265a21141a01af0f]⟩,⟨2,0x814670a796f2884956,0x1201101110000,[.raw 2 0x1f5d5ff 24 0x64356434022a022701263213141228110293110130020304]⟩,⟨2,0xaad337a242ac25bb0,0x1001120111000,[.raw 2 0x1f5f57f 25 0xa3405320a24021d02180217021402120a030f130130020604]⟩,⟨2,0xad54a4a6437991e678,0x210010001110,[.raw 2 0x3df7f57 24 0x1320202933301af2d0b2a04296e20281a46136e1205d511]⟩,⟨2,0x3696bbb536a2176e4,0x1201101010001,[.raw 2 0x1f5ddfd 19 0x133023c32192b01293c230a220c1e0a165a0f]⟩,⟨2,0x9a86bd5a1ed9e561a,0x10110121100,[.raw 2 0x3dd775f 17 0xa35052b021f021902180416050d012f02]⟩,⟨2,0x40d42dc115fc29390,0x1101001020011,[.raw 2 0x177dff5 17 0x12f020a35052b021f021902180416050d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6054.length) := [(0xb3a11b195af1d28c2,0,40),(0x7b1a2f4e60c6ebad68,1,42),(0x922c6bfdea928ed85c,2,39),(0x43f51eb526ab9bf08,6,40),(0x45d727bacbeddb3734,13,18),(0xf9e4b68ef1577df6aa,13,51),(0x9fbdb36589308b902c,14,22),(0xb1cae501f6e8143b2c,14,47),(0x6f9bf315429e469d4,16,43),(0x6f9bf315429e469d4,16,47),(0x120dafb3ae7ac3c0f48,17,19),(0x339b9dd88411b136e3e,17,43),(0x51ab176287bdb70c76,17,47),(0x459ea36238f981b4b34,17,53),(0x32654ca75889990fa8,18,21),(0x1982679f1147fbbc7b8,18,22),(0x3ad19df8742148da7c,18,29),(0xeb3e07eb5636a5cdc4,18,33),(0x716e9edffa9f74e32,18,40),(0x752c6f973a5c3b846,18,51),(0x656a2f6a166d0e90ce,18,53),(0x97ab74139b17afc24c,19,43),(0x157c25546f4d8c1983a,19,47),(0x18c3ef9271adb6eb26,19,51),(0x21d6d7dcb7c5b470e0,20,39),(0x1bca4c0ab207d9960,20,42),(0x244128fe3620b3a4998,20,43),(0x353d050430cc921f6c,21,28),(0x37e1e0e066679736f8,21,39),(0xe51096dff20c03e00,21,42),(0x62efdf28974a95f5ec,21,43),(0x2c8e7d0ba99571bb54,22,39),(0x8e3dbdede54c90a3c,22,42),(0x11b62ee2f4dba109664,22,51),(0x7ab726e30d2ed7f10,23,23),(0x40144e6af30c9c626c,23,25),(0x37de292fb3b1dd4964,23,53),(0x95d1ecffe40e115f5c,24,25),(0x11f2b03657843345cc8,24,35),(0x11048be71b463eab90,25,27),(0xc86e611889bbac7f10,25,29),(0x12a5605eab9adb4ec30,26,47),(0xc0684696da217defae,26,51),(0x14def3530a47c3a542,27,39),(0x6f9bf315429e469d4,27,44),(0xb89b213fc514768d72,27,53),(0x9b3bd420f821968d0,29,42),(0x36bd69a9a9c1452f78a,29,53),(0x80aea03f65dc229d94,31,31),(0x8c124bbbce2951b862,31,44),(0x9598ee49359abc2100,31,48),(0x2ef5440a36199897f22,31,50),(0x1b249ff63e575f43286,31,53),(0x2c2855e1af13c42766,32,43),(0x409a4d6b68947fb34d8,33,36),(0x18939304a369fbc701e,33,47),(0x2e620b9279c5b81344,33,51),(0x18456fa992f2932972c,33,53),(0x68c26ee8eb5c606740,36,38),(0x498ccb65e881001e48,36,39),(0x1f8e57235c115ea2,36,41),(0x1072f0ddddd55209c7,38,43),(0x211d39afc04624a742,39,43),(0x6e95c43b46cda47dd9,39,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t6054 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6054

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve6054 : AffineWireTree.Solves t6054 goal := N6054.conclusion
theorem solve6053 : AffineWireTree.Solves t6053 goal := N6053.conclusion
theorem solve6052 : AffineWireTree.Solves t6052 goal := N6052.conclusion
theorem solve6051 : AffineWireTree.Solves t6051 goal := AffineWireTree.combine t6051 l6051 goal solve6052 solve6053
theorem solve6050 : AffineWireTree.Solves t6050 goal := AffineWireTree.combine t6050 l6050 goal solve6051 solve6054
theorem solve6049 : AffineWireTree.Solves t6049 goal := N6049.conclusion
theorem solve6048 : AffineWireTree.Solves t6048 goal := N6048.conclusion
theorem solve6047 : AffineWireTree.Solves t6047 goal := AffineWireTree.combine t6047 l6047 goal solve6048 solve6049
theorem solve6046 : AffineWireTree.Solves t6046 goal := N6046.conclusion
theorem solve6045 : AffineWireTree.Solves t6045 goal := N6045.conclusion
theorem solve6044 : AffineWireTree.Solves t6044 goal := AffineWireTree.combine t6044 l6044 goal solve6045 solve6046
theorem solve6043 : AffineWireTree.Solves t6043 goal := N6043.conclusion
theorem solve6042 : AffineWireTree.Solves t6042 goal := AffineWireTree.combine t6042 l6042 goal solve6043 solve6044
theorem solve6041 : AffineWireTree.Solves t6041 goal := AffineWireTree.combine t6041 l6041 goal solve6042 solve6047
theorem solve6040 : AffineWireTree.Solves t6040 goal := N6040.conclusion
theorem solve6039 : AffineWireTree.Solves t6039 goal := N6039.conclusion
theorem solve6038 : AffineWireTree.Solves t6038 goal := N6038.conclusion
theorem solve6037 : AffineWireTree.Solves t6037 goal := AffineWireTree.combine t6037 l6037 goal solve6038 solve6039
theorem solve6036 : AffineWireTree.Solves t6036 goal := N6036.conclusion
theorem solve6035 : AffineWireTree.Solves t6035 goal := AffineWireTree.combine t6035 l6035 goal solve6036 solve6037
theorem solve6034 : AffineWireTree.Solves t6034 goal := AffineWireTree.combine t6034 l6034 goal solve6035 solve6040
theorem solve6033 : AffineWireTree.Solves t6033 goal := N6033.conclusion
theorem solve6032 : AffineWireTree.Solves t6032 goal := N6032.conclusion
theorem solve6031 : AffineWireTree.Solves t6031 goal := AffineWireTree.combine t6031 l6031 goal solve6032 solve6033
theorem solve6030 : AffineWireTree.Solves t6030 goal := AffineWireTree.combine t6030 l6030 goal solve6031 solve6034
theorem solve6029 : AffineWireTree.Solves t6029 goal := AffineWireTree.combine t6029 l6029 goal solve6030 solve6041
theorem solve6028 : AffineWireTree.Solves t6028 goal := N6028.conclusion
theorem solve6027 : AffineWireTree.Solves t6027 goal := AffineWireTree.combine t6027 l6027 goal solve6028 solve6029
theorem solve6026 : AffineWireTree.Solves t6026 goal := AffineWireTree.combine t6026 l6026 goal solve6027 solve6050
theorem solve6025 : AffineWireTree.Solves t6025 goal := N6025.conclusion
theorem solve6024 : AffineWireTree.Solves t6024 goal := N6024.conclusion
theorem solve6023 : AffineWireTree.Solves t6023 goal := AffineWireTree.combine t6023 l6023 goal solve6024 solve6025
theorem solve6022 : AffineWireTree.Solves t6022 goal := N6022.conclusion
theorem solve6021 : AffineWireTree.Solves t6021 goal := N6021.conclusion
theorem solve6020 : AffineWireTree.Solves t6020 goal := N6020.conclusion
theorem solve6019 : AffineWireTree.Solves t6019 goal := AffineWireTree.combine t6019 l6019 goal solve6020 solve6021
theorem solve6018 : AffineWireTree.Solves t6018 goal := AffineWireTree.combine t6018 l6018 goal solve6019 solve6022
theorem solve6017 : AffineWireTree.Solves t6017 goal := N6017.conclusion
theorem solve6016 : AffineWireTree.Solves t6016 goal := N6016.conclusion
theorem solve6015 : AffineWireTree.Solves t6015 goal := AffineWireTree.combine t6015 l6015 goal solve6016 solve6017
theorem solve6014 : AffineWireTree.Solves t6014 goal := AffineWireTree.combine t6014 l6014 goal solve6015 solve6018
theorem solve6013 : AffineWireTree.Solves t6013 goal := N6013.conclusion
theorem solve6012 : AffineWireTree.Solves t6012 goal := N6012.conclusion
theorem solve6011 : AffineWireTree.Solves t6011 goal := AffineWireTree.combine t6011 l6011 goal solve6012 solve6013
theorem solve6010 : AffineWireTree.Solves t6010 goal := N6010.conclusion
theorem solve6009 : AffineWireTree.Solves t6009 goal := AffineWireTree.combine t6009 l6009 goal solve6010 solve6011
theorem solve6008 : AffineWireTree.Solves t6008 goal := AffineWireTree.combine t6008 l6008 goal solve6009 solve6014
theorem solve6007 : AffineWireTree.Solves t6007 goal := AffineWireTree.combine t6007 l6007 goal solve6008 solve6023
theorem solve6006 : AffineWireTree.Solves t6006 goal := N6006.conclusion
theorem solve6005 : AffineWireTree.Solves t6005 goal := N6005.conclusion
theorem solve6004 : AffineWireTree.Solves t6004 goal := N6004.conclusion
theorem solve6003 : AffineWireTree.Solves t6003 goal := AffineWireTree.combine t6003 l6003 goal solve6004 solve6005
theorem solve6002 : AffineWireTree.Solves t6002 goal := AffineWireTree.combine t6002 l6002 goal solve6003 solve6006
theorem solve6001 : AffineWireTree.Solves t6001 goal := N6001.conclusion
theorem solve6000 : AffineWireTree.Solves t6000 goal := N6000.conclusion
theorem solve5999 : AffineWireTree.Solves t5999 goal := N5999.conclusion
theorem solve5998 : AffineWireTree.Solves t5998 goal := AffineWireTree.combine t5998 l5998 goal solve5999 solve6000
theorem solve5997 : AffineWireTree.Solves t5997 goal := AffineWireTree.combine t5997 l5997 goal solve5998 solve6001
theorem solve5996 : AffineWireTree.Solves t5996 goal := AffineWireTree.combine t5996 l5996 goal solve5997 solve6002
theorem solve5995 : AffineWireTree.Solves t5995 goal := N5995.conclusion
theorem solve5994 : AffineWireTree.Solves t5994 goal := N5994.conclusion
theorem solve5993 : AffineWireTree.Solves t5993 goal := AffineWireTree.combine t5993 l5993 goal solve5994 solve5995
theorem solve5992 : AffineWireTree.Solves t5992 goal := AffineWireTree.combine t5992 l5992 goal solve5993 solve5996
theorem solve5991 : AffineWireTree.Solves t5991 goal := AffineWireTree.combine t5991 l5991 goal solve5992 solve6007
theorem solve5990 : AffineWireTree.Solves t5990 goal := AffineWireTree.combine t5990 l5990 goal solve5991 solve6026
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
    have v5985 : Valid t5985 x := by
      refine push_valid 38 t3089 ⟨negLinear l3089, true⟩ x v3089 ?_
      change 0 < evalLinear (negLinear l3089) x
      rw [evalLinear_neg, e3089]
      exact neg_pos.mpr (hneg 3406 (by decide))
    have e5985 : evalLinear l5985 x = signedMass w 4819 := eval_mask w 4819 l5985 (by decide +kernel)
    have v5986 : Valid t5986 x := by
      refine push_valid 38 t5985 ⟨l5985, false⟩ x v5985 ?_
      change 0 ≤ evalLinear l5985 x
      rw [e5985]
      exact hpos 4819 (by decide)
    have e5986 : evalLinear l5986 x = signedMass w 6739 := eval_mask w 6739 l5986 (by decide +kernel)
    have v5987 : Valid t5987 x := by
      refine push_valid 38 t5986 ⟨l5986, false⟩ x v5986 ?_
      change 0 ≤ evalLinear l5986 x
      rw [e5986]
      exact hpos 6739 (by decide)
    have e5987 : evalLinear l5987 x = signedMass w 3207 := eval_mask w 3207 l5987 (by decide +kernel)
    have v5988 : Valid t5988 x := by
      refine push_valid 38 t5987 ⟨l5987, false⟩ x v5987 ?_
      change 0 ≤ evalLinear l5987 x
      rw [e5987]
      exact hpos 3207 (by decide)
    have e5988 : evalLinear l5988 x = signedMass w 3667 := eval_mask w 3667 l5988 (by decide +kernel)
    have v5989 : Valid t5989 x := by
      refine push_valid 38 t5988 ⟨l5988, false⟩ x v5988 ?_
      change 0 ≤ evalLinear l5988 x
      rw [e5988]
      exact hpos 3667 (by decide)
    have e5989 : evalLinear l5989 x = signedMass w 3214 := eval_mask w 3214 l5989 (by decide +kernel)
    have v5990 : Valid t5990 x := by
      refine push_valid 38 t5989 ⟨l5989, false⟩ x v5989 ?_
      change 0 ≤ evalLinear l5989 x
      rw [e5989]
      exact hpos 3214 (by decide)
    exact solve5990 x (fun j => hw.nonneg _) (weights_mass w hw) v5990
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
