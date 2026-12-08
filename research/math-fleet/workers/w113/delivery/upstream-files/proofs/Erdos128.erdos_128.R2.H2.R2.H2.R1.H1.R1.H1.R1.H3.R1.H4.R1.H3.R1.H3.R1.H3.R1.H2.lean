import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
def t1212 := AffineClosure.negative t0 l0
def l1212 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t1213 := AffineClosure.positive t1212 l1212
def l1213 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t2139 := AffineClosure.negative t1213 l1213
def l2139 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2140 := AffineClosure.positive t2139 l2139
def l2140 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2232 := AffineClosure.negative t2140 l2140
def l2232 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2236 := AffineClosure.negative t2232 l2232
def l2236 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2237 := AffineClosure.positive t2236 l2236
def l2237 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2319 := AffineClosure.negative t2237 l2237
def l2319 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2320 := AffineClosure.positive t2319 l2319
def l2320 : Linear 13 := ![-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1,1]
def t2321 := AffineClosure.positive t2320 l2320
def t2322 := AffineClosure.negative t2320 l2320
def l2322 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t2323 := AffineClosure.positive t2322 l2322
def l2323 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,-1,1,-1]
def t2324 := AffineClosure.positive t2323 l2323
def t2325 := AffineClosure.negative t2323 l2323
def t2326 := AffineClosure.negative t2322 l2322
def l2326 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t2327 := AffineClosure.positive t2326 l2326
def l2327 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t2328 := AffineClosure.positive t2327 l2327
def t2329 := AffineClosure.negative t2327 l2327
def t2330 := AffineClosure.negative t2326 l2326
def l2330 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2331 := AffineClosure.positive t2330 l2330
def l2331 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t2332 := AffineClosure.positive t2331 l2331
def t2333 := AffineClosure.negative t2331 l2331
def l2333 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t2334 := AffineClosure.positive t2333 l2333
def t2335 := AffineClosure.negative t2333 l2333
def t2336 := AffineClosure.negative t2330 l2330
def l2336 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2337 := AffineClosure.positive t2336 l2336
def l2337 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t2338 := AffineClosure.positive t2337 l2337
def t2339 := AffineClosure.negative t2337 l2337
def l2339 : Linear 13 := ![1,-1,-1,1,-1,-1,1,1,1,-1,1,1,-1]
def t2340 := AffineClosure.positive t2339 l2339
def l2340 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t2341 := AffineClosure.positive t2340 l2340
def l2341 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t2342 := AffineClosure.positive t2341 l2341
def t2343 := AffineClosure.negative t2341 l2341
def t2344 := AffineClosure.negative t2340 l2340
def t2345 := AffineClosure.negative t2339 l2339
def l2345 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t2346 := AffineClosure.positive t2345 l2345
def t2347 := AffineClosure.negative t2345 l2345
def t2348 := AffineClosure.negative t2336 l2336
def l2348 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2349 := AffineClosure.positive t2348 l2348
def t2350 := AffineClosure.negative t2348 l2348
def l2350 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t2351 := AffineClosure.positive t2350 l2350
def t2352 := AffineClosure.negative t2350 l2350
def l2352 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t2353 := AffineClosure.positive t2352 l2352
def t2354 := AffineClosure.negative t2352 l2352
def l2354 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t2355 := AffineClosure.positive t2354 l2354
def l2355 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t2356 := AffineClosure.positive t2355 l2355
def t2357 := AffineClosure.negative t2355 l2355
def t2358 := AffineClosure.negative t2354 l2354
def t2359 := AffineClosure.negative t2319 l2319
def l2359 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t2360 := AffineClosure.positive t2359 l2359
def l2360 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t2361 := AffineClosure.positive t2360 l2360
def t2362 := AffineClosure.negative t2360 l2360
def l2362 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t2363 := AffineClosure.positive t2362 l2362
def t2364 := AffineClosure.negative t2362 l2362
def l2364 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2365 := AffineClosure.positive t2364 l2364
def t2366 := AffineClosure.negative t2364 l2364
def l2366 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t2367 := AffineClosure.positive t2366 l2366
def l2367 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t2368 := AffineClosure.positive t2367 l2367
def t2369 := AffineClosure.negative t2367 l2367
def t2370 := AffineClosure.negative t2366 l2366
def t2371 := AffineClosure.negative t2359 l2359
def l2371 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t2372 := AffineClosure.positive t2371 l2371
def t2373 := AffineClosure.negative t2371 l2371
def l2373 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t2374 := AffineClosure.positive t2373 l2373
def l2374 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t2375 := AffineClosure.positive t2374 l2374
def t2376 := AffineClosure.negative t2374 l2374
def t2377 := AffineClosure.negative t2373 l2373
def l2377 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t2378 := AffineClosure.positive t2377 l2377
def t2379 := AffineClosure.negative t2377 l2377
end W113Vega13.C08

namespace W113Vega13.C08.N2321
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2321
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2321.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x77c0d9d,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,0x917e935,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x1070e2f9,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x9199f04,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩,⟨2,0x4b788f2,0x111211000011,[.raw 2 0x3575ff5 10 0x1340130012e06012f02]⟩,⟨2,0x2a11a65,0x1101211000,[.raw 2 0x3f5dd7f 31 0x13302492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨2,0x155e84d,0x101101210000,[.raw 2 0x375ddff 23 0x1300202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x4d7450e,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0x12b5776,0x110012001111,[.raw 2 0x35f7f55 12 0x1320203040130012f012e06]⟩,⟨2,0x27f742e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x4bb4dc,0x110210001111,[.raw 2 0x35f7f55 10 0x134020130012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2321.length) := [(0xab9f3,0,0),(0x157827,0,1),(0x157a3a,0,2),(0x1578ec,0,3),(0x157088,0,4),(0x157ae4,0,5),(0x1577ac,0,6),(0x15772d,0,7),(0x157805,0,8),(0x157969,0,9),(0x157784,0,10),(0x157816,0,11),(0x15769d,0,12),(0xabb82,1,1),(0x1576f1,1,2),(0x1576c6,1,3),(0x157800,1,4),(0x1576be,1,5),(0x1576cf,1,6),(0x157707,1,7),(0x1576bc,1,8),(0x1576cf,1,9),(0x157707,1,10),(0x157703,1,11),(0x1576df,1,12),(0x2f170aaf,1,13),(0xf12f9da,1,15),(0xf6bce20,1,22),(0x3388f8e7,1,24),(0x11c2f3da,1,26),(0x844736d,1,28),(0x20ae2800,1,29),(0x1f0e44c,1,38),(0x55cc41c,1,39),(0x955c122,1,43),(0x9c4c7551,1,44),(0x584f5fab,1,52),(0xaba2a,2,2),(0x157611,2,3),(0x157682,2,4),(0x157928,2,5),(0x157628,2,6),(0x157946,2,7),(0x157204,2,8),(0x157bf9,2,9),(0x15777e,2,10),(0x1574b7,2,11),(0x1576bc,2,12),(0xabbe1,3,3),(0x1578e2,3,4),(0x15750c,3,5),(0x157842,3,6),(0x157698,3,7),(0x1576a6,3,8),(0x1576a3,3,9),(0x157722,3,10),(0x15788d,3,11),(0x157680,3,12),(0x20eebfcf,3,13),(0x77b789a9,3,35),(0x4eb9dd84,3,36),(0x4e547d7,3,43),(0x70af873f,3,45),(0x5062297,3,46),(0x16c358e75,3,47),(0x426f4cef,3,48),(0x62cbaefb,3,53),(0xaba72,4,4),(0x157624,4,5),(0x1579aa,4,6),(0x157895,4,7),(0x157989,4,8),(0x15775d,4,9),(0x1578ba,4,10),(0x1578ee,4,11),(0x157a79,4,12),(0xabb6e,5,5),(0x157712,5,6),(0x15764e,5,7),(0x157a24,5,8),(0x157568,5,9),(0x157676,5,10),(0x157651,5,11),(0x1571b6,5,12),(0xabb0b,6,6),(0x157627,6,7),(0x157455,6,8),(0x1577a7,6,9),(0x1576c6,6,10),(0x15772c,6,11),(0x157953,6,12),(0xabad2,7,7),(0x1579e1,7,8),(0x157394,7,9),(0x157673,7,10),(0x157764,7,11),(0x15764e,7,12),(0xab753,8,8),(0x157d51,8,9),(0x15778f,8,10),(0x157335,8,11),(0x157bbf,8,12),(0xab892,9,9),(0x157585,9,10),(0x1579af,9,11),(0x1571ec,9,12),(0xc320abf1,9,35),(0xabb56,10,10),(0x1577a8,10,11),(0x157775,10,12),(0xabbf3,11,11),(0x1578d0,11,12),(0x121d96b1,11,29),(0x74e434,11,43),(0xcbd2389b,11,47),(0x78c69bf5,11,53),(0xabb65,12,12),(0xb50425,13,43),(0x10e8817,16,29),(0x31420a,16,43),(0x97c39df,16,51),(0x295e8e6,18,43),(0x10eef2e6,18,45),(0x3562c840,18,48),(0x2cea7245,19,45),(0x1370fc87,19,50),(0x7fdd493,20,51),(0x13ea0314,24,34),(0x22439d58,24,35),(0x1c8c3bc,24,43),(0x5783160,24,48),(0x3d8fcac,24,51),(0x36a8ea30,24,53),(0x4d81dcd,25,29),(0x57a46e,29,30),(0x30cd722f,29,35),(0x21742b5,29,43),(0x2f8f836b,29,44),(0xd8cd23b,29,45),(0x9f1e2ad,29,48),(0x239efa08,29,53),(0x2040ebb0,31,52),(0xa9760f4,32,53),(0x24c3ca8f,34,39),(0x11434752,34,48),(0x3f853fed,34,50),(0x28b8bc29,34,51),(0x17ee099b,34,52),(0x41d2c01c,35,52),(0x161a247,36,43),(0x95fd64eb,36,51),(0x23995767,36,52),(0x14ea0766,39,51),(0xea90b9,39,53),(0x80ac3,43,43),(0x170bc5,43,52),(0x7bd907e,43,53),(0x424c0654,44,53),(0x978903a2,45,53),(0x41026e99,47,48),(0x13f9ea11,48,52),(0x5a185a2d,50,53),(0x3f7f1377,51,51),(0xa46ba94,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(83277,![33,0,22,-7,-37,26,0,-6,3,8,-9,-8,-40]),(0x23372f,![14,0,-23,10,-5,14,11,12,-40,32,-3,10,11]),(0x95f1c8a,![0,0,0,0,0,0,0,2,-3,4,-1,-1,1]),(0x90d85,![28,0,-21,-3,-18,-30,40,14,5,15,11,16,-37]),(0x76e46,![15,0,18,-11,-16,26,-21,5,-5,24,-2,0,-40]),(0xa7225,![6,0,26,0,-6,-10,12,-16,40,-36,-9,19,-25]),(0x14bdda,![24,0,-15,24,-9,-17,35,-3,-20,21,2,40,-15])]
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
theorem conclusion : AffineWireTree.Solves t2321 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2321

namespace W113Vega13.C08.N2324
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2324
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2324.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1d3bb,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,69157,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩,⟨2,6823,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12e020132012f012c06]⟩,⟨2,4283,0x1011021000011,[.raw 2 0x1d7dff5 11 0x12e021937012b01261907]⟩,⟨2,0x24af1,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020b04012f02]⟩,⟨2,0x194c9,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x2d028,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,71134,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,44368,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,43814,0x1110010200111,[.raw 2 0x15f7fd5 31 0x3236452b222a0c8e2314200a1e0a1614150a12059e1002d40e0d8b17013302]⟩,⟨2,94587,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013002]⟩,⟨2,0x1a54c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2324.length) := [(5670,0,0),(11317,0,1),(12952,0,2),(10902,0,3),(10084,0,4),(12652,0,5),(11809,0,6),(12259,0,7),(12212,0,8),(12845,0,9),(11644,0,10),(11544,0,11),(11414,0,12),(6985,1,1),(9855,1,2),(14163,1,3),(13849,1,4),(11785,1,5),(11410,1,6),(11056,1,7),(10861,1,8),(11460,1,9),(12397,1,10),(11768,1,11),(12433,1,12),(5731,2,2),(11681,2,3),(11197,2,4),(12641,2,5),(12397,2,6),(12507,2,7),(12257,2,8),(12781,2,9),(10646,2,10),(11229,2,11),(10831,2,12),(6106,3,3),(13405,3,4),(11672,3,5),(10535,3,6),(10724,3,7),(10641,3,8),(11543,3,9),(12810,3,10),(11602,3,11),(12500,3,12),(0x215a7,3,29),(38364,3,43),(0xa8451,3,45),(0x2534ed,3,48),(5972,4,4),(11475,4,5),(12111,4,6),(11764,4,7),(11904,4,8),(11241,4,9),(12614,4,10),(12254,4,11),(12905,4,12),(6321,5,5),(10298,5,6),(11238,5,7),(9922,5,8),(13013,5,9),(12954,5,10),(12676,5,11),(10954,5,12),(6382,6,6),(12086,6,7),(13258,6,8),(10012,6,9),(11351,6,10),(11859,6,11),(12747,6,12),(5969,7,7),(12382,7,8),(11212,7,9),(11613,7,10),(11920,7,11),(11854,7,12),(6785,8,8),(9755,8,9),(11298,8,10),(12258,8,11),(12681,8,12),(6724,9,9),(12995,9,10),(12659,9,11),(10643,9,12),(5683,10,10),(10629,10,11),(11356,10,12),(0x197daf,11,11),(11542,11,12),(0x60aff,11,18),(0x15fd2a,11,55),(6308,12,12),(0x4b038,13,46),(0x18ae8,14,55),(13320,16,43),(0xf6274,16,45),(97661,16,50),(0x6ebed,16,51),(4723,18,43),(34058,18,46),(62886,18,48),(0x238f9,18,54),(34783,20,43),(0x26582,20,46),(48722,20,51),(0x1c34c,22,46),(7754,23,43),(0x2175a,24,35),(0x9b88a,24,45),(0xa6c81,24,55),(0x867a6,26,46),(48107,29,31),(0xbfced,29,36),(1228,29,38),(14936,29,40),(11371,29,43),(0x4b63f,29,45),(0xf380f,29,50),(0x6393a,29,51),(0x5d618,29,54),(0x69d2e,29,55),(64920,32,46),(0x46c27,34,35),(0xddfdc,34,48),(0x137355,34,50),(0x94aca,34,51),(0x29839,34,55),(345,35,40),(0x141ed0,35,46),(0xf2571,35,54),(50788,36,43),(0x1bfd72,36,52),(0x61081,37,55),(33875,38,46),(3239,40,43),(23179,40,45),(9567,40,51),(1970,40,53),(14246,40,55),(1401,43,43),(75064,43,47),(16925,43,52),(36922,43,54),(0x6bde9,45,46),(0x21e42b,45,52),(0x9e531,46,47),(0x1d93d,46,51),(0xb66ca,46,54),(0xf9c2e,47,47),(0x25d46,47,48),(0xbc7ea,47,51),(0x229ace,47,54),(0x7ba0e,47,55),(0x13e8dc,49,51),(12224,49,55),(0x55355,50,52),(0x1023b0,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(25464,![2,2,1,0,-1,1,2,-3,-1,0,-4,1,3]),(303,![18,17,12,2,-13,9,17,-30,-14,3,-40,13,25]),(3288,![2,-3,2,-2,-3,3,-2,0,-2,4,0,0,-3]),(77,![23,-32,23,-19,-30,30,-20,2,-21,40,2,3,-31]),(1127,![24,-20,-23,40,-10,-6,19,11,-6,-3,9,37,-7]),(491,![11,-39,17,-34,-19,-22,31,19,40,-23,-22,0,4]),(192,![7,8,34,-20,-4,-25,-17,-12,-17,-25,36,40,11])]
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
theorem conclusion : AffineWireTree.Solves t2324 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2324

namespace W113Vega13.C08.N2325
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2325
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2325.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,26468,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,0x41f19,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x2d85b,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,53456,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩,⟨2,87188,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020b04012f02]⟩,⟨2,80397,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,30431,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013002]⟩,⟨2,10411,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,7429,0x1121001010001,[.raw 2 0x177ddfd 8 0x137020b04012702]⟩,⟨2,70288,0x1110010200111,[.raw 2 0x15f7fd5 31 0x3236452b222a0c8e2314200a1e0a1614150a12059e1002d40e0d8b17013302]⟩,⟨2,0x1bef4,0x121101010001,[.raw 2 0x375ddfd 10 0x1370134013006012d02]⟩,⟨2,62947,0x20110101110,[.raw 2 0x3fd7757 8 0x127020137020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2325.length) := [(2024,0,0),(5651,0,1),(4129,0,2),(4806,0,3),(4821,0,4),(3631,0,5),(4655,0,6),(4425,0,7),(5111,0,8),(3616,0,9),(4804,0,10),(4518,0,11),(3924,0,12),(1869,1,1),(4822,1,2),(3983,1,3),(4450,1,4),(4968,1,5),(4072,1,6),(3770,1,7),(3386,1,8),(4957,1,9),(4067,1,10),(4211,1,11),(4585,1,12),(34754,1,40),(0x5291d,1,55),(2419,2,2),(3411,2,3),(5700,2,4),(3443,2,5),(4848,2,6),(4422,2,7),(5005,2,8),(4091,2,9),(3363,2,10),(3839,2,11),(4807,2,12),(3072,3,3),(4131,3,4),(4980,3,5),(4547,3,6),(3905,3,7),(4286,3,8),(4092,3,9),(5552,3,10),(0x10bf4c,3,11),(4664,3,12),(0x89756,3,16),(0x3f05a2,3,36),(21803,3,40),(51710,3,43),(0xcf244,3,48),(0x59a8c,3,54),(1697,4,4),(4941,4,5),(4158,4,6),(3698,4,7),(3403,4,8),(4681,4,9),(4231,4,10),(4645,4,11),(4769,4,12),(2030,5,5),(4590,5,6),(5321,5,7),(5724,5,8),(4016,5,9),(4981,5,10),(4419,5,11),(3726,5,12),(2493,6,6),(3490,6,7),(3468,6,8),(4821,6,9),(4115,6,10),(4679,6,11),(5879,6,12),(3047,7,7),(4653,7,8),(5377,7,9),(4771,7,10),(4057,7,11),(3145,7,12),(1951,8,8),(4978,8,9),(4637,8,10),(4785,8,11),(4008,8,12),(2437,9,9),(4346,9,10),(3810,9,11),(4282,9,12),(2759,10,10),(4944,10,11),(3774,10,12),(2353,11,11),(4748,11,12),(3389,12,12),(8849,14,54),(36831,16,43),(53261,16,45),(0x6f3f3,16,50),(34743,16,54),(0x3f2ee,18,35),(18976,18,43),(0x533a8,18,45),(0x4cd55,18,54),(34883,22,54),(0xab657,24,35),(23168,24,43),(0x43d3f,24,45),(0x37887,24,46),(0x53f12,29,35),(0x6525a,29,36),(335,29,40),(23183,29,43),(78939,29,45),(0x31264,29,48),(0x7cd77,29,50),(0x1af0c,29,51),(0x46552,29,54),(96,31,40),(11800,31,54),(0x475ac,34,35),(0x1c174a,34,36),(38179,34,43),(0x42301,34,48),(0x1c88f4,34,50),(0xa9213,34,51),(0x2a41a8,35,46),(0x71fc9,35,47),(40359,36,38),(0x17f14d,36,39),(6657,36,43),(0x67f5b,36,45),(0x29d3e,36,52),(1303,40,43),(38946,40,51),(31321,43,46),(86030,43,47),(1509,43,51),(42033,43,54),(0xa5829,45,46),(0x9b442,45,47),(0x1e63ce,45,52),(0x6b947,45,54),(70331,46,50),(0x27f00,46,53),(0xe4cf0,46,54),(0x6089c,47,47),(0x52cb6,47,48),(0x16b4bd,47,51),(0x1ddedc,47,54),(0x29486,47,55),(0xf4ead,48,51),(0x124a6f,48,52),(16194,50,52),(0x69082,51,51),(0x6a47c,51,52),(0x2797f,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(457,![3,-16,-12,-2,-4,9,-20,40,12,5,13,-5,-31]),(19342,![0,1,-2,2,1,0,-1,-2,0,-1,4,1,-1]),(156,![31,-31,14,5,-33,36,-17,-17,-40,21,7,10,6]),(971,![1,8,-5,-6,-6,12,-20,17,12,5,9,-6,-40]),(832,![19,-12,-25,40,-8,15,-4,-15,-8,-10,29,21,-4]),(2068,![2,7,4,-14,1,3,-7,1,-13,10,-7,40,-3]),(1615,![3,5,-16,-1,-11,4,11,8,-30,40,6,-17,5]),(7376,![40,1,-6,-15,6,-38,16,0,-3,-6,9,-1,-15])]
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
theorem conclusion : AffineWireTree.Solves t2325 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2325

namespace W113Vega13.C08.N2328
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2328.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x7fdeb513f980298,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x1c0eee0e3f8cfb4e,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩,⟨2,0x372aeca91a4a3af6,0x1101211000,[.raw 2 0x3f5dd7f 31 0x13302492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨2,0xbc230f4550b4264,0x101102110000,[.raw 2 0x375f5ff 12 0x130020132012f012e020308]⟩,⟨2,0x1e92f3f38b4c16e0,0x101101210000,[.raw 2 0x375ddff 23 0x1300202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0xd34a73314572a56,0x111211000011,[.raw 2 0x3575ff5 10 0x1340130012e06012f02]⟩,⟨2,0xddfb26c71710d6a,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x8c69ff029b29bda,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,0xd34a73314572a56,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020b04012f02]⟩,⟨2,0x1213e1b4d99287b6,0x111011020011,[.raw 2 0x3575ff5 8 0x138020704012f02]⟩,⟨2,0x52afd48f1588506e,0x1000110121100,[.raw 2 0x1fd775f 8 0x12f020704013802]⟩,⟨2,0x3e0d0523abc40e0a,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102013802]⟩,⟨2,0x3ccec864e706397c,0x110101000210,[.raw 2 0x35ddff7 29 0x13702122b032604a623461f1e1a01dc18461646126e0e01c80304f115]⟩,⟨2,0x93994db0a72cc0a,0x110101001210,[.raw 2 0x35ddf77 23 0x1370203040d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x1ada50939b5b8a34,0x1001010111201,[.raw 2 0x1f7757d 29 0x122b032604a623461f1e1a01dc18461646126e0e01c80304f115013702]⟩,⟨2,0x394cae7cd94390c8,0x120101010001,[.raw 2 0x37dddfd 13 0x1937012b01281907012d020904]⟩,⟨2,0x487063aa8fa2aa0,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013002]⟩,⟨2,0x1aed47469ae33de,0x101201110000,[.raw 2 0x377d5ff 10 0x130020134012f012e06]⟩,⟨2,0xdc7ab60df9e9b0c,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117013302]⟩,⟨2,0x133cd78da5bbe1c0,0x110012001111,[.raw 2 0x35f7f55 12 0x1320203040130012f012e06]⟩,⟨2,0x73c7b89669f6378,0x121001010011,[.raw 2 0x377ddf5 6 0x13802013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2328.length) := [(0x13b7f2d4a0aee21e4,3,13),(0x178f3aa6172f4ad94,3,16),(0xc4634f64159380dc,3,29),(0xeaec107d09012be,3,40),(0x2e91bebaf39e3c96,3,43),(0x1314764b0bc82e7e,3,44),(0x8fe474889a91b110,7,34),(0x262428ccdb504798,11,13),(0xd0eccbafac8fc7f4,11,16),(0x24d80022794b148b4,11,17),(0x1d3ca12c3f62c2ec,11,18),(0x444cd2c7451d6b5c,11,29),(0x639bd6527255b29e,11,43),(0x1da133ed596237cc,16,31),(0x1504ee8d5e46f0084,16,35),(0x14e4e40886454d2e,16,44),(0x1095e380a0eddcf8,18,35),(0x78c5239541c8dba,18,43),(0xd6ee1dbaa31c1d8a,18,45),(0xa48fe20cd1c3e2e6,18,48),(0x3beeb02c5953c268,24,24),(0x200f1425bd27480,24,25),(0x31555319767c4460,24,26),(0x1c2a218c62402404,24,31),(0x6c2689d54afdc6e0,24,34),(0x301a6cad82f73f168,24,35),(0x16b9a0c41b210b6,24,43),(0x26ed7f4df4664254,24,50),(0x8057aae58dc4ce30,24,54),(0x1f5c607ace1507848,29,35),(0x12a215cd2d6020f4,29,43),(0x5af6dee599abdd62,29,55),(0x1892e2f26c1ce75a,31,51),(0x7343516b762e0344,32,36),(0x4c86210bc9555e894,34,34),(0x1456d98a6658f2674,34,35),(0xbc2d01fb35e7a16e,34,39),(0x1de20d2f3414c13de,34,50),(0x1d5646fc3dc8b68a2,35,46),(0x239d922a59b66b62,36,38),(0x1cccbf3096fda21e,36,43),(0xb4e58249dd39b00e,36,47),(0x1dce8587347781d4,36,49),(0x54c7abd79f2b35ba,36,54),(0x3378c92d93baee836,36,55),(0x87314935e7cf320c,39,52),(0x92758cdc44c62d6,40,51),(0x900be5e7059026f,40,52),(0x3a982692268c37,43,43),(0x182b20f3236f8900,43,44),(0x133c0457dd2b588,43,47),(0x6746d7d41ae1065,43,52),(0x1ed3a496ac76c2556,44,44),(0x50847f0947f108421,44,55),(0x14b51857123e1c807,45,52),(0x2108992d3edb546d7,46,48),(0x859d76ac82c2afe2,46,50),(0x617f27e16a47244,46,51),(0xfe236a263a57038b,46,55),(0x21022490b5eab8452,46,56),(0xd59532cff9917041,47,47),(0x11abcb9b7d4351529,50,52),(0x124450c1312f536ce,51,51),(0x3c514df32c46a0f,52,54),(0x1af98e6a95eaec4e0,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2328 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2328

namespace W113Vega13.C08.N2329
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2329
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2329.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 35 → CachedRows.Data := ![⟨2,0x33c5874116e7b7343e39af0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x1a69bc9367599e2b0d24d43c,0x1000210101100,[.raw 2 0x1ff775f 23 0x1380201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x24f0232035cc23dccd2faef4,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x138023235032904c4232820141e7e1d141c141a281614131e0d039f17]⟩,⟨2,0x124398adfe249b80b37038b4,0x102111100,[.raw 2 0x3fdf55f 38 0x1fa3801c83719364b35039033643201e12d102b012628201e1f1e19461103f41b012e020b04]⟩,⟨2,0x3a04a4c4357f3120151dab2e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0xfa21dde8305a964c9bf4be6,0x120100110100,[.raw 2 0x37df5df 15 0x1937012b012632221909012e020304]⟩,⟨2,0x14fff186679694ca9636b3cc,0x110101010002,[.raw 2 0x35dddff 19 0x1937012b0128190701380135012e022202030a]⟩,⟨2,0x13fedc27cf208b52b1c1c88,0x110101011002,[.raw 2 0x35ddd7f 19 0x1937012b01283203190901380135012e022208]⟩,⟨2,0x131272afe5640196d8ee05fa,0x1100110101200,[.raw 2 0x17d777f 27 0x138020b04233719351433142e0f2d022b0126041d02180c162815]⟩,⟨2,0x62305fbefe4fc0e58d08754,0x110201010001,[.raw 2 0x35fddfd 15 0x1937012b0128190701380209020106]⟩,⟨2,0xb042128ce7a74c5c396919c,0x101101210000,[.raw 2 0x375ddff 23 0x1300202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0xb2975dd81271346b0cf7972,0x1102111000,[.raw 2 0x3f5f57f 29 0x133022d382d3728322d2d022b0220021f021912120210160e120d5f19]⟩,⟨2,0xdd669c347e8607a8429a86a,0x120101010001,[.raw 2 0x37dddfd 13 0x1937012b01281907012d020904]⟩,⟨2,0x1b99db03e3b07f9750054490,0x101102110000,[.raw 2 0x375f5ff 25 0x130020a380a370f2e0f2d012b021f0211040e140628031915]⟩,⟨2,0x4faaff1bc96160d506a9cfa,0x110201010011,[.raw 2 0x35fddf5 27 0x19370a330f2e052c022b041e041d04120a10040d23150138020904]⟩,⟨2,0xc63e87e7fa980a93bb2bc94,0x11001210011,[.raw 2 0x3d7ddf5 25 0x1933192d012b32230220161d021902160a1537130138020b04]⟩,⟨2,0x65fa294af946c2bc4bd4fba,0x111001210011,[.raw 2 0x357ddf5 29 0x3235032904c4232820141e7e1d141c141a281614131e0d039f17013802]⟩,⟨2,0x5a933647ccb8db2cdce14b2,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913013802]⟩,⟨2,0x539b2995628771bf8c320fa,0x101210001,[.raw 2 0x3fdddfd 32 0x7d384b3732331930322e062b01290196230a1f141d0a126417012d020b020906]⟩,⟨2,0x523007b022e7d8769779cb8,0x100101210001,[.raw 2 0x37dddfd 31 0xb380b370a300b2e062c012b0e230422021f02120210080b0e19012d020904]⟩,⟨2,0x1b5d29d8a4fdd00dea48b260,0x120101000110,[.raw 2 0x37ddfd7 13 0x13702192d012b012832091909]⟩,⟨2,0x67477f4ed7ec256e5ca289c,0x110201001110,[.raw 2 0x35fdf57 34 0x13702030403a9387d3002ac2e132b092904d822321d461b018c184612320d058a17]⟩,⟨2,0x1749ece2fe233bf196aa62a,0x1001010101112,[.raw 2 0x1f77757 19 0x1380135012e022202030a1937012b01281907]⟩,⟨2,0x2c32ec222e6b7601bf6bec0,0x101101010201,[.raw 2 0x375ddfd 29 0xf38053714361435142c012b061d021b0a180212080e280b2d19012d02]⟩,⟨2,0x757cc3356c7e3602641b3a6,0x1101121000,[.raw 2 0x3f5d77f 23 0x1330205370535052d012b02180610020f040e040d1413]⟩,⟨2,0x7bbab8803cc01807c72e20e,0x120100100110,[.raw 2 0x37df7d7 15 0x137022204192e012b012632031909]⟩,⟨2,0x471d083f641136b85070340,0x1110010020111,[.raw 2 0x15f7fd5 23 0x5370535052d012b02180610020f040e040d1413013302]⟩,⟨2,0x8682ead1b7cc9f97f4f0c46,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117013302]⟩,⟨2,0x14be8e7c91fd86ff386448f4,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x2430bd5a6845849a7bc1ec6,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012f020904]⟩,⟨2,0x141b1be546a9e43dca2cb278,0x120101001110,[.raw 2 0x37ddf57 15 0x137020304192e012b012632221909]⟩,⟨2,0x228870b9edd5a8a9fb2a4e0,0x110012001111,[.raw 2 0x35f7f55 12 0x1320203040130012f012e06]⟩,⟨2,0x2ba886ec9069167d5924648,0x1001010200111,[.raw 2 0x1f77fd5 21 0x1380135012e0222081937192d192c012b0128190b]⟩,⟨2,0xb3851e87aff215baa5affb8,0x1001011010201,[.raw 2 0x1f75dfd 19 0x19381935192e012b0126190b01370222020306]⟩,⟨2,0x25011294c2ba7e595be101e,0x1001012001111,[.raw 2 0x1f77f55 21 0x1380135012e02030819371930192d012b0128190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2329.length) := [(0x250e3018aab1d5587f33d698,3,38),(0x5349e9d3c26b1f8085eb2a,3,40),(0x1da5d1926bb41faf3dd32f90,13,13),(0x87c3b6ac003ee2a3e2973a00,13,14),(0x458d5ef533bc8b8a4745e6,13,40),(0x45ac3d740e17c67bedd34f5c,16,16),(0x9240f7823ae9718889455f2,16,43),(0x33c5874116e7b7343e39af0,17,18),(0x5451a75dcfbeb21ea11de1c8,17,44),(0x25c52de74b9902fbc75d02,18,38),(0x80fca4c1ecbf73f650bf32e,19,43),(0x2b3c617eebe9014f4c43508,19,47),(0x60ef41dbfefdf02144e502fc,20,35),(0x1712be3c9d9950abc136e25a,20,51),(0x28bb78d3ecaac15a66b11ec2,20,54),(0x971ca609c9ef7b75bae9250,21,46),(0x28819ecf03b67dc1f9a77c08,22,22),(0x1c067f191646a779ff176f8c,22,27),(0x175638603e6709b0b28874f4,23,35),(0x8b463ada3392f4cfb74ff64,24,25),(0x6f964da1a8943c51cf93c058,24,35),(0x32234fbc762785237e1fdf8,24,42),(0x8d8648a64cdc9dd9254527c,24,43),(0x13d0b3c2429eeb3efa2fd298,25,47),(0x559e6c34889ff98d6d29c7d0,26,35),(0x1de66cbf96fe3d363f32dc0,27,35),(0x8e6dc5ab3ef4395a7b95c36,27,54),(0x2b4133a78fb4f7b138ba38e,28,43),(0x1aec7976d8cf7486707e7038,29,30),(0x553d71cb966f33753b0a3250,29,32),(0xba2692a528b6f21dd6b93a,30,43),(0x4e854f33b1966d8cbe60c5a,31,43),(0x7ea60f70c4be26006057c0c,31,45),(0x373bb38102ea4b49a07b2fe,32,43),(0x3d29616403c15f1b56013aa8,32,52),(0xadfbcb1e3bd376369b8ac6,33,43),(0x25e7269209fc28d6c57566c0,34,38),(0x132cc918118c8dfdeec6d71e,34,42),(0x1c1731eb5998904e04de5ff6,35,41),(0x96c2f5e67581756031f0cf6,35,42),(0x1cc5a28f0dff1922e68d53cc,38,44),(0x9844b0c6c812638a1a45dd0,38,46),(0x11b0d2dc18bc7f1a6bf773d,38,54),(0x9a21d156fe9b10b9d8dfb5d,38,55),(0x324ffdf0409990a98f91841c,38,56),(0x14af2e2bc37352605849de5,40,43),(0xded89ebf7c8ae3f4e1072c9,40,46),(0x7e8a16d7ccc7a85e28aeb4f,40,50),(0x98b0f61f1f3e7126937ab56,40,55),(0x6ef6d84aad6283c34bed10,41,43),(0x1aa5062e6934ccbca0bc18e2,41,51),(0x19ef5e1a2fedb8ac5b2efc7,41,53),(0x7b6d22d82925d9779e334f,42,43),(0x62847ca6db57498995a6397,42,45),(0x55a1e94daaa73833b35a907,42,51),(0x1debaaa1d7f416216f2bfb2e,42,55),(0x6775ff0ea2b92f8a4f1c98f,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C08.N2329

namespace W113Vega13.C08.N2332
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2332
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2332.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x12421d4359642c9a100c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,0x96e3701c162a4b936d8,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1380201320209020306]⟩,⟨2,0x11892fb3bec802b78ad4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x2a3822f3e753b59171e8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0xc45a82cf02b809f749c,0x1001010111002,[.raw 2 0x1f7757f 10 0x137020136020b020106]⟩,⟨2,0x56fd5265f8a19b86e9c,0x1001102110000,[.raw 2 0x1f5f5ff 17 0x13801330130012e020c020b0132020304]⟩,⟨2,0x1095ff5e459d5a116cb4,0x100102111100,[.raw 2 0x37df55f 10 0x132012f012c06012e02]⟩,⟨2,0x4cc03066552846bf1dc,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020b04012f02]⟩,⟨2,0x299884ee7d566acdd868,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x239013801320130012e0206020d01340130012d06]⟩,⟨2,0x8b9d4be51e758247688,0x1101001210001,[.raw 2 0x177ddfd 12 0x13901320130020c08012702]⟩,⟨2,0x3516e3c9a1a8144090,0x101102110000,[.raw 2 0x375f5ff 12 0x130020132012f012e020308]⟩,⟨2,0x785013c25a8a2efd0b4,0x101101210000,[.raw 2 0x375ddff 23 0x1300202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x1e02dd2a4216dd05790,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013002]⟩,⟨2,0x58260382e15ad16628,0x1001010211011,[.raw 2 0x1f77d75 14 0x13702010401360130012d020b08]⟩,⟨2,0xa97028bff94466cc988,0x111211000011,[.raw 2 0x3575ff5 10 0x1340130012e06012f02]⟩,⟨2,0xa388504970c16e1c6e0,0x1110210000111,[.raw 2 0x15f7fd5 12 0x1380134012e020b08013302]⟩,⟨2,0x10a98bddf6498ad424,0x110101200110,[.raw 2 0x35ddfd7 14 0x1360130012d020b02010a013702]⟩,⟨2,0x68aa7001fa833a9dd4,0x111111000012,[.raw 2 0x3555ff7 14 0x1340130012e0601390132012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2332.length) := [(0xc58c0a9cae71bea500,1,20),(0x157c155a30e53e315d08,1,29),(0x25269eb14c36a81abaf0,13,13),(0x206235749b5491332298,13,44),(0x1479dc743617362eb85c,13,51),(0x18786ad7e4fad722134,13,57),(0x7cf8adec29764288bd4,14,14),(0xfe17c36dc244c6150d0,14,54),(0x38f808e3de22b03ecaa0,15,57),(0x2bba922139d837df595c,16,16),(0x234a583a2f07730d55d0,16,24),(0x86bf8a83e9dedbe22e0,16,26),(0x4714e56396cf753cc1b8,16,29),(0xd32080f9560806b84c,16,39),(0xb096759bbb413e21960,16,43),(0x5ccfc1cc0d18c13c03b0,16,44),(0xede18641eb0cafc647a8,16,45),(0x3f98bd619c35171a1924,17,57),(0x54f17f4247e2d1603e,18,43),(0x3cd1be42962ddf0d75fc,18,53),(0x116f01f12a52176369c,19,43),(0x530e31c1e1487dc7e77c,20,48),(0x70f6133473afb80ba24,21,57),(0x6c3069ab39870c5dc464,22,46),(0x6b41eeacba8e249a780,24,25),(0x2fe8b457b9955dbe700,24,29),(0x6abb047467a29377bc8,24,30),(0x9f782fcdb60ccb04f2d8,24,39),(0x9d49c232c74d4be25e,24,43),(0x12c44f1f250b278e794c,24,56),(0x29011a671e8b2a768e8,25,29),(0x1c6641a065adac8ba9b0,25,46),(0x13c181cfe9b6251de0c0,25,51),(0x3c4221a729126f1ca5b0,25,57),(0x2e0a0d62d71b96bcbc0,26,29),(0x5f7c029216d8feac8394,26,57),(0x1c2af14c76c2d499c68,27,27),(0x1f343ce73b9aac25f90,27,48),(0xc22c3664cd45867f88c,27,50),(0x247591504d99bea44900,29,39),(0x73f344b811ff0aac9ca,29,43),(0x5b8be11d24e8036d7040,29,45),(0x1b6f5b286a3be3c32cb4,29,48),(0x415a0359c12253ee076c,29,51),(0x7b1cffb99776a30ccbc,31,54),(0x16ec2dce7392d9718250,32,36),(0x264ee5fe0e4955c970c4,32,51),(0x2ab60387e59c781d68dc,33,44),(0xdf734db0f2c947b5720,33,51),(0xaffeb8c412ebea6ae2c,33,57),(0x2b277959fd4770d437a0,35,46),(0x13a204dea28ff05aef68,36,38),(0x28d295d1436acb5ab6c2,36,43),(0x41f7e084c231e596422c,36,53),(0x52a22dac2c523497294,38,48),(0x30f2185bcc57ca09bde,38,51),(0x1139c0e8b9fc71ee4ba4,38,57),(0x152e11a5b1c19d4ec36,40,45),(0x25c49e55e5e37d7835a,40,50),(0x4b097a015d2f461408,40,53),(0xdc49bd5cab2c531688,41,48),(0x4c7c65b693a108ef7c8,41,51),(0x1f62c47b7eab493410e,42,48),(0x40b7eda4e5a680494c0,42,53),(0x4fdf64c1d62bc67f4b3,43,44),(0x1050357843ce90840453,43,46),(0x6594e565039aa53a33,43,48),(0x52c7fbbe06744e0b01b,43,51),(0x5283d80d894ae6a3ef,43,56),(0x11f90a40caee180573b0,43,57),(0x8b2fa35dd175c8341ea,46,50),(0x729f3ba6a89cc09fd6c1,51,51),(0x2033b8df62639cebf066,53,56),(0xba1c816061a8d1171bc,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2332 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2332

namespace W113Vega13.C08.N2334
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2334
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2334.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x17500a5,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,0x6bd11fb,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x4a605db,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩,⟨2,0x4e8a56e,0x1101211000,[.raw 2 0x3f5dd7f 31 0x13302492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨2,0x690ec0,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,0x4a25e34,0x111011020011,[.raw 2 0x3575ff5 8 0x13a020704012f02]⟩,⟨2,0x19b2642,0x1000110121100,[.raw 2 0x1fd775f 8 0x12f020704013a02]⟩,⟨2,0xb003c0f,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102013a02]⟩,⟨2,0x47acb83,0x121001010011,[.raw 2 0x377ddf5 6 0x13a02013102]⟩,⟨2,0x1777d4d,0x1001010111002,[.raw 2 0x1f7757f 10 0x137020136020b020106]⟩,⟨2,0xa074a4,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013002]⟩,⟨2,0xf19c70,0x110101000112,[.raw 2 0x35ddfd7 10 0x136020b020106013702]⟩,⟨2,0x58e635f,0x1001020111001,[.raw 2 0x1f7f57d 6 0x13702013902]⟩,⟨2,0x65657a,0x1110210000111,[.raw 2 0x15f7fd5 12 0x1380134012e020b08013302]⟩,⟨2,0x1c10378,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,0x2d7d949,0x110012001111,[.raw 2 0x35f7f55 12 0x1320203040138012e012c06]⟩,⟨2,0x1ebcdd7,0x110121000110,[.raw 2 0x35ddfd7 6 0x13902013702]⟩,⟨2,0x4366f7d,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2334.length) := [(0x1a31f,0,0),(0x34619,0,1),(0x34bed,0,2),(0x34590,0,3),(0x34db8,0,4),(0x34a54,0,5),(0x34839,0,6),(0x343e9,0,7),(0x34f53,0,8),(0x345b6,0,9),(0x34642,0,10),(0x34bad,0,11),(0x349ba,0,12),(0x1a3a7,1,1),(0x34ce4,1,2),(0x3474f,1,3),(0x34865,1,4),(0x34d73,1,5),(0x348d1,1,6),(0x3474a,1,7),(0x34ccd,1,8),(0x133ffc7f,1,9),(0x34679,1,10),(0x133344916,1,11),(0x34aa5,1,12),(0x14e9f0d0,1,24),(0x4266fd65,1,34),(0x12e2a2a3,1,44),(0x2ac038f7,1,54),(0x399853b,1,55),(0x1a047,2,2),(0x34b80,2,3),(0x34acd,2,4),(0x34716,2,5),(0x34c12,2,6),(0x34996,2,7),(0x345f5,2,8),(0x34a27,2,9),(0x34ef3,2,10),(0x3484a,2,11),(0x34713,2,12),(0x1a4f9,3,3),(0x3494e,3,4),(0x34c16,3,5),(0x349f9,3,6),(0x344a1,3,7),(0x35168,3,8),(0x34597,3,9),(0x3481a,3,10),(0x1843b4b05,3,11),(0x344ca,3,12),(0xa65587f,3,13),(0x374f56e,3,16),(0x3c650693,3,36),(0x1003f530,3,43),(0x8ef48912,3,44),(0x608cb801,3,45),(0x7f02870e,3,48),(0x93d0c81d,3,56),(0x78ca2fa4,3,57),(0x1a3f4,4,4),(0x34778,4,5),(0x3473b,4,6),(0x34de3,4,7),(0x346fb,4,8),(0x349f2,4,9),(0x3495c,4,10),(0x3448b,4,11),(0x34ab4,4,12),(0x1a553,5,5),(0x34779,5,6),(0x34d88,5,7),(0x3442f,5,8),(0x34f3e,5,9),(0x34b47,5,10),(0x345f8,5,11),(0x348ef,5,12),(0x1a62b,6,6),(0x3492a,6,7),(0x34ae6,6,8),(0x348d9,6,9),(0x348db,6,10),(0x34b54,6,11),(0x34945,6,12),(0x1a1b5,7,7),(0x34cdb,7,8),(0x34881,7,9),(0x345cf,7,10),(0x34cfe,7,11),(0x34b23,7,12),(0x1a27a,8,8),(0x34a03,8,9),(0x34ea0,8,10),(0x34af1,8,11),(0x3466e,8,12),(0x1a2f7,9,9),(0x345c2,9,10),(0x349b5,9,11),(0x34fa8,9,12),(0x3a67416,9,43),(0x1a2e6,10,10),(0x34dd1,10,11),(0x34954,10,12),(0x2713757c,11,11),(0x342b7,11,12),(0x6f56a652,11,36),(0x521df7a,11,43),(0x1ec8ccbe,11,53),(0x62539320,11,54),(0x1a472,12,12),(0x1cfff0df,16,35),(0x1a73111,16,45),(0x21021e9,16,54),(0xb4b2f7,18,43),(0x1a84d735,18,45),(0x1851f14c,18,48),(0x5b84d1,18,57),(0x5d4f17e,19,48),(0x63905df0,24,35),(0xa37e9c,24,43),(0x52e9c8a,24,45),(0x61e07b0,24,53),(0x26fa014,24,54),(0xb4bda5,24,56),(0x139118e,29,43),(0x78a0e2,29,48),(0x1f7249e7,29,50),(0x1cbb81de,29,51),(0x48f30f4,29,53),(0x82cec984,34,57),(0x135adb87,35,46),(0x379d3e70,36,54),(0xe27427,43,46),(0x1ccb8deb,44,47),(0x2627796a,45,46),(0x27899524,45,52),(0x163be423,45,55),(0xf68ff9e,46,51),(0x2d6b53f4,46,53),(0x29259341,47,47),(0x4e0b561,47,51),(0x16caefb9,48,54),(0x45387a1,50,52),(0xc84e8a3,51,51),(0xa2acd65,52,53),(0x6c1289c,52,56),(0xf4d0110,52,57),(0x8eff660,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2c531,![10,-16,-11,-21,11,10,-12,22,-33,25,-15,-40,36]),(0x9d405,![6,2,-14,-29,0,13,5,-4,-12,12,-6,40,1]),(0x2bf85da,![1,0,3,-2,-3,1,-2,2,2,0,0,-2,-4]),(0x758f0,![32,-39,10,12,0,-36,13,-1,21,-40,0,17,1]),(0x1f6513,![16,-8,-13,14,23,21,-40,-1,-5,-17,-2,-10,5]),(0xb65af,![38,8,-23,19,-23,-21,7,40,-33,13,24,-29,-4]),(0xb6b78,![18,0,14,-40,20,-20,-7,-5,-17,9,-12,-11,9]),(0x45d42,![2,2,40,-15,-16,-15,-3,13,3,25,-14,-19,-11]),(0x72629,![2,-36,27,-5,-12,9,-1,1,21,-40,-19,16,20]),(0x10aace,![7,8,10,-2,-1,-18,9,-7,-13,8,0,40,4]),(0xaab65,![25,-7,5,23,10,1,-26,20,-40,4,-10,-10,37]),(0x2ad7f7,![15,-16,-10,-40,26,6,-4,-15,-7,9,-17,-1,-2])]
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
theorem conclusion : AffineWireTree.Solves t2334 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2334

namespace W113Vega13.C08.N2335
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2335
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2335.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x136a08c27b6d61a8b3bc3d8,0x1000210101100,[.raw 2 0x1ff775f 23 0x13a0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x478674f717b75db549e000,0x2000100110100,[.raw 2 0x3fdf5df 10 0x13802012e020b020306]⟩,⟨2,0xfe96dd0b0e84b842dce32e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x4991aa3a2782bc96a4f300,0x2100100110100,[.raw 2 0x37df5df 10 0x138020b04012e020304]⟩,⟨2,0x391be5ac5003264ee1f880,0x2100100111100,[.raw 2 0x37df55f 8 0x12f020b04012e02]⟩,⟨2,0x8b22f4ebafbd88d6674ebc,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1380201320209020306]⟩,⟨2,0x2fb78c80917ce763df6edc,0x1000200110100,[.raw 2 0x1fff5df 10 0x138020134012e012c06]⟩,⟨2,0x22e2fa745b2c960dc13daca,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13a023235032904c4232820141e7e1d141c141a281614131e0d039f17]⟩,⟨2,0x1fdc8f732a3def70b6a96a,0x1101211000,[.raw 2 0x3f5dd7f 31 0x13302492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨2,0x5d0ec96d0bb7bb48d81a58,0x101101210000,[.raw 2 0x375ddff 23 0x1300202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x109b84c2be7ea051d9af4a0,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩,⟨2,0x632527b2947a20d4a43916,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x1380209040132020304]⟩,⟨2,0x11aef9207470eb2e7578e8,0x111211001011,[.raw 2 0x3575f75 10 0x134012e012c06013802]⟩,⟨2,0x9dd7d0394fecf7ee9ec3a,0x1010012000111,[.raw 2 0x1df7fd5 10 0x132012f012e06012c02]⟩,⟨2,0x4c772613b0052b271c26b8,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013002]⟩,⟨2,0x66e21bb61d4104132ea2bc,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117013302]⟩,⟨2,0x939ab451b0b1719d4dace2,0x1110210000111,[.raw 2 0x15f7fd5 25 0x693a0536052b021f2e1d0418021702133610320e7d15013302]⟩,⟨2,0x2af6182993e3f52c1c6280,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12e02012f020b04]⟩,⟨2,0x72c7503d45e4fb3feb76c,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020b04012f02]⟩,⟨2,0x81a936b0b4cad7db20cd4,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12e020132012f012c06]⟩,⟨2,0x263cee65d23d8952dc515c,0x111001010211,[.raw 2 0x357ddf5 21 0x3235192d012b01260a20141d0a160a0e4b11013a02]⟩,⟨2,0x49c98f90c39fc99ef40174,0x1101210001,[.raw 2 0x3f5ddfd 13 0x1933012b012a1907012d020b04]⟩,⟨2,0x12954c2b0d856b7303e93c,0x1001020111001,[.raw 2 0x1f7f57d 6 0x13702013902]⟩,⟨2,0x28a8c19a7a8856ef8c8284,0x1001010211011,[.raw 2 0x1f77d75 14 0x13702010401360130012d020b08]⟩,⟨2,0x60b6963f6ea4448942cf34,0x1001010111002,[.raw 2 0x1f7757f 10 0x137020136020b020106]⟩,⟨2,0xd9c1697dfd510c3898be10,0x101101010201,[.raw 2 0x375ddfd 27 0x143a14361435142c012b081d021b08180211080e280b2d17012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2335.length) := [(0x4cff62208a3b4c455cabe,3,38),(0x445dc950897d0ff1471e04,3,41),(0x1a7325051216558f554215c,13,14),(0x3ddd8ace84891d7ea0ec964,13,35),(0x2337e50eefc08917befede,13,43),(0x226ad085a7f9193e3b1efc,13,46),(0x12841a05940bd0194d4baf0,14,14),(0x83ef8d911d2be8f161c104,15,53),(0x2fc57c5942d112a68f93734,16,16),(0x411ee9ba5c23426e2011ae,16,43),(0x27b036e68400ff677411f8,16,47),(0x108f820b5074ee7e56fa18,16,53),(0x24fdf87f08ce3067ec32406,17,44),(0x5cf912bceb6e547b278144,17,53),(0x572cc43a382767445e3462,18,43),(0x1e90fa61fe5b67296327d4a,18,45),(0x1458d771ac419914efb6e54,18,57),(0x1ef7d4cc2865f9452ddf794,19,44),(0x2a821dd2252367953288ea0,19,53),(0xad9bafe3a286039936e9d1c,20,35),(0xeb798236a8c6e298c805ec,20,39),(0x1147ed37e672003c3706dc,20,43),(0xbb77ab82eb032b27c81bf6,20,51),(0xbad2ec86ab76b06b141d6c,22,29),(0xef2ff49edcf66081a48b30,22,53),(0x4e43fc6920d7ee4e349acc0,24,35),(0x318608e755b17fc8023f626,24,51),(0x377bfd54e7b1cfcd4802c40,26,45),(0x3afc9a11b20a80ddf74603c,27,34),(0x1157eea81058c54397286a0,27,35),(0x10b335309caf20249590d0e,27,54),(0x124bd580301b022c0dffbf6,28,53),(0xa5ca8ade9e82ffe840c05c,29,29),(0x2711fee603afe606b9443c8,29,32),(0x4053354f196971824f39bc4,29,39),(0x25552dd71032360b46fb60,29,43),(0x2cafc11ac0f6a813cffea9c,29,48),(0x1805912f518a91617bb0a9a,29,51),(0x1153bf5857ef017bfa95fa2,30,52),(0xd8e92f90146e99f623f2d6,30,58),(0x920e202885311675ce1154,31,32),(0x11a1bebde5959680194dfa,31,54),(0x30ddf7d231da5a389ce0006,32,44),(0x1a82772568d94ec1969b722,32,58),(0x13742936bc1ee3e63989902,35,40),(0x2534b45914ebdba0874f4,35,41),(0x404320284327b7f3b10a94,38,58),(0x5b2ac95c4e99a686f5d965,39,39),(0x30b20ef1be146fa7abb3c8b,39,54),(0xd232d3bd593749889136,40,43),(0x2201e55180f55a17f7f4ee,40,45),(0x3eb1ef36d405e700cc281,40,50),(0x506ee4adfdba9dd988f4fb,40,51),(0x537518dc7de791850d3b5,40,53),(0x3e004a838440ca92c891e,41,43),(0x37ed4e016ec5b7e755eff4,41,45),(0xe1655390a19573a476dbb,41,51),(0x1c83c17f837f6ca4533807,41,53),(0x19127a0d22494091339f92,42,51),(0x38a6d55b70ae268c488e79,42,53),(0x8be8996fd63fbd748b92,43,43),(0x53a74f4c97c14775323a64,43,52),(0x274c4d4128cadb437ba237,43,55),(0x159f596c8a27cdd1ed5b22,47,47),(0x11a63ca60418dd5c17d9a55,54,57),(0x3398327891e4303b28f4148,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2335 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2335

namespace W113Vega13.C08.N2338
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2338
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2338.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,415,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013202]⟩,⟨2,0x26697,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩,⟨2,12043,0x1100100111200,[.raw 2 0x17df57f 14 0x12f020b04013a0136012d020908]⟩,⟨2,0x252e5,0x1000100121100,[.raw 2 0x1fdf75f 32 0x12f024b3a19381932052e0a2d022b2827032628230a221e1d0816180d01a51b]⟩,⟨2,0x18da4,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12f020a38053605350a320530052d0a22021d0418040e1415]⟩,⟨2,46350,0x111011020011,[.raw 2 0x3575ff5 32 0x4b3a19381932052e0a2d022b2827032628230a221e1d0816180d01a51b012f02]⟩,⟨2,92453,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020b04012f02]⟩,⟨2,3394,0x1101211000,[.raw 2 0x3f5dd7f 31 0x13302492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨2,77391,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,17123,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117013302]⟩,⟨2,75820,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,61837,0x1010210001111,[.raw 2 0x1df7f55 10 0x134012f012e06013002]⟩,⟨2,0x29733,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,15700,0x1001010111002,[.raw 2 0x1f7757f 10 0x137020136020b020106]⟩,⟨2,16271,0x110210001111,[.raw 2 0x35f7f55 10 0x134020130012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2338.length) := [(1310,0,0),(2959,0,1),(2199,0,2),(2831,0,3),(3227,0,4),(2701,0,5),(3204,0,6),(2292,0,7),(2984,0,8),(3347,0,9),(3004,0,10),(2720,0,11),(1442,0,12),(714,1,1),(2664,1,2),(2928,1,3),(3066,1,4),(3650,1,5),(3121,1,6),(2017,1,7),(2967,1,8),(3092,1,9),(2001,1,10),(3659,1,11),(3019,1,12),(30846,1,38),(32181,1,40),(1137,2,2),(4352,2,3),(3416,2,4),(3765,2,5),(1812,2,6),(2177,2,7),(2959,2,8),(2364,2,9),(3705,2,10),(2443,2,11),(2295,2,12),(606,3,3),(2268,3,4),(2052,3,5),(3130,3,6),(3611,3,7),(3518,3,8),(1942,3,9),(1453,3,10),(3669,3,11),(4319,3,12),(0xe8557,3,35),(0x6ef56,3,48),(0x3a6c6,3,54),(1201,4,4),(2280,4,5),(3233,4,6),(2565,4,7),(2411,4,8),(2700,4,9),(2433,4,10),(3167,4,11),(3509,4,12),(1065,5,5),(2170,5,6),(4435,5,7),(3482,5,8),(1568,5,9),(2789,5,10),(2371,5,11),(3165,5,12),(1822,6,6),(2102,6,7),(2019,6,8),(3739,6,9),(3550,6,10),(2650,6,11),(2802,6,12),(1571,7,7),(3096,7,8),(3499,7,9),(3024,7,10),(2586,7,11),(1064,7,12),(644,8,8),(3433,8,9),(3152,8,10),(1635,8,11),(4044,8,12),(1374,9,9),(2987,9,10),(3138,9,11),(2025,9,12),(559,10,10),(3842,10,11),(3874,10,12),(797,11,11),(3964,11,12),(0x57f89f,11,36),(31632,11,43),(1103,12,12),(91769,12,43),(98206,12,54),(0x94505,12,58),(65847,13,34),(0x3a49b,13,56),(92860,15,36),(27769,16,43),(0x7a605,16,45),(0x81228,16,51),(41648,16,58),(4294,18,43),(0x44428,18,58),(40532,19,58),(18517,20,58),(0x3797e,24,35),(2301,24,43),(0xf4c6e,24,45),(0x40d68,24,54),(0x48b1a,24,58),(0xa3096,29,35),(0xe9502,29,36),(12748,29,43),(0x12217a,29,45),(0x6bbed,29,48),(16089,29,51),(0x980b7,29,54),(0x3cc7c,29,56),(0xec8ae,29,58),(34011,32,56),(5158,34,38),(0x234d3c,34,45),(0x69286,34,51),(0x10ce1d,34,58),(0x4e4ad,35,56),(44714,36,38),(17901,36,43),(0x8ad73,36,47),(0x197d16,36,52),(0xb2c01,36,54),(5719,38,56),(613,40,43),(24134,40,56),(23657,43,44),(16690,43,47),(1928,43,48),(64713,43,55),(0x1a00fd,45,46),(0xb7d0b,45,52),(0x78f5e,45,56),(0x2457c,46,47),(0x34909,46,54),(0x1e2dd8,46,58),(0x1591c6,47,51),(0x627df,47,56),(0xfaa85,47,58),(0x205d9,48,56),(0x9d294,51,51),(0xac8f0,51,55),(0xe2210,52,58),(0x296da,54,55),(63744,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(69,![2,-6,-22,40,0,29,-14,-16,-39,28,24,-26,2]),(1460,![1,-29,-22,7,-1,16,21,-24,19,13,-2,39,-40]),(698,![2,-9,-6,-1,-11,18,-21,40,7,2,1,-24,-38]),(171,![26,-40,13,-25,-26,4,18,30,-10,5,-37,-2,40]),(1149,![33,32,4,-6,-30,-40,4,28,-11,-26,38,6,3]),(1997,![26,-15,-36,-11,2,-15,40,-9,-5,34,3,16,-37]),(1036,![13,-5,28,-26,-11,1,8,-10,-19,11,-33,22,40]),(987,![8,-7,-8,-8,-15,12,3,15,-12,15,0,-40,8])]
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
end W113Vega13.C08.N2338

namespace W113Vega13.C08.N2342
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2342
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2342.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,31129,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,0x19505,0x1000100121100,[.raw 2 0x1fdf75f 36 0x12f0201fa3d01fa3801e13201fa300b2b01fa2701260a1e0a1b0a1a5a1801d20d068719]⟩,⟨2,47316,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a0139012c06013202]⟩,⟨2,0x1ce9c,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩,⟨2,19638,0x111211000011,[.raw 2 0x3575ff5 10 0x1340130012e06012f02]⟩,⟨2,0x1d461,0x111011020011,[.raw 2 0x3575ff5 36 0x1fa3d01fa3801e13201fa300b2b01fa2701260a1e0a1b0a1a5a1801d20d068719012f02]⟩,⟨2,50057,0x1101211000,[.raw 2 0x3f5dd7f 31 0x13302492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨2,0x1db0c,0x1001010111002,[.raw 2 0x1f7757f 10 0x137020136020b020106]⟩,⟨2,0x2dd72,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102013d02]⟩,⟨2,12696,0x1001010210011,[.raw 2 0x1f77df5 12 0x139022204013a0132012c06]⟩,⟨2,3593,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x190d2,0x121101010001,[.raw 2 0x375ddfd 26 0x4b3b7d3a32387d30082b03265a1d0a1c1e183c0e02ac15012d02]⟩,⟨2,34817,0x110101000112,[.raw 2 0x35ddfd7 10 0x136020b020106013702]⟩,⟨2,46753,0x110012001111,[.raw 2 0x35f7f55 12 0x132020304013a0139013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2342.length) := [(8626,0,0),(16044,0,1),(16815,0,2),(17565,0,3),(17816,0,4),(16289,0,5),(15866,0,6),(15892,0,7),(16573,0,8),(15083,0,9),(17176,0,10),(16449,0,11),(17353,0,12),(8363,1,1),(17505,1,2),(16859,1,3),(15796,1,4),(16977,1,5),(16620,1,6),(16910,1,7),(17119,1,8),(16535,1,9),(16750,1,10),(0x46d5f3,1,11),(16817,1,12),(0x6927e,1,24),(0x11ee84,1,47),(0x2cfea5,1,48),(79402,1,59),(7702,2,2),(15324,2,3),(17985,2,4),(15376,2,5),(18378,2,6),(15649,2,7),(15975,2,8),(17984,2,9),(16745,2,10),(17244,2,11),(16608,2,12),(7753,3,3),(16939,3,4),(17104,3,5),(17204,3,6),(17359,3,7),(16409,3,8),(18266,3,9),(15939,3,10),(16746,3,11),(15174,3,12),(0x2b04c,3,43),(0xf14d2,3,44),(0x294468,3,47),(0x18336e,3,48),(85560,3,51),(8423,4,4),(17093,4,5),(15299,4,6),(16834,4,7),(16958,4,8),(15451,4,9),(15962,4,10),(16157,4,11),(16669,4,12),(8282,5,5),(17050,5,6),(16581,5,7),(16459,5,8),(16980,5,9),(17447,5,10),(16688,5,11),(16606,5,12),(8223,6,6),(16977,6,7),(17060,6,8),(16202,6,9),(16560,6,10),(16905,6,11),(17710,6,12),(8222,7,7),(16730,7,8),(16609,7,9),(17740,7,10),(17013,7,11),(16789,7,12),(8328,8,8),(17273,8,9),(16937,8,10),(16426,8,11),(16141,8,12),(7705,9,9),(17609,9,10),(17006,9,11),(18046,9,12),(7931,10,10),(16401,10,11),(15495,10,12),(8144,11,11),(17426,11,12),(0x1897d,11,43),(0xcc7da,11,51),(23653,11,53),(8247,12,12),(0x22cb6,12,43),(10782,13,56),(2634,16,31),(0x2d0a0,16,36),(5412,16,43),(4505,16,45),(39845,16,50),(66526,16,51),(56514,16,54),(0x45b4d,16,56),(0x23cfa,16,59),(54644,18,45),(0x82347,18,48),(0x2317b,18,51),(7730,19,43),(0xe2a81,19,45),(56276,24,25),(0x354b3,24,34),(0x1c45bf,24,35),(65348,24,53),(0x23564,24,54),(497,29,43),(0x3ce70,29,48),(0x6b359,29,50),(0x2bbbc,29,51),(0x76ace,29,53),(0x6aa85,29,59),(0x143a16,34,45),(0x82d2e,34,57),(53786,35,57),(8846,36,43),(85839,36,48),(85279,39,59),(45786,39,60),(159,43,43),(45411,43,52),(15123,43,56),(72418,43,58),(12147,43,59),(0x2e55fa,45,56),(0x13478d,45,58),(0x8c397,45,59),(0x6a801,45,60),(0x2e268,47,47),(0x48c71,47,48),(0x98e54,47,51),(0x205f98,48,58),(0x71a03,48,60),(0x2de75,50,58),(0x1a9b1,50,60),(0x63a40,51,55),(0xa814f,51,59),(0x28090,53,55),(0x4675a,53,57),(0x4e5b6,53,59),(9630,55,56),(0xf54f7,56,57),(0x8ff8b,56,59),(0xe55a5,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(321,![22,-9,31,-22,-29,26,-14,31,7,15,-40,-7,-21]),(1162,![19,-28,-29,23,-1,28,0,16,-34,4,-17,21,40]),(861,![1,-5,-39,25,1,24,-26,22,14,-6,22,-19,-40]),(2196,![3,12,2,7,3,-8,-3,10,-14,8,-2,-40,15]),(6000,![28,9,-40,-37,31,-12,23,-4,-16,36,-14,1,-28])]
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
theorem conclusion : AffineWireTree.Solves t2342 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2342

namespace W113Vega13.C08.N2343
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2343.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xcdd263bed5dda07a3b2bda,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12f0201963819357d327d304b2d062b4b2701263223321d32185a0d02de19]⟩,⟨2,0x18b1d6e08476d2c4c03150e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x5aaafd1fb737c0cb7ab208,0x1000210101100,[.raw 2 0x1ff775f 23 0x13d0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x265878cbfec5e913746d2c4,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13d023235032904c4232820141e7e1d141c141a281614131e0d039f17]⟩,⟨2,0x47e85b2df02f900e3eef1e,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12e02012f020b04]⟩,⟨2,0x118fa265fd248eb1b33c82,0x1000102110100,[.raw 2 0x1fdf5df 14 0x13a013901320130012f0a013802]⟩,⟨2,0x1236610b056c18abdb52664,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩,⟨2,0x9b8b427bfa87dc510fe2dc,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0x60819f9164c1065538b7bc,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x144599487994442033f8e4,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202013a0139012c06]⟩,⟨2,0x1f39bf451d0c3e1e16beb6,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012f020904]⟩,⟨2,0x948f14471a8d30ccd7c070,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013002]⟩,⟨2,0x68e7478f29cdad68ca308,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117013302]⟩,⟨2,0xfbe04b7d35b0c8fd1a32c,0x10102101100,[.raw 2 0x3ddf75f 12 0x13a01330132060139020b04]⟩,⟨2,0x45f5f017c4738b77de8540,0x111201010001,[.raw 2 0x357ddfd 28 0x4b3b7d3a32387d30082b03265a1d0a1c1e183c0e02ac15013d020104]⟩,⟨2,0x30317bf179be64763f00e8,0x111021010011,[.raw 2 0x357ddf5 31 0x1963819357d327d304b2d062b4b2701263223321d32185a0d02de19013d02]⟩,⟨2,0x61febb705db64ba1034232,0x111011001012,[.raw 2 0x3575f77 11 0x13802192f012b012a1907]⟩,⟨2,0x65e2612300cf2d0e529752,0x1001012010011,[.raw 2 0x1f77df5 10 0x13902013a0132012c06]⟩,⟨2,0xa9d860a862589a1cb3910e,0x1010010101210,[.raw 2 0x1df7777 31 0x12d02143d143b3c36503505341930012b101d2018081202110a0e6e0b7d1b]⟩,⟨2,0x7aace9fbd847575156cafe,0x1101210001,[.raw 2 0x3f5ddfd 13 0x1933012b012a1907012d020b04]⟩,⟨2,0x37ae21f2e24cf773fc2882,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x3045d04fe66e37a4903280,0x101101010201,[.raw 2 0x375ddfd 31 0x143d143b3c36503505341930012b101d2018081202110a0e6e0b7d1b012d02]⟩,⟨2,0xa0c8e3111026ce29eefe58,0x1001010110012,[.raw 2 0x1f775f7 12 0x139022204013b013a013506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2343.length) := [(0x361a93dc0eedd270b1efae,1,38),(0xad3e2c6cb3a2f953c4b788,13,13),(0x14c706404801091f2b76d04,13,14),(0x12384caee4b7f0da3f5eba,13,43),(0x139c900137c04d510b7674a,13,56),(0xe809aebfde4a3d02e27124,14,14),(0x251761c6dae654df911a30,14,43),(0x5a8f78a665edf88b1d51aec,14,45),(0x10909891aed1730be2b2a00,16,16),(0x3f1b26cc0bcfccd8bf61f2,16,43),(0x2e55ca6062d361b54824bf0,17,47),(0x75c07d394ba863ebcffabe,17,53),(0xe44277bba4cfd2495c8c4,18,43),(0x2bc39d8a958691ef4643742,18,53),(0x14916f0f95f79fc25eed68,19,24),(0x2dbf214bd2e1f6a50ed5ecc,20,39),(0x2c828ab786a8394637bfb4,20,43),(0x1fac4e0dfa2452800b6bac,22,25),(0x18784644cf6f7dc86c933ac,22,56),(0x1325b52922d0ba336e29b6,23,43),(0x64b3caaaf78c4bb229d4c4,23,51),(0xa37f85f6ab724473f0f010c,24,35),(0x6d215851632854004b056,24,43),(0x927544210b505d0877f14,24,51),(0xf414abfbb8576bfb764f26,24,58),(0x56464265cddf4eeaa45a62,25,46),(0x3cda1e93201f6fd84cae32,26,45),(0x623b372099b4345e004fbc,26,53),(0xa6af252c8f32b71cef5b22,27,51),(0x896db10a880a2e46036baa,27,54),(0x2a8f5438c725ef626bd412a,28,51),(0x97e5a490b25fd70d049ecc,28,56),(0x13c6aa6fe4656458341a4d0,29,30),(0x110270f7b707e95ea175ee4,29,32),(0x1c7a97d9507f4a2ac58888,29,43),(0xd6670e23a323fadda07fa8,29,48),(0x217f39de190e318ba109fe,29,51),(0x17255203b260063dccc9720,29,54),(0x93fc19dd85ffaecc810d3e,30,52),(0x3596563609721417565d2d2,30,58),(0xe7deef7ff4c9bc46826d0,31,43),(0x12996bb9c9be8b882649b54,32,44),(0x22366b1f4160c4421c1ae4e,32,52),(0x148f844a17c2ecfcda760e,33,43),(0x3fece3339d0913ef572a1e,33,53),(0x16a9174ba14507192625270,33,56),(0x1f2dac683442a3daf4b2d4,34,42),(0xde36c8d3a7cb8279c6983e,35,40),(0xaa64971eb6a305f0b28b8e,35,41),(0x19a3debadc585f82842160,38,44),(0x417631892afbd5937e65fb,38,53),(0x5b0ad5819ee2c8345d54d6,38,56),(0x4313e31e2e27674cff29b1,38,58),(0x6ef38973377647368da731,38,61),(0x1890902bd05d2f592c04b95,39,60),(0x5695e6b47a00d2518c253,40,43),(0xa7a8f762c08007a0757f4,40,48),(0x3148da72fa6476beb4676a,40,56),(0x19a54f38f92ef1207c79fc,40,61),(0x37f593aee79956401ebe46,41,51),(0x21f97a576c2c1df8ca72db,41,53),(0x37d5ee4f2f774578ec6d,41,56),(0x1bd9c12982d4ad9bf59265,41,61),(0x15895bf26cf04dc2169ea,42,48),(0x9412286065e62bfc83025e,42,53),(0x2f2e63229e8a47e299ddfc,42,61),(0x3aafaea2587afd8973608,43,43),(0x2d3199f9e2c10d121fd7a3,43,58),(0x18651d6dfeb1908781c4fe3,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2343 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2343

namespace W113Vega13.C08.N2344
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2344.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x214c2c84dd9977f3bdaf9484,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12f02053c0a38053605350a32052d0a22021d021b0418020e1417]⟩,⟨2,0x26516b6b0b36394fd9586244,0x1001102111000,[.raw 2 0x1f5f57f 29 0xf3c053b05390a3828332d2f232e041d02180412041106104119013202]⟩,⟨2,0x3243e9cd95b30d5e53f50584,0x1000100121100,[.raw 2 0x1fdf75f 32 0x12f024b3c01963819357d323230062b01962701263223321d32185a0d02de19]⟩,⟨2,0x1b63d7928f9737b5164465ac,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f02013c0134012e06]⟩,⟨2,0x2240b103d5acb8afa614703c,0x2111011000011,[.raw 2 0x3575ff5 10 0x13c0134012e06012f02]⟩,⟨2,0x282629da9fdaac92786c666c,0x1001001210001,[.raw 2 0x1f7ddfd 16 0x13c01370136020108013c0134012706]⟩,⟨2,0xed770f10cfbb48803f1db38,0x1101001210001,[.raw 2 0x177ddfd 23 0x2ac3c4b32092b042a0a1e281650120a0e039011012702]⟩,⟨2,0xde1f59a3abd97d579394208,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x130012f012e0601380132012f06]⟩,⟨2,0x6e4ebb145f2ae4a31db059d0,0x121101010001,[.raw 2 0x375ddfd 28 0x7d3c4b3b7d3a3238082b03265a1d0a1c321b1e180a0e02ac17012d02]⟩,⟨2,0x987e8577cf574de2306d600,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012f020904]⟩,⟨2,0x1abe1866244cfca452a9c688,0x1110012000111,[.raw 2 0x15f7fd5 27 0x323c0f3919360a2f192d022b181f04191410180e040d5517013302]⟩,⟨2,0x20dac1fbe14393c4f38fd750,0x10110201110,[.raw 2 0x3dd7f57 23 0x1270202ac3c4b32092b042a0a1e281650120a0e039011]⟩,⟨2,0x15696754f1dba15e669e0d4,0x121011001011,[.raw 2 0x3775f75 29 0x1380201963c019636192f01af2d062b012a461d3c1832100a0f01af15]⟩,⟨2,0x99e7bd735b1532d4f4b6b88,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013002]⟩,⟨2,0x1618e7720c072d1b547539a0,0x1110010200111,[.raw 2 0x15f7fd5 22 0x643c4b32092b042a0a1e281650100a0e01c811013302]⟩,⟨2,0x6628916ce7258973c28c7b8,0x1001012010011,[.raw 2 0x1f77df5 10 0x13902013a0132012c06]⟩,⟨2,0xf9ce1ffda039dcae853bc9c,0x2001011010011,[.raw 2 0x3f75df5 10 0x13902013c013a013406]⟩,⟨2,0x1ead411036859c1e80772018,0x110012001111,[.raw 2 0x35f7f55 14 0x1380132012f060130012f012e06]⟩,⟨2,0xf34778f1131284a641986c,0x110210001111,[.raw 2 0x35f7f55 10 0x134020130012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2344.length) := [(0x19a836f550ba93313cc6be8,1,38),(0x31e37abbf90b5a0bcaa0de0,13,29),(0x6af2ec71af58d94c0924458,13,43),(0x3619cd7f718e667e93638e8,13,57),(0x2938a8182510ef2cb215973c,14,14),(0x89916f6b3a090b25ffb66fc,14,43),(0x53c436ab0e487011c7c3ba24,14,53),(0x992c2100afc33e9b84e2a384,14,56),(0x84e842a92bdab78ba805cb5c,16,16),(0x12ffb9ab1658eebe06c99c0,16,31),(0x138eff458126d459a89c07c4,16,43),(0x2c42328c54278f8c8a4269c8,16,45),(0x92922203041bcee4087ac414,17,47),(0x1028866041af5a4cf44eedcc,18,43),(0xb34d264e91e204c87c3efa84,18,45),(0x50460193e2c0585094430074,18,53),(0x4fbff997f61f5694baaf36cc,18,56),(0x16acaed7ae36e7125f13a3940,18,60),(0x3b81754e4c9362dc18f7c80,19,24),(0x346c78fe0e84bb77ab118f8,19,43),(0x28dcf2ab2c0ad54c7924534,19,45),(0x13fc47a96769387d3e8d6ad8,19,50),(0x1a59797164fcf3b09e8448a8,19,60),(0xd155497dba41b318d531c,20,43),(0x79d0b5548f1049589e14a8,20,60),(0x1d1c3352ef7ea57e970357f8,21,56),(0x1272bdc6cc6ee3fb68cff58,22,24),(0x54852ca247ba023e3acfcd88,22,46),(0x42ab26f6fdf4482f0bb17e4,22,55),(0x345f34cd5418df7e37e10e78,22,57),(0x8873e354c1d77f2d7c8628,22,59),(0xe935430fbbd300b712dc6ac,23,56),(0xa11bef4e3b3066482d51fa8,24,25),(0x3cae3690bc4dea22802ab18,24,26),(0x21c9541d3253819d1d6147c0,24,34),(0x8cfd5e2f7d6b8127813bf1c,24,43),(0x10791b151b528ff4e1228e94,24,48),(0x9d8199c1a6b58fbcf9fa9cb4,24,51),(0x303f3e9b307b9b31b4d8830,25,34),(0x1f3c67cab7d97b768565c610,25,46),(0x1398682bec9c78c0f44fef60,29,29),(0x58ab784592942ed4d07fa320,29,30),(0x28b9d25e5f6585699d31bfc8,29,32),(0x888b75b28917ab024a27d88,29,43),(0xc260078b819971bb238297c4,29,48),(0x16c006d7aa3a6e9d421061c4,29,51),(0x80cf7fd5ce9ea0aee3739088,29,57),(0x15e80101a159b5a17a0d8960,29,60),(0x6eff734410d581a58008fbc,30,46),(0x984bdb380e29787ec15a2ef8,32,52),(0x7d03cfce2a71e371b890448,32,59),(0x429563e6971859f9d3745b64,33,56),(0x1fac38ecea55d8709be303a8,33,59),(0x94319979046097f0f31d74,38,52),(0x459e61cbc3e58482a75a384,39,41),(0xcb825023c1005e614683a0,40,43),(0xb7338710298d077959fc374,40,51),(0x12f6af7c96e96dbc0f8d093e,40,56),(0x53b9e60a8519407254f20,40,58),(0x203068209fa5d598ff90d8a,41,46),(0x28e8da7f81411aa2d7502ea,41,57),(0x11a7d0cc5c03512f988c98c0,42,45),(0xc94520af0965d6e2f9848ae,42,60),(0xc5f317ab2c6623f7e5eed1,43,43),(0xab7b39df5853feab13750e0,43,46),(0x5c7b796d9ce21e34f648224,43,52),(0x3da431ce7dd089fd948b6cca,45,55),(0x9f936277c414258699c17d0e,45,59),(0x6119fbe51fc9a11ba1a18fb2,48,51),(0xd4927ccddf02610470f0fd02,48,54),(0x443fae048bc74db393994a49,51,51),(0x3dce7377da97e6dc1090901a,54,55),(0x2a18cbbe7c205e5ba15612b4,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2344 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2344

namespace W113Vega13.C08.N2346
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2346
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2346.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x14b3725f8bc860baffa3c60,0x1101001010021,[.raw 2 0x177ddfd 6 0x13c02012702]⟩,⟨2,0xbe10ead9cfdd43ad57aa80,0x1101001020011,[.raw 2 0x177dff5 11 0x13c02012b192701261907]⟩,⟨2,0xcdd2f0586b2043de9c120,0x2101001010011,[.raw 2 0x377ddf5 6 0x13c02013102]⟩,⟨2,0x5a2b8b4937f85890009600,0x1101002010011,[.raw 2 0x177fdf5 10 0x13c0201330132013106]⟩,⟨2,0x372dbe6a6d25cb11d56680,0x111211000011,[.raw 2 0x3575ff5 10 0x1340130012e06012f02]⟩,⟨2,0x4cafbea4590832c23debee0,0x1101001010012,[.raw 2 0x177ddf7 32 0x13c027d3802933703a9360196347d31062b012804a622781e3c180a1604bf17]⟩,⟨2,0x3b206e3766924b0af01a460,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0xce1f7c51fb67891e5b04c0,0x1000200111100,[.raw 2 0x1fff55f 10 0x12f0201340130012e06]⟩,⟨2,0x4cd6922cbc62b8aeb5d64c0,0x1000100121100,[.raw 2 0x1fdf75f 30 0x12f02193b41381e322830032b28270126041e061d041b0618240d018219]⟩,⟨2,0x8ec921d7e1c72bb6af94c0,0x1000100111200,[.raw 2 0x1fdf57f 32 0x12f02373b6e381e36193555320530012b022628233c22261b0c18160e01eb1b]⟩,⟨2,0x95237ccc29fb69a3f07c40,0x1100100111200,[.raw 2 0x17df57f 42 0x12f020b040eec3b13c4380eba364b330eec3204a63009e22e1b2b04f1270226281b05e418141519991b]⟩,⟨2,0x8145dc05e270f4c9e83b80,0x2100100111100,[.raw 2 0x37df55f 8 0x12f020b04012e02]⟩,⟨2,0x553bc01cc6ae3c3778c5c0,0x100102111100,[.raw 2 0x37df55f 10 0x132012f012c06012e02]⟩,⟨2,0x53719db036a0a248a24e9e0,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x13c013701360130012f012e0223020f0127020b04]⟩,⟨2,0x25c10beeeb5b6d455b05380,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩,⟨2,0x6e9b99d0957c65657c6e00,0x1001010111002,[.raw 2 0x1f7757f 21 0x137020a3c0f3605350a22021f021e021d04101411]⟩,⟨2,0x33e3a12373b96edb163a5c0,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0xac27ecef188122335a0100,0x1000102110100,[.raw 2 0x1fdf5df 21 0x13c0239023602320330052f022d01250411013802]⟩,⟨2,0x5799395987cf4b4ec1d5080,0x121101010001,[.raw 2 0x375ddfd 27 0x193a193819361930022b012801261e1d0a180a0e320b6417012d02]⟩,⟨2,0xe1160f47e0dbea42821440,0x110011000211,[.raw 2 0x35f5ff5 21 0x13202143c283a1435142c012b10180a1402114111]⟩,⟨2,0x17e47ef91e94f2bc026bc00,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12e02012f020b04]⟩,⟨2,0x1e0c5dcec8654075e862ca0,0x1001010211001,[.raw 2 0x1f77d7d 21 0x13702053c053b0a3605300a23041e021d04100f11]⟩,⟨2,0x16eee73796d8b3720aa4560,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020133020c04]⟩,⟨2,0x70e50e1661c3d19d5d2a0,0x1010012001111,[.raw 2 0x1df7f55 12 0x1380132022f012e08013002]⟩,⟨2,0xeb232ce873eb66de0e4160,0x110101200110,[.raw 2 0x35ddfd7 21 0x53c053b0a3605300a23041e021d04100f11013702]⟩,⟨2,0x2493dea771c41a578c8aa80,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013002]⟩,⟨2,0x9b3ba7418bda5b6272d60,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea117013302]⟩,⟨2,0x4df64c1d55e6ed865220c0,0x110111001021,[.raw 2 0x35d5f7d 8 0x138022404013b02]⟩,⟨2,0x4d2592d2657b618a1dfa20,0x110110001112,[.raw 2 0x35d7f57 19 0x13402013c013701360130012f012e0223020f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2346.length) := [(0x2b6156a79ad637a1e26880,13,14),(0x99855796821fbeac7ebbf2,13,43),(0x785c577416db96cae273f60,13,46),(0x3a0cbb850cff5d7a3a201c0,14,14),(0x1097a9047e9245416814190,14,43),(0x1175d1c0741a72ccdb47e60,14,45),(0x856ccc684677235720ec20,14,46),(0x7fb61d3b512c78163349c0,15,16),(0xdd470925c4f1559bf02c380,16,16),(0x23491ab155affb650193488,16,43),(0x61fe9473ad49d5209c05f40,18,35),(0xf3611d30b33e7384ff1852,18,43),(0x30030e109370ccd57b1900,18,45),(0xa8012abf5d0db38b6f63f40,18,59),(0x128a1f76bf1dcf89fc6cd80,20,20),(0x8adefefe746552aa679d80,20,24),(0x476a1aa2aa4af37d8fc268,20,43),(0x9318c04d0dd0eb8fa707c0,21,56),(0x513d646bac0608edcd34c40,22,45),(0xde2e4562e1feac3acfdbaa0,22,46),(0x618a59dbfd59681b797f060,22,57),(0x6f682e517803095ec028a0,23,51),(0x1e4f181f6434c56f6f24040,24,24),(0xe3bbe88a2a46292f228cc0,24,25),(0x67ea5ab228058cb2db78a0,24,41),(0x5e3c84cd487735e004f3a0,24,42),(0x9062f30ab5df1a184c6c18,24,43),(0x2f09951eb2aaf4b694a24c0,25,29),(0x3e5bce6a3a79f975a53d0e0,26,58),(0x329e2c0ce650f811401ac40,27,54),(0xc12d949cfb44b6f0d5bd8c0,28,51),(0x1b824a6ce8a3fe128013980,29,29),(0x4f1ae5d61ce6caa69a2b400,29,30),(0x1d525f6ae90f38dfb7227c0,29,32),(0x60b7ab0e74b4fec9264a80,29,43),(0xbf82c694e51501d83ad960,30,52),(0x625364d9c0ae9e3d5d94d80,30,56),(0x1f745f03c3ad8be4980b840,32,44),(0x3b78c6de29308e68e98fc80,32,52),(0x40e9cddb056cb74a20ca640,33,56),(0x19b29be9e32b52bc59da430,38,48),(0x1a5227803c3434dff1572d0,38,52),(0x18f5b3f02d3257fbfd39cc0,38,58),(0x272eb7a79eff55bc497283,40,43),(0x170e9cd8cf77d1fea530a90,40,45),(0x1b2481f4c745dd64c91cb0,40,48),(0x75be4af2ea35f6b6f6d940,40,50),(0xf464ace7f320c4a0597650,40,51),(0x16234d848bfa827acbd66a0,40,56),(0xb9e134357c282f9e157d50,40,57),(0x12ab7e50117eb8c209e880,40,59),(0x19680a1c98b3da6570e52f0,41,48),(0x1121628c3c8a02602d7e690,41,54),(0x1b2f19f282543e279a8a4d0,41,56),(0x7fd1c3e631a0a19d8d9660,41,60),(0x4ff03a7c2d8e8d1d63960,42,43),(0x1fbd246e723e8c5b5dd4200,42,45),(0xa2712adc9e4e364454a1a0,42,50),(0x6a733c01962038cf9352e0,42,59),(0x1d2cd2dd229ec4bbdcc320,43,43),(0xaeb9e87293e0ba8e77af84,43,46),(0x6f3b24663e7ddf46723f3c,43,58),(0x66e46ddaaa7ad1ae9d9a57,43,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2346 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2346

namespace W113Vega13.C08.N2347
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2347
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2347.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3ead873,0x1100100111200,[.raw 2 0x17df57f 12 0x12f020b04013c0135012e06]⟩,⟨2,0x97f1a6d,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12f020f3c0a3b143805350a30012b061e021d021b0218100d2d17]⟩,⟨2,0x64257ca,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04013202]⟩,⟨2,0x47fded4,0x111011020011,[.raw 2 0x3575ff5 27 0xf3c0a3b143805350a30012b061e021d021b0218100d2d17012f02]⟩,⟨2,0x2144e31,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020b04012f02]⟩,⟨2,0x2f693f3,0x1001010111002,[.raw 2 0x1f7757f 10 0x137020136020b020106]⟩,⟨2,0x15fac8c,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x130012f012e0601380132012f06]⟩,⟨2,0x46d27be,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0x357327c,0x1101021010011,[.raw 2 0x177ddf5 8 0x139020b04013c02]⟩,⟨2,0x519d32e,0x1010210001111,[.raw 2 0x1df7f55 10 0x134012f012e06013002]⟩,⟨2,0x89b9470,0x121101010001,[.raw 2 0x375ddfd 27 0x193a193819361930022b012801261e1d0a180a0e320b6417012d02]⟩,⟨2,0x41a5d58,0x110210001111,[.raw 2 0x35f7f55 10 0x134020130012f012e06]⟩,⟨2,0x36ff2a2,0x10120101100,[.raw 2 0x3ddf75f 8 0x13c020139020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2347.length) := [(0x5f0b9,0,0),(0xbd718,0,1),(0xbd681,0,2),(0xbd442,0,3),(0xbdcea,0,4),(0xbd4be,0,5),(0xbd877,0,6),(0xbdc21,0,7),(0xbd81f,0,8),(0xbd589,0,9),(0xbd825,0,10),(0xbd7dc,0,11),(0xbda5c,0,12),(0x5eebd,1,1),(0xbde91,1,2),(0xbdaa8,1,3),(0xbd7d0,1,4),(0xbd5d3,1,5),(0xbdb11,1,6),(0xbd8e7,1,7),(0xbdaf0,1,8),(0xbd893,1,9),(0xbd79d,1,10),(0x43a1e7ba,1,11),(0xbd9ba,1,12),(0x40e0024,1,13),(0x1674f528,1,16),(0x5ef77,2,2),(0xbd923,2,3),(0xbd7af,2,4),(0xbd554,2,5),(0xbdb4c,2,6),(0xbd81e,2,7),(0xbdd27,2,8),(0xbd782,2,9),(0xbd800,2,10),(0xbdb47,2,11),(0xbd7c9,2,12),(0x5ed73,3,3),(0xbd7d8,3,4),(0xbdb61,3,5),(0xbd92f,3,6),(0xbd60d,3,7),(0xbdbd8,3,8),(0xbda5d,3,9),(0xbdb59,3,10),(0xbda2a,3,11),(0xbd5a0,3,12),(0x92a4951d,3,48),(0x5ed95,4,4),(0xbd706,4,5),(0xbd885,4,6),(0xbda03,4,7),(0xbd848,4,8),(0xbd7f8,4,9),(0xbd935,4,10),(0xbd70c,4,11),(0xbd97e,4,12),(0x5f04f,5,5),(0xbd73b,5,6),(0xbd7ea,5,7),(0xbd71f,5,8),(0xbdd6f,5,9),(0xbdba0,5,10),(0xbd86b,5,11),(0xbd7bd,5,12),(0x5ecc8,6,6),(0xbd902,6,7),(0xbda64,6,8),(0xbd8b6,6,9),(0xbd970,6,10),(0xbd81f,6,11),(0xbd89f,6,12),(0x5ed9c,7,7),(0xbd8fc,7,8),(0xbd74b,7,9),(0xbd830,7,10),(0xbd9f3,7,11),(0xbda6d,7,12),(0x5ec78,8,8),(0xbd97d,8,9),(0xbd75f,8,10),(0xbd824,8,11),(0xbda69,8,12),(0x5ed7e,9,9),(0xbda46,9,10),(0xbdb03,9,11),(0xbd784,9,12),(0x5ec41,10,10),(0xbdb0d,10,11),(0xbda75,10,12),(0x5e9e7,11,11),(0xbd8b6,11,12),(0x8c82d5c,11,43),(0x1614cfb6,11,51),(0x6fa2237,11,57),(0xcb64086e,11,59),(0x5ec9d,12,12),(0x1328fe1,12,43),(0x23cce871,12,56),(0x1120fb35,12,59),(0x355ef4f7,13,36),(0xf0d8903,13,56),(0xccb842c,14,57),(0x4390661,16,35),(0x3d233f7c,16,36),(0x21febc6,16,43),(0x3fab028,16,45),(0xb4db9c5,16,50),(0xdc94a1c,16,54),(0x63bdafd,16,56),(0x1cf1061,18,43),(0x2eddf9c0,18,45),(0x1066d05f,18,48),(0x2819dd2,18,51),(0x24bfc0a5,24,36),(0xed7384,24,43),(0x2e317a3,24,56),(0x2158a23,29,43),(0x2a0fe840,29,48),(0x2a9c1efd,29,50),(0x1dcd0260,29,51),(0xb88c946,29,56),(0x34199f2b,34,45),(0x10a73643,34,57),(0x1bf3d785,35,47),(0x31d7dfe1,35,57),(0x86f558e,36,50),(0x8204bbcb,36,56),(0x24f181c5,37,56),(0xad757f,38,59),(0x2c2f21c,40,56),(0xa1bae9,40,59),(0x2c43993,43,46),(0x115a2fe,43,52),(0x23ef96c,43,57),(0x2c7ce70,44,47),(0x47bdc26d,45,46),(0x7854629a,45,52),(0x1d0ddf6e,45,55),(0x10ef0edd,45,59),(0xa17912d,46,57),(0x35c9a167,46,59),(0x20abbb90,47,47),(0xf1b3644,47,48),(0x26a093b6,47,51),(0x1f2e7b8,47,55),(0x1402008a,48,51),(0x1bcfb71e,48,58),(0x2524f2b1,51,55),(0x1190a673,51,58),(0x2c9d8aa0,52,56),(0x1829ac64,54,57),(0x23bb5b44,55,57),(0xc4b685b,55,59),(0x16357b2a,56,56),(0x575da20b,56,57),(0x2502c365,57,58),(0x3c37b643,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x72e6e,![6,-40,-40,-2,2,40,-15,3,-28,17,8,3,7]),(0x3d903,![40,-5,-8,-27,13,-25,-2,26,-11,-18,-8,-12,23]),(0x151305,![4,8,2,-28,-19,12,-16,27,14,3,4,-34,-40]),(0xe6b218,![0,4,0,-3,1,-3,1,-1,4,-3,1,3,-1]),(0x99494,![40,-2,-21,2,15,-20,4,9,-15,-1,2,2,-14]),(0x6abf8,![5,-14,-3,24,12,10,13,-10,-22,1,-27,40,34]),(0x6792f,![10,10,40,-17,-12,-27,7,10,4,-9,-16,14,4]),(0x67350,![10,-12,13,14,-7,-7,-5,16,-28,14,-4,-40,21]),(0x24da35,![40,-19,-13,-6,26,-19,-5,-3,0,-17,-3,-4,-11])]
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
theorem conclusion : AffineWireTree.Solves t2347 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2347

namespace W113Vega13.C08.N2349
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2349
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2349.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x199b0ee31cdea195dc8420,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12f020539053805350a32052e0a23021d021b0418020e1415]⟩,⟨2,0x2d6391c1935a6c5d645000,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12f0201963819357d327d304b2d062b4b2701263223321d32185a0d02de19]⟩,⟨2,0x1c81f88f73c1de2e064e20,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x1b8b18df3052e0fcc70c00,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩,⟨2,0xcca9d8ac784befd9b0f20,0x1001100111200,[.raw 2 0x1f5f57f 36 0x2de3a0293393236193501e13301fa2f0c2b022601821814161e1101c80e05a319013202]⟩,⟨2,0x16c9165c91bdb99340b520,0x1001100111002,[.raw 2 0x1f5f57f 12 0x13a01370136020b08013202]⟩,⟨2,0xe9632789194d322211680,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x130012f012e0601380132012f06]⟩,⟨2,0x4d9127b95eca10530ea00,0x100102111100,[.raw 2 0x37df55f 10 0x132012f012c06012e02]⟩,⟨2,0x7b998a77c2476b99cc6c0,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020b04012f02]⟩,⟨2,0x1efe691aec8f53443c71c0,0x1021011010011,[.raw 2 0x1f75df5 23 0x322e192d012b01260a210a1d0a190a180a0d4b13013902]⟩,⟨2,0x64bc6158e5cce72178820,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12e02012f020b04]⟩,⟨2,0x1331e4a82e9e9f84df18e0,0x110100201100,[.raw 2 0x35dff5f 23 0x1390201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x1c635a4889cf545a7c70c0,0x120100111100,[.raw 2 0x37df55f 31 0x193a0187393235322d192c042b192702260e20181d041a220f01dc19012e02]⟩,⟨2,0x11d981a3dce5e24c6ddc40,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0x10995593d95936fc5bea20,0x1001011210001,[.raw 2 0x1f75dfd 16 0x13701320130012f012e0a0139020104]⟩,⟨2,0xcf6b1a5bd7e85a5d0e00,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x101a746ce4d6ef6bae7910,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013002]⟩,⟨2,0x4e67353cbdd8d07ccc370,0x1010210001111,[.raw 2 0x1df7f55 10 0x134012f012e06013002]⟩,⟨2,0x65f485fde44aa69740ec0,0x1001011010211,[.raw 2 0x1f75df5 21 0xa3505320a2f0a2e021f02190418020d0f11013902]⟩,⟨2,0x585743e67a055f0079dc0,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117013302]⟩,⟨2,0x56d73f29d29407959dcc0,0x110100101200,[.raw 2 0x35df77f 21 0x139020a3505320a2f0a2e021f02190418020d0f11]⟩,⟨2,0x2e5289f4d3b26fbf853720,0x110101000112,[.raw 2 0x35ddfd7 10 0x136020b020106013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2349.length) := [(0x576944c09cabe8961b0980,3,13),(0xf98ff46c6fb2379aa0da0,11,38),(0x6faec1a33dce784f655340,12,13),(0x952c4f792e9c979a66800,13,13),(0x69fa97097a119b7a308080,13,56),(0x2c426f157f77098fae81c0,14,14),(0x49260148ae530ca6944400,14,45),(0xa12d2b066c9552afea0c0,16,16),(0x184ee4671eda89688d7dc0,16,24),(0x150b784bbeccdccc912440,16,26),(0xea268da745585a3eb3192,16,43),(0x734d8170162b34a105fae0,16,52),(0x35203c90a00160f243cc60,17,47),(0x29967f14c07ed5a10e268,18,43),(0x366e57908c2d7b49ac76e0,18,45),(0x1eca15205113735f9194c0,18,53),(0x32252bf619115b10e85760,19,53),(0xbc8cfd540776db3a7a100,21,58),(0x1775ee26528df8977799a0,22,45),(0xc42b4f19e9029ac1df02,23,43),(0x232c8a70733fcc9fa2f800,24,25),(0x1bee692be5ae9b893fa40,24,42),(0x557bd61fa655c0395369e0,24,57),(0x4178d0cf8723438ab43020,25,46),(0x4ab14199d93e626b3dfb00,25,55),(0x48515d76a20bfbb8c5e980,25,58),(0x9e3018a8326e1b4abbcca0,26,58),(0x2d58af890e7b56da9c4a40,27,36),(0x924df63c0d59092149540,27,39),(0x4fbe2c161ea552a0707f40,27,54),(0x2cc277f08c4ac0949efd8,29,43),(0xb22cca693afdcd0371f40,30,31),(0x84b21854ff4fdd2df5e440,30,36),(0x109a9edabadb8bb755e26,30,43),(0x2cf051b528b0d8c4ce28a0,30,48),(0xaa046af2bf87ef83959680,30,54),(0x6421906650b33bc8fd92e0,30,56),(0xcd52f5d3844b446bc0c920,30,57),(0x96d5b248b490a033137100,30,58),(0x4e284fcb117f0bbeb57c0,31,31),(0x2c73fe811b943d36cb0,31,43),(0x2076b97a131d8070968f20,31,48),(0x44962d8accbe16072072,32,43),(0xdc7556964afd336e5f0720,32,58),(0x27b032b26701f4acdf360,33,43),(0x122f70fe4e7ce885823a40,33,58),(0x141924252764ecdaddc60,34,42),(0x10b37aa28d8b90db994f60,36,38),(0xc8ba7d79f9154f22fbd60,38,57),(0xa9f52dc3df2b3cc954f0,38,58),(0x3549c779b573a9bd1fe8c0,39,39),(0x30300d1ddf209b53c3f90,39,42),(0x16c34e73228524a92942f,40,43),(0xf09ece438fe7c442cbf0,40,44),(0xa7b1d813e1df05faed6f0,40,45),(0x5ec99544a4624c563b3e8,40,48),(0xb0f0bcfe01a1ec96a94b0,40,51),(0xde33b16328e37444922c0,40,56),(0x80d5f7cd57d8e4e30acc0,40,58),(0x381ea48612a9685e64470,41,58),(0x3f66130a4dfb70d16cc98,42,48),(0x2b6d65a027270e8a05980,42,57),(0x5694c6a99daedb216ef0,43,43),(0x2df813968b459ad3cf053,43,47),(0x96dee7770ec09ef8167fc,43,51),(0xecf798a5df5736bf82fdc,43,54),(0x7633656bd818b65b5fdd18,48,48),(0x9fe54748b522118608df20,51,51),(0x647b1ebeac7ffb6762d30,53,54),(0x2f13bc45f72a759a5fbe20,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2349 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2349

namespace W113Vega13.C08.N2351
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2351
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2351.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0xc49eef390ec52f41dff15b7a,0x1101001020011,[.raw 2 0x177dff5 11 0x13b02012b192701261907]⟩,⟨2,0x5fedb640780eef6177eb22e32,0x1101001010012,[.raw 2 0x177ddf7 30 0x13b02193a4b394b373236032b022a01286427141f0a180a170a1601af19]⟩,⟨2,0x225a3aaf1d7bca476af91ec6,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13b020139020704]⟩,⟨2,0x8901c94861540482a00afdba,0x1121001010001,[.raw 2 0x177ddfd 15 0x193b1939192e012b0126190b012702]⟩,⟨2,0x11fd8db34d5d0c04bb5eb7bcc,0x111211000011,[.raw 2 0x3575ff5 10 0x1340130012e06012f02]⟩,⟨2,0x3459fc02826f4d8a0513bd286,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12f020a3a05380a3505300527021b02160214020e020d1915]⟩,⟨2,0xd1abc3cf46a20ff4c2f33750,0x1000100121100,[.raw 2 0x1fdf75f 35 0x12f027d3a02ac3801af3501fa30192d0c2b03902702266423321d321802980d06b919]⟩,⟨2,0x3db4f4439556130fb6e37850a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x739e462c8afc032e484bb34e,0x1000100211100,[.raw 2 0x1fdfd5f 36 0x12f024b3a02f738323201af30022b0a2a07297d2703f4230196221e1d1e19141604f11b]⟩,⟨2,0x1e57164787f36a75430c995b6,0x101100111200,[.raw 2 0x375f57f 33 0x193b50391938233514300a2c012b0a22021d2218021028015a190132012f012e06]⟩,⟨2,0x5a94d46bc297739cc975d10a,0x120100111100,[.raw 2 0x37df55f 26 0x55391935322d192c022b0e20181d041a0a18180f019115012e02]⟩,⟨2,0x1e6e441960e63a59e867819f6,0x1001010111002,[.raw 2 0x1f7757f 25 0x13702053b05390f3605350532021f021d021304100a011915]⟩,⟨2,0x39d7b1e117e97c49edfb3b498,0x1001001210001,[.raw 2 0x1f7ddfd 49 0x13b013701360130012f012e0223020f233a32390196386435018730062b01eb271e220c1e061b1418019a10060f03d11b]⟩,⟨2,0x1ff3a0fa19829e0e6b10ea4da,0x121101010001,[.raw 2 0x375ddfd 34 0x323b01fa397d3801fa367d30122b12280a2602e81d64181e1101820e08fe19012d02]⟩,⟨2,0x24741f57cb72dc980ff203a6a,0x110100201100,[.raw 2 0x35dff5f 23 0x1390201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x9a1ef477bf6b51886ca09efc,0x1001010211001,[.raw 2 0x1f77d7d 25 0x13702053b05390a3605350a300a2d021e021d021904100f15]⟩,⟨2,0x177fc48732cb1cb604f5156a,0x110011000211,[.raw 2 0x35f5ff5 32 0x1320201c83b7d39323619354b3301be2f0226241d6a18381614140611039519]⟩,⟨2,0x2c5f1cfbca74f891984355ac,0x1000102110100,[.raw 2 0x1fdf5df 31 0x503b0a3a4b3605331e325030462f552d012650240c191218020d6e1b013802]⟩,⟨2,0x15506d7d9dcba800a36dcae86,0x110101000201,[.raw 2 0x35ddffd 46 0xf3b0f3a0f3914360a24021d021b0218021202102315193b19381e351930552d052c012b021a2218020d3c015a17]⟩,⟨2,0x174fd14b9bf66b5e866b4bad8,0x110012000111,[.raw 2 0x35f7fd5 25 0x13202233b053a05395533372f372e0128021808110c106915]⟩,⟨2,0x6a48cc1b3341b918313e5410,0x112111100,[.raw 2 0x3fd755f 35 0x143b193a323319320a2f142d012b2824021f0c1e02191418020d371b013b0139012e06]⟩,⟨2,0x97e3ffc1a598fd2123d5c18c,0x1101000211001,[.raw 2 0x177fd7d 33 0x13b01390137060a360a320f30052e0f2d05270a24021e021d021904180a011419]⟩,⟨2,0x15493eb986a7ee753d99091ae,0x1110001000211,[.raw 2 0x15fdff5 52 0x3c23b643a643901e13601fa2d012b012a0a210a200a123210140e02f7190a3a053914380f3505331430012b1e271a1802143c15]⟩,⟨2,0x14ba19aafcf15bc8aacbae72e,0x1110012000111,[.raw 2 0x15f7fd5 32 0x1a03b01b93a5036692f502d01281421201f341954103e0e200d038b19013302]⟩,⟨2,0x1df09b90976dbe7e234fc4952,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x10f0baf9d82985d951d45036,0x1110010020111,[.raw 2 0x15f7fd5 27 0xa3b0f3a0535052f0f2d012b061d06180a10020e040d1917013302]⟩,⟨2,0x124171bd41428ae39b2ef9220,0x110110001112,[.raw 2 0x35d7f57 19 0x13402013b013701360130012f012e0223020f]⟩,⟨2,0x15602cf948ded3adfa185ef2c,0x1101121000,[.raw 2 0x3f5d77f 27 0x133020a3b0f3a0535052f0f2d012b061d06180a10020e040d1917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2351.length) := [(0x1b5f5a3c8be96a8c23e0047a0,13,46),(0x1c0c51dc9db047a8fa5bc20e8,14,22),(0x5a45eb2f489188fab7bf24ce,14,43),(0x8a467373a4494a97c4aa93516,14,46),(0xa25261a541253a95d34f0cddc,16,16),(0x13478ab9cfebe32abc668f9cc,16,43),(0x620684d3fcd85ba896fae5d4,18,43),(0x6956355e9900c1da33e4f40,18,45),(0x23523fe8e845b4a00db0c2f04,20,20),(0x3b850ce27533cf045ab95f420,20,24),(0x13d03245347c1f0f1b6e0af0,20,43),(0x1c7563ec7774124fd01fa22b4,22,26),(0x84c4e6c3bc82db0aa1e5b888,22,45),(0x59a3456af3f2a460ccd33fe6a,22,46),(0x76e5c54204be654de89ad0914,23,51),(0x14756df4e732ec72e28d476a0,24,32),(0x947e1500966386a310a7c6da,24,38),(0xa61e9d2fbaa4f4f095df537e,24,41),(0x8b41ae2d556a6d5ee3a1ed30,24,43),(0x531e3ff5722337caa37519da,25,42),(0x5c16356330dec40280b698f4,25,57),(0x1715e1e03fe6b6a70f25e7958,27,54),(0x416b4782e7690fe82c22f5dee,27,58),(0x420fa6086f5eb745d078f66d0,28,51),(0xe489e46eeb767887c94ccbcc,29,29),(0x3e4c35cdcd0d3deed13dc6a4,29,31),(0x26188ba3f83fb97573a5f1674,29,32),(0xa6a0cd96d594744bb54bb78,29,40),(0x3fa4f46d28208eb18a75baee,29,41),(0x22eb4974fe461d670c641116,29,54),(0x6ceeee39f7a9068d1f8efbc64,30,56),(0x1641f04996b2f98fc9059648c,30,57),(0x254f7dc1e31a53e489607550c,31,31),(0x181d2c0bd5df9dd2e520b5e8,31,43),(0x11d84c55eae970d1f0b36c376,31,56),(0xdee3f87d7dc2fca7a386388e,31,57),(0x15aad89793ce0411e7855bdfa,31,58),(0x45b5f62d59b30a59e05965058,32,52),(0x2e994c9b242d3f27c70f2d544,32,59),(0x3825e0443449f33f9e1aa3fc,33,43),(0x8b40b5575d01dfddf4310c330,33,57),(0x249d77d33ead83395f28abab2,36,38),(0x2ec2513054dfa3c6ca89e0e,38,43),(0xcda1329cb0b373d6a9e64948,38,51),(0x13bc97f9b1393336c0072daf0,38,56),(0x2d4956ee3bbcbf09bad24b401,38,57),(0x35f6b63de25df2589d9456c7,40,43),(0x2a2b077f9ea5e35f147543c96,40,45),(0x5da1c1de7c3bea9bec024d22,40,51),(0x50bc95322becb6183bffdf29,40,53),(0x8adafa21e4f49f32bb1b816b,40,56),(0x891bdfdfcad58e0a4c8692cf,40,58),(0x1333ffa811f5ca052cf91ab49,40,59),(0xfc498998db46f44e8a9e4d7,41,48),(0x15cea27c717fbebe6403b84d3,41,51),(0x81c9fc7ba9df87c7d6d3bac1,41,54),(0xfb443a9a782396246399567d,41,56),(0xa60b0bd7b6d3dceab68c7830,41,57),(0x34c527867fe3cecee3c1277b,42,45),(0x335cf4b8a1a066d0e5f9649b,42,53),(0x7adda15767cf33561cdab56e,42,58),(0x7cbbe1fc7093278c1734ba58,43,47),(0x149428bc698ef7686f911b855,43,59),(0x1c580eda77b31ebb3ff90dec1,48,48)]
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
theorem conclusion : AffineWireTree.Solves t2351 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2351

namespace W113Vega13.C08.N2353
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2353
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2353.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x9c0fcdc8cdd26a7a5320,0x1000100121100,[.raw 2 0x1fdf75f 34 0x12f0202ac3b02f73802de3502f730112b03902702260a1e0a1b0a1603b80d08e517]⟩,⟨2,0x6dc2e994846e9c0ad4b4,0x1000100111200,[.raw 2 0x1fdf57f 19 0x12f020a3b05380a350a23041b040e020d190f]⟩,⟨2,0x2373051a044ab364bf10,0x1100100111200,[.raw 2 0x17df57f 12 0x12f020b04013b0135012e06]⟩,⟨2,0x8bcbdd33f71ecbfc90ce,0x110101002110,[.raw 2 0x35ddfd7 6 0x13c02013702]⟩,⟨2,0x608fed82400be07441c4,0x110101001210,[.raw 2 0x35ddf77 21 0x13c020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x129b5c14f911a73cff2,0x110102001110,[.raw 2 0x35dff57 30 0x13c02323a643732361930192f012b012a022803265a190a110a0e029319]⟩,⟨2,0xaba9ed80e784ca41f2c0,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020b04012f02]⟩,⟨2,0x5fb4067edc96ee01fffc,0x110100201100,[.raw 2 0x35dff5f 26 0x13902012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x6a3f12f34283150f6882,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xe9c173e8e47e4ce15ef8,0x121101010001,[.raw 2 0x375ddfd 32 0x323c6439193832364b30322e082b06280226641d28180a11320e02de1b012d02]⟩,⟨2,0xb2ac0d10504c82fbfa3e,0x1010210001111,[.raw 2 0x1df7f55 10 0x134012f012e06013002]⟩,⟨2,0x8e388b352a164414540,0x1110012000111,[.raw 2 0x15f7fd5 27 0x193c193a0a2f052e012b0a1902120c100c0e020d140c3217013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2353.length) := [(0xcdb20d7eec2da4d83ac2,7,29),(0x2a852cb32dcaf1de7382c,11,18),(0xbc9d4df75103d9d3929e,11,43),(0x3e6f1f8f7d88c279eb20,13,16),(0x83ab9950920c7e98b3a0,13,18),(0x8b4964fff51065d9f092,13,29),(0x3e0b3309e72cffd81d278,13,36),(0xd0d2effae5592f62046,13,46),(0x126337e4e62b9a14a378,13,56),(0x17d847ca3768e5449308c,13,60),(0x15ec8b39810443d34aa3e,14,56),(0x8e0643efabe893402c7c,16,16),(0x451b999f140eaa6ae2a0,16,30),(0x344c38607116fd64cbc4,16,43),(0x850ee42fcfb017d1cb0,16,45),(0x2a044a99f6ba873c733c,16,48),(0xf8701bbca3a12d29fb4a,16,58),(0x4e19a7f7407b0ac9e038,17,60),(0x19428741de61a436aa74,18,43),(0x804b680668472a85d63a,18,47),(0x985c4b50c69877af23a2,18,48),(0x644c0825d5033fc24714,18,58),(0x2143c2dd58c0bb7984898,19,45),(0x3321d0086cf5211e325e,19,48),(0x12fdb8b292fa5478f60f6,19,53),(0xe77a4af29a16829874c0,19,58),(0x19d917e3758bfc49c0320,19,60),(0x805604bcf0110de21502,22,56),(0xdedf76ad21b38e17b334,24,24),(0x21e6021cde749dd40460,24,36),(0x2666cdd595b812e21a44,24,43),(0xc00e997552ddfddf0276,24,51),(0x458af89a290d814b0d64,24,54),(0x2158006e41800511cbba,24,60),(0x6a9c2046420b4da6de08,25,29),(0xd97023acc19984c98fc0,25,34),(0x2c9b5e13b357545b59e7c,25,46),(0xffbd1b6ffd77763d3bda,25,57),(0x1471d6ecf70ce24ed2a18,26,46),(0x1c63ccce4d1582579c84,27,60),(0x21ec1aac75bb6fd11a01,29,43),(0x9553959637ad84f53f65,29,45),(0x37253ea5222a8295f23d8,29,48),(0x15e2a509c29f1ac2e890a,29,51),(0x129dfd1a699e4b848e94b,29,56),(0x23dac7abca8c037c6babf,29,58),(0x17cf163d6bd72284cfc91,29,59),(0x28954e3b0fde9d3f61d57,29,60),(0x3c9d43bac0111d5c73f14,30,36),(0x73508a0f0e838f725f00,30,57),(0x10388291f18d3655c189c,31,60),(0x45ef58e5908144995096,36,38),(0x60a03587abd5ae0fd4,36,43),(0x381bb58a86c29e559015,38,56),(0xfd8ab47b9686a250b5b,38,57),(0x1289170cc1760dd1e1cd2,39,46),(0x39f4009d331b3fe9eb6e,40,56),(0x636b1c596efe1920e0,40,57),(0x43cf869e11509c57a54,43,43),(0x5d8e4fe059acb6afde52,43,46),(0x35d038fba502519724d9,43,48),(0x36d06c4a2a5008ea8757,43,52),(0x2ddc7ce0f5813cf6a91c,43,55),(0x6274d8cf54396496c77ab,45,52),(0x8bf964971ae24c0f522e,45,57),(0x18a17d7f816ab7d6ce3f2,46,50),(0x12ea8da7e49d432472206,46,56),(0xeddc8e687edce18fa314,47,48),(0x3f2f91fb42f3fac8a9b41,48,51),(0xa1411671ca4bd2f1eb3d,51,51),(0x2d5bfafbe11556cdb045b,51,57),(0x224b559af9d0e948d5bb,52,59),(0x4c1665f1eb008d6bc2bc,53,53),(0xcde6690cd528f8d670d8,54,56),(0x6fa460c32a2f76291c85,56,57),(0xf175209497b887c5fdf2,56,58),(0x41b76b0a703cb91ac9ab,56,59),(0x2ee8b5338de1bb98bc4f8,57,58),(0xfef4a1dd99b693d44cc8,57,59),(0xa73b6a730f48516aa0a9,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2353 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2353

namespace W113Vega13.C08.N2356
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2356
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2356.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,52646,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12f020a3b05380a3505320530021b0216040e020d1913]⟩,⟨2,0x2aa90,0x1000100121100,[.raw 2 0x1fdf75f 34 0x12f0202ac3b02f73802de3502f730112b03902702260a1e0a1b0a1603b80d08e517]⟩,⟨2,39569,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f02013e0139012e06]⟩,⟨2,90715,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04013202]⟩,⟨2,61798,0x111011020011,[.raw 2 0x3575ff5 34 0x2ac3b02f73802de3502f730112b03902702260a1e0a1b0a1603b80d08e517012f02]⟩,⟨2,49066,0x2111011000011,[.raw 2 0x3575ff5 10 0x13e0139012e06012f02]⟩,⟨2,65558,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,25553,0x1001010210001,[.raw 2 0x1f77dfd 10 0x13c0201390206020106]⟩,⟨2,69576,0x1001010110002,[.raw 2 0x1f775ff 21 0x13c0201390138013601350224020c020302010211]⟩,⟨2,1450,0x1001010111002,[.raw 2 0x1f7757f 12 0x1370201390135012e022408]⟩,⟨2,85825,0x1010210001111,[.raw 2 0x1df7f55 10 0x134012f012e06013002]⟩,⟨2,0x26937,0x121101010001,[.raw 2 0x375ddfd 21 0x193a1939192e012b01281e1d0a180a114b11012d02]⟩,⟨2,10311,0x1101021010011,[.raw 2 0x177ddf5 6 0x13e02013b02]⟩,⟨2,50862,0x110210001111,[.raw 2 0x35f7f55 10 0x134020130012f012e06]⟩,⟨2,10499,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea117013302]⟩,⟨2,53827,0x10120101100,[.raw 2 0x3ddf75f 6 0x13b02013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2356.length) := [(1427,0,0),(1454,0,1),(2411,0,2),(1243,0,3),(1826,0,4),(1160,0,5),(1020,0,6),(1359,0,7),(1769,0,8),(510,0,9),(2467,0,10),(2942,0,11),(1089,0,12),(1585,1,1),(2123,1,2),(803,1,3),(1695,1,4),(1280,1,5),(2208,1,6),(2526,1,7),(1485,1,8),(2003,1,9),(1237,1,10),(1334,1,11),(3272,1,12),(0x7bcb9,1,13),(0x6bcd6,1,16),(0x9a5a9,1,24),(0x16b1e4,1,48),(0x4488a,1,56),(0x189ce6,1,57),(0x8f235,1,58),(979,2,2),(172,2,3),(1896,2,4),(1387,2,5),(1475,2,6),(1701,2,7),(1431,2,8),(1252,2,9),(2089,2,10),(2680,2,11),(2125,2,12),(1739,3,3),(2848,3,4),(2285,3,5),(3007,3,6),(711,3,7),(2243,3,8),(2178,3,9),(1389,3,10),(1986,3,11),(1847,3,12),(0xba1ef,3,58),(912,4,4),(1502,4,5),(1772,4,6),(1693,4,7),(1681,4,8),(1125,4,9),(2028,4,10),(2229,4,11),(2249,4,12),(1365,5,5),(1864,5,6),(1934,5,7),(1741,5,8),(3006,5,9),(1520,5,10),(931,5,11),(1154,5,12),(1217,6,6),(2099,6,7),(1891,6,8),(1924,6,9),(1421,6,10),(1078,6,11),(2913,6,12),(1018,7,7),(2150,7,8),(2503,7,9),(1389,7,10),(1178,7,11),(1386,7,12),(1233,8,8),(1494,8,9),(1991,8,10),(864,8,11),(1202,8,12),(1588,9,9),(1554,9,10),(509,9,11),(2147,9,12),(902,10,10),(2059,10,11),(881,10,12),(1824,11,11),(2852,11,12),(0x512bdd,11,51),(2175,12,12),(0x3eed2,13,36),(0x9e458,13,56),(42926,16,35),(38694,16,43),(0x4a95e,16,45),(0x6c6d3,16,50),(13601,16,51),(0x5c6ce,16,56),(0x6ed31,16,57),(20075,18,43),(0xad7a7,18,45),(0x5a185,19,45),(0x92b62,19,62),(71859,24,25),(0xadfe9,24,36),(3456,24,43),(38675,24,56),(0x462ea,25,56),(0x1bdcc,27,56),(745,29,35),(0x37049,29,36),(34357,29,43),(1591,29,48),(0x65113,29,50),(0xc36c3,29,51),(13848,29,53),(0x18817,29,56),(40357,29,57),(71812,29,58),(33032,31,57),(33953,36,43),(0x10a3b8,36,45),(0xcb71e,36,56),(0x11f7af,36,57),(52284,43,46),(31755,43,48),(28691,43,56),(51301,43,60),(52095,43,62),(0x1aed29,45,46),(0x99236,45,60),(0x106497,45,61),(0x2427ff,46,48),(0x6d49a,46,53),(0xef9dd,46,56),(0x5f7cc,46,62),(0x183bdd,47,51),(0xa1b76,47,53),(0x29de2,47,57),(0x1d7f52,48,57),(26548,50,56),(0x885e8,51,57),(0x9e432,51,60),(0x33cd1,54,56),(0x8e553,56,61),(0x172421,57,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(12604,![0,0,2,2,1,-1,2,-4,-2,0,-1,3,3]),(554,![3,-25,2,-12,-13,25,-14,4,-40,33,-2,-2,10]),(1217,![6,13,6,-20,-17,-11,-2,21,29,-14,10,-40,-31]),(1716,![22,24,30,-40,-6,-25,-18,5,-16,-28,11,31,24]),(929,![29,-40,-3,12,10,-3,-20,-20,7,-29,20,21,-39]),(449,![2,1,-5,34,19,-18,22,-18,-2,-18,-8,20,40]),(1032,![3,-30,5,15,2,5,7,12,-29,40,-26,-23,14]),(27,![17,-40,-40,-12,11,15,-12,1,-21,-17,24,10,5]),(1434,![13,13,33,10,-29,-10,-38,40,-28,-34,22,-19,40]),(358,![3,-20,7,40,-2,1,-10,-3,14,-11,5,-9,-26])]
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
theorem conclusion : AffineWireTree.Solves t2356 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2356

namespace W113Vega13.C08.N2357
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2357
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2357.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2eda760,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0xae8de45,0x1000100121100,[.raw 2 0x1fdf75f 34 0x12f0202ac3b02f73802de3502f730112b03902702260a1e0a1b0a1603b80d08e517]⟩,⟨2,0x3377a29,0x1100100111200,[.raw 2 0x17df57f 12 0x12f020b04013b0135012e06]⟩,⟨2,0x49a65d7,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04013202]⟩,⟨2,0x91259d2,0x111011020011,[.raw 2 0x3575ff5 34 0x2ac3b02f73802de3502f730112b03902702260a1e0a1b0a1603b80d08e517012f02]⟩,⟨2,0x2c2ceab,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020b04012f02]⟩,⟨2,0x32c7178,0x110100201100,[.raw 2 0x35dff5f 23 0x1390201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xfbe556,0x20100101100,[.raw 2 0x3fdf75f 22 0x13e02022901260a210a1f0a1a0a160a11420d01a511]⟩,⟨2,0x3f27e4f,0x1001010110002,[.raw 2 0x1f775ff 21 0x13c0201390138013601350224020c020302010211]⟩,⟨2,0x103031a,0x1010210001111,[.raw 2 0x1df7f55 10 0x134012f012e06013002]⟩,⟨2,0x83860b,0x110101001112,[.raw 2 0x35ddf57 21 0x1390138013601350224020c020302010211013c02]⟩,⟨2,0x4837a0f,0x121101010001,[.raw 2 0x375ddfd 21 0x193a1939192e012b01281e1d0a180a114b11012d02]⟩,⟨2,0xbf8638c,0x110210001111,[.raw 2 0x35f7f55 10 0x134020130012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2357.length) := [(0x91b1a,0,0),(0x12390c,0,1),(0x123518,0,2),(0x123306,0,3),(0x12374b,0,4),(0x12377c,0,5),(0x12363f,0,6),(0x123869,0,7),(0x12361a,0,8),(0x1237fa,0,9),(0x1234af,0,10),(0x123582,0,11),(0x123738,0,12),(0x918c2,1,1),(0x123496,1,2),(0x1236fc,1,3),(0x12387c,1,4),(0x1235be,1,5),(0x12361f,1,6),(0x123687,1,7),(0x123565,1,8),(0x12360e,1,9),(0x123630,1,10),(0x123661,1,11),(0x1235a0,1,12),(0x36cd3b1d,1,16),(0x24dd9717,1,24),(0x1d9b4fa,1,29),(0xf0ba0a7,1,53),(0xfb7a0f6f,1,58),(0xb59c5489,1,61),(0x919e4,2,2),(0x12382a,2,3),(0x123777,2,4),(0x1239b1,2,5),(0x123641,2,6),(0x12367c,2,7),(0x1233af,2,8),(0x1238d4,2,9),(0x123600,2,10),(0x12364d,2,11),(0x12384b,2,12),(0x91cbd,3,3),(0x1233bf,3,4),(0x1236ff,3,5),(0x123615,3,6),(0x123676,3,7),(0x1238bf,3,8),(0x1235ca,3,9),(0x123872,3,10),(0x6695e583,3,11),(0x12353b,3,12),(0xc394f48,3,48),(0x91b90,4,4),(0x123403,4,5),(0x123760,4,6),(0x123516,4,7),(0x1237aa,4,8),(0x12350e,4,9),(0x1236b0,4,10),(0x123765,4,11),(0x123621,4,12),(0x9184a,5,5),(0x123737,5,6),(0x1235bd,5,7),(0x123d23,5,8),(0x122fe0,5,9),(0x123a60,5,10),(0x12355f,5,11),(0x1231bc,5,12),(0x91ae7,6,6),(0x12367a,6,7),(0x12351f,6,8),(0x123863,6,9),(0x12355c,6,10),(0x1237b5,6,11),(0x1236a5,6,12),(0x91c20,7,7),(0x12377b,7,8),(0x123438,7,9),(0x123635,7,10),(0x12336e,7,11),(0x1235f5,7,12),(0xc0b8fb31,7,62),(0x9173b,8,8),(0x123d06,8,9),(0x123250,8,10),(0x1236a7,8,11),(0x123b56,8,12),(0x917bc,9,9),(0x123aaa,9,10),(0x123677,9,11),(0x1232b1,9,12),(0x91a38,10,10),(0x1237b9,10,11),(0x12391e,10,12),(0x91cda,11,11),(0x12370d,11,12),(0x20771b6,11,43),(0x7838c6a,11,51),(0x91917,12,12),(0x1f223531,12,48),(0x39f8b89b,12,51),(0x53253b17,13,36),(0x1f88cb80,13,56),(0x4e7e779,13,62),(0x10268ff5,15,56),(0x1fd8d96d,16,36),(0x2b2984e,16,43),(0x293b7402,16,45),(0xc88bf60,16,48),(0x183672b0,16,50),(0x7026176,16,56),(0xd76a803,16,62),(0x22731cbe,18,45),(0x9f70a8e,18,48),(0xbda05f,19,43),(0x5017a5f,19,45),(0xe4d4519,19,48),(0x2e392b8f,24,36),(0x378a81,24,43),(0x3323a11,24,62),(0x7cf514b,25,29),(0x5bd568b,25,47),(0x1d392d0a,25,56),(0x15734c2,27,56),(0x11f0f4c3,29,36),(0x1a21738,29,43),(0x29f7de06,29,45),(0x32f40a14,29,48),(0x15aea6,29,50),(0x476f550,29,51),(0x23aeff85,29,56),(0x3035bba,29,62),(0x5f1c37c,31,62),(0x3104a7d8,35,47),(0x6ab7fb5,36,43),(0x4f2d5b09,36,53),(0x2809fb47,36,56),(0xb360c630,36,57),(0x4604e448,36,62),(0xb5c9e07,39,56),(0x2c57523,41,56),(0x20f788b,43,46),(0x6c435d,43,52),(0x16cd9a7,43,56),(0x222f22f,43,60),(0x462f6b5e,44,47),(0x5582061a,45,46),(0x61cdd801,45,60),(0x22e52238,46,48),(0x22ed822f,46,58),(0x1434758c,47,47),(0xb51bf95,47,58),(0x387912e9,48,62),(0x2b870ae6,50,56),(0x549c25e2,52,56),(0x29204a90,53,60),(0x347c7131,58,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2eb0b,![6,-1,-3,12,2,-3,23,-40,-16,-12,7,15,29]),(0x2123220,![1,-2,-2,-1,1,0,1,3,-1,0,-2,-1,4]),(0x1b5b06,![13,24,5,-40,-4,-11,-8,8,3,-23,9,21,11]),(0x1591e8e,![2,0,3,0,-2,0,-2,4,1,2,-3,-3,-3]),(0xc51ae,![12,3,33,0,-11,-40,4,-17,32,-36,17,8,-23]),(0x35d1ea,![23,-40,-12,6,16,-8,-3,1,-7,-5,-1,-2,-9]),(0x3375b4,![6,0,-7,-4,-8,10,-14,40,5,3,-10,-32,-11]),(0x3fbc6,![2,0,4,11,5,27,-12,0,-40,33,-26,9,20]),(0x207d41,![32,0,-18,-40,29,-15,5,1,-8,1,-14,3,0])]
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
theorem conclusion : AffineWireTree.Solves t2357 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2357

namespace W113Vega13.C08.N2358
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2358
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2358.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x276517050f2104c5484368a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x5dc901cc4ff50b7d7cd9a1f4,0x1000100121100,[.raw 2 0x1fdf75f 34 0x12f0202ac3b02f73802de3502f730112b03902702260a1e0a1b0a1603b80d08e517]⟩,⟨2,0x2fa02a1459feaf263b4de71c,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12f020a3a05380a3505320530021b02160414020d1913]⟩,⟨2,0x276137cdf2eba94589efe90,0x1001102111000,[.raw 2 0x1f5f57f 27 0xa3d14330f2f142e0a24021d021802120211021014032317013202]⟩,⟨2,0x11039e3b00ec60a4bab3c0b4,0x10110201100,[.raw 2 0x3dd7f5f 28 0x13b025a3d373828355f2d032b46230621061a501308120e0e01ff17]⟩,⟨2,0x2edd7f33876f8665af75e67a,0x10110201110,[.raw 2 0x3dd7f57 23 0x1270202ac3d4b32092b042a0a1e281650120a0e039011]⟩,⟨2,0x157b6067f7c09187591ea590,0x1001102110000,[.raw 2 0x1f5f5ff 27 0x130012f012e06143d143a193814352d2d012b1a1f02111e035513]⟩,⟨2,0x99cc3e18761f0f75c301b4,0x111211000011,[.raw 2 0x3575ff5 10 0x1340130012e06012f02]⟩,⟨2,0xbc2346faebdbd03634cf2fa,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020b04012f02]⟩,⟨2,0x2ba1f7ca78991696bc89c582,0x1102111000,[.raw 2 0x3f5f57f 27 0x13302193d0536052f142d012b1e240c1f02190410120e020d3217]⟩,⟨2,0x14b1111c207051c69817811a,0x1101001210001,[.raw 2 0x177ddfd 23 0x2ac3d4b32092b042a0a1e281650120a0e039011012702]⟩,⟨2,0x1162ccdcfe245b3c5cdbc73c,0x1121001010011,[.raw 2 0x177ddf5 25 0x1e3d192d012b0221161d02160a0e020d3c0c32033c15013b02]⟩,⟨2,0x14d91dd6a4e63fd20bbbcda,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x47e26c7d9893d36507f4a40e,0x121101010001,[.raw 2 0x375ddfd 36 0x323d323a01fa397d3801fa364b30122b0f280d2603a41d7818321201820e09e21b012d02]⟩,⟨2,0x11a89946a7bddbedfcbbf7ea,0x1001010111002,[.raw 2 0x1f7757f 12 0x1370201390135012e022408]⟩,⟨2,0x157fbe64bd85deb40af6096c,0x1001001210011,[.raw 2 0x1f7ddf5 45 0x13d01370136040108323c04d83b04f13a05d539058a3804d8301a2b0128281e141b028e1803f410140f0fe91b]⟩,⟨2,0x4afaa91f7209de20be4f5aa,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012f020904]⟩,⟨2,0x10d739ca316abbd4e40882b4,0x1001001210001,[.raw 2 0x1f7ddfd 38 0x13d01370136020108053c193932381e350f322d30022b4b27041e021b08183210020f019b1b]⟩,⟨2,0x2329a462802fee99e8cf192,0x1020100110100,[.raw 2 0x1fdf5df 29 0x1963d019636192f01af2d062b012a461d3c1832100a0f01af15013802]⟩,⟨2,0x8fccd57db9a9506aa6c543a,0x1110012000111,[.raw 2 0x15f7fd5 27 0x193d0536052f142d012b1e240c1f02190410120e020d3217013302]⟩,⟨2,0x98d3fe7f9a4cad00ae1950e,0x110101000201,[.raw 2 0x35ddffd 27 0x136020b04193d19381e353c2d052c012b021a2218020d6e015a15]⟩,⟨2,0x1f833c19b20fe61d3076be82,0x110012000111,[.raw 2 0x35f7fd5 27 0x132020a3d14330f2f142e0a24021d021802120211021014032317]⟩,⟨2,0x4f5947a56b6420722307240,0x1021011000011,[.raw 2 0x1f75ff5 26 0x12e0255391935322d192c022b0e20181d041a0a18180f019115]⟩,⟨2,0x15dbc8403cb56a265574889a,0x121011001011,[.raw 2 0x3775f75 29 0x1380201963d019636192f01af2d062b012a461d3c1832100a0f01af15]⟩,⟨2,0x4329c4a06f2502d0cac1b98,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12e02143d143a14353c2f282c012b081f121e02115513]⟩,⟨2,0xff04b44a55e6356fc72d4f0,0x110210001111,[.raw 2 0x35f7f55 10 0x134020130012f012e06]⟩,⟨2,0x18da097c10ad8937199f5dca,0x1110010200111,[.raw 2 0x15f7fd5 22 0x643d4b32092b042a0a1e281650100a0e01c811013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2358.length) := [(0x120b3f74a7db060430c4f656,12,43),(0xab81d136a37c8ebeed6a8c,13,13),(0x1e473363d66d62257cacf1a4,13,16),(0x1b246626a661f34597162ea8,13,29),(0xca3d5eeadc83863b24d4eee,13,43),(0x6ff5ced1ebfeb04ec605fd50,13,46),(0x3270192d2e5306f698706994,14,14),(0x24cfe905f4ef0bba6ae0eda2,14,53),(0x62df1fc3b2d4dd9017731360,16,16),(0xd27df5b29d7eb7256e979b8,16,43),(0x657d6bfb044631f9fefe43cc,16,45),(0x5694abb4487c7ea9f6e6551c,17,47),(0xc3a0fe6bf5d2835a5536504,17,61),(0x11b05258e2c468ebc617c990,18,43),(0x7c92bdd0e37d620ce22c6186,18,45),(0x68adcc1c6a52190804d7f68c,18,53),(0x1544f903773c956fdcfab00d6,18,61),(0x47f4b39e3d0a7e1cc4202dbe,19,53),(0x3213b43be9c3c383c8415904,20,25),(0x1be66bc728eaee2f95fecf58,20,51),(0x16780980fef174eab2441d60,22,24),(0x68d0e549863ff97a5b66320,22,36),(0x10f8164b7a2d3285265563ca,22,46),(0x44f9d142e210c61acff591dc,23,56),(0x251d72fde365cd3150db57b8,24,32),(0x9586e5d4379b33eadecc53c,24,43),(0x50329148f42b59ef35b087cc,24,45),(0x76fd8a5003d4b3e342bbbace,24,51),(0x4a546a03386fb455c89706cc,24,57),(0x271f364bdcbcf1f6e6bf5c8a,24,61),(0x27dcb7598ce1036e15349c2,25,46),(0x674bb5d5a9ee837b8ba879ae,25,60),(0x2e6d98bc800ef1aaee4e881e,26,46),(0x352a1ff0bfdea54d400dd5a4,28,36),(0x198754a9b5ffe0bbcfa129c4,29,29),(0x6cdf233df410f99e025d24c8,29,30),(0x34f59d4714ade55205ca2ac,29,38),(0xdfbbbae006836a6b9d7f24,29,41),(0x6d5d730b2ab351ead6442ca,29,43),(0x4b731e7566317f055ceebb94,29,51),(0x2d2e00b7ddf15444414fb89a,30,57),(0x19296214e20ba68ffe1f4830,31,57),(0xa623c72c942465bf5fa7788,31,61),(0xde294688765fcfeda26bf208,32,36),(0x36891d0ded01160da65f4162,32,52),(0xb03fcdd9d453cac8d6cf452,33,56),(0x101ca23a1b5afc378b0a6606,36,43),(0xaf76493e1b5797e3e9fa61a,38,47),(0x787d0ddd0350462e6bd9fe,40,43),(0x5debfd1c4203cd42c6ae685,40,45),(0xabc9aaf60a2f264d133e87e,40,51),(0x160a600e3ee35b0a91c3c7a4,40,56),(0x925202a9addd13a33193afe,40,57),(0x42465d9a68e4909a24e3f81,41,51),(0x1727183d0166f3dab864c85,42,61),(0x51cb7670389925fac89674,43,43),(0x16877dd4c3b414f47ea199c,43,46),(0xe22267fbfba85a131bebdd5,43,52),(0x41fb11ed97d2b8a25b50219,43,61),(0xa2e9b2bef3eb98c86190b393,45,52),(0xebea7988c2bea8b4eaec782,48,54),(0x26a640bb34571c4c004a10c0,48,59),(0xa5b791ac5f832d92a5d67a70,51,51),(0x48e6209814506ddebf032967,59,59),(0x3f4487808b66c1d6749e4bf9,59,60)]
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
theorem conclusion : AffineWireTree.Solves t2358 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2358

namespace W113Vega13.C08.N2361
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2361
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2361.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5cf2151202d28f700,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x295fcd6fbe0a969d10,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,0xbb55bcf27717a6eb0,0x1001102110000,[.raw 2 0x1f5f5ff 21 0xa340a24011d011b0118011401120a0f0132020304]⟩,⟨2,0xa0c5ba4d0496ef520,0x1001102111000,[.raw 2 0x1f5f57f 27 0xa340a33052f0a2e0a24021d021802120211021014031917013202]⟩,⟨2,0x1639a68c18e0ef0940,0x111011020011,[.raw 2 0x3575ff5 8 0x136020a04012f02]⟩,⟨2,0x11ac141ec6fd1ba350,0x1110012000111,[.raw 2 0x15f7fd5 30 0x3f434192f152b01280a210a2001d21f141901dc1001f00e04bf15013302]⟩,⟨2,0x2abca812a232a4d50,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13502013302]⟩,⟨2,0x2eab3a4bb0f3f5c900,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x13c1bfc2ca01f550,0x1010012001111,[.raw 2 0x1df7f55 23 0x1434142f192e192d012b121f0211080e28032d13013002]⟩,⟨2,0x8482706b4fdd81d70,0x1110210000111,[.raw 2 0x15f7fd5 8 0x135022404013302]⟩,⟨2,0x1d9a4e4f15a503b0,0x1111010000211,[.raw 2 0x1577ff5 10 0x1350201330132012f06]⟩,⟨2,0xaa1fe49b4f0ab420,0x111011000211,[.raw 2 0x3575ff5 8 0x132020904012f02]⟩,⟨2,0x474bdc5043c8e7880,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013002]⟩,⟨2,0xbd92fcddc00a0460,0x10110201110,[.raw 2 0x3dd7f57 27 0x1270201af341930082b032a01c82350120a10320e02ac0b02f713]⟩,⟨2,0x20e544bd88b12aed0,0x110110201110,[.raw 2 0x35d7f57 23 0x127020b0402c534092b042a281f28160a15321202de0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2361.length) := [(0x854f7a9614f0a55010,1,53),(0xf1996b81852df6db20,3,3),(0x461178cb0142e37720,3,13),(0x3a73f3a53cc9ec020,3,22),(0x9adacd748625f62760,3,26),(0x1b951529076f39ca0,3,33),(0xd5c3d44b421abe1390,3,45),(0x12c44d3b3a7e287e500,3,52),(0xca1496981c61937700,11,18),(0xc524d4ee6f8a045f40,11,19),(0x185ee736dfebc46d400,11,31),(0x15bb490e351ab9c7f70,11,47),(0x321042c28710cb5e60,13,34),(0x2117cdf81e52f2520,13,43),(0x195bbd6905515553b0,14,53),(0x1a3c15c834f00c848e,15,29),(0x14cacb30e26b116ce0,16,16),(0x5bf1085f5c73e50e0,16,20),(0xe7f9d38962ba871c0,16,24),(0xdaec9dfb3c7322360,16,29),(0x40a0334d42f12d4c0,16,43),(0x72edd76386f933b0f0,16,45),(0x95df82bfe61b75b20,18,31),(0x5ad0794116cd8ecf0,18,43),(0x71e971c074306bd370,18,52),(0x1b5bd21b5e62ab750,19,43),(0x43edff24c1347930b0,19,52),(0x2e28b6c47d802e200,20,43),(0x5aa52c24c31b0f5cb0,20,52),(0x1f127845a9423ec080,20,54),(0x46eafd91ba0c72ba0,22,46),(0x16fb0401887d2fe0,23,43),(0xd221433cd1f5e5660,24,24),(0x1bbb5b39cb4901abf0,24,39),(0x2f0f0443287681eb0,24,43),(0xea6f1184c173ffb2a0,24,45),(0x3556a89bb9caf5dd50,24,52),(0x2e256998f476e38800,24,54),(0xb09fd13a568b4ab4e,25,29),(0xcb10b2a3c8b3d8e2e,26,29),(0x1aa5cd2d778b560fa0,29,30),(0xd1a019467d0ae2e2e,29,33),(0x22fa2fa0817def155,29,43),(0xe9f8fdf60b1022ae0,29,44),(0x9a41848735b25d13dd,29,45),(0x11a9697e97251f47d,29,47),(0x6976529c22b474e230,29,51),(0x34680b72c3ed2543ad,29,54),(0x13cd908ee72e13540a0,31,36),(0x7120458d978d72e0,31,43),(0x12a7eabba487f62d9a0,34,39),(0x18f69d33f7467a1c0,34,40),(0x7005d39664019ecf10,34,45),(0x43802b21dde8bd4760,34,46),(0x862e92488a08f94d0,34,50),(0x46de2a4b4b8762c510,36,48),(0x18c089a1e456b7180,39,40),(0x579c7cbf3bad035f48,39,46),(0x60acc7699204e0e8,40,43),(0x441ddc38dd4490b80,40,51),(0x5650c45b82c7dc4e0,42,54),(0x10753292ca5bac40,43,43),(0x6fa979470126c9968,43,53),(0x6b9f07847f776ce20,43,54),(0xbcad9ce4f41b8a0f88,45,46),(0x51f236c4be3c7f2e18,46,46),(0x4fc2b8f904c11aea70,46,50),(0xcf6cb488d90e66ab50,46,54),(0xc3de6b1278bf2cc588,47,47),(0xa545154d2051c8a848,47,52),(0xcf6cb488d90e66ab50,47,54),(0x41135cf0caf579a038,48,48),(0x68fdbfef9291bf1938,51,51),(0x10cb991fe5e3ab333b0,52,53),(0x2cacbbec16c5a0f728,53,53),(0x2f5e722cad4e2775e0,53,54)]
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
theorem conclusion : AffineWireTree.Solves t2361 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2361

namespace W113Vega13.C08.N2363
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2363
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2363.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1ef0d1c15bd10403f74,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,0x77915c8dd8306e12ec,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0xc4aab482efd845639c,0x2101100111000,[.raw 2 0x375f57f 10 0x137020132012f012e06]⟩,⟨2,0x2c50fbc6cec2afbfec0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x830eb0669d40d73170,0x1001102110000,[.raw 2 0x1f5f5ff 36 0x2d37373604ec34019b33019b2e082a052505d024681d7e1818132a1106f5190132020304]⟩,⟨2,0x3b0014a6258218da7a4,0x1101001210001,[.raw 2 0x177ddfd 27 0x1af341930082b032a01c82350120a10320e02ac0b02f713012702]⟩,⟨2,0x15b8d63ed8b46582d40,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x2c534092b042a281f28160a15321202de0f0127020b04]⟩,⟨2,0x1e86838b893f538256c,0x1102111000,[.raw 2 0x3f5f57f 30 0x1330203f434192f152b01280a210a2001d21f141901dc1001f00e04bf15]⟩,⟨2,0xb479fa72c3913e6034,0x2101111000,[.raw 2 0x3fdd57f 6 0x13302013502]⟩,⟨2,0xa52f6be90c80a29a0c,0x100102111100,[.raw 2 0x37df55f 10 0x132012f012c06012e02]⟩,⟨2,0x7a6c5fdad93d6a7560,0x1201111000,[.raw 2 0x3f7d57f 8 0x133020135022404]⟩,⟨2,0xe56b7bd9ccc7f0c34c,0x1101100121000,[.raw 2 0x175f77f 27 0x1370219341e32052e0f2d012b0a270421061f061d0a18020d1e17]⟩,⟨2,0x65dc96aeeebc8a8b20,0x1110210000111,[.raw 2 0x15f7fd5 8 0x135022404013302]⟩,⟨2,0xbf7ef391707a0bf154,0x1000102110000,[.raw 2 0x1fdf5ff 12 0x13402240401320209020306]⟩,⟨2,0xbc8d73dffc968efff4,0x110012000111,[.raw 2 0x35f7fd5 25 0x132020a370a340f330a2f0f2e0221021f0217021102101e15]⟩,⟨2,0xe69b5ed7f5ddf0e5d8,0x110012001111,[.raw 2 0x35f7f55 36 0x1320203042d37373604ec34019b33019b2e082a052505d024681d7e1818132a1106f519]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2363.length) := [(0x1c91a0e43e17a2b0ba0,1,18),(0xf50f5489d5c9be2080,1,33),(0xe108e393a23444740,1,40),(0xde86bf11270fac72b0,3,25),(0x337675ad72dfa4f9c90,3,26),(0x139fee8763066e59ca8,3,40),(0x14a5ed7d21901453418,13,13),(0x52d065e57330ae9b1c,13,43),(0x7ba5747da0fab247408,13,45),(0x300bc9abf748206b9d4,13,52),(0x2c35e2cbd87125c0524,14,52),(0x96cd5c4b1d561be6f9c,14,53),(0x166603c18e822d1778,15,55),(0x263ba7dc4666e720c68,16,16),(0x4a5b10faef22c76f0d8,16,39),(0x6c1ed0b3eb947fb13a,16,43),(0x21e10720a64571f4e84,16,55),(0x506e06142858c1a076,18,43),(0x9e6c62e1c8d62357f0,19,51),(0xfb4b34c42b235452ac,19,55),(0x1348bc87ed29cea81c88,20,39),(0x9bc18d85be513fae5a,20,43),(0x203543dc912ef22c90c,20,45),(0xeff47bbf96559dcb6c,20,52),(0xcfa6beb004395cad0,22,24),(0x15b3434e1886f87d018,22,29),(0xdd830c24ea30bd34a0c,22,52),(0x2ea9c209c85d1b29e20,22,53),(0x26328169def427bab6,23,43),(0x3b86a9daee76f580b0,23,51),(0x390814f1811084b8ecc,23,52),(0x5b6b9c73f9e53bcf20,24,25),(0x632f61b837bb46d0e68,24,35),(0x6be2c0204b90495991c,24,39),(0x1c774dc26934aa5474,24,41),(0xb9bb2d989ad6f87bc,24,43),(0x2ca839e0fe77f92e360,24,45),(0x21c08ddbdf209665644,25,29),(0xc1ca195c2d437842f0,25,51),(0x1c211c727446888e80,26,26),(0x410c6b4061936c38fe,26,43),(0x3434e326c83489ac00,26,46),(0x1071754e330bf879208,26,51),(0xe48d0721f0bd1585d0,26,52),(0x4559d1f434e3aeb9a4c,26,55),(0xc52c0fa5e0a65f4848,27,48),(0x194afba6c7e6724cbcc,27,50),(0x129c3abd7ae26914e70,27,52),(0x575f050d7fa4e0f320,29,29),(0x21f389d1a3a0ecc519c,29,30),(0x14d1d1fca0438c10584,29,32),(0xad34c26bdbb8ca450,29,38),(0x2fa2081d56115525dec,29,39),(0x1301160e34fb62b9e4,29,41),(0x85fbbbd57a6d55f208,29,48),(0x609a1c2ca15408be596,29,52),(0x361c5d3e08570984de,31,43),(0xd16590e170589075ac8,31,50),(0x5eada744113649eaf50,32,55),(0x948caf0145106915b4,33,39),(0x70e07e62d9a2456f6a,33,43),(0x2fef8e2a8923bae79c0,33,51),(0x5273b2232b8391185e8,33,55),(0xbc0f0fe7fa24be2f6c,38,51),(0x7fb4cdbce950159fb,40,43),(0x16dae71cfe794ef3c8,40,50),(0x1de32e399b8af11768,40,53),(0x8bc5577c37af9c839,41,43),(0x630731f5fc8a57e68a,41,51),(0x7b48cd46182ccdd612,41,55),(0xa77eef3244c65b09d,42,43),(0x336ed77029cd0cb4f4,42,48),(0xec4600524d268c5516,42,52),(0x24c20a21d87287200a,42,53),(0xe2b861f63e56227b,43,43),(0x54245b4d14c39a587d0,46,53)]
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
theorem conclusion : AffineWireTree.Solves t2363 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2363

namespace W113Vega13.C08.N2365
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2365
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2365.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x13e8831eada639e148,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1350133012f06013202]⟩,⟨2,0x1ebbf7afbe77e7df8,0x1101100111200,[.raw 2 0x175f57f 10 0x135012f012c06013702]⟩,⟨2,0x11a8df62dc146d440c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12f0201370135012c06]⟩,⟨2,0xcdd0e2bead3cf7b28,0x1001102110000,[.raw 2 0x1f5f5ff 36 0xf380a36019b341433142e022a0525019624061f1a1d1e180612061101c31b0132020304]⟩,⟨2,0x27be15655ce48c270,0x1001102111000,[.raw 2 0x1f5f57f 34 0x19638193601e1346433642f642e01280426501f0a1d14183212320303a91b013202]⟩,⟨2,0xee444e036b6acced4,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x6748e31c0e84c7406,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x643702c534092b042a28160a155a1203c20f0127020b04]⟩,⟨2,0x9418faf1cd145dc66,0x1101001210001,[.raw 2 0x177ddfd 27 0x1af341930082b032a01c82350120a10320e02ac0b02f713012702]⟩,⟨2,0xf9682054d3e1c720e,0x1102111000,[.raw 2 0x3f5f57f 30 0x1330203f434192f152b01280a210a2001d21f141901dc1001f00e04bf15]⟩,⟨2,0x3619995b1390cdf40,0x1110012000111,[.raw 2 0x15f7fd5 30 0x3f434192f152b01280a210a2001d21f141901dc1001f00e04bf15013302]⟩,⟨2,0x44524ef7065276fe,0x10110201110,[.raw 2 0x3dd7f57 27 0x1270201af341930082b032a01c82350120a10320e02ac0b02f713]⟩,⟨2,0x2d1690e852094b9c,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020b04012f02]⟩,⟨2,0x3ff92ef140383e4fa,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2365.length) := [(0x1c508250ba1346b6a,3,38),(0x5eb239327e35ec826,3,40),(0xb236b51f3179ce488,11,17),(0x522cd47a7a77b2d0bc,11,18),(0x31ade1fdbcf41b696,11,40),(0x13743aa40f75615f54,13,56),(0x34b166755e6613f61a,14,52),(0xea907e81ed0837ebc,14,53),(0x9fc542c6dfc2ad6b8,16,16),(0x1cb6c2464791184d90,16,24),(0x1b60a2cfcde92f4194,16,29),(0x2fc20262638208ad4,16,43),(0x16edda81296ea25510,16,44),(0x11b11160879bc77e62,16,48),(0x2e3d304b0d6f4003c,18,43),(0x3257a8fa6f7a3d5402,18,52),(0x51f4917c277d7e7d6,19,48),(0x1466922ed869af1018,20,34),(0x1390cced4766979ea,20,43),(0x1bcb7176f275985a8,22,24),(0x2126744c64d814fe52,22,52),(0x2bc658e02faa22a8da,22,53),(0x2caa928a8f79a93e8,23,43),(0x5ee8a586dddd9af54,24,24),(0xc9637006486fc51ec,24,30),(0x3b5fdd02310569658,24,32),(0x269a8d1bfb517439f0,24,35),(0x609fa3b5b5802a46,24,39),(0x1cac62b59935b66c6,24,40),(0x168ab648f1119a260,24,43),(0x13bbffaa2dffe3f48,24,45),(0x1895aba4c8b01e58bc,24,51),(0x22fdb3c42a3fac52fe,24,52),(0x58d5f54bb01c7be76,24,54),(0x311cee5e34caa1cbf8,26,56),(0x65d62a13f1a91a1b60,27,34),(0xae40195bc32cb7c98,29,34),(0x13bf00c49da611790,29,40),(0x3cccf9d4c7b4aabe2,29,43),(0x5e067ab1efac36074,29,44),(0x732018b756fce0284,29,45),(0x29bf0ba518f0d8483c,29,51),(0x13ef05e687f49183d4,29,52),(0x4a45d77136301dcd8,30,48),(0x6309d8a49173ae6ca,30,56),(0x142310642c974bbb34,31,31),(0x689e10924e01ffa,32,43),(0x1455ab78990f8fd960,32,56),(0x1d565e8ba43de3fe,33,43),(0x15b1f4456a50069da,34,42),(0x25f05f14b54e3ce9f6,35,54),(0x88bc73af0c876d9204,36,39),(0x14a4da92394f273b,38,43),(0x3424ccdd264cad96f,38,56),(0x35ec6a09d54312be80,39,54),(0x626f0c48914e9bbd,40,43),(0x767103fe7bba1163c,40,44),(0xb8bf2f455a5aeea97,40,45),(0x55e9643ace3ca1354,40,50),(0x382beaf0fe9d0519b,40,52),(0x1f54f9f22022f7650,40,53),(0x351271f84bff02ab,41,48),(0x1a2bfb713d36fc51e,41,51),(0x4be195e03bd6a7dc7,42,51),(0x4fb1f96440fb962a3,43,47),(0x124ed6705e4fc143f,43,54),(0x8d856e02fa0702f28,43,56),(0x5b7cfa75ed3130d3e9,44,54),(0x7e9e35a8cd88a3b852,44,56),(0x47e17d12722a04cd83,45,54),(0x121accb0b967f6ca92e,45,56),(0x11cdc1ab6112881949,46,53),(0x540c27328d83aa251,46,55),(0x20fa481093e8430e14,48,51),(0x332526f08852a2229b,48,56),(0x8a13d1e77a55ebec00,51,51),(0x6b3eef57062bee88bb,52,53),(0x98758db8684225d5b,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2365 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2365

namespace W113Vega13.C08.N2368
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2368.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x940f3ce5e7dfb23a8,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1350133012f06013202]⟩,⟨2,0x319ccaa8f368699e0,0x1101100111200,[.raw 2 0x175f57f 10 0x135012f012c06013702]⟩,⟨2,0x12e19102de572cfb6,0x1101100110200,[.raw 2 0x175f5ff 12 0x1350130012f060137020304]⟩,⟨2,0xc46a97a7585c02314,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12f0201350133013206]⟩,⟨2,0x6976fed5c61d46d78,0x1001102110000,[.raw 2 0x1f5f5ff 29 0xa36233405330a300f2e2824041d021b08180413021137170132020304]⟩,⟨2,0x1a973e0b4018bd53a,0x1101001210001,[.raw 2 0x177ddfd 27 0xf380f3523340530012b2823061310120210040e1e0b4b17012702]⟩,⟨2,0x5a2277654eb516f82,0x1101211000,[.raw 2 0x3f5dd7f 31 0x13302492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨2,0xe12a27fea7d28461e,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x643702c534092b042a28160a155a1203c20f0127020b04]⟩,⟨2,0xbc3008ad788d477cc,0x121101010001,[.raw 2 0x375ddfd 21 0x19381936192c012b01281e1d0a180a0e4b11012d02]⟩,⟨2,0x15524b50b9110768e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0xa4d74ccb0f08c16a0,0x10110201110,[.raw 2 0x3dd7f57 27 0x127020f380f3523340530012b2823061310120210040e1e0b4b17]⟩,⟨2,0x488e5bfc698e2b076,0x1110210000111,[.raw 2 0x15f7fd5 8 0x135022404013302]⟩,⟨2,0x199b8521336a22ba2,0x111011020011,[.raw 2 0x3575ff5 8 0x13a020704012f02]⟩,⟨2,0x9c73ff759998802c,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117013302]⟩,⟨2,0xc25da0e8cf098ecec,0x111001020011,[.raw 2 0x357dff5 21 0x13a021934052f012b0c1f02190c180a10020f2311]⟩,⟨2,0x293aeff7b2b4772d8,0x10012001111,[.raw 2 0x3df7f55 10 0x1370203040130020c04]⟩,⟨2,0x14daef06ede9b2158,0x110012000111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,0x531b938c58f5c8488,0x110012001111,[.raw 2 0x35f7f55 29 0x1320203040a36233405330a300f2e2824041d021b0818041302113717]⟩,⟨2,0x1659f6f935928c78a,0x121001010011,[.raw 2 0x377ddf5 6 0x13a02013102]⟩,⟨2,0x58a10af8cd949e8e,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2368.length) := [(0x1b245fdb0d45b04b78,3,14),(0x1634e511dd90e60618,3,17),(0x1fb194a025bfe8c4f8,3,33),(0x42d0b0a263561c000,3,38),(0x8c0783b8f43531d5e,3,40),(0x43d6d13508a4b2f9f8,11,18),(0x1aa7a8141f83b91a9c,11,31),(0x13911d604f3eb3c90,13,43),(0x5bb0f4845b107878,14,43),(0x2614170dc0481b47a4,16,16),(0xad1f9700877d710fc,16,29),(0x4d2511f282dada9de,16,43),(0x7b3059d5b1def7132,16,54),(0x19de882293ce0c31e,17,53),(0x3d3dde6d96aa2f29e,18,43),(0x1c2e536950552326f0,18,50),(0x543093468e23887b64,18,52),(0x15603c7c0b133228e,18,58),(0x1207bb1ed1de7881f8,19,52),(0x628d14aaf4b25f428,19,58),(0x9a96962c954188eee,20,48),(0x83ac1715941176c8,20,51),(0x1ae5845d1900cd2580,22,46),(0x15d04aa2337886bcc,23,43),(0x1818a7f7ec85309ac,24,26),(0x573c607f1e7f92494,24,30),(0x1818a7f7ec85309ac,24,32),(0x2b21ec69f2ad31f90,24,43),(0x2d0bec8ae4ea130d24,24,44),(0x11a270458531bae08a,24,47),(0x25bcd71e2657e3c70e,24,52),(0x800999a60112ada2a,25,46),(0xf74a85156211f9614,25,53),(0x20f29529b7d7b5cf64,26,53),(0xdef60d3849ee41a0c,27,52),(0xcd0f8bfc6ddf2caf8,29,29),(0x7e4bac8e5f97bf5f8,29,30),(0x276ba1ddfb7a8c810,29,32),(0x2e5263fadea7d775c,29,33),(0x20229cbf2ac186d5a,29,43),(0x177e6de1471e9b3c6a,29,45),(0x13e52f9921a13f8fde,29,48),(0x598846bc2b590bacc,29,51),(0x14611c0c8e043c9ae4,29,52),(0xf4d237f6d72be06a2,29,58),(0x501817e0b307d0f78,30,36),(0x769721aaf1ea7b7d0,31,31),(0xdbd49a56adee1264,31,43),(0x181366a47b930c53a6,31,44),(0x7b3059d5b1def7132,31,56),(0x14be7aefd9fb6794,33,43),(0x1114045603972bf42,34,41),(0xe051fc6d803d48e90,35,46),(0xe545b2bd1a2ca785a,36,39),(0x621e8ddafa17e8b106,36,56),(0x2c33b00ee908af5b30,36,58),(0x346b539299f80373a8,39,51),(0x7e25392cbe54f4d,40,43),(0x6f2d05664aac09,41,43),(0x22b0fe9bc59effeac,41,51),(0x10a95c0326591a700,42,48),(0x5d991e29646f8d65,42,52),(0x127d33bb76c254b0,43,43),(0x255eba35cec85f2d4,43,47),(0x4ca3996f55a9fde9c0,44,47),(0x1aa13816ba99cb1d9,46,52),(0x15ab93835bd487d342,46,55),(0x14018001f02aeb2169,46,56),(0xb46742e0480f87163,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2368 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2368

namespace W113Vega13.C08.N2369
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2369
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2369.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x2fa06a37aa5661058196,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12f0201350133013206]⟩,⟨2,0x8e50b2eb1047288ce68,0x1100100111200,[.raw 2 0x17df57f 12 0x12f020b0401370135013306]⟩,⟨2,0x63269a4fb64752f1d4c,0x1101100110200,[.raw 2 0x175f5ff 12 0x1350130012f060137020304]⟩,⟨2,0x2e15aa9336f6f3e112,0x1101100111200,[.raw 2 0x175f57f 10 0x135012f012c06013702]⟩,⟨2,0x1e4f71cc753773960a66,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0xa308b8dd57173006082,0x1001100111002,[.raw 2 0x1f5f57f 25 0x283a0a351434012b1422101d0416021406123c032315013202]⟩,⟨2,0xe169cf5d5ddf27ddcc,0x1101100111002,[.raw 2 0x175f57f 27 0x283a19351434052c012b2822101d0a1202101e0b50032d17013702]⟩,⟨2,0x327f15a9ea5f18f4a592,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x643702c534092b042a28160a155a1203c20f0127020b04]⟩,⟨2,0x10382d36ca14de45df80,0x1101201010001,[.raw 2 0x177ddfd 25 0x643a2d34022b281d02120211140e020d5a0b5a033715012702]⟩,⟨2,0x71565a5294e18698776,0x20101011001,[.raw 2 0x3fddd7d 31 0x283a1438053614340533142d012b021f181d020d5003191701350130012d06]⟩,⟨2,0x24c336de7c175320b8ca,0x1102111000,[.raw 2 0x3f5f57f 30 0x133021938039034192f102b0128142101a01f141901b41001be0e03db15]⟩,⟨2,0xc0327d9c66f5df79268,0x1101211000,[.raw 2 0x3f5dd7f 31 0x13302492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨2,0x6271a76de8fe8070674,0x21101010001,[.raw 2 0x3f5ddfd 26 0x64387d367d337d2e062b01265a1d0a1b281801fa13012d020b04]⟩,⟨2,0x1136be6b996fb38976e,0x1001100111210,[.raw 2 0x1f5f577 12 0x1350133012f020108013802]⟩,⟨2,0x20501d5b68159b4f75de,0x10110201110,[.raw 2 0x3dd7f57 27 0x127020f380f3523340530012b2823061310120210040e1e0b4b17]⟩,⟨2,0x442d044094c8a0f64d8,0x110110201110,[.raw 2 0x35d7f57 23 0x127020b04643702c534092b042a28160a155a1203c20f]⟩,⟨2,0xe9166a39d3745bdc19e,0x1000102110000,[.raw 2 0x1fdf5ff 14 0x134022404013501330132020308]⟩,⟨2,0x1fb25fd1d89660cec5b6,0x10201011011,[.raw 2 0x3dfdd75 31 0xf3a14340533052f052e192d012b0a240a1f121d32031e17013a0135013006]⟩,⟨2,0x7279f1b45495abc9ffe,0x110201010001,[.raw 2 0x35fddfd 36 0x7d3a01af38019634192f062b0128322401821d3c1002ac0301c815013a01350133020108]⟩,⟨2,0x1022a41fdaeea5d1352a,0x110201010011,[.raw 2 0x35fddf5 25 0x19634062b01290a213c1f3c1d3c1001af0f013a0135013306]⟩,⟨2,0x1202dfd192b9c9e06a06,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913013a02]⟩,⟨2,0x9da7faf5a45ead809f8,0x2111001010011,[.raw 2 0x357ddf5 27 0x5351e34052d012b02210c1d02120a100a0e020d32032317013a02]⟩,⟨2,0x93a91ddf22f35d21658,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117013302]⟩,⟨2,0x8d397a0ddf2cc517b18,0x1110210000111,[.raw 2 0x15f7fd5 30 0x3c23a192f152b012a0a1f01c81d0a180a1701dc1001d20e048d15013302]⟩,⟨2,0x9d880d9f6c38032dc4c,0x1111010000211,[.raw 2 0x1577ff5 10 0x1350201330132012f06]⟩,⟨2,0x86ba16753578db5f98c,0x10012001111,[.raw 2 0x3df7f55 31 0x1370203043c3a3c343c30012b181d02130c120c111610020f0c0e0c0d7d19]⟩,⟨2,0x5442fefadd79a213f08,0x110012001111,[.raw 2 0x35f7f55 33 0x132020304733a01a534322f012a012901260a1f421d0a190a170a140a1101d719]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2369.length) := [(0x11401d8eb5626bdc926a,3,38),(0x21ce60609eb9e201eafa,3,40),(0x3b1c43262cc5ccaacf6,3,41),(0x9a1c0933eaa80fb4978,13,43),(0x6bfdc2a535e898a69acc,14,14),(0x49ba10f831c9238be96,14,43),(0x3055e512580403281fea,14,52),(0x46c7c698e4fd3c958d14,16,16),(0x43150c95ee41268b358,16,43),(0x46f1295b5ebd6ebdf46,17,43),(0x4cec5492975d24098c22,17,44),(0x2754d2be509055ca5f38,17,52),(0x1a120b3e8ccb13d6a3e0,18,29),(0x6b486743a1f3d4f1d40,18,43),(0x1eb6eec6c72b5033f7ca,18,52),(0x52d6da5f2f247877efa,19,43),(0x6ecb5b87fb60e085584,20,45),(0x99251335a1bf785cd4c,20,55),(0x1818d053459395b62ed0,21,29),(0x98e4832045fba8f07fc,22,22),(0x40df608813c576ed0c0,23,43),(0x93dceda8affd25b397f8,23,52),(0x31e20fd92459fb3d849a,23,55),(0x41ba039f14c7a1a3b80,24,25),(0x20bf3fd73a618d57934,24,30),(0x2fc768fa15dea4cb27ec,24,35),(0xcdcc5d4b81546154130,24,39),(0x11e68bab50205f52f6a,24,43),(0x2b5bc0c2831d5d78a822,26,52),(0xcb939baf009252befc0,27,30),(0xb92ebd59e6c26234f66,27,51),(0xc6c69200afe94080670,27,55),(0xb2917ceb39029d646a6,27,56),(0x13b4ff5eb48bd5b013f0,28,29),(0x38255930ca212be93498,29,30),(0x2e0d537b689fbb784790,29,32),(0x28549e346c254abad1c,29,42),(0x17dd61e127a9c9caac0,29,43),(0x2b144d9195f61785fb9e,29,56),(0x1ab1606e2ac405560c,30,48),(0x7ba4f5a9f7ec09528ac,31,32),(0x6ce02b9eee1ec026692,31,43),(0x39f8d49e9c5c87893d22,31,55),(0x7d66614560ce85ee47a8,32,58),(0x7016c6f601bb996c710,33,52),(0x6f948e51abff7389046,34,40),(0x65b911b30c37c6c2964,35,40),(0x155a365190e09dfa7688,38,44),(0x253ac670321e6a9a6536,38,58),(0x61668e6b1f2abf5e53b0,39,39),(0xa92cddf0b86a3f66f0,40,43),(0x1100bab5e52af848df2,40,44),(0x61ed51bf12f9041aed,40,51),(0xa8fc55ea4d05b653c1b,40,53),(0x691121402e81d17a19f,40,55),(0x5bacf393505b015a078,41,51),(0x1067cfc0a3c865ff116,42,51),(0x10acd5bb3d68f7bee77c,42,52),(0x82dcfc35fde88e45fe,42,55),(0x12dbbde3b6eb8ed5cda5,43,47),(0x904d689f25b1bf17369,43,58),(0xd3d3896bf972009c663,46,55)]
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
theorem conclusion : AffineWireTree.Solves t2369 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2369

namespace W113Vega13.C08.N2370
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2370
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2370.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 37 → CachedRows.Data := ![⟨2,0x160239e30aac57bc5056e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x81c59790581189dd3d5a,0x1001102110000,[.raw 2 0x1f5f5ff 29 0xa36233405330a300f2e2824041d021b08180413021137170132020304]⟩,⟨2,0x559feca4c33e382175e4,0x1100100111200,[.raw 2 0x17df57f 10 0x12f020b040137020904]⟩,⟨2,0x357c6cbbaa57f355974e4,0x1101102110000,[.raw 2 0x175f5ff 10 0x130020c040137020304]⟩,⟨2,0x1984045d9cbc272417fe0,0x1101100110200,[.raw 2 0x175f5ff 12 0x1350130012f060137020304]⟩,⟨2,0x4ce37e8423206ec366af0,0x1001020111000,[.raw 2 0x1f7f57f 21 0x139023c32012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x49ab73365c38940bb9906,0x1102111000,[.raw 2 0x3f5f57f 30 0x133021938039034192f102b0128142101a01f141901b41001be0e03db15]⟩,⟨2,0x1eb3f079f1d1d8fb861a8,0x1001010121000,[.raw 2 0x1f7777f 27 0x139023232322f012b012a14210a201e1d0a190a180a100a0e6417]⟩,⟨2,0x7727e60b0d21ae7debee8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x1d4521814e1f2fa666dda,0x101101210000,[.raw 2 0x375ddff 23 0x1300202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x871a59551e143545e4bf4,0x121101010001,[.raw 2 0x375ddfd 28 0x1e396e383736012b02286c1d0a1c20180c120a110a0e01f017012d02]⟩,⟨2,0x202ef56339cbe0b4b9fd6,0x120101010001,[.raw 2 0x37dddfd 37 0x1963901af38019636019634062b012802de240a21321f01821d02ac0b02de17012d020904]⟩,⟨2,0x129baea2f8e92b7bd74a0,0x110101021011,[.raw 2 0x35ddf75 33 0x5391934052d012b02210c1f0c1d02120a1028031e150139013701350130012f0a]⟩,⟨2,0x22635daaa03fe27a0bc14,0x110101020011,[.raw 2 0x35ddff5 23 0x19634062b01290a213c1f3c1d3c1001af0f0139020204]⟩,⟨2,0x8e7427a2a23e13c51ab2c,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x643702c534092b042a28160a155a1203c20f0127020b04]⟩,⟨2,0x443405da3baf6da3ebd6c,0x1101001210001,[.raw 2 0x177ddfd 27 0xf380f3523340530012b2823061310120210040e1e0b4b17012702]⟩,⟨2,0x1f00a58532a5de2905152,0x1110012000111,[.raw 2 0x15f7fd5 30 0x1938039034192f102b0128142101a01f141901b41001be0e03db15013302]⟩,⟨2,0x88204d084e358f21c06c,0x1001020111010,[.raw 2 0x1f7f577 31 0x1390201040687387d36042b092807e8240a1d01f01b3c180a12281108e515]⟩,⟨2,0x99f5c1cb4bf9230a8c48,0x1001010121010,[.raw 2 0x1f77777 21 0x1390201041e381e2f012b012a01260a210c1d370f]⟩,⟨2,0xf33637a39ddb1dacd99c,0x1001010120100,[.raw 2 0x1f777df 33 0x139013701350130012f0a05391934052d012b02210c1f0c1d02120a1028031e15]⟩,⟨2,0x8365a5fcef900d7bc83e,0x1121010000111,[.raw 2 0x1777fd5 38 0x1350203a939193703a93603c23464337d2d122b032864241e2001b41f01a01e01c81d04bf1b]⟩,⟨2,0x30c8a09a8fd6709fda8fe,0x1111010001211,[.raw 2 0x1577f75 12 0x13502030401370130012f06]⟩,⟨2,0x413b1b82c9e3bbc2edf1c,0x1000100211100,[.raw 2 0x1fdfd5f 12 0x12f020132012e012c022208]⟩,⟨2,0xf2d6be0029535a1f6936,0x101110200,[.raw 2 0x3fdd5ff 12 0x1370130012f060135020304]⟩,⟨2,0xa3b3636a8b912141a740,0x1102111010,[.raw 2 0x3f5f577 10 0x1330201040138020c04]⟩,⟨2,0x9f51d97d397ad38b3bc8,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x314c857b1adcb6adb1664,0x10110201110,[.raw 2 0x3dd7f57 27 0x127020f380f3523340530012b2823061310120210040e1e0b4b17]⟩,⟨2,0x544f048c5ba13d04060aa,0x10012001111,[.raw 2 0x3df7f55 10 0x1370203040130020c04]⟩,⟨2,0x61479f349ce613e2df41c,0x110012000111,[.raw 2 0x35f7fd5 25 0x13202053905340a330a2f0a2e021f021d0212021102101415]⟩,⟨2,0xcd14965841f014c5846c,0x20101110000,[.raw 2 0x3fdd5ff 41 0x2933902ac38193702933605a3340c2b022802f727058a241420641e01fa1d0a1005a31b0135020304]⟩,⟨2,0x45f24261983d0aedd3cee,0x1101002110000,[.raw 2 0x177f5ff 26 0x134020b0437371933192f192e012b0c212a1f0c171614018713]⟩,⟨2,0x11e9bd138ed9178a20c26,0x1110010020111,[.raw 2 0x15f7fd5 27 0xf391435053423321e2f012b0221061d02180a10080d2817013302]⟩,⟨2,0x6292b8a24347272d9b198,0x1001010211000,[.raw 2 0x1f77d7f 23 0x1390205370a360a320a300a220221021f021604130f13]⟩,⟨2,0x289ef038b0b595de88570,0x1000010121100,[.raw 2 0x1ff775f 30 0x1390132012f06012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x9511a77325cd35cf5b68,0x1000010121110,[.raw 2 0x1ff7757 34 0x1390132012f0201081e396e383736012b02286c1d0a1c20180c120a110a0e01f017]⟩,⟨2,0x8405eb3a3ad169ddfad7c,0x1020010101100,[.raw 2 0x1ff775f 33 0x13901380136012d0209012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x6ad48675b626f5c18d3e,0x1021010100100,[.raw 2 0x1f777df 33 0x13901370136013501300a05391934052d012b02210c1f0c1d02120a1028031e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2370.length) := [(0x88d39315ea5eeb5b869f8,3,40),(0x1a358a32f815f0a701a9c,13,43),(0xe501d28b5db7ead61c784,14,14),(0x23198a5295839f87f2b94,14,19),(0x3c90aae54f51b43891b78,14,46),(0xbd8bb75c109eb77185a4,15,54),(0x1301df45443f9770a3559c,16,16),(0xd435ac62068741ad11b8,16,17),(0x15b8b60d7237f822a2fc0,16,18),(0x15c47294613cf28a02f6a,16,43),(0x7308f8cab046c902a553a,16,47),(0x18b0a4218dd37b9e6fbbc,18,32),(0x16d1465048fb3931b0c70,18,33),(0x1b39a468c05e2f6df8144,18,43),(0x785c90e4e76c1afee10fc,18,50),(0x2c47b9673007974893a8fe,18,52),(0x13046fa020938ed3599c4,19,19),(0x3550322eee3d039f1c0c,19,33),(0xb36aa9a93ab3c5407754,19,43),(0x41b99c477fb886831bd8e,19,52),(0xfe2d1c4e6daf0b453c196,20,39),(0x467d6a97a7178d9d9828,20,43),(0xdb4fe2d81a2c0fe7b1fca,20,55),(0x124f186a4873b0a6ea079e,21,57),(0xca3ee1cfeeef9d02a02a,22,43),(0xd808599d8432e4e57c868,22,46),(0xce32e768ce4bbdecc7fea,22,57),(0x6e19f0cf941ab64cb3944,24,39),(0x8f41eae7136dec23caf42,24,52),(0x5083cd9ff26e2bc861184,25,46),(0x633c5339600d872f5caa8,25,53),(0x36c80f2249c8d999f1076,26,53),(0x16506571ed43f913e147a6,27,55),(0x1b14df45c2f5042b1a0e0,27,56),(0xd9a2c0010778ab5e71f80,29,29),(0x650513e2ec105b12ccff4,29,30),(0x6348ce1bb1dc7d12492b0,29,32),(0x3b611b510bcb680117626,29,48),(0x1e0296e69c1a7ac61b153a,31,56),(0x4a872cfd5298cb43bcb24,32,47),(0x2705e6cced3553ce8042e,34,38),(0x547917d5942aca994416e,34,42),(0x13eb2080378a166694173,38,51),(0x387d96fbe81eab94333d,38,54),(0x9c39b8c350b14ba70360,38,57),(0x1a1cc7b70316cb2e220b,40,43),(0x28cd19bd3133d8689087c,41,51),(0x40f158cceb2233138f740,42,52),(0x2b785ccb4989c2a14aa44,42,53),(0xbaa94ce4076dc51e0382,42,54),(0x2b9116b4b2018d6f06364,42,57),(0x829f39fde1cf6922719d,43,52),(0x1645b11da5bbabbeae484,43,53),(0x1dd72008ef98bf07f8fa4,43,57),(0x7475cad1f5885209ff694,46,46)]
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
theorem conclusion : AffineWireTree.Solves t2370 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2370

namespace W113Vega13.C08.N2372
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2372
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2372.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x102d747b197d46de8,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,0x2496d78a0b651b688,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x5809aea5e8f23dc70,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0xa77b5d5c859e6e18,0x2101100111000,[.raw 2 0x375f57f 10 0x136020132012f012e06]⟩,⟨2,0x12c5fbd6ed6c39f08,0x100102111100,[.raw 2 0x37df55f 10 0x132012f012c06012e02]⟩,⟨2,0x3a076c208e6a57b40,0x1102111000,[.raw 2 0x3f5f57f 30 0x1330203f434192f152b01280a210a2001d21f141901dc1001f00e04bf15]⟩,⟨2,0x6dadeeb9f2c4b26a8,0x1101001210001,[.raw 2 0x177ddfd 27 0x1af341930082b032a01c82350120a10320e02ac0b02f713012702]⟩,⟨2,0xbad778631fbb75a0,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x2c534092b042a281f28160a15321202de0f0127020b04]⟩,⟨2,0x1fbd0135492fda21a,0x101211000,[.raw 2 0x3fddd7f 34 0x1350207b630262b022a01290a200a1d141c281a02fc160390100a0f039a0e088119]⟩,⟨2,0x6bf519f1e00ed646,0x102111000,[.raw 2 0x3fdf57f 27 0x13502012a0129022802261e210a1e1e1a0a140a13018e0e02ca15]⟩,⟨2,0x176336674937fdf50,0x1000102110000,[.raw 2 0x1fdf5ff 12 0x13402240401320209020306]⟩,⟨2,0x1beb50b8048f56d6c,0x110012000111,[.raw 2 0x35f7fd5 23 0x1320205360a3505340a2e022102180214021202111413]⟩,⟨2,0x4802a95535252b04,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012f020904]⟩,⟨2,0x2d6d8b1719952d6b8,0x1101100121000,[.raw 2 0x175f77f 27 0x136020f3523345a32192e1e2d022b14270e210c1d1a18040d4b17]⟩,⟨2,0x122979bcb1844f9a0,0x101210001,[.raw 2 0x3fdddfd 15 0x1935012b012a1907012d020b020906]⟩,⟨2,0x4811c1cf904f60c0,0x1110012000111,[.raw 2 0x15f7fd5 30 0x3f434192f152b01280a210a2001d21f141901dc1001f00e04bf15013302]⟩,⟨2,0x3596c8ba651fd10,0x1111010020111,[.raw 2 0x1577fd5 21 0x192d012b0c1d021a0a18020f0c0e320b1e11013502]⟩,⟨2,0x1962828801e8a1a70,0x110012001111,[.raw 2 0x35f7f55 40 0x13202030401af36039035079d3401e12f03902e172a022605bc2401e61d01e618141346110c8e19]⟩,⟨2,0x46226ed4b0f7c90,0x111012001111,[.raw 2 0x3577f55 12 0x13202090203060134022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2372.length) := [(0x736160c2a9f61160,1,33),(0x2c30c87315b0f7b8,1,38),(0xb89bce0443234f0,1,40),(0x675b16ba41950a360,3,13),(0x242fbe63154f9f130,3,26),(0x20c2ad22c18c8f560,3,40),(0xcd303e2a7cf7e30,3,41),(0xba4aceaf5c5ee2c0,9,40),(0x6a73ffe0898ba518,9,42),(0x258bf7addad873e10,13,13),(0x22fa08993a6dad50,13,43),(0xe2771dbc0e206af88,13,45),(0x44d2c3e83b6245a4,14,50),(0x1add7b61015a488c0,15,39),(0xb33eb1fecb7b1dad0,16,39),(0x11d27f3c6566899c0,16,43),(0x65551ce4063a6e838,16,54),(0x461fa8b605a8fec,17,43),(0xa5866f408e4de148,18,43),(0x19bf9b2b0495b0890,19,54),(0x3581475d140a048c,20,29),(0x1f72e20e036a629f40,20,39),(0x7f363cf32d085d8c,20,43),(0x47ce7ac36c5d23ff0,20,45),(0x2e5f6b2917769879c,21,29),(0x258bf7addad873e10,22,24),(0x68a7d73d12455bf0,22,26),(0xe25ad6b304d676a28,22,52),(0xaec0ca354ee0528c,23,43),(0x2bb238f41347c9bc0,23,44),(0x180aa76f97a514278,23,51),(0x7ea94d2471f5af4c8,23,52),(0x5d0214709c04e630,24,25),(0x11d5c644e598a16b0,24,30),(0xbc0c71f58c934e8b8,24,39),(0x7ac6168f88358f8,24,40),(0x3fcfc14bdb3f0640,24,41),(0x5d39e5befc3a5a38,24,45),(0x6dc2af3c39eb99e3a,24,53),(0x53a0690a9c0a41d80,25,29),(0x34bfce48047db3b0,25,51),(0x2782293caa1e96410,25,52),(0x6f750aa6b3c65950,26,26),(0x531e9c0fcf5e1cfc,26,43),(0xced7ca155d9f4a0dc,27,50),(0x1522c3a5aecc20a0,28,29),(0xa259fb5978ae6a2c,29,29),(0x3b612b293495e5334,29,32),(0xf1205a7b371653e,29,38),(0x344acc31ed2e0dce4,29,39),(0x29fd8e8aa43be202,29,41),(0x3f61f8ad4ebc3a0a,29,43),(0x6eca1ebd6d059e552,29,51),(0x4b9dd9c0312ac204,30,43),(0x119042f62ac3be355c,30,53),(0xf1801825516a3b590,30,54),(0x276b9d800b0edde4,31,43),(0x189bc8f53a519e7ed0,31,50),(0x2442dcea7b1522b78,32,54),(0x10c98579c9751cbfc,33,39),(0x634d696cc3d25a9c,33,43),(0x7fe6ae51836d05a9e,33,53),(0xd2ac576e53cbaf5dc,33,54),(0xb606ccb61b68772,40,43),(0x21a40597e197d3c8,40,50),(0x554f0c9a9b096c44,40,52),(0xd3be794be270f22,41,43),(0x2a8e125b9c6cbf98,41,45),(0x75d88a6b69157545,41,53),(0x32b2202d224d80c4,41,54),(0x19b221a41036f474,42,48),(0x135df92dd320c9564,42,52),(0xa377accf65652af05,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2372 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2372

namespace W113Vega13.C08.N2375
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2375
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2375.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x8dd94ce9ce364c20,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,0x414c62e3e0e4f250,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12f0201370136013006]⟩,⟨2,0x2a30e058c5425334,0x1101100111002,[.raw 2 0x175f57f 6 0x13802013602]⟩,⟨2,0x72715cbefdb6268,0x1001102110000,[.raw 2 0x1f5f5ff 23 0xa340a24011d011b0118011401120a0f01370135013206]⟩,⟨2,0x52012c60419c32b0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x2af04bf1a568b9d0,0x1101001210001,[.raw 2 0x177ddfd 27 0x1af341930082b032a01c82350120a10320e02ac0b02f713012702]⟩,⟨2,0x44eeebfbe0dbf7e4,0x1101210001,[.raw 2 0x3f5ddfd 13 0x1933012b012a1907012d020b04]⟩,⟨2,0x9da910980bf8084,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x71aef7e13781d68,0x111011000211,[.raw 2 0x3575ff5 10 0x1370136013006012f02]⟩,⟨2,0x19fbcbf865fb5934,0x1110012000111,[.raw 2 0x15f7fd5 29 0x3f435192f152b01280a210a200a1f141901dc1003b80e04bf15013302]⟩,⟨2,0x189e40dec3393e08,0x10110201110,[.raw 2 0x3dd7f57 27 0x1270201af341930082b032a01c82350120a10320e02ac0b02f713]⟩,⟨2,0xbc4f1eee10ebd4c,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117013302]⟩,⟨2,0x13f37694c3563418,0x110012001111,[.raw 2 0x35f7f55 23 0x13701350132060a340a24011d011b0118011401120a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2375.length) := [(0xbdb946ecc556e170,1,16),(0x6d74bc9c4a770be8,1,47),(0x6d74bc9c4a770be8,1,56),(0x1bdf05823d9bda808,11,16),(0x2f4b9f672b5eeff0,13,24),(0x46a5613d6b0b1b70,13,29),(0x9bba0cf76de6998,13,43),(0xad13717f672bdd9c,13,52),(0x129f5f624ea0437a8,13,53),(0x2246baf3e10f07de8,13,55),(0xe981925e7cb9b30,15,29),(0xf4bcbafa7c7ea368,15,53),(0xbbee9e2169e27538,16,24),(0x93708cab42288498,16,29),(0x10a4fc85c53a8bb8,16,43),(0x312dec85000ee3d08,16,45),(0x16640b57cda7d8e8,16,53),(0x250f5aae2835635c,16,55),(0x54eb22f000efe7c,18,43),(0xa4f5b2d63419c4,19,43),(0x42ce5636376d0090,20,24),(0xcd751d76d5d01928,20,34),(0x88613920be5b2a8,20,43),(0xb70caa5ed70f8ddc,20,51),(0x135a8c323b5272286,20,52),(0x14b4df9776be55378,20,55),(0x46c2492988334088,24,24),(0xc88623981b849290,24,29),(0x1d984c1a4437e18d8,24,34),(0x1759c1d63fac2b8,24,40),(0xeb2c061cb94e364,24,43),(0x15d90c38aa4be00f0,24,45),(0x9d60619a84f569fe,24,52),(0x228bde2f8b9b44600,24,53),(0x457a6b3b34da0a30,24,55),(0x2464287f1c16bac,26,43),(0x15e425b8dbb168c8,26,46),(0x90fb6a12abcf9ef0,26,52),(0x11ad6289aff0fb90,27,27),(0x81c3da6e93515208,29,29),(0x2ac65ff1f4cbd2d18,29,34),(0x28b6673d3f35378,29,43),(0x632336e8eb1e2f8,29,44),(0x157b684b0d495fc40,29,45),(0x5a4222b6ce2366be,29,52),(0x19a0df15950214c1c,29,53),(0xaeede917c82d45a4,30,53),(0x1bb157175371b860,33,34),(0xf40c3f3f36fd266c,33,53),(0xbace0eb1fd615c0,34,38),(0x1b4d442b388443dc,34,47),(0x1b8444ecf7a9590ac,35,46),(0xd9fc193db9e00d8,40,55),(0x137fbb59b2c0ffd0,41,53),(0x77c795132e98646,42,48),(0x3e52f43cf8142a52,43,46),(0x205c6af9910e90f8,43,47),(0xf954508f17dab52,43,53),(0x1c77e046b25e174,43,55),(0x3f1b1b6d82812067,43,56),(0x108869ac3fcf8597c,44,46),(0x26a93b30dc39ead16,44,47),(0x598bedb075b7abbc5,44,56),(0x259ff46d34503335a,45,46),(0x290a6748c27aac231,45,56),(0x91ef1d66969872f4,46,48),(0x2d598d055792d6ae4,46,50),(0x1c964539e8b691818,46,51),(0x124e83496f73fc0de,46,52),(0x29c41575a9446f214,47,55),(0x4105aac44cbe49f23,50,56),(0xc388deb484901aeb,51,52),(0x2b31288090d24a403,52,52),(0x1f8d0d9611db8c121,52,55),(0x241985717f309b01c,52,56),(0x15d4e9357814aaa2e,53,53),(0x7aba231277bdb45b,55,56)]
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
theorem conclusion : AffineWireTree.Solves t2375 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2375

namespace W113Vega13.C08.N2376
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2376
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2376.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x3434900de35646d422,0x1100100111200,[.raw 2 0x17df57f 39 0x12f020b040eba380ea133482b02261e210a1c06821b1e1a0a1705e4161e1505d00e140d1dbf1b]⟩,⟨2,0x733e9f163f8d699630,0x1101100111200,[.raw 2 0x175f57f 10 0x1370130012f06013602]⟩,⟨2,0x9b23e257cd5552a8de,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12f021e381e3705320530192c012b3223021c161b021a0c0e5a17]⟩,⟨2,0xe68e478ca7180e4e4,0x1101210001,[.raw 2 0x3f5ddfd 13 0x1933012b012a1907012d020b04]⟩,⟨2,0xd06d40d95f6e1a4f20,0x1101211001,[.raw 2 0x3f5dd7d 49 0x9c933202b112a0a2101a01f0a1c0a1a0a1701a01601a01209e2152838053728340a30022b0a2346222610120e3c0b5515]⟩,⟨2,0x577de6b0a0fbf7b594,0x1010012000111,[.raw 2 0x1df7fd5 33 0x2933802c53602c52f02ac2e0b2b01280a210a196e12781001820e04f117012c02]⟩,⟨2,0x3a846071ea7b2883a8,0x1110012000111,[.raw 2 0x15f7fd5 32 0x3f438192f152b01280a210a200a1f141901c81201dc1001f00e04bf17013302]⟩,⟨2,0x65fba0e62abf10edca,0x1101001210001,[.raw 2 0x177ddfd 27 0x1af341930082b032a01c82350120a10320e02ac0b02f713012702]⟩,⟨2,0x4c297b378e5bb671a2,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xdab17076412cec906,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117013302]⟩,⟨2,0x955122ef4d06bd6b30,0x10012001111,[.raw 2 0x3df7f55 46 0x4d8380293370293350b2b01280a21781f0a1a7816781204d8150a3405300a24021d021802120210020e0a0b0f13]⟩,⟨2,0xe3a9707e80cfe63e4,0x110012000111,[.raw 2 0x35f7fd5 27 0x132020a3719350a34052f0f2e041d041802140412041102102317]⟩,⟨2,0x71098788c8e7a0fd6c,0x1001002110001,[.raw 2 0x1f7f5fd 40 0x643602c534092b042a28160a155a1203c20f0a3805370535052c041f021d021802100a0c0a0b0f15]⟩,⟨2,0xb388bcde34cdb0296,0x1001002111001,[.raw 2 0x1f7f57d 48 0x2ac3802933702933502ac340b2b01280a210a1a781601f01204d8150a3805300a24021f021d02180210020e0a0b0f13]⟩,⟨2,0x3b3529c888faf622ce,0x1101002110001,[.raw 2 0x177f5fd 48 0x1af341930082b032a01c82350120a10320e02ac0b02f7132338143723350a2f0f2e0e1f081d08180414021104103717]⟩,⟨2,0x32f3be51b7042f28ac,0x111011020011,[.raw 2 0x3575ff5 37 0x3a93801af37058a2c152b01287d2704a622321f0a1d641b0a19281602de0d079d1b012f02]⟩,⟨2,0x26a40949ff0a8806e0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x13452d98e74da791fa,0x10110200110,[.raw 2 0x3dd7fd7 49 0x4b381935012b012a32240196220a1d0a1b0a180a140a10641701963764355f343232022b6e233e120211020d5a0b01cd15]⟩,⟨2,0x1113a42ee2673197aa,0x10110201110,[.raw 2 0x3dd7f57 27 0x1270201af341930082b032a01c82350120a10320e02ac0b02f713]⟩,⟨2,0x155a7dabdc20773586,0x110011000211,[.raw 2 0x35f5ff5 8 0x13202012f020904]⟩,⟨2,0xa6b93d9916efa44fb0,0x110101020011,[.raw 2 0x35ddff5 48 0x19638062b01290a213c1d3c123c1001af0f01963802ac37019635019634062b012602ac230a1a01b41802ac0b03db15]⟩,⟨2,0x2d0526b83e84e55d70,0x110101021011,[.raw 2 0x35ddf75 50 0x19373235142e052d012b0a21021f0c1d02120a10020d280b37192838053728340a30022b0a23462222180410120e3c0b5517]⟩,⟨2,0xa8a069a49a73888d0c,0x121001010011,[.raw 2 0x377ddf5 28 0x323864372d353234052c022b6e2302213e1d020d5a0b01a017013102]⟩,⟨2,0x500341b3d75a8916b8,0x1020110101100,[.raw 2 0x1fd775f 28 0x13102323864372d353234052c022b6e2302213e1d020d5a0b01a017]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2376.length) := [(0xc94e8a81099593df6,3,40),(0x1b79644ab17f319ed4,11,42),(0x8c02e5618a326cefe8,13,31),(0x266b1e0c2379aa25da,13,43),(0x236b8299d20db7b2fce,13,55),(0x5618613445204d08f0,14,18),(0x1571fc7d3a752dc6f0,14,43),(0xa3533a0f987825ee5e,14,46),(0x17989a03595166638f4,16,16),(0x1ba83da3996db6dfe0,16,22),(0x11635c8b5ee0d272c4,16,33),(0x2af93a1da720046e34,16,43),(0x52847ea742371ea91c,16,56),(0x2ff673ee85c77451f0,17,24),(0x141c76a2f694aee77c,18,43),(0x353e35b9d19a1f8c3a,18,52),(0x1194a50120d240c59c,19,43),(0x49b323ee7757c3b4374,19,52),(0x1505bdc449572e1e8,20,22),(0x2c54f9ad2dd9791f920,20,34),(0xbe362b0fb8b576e22,20,43),(0xe389bc6020ede16656,20,53),(0x1b3117d183e863e6dac,20,56),(0x9b2b510c5deee9a186,21,46),(0x216e7867d6d671060c,22,24),(0x1deeff1b046235b695a,22,46),(0x15ed63e8527cd57f0e,23,43),(0x9f7e31bd4cabc73ef4,23,56),(0x44a25272bbc3f096e8,24,24),(0x184c3dc0ca3ca5eb5f0,24,35),(0x479ef9b0fef5bbf9b0,24,44),(0xd8a652e6375e2b9ea6,24,52),(0xb1748efe514c1e9672,24,56),(0x2fd4a63313cbad6bc,25,29),(0x7f615bcc498a75e5ae,25,46),(0x78d842b4e0e9f5ba3c,25,55),(0x5b4fc4112cc11c87ca,26,55),(0x86ca4a712cad4fc16c,27,48),(0x2fd4a63313cbad6bc,28,29),(0x162da762fef2522c358,29,29),(0x1b985da6bdb7dfce27c,29,30),(0x8694308a5a2746524c,29,35),(0xa026578efb2d655272,29,52),(0xcffc58339f6636f11a,29,53),(0x84f584e234fec10150,31,31),(0xdd9c969a5b2c062c,31,43),(0x1a8fb4a31dad19431da,31,56),(0x7a839f2c4ca565dcc0,32,36),(0x46c63ea98c516be9e,33,43),(0x3df3b83b603b34fdf8,34,41),(0x170c5248052d9327aa,34,42),(0x2b649c70ab16caa9f,38,55),(0x1c210801ce1d346f6,40,43),(0xcbcef946dc10bca2b,40,46),(0xe41871166d8d59086,40,51),(0x5528fb85c7d3e800a4,40,53),(0x47fa317a76678ca2f,41,53),(0x18535ecd1b422a305b,41,55),(0x4b25104e5f0572e303,42,46),(0x3881607b580ec61ff,42,52),(0x122ee01c7fa8795c1,42,53),(0x12a1c9592229416465,42,56),(0x18a332bf7c90c0462,43,43)]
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
theorem conclusion : AffineWireTree.Solves t2376 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2376

namespace W113Vega13.C08.N2378
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2378
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2378.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x79101202ff1e32120,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,0x13d25b7a62f025170,0x1101100111200,[.raw 2 0x175f57f 10 0x12f020b020906013602]⟩,⟨2,0x14e69b6a10ee924f0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020132020904]⟩,⟨2,0x471390d23dd63b160,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x2326571abcc9ebf00,0x1001102110000,[.raw 2 0x1f5f5ff 27 0xf370a34052f052e041d0418021404120210040e19150132020304]⟩,⟨2,0x37fa4b84bc5d67310,0x1101210001,[.raw 2 0x3f5ddfd 13 0x1933012b012a1907012d020b04]⟩,⟨2,0xcc897c9c91ddd410,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1489466802de99520,0x1101001210001,[.raw 2 0x177ddfd 27 0x1af341930082b032a01c82350120a10320e02ac0b02f713012702]⟩,⟨2,0x15c0b8134cbb759f0,0x1110012000111,[.raw 2 0x15f7fd5 29 0x3f435192f152b01280a210a200a1f141901dc1003b80e04bf15013302]⟩,⟨2,0xbc1709bc857de910,0x1110010201111,[.raw 2 0x15f7f55 29 0x32b642302200c1f021a0c160c122a10140e020d280369170137020904]⟩,⟨2,0xb49622cc580a61c0,0x110012001111,[.raw 2 0x35f7f55 27 0x1320203040f370a34052f052e041d0418021404120210040e1915]⟩,⟨2,0x8c6d4e8d74e983c0,0x10110201110,[.raw 2 0x3dd7f57 27 0x1270201af341930082b032a01c82350120a10320e02ac0b02f713]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2378.length) := [(0xfedb756520aa4f940,1,16),(0x5e673281bc7c5afc0,1,18),(0x7ba8a2df34d7abc40,1,20),(0x492398e9ace449f40,1,56),(0x304e6bb179b13881c0,3,13),(0x2a89dd980e5aee880,3,26),(0xa937d131a6de01900,3,33),(0x23519f7cbab0b58f0,3,38),(0x4ff1cb6395f36d5c0,9,22),(0x79c99836c21eb3e0,9,42),(0x11636efee88a33e5a0,11,16),(0x31b45d811598c6580,13,24),(0x49baa18963f136d60,13,29),(0x513fe5dacc64f2530,13,52),(0xbf9b37699963b560,15,29),(0x41996942f5e951e80,15,53),(0xbb46b276db1b72480,16,24),(0x7978c160302a6b800,16,29),(0x300f7393521ed9240,16,39),(0xe4067d2a2a943922,16,43),(0x1f168012870ae0ca50,16,45),(0x2f1e709915f32de4,18,43),(0x518de8205c5f75a0,19,43),(0x5371a6e7498de4780,20,24),(0x3aff0bea44cee8240,20,34),(0x7ddbb21975be091c,20,43),(0x1037784534cb206340,20,51),(0x9b4a8d9c1388a9780,20,52),(0x8ed6970e7690b880,22,24),(0x3584471f4bff36ea0,24,29),(0x19ac33a980ab3160,24,40),(0x13474db5ee038840,24,41),(0x19257192822af7e26,24,43),(0xca7a12f96386b19a0,24,44),(0xc1199435e231c4230,24,45),(0xf8ac0df5544617e60,24,52),(0x6a3802752015fdfd0,24,53),(0x69b679fbcef4cf0e0,25,52),(0x3ab21a22b40b86e00,27,55),(0x3584471f4bff36ea0,29,29),(0x15f483a71f48b7b1e0,29,34),(0x683148557bad270,29,40),(0xa820be3c6bca6476,29,43),(0xacbfedaa4380fcbc0,29,44),(0xd6358a042c3a7cf50,29,45),(0xc7647ed960d487640,29,52),(0x8c785dac996849690,29,53),(0x21e35a621a31ac280,30,53),(0xb8ae07d4e58e55890,30,55),(0x40fd18cd27bf561c0,31,31),(0x16cc378a29fd7933f0,31,55),(0x352bbcc12b1539e80,33,34),(0x46d6a953da12c0600,33,53),(0x14637a081717dd680,34,38),(0x1c061b65a58e776880,35,46),(0x41405fd9e918a1e2,36,43),(0x7817f929d47689c,43,43),(0x328ab715ed64b3b01,43,46),(0x7eb77579f114fb51,43,47),(0x21ec4dd347c7c4c19,43,53),(0x2ca2baa042933868,43,55),(0x2b760593d0b7a9e35,43,56),(0x183c2d96e2d58d3558,44,46),(0x17064615842c325478,44,47),(0x1c35c461d8d4500a8,44,53),(0x3af3c0696429e1fb50,44,56),(0x1f99cf1d979eb0acd0,45,46),(0x27dbbf9bff93cf4f08,45,56),(0x20b2ea72b1dc559560,46,50),(0x8178858b364951da8,46,52),(0x49b1cdf89ce45bf70,46,54),(0x8e36d161a450c2320,48,55),(0x1d28cb92c6527ae88,48,56),(0x3628d744678b9e7e20,50,56),(0x216a142ae6f63761d8,52,52),(0x1fa32e293ad8eb92b8,52,56),(0xa704a63f9c6eb6660,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2378 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2378

namespace W113Vega13.C08.N2379
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2379
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2379.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x56b5a9458a5c4626ce60,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013202]⟩,⟨2,0x277551b08a529bd9d19c,0x1000100111200,[.raw 2 0x1fdf57f 31 0x12f02029338323202ac2c0b2b01260a1d781b0a1a7816780e04a60b04f117]⟩,⟨2,0x18c37e6a8efa83f21d50,0x101101210000,[.raw 2 0x375ddff 23 0x1300202932d082b032a281f28160a1528120a1002ac11]⟩,⟨2,0x330d211a0f1b76def780,0x1101211001,[.raw 2 0x3f5dd7d 56 0x9c933202b112a0a2101a01f0a1c0a1a0a1701a01601a01209e215733873340a30052b142301dc22021d021a6610020f340e01d20b01f519]⟩,⟨2,0x2d2763456cbf16109b2e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1358609a5c240981fa48,0x1110012000111,[.raw 2 0x15f7fd5 32 0x3f438192f152b01280a210a200a1f141901c81201dc1001f00e04bf17013302]⟩,⟨2,0x622d3365e60e13e64f8,0x1010012000111,[.raw 2 0x1df7fd5 33 0x2933802c53602c52f02ac2e0b2b01280a210a196e12781001820e04f117012c02]⟩,⟨2,0x22e926dc761969b92352,0x10012000111,[.raw 2 0x3df7fd5 8 0x13602012c020c04]⟩,⟨2,0x35c90d52903aadd5c4de,0x10012001111,[.raw 2 0x3df7f55 41 0x4d8380b2b01280a21781f0a1a7816781204a60304d81305370534021d021802120210020e0a0b0a11]⟩,⟨2,0x1c2e83549ff17b2c2bf6,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x1496877d0a0739933a38,0x1101001210001,[.raw 2 0x177ddfd 27 0x1af341930082b032a01c82350120a10320e02ac0b02f713012702]⟩,⟨2,0xacd4cc5cb3f0a4c088e,0x110010200110,[.raw 2 0x35f7fd7 36 0x1380222020b0602c53302c52f02c52e092b042a5a215a17281632153214028e1207e817]⟩,⟨2,0xf03ed60ed232ad3d9fc,0x111011020011,[.raw 2 0x3575ff5 29 0x19381e2c012b1422041f061d021b02180816100d1e0b14073219012f02]⟩,⟨2,0x10007ac90ece5b0ba0fe,0x1001010120100,[.raw 2 0x1f777df 48 0x323832340530022b6422021a2818020f160e5a0b69151935142e052d012b0a21021f0c1d02120a10020d280b32033719]⟩,⟨2,0x34fc5ec341e8360bbae,0x1101010120100,[.raw 2 0x17777df 47 0x323832340530022b6422021a2818020f160e02ac0b691519350f2f192e0f2d012b0421061f0e1d0214021028032d17]⟩,⟨2,0x48204c38265ecd24619a,0x110101020011,[.raw 2 0x35ddff5 47 0xf380a370532052e012b04210c1d08120c10020d2815019638019634062b01260a1a78183c1604d80b02ac0302c513]⟩,⟨2,0x41080dc37715949113a2,0x1020110101100,[.raw 2 0x1fd775f 32 0x131024b384b34032b0a230220421d021a1e16020e020d02ac0b01a00301a519]⟩,⟨2,0x1b77f9dcf453237070e,0x1120110101100,[.raw 2 0x17d775f 25 0x131020b04323832340533022b0221281d1616020d5a036913]⟩,⟨2,0x17fa8e33d7bbd0c28ec6,0x1101002110001,[.raw 2 0x177f5fd 48 0x1af341930082b032a01c82350120a10320e02ac0b02f71323380f350a2f0f2e0e1f081d081804140211041028033717]⟩,⟨2,0x792eed59687cdc90b68,0x1101002111001,[.raw 2 0x177f57d 42 0x2d34022b6e232a120211140e020d5a0b01c803019b130a380537052f052e021f021d021b021802100f13]⟩,⟨2,0x391c5ed7393ba250879e,0x121001010011,[.raw 2 0x377ddf5 32 0x4b384b34032b0a230220421d021a1e16020e020d02ac0b01a00301a519013102]⟩,⟨2,0x7acf3ba5374a6359668,0x110011020011,[.raw 2 0x35f5ff5 23 0x14381435012b2822081f021e120d280b2d11012f020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2379.length) := [(0x9e8bb1b1da014d14420c,3,33),(0xb65020c4f9ccf9a4a72,3,38),(0x2ddf89dc74ae84ff4022,3,41),(0x6c6181503f97dfe1220,11,19),(0x43063b15cf3a7bf45f46,11,42),(0x5c245d3f1f16ab64b90,13,43),(0x189700ec7c3fcf7560d4,14,14),(0x2aa79b260e27d819278c,14,19),(0x2a207b667313e45dcd4c,14,26),(0x2f789c4ec55d6115321a,14,46),(0x73e4bfc0856d9a1ae198,16,16),(0xc6affdd6d5da054acc4,16,43),(0x35bb7d0095b748db855e,16,47),(0x12cc3799eb087a84fb20,17,24),(0x63ae211ecc2d1e05dc,17,43),(0x3bd4439cad9c45c84f6,18,43),(0xa3ce81c225c971d5f400,18,44),(0x57d8faa469308299674,18,48),(0x120b616c0e6b32090570e,18,52),(0x4101f715d1612e8697a4,18,56),(0x239b5dcdc36a8f19514,19,43),(0x34f94f50ff3de7764ae2,19,52),(0x22659d4a83da61b48c0bc,20,34),(0x19f8cebd5f0515b5414,20,43),(0x7e037f638e072f670876,20,44),(0x5f1d1e29000d513cda8,20,53),(0x137dd98918e96a48b739c,20,56),(0x63accbb6a0a7f29b32f0,22,24),(0x15ad19dcd984c6603a0,22,26),(0x12be85ef91ef40a2e3256,22,46),(0x7d31bb6d72eac37abd38,23,34),(0x1b97e736dcdf8b33d9c0,24,24),(0x16c9baf6c72b9e9988c4,24,35),(0x5fa9afb50c4ca2009bc,24,43),(0xaf14f8011c9e958e14ea,24,44),(0x1192843e92cc1bd99ff8c,24,52),(0xa3754212e25d08791afc,24,56),(0x626e486de589e94ae68,25,29),(0x337095551e6e079686b6,25,46),(0xc21bdfd6e9842f9069e,26,43),(0x93362b7dfa99c85ddcc,27,43),(0x1141fa61ca7573975c6d0,27,56),(0x626e486de589e94ae68,28,29),(0x1a6dc287aacbffe4b4,28,31),(0x96e98572054f82a9c8c0,29,29),(0x3848b7393c170111b6cc,29,30),(0x45fad31f0684943da0c,29,33),(0x9e6a81dd11198c18459c,29,35),(0xbda4db43d15222fe4d28,29,52),(0x6fd4a9367a175a6ec8a4,29,53),(0x33d732cb85546fc7aa40,31,31),(0x89a72a3fa50ec7c81fa,31,40),(0x35141e77fd9ee5f25542,31,53),(0x15b88caefa9873489e86,31,56),(0xb8a1d2bbf714082e5fe8,32,36),(0xad68cee6cc263301d0,34,40),(0x5b28cef2b053d088b16,34,41),(0x12a12925f26964c5b99a,34,42),(0xe870226b22c12782bb2,35,46),(0x16f8b95d447e46442c5,40,43),(0x524dbbbb63e33f573df,40,46),(0x54c2188198630bf077d,40,55),(0xf67fb592b8c0f4b8ba0,42,46),(0x15556ec48a8b8974b0d4,42,55),(0x55bd359e5ef611245ed,43,44),(0x174f27b56c757084786d,46,52),(0x1a70132b0f438f055b54,47,47),(0x356a3c397e9b3c4e220b,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2379 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2379

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve2379 : AffineWireTree.Solves t2379 goal := N2379.conclusion
theorem solve2378 : AffineWireTree.Solves t2378 goal := N2378.conclusion
theorem solve2377 : AffineWireTree.Solves t2377 goal := AffineWireTree.combine t2377 l2377 goal solve2378 solve2379
theorem solve2376 : AffineWireTree.Solves t2376 goal := N2376.conclusion
theorem solve2375 : AffineWireTree.Solves t2375 goal := N2375.conclusion
theorem solve2374 : AffineWireTree.Solves t2374 goal := AffineWireTree.combine t2374 l2374 goal solve2375 solve2376
theorem solve2373 : AffineWireTree.Solves t2373 goal := AffineWireTree.combine t2373 l2373 goal solve2374 solve2377
theorem solve2372 : AffineWireTree.Solves t2372 goal := N2372.conclusion
theorem solve2371 : AffineWireTree.Solves t2371 goal := AffineWireTree.combine t2371 l2371 goal solve2372 solve2373
theorem solve2370 : AffineWireTree.Solves t2370 goal := N2370.conclusion
theorem solve2369 : AffineWireTree.Solves t2369 goal := N2369.conclusion
theorem solve2368 : AffineWireTree.Solves t2368 goal := N2368.conclusion
theorem solve2367 : AffineWireTree.Solves t2367 goal := AffineWireTree.combine t2367 l2367 goal solve2368 solve2369
theorem solve2366 : AffineWireTree.Solves t2366 goal := AffineWireTree.combine t2366 l2366 goal solve2367 solve2370
theorem solve2365 : AffineWireTree.Solves t2365 goal := N2365.conclusion
theorem solve2364 : AffineWireTree.Solves t2364 goal := AffineWireTree.combine t2364 l2364 goal solve2365 solve2366
theorem solve2363 : AffineWireTree.Solves t2363 goal := N2363.conclusion
theorem solve2362 : AffineWireTree.Solves t2362 goal := AffineWireTree.combine t2362 l2362 goal solve2363 solve2364
theorem solve2361 : AffineWireTree.Solves t2361 goal := N2361.conclusion
theorem solve2360 : AffineWireTree.Solves t2360 goal := AffineWireTree.combine t2360 l2360 goal solve2361 solve2362
theorem solve2359 : AffineWireTree.Solves t2359 goal := AffineWireTree.combine t2359 l2359 goal solve2360 solve2371
theorem solve2358 : AffineWireTree.Solves t2358 goal := N2358.conclusion
theorem solve2357 : AffineWireTree.Solves t2357 goal := N2357.conclusion
theorem solve2356 : AffineWireTree.Solves t2356 goal := N2356.conclusion
theorem solve2355 : AffineWireTree.Solves t2355 goal := AffineWireTree.combine t2355 l2355 goal solve2356 solve2357
theorem solve2354 : AffineWireTree.Solves t2354 goal := AffineWireTree.combine t2354 l2354 goal solve2355 solve2358
theorem solve2353 : AffineWireTree.Solves t2353 goal := N2353.conclusion
theorem solve2352 : AffineWireTree.Solves t2352 goal := AffineWireTree.combine t2352 l2352 goal solve2353 solve2354
theorem solve2351 : AffineWireTree.Solves t2351 goal := N2351.conclusion
theorem solve2350 : AffineWireTree.Solves t2350 goal := AffineWireTree.combine t2350 l2350 goal solve2351 solve2352
theorem solve2349 : AffineWireTree.Solves t2349 goal := N2349.conclusion
theorem solve2348 : AffineWireTree.Solves t2348 goal := AffineWireTree.combine t2348 l2348 goal solve2349 solve2350
theorem solve2347 : AffineWireTree.Solves t2347 goal := N2347.conclusion
theorem solve2346 : AffineWireTree.Solves t2346 goal := N2346.conclusion
theorem solve2345 : AffineWireTree.Solves t2345 goal := AffineWireTree.combine t2345 l2345 goal solve2346 solve2347
theorem solve2344 : AffineWireTree.Solves t2344 goal := N2344.conclusion
theorem solve2343 : AffineWireTree.Solves t2343 goal := N2343.conclusion
theorem solve2342 : AffineWireTree.Solves t2342 goal := N2342.conclusion
theorem solve2341 : AffineWireTree.Solves t2341 goal := AffineWireTree.combine t2341 l2341 goal solve2342 solve2343
theorem solve2340 : AffineWireTree.Solves t2340 goal := AffineWireTree.combine t2340 l2340 goal solve2341 solve2344
theorem solve2339 : AffineWireTree.Solves t2339 goal := AffineWireTree.combine t2339 l2339 goal solve2340 solve2345
theorem solve2338 : AffineWireTree.Solves t2338 goal := N2338.conclusion
theorem solve2337 : AffineWireTree.Solves t2337 goal := AffineWireTree.combine t2337 l2337 goal solve2338 solve2339
theorem solve2336 : AffineWireTree.Solves t2336 goal := AffineWireTree.combine t2336 l2336 goal solve2337 solve2348
theorem solve2335 : AffineWireTree.Solves t2335 goal := N2335.conclusion
theorem solve2334 : AffineWireTree.Solves t2334 goal := N2334.conclusion
theorem solve2333 : AffineWireTree.Solves t2333 goal := AffineWireTree.combine t2333 l2333 goal solve2334 solve2335
theorem solve2332 : AffineWireTree.Solves t2332 goal := N2332.conclusion
theorem solve2331 : AffineWireTree.Solves t2331 goal := AffineWireTree.combine t2331 l2331 goal solve2332 solve2333
theorem solve2330 : AffineWireTree.Solves t2330 goal := AffineWireTree.combine t2330 l2330 goal solve2331 solve2336
theorem solve2329 : AffineWireTree.Solves t2329 goal := N2329.conclusion
theorem solve2328 : AffineWireTree.Solves t2328 goal := N2328.conclusion
theorem solve2327 : AffineWireTree.Solves t2327 goal := AffineWireTree.combine t2327 l2327 goal solve2328 solve2329
theorem solve2326 : AffineWireTree.Solves t2326 goal := AffineWireTree.combine t2326 l2326 goal solve2327 solve2330
theorem solve2325 : AffineWireTree.Solves t2325 goal := N2325.conclusion
theorem solve2324 : AffineWireTree.Solves t2324 goal := N2324.conclusion
theorem solve2323 : AffineWireTree.Solves t2323 goal := AffineWireTree.combine t2323 l2323 goal solve2324 solve2325
theorem solve2322 : AffineWireTree.Solves t2322 goal := AffineWireTree.combine t2322 l2322 goal solve2323 solve2326
theorem solve2321 : AffineWireTree.Solves t2321 goal := N2321.conclusion
theorem solve2320 : AffineWireTree.Solves t2320 goal := AffineWireTree.combine t2320 l2320 goal solve2321 solve2322
theorem solve2319 : AffineWireTree.Solves t2319 goal := AffineWireTree.combine t2319 l2319 goal solve2320 solve2359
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
    have v1212 : Valid t1212 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 5255 (by decide))
    have e1212 : evalLinear l1212 x = signedMass w 5294 := eval_mask w 5294 l1212 (by decide +kernel)
    have v1213 : Valid t1213 x := by
      refine push_valid 38 t1212 ⟨l1212, false⟩ x v1212 ?_
      change 0 ≤ evalLinear l1212 x
      rw [e1212]
      exact hpos 5294 (by decide)
    have e1213 : evalLinear l1213 x = signedMass w 2364 := eval_mask w 2364 l1213 (by decide +kernel)
    have v2139 : Valid t2139 x := by
      refine push_valid 38 t1213 ⟨negLinear l1213, true⟩ x v1213 ?_
      change 0 < evalLinear (negLinear l1213) x
      rw [evalLinear_neg, e1213]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e2139 : evalLinear l2139 x = signedMass w 4412 := eval_mask w 4412 l2139 (by decide +kernel)
    have v2140 : Valid t2140 x := by
      refine push_valid 38 t2139 ⟨l2139, false⟩ x v2139 ?_
      change 0 ≤ evalLinear l2139 x
      rw [e2139]
      exact hpos 4412 (by decide)
    have e2140 : evalLinear l2140 x = signedMass w 5263 := eval_mask w 5263 l2140 (by decide +kernel)
    have v2232 : Valid t2232 x := by
      refine push_valid 38 t2140 ⟨negLinear l2140, true⟩ x v2140 ?_
      change 0 < evalLinear (negLinear l2140) x
      rw [evalLinear_neg, e2140]
      exact neg_pos.mpr (hneg 5263 (by decide))
    have e2232 : evalLinear l2232 x = signedMass w 2643 := eval_mask w 2643 l2232 (by decide +kernel)
    have v2236 : Valid t2236 x := by
      refine push_valid 38 t2232 ⟨negLinear l2232, true⟩ x v2232 ?_
      change 0 < evalLinear (negLinear l2232) x
      rw [evalLinear_neg, e2232]
      exact neg_pos.mpr (hneg 2643 (by decide))
    have e2236 : evalLinear l2236 x = signedMass w 3271 := eval_mask w 3271 l2236 (by decide +kernel)
    have v2237 : Valid t2237 x := by
      refine push_valid 38 t2236 ⟨l2236, false⟩ x v2236 ?_
      change 0 ≤ evalLinear l2236 x
      rw [e2236]
      exact hpos 3271 (by decide)
    have e2237 : evalLinear l2237 x = signedMass w 7303 := eval_mask w 7303 l2237 (by decide +kernel)
    have v2319 : Valid t2319 x := by
      refine push_valid 38 t2237 ⟨negLinear l2237, true⟩ x v2237 ?_
      change 0 < evalLinear (negLinear l2237) x
      rw [evalLinear_neg, e2237]
      exact neg_pos.mpr (hneg 7303 (by decide))
    exact solve2319 x (fun j => hw.nonneg _) (weights_mass w hw) v2319
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
