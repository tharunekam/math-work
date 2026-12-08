import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1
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
def t11714 := AffineClosure.negative t8832 l8832
def l11714 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t12104 := AffineClosure.negative t11714 l11714
def l12104 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t15748 := AffineClosure.negative t12104 l12104
def l15748 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t17512 := AffineClosure.negative t15748 l15748
def l17512 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t17513 := AffineClosure.positive t17512 l17512
def l17513 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t17514 := AffineClosure.positive t17513 l17513
def l17514 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t17515 := AffineClosure.positive t17514 l17514
def l17515 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t17516 := AffineClosure.positive t17515 l17515
def l17516 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t17517 := AffineClosure.positive t17516 l17516
def l17517 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t17518 := AffineClosure.positive t17517 l17517
def l17518 : Linear 13 := ![1,1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t17519 := AffineClosure.positive t17518 l17518
def l17519 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t17520 := AffineClosure.positive t17519 l17519
def l17520 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t17521 := AffineClosure.positive t17520 l17520
def t17522 := AffineClosure.negative t17520 l17520
def l17522 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t17523 := AffineClosure.positive t17522 l17522
def t17524 := AffineClosure.negative t17522 l17522
def t17525 := AffineClosure.negative t17519 l17519
def l17525 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t17526 := AffineClosure.positive t17525 l17525
def t17527 := AffineClosure.negative t17525 l17525
def l17527 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t17528 := AffineClosure.positive t17527 l17527
def l17528 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t17529 := AffineClosure.positive t17528 l17528
def l17529 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t17530 := AffineClosure.positive t17529 l17529
def t17531 := AffineClosure.negative t17529 l17529
def t17532 := AffineClosure.negative t17528 l17528
def t17533 := AffineClosure.negative t17527 l17527
def l17533 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t17534 := AffineClosure.positive t17533 l17533
def l17534 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t17535 := AffineClosure.positive t17534 l17534
def t17536 := AffineClosure.negative t17534 l17534
def l17536 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t17537 := AffineClosure.positive t17536 l17536
def t17538 := AffineClosure.negative t17536 l17536
def t17539 := AffineClosure.negative t17533 l17533
def l17539 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t17540 := AffineClosure.positive t17539 l17539
def t17541 := AffineClosure.negative t17539 l17539
def t17542 := AffineClosure.negative t17518 l17518
def l17542 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t17543 := AffineClosure.positive t17542 l17542
def t17544 := AffineClosure.negative t17542 l17542
def t17545 := AffineClosure.negative t17517 l17517
def l17545 : Linear 13 := ![-1,-1,-1,-1,1,1,1,1,-1,1,-1,1,1]
def t17546 := AffineClosure.positive t17545 l17545
def l17546 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t17547 := AffineClosure.positive t17546 l17546
def t17548 := AffineClosure.negative t17546 l17546
def l17548 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t17549 := AffineClosure.positive t17548 l17548
def l17549 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t17550 := AffineClosure.positive t17549 l17549
def t17551 := AffineClosure.negative t17549 l17549
def t17552 := AffineClosure.negative t17548 l17548
def t17553 := AffineClosure.negative t17545 l17545
def l17553 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t17554 := AffineClosure.positive t17553 l17553
def t17555 := AffineClosure.negative t17553 l17553
def t17556 := AffineClosure.negative t17516 l17516
def l17556 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t17557 := AffineClosure.positive t17556 l17556
def l17557 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17558 := AffineClosure.positive t17557 l17557
def t17559 := AffineClosure.negative t17557 l17557
def l17559 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t17560 := AffineClosure.positive t17559 l17559
def t17561 := AffineClosure.negative t17559 l17559
def l17561 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t17562 := AffineClosure.positive t17561 l17561
def l17562 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t17563 := AffineClosure.positive t17562 l17562
def l17563 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t17564 := AffineClosure.positive t17563 l17563
def t17565 := AffineClosure.negative t17563 l17563
def t17566 := AffineClosure.negative t17562 l17562
def t17567 := AffineClosure.negative t17561 l17561
def t17568 := AffineClosure.negative t17556 l17556
def t17569 := AffineClosure.negative t17515 l17515
def l17569 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t17570 := AffineClosure.positive t17569 l17569
def l17570 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t17571 := AffineClosure.positive t17570 l17570
def t17572 := AffineClosure.negative t17570 l17570
def l17572 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t17573 := AffineClosure.positive t17572 l17572
def t17574 := AffineClosure.negative t17572 l17572
def l17574 : Linear 13 := ![1,-1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t17575 := AffineClosure.positive t17574 l17574
def l17575 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t17576 := AffineClosure.positive t17575 l17575
def l17576 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t17577 := AffineClosure.positive t17576 l17576
def l17577 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t17578 := AffineClosure.positive t17577 l17577
def l17578 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t17579 := AffineClosure.positive t17578 l17578
def t17580 := AffineClosure.negative t17578 l17578
def t17581 := AffineClosure.negative t17577 l17577
def t17582 := AffineClosure.negative t17576 l17576
def t17583 := AffineClosure.negative t17575 l17575
def t17584 := AffineClosure.negative t17574 l17574
def l17584 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t17585 := AffineClosure.positive t17584 l17584
def t17586 := AffineClosure.negative t17584 l17584
def t17587 := AffineClosure.negative t17569 l17569
def l17587 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t17588 := AffineClosure.positive t17587 l17587
def l17588 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t17589 := AffineClosure.positive t17588 l17588
def l17589 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t17590 := AffineClosure.positive t17589 l17589
def l17590 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t17591 := AffineClosure.positive t17590 l17590
def t17592 := AffineClosure.negative t17590 l17590
def t17593 := AffineClosure.negative t17589 l17589
def t17594 := AffineClosure.negative t17588 l17588
def t17595 := AffineClosure.negative t17587 l17587
def t17596 := AffineClosure.negative t17514 l17514
def l17596 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t17597 := AffineClosure.positive t17596 l17596
def l17597 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t17598 := AffineClosure.positive t17597 l17597
def l17598 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t17599 := AffineClosure.positive t17598 l17598
def l17599 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t17600 := AffineClosure.positive t17599 l17599
def t17601 := AffineClosure.negative t17599 l17599
def t17602 := AffineClosure.negative t17598 l17598
def t17603 := AffineClosure.negative t17597 l17597
def l17603 : Linear 13 := ![-1,-1,1,1,-1,1,1,1,-1,1,-1,-1,1]
def t17604 := AffineClosure.positive t17603 l17603
def l17604 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t17605 := AffineClosure.positive t17604 l17604
def l17605 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t17606 := AffineClosure.positive t17605 l17605
def l17606 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t17607 := AffineClosure.positive t17606 l17606
def l17607 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t17608 := AffineClosure.positive t17607 l17607
def t17609 := AffineClosure.negative t17607 l17607
def t17610 := AffineClosure.negative t17606 l17606
def l17610 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t17611 := AffineClosure.positive t17610 l17610
def t17612 := AffineClosure.negative t17610 l17610
def t17613 := AffineClosure.negative t17605 l17605
def t17614 := AffineClosure.negative t17604 l17604
def t17615 := AffineClosure.negative t17603 l17603
def l17615 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,-1,1,-1]
def t17616 := AffineClosure.positive t17615 l17615
def t17617 := AffineClosure.negative t17615 l17615
def t17618 := AffineClosure.negative t17596 l17596
def l17618 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t17619 := AffineClosure.positive t17618 l17618
def t17620 := AffineClosure.negative t17618 l17618
def l17620 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t17621 := AffineClosure.positive t17620 l17620
def t17622 := AffineClosure.negative t17620 l17620
def l17622 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t17623 := AffineClosure.positive t17622 l17622
def t17624 := AffineClosure.negative t17622 l17622
end W113Vega13.C00

namespace W113Vega13.C00.N17521
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17521
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17521.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3b4b568b2c321510,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f020133012c012b022208]⟩,⟨2,0x424ea38b1229e6b4,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013302]⟩,⟨2,0x5c4755054717f94,0x1001010100112,[.raw 2 0x1f777d7 27 0xa361e340a31142f1e2e012a021a04190418081204114b17013302]⟩,⟨2,0x129cb70995646568,0x110101011002,[.raw 2 0x35ddd7f 27 0x133020a361e340a31142f1e2e012a021a04190418081204114b17]⟩,⟨2,0x1cf77f1e52714874,0x1001012100110,[.raw 2 0x1f777d7 10 0x12f012c012b06013302]⟩,⟨2,0x243410267237f3d8,0x1011010000211,[.raw 2 0x1d77ff5 12 0x1340209040133012f012c06]⟩,⟨2,0x7afc35e77a556068,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020133012f012c06]⟩,⟨2,0xbfefe1965641aeb4,0x1001001010021,[.raw 2 0x1f7ddfd 21 0x1380205330531052f0a22041e021d021802100f11]⟩,⟨2,0x446907cfad2fe4f0,0x1010010000211,[.raw 2 0x1df7ff5 12 0x134020133012f012c020908]⟩,⟨2,0x3237b54898fecb08,0x110010000211,[.raw 2 0x35f7ff5 25 0x1310232384b3719341933192e032a0227322032180a127d15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17521.length) := [(0x676a6a7e171db3a8,3,21),(0xccd4d99873815c40,7,18),(0x23ac4dc5f8e942c0,7,39),(0xb2d03704cbcb5c994,7,52),(0x12fe69597c2d2cfec,13,46),(0xbca051986cc84908,13,49),(0xce511f4075f6d87c,13,56),(0x10d1eb8ca64fb22,14,40),(0x196152f92b874e8d0,14,47),(0x8e4c28916c300a9c,14,49),(0x3394aafa4a32ec38,15,46),(0x3ed7a6d313928404,15,49),(0x96813fa0c7912b10,16,18),(0xbf16db4bd6c5eda0,16,24),(0xca935f950850f18,16,40),(0x2d6cc7893d854ad28,16,49),(0x2538a2a03c9b932c4,16,56),(0xab328a4f48296df0,17,36),(0x40ee2099d03a9f8,18,24),(0x1f7cc2080eafa3ee8,18,34),(0xeae2a543704b7ae0,18,36),(0x24ed630ec1d58fb54,18,49),(0x77eac16069d7da0,20,40),(0x28aba44cf28b987b8,20,49),(0x3b158082dcabf434,21,47),(0x3052f1b2c1107e768,22,36),(0xf00eddeeeb1b6e,22,40),(0x999a79944571cd70,22,47),(0x5e8ebb0e222fc780,23,24),(0x794cb6db76c04d78,23,29),(0x18433eac6445bfcd0,23,34),(0x5b931fffffc52700,24,24),(0x7bb76025ae8f324,24,39),(0x270873735e8cec8,24,40),(0x14ff75528d9f1c44,24,41),(0x9186d8fe0523202c,24,53),(0x1611a11ecfc0dbfc,24,54),(0x133e16038bf35b100,24,55),(0x23cbd6592c597a248,24,56),(0x17a6ac2f30423370,25,38),(0x104b50761dae3f64,25,39),(0x39c554d7738d8bd90,25,46),(0x3a60ed7091ef91fd0,25,51),(0x195075103693c2bec,25,52),(0x2d2b179146ad2a68,29,31),(0x2b074a2d2c7d564c,29,39),(0xb65ef41d4ce3968,29,40),(0xe8fd1401c3122644,29,44),(0x10dfa5f35221c8c74,29,49),(0x832051487d212b1c,29,52),(0x53a271488cde4e0,30,38),(0xbc2d46ea68758a4,30,39),(0x66082bab12330c0,30,46),(0x8de8f44796826524,30,51),(0x15d59a519f60a178,30,56),(0x13ee374d574ecb10c,31,51),(0x896e8074a58e79d8,32,35),(0x2fa3144d592e8e24,32,44),(0x785d55529acc610,32,46),(0x38b51b26c6c9930c,33,49),(0x46585523a38787cc,34,39),(0x239788341bfcb0ca4,34,52),(0x2e6130a752c02718,35,46),(0x9b127daffff9c3f8,36,39),(0x39188ed4de4a474a4,36,52),(0xc342496b005b88,38,40),(0x143933a9c5eb4e9e,38,44),(0x45751e496a78938,38,47),(0x16247023e5ac1f80,38,51),(0x2c70a49fa469298,39,40),(0x140fc39c24fbf638,39,44),(0x94503c8cd64803d0,39,47),(0x244e76599a4565a,40,40),(0x1fa0b32caad92624,40,49),(0x1ab9a6f75e400cdd,40,53),(0x8eed5694af5842d,40,54),(0x645bfc68af442dc8,41,56),(0xc6e20c6ed7d692e,42,49),(0x21a4a5e6aa45e04ec,43,51),(0x178bc8837e269e2da,49,52),(0x6ebc645462d59c16e,53,56)]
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
theorem conclusion : AffineWireTree.Solves t17521 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17521

namespace W113Vega13.C00.N17523
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17523
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17523.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x47636,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020133012f012c06]⟩,⟨2,97948,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,51246,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013302]⟩,⟨2,0x244f0,0x110110201100,[.raw 2 0x35d7f5f 32 0x1380202ac3702de36192e4b2c642b092a0127322432236e2064190a12058a19]⟩,⟨2,0x29b98,0x1001001210011,[.raw 2 0x1f7ddf5 32 0x2ac3702de36192e4b2c642b092a0127322432236e2064190a12058a19013802]⟩,⟨2,0x3a4b9,0x1010010000211,[.raw 2 0x1df7ff5 23 0x1340205390a330a2f052e052c0220021d021804110f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17523.length) := [(6167,0,0),(12559,0,1),(12533,0,2),(12644,0,3),(12249,0,4),(12440,0,5),(12577,0,6),(12392,0,7),(12264,0,8),(12395,0,9),(12606,0,10),(12357,0,11),(12237,0,12),(6232,1,1),(12461,1,2),(11848,1,3),(12618,1,4),(12452,1,5),(12464,1,6),(12404,1,7),(12393,1,8),(12534,1,9),(12147,1,10),(12324,1,11),(12329,1,12),(6088,2,2),(11968,2,3),(12372,2,4),(12572,2,5),(12118,2,6),(12395,2,7),(12563,2,8),(12517,2,9),(12037,2,10),(12647,2,11),(12880,2,12),(6628,3,3),(12583,3,4),(11982,3,5),(12191,3,6),(12755,3,7),(12610,3,8),(12148,3,9),(13024,3,10),(12704,3,11),(12662,3,12),(14694,3,39),(6039,4,4),(12565,4,5),(12266,4,6),(12319,4,7),(12424,4,8),(12458,4,9),(12386,4,10),(12623,4,11),(12699,4,12),(6242,5,5),(12457,5,6),(12339,5,7),(12440,5,8),(12446,5,9),(12188,5,10),(12332,5,11),(12300,5,12),(6026,6,6),(12379,6,7),(12564,6,8),(12425,6,9),(12233,6,10),(12738,6,11),(12902,6,12),(6263,7,7),(12431,7,8),(12367,7,9),(12636,7,10),(12476,7,11),(12467,7,12),(6191,8,8),(12422,8,9),(12517,8,10),(12295,8,11),(12272,8,12),(6217,9,9),(12258,9,10),(12360,9,11),(12368,9,12),(0xcc890e,9,36),(0x608cc3,9,49),(6403,10,10),(12641,10,11),(12667,10,12),(6032,11,11),(11971,11,12),(5856,12,12),(0x5bc3f,12,24),(53292,13,24),(0x71eef,13,46),(0x2359f,13,55),(0x99b04,14,55),(62701,15,24),(0x2c337,15,57),(0xbf747,17,36),(56807,18,29),(3114,18,39),(0x21fa8,18,47),(0x22539,18,49),(0xd0cbc,19,55),(0x2e4c8,22,24),(29538,23,25),(23654,23,29),(0xa6660,23,54),(42646,24,25),(0x373ed,24,37),(32226,24,38),(64235,24,39),(6404,24,40),(43353,24,47),(0x30600,24,53),(0xbce7d,24,54),(0xb5156,24,55),(1001,25,40),(0xa32d5,25,46),(0x9b5ab,25,51),(0x60fb2,25,52),(0x19673,25,55),(0x8bf4b,29,36),(0x53e24,29,44),(0x19748,29,46),(38946,29,49),(0x1e6b8,29,55),(0x72b5a,29,57),(0x8af1b,30,51),(32595,32,44),(26204,32,46),(9079,36,38),(0x199c3,36,39),(18956,36,40),(0x1e9c19,36,43),(0xb5e6d,36,51),(0x9a8907,36,52),(85999,38,49),(99510,38,57),(0x202ef,39,44),(88199,39,47),(63581,39,49),(0x1bfed,39,54),(42525,39,55),(0x32638,39,57),(78346,40,43),(46968,40,49),(30077,40,52),(0xb0fa7,43,47),(0xb2c42,43,55),(0x88014,43,57),(25320,44,47),(0xea134,44,52),(0x114715,44,54),(0x40856,44,55),(0xf65e0,46,47),(86937,46,52),(0x151419,47,51),(0x2ab677,47,52),(0x88c06,49,49),(0x1513d7,49,51),(0x3464b2,49,52),(0x24cbde,49,54),(0xb2151,52,54),(0x1ac04f,52,55),(0x299eb2,52,57),(0xabe38,54,55),(0x109683,54,57),(0x9996a,55,55),(0x11c8a7,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2014,![12,1,-27,-11,-13,2,-28,0,11,1,-11,28,40]),(1930,![3,-16,-12,40,1,-14,-4,12,2,-8,26,6,4]),(2046,![25,-30,-10,-27,40,-19,0,8,13,-10,-2,-2,-9])]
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
theorem conclusion : AffineWireTree.Solves t17523 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17523

namespace W113Vega13.C00.N17524
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17524
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17524.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x90fc44ec3b0ad27df084e,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201390138013006]⟩,⟨2,0xbd9276626520b33dcf18a,0x1000100121100,[.raw 2 0x1fdf75f 8 0x139020130020704]⟩,⟨2,0xfb3efe5378163577214cc,0x2000100111100,[.raw 2 0x3fdf55f 13 0x1390201350131012b01250209]⟩,⟨2,0x38ec2539097365fe76cbe,0x2100100111100,[.raw 2 0x37df55f 8 0x139020b04012b02]⟩,⟨2,0xe9dd027a89f358066bec0,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013302]⟩,⟨2,0x7aacbf9e4384835fa7dca,0x110101012001,[.raw 2 0x35dddfd 6 0x13302012f02]⟩,⟨2,0x2cf3214518f9fd91c2b0,0x110101011002,[.raw 2 0x35ddd7f 27 0x133020a361e340a31142f1e2e012a021a04190418081204114b17]⟩,⟨2,0x46234741698f413b48b04,0x111001020011,[.raw 2 0x357dff5 8 0x130020139020704]⟩,⟨2,0x5428a581b942977052c72,0x110110201100,[.raw 2 0x35d7f5f 32 0x1380202ac3702de36192e4b2c642b092a0127322432236e2064190a12058a19]⟩,⟨2,0x972bec2fbd2dc39b33a6c,0x1020110101100,[.raw 2 0x1fd775f 10 0x1390138012b06013002]⟩,⟨2,0x5b468ce1236bb810d9ed8,0x120100111100,[.raw 2 0x37df55f 10 0x1390138013006012b02]⟩,⟨2,0x2248f234532dcb7235f34,0x121001010011,[.raw 2 0x377ddf5 10 0x1300201390138012b06]⟩,⟨2,0xd13cb1aa51e01caef62a4,0x1021001010011,[.raw 2 0x1f7ddf5 10 0x1390130012b06013802]⟩,⟨2,0x7092b958fe7a60b234d68,0x1001001210011,[.raw 2 0x1f7ddf5 32 0x2ac3702de36192e4b2c642b092a0127322432236e2064190a12058a19013802]⟩,⟨2,0x82f0182817bd5b8e8c77c,0x2001001011011,[.raw 2 0x3f7dd75 10 0x1370201390131012506]⟩,⟨2,0x803e412ca9d593a0e829e,0x1010010000211,[.raw 2 0x1df7ff5 12 0x134020133012f012c020908]⟩,⟨2,0x16085a80f980edd4d94fa0,0x110010000112,[.raw 2 0x35f7fd7 32 0x1310202f73901fa3732334b2e192c7d2b082a02270a1d6e1c6e172812058a19]⟩,⟨2,0x723218fc66c973fe9a43c,0x110010000211,[.raw 2 0x35f7ff5 30 0x13102503932371e2e3c2b012720200a1d0a1b14180a1708152011019b19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17524.length) := [(0x6bdddeaf5dd40eeb53300,13,18),(0x22c5646162d054ef97037c,14,49),(0x26dabd2135b90513d7eccc,14,54),(0x51781675d5655e66897a24,14,55),(0x358328d7537de5f559a708,15,49),(0xc15271d32e11ed3560610,16,18),(0xd006c3443d0119a3df4c4,16,49),(0x395fc5d3a7a20a9c90de4,16,52),(0x5165f9a06a46253a696b2e,16,57),(0x2d14b40f6e73e3bcfedb2,17,39),(0x24360c57bffa4c0a3830,17,44),(0x1e37ed7ee1f2b6125d1e52,17,54),(0x77b4e15f3dac6ec500c5e,18,53),(0x12d2bebf86738477c1231c,18,54),(0x35a1c5e7f35e6eb08b9ac,18,57),(0x918884d760ebce3dd5df8,20,23),(0x967144f06af4719800f4,20,24),(0x4ec0b9537a71ab290ca58,20,25),(0x386eb743a6ee387bf7b3a,20,39),(0x236f2f1db5dd86aaf43708,20,46),(0x5453e795706f5a67d888,22,25),(0x6d36c8b27792eef775b9c,22,36),(0xc1ef34cd93aad8f4c94e,22,39),(0x35eb6dfb1311f1f7e92454,22,49),(0xb153813a311dffeb4a6c8,23,46),(0x34332a6668d2a3947bb4,24,24),(0x152289de0baaf7cb844c98,24,25),(0x2650b6235627bbbcbfea,24,39),(0x152625b6d164d4270412a,24,40),(0xa92335e48419ff201690,24,41),(0x27a93de1fd070bbef58de,24,54),(0x13065b40b28051d70ac1f0,24,57),(0x24ea403f9e001bb2886e4,25,27),(0xdc9d0223a000ce19ecef0,25,28),(0x4b8724f557ec8183443a,25,42),(0x2b9c775919875b8459606e,25,43),(0xa0f546e02f4f6f2ea6a2a,25,55),(0x1f5db46c900cba4510f448,26,36),(0x1faf2e294026ef7a0cb5c4,26,55),(0x67e511cf1ff4db60004474,28,36),(0x9f7a35d46891b6665dd50,29,29),(0x102ee1759bb22da08a3ca,29,39),(0x22a02615535f9383a0872e,30,43),(0xf66f21266e31308598bf4,30,46),(0x1b22edc7fd9c43806d1fd6,30,51),(0x1b2233dd489cd2172ef0c8,31,32),(0x4249b672e14c98ed6fffe,31,43),(0x9e4114008c3f27323a638,31,55),(0xb33e9b96ade0901f6c4,32,39),(0x478389015d86b268b2bfc,32,40),(0x21d914ab083badb3014e7e,32,44),(0x20f59a77ee9d39fddd8862,32,46),(0x5a09e5b754ffd8214f142,36,42),(0x2a2cad510715d96893f6,38,39),(0x1bb1cfa143d415032bb,38,40),(0x14977e144825aa7b2b84,39,39),(0xf0a2416461d72b0d89ee,39,46),(0x3cd53767c13938853e06c,39,48),(0x5816282fa19eca79ba014,39,49),(0xfa257869678a479d0e87,39,54),(0x553688b51f9e110266a9,40,40),(0x4bd8bf9b89c8021643096,40,48),(0x3589ada56511d982093be,40,50),(0x39a904c9c7e53291a70fe,40,52),(0x3a3d3863c2c9c08a68e3f,40,54),(0x5773b97c4d41299a6c914,41,46),(0x79c7630da86ca7a210e5d,41,55),(0xd2344b6535af10eb4abd,42,44),(0x773a9ddae8fa458c32a2,42,47),(0x95e19cc0e80bb437d2e6f,42,49),(0x5338d306d650dfc71dcc,42,55),(0x1969b2bed25f44a1eb23e4,44,44),(0x1c1b859a7bf8844e7c1a9d,49,50),(0xd66fde504e59e949f6586,49,52)]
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
theorem conclusion : AffineWireTree.Solves t17524 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17524

namespace W113Vega13.C00.N17526
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17526.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xc2d3c15a4b226f9ad24cc,0x2000100111100,[.raw 2 0x3fdf55f 13 0x1380201350131012b01250209]⟩,⟨2,0xad986d86d2845792f23e8,0x1000100121100,[.raw 2 0x1fdf75f 8 0x138020130020704]⟩,⟨2,0x566d7cf9b98560694b4e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13802012d020904]⟩,⟨2,0xc4d592a9c0fa4d976d5ac,0x1021011000011,[.raw 2 0x1f75ff5 14 0x12b020138013701330130012f0a]⟩,⟨2,0x15a69365715048e3a648a,0x1000110121100,[.raw 2 0x1fd775f 8 0x138020704013002]⟩,⟨2,0x741c468187a2a2242a00,0x110101012001,[.raw 2 0x35dddfd 6 0x13302012f02]⟩,⟨2,0x388862763abd32807ee2,0x110101011002,[.raw 2 0x35ddd7f 29 0x133020a380a3614340a31142f1e2e012a021a041904180812040e4b19]⟩,⟨2,0x123168baaa86df0b22fcea,0x1020110101100,[.raw 2 0x1fd775f 14 0x13801370133012f012b0a013002]⟩,⟨2,0x12f23536834467c15870b2,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013302]⟩,⟨2,0x14969fb7e81119c63acba,0x2100100111100,[.raw 2 0x37df55f 8 0x138020b04012b02]⟩,⟨2,0x12adb2d16574dc64211b0,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xc6cc8d589b96d88da1f9c,0x120100111100,[.raw 2 0x37df55f 14 0x138013701330130012f0a012b02]⟩,⟨2,0x11885206a1392b6dc1e02,0x2101001011011,[.raw 2 0x377dd75 10 0x1350201380137012b06]⟩,⟨2,0x322ddcd91dbfa6992026e,0x111001020011,[.raw 2 0x357dff5 8 0x130020138020704]⟩,⟨2,0x79be24fed4f38cbe7c992,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x13602060401370133012f06]⟩,⟨2,0x1109bc6d6931a1a1737d4c,0x1201001011011,[.raw 2 0x1f7dd75 6 0x13502013702]⟩,⟨2,0x35362a7103e45cc50fa3a,0x1021001010011,[.raw 2 0x1f7ddf5 14 0x1380130012b0601370133012f06]⟩,⟨2,0x691dd0dc50678de5c59e0,0x110010000211,[.raw 2 0x35f7ff5 25 0x131020a380533052f052e0a2b0220021d021804110a060f15]⟩,⟨2,0x215ec9f2b397104fb0f108,0x110010000112,[.raw 2 0x35f7fd7 23 0x131020a380533052f052e0a2b0220021d021704120f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17526.length) := [(0xe1fefdfe90f67c01d9a5c,3,38),(0x229f687a46dcac32264e8,3,40),(0x1552c84338279798c1ab76,13,43),(0x12dcab3908a43bcb2d5fd2,14,49),(0xfda65215f4c68a9399c6a,14,53),(0x2a8e00e62013f130bbcb6a,14,54),(0x171c0f9154967b5651254e,15,47),(0x7d55828f65b6afbda3e44,15,49),(0x284234fb0d18f4256f458,16,49),(0x5a9b57f860337a4c6ed07a,16,56),(0x20b34ae5126243655069a,17,39),(0x10d709079ac16e05265d8c,17,49),(0x1703080552e5fe2a78cd04,17,54),(0x26e69415ed9d815af65a54,18,54),(0x15de29484492b7915db1c,20,23),(0x33c36a2fe767483783a3d8,20,47),(0x17a19b9e4874edfcaa5e0c,21,36),(0x1b86afbd004424904f9284,21,49),(0x2dabdf787880af4a06f1c,22,25),(0x117c502e6aaba12952fe30,22,36),(0x822e42f12d43cfe716578,22,49),(0xd5c0d0e303272d77e8250,23,29),(0x1832da7c9bc151baffd880,24,25),(0x63497018772967f4935f8,24,30),(0x2dfab72d5df5d5d971bd0,24,40),(0x1dbefde938fbb61360cc02,24,54),(0x1007c0c340107ccbc121d4,25,28),(0x7b0015faa7df82535b98,25,29),(0x3da7b1bd74289e5b97af64,25,43),(0x1cc32bc52f78166c079e82,25,46),(0x228402ccf479506b960bfa,25,56),(0xe819f067f6144d3e424b4,26,36),(0x1351c6f0bfba9d02cb29b6,27,43),(0x71223dd6fdd9f122274028,28,36),(0xdb69236c98efef294c8d0,29,29),(0x2001e978886403513250c,29,39),(0x4a226bf683b31cbfef524,29,43),(0x1a6b55af94c0df690daf9c,29,46),(0x2f7fd663b74fb117559d86,30,46),(0xe006f829b00193b2f9af0,30,56),(0x17c04637e5ccbe766d1784,31,32),(0x1bff6a2b938f067eaa19d4,31,56),(0x46bf01d46c924667203e,32,39),(0x1bebb90a5509bdf5bbfc6,32,40),(0x2aedae6952bff5f9131320,32,44),(0x2d3d5349d44757089e8748,32,55),(0x2a2fdddc11f0a358bd9f86,33,49),(0x1d4b7a28a86c241844faa,35,38),(0xadb7bfbb9a48a06384c34,35,40),(0x1cbf8adae6a2b411d5cce,36,38),(0x6989ca8c20c6cfd51f014,36,42),(0x270a8387857a00c0350bfe,36,46),(0x10d049f4c2008bc7875e3,38,47),(0xfd6341bf93b1979514a,39,39),(0x9ef57ff240a39600c06f8,39,43),(0x4e3632f4e316034530744,39,46),(0x2b68b3e9f9656f7388e41,39,48),(0x3d07b16a0d56883f27c91,39,51),(0x4de360ebff3eee770d1c5,39,53),(0xa5faf952ce92779ab463,40,43),(0x651ae23d9179c20d89047,40,50),(0x7220d2b8b6c9f1190267b,40,51),(0x35fa1048443f4fa76edfe,40,54),(0x2de673afca8d70b8cf40f,41,46),(0x68f2526f967f39bd5c042,41,51),(0x7c4eb820bcd51dc992726,42,47),(0x4bd293de55c370ed773f5,42,49),(0x3661ce96cb643989db1f0b,47,52),(0x654b72fa64cd06f4f02616,49,50),(0xa13e8338382b82427c853,50,50),(0x32df39782245585a74152f,52,53),(0x46937e217a04a646e9b30a,53,53),(0x398a1ee77fab8f6ac2649e,53,54)]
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
theorem conclusion : AffineWireTree.Solves t17526 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17526

namespace W113Vega13.C00.N17530
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17530
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17530.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x54872659daf6edc590ea8,0x111021000011,[.raw 2 0x357dff5 21 0x13802053b05330532052c14240a23021908181411]⟩,⟨2,0x1ea0f5704c1bab6ef6d50,0x1001010101120,[.raw 2 0x1f7775f 27 0x12f02053b053a053605340a3305311e240420021e0a1d04192317]⟩,⟨2,0xa7e0e7d2375b3b8e7abda,0x1010010000211,[.raw 2 0x1df7ff5 21 0x134020538052e052c0220021d0218041114030f11]⟩,⟨2,0x2075afb1f1f8be81f9afc,0x1001010101210,[.raw 2 0x1f77777 12 0x12f0201340133012c020908]⟩,⟨2,0x7d8dac77237d80136ece,0x110101010021,[.raw 2 0x35dddfd 27 0x53b053a053605340a3305311e240420021e0a1d04192317012f02]⟩,⟨2,0x13b16cb69741b2b32af7c,0x110102011001,[.raw 2 0x35dfd7d 10 0x13302012f012c012b06]⟩,⟨2,0xa4eccf9fa927dc14a312,0x110101010201,[.raw 2 0x35dddfd 12 0x1340133012c020908012f02]⟩,⟨2,0x3938ed4d92a94770c5eae,0x1001010120110,[.raw 2 0x1f777d7 27 0xa3b053705360a340a300f2f0a2c0220041d061908181917013302]⟩,⟨2,0x1a7bc6304bf29c14b9ca,0x110121010001,[.raw 2 0x35dddfd 10 0x1390137013306012f02]⟩,⟨2,0x33f42bacfb14c323c58a4,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13a020137020304]⟩,⟨2,0x2c75a6227a451e01e2bdc,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x139020137020304]⟩,⟨2,0xf1e6165f21196d2acccc,0x1000120111100,[.raw 2 0x1fdf55f 21 0x53b05330532052c14240a23021908181411013802]⟩,⟨2,0x16e2cf4d6d614f95ee678,0x1000110121100,[.raw 2 0x1fd775f 21 0x53b05330532052c14240a23021908181411013002]⟩,⟨2,0x159e303b22a7f8ca1d36a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17530.length) := [(0x38ef890bfcf5287604382,3,38),(0x141334b28a578458d4360,3,39),(0xb2b845bf75794476e45c4,14,25),(0x2de7d00f550129a5bea40,14,36),(0x4dc230d6b4a67af9a6338,16,46),(0x3e2f355dbda43eae1af14,16,49),(0x4dc230d6b4a67af9a6338,16,52),(0x38d821fd9cc1379b54a68,17,25),(0x39167f580a92fabad6a3c,17,36),(0x11beb81dad8096e39df5a,17,59),(0xa381ad751ab242b105cfe,18,52),(0x7be54047c63c1ff6aa472,18,54),(0x134a139ea683758b80467c,18,59),(0x34a15f9bcde46351383b4,19,58),(0x2863f52bbb2d4dbd3c046,21,46),(0x28688959dafa7a8ac777e,21,56),(0x1466b3e67c7bd6b070104,22,25),(0xcee15f7c03c149aadb78c,22,36),(0x5c8d49d5093c6b9079ece,22,46),(0x237a12ee442fc2eadd594,23,25),(0x116ca9b5666020d02a514,23,29),(0x1b57c99cacc98abf9862c,23,43),(0x1b98119daee6da5c37f76,23,51),(0x101ee5177f6bb38e87f64c,23,54),(0x5799840c2b7717b4acc70,24,24),(0x712d5b7ec5ae499f27db4,24,25),(0x16dde189f015432a735a3c,24,36),(0xca25637fe0d2a041389c,24,39),(0x6990f749606bcb099737a,24,54),(0x3e1c7c0f1f580db3dffc0,24,59),(0x4346adc22ae528026c00,25,32),(0x2aba14cc88b070f44cae,25,38),(0x281020e958b77819b64a,25,40),(0xc24f6fb6b4f5a7844c4e6,25,46),(0x3718e655c79e17671b6dc,25,50),(0x8bc9cc9265f19d6574112,25,51),(0xe009bb61028a3784b5014,26,36),(0x364dc46fd50660c9560d2,26,47),(0x9b00bfb05e4369cf68b1e,26,52),(0x75a9af47083043056dcb8,26,59),(0x92d37a6221a73cea2856,29,39),(0x60fca58eae0b835092f08,29,43),(0x8ff034aa51c1c818db512,29,44),(0xc5ef5f6dcf34945dcc6e6,29,57),(0x2edf7079ace4f9fea3782,29,58),(0x7632e99d88152284abe68,31,50),(0x147e097c0794cc4617cac,31,52),(0x15bba2ff447dfe1f13ae4,31,54),(0x116bc33fa177fc82ccfca,31,59),(0x22b1e86d134720ec854e4,32,32),(0x39d052b1478be3e2cbcee,32,44),(0x6a0db755849c95afe3d60,32,46),(0x3e78f2d6ddbe9eadc116a,32,56),(0xfcd77324567f9c446e370,33,36),(0xd7daa812b252e9c096d8,35,40),(0x840c2ef14c21a11974ab2,35,45),(0x1fe368f6f9a581f230644,35,46),(0x1cb3095229f837293b878,36,38),(0x2f3f77db96d30edf0ce30,36,42),(0x10cc0fb3dc1f68c47dfff,38,44),(0x1b95765fdde80afbb82c4,38,47),(0xd9e0cf7ccd798f3b6c5,39,39),(0x10ed859c98b30f5bc1b1b,39,44),(0x1840c1b031a7d7a7f1356,39,46),(0xc0825bfbf9ba284ef3b9,39,51),(0x14623e70b23f51919f63d,39,53),(0x19ceaffba79f4c13cf6e5,39,56),(0x118b3695b145bdb9209d7,40,46),(0x349f92a8024a4c5d8af43,40,51),(0x1da7f3d30b3ee2a8d71c,40,52),(0x936022613c617987b1ec,40,55),(0xaabc428328e25f568a0f,41,46),(0x3d1c4f57cb049b2874bb,41,51),(0xd9a5eb8ae420ec52c0d2,42,59),(0xec018e7c495741661c5c,46,54),(0x257df2ac90bfd1b39a346e,49,52),(0x6e3228ebc422fd496a841,49,59),(0x11530c29f4002ae6f81f39,58,58)]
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
theorem conclusion : AffineWireTree.Solves t17530 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17530

namespace W113Vega13.C00.N17531
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17531
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17531.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x425e9,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,8899,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013302]⟩,⟨2,57790,0x1001010201110,[.raw 2 0x1f77f57 29 0x12f020f3b193719360a3446330a2c012a01290a2428230a2004195519]⟩,⟨2,55094,0x1001010100112,[.raw 2 0x1f777d7 27 0xa361e340a31142f1e2e012a021a04190418081204114b17013302]⟩,⟨2,0x3bad0,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13a020137020304]⟩,⟨2,11078,0x1001012100110,[.raw 2 0x1f777d7 10 0x12f012c012b06013302]⟩,⟨2,23287,0x1110010000112,[.raw 2 0x15f7fd7 10 0x131020c04013b020304]⟩,⟨2,93093,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x139020137020304]⟩,⟨2,0x2ae94,0x1010010000112,[.raw 2 0x1df7fd7 25 0x13402053b0a380533052e0a2c0a22021d0218061228031915]⟩,⟨2,58712,0x110010000112,[.raw 2 0x35f7fd7 25 0x131020a3b053605320a2b0a24022002180412021114031415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17531.length) := [(10396,0,0),(19896,0,1),(20049,0,2),(20340,0,3),(20685,0,4),(20840,0,5),(20351,0,6),(20984,0,7),(20288,0,8),(20376,0,9),(20621,0,10),(20034,0,11),(20045,0,12),(10504,1,1),(20899,1,2),(20479,1,3),(20421,1,4),(20018,1,5),(20905,1,6),(19676,1,7),(20400,1,8),(20398,1,9),(20323,1,10),(20620,1,11),(20583,1,12),(0xd230e,1,49),(0xfba30,1,52),(10372,2,2),(20508,2,3),(20190,2,4),(20063,2,5),(20506,2,6),(19881,2,7),(20612,2,8),(20586,2,9),(20166,2,10),(20803,2,11),(20842,2,12),(10229,3,3),(20313,3,4),(20429,3,5),(20432,3,6),(20433,3,7),(20457,3,8),(20438,3,9),(20454,3,10),(20463,3,11),(20445,3,12),(0x32435,3,30),(0x62d6a,3,31),(13497,3,38),(66173,3,39),(93420,3,40),(10216,4,4),(20301,4,5),(20240,4,6),(20401,4,7),(20565,4,8),(20519,4,9),(20296,4,10),(20643,4,11),(20590,4,12),(10342,5,5),(19863,5,6),(20932,5,7),(20598,5,8),(20498,5,9),(20379,5,10),(20488,5,11),(20515,5,12),(10189,6,6),(19787,6,7),(20707,6,8),(20565,6,9),(20134,6,10),(21075,6,11),(20950,6,12),(0xcc7a6,6,49),(0x39409,6,51),(10612,7,7),(20563,7,8),(20459,7,9),(20469,7,10),(20298,7,11),(20319,7,12),(0x222c7,7,50),(0x7e6c7,7,51),(10066,8,8),(20277,8,9),(20645,8,10),(20024,8,11),(20068,8,12),(10136,9,9),(20581,9,10),(20228,9,11),(20176,9,12),(0x7d1679,9,57),(10162,10,10),(20697,10,11),(20696,10,12),(0x2642c5,10,49),(9983,11,11),(20005,11,12),(9988,12,12),(0x9f3ff,12,49),(0x1e492,13,49),(83736,13,59),(0x95793,14,36),(0x593f1,14,47),(14053,14,49),(44011,15,59),(0x604a8,16,46),(0x267d6,16,47),(0x256ff,17,47),(0x1c514,18,29),(0x201c8,18,36),(7447,18,47),(0xed3ca,18,54),(0x1e88d,18,56),(0x9d838,18,57),(0x5ade9,21,49),(23092,22,47),(0x29f86,23,29),(0x70dfe,23,47),(0x6b414,24,35),(0xec2e3,24,36),(12128,24,40),(0xdee79,24,52),(0x54e00,24,54),(0x4a496,24,57),(0x28c5d,24,58),(4911,25,39),(0x985b3,25,43),(0x4964f,25,52),(87198,29,31),(25358,29,39),(50756,29,43),(0x42145,29,44),(0x3b99a,29,52),(0x49cf7,30,46),(0x8e429,30,51),(0x438db,30,59),(0x244c6,31,51),(0x43296,31,54),(0x4a679,32,46),(0x39272,32,59),(0x24b67,35,49),(0x20dc7,36,39),(81225,36,40),(0xe3a2a,36,43),(0x14f97c,36,50),(0x1b90b2,36,52),(77965,39,47),(34744,39,49),(3802,39,54),(4052,39,57),(34861,40,51),(18561,40,56),(8170,41,56),(25494,42,47),(2546,43,53),(0x50b16,43,54),(0x26c3a,43,57),(0x1a2258,49,52),(0x2a54b,50,53),(0xd7846,52,53),(50933,52,54),(0x1417cb,52,57),(0x3d752,55,59),(0x37d7c,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(838,![16,2,-18,0,-18,-16,-33,-8,28,15,-20,40,36]),(937,![26,-36,-25,0,3,26,-26,40,2,1,5,-13,-9])]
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
theorem conclusion : AffineWireTree.Solves t17531 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17531

namespace W113Vega13.C00.N17532
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17532
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17532.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2af522cd27fea76b10c,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020133012f012c06]⟩,⟨2,0x97091ba0885c7b6f80,0x1011010000211,[.raw 2 0x1d77ff5 12 0x1340209040133012f012c06]⟩,⟨2,0xde06cd6bc033058efc,0x1121001010011,[.raw 2 0x177ddf5 25 0x323632354b3419333230192c0128022702260a1d6415013a02]⟩,⟨2,0x5650bf219969735924,0x1001010201110,[.raw 2 0x1f77f57 29 0x12f02193a64377d3601fa33322c192b042a012932231e201e1901fa17]⟩,⟨2,0xa09b9ed63af5e64ae4,0x1001010100112,[.raw 2 0x1f777d7 27 0xa361e340a31142f1e2e012a021a04190418081204114b17013302]⟩,⟨2,0x122ab72792815c050a8,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013302]⟩,⟨2,0x56452b8926873f1a14,0x1001012100110,[.raw 2 0x1f777d7 10 0x12f012c012b06013302]⟩,⟨2,0x24f28e276ca6d65230,0x1020110101100,[.raw 2 0x1fd775f 8 0x13a020c04013002]⟩,⟨2,0x856a01e34fec16de7c,0x1101021010011,[.raw 2 0x177ddf5 8 0x139020b04013a02]⟩,⟨2,0xfec20d81990376e750,0x10120101100,[.raw 2 0x3ddf75f 8 0x13a020139020b04]⟩,⟨2,0x157cf6ab87b8d7a9380,0x1101001012011,[.raw 2 0x177ddf5 6 0x13502013a02]⟩,⟨2,0x2ddba224394af7bb90,0x100102111100,[.raw 2 0x37df55f 10 0x133012f012c06012b02]⟩,⟨2,0xa4fefc3e7509f2951c,0x1010010000211,[.raw 2 0x1df7ff5 23 0x1340205380a330a2f052e052c0220021d021804110f13]⟩,⟨2,0x29d7225fb14bc65cbf8,0x1010010000112,[.raw 2 0x1df7fd7 25 0x13402053a0a38053614330f2f052e0a2c021d021806121415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17532.length) := [(0x12717727f6b1afb2874,3,39),(0x6e8122d2bc775f7803c,13,46),(0x5bfb127471123155cac,13,53),(0x4efa30def5257cd1f70,13,57),(0xd6b6b1be83ec868d5c8,14,36),(0x1d582cc92ea69a74efc,14,47),(0x6f6b483ded3a2a37570,14,57),(0x4664d1c4a698571604e,15,49),(0x1523d007ab069994718,16,24),(0xe34be93ebf924b67e4,16,49),(0x197493a95902919cc90,16,53),(0x52d0470dbcde91f83f0,17,47),(0x36adfad6f84347333f4,17,57),(0x55aece5f538470e1878,18,36),(0xa58663043b2c5daa638,18,54),(0xdf8cf3e931de0bfc98,18,57),(0x105f0ce02d17ea79d98,19,57),(0x1c2d8dd27f17057647c,20,57),(0x56579807adc8aaef7f4,21,49),(0x676be078bfa8a33b14,22,47),(0x2fc01961401b5e24530,22,49),(0xa896c4af341ee9ae228,22,57),(0x15efe571a811c5790,22,58),(0x1a860d8614db5e3814e,23,53),(0x12e6d11994816029b6c,23,54),(0xf56bc507ef8393c340,24,25),(0xa6ac7e7a2b39019c930,24,36),(0x1d947ec7adc5f12814,24,40),(0x4def18d8cae237b8ac,24,50),(0x2d0cfdaa695f5baca70,24,52),(0x49f8890d3641d8282e8,24,54),(0x449b3d684b71f999d7c,24,57),(0x441b3aecbe1818c4ed0,27,36),(0x38ba50d3210a4d4f64,29,39),(0x3089adefdc2255060e4,29,43),(0x321951d63f56810c708,29,57),(0x526f22591e5cb17daf0,30,51),(0x5e61d42dc4ad04773c,30,56),(0xf1259647ed94874854,31,48),(0x2938d56e8d256da6804,31,51),(0x24b85125440bee6d01a,31,53),(0x5bc7832ae5e98c99fac,31,54),(0x558baf6b680975a95a0,32,44),(0x1de524c06d7dc3ebc30,32,46),(0x2c8873a7be2acd5540c,33,49),(0x138026cb05c1765d4d6,33,53),(0x54746e811494ba0785c,35,46),(0x73e3494044fa76c4c8,36,39),(0x13c9d90005f3bba7b4,36,40),(0x1317f07be36223b9a28,36,42),(0x9efb9a298ca4dd182c8,36,50),(0x22e5dbec8fe148fbba,38,44),(0x30757bb4dd67ea798a,38,47),(0x1a038cc365d6f937ac,39,44),(0xf7e33c15fb1bc1cdfe,39,46),(0x88dc519d1e6981fb34,39,47),(0x16e5eb6a62cf29b46f,39,53),(0x3d9d39917e40dda98,40,40),(0x574120feb73ea649f2,40,51),(0xa6e574577127da7d26,40,56),(0x38b38780d3013aeaac,40,58),(0x935724031d4bc06a2,41,49),(0xb968931c68aa22d04,41,56),(0xeca6057fad44ed291e,42,47),(0x22d0c8071c4108c91b,42,49),(0x79dc8f06b901900d07a,43,44),(0x1c3a35c466c73ef098,43,54),(0x8e6499069a54bbedf70,44,48),(0x28cbc61af5b1cc2fe4c,44,56),(0x8584fd3581eee018aae,46,54),(0x6a5322c241d9909321c,47,50),(0x45b1335c409f5d7765,49,49),(0x5832c5093205094b3d1,49,52),(0x2f7f0229d59598160c,50,50),(0x3b22d78cd280a306e9c,50,58),(0x33814d3ff66a9ce39f6,52,54),(0x1f89cb7f56d4ae58e6c,56,56),(0xa3c5c1134373d8f4df8,58,58)]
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
theorem conclusion : AffineWireTree.Solves t17532 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17532

namespace W113Vega13.C00.N17535
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17535
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17535.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x25c57,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b02053905360533053105300420041802100f11]⟩,⟨2,58276,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1967c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,61379,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013302]⟩,⟨2,30894,0x120100111100,[.raw 2 0x37df55f 21 0x53905360533053105300420041802100f11012b02]⟩,⟨2,0x47a51,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13a020137020304]⟩,⟨2,3934,0x1201011010011,[.raw 2 0x1f75df5 8 0x13a020704013902]⟩,⟨2,26674,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013902]⟩,⟨2,0x3d242,0x1010010000112,[.raw 2 0x1df7fd7 25 0x13402053905380533052e052c021d02190218041214030f15]⟩,⟨2,16181,0x110110201100,[.raw 2 0x35d7f5f 10 0x1370203040136020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17535.length) := [(6360,0,0),(14048,0,1),(12833,0,2),(11924,0,3),(12570,0,4),(11963,0,5),(12343,0,6),(11867,0,7),(12948,0,8),(12973,0,9),(12326,0,10),(12629,0,11),(14924,0,12),(6235,1,1),(11949,1,2),(14046,1,3),(13190,1,4),(12392,1,5),(13587,1,6),(14294,1,7),(12456,1,8),(12480,1,9),(13157,1,10),(12076,1,11),(12381,1,12),(6265,2,2),(13355,2,3),(13024,2,4),(13875,2,5),(12914,2,6),(13688,2,7),(12503,2,8),(12509,2,9),(12789,2,10),(12790,2,11),(11603,2,12),(5459,3,3),(13447,3,4),(10715,3,5),(12943,3,6),(12166,3,7),(13620,3,8),(13607,3,9),(11949,3,10),(13618,3,11),(13795,3,12),(6289,4,4),(14327,4,5),(12571,4,6),(12454,4,7),(12158,4,8),(12196,4,9),(12080,4,10),(12927,4,11),(12339,4,12),(6251,5,5),(11712,5,6),(11464,5,7),(12933,5,8),(12918,5,9),(11718,5,10),(14071,5,11),(12594,5,12),(7513,6,6),(14026,6,7),(12977,6,8),(12972,6,9),(13335,6,10),(11772,6,11),(12191,6,12),(0x1e9091,6,49),(6160,7,7),(13132,7,8),(13142,7,9),(12787,7,10),(12222,7,11),(13326,7,12),(0x181b0d,7,49),(6518,8,8),(13033,8,9),(13393,8,10),(12928,8,11),(12162,8,12),(6516,9,9),(13398,9,10),(12933,9,11),(12137,9,12),(6800,10,10),(12149,10,11),(13895,10,12),(7341,11,11),(11290,11,12),(7244,12,12),(0xb6b7a,13,46),(0x20921,13,56),(0xddc06,14,36),(72746,18,25),(0x68c65,18,59),(1387,23,25),(0x52a7b,23,29),(0x8d497,23,36),(0x824a0,23,54),(91419,24,24),(0x40e85,24,25),(0x149eb3,24,35),(0x16efa7,24,36),(5757,24,40),(0x4d476,24,49),(0x1aec2,24,51),(0xe67be,24,52),(0x11f662,24,59),(0x53f17,25,31),(0x6e00f,25,57),(0x24785,29,31),(80839,29,43),(0x51895,29,44),(0x761ea,29,52),(90624,30,51),(0x453f3,31,47),(19816,32,46),(0xaf50a,32,49),(24684,32,51),(46216,32,56),(65526,32,57),(0xc4eef,35,36),(0x56006,35,46),(0x1bc15,35,49),(0x12010d,36,45),(0x117ada,36,46),(0xccfff,36,49),(0x1f21d7,36,50),(0x88fd8,36,51),(0xf26cb,36,52),(91626,36,56),(0x5b8a5d,36,57),(12106,38,49),(55087,39,46),(0x1f313,39,59),(43499,40,59),(0x146e23,43,49),(0x142bfc,43,54),(0x9d6cb,43,58),(0x79124,43,59),(0x4aeb8,44,51),(0xa8bf6,44,54),(0x51f09,44,59),(0x2050b0,46,47),(0xfd31d,46,52),(0x9c5ec,47,51),(0x209a88,47,52),(0x188987,47,57),(0x163eaf,47,58),(0x67f77,48,56),(85830,49,50),(0x26d6df,49,51),(0x21cff9,49,52),(0x15873c,49,57),(0x15dd3c,51,59),(0x22bf8e,52,58),(0x201ade,52,59),(0xd0a71,54,56),(0x12a72e,54,58),(0xf3d42,57,59),(0x2fafb,58,58),(0x1ab2f4,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(673,![10,4,-25,-5,-15,-14,-40,-11,22,22,-6,36,37]),(662,![28,-20,-38,36,-1,28,-9,40,-7,-7,-2,12,-19]),(268,![28,35,-20,15,-6,-38,28,26,-6,-6,6,-36,40]),(461,![21,-26,0,-23,40,-26,-9,7,-4,-4,1,0,-2]),(1315,![18,-23,8,40,-1,29,19,9,-25,-25,23,-34,-37]),(1015,![25,-12,-5,-5,34,24,-40,-13,-24,-24,-29,11,12]),(676,![10,-13,5,-22,-7,-10,-8,-14,-6,-6,29,-40,39])]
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
theorem conclusion : AffineWireTree.Solves t17535 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17535

namespace W113Vega13.C00.N17537
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17537
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17537.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1a5049fd99f7f09b8d08a4,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b02053c0a390536053305300420021a0218020f1413]⟩,⟨2,0xbaf0d64bfb5c13ba56588,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020133012f012c06]⟩,⟨2,0x5baf7d7635ecf2a334dac,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13a020139020704]⟩,⟨2,0x144325cb399f3555155e4,0x1201001011011,[.raw 2 0x1f7dd75 6 0x13502013702]⟩,⟨2,0x10d768774b9b26b7db8bfc,0x120100111100,[.raw 2 0x37df55f 23 0x53c0a390536053305300420021a0218020f1413012b02]⟩,⟨2,0x26e3669d2df484e4001ec,0x1001010101210,[.raw 2 0x1f77777 29 0x12f02053b1934233305300a2e142c052b0220041d06180411040e2319]⟩,⟨2,0xd2cf5502bd167e3a9ead0,0x1001010100112,[.raw 2 0x1f777d7 25 0xa3b0a3a1e34142f1e2e012a061a0419041808124b15013302]⟩,⟨2,0x7aa6a1b4f33b8fb74a7ca,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013302]⟩,⟨2,0x4b6d66c14e1ff47e066c8,0x1001010120110,[.raw 2 0x1f777d7 25 0x53c0536053405300a2f052c022002190418020d0f15013302]⟩,⟨2,0x22fee68e237d5ef62154e4,0x1010010000112,[.raw 2 0x1df7fd7 25 0x13402053905380f330a2f052e052c021d0219021804120f15]⟩,⟨2,0x1644bdbeaf4bd4fbe34264,0x1010010001112,[.raw 2 0x1df7f57 23 0x13202053b05380533052e052c021d0219021804120f13]⟩,⟨2,0x54d0f5f5693f0f015e23a,0x1010010000211,[.raw 2 0x1df7ff5 23 0x1340205380a330a2f052e052c0220021d021804110f13]⟩,⟨2,0x8902777338159a5d0e64e,0x110101210001,[.raw 2 0x35dddfd 15 0x1e3b053301280a210c191e0b012f02]⟩,⟨2,0x8519f5c357c506045eacc,0x110101012001,[.raw 2 0x35dddfd 6 0x13302012f02]⟩,⟨2,0xd9d30de29b9ab9b778060,0x110201011001,[.raw 2 0x35fdd7d 39 0x133027d3c643b02de3a02f73601fa3404d82e7d2c01e12b012a2c2709b024641d03861809c91b]⟩,⟨2,0x17fcb47ce4585414c64da6,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013902]⟩,⟨2,0xe89cacaade1c68f2e3b6,0x210110100100,[.raw 2 0x3dd77df 6 0x13702013502]⟩,⟨2,0x44fc81de4f70254d6382a,0x100102111100,[.raw 2 0x37df55f 10 0x133012f012c06012b02]⟩,⟨2,0x13ad3a896976eac5c3541e,0x1101001010012,[.raw 2 0x177ddf7 27 0x13a02053c053b0a390a330a320a2e052b02200219021804170f17]⟩,⟨2,0x14b72ae38130563835060a,0x110110000120,[.raw 2 0x35d7fdf 12 0x13c0201360133012f020608]⟩,⟨2,0x21cfeb7e249398e9665586,0x110110001120,[.raw 2 0x35d7f5f 12 0x13c0133012f060136020604]⟩,⟨2,0x99983bcf6620704f13e7e,0x100101210100,[.raw 2 0x37ddddf 29 0x12c02053c233919381e3623331932232f0a2b01280c19021808143719]⟩,⟨2,0x5db9e021a04c0aee98a0e,0x1011010201011,[.raw 2 0x1d77f75 29 0x53c233919381e3623331932232f0a2b01280c19021808143719012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17537.length) := [(0x2152da82a2c25af4af3c52,3,38),(0x115b4bc80dcfed79d28c4a,13,46),(0xbb27ab2038374f9a84028,14,25),(0x1dbfa0004e7eb5ca8d8a90,14,36),(0x377caa250d6e014d0248f4,14,47),(0x175237893c4d4ffa401688,15,46),(0x146e4a0dffd53525376554,15,50),(0x39e311f4ea6f45222e0a10,16,24),(0x427b71955d5322382e3e,16,49),(0x185b77ee4362e714c7b5de,16,57),(0x1e5a44aab038188afcca4,17,25),(0x47a4d756d866d835debd10,17,36),(0x5aeae6fff468496be020f2,17,52),(0x48144190d2d9ea1e0b2320,17,58),(0xcb9b727df96ff4e08b632,17,60),(0x31759e7efafb00f667119e,18,60),(0xf31379450ebd8a821419c,19,52),(0x6ed36e140c1846d2e5d920,19,58),(0x21174e9911bde7ef8a5a36,20,46),(0xf30101c6d817953333c8c,20,49),(0x176abee825cb858df94f70,21,25),(0x1fdb7b9b1fe8c776803e20,23,48),(0x566bca481b067fe8e30626,23,54),(0x18921b3864e8b4d04192c4,24,24),(0x535c00c13204123c068ba,24,39),(0xec21af420dbfbcd782f8,24,40),(0x254da389ace10db122bbe,25,38),(0x210832d1a7448719addd74,25,43),(0x7b368dd17a106876f6d7de,25,46),(0x17605faad08ee17ecfc43e,25,48),(0x1c84205621590b3c25ff98,25,53),(0x2609b760a307ca80a519e,26,47),(0x4928cf484695ef27ef2514,26,50),(0x2118cad4571f17bec3c178,26,52),(0x63d0b09a4cd4b14705adea,27,43),(0x2a0e6455efb142439df01c,29,31),(0x3fff8a116eecfb4dc23a0,29,39),(0x2e3ed7b3c781ad508b134,29,56),(0x34d7e71b09f69cfcfb5ee8,30,51),(0x52916d0fa079dd156dc5fa,30,57),(0x8d7fef154d7553d9c73b00,31,50),(0x119bc00b9781ba69fffb44,32,32),(0x6ca5ee79e74cc7b375a024,32,44),(0x71297fb5b81aaacb2104da,32,46),(0x4acd550db9b261247bd2cc,32,56),(0x1adf4bf956d2e321ad7934,33,49),(0x313e39165df1da6f5f1786,33,60),(0xab865026e68c49f5c6c4a,36,38),(0xaf7dbbca4601d27014ff8,38,46),(0xba634ee09160940f4271f,38,51),(0x3bed17c73e1bb46d352fe,39,43),(0x288103528a1f6de21015,39,46),(0x9a7dd06bd4e290e71812b,39,47),(0x2d6a3509504d519fe353,39,53),(0x19377330da03c001db5ef,39,56),(0x9d0c2943d96eb2d6e64a,39,60),(0x428a2f04227a007c1dbeb,40,46),(0x156626af145718964cba38,40,51),(0x74c5fdd76aec70d7a9e0c,40,54),(0x675d75cf396446309d0ad,41,46),(0x4e747922e04c87c5d2cb6,41,51),(0x2fe0a8159feacb960da4c,41,59),(0x333d2e98fa33fb5761f0e,42,52),(0xa85b612949bf99c697656,42,60),(0xfe43fafec394e411e4a72,44,54),(0xd43489441f431b48ebfaf9,49,50),(0xcc36e62c60ec327544b2c6,49,54),(0x13b3b2accf99b1fd7ca99,53,53),(0x95c47727a0c3502a63637,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17537 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17537

namespace W113Vega13.C00.N17538
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17538
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17538.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x62687d28a41a788ebcbde,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13a020139020704]⟩,⟨2,0x1346630916b27daa8b43ca,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b020539053605330531052f0420021d0218020f0f13]⟩,⟨2,0x4fec7ce8a669b892519b2,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013302]⟩,⟨2,0x714f226699db456cf0f12,0x1001010100112,[.raw 2 0x1f777d7 25 0xa3b0a3a1e34142f1e2e012a061a0419041808124b15013302]⟩,⟨2,0x8a211c2b1629c97020e4c,0x1001010101210,[.raw 2 0x1f77777 29 0x12f02143c0a3b233428330a31232c022104200a1d041b0c18080e3c19]⟩,⟨2,0xa3d0e39270f20b21fe392,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013902]⟩,⟨2,0x228167e9d880077a222de,0x1201011010011,[.raw 2 0x1f75df5 8 0x13a020704013902]⟩,⟨2,0x50d66dc2dd6c6d7a8c08,0x1001011211001,[.raw 2 0x1f75d7d 10 0x13c020704013b020104]⟩,⟨2,0xd6f03a2e84869f9d7c678,0x110201011001,[.raw 2 0x35fdd7d 29 0x13302143b1e3a0a3619340a2f282e052b03275a240c1d06191c185519]⟩,⟨2,0x94879a40824fb0baece8,0x110101010201,[.raw 2 0x35dddfd 29 0x143c0a3b233428330a31232c022104200a1d041b0c18080e3c19012f02]⟩,⟨2,0x82ff461a1de1ca8db8134,0x110110200110,[.raw 2 0x35d7fd7 19 0x53b0531021e021d0219021802100a0f013c02]⟩,⟨2,0x55a9e3c17d0a1b81ae56,0x110101210001,[.raw 2 0x35dddfd 15 0x1e3b053301280a210c191e0b012f02]⟩,⟨2,0x1dd27101778f9402c3d8e,0x110110000112,[.raw 2 0x35d7fd7 38 0x193b4b340cd931322e0a2a012804270ac62401821f02981d028e186e14018c120cf21b013c02]⟩,⟨2,0x39d7cfe14c846a94392a,0x1000210101110,[.raw 2 0x1ff7757 29 0x12f0224040a3c0f3b053a0a3814330531052c0a2b081d0a18020e1e17]⟩,⟨2,0xb50beb3c22752ea396274,0x1000100111102,[.raw 2 0x1fdf55f 29 0xa3c0a3b053a053605330f32052e052c14240221061802121419013802]⟩,⟨2,0x4a2cc5a0e33d3f204dd2,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b0222040133012f012c06]⟩,⟨2,0xb7595b1aee38887a4e74,0x1000100110102,[.raw 2 0x1fdf5df 35 0x143c143b0a3a0a3623340a330a2e0f2c28240221021d0c180412281b01380133012f06]⟩,⟨2,0x1ae91341d8c4b1efe7224,0x100101211100,[.raw 2 0x37ddd5f 12 0x133012f012c06012b022204]⟩,⟨2,0x2e91b73d0a6864d9fbc6a,0x1000110201110,[.raw 2 0x1fd7f57 35 0x12f02240402de3c02de3b323601af3104bf3001e12e122807266e204619140e06a017]⟩,⟨2,0x99a5de98208c6fbda9124,0x1101001010012,[.raw 2 0x177ddf7 25 0x13a020a3b05390f330a320a2e052b021e0219041802170f15]⟩,⟨2,0x14eb4a4c43e6180baa77f4,0x110010000112,[.raw 2 0x35f7fd7 36 0x1310209973c193b3234192e072a032707b6245a1f01c81d01be180a175014641209971b]⟩,⟨2,0x6558e7f6bcc36a5534a94,0x110100200110,[.raw 2 0x35dffd7 10 0x13b020104013c020704]⟩,⟨2,0x1c72a835c9f735b0b67a6,0x110100201100,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17538.length) := [(0x6f93ec6c64c5500c11228,13,46),(0x225d0f9905e3a3e8b11ff0,13,52),(0xdf8a9f49e58448a60409a,15,47),(0x35c3771ba2a3ef13b610dc,15,57),(0x158dae26fe7c07805f04b8,16,24),(0xddd20038d3101bdd532a8,16,49),(0x2950bb08ec93cfc01662a2,16,52),(0x2950bb08ec93cfc01662a2,16,58),(0x15347a416e567f1168ec00,17,54),(0xfdd132ef1d2d69889bb8,18,24),(0x918810d85b2e819748bac,19,52),(0x12f436ee3de091f00e4b7a,19,58),(0x5d5ed1eb3c4bd9cf03c3c,20,24),(0x6375c880b646d16134ad8,20,31),(0xf37283aefe28a99d69918,20,36),(0x15620b15154d36459e03c0,22,36),(0xf2f3af33cd2a3f67f6d5c,23,24),(0x6182d421482c66adbc298,23,29),(0x8705ecb39af91a0168bc8,23,32),(0xc58013a1674c237f50630,24,25),(0xfba3031af8e475a7fe56c,24,33),(0x198a4f41787d78072b4,24,39),(0x7ac29639d343acdf0684,24,40),(0x1758c7f7d1ead7c776c74,24,41),(0x8a7124f62cd0438c6f390,24,60),(0x15dd56e44e69ee78af42e8,25,27),(0xfaee31eddd62a742d1578,25,46),(0x32be8ed8c68ed729b3a98,25,57),(0x45d02c0701a39f8d37263c,25,60),(0x2b982138f9c6d2ccd26ed2,26,52),(0x13d7fa476ef44e7aa8a8a,26,58),(0x18cb2ee0de1097d6659fb4,27,52),(0x3f8d6b679347697e280b4c,28,36),(0x5551e25fa2887ead1206c,29,31),(0x531be84ec7bfd170252f6,29,39),(0x671ce3e78414247a95c4,29,40),(0x25952328502e72457a666a,29,43),(0x169c48da3694966e676baa,29,44),(0x1062609b219f12ea48608a,29,56),(0x2527215a8d3fbab3d52840,29,58),(0x145a5bfaac85c5651d2d34,30,59),(0x23679badbce80dffdea900,31,32),(0x450f7d18cc9ca46ce254a,31,50),(0xb5754424f35e18290d2d8,31,54),(0x29b37df247dbb90c168cea,32,44),(0x30775c040473eefe5a34b8,32,59),(0x2d30ad26a4ef2df31edcb4,33,36),(0x3c8c8cfdc9306b20167096,33,49),(0x230e707923c5a53d55dc78,33,58),(0x52f2943af5ff38b86f90,36,38),(0x28736f17b526d5b4127b8,38,46),(0x2c15b0ebc3a9e8828a2ee,38,47),(0xd6d896eb3fe6c8a41eb2,38,54),(0x7d9ac2684d9704f29230,39,43),(0x9a1b6b72f805e9b9d39e3,39,47),(0x235e12c13b3afc8e5211a,39,52),(0x2b37bee7c0146cdd7b34a,40,43),(0x7e907195190dc670d779e,40,51),(0x42afed2104fadc9db8c98,40,54),(0x11de6f07a8359dee0b2e5,40,60),(0x1ffaad9216ec1007d98a9,41,52),(0x2db1d233883823c4cbc04,41,59),(0x2c1fd4263b48279224d64,42,47),(0x2a71ac21a81513271b759,42,49),(0x1219dbfbff7e86e25fe16,42,52),(0x1079f9ef2e319e6795c95e,43,56),(0x46e86af2f7428f68cb0de,44,54),(0x84c72b85c7e93bc1104ef,49,54),(0xd22ac2eb4304b2e547db1,54,58)]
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
theorem conclusion : AffineWireTree.Solves t17538 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17538

namespace W113Vega13.C00.N17540
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17540
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17540.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x257228ab722e9f739a9248,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b02053905360533053105300420041802100f11]⟩,⟨2,0xc521e65a9f89b2ff750b5c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xb671276be5cbe5fc2db26a,0x1121001010011,[.raw 2 0x177ddf5 33 0x643b01c83601af3501af3419320428042707262820501d0a11320d039019013a02]⟩,⟨2,0x11bdc584ab465bfc0f5f94e,0x10110201100,[.raw 2 0x3dd7f5f 25 0x13a020a3b05360f3505314623021a021916130611080d5515]⟩,⟨2,0x247b4c1be5c74fcef82458,0x1020110101100,[.raw 2 0x1fd775f 8 0x13a020c04013002]⟩,⟨2,0x578a1d46a0bc9ce9f93736,0x120100111100,[.raw 2 0x37df55f 21 0x53905360533053105300420041802100f11012b02]⟩,⟨2,0x44808195f3c8868fb965e,0x10112100100,[.raw 2 0x3dd77df 10 0x13a012c012b06013502]⟩,⟨2,0x52ad3235ec45fb73d23172,0x110100201100,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩,⟨2,0xdae7d099fae89a2055be6e,0x1001010201110,[.raw 2 0x1f77f57 21 0x12f02323b323a32361933322c022903280a216411]⟩,⟨2,0x6d4e848c636ad1b8a95f30,0x111011000012,[.raw 2 0x3575ff7 23 0x138020a3b053a0a3605330a32052c0a24061804120f13]⟩,⟨2,0x3952c2fb68373e9a266de6,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013902]⟩,⟨2,0x2bc74c86037d18f3e35822,0x1001010101210,[.raw 2 0x1f77777 21 0x12f021e3b0f3405330f2c01280421061d0c181e11]⟩,⟨2,0xf3f2a6cc2b1fceec53e0ca,0x110001000211,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x19b1764f599eea30ebb5ee,0x1010010000112,[.raw 2 0x1df7fd7 25 0x13402053905380533052e052c021d02190218041214030f15]⟩,⟨2,0x28f7fbcbcd3e02a42c7d42,0x1001010100112,[.raw 2 0x1f777d7 27 0xa361e340a31142f1e2e012a021a04190418081204114b17013302]⟩,⟨2,0x38e2d9c13f3dbd4adab6a8,0x1001010210011,[.raw 2 0x1f77df5 21 0x5380a36053305310419041802100f0f0139020604]⟩,⟨2,0x5f242be9ef4db167f3bb88,0x1000100111102,[.raw 2 0x1fdf55f 23 0xa3b053a0a3605330a32052c0a24061804120f13013802]⟩,⟨2,0xace0df17eaa784b9f4e706,0x110001000112,[.raw 2 0x35fdfd7 25 0x13b020a36053505320a2e01281424021f021d08180a031915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17540.length) := [(0x6c989d16b8ea733c159bb4,13,24),(0x1e953d93aa60431ca475cae,15,49),(0xacb2ae6ae6db3bfd5020e8,15,50),(0x1d9e4475cbec7cc170e3b02,15,53),(0x23610d067c108b5659a4a64,16,24),(0x52a0e73ffdbcfae03a72c,16,49),(0xe2c4f45fc05e8fb573e6a4,16,50),(0x117a90dedd19636c13904a,16,52),(0x93afd5b7d650ef66e29e8,17,53),(0x3ee68dc6df7ffa86312f04,17,54),(0x5b253e85cebae5dbf0e164,18,25),(0x570c6e98d4347bf8023bc,18,32),(0x4e2fddfccb0e93d1fc00fc,18,53),(0x32e4771bf8f4dbc1d86f726,19,53),(0xebbde7a893d981eafa7602,19,59),(0x56a12c76e69dd981271ad78,20,36),(0xa8ccd0c47b7dede25797dc,22,36),(0x155dc6f2be230fd09dcd74,22,47),(0xfb6178aad1be3e42170570,22,49),(0x5233f41ccd07405239a38c,23,25),(0x1589551b1247b89152cfae4,23,47),(0x8a5933c43be963baa6aeb8,23,48),(0xc6457af9c59075fa7d6f8,23,53),(0xf974fd4412d0ba01d9e640,23,54),(0x14f0860fc508f50c941d828,24,29),(0x12d9859f31638d1c3720a54,24,32),(0x1374c96651c71429fc0038,24,39),(0x518bbe5271e881e7115f1b4,24,54),(0xa6d692d78f469e7e544630,25,46),(0xa3c67894816f56a09f04e8,26,47),(0xb2f9c1ca043c4496d087ee,26,53),(0x58cd75c643d465dc2c9c55c,28,36),(0x13d1ad3c75acec517ce908,29,29),(0xef3adcabac97a6480b7b0,29,39),(0x12d9f505c5808daddb94388,29,43),(0x10219106813bd6576e1ecd6,30,57),(0x91c0b1508862c774f196ba,30,58),(0x2ef527b1d4e8878f5e5be98,30,59),(0x98bc17e0fa0007ce89ba3e,31,47),(0xcb021cdd63fcc46c157e90,31,48),(0x10c0144f5a3b118c4747e60,31,54),(0xdda59e8af022eefb9e80d6,32,44),(0xc0d55f8d2757759a84f352,32,46),(0x1644f57fed3f273bb7dcfac,32,51),(0x1607eccd069d5458e4de884,32,57),(0x1a514f9255151b68c768abc,32,58),(0x268e9597bd139a1fb7e2f6c,33,36),(0x15d2fed7257fe0381dcfc58,33,53),(0x24772e6c386ec5b8ef4967e,33,59),(0x2a78fc1155a360c70650b4,35,40),(0x32bee5da83f4a559562f1a,36,38),(0xa04dd2f23f3c3592f0144a,36,42),(0x41bb17446e5696a5c13e2,38,47),(0x1de045071604a5ff8d7af0,39,43),(0xbd060f51a4cf5379c1218,39,46),(0x39e0b014374a4c7bce6753,39,47),(0x937844712d7fdade0d153,39,56),(0x55435bf75a20e5a5c68cf,40,49),(0x56088d30e3698e49adc42e,40,51),(0x501216f21d8ec9c2068cd8,40,58),(0x2edef425e599ef7158bbac,41,49),(0x2968780a2c9aa2f43ec79c,41,53),(0x149071ba916c7bdc95eb3b,42,47),(0x109943efb63f7cabfecc06,42,49),(0x6940a1a907793dd38a555,42,52),(0xc4fcf87efc93ca61d0015,42,53),(0x423b3dcf31375e5e1dfb3c,42,54),(0x9eba0c3c6094a9c71d350,42,59),(0x40bdb697c7b972dcdd3cbf4,43,56),(0x25aa53dcd861b4836c51b42,44,54),(0x43eba1e664d26c246760fc7,44,57),(0x429d66ef85a8aa0043250f6,50,50),(0xe42e1ff1d909cfa8f58640,58,58),(0x11c123e1ff24bb7ccae646b,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17540 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17540

namespace W113Vega13.C00.N17541
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17541
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17541.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x5a3abe879357ce2290705a,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b02053b0a39053605310530022104200218020f1413]⟩,⟨2,0x6ed5f017270a85c799e8d2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x624e4804cf3cd1d4985498,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0132012c06013802]⟩,⟨2,0x63310ab86e971b164c7f48,0x1200100111100,[.raw 2 0x1fdf55f 14 0x13b013901350134012c0a013802]⟩,⟨2,0x7bb4fb73c349db4e4ff18e,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013302]⟩,⟨2,0x21b2114ff15f21a7bffee,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x23014baed642f0bd88a4ca,0x1001010100112,[.raw 2 0x1f777d7 27 0xa361e340a31142f1e2e012a021a04190418081204114b17013302]⟩,⟨2,0x1f71a945dd0167380ab1e6,0x1011010200011,[.raw 2 0x1d77ff5 23 0x323a3238643632340129022802270a167d11012c020304]⟩,⟨2,0x4bf5e14aafd2a032b4f24,0x110101012001,[.raw 2 0x35dddfd 6 0x13302012f02]⟩,⟨2,0x9646632aa6462d63eca1e,0x1000110120100,[.raw 2 0x1fd77df 12 0x13b0134012c060130020304]⟩,⟨2,0x568ecc6a9c538e2f5755d8,0x1000110121100,[.raw 2 0x1fd775f 10 0x13b0132012c06013002]⟩,⟨2,0x3a9d55dad7a46f33bf393c,0x1001010201110,[.raw 2 0x1f77f57 29 0x12f02323964376436193401e133192c042a012828200a1d3c1901fa17]⟩,⟨2,0x3a73140d698a6931328d0c,0x110101011002,[.raw 2 0x35ddd7f 27 0x133020a361e340a31142f1e2e012a021a04190418081204114b17]⟩,⟨2,0x3f1527ca9bb9cef537b6b6,0x20110101100,[.raw 2 0x3fd775f 23 0x13a020539053605350534052b0220021d0211040d0f13]⟩,⟨2,0x295ac262201e4b4b2d8c58,0x1010010000211,[.raw 2 0x1df7ff5 21 0x134020538052e052c0220021d0218041114030f11]⟩,⟨2,0xb5c8597a8a3083da082008,0x210010000111,[.raw 2 0x3df7fd5 14 0x13102013b01390135012c012b0a]⟩,⟨2,0x3f26b39659028d4abb9d5c,0x2010010000111,[.raw 2 0x3df7fd5 14 0x13402013b01390135012c012b0a]⟩,⟨2,0x4598740748fe3dedc4039e,0x110020000111,[.raw 2 0x35fffd5 8 0x13102013b020604]⟩,⟨2,0x288986312d0bc46ca35252,0x1101021010011,[.raw 2 0x177ddf5 14 0x13b013801350134012c0a013a02]⟩,⟨2,0x185ac577c18b86d95fe536,0x1001110121000,[.raw 2 0x1f5777f 10 0x13b0201320130012c06]⟩,⟨2,0x448324d3b2e7e1b20b167c,0x1101001011012,[.raw 2 0x177dd77 18 0x13502013b013901340133012e012c012b0e]⟩,⟨2,0x1d06d96f9bfb8e6f117938,0x1201011010011,[.raw 2 0x1f75df5 14 0x13b013801350134012c0a013902]⟩,⟨2,0x46a7d83ef9576c0501b0d4,0x1101001010211,[.raw 2 0x177ddf5 23 0xf350f340530052e0a2c021d02180411020e1413013a02]⟩,⟨2,0x409376cdefcde7cd54f40,0x110101210001,[.raw 2 0x35dddfd 29 0x323964376436193401e133192c042a012828200a1d3c1901fa17012f02]⟩,⟨2,0x78e50f5ad1afa91630e40,0x210100101100,[.raw 2 0x3ddf75f 14 0x13902013b013801350134012c0a]⟩,⟨2,0x50c2c787cf9d12bc3e0e90,0x110100201100,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17541.length) := [(0x5e91d7232f1cbbd9588ca4,13,46),(0x1651f87df06bb39574d64e6,13,53),(0xcea30351706036ce2ea568,14,25),(0x124f8e4ab4825137d8dbc4,14,53),(0x1698d50450f03e4e7a273a,15,50),(0x2fb63528fa2c612228945a,15,52),(0x865dd735a638915340137a,15,57),(0xae2119568ce42ea3feb058,16,24),(0x2550f4af86cbf8e49bd44a,16,49),(0x20fa8b27eee5b23ededa9b8,16,50),(0x9659fad7816c6f12c4cf2,17,39),(0x8a2ea1c56b3afd4655053c,17,53),(0x9ad4ad017117464ae80650,18,32),(0x218d0df6e37caef5824867c,18,54),(0xfb756f55d77a1907fd1db4,18,59),(0xcbfe06d44cdfd12b5abfc,19,29),(0xd1539ff1fd961faf5eee7a,19,44),(0x3f739bd6e72161b30889a8,19,53),(0x73ddaae2d4e48dab2d20c2,21,59),(0x83e68f85db959f307f5b74,22,25),(0x5ac6603610e82d3fef807c,22,36),(0x4a16adcc69ec7792d7b1c8,23,25),(0x76303ec9008ce192d3a29c,23,29),(0x4ccd698ce357e204609b0,24,24),(0x14d42e1b348ecd16fbdb930,24,25),(0xac131138feb5e630b989ec,24,54),(0x102184035d9d1b1ccdfb92e,24,59),(0x25600affa675949d2a192c,25,28),(0x39074873ea2fe685874a9c,25,29),(0xc1ad11fe599df42e6132fa,25,46),(0x2af33fa3739a2de111b0458,26,36),(0x16eb3036cc023d6ec8e7b7a,26,50),(0xab938baee44145764eb65e,26,53),(0x2858ffe43adb7fe288dbc70,28,36),(0xcbc98b33319d8e47a822,28,59),(0x584efcd31c231adbaec888,29,29),(0x18c82bcd60a0e756ad5ec2,29,39),(0x19747feb93636dd9d7ef06,29,44),(0xa04c4593955d4c5e558a80,30,46),(0x1f1a5d77d187b088e54886,30,50),(0x1447c631c3003dde710fbbe,30,57),(0x46ea3b3bbefd550bacb5ce,31,47),(0x62e1f28c00939367f7a524,31,48),(0x6d75b60bfa9452c3863a18,31,49),(0x1f867e815fca6f4e88e587e,32,44),(0x2a028619b467ea3c6873d44,33,36),(0xe65ef76824f74cf70b02a,33,39),(0x2c82772dd1eda9d51a021a,35,40),(0x31d6319ea4d2837cc99a68,36,38),(0x1f79f6f14cabb9801a83d8,36,42),(0x3631562201c2932f73878a,38,47),(0x17b6d77ae5ff2e69c86337,38,52),(0x1c63bd821870dfe7e188fc,38,58),(0x360727771f6f13454c2e9,39,43),(0x39b0fbd57bd5fd72c7aedc,39,46),(0x30d31c1fbb1620cd20c4d,39,47),(0xe8949e2878006359f3b0a,39,53),(0x3a4baf1268849250da8376,40,49),(0x5c8041a616c2c77435d84a,40,51),(0x692dcda4b38181f8b6717,40,58),(0x21b43656ecbfb9be237f0f,41,46),(0x385c679fda228315cc785b,41,52),(0x331463c0de4504f1d0bd4b,42,47),(0x148a4f8f8eb74c2ad650643,43,43),(0x2928cb389418f68be4b0270,49,49),(0x14d1bf34aa2f1885d6c240c,53,53)]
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
theorem conclusion : AffineWireTree.Solves t17541 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17541

namespace W113Vega13.C00.N17543
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17543
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17543.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x206960af0af302ee0e,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020133012f012c06]⟩,⟨2,0xec721d85bf2473916,0x110101012001,[.raw 2 0x35dddfd 6 0x13302012f02]⟩,⟨2,0x10051359be2be51a8a,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xe98675071e2caa6e,0x110101011002,[.raw 2 0x35ddd7f 25 0x133020a372834142f282e012a1423021a0818041308125515]⟩,⟨2,0x16ae9f493bf40c10a6,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x137020136022204]⟩,⟨2,0x1556d3da0351e960c4,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f020133012c012b022208]⟩,⟨2,0x20b2e7c73b8973261a,0x210110101100,[.raw 2 0x3dd775f 8 0x136022204013702]⟩,⟨2,0x612ca6d09031e8834,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,0xf1763d8f24da67244,0x1001010100112,[.raw 2 0x1f777d7 25 0xa372834142f282e012a1423021a0818041308125515013302]⟩,⟨2,0x158cd8b5c3a63c9ca,0x110101210001,[.raw 2 0x35dddfd 12 0x133012c012b022208012f02]⟩,⟨2,0x1d4ce005bb95291bca,0x1010010000211,[.raw 2 0x1df7ff5 25 0x1340205360535052f052e052c0220021d021c021802110f15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17543.length) := [(0x6c6df689283cc47de,3,38),(0xfeb3e8761bc144522,3,40),(0x780e570773bdf3af0,13,24),(0x27c193f785e5672c46,13,46),(0x166d59e1d4ad497172,15,46),(0x11ecfcc035d85aaca2,15,54),(0xb8aedd900ccbb9f48,16,24),(0x2998c70ee88e514cf8,16,46),(0x9bbe5721b8fabe4fc,17,25),(0x270ae56d0fc6bb3f8c,17,36),(0x114d8ca888aa39f62c,18,52),(0x35cebbdb9370cb8604,20,36),(0x18bc3b3ca7f1eb99da,20,46),(0x5d950702ebe1d17ea4,20,54),(0x4839bfe990bd13fcc6,20,55),(0x1af5bb9b03d5b4225c,22,25),(0xac193fd9aad8557974,22,36),(0x2f1276de95fe79141a,22,47),(0x3152e81b8bccdd3cc4,22,49),(0x57ef76c0916159b5c,23,35),(0xf7bdc73cf833d9da6,23,48),(0x4b75cbee83336b2448,23,52),(0x1389d2e006b6665280,24,25),(0xc40109acd9182fa90,24,26),(0x35f2283e786de0c8,24,32),(0x18aa95e84381f811f4,24,35),(0xcf5e02b23bf2ba28,24,39),(0x9c06b6378c22e38e,24,41),(0xd429c748f7e49532c,24,44),(0x5adfaeea6f7a99e22,24,48),(0x2b5e6e4ac6082e9634,24,55),(0x103b7abb89c2fca134,25,28),(0x7d9378bc4ac701c18,25,32),(0x383c8cf7573c4a970,25,35),(0xee959649e5f0df2,25,38),(0x3fe8c3489327175b4,25,40),(0x445ea1fc735a9dbad4,25,46),(0x515de4fc4e9dbdaf84,25,52),(0x85353b15fd53a87788,25,54),(0x26b024206f402c504,28,36),(0x2d6eda408b8f381cc,29,29),(0x2f175b0c00e2f8bdb8,29,36),(0x3b425ccf14d84cc980,29,43),(0x52af187d84fe5ac4c,29,54),(0x48aa73edcfbbed8cbe,29,55),(0x1a12be085a8d2eee3a,30,49),(0x14ba6efe69d612f2d8,30,54),(0x18092c393d9fbd7014,32,36),(0x318161ef31efa954d2,32,44),(0x5cd2d6693092fa1842,32,46),(0x24b8901e17cf886680,32,49),(0x48e6a0e31113121786,32,51),(0x2f92019474b0da1ae8,32,53),(0x50ff4ef757c4892ae4,32,54),(0x56ae9c06bcb45b6760,33,36),(0x41e323750649f9b58e,34,54),(0x12e5ba1459b31026dc,35,44),(0xff0c1bb994462d3726,35,46),(0x9ac3bd7ac0d628e28,36,38),(0x629fa2efa538e63e4,36,42),(0x1b55dad0b96c47fdf,38,51),(0x8f47c139346e41928,39,47),(0x3a02a8ca0bbf113d,40,40),(0x94325ad47b708b03d,40,49),(0x2dbc63f76baf48d95,40,50),(0x41ca30f8f52bd69b5,40,51),(0x1af34a948a1dc4745,40,54),(0x73fa02ab5d31f2924d,46,48),(0x118213e74491bba7b46,48,54),(0x686e504ffad4b63906,49,50),(0x10ffd2035dfebba4026,49,52),(0x8c1b179b2839e56cc9,49,54),(0x5838f70ecf2bd8c1ec,50,50),(0x4141882554b07e89cc,50,53),(0x25ae86917cc7803e02,50,54),(0x3e8ed5991f663a8cb3,51,54),(0x33e39c381f0eeb2a21,52,53),(0xb668a365de58d83b8c,52,55),(0x8880b46aa09f560500,53,55),(0x12aa65bb721cf5607ea,55,55)]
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
theorem conclusion : AffineWireTree.Solves t17543 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17543

namespace W113Vega13.C00.N17544
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17544.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xfe693292307447cf6c3c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x18f54d022d79f09e6fe76,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020c04013002]⟩,⟨2,0x19721bceefd737f30fe8e,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x463cc7f6ff3171981c526,0x1001010201110,[.raw 2 0x1f77f57 25 0x12f02143719340f33192c012814243c230e1d041304123215]⟩,⟨2,0x2dd3e4902b5012b0123c2,0x20110101100,[.raw 2 0x3fd775f 8 0x137020130020c04]⟩,⟨2,0x492fe8b72cbb2ee977966,0x10110201100,[.raw 2 0x3dd7f5f 23 0x137020a35053405310530282302190c130411020d2d13]⟩,⟨2,0x143acf3c05deeb1ecfc86,0x110101012001,[.raw 2 0x35dddfd 6 0x13302012f02]⟩,⟨2,0x1d965080f57d6795f7eaa,0x110101011002,[.raw 2 0x35ddd7f 25 0x1330223340f2f232e05250a230418061306120211020e3c15]⟩,⟨2,0x2a1034f3a80ae7ea111f6,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020133012f012c06]⟩,⟨2,0x20aaf059d5dd6b0e1b692,0x1121001010011,[.raw 2 0x177ddf5 8 0x130020c04013702]⟩,⟨2,0x5818dc80d874bc41f7792,0x1010010000211,[.raw 2 0x1df7ff5 25 0x1340205360535052f052e052c0220021d021c021802110f15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17544.length) := [(0x549d818ba8e1cfa81ac14,13,24),(0x1168bed5cbb257e270e9ac,13,46),(0x35a4f37e363ef19f069ee,13,52),(0x728aa7d2a00764c2910be,13,53),(0x76b0878e8ef4899fdf5fe,13,54),(0x40971cb6bb371fb558b70,14,25),(0x8b969356fff68f438a43c,14,36),(0x202066795acc6a5203d46,15,44),(0xb1c43cf08c06bb9f6298,15,49),(0xa90f07279aa0083ba7b60,15,53),(0x15cc4eb371e78f4ff95bc,16,44),(0x45c40951ef42df3123f44,16,46),(0x1de12db63d36c8f81578a,16,49),(0x33656b9e195483a6d8736,16,54),(0xebb793dc6fc7c7c8daf8,17,25),(0x1a2c910ed1adbed3022090,17,36),(0x145a1e5de718547dbf2aa,17,47),(0x25c0ef76e8e2dd480aa30,19,24),(0x34696250d3e6035cc6092,20,54),(0xe3b4bd8db579170a6a8e0,22,36),(0x423b774a6031db3b5c796,22,49),(0x1bf8c9fc001d5c6c6c78b4,23,35),(0x799bc16f5d3a85feeedec,23,52),(0x17f6019ced683575291d8,24,25),(0x2bc4d3ee5aad60283f708,24,32),(0x2b28281c08df6935d2488,24,35),(0xbfc8d78f20baf651718,24,39),(0x6e64afdf3e7d60b38d72,24,48),(0x54a6e0c3b080e4626e43e,24,52),(0x4f837f8c5b7d9bdcaeb98,24,53),(0x1883d7fa2d93ad7b0848c,25,26),(0x104119b5a462f08157c,25,38),(0x2b5cae5cd08d3919250e,25,40),(0x158eafbcf75abf8ecf82c,25,44),(0x130cd86fab5861d23236c,25,46),(0x28fd718545f734b20ba22,25,49),(0x19d0c345fe0e9ccbb945c,25,51),(0x1e1dbb8ccbe9cffe7b4e6,25,53),(0x3087b2745ace8ae189b2e,26,44),(0x4057decbfdef8e628ecd0,26,53),(0x25b15e9cbe540348333a8,28,36),(0x3fd8fdb330221033a1b1c,29,29),(0x68d1467858e00015d3c42,29,43),(0x559a67e40de1707622f30,29,44),(0x4a56fde303aa4ff3bbc74,30,53),(0xe8bf9f402aebc48d4e00c,31,52),(0x4a791c84753117e8b8410,31,53),(0x74e87bdf5b46e7a596df6,32,44),(0xba4472b0550b0c493a8c2,32,46),(0x170e870e4b78ffc61aa01e,32,54),(0x3619fa7756064a52551f8,32,55),(0xc28aeeb31243385645c30,33,36),(0x30bb0d57381562540e250,33,53),(0x18b263c441010c3b0998,35,40),(0x141683f49933077f9b0618,35,46),(0x3a406e81c87a1c7e167d4c,35,49),(0xb57d81c99484a4b40a00,36,38),(0xb64538909a0f3964a684,36,42),(0x6cd88e347af58b6cf67a,38,47),(0x7db2e71a070ddc63b749,38,49),(0xa7f300ed5ec53ab82fe4,38,53),(0x60ea40d10c78a0a40d6c,39,46),(0x15de308d7d5ac5ac77537,39,47),(0x1df761ae5d1d367cb9bc,39,54),(0x560f7819eb6965dedfd,40,40),(0x23adeece9fa58bce75f7,40,49),(0xdab0250ec8eaa736140f,40,51),(0x98cf1e354223e8664162,40,52),(0xd4e8d15685c2a6ed967e,40,54),(0x4d4a5d3f894b972af7b0,40,55),(0x1b956fc784c5863d8895,41,53),(0x9d5159475089534734e0,41,54),(0x2707ea3ec6a2f08156e09,46,47),(0x33bbcf80a7b15678cd9bd4,48,54),(0xaf4a5c6563423ae8841c8,49,50),(0x12b58f1cf93d003bed58c9,49,52),(0x31933e4fae72260245394,50,50),(0x9270046ac3192984b44f0,50,51),(0x2055260e1fc4421d40663,51,51),(0x54e2a03c613d668c98e7c,52,52),(0x30c60fe659f743dd778b6b,55,55)]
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
theorem conclusion : AffineWireTree.Solves t17544 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17544

namespace W113Vega13.C00.N17547
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17547
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17547.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1bf56,0x1001010201110,[.raw 2 0x1f77f57 29 0x12f020196357d340293337d2c0429012802ac230a1d281c3c13039015]⟩,⟨2,45247,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013302]⟩,⟨2,50922,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,27503,0x1001010100112,[.raw 2 0x1f777d7 32 0x1936018734372f01872e052b012a0a220a180816141316120c1101f019013302]⟩,⟨2,0x381a6,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020133012f012c06]⟩,⟨2,78627,0x1101021010011,[.raw 2 0x177ddf5 12 0x137020b0401350133012f06]⟩,⟨2,0x264bc,0x20110101100,[.raw 2 0x3fd775f 12 0x1350133012f060130020c04]⟩,⟨2,6555,0x10120101100,[.raw 2 0x3ddf75f 12 0x1350133012f060137020b04]⟩,⟨2,8143,0x1121001010011,[.raw 2 0x177ddf5 12 0x130020c0401350133012f06]⟩,⟨2,38153,0x1121001011011,[.raw 2 0x177dd75 12 0x1330130012f020c08013502]⟩,⟨2,0x3b7db,0x1010010000112,[.raw 2 0x1df7fd7 21 0x13402053605351933142f0a2e052c041d06121411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17547.length) := [(4190,0,0),(7404,0,1),(7443,0,2),(7931,0,3),(7881,0,4),(8282,0,5),(7666,0,6),(8236,0,7),(7570,0,8),(8043,0,9),(7905,0,10),(8093,0,11),(8168,0,12),(4423,1,1),(8229,1,2),(7947,1,3),(7851,1,4),(7350,1,5),(7847,1,6),(7609,1,7),(8894,1,8),(8096,1,9),(7700,1,10),(7874,1,11),(7729,1,12),(0xc2242,1,31),(0x111c73,1,46),(4214,2,2),(7924,2,3),(8058,2,4),(7659,2,5),(8310,2,6),(7654,2,7),(7944,2,8),(7714,2,9),(7967,2,10),(7713,2,11),(7736,2,12),(3961,3,3),(7860,3,4),(7907,3,5),(7911,3,6),(7916,3,7),(7936,3,8),(7901,3,9),(7930,3,10),(7903,3,11),(7893,3,12),(0x1b78b,3,18),(0xfc553,3,23),(0x33eaed,3,50),(0x3a3c36,3,53),(0x1bd0f8,3,54),(3713,4,4),(8447,4,5),(8344,4,6),(7645,4,7),(7939,4,8),(7639,4,9),(8312,4,10),(7324,4,11),(7313,4,12),(3909,5,5),(7757,5,6),(8300,5,7),(7044,5,8),(7976,5,9),(7737,5,10),(8435,5,11),(8552,5,12),(4159,6,6),(7817,6,7),(7395,6,8),(7705,6,9),(7906,6,10),(7895,6,11),(7969,6,12),(4013,7,7),(7764,7,8),(7898,7,9),(8063,7,10),(7830,7,11),(7855,7,12),(4647,8,8),(8320,8,9),(7541,8,10),(8222,8,11),(7970,8,12),(4017,9,9),(7917,9,10),(7875,9,11),(7796,9,12),(0x3cb6ab,9,55),(3897,10,10),(8153,10,11),(8230,10,12),(3797,11,11),(7495,11,12),(3741,12,12),(0x172fda,12,47),(0x1b87be,12,49),(0x3f0e8a,12,55),(0x24809,13,49),(0xfbe38,14,36),(0x675e1,14,47),(0x35da4,16,46),(23842,16,47),(0x1397dd,17,36),(46019,18,25),(14871,18,29),(0x2e413,18,34),(54613,18,36),(0x20661,18,50),(10236,18,51),(0x2280c,18,55),(0x3248b,23,51),(0x1cb5c,24,25),(0x3c930,24,29),(0x13d360,24,35),(0x11650a,24,36),(9977,24,43),(0x7eed2,24,47),(0xbe1e0,24,52),(65084,29,31),(0x28d4f,29,44),(57404,29,49),(68761,29,55),(0x99eb5,31,34),(0x5c44f,31,35),(0x63599,31,48),(93438,31,52),(0xce621,32,49),(0xfbca6,35,46),(0x850f6,35,51),(0x6529e,35,54),(0x16e65d,36,43),(0x656cb,36,46),(0x1457d5,36,50),(0x12ee3d,36,52),(10921,38,47),(15574,39,47),(26366,39,55),(13677,40,53),(26830,40,54),(19172,40,55),(16917,43,46),(0x1aeea8,43,49),(0x4d2f1,43,53),(0xda986,43,55),(0x83d86,44,52),(0xca1d5,46,52),(0x8d4ea,46,53),(0x148343,46,54),(0x22189,48,49),(31274,48,53),(0x78c19,48,54),(0xdfdec,48,55),(0x10b76e,49,50),(0xd26f5,49,52),(0x6cefa,49,55),(0x20d53,50,51),(0x94536,51,51),(0xd6f65,51,53),(0xb922b,51,54),(0xe453c,52,55),(0xae257,53,53),(0x21522,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1025,![29,-3,-40,0,-20,8,-39,15,30,22,-7,17,9]),(183,![18,-35,-11,0,2,24,4,12,-40,-6,7,1,8]),(4250,![2,0,1,0,-1,-1,0,-1,1,-4,0,-2,4]),(1151,![3,-1,-2,0,-40,35,10,-11,16,-9,21,-32,-34])]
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
theorem conclusion : AffineWireTree.Solves t17547 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17547

namespace W113Vega13.C00.N17550
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17550
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17550.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1cf8d671960bbfb10e14cc,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013302]⟩,⟨2,0x1bf005f3892482261439c0,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1ef5d10d930f4988a1a722,0x1001010101210,[.raw 2 0x1f77777 21 0x12f0205390a340a330a2c041d0218021502110f11]⟩,⟨2,0x195cffdff89a36af406a4a,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020137020404]⟩,⟨2,0x3caaf36b494badc3d6ab18,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020133012f012c06]⟩,⟨2,0xe5288bc4f2afc5c94341e,0x1001010100112,[.raw 2 0x1f777d7 32 0x5371e360196343c2f01962e052b012a0c180a16181318120c11028919013302]⟩,⟨2,0x184032e2652ed81cc8717a,0x1001020101110,[.raw 2 0x1f7f757 27 0x12f0205390a380536053505340f33052c021d02190417020d1417]⟩,⟨2,0x60bf75b5972991e36e6e42,0x110120000110,[.raw 2 0x35dffd7 23 0x1380205390a33052f052b0a2304190218021702110f13]⟩,⟨2,0x46f6eb8b451d5096992520,0x1020110101100,[.raw 2 0x1fd775f 21 0x143705360a320f2b14240220021906181411013002]⟩,⟨2,0xd80979100a923c59a710,0x110102011001,[.raw 2 0x35dfd7d 10 0x13302012f012c012b06]⟩,⟨2,0x15fb054c59dc1ef701f0b4,0x120101011001,[.raw 2 0x37ddd7d 12 0x1330201350130012f020c08]⟩,⟨2,0x7ae4986e6606fbf611290,0x110101210001,[.raw 2 0x35dddfd 25 0x196377d347d337d2c042901280a1d281c3c1901fa13012f02]⟩,⟨2,0x1d359cbae556ac8372e1c2,0x110121010001,[.raw 2 0x35dddfd 27 0x5390a380536053505340f33052c021d02190417020d1417012f02]⟩,⟨2,0x66d1ab4bf781e674129e0,0x120100111100,[.raw 2 0x37df55f 8 0x137020404012b02]⟩,⟨2,0x23867ced36c03bdca61aa8,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013702]⟩,⟨2,0x218e55e25289723023184,0x1000120101110,[.raw 2 0x1fdf757 21 0x12f0224040a390536052b0220041d021902180a0f]⟩,⟨2,0xf396bfa2301a33e63784c,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b0222040133012f012c06]⟩,⟨2,0xb5493cbebbbe24b56afec,0x100101211100,[.raw 2 0x37ddd5f 12 0x133012f012c06012b022204]⟩,⟨2,0x26153a392fdf114dff480,0x1011210011,[.raw 2 0x3f75df5 21 0x53905350a330f2f052c041d06190a0f0137020c04]⟩,⟨2,0xc74ceb53a1eecc3eb2c0c,0x1110100201100,[.raw 2 0x15dff5f 21 0x137020c04053905350a330f2f052c041d06190a0f]⟩,⟨2,0xde08febb25e5a620c2ccc,0x110020001101,[.raw 2 0x35fff5d 21 0x1390205360a2f052b14240220041d021902180a11]⟩,⟨2,0x656bdd35034d24841f9e6,0x1020010000111,[.raw 2 0x1ff7fd5 23 0x134020a3705360a330a2f052b0220041d021902180a13]⟩,⟨2,0x2a1c3dcdd5ff988e16fd20,0x1010010000211,[.raw 2 0x1df7ff5 19 0x1340205390a2f052c0220041d021702110a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17550.length) := [(0x1f6364d7ba13d3c0bef93a,3,38),(0xcdecce57b6a273fe94604,13,14),(0x20e79bf0881ce161173cee,14,54),(0x1dcfcdc4e9bf1483361012,14,56),(0x2758c050e44a3207a64cc8,15,36),(0x1cfae7e9c90fcecbb84a00,15,52),(0x8e7a64bde48ad96ff89baa,15,57),(0x166a72898320bb21e9837c,16,17),(0x1abb3231e12f053726f878,16,18),(0x6a052290a35022d38c8a8c,16,24),(0x12386f8b5488dfde46dd532,16,52),(0x1596c284441b8d257e84e8,16,55),(0xe56ce3735cdecde53c709c,16,57),(0x3dc35ecdd881182a2de35c,17,19),(0xe2f0af5b8dac1e2d8b268,17,25),(0x503448c788b8d9d7fa0028,17,56),(0x1df6276f8143eda2977890,18,19),(0x8d207c7467594cba8ee,18,39),(0x30a36bd8a657a41805ae,18,41),(0xe5b23b94cdc03d6e281fc,19,19),(0x2484cc843ad3ca8ae12dc,19,24),(0x81c040cc6abb9931a932c0,19,52),(0xd30eb7dc924a9b873a3cea,19,56),(0x1cbcc0f96694407ce8413a,20,44),(0xb44a9788174692da726b6,20,57),(0x3114d675dbf40ca8350888,21,25),(0x67bf97b06dacd363e1b70,22,24),(0x877afd9624c44854531968,22,25),(0x6e544a59bd0b60ee780946,22,57),(0x256fc0d09a3a53bc873dd0,23,32),(0xb4d7ec3b56a6b4acd549d2,23,43),(0x535a4164eeb8f2d78d41e8,24,25),(0x2dcc92169b588edf5e8bc,24,30),(0xa04fe4a34f307317e98b26,24,55),(0x5338a5a778ba698d5f002,25,38),(0x6be5296d00eb151a8dbef6,25,43),(0x35fb23ae009f1350569004,26,52),(0x43cf0d3ec3085c1b1d802a,28,53),(0x1288d26d5c56504285bbd0,29,29),(0x42b362c11f913d9fb8222,29,39),(0x5ffe85413d3ad92decf5a,29,40),(0x5cb51553d769f388082f72,29,54),(0x1a15439493d8e280acc778a,29,56),(0x2cc91123790b3fc3fd23dc,31,32),(0x147915237a2a3c1012baf54,31,48),(0x132e75e565cb8e987eb6846,31,52),(0xea5a5da7c49a328e41202a,32,44),(0xc2f041fb24b56936a1bdf4,32,51),(0x1331255e289181809beb90,33,44),(0x25c1e5b95b28a70102a14,33,54),(0xb157fd86ef8695f59ed06,33,56),(0x1a601aefdee612d9d8553c,36,38),(0x105e67c04f97f1d13b5146,36,42),(0x976686a54d1bfde1d7565,38,46),(0x721db35e72d57712f56fe,38,47),(0x283add8c910489908ff7,39,39),(0x1ba92e2f6d17fd8593db2a,39,47),(0x222c9664a58a1506259858,39,55),(0x11933d14cadf48ba63502b,39,56),(0x321919c57a7b541a15089,40,43),(0xdadd62798ceb74d67ece,40,46),(0xde27130962417b5492ffa,40,55),(0x34b8e88ba7b081f6ce793,41,47),(0x8ba1dd7ad6a84f5729b1b,41,57),(0x41bd47d27626cab343e25,42,47),(0x97023f059c40b128da35b,42,52),(0x3199b972794bea22126b,42,56),(0x41265b54b21a292f296dc3,53,53),(0x14df50ca23323650a7fd646,53,55)]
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
theorem conclusion : AffineWireTree.Solves t17550 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17550

namespace W113Vega13.C00.N17551
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17551
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17551.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x5f8bd7b96ecf0f61c,0x1001010201110,[.raw 2 0x1f77f57 25 0x12f020196377d347d337d2c042901280a1d281c3c1901fa13]⟩,⟨2,0x31423abd66d247d3e,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013302]⟩,⟨2,0x801601597632135b8,0x1001010100112,[.raw 2 0x1f777d7 34 0x53905373736028e346e2f02892e022a021d1418121626132e12141103d61b013302]⟩,⟨2,0x9b0846f0a8f227a32,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020137020404]⟩,⟨2,0x709eb36eaa4f6b4c8,0x120100111100,[.raw 2 0x37df55f 8 0x137020404012b02]⟩,⟨2,0xab44579b18aa4da4a,0x1010010000112,[.raw 2 0x1df7fd7 23 0x134020537053614330f2f0a2e052c041d021704121413]⟩,⟨2,0x52ad6196058eca292,0x1020110101100,[.raw 2 0x1fd775f 25 0x53919370a36053514320f2b14240220061802171e15013002]⟩,⟨2,0x517f2db4fa65b73ca,0x110101010021,[.raw 2 0x35dddfd 10 0x1390133013106012f02]⟩,⟨2,0x21bb3eef3ef2e8810,0x110101012001,[.raw 2 0x35dddfd 6 0x13302012f02]⟩,⟨2,0x3a1060582af691e24,0x110101011002,[.raw 2 0x35ddd7f 34 0x13302053905373736028e346e2f02892e022a021d1418121626132e12141103d61b]⟩,⟨2,0x4f3b79cf7fc88477c,0x20110101100,[.raw 2 0x3fd775f 12 0x1350133012f060130020c04]⟩,⟨2,0x168646f29a92516176,0x110010000121,[.raw 2 0x35f7fdd 10 0x1310201390133012f06]⟩,⟨2,0x7234b86605a23a8b2,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013702]⟩,⟨2,0x6019283f9859110d8,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,0x68367081a4cc028a2,0x100102110100,[.raw 2 0x37df5df 10 0x12c020133012f012b06]⟩,⟨2,0x25c26c1be68fabf2,0x1121001011011,[.raw 2 0x177dd75 12 0x1330130012f020c08013502]⟩,⟨2,0x27f5913c99e4610ca,0x110100201100,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17551.length) := [(0x1c5af503b4ec9572a,14,57),(0x114484108409fdfff4,16,24),(0xacfd8b4da9402f4fa,16,52),(0x171c76525ee10e0768,17,36),(0x77d8739f0c4bcee22,17,52),(0x1828e1b354a8b13a28,17,54),(0x324a279b33d02f7acc,17,56),(0x24c5b8c3606ac3a24,18,18),(0xb08fa036bff41fa4,18,40),(0x184bb3d1b3b91811d0,18,52),(0xe0fe9ae8a3feb0468,18,54),(0x1c12ae455aeb851192,18,55),(0x2ee3baa7ef0ae4befc,18,57),(0x571684c482528602,21,47),(0x4550a385fb42eff9f0,22,36),(0x4ea2b747d3f23457ea,22,47),(0x1e1eac082ad24ad09c,23,35),(0xa27613ab2f286616e,23,48),(0x40f1db62512fe5718,23,51),(0x7281556d6eb0c5bf4,23,55),(0x23d338a293f5d48a38,24,25),(0x4094f6d74a3d4d258,24,34),(0x5ee8d49ad1aa638e,24,40),(0xc13b9ee3b9786e4b8,24,47),(0x34e778e07e731b52e4,24,51),(0x1cfd05e9b660924ce2,24,55),(0x167aa2724e53597d3c,24,57),(0xf118299c6908dc6b8,25,43),(0x255045e6b1d4903ff8,25,46),(0xbd7a2b08c348e99ea,25,50),(0x37807b5ef6b4bc225c,26,36),(0x7b98c533b21a412b0,26,51),(0x7b214eb55d4ee5a5a,27,43),(0x2bd38ce2267c3a76b6,29,43),(0xcb305a1965113fdaa,29,54),(0x1993148508b6440476,29,56),(0x1a7c98661b88387ae6,30,51),(0x38808384bec38060e,30,53),(0xb28fab9dbe3de9778,31,35),(0x6acde24c957710882,31,43),(0x1f3df95b7c3171bcc2,31,50),(0x984f3bd0436919be0,31,51),(0x6f848fc540ab5a048,31,55),(0x354319c976375e41d4,31,57),(0x2bfe19a5695a071d5c,32,44),(0x4076d20eb428d827e,32,51),(0x1e42a21c47f0161906,33,56),(0x51bcbca1f76266857a,35,44),(0xd8d525d028f72b6b4,36,52),(0x68d23334924c86322,38,47),(0x4ca656736b42d51a,39,43),(0xa1eed6b6c06382b8,39,52),(0x5b18210323ccd057,40,46),(0xa3651ed31364ae9f3,40,51),(0x3584ab3a9865ec8b8,42,47),(0x2786bacc0fd8cc8626,43,43),(0x86ca19fd62f1f4efe,43,56),(0x4ad3927c4ebd13f75c,44,50),(0x23a460ba0952d398f,44,55),(0x5464cab3e84e38985c,44,57),(0x457772e93b9e078373,46,51),(0x11678142c4837e72c6,46,53),(0x61eaa94b5dfe0d61f3,46,54),(0xfc5dcc1cd098b1c3b,46,55),(0x267a733326e9c4f219,46,56),(0x15eb87c93f0b33ebad,46,57),(0x101208e4541a16b926,47,53),(0x3f8e63db692a754572,49,50),(0x49600cd6b643a6b96e,49,55),(0x3d0ada33a69edecf2,49,57),(0x1ec92d4a909dcd3056,52,52),(0x741939fae437749fb3,52,54),(0x5a28bf5caec94858a7,53,53),(0x498904eec6db722e60,53,55),(0x1db315f6f287b206b8,54,55)]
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
theorem conclusion : AffineWireTree.Solves t17551 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17551

namespace W113Vega13.C00.N17552
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17552
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17552.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1fb23e58dd84715c2c,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013302]⟩,⟨2,0x114a1c59167d7f8bf8,0x1001010201110,[.raw 2 0x1f77f57 29 0x12f022d380f3728350534323328310a2c02290e20021d04190e135f19]⟩,⟨2,0x11547743b28a088a656,0x1020110101100,[.raw 2 0x1fd775f 25 0x5380f37053605350a320f2b14240220061802101915013002]⟩,⟨2,0x9830555a4927dd9b92,0x1001010101210,[.raw 2 0x1f77777 29 0x12f020a380535143414330a310f2c0220061d021b04180411020e1e19]⟩,⟨2,0x7a212b430701b3050c,0x120100111100,[.raw 2 0x37df55f 8 0x137020404012b02]⟩,⟨2,0x8b7fd79a367cad7f4,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020133012f012c06]⟩,⟨2,0x9948b6262afca304ea,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020137020404]⟩,⟨2,0x5f23d10227a634116c,0x1001010100112,[.raw 2 0x1f777d7 34 0x53805371936018234372f01822e012a0c180816161314120811020e01eb1b013302]⟩,⟨2,0x3ee54b5b5dcbb07dba,0x110110000112,[.raw 2 0x35d7fd7 34 0x19353234099731192e072a032707b6245a1f01c81d01be1850146e12099719013802]⟩,⟨2,0x3508f439bce6b8fe6c,0x110110200110,[.raw 2 0x35d7fd7 29 0x5360f350f31052f052e0a2c0a22041e0a1d021902180c102d19013802]⟩,⟨2,0xaaeeba6a537eb79690,0x110101012001,[.raw 2 0x35dddfd 6 0x13302012f02]⟩,⟨2,0x19e513f6d01dc7da90,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x3ce650bec349b81134,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013702]⟩,⟨2,0x1da9a5d82f39ac0b8b8,0x110010000112,[.raw 2 0x35f7fd7 34 0x1310209973819353234192e072a032707b6245a1f01c81d01be1850146e12099719]⟩,⟨2,0x45c452bf6686f29594,0x1021011010011,[.raw 2 0x1f75df5 19 0x532052b0220021d02190218020d0a0f013702]⟩,⟨2,0x6b6c8f46b302cf682,0x1121001010011,[.raw 2 0x177ddf5 12 0x130020c0401350133012f06]⟩,⟨2,0x563e71bb3730d3564,0x100102110100,[.raw 2 0x37df5df 10 0x12c020133012f012b06]⟩,⟨2,0x1681291489f5360d28,0x100102111100,[.raw 2 0x37df55f 10 0x133012f012c06012b02]⟩,⟨2,0x35de553ef134094786,0x10110200110,[.raw 2 0x3dd7fd7 10 0x1350201040138020b04]⟩,⟨2,0x559d44421923468d3c,0x1001011210001,[.raw 2 0x1f75dfd 29 0xf380a36053505340a31052c052b021d02190218041719170137020104]⟩,⟨2,0x41f1ad787876b701c8,0x1000110201110,[.raw 2 0x1fd7f57 43 0x12f02240414f338089a3703f4360aad3508b3311dbf3002932e06b92c162a37281726322308cc221fd21b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17552.length) := [(0x977e8ceb2870e09490,13,49),(0x1420c2b834ad9edf496,13,52),(0x8008a93e335e59fe60,14,29),(0x5bffccfc43ef17144,14,49),(0x116fee8a636552ff96e,15,49),(0x807fa25f26a6d34608,15,50),(0xc40ccd085703569b68,16,17),(0x17ac7592cb239d67500,16,24),(0x2581e9caa20cf50ad2,16,50),(0x221c9ae01699eeae436,16,52),(0x1473200a4a2dadcd948,16,55),(0x3159dad19d13059f3c,17,29),(0x2cf8358bcb5ed2aef50,17,36),(0x2ac180154a451c89e22,17,49),(0x1d54d7bfa0c2846b792,17,54),(0x488fa0566b4a0c17b0c,18,36),(0xbebb69e3119dab27c,18,52),(0xaadcc3870882e53b5e,18,54),(0x30660c4652da3d38f6,19,49),(0xd0f4ee6c8b54a56e2c,19,52),(0x137dfcd8f1eb5b6b48,20,24),(0x265233a8be90f1f7040,21,49),(0x3e09f05124dd1521908,22,36),(0x945011826a45046690,22,54),(0x1a2b866ead32bbc6702,23,43),(0x214446f0267e3c7ee14,23,51),(0x14595407864cc52a6e6,23,53),(0x1733a1d933b187a2de0,24,25),(0x43d9ab723c1e33e724,24,32),(0xba648ff3da913de7bc,24,34),(0x1221ad985fa15869834,24,35),(0x6351da2d2e5685fa2,24,40),(0xc27700dc38738acb6e,24,47),(0x31ba85ebcff57c3185e,24,48),(0xa99e1bdb6239f41872,24,51),(0x1922df249363996c50,25,31),(0x174f1ae8d994555fc58,25,56),(0x222f6108416bf1c7c82,26,47),(0x13d4921c28c670d0368,26,49),(0x10dd737983d1ffcd10c,29,29),(0x1739412f5b2c107df4,29,39),(0x356c8c45baa4c21178e,29,54),(0xada511953b9eb30eba,30,53),(0x98ae06f7151b815e40,31,32),(0xb1bc40d6f253ca1a04,31,35),(0x5903f802e49c0f22e9c,31,48),(0x1205aeae5530f76162e,31,50),(0x1b2f63a5005a6dbc62c,31,52),(0xb743df9d8564366d5e,31,53),(0x2adef951c51bdda3954,32,36),(0x338ab05adfff85df966,32,44),(0x24a0fa7c3fbc817f1f2,32,49),(0xb0f41e770b618664a4,32,51),(0x7c3c5fc3ea74b0e1fc,38,47),(0x1e7143d7285e542f7d,39,43),(0x24fa7deef590e747b5,39,47),(0x42c52419368deac8,39,53),(0x1eb66925bbf27749b6,39,55),(0x16fef0393e96288fa7,40,51),(0x8977dc17a270ab2ce,40,53),(0x434198a00b2c6a689f,40,55),(0x7dfd2ee5b843438777,40,56),(0x450b93c1181e817e12,42,47),(0xc5e2dc59519d99d9,42,54),(0x2149148d2152977ba36,43,43),(0x14af7667a7c6d6f618f,46,54),(0x580862d087d528ebd89,49,52),(0x617878c94e44b1f3650,52,54),(0x3fee196f3c340f8ecd9,53,53),(0x148b50ff2751ff45d86,54,55),(0x6364a96b3f35ad7feeb,54,56)]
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
theorem conclusion : AffineWireTree.Solves t17552 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17552

namespace W113Vega13.C00.N17554
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17554
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17554.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x25f640c0378242945c2,0x110010000112,[.raw 2 0x35f7fd7 17 0x131020536052b02200219021804120a0d]⟩,⟨2,0x25936f075dbd4e94cb8,0x110010000211,[.raw 2 0x35f7ff5 17 0x131020536052b02200219021804110a0d]⟩,⟨2,0x1297e52a42af399fa6a,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020133012f012c06]⟩,⟨2,0x25fc544a4ac5fde6632,0x20110101100,[.raw 2 0x3fd775f 12 0x1350133012f060130020c04]⟩,⟨2,0xa25d8d55f3ba7c918e,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013302]⟩,⟨2,0x11e281afc320a404846,0x1020110101100,[.raw 2 0x1fd775f 12 0x1350133012f020c08013002]⟩,⟨2,0xcb65cb0b97dc97fdb4,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x8d343dc55ac3b385e6,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b0222040133012f012c06]⟩,⟨2,0x10651085a93aa86f30,0x1001010101210,[.raw 2 0x1f77777 23 0x12f02053605350a340f330a300f2c04180212040e1413]⟩,⟨2,0xa85e94eedc4a441496,0x100102111100,[.raw 2 0x37df55f 10 0x133012f012c06012b02]⟩,⟨2,0x4127d3ee7d805a1ef8,0x110101210001,[.raw 2 0x35dddfd 29 0x196357d340293337d2c0429012802ac230a1d281c3c13039015012f02]⟩,⟨2,0x17a8182cf7547bed76,0x1121001010011,[.raw 2 0x177ddf5 12 0x130020c0401350133012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17554.length) := [(0x3ad532ba754f12571e,3,38),(0x177724e57b59a4c62a2,3,40),(0x22117c5ba5530d9122c,13,13),(0x4d84d468bf3726f042,13,51),(0x9f4a340b4bfa99b37a,14,52),(0x439388fee3fa40819a2,15,47),(0x267bc9ff9fc9cb760b6,15,50),(0x127a7b4bf63fe7f8aac,16,18),(0x2e49fe9764d4d5f9e44,16,44),(0x9e522bae54e6f93be2,16,50),(0x18eec538760a8695432,16,54),(0x389676e3f9df3ad47d2,17,55),(0xb674f327c356466a5c,18,19),(0x11446a004641fd1daa0,18,29),(0x2473bc3c2858853cde8,18,34),(0x3b810db9327dff5c5c,18,54),(0x16b1f24fe7438792506,20,44),(0x8ec263ce5ea390510c,21,36),(0x78e97ef71af91d85eda,21,55),(0x4000d72ce76c7e06790,22,36),(0xd5def44c1ca4496be4,23,25),(0x6989f7c4b20221581bc,23,35),(0x16ef2f557d17233a556,23,53),(0x2462a606b9c989e60ba,23,55),(0x4306ed1b3b443021a36,24,25),(0x262f682df1f023d63c,24,32),(0x1b2de0a15426029f36,24,39),(0x54560d8c10aff9b281a,24,48),(0x5c2991892d57fea5644,24,55),(0x165645a45406e6e173e,25,25),(0x1fa4dd20ed921b1086a,25,32),(0x97e517d00492108ac,25,40),(0x7775dec95da54073ddd,25,43),(0x193eb1a06356bfd49c2,25,50),(0x388c884e5c07c6ec430,25,51),(0x19065340634b44127e6,25,53),(0x6cc9de3a33fa4b915f5,25,54),(0x3baee594abcce3755ba,25,55),(0x2c683a3655edbfbbf64,26,35),(0x16c5d3f78150490af2e,26,47),(0x1a2108ea244b94e705e,26,49),(0xe368012f24be447b6c,29,29),(0x1195d9b31ab1b880c88,29,55),(0x152e3df5ff6f9f01cae,30,47),(0x232f3fca9725e9d70c,30,53),(0x7568c7a021497cba8c4,31,35),(0x80ad0b3c42da0a96b3a,31,48),(0x32505df9706f8b44e68,31,52),(0x53a5488ac3b1d2032,31,54),(0x5cd970eed999ab578c,32,32),(0x5f50e5843149d101fd4,32,44),(0x96a2ed415e8378b208,32,50),(0x19789491abe186181c0,32,51),(0xe4ef586c3364b34666,32,53),(0x5746f95cac9b0009f2e,32,55),(0x2881ce09aa9771495f4,33,55),(0x294d458c1ddcd4c4e0c,34,49),(0x84da4863bb794430e6,35,40),(0x17bcba5be4dfa82de70c,35,46),(0x60ceb3b389f9459692e,35,53),(0x963841f8ff294e758c,36,40),(0xe0c007c529c3aefd2,36,42),(0x3a340b7815dfbaf1a94,36,54),(0x1105c6022303dea9ed,38,51),(0x43f2b193525f068e07,39,43),(0x747526c5a8ee04f8f5,39,47),(0x50f4166c0aaa9cdbce,40,50),(0x5f8b50c0c60bb148c7,40,51),(0x7c436a8c2c5d55d544,40,53),(0x881ba80c14e802e810,40,54),(0xa18ac36eaba1c83e7,42,52),(0x107df6ee4375e126c92,44,48),(0x5c1220be61db1e7e790,48,49),(0x25f3d5b7e323199fefe,48,55),(0x91c985a3f3f5997345d,49,52),(0x5372dfc903911ff6234,49,54),(0x81d593d26aa23d9e72,50,53),(0xdc864cc50011bdfc8c,52,52),(0x532e6b29e1fc73d9973,53,53),(0x1c915cef4c8d192fd0a9,54,55)]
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
theorem conclusion : AffineWireTree.Solves t17554 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17554

namespace W113Vega13.C00.N17555
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17555
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17555.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x37d95,0x1020110101100,[.raw 2 0x1fd775f 12 0x1350133012f020c08013002]⟩,⟨2,31155,0x1001010101210,[.raw 2 0x1f77777 31 0x12f024b374b364b3464334b3101962c0228032614211e1d1e181e0e01e119]⟩,⟨2,0x2d4ff,0x110110201110,[.raw 2 0x35d7f57 21 0x5330531052f0a22041e021d021802100f11013702]⟩,⟨2,0x1c802,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020133012f012c06]⟩,⟨2,40805,0x1020110100100,[.raw 2 0x1fd77df 12 0x135020c0401330130012f06]⟩,⟨2,0x18cfe,0x1121001010011,[.raw 2 0x177ddf5 12 0x130020c0401350133012f06]⟩,⟨2,0x3c97c,0x110010000211,[.raw 2 0x35f7ff5 17 0x131020536052b02200219021804110a0d]⟩,⟨2,47128,0x1101001211011,[.raw 2 0x177dd75 14 0x1370133012f020b02010a013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17555.length) := [(29689,0,0),(57976,0,1),(57924,0,2),(58324,0,3),(57747,0,4),(59123,0,5),(57995,0,6),(58134,0,7),(58276,0,8),(58158,0,9),(58060,0,10),(58832,0,11),(58507,0,12),(29509,1,1),(58682,1,2),(58352,1,3),(59013,1,4),(57823,1,5),(58835,1,6),(58616,1,7),(58392,1,8),(58556,1,9),(58694,1,10),(58044,1,11),(58327,1,12),(21663,1,39),(0x31e7c6,1,49),(29368,2,2),(58404,2,3),(58775,2,4),(58044,2,5),(58643,2,6),(58594,2,7),(58484,2,8),(58531,2,9),(58672,2,10),(58202,2,11),(58375,2,12),(29229,3,3),(58447,3,4),(58474,3,5),(58451,3,6),(58476,3,7),(58478,3,8),(58517,3,9),(58440,3,10),(58448,3,11),(58501,3,12),(24493,3,41),(0x48296,3,54),(29491,4,4),(57756,4,5),(58918,4,6),(58577,4,7),(58498,4,8),(58546,4,9),(58889,4,10),(58225,4,11),(58222,4,12),(36762,4,39),(29583,5,5),(57938,5,6),(58228,5,7),(58408,5,8),(58263,5,9),(58023,5,10),(58755,5,11),(58586,5,12),(29397,6,6),(58605,6,7),(58452,6,8),(58572,6,9),(58681,6,10),(58097,6,11),(58204,6,12),(29274,7,7),(58459,7,8),(58506,7,9),(58536,7,10),(58230,7,11),(58325,7,12),(0xe1f22,7,35),(0x1a0b3a,7,50),(0x11e912,7,54),(29230,8,8),(58505,8,9),(58432,8,10),(58450,8,11),(58484,8,12),(29247,9,9),(58532,9,10),(58380,9,11),(58450,9,12),(29281,10,10),(58150,10,11),(58285,10,12),(29332,11,11),(58605,11,12),(0x68966,11,32),(0x6b1b19,11,36),(0x11fc89,11,44),(0xad578,11,52),(0x19a30a,11,54),(29313,12,12),(0x5426eb,12,47),(0xcaca6,12,49),(29599,13,13),(0x1f7e9,13,43),(0x4e9d1,15,51),(0x2d496,16,44),(0x9c2a4,16,49),(0x94f91,16,51),(0x3d203,17,36),(0x59259,19,47),(0x8869b,20,47),(36670,20,51),(0x32331,22,51),(0x23260,24,32),(0xff503,24,35),(3446,24,38),(7546,24,39),(0x7c4a6,24,48),(0x2a18e,24,50),(0x73c64,24,52),(0x3c678,24,53),(0x41ee5,24,54),(20496,25,38),(76570,25,47),(0x29a14,25,50),(0x18a9a,25,52),(0x2dbd0,25,55),(45259,28,51),(0x26871,29,29),(0x6ef60,29,44),(66290,29,48),(0x52d54,30,47),(46971,30,51),(0x52987,31,35),(0xda80c,31,48),(31436,32,39),(0x42931,32,44),(90061,32,47),(0x331c5,32,49),(0x24e5f,32,51),(0x1a3b9,33,51),(11952,34,39),(0x2929d,34,44),(0x119369,35,36),(0x34f202,35,49),(26227,36,39),(89920,36,47),(0x19a468,36,50),(0x2965a7,36,53),(0x22a107,36,54),(0x511458,36,55),(0xd2e49,37,47),(7277,39,49),(51855,39,54),(15356,40,52),(5576,40,53),(10262,41,47),(0x179b65,43,49),(0x9e52f,44,47),(0x41e85,44,54),(0x94384,48,49),(0x6f0ea,48,51),(0x492a8,49,52),(0x17e227,49,54),(0x8c8e3,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(38001,![4,-3,-2,0,-4,4,-3,-1,0,-1,-2,2,1]),(116,![40,-33,-21,0,-36,39,-28,-13,-2,-10,-22,20,10]),(1375,![8,-18,-7,0,-12,21,26,28,-12,-6,6,-39,-40]),(29785,![1,2,1,0,-1,-1,-2,-3,3,3,-1,-1,-4]),(0x22821,![3,-1,1,0,4,-1,0,0,-4,3,-3,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t17555 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17555

namespace W113Vega13.C00.N17558
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17558
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17558.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xcb250168763093e26,0x11012000011,[.raw 2 0x3d77ff5 12 0x1360201340132012c020c08]⟩,⟨2,0xafc1af18cf75d4038,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340132012c06]⟩,⟨2,0x649621b2e0b41e172,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x2bb7374369f827954,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x1147385ec15330e2c,0x110101012001,[.raw 2 0x35dddfd 6 0x13302012f02]⟩,⟨2,0x2be0213fbf5b6f65e,0x110101011002,[.raw 2 0x35ddd7f 8 0x13302012e020c04]⟩,⟨2,0x63a4b15cdb463a33c,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,0x410e1b61fda559bc,0x100102111100,[.raw 2 0x37df55f 10 0x1340132012c06012b02]⟩,⟨2,0x204abbb647c9ec712,0x1100102111100,[.raw 2 0x17df55f 12 0x1340132012c020c08013602]⟩,⟨2,0x2d110c4e0b8492a94,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b02220401340132012c06]⟩,⟨2,0xa64f5c03a6e878efc,0x210010000111,[.raw 2 0x3df7fd5 8 0x131020134020c04]⟩,⟨2,0x1a81b02253e1bda90,0x1010010001112,[.raw 2 0x1df7f57 19 0x132020a3605310a2c0a22021d021806120f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17558.length) := [(0x2775aa3b9a7440de4,11,29),(0xba26f80c5f566e924,12,17),(0x40cfa9dd80d9b5b534,12,18),(0x1d3d93daf78309d2bc,12,19),(0x1d92385b18560cec,12,53),(0x1321aae14b17557c6a,13,49),(0x127a6d0399106fc448,13,50),(0x41a0fa732d1824a0a,13,53),(0xc84e73c0ba79e7bc4,14,47),(0x3330bf6881bc25232,15,46),(0x69bbba09c6c25d4b8,15,49),(0x1a2b8b50322d2fc0b2,15,50),(0xfa0014b13458dedb2,15,54),(0x1841791288efe4c66,16,44),(0x6fee8769e5671ee78,16,46),(0x533a9c4e712ba2b38,16,54),(0x61ad3fe787ca31ce4,17,35),(0x41bad8c3917351bb0,17,47),(0x7a6e2d6dc958a2fee,17,48),(0x4fa83fa6053a2c926,17,52),(0x86e3f5f7384c23bfe,18,48),(0xfe70dd7debdee1b8c,18,52),(0xd95b68548d0c5fb0,18,53),(0x2718c57f641107c138,20,36),(0xe457157435d554cc4,20,49),(0x24b24bb6e077775764,21,35),(0x110f5d7f098dddbe48,21,36),(0x943ff949732bb4b8,21,47),(0x6922fea5f89dc1f0b8,22,36),(0x32f4964640e15ce5ce,22,47),(0x2253e22477525b8d8,22,49),(0x202d4f7e0c0e1614a0,22,52),(0x8b03a4636503414d4,22,53),(0x8b5f5706f6e1a5fd8,24,25),(0x318991009c2eee0518,24,36),(0x3d3cbb7e810c2648,24,40),(0xa1100ed79eec8616e,24,47),(0x182aae988852826bf8,24,49),(0x224dc226a3fab7e9d0,24,52),(0x12c556ede4d6a39fee,24,53),(0x9c110391d50651720,24,54),(0x7c820d6761710ea74,26,35),(0x16824f29f815dcace8,26,49),(0x536d5c5e6d81fd3800,29,36),(0xb2befe1b6389c4bc,29,39),(0x3d3cbb7e810c2648,29,40),(0x19d6578f190474423c,29,44),(0x60ae036cf3bab9d3e,29,47),(0x1d5e419b30508210b2,29,49),(0x24888af935bc4df698,29,52),(0x35eaf64278022a34b4,29,53),(0x13bb614c8c58c245a,30,50),(0x96abf48a9f49fed4e,31,50),(0x3bd0a01ed8edcc064,32,32),(0x3cb0c7171dd0ee0160,32,36),(0x192586c7d3b16f97a,32,44),(0xbc7ac81e4302b6dec,33,35),(0xe201134b126a65be4,33,50),(0x1943f04f6ae892364,34,38),(0x78e2790e51c6c34d0,34,40),(0x66f16e7d318af59600,34,53),(0x11319f945395eec2e,36,38),(0x22ec031b4c584a314,36,40),(0xb830ebc753471cdc,36,42),(0x1a477d5974984b6fe6,36,54),(0x10a40d59de4420c81,38,47),(0xdefb41a895a3379d,39,44),(0x11a90a46b0a778c94,40,49),(0x194b75f665f44942f,40,50),(0x8a39c2f60a998716,40,51),(0x1d53d52c5414d5a9,40,53),(0x45f73a7502b8c5d8f,40,54),(0x2d510edd11299da8c,41,49),(0x1668e441eb92e3754,41,50),(0x44a33016fe840fd0,42,52),(0x6f3d2331c898545de6,43,53),(0x22e07fab34f8808a58,44,48),(0xf51e314cc7c2fd757,49,49),(0x66fd243c0af7934bcd,49,54),(0x3f72abca7976df8c0d,54,54)]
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
theorem conclusion : AffineWireTree.Solves t17558 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17558

namespace W113Vega13.C00.N17560
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17560
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17560.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xb481e5ab1cfe1b98f8b74,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340132012c06]⟩,⟨2,0x83e6aa4752ca863b1410,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013302]⟩,⟨2,0x6fa7f7ce972033a35eaee,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xf566709e82b3ec813d346,0x210010000111,[.raw 2 0x3df7fd5 10 0x1310201360134012b06]⟩,⟨2,0x49e2185d14f45900a0cd6,0x100102111100,[.raw 2 0x37df55f 10 0x1340132012c06012b02]⟩,⟨2,0x6308323a44f616d37579a,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x6f9d467ea0148d615b5c,0x211011000011,[.raw 2 0x3d75ff5 10 0x1340131012b06013602]⟩,⟨2,0x39d4e55e7488500018c00,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x57eb3cd5f39bc1a39b6fa,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360201340131012b06]⟩,⟨2,0x527b89e0cb46c1fd1190e,0x110101012001,[.raw 2 0x35dddfd 6 0x13302012f02]⟩,⟨2,0x87e6064025c9d1874f324,0x1010010200111,[.raw 2 0x1df7fd5 12 0x132012c012b022208013402]⟩,⟨2,0x8769349761853cd95672,0x1001010100112,[.raw 2 0x1f777d7 10 0x136012e012b06013302]⟩,⟨2,0x1031a86d0072f9f4cd10,0x1101101210001,[.raw 2 0x175ddfd 21 0x53605310a2c0f2b0a22021d021806120f11013702]⟩,⟨2,0x5d29a5f801de3ae4c20a,0x11011200011,[.raw 2 0x3d75ff5 19 0x13701340133012e012c032b0222020f013602]⟩,⟨2,0x64a0ff34f0d6de9cc4e6a,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,0x2ce5fcbb9d59fb6b49538,0x10010201110,[.raw 2 0x3df7f57 21 0x13702053605310a2c0f2b0a22021d021806120f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17560.length) := [(0x1a83be85e1f02c7da6a460,13,49),(0xfec55bf4ff02a27a4610c,13,50),(0x12efd965fc483dd32c9f7e,13,53),(0xfa26711f7a86282be528,14,43),(0xd5a3a002b0bca1c727d9c,15,49),(0x4a4f68791b3143dddac30,15,55),(0x1001f3bb5896626a1e4034,16,24),(0xd7dace56c691a5ae84e2,16,46),(0x70f3511c7ad6182b48ae2,16,49),(0x2c2d79e4ce0340a338aaf0,16,50),(0x2aed6c2f3c86537d5f25c,17,18),(0x1d480a1b3c54d49664f88,17,39),(0x531bae50060414fee385c,18,35),(0x36575c5fd9e6faadf01330,18,54),(0x4f2a5f099c509bc03ae14,19,44),(0x12d8d982a13ef3a325dc8,19,54),(0x1d024784734633085df54,20,36),(0x2d2667ad13cc512edcd58,21,25),(0x19c71ea2ac5fb93967c12c,21,36),(0x51844f0f34e0109794fb6,21,53),(0x2248847492e9c4942b3d54,22,36),(0x77b015b46bb48ba254dcc,22,47),(0x9c5e6e5c7537332032922,22,53),(0x15d1e55ed82d688b1a2ab4,22,55),(0xa04679c79154e9d9903b8,24,25),(0x34442b2da3c97550fdd00,24,29),(0x1af5399711da1fc97ca14,24,34),(0x3bebf582b1d643070b710c,24,36),(0x76a8a924beae98a0fdf0,24,40),(0x5d2e135094819415b5dca,24,46),(0x1bc9c28d7e9fc5d0537c6e,24,49),(0x248f2bead6a4a600a32a46,24,52),(0x143ddf2b23a2840b37e6b2,24,55),(0x32cd067c3575d4625d084,25,25),(0x132b4827eea1600d4d352c,25,34),(0x24ea1a4ab12e869f3dec5c,25,50),(0xbaf95ae8d052fcf818770,28,36),(0x105ce321b07b01b4434a6,28,55),(0x39f9d9f429c4f0d72ae500,29,36),(0x1a0a2d85967bd63f1b78a,29,39),(0x2308640eebd2a9b90170,29,40),(0xfe738f7a4bbe6d890e2e0,29,44),(0x32d4422fc595568bb387a0,29,49),(0x1526ae1e3969749bd36bd8,29,52),(0x2933b88bd529dbf61aba54,29,53),(0xcddac15fe8b2b9fe9f81c,30,49),(0x105aa4bb4b8cfdb43b2716,30,50),(0xd0c6fe4d3621535c1cf6c,31,49),(0x9abd5ca7c5e98fd6fcb1c,31,50),(0xc7c479592461b6bd0f7d6,31,55),(0x33d912501c13bc8a5be218,32,36),(0xad2cbc9d5ed5371e9c8f2,32,44),(0xa90720b56698f5009f274,32,51),(0x11bb5a5acb60243dc8b338,32,52),(0x19fc23dc45e6ba09a7d07c,32,55),(0x1c2e033e87f045ba88c468,33,36),(0x398baddf01dbca9b8580,33,44),(0x1dc706efe2093556aa8,33,49),(0x2b141b21117d2fed52e5a,33,55),(0x3abed14b66cab9aae3d90,36,41),(0xbbabd233ce0f646fe320,36,42),(0x16025cfbbdb8756626d1e,38,47),(0x1f8b38cb1ebc644c3ee2e,39,44),(0x1f38d65c6324437a8632e,39,46),(0x86aea52ca742eea6dab7,39,50),(0x4036ba98174ed47af0054,40,43),(0x45a0d5c9f9b53a32cce1a,40,46),(0xc748ea8f48e49483e815,40,50),(0x45f46967355cfe148002a,40,51),(0x3cc5fcd415f54af27a7d,40,53),(0x10dc70db8e03ec9f72b8,41,53),(0x32a184677a75a94b69e93,42,55),(0x1785b710a7b51f4408929,44,44),(0x9a84c6206958b7b4ec6b0,46,55),(0x209976328933867d9274cb,47,54),(0x4a1b0faac918d73b44bd8,49,49)]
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
theorem conclusion : AffineWireTree.Solves t17560 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17560

namespace W113Vega13.C00.N17564
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17564
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17564.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x748f29d,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020133012f012c06]⟩,⟨2,0x68d3179,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0x4ff33b9,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x93ca0ef,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x345fa94,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x6d15b0b,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f020133012c012b022208]⟩,⟨2,0x4a3320a,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360201340131012b06]⟩,⟨2,0x1d7d021,0x110101011002,[.raw 2 0x35ddd7f 8 0x13302012e020c04]⟩,⟨2,0x3d54e34,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,0xb212b45,0x210010000111,[.raw 2 0x3df7fd5 8 0x131020134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17564.length) := [(93533,0,0),(0x2da1c,0,1),(0x2db7f,0,2),(0x2da6f,0,3),(0x2d91c,0,4),(0x2dd80,0,5),(0x2dae3,0,6),(0x2db64,0,7),(0x2d948,0,8),(0x2d96e,0,9),(0x2dcef,0,10),(0x2da6e,0,11),(0x2da23,0,12),(93953,1,1),(0x2d831,1,2),(0x2dacf,1,3),(0x2db6a,1,4),(0x2d678,1,5),(0x2dead,1,6),(0x2dbea,1,7),(0x2de76,1,8),(0x2de84,1,9),(0x2d841,1,10),(0x2d942,1,11),(0x2dc67,1,12),(93449,2,2),(0x2ddbc,2,3),(0x2db15,2,4),(0x2db03,2,5),(0x2d92a,2,6),(0x2dc0f,2,7),(0x2dbfe,2,8),(0x2dbee,2,9),(0x2dc5e,2,10),(0x2da59,2,11),(0x2d918,2,12),(93339,3,3),(0x2d997,3,4),(0x2dba7,3,5),(0x2d8d6,3,6),(0x2da25,3,7),(0x2d958,3,8),(0x2d910,3,9),(0x2dc68,3,10),(0x2dcf1,3,11),(0x2d958,3,12),(0x2d9e144,3,44),(0x131e70ae,3,58),(92774,4,4),(0x2dd7c,4,5),(0x2de49,4,6),(0x2dc5a,4,7),(0x2dad4,4,8),(0x2daec,4,9),(0x2df4b,4,10),(0x2d968,4,11),(0x2d839,4,12),(94160,5,5),(0x2d707,5,6),(0x2dab8,5,7),(0x2d77c,5,8),(0x2d758,5,9),(0x2dc25,5,10),(0x2da6a,5,11),(0x2dbab,5,12),(93735,6,6),(0x2dc81,6,7),(0x2dc83,6,8),(0x2dc8f,6,9),(0x2d652,6,10),(0x2da07,6,11),(0x2dcc0,6,12),(92723,7,7),(0x2d91a,7,8),(0x2d916,7,9),(0x2d847,7,10),(0x2dce0,7,11),(0x2e179,7,12),(93740,8,8),(0x2dc25,8,9),(0x2d82f,8,10),(0x2dcca,8,11),(0x2dc43,8,12),(93721,9,9),(0x2d83b,9,10),(0x2dcc0,9,11),(0x2dc41,9,12),(93311,10,10),(0x2dc9f,10,11),(0x2ddf2,10,12),(0x39a93585,10,47),(93513,11,11),(0x2d835,11,12),(92562,12,12),(0x12c212d,13,49),(0x3debbeb,16,49),(0x1419f782,17,36),(0xbb246f,17,47),(0xb60efde,17,52),(0x52b7799,19,47),(0x91d79be,20,36),(0x907e00,21,52),(0x338d259c,22,36),(0xc13f7b2,22,47),(0x10846f7e,24,35),(0x49798d06,24,36),(0x115a67aa,24,43),(0xfeff222,24,47),(0x3a70ea30,24,49),(0xd0e08ac,24,52),(0x8758e88,24,58),(0x146f673a,25,50),(0xa2bcd94,25,51),(0xd68e25,29,36),(0x3b30ea,29,39),(0x137b69a,29,40),(0x5d581be,29,47),(0x201ee621,29,49),(0x2cfb07a,29,52),(0x11843d19,29,53),(0x3e230b56,32,36),(0x25709216,32,43),(0x11149685,32,49),(0x155d9752,32,52),(0x35c04273,33,36),(0x4efe66a4,34,36),(0x4c167d2,34,40),(0x5f49d216,34,44),(0x56a1b231,34,52),(0xba8850a9,34,53),(0x2d3c288,35,39),(0x7b63926c,35,44),(0x9aeef141,35,47),(0xa69528fd,35,50),(0x1fa95a2f,35,51),(0x46258b37,35,55),(0xaf085d75,35,57),(0xe3203893,36,54),(0x6417e3db,36,56),(0x8e583db7,36,57),(0x2e5af2f,39,46),(0x1642b86,39,49),(0x4621e8b,39,50),(0x197df6e,39,51),(0x5140518,40,50),(0x3b6ec81e,43,44),(0x85333e7b,43,53),(0x3478af80,44,51),(0x28b8dc30,44,52),(0xa27015e,44,58),(0x59808d4d,47,54),(0x2dc5c782,47,56),(0x18fe9f38,49,49),(0x882b0e63,49,50),(0x569ba073,49,51),(0x357eea9b,49,58),(0x1b2cb750,50,53),(0x516f7da0,52,54),(0x22d502f9,52,55),(0x20cfba8f,52,56),(0xad18bbd,53,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1c57a,![9,-7,-15,-1,20,-14,-25,40,13,13,-11,-7,-16]),(0x24887,![10,-2,-3,-16,24,-3,-40,-12,-2,-2,-31,33,33]),(0x7f9ba,![30,-2,-25,9,16,-5,-10,40,7,7,-18,-17,-17]),(0x44a46,![16,-40,4,29,7,37,-25,-6,-25,-25,25,-3,-3]),(0x1c3943,![4,-8,7,0,10,-7,-7,-30,-3,-3,-14,9,40]),(0x10422a4,![1,-4,-2,0,0,2,-2,1,1,1,1,-2,1]),(0x9a6ea,![1,-3,10,0,7,-28,-40,16,14,14,-15,28,-14]),(0xb97b3,![8,10,12,-1,40,-14,-22,-13,-12,-12,-35,19,16]),(0x316db,![15,15,-30,-11,18,-4,11,40,3,3,-16,-20,-4]),(0x3ade90,![9,-23,-17,40,16,10,3,-8,2,2,2,-14,14]),(0x12b6ac,![15,-28,-4,-25,2,40,-31,13,-17,-17,8,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t17564 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17564

namespace W113Vega13.C00.N17565
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17565
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17565.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x8263fae4b0bfbb5579a8,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020133012f012c06]⟩,⟨2,0x1cc0c81227c83005de62,0x211011000011,[.raw 2 0x3d75ff5 10 0x1340131012b06013602]⟩,⟨2,0x3fc83e68e1c605c0f74a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1d3f165b3dc98f854e5e,0x10210101100,[.raw 2 0x3df775f 8 0x13a020137020104]⟩,⟨2,0x1979c57ebb5b4a70fc6e,0x1101021010011,[.raw 2 0x177ddf5 8 0x135020b04013a02]⟩,⟨2,0x36b00abd60b8f1581420,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x1e22f7c79fbcd25de7e0,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x17f2ee5efc93fb1e3a82,0x1101201010011,[.raw 2 0x177ddf5 8 0x137020104013a02]⟩,⟨2,0x125752bb5aca1f020e70,0x1001010100112,[.raw 2 0x1f777d7 8 0x12e020c04013302]⟩,⟨2,0xbffc781e6f6202ebd8be,0x1001010101210,[.raw 2 0x1f77777 10 0x12f0201380133012c06]⟩,⟨2,0x77bc0c502bffb17d8882,0x1000110121100,[.raw 2 0x1fd775f 10 0x13a0136013506013002]⟩,⟨2,0x1699cbb4c8ecdd1b23ee,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360201340131012b06]⟩,⟨2,0x24ec2bd341307efe7202,0x100102111100,[.raw 2 0x37df55f 10 0x133012f012c06012b02]⟩,⟨2,0x465b98ea30423ea53266,0x120100111100,[.raw 2 0x37df55f 10 0x13a0136013006012b02]⟩,⟨2,0x1833499cae78bae6ea02,0x1002110101100,[.raw 2 0x1fd775f 10 0x13a0137012f06013002]⟩,⟨2,0x4d99541a46f43028d672,0x10110201110,[.raw 2 0x3dd7f57 10 0x13a0201040137022304]⟩,⟨2,0x3bf3071956911ce8a28,0x1000210101110,[.raw 2 0x1ff7757 12 0x12f022404013a0137013006]⟩,⟨2,0x11a827430cd4e47a2f62,0x1101201010001,[.raw 2 0x177ddfd 8 0x13702013a020104]⟩,⟨2,0x1336bdb76a13762c0166,0x1121001010011,[.raw 2 0x177ddf5 8 0x130020c04013a02]⟩,⟨2,0x270311a32291b1bbdbec,0x1011010201011,[.raw 2 0x1d77f75 12 0x133012f012b022208012c02]⟩,⟨2,0x726f1d5d69f14ab737f0,0x1001021010011,[.raw 2 0x1f7ddf5 34 0x1350202ac3a01963601963402de31192e0828072714200a1f0a1c1418141004a619]⟩,⟨2,0x171a1bf147fa8542833e,0x10210101110,[.raw 2 0x3df7757 8 0x13a020104013702]⟩,⟨2,0x4d06eddf6ca850b6cfc,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b0222040133012f012c06]⟩,⟨2,0x6a2088e9223dd525f148,0x110100121100,[.raw 2 0x35df75f 10 0x13a0136013006013502]⟩,⟨2,0xa86b3b9d7452b269ffda,0x210010000111,[.raw 2 0x3df7fd5 8 0x131020134020c04]⟩,⟨2,0x82650e29ddb5ed84b64c,0x110020000111,[.raw 2 0x35fffd5 12 0x13102013a01350134020c08]⟩,⟨2,0x4131faec9a93a6726724,0x110102011001,[.raw 2 0x35dfd7d 10 0x13302012f012c012b06]⟩,⟨2,0x4e85bfd9b52e4cbadb26,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802013402]⟩,⟨2,0x1a4fa0fb598b652421a6,0x1010010001211,[.raw 2 0x1df7f75 29 0x13202323919371934642e01af2c012704263223321d0a18321102ac17]⟩,⟨2,0xa8d22216d3a0d40cf10,0x1101001210001,[.raw 2 0x177ddfd 10 0x137022304013a020104]⟩,⟨2,0x26e9b27ddd6d10ad3450,0x121001010011,[.raw 2 0x377ddf5 8 0x13002013a020c04]⟩,⟨2,0xa41ddfc2d44dd1009d0,0x1101001010211,[.raw 2 0x177ddf5 14 0x13701320130012f012c0a013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17565.length) := [(0x1794297486099317fb6c,3,40),(0x4a734c7d4444a40263b8,13,49),(0xc354ea99cf67ed509a80,13,50),(0x779813b5847db4941954,13,53),(0x170338ec14f114ba32316,15,49),(0x2071cf3604e84fb35cec2,15,50),(0x5f0b5b37a17938228742,16,46),(0x1330448fb3eb162a16e8a,16,57),(0x614f3ba699b8c36036a2,17,52),(0x5a82f15aeb4ae719fa36,17,54),(0x1405303f3f0b444bbd6d4,18,47),(0x1a5748ab7fc63ed86ce36,18,54),(0xbaf825ecb7710203dd9c,20,36),(0x247dc569a0eed7f1df104,22,36),(0x442d180924c7da479efc,22,50),(0xa89504499827f89c527c,23,25),(0x1b9be6465deecdd610c28,23,35),(0x48251a1f04d119c89480,24,25),(0x19a32be65b1bd0b4baf48,24,34),(0x302ec607fd68e5419a92,24,52),(0xdb1aab0455bc959e618,25,25),(0x186faed9fcbc366a2ca0,25,26),(0x1daca67c2944a26cd5f2,25,46),(0x961f52febcb0eb316892,25,53),(0x27db6354502e7b8089d70,25,57),(0x215da54528c349bf0b14,26,47),(0xcb979175090e48161d4e,26,50),(0x241717d9170127c8328,28,51),(0x5e3140170e92279722b0,29,29),(0x3a4f766e72f911e02040,29,36),(0x108e5e3b6f7d66d73cae,29,39),(0x14a6b44d8f789c0257b8,31,32),(0x4caad324eae09fea446c,31,35),(0xe867bb376e6268e09486,31,48),(0x13299d128153a405c1a9c,31,50),(0x2245baba03d1f9e237abc,32,44),(0x3f5ca4802d554b73bd48c,33,36),(0xc4531d4b91b9f73d88,33,39),(0x33573699a0181f5a8d7c,35,40),(0x1119dbe5ddacf69d2610,35,42),(0x7eeb15c55df6f1615e82,36,38),(0x563427d26779d3fa6ef8,36,42),(0x7073b4e8c4d921ace95f,38,47),(0xeb0ae57ea6a02d22730,38,51),(0x9a077c365b24f0d2897,38,52),(0x2dceda20e9a8bcaf42ae,39,44),(0xa027d542b7f9e51028a,39,47),(0x431c8de6d3fb2f011f99,39,50),(0x52afa466cec7f59e1c65,39,57),(0x11716f89558ef8639964,40,46),(0x12b3b790799ec76d99c4,40,50),(0x5820064213a0f662f6f9,40,51),(0x19997f0c4b45d9cf43a3,40,57),(0x3db8284e34de68e30683,41,55),(0xa81d06f75915620cea6,41,57),(0x4d186643571e478e33f4,42,47),(0xdc17a131513c026110b,42,52),(0x3ae3222f035c5417183dc,49,49),(0x16eb989703d0fc0f25ae1,54,54),(0x624ec0471e47bf82cc07d,58,58)]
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
theorem conclusion : AffineWireTree.Solves t17565 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17565

namespace W113Vega13.C00.N17566
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17566
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17566.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x3d80528d6470006cb0232,0x1001010101120,[.raw 2 0x1f7775f 19 0x12f020539053205310a240220061d02190f0f]⟩,⟨2,0x37ba6e71139d189cd0778,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340132012c06]⟩,⟨2,0x255a95e85a3c1753dd1d6,0x110101010021,[.raw 2 0x35dddfd 19 0x539053205310a240220061d02190f0f012f02]⟩,⟨2,0x7112966bf31b65daf83c,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x15ca984400aeb48d27e2c,0x100102111100,[.raw 2 0x37df55f 10 0x1340132012c06012b02]⟩,⟨2,0x164ba12b08b49a5e9d1aa,0x1001010201110,[.raw 2 0x1f77f57 12 0x12f020133012c012b022208]⟩,⟨2,0x81638c717ea035442244,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360201340131012b06]⟩,⟨2,0x144fe4146a1896f9de2be,0x1001010100112,[.raw 2 0x1f777d7 8 0x12e020c04013302]⟩,⟨2,0x1ff25aafe419649c45496,0x111001020011,[.raw 2 0x357dff5 19 0x130020539053205310a240220021906180f0f]⟩,⟨2,0x990da828037362753ec4,0x111021000011,[.raw 2 0x357dff5 23 0x1340131012b060539053205310a240220021906180f0f]⟩,⟨2,0x5548b91802a67328c2ca,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b02220401340132012c06]⟩,⟨2,0x42eccf42fe7369e80a22,0x100101211100,[.raw 2 0x37ddd5f 12 0x1340132012c06012b022204]⟩,⟨2,0x5186ae986c05164556fe,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,0x324075b9cdd70fbe9f4b0,0x1000110121100,[.raw 2 0x1fd775f 19 0x539053205310a240220021906180f0f013002]⟩,⟨2,0x19efc380e249fc1bf61f8,0x1000120111100,[.raw 2 0x1fdf55f 23 0x539053205310a240220021906180f0f01340131012b06]⟩,⟨2,0x1b20b92e0ab4282d0ce54,0x110101210001,[.raw 2 0x35dddfd 12 0x133012c012b022208012f02]⟩,⟨2,0x4e387f730562edd1c1fca,0x210010000111,[.raw 2 0x3df7fd5 8 0x131020134020c04]⟩,⟨2,0xc10653e1d699e8930b2e,0x110020000111,[.raw 2 0x35fffd5 19 0x131020539053405330a2b021e021906180f0f]⟩,⟨2,0xb5604099e63a895f8ab2,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17566.length) := [(0x82f7ed211e1638559c4f0,13,43),(0x4c2bff39ff479e4bd59a8,13,49),(0x13c45cb16d4a221a6348c,13,50),(0x43deef2ac1ebe0adeaf74,14,35),(0x4fc8191bf5e622e34ca02,14,49),(0x1500fa84b112ed8fde5d2,14,57),(0xd1a979c2bc9515189772,15,46),(0x3f593bb2d94b4db4d868c,15,49),(0x33561d0e433db334c2a48,15,50),(0x88d5328038a94f6e5ba8,15,57),(0x4573f5b694b86c953c5b4,16,50),(0x2304895e90810b95a9f4e,16,55),(0x8468fcdede3e0b05aee5c,17,47),(0x125460b77ab2e125774c34,17,57),(0x2a982ed7af3dff5d2485c,18,34),(0xd3c6cbde1afee57e13250,18,35),(0xabe10403b2146c7139d30,20,46),(0x116b0e1406e04702646ee,22,47),(0x8104090482b254dd185f2,22,57),(0xcec389bc8b2245236a9c,23,25),(0x1395278c368382880ffc,23,32),(0x1d5e3c5e5147fd5f307a8,24,24),(0x506f4376cdc2cab0c4e2,24,40),(0x802ade9b2becb794fa83c,24,46),(0x6d39c88a408c46128808,24,52),(0x15bcbae2c8a81a24349f8,25,26),(0x41794cb6b4a788063b8,25,29),(0x31518d87221d20f541d6a,25,46),(0x15fb3cce7e506f1b870b2,25,50),(0xb81d2f9ce378d1556ae8,25,51),(0x1093aa32538d2c2e3f06e,25,55),(0xb58224704c8974f863ad2,25,56),(0x6326feda969d130b3e656,26,49),(0x60da63d13ace646bb4be2,26,50),(0xc7f955b385fd6e8d558b2,26,57),(0x54c1da4ad1ff2ca81da10,29,29),(0x17befd1792e033fae7c,29,39),(0x7147bebddbf02d64545a4,29,55),(0x11fb254284523426e5aa06,29,57),(0x7689af8f45202ef9c24c6,30,46),(0x3c5c6400291ea539afcd0,30,50),(0x12df1484f13ab6c95df34,31,32),(0x2dc4bb925e7031dca9ac,31,34),(0x13b9de1ba232746cdd94c,31,49),(0x57fb62324b225b398d240,31,50),(0x2d007fb78c0818a21d174,32,32),(0x5e8922fc7f202952250e,32,39),(0x1187c57709edfaeee946,32,40),(0x22d16b6c667b4705e864,32,42),(0x641dc47240fad063746da,32,46),(0x167790360838701dfb6e8c,33,36),(0x1381e54bd1ba216e8d676,33,49),(0xbddec69781f46fdd035c,35,38),(0x1b4f8b3d61b46090af7aa,35,40),(0x5d7c60784811325d93bfc,36,38),(0xf48544e0db44ca89adb6,36,41),(0x5d0fe61ca1d29b3d54f8,38,57),(0x1da5aac32a3945496f6,39,39),(0x7a82f9fe94dc22d90c1d,39,43),(0x573632ff8d4f604fa6da,39,47),(0x5c826f0fde9759b0e505,39,48),(0xfa2ef11d4ebbacaab0c4,39,56),(0xc826a8a3f7ac7166bf97,40,43),(0x709f23a4c54ede438184,40,46),(0x542924e41506c308b6ea,40,49),(0x8c3b11c0757894d9bcde,40,50),(0x13de1072903321720c7da,40,51),(0x750fc48197aed6e28172,41,46),(0x2287e28c56094e64c5cd,41,50),(0x53d85172d3b4016076ff,41,51),(0x1b7ab4a89ae61786054d,41,53),(0x4d86f265e6db47292f94,42,49),(0x3db17b9c3a8e021710980,56,57)]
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
theorem conclusion : AffineWireTree.Solves t17566 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17566

namespace W113Vega13.C00.N17567
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17567
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17567.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x233b25f48a5384a1103cbe,0x111001020011,[.raw 2 0x357dff5 19 0x1300205380a32052c0a2402190618020f140f]⟩,⟨2,0x2d5b0b100abdfd09090de,0x211011000011,[.raw 2 0x3d75ff5 10 0x1340131012b06013602]⟩,⟨2,0x9324eb80ed0fbd7d9c354,0x110101010021,[.raw 2 0x35dddfd 23 0x538053605320531052b0a240220061d02190f13012f02]⟩,⟨2,0x1362e5138c050668a0f938,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360201340131012b06]⟩,⟨2,0x293e1d37430ab6f4f870b4,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020f380532052e052d052c02210220021804111913]⟩,⟨2,0x1ca916f2af8eea878342ec,0x1001010101120,[.raw 2 0x1f7775f 23 0x12f020538053605320531052b0a240220061d02190f13]⟩,⟨2,0xbde0e525a7060d9266052,0x111001010021,[.raw 2 0x357ddfd 8 0x13002012f022404]⟩,⟨2,0x26556dcb47768c79e0880,0x100102111100,[.raw 2 0x37df55f 23 0xf380532052e052d052c02210220021804111913012b02]⟩,⟨2,0x15be129c1fe3963a34f296,0x210011000011,[.raw 2 0x3df5ff5 12 0x1380131012b060136020904]⟩,⟨2,0x9794eb282672addb8002c,0x100120111100,[.raw 2 0x37df55f 17 0xf380a31021b021a0418020f0f0d012b02]⟩,⟨2,0x11c13fc5a83c3110da9f5a,0x1011010200011,[.raw 2 0x1d77ff5 25 0x12b0222040f380532052e052d052c02210220021804111913]⟩,⟨2,0xfc65191c19b92fdc2bb62,0x110020000111,[.raw 2 0x35fffd5 19 0x131021e381935052b012602180a170a14370f]⟩,⟨2,0x1140b7a9bea9219307c36,0x210010000111,[.raw 2 0x3df7fd5 10 0x1310201360134012b06]⟩,⟨2,0x38882e4b3c607c0fb9886,0x100101112000,[.raw 2 0x37dd5ff 8 0x138020132020904]⟩,⟨2,0x902fa2bdcf96ab256d82e,0x100101211000,[.raw 2 0x37ddd7f 21 0x1380205360531052b0a22021d0218021604150f11]⟩,⟨2,0xd5af0c8304f0b7607775a,0x110101012001,[.raw 2 0x35dddfd 6 0x13302012f02]⟩,⟨2,0xfc426d7d26c4be3e848d4,0x110101011002,[.raw 2 0x35ddd7f 10 0x133020136012e012b06]⟩,⟨2,0x15dba46d7e6e26282416b4,0x110021000011,[.raw 2 0x35fdff5 26 0x1380131012b06012a01290128012701261421141a461801af11]⟩,⟨2,0xcef149a6cca6d0f502c7a,0x1000110121100,[.raw 2 0x1fd775f 19 0x5380a32052c0a2402190618020f140f013002]⟩,⟨2,0xb0c0b6ed66118167e0a58,0x1100101011002,[.raw 2 0x17ddd7f 12 0x1380137013206012e020a04]⟩,⟨2,0x6a9534e0586bc760064b8,0x210010101110,[.raw 2 0x3df7757 12 0x1380131012f020a08013702]⟩,⟨2,0x1c5bfdd2f0420966659722,0x1010020001111,[.raw 2 0x1dfff55 31 0x1320201c838193719357d314b2e322b012704263225281d1419321801af19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17567.length) := [(0x73ac191b9a32de1d88c44,13,13),(0x2910e70a617dc1a7755206,13,49),(0x2913e3cac9186c207f4e06,13,50),(0x4eac6633bd0030c05a5b2a,13,55),(0xe96c9ed250c54321854ac,14,50),(0x4dbfe79ee43e486eb92d60,15,49),(0x17c16def0ec6269630f30a,16,49),(0x1069c94472026d856405b6,16,50),(0x18bccbc7610946447b895c,16,54),(0x1355aa96a3109c7fa20d0,17,39),(0x28ab7db93c9afb4ba6445a,17,54),(0x129306f99664a674d5fcd0,18,25),(0x116dccc757d5a2701222a0,19,53),(0x8bc68c1bf5d37870e0ca7a,19,54),(0x636024dc5c768b874a7c,20,39),(0x31e5c8a9e83abd13a366b4,20,46),(0x2641f822030c7ae87e6810,21,46),(0xc6a927d6b062460a5b014,22,25),(0x2a59fd2a42a59994ab9124,22,35),(0xc1a15ef3a16d680847b0,22,50),(0x611fad6e4a09ee54b2628,23,24),(0xf248fb83f65afee690744,23,29),(0x2d8a065e879d580e7b0424,24,24),(0x13ac476c33ddf88aa0462,24,39),(0x56a61eeb4f5ee9cdd38a0,24,40),(0x95c5c6761c117cae13a8,24,42),(0xc9f99a25fa0f25d2b4b88,25,26),(0x2768e0314377f75a3e108,25,29),(0x17ae9e4f2538a7450eb8,25,40),(0x1ce13d0d0628c9edddeb62,26,49),(0x1008f8ee024bce9143adac,26,50),(0x36c17221fc46602901c90,28,32),(0x8adebbb4cf0dc3211989e4,28,56),(0x1bfb56512b5d1e21a34158,29,29),(0x3b2e222f5410367837a9c4,29,31),(0x23a370059287b9716c738,29,38),(0x26f68597eb7cddbb95a46,29,39),(0x845a670bee9d257d82706,29,41),(0x7a2a4bca8bbdea94a7cb4,29,44),(0x4928e3acbb80ba595756d2,29,56),(0x4e1219f953ae83506dc52e,30,49),(0x5e1662db93a6f6394519b6,30,50),(0xb09b265818e4bfe5b3cc8,31,32),(0x124c8a8e2ad8a54fa8e700,32,32),(0x51b5286a31ad62982ee42,32,42),(0x367d4cfa6537fb9295e90,33,36),(0xbaa185aecd30885f41d72,34,38),(0xd66a806c1687dcf363abe,34,40),(0x166ad7c1bddffa2a28ea42,36,38),(0x65c84b2fadfd2ade11168,36,40),(0x178af7a749c74e486ce41b,38,43),(0xa19085cd3e1686e7b0c0a,38,46),(0x2a92f92e9a2f220a248472,38,56),(0x5b50807f1405d5e318177,39,47),(0x670faf7fcdd99ce338739,39,50),(0xc6d76aeecc2ea8952fb8,39,54),(0xa3ecaecdc67170fed99e,40,43),(0x591f65acf867787738e0c,40,49),(0x1be279fe931722783819c0,40,50),(0x2729903f69b0264ca307d,40,56),(0x166b1e30ea90b08e693be4,41,43),(0x175d7da867c8c2a8e82cf0,41,46),(0x35ade860560b73538aa71,41,48),(0xf7bd907bd09aa1eb1cb0f,41,50),(0x7a1ab96ac0a39d535920,41,51),(0x5e6310f50c8d548ead2c,41,53),(0x1391d8b29e1262d7110457,41,56),(0x99828fc5cb05bb540b638,42,43),(0x22d299f141a30c5dd166d,42,44),(0x35c2b872efddca6f6277a,42,56)]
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
theorem conclusion : AffineWireTree.Solves t17567 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17567

namespace W113Vega13.C00.N17568
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17568
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17568.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2d5ec,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1ab9c,0x120100111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,38969,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0x25644,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,7444,0x110101012001,[.raw 2 0x35dddfd 6 0x13302012f02]⟩,⟨2,92618,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,10173,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013502]⟩,⟨2,30086,0x1021011010011,[.raw 2 0x1f75df5 19 0x532052b0220021d02190218020d0a0f013502]⟩,⟨2,46889,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3c0ca,0x210010000111,[.raw 2 0x3df7fd5 8 0x131020134020c04]⟩,⟨2,79400,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17568.length) := [(1327,0,0),(3208,0,1),(2264,0,2),(2531,0,3),(2691,0,4),(2584,0,5),(3918,0,6),(1646,0,7),(2509,0,8),(2516,0,9),(2496,0,10),(1910,0,11),(3750,0,12),(550,1,1),(1204,1,2),(3423,1,3),(1403,1,4),(3720,1,5),(2844,1,6),(2054,1,7),(2919,1,8),(2918,1,9),(3466,1,10),(1498,1,11),(3886,1,12),(1360,2,2),(3941,2,3),(1382,2,4),(3244,2,5),(2120,2,6),(2108,2,7),(2711,2,8),(2708,2,9),(3692,2,10),(2948,2,11),(2456,2,12),(639,3,3),(3923,3,4),(2347,3,5),(1545,3,6),(3065,3,7),(1902,3,8),(1943,3,9),(1721,3,10),(3381,3,11),(1913,3,12),(0x10cc68,3,24),(0x173598,3,50),(0x36e5c1,3,53),(871,4,4),(3218,4,5),(3409,4,6),(527,4,7),(2919,4,8),(2900,4,9),(3475,4,10),(1869,4,11),(5034,4,12),(1348,5,5),(3506,5,6),(1698,5,7),(1906,5,8),(1953,5,9),(1990,5,10),(2528,5,11),(2784,5,12),(1194,6,6),(3312,6,7),(2100,6,8),(2097,6,9),(1736,6,10),(1868,6,11),(2110,6,12),(1681,7,7),(4142,7,8),(4151,7,9),(4254,7,10),(2178,7,11),(2420,7,12),(0x9bc93,7,29),(0x2650e1,7,50),(1531,8,8),(3085,8,9),(2484,8,10),(2894,8,11),(1634,8,12),(1536,9,9),(2477,9,10),(2927,9,11),(1647,9,12),(977,10,10),(3570,10,11),(630,10,12),(1841,11,11),(2694,11,12),(0x1e5ce,11,50),(1816,12,12),(0x5acf6,13,46),(3665,15,24),(4095,16,24),(0xc8b89,16,50),(43397,17,47),(0x93473,17,52),(72272,18,25),(0x8179f,18,36),(31391,18,43),(0x2d122,18,47),(26649,18,51),(11587,18,52),(67453,19,47),(0xd18b6,21,36),(0x71106,21,47),(55069,22,36),(39575,23,36),(0x43f05,24,25),(34095,24,30),(0x6fd29,24,34),(0xdb3e0,24,35),(0x1563eb,24,36),(41425,24,47),(0x22fd9,24,49),(53309,24,52),(0x7f581,24,53),(57654,25,31),(0x4c0d1,25,36),(96846,25,46),(27321,25,47),(0x5a376,25,49),(0x33d61,25,51),(0xcc970,25,52),(52288,26,52),(0x107b70,29,36),(7858,29,40),(0xaedcc,29,44),(5837,29,47),(0x344d9,29,49),(0x7afc8,29,52),(0x13fe66,32,36),(0x463f4,32,47),(0x8a4ac,32,49),(0x26722,32,52),(0xd7406,35,51),(0x6e130,36,43),(0x2daa12,36,46),(0x1e8688,36,50),(0x1c406f,36,53),(23156,40,46),(38464,40,50),(0x13ca14,43,49),(0xcdf58,44,47),(0x2a6bd,44,52),(0x1ed7db,44,53),(0x190b65,46,47),(0x3deac,47,53),(0x7da52,49,49),(0xa2440,49,50),(0x16aa16,49,53),(0x251120,50,52),(0x3082fd,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1055,![1,-1,-3,0,-4,0,-1,1,3,3,1,0,1]),(267,![10,-13,-27,0,-40,-3,-13,9,25,25,12,3,6]),(40,![22,9,-14,0,22,-4,-20,40,3,3,-23,7,-23]),(64,![21,24,-36,0,9,0,40,-3,4,4,-17,-39,28]),(1160,![8,-21,2,0,-4,40,-7,3,-22,-22,10,-12,-30]),(698,![7,6,10,13,24,9,17,-40,-17,-17,-16,-10,24]),(193,![3,-25,-36,38,-40,12,29,-16,17,17,27,-24,21]),(61760,![2,1,-3,0,-2,0,-2,-2,1,1,0,2,4]),(445,![8,-4,0,6,-27,38,31,-40,-22,-22,8,-14,6]),(268,![4,-40,2,-4,-15,21,-35,8,0,0,17,5,-11]),(567,![11,15,-30,0,10,-33,-20,17,22,22,-21,30,40]),(388,![2,9,13,0,34,8,-3,-40,-25,-25,-19,8,33])]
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
theorem conclusion : AffineWireTree.Solves t17568 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17568

namespace W113Vega13.C00.N17571
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17571
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17571.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x7781e35481a42f7779330,0x2010010001110,[.raw 2 0x3df7f57 26 0x135024b34193332304b2c022a022901280a1d1418501201c815]⟩,⟨2,0x2051b4e9f4311de28561a6,0x1020010001110,[.raw 2 0x1ff7f57 26 0x135024b34193332304b2c022a022901280a1d501c141801c815]⟩,⟨2,0x289d6f8aa0a3d3db984244,0x1010010001210,[.raw 2 0x1df7f77 23 0x1350205340a2e0f2c0221021d041c04180412040e1413]⟩,⟨2,0xa06cd3a3572b609df19f5,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1ddb219ffc630a51726e27,0x1001010100120,[.raw 2 0x1f777df 10 0x1330201300224020306]⟩,⟨2,0x54717d8d2621d99abe78,0x1001010200110,[.raw 2 0x1f77fd7 19 0x13302053505310a240220041c021902120a0f]⟩,⟨2,0x302c56d35767bf5cea663e,0x110010000211,[.raw 2 0x35f7ff5 21 0x131020a35052e052c052b0220021d021804120511]⟩,⟨2,0x2ee012a8699c32571837c0,0x1000110121100,[.raw 2 0x1fd775f 19 0x53505310a2402200219041802120a0f013002]⟩,⟨2,0x3e81778db0c6e556de689,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,0x8c9df1a572894afb28a56,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b02053505310a220420021d021802120a0f]⟩,⟨2,0x1d034e76884061a03472cc,0x2100100111100,[.raw 2 0x37df55f 19 0xf3505310a2c0a22021d021806120a0f012b02]⟩,⟨2,0x15583f994688bff24fef17,0x1000110100120,[.raw 2 0x1fd77df 10 0x1330224040130020304]⟩,⟨2,0x1035da01b9f559340be272,0x110101011021,[.raw 2 0x35ddd7d 10 0x1300224020306013302]⟩,⟨2,0xbc22afc112b93285089de,0x110101211001,[.raw 2 0x35ddd7d 19 0x53505310a240220041c021902120a0f013302]⟩,⟨2,0x623faab4b886d69461822,0x111001020011,[.raw 2 0x357dff5 19 0x13002053505310a2402200219041802120a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17571.length) := [(0x1ebf210a059159b5b2e036,3,38),(0x11257c424bfecb725e8aa8,3,42),(0x5354a591b641cf11287ff0,13,18),(0x1af9537a9073cc1c350100,13,25),(0xc70d42089aa2553d9ee97e,13,53),(0x12d77003f27158451becd4,14,25),(0x67372606371c839a482f6,14,49),(0x4c4d6c2095eced58a2d4d0,15,18),(0x15d9c496be424c4795e154,15,24),(0x10d151f308bc9390747df8,15,31),(0x4de59dbf4932428f9df55c,15,49),(0x1b92980969079517f94220,16,18),(0x2eecbdf499776888785558,17,18),(0x1b778245f405b55d198a18,18,27),(0x13753baea571b32b5ecb40,18,31),(0x1e08a8a3e409f3d71fa3c,18,39),(0x41194477921ab1a12f4890,19,44),(0x2ac1ce53818845a79163e2,20,46),(0x1addf76d599fdbd3c35040,21,25),(0x166a5653970ae7d8f2ec70,21,30),(0x27fa413c26ac537ba4cf04,22,49),(0xddf89a6f8a0869840abd4,23,24),(0x748c672a1c660dfac7c0,23,30),(0x15aa3e91a50f366ad5bc10,23,32),(0xad3ee4bb71d065b43a28,23,41),(0x220c9056bc5c52acf93170,24,24),(0x140dc4c803787f59bec000,24,25),(0x5783b135869934a814ab4,24,26),(0x5bc9e29d626d7c1ce99a54,24,30),(0x2791a30b389ca0d1e7d3b8,24,32),(0x12464f8c0d3c64e6c4ef00,25,26),(0xe9f83608fa406527a7f9c,25,33),(0x3405ce31bbd3812c2c904,25,52),(0x34508f8cf58091a82f7b68,26,36),(0x181185b98928aeb0699dca,26,49),(0x3213a7b72d65a843412698,26,53),(0x7a681d72c0df0496914a8,27,32),(0x67f4d539be88fe39f44e4,28,30),(0x49a34b2a096ad2c49abe2,28,40),(0x40a369d3e8623bc50ac34c,29,29),(0x310c0263f372b6cb4c28a0,29,32),(0x724352f8b576a5b4e1852,29,39),(0x2fae3f22844913512f334,29,40),(0x3fe6fa8046e77b95f3d32,29,41),(0x3c2386c02899f13e8b39e8,30,32),(0xa01a70248d281b37f18a90,30,52),(0x11426f57575c937c02b3d0,31,32),(0x1b7de767491573acdf0474,31,33),(0x3c0f2a9aa983d307b032,31,40),(0x27069cbfc1509703d4478,32,39),(0x3303befd49bc0dc83c608,32,40),(0x990783ea81e7f5de20a7e,33,44),(0xa8aab727f26529ef6d0620,33,49),(0x18db22ae90358afdb0046,34,42),(0xf2499940d78753345a314,35,38),(0x10f6e3922281ceaf2d5f38,36,38),(0x132da36cd30979560097c,36,42),(0x607e66f7a40a1b341af0f,38,44),(0x142db486becadb979c23ad,38,53),(0x221937cd66e830ee1044,39,39),(0x3a6f63165babcf6049d18,39,43),(0x332f544382d66334ea9f3,39,44),(0x2ddbf309ce4213e26cfbd,39,51),(0x110fd368af859dcb3bbc,40,40),(0x127a5b59144158b8851289,40,43),(0x3b7bc11b29e7bff0830a9,40,45),(0x13aaeae192485e379609ba,40,46),(0x14f9d3810cea9d870ede2,40,48),(0x739d6d82a33875b1335c8,40,49),(0xc7e2b97b63c895973a2fd,41,44),(0xbe333a4b3095da664b2c0,41,46),(0x74bc8f8ea8a9d91941967,41,53),(0x104932f19cab9274fa9ff2,42,44),(0x14c7b93aca8498bd4c7582,42,46),(0x4bbc84e24dde470228af2,42,47),(0x345e8e519bd97dfc47d3a,42,49),(0x1c22c4a96bc11a6f40e83c,42,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t17571 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17571

namespace W113Vega13.C00.N17573
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17573
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17573.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x722a3,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,40304,0x11012001011,[.raw 2 0x3d77f75 10 0x136020304012c020c04]⟩,⟨2,13095,0x1001010100120,[.raw 2 0x1f777df 10 0x1330201300224020306]⟩,⟨2,30853,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x22299,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,0x24da1,0x1010010000112,[.raw 2 0x1df7fd7 8 0x134020135020304]⟩,⟨2,0x19179,0x1010010001112,[.raw 2 0x1df7f57 6 0x13202013502]⟩,⟨2,17380,0x110101011021,[.raw 2 0x35ddd7d 10 0x1300224020306013302]⟩,⟨2,37097,0x1010010000211,[.raw 2 0x1df7ff5 25 0x13402053605350531052f052c0220021d0218041114030f15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17573.length) := [(2352,0,0),(4363,0,1),(3905,0,2),(4280,0,3),(4077,0,4),(4690,0,5),(4192,0,6),(4441,0,7),(4392,0,8),(4370,0,9),(4303,0,10),(4495,0,11),(4207,0,12),(2253,1,1),(4385,1,2),(4244,1,3),(4484,1,4),(4203,1,5),(4477,1,6),(4264,1,7),(4301,1,8),(4388,1,9),(4335,1,10),(4277,1,11),(4328,1,12),(0x3181ed,1,52),(2460,2,2),(4347,2,3),(4842,2,4),(3844,2,5),(4711,2,6),(4163,2,7),(4291,2,8),(4407,2,9),(4372,2,10),(4132,2,11),(4539,2,12),(2199,3,3),(4343,3,4),(4381,3,5),(4360,3,6),(4374,3,7),(4371,3,8),(4372,3,9),(4396,3,10),(4396,3,11),(4366,3,12),(0x9f7f9,3,15),(0x4e320,3,17),(0x2120f0,3,22),(0xb224f,3,24),(0x2a5b05,3,37),(0x24df20,3,46),(0x36ef6f,3,48),(2307,4,4),(4009,4,5),(4497,4,6),(4202,4,7),(4301,4,8),(4301,4,9),(4356,4,10),(4152,4,11),(4418,4,12),(0x22028e,4,50),(0x47061,4,54),(2396,5,5),(4078,5,6),(4525,5,7),(4395,5,8),(4366,5,9),(4310,5,10),(4571,5,11),(4245,5,12),(2219,6,6),(4201,6,7),(4327,6,8),(4301,6,9),(4361,6,10),(4259,6,11),(4369,6,12),(2231,7,7),(4374,7,8),(4341,7,9),(4363,7,10),(4420,7,11),(4280,7,12),(0xf7766,7,34),(2178,8,8),(4352,8,9),(4382,8,10),(4394,8,11),(4365,8,12),(2153,9,9),(4320,9,10),(4347,9,11),(4322,9,12),(0x5ea67,9,25),(2192,10,10),(4349,10,11),(4413,10,12),(2220,11,11),(4322,11,12),(0xc784f,11,29),(2190,12,12),(0x3cea2,12,18),(0x3b35a9,12,44),(0x1baf19,12,48),(0x461172,12,50),(0x825e0,13,46),(0x5ac1c,13,48),(0x23029,13,54),(73478,15,49),(0x35608,15,54),(0x9d316,16,49),(0x27f3f,17,47),(0x245c05,18,36),(0x17e630,18,51),(19047,20,25),(0x120c74,20,36),(0x4ad35,20,49),(0x9dd98,22,36),(0x77650,24,34),(0x137d94,24,36),(55311,24,46),(0x9920e,24,49),(0xb9a46,24,51),(0xb9a65,24,54),(0x43e54,25,29),(0x90d44,25,34),(10859,25,39),(26918,25,40),(1034,25,43),(0x36794,25,47),(0x5b8ca,25,50),(0x2ca07,25,54),(0x16627b,29,36),(3098,29,38),(4419,29,40),(0x15df97,29,44),(0x5f769,29,47),(56641,29,49),(0x28b77c,32,36),(0x5e202,32,44),(0x115e62,32,47),(0x1c324,32,51),(0x5f6fc,33,51),(0x16b879,34,36),(58051,34,40),(0x1aa10e,34,44),(0x1c487b,34,49),(0xd99fe,34,54),(27686,35,38),(0x2ca8ca,35,44),(0x19d7cd,35,52),(0x3b3676,36,47),(0x217805,36,52),(0x4adc92,36,54),(5509,39,48),(0x2c32a,43,49),(0x64a87,44,48),(0x2bf06b,44,52),(0x87572,47,47),(0x441c3,47,52),(0x92c0d,47,54),(0x14aca9,49,52),(0x34611d,49,54),(0x654c1,50,52),(0x303470,51,51),(0xff967,51,54),(0x1af08f,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(62674,![2,1,1,0,-3,0,2,-4,0,0,-2,2,3]),(64296,![2,2,-2,0,2,-4,-2,2,2,3,-3,2,2]),(645,![26,-8,-40,0,-26,34,-17,14,3,1,-4,13,-7])]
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
theorem conclusion : AffineWireTree.Solves t17573 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17573

namespace W113Vega13.C00.N17579
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17579
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17579.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x6326356803bcd80388a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x513e320ae00bd5084ca,0x1001010100120,[.raw 2 0x1f777df 10 0x1330201300224020306]⟩,⟨2,0xb0759f2242a663a77b8,0x1001010100210,[.raw 2 0x1f777f7 19 0x133020537053202210220021d021802120a0f]⟩,⟨2,0x104a90a9b9cc042d824,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0x125dc3600d54c43e6bec,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xd567ba5f6461a66734,0x110101011021,[.raw 2 0x35ddd7d 10 0x1300224020306013302]⟩,⟨2,0x138cd118215a5a5ae9fc,0x110101001210,[.raw 2 0x35ddf77 25 0x13b020a3705360a3519340f30052e142302190e1804121e15]⟩,⟨2,0x7551e83d207a0c97df4,0x110101001120,[.raw 2 0x35ddf5f 8 0x13b020139022204]⟩,⟨2,0x13c40e9e922a7fe0b9a4,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,0x12e5720e8d76bb992144,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x75f453cab93376501f4,0x1001010110021,[.raw 2 0x1f775fd 8 0x139022204013b02]⟩,⟨2,0xb7cc02f7b10d4936ad4,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0xaf51af0eed9c751fe0,0x1001011010021,[.raw 2 0x1f75dfd 8 0x13902013b022204]⟩,⟨2,0x15a2c92c61d443517f80,0x1010010000112,[.raw 2 0x1df7fd7 8 0x134020135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17579.length) := [(0x232b497f1fca5702a96,3,38),(0xc39afbdc3c1d881eaa0,3,40),(0x425d09416c333e4f3e,3,42),(0x80e030a8785b2803710,13,13),(0x3494b3e050eab573424c,13,49),(0x1262ce0bca3e3f6ccc94,13,51),(0x11d472d8f80e827c580c,13,54),(0x20a889c4449c1246fca8,13,57),(0x1a6c4be655ba985238,15,18),(0x2f7e5ae3e499bbd30c90,15,49),(0xca387b99040c8873dd8,16,18),(0xd831a071e13ebe07800,16,24),(0x32cd0fb550dbbbdc13a4,16,55),(0x105df394af4f1e0f16cc,17,56),(0x148f8c28ada7ecef924c,17,58),(0x10957662d96f303a8e8,18,24),(0x51b5d167f9e8ae5498,18,40),(0x42767abbc91daab33640,18,54),(0xe8047bfdf5c73584ae0,18,56),(0x3373b9ad7873f929f22c,18,57),(0x6a600d60549f9e783550,20,36),(0x2570d120c0cf4b0f5808,20,55),(0x3e0dd049925e9fd2c8f0,21,35),(0x833246f18aa37b6ab98,21,36),(0x2fa449c8ed84c568bce4,22,47),(0x8dd0821db0359287188,22,51),(0xab03cd93341b802baa4,22,56),(0xf7cbbd05594fb0f9008,23,36),(0x156cc71e87e9246cc44,23,40),(0x160e53e3dec70a4e9808,23,52),(0x84aaf07a62b7133625c8,24,34),(0x53df44d45a113f69338,24,36),(0x47c553bdfef0d5117c,24,40),(0xa2b977cdf78db7d4dbc,24,56),(0xa44388bef4c1f647b58,25,29),(0x138dd31ffc360dc1a8c,25,38),(0x1b95f33fe52de3f4a18,25,40),(0x159cf1fbd886e0642ce4,25,48),(0x1255b7d4008286a62cbc,25,51),(0x2d715319eb0946480544,25,52),(0x42b5b07c59c29a8b48,26,34),(0x33936a5bf05deb9eb30,26,49),(0xae600a6cc83dd516d1c,26,51),(0x1bca7ada81cf2286c884,26,52),(0x23b182cf0595b11ce4f4,26,54),(0x820a21273c1be3a1328,28,32),(0x39ab6d5e1bb3a1c12ac,28,40),(0x42e863516dbcef5560a,28,56),(0x26c22b331842b3fd16e6,28,58),(0x1b55104c951d60d0d6c8,29,44),(0x1b9d9bc4d47a611cb2bc,29,55),(0x117502130cb55750c800,29,57),(0x259d60874668db983804,29,58),(0x3402ed87db0b64615390,31,52),(0xb336817b3e3b7d321e4,31,59),(0x9b594acc3734fab8d040,32,36),(0x2a4e46cd6eaf5fe80,32,40),(0x83742424865048fc738,32,55),(0x3d254741eb7f0405744,33,58),(0xf5e5988a59a28f9a08,35,38),(0x1c34afe568eeb90ec8,35,42),(0x7e8381aaeb2fc20c35a8,35,46),(0x6d3fbd11ecb08999280,36,38),(0x26a2cb6bf638025a68c,36,42),(0x1d91e5d972eefe2b56a,38,43),(0x16b21648d2db128fa6,39,43),(0x5dfbf66c251991acc83,39,47),(0x18b7d3c3fe9e6428cb7,39,51),(0x28bb4336758858c6274,39,59),(0x3577e83f376c5a6d33a,40,46),(0x59fe360562220bb7426,40,47),(0x14976740afa57a9321a,40,59),(0x470bdcaf049bb03ec4,41,51),(0x9d68f7f5b506649c284,43,44),(0x66defdcb4bbfa857e01e,49,50),(0x2595c01c5ff96ee6a5b4,49,54),(0x25f6016980a770a26eca,51,51)]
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
theorem conclusion : AffineWireTree.Solves t17579 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17579

namespace W113Vega13.C00.N17580
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17580
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17580.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x4012f471713914984,0x1001010100210,[.raw 2 0x1f777f7 19 0x133020537053202210220021d021802120a0f]⟩,⟨2,0x7f5ee29c5cf9d4e83,0x1001010100120,[.raw 2 0x1f777df 10 0x1330201300224020306]⟩,⟨2,0x1a13027131dd84239,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x78c6d2e69d3b38644,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0xa00b2f6a3ac55905c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x6bb6efd6110949c00,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xa913e3678238d1bd,0x1000110100120,[.raw 2 0x1fd77df 10 0x1330224040130020304]⟩,⟨2,0xf88e3316bd676e2db,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,0x213aac97652cc6ac8,0x1011010000211,[.raw 2 0x1d77ff5 10 0x134020904012c020304]⟩,⟨2,0x4537e85f96dd897e2,0x110121000110,[.raw 2 0x35ddfd7 10 0x13a020604013b020304]⟩,⟨2,0x11347d233b2d0e002,0x110121001110,[.raw 2 0x35ddf57 8 0x138020604013b02]⟩,⟨2,0x968973deb07ce66b0,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13b020138020604]⟩,⟨2,0x2b9a2889f054ae95c,0x1001020111001,[.raw 2 0x1f7f57d 10 0x13b020304013a020604]⟩,⟨2,0x4e4ebcc1f76fd1304,0x110120000110,[.raw 2 0x35dffd7 23 0x13a020a3b0a390537052b142302200617021128031e13]⟩,⟨2,0x2bcc92fad3af3d4ca,0x111001010021,[.raw 2 0x357ddfd 8 0x13002012f022404]⟩,⟨2,0x117c0511836c144e,0x111001011021,[.raw 2 0x357dd7d 10 0x1300203040133022404]⟩,⟨2,0x727734ccac39185c,0x110101210001,[.raw 2 0x35dddfd 23 0x53b0537052b14240a230a220420041d02120f13012f02]⟩,⟨2,0x76d7cad36368e6fc,0x110101211001,[.raw 2 0x35ddd7d 29 0x53b053705320f3001286e24462308210420121c02121e035519013302]⟩,⟨2,0x4e820086032b54174,0x1010010000211,[.raw 2 0x1df7ff5 21 0x1340205370a2f0a2c041d021c0218021114030f11]⟩,⟨2,0x8d25e9c4b6bcd1bcc,0x1010010000112,[.raw 2 0x1df7fd7 8 0x134020135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17580.length) := [(0x2ea554d665753c172,3,38),(0x42eb68d5b4c35b30,3,39),(0xa762aaeebb8cfc464,3,40),(0xbc1f421ac36acd5e4,13,47),(0xa6cb04cd8fa2ccad0,13,48),(0x263cfefb8eccc9be64,13,49),(0x6319aebdde270d8d8,13,50),(0x7199654a9cdac1994,14,57),(0x107d0959fc7de55f0,15,49),(0x1f82928cfa2640258,16,24),(0x150d5196b18648ac28,16,47),(0x27e266614842bb3b84,16,55),(0x14d02afd9f93ffe4f8,17,36),(0x112f227fbc6b77eb4c,17,57),(0x153737f86151434c4,18,39),(0x6ff64fff77a7f87d0,18,54),(0x1781a42ed720bc9c02,18,56),(0x2efcb7fe11a6d75ac0,18,57),(0x794cdfa905cb8105e,18,58),(0x17920365718ef97d6c,19,54),(0x44337c208bfb062430,20,36),(0xf51903aa127d7c370,20,55),(0xf501b56fed055f1a4,20,56),(0x8368005e881f186f8,22,25),(0xf05b1b085624587c0,22,35),(0x9eef05eb2cae1aa4,22,47),(0x7dc28c25a3169382c,22,56),(0x27d5293f72a388df8,23,32),(0x293dd0593c23f64c18,24,34),(0x1b0fec94283d995e38,24,36),(0x5af56d41abc708cd8,24,50),(0x5a15696830cb547a8,24,59),(0x273f514db0cbc15c8,25,32),(0x11526f07561132bc4,25,38),(0x14471594cf446dad44,25,43),(0x24c13cf49a199c4800,25,52),(0x14efd55b00b184b8e,26,47),(0x18c389ad805d7b4f44,26,50),(0x21a85141d39d5122d2,26,51),(0x3821e3520b57b8a258,28,36),(0x3bfe3561d9c49d84,29,39),(0xd1a1aaa2941fcba88,29,44),(0x62f355290183db714,29,54),(0x1d09bb85c38d017ddc,29,55),(0x1edc255c21bc0d6cb8,29,58),(0x69c2e237acf756b40,30,32),(0x11dc13d997ce052256,31,50),(0x342403e85a6d7bb40a,31,52),(0x1d33a8d33b6fa86a8,32,32),(0x3dfeee463b3f779e8,32,36),(0x4275fec323e6bd80,32,40),(0xd73ca4494817d5460,32,46),(0x12ebac35826b73ff3c,32,55),(0x3ace2ced7b66a9e0c,35,38),(0xae5f3dbe94be0672c,35,46),(0x3a68a29388c3d36c,36,38),(0x3dad2d6a440c8487c,36,39),(0x6391a100c15ba5a8,38,46),(0x6b75e089b8d0b354,38,49),(0x36509bcf58d5ec9a,39,39),(0x3e239bc16a4126494,39,46),(0x1b5561ec915883b78,40,43),(0x21a41407c4ed2fd6e,40,46),(0x387979bc27798fd8,42,58),(0x5035803234e1d48de,43,55),(0x1bf4bafd4531594ffe,47,47),(0x7b75ad33148fe71e02,48,57),(0x327b8033d132762914,49,54),(0x21d848d72915d5c9b2,50,54),(0x2e5b9cb1b3e7ad9ef4,52,55),(0x33c8189dcd546b4aee,54,54),(0x3a84fc562140be8782,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17580 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17580

namespace W113Vega13.C00.N17581
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17581
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17581.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x898facc3187c711ddd872,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,0x1548d3f93a39d8b4dbcbe,0x1001010200110,[.raw 2 0x1f77fd7 25 0x133020a3a0538053101283c24322308210220021d0a1c3715]⟩,⟨2,0x3b6a5af59baf60e4ccda4,0x1001010100210,[.raw 2 0x1f777f7 19 0x133020537053202210220021d021802120a0f]⟩,⟨2,0x5bc95aef5a86dcc4f10b2,0x1001010100120,[.raw 2 0x1f777df 12 0x13302013a01380130022408]⟩,⟨2,0x4d27865107c916c6ca1e4,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0x1fc0cf6a88f2b4362cde6,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x734e7f6791171ef1c8e4a,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013a0138012c06]⟩,⟨2,0x3b8706ac77cdf4b70706e,0x110120001110,[.raw 2 0x35dff57 28 0x138024b3a4b37193532341933192c042801260a1d46191e1801fa17]⟩,⟨2,0x3b502837d7e472b034042,0x110110002110,[.raw 2 0x35d7fd7 6 0x13802013a02]⟩,⟨2,0x3896e5c62c4f1f8a4a600,0x110112000110,[.raw 2 0x35d7fd7 10 0x138012c012b06013a02]⟩,⟨2,0x7024a05cbeadf5369db0a,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x209945bea88fd978e68b4,0x110010000112,[.raw 2 0x35f7fd7 19 0x131020a3a0a24011d011b0118011401120a0f]⟩,⟨2,0x10141ff327c84a3d34f72,0x1011010000211,[.raw 2 0x1d77ff5 12 0x134020904013a0138012c06]⟩,⟨2,0xc9413a73fb14b800f1be,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x114783ec963b83625714,0x1001001110021,[.raw 2 0x1f7d5fd 12 0x13a01330130022408013802]⟩,⟨2,0x241678763338130de009c,0x1001001112001,[.raw 2 0x1f7d5fd 6 0x13a02013802]⟩,⟨2,0x23ad640409145bb31c696,0x111001010021,[.raw 2 0x357ddfd 8 0x13002012f022404]⟩,⟨2,0x155f3747d6ac0904186a4,0x1001001110201,[.raw 2 0x1f7d5fd 29 0x553a0a37053550340f331e2e232c01260420121d041810115519013802]⟩,⟨2,0x28fd9d75c7c6b70fa9842,0x1010010000112,[.raw 2 0x1df7fd7 10 0x13402013a0138013506]⟩,⟨2,0xf48e25e39f3bd52ab4a2,0x1010010001112,[.raw 2 0x1df7f57 6 0x13202013502]⟩,⟨2,0x266c9c53ad9adf62b9dea,0x1010010000211,[.raw 2 0x1df7ff5 25 0x134020a3a0a38053705350a2f052c0220041d021802110f15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17581.length) := [(0x4e101ed90df5f61ecd050,3,38),(0x8e4b64933bc0c304876,13,47),(0xb7721647df513e5ccf42e,13,48),(0x181ff2f7311dd586f4c38e,13,49),(0x83fc92a5dd981e09ca912,16,47),(0xff10b154e9875ca794490,16,49),(0x4d7cca958fe8f75819558,17,54),(0xd1ca06ec183cbd7bc8df8,17,57),(0x1fc01ae875fc2b33121de,17,58),(0x3ff91ce23af821ee505a2,18,47),(0x1b783f878a3bfd76bda83c,18,54),(0x322356a1a913bfb9682468,20,36),(0x190bb3fea86612a8f866,20,40),(0x1029acaed03eadf05027d2,20,55),(0x77765feef4c45532f36ce,20,56),(0x11bb86878e53f36315d240,22,35),(0x13703067536982b88db54,22,36),(0x18149e762e26fb46ffeec,22,55),(0x573c203616ed7cbe44ce,22,56),(0x8281cedbd8990a8fcb88,24,24),(0xc03ae4b47ca413fe8b458,24,25),(0xd8b231fe6fb16620c6fd0,24,35),(0x7fa40142451a92d9ca660,24,36),(0xae83bc58df7ab5f10c9a,24,40),(0x45f150bfd6db42a2eb774,25,32),(0xba29a5ffbf1c572e1a938,25,47),(0xa789284e18e682934cf24,25,50),(0x20132597328d07e06b0926,25,52),(0x1a5ad4e0383c1aa7e3c69a,25,55),(0x15a82fb5ba5381a9e90c88,25,58),(0x191c241bc01d44dfdf9014,26,51),(0x1359de9a9a17d12506a6e2,26,52),(0x8a0492e4b8956ffed4fcc,27,35),(0x4cf68fb5230fa2d4baeaa,28,56),(0x2a04a430d06552f17ff9cc,29,36),(0x12306549db83c40406f2c,29,39),(0x18ca0a69e981b487450364,29,44),(0xdbc658d72b1a3f69afe22,29,55),(0x2b78352c4896fd4971ef0,30,32),(0x22bfcbaacea17e19b2cd9c,31,50),(0xb1846633e64c4b0fe2ca4,31,52),(0x6596dc2c21e04864c5b76,31,58),(0x4519298852afc146e4970,32,32),(0xb930748a779ced2c982f8,32,36),(0xeced05f08cdeebef64420,32,46),(0x1b4b5752d7e911673ef09a,32,55),(0x75b0b3433d428ef676bfc,33,54),(0x494bc5c60bed66856b9bc,33,55),(0x24ca17dfbaef5b0060f36,33,57),(0xe5a35ac2564500b5f6d4,34,40),(0x3aa041095742eb20fc09c,35,38),(0x122f03398d5f31be36f7ea,35,46),(0x7d3eea39e378222b99e38,36,38),(0x2b6a05a05c80ba2d6f1f3,38,56),(0x6469ce84493d4ad4f59,39,39),(0x155eabdd1d84504cc2877,39,47),(0x11f732472956e7c6379c8,39,49),(0x4250094421b9836182d35,39,51),(0xd577b8ae04faeb50964c,39,55),(0x3a0d288c0eb9e16b9cd5e,39,58),(0x319d3b2f7abe356bf1d5c,40,43),(0x1e156de259112d6827433,40,46),(0x238a4cac6f6d9818aa03,40,47),(0x395256cc2595a8761454a,40,58),(0x2db2bef067a211fedff3,42,51),(0x8948b59311ddc1556fbabe,48,57),(0x2e94cc4b34badd2e1db8d1,49,54),(0x1f99adb6a25cb59a922e64,50,54),(0xa3e38b497d78cd2850c38,51,51),(0x2c6febbc68dc10b48f50d1,52,55),(0x14ec1f866221f2134dc9db,54,54)]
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
theorem conclusion : AffineWireTree.Solves t17581 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17581

namespace W113Vega13.C00.N17582
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17582
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17582.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,94979,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,26262,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x22ae4,0x1001010100120,[.raw 2 0x1f777df 10 0x1330201300224020306]⟩,⟨2,78292,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020139020404]⟩,⟨2,0x21fe4,0x1001010100210,[.raw 2 0x1f777f7 19 0x133020537053202210220021d021802120a0f]⟩,⟨2,15329,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,73652,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,6157,0x120100111100,[.raw 2 0x37df55f 8 0x139020404012b02]⟩,⟨2,81815,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,9776,0x110101011021,[.raw 2 0x35ddd7d 10 0x1300224020306013302]⟩,⟨2,60760,0x1010010000211,[.raw 2 0x1df7ff5 21 0x1340205370a2f0a2c041d021c0218021114030f11]⟩,⟨2,59077,0x1010010000112,[.raw 2 0x1df7fd7 8 0x134020135020304]⟩,⟨2,46230,0x1010010001211,[.raw 2 0x1df7f75 21 0x1320205370533052f0a2c041d021c021802110f11]⟩,⟨2,21835,0x1010010001112,[.raw 2 0x1df7f57 6 0x13202013502]⟩,⟨2,0x234a3,0x110100201100,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17582.length) := [(3468,0,0),(6660,0,1),(6908,0,2),(7017,0,3),(6602,0,4),(7296,0,5),(6882,0,6),(6811,0,7),(7099,0,8),(7043,0,9),(7382,0,10),(6840,0,11),(6885,0,12),(0x32c649,0,36),(3878,1,1),(7474,1,2),(7007,1,3),(7902,1,4),(6448,1,5),(7818,1,6),(7137,1,7),(6738,1,8),(6696,1,9),(6458,1,10),(6632,1,11),(6591,1,12),(0x3a3de,1,55),(3600,2,2),(6980,2,3),(7674,2,4),(6554,2,5),(7360,2,6),(7201,2,7),(6826,2,8),(6854,2,9),(6452,2,10),(7047,2,11),(6979,2,12),(3496,3,3),(6986,3,4),(7000,3,5),(6979,3,6),(6979,3,7),(6972,3,8),(6973,3,9),(6976,3,10),(6967,3,11),(6969,3,12),(0xbb519,3,15),(0x75106,3,26),(90318,3,28),(0x110c6c,3,37),(0x804d0,3,55),(3932,4,4),(6554,4,5),(8126,4,6),(7009,4,7),(6630,4,8),(6628,4,9),(6598,4,10),(6163,4,11),(6175,4,12),(3570,5,5),(6248,5,6),(7043,5,7),(7196,5,8),(7216,5,9),(7126,5,10),(7725,5,11),(7617,5,12),(3758,6,6),(7351,6,7),(6765,6,8),(6729,6,9),(6060,6,10),(7226,6,11),(7045,6,12),(0x1c0c9c,6,43),(3439,7,7),(6899,7,8),(6927,7,9),(7115,7,10),(6502,7,11),(6562,7,12),(3535,8,8),(7058,8,9),(7240,8,10),(7012,8,11),(7046,8,12),(3561,9,9),(7246,9,10),(7028,9,11),(7074,9,12),(3458,10,10),(7908,10,11),(7871,10,12),(2950,11,11),(6200,11,12),(0x4d4ad,11,24),(3195,12,12),(0x596c6,12,55),(28080,13,24),(7473,13,43),(42283,13,55),(0x3528d,16,55),(0x83c61,17,36),(0x70607,17,47),(0x30288,17,51),(0x275be,17,56),(2988,18,47),(55132,19,47),(0x37ee6,22,47),(0x29003,23,43),(0x3570a,24,25),(0x157370,24,35),(0x118f08,24,36),(18246,24,40),(87162,24,43),(58291,24,50),(94493,24,52),(81520,24,54),(0x7fb26,24,56),(0x69756,25,29),(12556,25,31),(69753,25,43),(86081,25,46),(0x7d822,25,47),(0x8e5bb,25,50),(0x3d407,25,57),(0xe9fe9,26,36),(2530,26,47),(14337,26,50),(10253,29,51),(0x71463,29,55),(0xdfdc6,29,56),(0x7c897,31,50),(0xe2ccd,32,36),(0x3b2b2,32,55),(15795,32,56),(13415,33,52),(0x31e4d8,35,55),(57024,36,42),(0x45f41,36,44),(0xe276f,36,46),(0x516ac,36,53),(0x89d6c,36,54),(0xca947,36,55),(34695,38,46),(27873,38,56),(51072,40,46),(8738,43,43),(0x4fb6a,46,50),(0x17c558,46,51),(8585,46,54),(0x669b1,49,50),(0x82d23,49,52),(0x38729,50,50),(60830,50,52),(0x94c41,50,56),(0x19a02,52,52),(32059,54,56),(0x612d1,56,56),(0x147115,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(39446,![1,1,1,0,1,-4,0,0,1,1,-4,4,3]),(2762,![3,-2,-3,0,-2,2,-4,1,0,1,0,2,0]),(1090,![10,3,-9,0,17,-17,-18,15,2,2,-25,40,32]),(458,![11,-35,-21,0,-40,24,-34,-8,12,12,26,13,15])]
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
theorem conclusion : AffineWireTree.Solves t17582 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17582

namespace W113Vega13.C00.N17583
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17583
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17583.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1c1d4,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,0x2ed4a,0x1001010100120,[.raw 2 0x1f777df 10 0x1330201300224020306]⟩,⟨2,0x32324,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0x22a37,0x1001010201110,[.raw 2 0x1f77f57 28 0x12f020196387d310329022801fa24322232200a1e141d1e1c01fa15]⟩,⟨2,34772,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,19253,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,24071,0x1011010000211,[.raw 2 0x1d77ff5 10 0x134020904012c020304]⟩,⟨2,0x26ea4,0x110110201110,[.raw 2 0x35d7f57 19 0x5310a22041e021d021802100a030f0f013802]⟩,⟨2,76705,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,18736,0x110110000112,[.raw 2 0x35d7fd7 21 0xa310a24011d011b0118011401120a0f0138020304]⟩,⟨2,12611,0x110110001112,[.raw 2 0x35d7f57 21 0xf310a24021f021d02180214021214030f11013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17583.length) := [(6687,0,0),(14480,0,1),(14307,0,2),(13748,0,3),(14232,0,4),(13699,0,5),(13925,0,6),(14129,0,7),(13408,0,8),(13596,0,9),(14111,0,10),(13298,0,11),(13661,0,12),(6257,1,1),(12713,1,2),(14190,1,3),(13924,1,4),(14203,1,5),(14043,1,6),(14063,1,7),(14254,1,8),(14276,1,9),(13815,1,10),(14406,1,11),(14395,1,12),(6374,2,2),(14161,2,3),(14058,2,4),(14091,2,5),(14128,2,6),(14089,2,7),(14277,2,8),(14204,2,9),(13975,2,10),(14400,2,11),(14249,2,12),(6887,3,3),(13732,3,4),(13710,3,5),(13777,3,6),(13726,3,7),(13789,3,8),(13751,3,9),(13796,3,10),(13796,3,11),(13724,3,12),(0x10591c,3,15),(0x72649,3,21),(0x157a3e,3,37),(0x2c2d93,3,50),(0x87595,3,52),(0x22566d,3,55),(0xd43ee,3,56),(6557,4,4),(13870,4,5),(13627,4,6),(13503,4,7),(14044,4,8),(13972,4,9),(13146,4,10),(14341,4,11),(14103,4,12),(6936,5,5),(13716,5,6),(13782,5,7),(13636,5,8),(13671,5,9),(14051,5,10),(13490,5,11),(13534,5,12),(6845,6,6),(13608,6,7),(13897,6,8),(13821,6,9),(13554,6,10),(14017,6,11),(13858,6,12),(6790,7,7),(13879,7,8),(13832,7,9),(13505,7,10),(13912,7,11),(13830,7,12),(0x87444,7,32),(0x13cb7b,7,50),(6860,8,8),(13686,8,9),(14057,8,10),(13610,8,11),(13637,8,12),(6867,9,9),(13905,9,10),(13670,9,11),(13700,9,12),(0xfe0311,9,36),(6775,10,10),(14017,10,11),(13819,10,12),(6781,11,11),(13682,11,12),(8548,11,24),(6857,12,12),(0x356e6,13,29),(0x8408a,13,47),(0x3499a,13,48),(0xc3e65,13,49),(11605,15,47),(0x4c3c1,17,47),(54162,18,24),(0x29320,18,54),(12949,19,47),(63575,19,51),(28465,20,51),(0x230a3,21,47),(63333,22,47),(0x1a33b,24,25),(0x103895,24,35),(0x39f07,24,36),(19295,24,40),(0xaa7d6,24,49),(2547,25,39),(0x20ae6,25,50),(49648,25,51),(0xa5329,25,52),(73655,25,55),(0x51c23,25,56),(0x3e0c9,28,51),(0x5dbb3,29,35),(3762,29,38),(33183,29,49),(0x964a0,29,55),(7866,30,39),(0x1f4e3d,32,36),(4855,32,39),(0x5e97f,32,43),(0x5dd8b,32,49),(0x2a3f8,32,51),(0x9aa16,32,55),(0x1b7bad,34,36),(24942,34,40),(0x1f3d68,34,51),(0x1dabc3,34,55),(16788,35,39),(0x1bf50,35,43),(0x17787d,35,47),(0x19e738,35,55),(19340,36,46),(0x559db6,36,52),(0x1703d9,36,54),(0x143791,36,55),(0x3dcf3,36,56),(21671,38,43),(24437,39,43),(86560,39,49),(18658,39,52),(832,40,40),(9334,40,46),(18597,40,56),(0xe27fd,43,43),(0xcf760,43,55),(0x4ce3b,46,55),(0x3a0ea,47,56),(0x14f2e4,49,49),(0x16af40,49,50),(0xd71f9,49,54),(0xc71e5,50,55),(0xc2881,51,51),(0x8809d,54,54),(0x1e265b,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(535,![3,-18,-24,0,-24,40,-12,1,0,-3,35,-29,-23]),(471,![29,-18,-9,0,-40,10,-13,-17,17,11,-28,27,14])]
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
theorem conclusion : AffineWireTree.Solves t17583 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17583

namespace W113Vega13.C00.N17585
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17585
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17585.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,49194,0x1010010000112,[.raw 2 0x1df7fd7 8 0x134020135020304]⟩,⟨2,32383,0x1010010001112,[.raw 2 0x1df7f57 6 0x13202013502]⟩,⟨2,0x31c59,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0x20f1a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4d61d,0x110010000121,[.raw 2 0x35f7fdd 8 0x131020137020604]⟩,⟨2,60124,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x1a057,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,8258,0x110010001121,[.raw 2 0x35f7f5d 12 0x1310203040137012c012b06]⟩,⟨2,53625,0x1001010100120,[.raw 2 0x1f777df 10 0x1330201300224020306]⟩,⟨2,34074,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17585.length) := [(7090,0,0),(14294,0,1),(14580,0,2),(14404,0,3),(14487,0,4),(14394,0,5),(14571,0,6),(14464,0,7),(14212,0,8),(14371,0,9),(14527,0,10),(14143,0,11),(14207,0,12),(7185,1,1),(14530,1,2),(14348,1,3),(14381,1,4),(14292,1,5),(14555,1,6),(14422,1,7),(14219,1,8),(14332,1,9),(14509,1,10),(14283,1,11),(14311,1,12),(7172,2,2),(14342,2,3),(14232,2,4),(14116,2,5),(14427,2,6),(14069,2,7),(14516,2,8),(13956,2,9),(14446,2,10),(15019,2,11),(14352,2,12),(7196,3,3),(14379,3,4),(14390,3,5),(14364,3,6),(14389,3,7),(14378,3,8),(14321,3,9),(14366,3,10),(14378,3,11),(14388,3,12),(0x10b0ac,3,20),(0x32703,3,22),(0x31a56,3,40),(0x20b5d,3,43),(0x169a74,3,55),(7307,4,4),(14248,4,5),(14484,4,6),(14279,4,7),(14033,4,8),(14678,4,9),(14281,4,10),(14631,4,11),(14348,4,12),(7356,5,5),(13927,5,6),(14526,5,7),(14582,5,8),(14719,5,9),(13953,5,10),(14107,5,11),(14662,5,12),(7357,6,6),(14111,6,7),(13889,6,8),(14240,6,9),(14690,6,10),(15024,6,11),(14216,6,12),(0xaab91,6,43),(7188,7,7),(14441,7,8),(14679,7,9),(14088,7,10),(14380,7,11),(14519,7,12),(0x28231d,7,55),(7651,8,8),(13801,8,9),(14262,8,10),(14055,8,11),(14553,8,12),(7788,9,9),(13793,9,10),(13743,9,11),(14634,9,12),(0x1c611,9,25),(7474,10,10),(15081,10,11),(14039,10,12),(7026,11,11),(13899,11,12),(0x192bcd,11,55),(7334,12,12),(0x1e9a4,13,43),(0x1e2c8,17,56),(0x457c0,18,55),(0x346ac,18,56),(0x3562b,22,25),(0x6b5fe,23,35),(0x25999,23,36),(0x4416b,24,25),(0x11d270,24,36),(10108,24,39),(81778,24,47),(51502,24,51),(0x59ff4,24,56),(0x29534,25,28),(0x42b42,25,29),(6121,25,32),(0x56607,25,43),(0x26101,25,46),(82827,25,48),(0x3f66f,25,50),(0xe7629,25,52),(0x128b9a,28,36),(0x782c3,29,56),(0x237f0,30,32),(0x23a6e,30,43),(0x2fa11,31,35),(58733,31,43),(15025,31,55),(0xcaede,32,43),(99463,32,46),(0xab9c4,32,56),(0x3a0a2,33,56),(0x69fcd,35,36),(0x1be476,35,44),(0x2ee2f,35,46),(0x1be265,35,52),(5916,36,40),(0x1f6eff,36,43),(0xa8855,36,46),(0xea938,36,52),(0xc8f5f,36,55),(15480,38,46),(327,38,47),(2232,38,51),(62456,39,46),(2224,39,50),(11716,40,43),(31252,40,46),(864,40,47),(39855,40,49),(6944,40,50),(2120,40,55),(0x1759a5,43,43),(0x81a22,43,56),(0x138e7e,44,55),(0x22c20,45,55),(0xf6950,46,56),(0x1b3b8,47,47),(0xcf512,47,50),(0x1a8f1,47,54),(0x98353,47,55),(0x18724,48,56),(0x6e174,49,55),(0xc507e,50,56),(0x2cdaa,51,54),(0x2d8c47,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(875,![5,25,10,0,-5,-22,10,-24,-2,-2,-29,40,37]),(14492,![3,-1,0,0,-4,4,-2,0,-3,-4,2,1,2]),(670,![6,3,18,0,16,-25,37,-12,-30,-28,40,21,-33]),(477,![14,13,-21,0,-15,-5,-19,-14,11,11,-24,40,23]),(1518,![10,-24,-3,0,6,-1,-40,19,-3,-3,8,-13,19]),(2091,![3,1,-13,0,14,4,7,6,-32,40,-11,-7,3])]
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
theorem conclusion : AffineWireTree.Solves t17585 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17585

namespace W113Vega13.C00.N17586
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17586
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17586.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,79624,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0x195d5,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,35703,0x1011010000211,[.raw 2 0x1d77ff5 10 0x134020904012c020304]⟩,⟨2,0x251a3,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x201c4,0x110010000112,[.raw 2 0x35f7fd7 21 0x131020f380a24021f021d02180214021214030f11]⟩,⟨2,15865,0x1010010000112,[.raw 2 0x1df7fd7 8 0x134020135020304]⟩,⟨2,0x1b573,0x110110200110,[.raw 2 0x35d7fd7 36 0x323702933302ac3101290628032702de240196224620321e461d1e1802f7190138020304]⟩,⟨2,53446,0x110110201110,[.raw 2 0x35d7f57 17 0x5370a31041e021c021802100f0d013802]⟩,⟨2,8791,0x1001010200110,[.raw 2 0x1f77fd7 25 0x133020538053101283c24322308210220021d0a1c14033715]⟩,⟨2,28235,0x1001010201110,[.raw 2 0x1f77f57 28 0x12f020196387d310329022801fa24322232200a1e141d1e1c01fa15]⟩,⟨2,0x1cb32,0x1001010100120,[.raw 2 0x1f777df 10 0x1330201300224020306]⟩,⟨2,70699,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,56657,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,34050,0x1001001211001,[.raw 2 0x1f7dd7d 36 0x138020304323702933302ac3101290628032702de240196224620321e461d1e1802f719]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17586.length) := [(6487,0,0),(15873,0,1),(15101,0,2),(14570,0,3),(15234,0,4),(13509,0,5),(13973,0,6),(13418,0,7),(15299,0,8),(14885,0,9),(14196,0,10),(15899,0,11),(14484,0,12),(7199,1,1),(13062,1,2),(14505,1,3),(14135,1,4),(14296,1,5),(14486,1,6),(15855,1,7),(13296,1,8),(15770,1,9),(14813,1,10),(13044,1,11),(15339,1,12),(7595,2,2),(14497,2,3),(13823,2,4),(16254,2,5),(14532,2,6),(15078,2,7),(13678,2,8),(13622,2,9),(13857,2,10),(13500,2,11),(14085,2,12),(7205,3,3),(14604,3,4),(14441,3,5),(14452,3,6),(14414,3,7),(14493,3,8),(14423,3,9),(14458,3,10),(14482,3,11),(14404,3,12),(0x68ffb,3,17),(0x55ea3,3,24),(31683,3,38),(0xfdcc8,3,50),(7238,4,4),(14474,4,5),(13883,4,6),(15119,4,7),(14664,4,8),(14641,4,9),(14502,4,10),(13959,4,11),(14732,4,12),(7882,5,5),(14066,5,6),(13996,5,7),(14291,5,8),(13709,5,9),(13387,5,10),(14902,5,11),(13794,5,12),(8121,6,6),(13664,6,7),(14707,6,8),(13983,6,9),(15383,6,10),(15346,6,11),(14557,6,12),(6886,7,7),(14405,7,8),(0x189ae0,7,9),(13681,7,10),(15430,7,11),(14646,7,12),(0x11a542,7,29),(0x1fd9b,7,32),(1056,7,48),(0x2a2bd0,7,50),(0x21af2b,7,52),(0x8b255,7,55),(0x99ee0,7,56),(7956,8,8),(13226,8,9),(15386,8,10),(14409,8,11),(13891,8,12),(8305,9,9),(14316,9,10),(13789,9,11),(15486,9,12),(0xa2e234,9,36),(7713,10,10),(15403,10,11),(14636,10,12),(6576,11,11),(14251,11,12),(0x7ee8c,11,24),(7430,12,12),(0x4c7c6,13,49),(0x1b3e7,13,55),(0x26c52,15,49),(0x4d530,16,47),(1106,17,39),(0x28406,20,47),(0x15d8b2,24,35),(0xc3f5f,24,36),(14538,24,39),(19563,24,40),(0x2899b,24,49),(75928,25,32),(0x659a6,25,52),(63679,28,51),(6604,29,39),(11136,29,40),(0xa4cf4,29,49),(17611,29,51),(93926,30,51),(0x58ec3,31,35),(2929,31,40),(71754,31,47),(0x18d0b5,32,36),(34799,32,39),(0x101a07,32,49),(526,33,39),(0x21847,33,49),(0x452e4,34,36),(0xa74e0,35,43),(26524,36,38),(0x2bf60a,36,50),(0x57fd2,36,51),(0xac783,36,52),(0x137ee6,36,55),(13240,38,46),(32345,38,55),(6710,39,44),(3989,39,46),(0x22c64,39,49),(9164,39,54),(20874,39,55),(16573,39,56),(31884,40,47),(0x39b98,43,43),(0xac700,43,47),(0x6315d,43,51),(26084,43,52),(0x27b15,44,55),(0xabb33,46,51),(0x424b9,47,50),(0x8e802,48,49),(0x83063,49,49),(0x155586,49,50),(0xc9865,49,52),(0xfe2ce,49,54),(0x53e90,49,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(12126,![2,0,1,0,-2,-2,0,-2,1,1,-4,4,2]),(2188,![1,-12,12,0,15,16,-40,-3,22,-17,-21,4,-16]),(2075,![3,-16,-13,0,2,-18,22,-20,40,-33,29,18,-12]),(276,![26,-29,-3,0,-28,26,-37,-15,17,-17,-31,40,26]),(1281,![39,-35,-18,0,-19,21,15,31,-20,-9,11,-40,1]),(69508,![1,1,2,0,-2,-1,-3,-4,4,-2,-4,3,3]),(440,![2,34,-30,0,18,-40,-19,3,9,37,8,4,16])]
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
theorem conclusion : AffineWireTree.Solves t17586 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17586

namespace W113Vega13.C00.N17591
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17591
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17591.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1248ae2c94ec6d5767ae78,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340132012c06]⟩,⟨2,0x7c967fd6f906ccdfcd792,0x1001010100120,[.raw 2 0x1f777df 12 0x13302013401320130022408]⟩,⟨2,0x2513805a1923cb44fdc50,0x1001010200110,[.raw 2 0x1f77fd7 21 0x133020538053201283c243223082102200c1c3711]⟩,⟨2,0x53cfe405fb88fa1a7c8ac,0x1011010201011,[.raw 2 0x1d77f75 12 0x1340132012b022208012c02]⟩,⟨2,0x2eb31782b67964d43fd24,0x110101011021,[.raw 2 0x35ddd7d 12 0x13401320130022408013302]⟩,⟨2,0x56895daa9824e5e8530f2,0x100102111100,[.raw 2 0x37df55f 10 0x1340132012c06012b02]⟩,⟨2,0x1824a8868d93ba6de736,0x110101211001,[.raw 2 0x35ddd7d 21 0x538053201283c243223082102200c1c3711013302]⟩,⟨2,0x79df4296f1784626a3b8e,0x101001020011,[.raw 2 0x377dff5 19 0x1380205320a24022002190418020f140a0f0f]⟩,⟨2,0x10b3ba0528cd132ee1271e,0x101001010021,[.raw 2 0x377ddfd 17 0x1380205320a2402200219041402100f0d]⟩,⟨2,0x48bf6fd0b48255bb2ab4e,0x100102110100,[.raw 2 0x37df5df 10 0x12c0201340132012b06]⟩,⟨2,0x5c65240f8f30fb19dd30,0x1000110100120,[.raw 2 0x1fd77df 12 0x13302240401340132013006]⟩,⟨2,0xe24bb654123efcd2e5b1a,0x210010000111,[.raw 2 0x3df7fd5 8 0x131020134020c04]⟩,⟨2,0x21c41a3e765badb8ab006,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1350224022306013402]⟩,⟨2,0x283c60474f26abc2f6aa0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13502013402]⟩,⟨2,0xad5494c9a22a810f9c82,0x1100101111200,[.raw 2 0x17dd57f 12 0x1340132012c020c08013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17591.length) := [(0x2005229f5bf7351159940,13,24),(0x2933ee45b970c8a1f11ec,13,31),(0x11285ebebc24d06501ca1c,13,43),(0x9192847fe948f092f4a28,13,50),(0x55439cc2580b349292690,15,31),(0x16cedca4ad95387d6ebfb8,15,49),(0x49c1a5eac36956e005e38,15,50),(0xe044de36866a07ad58784,16,18),(0x13a1b31e7e3f7746c18c50,16,50),(0xd863d844b2691320fe7ec,18,25),(0xe1d7ea8324b92d0040c8,18,32),(0x17da6aaa3d64e20e894e7a,18,52),(0x15bbf551d716d2a2f28c64,18,55),(0x19f7a423ddbd6090f3fd8,19,24),(0x8ef6ec3dde6d7e91a98c4,20,23),(0xeb32e5b872018844653a4,20,46),(0x32e1f16d4f045e221a620,20,52),(0x21e9f03373f2f62c3c1f32,21,51),(0x6167c098fe592b90811f6,21,52),(0x143d5895c791e208899558,22,36),(0x21139fc4eb13e942f1f40,23,24),(0xdd3f8f1e9a3a211a3e08c,23,29),(0x2321819eef3976e5966c4,23,34),(0x14b2dec33b51a30700fafa,23,55),(0x423d6409cca7e1450fd38,24,25),(0x17a84559a458861444278,24,26),(0x21f2747e70a62ae701bf0,24,40),(0x1e447a401524c35ebe14,24,41),(0xa83152edd147523fb0c6,24,42),(0x16f6d06345efafc531fd8,25,40),(0x66de7ee45a108470c1536,25,46),(0x1844a476f64f790fff582,25,47),(0x15b5d097b61b6cc6420c56,25,49),(0x1812c38a91a12bf2cc5c08,25,54),(0x11af3d355bbefdf6838b4,26,50),(0x4a7a4c5a4e47757ab270b4,28,36),(0x8b703abe7100436805020,29,31),(0xa5cf480a4440fcd92940,29,39),(0x23fc5af871ef2e565ded4c,30,54),(0x53d7609a34611b04418a4,31,48),(0x4010f67b0c7d5d10484e14,31,50),(0x12b083f4a1422fec6fdf98,32,32),(0x845654dd7528cd141144,32,39),(0x378eb09ae52d62495b980,32,40),(0xab01390fbb76fa445c592,32,44),(0x26d7c9e02db1ac6f4f71a0,32,46),(0x12af78b9f94a72073fbb26,32,52),(0x2bad899549c6f5cd53f57c,33,56),(0x2ed18dfa35388869f1d96,34,40),(0x244485ea80bc87ea5c886,35,40),(0x3188aaac92495f73b472a,35,42),(0xb877487bf6c3b0f2450fe,36,38),(0x5fdaaf43d3e9206aa9036,36,39),(0x4fa2dd6952a84e5a2411c,36,40),(0x548f9b0cf5f02ccec9bf4,36,41),(0xcd32b30c2b12bb585e1ee,36,42),(0x59fba3868c7a1c9cf0bb,38,43),(0xb56b9a6a7a4d7d10ffed,38,49),(0x1369fefb9055f662a13c7,38,51),(0x4c22f337783d5e418811e,38,56),(0x135fedd5a2fa13ac17f2,39,39),(0xb68a73186f911bca1c53,39,43),(0xbdae2cd9b4ffb58b52ea,39,51),(0xd7f41e81b7f38566fd3,39,55),(0x2c24862ad731b51487b1,40,40),(0x49906c35570fb0d32ca68,40,43),(0x3a44eee1837ba61d5afed,40,50),(0x5c14369588a051c9cf587,40,54),(0x2d8c774fcfb45e86be7be,41,43),(0x406e5bb9125df165e85e1,41,49),(0x4476f44851dbf013ee579,41,50),(0x18c34467a49797e649d8,41,51),(0x8a1c49c18d5804906f5a,41,54),(0x872bda742e3a2f2a2780d,41,56),(0x225659f495bf4a986857f,42,47),(0x88f346a125aba73522d,42,52),(0x207e5db7f7b233157a428d,54,54)]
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
theorem conclusion : AffineWireTree.Solves t17591 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17591

namespace W113Vega13.C00.N17592
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17592
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17592.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x30d3b,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340132012c06]⟩,⟨2,8501,0x1011012001011,[.raw 2 0x1d77f75 10 0x1340132012b06012c02]⟩,⟨2,0x2b402,0x1001010100120,[.raw 2 0x1f777df 12 0x13302013401320130022408]⟩,⟨2,27286,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,38249,0x210110101100,[.raw 2 0x3dd775f 10 0x1380134013106013702]⟩,⟨2,21915,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x1370201380134013106]⟩,⟨2,63936,0x2010110101100,[.raw 2 0x3dd775f 6 0x13802013702]⟩,⟨2,49140,0x1020110101100,[.raw 2 0x1fd775f 6 0x13802013002]⟩,⟨2,94453,0x2101001010011,[.raw 2 0x377ddf5 6 0x13702013802]⟩,⟨2,50839,0x100102111100,[.raw 2 0x37df55f 10 0x1340132012c06012b02]⟩,⟨2,50787,0x121001010011,[.raw 2 0x377ddf5 6 0x13002013802]⟩,⟨2,0x35291,0x210010000111,[.raw 2 0x3df7fd5 10 0x1310201380137013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17592.length) := [(5338,0,0),(12122,0,1),(12732,0,2),(11734,0,3),(10679,0,4),(12328,0,5),(11088,0,6),(11599,0,7),(12753,0,8),(10491,0,9),(11689,0,10),(12271,0,11),(10641,0,12),(5684,1,1),(11101,1,2),(11663,1,3),(12073,1,4),(11431,1,5),(11829,1,6),(11775,1,7),(11413,1,8),(12140,1,9),(11662,1,10),(11428,1,11),(12239,1,12),(0xe55f7,1,44),(5185,2,2),(11615,2,3),(12487,2,4),(11194,2,5),(12018,2,6),(11915,2,7),(10701,2,8),(12864,2,9),(11724,2,10),(11311,2,11),(12758,2,12),(5823,3,3),(11731,3,4),(11679,3,5),(11697,3,6),(11665,3,7),(11663,3,8),(11695,3,9),(11675,3,10),(11676,3,11),(11672,3,12),(0x529a8,3,49),(5068,4,4),(12708,4,5),(10516,4,6),(11885,4,7),(13000,4,8),(10338,4,9),(11777,4,10),(12777,4,11),(10563,4,12),(992,4,31),(5448,5,5),(12471,5,6),(11525,5,7),(10802,5,8),(12540,5,9),(11625,5,10),(10901,5,11),(12489,5,12),(5332,6,6),(11972,6,7),(12780,6,8),(10686,6,9),(11772,6,10),(12500,6,11),(11040,6,12),(5758,7,7),(11523,7,8),(11722,7,9),(11620,7,10),(11464,7,11),(11644,7,12),(0x6c4a1,7,49),(0x6886f,7,50),(0x22f007,7,54),(4911,8,8),(13368,8,9),(11615,8,10),(10859,8,11),(12633,8,12),(4998,9,9),(11724,9,10),(12435,9,11),(10547,9,12),(5844,10,10),(11623,10,11),(11629,10,12),(5425,11,11),(12323,11,12),(5315,12,12),(51288,13,24),(90300,13,46),(0x5bb96,13,49),(15009,13,50),(0x2adc8,15,50),(0x8f85d,16,50),(0x372ce,17,47),(0x79a2f,17,52),(57989,18,25),(0x1bd687,18,36),(0x9b193,18,47),(0x5ab24,18,52),(8559,22,51),(0x94b07,23,34),(0x50607,23,48),(0x805bf,23,50),(94845,24,25),(66971,24,29),(0x233ef,24,34),(0xd71ef,24,35),(0x10da6e,24,36),(0x1dba2,24,43),(0x2bcb1,24,50),(51371,24,55),(62550,25,31),(16893,25,39),(23011,25,40),(0x404a4,25,43),(30044,25,49),(22890,25,50),(93968,25,54),(13197,29,51),(0x47e59,30,50),(0x26ba4,31,34),(0xb66a4,31,48),(0x434e1,31,50),(0x1b056,31,52),(0x2b6a2,32,44),(0x3d200,32,49),(0x297e1,32,51),(0xa0ac6,32,52),(32477,33,52),(0x18ce96,35,44),(0xa0e95,35,46),(0x111008,35,49),(0x10e510,35,51),(3533,36,38),(0x2ab3f,36,39),(46213,36,40),(0x3d9d2c,36,44),(0x3e997,36,46),(0x7d637,36,49),(0x1180f2,36,50),(0x546627,36,54),(26072,38,54),(22355,39,47),(16193,42,52),(0x896a5,43,49),(44557,44,47),(0x8bbda,44,50),(0x33f5e,44,52),(0x9b689,46,51),(36558,47,49),(0x106837,47,54),(0x51676,51,51),(6586,51,54),(0x144514,52,54),(0x13e72b,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(46784,![1,0,0,0,-1,1,0,-4,-1,-1,-1,1,3]),(437,![19,-19,-40,0,-17,13,-30,20,8,7,7,23,17]),(39781,![1,-4,2,0,3,2,-2,0,-3,-2,1,0,-2]),(558,![29,-12,-27,0,37,-26,27,-3,-39,40,-1,-24,31]),(279,![5,-20,-1,0,20,-17,-1,-3,40,-25,3,-18,17])]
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
theorem conclusion : AffineWireTree.Solves t17592 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17592

namespace W113Vega13.C00.N17593
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17593
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17593.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x22fb3,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340132012c06]⟩,⟨2,0x27323,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020c04013002]⟩,⟨2,0x2554c,0x20110101100,[.raw 2 0x3fd775f 8 0x137020130020c04]⟩,⟨2,53652,0x1011012001011,[.raw 2 0x1d77f75 10 0x1340132012b06012c02]⟩,⟨2,0x1c830,0x1001010100120,[.raw 2 0x1f777df 12 0x13302013401320130022408]⟩,⟨2,38530,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,4095,0x1121001010011,[.raw 2 0x177ddf5 8 0x130020c04013702]⟩,⟨2,61004,0x100102111100,[.raw 2 0x37df55f 10 0x1340132012c06012b02]⟩,⟨2,0x41b8d,0x210010000111,[.raw 2 0x3df7fd5 8 0x131020134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17593.length) := [(6479,0,0),(10422,0,1),(10201,0,2),(11545,0,3),(11004,0,4),(12122,0,5),(10450,0,6),(11547,0,7),(11568,0,8),(11584,0,9),(10779,0,10),(12449,0,11),(12354,0,12),(7106,1,1),(12914,1,2),(11168,1,3),(12538,1,4),(9809,1,5),(11634,1,6),(11723,1,7),(11458,1,8),(11429,1,9),(10783,1,10),(11269,1,11),(10954,1,12),(7045,2,2),(11189,2,3),(12072,2,4),(10533,2,5),(11110,2,6),(10381,2,7),(10958,2,8),(10917,2,9),(11178,2,10),(11344,2,11),(11122,2,12),(5778,3,3),(11524,3,4),(11558,3,5),(11534,3,6),(11563,3,7),(11554,3,8),(11558,3,9),(11576,3,10),(11554,3,11),(11562,3,12),(0x141a1a,3,53),(6677,4,4),(10000,4,5),(11300,4,6),(11339,4,7),(11763,4,8),(11802,4,9),(10738,4,10),(12326,4,11),(12200,4,12),(6528,5,5),(11476,5,6),(11659,5,7),(11209,5,8),(11178,5,9),(12153,5,10),(11221,5,11),(10956,5,12),(6590,6,6),(12112,6,7),(11675,6,8),(11694,6,9),(12757,6,10),(10019,6,11),(10476,6,12),(0x52724,6,34),(6434,7,7),(11574,7,8),(11576,7,9),(11735,7,10),(11387,7,11),(10519,7,12),(0x1bf9ec,7,50),(5906,8,8),(11807,8,9),(11454,8,10),(11419,8,11),(11893,8,12),(5906,9,9),(11449,9,10),(11418,9,11),(11894,9,12),(6412,10,10),(10188,10,11),(10506,10,12),(6696,11,11),(12386,11,12),(6699,12,12),(0x15a9eb,12,47),(23303,13,23),(72596,13,25),(85856,13,43),(0x2d92f,13,46),(0x55080,13,49),(0x3560f,13,54),(0x84200,15,50),(0x35869,16,44),(17174,16,47),(95238,16,51),(0xa08c2,17,36),(0x39615,17,47),(0x9346d,17,52),(0x285c77,18,36),(0xc604a,18,47),(6339,18,52),(10489,20,50),(0xadae4,23,35),(55018,23,50),(70858,23,51),(32586,23,55),(4269,24,25),(0xbe3cd,24,34),(0x78ec3,24,35),(0x575ea,24,43),(0x94764,24,48),(0x20d85,24,49),(0x64709,24,50),(30966,24,51),(20600,25,29),(2078,25,40),(40226,25,43),(35261,25,49),(0x4c9f5,25,55),(0x51763,28,52),(0xdbf22,29,36),(0x34271,29,52),(0xdacf6,30,50),(0x3f47c,30,51),(0x289fb,31,34),(0x2838d,31,35),(0xa4c2a,31,48),(47208,31,51),(0xb63f0,32,36),(0x628a4,32,44),(0x1dfe6,32,49),(0xd9033,32,52),(0x5e2c8,33,36),(0x9ab6d,34,44),(0xf930c,34,47),(0xb1b7f,34,52),(0xc0fe8,35,49),(0xe97fb,35,55),(0x1f436,36,44),(0x137632,36,51),(0x38f9c5,36,54),(0x32f32b,36,55),(501,40,40),(940,40,43),(3129,41,50),(3926,42,51),(0x76f28,43,49),(0x130268,44,51),(0xaa658,44,55),(0xd07e4,46,51),(0x76931,46,55),(75093,47,49),(96184,47,51),(0xf5054,47,55),(0x124c63,48,49),(0x14cad6,49,55),(0x26359,51,55),(0x207b01,52,54),(0xd466c,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(592,![36,-40,-23,0,-36,36,-26,-6,-6,-6,-6,12,11]),(157,![17,11,9,0,32,-24,-35,-15,4,4,-37,40,37]),(570,![15,22,-33,0,-1,-3,2,40,6,6,-12,9,-13]),(203,![8,1,-27,0,-5,-14,15,-14,24,24,2,-33,40])]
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
theorem conclusion : AffineWireTree.Solves t17593 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17593

namespace W113Vega13.C00.N17594
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17594
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17594.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xd40d0566318ac3f1acd0,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340132012c06]⟩,⟨2,0x496e4c0b59a4e8b2748a,0x1001010100120,[.raw 2 0x1f777df 21 0x1330205360f34143205310a240220061d02190f11]⟩,⟨2,0xc830c9568f101d52c60e,0x1001010101120,[.raw 2 0x1f7775f 19 0x12f020536053205310a240220061d02190f0f]⟩,⟨2,0x7a12f936df797c68be6,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b02220401340132012c06]⟩,⟨2,0x946eab3c7c3171de30c,0x100102111100,[.raw 2 0x37df55f 10 0x1340132012c06012b02]⟩,⟨2,0x99f3c4703d7d70eb302a,0x1000110121100,[.raw 2 0x1fd775f 19 0x536053205310a240220021906180f0f013002]⟩,⟨2,0x2cedfa7adbc5874db0ca,0x110101010021,[.raw 2 0x35dddfd 19 0x536053205310a240220061d02190f0f012f02]⟩,⟨2,0xa299791cb3a24311830,0x110101011021,[.raw 2 0x35ddd7d 21 0x5360f34143205310a240220061d02190f11013302]⟩,⟨2,0x18453ee3c2357aa08fc8,0x100120111100,[.raw 2 0x37df55f 21 0x5360f34053214310a240220021906180f11012b02]⟩,⟨2,0x530480baa0daccb73e46,0x1000120111100,[.raw 2 0x1fdf55f 23 0x536053205310a240220021906180f0f01340131012b06]⟩,⟨2,0x6d957beec52a665284a,0x100102110100,[.raw 2 0x37df5df 10 0x12c0201340132012b06]⟩,⟨2,0x1277db1d80ee438edb74,0x100101210100,[.raw 2 0x37ddddf 12 0x12c0201340132012b022208]⟩,⟨2,0x14426abf250a64dc4008,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,0x58f6b8d4623affb0bf0a,0x111001020011,[.raw 2 0x357dff5 19 0x130020536053205310a240220021906180f0f]⟩,⟨2,0x3fb4e9c983f4811b769a,0x110101211001,[.raw 2 0x35ddd7d 19 0x536053205310a240220061c02190f0f013302]⟩,⟨2,0xfecd53933afca3322fba,0x210010000111,[.raw 2 0x3df7fd5 10 0x1310201360135013406]⟩,⟨2,0x22cccf6a353bf313127e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13502013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17594.length) := [(0x3655cb605814f8bb11cc,3,40),(0x2db83717d8e2dd4e3a54,13,43),(0x2c05fb941804d90c4326,13,49),(0x163211e45492b934a5eb6,13,50),(0xb69904ffc6484fbb4466,14,43),(0x79d955fcbee8decd0ee8,14,49),(0x2681d00878de3c1c5412,14,54),(0x319bc25beebf3e4e166e,15,49),(0x55bdb050398877c0d24c,15,50),(0x956b92ca441cc0513a7c,16,50),(0xc183378a2693cfcf0234,17,34),(0x1f6688e3199f94234b82c,17,47),(0x386a6a6b12d92b3e41406,17,54),(0x18191a8388f73735cd04,18,25),(0x731c4c89674be8533288,18,29),(0x18112eb4f8da9a602a910,18,35),(0x1f890b07641cc51da29e,19,49),(0x907105b4d29a75693b4,20,31),(0x14d066abbe12d3421ff94,20,46),(0x47301f11b078819aaa2c,20,52),(0x14a01ec4434c5b794e11e,22,47),(0x1959f0aa4fd65c51c39ba,22,54),(0x2ebe2aa95ed9e5bb84d8,23,24),(0x2be436bcf09ff53ef7d4,23,25),(0x2631ecd52461d96a9758,23,29),(0x957796e53421329358c,23,32),(0x1ab7f96a9da64d92042e0,23,34),(0xa45152eb205486d69ee,23,40),(0x4b21cd6a2275d3363a18,24,24),(0x5ba6b73e8689e3579040,24,36),(0xc6ca5b5a0b577317af8a,24,46),(0x464e4aa15ff91282f8f0,25,25),(0x17530e9ee6905cdab964,25,29),(0x199d1d37c72bf5f59076a,25,53),(0x128f101f42768c0fa0ecc,26,49),(0x1133465a4784118e54196,26,50),(0x18bdf9d8741350ad7dfb8,26,54),(0x9e2f27d755491b3419a4,27,36),(0x640220d636500664e26,27,43),(0x13aa47a63a442a6f3110,28,52),(0x12b741b77ee4e2d6a9384,29,29),(0x1bfaa0938b4b86364c8a,29,52),(0x390c507efddd40b9e23e4,29,54),(0x1f66265303457ccac89e,30,44),(0x192e506365d7941347d3a,30,46),(0x153bea08f5935fa9efc7e,30,50),(0x8d56df5d9c4535feb270,30,53),(0x51295292e4f60dc0dd50,31,32),(0x3160886a2b44ca2db5cc,31,34),(0x16ebcf0d5dd53d1b175a6,31,50),(0x9771e34b06748b61c818,32,32),(0x9a28ceb2b65227b5e34,32,39),(0xcdf360615e20b2ae7f18,32,46),(0x312235cf802ecbf99de50,33,36),(0x2758fdc77f925cad841c,35,38),(0xa37b2dff1d9ffa52d80,35,39),(0x4f30860f72a601000934,35,40),(0x3084502e2719316dfaa,35,42),(0xedd0e1a154ed59520c32,36,38),(0x11921d83b846fe2ba8f8,36,42),(0x1a26bd9ebf71186d216c,38,43),(0x2112063b64d35b55a8f4,38,49),(0x205e7e3e199eb1bb4e60,38,52),(0x1271ef5f0d4ffdc3ac8a,39,43),(0x13c5f62e02380cb5df21,39,48),(0x62dbff004ed0b7c327a,39,51),(0x13c448402becaf225fca,40,43),(0x2fd4026349de1da01d9,40,46),(0x169e676a48bdd9e569f1,40,49),(0x24324c399dadf6dd619d,40,50),(0x13ed32a57edb0565efd4,41,46),(0x249fb17c9c00a51b43de,41,49),(0x1c00c1caed0af7fd3943,41,50),(0xba10eaccef911c4940a,42,52),(0x62f1925b643f62987a27,48,54)]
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
theorem conclusion : AffineWireTree.Solves t17594 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17594

namespace W113Vega13.C00.N17595
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17595
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17595.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x171632f122e8ca9ff1a2ae,0x210010000111,[.raw 2 0x3df7fd5 8 0x131020134020c04]⟩,⟨2,0x630d15bac389205c2193a,0x110020000111,[.raw 2 0x35fffd5 26 0x1310255353c2b012701260a210a19221814170a140a0d018715]⟩,⟨2,0xbfafbab0dd8d2844ae7ba,0x1011010002111,[.raw 2 0x1d77fd5 8 0x132020904013502]⟩,⟨2,0x1a21b8dca4bdc77cd4cba6,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020f350532052e052d052c02210220021804111913]⟩,⟨2,0x77f5ea0c60815061b40ee,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xeaedcf53d59747ceb18ee,0x1000110121100,[.raw 2 0x1fd775f 19 0x5350a32052c0a2402190618020f140f013002]⟩,⟨2,0x1d89863d03fe3d860bb078,0x110021000011,[.raw 2 0x35fdff5 26 0x1350131012b06012a01290128012701261421141a461801af11]⟩,⟨2,0x2fbde8143d1dce8b9ece94,0x1000010201110,[.raw 2 0x1ff7f57 27 0x135013301320605310a2c0a2b0a22021d041c021802120a0a0f13]⟩,⟨2,0xa9dae9f30cd92d9339e6e,0x100102111100,[.raw 2 0x37df55f 23 0xf350532052e052d052c02210220021804111913012b02]⟩,⟨2,0x2244265994dcc53b17612,0x100101211000,[.raw 2 0x37ddd7f 17 0x1350205321422021d02180415020e0f0d]⟩,⟨2,0x75306d46319595252e592,0x11010200111,[.raw 2 0x3d77fd5 23 0x5310a2e0a2b0a220420021d021802160f110135020c04]⟩,⟨2,0x37ae4a65970d9a15dc26e,0x100101112000,[.raw 2 0x37dd5ff 8 0x135020132020904]⟩,⟨2,0x90ed35fab93d289cdab0a,0x110101011021,[.raw 2 0x35ddd7d 24 0x73357332022801271e21381d0a1a0a190a1001a513013302]⟩,⟨2,0x45e1d43942c81b8a761f2,0x1000120111100,[.raw 2 0x1fdf55f 23 0x5350a32052c0a2402190618020f140f01340131012b06]⟩,⟨2,0x22a24330b579aaf838c196,0x111001020011,[.raw 2 0x357dff5 19 0x1300205350a32052c0a2402190618020f140f]⟩,⟨2,0xb08168a3f3c29b96d57f6,0x1011010200011,[.raw 2 0x1d77ff5 25 0x12b0222040f350532052e052d052c02210220021804111913]⟩,⟨2,0x139c9f1eeab73a3180d984,0x110010000121,[.raw 2 0x35f7fdd 21 0x131020a350a330a32052b0220041d021802120511]⟩,⟨2,0x32bf9b2c6faf996bc2d84,0x100120111100,[.raw 2 0x37df55f 17 0xf350a31021b021a0418020f0f0d012b02]⟩,⟨2,0x543322a054daf54d5c2ee,0x100101211001,[.raw 2 0x37ddd7d 10 0x1350200040133020a04]⟩,⟨2,0x5a4ecb41514e0dc5c5990,0x110121011001,[.raw 2 0x35ddd7d 21 0xa3505320a310a2b0220021d041802120511013302]⟩,⟨2,0x90799e9c337a7638f2de,0x1001101111020,[.raw 2 0x1f5d57f 21 0xa350a330a32052b0220041d021802120511013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17595.length) := [(0x9a60901240b95853450a4,13,14),(0xff4fd82e3c0f9118ac79c,13,18),(0xcbd2158d294135ee7fd08,13,19),(0x5e8190c3d8505b691c7ec,13,29),(0x130dc6bec7b713be15243e,13,50),(0x1c92520789ced345b0256,15,49),(0xbe2108acc08a09d5b0ef0,16,17),(0xf4906ea517237f0df2098,16,18),(0x1460a5095e01b7ed898514,16,49),(0xb38987d99e451d911a118,17,17),(0x1070c01d70b32e2b95519c,17,19),(0x2024743827acd1bba3ea,17,39),(0x216ba734f128fb78382f4c,17,53),(0x1080ffeb59da2c8b88567c,18,18),(0x547bd9b155df6f5b1f30,18,19),(0x3081b8424236d7b10108c,19,29),(0x76eabc5dae77858dbe604,20,24),(0x30fe89cc4884e89973b930,20,46),(0x1e8aefff02f50f192ff61c,21,46),(0x1cc686ff24a5170ca240da,21,49),(0x1c8951013bb237615fc804,23,24),(0x266660eac8ac4ec3839384,23,29),(0x23b3d72d86885235ec3e58,24,24),(0x12ab171afaf3da252b832,24,42),(0x36ef8138b012f8d6673fe6,24,46),(0x12eb694b86272362bb8998,25,25),(0xaea01705072e734f13cc8,25,29),(0x6202ce0bea6538260432a,25,43),(0x193da36378eb931a71ff10,26,36),(0x88c63ec3759b0a5165989e,26,50),(0x6abd917a60d8e796eb370,27,32),(0x2868a247969f98b30445b4,28,36),(0x157ff765d5fe2ad929f494,28,53),(0x814ed41848651bd674124,29,29),(0x802f6fbbad4af41857bcc,29,31),(0xd21b1fe7c1f6b0d70b848,29,33),(0x723ff9cdc576d05243248,29,39),(0x684501e1f31469e31c5d4,29,41),(0xff75a444beeca8af8b3dc,29,53),(0x431ebc578191720de2876,30,49),(0xed4eab9885643e2d9a300,31,32),(0x839f65f01e8ee32269f830,31,50),(0x229d0f455ba2f072d51464,32,32),(0x5452200e15f04533e0744,32,40),(0x20878a964ecf362ad37cfe,32,46),(0x31b0b26c3be06604c9692c,33,49),(0x8494ed2fda0cc84de3f20,34,40),(0x1650993d8928be6bef7158,36,38),(0x801f3e12735ed6d683a03,38,43),(0x23e4351b7076963829b04,38,44),(0x2fca03c084c526d0cd5e2,38,46),(0x9ba7aab3d3bd63619b65c,38,50),(0xfb14807076b5d692eebe2,38,53),(0x3eefa8522bc995df9405a,39,43),(0xa374f86ef12093ca72809,39,44),(0x377c55ab5179b175c6272,39,48),(0x1693bcf6f0478982be8b37,39,50),(0xe0f5f4ded480b556a2d3a,39,51),(0x7c49952864a0e5ed083e,40,40),(0x970d52e208078e7fc304f,40,43),(0x895cd622ef7071c1a0ad8,40,46),(0x225cdb96819fa007f3624,40,50),(0x2301a24f976a631772758,41,43),(0x904abb1392d728b2c0e97,41,44),(0x7b1b2ab573969641b861b,41,46),(0x650a8b6c2cb2e1046c607,41,49),(0x24c15e928739287556c06d,41,50),(0x89899e5626a4895121c84,42,43),(0x26203beb392fc3f49ede8,42,46),(0x13e1cd5e758a546a0ff84,42,51),(0xe930daf76840a6721e20e,42,53)]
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
theorem conclusion : AffineWireTree.Solves t17595 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17595

namespace W113Vega13.C00.N17600
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17600.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x70ec3b730fe942c,0x210010001111,[.raw 2 0x3df7f55 10 0x1310203040132020c04]⟩,⟨2,0x9c1d97237b7b740,0x1012010000111,[.raw 2 0x1df7fd5 8 0x133020132020304]⟩,⟨2,0xc1df4679e6b8cc,0x1012010001111,[.raw 2 0x1df7f55 8 0x133020304013202]⟩,⟨2,0x7695b6e20e87978,0x210010000111,[.raw 2 0x3df7fd5 10 0x131020132020c020306]⟩,⟨2,0xfec8c16374e4124,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xd8efadc6ddfbc0,0x10010200111,[.raw 2 0x3df7fd5 14 0x13502240223060132020c020306]⟩,⟨2,0x10422cf90f54ad8,0x10010201111,[.raw 2 0x3df7f55 10 0x1340200040132020c04]⟩,⟨2,0x2caad8b27b25f0,0x11010000211,[.raw 2 0x3d77ff5 10 0x13502012c020c020306]⟩,⟨2,0x7cc16d96d0d0e0,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x1bac5c8e3fd723c0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2fa429ac5a57608,0x10010201110,[.raw 2 0x3df7f57 31 0x1340223330a320531232c052b01280a240a22021d021908131412140c4b1b]⟩,⟨2,0x7aa5aa664f6dec8,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x2847424c9729804,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x29c9246cdc293c,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17600.length) := [(0x4ae8abe3a59058e0,3,13),(0xe8f05a550c746b8,3,15),(0x274decfe2500fc0,3,29),(0x9788ee55ebd1aec,3,40),(0xd13bb9e31793460,12,19),(0x3418f7299c940b10,12,25),(0x2145c0627e2fe268,12,31),(0x107cebb882c3238,12,39),(0xcb6477deda0f88,12,42),(0x27ea5f66f4fb8df4,12,46),(0x80316454e56fee92,12,47),(0x27d4a12acd954d50,13,36),(0x292e2552f55d7da6,13,49),(0x261de0bd24ec0d14,13,53),(0x1680ed9190385db4,13,54),(0x73517b6dade7706,15,47),(0x187bb97f01cfda5a,15,49),(0x14ac06767768f718,16,53),(0x26fe81f5ed7eb78,17,47),(0x116332d5220e118,18,24),(0x3fb482fead5780,18,35),(0x10d676324741db8,18,40),(0x148d4b12b3e0a68e,18,47),(0x2a17933a402de23c,18,50),(0xb77e22e043cc106,19,47),(0x18d40a803d6a4442,20,49),(0x71f2195bd7c04a8,21,36),(0x76f0422af77f064,21,52),(0x3533745b87470bac,22,49),(0x376f873f131560,22,52),(0xca1c50f19d9335c,22,54),(0x27497de8963b0c3c,23,52),(0xe8f05a550c746b8,24,34),(0xf68b3ad71ab2030,24,36),(0xd31fb248b9c1a00,24,43),(0x2cc92ef08b11bd4,24,47),(0x353365de9b154a8,24,49),(0x1dd69becfeb5e5ac,25,47),(0xa31cb47e5a47b10,26,36),(0x2f184069c75bf8c,26,52),(0x353365de9b154a8,26,54),(0x864ec18ac12e7d8,29,36),(0xa92af0bd0318e8,29,39),(0xa4487e0aa64ee64,29,44),(0x1fe5cbd021b2ab52,29,49),(0x13fc7a5b03ad7bd4,29,50),(0x39b225274453cfec,29,54),(0x7347d38b5b24408,31,52),(0x35cb1897253ac548,32,52),(0x4d4a5e9d993b7e50,33,36),(0x8415b1eb4060780,33,52),(0x2bfa330e46ec0b0,33,54),(0xa59c02709f8d578,34,40),(0x55c602ebfb812e36,35,47),(0x9a473ad61a82538,36,38),(0xb4c765abbfdbca8,36,41),(0xaaf98aec65f84d88,36,51),(0x919d9f504411a1d0,36,53),(0x1bdb62ab9ebd2a,38,47),(0x97726e96b8d8aa,39,43),(0x264c29ed6556327,39,47),(0x1a6eb59d887be44,39,51),(0x63c58fec6cb5056,40,43),(0x61c9a1bd219d02,40,46),(0x1b761e1c5440ebe,40,49),(0x2452b82809bfbde,40,53),(0x5b327c5383138e8,40,54),(0xce3d4f04540224,41,54),(0x3d354fbd8487a1e1,43,49),(0x97766f0f3c405f6,44,44),(0x85e3ad43b909796e,44,48),(0x24af7f3936b4c180,45,52),(0x3d3477cb8b299222,47,47),(0x258d7ed18948b926,49,51),(0x6b275c53cbf64812,50,53),(0xc521ea1ab53394a0,51,54),(0xab5e82b45d37df72,52,53)]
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
theorem conclusion : AffineWireTree.Solves t17600 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17600

namespace W113Vega13.C00.N17601
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17601
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17601.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x244ee,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x20880,0x120100111100,[.raw 2 0x37df55f 8 0x136020404012b02]⟩,⟨2,0x307c8,0x210010000111,[.raw 2 0x3df7fd5 10 0x131020132020c020306]⟩,⟨2,2444,0x1012010000111,[.raw 2 0x1df7fd5 8 0x133020132020304]⟩,⟨2,75738,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020404]⟩,⟨2,0x1a936,0x210010001111,[.raw 2 0x3df7f55 10 0x1310203040132020c04]⟩,⟨2,0x20ade,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,35768,0x1010010201111,[.raw 2 0x1df7f55 10 0x134020c020006013202]⟩,⟨2,0x18c7e,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,61274,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17601.length) := [(7569,0,0),(14181,0,1),(13557,0,2),(14582,0,3),(13947,0,4),(14176,0,5),(13687,0,6),(15040,0,7),(14482,0,8),(14493,0,9),(14577,0,10),(14133,0,11),(14728,0,12),(0x30c39,0,52),(7555,1,1),(14820,1,2),(14781,1,3),(14016,1,4),(13643,1,5),(15172,1,6),(14209,1,7),(14110,1,8),(14103,1,9),(14766,1,10),(14074,1,11),(14847,1,12),(7458,2,2),(13912,2,3),(14401,2,4),(14223,2,5),(14996,2,6),(13621,2,7),(14689,2,8),(14636,2,9),(13833,2,10),(14437,2,11),(14369,2,12),(7158,3,3),(0x3e49b1,3,4),(14236,3,5),(14312,3,6),(14527,3,7),(14768,3,8),(14749,3,9),(13931,3,10),(14067,3,11),(0x3a1f19,3,12),(0x7626f,3,32),(0x4839d,3,33),(0x1f00a,3,40),(0x770be,3,48),(0x2079d2,3,49),(0x31033f,3,51),(0x54d2ee,3,52),(0x4c4df,3,54),(7225,4,4),(14095,4,5),(14104,4,6),(14177,4,7),(14832,4,8),(14838,4,9),(14259,4,10),(14575,4,11),(13627,4,12),(0x76ec1,4,36),(6525,5,5),(14009,5,6),(14817,5,7),(15049,5,8),(15027,5,9),(15414,5,10),(14448,5,11),(13231,5,12),(7616,6,6),(13763,6,7),(14419,6,8),(14434,6,9),(14034,6,10),(14198,6,11),(14835,6,12),(7396,7,7),(14245,7,8),(14278,7,9),(14122,7,10),(14190,7,11),(14984,7,12),(6565,8,8),(13158,8,9),(14598,8,10),(14356,8,11),(14013,8,12),(6601,9,9),(14597,9,10),(14389,9,11),(14066,9,12),(6438,10,10),(14222,10,11),(15442,10,12),(0x424d8c,10,36),(7242,11,11),(0x515d0a,11,12),(7527,12,12),(0x3bf04,12,35),(0xcfc82,12,48),(0x194bca,12,49),(0x7ba92,12,50),(40150,13,18),(45454,13,26),(76457,13,33),(0xa9010,13,36),(0x21cd6,13,49),(0xe32da,13,53),(0x7680f,15,36),(0x6315e,17,47),(0x1d10c,18,47),(0x565ea,18,50),(0x1c586,21,36),(0x3a665,23,36),(0x27674,23,52),(0x293fd,24,25),(0x519e4,24,36),(73422,24,47),(0xa56a6,24,49),(0x4099f,24,52),(49005,24,54),(35723,25,25),(0x74650,25,34),(0x1b6a7,25,47),(0x1d180,26,36),(70282,26,50),(4514,29,38),(4944,29,40),(0x75c59,29,44),(0x4c819,29,49),(0xf79b2,33,36),(598,33,40),(0x1acf6,33,47),(0x2c021,33,49),(0xc0f18,33,50),(36972,36,41),(0x277289,36,51),(34051,36,52),(0x20c7da,36,53),(18352,38,54),(24835,39,53),(35852,40,53),(0x94f0c,43,43),(0x116db7,43,47),(0x15e178,43,49),(0x9123a,43,53),(0x1da896,44,52),(0x86eb8,44,54),(0x7b149,46,52),(0xeb040,47,51),(0x1b6d3,47,53),(0xc795e,47,54),(0x128dea,49,49),(0x19f79,49,51),(0x144113,49,52),(0x121e09,50,51),(70748,52,52),(0xe1c65,52,53),(0xa32fa,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(778,![33,-26,-34,3,-1,12,-40,27,1,1,6,0,-5]),(44643,![1,2,0,0,4,-3,-1,1,0,0,-1,2,1]),(422,![6,-7,13,20,14,13,7,1,-40,-40,21,0,-11]),(245,![4,8,-6,-7,9,40,-3,-12,-8,-8,-37,1,23]),(1389,![1,-3,-2,3,0,0,2,-4,1,1,1,4,2]),(1936,![17,23,-8,21,-21,-12,10,14,-5,-5,8,-16,40])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t17601 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17601

namespace W113Vega13.C00.N17602
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17602
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17602.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2f88c896909e6105552,0x210010000111,[.raw 2 0x3df7fd5 8 0x131020135020904]⟩,⟨2,0x35cd6bb5ef23deadd8c,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0xe5ac1cbc54a1db83e8,0x110020000111,[.raw 2 0x35fffd5 29 0x1310214350a340f32192b0220041f021d02190e180417020d14032819]⟩,⟨2,0x90b0201d58c6253628,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x281157a37c4b36e712,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13302012c020304]⟩,⟨2,0x132f7be50e216e83dd4,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x97535c008c8ec9792c,0x1012010000111,[.raw 2 0x1df7fd5 8 0x133020132020304]⟩,⟨2,0x17f9877862f72434c60,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3f150876e5c44a99f6,0x1011021000011,[.raw 2 0x1d7dff5 21 0x12b020a3505340a3214310221061802170a030f11]⟩,⟨2,0x105ae7738f2f546407c,0x100120111100,[.raw 2 0x37df55f 21 0xa3505340a3214310221061802170a030f11012b02]⟩,⟨2,0x3258e0f8c505d8a268,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,0x94074c92873c742b8,0x10010201110,[.raw 2 0x3df7f57 35 0x13402323501e1333232193101af2c192b04290128322432220a1d0a19018c1202f71b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17602.length) := [(0x14444d96acef71e340a,0,40),(0x2aa1e0a6a37fd8b456,3,40),(0x1705654cb157eb4f014,13,33),(0x5a8fa42427a51045328,13,36),(0x44de19186f59c824154,13,49),(0x9b4a386b194b32c312,13,51),(0xe1fd55cda6a5d6cfe4,14,29),(0x15fb216a278e5c6f7c6,14,52),(0xf13584edd9ef73e050,15,24),(0x22fefa6d451a894f002,15,49),(0x25f55502dca7ab46972,16,49),(0x5873d71309759edae48,17,47),(0x441b6d2ec2811c3e5ca,17,53),(0x2cd7aacd499c297c38,18,18),(0xfb6f4f3ba2cace5bb0,18,29),(0x26355759183d852583c,18,34),(0x4912411dcb7e0bea182,18,47),(0x70c7f6f5efc8cc3f8e,18,48),(0x10b22172b3722088fee,18,50),(0x22f9d3125a635095b5e,18,53),(0xf2cf4a126fc0ebc324,19,53),(0x3e2c60c5a7078f7ea8,20,53),(0x113703104cfbdce1fac,21,52),(0x44ff32422545a429622,22,47),(0x3ad6777e3b6bcf49156,22,52),(0x58bb8345002c67b4a62,22,53),(0x379b5d3ccd4f1f30c0,23,25),(0x27dc97959769ab9cd28,23,34),(0xf57e59270eaa99e64,23,40),(0x13c44f3060934f5804e,23,43),(0x385a27b99c7a0ec4368,23,52),(0x25dffc8b9aa02154b90,24,25),(0x1e730a57484cd9ffa24,24,29),(0x10fa24603fe8304c88,24,32),(0x216e2703644d227d09c,24,33),(0x7f997643935926526e4,24,34),(0x7fd6908478fa5094fa0,24,36),(0xbcd6c6bf18fc1fdfa,24,41),(0x1c230cda9e6c0594332,24,52),(0x679fedd6662131b678,25,26),(0xf9fc84eff44ef01f90,25,29),(0x5bc8477a977786deab4,25,43),(0x32d0f9022c79b361ffa,25,51),(0x6a706985c3313e5cf42,26,49),(0x3bd8d462568286a046,26,53),(0x35bf059b2f7092b418c,27,36),(0xefeb82542eba11a512,27,49),(0x24ead3992ed74ed4124,29,29),(0x17bfe7c4b232014e0c0,29,36),(0x4bce2ba1c30199696dc,29,44),(0x4d4e796b353591b017c,29,49),(0x2434ad5a0c1ab5a354,31,33),(0x4b8cee110e6d8890ac,31,49),(0x609c2165513e064b17c,31,51),(0x52e2c1bed5d48df2ace,31,52),(0x283c0458f4d9204199c,32,44),(0x1030fd297ff52fc482c,32,47),(0x472e070295e9614c522,32,52),(0x24c15f719910c67964,33,33),(0xa50c13af4e5608530f4,33,36),(0x145911ab6373002d716,33,43),(0x11f5ee3e6dae70802ee,33,44),(0x1636f83e66f5ffacc76,33,49),(0x8f65774713867f4e9fe,33,53),(0x1681fd761e767bcd48,34,40),(0x673a076bc7c9f8a0aca,35,47),(0x894727e395b1e43502,36,38),(0x39704e1bebe2d57c22,36,39),(0x9c4b34d42e363d988,36,41),(0x18e7ed8b8f534632ad,38,52),(0x4606e14bc135a15683,39,44),(0x18cf898aa7fb02077,39,49),(0xa8f583fe063faa370e,39,51),(0x2d3f0761ea6793626a,40,43),(0x61a3d5754689a10cbd,41,51),(0x1066b69c85af1cc53d5,44,44),(0x9e63615cf179032f93,45,52),(0x94791e2f08c6d8262b6,46,52),(0x85dd01c58ab673aac42,46,53),(0x17bef48fbeb0d28b712,47,53)]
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
theorem conclusion : AffineWireTree.Solves t17602 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17602

namespace W113Vega13.C00.N17608
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17608
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17608.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x35152fec4cf4179d6e6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2be35c60807d02b86de,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x22a6be6d77b3f614776,0x11012001011,[.raw 2 0x3d77f75 8 0x13702012c020c04]⟩,⟨2,0x1a2317a6276b02b5a4a,0x1001010100120,[.raw 2 0x1f777df 10 0x1380201300224020306]⟩,⟨2,0xfaeaf166e76cf72300,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1217339f7d13f7561f0,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13302012c020304]⟩,⟨2,0xb78cbf1345cd601bee,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x189ca9462c65a5fa32,0x1100102110100,[.raw 2 0x17df5df 8 0x12c020c04013702]⟩,⟨2,0x2cac55bd35366dc48a,0x111001010021,[.raw 2 0x357ddfd 8 0x13002012f022404]⟩,⟨2,0x1839517520f928ee93e,0x210010000111,[.raw 2 0x3df7fd5 10 0x131020132020c020306]⟩,⟨2,0xc8995b253959e09056,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17608.length) := [(0x7be394a02a8da4177a,3,40),(0x2b4d3857a6e4ea97378,4,25),(0x842a53d70a654546d32,10,49),(0x183c6a311035448395e,12,53),(0x342debaaf1dbcf1e04,13,24),(0x30d92bf89deece4738,13,25),(0x7543d70955581f9435c,13,36),(0x9c04d93b4b28ffd5dc6,13,49),(0x24875bbcc52bcb302c0,13,52),(0x676ee8db4084d1a9ffc,13,54),(0x348a035309d1c16a91c,13,55),(0x59f283cdd3e1e31a5e0,13,57),(0x36e5cd36d1da00b5280,15,34),(0x13d9b40d5bff411aa824,15,36),(0x3fbd08bc2de00c84eaa,15,49),(0x8681f9f887ce5bd1716,15,55),(0x11390005f87d7a24172,16,52),(0x10368e1b594cd3f4196,16,55),(0x60bbaf529e39d27d528,17,57),(0x6cd41ce61311a2a7520,18,35),(0x385dba8abd330fe0c6,18,47),(0x82a7c00ea647d56e070,18,56),(0x332af97621a9530a370,20,49),(0x4499eea0c44acff4b90,20,53),(0xe00fc17445f25b4b78,21,35),(0xd5aec9b2866a2b18f98,21,36),(0xc668eeef46b7c12152,21,57),(0x854be9fb40353abf50c,22,36),(0xc22725b202e7ffbf6c0,22,49),(0x419d51c6dd7171b22c,22,53),(0x3e7f19f8ef5869ec80c,22,56),(0xdf24e68893dbab1da8,24,29),(0x340377cce40d523cef0,24,34),(0x26435e99c68ab63c5a0,24,36),(0x64a0b0045b2e0af81a,24,40),(0x2e7a570ed8b98ba3472,24,49),(0x2ff5141093a612d6192,24,55),(0x25fab6fe058ae10d02e,24,57),(0x9ee4ac1354fa28977c,25,25),(0x4e9d21cb8a125f88f0c,25,34),(0x1a21a0b71840caa315e,25,48),(0x6e353117f24c6593b58,25,51),(0x14a2625f73afd4b3720,25,54),(0x2bbe0b11da02804833f8,29,36),(0x33f6687ead07a571442,29,49),(0x8aebdfabea0ff0f35a6,29,50),(0x2b7164e06f9387219e6,29,53),(0x45832864508ce92eb50,29,57),(0x7100607ba19594a8fac,32,35),(0x7c0c9bb58be8a5e31ea,32,44),(0x953e29e15cfcf9e5d8,32,52),(0x60391ea73dd7ae5c3a,32,53),(0xce46f1696008593e8,33,36),(0xa345c7e249317482dc,34,38),(0x148615dd6e7f4249d64,34,40),(0x143d4854596eafe7c718,34,53),(0x6fb57ee3cdce044a56,35,42),(0x40c3667e2d5cdb96f52,35,44),(0x10040fd3b7412ea6fa6,36,38),(0x3a7732c4f355f5bc28,36,40),(0x5d18b042b6afebff6c,36,41),(0x263bfcc71e59cdcf4868,36,51),(0x114c801d1133282c0c,38,57),(0x438f605778b06fc940,39,56),(0x181d0d317a844b676,40,40),(0xa2d9d10064eb12816e,40,43),(0x52bae33162eeab04c8,40,55),(0xc51b108bf5e88cb0d7,40,57),(0x3bc30eb1dc05438351,41,57),(0x2c36eaba244eed55051,43,49),(0xbe58cf4aa6e11b2bc26,43,53),(0x1a9230850ea757b1403,43,55),(0x7933ac111f2a0da2de4,49,54),(0x5d468d3a63ca68d019a,49,55),(0x92d7158a85c872486a0,50,51),(0x1030b85f75d5d7cf268e,50,54),(0xf6eabab019f4111a1a,51,55),(0x91ceccdc8e42ea3965f,51,57),(0x1f566b90016f6f4fc9e,52,57),(0x10b854fa5372ef95573b,55,55),(0xd611919ac1cc96a694e,56,56)]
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
theorem conclusion : AffineWireTree.Solves t17608 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17608

namespace W113Vega13.C00.N17609
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17609
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17609.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x28669aab5f98002be46,0x11012001011,[.raw 2 0x3d77f75 8 0x13702012c020c04]⟩,⟨2,0x1b7272d8c712bc602f2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x83a606fc9ed5e0bb56,0x1001010200110,[.raw 2 0x1f77fd7 16 0x138020139013401300224022302030c]⟩,⟨2,0x2a9ae84cc066ed85cac,0x1001010100120,[.raw 2 0x1f777df 10 0x1380201300224020306]⟩,⟨2,0x1002415de8a8760f788,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x9c4ca942ef64e489f8,0x1002010100110,[.raw 2 0x1ff77d7 12 0x13802013901340130020308]⟩,⟨2,0x959b3e144c6624cf04,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x4a7665b34de2384a94,0x110201010011,[.raw 2 0x35fddf5 12 0x13002240401390134012f06]⟩,⟨2,0x42a072e1fdca310be84,0x20110101100,[.raw 2 0x3fd775f 8 0x139020130020c04]⟩,⟨2,0x4b64e874bd8c9b98,0x1002110101100,[.raw 2 0x1fd775f 10 0x1390134012f06013002]⟩,⟨2,0x43b70cc38030b44490,0x1020110101100,[.raw 2 0x1fd775f 8 0x139020c04013002]⟩,⟨2,0xfc22b951e237c2b4c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13302012c020304]⟩,⟨2,0x2c673e8f0cfb6106e32,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x165ae910e8807b37de,0x10210101100,[.raw 2 0x3df775f 8 0x139020134020104]⟩,⟨2,0x8c85a59b4ffb80528e,0x10110201100,[.raw 2 0x3dd7f5f 10 0x1390201340223020106]⟩,⟨2,0x13fe2463096cf2a446e,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x34f2120981464c3164,0x112001010011,[.raw 2 0x35fddf5 10 0x1300201390134012f06]⟩,⟨2,0x519f698c6edecbc252,0x110101211001,[.raw 2 0x35ddd7d 16 0x139013401300224022302030c013802]⟩,⟨2,0x1b993325ffdf14920c4,0x210010000111,[.raw 2 0x3df7fd5 10 0x131020132020c020306]⟩,⟨2,0x4cac7a86aa2b46dc1a,0x1012010000111,[.raw 2 0x1df7fd5 8 0x133020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17609.length) := [(0x303233b8bab1e148a48,3,15),(0x2414e7179a1d2d37f98,3,26),(0x1bfcb0f021962ec9096,3,38),(0xfa11242ef0d39aa4dea,12,53),(0x2412124fc5a7a54050c,13,26),(0x319599aed7ae76866c8,13,33),(0x8c22697d22f986b12aa,13,43),(0x8a5c3bf70ad0fcbc074,13,49),(0x8abcb2915a1a827b0d4,13,52),(0x1d9f3f0f68f8d1c37ba,13,55),(0x9e8ba9b0fecb770cac8,15,49),(0x62f419f44217d605b1e,15,55),(0xb13d080b2432ee9e7e,17,47),(0xca5befc8509e2b1b24,18,24),(0x1b973ef2947ce20c260,18,47),(0x7468196ba9f2cbc04da,19,52),(0xc495fb111922053d174,21,36),(0x19298a7ae0ba26b1f4,21,56),(0xf91865b82c578dacee0,22,36),(0x2578fdc0e6347d5362,22,47),(0x9e45f5ed3fb843f66f0,22,49),(0x7225df0324f60b95e84,22,53),(0x2eff10ef79888d36cd0,24,25),(0xa8561ca4beb70637f28,24,35),(0x1578e8324bf17ceffc,24,40),(0x541aada882fade16b4,25,25),(0x24649aeedd041107cc,25,26),(0x5adb6de75f0e968dd58,25,49),(0x6710edd83c500bed3c,25,51),(0xfe3848b9089e27ad78,25,52),(0xab1d722d5d3391834c,25,54),(0x37abcd364d48627225c,26,36),(0x2e45e552e643eb3f680,26,49),(0x6718a5f4f6ac65e9f84,28,36),(0x997090cc918bc10bb08,29,36),(0xf5b0d6d2b84bd97ca,29,44),(0x18eb63cf65593745efc,29,50),(0xcb9d8980b48bd6bc40,29,52),(0x1e2b83dd47cdfc0d85ec,32,36),(0x82bf3a65effc6be5b2a,32,44),(0x3f4505b28fda93fcda2,32,49),(0x6dc1d968a9b1fd7ae02,32,52),(0x2196d53a933c9dc1bee,32,53),(0x2ded0d7b0f2f6e094b6,32,56),(0xdb294eaa88bf308720,33,36),(0x152782a3647d6ff67bc,33,49),(0xc653f4821adf1548f8,34,40),(0x413fb05f3523d872c38,34,53),(0xd95053f58fc730186a,35,40),(0x242ef1af05bc52139126,35,46),(0x259da662095f6cc1516a,35,53),(0x1a21e922c0815f4931a6,35,57),(0xa73b4771636ad46db8,36,38),(0x448097d9af74d13a5dd2,36,51),(0xb02ea9b959cdc1bf7,39,56),(0x21e35217f80bcef2e,40,40),(0x4c421a6e0972575822,40,55),(0x3e4418efeb6ed534d9,40,57),(0xed6a493f7c4ff494aa,42,56),(0x8df70f9c6e47cbdd01,44,44),(0x1d61ba574c3904f3768,46,50),(0x16191755d6a102a2a8d,46,56),(0x87a7d349e7936fb5e37,47,47),(0x6ac6a867c05ce21ef82,48,49),(0xc2a16d805d9e6224f7b,48,53),(0x2076dddd4393c82ae8,49,49),(0x2aa1e9fa3bd9eeade58,49,54),(0xcc1a6f2bb6bb6c80a65,49,55),(0xcff84cd3ddcaa3f491d,50,54),(0x294c2d8964779e38620,54,55),(0x1180219123fcd83479e7,55,55),(0x65e45a1cb022cf7e87,57,57)]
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
theorem conclusion : AffineWireTree.Solves t17609 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17609

namespace W113Vega13.C00.N17611
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17611
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17611.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x5afd6,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020138012f012c06]⟩,⟨2,95290,0x1001010102110,[.raw 2 0x1f777d7 6 0x12f02013802]⟩,⟨2,45263,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x29e15,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,57741,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f0201380133013206]⟩,⟨2,28245,0x110101012001,[.raw 2 0x35dddfd 6 0x13802012f02]⟩,⟨2,38730,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,73175,0x11012001011,[.raw 2 0x3d77f75 8 0x13702012c020c04]⟩,⟨2,81890,0x1010010201111,[.raw 2 0x1df7f55 14 0x1380133012f022402230a013202]⟩,⟨2,35432,0x210010000111,[.raw 2 0x3df7fd5 12 0x1310201380132012f020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17611.length) := [(6657,0,0),(13302,0,1),(13314,0,2),(13278,0,3),(13311,0,4),(13272,0,5),(13213,0,6),(13286,0,7),(13305,0,8),(13316,0,9),(13313,0,10),(13328,0,11),(13266,0,12),(6570,1,1),(13438,1,2),(13324,1,3),(13167,1,4),(13370,1,5),(13397,1,6),(13222,1,7),(13193,1,8),(13148,1,9),(13413,1,10),(13320,1,11),(13330,1,12),(0x1aa977,1,49),(6550,2,2),(13234,2,3),(13378,2,4),(13196,2,5),(13203,2,6),(13341,2,7),(13376,2,8),(13418,2,9),(13285,2,10),(13288,2,11),(13286,2,12),(0x11e58e,2,36),(6654,3,3),(13272,3,4),(13286,3,5),(13289,3,6),(13317,3,7),(13308,3,8),(13304,3,9),(13303,3,10),(13286,3,11),(13296,3,12),(6632,4,4),(13380,4,5),(13406,4,6),(13265,4,7),(13243,4,8),(13274,4,9),(13233,4,10),(13298,4,11),(13351,4,12),(0x4abb67,4,36),(6622,5,5),(13195,5,6),(13355,5,7),(13358,5,8),(13341,5,9),(13256,5,10),(13277,5,11),(13269,5,12),(6602,6,6),(13373,6,7),(13422,6,8),(13395,6,9),(13292,6,10),(13311,6,11),(13261,6,12),(6624,7,7),(13235,7,8),(13238,7,9),(13300,7,10),(13307,7,11),(13314,7,12),(6618,8,8),(13174,8,9),(13313,8,10),(13283,8,11),(13300,8,12),(6579,9,9),(13326,9,10),(13280,9,11),(13280,9,12),(6645,10,10),(13295,10,11),(13313,10,12),(0xc36fc3,10,36),(0x7a5231,10,49),(6637,11,11),(13274,11,12),(6585,12,12),(0x170f5d,12,25),(0x50b8d,12,43),(0x201291,12,47),(0xe547e,12,49),(0x15c41c,12,52),(0x18364f,12,55),(73047,13,52),(47410,15,18),(25043,15,25),(0x32194,15,52),(0x8a2e6,15,55),(0x4e7c8,16,52),(0xa2282,18,35),(74328,21,36),(0x508f1,24,35),(0xe0cf5,24,47),(15430,24,55),(7380,25,38),(0xaedf2,26,35),(0x961d0,29,50),(0xaaedc,29,53),(0x8ff1f,29,57),(0xa27f2,32,35),(359,34,38),(66709,34,39),(0x1ce8fc,34,49),(0xc3a96,34,50),(73184,34,53),(0x32e1ff,34,57),(0x129d18,35,35),(0x1e017,35,51),(37832,35,52),(0x14bf4d,35,53),(0x2bd892,35,54),(0x19db41,35,56),(42311,36,41),(0x85170,36,43),(0x7a711,36,44),(0x8e0e9,36,48),(0x1eb0ec,36,51),(82403,36,52),(0x178589,36,54),(0x1367a3,36,56),(8484,39,46),(15681,39,47),(46,39,52),(35145,40,43),(0x19d60,43,43),(0x3914c4,43,47),(0xb3b70,43,49),(27913,43,53),(0x193258,43,57),(0xc163e,47,47),(0x22336b,47,49),(62610,47,53),(50702,48,49),(0x5cf86,49,49),(0xf27c0,49,51),(0xda8cd,49,55),(0x105f7a,49,57),(0x160e53,50,54),(0x13d97c,52,57),(0x90011,53,55),(0x16428b,54,56),(0x18c5a3,54,57),(0x3eb34,55,56),(0x75f19,55,57),(0xc3eff,56,57),(0x3710a,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x186f7,![2,-3,-3,1,1,0,-4,4,0,0,2,-1,1]),(1062,![2,-2,2,4,4,3,0,-2,-4,-4,-1,1,0]),(62849,![2,3,1,-1,2,-4,-2,1,0,0,-2,2,1]),(58,![2,9,14,1,-4,-10,-4,18,-11,-11,13,-15,-40]),(50387,![3,-3,-4,0,-4,1,-2,3,1,1,1,1,3]),(0x25553,![0,1,-2,3,-2,-1,2,1,0,0,4,-3,-2]),(51,![6,-40,37,4,-28,27,39,-17,-32,-32,8,-1,14])]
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
theorem conclusion : AffineWireTree.Solves t17611 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17611

namespace W113Vega13.C00.N17612
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17612
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17612.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4c0ae23e7a27614,0x120100111100,[.raw 2 0x37df55f 8 0x139020404012b02]⟩,⟨2,0x57a70fa2b668714fa,0x110101012001,[.raw 2 0x35dddfd 6 0x13802012f02]⟩,⟨2,0x1b4e53df457562de2,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xcbab10bc433fa0a2,0x112101010001,[.raw 2 0x35dddfd 10 0x1380133013206012f02]⟩,⟨2,0xae7d66c4ee2c31f3e,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x8e6d05a008d20ffd4,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020139020404]⟩,⟨2,0x58abf5b32236e172,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,0x399ac8a3f92c08e9e,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020138012f012c06]⟩,⟨2,0x2791b98cbdba87e7a,0x1100102110100,[.raw 2 0x17df5df 8 0x12c020c04013702]⟩,⟨2,0x6d5f1ceef1b1efee,0x120100101100,[.raw 2 0x37df75f 8 0x13902012b020404]⟩,⟨2,0x7ba6890c8c6a3e6ca,0x110100201100,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩,⟨2,0x5d978c0b36a4b8d90,0x210010000111,[.raw 2 0x3df7fd5 12 0x1310201380132012f020c08]⟩,⟨2,0xa0276f420d4a0686,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1330201380132012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17612.length) := [(0x2d83cedf83a9a3906c,3,13),(0x626406d05a6c9ea5c,3,26),(0x1b8fdba05b0c945b18,12,18),(0xa876edbff39ad31c,12,39),(0x3561e57f40377aca38,12,52),(0x10490db1827e267d52,13,47),(0x1dfe4e4173eb4dd658,13,52),(0x241d6ca321113ada1c,13,54),(0x1a4ebf73533f0df88,14,47),(0x104ca56e1e90e37aa0,15,36),(0xd1bb32803a7a044da,15,47),(0x1eb861959b557b500c,15,49),(0x5fa11fe2e6cbabe5e,16,47),(0x81314d5301b311974,17,47),(0xf54a2fbc9c9964a98,20,36),(0x95c245e381bebee44,20,49),(0x5fb89e04d03cd6d54,21,36),(0x3fa8c03493f1027d0,22,36),(0xb80aed39d4759b3b4,22,47),(0x9772f9cb528a4a1da,22,49),(0x7a22fcc9bfa992d0c,22,53),(0x8f839d054d0600db0,24,25),(0x9330980bf0d6ae4c,24,40),(0x19d51872a3467273fc,24,47),(0x5fa7755397e2722e6,24,50),(0x33faf254b765c6358,24,52),(0x5d7324ab1b38c6fae,24,55),(0x466bee254122840c4,25,25),(0x583d61d050ffff61e,25,46),(0x1455e918a1db235c4c,25,52),(0x5e044235193d3e38e,25,53),(0x4542b3b479f5bd970,25,54),(0x30687166d5de1901c,25,56),(0x13cc887c14ca77a498,26,35),(0x393f0b1b692a097fcc,26,36),(0x15cfdb2a3de0c81b4,26,53),(0x61a01244b8ab17f0e,26,55),(0x6ea60f2943fb42a36,26,56),(0x29fcafc5367eb8c1f8,29,36),(0xdad07b526dde0a5a,29,39),(0xca02677c1194af072,29,49),(0xe72613c82278601ec,29,50),(0x54826e62915dd8db0,29,52),(0xc5f7909450c136b24,29,53),(0x87e0fad378e5c0a72,32,44),(0x43ef2a3a05a9acf1c,32,56),(0x1479e5998d956b3dcc,33,36),(0x2cdce427f51192c,33,39),(0x124e7b99615e42ecc8,33,44),(0x1b00483d217b82fd6,33,49),(0x20045cfe578e39a48,33,53),(0x71bfd2555bac206b4,33,56),(0x35b4797b1bed3f06,34,40),(0xaae49d3559a606e3e,35,46),(0x3f64d7f0a25d82f962,35,53),(0x78f0a80954a5dd814,36,38),(0x906bed89bb22307e,36,41),(0x3ea4c3a5d7c9b026e0,36,51),(0x32d0f9fc15e48a8cf4,36,54),(0x8a0b281064f6dfe7,39,51),(0x2dbe3da5141127c3,39,57),(0x405405783ecb041c,40,54),(0x3ed1e3ebea66fb4b,40,55),(0x134e7a59d4293a470,40,56),(0x259520c8c6ddff510,40,57),(0x14792049faaeb3d8,41,56),(0x17e768573f217cfa0f,43,43),(0x80e121dc63bfabfd,44,44),(0x175eb80f4ef15a9b5a,47,47),(0x890f4b00f357ff87d,49,49),(0x1182c5891cba0a8778,49,54),(0x1ff9f018d8093008c3,49,56),(0x21a958443b4893432,50,52),(0x2380b0ec1ea311c841,50,54),(0xb4bf01cbdc158af9c,50,57),(0x40758447f2d169a67c,53,57),(0x73843dfe49abd5c8b,54,55),(0x9977afd9474abe303,55,55),(0xbbcf99f267928a252,55,56)]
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
theorem conclusion : AffineWireTree.Solves t17612 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17612

namespace W113Vega13.C00.N17613
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17613
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17613.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xa2d5db1,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020137020304]⟩,⟨2,0xf62dcc7,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x83a2f59,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,0x5463d24,0x211011000011,[.raw 2 0x3d75ff5 14 0x1320131012b0203080137020304]⟩,⟨2,0x2a4282d,0x1200100111100,[.raw 2 0x1fdf55f 14 0x13702030401320131012b020308]⟩,⟨2,0x3d30e15,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3358005,0x2100100111100,[.raw 2 0x37df55f 8 0x137020304012b02]⟩,⟨2,0x331b4ba,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x7abb809,0x210010000111,[.raw 2 0x3df7fd5 10 0x131020132020c020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17613.length) := [(0xb9f94,0,0),(0x173806,0,1),(0x173346,0,2),(0x17368f,0,3),(0x1736b6,0,4),(0x173516,0,5),(0x17341e,0,6),(0x17382d,0,7),(0x17304d,0,8),(0x17303e,0,9),(0x1739f4,0,10),(0x17357a,0,11),(0x173a87,0,12),(0xba05f,1,1),(0x173738,1,2),(0x1736ba,1,3),(0x1737f2,1,4),(0x172e8d,1,5),(0x1739ac,1,6),(0x17376d,1,7),(0x173324,1,8),(0x1732e6,1,9),(0x173916,1,10),(0x1735f4,1,11),(0x173507,1,12),(0xb9e42,2,2),(0x17366f,2,3),(0x172f76,2,4),(0x17352b,2,5),(0x1739dc,2,6),(0x173521,2,7),(0x173494,2,8),(0x173458,2,9),(0x1736db,2,10),(0x1737d2,2,11),(0x1734e3,2,12),(0xb9afd,3,3),(0x17358a,3,4),(0x17359c,3,5),(0x173606,3,6),(0x17366a,3,7),(0x173554,3,8),(0x17358e,3,9),(0x17369b,3,10),(0x1735da,3,11),(0x1735d2,3,12),(0x21d741ad,3,16),(0x27088f04,3,18),(0x4e4fa589,3,24),(0x10b42b82,3,25),(0x1b3a94185,3,34),(0x1eb98d58c,3,35),(0xe8ce65d,3,36),(0x24a5427,3,40),(0x71ac1f1f,3,47),(0x748f59f6,3,49),(0x14a6148fa,3,53),(0x18dcdab7,3,55),(0xb9fd3,4,4),(0x173437,4,5),(0x1734ee,4,6),(0x173509,4,7),(0x1738f0,4,8),(0x1738f6,4,9),(0x173348,4,10),(0x173564,4,11),(0x17378d,4,12),(0x9c94e605,4,49),(0xb9d9e,5,5),(0x17342b,5,6),(0x173570,5,7),(0x173784,5,8),(0x1737ee,5,9),(0x17350f,5,10),(0x17359d,5,11),(0x1736a3,5,12),(0xb9f62,6,6),(0x173269,6,7),(0x173346,6,8),(0x173352,6,9),(0x173800,6,10),(0x173460,6,11),(0x173789,6,12),(0xb9d81,7,7),(0x17351e,7,8),(0x17353e,7,9),(0x173a57,7,10),(0x173337,7,11),(0x173268,7,12),(0xb9e27,8,8),(0x173c8f,8,9),(0x173094,8,10),(0x17378f,8,11),(0x173371,8,12),(0xb9e5f,9,9),(0x1730a7,9,10),(0x173795,9,11),(0x173372,9,12),(0xb9fdb,10,10),(0x172ee3,10,11),(0x1733a7,10,12),(0x1a9672ef,10,25),(0x21dcc1f0,10,49),(0xb9ebd,11,11),(0x173943,11,12),(0xb9e69,12,12),(0xce4bba,13,54),(0x6f3b0b5,15,49),(0x1a16f6e7,16,36),(0x2ca8db,18,35),(0x5c713deb,18,36),(0xa2829f1,18,47),(0x9e957cc,18,53),(0xe5147e9,18,55),(0xb410044,20,35),(0x180cc4b,22,35),(0x3c17eb11,22,36),(0x5871c37,22,47),(0x1c4f1a7,22,53),(0x2fdff78,24,25),(0x335d613c,24,35),(0x71cf134b,24,36),(0xd751cca,24,43),(0x1462585,24,47),(0x1e46861,24,49),(0x9c7de8,25,29),(0x31023ba2,25,34),(0x217a6da2,25,43),(0x9cb61b8,25,48),(0x11ea8fea,29,53),(0x1c9cc9f5,31,36),(0x76ad1257,32,36),(0x268c7eb9,32,43),(0x5ae92c7,32,47),(0xbb67846,33,36),(0x185e9a9,33,53),(0x80ecd70e,34,36),(0xfb50c5f,34,47),(0x7be80e42,34,53),(0xc0639f,35,40),(0x1294beee,35,52),(0xa43c811d,35,53),(0x49d2146b,35,54),(0xbdbf4096,35,55),(0xdd054d3f,36,47),(0x3fc071b1,36,49),(0xf74a7edf,36,54),(0x64ccc7d9,36,55),(0x676f1f,39,46),(0x57b0a8,40,46),(0x48137a,40,47),(0x3b3960a,40,54),(0x43e1fe99,43,43),(0x35f6bf81,43,49),(0xc1edff9,43,54),(0x1220d5ee,46,50),(0xaf5df5b,46,53),(0x431c7b6a,47,53),(0xab2c4cae,47,54),(0x41822fa1,47,55),(0xc11bccb,49,51),(0x54f67c43,49,54),(0x71c0bd22,50,54),(0x2523f5ce,50,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xacf64,![18,-29,-24,0,2,21,-40,23,4,4,12,-15,-8]),(21715,![23,-29,10,0,-22,20,-5,-18,-17,-17,-19,31,40]),(0x81b5a,![9,23,-18,0,31,-22,-35,3,18,18,-40,40,6]),(48858,![40,22,-28,0,33,-14,14,-2,-25,-25,20,-17,27]),(0x47051,![18,2,15,0,-6,-16,-11,1,-19,-19,25,35,-40]),(0x37a05,![1,10,23,0,-26,-8,35,-40,-8,-8,-25,29,35]),(0x2eb9ec9,![3,2,-2,0,4,-2,-4,0,-1,-1,-1,3,3]),(0x1a6c7b,![20,9,-25,-4,13,-35,40,-2,11,11,4,-15,-6]),(0x136199,![29,37,25,6,-36,-23,-1,27,-37,-37,40,-4,-12])]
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
theorem conclusion : AffineWireTree.Solves t17613 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17613

namespace W113Vega13.C00.N17614
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17614
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17614.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x52d52c500dafdc800,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x2c57eed19aa0d190,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩,⟨2,0x2ff986171e95db176,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x34f2af8da0b8aace0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1008a881c36b892bc,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x15f0f6adae295b43c,0x100120111100,[.raw 2 0x37df55f 21 0x5360a3214310a240220021906181e030f11012b02]⟩,⟨2,0x1e1405a7365f27cc6,0x210010000111,[.raw 2 0x3df7fd5 8 0x131020136020904]⟩,⟨2,0x150da8c973231fe2,0x111001010021,[.raw 2 0x357ddfd 8 0x13002012f022404]⟩,⟨2,0xbb2236bf2f4f2560,0x1012010000111,[.raw 2 0x1df7fd5 8 0x133020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17614.length) := [(0x88d8afc688fed2d5c,3,15),(0x2c482bac6cb352b7c,3,21),(0x30b15917599a11b48,3,25),(0x936455edc8666ab5c,3,26),(0x61adee4d6c0e95f54,3,32),(0x1313df05483864aec,3,40),(0x1e1b2f9976fa7196c,13,29),(0xd771d759927ce8510,13,49),(0x5744c34730dfd495c,13,52),(0x6f34356ff812d0fa4,15,36),(0x2f87dc72192bbdf8e,15,46),(0x2de28c6da0395ad6e,15,49),(0x72288ef629dfb3da2,17,54),(0x6e1246c5132974b8,18,24),(0xae0c70674a63989a,18,54),(0x1e31404e9d2b6bea8,20,36),(0x624292e8476518f52,20,49),(0x48c25d32552840c0,20,50),(0x61d9dc95d08df5ef4,21,36),(0x1c3f1450844657b90,21,49),(0x6360244ba8591bdc,22,35),(0x823e0619675ee4c,22,36),(0x67ea123df6ed30b3e,22,47),(0x424284b2c1b0e6554,22,49),(0x37e100c5354d4a2c0,22,53),(0x3e03f46c02998acf8,22,54),(0x202dbb0b79a18a0,23,24),(0x21ceb866cb4cc3920,23,35),(0x387d5493dfdfa1d8a,23,49),(0x3b540a7abb6f986a4,24,25),(0x3dbbc4d439483a0e8,24,29),(0x5db6236a6d861f334,24,34),(0x5d9a18de41c435fd0,24,36),(0x581f85e6bfe724ce,24,40),(0x13b0d4977b99df02,24,41),(0x720812feee8b040a,24,46),(0x5c2537f291676f0a0,24,49),(0x100e17ed452d61b4e,24,54),(0x1ba5cf8d83c4fecac,25,33),(0x5087d8c74f64f194c,25,43),(0x5571f3925b7857e6,25,48),(0x3175786fb2ff97c0c,25,51),(0x88abeb0ef608b1198,26,54),(0x687e368f5de2183c,29,29),(0xdc85cab7cc868e41c,29,36),(0x50f287c0435e2f26,29,43),(0x57034b2466da4c3a0,29,44),(0x75278efa367815c6e,29,50),(0x27d8e34e62bdad226,29,52),(0x1f4aa06a99bdccf3a,29,54),(0xccf4f92c78f3a970,30,51),(0x35e0f057ffccc33e,31,43),(0x14d07cad16f503a0,31,51),(0x191057e6cc403167c,32,32),(0xf20ff4ee574bd8a8,32,46),(0x6dc701e631901aca,32,50),(0x6a2f3bcdf27849bd4,32,53),(0xea2a1b9d238b0eaac,33,36),(0x8fda5d9430d986ea0,33,49),(0x1b56daed574b4fd8,34,39),(0x88cbf6c538ea3c6c,34,40),(0x2c415cda13cc5c542,34,46),(0x25ae38206e33f48e4,34,47),(0xd852f890c6654e38c,34,53),(0xb45c2171dd25354c,35,40),(0x215c711784b138fa0e,35,46),(0xcc9681a7666fd252,35,53),(0x27df393c73d4cb3f8,36,38),(0x18800fdf2c82544fa8,36,51),(0x71508e94eab453e6,39,47),(0xc290102762d449bd,40,43),(0xb7d84085e1aefb4,40,49),(0x10d2e115e5b3f4b,40,51),(0x3cb633761884ec6b,41,43),(0x1163a90fa078accca4,43,43),(0x4c450ff0ffa91979a,47,51),(0xb10ddec8aeb9c3176,47,52),(0x120652c3f69f91a252,47,53),(0x1a16f2fb55ed64f5c,49,51),(0x236888d39f0bfdc3b,49,52),(0x66be58998c734ce20,50,51),(0x62cb78863a629dc50,52,54)]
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
theorem conclusion : AffineWireTree.Solves t17614 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17614

namespace W113Vega13.C00.N17616
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17616
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17616.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1db3dd9374244116f1e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xa6a3ebe6361b92ce2c,0x1011021000011,[.raw 2 0x1d7dff5 23 0x12b020a3605350531052c0a240a2302200618020f0f13]⟩,⟨2,0xa913b28c6cb1b2927a,0x210010000111,[.raw 2 0x3df7fd5 10 0x131020132020c020306]⟩,⟨2,0x18dcbd59eb540eabd72,0x110101010021,[.raw 2 0x35dddfd 23 0x5361435052c0f2b0a2402210420021902111913012f02]⟩,⟨2,0xba76494e1501d14c28,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13302012c020304]⟩,⟨2,0x3b93a1dadafe473924,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x3a3f82097591229d6e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xdb011a4b9e3be28a64,0x1001010101120,[.raw 2 0x1f7775f 23 0x12f0205361435052c0f2b0a2402210420021902111913]⟩,⟨2,0x1bb3acb8065f43966c,0x100120111100,[.raw 2 0x37df55f 23 0xa3605350531052c0a240a2302200618020f0f13012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17616.length) := [(0x2df96f493f8fb1b6b10,3,18),(0x53bd8937a40cd2ff5a,3,40),(0x84ace6414a284946b8,12,18),(0x16d3f5c4d6fb5e67590,12,26),(0x64041a2786616b03c,13,23),(0x3fc266ebe08e917104,13,24),(0x506123ae5626c960620,13,36),(0x1b290a3c43a480cec50,13,49),(0x21afec4cd5d7efca29a,13,52),(0x26ef432f518222ce35a,13,53),(0x10d88900c2f1dab90da,13,54),(0x184e8155ad0af7cce0,14,24),(0x3904dd21c128a92bf0,14,36),(0x262491cefae7a8dc38,15,46),(0x22e01dedc3564646cee,15,49),(0x41d2d399d818c6d90d8,17,47),(0x2c5d7118ef8d13a8fb8,17,52),(0x2d791f01f74969698e,17,54),(0x1d5df8a1f7afb9e533c,18,35),(0x1f41d347c95cf1ab25a,18,47),(0x2ca330df6741cd8491c,20,36),(0x14c782fc860574b1516,20,49),(0x71503aa9d1a2bed95c,21,54),(0x3bc44c4e67c0462610c,22,35),(0x65acc93b6fc0da1ac08,22,36),(0x3e334bdf807f20a7956,22,49),(0x299add8870e27aa330c,22,54),(0x985a6dc681c2dd2e0,23,25),(0x21b1d1ec7a4ba0213fc,23,35),(0x17871317c2cdf4f85cc,23,53),(0x267e46ca87cfc6ed0,24,31),(0x2cfd390682aa5ba390,24,33),(0x2deb45bb9da23b742a,24,40),(0x3a4405eb7f2f81b0d2,24,43),(0x66e4260b23ae7e6352,24,45),(0xdb822e00f62ee2750,24,49),(0x21c91fe767c59606440,24,53),(0xa167dfb355c17a446c,25,25),(0xdb9582a67a3c46f9e0,25,28),(0x1f4b4e3c7ad14c3c,25,29),(0x7cee1a58ae69d327a8,25,33),(0x22854da13017cda504,25,43),(0x42fbfcb6a9e3809164,25,46),(0x483bc2f6125e7a22286,25,51),(0x4908ab61b4272d5764,26,35),(0x13430dcf3729ed2f07c,26,36),(0xf98d6fded02b3d136a,26,49),(0x100854214b5bf9a37a4,27,53),(0x43249157b0f33526640,29,36),(0x2f721cbbc28fa532e6c,29,44),(0x9fb4a9bdba833f6c3c,29,53),(0xa825a831f660e9b02,29,54),(0xfdecc8adc57533bd5e,30,43),(0x23ecc0eb23fdaa663e0,31,43),(0x59fe6c87e6667f906,31,49),(0x186a3c48fb2e62671ae,31,53),(0x2b8d0627e8f4d0b26fc,32,32),(0x6fa4d5755b10f9d8e4,32,33),(0x1d0f7b34e28ef0a911c,32,46),(0x7517689d1c4d1506a2,32,54),(0x41dbbedcb54fa97aca8,33,36),(0x3616d139b6d7b2e180,33,44),(0x2de459c3b035cbe7f0,33,49),(0x12151ffda93509a6ba4,33,53),(0x1331ccb108333337f42,33,54),(0xf7977d3674a2b61a98,36,38),(0xf98aa4fc8258f7b65a,36,51),(0x53c915517a02519e38,38,43),(0x536ec24cf832e04f3f,38,46),(0x3c02a91ac96a8e1288,38,54),(0x1d1381fc4219072685,39,46),(0x3816ec52807cd2ac3c,40,43),(0x66c45e0d813f72c2f,40,49),(0x38c06c3d937a81eae7,40,53),(0x38e8244fb571ca0cafe,43,43),(0x5b49ce28f4f9a69b33,43,49),(0x48a9c5ad81f3fb83a50,44,53),(0x3d1a58a83845e74fd4a,47,47),(0x583f0e51777c428a2d7,48,54),(0x18b006221aaecc9a7,49,53),(0x309ad18232265b5037a,51,54),(0x110a378b3f2274dc097,52,52),(0x1fe0af89424f68d1d34,52,53)]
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
theorem conclusion : AffineWireTree.Solves t17616 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17616

namespace W113Vega13.C00.N17617
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17617
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17617.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,95746,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x34a6f,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013601320131040308]⟩,⟨2,30695,0x1021011001011,[.raw 2 0x1f75f75 14 0x12b020304013601320131020308]⟩,⟨2,0x2875a,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020135020604]⟩,⟨2,0x3ca20,0x210010000111,[.raw 2 0x3df7fd5 10 0x131020132020c020306]⟩,⟨2,0x1c9f1,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,50440,0x110101010021,[.raw 2 0x35dddfd 8 0x135020604012f02]⟩,⟨2,48758,0x120100110100,[.raw 2 0x37df5df 14 0x13601320131020308012b020304]⟩,⟨2,12068,0x1020100110100,[.raw 2 0x1fdf5df 12 0x1360201320131012b040308]⟩,⟨2,15324,0x1020100111100,[.raw 2 0x1fdf55f 14 0x13602030401320131012b020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17617.length) := [(6349,0,0),(15057,0,1),(13818,0,2),(12918,0,3),(12876,0,4),(10679,0,5),(13742,0,6),(12502,0,7),(12876,0,8),(12981,0,9),(14135,0,10),(13268,0,11),(12142,0,12),(5569,1,1),(12819,1,2),(12914,1,3),(13007,1,4),(14214,1,5),(10257,1,6),(14383,1,7),(11365,1,8),(11378,1,9),(14158,1,10),(12603,1,11),(12397,1,12),(5969,2,2),(12941,2,3),(11940,2,4),(12358,2,5),(11591,2,6),(15136,2,7),(13414,2,8),(13375,2,9),(13509,2,10),(12720,2,11),(13016,2,12),(6473,3,3),(12933,3,4),(12937,3,5),(12933,3,6),(12957,3,7),(12973,3,8),(12956,3,9),(12960,3,10),(12958,3,11),(12932,3,12),(0x77751,3,22),(0xc0e52,3,23),(0x49ab4,3,25),(0x125b08,3,26),(0x5c699,3,30),(0x18e5f7,3,36),(0x8bbe0,3,46),(0x3d9f0a,3,49),(0x52b4b,3,53),(0x34531d,3,54),(6026,4,4),(12809,4,5),(14722,4,6),(12650,4,7),(14010,4,8),(13995,4,9),(11667,4,10),(13460,4,11),(13650,4,12),(5782,5,5),(14937,5,6),(12795,5,7),(15144,5,8),(15096,5,9),(12435,5,10),(12338,5,11),(13613,5,12),(5772,6,6),(12842,6,7),(12838,6,8),(12834,6,9),(12648,6,10),(12847,6,11),(11912,6,12),(6010,7,7),(11528,7,8),(11557,7,9),(13209,7,10),(13390,7,11),(13948,7,12),(6052,8,8),(12058,8,9),(11884,8,10),(12981,8,11),(13702,8,12),(6056,9,9),(11837,9,10),(12948,9,11),(13773,9,12),(6658,10,10),(14657,10,11),(12317,10,12),(5943,11,11),(11084,11,12),(6217,12,12),(0x54a1e,13,46),(77445,13,53),(0x6a4c5,18,47),(3412,20,25),(62202,23,36),(46274,24,25),(0xf09e8,24,35),(0xf4a36,24,36),(2410,24,40),(0x6dd53,24,43),(0xde028,24,49),(0x46d36,24,50),(0x6517f,25,34),(0x7a22e,25,51),(12622,25,52),(0xb50fb,25,53),(0x2740d,25,54),(0x26595,26,36),(0x9ba72,28,36),(3066,29,47),(0x3d1d1,31,47),(0x15c188,32,36),(78200,32,44),(0x18813,32,47),(0x63021,32,49),(0x85ea4,33,36),(6179,33,39),(0x2e7c6,33,47),(86574,33,49),(0xb1403,33,50),(0x164b33,35,46),(0x239ab9,36,46),(0x9410f,36,48),(0xdf335,36,49),(0x3ed86a,36,51),(0x301edd,36,53),(0x68b0f,36,54),(14014,38,46),(66472,38,53),(7360,39,43),(14939,39,46),(2641,39,47),(5926,40,46),(0x19d3a9,43,43),(0x5967d,43,47),(0x25a40e,43,49),(0x4f98e,43,50),(0x1d42bd,43,52),(0x36fa3,43,53),(0x5a2f7,45,53),(0x288dd,46,47),(0xbecfd,46,49),(0xf963d,46,50),(0x15657d,47,51),(0x47456,47,52),(0xc9c70,49,49),(0xcaad7,49,53),(0x98830,49,54),(0x176143,50,51),(59121,50,54),(0xd8c86,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(693,![5,18,9,0,-8,-6,16,-31,-12,-12,-21,39,40]),(234,![36,-40,-23,0,-5,23,-29,17,-9,-9,-10,10,25]),(25,![7,19,-31,0,-12,-40,-8,28,35,35,-16,15,11]),(714,![3,0,-1,0,-1,-2,-1,0,1,1,-4,3,3]),(133,![4,-10,-15,0,40,-37,-34,6,9,9,33,-14,18]),(59,![9,-26,3,0,30,39,-40,-5,-18,-18,-15,9,-19]),(2529,![25,-8,-27,0,22,-18,35,-40,-1,-1,13,37,-35]),(97,![30,-39,-33,0,-18,26,-19,40,3,3,9,-28,-19]),(1425,![19,2,-24,0,8,-37,-21,12,24,24,-22,10,40]),(3495,![28,32,15,0,-22,-40,-23,24,-21,-21,40,13,-13])]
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
theorem conclusion : AffineWireTree.Solves t17617 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17617

namespace W113Vega13.C00.N17619
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17619
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17619.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x469e3,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x494e9,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,90712,0x100120111100,[.raw 2 0x37df55f 19 0xa3305320a31021f021a0418020f0f0f012b02]⟩,⟨2,9770,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,81106,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,37990,0x100101211100,[.raw 2 0x37ddd5f 10 0x12c020304012b022204]⟩,⟨2,39392,0x210010000111,[.raw 2 0x3df7fd5 10 0x131020132020c020306]⟩,⟨2,0x1f5c5,0x110020000111,[.raw 2 0x35fffd5 26 0x1310255333c2b012701260a210a19221814170a140a0d018715]⟩,⟨2,2746,0x210010001111,[.raw 2 0x3df7f55 10 0x1310203040132020c04]⟩,⟨2,20315,0x110101211000,[.raw 2 0x35ddd7f 10 0x133020a04012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17619.length) := [(10529,0,0),(20205,0,1),(19716,0,2),(20636,0,3),(20226,0,4),(20723,0,5),(19745,0,6),(20122,0,7),(19837,0,8),(19978,0,9),(20053,0,10),(20815,0,11),(21205,0,12),(0x112106,0,36),(0x10263c,0,47),(0x127ee6,0,49),(0xccc41,0,51),(10243,1,1),(20308,1,2),(20200,1,3),(20559,1,4),(19947,1,5),(20266,1,6),(20194,1,7),(20412,1,8),(20415,1,9),(20004,1,10),(20420,1,11),(20287,1,12),(0x4d6d1,1,44),(10331,2,2),(20073,2,3),(20328,2,4),(19969,2,5),(20656,2,6),(20376,2,7),(20551,2,8),(20446,2,9),(20432,2,10),(19917,2,11),(19629,2,12),(0x965c8,2,36),(10243,3,3),(20076,3,4),(20616,3,5),(20030,3,6),(20287,3,7),(19975,3,8),(20088,3,9),(20292,3,10),(20373,3,11),(20706,3,12),(0xe2206,3,22),(0x14b6a4,3,24),(0x1c2e6,3,46),(10246,4,4),(19907,4,5),(20290,4,6),(20243,4,7),(20453,4,8),(20447,4,9),(20068,4,10),(20388,4,11),(20288,4,12),(0x6286d,4,36),(10460,5,5),(20015,5,6),(20323,5,7),(19853,5,8),(19946,5,9),(20485,5,10),(20340,5,11),(20730,5,12),(10339,6,6),(20378,6,7),(20600,6,8),(20491,6,9),(20484,6,10),(19906,6,11),(19601,6,12),(10138,7,7),(20314,7,8),(20267,7,9),(20368,7,10),(20145,7,11),(20071,7,12),(10315,8,8),(20514,8,9),(20298,8,10),(20104,8,11),(19787,8,12),(0xd47dc,8,49),(10224,9,9),(20271,9,10),(20147,9,11),(19892,9,12),(10307,10,10),(19946,10,11),(19909,10,12),(84993,10,46),(42487,10,49),(10381,11,11),(20952,11,12),(10716,12,12),(0x9ffa8,12,18),(0x20070,12,24),(0x71a77,12,29),(0x3ef48e,12,36),(0x1063d4,12,46),(0xbfc62,12,47),(0x153750,12,49),(0x4115b0,12,52),(0x66b83,15,49),(79128,16,49),(66036,18,24),(0x2383b,18,29),(4605,18,52),(49584,21,47),(0x6f2a7,22,47),(0x28d31,22,52),(0x40154,23,34),(45426,24,24),(76657,24,25),(0x36b37,24,29),(0x1d63f3,24,34),(0x1a23b1,24,36),(0xd968c,24,43),(0x918be,24,52),(77659,25,29),(11511,25,40),(0x623d7,25,43),(0x200fd,29,29),(0xa8d84,29,36),(6713,29,40),(0x5a604,29,43),(0x44e79,29,44),(0xed4b9,29,49),(0x3c608,31,34),(3958,32,32),(0x1c01e,32,33),(0xe76bd,32,36),(0x29d7c,32,46),(0x4ef06,32,51),(0x5b467,33,36),(0x186b8c,34,43),(0x90eee,34,44),(0x3f6f2,34,46),(0xf1ad0,34,49),(0x1165d4,34,51),(0xcb522,35,46),(0xe71ff,35,52),(19511,36,38),(0x41987d,36,43),(0x9c145,36,48),(0x132c68,36,49),(0x7547e,36,52),(11882,42,47),(10023,42,51),(0x111e00,43,43),(0xcd67a,43,49),(0x2cca96,43,52),(0xbddff,44,47),(0x43b5e,44,51),(63189,46,47),(0x320f6,46,52),(0x40845,49,49),(0x2d9e1d,49,52),(0x413b6c,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1121,![3,33,-2,-14,31,-40,-7,-10,15,14,-35,24,14]),(46007,![1,-2,-1,0,4,-1,0,2,-1,-1,0,-1,-1]),(51102,![3,0,-2,2,0,2,-2,-1,-2,-1,-1,2,4]),(180,![33,-3,-23,15,-4,20,-23,-5,-19,-14,-9,21,40])]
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
theorem conclusion : AffineWireTree.Solves t17619 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17619

namespace W113Vega13.C00.N17621
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17621
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17621.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1de7d3fc23308b2bc,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1c3d57b912176d2c,0x1001010201110,[.raw 2 0x1f77f57 10 0x12f020134020a020006]⟩,⟨2,0xc7f102b955d7b0c,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x713a5f587ddaf3fa,0x1011021000011,[.raw 2 0x1d7dff5 19 0x12b020a3305320a31021f021a0418020f0f0f]⟩,⟨2,0x6125f6d752a645e4,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xb1011bec545d6a7e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xa403742daf6c2c0,0x1011010201110,[.raw 2 0x1d77f57 10 0x12f020a040134020004]⟩,⟨2,0x9090fd1261b551de,0x100120111100,[.raw 2 0x37df55f 19 0xa3305320a31021f021a0418020f0f0f012b02]⟩,⟨2,0x525d00b57dbb7e6a,0x210010000111,[.raw 2 0x3df7fd5 10 0x131020132020c020306]⟩,⟨2,0x4013d93a4662932,0x210010001111,[.raw 2 0x3df7f55 10 0x1310203040132020c04]⟩,⟨2,0x3655ca5b2fe949f0,0x110020000111,[.raw 2 0x35fffd5 23 0x13102193537331e2b01260a19161814170a140a0d6913]⟩,⟨2,0x5a0f31196ce5d1a,0x1001120111100,[.raw 2 0x1f5f55f 26 0x12a01290128012701261421141a461801af1101330131012b06]⟩,⟨2,0x306356ed0ebed94,0x110101210001,[.raw 2 0x35dddfd 10 0x134020a020006012f02]⟩,⟨2,0x92e85f41ec0696,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013302]⟩,⟨2,0x25c99d615d665d64,0x110021000011,[.raw 2 0x35fdff5 26 0x1330131012b06012a01290128012701261421141a461801af11]⟩,⟨2,0x52eab652abde2028,0x1110101211000,[.raw 2 0x15ddd7f 10 0x133020c020a06012e02]⟩,⟨2,0x2fde9e9efc0cf1e6,0x1201101110000,[.raw 2 0x1f5d5ff 10 0x132020c040131020304]⟩,⟨2,0x42b85078ba756736,0x100101211100,[.raw 2 0x37ddd5f 10 0x12c020304012b022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17621.length) := [(0x1b156108710405c6c,2,47),(0x636862488851c2d9e,2,51),(0x1c5f235a476cea004,3,15),(0x114c49b13c29ae37c,3,32),(0x6372bef880135958,3,40),(0x39f59ce16e8589020,12,18),(0x10aadf0b11934cb4,12,20),(0x18cd74db9402fc39c,12,29),(0xfd5fca9a14362f8c,12,33),(0x7b8c1dcbb8fb50b4,13,49),(0x174badef7b8b9090,14,26),(0x194bd10bd781ea98,14,29),(0x469ea01afb6509f50,14,36),(0x4160c8775bf1ab34,15,33),(0x19525ee14e1720024,15,49),(0x3b433637948a64cc,15,53),(0x3798e61ee956f694,16,24),(0x14435f00d56590384,16,49),(0xe8494a472a88a188,17,47),(0xcf40d601d0914f20,17,51),(0x1ff32a9b3235c151c,17,52),(0x2694fe10247c1df0,18,24),(0x30ede7194627c1c78,18,34),(0x49164e59ced48944,18,35),(0x1eab8b1d19f16be40,18,48),(0x9715aeecfa3e4318,20,43),(0x4a92cac7bc3361e4,21,43),(0x7802a1d494be6cf4,22,23),(0xd66e390487f6c70,22,24),(0x17b89fb31a5ac0f84,22,36),(0x366beec6f1b61716,22,46),(0x442baedadd8bee6f8,22,47),(0x589fbc018406e84a,22,49),(0x52c4b415601ba3be,22,51),(0x1ea3bd4fa689c753e,22,52),(0x986cf674e55a0f2c,24,25),(0xb46fc719b097bac,24,26),(0x15ca9ebaf9d463fa8,24,29),(0x2f45d23a96aab7e4,24,33),(0x7b6c72ffa512f4288,24,34),(0x766b079ba381a932c,24,36),(0x928107896a96072,24,40),(0x2010f1cae5c4797c,24,41),(0x24c84ff85e52f4962,24,51),(0x157deca2df468e1fa,25,43),(0x10d62a9e45153ca,25,53),(0x9cef428ed2dd3350,26,49),(0x5b9b8a3e4daa09c6,28,49),(0xc0233ebe2a4ec0e0,29,29),(0x6da4d044688b2254,29,33),(0x17db38e717fb98c58,29,36),(0x6813c9377472da8,29,38),(0x43f4877f5d616507e,29,43),(0x3716b2fa8b7e367e0,29,49),(0x6de3bbbaa04266a6c,29,52),(0x9e81088e8e9be16,29,53),(0x1eb664ab686c4240,31,48),(0x1b1fd403f2f9e4bc0,32,36),(0x7f8c7b77aafb15b8,32,46),(0x110f89a618155abfe,32,53),(0x441430379a622c620,33,36),(0x18deb262e40fbad60,33,49),(0x3f35f10c94259ca,33,53),(0x207e1c40d85522dde,36,48),(0xa689be84bd91ede,40,49),(0x83029d3985c7d0d,41,43),(0x26a8487ddea51ab3,41,49),(0x7dfed6279332aba,42,43),(0x19642b301c9854384,43,43),(0x45f643c3f02a7789,49,49),(0xb74de8d6dec71d9f,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1fc6f800d2ed8da0,![3,-3,-1,3,4,-2,1,3,0,-2,1,-1,0]),(0x1ecd45b5ccbdf20,![5,27,3,-1,27,-40,-10,-10,6,19,-31,23,18])]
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
theorem conclusion : AffineWireTree.Solves t17621 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17621

namespace W113Vega13.C00.N17623
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17623
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17623.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1cf20230db7418e1dbf6a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020133020204]⟩,⟨2,0x3c502736a7e5aabec6d78,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x1fd9adabc226b120bd806,0x1011021000011,[.raw 2 0x1d7dff5 17 0x12b020f330a31021b021a0418020f0f0d]⟩,⟨2,0x14360cb019545eec5d050,0x1001010201110,[.raw 2 0x1f77f57 29 0x12f02053605350f3405310530052b14240220021c041602120a0a1419]⟩,⟨2,0xc468413ee20b0e4edd8,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b0222040133020204]⟩,⟨2,0x25dd19298340c120b2576,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0xb3ebc14104509e2fb42,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x133edcf8fc5cbe7deed7c,0x100101211100,[.raw 2 0x37ddd5f 10 0x133020204012b022204]⟩,⟨2,0x15aa3f1248a7f5c43eb22,0x210010000111,[.raw 2 0x3df7fd5 10 0x131020133020c020906]⟩,⟨2,0x12bc7b4e420a3610ce87a,0x110020000111,[.raw 2 0x35fffd5 26 0x1310255333c2b012701260a210a19221814170a140a0d018715]⟩,⟨2,0x294ae3d76895b956edb2,0x110101210001,[.raw 2 0x35dddfd 29 0x53605350f3405310530052b14240220021c041602120a0a1419012f02]⟩,⟨2,0x7f66cc963cd39fc43f36,0x100101210001,[.raw 2 0x37dddfd 10 0x134020004012f020a04]⟩,⟨2,0x8d6135e26aea1e8a9ca2,0x1201101110000,[.raw 2 0x1f5d5ff 10 0x132020c040131020304]⟩,⟨2,0x834e6089b3cc3342788,0x1110101211000,[.raw 2 0x15ddd7f 10 0x133020c020a06012e02]⟩,⟨2,0x3be471c3422298152c4a,0x1200101110000,[.raw 2 0x1fdd5ff 12 0x134020c0401310209020306]⟩,⟨2,0x6b4eaec42a974cc6ceea,0x1000110101120,[.raw 2 0x1fd775f 8 0x12f022404013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17623.length) := [(0x595a4e844f57b051d53ac,0,15),(0x80f44909b75a16ee5c448,3,32),(0x47bd8dddf8509fd57638,3,38),(0xbbe4d508962d8596f424,3,40),(0x3873f73f2f1309962ee18,12,17),(0x2db47c5e5b83f94aff20,12,19),(0x5aac1e31615103c86ce88,12,24),(0x4678d105169a0bed4328,12,27),(0x50c162277614060562968,12,29),(0x94449209b9c51d7beb1cc,12,33),(0x83cd3573a14ff2fe25a8,12,42),(0x108ab35f9c61f1ba05c4,13,29),(0x48f623f280f2e5d1dd56a,13,49),(0x45d43c31e135813bb682c,13,54),(0x26f416bbeac8f8f5b8bb4,14,29),(0x198156e4df849bc93ecc,14,49),(0xb72bbabef163b642b748,15,46),(0x20c755b9ffde16e656788,16,24),(0x38404e8806a111205f8d4,17,36),(0x481af9afd10d15b575d4,17,51),(0x5664e35978d7d8c155b1c,17,52),(0x7c77bd4a36aeb7fe95280,18,47),(0x63e4f98acf74d31fb3a7a,18,48),(0xd1322e475cf569baba,18,51),(0x6378bca5b96d65afaa256,18,53),(0x71b99d4a100fced861c4,19,24),(0x221d3648113bf11416444,20,36),(0x3843f6036beb14bd83e7a,20,43),(0x3206bff1a42f35190a544,20,49),(0x5f4d855277221142a0d7c,22,36),(0x27b5b4d408d3334e8615a,22,43),(0x77023b382aa58ab8c84c4,22,47),(0x3edbc14ab5f7b9c2adcbe,22,49),(0x60502e63ba2d362523c14,22,51),(0x50b076684d33c5b6cb372,22,52),(0x3c5c0ef82050b7b2805a,22,53),(0x1f42eda7fee8370aeaa34,24,25),(0x119219398151ea2a2d56c,24,29),(0x12d6cb15a896ea2d30db28,24,34),(0x8b517c6cc0f4fb74cbdcc,24,36),(0x1878e2b140343197a5a2,24,41),(0x225b06fd64d35612ee0ee,24,43),(0x823b615d00fa977dcfb84,24,48),(0x24f8631e4ce79f1322d78,24,52),(0x7d10b94c4734a32aadc46,25,43),(0x42a0b0ed492de29521a3c,26,43),(0x25ad94672365d591f5aaa,26,49),(0x956a06bf35d867918fa8,27,43),(0x23978144bbcd7de90bcf8,29,29),(0xc0f07e7038f329da1f7a4,29,36),(0x2be20c07779ebb859a2,29,38),(0x93a840f54c0327151fbc8,29,43),(0x109cf6772bbda9692af870,29,52),(0x202a2aaf4907d47d94ee6,29,54),(0x1bda7a1ff6d14771a24c,31,48),(0xc825e1ae35db38064e8e,31,53),(0x7e2c1b255a58576e308be,32,46),(0x5e48d864572041b59c110,33,36),(0x64820302ea73bf382c8,33,40),(0x6c36f341588756aea49e0,33,49),(0xe884cf0b6fede82245b4,33,54),(0x1a2acd6c9039ea198dc56,36,38),(0xde325ce6b5f1ca97b0f,39,47),(0x2c7233fb76265ec37850,40,43),(0x333137d2d7b18e2d0b0f,41,43),(0xdbf6f94e5464fb551818,41,49),(0x770efe2a904113b14d0f4,43,46),(0x26bb5d56d678fc55f22b,46,52),(0x7371583388fc9a099e72,46,53),(0x90b6a7cc6a2ba9ad74a79,49,49),(0x148cffcb90e60a38fe4e8c,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1bfdc0ae89a5d36645dd4,![1,4,0,0,3,-3,-1,0,0,1,-4,1,1]),(0xe851c11ed6148677f160,![4,0,-2,0,-1,3,-2,-2,-2,-1,-1,3,4]),(0x11d222a01e0081674d99c,![3,-3,-1,0,2,0,-4,3,1,1,0,-3,-1]),(0x17010748a8a2b1cc8c574,![3,-2,-1,1,2,-3,3,-1,3,-4,3,0,0])]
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
theorem conclusion : AffineWireTree.Solves t17623 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17623

namespace W113Vega13.C00.N17624
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17624
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17624.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x39843bc1c26,0x1011010200111,[.raw 2 0x1d77fd5 21 0x5350531052c021d0416021502140a0c0f11013302]⟩,⟨2,0xd11a4943e6,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013402]⟩,⟨2,0x15c2c756c4e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020133020204]⟩,⟨2,0xd3a211e61c4,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020130022404]⟩,⟨2,0x3d9ae1c5952,0x1011021000011,[.raw 2 0x1d7dff5 17 0x12b020f330a31021b021a0418020f0f0d]⟩,⟨2,0x15a01866ac0,0x11010201111,[.raw 2 0x3d77f55 25 0x5360531052e052b02210220021c021802160a130134020c04]⟩,⟨2,0x78a727d4c92,0x110101010021,[.raw 2 0x35dddfd 8 0x130022404012f02]⟩,⟨2,0x282ebc9aa7e,0x211010000111,[.raw 2 0x3d77fd5 10 0x1310209040133020c04]⟩,⟨2,0x314cc42ce1a,0x1001120111100,[.raw 2 0x1f5f55f 26 0x12a01290128012701261421141a461801af1101330131012b06]⟩,⟨2,0x5103329d1d4,0x100101211100,[.raw 2 0x37ddd5f 10 0x133020204012b022204]⟩,⟨2,0xb898505ebc,0x210010000111,[.raw 2 0x3df7fd5 24 0x1310237362333032608210e1d081316120e11460c019113]⟩,⟨2,0x751c470a562,0x110021000011,[.raw 2 0x35fdff5 26 0x1330131012b06012a01290128012701261421141a461801af11]⟩,⟨2,0x94cb0e0efa,0x1001121111000,[.raw 2 0x1f5d57f 26 0x19364633462b01290127022614210a1926181417019115013102]⟩,⟨2,0x3099571b5aa,0x1201101111000,[.raw 2 0x1f5d57f 24 0x37362333032608210e1d081316120e11460c019113013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17624.length) := [(0xb660a047c54,0,13),(0x6fe227d36fc,0,15),(0x3b7ccef4944,0,38),(0x736139385a,0,40),(0xfcf471f56,2,42),(0x4a596616440,2,52),(0x1505cf3c25b4,3,53),(0x1c5279d8df32,3,54),(0xa145e0489b4,4,24),(0x6b6f94b41878,9,52),(0x3cd23e1d3d08,10,24),(0x21999d3018dc,12,14),(0x19ce3f583190,12,18),(0xe86fefb3900,12,19),(0x31526a42f34,12,22),(0x18e382c19d54,12,24),(0x6566d4b6a9f4,12,33),(0x405f27e39b0,13,49),(0x56b6892083c,14,36),(0x1c75c504e96,14,46),(0x129a24ae56f2,14,54),(0x9e9d7592f7a,16,49),(0x11598413d20,17,17),(0x239ad6c3f9b2,17,52),(0xe254acc9a84,17,54),(0x97b12047188,18,33),(0x9eb258536de,18,48),(0x161611eb09d2,18,53),(0x1856f8092394,18,54),(0x701e012e498,19,49),(0xf5e85ad18c,20,24),(0xf107ea8e820,22,22),(0x2775dfe7aa4,22,32),(0x17fb7e2ac678,22,36),(0x15d8328147b2,22,52),(0x7c9626fc218,22,53),(0x182f935a765e,22,54),(0x2a484d14dec,24,25),(0x11097ddaa6b0,24,29),(0xc8024bb7da8,24,33),(0x1dd4a976825c,24,34),(0x66638f5e95bc,24,36),(0x25beb4df2df0,24,53),(0x29d2fb619f7a,24,54),(0x481f20f6918,25,29),(0x12f8458e894,25,33),(0xc3e867ada02,25,43),(0x13e0007f29b8,26,49),(0xbf3365fcaf4,29,29),(0x236e56a8358,29,33),(0x237fd1180848,29,36),(0x207945fde704,29,43),(0x6e7b8cdd38,29,46),(0x185918087cc4,29,49),(0x1689fac6455e,29,52),(0x67b0b657d68,29,53),(0x921613cbe70,31,32),(0xa2a274a7b84,31,43),(0xf7ac400d0f4,31,49),(0x1dc192b54584,32,36),(0x425b85d59f0,33,33),(0x14bc99d2c1b0,33,36),(0xb745089831e,33,43),(0x19d0f5d70430,33,49),(0x33325657a42,33,53),(0x35b04cc9a5e,33,54),(0xebe2f9d6e2,36,43),(0xfece2064bf,40,49),(0x1a8dcaaa028,41,43),(0xf71feea858,41,49),(0x56c903fb41,42,43),(0x148d71f790cd,43,46),(0x8d731e764b1,49,54)]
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
theorem conclusion : AffineWireTree.Solves t17624 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17624

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve17624 : AffineWireTree.Solves t17624 goal := N17624.conclusion
theorem solve17623 : AffineWireTree.Solves t17623 goal := N17623.conclusion
theorem solve17622 : AffineWireTree.Solves t17622 goal := AffineWireTree.combine t17622 l17622 goal solve17623 solve17624
theorem solve17621 : AffineWireTree.Solves t17621 goal := N17621.conclusion
theorem solve17620 : AffineWireTree.Solves t17620 goal := AffineWireTree.combine t17620 l17620 goal solve17621 solve17622
theorem solve17619 : AffineWireTree.Solves t17619 goal := N17619.conclusion
theorem solve17618 : AffineWireTree.Solves t17618 goal := AffineWireTree.combine t17618 l17618 goal solve17619 solve17620
theorem solve17617 : AffineWireTree.Solves t17617 goal := N17617.conclusion
theorem solve17616 : AffineWireTree.Solves t17616 goal := N17616.conclusion
theorem solve17615 : AffineWireTree.Solves t17615 goal := AffineWireTree.combine t17615 l17615 goal solve17616 solve17617
theorem solve17614 : AffineWireTree.Solves t17614 goal := N17614.conclusion
theorem solve17613 : AffineWireTree.Solves t17613 goal := N17613.conclusion
theorem solve17612 : AffineWireTree.Solves t17612 goal := N17612.conclusion
theorem solve17611 : AffineWireTree.Solves t17611 goal := N17611.conclusion
theorem solve17610 : AffineWireTree.Solves t17610 goal := AffineWireTree.combine t17610 l17610 goal solve17611 solve17612
theorem solve17609 : AffineWireTree.Solves t17609 goal := N17609.conclusion
theorem solve17608 : AffineWireTree.Solves t17608 goal := N17608.conclusion
theorem solve17607 : AffineWireTree.Solves t17607 goal := AffineWireTree.combine t17607 l17607 goal solve17608 solve17609
theorem solve17606 : AffineWireTree.Solves t17606 goal := AffineWireTree.combine t17606 l17606 goal solve17607 solve17610
theorem solve17605 : AffineWireTree.Solves t17605 goal := AffineWireTree.combine t17605 l17605 goal solve17606 solve17613
theorem solve17604 : AffineWireTree.Solves t17604 goal := AffineWireTree.combine t17604 l17604 goal solve17605 solve17614
theorem solve17603 : AffineWireTree.Solves t17603 goal := AffineWireTree.combine t17603 l17603 goal solve17604 solve17615
theorem solve17602 : AffineWireTree.Solves t17602 goal := N17602.conclusion
theorem solve17601 : AffineWireTree.Solves t17601 goal := N17601.conclusion
theorem solve17600 : AffineWireTree.Solves t17600 goal := N17600.conclusion
theorem solve17599 : AffineWireTree.Solves t17599 goal := AffineWireTree.combine t17599 l17599 goal solve17600 solve17601
theorem solve17598 : AffineWireTree.Solves t17598 goal := AffineWireTree.combine t17598 l17598 goal solve17599 solve17602
theorem solve17597 : AffineWireTree.Solves t17597 goal := AffineWireTree.combine t17597 l17597 goal solve17598 solve17603
theorem solve17596 : AffineWireTree.Solves t17596 goal := AffineWireTree.combine t17596 l17596 goal solve17597 solve17618
theorem solve17595 : AffineWireTree.Solves t17595 goal := N17595.conclusion
theorem solve17594 : AffineWireTree.Solves t17594 goal := N17594.conclusion
theorem solve17593 : AffineWireTree.Solves t17593 goal := N17593.conclusion
theorem solve17592 : AffineWireTree.Solves t17592 goal := N17592.conclusion
theorem solve17591 : AffineWireTree.Solves t17591 goal := N17591.conclusion
theorem solve17590 : AffineWireTree.Solves t17590 goal := AffineWireTree.combine t17590 l17590 goal solve17591 solve17592
theorem solve17589 : AffineWireTree.Solves t17589 goal := AffineWireTree.combine t17589 l17589 goal solve17590 solve17593
theorem solve17588 : AffineWireTree.Solves t17588 goal := AffineWireTree.combine t17588 l17588 goal solve17589 solve17594
theorem solve17587 : AffineWireTree.Solves t17587 goal := AffineWireTree.combine t17587 l17587 goal solve17588 solve17595
theorem solve17586 : AffineWireTree.Solves t17586 goal := N17586.conclusion
theorem solve17585 : AffineWireTree.Solves t17585 goal := N17585.conclusion
theorem solve17584 : AffineWireTree.Solves t17584 goal := AffineWireTree.combine t17584 l17584 goal solve17585 solve17586
theorem solve17583 : AffineWireTree.Solves t17583 goal := N17583.conclusion
theorem solve17582 : AffineWireTree.Solves t17582 goal := N17582.conclusion
theorem solve17581 : AffineWireTree.Solves t17581 goal := N17581.conclusion
theorem solve17580 : AffineWireTree.Solves t17580 goal := N17580.conclusion
theorem solve17579 : AffineWireTree.Solves t17579 goal := N17579.conclusion
theorem solve17578 : AffineWireTree.Solves t17578 goal := AffineWireTree.combine t17578 l17578 goal solve17579 solve17580
theorem solve17577 : AffineWireTree.Solves t17577 goal := AffineWireTree.combine t17577 l17577 goal solve17578 solve17581
theorem solve17576 : AffineWireTree.Solves t17576 goal := AffineWireTree.combine t17576 l17576 goal solve17577 solve17582
theorem solve17575 : AffineWireTree.Solves t17575 goal := AffineWireTree.combine t17575 l17575 goal solve17576 solve17583
theorem solve17574 : AffineWireTree.Solves t17574 goal := AffineWireTree.combine t17574 l17574 goal solve17575 solve17584
theorem solve17573 : AffineWireTree.Solves t17573 goal := N17573.conclusion
theorem solve17572 : AffineWireTree.Solves t17572 goal := AffineWireTree.combine t17572 l17572 goal solve17573 solve17574
theorem solve17571 : AffineWireTree.Solves t17571 goal := N17571.conclusion
theorem solve17570 : AffineWireTree.Solves t17570 goal := AffineWireTree.combine t17570 l17570 goal solve17571 solve17572
theorem solve17569 : AffineWireTree.Solves t17569 goal := AffineWireTree.combine t17569 l17569 goal solve17570 solve17587
theorem solve17568 : AffineWireTree.Solves t17568 goal := N17568.conclusion
theorem solve17567 : AffineWireTree.Solves t17567 goal := N17567.conclusion
theorem solve17566 : AffineWireTree.Solves t17566 goal := N17566.conclusion
theorem solve17565 : AffineWireTree.Solves t17565 goal := N17565.conclusion
theorem solve17564 : AffineWireTree.Solves t17564 goal := N17564.conclusion
theorem solve17563 : AffineWireTree.Solves t17563 goal := AffineWireTree.combine t17563 l17563 goal solve17564 solve17565
theorem solve17562 : AffineWireTree.Solves t17562 goal := AffineWireTree.combine t17562 l17562 goal solve17563 solve17566
theorem solve17561 : AffineWireTree.Solves t17561 goal := AffineWireTree.combine t17561 l17561 goal solve17562 solve17567
theorem solve17560 : AffineWireTree.Solves t17560 goal := N17560.conclusion
theorem solve17559 : AffineWireTree.Solves t17559 goal := AffineWireTree.combine t17559 l17559 goal solve17560 solve17561
theorem solve17558 : AffineWireTree.Solves t17558 goal := N17558.conclusion
theorem solve17557 : AffineWireTree.Solves t17557 goal := AffineWireTree.combine t17557 l17557 goal solve17558 solve17559
theorem solve17556 : AffineWireTree.Solves t17556 goal := AffineWireTree.combine t17556 l17556 goal solve17557 solve17568
theorem solve17555 : AffineWireTree.Solves t17555 goal := N17555.conclusion
theorem solve17554 : AffineWireTree.Solves t17554 goal := N17554.conclusion
theorem solve17553 : AffineWireTree.Solves t17553 goal := AffineWireTree.combine t17553 l17553 goal solve17554 solve17555
theorem solve17552 : AffineWireTree.Solves t17552 goal := N17552.conclusion
theorem solve17551 : AffineWireTree.Solves t17551 goal := N17551.conclusion
theorem solve17550 : AffineWireTree.Solves t17550 goal := N17550.conclusion
theorem solve17549 : AffineWireTree.Solves t17549 goal := AffineWireTree.combine t17549 l17549 goal solve17550 solve17551
theorem solve17548 : AffineWireTree.Solves t17548 goal := AffineWireTree.combine t17548 l17548 goal solve17549 solve17552
theorem solve17547 : AffineWireTree.Solves t17547 goal := N17547.conclusion
theorem solve17546 : AffineWireTree.Solves t17546 goal := AffineWireTree.combine t17546 l17546 goal solve17547 solve17548
theorem solve17545 : AffineWireTree.Solves t17545 goal := AffineWireTree.combine t17545 l17545 goal solve17546 solve17553
theorem solve17544 : AffineWireTree.Solves t17544 goal := N17544.conclusion
theorem solve17543 : AffineWireTree.Solves t17543 goal := N17543.conclusion
theorem solve17542 : AffineWireTree.Solves t17542 goal := AffineWireTree.combine t17542 l17542 goal solve17543 solve17544
theorem solve17541 : AffineWireTree.Solves t17541 goal := N17541.conclusion
theorem solve17540 : AffineWireTree.Solves t17540 goal := N17540.conclusion
theorem solve17539 : AffineWireTree.Solves t17539 goal := AffineWireTree.combine t17539 l17539 goal solve17540 solve17541
theorem solve17538 : AffineWireTree.Solves t17538 goal := N17538.conclusion
theorem solve17537 : AffineWireTree.Solves t17537 goal := N17537.conclusion
theorem solve17536 : AffineWireTree.Solves t17536 goal := AffineWireTree.combine t17536 l17536 goal solve17537 solve17538
theorem solve17535 : AffineWireTree.Solves t17535 goal := N17535.conclusion
theorem solve17534 : AffineWireTree.Solves t17534 goal := AffineWireTree.combine t17534 l17534 goal solve17535 solve17536
theorem solve17533 : AffineWireTree.Solves t17533 goal := AffineWireTree.combine t17533 l17533 goal solve17534 solve17539
theorem solve17532 : AffineWireTree.Solves t17532 goal := N17532.conclusion
theorem solve17531 : AffineWireTree.Solves t17531 goal := N17531.conclusion
theorem solve17530 : AffineWireTree.Solves t17530 goal := N17530.conclusion
theorem solve17529 : AffineWireTree.Solves t17529 goal := AffineWireTree.combine t17529 l17529 goal solve17530 solve17531
theorem solve17528 : AffineWireTree.Solves t17528 goal := AffineWireTree.combine t17528 l17528 goal solve17529 solve17532
theorem solve17527 : AffineWireTree.Solves t17527 goal := AffineWireTree.combine t17527 l17527 goal solve17528 solve17533
theorem solve17526 : AffineWireTree.Solves t17526 goal := N17526.conclusion
theorem solve17525 : AffineWireTree.Solves t17525 goal := AffineWireTree.combine t17525 l17525 goal solve17526 solve17527
theorem solve17524 : AffineWireTree.Solves t17524 goal := N17524.conclusion
theorem solve17523 : AffineWireTree.Solves t17523 goal := N17523.conclusion
theorem solve17522 : AffineWireTree.Solves t17522 goal := AffineWireTree.combine t17522 l17522 goal solve17523 solve17524
theorem solve17521 : AffineWireTree.Solves t17521 goal := N17521.conclusion
theorem solve17520 : AffineWireTree.Solves t17520 goal := AffineWireTree.combine t17520 l17520 goal solve17521 solve17522
theorem solve17519 : AffineWireTree.Solves t17519 goal := AffineWireTree.combine t17519 l17519 goal solve17520 solve17525
theorem solve17518 : AffineWireTree.Solves t17518 goal := AffineWireTree.combine t17518 l17518 goal solve17519 solve17542
theorem solve17517 : AffineWireTree.Solves t17517 goal := AffineWireTree.combine t17517 l17517 goal solve17518 solve17545
theorem solve17516 : AffineWireTree.Solves t17516 goal := AffineWireTree.combine t17516 l17516 goal solve17517 solve17556
theorem solve17515 : AffineWireTree.Solves t17515 goal := AffineWireTree.combine t17515 l17515 goal solve17516 solve17569
theorem solve17514 : AffineWireTree.Solves t17514 goal := AffineWireTree.combine t17514 l17514 goal solve17515 solve17596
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
    have v11714 : Valid t11714 x := by
      refine push_valid 38 t8832 ⟨negLinear l8832, true⟩ x v8832 ?_
      change 0 < evalLinear (negLinear l8832) x
      rw [evalLinear_neg, e8832]
      exact neg_pos.mpr (hneg 5771 (by decide))
    have e11714 : evalLinear l11714 x = signedMass w 4920 := eval_mask w 4920 l11714 (by decide +kernel)
    have v12104 : Valid t12104 x := by
      refine push_valid 38 t11714 ⟨negLinear l11714, true⟩ x v11714 ?_
      change 0 < evalLinear (negLinear l11714) x
      rw [evalLinear_neg, e11714]
      exact neg_pos.mpr (hneg 4920 (by decide))
    have e12104 : evalLinear l12104 x = signedMass w 7512 := eval_mask w 7512 l12104 (by decide +kernel)
    have v15748 : Valid t15748 x := by
      refine push_valid 38 t12104 ⟨negLinear l12104, true⟩ x v12104 ?_
      change 0 < evalLinear (negLinear l12104) x
      rw [evalLinear_neg, e12104]
      exact neg_pos.mpr (hneg 7512 (by decide))
    have e15748 : evalLinear l15748 x = signedMass w 3409 := eval_mask w 3409 l15748 (by decide +kernel)
    have v17512 : Valid t17512 x := by
      refine push_valid 38 t15748 ⟨negLinear l15748, true⟩ x v15748 ?_
      change 0 < evalLinear (negLinear l15748) x
      rw [evalLinear_neg, e15748]
      exact neg_pos.mpr (hneg 3409 (by decide))
    have e17512 : evalLinear l17512 x = signedMass w 3667 := eval_mask w 3667 l17512 (by decide +kernel)
    have v17513 : Valid t17513 x := by
      refine push_valid 38 t17512 ⟨l17512, false⟩ x v17512 ?_
      change 0 ≤ evalLinear l17512 x
      rw [e17512]
      exact hpos 3667 (by decide)
    have e17513 : evalLinear l17513 x = signedMass w 3207 := eval_mask w 3207 l17513 (by decide +kernel)
    have v17514 : Valid t17514 x := by
      refine push_valid 38 t17513 ⟨l17513, false⟩ x v17513 ?_
      change 0 ≤ evalLinear l17513 x
      rw [e17513]
      exact hpos 3207 (by decide)
    exact solve17514 x (fun j => hw.nonneg _) (weights_mass w hw) v17514
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
