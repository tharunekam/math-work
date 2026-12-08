import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
def t10833 := AffineClosure.negative t8833 l8833
def l10833 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t10834 := AffineClosure.positive t10833 l10833
def l10834 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1]
def t10835 := AffineClosure.positive t10834 l10834
def l10835 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t10836 := AffineClosure.positive t10835 l10835
def l10836 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t10837 := AffineClosure.positive t10836 l10836
def l10837 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t10838 := AffineClosure.positive t10837 l10837
def l10838 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t10839 := AffineClosure.positive t10838 l10838
def l10839 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10840 := AffineClosure.positive t10839 l10839
def l10840 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t10841 := AffineClosure.positive t10840 l10840
def l10841 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t10842 := AffineClosure.positive t10841 l10841
def l10842 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t10843 := AffineClosure.positive t10842 l10842
def l10843 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t10844 := AffineClosure.positive t10843 l10843
def t10845 := AffineClosure.negative t10843 l10843
def t10846 := AffineClosure.negative t10842 l10842
def t10847 := AffineClosure.negative t10841 l10841
def t10848 := AffineClosure.negative t10840 l10840
def l10848 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10849 := AffineClosure.positive t10848 l10848
def t10850 := AffineClosure.negative t10848 l10848
def t10851 := AffineClosure.negative t10839 l10839
def l10851 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t10852 := AffineClosure.positive t10851 l10851
def l10852 : Linear 13 := ![-1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t10853 := AffineClosure.positive t10852 l10852
def t10854 := AffineClosure.negative t10852 l10852
def l10854 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,-1]
def t10855 := AffineClosure.positive t10854 l10854
def l10855 : Linear 13 := ![1,1,1,-1,1,-1,-1,1,-1,-1,1,1,1]
def t10856 := AffineClosure.positive t10855 l10855
def l10856 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t10857 := AffineClosure.positive t10856 l10856
def l10857 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t10858 := AffineClosure.positive t10857 l10857
def t10859 := AffineClosure.negative t10857 l10857
def t10860 := AffineClosure.negative t10856 l10856
def t10861 := AffineClosure.negative t10855 l10855
def t10862 := AffineClosure.negative t10854 l10854
def t10863 := AffineClosure.negative t10851 l10851
def t10864 := AffineClosure.negative t10838 l10838
def l10864 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t10865 := AffineClosure.positive t10864 l10864
def l10865 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t10866 := AffineClosure.positive t10865 l10865
def t10867 := AffineClosure.negative t10865 l10865
def l10867 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,1,1,1,-1]
def t10868 := AffineClosure.positive t10867 l10867
def l10868 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t10869 := AffineClosure.positive t10868 l10868
def l10869 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t10870 := AffineClosure.positive t10869 l10869
def l10870 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t10871 := AffineClosure.positive t10870 l10870
def l10871 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10872 := AffineClosure.positive t10871 l10871
def t10873 := AffineClosure.negative t10871 l10871
def l10873 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t10874 := AffineClosure.positive t10873 l10873
def t10875 := AffineClosure.negative t10873 l10873
def t10876 := AffineClosure.negative t10870 l10870
def l10876 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t10877 := AffineClosure.positive t10876 l10876
def t10878 := AffineClosure.negative t10876 l10876
def l10878 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t10879 := AffineClosure.positive t10878 l10878
def t10880 := AffineClosure.negative t10878 l10878
def t10881 := AffineClosure.negative t10869 l10869
def t10882 := AffineClosure.negative t10868 l10868
def t10883 := AffineClosure.negative t10867 l10867
def t10884 := AffineClosure.negative t10864 l10864
def l10884 : Linear 13 := ![-1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,1]
def t10885 := AffineClosure.positive t10884 l10884
def l10885 : Linear 13 := ![1,1,1,1,-1,-1,-1,-1,-1,1,1,-1,1]
def t10886 := AffineClosure.positive t10885 l10885
def l10886 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t10887 := AffineClosure.positive t10886 l10886
def t10888 := AffineClosure.negative t10886 l10886
def t10889 := AffineClosure.negative t10885 l10885
def t10890 := AffineClosure.negative t10884 l10884
def l10890 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,-1,1]
def t10891 := AffineClosure.positive t10890 l10890
def t10892 := AffineClosure.negative t10890 l10890
def l10892 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t10893 := AffineClosure.positive t10892 l10892
def l10893 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,1]
def t10894 := AffineClosure.positive t10893 l10893
def l10894 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10895 := AffineClosure.positive t10894 l10894
def l10895 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10896 := AffineClosure.positive t10895 l10895
def t10897 := AffineClosure.negative t10895 l10895
def t10898 := AffineClosure.negative t10894 l10894
def t10899 := AffineClosure.negative t10893 l10893
def t10900 := AffineClosure.negative t10892 l10892
def t10901 := AffineClosure.negative t10837 l10837
def l10901 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,1]
def t10902 := AffineClosure.positive t10901 l10901
def l10902 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t10903 := AffineClosure.positive t10902 l10902
def l10903 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,1,1]
def t10904 := AffineClosure.positive t10903 l10903
def t10905 := AffineClosure.negative t10903 l10903
def l10905 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t10906 := AffineClosure.positive t10905 l10905
def l10906 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t10907 := AffineClosure.positive t10906 l10906
def t10908 := AffineClosure.negative t10906 l10906
def l10908 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,-1,-1]
def t10909 := AffineClosure.positive t10908 l10908
def t10910 := AffineClosure.negative t10908 l10908
def t10911 := AffineClosure.negative t10905 l10905
def l10911 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,1,1,-1,-1]
def t10912 := AffineClosure.positive t10911 l10911
def l10912 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t10913 := AffineClosure.positive t10912 l10912
def l10913 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t10914 := AffineClosure.positive t10913 l10913
def l10914 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10915 := AffineClosure.positive t10914 l10914
def t10916 := AffineClosure.negative t10914 l10914
def l10916 : Linear 13 := ![-1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t10917 := AffineClosure.positive t10916 l10916
def t10918 := AffineClosure.negative t10916 l10916
def t10919 := AffineClosure.negative t10913 l10913
def l10919 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t10920 := AffineClosure.positive t10919 l10919
def l10920 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,1,1]
def t10921 := AffineClosure.positive t10920 l10920
def l10921 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,1,1]
def t10922 := AffineClosure.positive t10921 l10921
def l10922 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,-1]
def t10923 := AffineClosure.positive t10922 l10922
def t10924 := AffineClosure.negative t10922 l10922
def t10925 := AffineClosure.negative t10921 l10921
def t10926 := AffineClosure.negative t10920 l10920
def t10927 := AffineClosure.negative t10919 l10919
def l10927 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t10928 := AffineClosure.positive t10927 l10927
def t10929 := AffineClosure.negative t10927 l10927
def t10930 := AffineClosure.negative t10912 l10912
def t10931 := AffineClosure.negative t10911 l10911
def t10932 := AffineClosure.negative t10902 l10902
def l10932 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10933 := AffineClosure.positive t10932 l10932
def t10934 := AffineClosure.negative t10932 l10932
def t10935 := AffineClosure.negative t10901 l10901
def l10935 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t10936 := AffineClosure.positive t10935 l10935
def t10937 := AffineClosure.negative t10935 l10935
end W113Vega13.C00

namespace W113Vega13.C00.N10844
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10844
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10844.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x10b958d4e1bb20abc59a3a,0x110010000112,[.raw 2 0x35f7fd7 19 0x13802052f052c02200219021804120a000a0f]⟩,⟨2,0x18120a2d5201cac801cb4,0x110010000211,[.raw 2 0x35f7ff5 19 0x13802052f052b0220021a0218021202110a0f]⟩,⟨2,0xf548cb6b9b774d92608c0,0x110210000110,[.raw 2 0x35f7fd7 19 0x13302052f052c02200219021804120a000a0f]⟩,⟨2,0x217518e16c44e2104db14,0x110101000120,[.raw 2 0x35ddfdf 10 0x12d0201370222020306]⟩,⟨2,0x15abc639b0ae6e92e17d2,0x110010200110,[.raw 2 0x35f7fd7 21 0x133022304052f052c02200219021804120a000a0f]⟩,⟨2,0x73b9a5c3e8b449d85f72,0x110101000210,[.raw 2 0x35ddff7 21 0x12d020a380537052f052c0a230220041804120511]⟩,⟨2,0x671391b553915cb59cdd4,0x1012010001011,[.raw 2 0x1df7f75 19 0x12c0205380532052f0a23021d04180412050f]⟩,⟨2,0x800a406cd66bf3fcbc484,0x10102000110,[.raw 2 0x3ddffd7 24 0x12f0219377d35193201280426322328190a183c12019613]⟩,⟨2,0x41521623ee5c19991b10a,0x1001010110021,[.raw 2 0x1f775fd 10 0x137022204012d020304]⟩,⟨2,0x514ac254f641ea964266e,0x110100101120,[.raw 2 0x35df75f 10 0x12d0222020306013702]⟩,⟨2,0x520ed1a4044bb8ce3c4e4,0x1001011010021,[.raw 2 0x1f75dfd 10 0x13702012d0222020306]⟩,⟨2,0x416770eca72cf59f78496,0x1021010000110,[.raw 2 0x1f77fd7 19 0x134020538052c0a240420021c021902120a0f]⟩,⟨2,0x245524f2f5c6f3eb82b4,0x10100200110,[.raw 2 0x3ddffd7 26 0x12f02220419377d35193201280426322328190a183c12019613]⟩,⟨2,0x4b890f833200943c2372a,0x10010101210,[.raw 2 0x3df7777 21 0x1310223040a3805370534052f022002180612050f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10844.length) := [(0x2250438954dfb011dc368,13,13),(0x2922d8a05fd1c28f8139c,13,33),(0x8a75f89e80e616ba7c9a,13,47),(0x1e24d998115bfcd7873b38,13,52),(0x1f6635865c0b63f943552,13,54),(0x327abfca80b89f41ae49c,14,29),(0xa57324afed2250420df90,15,26),(0x677164f9a09e5ce5bc2d8,15,33),(0x4b995102ca5b55a2b0f44,16,17),(0x3e29c4711c28754a832b0,16,44),(0x3e29c4711c28754a832b0,16,53),(0x2e01e351c32743b14c32e2,17,45),(0x9c94e82d6fcd1ab34703e,17,52),(0x564f8b1aa493dde398270,18,18),(0x1549fdb1d18b8b8a5bcc24,18,19),(0xbce0214f09b5704776730,18,32),(0x31dea9bd3de38a21a868e,18,40),(0x734dbfb6c993868b1aecc,18,54),(0x1800523475acd61de6418c,19,52),(0xb87c65f14285a411c4ae,19,54),(0xd9d9ae46d64eb92e8c716,20,56),(0x39c492a5e57778f822fd8,21,24),(0xa9f497ed8d3c00baddede,21,51),(0x7552423498ef9990c1f16,22,53),(0xc5b60cf0dda8d033ece2,23,40),(0x18df00481bb45c47752bc4,23,56),(0x4988c44a399d9d71e2a24,24,24),(0x19e4d13450453fe004574,24,25),(0x4f32e64cdded881b3f20,24,38),(0x17bade4ce58fa7ff76656,24,40),(0xc1610cef2edd7301797e,24,41),(0x7a9e674a251a9856e000,24,42),(0x1afc7285bacc6622d4df5e,24,47),(0x8188a2fdfd28bac2291fa,24,48),(0x4eac504148501b4fcf14,24,52),(0xa5b583ba4bc0efaaedd24,25,25),(0x3b535bfc092e020d8ffd4,25,29),(0x9d9dab770b812c02eb488,25,32),(0xc5cb8245c230d07793ec,25,40),(0xc7cfedcce25f219ac2632,25,48),(0x11db82d1656b9c290a0fd2,26,52),(0xbaacd5dd2078e200a1c98,26,56),(0x4432a4dcf6f07bde6a7a4,27,35),(0x1888cc0d35b01927e5dbc,29,32),(0xd242b13b7ab1c13ff2786,30,47),(0xd1656969323f5aba7806,30,52),(0x450a1611f9b4d60bb9d1e,30,56),(0xb7aefb54ca8335b7ca6c4,31,32),(0x9f6ff6a8dd9f720a913f4,31,34),(0x2e78e8e0ae67996251450,31,35),(0x14eb9991e82b9f544ad656,31,44),(0x25046a8bec01967468381a,31,47),(0x3ae1e0740e0eccce2f084,31,52),(0x5a0b637cb6603578d4a30,31,56),(0x2536a3b07c7a556262c7e,32,40),(0x9e03a890a64dd19deb48,32,41),(0x1c6d77edc7440069232c6a,33,52),(0x1054e995830f8c2344859c,33,54),(0x2c7b09e837e74494280fbe,33,56),(0x51f05c638e049651635f2,34,38),(0xc0997d8688d69dc776e8,34,42),(0x370bde459b737894a3052,35,39),(0x1b26ac44f427e4b38a5c0,35,41),(0x170f8cbe2850b4823895c,36,40),(0x29102a3c944389591ec2b,38,49),(0x271b31e3535eded689152,39,44),(0xd38206aa3b00567fc4b4,39,52),(0x1667fe7ba83ade7d714ee,39,56),(0x163a1ab6a914f431564,40,40),(0x79c26e351cfc95c5a0d99,40,44),(0x50418c2d0ababf2ebb497,40,47),(0x18f5a65efc249d9596674,40,55),(0x29bbbf24f68041894537f,41,47),(0x60ca36b4eea68ed7c8cc3,41,56),(0x1fc96de846f2e0a34d91b,42,51),(0x138b0daef7a0b3486ba4b,42,56),(0x1be33b34f96ee4aaffec6b,52,55)]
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
theorem conclusion : AffineWireTree.Solves t10844 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10844

namespace W113Vega13.C00.N10845
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10845
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10845.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x983aa,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,0x4346c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013802]⟩,⟨2,20141,0x110010001121,[.raw 2 0x35f7f5d 12 0x1350201380137012d022208]⟩,⟨2,69309,0x1001011010021,[.raw 2 0x1f75dfd 12 0x1370201380135012d022208]⟩,⟨2,11457,0x110100101120,[.raw 2 0x35df75f 12 0x1380135012d022208013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10845.length) := [(44523,0,0),(88493,0,1),(87260,0,2),(87885,0,3),(87696,0,4),(88072,0,5),(88076,0,6),(87841,0,7),(88076,0,8),(87547,0,9),(88127,0,10),(87381,0,11),(88631,0,12),(0x32362,0,29),(0xd2f08c,0,36),(8107,0,40),(0x9bd881,0,44),(0x1cdd39,0,48),(0xe6852e,0,50),(0x73e4ab,0,51),(44578,1,1),(88281,1,2),(87390,1,3),(89101,1,4),(87545,1,5),(87567,1,6),(87474,1,7),(87539,1,8),(87916,1,9),(88024,1,10),(87674,1,11),(88794,1,12),(44392,2,2),(87823,2,3),(88746,2,4),(87658,2,5),(87663,2,6),(87657,2,7),(87654,2,8),(88360,2,9),(87907,2,10),(88506,2,11),(88023,2,12),(0x9ca58,2,54),(44095,3,3),(87583,3,4),(88236,3,5),(88203,3,6),(88392,3,7),(88235,3,8),(87957,3,9),(87986,3,10),(87973,3,11),(87504,3,12),(0xe833e,3,52),(44636,4,4),(87362,4,5),(87379,4,6),(87159,4,7),(87364,4,8),(88366,4,9),(87937,4,10),(88286,4,11),(88857,4,12),(0x2ef0b,4,40),(0x144ee3,4,47),(0x132aa3,4,50),(0x11fad2,4,51),(0xbb078,4,52),(44125,5,5),(88233,5,6),(88244,5,7),(88256,5,8),(87852,5,9),(88014,5,10),(87920,5,11),(87705,5,12),(44119,6,6),(88225,6,7),(88237,6,8),(87856,6,9),(88012,6,10),(87918,6,11),(87692,6,12),(44029,7,7),(88243,7,8),(87995,7,9),(88024,7,10),(88248,7,11),(87836,7,12),(44129,8,8),(87860,8,9),(88019,8,10),(87926,8,11),(87711,8,12),(44123,9,9),(87932,9,10),(88256,9,11),(87859,9,12),(44000,10,10),(87875,10,11),(88028,10,12),(44102,11,11),(0x83d06c,11,12),(0x2a5e2f,11,32),(0x778874,11,52),(44282,12,12),(0xaab38,12,32),(0x5c41d,12,54),(0xb505e,13,53),(0x59e05,14,54),(0x305cb,15,34),(0x15a740,15,35),(0xfbeef,15,47),(28530,15,53),(0x626dc,16,34),(0xa8aab,16,53),(0x20a962,18,36),(0xfc94a,18,54),(0x37293,19,54),(0x22794,20,54),(0x76e77,21,34),(0x2c09c,23,35),(73734,23,54),(0x129753,24,35),(0x30c91f,24,36),(15107,24,40),(0x29a34,24,47),(0x1a9f9f,24,52),(0x13f1f4,24,53),(0x214d9,24,54),(0x576b3,25,53),(0xc400c,26,53),(0xadb76,26,54),(0x2fda1,31,34),(22249,32,32),(0x46783,32,44),(0x2e1ec,32,45),(0x1801bb,33,34),(0x4e3c3,33,54),(0x1f0055,34,36),(0x2a782,34,42),(0x629c3,34,43),(0x341b0,34,47),(0xbc685,34,55),(0x78ca1,35,46),(0x215d1e,35,48),(0x5654e,35,51),(0x1f3566,35,52),(0x263700,35,55),(0x10dc83,36,54),(0x509bff,36,55),(0x1d4f1,40,44),(29857,40,47),(1510,40,48),(12340,40,55),(0x30dfdd,44,47),(79876,44,52),(0x33a3e,46,50),(0xbef54,46,51),(0x95588,46,55),(0x601b38,47,50),(0x273b5a,47,51),(0x5dd6b,47,54),(0x235630,47,56),(0x8bf10,50,52),(0x1fdb9d,50,53),(0x1f4ad6,51,52),(0x1738fa,51,53),(0x1a958,51,55),(0x37d1ea,52,55),(0x1739b4,52,56),(0x536b6,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1933,![13,-11,9,-21,34,0,0,40,0,-6,-3,-32,-33]),(1011,![40,17,-26,-5,-10,4,4,-3,4,-18,5,-25,20]),(333,![1,34,19,-16,40,-17,-17,-18,-17,6,-1,-1,23])]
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
theorem conclusion : AffineWireTree.Solves t10845 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10845

namespace W113Vega13.C00.N10846
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10846
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10846.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x531cf,0x21011000011,[.raw 2 0x3f75ff5 10 0x130020137020c020406]⟩,⟨2,46082,0x120100101100,[.raw 2 0x37df75f 8 0x13702012b020404]⟩,⟨2,24373,0x110100201100,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩,⟨2,43637,0x10201000110,[.raw 2 0x3dfdfd7 32 0x12f0273352333052c04280a242822021d0a1932181e131e12060d0a0001911b]⟩,⟨2,0x2a4a1,0x110012000110,[.raw 2 0x35f7fd7 19 0x13202052f052c02200219021804120a000a0f]⟩,⟨2,0x1afac,0x110210000110,[.raw 2 0x35f7fd7 19 0x13302052f052c02200219021804120a000a0f]⟩,⟨2,0x3fe79,0x10102000110,[.raw 2 0x3ddffd7 19 0x12f02053505320a23021802170412020d0a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10846.length) := [(6282,0,0),(10323,0,1),(11679,0,2),(10562,0,3),(11960,0,4),(11251,0,5),(10919,0,6),(11757,0,7),(11978,0,8),(10810,0,9),(12437,0,10),(10946,0,11),(11811,0,12),(0x6fa37,0,24),(0x2a4caa,0,29),(0x540384,0,36),(0x63177,0,44),(0x31af3,0,51),(0x335f2,0,52),(0xa7ec4,0,55),(6254,1,1),(11205,1,2),(12236,1,3),(11510,1,4),(11583,1,5),(11981,1,6),(11343,1,7),(10873,1,8),(11366,1,9),(11134,1,10),(11867,1,11),(11553,1,12),(5707,2,2),(11251,2,3),(11733,2,4),(11389,2,5),(11399,2,6),(11554,2,7),(11549,2,8),(11078,2,9),(11915,2,10),(11398,2,11),(11664,2,12),(6078,3,3),(11342,3,4),(11630,3,5),(11861,3,6),(11309,3,7),(11081,3,8),(11701,3,9),(10936,3,10),(11811,3,11),(11409,3,12),(0x35bfe4,3,54),(0x1b216d,4,4),(11516,4,5),(11375,4,6),(11169,4,7),(11655,4,8),(12733,4,9),(10462,4,10),(11509,4,11),(0x596121,4,12),(0x380a3e,4,36),(5753,5,5),(11546,5,6),(11444,5,7),(11393,5,8),(11455,5,9),(11409,5,10),(11536,5,11),(11522,5,12),(5837,6,6),(11364,6,7),(11209,6,8),(11575,6,9),(11150,6,10),(11644,6,11),(11419,6,12),(5714,7,7),(11592,7,8),(11851,7,9),(11241,7,10),(11402,7,11),(11210,7,12),(5866,8,8),(11240,8,9),(11871,8,10),(11259,8,11),(11585,8,12),(5012,9,9),(12591,9,10),(11400,9,11),(12487,9,12),(5369,10,10),(11313,10,11),(10633,10,12),(0x1310ac,10,53),(5811,11,11),(11512,11,12),(0x7cde2f,12,12),(0x2ee8e,12,26),(0x293f36,12,55),(0x23104,13,47),(0xa67a9,13,55),(17210,14,34),(0x6d302,14,47),(39191,14,55),(0x60c24,15,53),(0x28165,16,53),(0x6fb1a,17,47),(35539,17,54),(0x38025,18,34),(0x1839c3,18,35),(0xe4dec,18,44),(0xf740a,18,54),(0x3597c,18,55),(68676,19,53),(0x214d2,22,47),(0x2aad0,24,29),(0x132eb8,24,34),(6768,24,40),(86809,24,44),(91938,24,48),(0xc14e8,24,52),(0x19ceb,24,54),(62227,24,55),(90669,25,44),(0x134570,25,52),(99398,25,53),(0xb6b29,25,54),(0xee173,26,35),(0x27ba4,26,47),(0x24c69,26,50),(0xa0e0a,26,53),(0x331a0,29,35),(0x99281,29,52),(53295,29,54),(0x147353,32,34),(0x4dcd1,32,36),(0x34c0a,32,44),(0xa7a4c,32,47),(0x4b949,32,53),(0x275b4,33,47),(0x3bc2b8,34,35),(0x1da399,34,46),(0x124e55,34,48),(0x1858b6,34,50),(0x42e505,35,36),(0x14828c,35,44),(0x15d50a,35,47),(0x45b4a,44,46),(0x1096e8,44,48),(0x37dc3,46,52),(0x32209,46,53),(0x44409,46,55),(0x107a80,47,52),(0x43baa,47,53),(0x21db2,47,54),(0xe9cff,47,55),(0xaa8ba,48,52),(0x2aedf7,50,54),(0xd3db3,51,52),(0x935b2,51,53),(0x304868,52,53),(0x47baf,53,53),(79617,53,55),(0x93537,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(56,![40,-34,9,-29,1,-6,-17,5,18,-3,17,-14,-1]),(98505,![2,0,1,0,-3,0,0,-1,0,4,-3,0,-3]),(25,![15,4,9,-4,-34,1,-2,-10,5,40,-32,2,-27]),(38390,![2,1,2,0,-2,2,0,-3,-1,-1,-1,1,4])]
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
theorem conclusion : AffineWireTree.Solves t10846 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10846

namespace W113Vega13.C00.N10847
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10847
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10847.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x36b18a55d4939da,0x1000210101100,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩,⟨2,0x7455ed2a6b3f78,0x1000210111100,[.raw 2 0x1ff755f 23 0x1360204040536053505340a300a2d0a22041d06120f11]⟩,⟨2,0x98dbbaad3f4652,0x11021000011,[.raw 2 0x3d7dff5 10 0x130020136020b020406]⟩,⟨2,0x17b78e11ad6345e,0x111021000011,[.raw 2 0x357dff5 10 0x130020b040136020404]⟩,⟨2,0x2c34044e994f406,0x110012000110,[.raw 2 0x35f7fd7 19 0x13202052f052c02200219021804120a000a0f]⟩,⟨2,0xd50c39d073268e,0x111021010011,[.raw 2 0x357ddf5 19 0x5350532021d021c02190218020d0a0f013602]⟩,⟨2,0x1cbb8d5b073b3f4,0x110210000110,[.raw 2 0x35f7fd7 19 0x13302052f052c02200219021804120a000a0f]⟩,⟨2,0x9cc0fc5a91f8ca,0x20101000110,[.raw 2 0x3fddfd7 25 0x12f020f350f3401280a2314220220021a0612020d14041915]⟩,⟨2,0x599008fc9dacf8,0x10102000110,[.raw 2 0x3ddffd7 19 0x12f02053505320a23021802170412020d0a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10847.length) := [(0x1e0ae9af41da644,0,15),(0xf2d22af37dba98,0,16),(0x12eccb29a5a59e90,0,34),(0xf963a03d71a10c,2,19),(0x27a2700676cf934,2,29),(0xd4f7949123a1ca,4,40),(0x57fe080ea095b84,12,12),(0xb826ecc5feaa240,12,15),(0xdf606dc0740324,12,44),(0x3bebf701eda58bc,13,35),(0x10b77e7d650f4d2,13,44),(0x76446ddf2872a8,13,52),(0x1e9573f9c86b1a4,14,35),(0x1a8801d7d5c89a,14,52),(0x1ea7a2fb8b69362,14,53),(0x4dd97440cd8c038,15,54),(0xa3597603ff3f4a,16,47),(0x54c709f692a966,16,52),(0x9145d915a8c8f0,17,17),(0x170b0f781b7550c,17,19),(0x1d489e487a5cf0,17,26),(0x3441415712ad0a0,17,29),(0x6010db5afaedb88,17,52),(0x5d255cd34db999c,18,18),(0xce568cf7c64d24,18,32),(0x6952e148e7e682a,18,44),(0x8bfe2f3455652dc,18,47),(0x21a39ba5d6b5f18,19,34),(0xd7c3e8bee9a7bc0,19,35),(0x130b09694849b32,19,53),(0x5c7ea7b40f1978,20,47),(0x19829e099e11f94,23,35),(0x185d79040d1a5d6,23,44),(0x19230a5fdb6bfb8,24,24),(0x1975bcd89444ecc,24,25),(0x8cfb95a100e72b0,24,34),(0x2355ae551c6368a,24,48),(0x1aeae086d38879e,24,49),(0x251e8353877f48,24,54),(0xb3aaf9c9ec3d4a,25,44),(0x122ba9faf430be8,25,48),(0x5d04d5d99b9f31a,25,52),(0x79402f4bf87ef40,26,35),(0x4d66a0ad2a47cf8,26,45),(0x18f933d035f80c0,26,47),(0x7a2d48721ebcfe,26,52),(0x99704a8fec1809e,26,53),(0x417e14764cb9532,27,47),(0x1b77b4ea537d52,27,53),(0xa83a931d27f2ca,28,47),(0x347069e5e5dd390,29,29),(0xcd2a52a54d462c,29,32),(0x133efcd8506c26a,29,53),(0x1e0c18c89dd3ba,31,47),(0x15e98feb547b4c0,32,33),(0x127507725423fe6,32,44),(0x8b4b4909327bb0,33,33),(0x5a808bce02d073c,33,34),(0xe6f34b365a91c38,33,35),(0x212b8df550a0c88,33,47),(0x522d2c95fa433e6,33,52),(0x50dc5814ee70c64,33,53),(0x27383dd04ba7b44,34,34),(0x20511c0877d25c,34,42),(0xf709825f0f9fa4,35,38),(0x121382cbce4eed8,35,39),(0x155b00fd52f154c,35,40),(0xfb13e6be3f7904,35,41),(0xae9859e504bf4c,38,53),(0x889e0f3a01f381,39,47),(0x94b1bcb204ba31,39,53),(0x99c81605981453,40,47),(0x7b06de7795ec0a,40,54),(0x846d6e32d45098,41,47),(0x9e1775c161a390,41,53),(0x3c25f31fe4aa9c,42,53),(0x251aaa699d0d403,43,44),(0x12f86b5b05d293e,44,44),(0x3c5fa482fb09b69,50,50),(0x5575130b748b46d,50,52),(0x59b66be083ed0a5,51,53),(0x19000113619a544b,52,54)]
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
theorem conclusion : AffineWireTree.Solves t10847 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10847

namespace W113Vega13.C00.N10849
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10849
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10849.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x417f220cab8,0x1001010111201,[.raw 2 0x1f7757d 8 0x136020004012d02]⟩,⟨2,0x5ab3a72b454,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020135020304]⟩,⟨2,0x36b092945e,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013502]⟩,⟨2,0x2523d7e4b50,0x110101000210,[.raw 2 0x35ddff7 8 0x12d020136020004]⟩,⟨2,0x26e64182944,0x110101000211,[.raw 2 0x35ddff5 8 0x12d020004013602]⟩,⟨2,0x76b73a35bd8,0x11021000011,[.raw 2 0x3d7dff5 10 0x1300201360224020b06]⟩,⟨2,0x15f74770b66,0x1001010111200,[.raw 2 0x1f7757f 8 0x13602012d020004]⟩,⟨2,0x1727330a2ca,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224040130020b04]⟩,⟨2,0x27cf9f6cb0a,0x110210001110,[.raw 2 0x35f7f57 10 0x131020b040135020004]⟩,⟨2,0x16c2ec06274,0x10010201111,[.raw 2 0x3df7f55 12 0x13102230200060135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10849.length) := [(0x197d0d7a57e4,0,25),(0x84f94ca4147c,0,36),(0x25ea942ec90,0,40),(0x4a39f66b6e,0,42),(0x540d31fade66,0,46),(0x221bb0527b44,0,51),(0x96ab2e4f50e,2,51),(0x1cdfcb8e0d60,4,33),(0x208e83f5ac58,11,12),(0x9358462e798,11,14),(0x1aaffeafdb60,11,17),(0x222e0074fe0,12,12),(0xcc7d7836fac,12,15),(0x149972d443b8,12,29),(0x28690c2ebb0,12,33),(0x65b8c1f45bc,12,34),(0x25f29e25eaf2,12,44),(0x9fdd1cc21c,12,52),(0x185a5e6781a0,13,35),(0x5bb02c3874,15,33),(0x112188979f2c,15,34),(0x11b122b8cf56,15,44),(0x239f7ecba8e,15,54),(0x10b3d8c7e7e,17,44),(0x337b9fa9920,18,18),(0x50fe4f8d0d0,18,29),(0x13684878474,18,35),(0xb936f6cbe3a,18,44),(0x1e8e95b755ec,18,47),(0x1fe46b08826,18,52),(0x8cbc4d1cec6,22,50),(0x5120d01fdc8,23,44),(0xb0dc2f05fb6,24,51),(0x1076514f88c8,25,35),(0xbb6acd08af4,25,44),(0x1eccecd436e,25,47),(0x5bb02c3874,26,29),(0xd0d49c351f0,26,34),(0x817157a65fa,26,51),(0xdad0ff1fcce,26,52),(0x20a1f6a269e,28,50),(0x9494ae456a0,29,35),(0x6bcc2f2dd7c,29,36),(0x8f9cca81f0,29,47),(0x520092611f4,29,54),(0xcc81fad70ca,31,44),(0x4fa1cc6f654,31,50),(0x62b7166d85a,31,51),(0xc62127b3b8c,32,35),(0x3ba03c010c80,32,36),(0x14eae480096,32,44),(0x429f3d4fd48,32,54),(0xcc07498cd4,33,33),(0x2b6c307ed4a8,33,35),(0xb7cdd5fc5de,33,44),(0x4246234cb84,33,54),(0x2854d4e447dc,34,36),(0xdfac6bd0a1e,34,46),(0x2cd7cee58774,34,54),(0x46b9761498a,35,39),(0x2a6affc3de96,36,44),(0x4b46edef82fe,36,45),(0x2836100efec,36,47),(0x27c1f4f478,36,51),(0x27fb5c64c556,36,52),(0xd4df74b2ba,40,47),(0x129c6d1747d0,44,46),(0x26a6380abe1e,44,47),(0xf4dfbbb3773,44,50),(0xd5169473cf0,45,45),(0x2cf3fff40e82,45,50),(0x3ad6a9e7279,46,46),(0x17fdcb4f930f,46,51),(0x14ed613ffa53,47,47),(0x42dd79e8ec27,47,50),(0x11692876c1e8,47,53),(0x11a93dd2c9f2,48,48),(0x456689cb2c,49,50),(0xa856e31c655,51,51),(0x18f96f467f4,51,54),(0xbc07ac8a974,52,54)]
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
theorem conclusion : AffineWireTree.Solves t10849 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10849

namespace W113Vega13.C00.N10850
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10850
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10850.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x7510e,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020135020304]⟩,⟨2,0x3fec1,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,13693,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x3bcf5,0x1021010111100,[.raw 2 0x1f7755f 19 0x534052c0a2304200418020d0a000a0f013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10850.length) := [(5538,0,0),(12149,0,1),(11300,0,2),(11655,0,3),(11961,0,4),(10813,0,5),(11351,0,6),(10075,0,7),(10823,0,8),(11086,0,9),(10941,0,10),(0x676612,0,11),(12184,0,12),(0x8b8fd,0,13),(0x5ec9b0,0,36),(23124,0,40),(0x8c0add,0,44),(0x8086be,0,50),(0x5ca9c4,0,51),(0x774be,0,53),(5294,1,1),(11522,1,2),(10623,1,3),(11126,1,4),(11173,1,5),(11140,1,6),(12000,1,7),(11151,1,8),(10947,1,9),(10956,1,10),(11079,1,11),(10990,1,12),(5701,2,2),(11399,2,3),(11195,2,4),(10987,2,5),(11352,2,6),(10914,2,7),(10956,2,8),(10998,2,9),(10906,2,10),(11550,2,11),(11633,2,12),(0x648cf,2,15),(5494,3,3),(10694,3,4),(11220,3,5),(11173,3,6),(11931,3,7),(11239,3,8),(11003,3,9),(10971,3,10),(11163,3,11),(10905,3,12),(0x2a0567,3,15),(0x39fde9,3,35),(0x1a8be9,3,54),(6090,4,4),(11052,4,5),(11100,4,6),(11121,4,7),(11039,4,8),(11183,4,9),(11163,4,10),(11101,4,11),(11552,4,12),(0x20a84a,4,34),(0x76d840,4,35),(24730,4,40),(0x3821d,4,52),(0x16458f,4,53),(5626,5,5),(11121,5,6),(11088,5,7),(11234,5,8),(11297,5,9),(11312,5,10),(11052,5,11),(11005,5,12),(5586,6,6),(11290,6,7),(11125,6,8),(11055,6,9),(11012,6,10),(11241,6,11),(11220,6,12),(5053,7,7),(11075,7,8),(11315,7,9),(11268,7,10),(11438,7,11),(11556,7,12),(5624,8,8),(11259,8,9),(11325,8,10),(11061,8,11),(10979,8,12),(5645,9,9),(11309,9,10),(10936,9,11),(10946,9,12),(5737,10,10),(10832,10,11),(10766,10,12),(0x144ccf,11,11),(85693,11,12),(0xf507e,11,32),(53816,11,33),(0x60aa18,11,52),(0xe12b2,11,54),(5788,12,12),(0x86a41,12,18),(92583,12,29),(94925,12,32),(0x19bbe,12,52),(0x2eb56,13,18),(80735,13,29),(0x257d8,13,32),(63535,13,33),(0x5b8c3,13,44),(0x3b225,13,52),(0xd19ae,14,35),(17633,15,17),(0x276e9,15,24),(62143,15,26),(0xa83f6,15,35),(2630,15,47),(0x9ace1,15,52),(0x75a0c,17,35),(0x5a6f0,17,54),(0x2d3ee,18,44),(0xae61e,21,35),(82326,23,35),(24373,24,40),(0x1a9453,24,52),(0x433d9,24,54),(0x7acd0,25,44),(0x2bba5,25,52),(0xbf292,26,35),(0xbb5cf,27,35),(32365,29,53),(58604,32,34),(0x8dfac,32,36),(0x293b2,32,44),(0x3c858,32,53),(74630,34,40),(0x265bb,34,54),(748,35,38),(2746,35,40),(36331,35,42),(0x2680d2,36,46),(0x46a65,36,47),(0x244d4,36,48),(8091,40,44),(20549,40,47),(22134,40,53),(0x7ea2d,44,44),(0x1b8933,44,47),(0xb334f,44,48),(0x1552b7,46,50),(0xefe4f,46,51),(0x5616d,47,50),(0x75620,47,51),(0x151976,49,50),(0x883e0,49,54),(0x2733e5,50,52),(0x2066b,51,51),(0xa59f8,51,52),(74083,52,52),(0xc122b,52,53),(0x70207,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1663,![34,-31,9,-23,-7,4,-4,40,4,-5,-4,-9,-16]),(188,![4,-2,-19,-23,40,3,-9,-10,3,12,21,-19,-4]),(1713,![4,1,2,0,3,-1,1,-1,-1,-1,-2,2,4]),(221,![40,13,21,-3,31,-14,6,-6,-14,-11,-19,18,35])]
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
theorem conclusion : AffineWireTree.Solves t10850 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10850

namespace W113Vega13.C00.N10853
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10853
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10853.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x21242823fdcc,0x110021000111,[.raw 2 0x35fdfd5 25 0x12e0228360f340f2c01280a230a22081a02191c18040d3715]⟩,⟨2,0x2c125c996b4,0x110201000010,[.raw 2 0x35fdff7 17 0x13602012a01280a210a1a181846003c0d]⟩,⟨2,0x14bb02a799c4,0x110201000011,[.raw 2 0x35fdff5 24 0x136020004012a01290128012701261421141a461801af11]⟩,⟨2,0x1431f698a0b0,0x110101000120,[.raw 2 0x35ddfdf 25 0x12d0228360f340f2c01280a230a221e1a02190618040d3715]⟩,⟨2,0x4f9d8335f2c,0x110101000020,[.raw 2 0x35ddfff 20 0x13602012a012901280127012614215a1a01af0f]⟩,⟨2,0x7c0de47d1ac,0x1001010111120,[.raw 2 0x1f7755f 27 0x28360532052c01260a2302201e1a06180211020d2d150136020004]⟩,⟨2,0x940dc03c0c,0x1001010111121,[.raw 2 0x1f7755d 20 0x12a012901280127012614215a1a01af0f013602]⟩,⟨2,0x6406ec8f7f0,0x1001210111101,[.raw 2 0x1f7755d 17 0x12a01280a210a1a181846003c0d013602]⟩,⟨2,0x21efc7e43ea8,0x1011012000110,[.raw 2 0x1d77fd7 23 0x5320a2f052c052b0a2304180211020e020d0f13013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10853.length) := [(0x13d181aed3cc4,0,52),(0xd633557e9f0,4,15),(0x2f2c2ed0758,4,53),(0x6e1674c1e8e8,11,11),(0x103715d9c4e60,11,12),(0x49492b2cb0d8,11,14),(0xec9341faa70,11,33),(0x591af43e9474,11,46),(0x8428fe04aa28,12,14),(0x3b5e5a985500,12,17),(0x457dd54bc4e8,12,26),(0x1601f2e5281a,12,50),(0x24d31085628,13,13),(0x21968009df18,13,14),(0x211645776a68,13,24),(0x18c417f330b0,13,34),(0x7ac7a1911278,13,35),(0x3538ef92e05c,13,47),(0x25612d1d5d90,13,53),(0x3fb63d24310,14,25),(0xec18ccce148,14,26),(0x8bfdc4737a00,14,36),(0x1f153e9cd174,14,44),(0x2693a282d15e,14,50),(0x6adbd7fac3a0,14,51),(0x4dda6466408,15,15),(0xe204b23de20,15,24),(0x13dc6c1e0728,15,26),(0xefebff5cac8,15,33),(0x15faf7fbfad8,15,34),(0x2475e3f7dd34,15,47),(0x2eae0f234998,15,49),(0x134a70175cc8,15,53),(0x8559ed55b0,16,35),(0x42810acac4c,17,50),(0x54d63ce2a1a,17,54),(0x15205271a962,18,50),(0x32ac25307132,18,54),(0x1e19b7d5d808,19,35),(0xfe90056704,21,44),(0x5a8c2d8e6de,21,54),(0x2c94643d6466,22,50),(0x12ac9a7caeb2,23,44),(0x1017eeacdcc0,24,24),(0x263740f491a4,24,44),(0x119d3497c150,24,47),(0x20ff54a81f28,24,51),(0x4b72ac5e9d12,25,44),(0x271812c5cbf4,25,47),(0x19856c2bae98,25,54),(0x67295bc4e6e0,26,35),(0x6540d16ca4e,26,44),(0x3d14b5156f88,26,53),(0x3847497f8c80,27,54),(0x52439d7fc,29,51),(0x5fef0b8c5c30,30,35),(0x1899407c03f2,31,44),(0x54ee140be9e,31,54),(0x95b23d99360,32,35),(0x77de03d562c8,32,36),(0x2e9a60544948,32,50),(0x3ecb437b76c,32,52),(0x5afc39a07450,33,35),(0x56b3bb0a529c,33,44),(0x7783808a0f4,33,50),(0x73853b40884e,33,54),(0xaabbd17cab4,34,40),(0x79700c32355c,34,51),(0x409abca2ebc,35,39),(0x2663422808,40,40),(0x42a5aef2d32,40,48),(0x710c9fb3a2,42,44),(0x3ed70171a3a1,44,46),(0x466312a34c4,47,50),(0x98b61d7f5488,47,51),(0x1e02053dfbc4,47,52),(0x1d387d80987d,47,54),(0x3c05bda83abe,48,54),(0x27b654608335,50,53),(0xdbaff1b429e,51,53),(0x1636dab86ac0e,52,53),(0x74843ca9467b,52,54),(0x11d0c90276c2,53,53)]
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
theorem conclusion : AffineWireTree.Solves t10853 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10853

namespace W113Vega13.C00.N10858
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10858
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10858.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x8f4be1672a18ce7f71d40,0x1110010000211,[.raw 2 0x15f7ff5 23 0x13902053a0535053405300a2f0a230618021202110a13]⟩,⟨2,0x578b0c56d7b571b358564,0x110101000210,[.raw 2 0x35ddff7 6 0x12d02013602]⟩,⟨2,0x4f9af6e35355d8c1d181e,0x110210000110,[.raw 2 0x35f7fd7 33 0x1330205382d36193401aa2f322c042814220820021d201a10190c184e1201c31b]⟩,⟨2,0xc331492fac4982da4a4a,0x1011010200110,[.raw 2 0x1d77fd7 28 0x1933552f322c0a2501a0237822221804130611140e100d6e17013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10858.length) := [(0x18c22402fbb29f36a50c50,11,32),(0x5923a648d97a3aaaaffd8,13,24),(0x4ce559bc9e7e3b2ac7b94,13,35),(0x4f4f00445ff653ccbf5a,13,47),(0xaeea5f97e25d2144172a6,13,48),(0x43b60e8dcb7a1f346d09a,13,52),(0x270fabae1b1da4dcb224c,13,53),(0x4bef1b48a5fef90742c86,13,54),(0x9d753eebf0523156417b4,15,24),(0x4339e975d335588dcab78,15,26),(0xf66d7e2645c8732f4b28a,15,47),(0xdd9f84dfa7634fc730a30,15,48),(0xbaa95b9c9e0d18ee6f4be,15,52),(0x45f442cb111e5d112b558,15,53),(0x3e4ff1a7972e2a6037448,15,54),(0x9306eb55966626cf27ba,15,55),(0x8d25b7fdb712f797b5060,15,58),(0x190965d5f068eeb67740,16,32),(0x3ea6626c1cc4b6d12a8c4,16,47),(0x6611cb82be2dd4c638b2e,16,53),(0x330d22526132e69e8b31c,16,58),(0x235078ee8b353d3a182dc,17,17),(0x158f6dd2aa37e4c6f2734,17,32),(0x1daf28d9838f29b7da422,17,44),(0x7d587b7c65d04429f0b56,17,45),(0x3182dea2401db07b4b8a2,17,53),(0x712d1210667f4c93c61c,18,18),(0xe3c2e3abdcf2637b85c,18,40),(0xef6eb794f7c7edd07e6c,18,57),(0x622718588b1d846159f0,20,24),(0x88b692da0abb131c22956,22,51),(0x1e3831d91067831b4a32c,24,25),(0x8292e1b0b7c64a1123fe,24,38),(0x30ac3408d40f799868d4,24,39),(0x2d6d1b92555b1b4cf74c,24,41),(0x3651fffef89079367a584,24,47),(0x13e2444f07579a355780c,24,49),(0x11c011823550fc042ebe4a,25,47),(0x84e37ca18d866977f4f26,25,50),(0x1a203e8f7dac222cdcb6a,25,56),(0x802f1e8f7194b06d174f4,25,57),(0x190aacc66664bc1a6ea68,26,34),(0x15dad9c0a4ee954b921874,26,35),(0x52461cc6fa780b7ed161e,26,44),(0x98c5456d25e2396c0a,26,53),(0x559947e55f9f3c0c1ab40,27,34),(0x59ae707950d2d2f1e41a4,27,44),(0x2b09071c040ece7fcf384,28,34),(0xada5afc9fc3dba02e8bfc,29,50),(0x4fe389dc3dbf970037f22,29,55),(0x449154b9a7676ffb92a8c,29,57),(0x25db9aa04dfc5bc016bdc,29,58),(0x124c4d4fb69ee1b50b3438,30,35),(0x914e9f98657f5514f256a,30,53),(0x5c8d5efe8e698d8f3855c,31,44),(0xec6c8b6cccd836d7cfbe8,31,47),(0x135aff67f2d932b846a0,32,39),(0x914e19b8b41151faec36,32,50),(0x7cb3b8e84a44202bd2ac2,32,51),(0x71bf5e6bb3c174a549cc0,32,53),(0x449df75dd4d54307a49a8,33,34),(0x98e3dc68502be5f8aaa2,34,38),(0x20e917659072790c0fbd6,34,40),(0x176f8376a4bb309f0cbb0,34,54),(0xd92b15b4d50484c6e3bfe,34,55),(0xf6107aa9a8a382eaf6d8,35,38),(0x67375366f79dce0114dd,38,44),(0x172e09a2616e4a6edf560,38,47),(0x13db4d4a8726e1a21d36d,38,52),(0xe2c1e16701f02819c262,39,50),(0x1701464c5d79d46d06d6,39,53),(0xac195fe5f3bbc3fa58e,40,40),(0x2575fff06db4b3394af34,40,47),(0x8462e13f430f8c356a33,40,48),(0x139971ef23a3fe2721142,40,52),(0x9eb82b585990ff5e8b10,40,57),(0x5d309ee5d33179abd674,41,58),(0x1cf5c97f5c90f08ce257,42,57),(0x263827944697220ea4d1c,44,52),(0x1ab2b79f993b9dd0febd1d,44,54),(0x94e5e7f0b5144ec684418,47,50),(0x10bcd609d900edab879ddd,47,51),(0x2a6003e427d0f3c68b155d,49,50),(0x21383a26d36c18bcd1266b,51,54),(0x342440f5c68b60793900c,51,55),(0x2d242df4c9d3c5ecdf874d,52,57),(0x174a9f78eb333e400b03e9,53,53),(0x25e1f8851dd267490846b8,57,57)]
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
theorem conclusion : AffineWireTree.Solves t10858 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10858

namespace W113Vega13.C00.N10859
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10859
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10859.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x23253c94febd5f377cf085a,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13902013a020304]⟩,⟨2,0x13581b5b74e7e5964fc9798,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e02013a020304]⟩,⟨2,0x52dddcd18704abd6c9512a,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013a02]⟩,⟨2,0x11fb1e7e8faf4a6e5b7e0d4,0x1120010000111,[.raw 2 0x17f7fd5 25 0x139020f3a05350a310530052c0a230420041c02180a031415]⟩,⟨2,0x105d5eb40fa7b52a8abba2,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d0205390534052c0a22021d041804170f0f]⟩,⟨2,0x116af27922ee9f6c233f84a,0x110210001110,[.raw 2 0x35f7f57 10 0x131020b04013a020004]⟩,⟨2,0x9f2fc3cedd24350936bb3a,0x1001010111201,[.raw 2 0x1f7757d 6 0x13602012d02]⟩,⟨2,0x2445e76fc3d9ffd7780ccde,0x1010010201110,[.raw 2 0x1df7f57 14 0x1310223020c06013a0137013406]⟩,⟨2,0x11e6f3d6ea1839ab9121340,0x110012001011,[.raw 2 0x35f7f75 29 0x1340132012c06193a053905370f360f2f052e02200218021304111e15]⟩,⟨2,0xb710e3def822a303c0160a,0x1021010001011,[.raw 2 0x1f77f75 39 0x12c02058a3a04bf39193804d83702ac34323302ac2f08290228322204ce20018219641809b01b]⟩,⟨2,0xc2dbb5fd334a0f6c74dd3a,0x110201001011,[.raw 2 0x35fdf75 43 0x134012d012c06058a3a04bf39193804d83702ac34323302ac2f0829022832226e2001821904c41809b01b]⟩,⟨2,0x2f4f09c477d531842f5531a,0x110101000210,[.raw 2 0x35ddff7 6 0x12d02013602]⟩,⟨2,0x74c666e272a3cbcfb7d320,0x1001210110100,[.raw 2 0x1f775df 43 0x58a3a04bf39193804d83702ac34323302ac2f0829022832226e2001821904c41809b01b0134012d012c06]⟩,⟨2,0xb3911682beb540459a61d6,0x1011010000112,[.raw 2 0x1d77fd7 17 0x13a013901370136012f012c020d013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10859.length) := [(0x28772d9a65ece1102f9b8b8,13,47),(0x1db046b9a1d13cc00c6af50,13,56),(0x271c1eb98795091d1adb56a,13,57),(0x18c02f8acf4241457ab5388,15,26),(0x3024ae8e7309a01e1853d38,15,33),(0x3d46d9d2fab096f1c54494c,15,48),(0x46bdc102e86d18e8eee843c,15,49),(0x2403da96dbfb04b6a72e270,15,54),(0xd0fb7ec58ca93fc8b75fa8,16,32),(0x3ad483280f0d8c81d1b3e64,16,57),(0x5891de71d92230a745bbc4e,17,58),(0xd860c4de7a2b0db6b5e294,18,18),(0x6da0b6141e45b4b67466f1e,18,58),(0x4c6f6224fca3a7ff95b52a0,19,57),(0x59d37c3c01a1d823ea95cd0,20,50),(0x10497a44797b4f395271236,21,44),(0x65094a81552f57045276a7c,21,51),(0x42d015cf81d0eec86c4ec,21,53),(0x13413533f8210bdd9f92612,22,51),(0x25d199a5513b145f0dcf998,23,44),(0x183fea977d11cc4466311e8,23,47),(0x2eddc1a36c0dba9415ff3a8,24,24),(0x40af6833fe09b1779b61c8,24,25),(0x3b78419dade278c446a80c,24,40),(0xe5247de10e47388cc80e8,24,41),(0x26ecf2b069cca940d0a7b6,24,42),(0x17d2e9540adb29b44ec1be4,25,25),(0x8b8b5d801e0ebd852d5d0e8,25,47),(0x37db40ab8440cb7d5e4769c,25,48),(0x387f25b296fbf17d88a5874,26,34),(0xf02fc79b2100b58fb1e914c,26,35),(0x9d424973846aa04ba823468,26,44),(0x1f943278de61a806fcc5a86,26,53),(0x31806a5328a9ec13166e850,26,56),(0x32d57869791e236c48da6c,28,34),(0x2ab7377b895be826dfbb68a,28,53),(0x154af2c6aa543db3b55c9e0,29,55),(0xf71bd557d36dc8d40a130,30,32),(0x6300d437d2e068bf1ca5a98,30,35),(0x3aed0c009522babf8a39684,30,47),(0x200b8d1493cac7b32fbe7be,30,53),(0x31ec964c15ed47d57c4cd04,31,44),(0x1310fa71233105f169b3864,31,58),(0xed4636c46717912bf37a4,32,32),(0x27604cd03a053c38266ae4,32,50),(0x4239df574c9fcc55b942192,32,51),(0xe024b6bfd55a76d58cac38,32,52),(0x3af0ca21ed6509491aa4db8,33,35),(0x88f0e62e4a7c7bf541471d2,33,50),(0xb69c220e33122af3537316,33,51),(0x1dac3c4c4afe15a3042bd6,33,57),(0x10a4b31e91c483d387545e,34,38),(0xdfe5ccb8c175dda12c8a92,34,40),(0x17b3c01fefb680c6ac47186,35,38),(0x9a7cc0dfd5d5b38802b184,35,41),(0x7387aa14ca56de416621eb,38,44),(0x52f611db4cea61d8d5983a,38,49),(0x5aa586f0378ce2a49e9ea0,39,50),(0x91d237c03b0e766588831d,39,57),(0x32f8568cb1a76332e9f910,40,44),(0x276768410f3c3192722ce2,40,47),(0x123560536945daddaf14412,40,48),(0x9340f9d063ce7432e3ff7c,40,49),(0x16003863c686728b8dfb42f,40,52),(0x29031c143b64d47f8b62b2,40,54),(0x840d2ba7dcb176a8020e5b,40,57),(0x51c0b3f443c0d26c3f8a60,41,47),(0x1560d82ee34a3d03a86660,41,53),(0x5bdd2601b215e1a864db4e,41,54),(0x445be068d54bb29baa892d,41,57),(0x299a3ad199324e7232dd07,42,52),(0x1bdcb0f6b536ec8e88674f,42,53),(0x1536598c9f97c15e4c1d608,44,56),(0x707bb31a6955f0c5d64452e,47,49),(0x9f845f1059044aad2339cfe,48,49),(0x382c3c38365dab27b5fa907,49,49),(0xdc3c46baccda82d613fe019,51,54),(0x46db6c33cfee5dd8e3d5495,53,55)]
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
theorem conclusion : AffineWireTree.Solves t10859 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10859

namespace W113Vega13.C00.N10860
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10860
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10860.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0xa536d44a0962b675c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013902]⟩,⟨2,0x7b5cedc5024fa24a70,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020139020c04]⟩,⟨2,0x50df1199a7defcfe54,0x1112010000111,[.raw 2 0x15f7fd5 8 0x137020c04013902]⟩,⟨2,0x69b7888a8a86be64c0,0x110101000210,[.raw 2 0x35ddff7 6 0x12d02013602]⟩,⟨2,0x18d876f0e2a7c1666c,0x1011010200110,[.raw 2 0x1d77fd7 28 0x1932552f322c0a255a2301be2204191e180a11140e100d6e17013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10860.length) := [(0x33dbea00ccf7fb68,0,40),(0x26a9ad8438face8558,11,14),(0x599ebb5332098454d0,11,17),(0x18ae60fbf50b54fb90,12,17),(0x6494f275ee4831f090,13,47),(0x513ac889537604e6a4,13,54),(0x1f7aab9c5b37917d4,13,55),(0x22a1ae8b3f5abf2d08,14,34),(0x1b6d9d69c16800c468,14,50),(0x2610cd26d96fd75f14,14,51),(0x6ba238f9dcaf54b754,14,56),(0x7f3f8333e243c71168,15,55),(0x97f021631b699a05d8,15,56),(0x53b54a973599571a84,16,47),(0x16072bd02f86f536b4,16,53),(0x7862ca5c50e24d408,18,18),(0x2296a49aa42f15c2f48,18,45),(0x3c6106613e05035dd4,19,53),(0xba697e6e53685e552,20,44),(0x46d8fda8c584c8e7bc,21,50),(0x125af95dea59da6850,21,51),(0x177e1bc7ef186f4c82,21,52),(0x100d5e754b00274020,22,51),(0x503634edab6a15dee8,22,56),(0x13a9416125f94f93670,23,36),(0x7dbcde475d67413ac8,23,44),(0x12a03a4c06b4ac95970,24,36),(0x1b2ba02cf07d8f5e18,24,44),(0x517825766e58f14c2c,24,47),(0x8d6debb8c7bfdd5654,25,47),(0x6de551ba517e7f4408,25,48),(0x1b30a1b5a932a34e3dc,26,35),(0x56fe737ac7e627e286,26,44),(0x737a6eaa52309ca714,26,53),(0x2b7d0e86264fae7678,26,56),(0x8244e72216c20810c,27,34),(0x1b172d3bde7f01bec4,27,35),(0x982df3634d66f85dc4,27,44),(0x82718628182a2e8940,28,34),(0xe5d7ab931eeb35be0,28,56),(0xdc26fc1a5467564c0,30,35),(0x27387c71aaa4ff9f8c,30,47),(0x639eeb223bcd192a6c,30,56),(0x679b844994d753e2a0,31,34),(0x8dc176f682d7b81340,31,35),(0x112070a3836d117570,31,56),(0x29a998a1b95f7a6d06,32,50),(0x873527fbdad6fd80ea,32,51),(0x5d0140f08b8635ec,32,52),(0x25ae9386ebb55bc4f0,32,56),(0xcb4221d497f7893cc4,33,35),(0xe2f55bf4c59c2305f6,33,44),(0xc218c8b592667c0388,33,50),(0x3d208b9930c9b77c54,33,52),(0x34fd860b0b56dfad5c,33,53),(0x1e3d1854115467b8a8,33,56),(0x12bea2a58da425d3e2,34,38),(0xbb705df7ea8a79b94,34,40),(0x1f4b44a17fd104c66a,35,39),(0x11c6fc404ceeaf48e0,35,42),(0x2a52c578bdd3dad134,36,54),(0x8b30b8c47309d96a7,38,44),(0x897b4462e16ac786a,39,44),(0x1fba89ad3bfef2ef86,40,47),(0x1c934713c9c5365418,40,48),(0x232297489e632c2eca,40,52),(0xa061b9e481678326e,40,55),(0x1893b97d958c3bbac,40,56),(0x3ae8b85ceb5fe3ad,41,44),(0x314445f6d58aa7aa9,41,52),(0x8ec5d25a15340986d,42,44),(0x987e40e625b613756,42,56),(0x2906be04f94832a74f2,45,45),(0xbbf68c6437ce6d49e,46,50),(0x2d253dee91b06bafaec,46,51),(0x115bb74e1debd7bd148,47,49),(0x389924d1d1aaf649cbf,47,50),(0x33eb3dbf7cf0a344b3d,47,51),(0x609bdda042fc0e6640,47,52),(0x9572750c19c581b542,47,57),(0xd257e6f6d6800de4e5,50,55),(0x529c0b3754771cac40e,51,54),(0x207bddd3165f92c8663,51,55),(0x390b9034a3db32919a,53,53),(0x65495a8698418205be,56,56)]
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
theorem conclusion : AffineWireTree.Solves t10860 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10860

namespace W113Vega13.C00.N10861
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10861
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10861.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x25a80,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e020138020c020406]⟩,⟨2,0x2e4b0,0x1112010000111,[.raw 2 0x15f7fd5 10 0x137020c040138020404]⟩,⟨2,82061,0x110201000110,[.raw 2 0x35fdfd7 32 0x12d0219377d3401962c03290228642432220a1d141978180a1201fa0002c519]⟩,⟨2,0x46300,0x110101000210,[.raw 2 0x35ddff7 6 0x12d02013602]⟩,⟨2,0x1fa90,0x1002110101100,[.raw 2 0x1fd775f 12 0x13801360133020c08013502]⟩,⟨2,4579,0x112001010011,[.raw 2 0x35fddf5 12 0x13502013801360133020c08]⟩,⟨2,4033,0x1011010200110,[.raw 2 0x1d77fd7 33 0xa380f3301c32f462c022702982302fc224e180211340e340d140c028419013402]⟩,⟨2,0x2434e,0x1011012000110,[.raw 2 0x1d77fd7 32 0xa38053628326e2f412c012650230a1920180c111c0e140d140c01911b013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10861.length) := [(1197,0,0),(2611,0,1),(1566,0,2),(2031,0,3),(2830,0,4),(2628,0,5),(3049,0,6),(3211,0,7),(2618,0,8),(2721,0,9),(2344,0,10),(1922,0,11),(1953,0,12),(0x2baa01,0,44),(0xd5f11,0,51),(1187,1,1),(2915,1,2),(2070,1,3),(3241,1,4),(2405,1,5),(2668,1,6),(3048,1,7),(2404,1,8),(2843,1,9),(2371,1,10),(1981,1,11),(2666,1,12),(799,2,2),(3775,2,3),(1448,2,4),(2877,2,5),(2345,2,6),(1101,2,7),(2870,2,8),(3364,2,9),(2940,2,10),(4156,2,11),(2245,2,12),(0x61470,2,50),(2237,3,3),(1615,3,4),(3055,3,5),(1842,3,6),(2538,3,7),(3055,3,8),(1442,3,9),(3319,3,10),(2945,3,11),(3128,3,12),(0x2526b7,3,35),(1265,4,4),(2454,4,5),(2977,4,6),(1723,4,7),(2454,4,8),(3739,4,9),(2494,4,10),(3454,4,11),(2227,4,12),(1369,5,5),(2557,5,6),(3018,5,7),(2747,5,8),(1964,5,9),(2640,5,10),(2314,5,11),(2606,5,12),(1511,6,6),(2962,6,7),(2531,6,8),(2498,6,9),(2445,6,10),(2231,6,11),(2867,6,12),(912,7,7),(3029,7,8),(2497,7,9),(2769,7,10),(3759,7,11),(2206,7,12),(1378,8,8),(1968,8,9),(2649,8,10),(2316,8,11),(2615,8,12),(1897,9,9),(2312,9,10),(2219,9,11),(2694,9,12),(1290,10,10),(2470,10,11),(2616,10,12),(549,11,11),(2920,11,12),(0x40807,11,47),(0x4262f8,12,12),(0x103c2b,12,26),(0x6d90a,12,33),(0x361e05,12,47),(0x209a6c,12,50),(0x40c4a0,12,51),(0x3033a5,12,54),(0x77323,13,35),(0x5c352,13,36),(0x20576,13,46),(18572,13,47),(0x32e26,13,50),(88994,13,52),(0x1963e,13,53),(50146,15,26),(0x6254e,15,34),(0x57e2f,15,44),(0x3f8e2,15,50),(0x26cf7,15,51),(0xbbb5e,15,55),(0x3641a,17,36),(0x455d3,17,50),(0xb8683,18,36),(0x2feea,19,35),(0x66068,21,35),(32353,21,44),(0xaffe4,22,50),(37144,23,36),(0x78061,23,44),(0x2a174,24,44),(0x25597,24,47),(0x29bb0,25,35),(0x4bd79,25,44),(0x5edd1,25,47),(0x3c257,26,50),(0x31871,27,44),(8457,29,50),(0x6ed9c,30,35),(0x28cfcc,32,36),(54898,32,44),(0x5c4e2,33,34),(0xb2935,33,35),(0x5210c,33,44),(0x37975,33,50),(0x40dbc,34,46),(0x37aa41,34,54),(0xe3b9e,35,53),(12441,36,40),(69003,36,53),(0x1d191a,36,54),(0x146836,36,56),(22700,40,47),(24409,40,52),(0x4eaf3,44,46),(0xf5c5a,44,47),(0x20b7c,44,49),(0x4390d,44,54),(0x2d4fd8,46,51),(0x167f1c,47,50),(0x316859,47,51),(0x1a21ae,47,52),(0x6294c,47,56),(0x407d3,48,52),(0x117c4c,50,53),(0x23377f,51,54),(0xbd7f4,52,53),(0x55d64,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(332,![4,-15,-40,-36,-24,12,16,9,12,12,7,4,0]),(23998,![1,-2,2,-2,1,0,0,4,0,-1,-1,-3,0]),(307,![3,13,8,-34,24,-16,-2,-16,-16,40,-6,4,1]),(715,![16,-2,40,16,-1,-6,-6,-6,-6,-6,-6,10,18]),(197,![18,-6,9,-13,40,-8,-8,17,-8,-8,13,-18,-14]),(1025,![40,12,-17,-14,2,0,0,-11,0,0,2,36,-7]),(651,![17,4,-40,-40,9,2,21,16,2,3,-8,-14,-14]),(1550,![11,17,-23,-3,-20,5,1,-35,5,12,8,40,-1]),(1556,![4,-2,-2,7,-4,7,-24,7,7,3,4,-1,-40]),(42696,![4,-1,-4,-4,1,0,3,0,0,0,2,0,-1]),(504,![20,-5,40,-22,23,-5,-12,7,-5,-5,10,-12,22])]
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
theorem conclusion : AffineWireTree.Solves t10861 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10861

namespace W113Vega13.C00.N10862
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10862
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10862.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x46765e1cb01be2e262,0x110012000111,[.raw 2 0x35f7fd5 19 0x12e020f370a30052c0a22021d02180611140f]⟩,⟨2,0x27de5d3955534c3cec,0x11021000011,[.raw 2 0x3d7dff5 12 0x13002013701360133020b08]⟩,⟨2,0x1dc03d4544252ff2ce,0x111012000011,[.raw 2 0x3577ff5 12 0x130020b0401370136012d06]⟩,⟨2,0x22cb64f2c93686fea0,0x1001010111201,[.raw 2 0x1f7757d 6 0x13602012d02]⟩,⟨2,0x172f8d1ee6419a44f8,0x1011010200110,[.raw 2 0x1d77fd7 28 0x1932552f322c0a256e2301aa22221804130611140e100d6e17013402]⟩,⟨2,0xb299d829cf8e94ec8,0x1001010121101,[.raw 2 0x1f7775d 10 0x1360201370135013306]⟩,⟨2,0x60c54dfca26e09001a,0x110101000120,[.raw 2 0x35ddfdf 29 0x12d020a370a350f3405330532192c1422081a06190618140b0a012819]⟩,⟨2,0xcb220d70e08215330,0x110101000210,[.raw 2 0x35ddff7 6 0x12d02013602]⟩,⟨2,0x1e594ba8eee6db778,0x1001010111021,[.raw 2 0x1f7757d 29 0xa370a350f3405330532192c1422081a06190618140b0a012819012d02]⟩,⟨2,0x7076a62ab0351a66e,0x11010200111,[.raw 2 0x3d77fd5 19 0x1360130012f012e04220209020d0137020b04]⟩,⟨2,0x312c6f4b6b1ed7a4fe,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13701360133060130020b04]⟩,⟨2,0xc48b38524bea8d456,0x1100120111100,[.raw 2 0x17df55f 12 0x13701360133020b08013002]⟩,⟨2,0xb3e4eb24b78056fce,0x1000102111100,[.raw 2 0x1fdf55f 12 0x1370136012d060130020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10862.length) := [(0x9dc3efdfc700d6d604,0,24),(0x390c1c7a39daedff2c,0,40),(0xd9377261bcffd566f4,11,17),(0x11d4688a63487731a0,11,26),(0x59f6664b0fcb110f1c,12,13),(0xe903cf37423c314594,12,15),(0xd17f0e6f11cfa9ef5c,12,26),(0xc7c0e8ce514dd98314,12,33),(0xe9f134b7a2ced57e7c,13,35),(0xc9b28c82afeb2523e,13,44),(0x328300f11eb0774626,13,53),(0x9969f65f2ecfd4a81c,14,44),(0x18c41689f0d1af6308,14,50),(0x7ee7b91423b58bbf70,14,51),(0x195fd9409440ab7e46,14,52),(0xb10ee738313e461a0,15,15),(0x256fee8e49e92b0bfc,15,33),(0xf86836d2dc7f2ac01c,15,34),(0x4038363eb7dfa2d4cc,15,36),(0x1e0297210c9e9285b4,15,54),(0x35a80270e160812b70,16,47),(0x7477f2d69d0a1771c,17,18),(0xa96b0f2ca1e9faa24,17,19),(0x145fcc2447c14ca96,17,44),(0x4755d64e9c146e45f2,17,45),(0x6dc9854ada64ce6fb2,17,55),(0x25495748b18eca3c50,18,18),(0x4a11e130fba3091ffc,18,35),(0xd2a1389404c33cdee,18,47),(0x31ae74766eeec32f3a,18,53),(0x127cf33abffbab0be4,19,45),(0x5e96aa0465f1140d98,22,35),(0x73b63a026d84769c44,22,50),(0x61c27794c45b3e3898,23,47),(0x10e27d812bef460d748,25,35),(0x6fb7de44bf3aabe9ee,25,44),(0xb10ee738313e461a0,26,32),(0x15dbe76dea3fa071c80,26,34),(0x48f9e5ff4aca30178,26,35),(0x7ed4d7b5d4b2336126,26,44),(0x60c49b433d7f7c7f7a,26,53),(0x684d0945bee099c99e,26,54),(0x55a644d235b8be1ac6,27,51),(0x263c237780eefd97a8,28,50),(0x41a96c3ad0d64aa9be,30,44),(0x2379858a66d26a5b9a,31,47),(0x3dde14ce9c48497ff8,31,51),(0x2fe7275ab35ae9aa6,32,44),(0xfa419d8632a4b7f49e,32,51),(0xe6b88555e3beb6cf70,32,55),(0x201ba43415340649b4,33,33),(0x10ee2d5ce839fa41028,33,34),(0x108428fa9a918527e34,33,35),(0x7f13a4fb97cc810e42,33,44),(0xd7cba56a165473c12,33,53),(0x24f86a798b5ddfd836,34,38),(0x75f944b8842c79964,34,42),(0x1d97ba3038bd4f1862,35,39),(0xde0f739c4525ed1b2,38,44),(0x62d102c5d70e8a29b,38,52),(0x7b3050460e08a0a66,38,55),(0x2d5d6e19ae0bcdba3,39,47),(0x45319f1cfbc441c3,40,47),(0xc0b3c9d28b69c8d60,40,48),(0x73a66a510c2ea9821,41,47),(0x57db6dc54b76242d4,42,47),(0xea02ef21c1bec1fb2d,44,50),(0x1cab9c23c6b7ee1d480,44,55),(0xb37e064fba1429ed88,45,45),(0x96eebde754429d2003,46,46),(0x200836db053fa47f4e,46,50),(0xa95ff0b4f333ac1a0e,47,51),(0x6d1548b0b110f2625e,47,55),(0x663c3460b03adaf841,48,48),(0x97248f19c7acf3e7be,48,52),(0x18b9d5fc875acb81149,51,54),(0x146080b272be86beb4,53,53),(0x21ecf3fc128f66ee87f,53,55),(0x7808893d497a34a3f9,55,55)]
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
theorem conclusion : AffineWireTree.Solves t10862 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10862

namespace W113Vega13.C00.N10863
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10863
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10863.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x27104,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1350204040130020b04]⟩,⟨2,0x4dba8,0x110201000110,[.raw 2 0x35fdfd7 27 0x12d021e350a340a2c01280a220c1d081a02190818020d14002d17]⟩,⟨2,0x4f3df,0x11021000011,[.raw 2 0x3d7dff5 10 0x130020135020b020406]⟩,⟨2,21923,0x111021000011,[.raw 2 0x357dff5 10 0x130020b040135020404]⟩,⟨2,30249,0x1011012000110,[.raw 2 0x1d77fd7 23 0x5320a2f052c052b0a2304180211020e020d0f13013402]⟩,⟨2,81241,0x1001210111001,[.raw 2 0x1f7757d 27 0x1e350a340a2c01280a220c1d081a02190818020d14002d17012d02]⟩,⟨2,63632,0x1000210101100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10863.length) := [(11320,0,0),(20798,0,1),(21944,0,2),(21321,0,3),(21194,0,4),(21932,0,5),(21854,0,6),(22691,0,7),(21905,0,8),(21830,0,9),(21635,0,10),(21565,0,11),(21308,0,12),(0x8e30b,0,24),(35946,0,26),(0x175d70,0,53),(11442,1,1),(21632,1,2),(22285,1,3),(22480,1,4),(21625,1,5),(21626,1,6),(20726,1,7),(21611,1,8),(21748,1,9),(21872,1,10),(21999,1,11),(22282,1,12),(10939,2,2),(21691,2,3),(21747,2,4),(21793,2,5),(21725,2,6),(21958,2,7),(21803,2,8),(21820,2,9),(21721,2,10),(0x1d8d34,2,11),(0x12acf5,2,12),(0x73ebca,2,34),(11016,3,3),(22067,3,4),(21695,3,5),(21712,3,6),(21329,3,7),(21705,3,8),(21738,3,9),(21846,3,10),(21872,3,11),(22029,3,12),(11107,4,4),(21661,4,5),(21645,4,6),(21170,4,7),(21664,4,8),(21744,4,9),(21858,4,10),(21917,4,11),(22085,4,12),(0xa5077,4,32),(10890,5,5),(21785,5,6),(21959,5,7),(21793,5,8),(21778,5,9),(21768,5,10),(21735,5,11),(21720,5,12),(10943,6,6),(21838,6,7),(21799,6,8),(21759,6,9),(21783,6,10),(21724,6,11),(21751,6,12),(11380,7,7),(21917,7,8),(21830,7,9),(21597,7,10),(21576,7,11),(21286,7,12),(10905,8,8),(21763,8,9),(21774,8,10),(21739,8,11),(21678,8,12),(10895,9,9),(21768,9,10),(21772,9,11),(21705,9,12),(10898,10,10),(21805,10,11),(21844,10,12),(0x5508d9,11,11),(21865,11,12),(0x43d0f,11,26),(0x1bc32,11,33),(11030,12,12),(36844,12,17),(0x258e1,12,24),(0x85ff2,12,32),(0xa9195,12,33),(0x525c34,12,34),(0x8f285,12,44),(27238,13,17),(63901,14,25),(10936,14,26),(0xe448f,14,44),(0x54ef2,14,50),(0x924e3,14,52),(0x3eac3,15,34),(45769,17,18),(65439,17,29),(24891,17,33),(0x1c1ea,17,35),(0x7127d,17,47),(0x19bec,18,18),(96871,18,26),(0x2972b,18,35),(40163,18,47),(0x8faae,18,48),(0x5aa98,18,50),(80755,19,35),(22204,24,52),(0x6197a,24,53),(49709,25,32),(0xe6f99,25,35),(0xfb225,25,44),(44111,26,29),(0x1a014,26,32),(6662,26,33),(0xa92d8,26,45),(65699,28,35),(0xc3c18,29,35),(0xe3edf,29,47),(0x1f5d7,29,50),(0xddf3f,29,52),(0x2501e,29,53),(0x53729,30,35),(0x44865,32,35),(0x141755,32,36),(0xe90b7,32,44),(0x9adb7,32,52),(0x2458d,32,53),(4001,33,33),(0x9e802,33,34),(0x8cc69,33,44),(0xa9e86,34,50),(0xea8b3,34,53),(46090,35,39),(0x59d5d,35,44),(0x163407,35,47),(0x346d2d,35,50),(0x1a6292,35,52),(0x513a1,44,44),(0xb9422,44,46),(0x10ad06,44,47),(0xd7771,44,50),(0x64625,44,52),(0x105748,44,53),(0xad872,45,45),(0x115aac,45,50),(0xd84a8,47,47),(0x2dc769,47,50),(0x1875e8,47,52),(0x1a830,48,48),(0x59a31,48,52),(0x2bcba,48,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(75955,![2,-1,0,-2,3,0,-1,0,0,-4,3,-1,3]),(713,![35,-40,6,-18,-24,6,4,37,6,2,-5,-8,-19]),(1031,![8,18,40,-6,23,-6,-35,15,-6,11,-6,8,-17]),(0x212a4,![2,1,1,-4,1,-1,3,-1,-1,3,-2,-2,2])]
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
theorem conclusion : AffineWireTree.Solves t10863 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10863

namespace W113Vega13.C00.N10866
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10866
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10866.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,10373,0x11021000011,[.raw 2 0x3d7dff5 10 0x130020135020b020406]⟩,⟨2,0x3b55a,0x111021000011,[.raw 2 0x357dff5 10 0x130020b040135020404]⟩,⟨2,92244,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1350204040130020b04]⟩,⟨2,0x317e9,0x110012000110,[.raw 2 0x35f7fd7 19 0x1320205340a33052f021d041702140212140f]⟩,⟨2,0x32a9f,0x110102000110,[.raw 2 0x35dffd7 8 0x12d020133020704]⟩,⟨2,0x24bc8,0x1000210101100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,93629,0x1001012111001,[.raw 2 0x1f7757d 8 0x133020704012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10866.length) := [(1246,0,0),(2721,0,1),(2257,0,2),(4497,0,3),(2181,0,4),(4232,0,5),(4208,0,6),(4309,0,7),(4213,0,8),(4172,0,9),(3558,0,10),(4172,0,11),(3267,0,12),(0x93dd1,0,29),(0x22497,0,47),(1252,1,1),(2486,1,2),(3618,1,3),(4573,1,4),(3723,1,5),(3803,1,6),(5439,1,7),(3844,1,8),(2431,1,9),(4114,1,10),(3086,1,11),(4139,1,12),(0x311e9,1,32),(567,2,2),(4047,2,3),(4765,2,4),(3899,2,5),(4008,2,6),(5013,2,7),(3979,2,8),(2348,2,9),(5056,2,10),(3334,2,11),(3353,2,12),(0x95ec5,2,34),(0xf98d0,2,50),(1525,3,3),(4767,3,4),(3517,3,5),(3506,3,6),(3962,3,7),(3484,3,8),(2790,3,9),(4059,3,10),(3243,3,11),(4262,3,12),(0x1bd893,3,29),(0x5d3edb,3,51),(1631,4,4),(3540,4,5),(3514,4,6),(3107,4,7),(3502,4,8),(5592,4,9),(2646,4,10),(3794,4,11),(3355,4,12),(0x9f0136,4,34),(1875,5,5),(3721,5,6),(3575,5,7),(3709,5,8),(3702,5,9),(3662,5,10),(3803,5,11),(3834,5,12),(1827,6,6),(3527,6,7),(3702,6,8),(3662,6,9),(3627,6,10),(3784,6,11),(3796,6,12),(473,7,7),(3522,7,8),(5577,7,9),(3866,7,10),(4314,7,11),(2828,7,12),(1829,8,8),(3672,8,9),(3638,8,10),(3770,8,11),(3776,8,12),(581,9,9),(4795,9,10),(2823,9,11),(4505,9,12),(1033,10,10),(3994,10,11),(3942,10,12),(1763,11,11),(4064,11,12),(0x341c8,11,33),(0x3ba6e,11,51),(1502,12,12),(0xee2d5,12,34),(0x1436ec,12,35),(0xdf26e,12,44),(49840,13,49),(0x66dc2,13,51),(0x461d6,13,52),(21085,14,26),(0x5d801,14,50),(49004,14,52),(0x7d8d6,15,44),(0x49047,15,51),(0x1a4d1,15,52),(0xa6223,16,35),(0x1d045,16,44),(0x97581,16,50),(0x5033b,16,51),(0x8c3a8,17,34),(0x4cb4e,17,50),(0x2dcf7,18,51),(0x1ba41,19,48),(0x8a784,19,51),(0x33ab7,20,34),(23174,20,50),(0x26826,22,50),(0xb1580,24,36),(0x92613,24,47),(0x79621,24,49),(0x6ef6f,24,52),(0x1c02f,24,53),(13420,25,32),(0x9f6a1,25,44),(0x92434,26,34),(2166,26,40),(89335,26,48),(36283,29,33),(0xedee8,29,45),(0x34715,29,47),(0x5c8db,29,51),(0x4945d,29,52),(39893,30,50),(0x14186e,31,34),(0x62801,31,44),(0x66b0f,31,50),(0x171e89,32,36),(43557,32,44),(0x19d17,32,47),(57612,32,50),(0x483d5,32,51),(0x9a7cc,33,44),(0x9b778,33,50),(34530,34,38),(40667,34,41),(0x93b3c,34,52),(0xa3b6d,34,53),(0x64e97,36,44),(0x5a343,36,51),(16289,38,49),(110,41,52),(0x3c172,44,52),(0x20e6b0,44,53),(0x5460a,45,46),(0x22a57a,45,52),(0x8b3ae,46,47),(17849,47,52),(0xe5067,49,52),(0x1292b5,52,52),(0x8f105,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(324,![6,-23,-19,-19,29,-1,-1,23,-1,-40,26,-18,15]),(30827,![3,-2,-1,-2,-4,1,1,1,1,0,-1,1,0]),(140,![40,19,40,-20,17,-9,-9,-11,-9,-7,-9,-4,14]),(329,![20,14,-23,-3,5,3,3,-40,3,-2,37,11,-24]),(35804,![0,2,3,0,-2,0,0,-4,0,4,0,0,0]),(264,![0,19,32,2,-19,-3,-3,-40,-3,36,-3,4,-4]),(834,![30,-13,-26,-6,-40,13,13,-13,13,-4,12,22,-11])]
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
theorem conclusion : AffineWireTree.Solves t10866 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10866

namespace W113Vega13.C00.N10872
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10872
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10872.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x59760980940797d2125200,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0224040130020b04]⟩,⟨2,0xc2f440843a7150fe168592,0x110102000110,[.raw 2 0x35dffd7 8 0x12d020133020704]⟩,⟨2,0x96083f4c94a91afba765e2,0x110101000210,[.raw 2 0x35ddff7 8 0x12d02013a020004]⟩,⟨2,0x131e4c569c165f5a24e5812,0x1001010100120,[.raw 2 0x1f777df 10 0x1390201350224020306]⟩,⟨2,0xb4c333642529dd498a0626,0x1000110121100,[.raw 2 0x1fd775f 8 0x13a022404013502]⟩,⟨2,0x15356f3f776fc905fce6cc,0x1000110101120,[.raw 2 0x1fd775f 10 0x1390224020306013502]⟩,⟨2,0xaadaf4d9014ecc0363402a,0x11021000011,[.raw 2 0x3d7dff5 10 0x13002013a0224020b06]⟩,⟨2,0x8ff3d60edf31670239976,0x110101011021,[.raw 2 0x35ddd7d 10 0x1350224020306013902]⟩,⟨2,0x882f69f015dbdb8ef9e422,0x111021000011,[.raw 2 0x357dff5 10 0x130020b04013a022404]⟩,⟨2,0x2584dfdeea3021d71ddd88,0x110012000110,[.raw 2 0x35f7fd7 19 0x1320205340a33052f021d041702140212140f]⟩,⟨2,0x7c9705aa18555c73920a4e,0x1001010111201,[.raw 2 0x1f7757d 8 0x13a020004012d02]⟩,⟨2,0x22220e018886edd5f3ee4c,0x110011000210,[.raw 2 0x35f5ff7 27 0x13202053814371e363c342d33192f0f2c1e22141d221806166417]⟩,⟨2,0x22f986675a2be38d397fa,0x1101010111201,[.raw 2 0x177757d 10 0x13a020b020006012f02]⟩,⟨2,0x12d6ec63bdd7789dc79e3c,0x10110002110,[.raw 2 0x3dd7fd7 8 0x131020133020b04]⟩,⟨2,0x1022292103112d61d5decc,0x110110200110,[.raw 2 0x35d7fd7 31 0x50320531192d0129502401fa22081e061d101b101806100a0b019119013302]⟩,⟨2,0x72dbd3ff39a5eb4305390,0x10110200110,[.raw 2 0x3dd7fd7 35 0x5382337373232310f30412f022901dc220a20041d041b0a19101801871b0133020b04]⟩,⟨2,0xa8307297c256481836979e,0x111001020011,[.raw 2 0x357dff5 8 0x13502013a022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10872.length) := [(0x57526d79942d7a35122b98,11,39),(0x1d3eb75e2442ca8f0776e4c,12,33),(0x57a3cea51200da105c5fdc,13,13),(0x4aff0089bda32789e298ef4,13,35),(0x15ae588fc1302bbbc58dc6c,13,44),(0xe8af32eb224d77e298c08a,13,51),(0x11dbf5c6b9d0cb304c08bb6,13,52),(0x4e2b56c51ac990f41b65ee,13,53),(0x21f8f6b52d145f69d4fb68,14,44),(0xccf28d549ff7708ea0af18,14,47),(0x1df647fd9f2cffc924b79a4,15,35),(0x22a953d7cfc6fc424a7f06e,15,52),(0x93d9e3edbc1421cadfd5e4,16,35),(0x11586db9f29b4278fed5826,16,54),(0x128f3cb082217330e815ec8,18,24),(0x7eb1d0850c329b5fb3a834,18,28),(0x1c63ba09e50ac037cdab344,18,29),(0x98951e9f2cc72048256f4,18,38),(0x800d64882883425158760,18,40),(0x72a5ea67237223a2a85cda,18,48),(0x292706776be0a15dc0ace70,18,54),(0x69c78368d7fa3ddde780a0,19,51),(0x31ee12e88725f75d09a7be,21,47),(0x6f65357bea4aa5d957a104,22,50),(0x2c4733119f3a36ba57346,22,52),(0x2ec9931e4cfd9dde285e4,22,55),(0x30d7016890619e6c5fefd8,23,34),(0xf42eba20ff7034ae44f8d0,24,24),(0x26de460e94ba724ef48fa80,24,34),(0x1086d751cbdb45fb22d6c,24,40),(0x188ae7e2fb357a37817c0d4,24,48),(0xe8daf9a0238b3e72a3ddca,24,55),(0x5f1af54fba1ae1fbb8300,25,32),(0x3361e1b2fd17c15072d3a0,25,34),(0xd8454c1120a6fbb1febd44,25,44),(0xb813f0b17a9e445e7f347c,25,51),(0x311c96af3c60219c2e6baa,25,53),(0x20123c234902289971b5de6,25,54),(0x4ad9343ef7b3d0ee15ef418,26,34),(0x248c2fbc0262fb833844b2,27,55),(0xba2f90884d9fb0e25cbf24,28,47),(0xe9a250a25eb913a3850ff4,29,36),(0xa211f95e85f7114e804,29,40),(0x1f820f12122509672a87a8e,29,47),(0x254cce421a543592889b118,29,50),(0x11af3ba82bcf8bf5cc36de2,31,44),(0x1ae9ea95e93e0ac3cf26094,32,47),(0x5141b4789c1d18e4ab4624,32,50),(0x3d0ce73eca239bf09bc2a9e,33,44),(0x65cbba7f8548813b4fded6,33,47),(0x317ff40af09f4f1bcee1ef0,33,50),(0x25569bacd988e508b13be6e,33,52),(0x8d03f8a78bb435c54fdda2,34,38),(0x9f95f4d31ef16158ef8036,34,42),(0x16760a2d622386fe9fcfee,35,39),(0x136bc41485036c8bf35c1b8,36,38),(0x7fb36637fb58c16ef8b7130,36,54),(0x342ba96969eef1248bd04a,38,44),(0x371cd6bce558eb5f5eda9c,38,50),(0x164632172c1ecdebfbabc7,39,44),(0x7451bc74fc3c6a1bd4e36e,39,50),(0x85946030cf14c9d6ab9747,39,51),(0x1d5f06be2674292e0ed69c,39,57),(0xf378368ea93a946fec0,40,40),(0x1d565a94d8ae3c4534eb10,40,48),(0x24bc6ae4bf7f4a0e0dc2e0,41,44),(0x263d7b12c905250523cc30,41,51),(0xe26a938d88874a8bac4b4,42,47),(0x5b9560d41f4ee673d17a39,42,50),(0x2c9cc0a4642fac5dcd8acc,42,55),(0x778765af4ca6247ef8e3b,42,57),(0xb9a426c869fb4bda98f052,47,54),(0xe8b677877f5c3e6550fe38,51,51),(0x102727856aca9270786797d,52,52),(0x1c5ee20df9ba6aa50dfc215,55,55)]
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
theorem conclusion : AffineWireTree.Solves t10872 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10872

namespace W113Vega13.C00.N10874
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10874
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10874.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x51792142f2ee469feda7b00,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x127cda17ca10abfdf0766e2,0x1001010100120,[.raw 2 0x1f777df 10 0x1390201350224020306]⟩,⟨2,0xaf10d43e09f6da1d890bbe,0x120101000011,[.raw 2 0x37ddff5 42 0x13a0202c53b01e13805d53501e13302932f04a62c0228122608cc23018220049218461601a00f09c91b]⟩,⟨2,0x16e3d271e7cae4d7fd4bd9c,0x1001010101120,[.raw 2 0x1f7775f 10 0x1390203040135022404]⟩,⟨2,0xada985603beb33e1c5681c,0x10102000110,[.raw 2 0x3ddffd7 10 0x12f020133020b020706]⟩,⟨2,0x8e341077e9b4d520dbf73e,0x110102000110,[.raw 2 0x35dffd7 8 0x12d020133020704]⟩,⟨2,0x382efa82de10d6f563f0df4,0x121001010011,[.raw 2 0x377ddf5 21 0x13502053b0f3a05330532052c0a23022008180511]⟩,⟨2,0x10fce10527d618842fe087c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x1e10247fe0b83583aaebea,0x1001012111100,[.raw 2 0x1f7755f 30 0x1938019b33018232012705260a210a1f1e1a141934180a1101e617013a02]⟩,⟨2,0x8fd370122129a5bcbc273e,0x1000110101120,[.raw 2 0x1fd775f 10 0x1390224020306013502]⟩,⟨2,0x20d2a2a36f59f521ef188e,0x10210001110,[.raw 2 0x3df7f57 21 0x13102053b0a3a053305320a23021d061802120511]⟩,⟨2,0x24aeb5e554d891894c884fc,0x110210001110,[.raw 2 0x35f7f57 21 0x131020b04053b0f3a0a3305320a23021d0818050f]⟩,⟨2,0x6cc281b75129ce42855392,0x10110001120,[.raw 2 0x3dd7f5f 14 0x131020139013501330224020b0a]⟩,⟨2,0x2adccf2c83f58fe3223429e,0x11011000012,[.raw 2 0x3d75ff7 6 0x13002013402]⟩,⟨2,0x2812b7335e4791d5ec8c90,0x110012001110,[.raw 2 0x35f7f57 21 0x132020304053b0f3a0a3305320a23021d0818050f]⟩,⟨2,0x100506666fa81612bbc87da,0x110011000210,[.raw 2 0x35f5ff7 27 0x13202053814371e363c342d33192f0f2c1e22141d221806166417]⟩,⟨2,0x1297609aac33b466bb52ee4,0x10010201110,[.raw 2 0x3df7f57 23 0x131022304053b0a3a053305320a23021d061802120511]⟩,⟨2,0xb1fdbd93e9c1e6d2c894be,0x1101012111001,[.raw 2 0x177757d 10 0x133020b020706012f02]⟩,⟨2,0x25d7d58e4419ccf0ce8e468,0x1120010000111,[.raw 2 0x17f7fd5 21 0x13b020a3a05330532052c0a230220021d06180511]⟩,⟨2,0x16e6697473bd7b3a47ad396,0x1021010001011,[.raw 2 0x1f77f75 21 0x12c02053b0a3a053305320a230220021d06180511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10874.length) := [(0x760e77c04714be90a596fc,11,38),(0xab901bc616d49c9199352c,11,41),(0x466323215d54d1d1fd4128,13,18),(0x1a22afcbcbf389e3fbf383c,13,51),(0x469aa32bbbafd106d50f5dc,13,59),(0x91503c316a1e138f2f2a16c,14,51),(0x19c3965bb9228a61d491c38,14,59),(0x30f149d7f29b5a5563638be,15,51),(0x15925a7d8b5ec06990ef730,15,54),(0x1650a18026be178542d3666,15,55),(0x19c00593253a619b80c3920,15,56),(0x3d928c291f8bc87922ad572,16,44),(0x63b1f99256b3553f8fc542a,16,51),(0x1653beebfb3c977b8c26c46,16,54),(0x730dde06edb902ca430bcbc,16,55),(0xaf8b7ed86a46d9bb4a74054,16,59),(0x1f403e3b253546feee79150,17,17),(0x177b638bc29c28bc0a2e700,18,18),(0x1e618b6871e551d7ab9ed8c,18,32),(0x2be0316be6891151c504254,18,47),(0x455c251c84f1ba8885aa5ba,18,51),(0x25359963e47f2267b2382e6,18,59),(0x13587b6894411c5446cbe54,19,54),(0x2a9edb742fddcec6bdeca1c,19,59),(0x8669707be8f843e024bf378,20,50),(0x93482c9db3c26290ab5c48,21,51),(0xee015d02e34e55c12a9e08,22,59),(0x39356e14a17f49ccd7e318,24,38),(0x96ca6465bfc98a0b581f64,24,40),(0x3c8edc149f04290e1940d4,24,41),(0x9542a0522dd6d470bffd5a6,24,57),(0x1e762ed9caeadbff04e09a,25,38),(0x127925fabee3f01ec10588,25,40),(0x7e660672eedcc3f385eeb5e,25,44),(0xc1b4e023da5a51a76970136,25,54),(0xa5cb8a4d6f9eeb3e13d694,25,59),(0x43ed043dabeb4d2c9a78834,26,35),(0x26a9b4a54ab1f566c4fc16,26,40),(0x292e3848a651009d560b7de,26,50),(0x1cc8757a0c9d37e46f466e,26,59),(0x507277bfe1143c8a1d4c4b8,29,29),(0x5d7f480b050dde06d09392,29,50),(0xf09c7aa7a6585d46da7f1c,30,32),(0x328d32e805795b0508f1880,30,34),(0xcdb09a0729d55e76bb53778,30,35),(0x265018ae58ef380722b4d0c,31,32),(0x901b5e15750d515a99a861a,31,44),(0x1ba4cb78b81302ce8420b50,31,58),(0x10a70ff4f04b8da586e7340,32,32),(0x1b73b1206629db291a66eb8,32,33),(0xcbf8354ff0da5c87d951d06,33,50),(0x9d4393a338cf0ad11898f62,33,59),(0x62bd7e6cc8aaa8004929d4,34,39),(0x720c4ddfd70d4bd52568b6,34,40),(0x65bbb2ac2a79f5ebb9721e,34,42),(0x11e3c75b3123398c1e71c5a,35,41),(0x4a89b8cf9e595936306676,36,38),(0xdebed4ffb985faa60f72df,38,49),(0x57655f5299416bc1169cc2,38,50),(0x923140a0f3b847b6030099,39,49),(0x7c368879168601d399a838,39,50),(0x294c0b4a56476a73d34a05,39,57),(0x1308db0ba44c82e76bfc58,39,59),(0x61869ea1ce2112b17061c,40,40),(0xf7cd0c3d73a21f4442d3e8,40,49),(0xe16240fb7ba9b56aa47476,40,51),(0x915e2e0d50b19d47737a5a,40,52),(0x34908b2ffef7cb90d10623,40,55),(0x1395b80fda9737806adbf9c,41,50),(0xa7d2e18c61a812579c1231,41,51),(0xf1fee7017c6caca8ec7431,42,58),(0x124712e4883aff7ca1ef32a2,47,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10874 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10874

namespace W113Vega13.C00.N10875
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10875
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10875.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x171ecd88d808956dbdf7b2,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e02013b020c04]⟩,⟨2,0x23ceeb597103010108bfd0,0x11012000011,[.raw 2 0x3d77ff5 12 0x13002013b01340132020c08]⟩,⟨2,0x2e10747967f99eba7c7950,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x2c8ffd33f94192145e2b2,0x1110010002111,[.raw 2 0x15f7fd5 10 0x1340132012c06013b02]⟩,⟨2,0x161a28741153bfd78387b8,0x1110012000111,[.raw 2 0x15f7fd5 25 0x53a0a3805370a3405330f320210040e040d140c1e15013b02]⟩,⟨2,0xd033bb00876967aa4f5a2,0x1110010001121,[.raw 2 0x15f7f5d 16 0x1340132012c06013b01390135022408]⟩,⟨2,0x189ee4c8a1a19206454c92,0x1001010100120,[.raw 2 0x1f777df 10 0x1390201350224020306]⟩,⟨2,0x2996c6f4cec6098ad4248,0x1001010111120,[.raw 2 0x1f7755f 10 0x1390204020306013a02]⟩,⟨2,0x7d5b8f29ee9f573ffcb00,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x25654c26bd86333696b2c,0x110102000110,[.raw 2 0x35dffd7 8 0x12d020133020704]⟩,⟨2,0x25dad7216457dc85fa6718,0x110102000011,[.raw 2 0x35dfff5 30 0x13a021938019b33018232012705260a210a1f1e1a141934180a1101e617]⟩,⟨2,0x306a32befa93aa9069578,0x10102000110,[.raw 2 0x3ddffd7 10 0x12f020133020b020706]⟩,⟨2,0x2f6b0a494fd5ba9741e5a,0x111001010021,[.raw 2 0x357ddfd 10 0x1350201390224020306]⟩,⟨2,0xc0889afb3a6030262e2c2,0x11011200010,[.raw 2 0x3d75ff7 37 0x1c83b7d3901af3219310196304b2f642c06290328012701fa23019622142002de1b013402]⟩,⟨2,0x1b3e301400365119448692,0x1000110101120,[.raw 2 0x1fd775f 10 0x1390224020306013502]⟩,⟨2,0x1127522696ea79cb9f3c2,0x111002010011,[.raw 2 0x357fdf5 12 0x13502013b01370132020c08]⟩,⟨2,0x50607777e2424a11cf6d2,0x100102111100,[.raw 2 0x37df55f 10 0x13b0134013206012b02]⟩,⟨2,0x217a0bb84bfe40e6d3970,0x1101012111001,[.raw 2 0x177757d 10 0x133020b020706012f02]⟩,⟨2,0xd2ff0fdca021fd438c96c,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013b0134013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10875.length) := [(0x9a3977b1685d5cf6ab44e,3,38),(0x27cc7c51d391cb0f33b4ac,13,13),(0x1228be488223c237f9041c,13,50),(0x51208584bb2a7dfe65e18,13,51),(0x7d8671dda9f58f82b9da70,14,36),(0x6c2b209e8c04befe3c1d2,14,44),(0x205ae773241a723b1edd38,14,50),(0x1dab543fa68cf5b8ac4a20,14,52),(0xb2d96c5afba161b34e830,15,15),(0x1f00861523b8d15f61944c,15,26),(0x10f988075a41fdb58677c8,15,52),(0x2675f9123542eb464a73b4,15,55),(0x17060b92095363b95ef98c,15,56),(0xbdeaef2e1fd1b5cbddf48,16,44),(0x3d8d24df315d2559d1c6ae,16,47),(0x949e7ba3fc9cb1c3ac2504,16,51),(0x1b21503c8fcc9ef5bc76a4,16,52),(0x117172f72ac9a33a9c6d3c,17,17),(0xac6fbb66a4fdf8981f230,17,18),(0x27acebc4ab4e6bc208348,17,51),(0x16f6a6329c2240a2934644,18,18),(0x410f8585e948af0cfbcf40,18,51),(0x59cd438f666fd7906d7f9e,18,54),(0x191d998d0bb5b12a20de48,20,50),(0x2c1fd9bc6b24c2dcec95b2,21,44),(0x101bc167d727b7c0bd74b74,22,50),(0x6feadd7e63fc1c51ba4620,22,52),(0x7a203ddfa728d18811d3c0,23,34),(0x393a06594c2abdaf265a64,23,44),(0x5d5ec5c8a0192268eddf94,23,47),(0x66e0953e6a3145934488,24,38),(0xb4053f6c95447e9beeec0,24,40),(0x26d4dd9463348fdce08014,24,54),(0xaacac643030a561700cde2,24,57),(0x89586a857899da367432,25,40),(0x273d4180c7834cb2c9765e,25,44),(0x46d5321a1b7dd3ff0a4b26,25,51),(0x595996de3c39b0cfd8569e,25,54),(0x62a0b43b42781c8ae6f772,25,56),(0x47405ee03c95590b71a744,26,35),(0x17f3596735c93ec33704c,26,40),(0x63c10f051e60c3d03711ac,26,44),(0x281e804063055038e8b55a,26,50),(0x5ce239f081775e764309a4,27,34),(0x632493f8be26f1e00924ca,27,50),(0x81e6a511be4391b99a58,29,40),(0x6ef23fcecefe7d15e8e070,30,34),(0x381472aa50335f6474fd3c,31,34),(0x73da66745bfd53ed416018,31,44),(0x1265e68640af261a5cedfa,31,58),(0xfef0b2058e26c8c8ec73c,32,32),(0x1ac39633fa74d4f76258c,32,49),(0xac2b9c8b9675fe50f458e8,33,50),(0xd90b9b76076161d43e392,33,52),(0x4df98468310148351d7ca,34,39),(0xcc5c3674bc7d4db6edfbe,34,40),(0x292b567b75213413dc3b2,34,41),(0x5fae7d80ffa96a071e4b6,34,42),(0xde1588a1fcfbc5f574ea,35,39),(0x1013fabc126dee4116d304,35,41),(0x10e8643e248131513836b4,36,38),(0x6b4d0b2ad3b4c84d97ce8,36,42),(0x49e7514ebb9a78d02a1f0,38,49),(0xb6cf1dd268a85e37861d3,38,50),(0x519543d89795cfae58a3a,38,59),(0x2cfc0559ae4c4fef618cf,39,44),(0xc088a5ef57db1143986a,39,51),(0x2da479f57e38046f50346,40,44),(0xf84b0e0dbbffdf1e47068,40,48),(0x6b602dba116f7a73737ae,40,55),(0xbabbb4b75de3bcfad4559,42,50),(0x30db7b589239fd6bb2c39c,47,59),(0x9766fd63297c98ec751f3b,57,57)]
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
theorem conclusion : AffineWireTree.Solves t10875 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10875

namespace W113Vega13.C00.N10877
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10877
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10877.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1a29576051ea2720bcdf3a0,0x110011000210,[.raw 2 0x35f5ff7 27 0x13202053814371e363c342d33192f0f2c1e22141d221806166417]⟩,⟨2,0x457a4ae0714958e4e4d8e60,0x110021000110,[.raw 2 0x35fdfd7 31 0x132021e3928370f310530192c012832220e1d041a12191c180812320b641b]⟩,⟨2,0xce9db53751f142be8aeda58,0x110201000110,[.raw 2 0x35fdfd7 31 0x12d021e3928370f310530192c012832220e1d041a12191c180812320b641b]⟩,⟨2,0x7106b302d8a522b91486010,0x1100120111100,[.raw 2 0x17df55f 25 0x53a053905340a320a240a220219061802120a0b0f15013002]⟩,⟨2,0xecd54c31aac88a74e7be998,0x110102000110,[.raw 2 0x35dffd7 29 0x12d02053905371933193205300128081a04190418041702120a033219]⟩,⟨2,0x7f0785a05edc82373e7e948,0x1020110101100,[.raw 2 0x1fd775f 27 0x5f3a643701c82f082864235a22281816160210160f01ff15013502]⟩,⟨2,0x7628e2f0f18c001b4d33de8,0x1021010100110,[.raw 2 0x1f777d7 28 0x193a1935462f192c1425502301822208191e18140e020d5f17013902]⟩,⟨2,0x71ab701d68a6f594ad276b8,0x11021000011,[.raw 2 0x3d7dff5 25 0x13002053a053905340a320a240a220219061802120a0b0f15]⟩,⟨2,0x243ce43abccc9e66f3a0da0,0x120101011001,[.raw 2 0x37ddd7d 28 0x13902193a1935462f192c1425502301822208191e18140e020d5f17]⟩,⟨2,0x5f79cfecea4059018028fc8,0x111012000011,[.raw 2 0x3577ff5 27 0x130020b04053a05340f3305320a2f142402200219041802111415]⟩,⟨2,0x18c930dfd3786d460758130,0x1000110101102,[.raw 2 0x1fd775f 6 0x13702013502]⟩,⟨2,0x1990b87b5540208c955c1b0,0x1101012111001,[.raw 2 0x177757d 31 0xa3905370a3323320530052c01280a230a1a041906180c12320b2d1b012f02]⟩,⟨2,0x116f124702aa57ca38d8230,0x110110002110,[.raw 2 0x35d7fd7 8 0x131020b04013302]⟩,⟨2,0x2a511e3d6ddd48e9bd503b8,0x10110002110,[.raw 2 0x3dd7fd7 8 0x131020133020b04]⟩,⟨2,0x3bb6e282391d6de8aaa88f0,0x121001010011,[.raw 2 0x377ddf5 27 0x135025f3a643701c82f082864235a22281816160210160f01ff15]⟩,⟨2,0x7d9584f132196714487510,0x1100100111102,[.raw 2 0x17df55f 6 0x13402013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10877.length) := [(0xf79512be042ce3a7e34bc0,13,13),(0x730634025ebcc472393b5e8,13,50),(0x603d0bd920e6229dd6314c8,14,58),(0x16f97e08c08a2af6ef6f3108,15,52),(0x105931a576a08d4003b47b70,15,58),(0x15810eb2cc397c26506900,17,29),(0xd03926ff50854ac5210af0,17,34),(0x1d39fb887e6a9e5e3c81680,18,18),(0x16c303a1dab7fbc3da88620,18,24),(0x54b057f0387d97114730050,18,29),(0x1922b2d38158560d27c7b00,18,38),(0x158c9482a1bc907131ed30,18,40),(0x1000972fe455517caee6b616,18,47),(0x1bece14120177b998a5b58e0,19,54),(0x157c9e26bed4d0860d43c77e,21,47),(0x1ab643bdf1cb4958212cd808,21,58),(0x2006cce147aacaeff591920,22,25),(0x25852ac051c0c6e21598740,22,50),(0x12767290b3e9873e160cc2e0,22,55),(0x26a02dd9415d7eee1dc6b000,23,34),(0x588c59967632c814ed9b580,24,24),(0xb70792769295cf4b4e7810,24,27),(0x3b15979c377d89f842480f0,24,28),(0xe1d4d0a5dae5e0cc3020140,24,29),(0x39f832b9568e3ec3817108,24,39),(0x7a5fe60868e72acec1dc80,24,40),(0x1b3dd0353742da531fabb20,24,42),(0x12d8b7068e9a40e7a4d4f730,25,35),(0x65336660313f83e2167c48,25,38),(0x150ecf006d75ce7773cf858,25,40),(0x15f89c87dcbf6aa9a7cbd268,25,44),(0x19c79f1865e7e67cda75bb00,25,51),(0x409d84d52d730066f7153d8,25,54),(0x3a35fd5fa1e8612160243f80,26,34),(0x12ec91c0fc560761090c8e68,26,58),(0x337d9b1cfe1c36ba8178460,27,29),(0x3be49c2dced9d5ba3d9a28,27,54),(0x210ff1f778506dd013af19a8,29,50),(0xc128ce62b696e13a9b42480,29,52),(0x86ec56c6d18d263011b5228,30,58),(0x1cf61dcfe63c6a52da61e8c8,31,54),(0x786d5cac9c872a15a398080,31,58),(0x30420faa874c7c604f641aa0,32,36),(0x390454694fe380ca2444f78,32,47),(0x151a2f72267ad4ed7c0ec4b8,32,49),(0x92bf55f65448a7b7e4ff418,32,57),(0x2735f96c7527af8fa99c7280,33,34),(0x24833a9aaeac6bfabab41b0,33,50),(0x19bddc2dceee20af40409918,33,53),(0xde8741ade6600762ccb2de0,33,58),(0xc6eb46a8ddacc09670522d0,34,38),(0xcf7a6269ef21b896903b978,34,42),(0xecfc7ca321ae62ffd0e7b0,35,39),(0x10e9d43adf072d6aaac0350,35,41),(0x1f23da1eb94ac1124b0b208,36,40),(0xff578a798afc6322a7e3e8,38,44),(0x3de544af810b38e9f8d2f0,38,49),(0x10b978e70fba640e0f02e5c,38,58),(0x7984b3864858cf71418614,39,47),(0x3d07c02e103acbfcc592318,39,50),(0x5140c8176ac6cccaf91f548,39,51),(0x1a778037e345ea36a781818,39,58),(0x41acb05f39c5234342fdd2c,40,48),(0xc6275fe713f0d577be711c,40,51),(0x2d6c5cc72abec57b67e87e8,40,55),(0x2f026f6fa30145c2e7aeb38,40,57),(0x55765e3ce86ed8174cb5ba4,41,50),(0x3f36ada51540a705dd94400,41,51),(0xa3e77957360a948427e150,41,52),(0x315095aeb1c517e43a31399,42,47),(0x15d1adf9bc46e088b99d88c,42,55),(0xc85399a75d15345b7d186cd,47,51),(0x1e2fafcfca75a911f92ed800,48,48),(0x1ae1ee79591a3b379133eb14,52,52),(0x61ae5e6a210bb62d21ab590,56,56),(0xa95318b3bbcd90009171e5c,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10877 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10877

namespace W113Vega13.C00.N10879
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10879
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10879.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x504ee5f5515c9e729ab968,0x110201000110,[.raw 2 0x35fdfd7 30 0x12d02643b6437642c022903283222281d141a0a19281828120a0d029319]⟩,⟨2,0x5c20fd9d0ac17072f3afe0,0x1110010001112,[.raw 2 0x15f7f57 10 0x1340132012c06013a02]⟩,⟨2,0x1443d6ec9871b9a80f1af4,0x110102000110,[.raw 2 0x35dffd7 27 0x12d02053b1e331932052e052c0128081a02190218081702123717]⟩,⟨2,0x537b7edc24a533a6aeee1c,0x110210001110,[.raw 2 0x35f7f57 10 0x131020b04013a020c04]⟩,⟨2,0x78b8d62575c933fe232c80,0x20101000110,[.raw 2 0x3fddfd7 25 0x12f0214350a340a2e142c01281e230a220818040f140b2315]⟩,⟨2,0x2932f6e74a052e1b367720,0x120101011001,[.raw 2 0x37ddd7d 28 0x139021932552f322c0a255a2301be2204191e180a11140e100d6e17]⟩,⟨2,0x34dd628f4d93fd023095b4,0x11021000011,[.raw 2 0x3d7dff5 10 0x13002013b020c020b06]⟩,⟨2,0x599e46c6e66094ac35b6cc,0x111021000011,[.raw 2 0x357dff5 10 0x130020b04013b020c04]⟩,⟨2,0x1a68aff473c4610ed4dbe4,0x1021010100110,[.raw 2 0x1f777d7 28 0x1932552f322c0a255a2301be2204191e180a11140e100d6e17013902]⟩,⟨2,0x556ba167dc35405636a2c8,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b020c040130020b04]⟩,⟨2,0x45a828a06cc492ce7f4c04,0x1000110121100,[.raw 2 0x1fd775f 8 0x13b020c04013502]⟩,⟨2,0x171a3451987ebcf5aa2e38,0x1001210111001,[.raw 2 0x1f7757d 30 0x643b6437642c022903283222281d141a0a19281828120a0d029319012d02]⟩,⟨2,0x4f5cd2417ff2be0eaa7c34,0x111001020011,[.raw 2 0x357dff5 8 0x13502013b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10879.length) := [(0x64d112529535ac0a489e70,13,35),(0x70c687e50b4256e630f53c,13,50),(0x12d7d77948d0472bc7ce084,13,51),(0x3eb80fe919a7f7830142e0,15,26),(0x16d1ced22b79d22cf24c20,15,33),(0x36be5074fe8572e06c64fc,15,52),(0x9579d584266246157215bc,15,59),(0x957848d4103b710fd06668,16,35),(0x2d4ace89926eb9658811bc,16,50),(0x597f281236cc08ac597c3c,16,52),(0xe9f3db8b69c75720edb898,16,53),(0x5719c6ede4461f1ed6d124,16,54),(0x1ab7f200f1cbd2d679a820,17,17),(0x20cedc5ab587973ada3628,18,29),(0x123a66d52c110308bcdbf4,18,38),(0xa2c56b8b027821cbfc5fdc,18,54),(0x31a75a18103af7e99e190,19,38),(0xd0f2426633cc7cfe7d2bc4,19,53),(0x3268c8c14b189d01dbcc94,19,54),(0x7b8aa5287d4f118719e11c,21,44),(0x5e8f7d18c7fdb2993a6700,22,35),(0x14391718b1d39316bffffbc,22,50),(0x18c24ad09668b7a68e0668,22,51),(0xff0baf25db489c039b8978,22,52),(0x71756b5994530a69a33a70,23,34),(0x4f715e9fc77fcd1a05c038,24,24),(0x1914c0e54ed107c110cf66c,24,55),(0xf2142cdfa22b1a801c58,25,38),(0x6169d97c132b518b7da528,25,44),(0x9d988c959989a8c3ce8424,25,54),(0x375b8714a9866bb0850370,26,35),(0x13b4947c502d9ed10bdd230,26,44),(0x1ac7bffc9a751e3f05b0fc,26,54),(0x32003855c022f42068904,27,47),(0xa6cf43510a240e2cf7e540,29,47),(0x5124c7b1d8e1e5b805a30,30,47),(0x5d89ac36197cfc30857924,30,50),(0x1666d4f053aa2ac037d3498,31,34),(0x1d6f569bb67ad5e9e037ce4,31,44),(0x5c212912a4489589c8f540,31,47),(0xc05ec4193fc37b9463850c,31,50),(0x4cf9a403a7e0e4fc8ba1ac,31,54),(0x3db273cdcca5294988d540,32,44),(0x97e26532f1cf095737e2c,32,49),(0x1fe471e0f6b5722c426c370,33,34),(0x62b3d3d46527b20fc62ed0,33,35),(0x11f05964decbf9f3dcc208,33,47),(0x19cc5a58d6888c77d2f5e28,33,50),(0x10c6d2cf974a3131803dea8,33,52),(0x31e9bf207b7a2b4d39272c,33,53),(0x6830d0c0dedcdd33194596,33,57),(0x39f0cafc625bf5bc487170,34,38),(0x24a1ec276b902ad47ab898,34,42),(0x228125c04b8fa608d5ce48,35,39),(0x477bf39dfb081ce23bdf10,35,41),(0x371f81740641b82bd5e784,36,38),(0x2def9898f118c1ce4ed994,36,40),(0x2b488fc139767c7c28cea0,38,44),(0x28cb945e0464532cfdf6aa,38,49),(0xd8699ae7473b512ec70ee,38,50),(0x9e2f704982396dc33bb54,38,59),(0x1cc2da19b4b5a537e013b0,39,50),(0x12c153831de81432882a42,39,51),(0x14778b9f4f024ea26baca8,39,54),(0x8e018985bb9ca9f5cd564,40,48),(0x1433bd2f60dc1281692a44,40,50),(0x20d9e71278a002913dcb74,40,51),(0x573b49aaf9a0f527544c8,40,55),(0xf2de79566f006e7bbef41,40,57),(0x106a5d49131b1c8deb4e40,40,58),(0x10ca6a51b31878045aa616,41,47),(0x779643d79094488252f3a,41,50),(0x4b04759f824c969252eac,41,51),(0x3ac03a565e823bbfc1d1a,41,57),(0x12e2c6a5e140df01501b30,42,55),(0x51d6531991a7362067e5c,42,59),(0xa1c4f07383b5f47acbca1e,52,52),(0x109926abc6b66fcb24601c3,57,57),(0x118437869ba1ffe44b0db2c,58,58)]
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
theorem conclusion : AffineWireTree.Solves t10879 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10879

namespace W113Vega13.C00.N10880
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10880
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10880.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1beb431161422270156,0x110201000110,[.raw 2 0x35fdfd7 31 0x12d02053a193923370f31192c012828220c1d041a101918180612320b5a1b]⟩,⟨2,0x7ae0bfda25d0e94db0,0x1110010001112,[.raw 2 0x15f7f57 10 0x1340132012c06013a02]⟩,⟨2,0x63b977810614895b6a,0x110102000110,[.raw 2 0x35dffd7 29 0x12d02053905371933193205300128081a04190418041702120a033219]⟩,⟨2,0x9f7a1890eeb676262,0x1110210001110,[.raw 2 0x15f7f57 10 0x131020c020b06013a02]⟩,⟨2,0x1608fffaf5d8d0ed8,0x10102000110,[.raw 2 0x3ddffd7 31 0x12f020a3905370a3323320530052c01280a230a1a041906180c12320b2d1b]⟩,⟨2,0x17e707a6bc3949a76c,0x1010010201110,[.raw 2 0x1df7f57 12 0x1310223020c06013a020b04]⟩,⟨2,0xc27a54fd249d214166,0x110210001110,[.raw 2 0x35f7f57 10 0x131020b04013a020c04]⟩,⟨2,0x1ed8f339d5d85c29ae,0x120101011001,[.raw 2 0x37ddd7d 30 0x139023c3b3c323c2f052c01260a2301b4220a192618141602150c0d7819]⟩,⟨2,0x7559880d6c39c68c26,0x1021010100110,[.raw 2 0x1f777d7 30 0x3c3b3c323c2f052c01260a2301b4220a192618141602150c0d7819013902]⟩,⟨2,0x645593151b9915d3f8,0x11011000012,[.raw 2 0x3d75ff7 6 0x13002013402]⟩,⟨2,0xbb7d58a205b52e762e,0x1121001000011,[.raw 2 0x177dff5 25 0x13b020f390f3805350f310a302822082004190c18060f2815]⟩,⟨2,0x3a33d298441f4b984e,0x111001010012,[.raw 2 0x357ddf7 6 0x13502013702]⟩,⟨2,0x2d597844ed5fc80be,0x1000110101102,[.raw 2 0x1fd775f 6 0x13702013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10880.length) := [(0x385312195ce26f5680,11,17),(0x6a3548b4ceaa1b03738,11,32),(0x2ba8ac4221415b1c91e,14,44),(0xa7931111cce555324,14,49),(0x4d78b4a7e658ab7b90,14,55),(0xab5fb95e9ac8775984,15,26),(0x3d86de9e109b280c598,15,49),(0xc9f2c7d15481207796,15,52),(0x10fc82e44b623186008,15,55),(0xa82d346ab558649984,16,35),(0x15a1c60c702438a6030,16,50),(0x13c14df4ccc5f0b2288,16,51),(0x4f044ce4a783bc0660,16,52),(0xcbf06767c2b5e377e6,17,44),(0xe864982b09bd27ec0a,17,59),(0x8668d401cd09b0391c,18,24),(0xfdda4fe5450f8391e2,18,59),(0x1774b94a6f85355f3e0,19,24),(0x1a424661cb28cd98dd0,19,47),(0xf0512d79428ffb4e82,19,50),(0x1e1a82c2da31b036d96,19,54),(0x43847d53858bfde0bbc,19,59),(0x7ba239611209174b42,22,44),(0x77e0b7ea52c92d8458,23,24),(0xcac277c5b224c0fdf4,23,34),(0x1da1fb4a9b0ef6fde8,24,24),(0xb56f3b65d0fb521cc,24,27),(0x1d6b0a24b290876a80,24,29),(0x1054fe88a7c1340f08,24,31),(0xe64e33ce7b65d64e2c,24,44),(0x108c80b2828f5404ba6,24,55),(0x11657dee171aacf00c,25,32),(0x33a6b34248c435389fc,25,34),(0x1d8a859b5dff4cd0c2e,25,57),(0x1967e2fe7a0cf174664,26,34),(0x3fcec92c9ecd14c796e,26,50),(0x1168884a9d151ee6cfe,26,52),(0xed038f90002c73e000,26,53),(0xab705c35a23f2a141e,26,54),(0xef8fd5d0f6c78b123c,26,59),(0x3e2febe6eb58280f08,27,52),(0x3b0acd641279a136fc,28,50),(0x185d2393fc8f7e5ea6,29,47),(0x1ead76aff490f8e6c42,29,50),(0x2277a33402411a99eb6,29,52),(0x79e8a8e7f3ab981010,29,56),(0x71ab27ede07305cb1c,29,57),(0xcec4e4f3da474b1534,30,34),(0xfb20e6dd0ee1157af4,30,50),(0xf2bb46c924b32fe4b4,30,57),(0xd27ff39070da2cceba,31,44),(0x31078f41a89bf45a4,31,57),(0x1169919244c7b89a8e0,32,34),(0x427b260429bffdd0574,33,34),(0x5f6c25cc36a5841fd6,33,49),(0x42801d9d59cfb07c82e,33,50),(0x2caad59604e1318444,33,57),(0x4b33ffbd05193cf916,34,38),(0xa19d249bd2f431116a,34,42),(0xd8fbca5994c260a30,35,40),(0x1937fe772376fff19f4,36,54),(0x18d63d9fc078572f8d,39,44),(0x5002d5d752aeda5a7f,39,50),(0x1dc522cc89d552e3de,40,51),(0x1ccaf4a1dc447489a4,40,55),(0x38df54d4c355cb60f6,40,57),(0x5733c8e1fbe40aa6fc,40,58),(0x65340f9083ec7d6f02,41,50),(0xae07ab3aa741a4480,41,51),(0x1b5978db558f45d37,42,52),(0xdc60b9263d0b283c13,44,56),(0x1106622defbfed441a8,47,47),(0xaaeb8bf43ea0f7edd8,47,55),(0x6a1d1e1ec11ad05ee50,49,54),(0x209fb8c981361f7540e,49,57),(0x3dab79f57bbb72f550d,52,52),(0x26f3af1259b8986218e,52,54),(0x3aba6311ef44ec6f231,57,57),(0x7325cf271f2d8aaea4,58,58)]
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
theorem conclusion : AffineWireTree.Solves t10880 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10880

namespace W113Vega13.C00.N10881
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10881
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10881.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xd357477f9e1026ddf9ce,0x110011000211,[.raw 2 0x35f5ff5 23 0x12e0202380136013502340133032f012c022302180513]⟩,⟨2,0x7258d8a417f495184d9a,0x110012000111,[.raw 2 0x35f7fd5 37 0x12e0209b038079d3301af3202f731079d2f04270b2628200196190284172811280d0d8b19]⟩,⟨2,0xba7643bf43c69fd9cdda,0x110201000110,[.raw 2 0x35fdfd7 12 0x12d02013801370130020408]⟩,⟨2,0x7ebd525ea0db017cf2b6,0x1002100111100,[.raw 2 0x1fdf55f 25 0x2380136013502340133032f012c0223021805130130020b04]⟩,⟨2,0x23bca41d1fe5c329c4a0,0x1100120111100,[.raw 2 0x17df55f 12 0x13801370132020408013002]⟩,⟨2,0x4407b951f1e13b234344,0x1000110101120,[.raw 2 0x1fd775f 29 0x28382337053405331e321431142f052c0a23021a08191e012819013502]⟩,⟨2,0x9d2b2e365207661b09fe,0x1020110101100,[.raw 2 0x1fd775f 36 0x7d3804d8377d3205ee2f03c22c0c280d2604d82302ac223c180a1001b40f08b319013502]⟩,⟨2,0xc782e277f4aa5fae4dd4,0x1001210101100,[.raw 2 0x1f7775f 35 0x2cf3802c0377d36233301af3201c330692f232c0327462301881803ae170135022404]⟩,⟨2,0x152925ac0a554050ba70,0x1200110101100,[.raw 2 0x1fd775f 10 0x1380137013206013502]⟩,⟨2,0x11ec30269ed8b332475f0,0x110102000110,[.raw 2 0x35dffd7 8 0x12d020133020704]⟩,⟨2,0x5425f449f7d8b32534a,0x10102000110,[.raw 2 0x3ddffd7 10 0x12f020133020b020706]⟩,⟨2,0x59462da3b519798a4744,0x21011000011,[.raw 2 0x3f75ff5 23 0x1300202380136013502340133032f012c0223020f0513]⟩,⟨2,0xebf9a979570e005afe98,0x11021000011,[.raw 2 0x3d7dff5 12 0x13002013801370132020408]⟩,⟨2,0xf7248918cbeb754b8b0,0x11012000011,[.raw 2 0x3d77ff5 29 0x130021438233432333c320a310a2f50240221061918110210060f5f19]⟩,⟨2,0x47ff58eb1f8b3de38b26,0x112011000011,[.raw 2 0x35f5ff5 25 0x130020b0402380136013502340133032f012c022302180513]⟩,⟨2,0x1af258835e1b1a0821a,0x110201010011,[.raw 2 0x35fddf5 35 0x13502240402cf3802c0377d36233301af3201c330692f232c0327462301881803ae17]⟩,⟨2,0x12fec163439182d84150,0x1001210111001,[.raw 2 0x1f7757d 12 0x13801370130020408012d02]⟩,⟨2,0x1e277883362b7676f45e,0x1001012111001,[.raw 2 0x1f7757d 8 0x133020704012d02]⟩,⟨2,0x3b8f41be694da2100610,0x110110001120,[.raw 2 0x35d7f5f 25 0x131020b0402380136013502340133032f012c022302190513]⟩,⟨2,0x7b8d887f7ac700dd4014,0x121001010011,[.raw 2 0x377ddf5 36 0x135027d3804d8377d3205ee2f03c22c0c280d2604d82302ac223c180a1001b40f08b319]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10881.length) := [(0x1b0287785253d859272dc,13,50),(0x6e1af690ab2c76f707f2,13,51),(0x37b1d0a57b7bd8b446148,15,44),(0x294d41d796dc52e0122a6,15,52),(0x3a419023d5ece6bcdb2,15,55),(0x4a3d434f5661ebfeddac4,16,35),(0xec78755d0c9455438c70,16,44),(0x63576511adac3941a41e,16,49),(0x20572c816ddb53e2ebb8c,16,51),(0x32a62717930ac746383e8,16,52),(0x1615ae3356eb998ac06f2,17,56),(0x2a07cafba414def8cf82c,19,54),(0x82d160d4086fb215e97a,20,50),(0x19fe00374b28cec4aa662,20,55),(0x756d09294b086cbb8e888,22,50),(0xaeabaea3cf3cc8db2fd2,22,52),(0xd18f6b150031d827cb1c,22,55),(0x4dba804bde80546ed4b0c,23,34),(0x2cccdc94f45da31afec16,23,44),(0xf6a5f1f5119ddb84a258,24,24),(0x5253ce4faa956bac0cf50,24,34),(0x517f42a80f067e083be,24,56),(0x4f8ec0256d214ffe7d0,25,32),(0x70e6356be652ced8b3dc,25,35),(0x108929c7f6b4b9e1ee6ac,25,44),(0x251314a8529589b86a6ca,25,51),(0x215a13b7e72cc862d05e,25,54),(0x3bfa0a282be5f72071a84,26,34),(0x1fbd6617baf2da0379d02,26,44),(0xd1742bc28a74c8dccc82,26,45),(0x49c1bcdc74166040f5a8,26,52),(0x7b4a21de6428b6e28a48,26,54),(0x211b4379bd1c85667058,26,56),(0x49abdb65138533aa93e0,27,29),(0x17a5019fe09cf2adb0498,27,34),(0x1ccd977adc29a22f0fa4,27,52),(0x82389875384bee8841d4,28,29),(0x4b0e98f215776bfed530,29,46),(0x5c802bb73bf3c2f7da62,31,47),(0x6d041a9cb7bfedadbbae,31,52),(0x81105b81803f6e1fdbc0,32,33),(0xad90f1befb89c2406ef10,32,36),(0xb91eb11bd3a62c4a19d8,33,33),(0x5e7a2f5109cb1f2a32574,33,35),(0x137b8e033a82f3645192a,33,44),(0x7077052963f68c3510a4,33,50),(0x857ac1452822205f81aa,34,38),(0xcdda876e2aaf9f8ecac,34,41),(0x6b7eb0b8081b27f000c8,35,39),(0xb39fae81eb4e17bd41c2,35,41),(0x3e513c6da546b3667178,36,40),(0x4d4132d6bdab0d2a5dd9,38,50),(0x37f9cb0a4b80bd2c43ba,38,56),(0x2e006438a4243ca42f04,39,44),(0x5c439e7b50ab195c094c,39,47),(0x9e6ff832d1186b4cfc0,39,49),(0x10fba654e2f73a558594,39,50),(0x38f45229c6406cec12fb,39,51),(0x2531027d6099765e7bb2,39,56),(0xcbaae1a77dc5eb814,40,40),(0x63807feaf5088983da08,40,48),(0x58b472fed5810fae45fe,40,51),(0x669519bcb846d2ab0ac,40,53),(0x3a98e2a04f6ce1f5a13c,40,55),(0x281df2fc9b447abb672d,41,50),(0x2f85e7478a9e1052806a,42,49),(0x1a97598ab428d6ff2f95,42,52),(0x26935e5db5ff9aa93bd2,42,55),(0x14c3da1e5a4e7aef2c58b,44,51),(0x43b942453e7b9254cb98d,51,51)]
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
theorem conclusion : AffineWireTree.Solves t10881 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10881

namespace W113Vega13.C00.N10882
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10882
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10882.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3fd80774e9c5fd62,0x110012000110,[.raw 2 0x35f7fd7 19 0x1320205340a33052f021d041702140212140f]⟩,⟨2,0x97b6510f471ebf2,0x110011000210,[.raw 2 0x35f5ff7 27 0x132020f36323414331430142f0a2c1422061d1418021602123717]⟩,⟨2,0x605dafd8dd1054d8,0x11012000011,[.raw 2 0x3d77ff5 21 0x1300205370a340f330f321e240218061102101911]⟩,⟨2,0x2449e94a385c2ac,0x111012000011,[.raw 2 0x3577ff5 25 0x130020b040a37143437331e32192f3c240e18021104103213]⟩,⟨2,0x71a79a4a107104a4,0x110102000110,[.raw 2 0x35dffd7 8 0x12d020133020704]⟩,⟨2,0xf054bdc8fdaed20,0x11011000012,[.raw 2 0x3d75ff7 6 0x13002013402]⟩,⟨2,0x524fd7760bb8426,0x1100102111100,[.raw 2 0x17df55f 21 0x5370a340f330f321e240218061102101911013002]⟩,⟨2,0xc5f5f5257057bfe,0x1101012111001,[.raw 2 0x177757d 10 0x133020b020706012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10882.length) := [(0x1543db43b9f49c38,4,13),(0x945e07f160ec9680,11,17),(0x153923467dad79184,11,54),(0x57964eccc3afe0c0,12,47),(0x2dc6b5a918bb092a,12,51),(0xa33fe41fa9636d8,13,13),(0x7fcd1092f61577a,13,53),(0x42a1c5831dcb7d6c,14,36),(0x1981fba4f277891c,14,49),(0x6883e9b8d48becce,14,55),(0x116920f0a92597324,15,36),(0x5d00d42024554918,15,44),(0x3529d498687c914a,15,47),(0xa75710b54021f430,15,50),(0x92d743b7eac80fdc,15,52),(0x44c1fb348757e78,16,35),(0x54a661f585591a14,16,47),(0xb5b39dc93d9959a4,16,51),(0x17efd8a1a41deaa4,16,52),(0x84f785bd926277a6,16,55),(0x232a38dea4a63a70,17,45),(0x1b681eaa879b3786,17,52),(0x23e4c19696a92e0,18,18),(0x11ed19eef74af64f2,18,51),(0x2b91c957c4bdde7a,18,54),(0x63a4f1a09193bcd8,18,55),(0x92d743b7eac80fdc,19,52),(0x2521d3bb9049fea6,21,44),(0x74adfcd3db04c0e4,21,50),(0x8fd8f4bd4d5af8da,22,50),(0x1242fafd382fd1e70,22,52),(0x36325d7295bf02d4,23,44),(0xa49faeec177084c,24,24),(0x67bfcf9625ccccb0,24,29),(0x194b457cd9f7ae5f4,25,34),(0x21880a6b814d06c,25,35),(0x799a81566f23a2ca,25,44),(0x27076fa1d0ae4b28,25,47),(0x889f459b619ebf5a,25,48),(0x721ecddd26b0caea,25,55),(0x17879b0c49b463864,26,34),(0xc1b6a610662c5aa2,26,44),(0xe2264f697ce4622,26,47),(0xb937c95ce9510da0,26,50),(0xe42b99f2b1e992e4,29,46),(0x3d340527c3c5af6a,29,52),(0x6d4c93c90873f0cc,30,34),(0x5028458976b18182,30,44),(0x2dde80c0825383e0,31,34),(0xfb93744663879e68,32,36),(0x12ecf8fb053981a6,32,50),(0x721ecddd26b0caea,32,55),(0x112045dbabae1efbc,33,34),(0x62fc0c0c7de88d9e,33,44),(0x7b0611144529d77c,33,50),(0x44a907d30de4280e,33,52),(0xa90ca08cc88b8930,33,55),(0x2e80a34cf809cc9e,34,38),(0x1fd33738b9d864dc,34,40),(0x342426830de63b0,34,41),(0x3ca3d9f52b0db616,36,40),(0x8cd33b1db236d3a8,36,46),(0x107022c20c606d52a,36,48),(0x7488ac4dc88f66cde,36,51),(0x213778ff9fd2f9734,36,53),(0xb5eeba62d9c4cd04,36,54),(0x110e068ee3c2886,38,44),(0x19dd28956ee7655,39,44),(0x152a5b1e2376831c,40,44),(0xda986f5f0297989,40,48),(0x1ad33b89343d9f,40,51),(0x6929ca75072ca6d,41,50),(0x3401cab5e631f1e,42,52),(0xf725dd6e5e8c7108,45,54),(0xcede11162abbab2b,46,49),(0xc9ebbd4a242abc91,47,47),(0x1ce298fb4324021ac,47,52),(0x4e01d08baf781012,48,48),(0x1b40f29e8dc29d485,51,51),(0x36b1c6cff593b8fbc,51,55),(0xb8c54c9793631ff5,52,52)]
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
theorem conclusion : AffineWireTree.Solves t10882 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10882

namespace W113Vega13.C00.N10883
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10883
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10883.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xa7173ac63be7526a6066,0x110012000111,[.raw 2 0x35f7fd5 25 0x12e0219360a330f300f2f0a2c0a230a22041d02120e112315]⟩,⟨2,0xfd590b8854b28cc7d528,0x110021000111,[.raw 2 0x35fdfd5 8 0x12e020136020904]⟩,⟨2,0x1a0af142ed0ff9d7101fc,0x11021000011,[.raw 2 0x3d7dff5 25 0x130020f360f341432021f021a081802130212040f1e0b2815]⟩,⟨2,0x94ff1d949c0ef119ec3e,0x111021000011,[.raw 2 0x357dff5 27 0x130020b044636233405330532232f232e01260c1a1218020f6e15]⟩,⟨2,0xbf880228c76bb6445688,0x1000120111100,[.raw 2 0x1fdf55f 27 0x4636233405330532232f232e01260c1a1218020f6e150130020b04]⟩,⟨2,0xfbed2c827445e1e7537a,0x110201000111,[.raw 2 0x35fdfd5 12 0x1340130012d060136020904]⟩,⟨2,0x706b2a960a4777e01380,0x1100120111100,[.raw 2 0x17df55f 25 0xf360f341432021f021a081802130212040f1e0b2815013002]⟩,⟨2,0x1c1eefbabcca2d868f3fc,0x110201000110,[.raw 2 0x35fdfd7 30 0x12d02373637343c30192c012832220a1d0a1b0a1a161808170c12018219]⟩,⟨2,0x3b666cefe46b12dc3e2e,0x10102000110,[.raw 2 0x3ddffd7 25 0x12f0205360a3319320530052e01280a1a02180a121e0b2315]⟩,⟨2,0x13d378da82ae6cf687fa,0x10201000111,[.raw 2 0x3dfdfd5 14 0x1340130012f060136020b020906]⟩,⟨2,0x15a26df0ec0b4a7ae0ed8,0x1001010111021,[.raw 2 0x1f7757d 25 0xa360a350f310a2c0a230a22081a06190612140b2315012d02]⟩,⟨2,0x5e30b453805a0c11702e,0x1101010111021,[.raw 2 0x177757d 25 0xa360a350f310a2c0a230a22081a061906125a0b2315012f02]⟩,⟨2,0x963b18a41b21eec43bde,0x1121010111001,[.raw 2 0x177757d 25 0x14350a340a2e142c01281e230a220818040f140b2315012f02]⟩,⟨2,0x2790cd61c71b082f7bda,0x1001210111000,[.raw 2 0x1f7757f 12 0x13602090401340130012d06]⟩,⟨2,0x3770e2f7908215d9da62,0x11211000010,[.raw 2 0x3d75ff7 12 0x1360130012d020908013402]⟩,⟨2,0xe37d7648c6a073d78226,0x1000110121100,[.raw 2 0x1fd775f 25 0x4636233405330532232f232e01260c1a1218020f6e15013502]⟩,⟨2,0x588d273cbffa8a4f9b28,0x111001020011,[.raw 2 0x357dff5 25 0x135024636233405330532232f232e01260c1a1218020f6e15]⟩,⟨2,0x90b7d6ee465479cb0c0a,0x11010200111,[.raw 2 0x3d77fd5 16 0x130022202020601360133012d020b08]⟩,⟨2,0x15b8ad4e6d651fa999f6,0x110110200110,[.raw 2 0x35d7fd7 27 0x23361934553219313c2d022902a2220a1e181b0a1801aa15013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10883.length) := [(0x9cd99541a4ebf839dce,11,42),(0x76f3b571af934ab2b562c,13,35),(0x148e4ccbc93ac0d44ec60,13,44),(0xb56ad57cee2fe0198162,13,51),(0x156740e2d7c7396ac5692,13,52),(0x130df1c5201e24455608e,13,53),(0x74c3a9dc93b1f517fbdc,14,14),(0x3e23986f0a30f3a6ee17c,15,44),(0x8467288cccdcd399a1768,15,52),(0x1cff44d804eab172870ea,16,50),(0xba4889b3f993542071f6,16,53),(0x86a7e1ecef383c2fa6a4,17,17),(0x1f7c66f19e605d0e8bdc2,17,53),(0xddba166a09477c168dc0,18,18),(0x23e9de88e84bbda299c0,18,28),(0x672aaf3ddcf09d659074,19,24),(0x3f244cb6e9d82908a07b2,19,53),(0x18aba1abc25cc6ba81ab8,21,44),(0x29d83af354c00e883bbce,22,50),(0x3c8caf2b77bed49023480,22,54),(0x217555908b3d152a24aac,23,34),(0x22594efaa7eb970dbcf64,24,24),(0x786ef355b4f936a544e,24,42),(0x2f0690ab6c58ebf1efe2,24,54),(0x698a7f22e2b3e57227c48,25,44),(0x38756c017f778789c7b28,25,51),(0x1b30000d8599fda3a90ec,25,53),(0x10055da0395a5c38ba4768,26,34),(0x2cac979d100a8ea12cda0,26,35),(0x1f91936cb8f48cc18dab6,26,44),(0x58ae4324a0531842412c,27,27),(0x4c0c19ebe8079b6d0f0c2,27,45),(0x31f8d22397df5ebf75b06,28,54),(0x8bdcb8fdcc9a391e4e7e,29,47),(0x4351c15e5148948e6a970,29,52),(0xf4951c30e1d9308ecd7c,31,44),(0x2959f6c52ef62c7299220,32,35),(0xbd811b23440cec208a18,32,51),(0x583a463ec7ccffae31d44,32,53),(0x66be5ba7f1c7a9bb199be,32,54),(0x3e0b120d0138e47e8d38,33,33),(0xef1a27def31775354cc28,33,35),(0x97cd82d7585c87e77ae16,33,44),(0x560432350f8291909c2e6,33,45),(0x618e821ed1d253524eea,33,50),(0x10fe252e5a629bf1b71ea,33,52),(0x98a11ee40ad473357d68,33,53),(0x198ba494d0be625fcdad2,34,38),(0x122f3a5b4538f143a2298,34,42),(0xc4ab7645c5de98b1516e,35,39),(0x1ffc2fac4384729b2870,35,41),(0x74971f5e42ea25b11904,38,44),(0x157e8fc830893b7d0707,38,47),(0x1e61098b51ec810b4029,38,52),(0x9445f2b03bc2a95ba383,38,54),(0x14e939fbafc32f4981ff,39,44),(0x2552ef8d5d8dcb444dfe,39,45),(0xf73febd5e7501d6f4f8,39,47),(0x940a8d4946eadb13c77e,39,50),(0x8e7054ee98caa2d2af3c,39,51),(0xeffcf8b2d91e2be0f59,40,46),(0xe7763e12e948c4f371ac,40,48),(0x3a5684aa7377a39be8c6,40,51),(0x24066279103473a5349b,40,52),(0xc25f8e9e55467905756,40,54),(0x4b992b37eff7a3c51f80,41,47),(0x4cfa9e9c879a87aa6d53,41,50),(0x53841538456e285d4f57,41,51),(0x1d022abf32c9ec64845e,41,52),(0x5833f387257bdcd52e47,42,48),(0x2cb3aefa653ab665a245,42,49)]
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
theorem conclusion : AffineWireTree.Solves t10883 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10883

namespace W113Vega13.C00.N10887
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10887
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10887.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2558aabfe841f1686434,0x110012000111,[.raw 2 0x35f7fd5 23 0x12e02053505340a3305310a2402200418021302120f13]⟩,⟨2,0x17761974fe531c7bae1a,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x2ffe60728b075f3bbce2,0x110101000021,[.raw 2 0x35ddffd 19 0x13702053505310220041a021902180a0b0a0f]⟩,⟨2,0x2398270a5aa164393a30,0x120101000011,[.raw 2 0x37ddff5 19 0x13702053605300a2302200418020f020d0a0f]⟩,⟨2,0x13152ec9bd5f94d8466e,0x120011000110,[.raw 2 0x37f5fd7 27 0x132020f360a330a2f01280f241e22051d021a0318020f05041917]⟩,⟨2,0x1220c08878c962480a10,0x1001010111120,[.raw 2 0x1f7755f 19 0x53505310220041a021902180a0b0a0f013702]⟩,⟨2,0xaec0970057f8d68efa2,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x296ca9026a5ac7647d0,0x1021010111100,[.raw 2 0x1f7755f 19 0x53605300a2302200418020f020d0a0f013702]⟩,⟨2,0x16c9adfa6dfafacd9d9e,0x11012000010,[.raw 2 0x3d77ff7 12 0x1340201330224020b020208]⟩,⟨2,0x668432f02bc46722794,0x111012000010,[.raw 2 0x3577ff7 12 0x134020b0401330224020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10887.length) := [(0x531992cfa7f8cdf0cc0,11,42),(0x771f0af9040d6fd46a0,13,15),(0x29e2549cb6a56895e0f4,13,26),(0xff27c725d135b469b98,13,33),(0xd02d78bef159ce48b1c,13,44),(0xf6e114f0d5b5ebca86e,13,51),(0x25e4f82aaaa6041e438,14,15),(0x9db4c181da89b0b1d78,14,54),(0x19c74773f70b00b3df28,15,22),(0x2539cbdd74f3b72bb3a8,15,33),(0x35a26db2bffe7efc16a,15,38),(0x24031843334737ba8ea,15,39),(0x3b5073b77b8d8d1afac,15,53),(0x1046904c6bafbf11c48,15,54),(0x343caaa1e96bc337b1aa,16,51),(0x21e51bcda3a1d2b3e68a,16,54),(0x142e59b84aa218d59860,17,53),(0x1b744eb8a60b81f25624,18,29),(0x28505017abc1da9ac040,18,32),(0x1fe78d8caf38f8b19340,18,34),(0x559b98543ed8ca58c7f2,18,51),(0x332e0470b2168e1b763c,18,54),(0x5101784ed1eb6d49e6ae,19,53),(0x1f5dcf70f9fd6c355b76,20,50),(0xcc323d23ce4bd6fa276,21,44),(0xdd9370526e8d4c83d34,21,50),(0x4dc08c4dbf7f812b3a42,22,50),(0x1252b8688af73e06ffe0,23,34),(0x14e8c36c1401ed7b4564,23,53),(0xc72012b2435f750c9a8,23,54),(0x1dbbec658255e1411ab0,24,24),(0x3946e0820ad734c6512,24,40),(0x2313f522c7781dcd3088,24,52),(0x160f3c20b7d7597221de,24,53),(0x7c334664950937a0c00,25,29),(0x1c87f6a4a4e6601d5ff8,25,32),(0xd029bc0a6037b4d630,25,35),(0x35b7dd6c5ada83272de,25,40),(0xca4d9cfb90d4f1bfca4,25,44),(0x4dac2c57ef4f741715c,25,51),(0x21978c0e8fd6f5981926,25,52),(0x1a57cae85cc096f5e8d4,25,53),(0x2b83e7c8c40775b1b926,25,54),(0x21511a00a98e5b244c2f4,26,35),(0x1d6bb644307015cb849e,26,44),(0x40deb438834f55897374,27,50),(0xd330929f689f24bca54,28,36),(0x4d47956b6b21ba465be,28,50),(0x12136254b96ecadd7614,29,36),(0xfde7a57113f1e4d3c5c,31,54),(0x7d0e96206b188a73820,32,32),(0x171ce9f4e14e1fefaaa4,32,33),(0x711b4fecf43970dd70e0,32,36),(0x122f84083bad344fabe2,32,50),(0x2a686b191d7a0d91b4e4,32,53),(0x918bf014e75f36a00c4,33,33),(0xd4c5722e94e89cd376c4,33,35),(0x3c5c683a54737b68cbde,33,44),(0x2198e966ab60a98efca,33,51),(0x35cf26411467a8365e8a,33,53),(0x174075aa3edb31d77ef0,34,38),(0xc0a9691d3b39e7f6a7a,34,40),(0x8c154179f85cebcd74c,34,42),(0x66e3a9ea4c1702c4862,35,41),(0x4dd22d4ac7bc890c111,38,53),(0x5642f783c355abdedae,39,51),(0x352a1c62deb419c558,40,40),(0xf773422180e2c9663,40,42),(0x419bf4c6c1c96c11f2c,40,43),(0x15c52ce87fff56f7f51,40,44),(0x49711066fa34d1b6f80,40,47),(0x17536ad627de441ed39,40,48),(0x41b80a09e530e8e3a6,40,51),(0x3f0ab0acc66748bc297,40,52),(0x3bebb54ff8cfe02545b,40,55),(0x16ebe4cc78a3bc512d9,41,50),(0x52004e2bdf14e96881d,42,50),(0x50b9b3a90e9c153dd43,42,55),(0x402357fe8cc0b0167b48,44,46),(0x38f32b2dc9059d3a00ed,49,52),(0x124945a6f44db900913a,51,51),(0x2718065e5bf6ec739082,52,52)]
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
theorem conclusion : AffineWireTree.Solves t10887 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10887

namespace W113Vega13.C00.N10888
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10888
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10888.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4d9e7051992c1b3b0,0x110101000210,[.raw 2 0x35ddff7 8 0x12d020137020004]⟩,⟨2,0x11ccc7a560955fc3ea,0x110101000211,[.raw 2 0x35ddff5 8 0x12d020004013702]⟩,⟨2,0x2a8e313daa8aa39ec4,0x110012000111,[.raw 2 0x35f7fd5 23 0x12e02053505340a3305310a2402200418021302120f13]⟩,⟨2,0xbb7eb70f20161d578,0x1001010111200,[.raw 2 0x1f7757f 8 0x13702012d020004]⟩,⟨2,0x13dbf08491f48800f6,0x1001010111201,[.raw 2 0x1f7757d 8 0x137020004012d02]⟩,⟨2,0x39f91d7bc9ca256ec,0x110102000110,[.raw 2 0x35dffd7 8 0x12d020133020704]⟩,⟨2,0xf7be08652114691da,0x10102000110,[.raw 2 0x3ddffd7 10 0x12f020133020b020706]⟩,⟨2,0x1adcdae483deba5c32,0x2000110111100,[.raw 2 0x3fd755f 10 0x1370224040135020004]⟩,⟨2,0x1fe13dc35e8cd1e19a,0x11021000011,[.raw 2 0x3d7dff5 10 0x1300201370224020b06]⟩,⟨2,0x7c93b0174a59b99f8,0x111021000011,[.raw 2 0x357dff5 10 0x130020b040137022404]⟩,⟨2,0xade16a7adbd0b0bb8,0x11010200110,[.raw 2 0x3d77fd7 29 0x1e37053614340a320530142f14235a22021d081b321501330224020b06]⟩,⟨2,0x733666cfdc6eb1908,0x110110002110,[.raw 2 0x35d7fd7 8 0x131020b04013302]⟩,⟨2,0x64a0907fa69b2881e,0x10110002110,[.raw 2 0x3dd7fd7 8 0x131020133020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10888.length) := [(0xf1a840f2d73d5723e,0,40),(0x2f260aaa00e7dac658,4,15),(0x5a236680bec0dcbf48,4,33),(0x44ff68fd42a16e2bb4,13,35),(0x1cd54e0cbc33d94ea0,13,44),(0x38e3f97e136568184,13,50),(0xbb0a18d1fc593764e,13,53),(0x10a576a076b8892c76,13,54),(0x107a4144c9485fb596,14,44),(0x176ab773dd7aa9586c,14,50),(0xa0148258fdcb58eac,15,33),(0x3b8d161580ec8dc19a,15,44),(0x3789d8a2af5a18952,15,54),(0x43f565a080d513774e,16,54),(0x23ed67a7655110d3ea,17,53),(0x1b30d00570c9356250,18,18),(0x74e8b732b11390908,18,28),(0x5eaf9757beb01aba8,18,29),(0x19590559fd3c1c3ef4,18,34),(0x53af4b854a57785e4,18,51),(0x1c51b7c02d8acd5594,18,54),(0x1439f12f2d8f9e1198,19,34),(0x7d36c75a06c3f0e84,21,36),(0x3cbf802f03305cb94c,22,36),(0x4e7cf8a31d1e369a64,22,50),(0x163cb628f3eafdc0e0,23,47),(0x33bce7c697176f4846,23,52),(0x20ec479429b97276d2,24,54),(0x13a5a6a6592c056c60,25,29),(0x6a323e4f5d096950c4,25,35),(0x43d5c375a663b8642c,25,44),(0x24999d3eb2102c5fb8,25,51),(0x2ed5a6ff10c55ac956,25,53),(0x298d1d94690134b1a6,25,54),(0x51814cec265891a0,26,33),(0x10f8e6fd60a5d2f27a8,26,34),(0x11f1ac4f65613226e6,26,44),(0xcebc72f2b4edc5a6,27,46),(0x2cfa8b2b2e32230ee,28,51),(0x32ee2b53a4628182a0,29,50),(0x3e40e738ec1604ce36,29,51),(0xbdf413dc156541a60,29,55),(0x739f91669fa5f880b8,30,35),(0x2ba2a98af3c991950,30,51),(0x228079598092d7a22a,31,44),(0xf084ebe3cfb824b12,31,46),(0x1f741ecc25e63866e0,31,47),(0xb47eb00d8c13494b8,31,48),(0x349a61d61fb56e880,31,54),(0x105f63280596e858474,32,36),(0x26c3be6eea69cfc608,32,49),(0x13ef8f4cc1c40d57fe,32,51),(0x6dd0d68b94771307fc,32,53),(0xdf73bc6d155897d00,33,33),(0xce97b9cc327116854c,33,35),(0x20221a6d78884c01c4,33,36),(0x2037532a8e892386dc,33,44),(0xac539709b13ba322c,33,51),(0x233e60b85bcdfaecb0,33,53),(0x2788544c3441c71d2c,34,38),(0x8e906061493f55f74,34,41),(0x10fc92cd1305bf4902,36,40),(0x99e82e2b08f449552,36,42),(0x5b708e1f14d3f3f9f,39,50),(0x1c5dfc89cd2adf3c7,39,52),(0x13c8779e3cede9c2d,40,48),(0x8ed27f5922756518b,40,51),(0x61de8034fbbe9c01e,42,46),(0x1a435888457dd2987,42,50),(0x43be2f8f7597900f29,44,46),(0x40e4f2d6f7e8c94661,44,51),(0x7dc5f40f9b99d3d967,46,46),(0x1f413fb46130b23af5,47,47),(0x57212ba0b7bcb8705,47,49),(0x5ace306224010dc2e5,51,52),(0x446fbc92357ce32bd7,51,53),(0x2023c31b78f22c8840,53,53)]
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
theorem conclusion : AffineWireTree.Solves t10888 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10888

namespace W113Vega13.C00.N10889
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10889
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10889.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2f751be0c0c20,0x110021000111,[.raw 2 0x35fdfd5 27 0x12e020a360535053305310a2c05240a22011d0718021205041417]⟩,⟨2,0x1188ebb81ffbd0,0x110201000110,[.raw 2 0x35fdfd7 31 0x12d0223360533412c01283c243c220c1d0a1a26180a170c12018200019619]⟩,⟨2,0x9083ceb6bb00,0x110012000111,[.raw 2 0x35f7fd5 38 0x12e0201963602a23504ba33039f3101912f0528142414223420041d01aa1866133e1205c11b]⟩,⟨2,0xa435ddb4c72a8,0x110101000120,[.raw 2 0x35ddfdf 27 0x12d0214360a350a330531142c0a2414220221021d0e1a02122317]⟩,⟨2,0x6071e4246f410,0x1001010111021,[.raw 2 0x1f7757d 27 0x14360a350a330531142c0a2414220221021d0e1a02122317012d02]⟩,⟨2,0x1b260e9ccf238,0x1101010111021,[.raw 2 0x177757d 21 0xa3605350a2c0a220221061a0212140b0f11012f02]⟩,⟨2,0x1a8dee12881f0,0x10201000110,[.raw 2 0x3dfdfd7 29 0x12f021936232c0a241422041d021b041a0e180c12040f500b3c003c19]⟩,⟨2,0x10c1b26b15cb60,0x11012000010,[.raw 2 0x3d77ff7 12 0x1340201330224020b020208]⟩,⟨2,0x235056a261e60,0x111012000010,[.raw 2 0x3577ff7 12 0x134020b0401330224020206]⟩,⟨2,0x19ea66e32cd38,0x1111002000011,[.raw 2 0x157fff5 25 0x1350200040a360a330531052f052e0220021f021a04180f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10889.length) := [(0x23fcc684e3cf90,0,15),(0x271542663f6580,0,29),(0x89f14b68e3d08,3,51),(0x142ad65ef596f0,4,26),(0x6050095372f008,4,51),(0xb4722dc104680,11,17),(0x5373f29c7160,11,42),(0x1c31d72628b040,11,47),(0x16b4978e2778f8,14,34),(0x2efa2431bb840,14,36),(0x27dc982355040,14,54),(0x648d264094cd0,15,15),(0x4f9e6003efd0,15,26),(0x31af93e541220,15,33),(0x3245c08f86dea0,15,34),(0x352c663b403f0,15,36),(0x118caf3abb1b14,15,44),(0x1c910c9b041c8,15,47),(0xb4c7524f71fe8,15,51),(0x634312eb975c8,16,50),(0x7057e97c1b0e8,16,53),(0x21712dfbab0c48,17,34),(0xa4fb29385c17c,18,53),(0x1687cebffe6f3a,19,53),(0xee2600f78d678,21,34),(0x5c306b5104d0c,21,44),(0x6c7b6891822b4,22,44),(0x13985a987ae10,22,49),(0x382161010aa08,22,54),(0xe3743eaa1afd8,23,44),(0x194af7183d750,24,24),(0x13df4965f34a40,24,29),(0x2bcfe522487908,25,34),(0xa9302cece0148,25,44),(0x2053c38a7895a6,25,53),(0x5f93404055d00,26,32),(0x2c6e1719da600,26,33),(0x229f1925e8e208,26,34),(0x7daac161d598,26,49),(0x32d1d14023a210,26,50),(0x161c3449bb5800,28,54),(0x22bee257e28400,29,36),(0x3c31211b9eda28,29,46),(0x506c699f85f48,31,34),(0xbd4613482cd7c,31,53),(0x3e8038a5c5ba10,32,36),(0xba41b4f6f1d2c,32,44),(0x2c60009bc7d58,32,49),(0x22ede0e18e5058,32,53),(0x19e54b911a0fc8,32,54),(0xe544cf796e180,33,33),(0x448275a9da3ff0,33,34),(0x2801f20c533090,33,35),(0x1f672947954dd0,33,51),(0x343cee8f854d98,33,53),(0xf6afd5ba19d0,34,38),(0x5f4e1330de9374,34,50),(0x6df4f41d07aa84,34,51),(0x6deea213cafca8,35,35),(0x2dabec1eaafd78,35,49),(0x6409b204201d8,36,40),(0x872459113feba0,36,46),(0x8202775b07cc70,36,47),(0x1b3cbf729f95c,40,44),(0x4e040783ccbbe,44,49),(0xa9d11b7948f778,44,50),(0x6eb659f539ba92,44,51),(0x2ffa73297c4022,44,52),(0x1e9ff29a95a970,46,53),(0x26952542f35a39,47,53),(0xc4ae00fa31ed4,48,54),(0xa5167366056a0,49,49),(0x2c563a1b6406b8,49,50),(0x4ca78a0e92e0,49,51),(0x15ad20eede9ece,50,50),(0x2765eac1f4314b,50,53),(0x6d4b5ca6683a74,50,54),(0x4909b74fc98e9e,51,51),(0x12305a79c3d0c8,51,53),(0x6b506112fa880c,51,54),(0x4c86aae384e520,52,54),(0x17c8e3eb22f43e,53,53)]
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
theorem conclusion : AffineWireTree.Solves t10889 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10889

namespace W113Vega13.C00.N10891
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10891
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10891.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x8b348,0x110012000111,[.raw 2 0x35f7fd5 25 0x12e020f3614340f31052f0a2414230a220818101206112315]⟩,⟨2,47219,0x110201000110,[.raw 2 0x35fdfd7 32 0x12d027d3501af2c012a042801962464221e1d28195a183212640b320002f719]⟩,⟨2,0x1df25,0x1001210111001,[.raw 2 0x1f7757d 32 0x7d3501af2c012a042801962464221e1d28195a183212640b320002f719012d02]⟩,⟨2,36181,0x1001012111001,[.raw 2 0x1f7757d 25 0x5351e331e32052c0128081a02190218081702123715012d02]⟩,⟨2,0x201ec,0x111021000010,[.raw 2 0x357dff7 10 0x134020b040135020c04]⟩,⟨2,9124,0x10102000110,[.raw 2 0x3ddffd7 25 0x12f0205350a331e32052c0128081a021902180a121e0b2315]⟩,⟨2,83067,0x110102000110,[.raw 2 0x35dffd7 25 0x12d0205351e331e32052c0128081a02190218081702123715]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10891.length) := [(16673,0,0),(34528,0,1),(33928,0,2),(34615,0,3),(34042,0,4),(33936,0,5),(33953,0,6),(33217,0,7),(33560,0,8),(34087,0,9),(33718,0,10),(0x1476ce2,0,11),(33758,0,12),(0x16e8cc,0,36),(0x6d9b11,0,52),(0xe679a,0,53),(16524,1,1),(33763,1,2),(33020,1,3),(33661,1,4),(33802,1,5),(33819,1,6),(34745,1,7),(34321,1,8),(33619,1,9),(34089,1,10),(33875,1,11),(34026,1,12),(16930,2,2),(33786,2,3),(33797,2,4),(33881,2,5),(33872,2,6),(34032,2,7),(33952,2,8),(33794,2,9),(33943,2,10),(33875,2,11),(33868,2,12),(0x26670,2,54),(16447,3,3),(33671,3,4),(33797,3,5),(33800,3,6),(34773,3,7),(34292,3,8),(33639,3,9),(34095,3,10),(33879,3,11),(34051,3,12),(0xd4776,3,47),(16919,4,4),(33870,4,5),(33881,4,6),(34078,4,7),(33983,4,8),(33824,4,9),(33938,4,10),(33890,4,11),(33912,4,12),(0x3092f,4,34),(16939,5,5),(33883,5,6),(33936,5,7),(33909,5,8),(33871,5,9),(33911,5,10),(33897,5,11),(33898,5,12),(16925,6,6),(33947,6,7),(33904,6,8),(33882,6,9),(33873,6,10),(33868,6,11),(33909,6,12),(16511,7,7),(33454,7,8),(34102,7,9),(33691,7,10),(33878,7,11),(33701,7,12),(0x2eabae,7,44),(16837,8,8),(34008,8,9),(33777,8,10),(33883,8,11),(33804,8,12),(16900,9,9),(33957,9,10),(33896,9,11),(33909,9,12),(16901,10,10),(33870,10,11),(33855,10,12),(16938,11,11),(33890,11,12),(0x7f89c,11,18),(0x20ccc,11,29),(0xdd0fb,11,32),(0x13f403,11,33),(0x28b2e6,11,44),(0x126fd74,11,45),(0x109175a,11,51),(16923,12,12),(0x122785,13,34),(0xc5ef7,13,44),(0x1a368,14,29),(81286,14,49),(0xa48e9,14,50),(0x2e24a,14,53),(79872,16,44),(0x374b9,18,32),(0xd2d01,18,51),(0x147e43,18,52),(0xbe4ca,18,54),(0x1ae5d,21,34),(0x7b522,21,54),(0x3a464,24,29),(78605,24,32),(0x204e9,24,33),(0xd0de3,24,44),(0x9fd32,24,46),(0x198014,24,50),(0x1d393,24,51),(0x50731,25,34),(0x23a3b,25,44),(0x139cdf,26,34),(10766,26,40),(63365,26,44),(33367,26,50),(0xa6a6f,27,34),(13465,27,54),(0x1aed6,29,29),(0x109856,29,36),(0x1966e5,29,50),(0x38f32,29,52),(0x952ad,30,34),(0x53fff,31,44),(0x1bf66,31,54),(0x36df1,32,36),(0x8e86d,32,49),(78432,32,52),(0x61084,32,54),(0x127bd8,33,34),(0x1fc4e,33,52),(0x98a8d,33,54),(0x2c9fc,34,38),(72703,34,39),(0x338b4b,34,50),(0xc7bff,34,52),(2559,34,53),(0x7ade2,35,54),(0x188f62,36,44),(0x5bd83,36,46),(0x341ec,36,53),(3363,40,49),(0x248c3,44,44),(0x1c9f17,44,46),(0x1b07b0,44,50),(0xbf5d0,45,45),(0x2304bf,45,51),(0x28c2d4,46,53),(0x44caa,46,54),(0x1aee27,47,49),(0x951bb,47,50),(0x2245f4,47,52),(0x7dda9,47,54),(0x1b4433,49,51),(0x797c7e,50,50),(0x3a1e98,51,52),(0x1a0e65,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(929,![30,-37,-5,-40,-9,-3,-3,38,18,-11,9,0,7]),(1816,![8,12,40,-17,18,-15,-15,3,-5,18,-8,0,8])]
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
theorem conclusion : AffineWireTree.Solves t10891 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10891

namespace W113Vega13.C00.N10896
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10896.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4d648ae29ecfe31a638,0x110101000210,[.raw 2 0x35ddff7 13 0x12d02013a0137013501330209]⟩,⟨2,0xb80464200d4de4ae9e,0x1001010111201,[.raw 2 0x1f7757d 13 0x13a0137013501330209012d02]⟩,⟨2,0x9cc0dbfb657897682e,0x110102000110,[.raw 2 0x35dffd7 25 0x12d02053a05351e331e32052c0128081a02190a1702123c15]⟩,⟨2,0x2c3eda7cd85def26d78,0x11021000011,[.raw 2 0x3d7dff5 10 0x13002013a0224020b06]⟩,⟨2,0x2ce5d6e35f8f5297d4a,0x111021000011,[.raw 2 0x357dff5 10 0x130020b04013a022404]⟩,⟨2,0x7d3d46578c178cbbca,0x1002010111100,[.raw 2 0x1ff755f 27 0x13a022d381e3605351430192f052c1e241e22041f121d08125017]⟩,⟨2,0x140203264f514c9e1a2,0x1001010111200,[.raw 2 0x1f7757f 10 0x13a0201380135012d06]⟩,⟨2,0x2eec4158610506450a,0x11010200110,[.raw 2 0x3d77fd7 36 0x233a23391e36053537341932282f282301a02206200c1d061a0615731b01330224020b06]⟩,⟨2,0x1495e04c7bf72e7c264,0x1000210111100,[.raw 2 0x1ff755f 29 0x13a0224042d381e3605351430192f052c1e241e22041f121d08125017]⟩,⟨2,0x23c3bf5907eae10dd8,0x1110010200110,[.raw 2 0x15f7fd7 29 0x1320222020c060a3619350f341e330a310f2f0a230a22081d0c122d15]⟩,⟨2,0x74b162b0c62f1c413e,0x10110002110,[.raw 2 0x3dd7fd7 8 0x131020133020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10896.length) := [(0xccb8ae722700f3e8dc,0,42),(0x1de77c967d0e0d60bc,1,32),(0x34679ed038fc64d83c0,3,33),(0x744d4740fae757a5428,4,33),(0x486a86d967b670060a8,11,22),(0xe7a28318f9959a026c,13,34),(0x458d93521d9c403ca52,13,51),(0x86527dddec5681d9a8,15,15),(0x626f90282a2fbe04dc,15,33),(0x54b8221327fd78e7100,15,34),(0x92cb1b618251e3cde28,15,44),(0x6a563b26f77f242d68,16,33),(0x1cd842c9bbb42919650,16,35),(0x54d89ac6d109c2bc242,16,50),(0x2528ea471f130ad821e,17,56),(0xb3c546debfdf336ba4,18,28),(0x3292b7e1c5907253278,18,29),(0x1d44a12840eca7f0f3c,18,44),(0x1f013b7865803328c2,18,51),(0x2d0de87503e72fde370,18,52),(0x1d26c49206bb00c4494,18,54),(0x66f0cfaae4c6baf8d4,19,32),(0xf86faeeb29fb0dcc864,22,36),(0x2787c9215e2bb22528a,23,47),(0x224066086c504dbf990,24,24),(0xfd606573feb8679168,25,29),(0x1966954821c02a9a48,25,32),(0x6f995c7e4a3acb64260,25,34),(0x70b6dbc848a4d21dcb4,25,35),(0x45fd7aa5b8988fdd920,25,44),(0x43505646cdb1063d5ee,25,56),(0x13a62be3711a8833ea50,26,34),(0x51152c7092793d12254,26,44),(0x18e5a7900fde2b630ac,26,56),(0x3e1ab815a781f63866c,26,58),(0x69c492121f807a7a73c,27,36),(0x3be028039e7aef0dcf0,28,36),(0x154c680c306766c3bbc,28,51),(0x61a5826259cbadf294,29,32),(0xc678aed264bcfeb3b10,29,50),(0x6e704cafbe99cdd8a58,29,51),(0x1a304477bab883e8bdc,30,35),(0x7a46b0d458c7104a26a,30,50),(0x208c4a1b15a881c1c22,30,51),(0x5ab0b69825e3eb46d8a,30,56),(0x286f3ab8353ee73bb56,31,47),(0x35e64b2780613d7fe24,31,56),(0x6840e105018ebeb3c08,32,35),(0x15d9c54cba791b27c25c,32,36),(0x3584fd014d778b6cee,32,52),(0x334cb47b2e6acbb58c,33,33),(0xf38c1bb6dc85e72a200,33,35),(0x2d63a0c281acd2712d8,33,44),(0x1752ef61a7754806048,33,51),(0x212ea4260d43490d5da,34,38),(0x69af5f66168f46efb2,36,38),(0x1db1ae75108629b5bd8,36,40),(0x43b40585aed7aff7126,36,49),(0xa609c2776ec1c4d05e6,36,57),(0x589921cddf910e1fc3,38,56),(0x9bdd09d22a7ebbd377,39,50),(0x10c39bcb3f10fe85cd5,39,51),(0xdd39a84bf85d48a22,40,47),(0xcf9adcb28ac1685e4,41,47),(0x22787b1d2cd4e0554f,42,54),(0x1aa8988cbb4ae9326c,42,56),(0x30791ae2dfe3b957d31,44,46),(0x5426a0d8ded4510d87e,44,50),(0x4df3dfd5d1656ce0afc,44,51),(0x5837193bf128fb9479c,44,53),(0x92552c4493ba3c8c1ee,46,56),(0x6014c8083d25d06aa8b,47,47),(0x416c3af34c9e60c6f2b,47,52),(0x32ba09c78350ad32142,48,48),(0xa6a67ef795e82e750b5,48,54),(0x569726e66f8ebd2184d,50,52),(0xdf354965052539b6162,51,52),(0x76868f7073840364ec2,52,52),(0x5ff8e4bb9380d2f6e9d,53,54),(0x1fcca9e3974cda1e04,53,57),(0x4c000afcfdfd5f35206,54,54)]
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
theorem conclusion : AffineWireTree.Solves t10896 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10896

namespace W113Vega13.C00.N10897
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10897
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10897.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x31818c0de518cf0884,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0xa65680a8fac9420a2,0x10201000110,[.raw 2 0x3dfdfd7 23 0x12f0205360535052c0a240a2202180412040d0a0b0f13]⟩,⟨2,0xbd31b0c98d1276994,0x120101000011,[.raw 2 0x37ddff5 17 0x13a020539052c0a2304200418020d0a0d]⟩,⟨2,0x18d5de577adb53ab6,0x10102000110,[.raw 2 0x3ddffd7 25 0x12f0205350a331e32052c0128081a021902180a121e0b2315]⟩,⟨2,0x105aec093d91cf7978,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x77bece4239a26ddd0,0x1121001000011,[.raw 2 0x177dff5 29 0x138020539323528340a33142f0f2c1e220e20061d041a0418160f5019]⟩,⟨2,0x1bd95f844b9b8ee514,0x1112001000011,[.raw 2 0x15fdff5 19 0x138020536053505340220021d021a04180f0f]⟩,⟨2,0x32a7ffd2a86263de0,0x1021010111100,[.raw 2 0x1f7755f 17 0x539052c0a2304200418020d0a0d013a02]⟩,⟨2,0x3c47075df530af4bc,0x11021000010,[.raw 2 0x3d7dff7 10 0x134020135020c020b06]⟩,⟨2,0x4b5c37eef40137b68,0x11012000010,[.raw 2 0x3d77ff7 14 0x1340201350133012d020c020b0a]⟩,⟨2,0x8f252899793e09410,0x110021000110,[.raw 2 0x35fdfd7 28 0x13202323a01963501962c0429012832220a1950183c120a0d02c515]⟩,⟨2,0x53604eb39b355f946,0x111012000010,[.raw 2 0x3577ff7 14 0x134020b0401350133012d020c08]⟩,⟨2,0x1c030a08e1ebca080,0x1110012000110,[.raw 2 0x15f7fd7 31 0x132020c04053a1436283519343c330f31142f142202200c1d02130e124b19]⟩,⟨2,0x15fe0d4e9b7f3e446,0x1110010200110,[.raw 2 0x15f7fd7 33 0x1320222020c06053a1436283519343c330f31142f142202200c1d02130e124b19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10897.length) := [(0x935ed75c401f89c8,11,42),(0x50eb5f8d5504f3914,13,29),(0x2495b603c57d242b36,13,56),(0x109014ddb4838c37a8,14,34),(0x2709bc95b9c0f6fc,15,29),(0x1f2a8c2500f48bcfd0,15,32),(0xaae9278c48394154,15,33),(0x41af63477c308120d4,15,44),(0xafc61241efb937f32,15,55),(0xcaccc3f850dfd19be,15,56),(0x6af1db728f805d6a0,15,57),(0xdbd697db079385338,18,29),(0x1003b256db0ba0ad40,18,32),(0x8d0963ef4b43af514,18,57),(0x45abb633b41086c88,19,29),(0xa9ea4977bd44a9524,19,32),(0xec1fcf36b1505ffaa,19,56),(0x1816c7f3b9b3f09d92,20,50),(0x22744e2d2270df8802,20,51),(0x24ac715e5d189a450,21,44),(0x97048614c334721c2,22,44),(0x420898ca11725a5128,22,58),(0x2879a6a89cdedab800,23,52),(0x4669b1f5a0a75101d8,24,24),(0xbf3823703db3167c,24,40),(0xb6797c250efc7562,24,47),(0x1fadd23c2251c1f4b8,24,51),(0x19d3ed78f5cbb0c1d2,24,52),(0x3fc9a6b3384ccafd8,25,29),(0x17b3bede6b52df337c,25,32),(0x2aa6e1ef689a83a5f4,25,44),(0x188689a82911bb674,25,52),(0x6ec3084c99cbf8f2f0,26,35),(0x13f4fa91210ea3f6ce,26,44),(0x421241a6efad3d6da8,26,50),(0x2dbdf402337535955a,26,51),(0x2e02231be316a99896,26,56),(0x164722f66c8f05c194,26,58),(0x2097e46472e1b9d7c8,27,50),(0x429b3df2311e556722,28,50),(0x3b6434b1e2c6bfb2f4,28,51),(0x2dd10690b3a7ea5cae,28,58),(0x4d08babf17890eabc,29,32),(0x4ee2a811425469a790,29,36),(0x39bd3a3dda2fc7722,29,50),(0x24b71f2bf6f96c250c,29,52),(0x10be27791fb0245d6c,30,35),(0x2e0c45d8660e2d943a,30,50),(0xb82696b1f52e572d8,31,35),(0x89bd98ec0fdbcfd20,31,44),(0x1d8502164a04c3b28,31,53),(0x327d750e6329df8d0,32,32),(0x27f71c0986ffebeb9e,32,49),(0xee084abaf88cdaee0,33,33),(0xde51915b86565b000,33,34),(0xc20479d1d5172d1834,33,35),(0x229d4642f51f883968,33,44),(0x5d7191817ec77ed182,33,58),(0x2db7dd6fa3ffb5162,34,40),(0x79396742a8a7a3944,34,42),(0xb1d979ff920f112be,35,41),(0x3489852da9f96b278,39,50),(0x1456107d062277719,39,51),(0x157a6345b6e29a991,40,51),(0x12f1675807a84a38,40,52),(0x2753756cfee505429,40,53),(0x36ecbaf26f0fc4b86,40,54),(0xe3a2f1e17afc54a8,41,44),(0x20704c678e690f4de,41,50),(0x1c60d80a14785e902,41,51),(0x1086e20379112b824,42,44),(0xc95eaf1bceb461eb,42,54),(0x220bef271269d3909,44,46),(0x6b1b006ac292345cb,46,54),(0x24f20fe5db0c981d38,47,54),(0x3cebf1ceb1b9f0af0b,51,54),(0x1da7e0d941c32192bd,52,52),(0x40690f55b1a27bc98,53,53)]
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
theorem conclusion : AffineWireTree.Solves t10897 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10897

namespace W113Vega13.C00.N10898
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10898
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10898.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4cb948506509c12c16102,0x110201000110,[.raw 2 0x35fdfd7 30 0x12d020a3705363735412c022832241e22081d0c191e1808131012019119]⟩,⟨2,0x868c3d25fef31de26d7a2,0x110101000120,[.raw 2 0x35ddfdf 28 0x12d02503905350531552c02291e22381a061902180413060d01a517]⟩,⟨2,0x7661618accec064bba56,0x11012000011,[.raw 2 0x3d77ff5 10 0x130020139020c020206]⟩,⟨2,0x27903dcca38faa6cfa2ac,0x110021000111,[.raw 2 0x35fdfd5 37 0x12e0202ac39643819364b3401fa2c0229032802ac2401fa22141d1e19028e18280d04f11b]⟩,⟨2,0x5f63e7ddadc91fbf09328,0x110012000111,[.raw 2 0x35f7fd5 29 0x12e0202ac39323802933302932f01fa2c012909260182185a1304a613]⟩,⟨2,0x653e0418820f2f835fd80,0x1001210111000,[.raw 2 0x1f7757f 41 0x2ac39643819364b3401fa2c0229032802ac2401fa22141d1e19028e18280d04f11b01380135012d06]⟩,⟨2,0x20b5a3aef8c51b052ffc,0x1110012000111,[.raw 2 0x15f7fd5 36 0x12e020c0401a5394b360a35643401e1333731642f50222e1d081c021a3a18061302b61b]⟩,⟨2,0x96d09b562255707e91a,0x1110201000011,[.raw 2 0x15fdff5 21 0x1380224040536053505340220021d021a04180f0f]⟩,⟨2,0x3e8ec0730088284e8bc8,0x1011010002111,[.raw 2 0x1d77fd5 10 0x1370133013106013902]⟩,⟨2,0x2730e3f24def72a220b86,0x1011010200111,[.raw 2 0x1d77fd5 34 0x390377d357d3302932f0429012806a0220a1932186416019615320d078419013902]⟩,⟨2,0x2af97bd2533dee943992,0x1011010200110,[.raw 2 0x1d77fd7 29 0x5380a3705340a2f14230a22021904180214020f141501390138013506]⟩,⟨2,0x68f0a37eca33c07359a1a,0x2110111100,[.raw 2 0x3fd755f 19 0x536053505340220021d021a04180f0f013802]⟩,⟨2,0x1f29e1bd8fdb91f670b08,0x20110111100,[.raw 2 0x3fd755f 23 0xa350534052f052c0a2204200218020f020d0f13013802]⟩,⟨2,0x3e3e3ad4e5836fac9c566,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020139020204]⟩,⟨2,0x3dd258a6a98794165d2ce,0x1112001000011,[.raw 2 0x15fdff5 19 0x138020536053505340220021d021a04180f0f]⟩,⟨2,0x56d64d80f4017e5d029c,0x1001010111021,[.raw 2 0x1f7757d 28 0x503905350531552c02291e22381a061902180413060d01a517012d02]⟩,⟨2,0x7e69af40e9c323ae0812,0x1100120111101,[.raw 2 0x17df55d 10 0x135020c020b06013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10898.length) := [(0x1f6fb8cfdceec1e0853448,13,35),(0x129f770dcc6424723220a,13,50),(0x1724a355356558f534d9f2,13,56),(0x5cd83ac991b63d9cd52cc,14,54),(0x1e3535b6a15bd0ec8c970,15,26),(0x1446c609347b0a4e54a58,15,33),(0x26ea4cf860c725ee5a7c,15,34),(0x140b844df96cd0a01c7f50,15,44),(0x5f33b2a5ab21baf3b894,16,26),(0xe1cd8cab3c16bea5542c4,17,57),(0x13f7347fbaa3fd18ff040,20,53),(0xb0d4c98ec9b590c97c328,21,34),(0xc113d6a7eb1dd48f76442,21,44),(0x439a34b5f6638939892b2,21,49),(0xf5c6b21175b39a7c14332,21,57),(0x1a321dd566e093395f78a2,22,50),(0x4af324e3f872280eb7858,22,53),(0xdc8b3cf13be0209b298ec,23,44),(0xe90b015ffd7480114c6e,23,47),(0x605943d6f3e27641b6af8,24,24),(0x90f382e3c0621834abf18,24,47),(0x3afc6704b62f2f31ff120,24,56),(0x2c89cc3be45845a37500,25,29),(0x43b94b88353e1692717b4,25,32),(0x6f36af20499a144b6172a,25,44),(0x82134087570ab081dea8a,25,52),(0x1a1e62b34cd97f145e594,25,54),(0x61ee813ed699e77efe124,26,26),(0x2412034615e0309c202230,26,34),(0xf43ddcfa5d82cfcc76fd0,26,35),(0x5c7b41511c2d68b791a9a,26,44),(0xaaa42ee50cdf6f37841c,26,50),(0x246c9462403e7121ee23a,27,47),(0x2a8729572b61a89abd194,28,47),(0x909f698fe541561a239cc,28,57),(0x1fe8462316ce115ffa74,29,29),(0x2968b7856da4a13523294,29,32),(0x20dcd6444b1124956c88,29,46),(0x295de1c2634bc0c6e2af2,29,47),(0x80e87c5fc6fb46ad86d2,29,51),(0x59b2d372b4ded98d321a2,30,50),(0x7d633ef4bf3595c73661c,31,44),(0x164a1ece4e69aa68057ff4,31,50),(0x12704244213b26aa72ead0,32,34),(0x140b60c7da551b4921dc1c,32,36),(0x93487496eb8d1c10a6a2c,32,49),(0xa21db54fdb007db34f35e,32,57),(0x804f5df4e8879c57fdce4,33,33),(0x531340aabce5200d35c340,33,34),(0x7992aa9fa09fabb30ec4,33,35),(0xb917d34d8866c548834c0,33,47),(0x755070d862439d25ad99a,33,57),(0x5a0aa8f2b205874ac15d6,34,38),(0x6524a7b4edfacef724e3e,34,42),(0x48e2c8149c15af2369d3,38,56),(0x6b2270611b9a86429db4,38,57),(0x1df33df94661e3b3af7,39,57),(0x441848814a7b5fad680d,40,44),(0xa29d737452a8c6d8fe9f,40,46),(0xadefa4ff21a5cb5580a5,40,48),(0x569e24670d24c9c1df0,40,51),(0x29716d120cb3d165e1f55,40,53),(0x8e2bba463951cb3b4333,41,47),(0xaf8c86de3d1bfc6d8361,41,50),(0x1f4e7483f87611571ce3a,41,51),(0x2648792b734bbf895343f,41,56),(0x899b5359a5cd0a42f4b6,42,47),(0x166f6569152ed1f96cc48,42,53),(0x394431e9370897e3cc508,44,46),(0x2f7d215e25925fb4afdb54,44,51),(0x486e43bad6eeac11a1a44,46,52),(0x14745c10b21eaa50bdc3e,48,48),(0x4aa24bfea9b735b0e543d,49,53),(0x2e7541440cf47f64159cea,51,57),(0x8e14977e9a351882cbb6,52,53)]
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
theorem conclusion : AffineWireTree.Solves t10898 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10898

namespace W113Vega13.C00.N10899
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10899
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10899.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4846ee6d251a,0x110101000210,[.raw 2 0x35ddff7 10 0x12d0201380137013306]⟩,⟨2,0x2ab984cab4f2,0x110102000110,[.raw 2 0x35dffd7 25 0x12d020a381e331932052c0128081a021908170212020e3715]⟩,⟨2,0x1bb606c1bfd2,0x10102000110,[.raw 2 0x3ddffd7 25 0x12f020a380a331932052c0128081a02190a12020e1e0b2315]⟩,⟨2,0x1ce74560a82e,0x10201000110,[.raw 2 0x3dfdfd7 23 0x12f0205360535052c0a240a2202180412040d0a0b0f13]⟩,⟨2,0xa89a803546f0,0x11021000011,[.raw 2 0x3d7dff5 10 0x130020138020c020b06]⟩,⟨2,0x110cc35d140,0x210111100,[.raw 2 0x3ff755f 27 0x138020a370534052f0a2d052c052b0a240a22021d08120a0c1417]⟩,⟨2,0x15afe37b8754,0x120111100,[.raw 2 0x3fdf55f 8 0x13802012b020b04]⟩,⟨2,0x1aefd1ed25cc,0x1000120111100,[.raw 2 0x1fdf55f 10 0x138020c040130020b04]⟩,⟨2,0x2200c0de0e38,0x1001010111201,[.raw 2 0x1f7757d 10 0x1380137013306012d02]⟩,⟨2,0x13230fcbdaf4,0x1001012111001,[.raw 2 0x1f7757d 25 0xa381e331932052c0128081a021908170212020e3715012d02]⟩,⟨2,0x6067e49f638,0x1111010000211,[.raw 2 0x1577ff5 10 0x1370201380133012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10899.length) := [(0x4c11b3901c88,0,14),(0x32a07406fc830,0,55),(0x228df15ccfc94,4,4),(0x1e207771cf18,4,26),(0xff4c19b69d78,4,33),(0x28c2e27ed5470,11,17),(0xa835b6f4a8,11,18),(0xaafc34ea4be8,11,33),(0x104da0eb512e0,12,29),(0x39d4b6f483f4,12,33),(0xc117cac01680,13,34),(0x6f7d151735c0,13,35),(0x7a4de354de44,13,51),(0x2839c9bbf3b6,14,47),(0x5151000974,15,33),(0x8ae5ee362fe0,15,34),(0xf644a811cdf6,15,44),(0x60135551f338,16,35),(0x3ade640a7ecc,16,44),(0x1cebb9a22e8a6,16,51),(0x6f5b2f29348,17,45),(0x2db3bad50ba6,18,45),(0x22dc506b91a68,18,48),(0x7f531fb84330,18,52),(0x3b24a796c204,18,55),(0x87dd5357818c,19,35),(0xf103bb8e78c,19,55),(0x6067e49f638,24,26),(0x845e30d35398,25,34),(0xbb873d0c23f0,25,44),(0x81741f2a615a,25,47),(0x1a03e26098908,26,34),(0x49cda6be9192,26,44),(0x2d30b32ab6a4,26,45),(0xc3afa7d2e810,29,36),(0xccc19e4a1190,29,50),(0x1a3b5cea53cea,29,51),(0x4efed9e494dc,29,56),(0x790297a40764,30,34),(0x13fc91f8ea3e,31,44),(0x1d3b92343f6,31,45),(0x63687b240dc8,31,47),(0x5b52d49ecc4,32,33),(0x400af63afe80,32,35),(0x3dea10e66cd08,32,36),(0x5c8b71c726e,32,51),(0x1a6272ed7f08,33,34),(0x16b1e620b097c,33,35),(0x8a5cc7dc3526,33,44),(0x6c2add601d54,33,45),(0x302746f9eb2e,34,38),(0x22b9a4fa5e6,34,41),(0x195b4787a94f0,35,35),(0x38caa830bfb18,35,36),(0x74a0b36848e6e,35,50),(0x458a652aff3c,36,40),(0x2b8085080dabe,36,44),(0x520315c2a0dac,36,55),(0x3af4d08a142,39,47),(0x3975174a027,40,50),(0x1177a01fe838,41,50),(0x5ffb36086c9f,44,44),(0x207cdb3c5479,44,46),(0x61158476ab5ec,44,50),(0x10353f92a2744,44,51),(0x2ef422061432,44,56),(0x3e40244ec05ad,45,50),(0x13fa2d51deb8e,45,51),(0x4d48935bfdf,46,48),(0xaf29fc0b81ed,46,52),(0x1f9659cbe5d37,47,47),(0xd83a2476f994,47,50),(0x18b82281e77bf,48,48),(0x295b66d19cf06,50,52),(0x432dd33972718,51,51),(0x2f92ff1600ffa,51,52),(0x89ae45f15a72,52,54),(0x257bb61a277b,54,54),(0xa72c5889d4de,54,55),(0x80a596c507ad,55,55)]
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
theorem conclusion : AffineWireTree.Solves t10899 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10899

namespace W113Vega13.C00.N10900
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10900
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10900.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1f642,0x1001210111000,[.raw 2 0x1f7757f 25 0x5370534052c0a240a2206180212020d0a0b0f13012d020004]⟩,⟨2,40091,0x110201000110,[.raw 2 0x35fdfd7 31 0x12d0205361935232c01281e241422041d0619121804130812020d1400501b]⟩,⟨2,0x46f25,0x110101000120,[.raw 2 0x35ddfdf 27 0x12d02193705360535192c14220e1a021904130210080d140b3217]⟩,⟨2,92971,0x1100120111101,[.raw 2 0x17df55d 10 0x135020c020b06013402]⟩,⟨2,0x44f10,0x11012000011,[.raw 2 0x3d77ff5 12 0x130020137020c020b020208]⟩,⟨2,19952,0x110012000111,[.raw 2 0x35f7fd5 37 0x12e0202c537323401963301962f02932c0228082632220a1d461864135a1101960c058a1b]⟩,⟨2,0x234dc,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020137020b020206]⟩,⟨2,824,0x1100102111100,[.raw 2 0x17df55f 12 0x137020c020b020208013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10900.length) := [(8133,0,0),(15800,0,1),(15837,0,2),(15576,0,3),(16007,0,4),(16232,0,5),(16257,0,6),(16129,0,7),(15955,0,8),(15342,0,9),(16405,0,10),(15622,0,11),(0x6ff8a,0,12),(0x6947d,0,13),(0x58f8b,0,24),(8269,1,1),(16281,1,2),(16278,1,3),(16404,1,4),(15974,1,5),(15909,1,6),(15694,1,7),(15753,1,8),(16201,1,9),(15843,1,10),(16030,1,11),(16145,1,12),(8066,2,2),(16049,2,3),(16241,2,4),(16135,2,5),(15980,2,6),(15875,2,7),(15827,2,8),(16163,2,9),(15842,2,10),(15923,2,11),(16354,2,12),(0x48fc97,2,34),(7735,3,3),(16256,3,4),(16368,3,5),(16368,3,6),(15750,3,7),(15603,3,8),(15644,3,9),(16176,3,10),(15473,3,11),(17203,3,12),(8211,4,4),(15971,4,5),(15980,4,6),(15636,4,7),(15736,4,8),(15650,4,9),(16289,4,10),(15985,4,11),(16129,4,12),(7923,5,5),(15817,5,6),(16022,5,7),(16162,5,8),(16054,5,9),(16026,5,10),(16301,5,11),(15465,5,12),(7920,6,6),(16057,6,7),(16215,6,8),(16082,6,9),(16066,6,10),(16336,6,11),(15448,6,12),(8168,7,7),(16252,7,8),(16052,7,9),(15971,7,10),(15996,7,11),(15823,7,12),(8040,8,8),(16037,8,9),(16037,8,10),(15828,8,11),(16321,8,12),(8284,9,9),(15563,9,10),(15905,9,11),(16375,9,12),(8211,10,10),(16070,10,11),(15920,10,12),(7790,11,11),(16901,11,12),(0x257a7,11,13),(0xbfd81,11,15),(0x6c626,11,21),(0xcb0b2,11,29),(0x265e8,11,32),(0xf135b,11,33),(49578,11,41),(0x1ddb85,11,45),(0x36ebb,11,46),(0x1ea97,11,47),(0x3247ba,11,51),(7285,12,12),(0x8598a,12,29),(0x1dcb1e,12,35),(0x33f274,12,44),(0x41a2d,12,45),(0x1cfe08,12,51),(0x24d4c,13,14),(71136,13,26),(52039,14,26),(0x1af26,14,36),(0x9955d,14,55),(1610,15,19),(29309,15,26),(76150,15,34),(0x37ba3,15,36),(0x35821,15,44),(0x1c555,21,34),(0x44464,22,50),(5980,23,44),(0x94065,25,34),(10806,25,40),(0x7068e,25,44),(0x2fd5c,25,52),(17267,26,29),(0xa2335,26,35),(1006,26,40),(0x6e01a,26,51),(0x239ea,28,50),(0x5ea36,29,36),(0x49007,29,46),(0x791d2,29,51),(0x49a39,29,53),(46550,29,54),(0x70c4f,29,55),(0x5ac16,30,34),(0x2f72e,31,44),(0x158b82,32,36),(2693,32,45),(0x8d1f5,32,55),(0xc795e,33,34),(0x88503,33,45),(65313,34,38),(12133,34,41),(0x1326bb,34,46),(31180,34,50),(0xe9dd9,35,44),(0xaae82,35,50),(0x240617,35,55),(0x275e75,36,47),(0x1fe47d,36,52),(42357,40,44),(989,40,50),(6718,40,55),(0x7fd18,44,44),(0x23966,44,46),(0x1cabf9,44,50),(0xa5d57,44,51),(0x14fee9,44,53),(0xbfbd9,44,55),(0x4e5fe,45,45),(0x151290,45,51),(0x11d679,48,50),(0x1f73f,50,53),(85978,50,54),(0x1c7131,51,55),(0x8bb02,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(877,![20,-40,-22,-26,-35,6,6,36,22,1,-3,-5,-15]),(2061,![29,-7,-7,5,18,3,3,-4,-5,-40,28,-5,-3]),(782,![14,-2,4,29,1,-14,-14,0,10,10,-2,23,-40])]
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
theorem conclusion : AffineWireTree.Solves t10900 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10900

namespace W113Vega13.C00.N10904
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10904
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10904.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x18ceba9b036de,0x12011000011,[.raw 2 0x3df5ff5 10 0x1300201350132012d06]⟩,⟨2,0x9e94bc9db51a,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e0201350132012f06]⟩,⟨2,0x781ad15ea98a,0x112011000011,[.raw 2 0x35f5ff5 12 0x130020b0401350132012f06]⟩,⟨2,0x1512df988b1f6,0x110201000110,[.raw 2 0x35fdfd7 8 0x12d020132020704]⟩,⟨2,0x1910b9e44ec3e,0x110101000210,[.raw 2 0x35ddff7 10 0x12d0201350134013206]⟩,⟨2,0x29822c771d5a,0x1100120111100,[.raw 2 0x17df55f 8 0x135022404013002]⟩,⟨2,0x4aa88ffacfbc,0x1100210111100,[.raw 2 0x17f755f 12 0x13502240401320130012d06]⟩,⟨2,0x16adb10085898,0x11021000011,[.raw 2 0x3d7dff5 8 0x130020135022404]⟩,⟨2,0xbfcd42cc84a8,0x1101010111200,[.raw 2 0x177757f 10 0x1350201340132012d06]⟩,⟨2,0x29ac20e5778e,0x1102010111100,[.raw 2 0x17f755f 10 0x1350201320130012d06]⟩,⟨2,0x498f5f293e34,0x1001010111201,[.raw 2 0x1f7757d 10 0x1350134013206012d02]⟩,⟨2,0x2a086c5c53c2,0x1002100111100,[.raw 2 0x1fdf55f 12 0x1350132012f060130020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10904.length) := [(0xb0a5c1a727abe,0,50),(0x2a805eb3094fb8,1,35),(0xbc55505638028,3,3),(0x3367089765380,3,29),(0x579e7cd99729c,3,33),(0x2f2461b05d2c5c,3,47),(0x102a522b12ea0,3,51),(0x4d50ed2b990a0,4,13),(0x65acda42d780,4,25),(0xa3d56ea040cf8,11,26),(0x81a8625057ddc,11,33),(0x2ebf6e068d10,13,29),(0xa2e80a2a7394,13,33),(0x4c13e2502bdf8,13,35),(0x5c338a5925f8,13,36),(0x12a5c595989aa,13,47),(0x2038d1db2389c,14,36),(0x8d3e4325a3bcc,15,36),(0x5b81d189c48d2,15,44),(0x4f7cd354c8de,16,44),(0xededd069a3d4,18,29),(0x3d60f8014b54,18,34),(0x759d078445bfc,18,35),(0x24b770153f5b4,18,44),(0xa479153625bc,19,35),(0x2d060245a5990,22,36),(0xd2f743ec43d3c,24,34),(0x50ff2dc8eabaa,24,50),(0x6d4e6c21fcdc,25,33),(0x15338523b04f0,25,34),(0x73624ad268e8c,25,35),(0x3da00e34eb59e,25,44),(0x8559f2d0ee294,25,47),(0x29b0fbfb617de,25,50),(0x398447eec7dc8,25,51),(0xe8bb00ffa13c,26,34),(0x1fb0355b0ffea,26,44),(0x29171534e9a3c,26,53),(0xda3a78ec7aba,27,52),(0x5b6379f84c1e0,28,36),(0x86b9a2b2b2bc,29,32),(0x42c1606abd5dc,29,35),(0x3316f3095c94,29,36),(0x41c6ffeb870de,31,51),(0x12b00f3cc386ac,32,35),(0xe28f1b2f75c6c,32,36),(0x13ae0ca00bfcc,32,44),(0x28700709785a2,32,51),(0x9dd28313e7fc,33,36),(0xc1bbd1d3f2a8,33,44),(0x1b2ff515d9878a,34,46),(0x1b38d41669f86e,34,52),(0x6334325d7d04c,34,53),(0x1a352cae2cceee,35,44),(0x64d7de6ced10c,35,47),(0x4470893f73d98,35,51),(0xb25347d3228,36,40),(0xf5b1861240444,36,50),(0xe5770e1c568ba,36,51),(0xe34d0d458d0bc,36,52),(0x9dd0f0321167,40,48),(0x15ef0b6eab1c,40,50),(0x1c98f75c884f,40,52),(0xd39bf9cac2,42,52),(0x23f6a8a87646a,44,44),(0x9c4e4758604f2,44,52),(0xacec198cfd60d,45,47),(0x25f0d4edd1dd9,45,51),(0x2dddd6201857c,45,52),(0x266d296bd9de6,46,47),(0x60b7a6e08e752,46,50),(0x195f710d870e5,47,47),(0x24452dddf8204,47,48),(0x5f55f3101bdb,47,51),(0x41732b37c0307,48,51),(0x5d2a478c202,48,52),(0x40d6915893386,49,52),(0x4f8ddcb56548b,51,51),(0x93c196aaa87a0,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t10904 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10904

namespace W113Vega13.C00.N10907
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10907
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10907.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xf8ffe445d063d98800,0x1000210111100,[.raw 2 0x1ff755f 14 0x13702040401320130012d020b08]⟩,⟨2,0x3c4fc61d7b2b75665c2,0x110201000110,[.raw 2 0x35fdfd7 8 0x12d020132020704]⟩,⟨2,0x2586e8d4bf5010273ec,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110135020b04]⟩,⟨2,0x2c8bfd13ee4fb765dba,0x11021000011,[.raw 2 0x3d7dff5 10 0x130020137020b020406]⟩,⟨2,0x33bbe0031a8ac4b683c,0x111021000011,[.raw 2 0x357dff5 10 0x130020b040137020404]⟩,⟨2,0x2822e10cd0522fb196,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370204040130020b04]⟩,⟨2,0x2ebdc48b4d708a34c18,0x10011000112,[.raw 2 0x3df5fd7 8 0x134020132020b04]⟩,⟨2,0x37dbae9068df9c59cf4,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x3d7dce7c36d60b25ada,0x10201000011,[.raw 2 0x3dfdff5 31 0x1350201280a1e0a1d141b1e1a52180a1214110a10140f0a0d02e80b01ff19]⟩,⟨2,0xe35225b22eb5eb860a,0x10201010011,[.raw 2 0x3dfddf5 12 0x1350204040137020b020906]⟩,⟨2,0x633a9af6d81d3fdfde,0x20101000011,[.raw 2 0x3fddff5 23 0x1350205360a2c14230620021d0818020e020d1e0b0f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10907.length) := [(0x496bdd1ad23c5245c0,3,38),(0x244985d51ce54d02036,3,39),(0xfe26d5b224ece63958,3,41),(0x1cdef08ed9cbbf9cdb2,11,38),(0x152c33423d47e5fbba,11,39),(0x1a77917e6b7ce83f60c,13,17),(0x1e1d496024e3911380c,13,32),(0x6b9f4e4e6fb8a486104,13,35),(0x67e1c55e219a1b8eeba,13,44),(0x35e6f74c078ef69294,15,24),(0x31858daba29fd166630,15,32),(0x6109a1930bd93726,15,44),(0x8010403d851e398f490,15,54),(0x6a2210fd70656ae530,15,55),(0x1ab04b1960a412f6928,16,32),(0x66fff9bf5169564a84,16,33),(0x6beba23aac9d29fafe4,16,54),(0x2dc6c39a34dc841cb3c,17,29),(0xa701511881dbed7b4a0,17,44),(0x2cd5f5007a670fc5dee,17,45),(0xc14ee4674f6568640e,17,51),(0x376c88cb4bf5a082008,18,32),(0x1c99fdca99f4f9149cc,19,32),(0x1ce35f65e378096ee18,19,47),(0x650aea4544a8f5d663c,21,35),(0x2616ef264490fd2e0c0,22,46),(0x349e2d34666c96ae57c,22,52),(0x5459d629114aef1bb68,22,55),(0x6e2d929df8b2de8b3d4,23,35),(0x51d5ce319f8d82896e4,24,24),(0x285a61c2be1d51933a,24,38),(0x371beeca5dca2ed1de,24,40),(0x8ea85b7b3755462c0c,25,28),(0x63fb7b0e8c4d6d67590,25,35),(0x881f1112c24cb9260d2,25,44),(0x761ba3f50ac9e18b8d6,25,47),(0x1c78393d9719d8b9868,25,48),(0x728051d9e7969217686,25,50),(0xc5c18c40cc2cdfcf67a,25,51),(0x286d2cb83be6e98952c,26,32),(0x2c0b9e8832f0f9f27a8,26,35),(0x3addfeff6314dfed26,26,45),(0xf1731a59296685486,26,53),(0x3e510766dfd4a8fca94,26,54),(0x6fe7b4ca55776028d8,27,46),(0x17bdaa7f86d5cd31f14,27,48),(0x26b824c7619927382ec,27,53),(0x6e80fde9a63d3ee4c20,28,53),(0xbf969d088ae1a71da0,29,31),(0x24733f181e34264fef4,29,32),(0x58862bbf8ce6f256d9e,29,45),(0x1d1a0f4d86cac161db8,29,46),(0x3c07c1c5de295737224,31,35),(0x331243346b63974fe16,31,51),(0x2212b8d6bbf666f756c,32,33),(0x1bc4dd8cbe50472b9bc,32,44),(0x1a9614bd0af3f9a529c,33,33),(0x29ec3251c871fb5cfc4,33,34),(0x248e0f720ae8bf715b60,33,35),(0xf35c5ba8788ecb1ae92,33,44),(0x13f582f322257fbf266,33,45),(0x164e288ab05d21388a6,33,51),(0xe80650478a05dc2ffa6,33,53),(0xc7c4fd787ef5db7cee,35,38),(0x2464bf26ce9d47c40aa,35,39),(0x2066fc7c6f3159ba712,35,41),(0x1bd50db8d9d810fed7,38,44),(0x1688801a2b8a4430777,38,55),(0x8e33b1274952f109f1,39,45),(0x48c2e7d43a180e57d,40,40),(0x6b3936f1edceb52cfd,40,44),(0x75f553d6fc98285467,40,50),(0x35a64ae30d0bba8ba6,40,55),(0x156cd8374cc0727cd1,42,49),(0x8475e8ef79fc8569315,44,54),(0xd0efa416286cb48a5ab,44,55),(0xa9c13ca6148b28d7b34,47,47),(0x1104f927df1a5662184,48,48),(0x39dfcac9a85a392bc2,48,52),(0x23562ccef51ac85fd87,49,54),(0xd1d7c428e3a3fb6869a,54,55)]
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
theorem conclusion : AffineWireTree.Solves t10907 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10907

namespace W113Vega13.C00.N10909
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10909
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10909.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x368de,0x110201000011,[.raw 2 0x35fdff5 24 0x135020b04012a01290128012701261421141a461801af11]⟩,⟨2,73,0x10102000110,[.raw 2 0x3ddffd7 19 0x12f020538052e0a2304180412020d0a0b0a0f]⟩,⟨2,0x31c3c,0x110201000110,[.raw 2 0x35fdfd7 8 0x12d020132020704]⟩,⟨2,65064,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110135020b04]⟩,⟨2,65312,0x1101210111100,[.raw 2 0x177755f 31 0x1260a1e0a1d141b1e1a521814120a110a10140f0a0d02e80b01ff19013502]⟩,⟨2,0x30a76,0x1121001000011,[.raw 2 0x177dff5 19 0x13302053805340a220220021d0418020f0a0f]⟩,⟨2,0x19075,0x1020010000111,[.raw 2 0x1ff7fd5 21 0x136020538053505330a230220021d0618140b0511]⟩,⟨2,49674,0x1020110101100,[.raw 2 0x1fd775f 21 0x53805360a3505330a23022008181e0b0511013702]⟩,⟨2,18813,0x1120010000111,[.raw 2 0x17f7fd5 23 0x136020b040538053505330a230220021d06180a0b0511]⟩,⟨2,71972,0x120011001011,[.raw 2 0x37f5f75 23 0x138020b040536053505330a230220021d06180a0b0511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10909.length) := [(3852,0,0),(7462,0,1),(7471,0,2),(7493,0,3),(7597,0,4),(7736,0,5),(7146,0,6),(7338,0,7),(7662,0,8),(7326,0,9),(7358,0,10),(7449,0,11),(7679,0,12),(3984,1,1),(7857,1,2),(7589,1,3),(7567,1,4),(7050,1,5),(7634,1,6),(7620,1,7),(6956,1,8),(7350,1,9),(7622,1,10),(7459,1,11),(7507,1,12),(3896,2,2),(7546,2,3),(7590,2,4),(7086,2,5),(7539,2,6),(7529,2,7),(7110,2,8),(7161,2,9),(7679,2,10),(7516,2,11),(7506,2,12),(0x78a9c,2,13),(80174,2,40),(0x141035,2,53),(3754,3,3),(7484,3,4),(7359,3,5),(7553,3,6),(7519,3,7),(7393,3,8),(7415,3,9),(7553,3,10),(7500,3,11),(7442,3,12),(0x7b43a,3,13),(3810,4,4),(7490,4,5),(7313,4,6),(7403,4,7),(7516,4,8),(7223,4,9),(7511,4,10),(7486,4,11),(7466,4,12),(4040,5,5),(7123,5,6),(7232,5,7),(8117,5,8),(7527,5,9),(7287,5,10),(7507,5,11),(7556,5,12),(4046,6,6),(7814,6,7),(7123,6,8),(7913,6,9),(7641,6,10),(7503,6,11),(7236,6,12),(3816,7,7),(7296,7,8),(7634,7,9),(7592,7,10),(7494,7,11),(7351,7,12),(4069,8,8),(7558,8,9),(7288,8,10),(7512,8,11),(7607,8,12),(4042,9,9),(7446,9,10),(7482,9,11),(7279,9,12),(0x523e2,9,13),(3795,10,10),(0x3b2afd,10,11),(7423,10,12),(3747,11,11),(7483,11,12),(0x1f98f0,11,32),(0x220f93,11,33),(0x12cfed,11,46),(0x28196b,11,48),(0x15dee9,11,52),(0xc9ca9,11,55),(3865,12,12),(0x20417,13,50),(0xc2751,15,35),(0x448b1,15,46),(0x3f59e,16,35),(0x909e7,17,34),(74291,17,47),(49302,17,48),(0x6e7a8,18,47),(0x63bb5,19,35),(82304,19,47),(0xe950c,24,32),(0xffb94,24,48),(0x2dbb3,24,49),(0x1a887,24,52),(0x127dd8,24,54),(0x53dc5,25,48),(0x35e5a,25,51),(3452,25,54),(0xb55d1,26,35),(4049,26,38),(0x4f3a4,26,45),(0x22c97,26,47),(0x60378,26,51),(86825,26,54),(0x7508d,27,35),(0x2a780,29,32),(0x2852b,32,34),(0x10cb73,32,35),(0xfef9b,32,53),(0x102836,32,56),(0x68038,33,35),(0x2257b,33,45),(0xbaaa5,34,35),(0x240df,34,45),(0x2bb801,34,46),(0x24c01a,34,47),(0x4d8c2,34,54),(0x21ffc9,34,56),(0x79968,35,45),(0xa8489,35,46),(0x18744d,35,55),(22645,40,50),(3360,40,55),(15559,44,54),(0xaaeb3,45,45),(0x432f2,45,46),(0x1852f6,45,47),(0xc2b8d,45,54),(0xc7416,45,55),(0x18996f,46,53),(0xbbfe5,46,56),(0x6db2e,48,51),(0x2b092,48,56),(0x4e92d,49,53),(0x83a17,50,53),(0x102e5d,51,54),(0x532ca,51,55),(0xc2984,52,56),(0xbc12d,53,54),(0x281d6a,53,55),(0x1c2ef2,53,56),(64754,54,54),(0x7f76b,54,56),(58121,55,55),(0x2dc62,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x18b5c,![0,1,0,0,-4,0,0,0,0,0,-1,0,4]),(686,![1,6,2,1,-38,-2,3,-3,-2,2,-7,0,40]),(1788,![12,14,23,4,15,-6,-26,-11,-6,-40,3,0,14]),(1627,![16,-28,-21,-7,3,40,-30,-18,40,-2,-15,0,10])]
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
theorem conclusion : AffineWireTree.Solves t10909 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10909

namespace W113Vega13.C00.N10910
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10910
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10910.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4b30cbdca255292a3490a0,0x10011000211,[.raw 2 0x3df5ff5 8 0x134020138020304]⟩,⟨2,0xe45b141f9758d2cab0c1e8,0x12011000011,[.raw 2 0x3df5ff5 8 0x130020138020304]⟩,⟨2,0x396bf2adaf018ab9b0a9b4,0x110201000110,[.raw 2 0x35fdfd7 8 0x12d020132020704]⟩,⟨2,0xed13e9cf96f3c098f30c,0x10201000110,[.raw 2 0x3dfdfd7 10 0x12f020132020b020706]⟩,⟨2,0x2b59a5f5a9c153eabff6a8,0x20101000110,[.raw 2 0x3fddfd7 25 0x12f020a370a360a2c01280a230a220420041a0418280b1915]⟩,⟨2,0x13017750ae95345e60a60c,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110135020b04]⟩,⟨2,0x423380dca6b7ebed427da8,0x110210001110,[.raw 2 0x35f7f57 31 0x131020b041e380a370a36193519340a32142f012814230a190c1814124119]⟩,⟨2,0x19b0dc34550f9d7ee92ff8,0x1102100111100,[.raw 2 0x17df55f 8 0x138020304013002]⟩,⟨2,0x12ab85b4af3236f4b12928,0x10211001011,[.raw 2 0x3df5f75 10 0x1350207020306013802]⟩,⟨2,0x613975e8fdc140f1dd4824,0x10201000011,[.raw 2 0x3dfdff5 31 0x1350201260a1e0a1d141b1e1a521814120a110a10140f0a0d02e80b01ff19]⟩,⟨2,0x40319a907933882b84a4a0,0x20110001110,[.raw 2 0x3fd7f57 41 0x1310204a63804d83704d83601e134048d3301fa3222280b2608cc2301e6206e1914150182120b911b]⟩,⟨2,0x2e0d2ee4bb2d0da51c3784,0x1121010001011,[.raw 2 0x1777f75 21 0x12c020b0405380536053505300620021902180a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10910.length) := [(0xdac4d74b075cb362fbcd0,3,38),(0xfb1e7b3192e08e828496c,3,39),(0x3a7da877421ec192d2d610,11,27),(0x4107a1569a98646a63d250,11,38),(0x4256474500e1a8a819e3a0,13,32),(0x4b95d1d02281727607ab88,13,34),(0x1368ba90ad98a83ea2f1c20,13,44),(0x4977cd9e7f74641a52f928,13,54),(0xcbade88b14aff48a2c77f8,15,46),(0x64b2b8cd204314c27569bc,15,49),(0x5b99dad42f2c0af96e7f0,16,32),(0x93fe6755fb116f3bb5dd40,17,18),(0xd49965f2f58d0879267548,17,51),(0x2ccda9448982f7ff01450,18,47),(0x9973614f8ac63669aea8cc,18,53),(0x64aabe758899f2697382ac,21,35),(0xc0004e06ebdc2f1694d6f8,21,53),(0x974fbede6a82d510fa7f60,21,54),(0x42c2535f241727a6c9b54c,22,46),(0x39de7ca3460d94b3f94d6c,22,49),(0x109312699a23a764715eb0,22,54),(0x11e78a07ac9c9170a551f4c,23,35),(0x32e4715aca275cb25c58e4,23,53),(0x72c859441df25188eee608,24,24),(0x97d3f31795b80f5c619f0,24,40),(0x792d41635f03573cfcc9fc,24,56),(0xd5e3d768332907e05b9778,25,32),(0xa0a5d059fae2c670660a64,25,35),(0x761d72d7c1b6fb2df84dbc,25,44),(0x4535509630c772a15e3cc0,25,47),(0x3004a2a5410b11e4a52c10,25,50),(0xa12e858fee6d0ffb4a1b58,25,51),(0x1ab02d7593268ebc22e713c,25,54),(0x149607ded62118e064e0a20,25,55),(0x4f03aa29013c0edeebb8b0,25,56),(0xd4321eee7d81f69eb6ddcc,26,35),(0xe92ae26fbace63733a11c,26,46),(0x464077dc344f1eb98b76f4,26,54),(0x13a371caea0f5e6b066150,28,49),(0x11630ec85dbe99396445184,28,52),(0xa6d79aebbce14183a6fdac,29,46),(0x1116932516194026498c988,30,35),(0x1e3cdae10738582d3b3d60,30,49),(0xd591b858f5df335e67a720,30,54),(0x9a69f4eb9dc9b0fb0df1d0,30,55),(0x55b548a73e421ca83cbeb0,31,32),(0xd129a6b5432f9ba056bb10,31,34),(0xfda4cd1697945c90a8db90,31,54),(0x9881389fa1c2b4bbb2c214,31,55),(0x32b278d4762b5ee6912098,32,32),(0x52fe0f7ab57dc28ec2c0c0,32,33),(0xac138ebc7652af4e4fe2c,32,40),(0x10bef7420125b171fd617c4,32,53),(0xd4b68f5fa9a4b72ce13438,33,35),(0x26afd8a40a277cf8c4a9b0,33,45),(0x67f76a4e45458f6bc49dc8,33,51),(0x2ddb03a118602ec2d408f2,33,53),(0x9992c716dd479abe729a38,33,54),(0x1575a08aacda0228c518e20,34,46),(0x2b360e7a9889b22a4959d0,35,38),(0x164e0906695ac2477f3f1e,35,39),(0x24e233e2f508124da240dc,35,41),(0x2abf287dc9946cd885f4c,36,38),(0x1cac224f20320a670c2386,38,49),(0x8e7392dc07c7a25415da,40,40),(0x19c039cb707b1a6841f472,40,44),(0x2f955288cd70d552ef708a,40,50),(0x4aac57fbd9701f3652e4c,40,52),(0x914e00b215840e5a3e5aa,40,53),(0xe05810b27d41f45e0dfc6,40,54),(0xe2088bc3121ad7849c17c,41,48),(0x680f0b6220029d2be596a,41,49),(0x16907771b33bc812b6631e,41,55),(0xabc89aa9b57eb24c381e45,43,53),(0x3968f0fccdb69862574d5a6,44,52),(0x1d729d5d2a72bb4ccbf404c,46,50),(0xd32b8ccb6b28444019ea00,47,51),(0x136b739ba470539953af1da,52,53),(0xc3cce1eada02708407957f,53,53)]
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
theorem conclusion : AffineWireTree.Solves t10910 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10910

namespace W113Vega13.C00.N10915
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10915
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10915.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x554155db813df791324,0x10012000111,[.raw 2 0x3df7fd5 8 0x134020136020c04]⟩,⟨2,0x2e802f6e1dc5e513990,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13902013602]⟩,⟨2,0x11315a30c6a527b09b4,0x1010012000111,[.raw 2 0x1df7fd5 8 0x134020c04013602]⟩,⟨2,0x693a6f20b4da312e4b2,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13a020004013602]⟩,⟨2,0x732bc1fd2b6301c7c28,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d02013801320131022308]⟩,⟨2,0xd1ff51c7af75779efc,0x10101000120,[.raw 2 0x3dddfdf 10 0x12f0201380222020306]⟩,⟨2,0x256f87fdca92233d4f4,0x1010010001121,[.raw 2 0x1df7f5d 12 0x1390201380136012f022208]⟩,⟨2,0x12d1d5567a96eb6896e,0x110201000011,[.raw 2 0x35fdff5 24 0x135020b04012a01290128012701261421141a461801af11]⟩,⟨2,0x5719f5d5c38bc91f6ec,0x1101011010021,[.raw 2 0x1775dfd 12 0x1380201320131012d022308]⟩,⟨2,0xf673ea06c75aaae956,0x10211000110,[.raw 2 0x3df5fd7 10 0x12f0207040132020b04]⟩,⟨2,0x1c9f051fcb4ceb1ab04,0x1021010111100,[.raw 2 0x1f7755f 21 0x537052c0a2302200418020f020d0a0f0135020b04]⟩,⟨2,0x2a9e5c8933ddc40707c,0x10201000011,[.raw 2 0x3dfdff5 25 0x135020536041b041a0a18021202110210040f020d280b2315]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10915.length) := [(0x1a9b99e4ad19d54842f4,4,13),(0xdc1df5b0816eeeb250,11,20),(0x1231917b0cf62c7c6f8,11,38),(0x7476c7d7089170eef8,11,39),(0xa4f8e0c4991deec4ee,11,41),(0xce98d352affc2a4840,13,33),(0x10e5368ac92cbfe7af7e,13,46),(0xc1ac8a376d54aab39ec,13,50),(0x180f545d58d9fda277aa,13,55),(0x49c7bf33c0fede31ec8,13,56),(0xa814fd6c2b43c9a050,13,57),(0x209c2ef014323983daf0,14,34),(0x4c242f5a4a24820452c,15,24),(0x12dc5301dd41c85874,15,29),(0x2a70d2a56b09751c2ac,15,33),(0x20ca9a64c60e8e81ffcc,15,34),(0x1c643345d69f048ca3a2,15,46),(0x119d121fea4fb1273c1c,15,50),(0x24a1bc5e55c3a2fb9ea,15,55),(0x377afb00440fb1920ce,16,57),(0x691700ff1f2dba0be0,18,35),(0x7d57fbfcb895c576372,18,53),(0x19583b18d3472dd0bbc,18,56),(0xbff7f4c32cee26ada64,22,35),(0x54d783711665b5bb006,22,53),(0x45cbbd850773d3ff4c,24,24),(0x34b8b9edfbc84cfede,24,40),(0x3af1c804aa6916e2a66c,24,58),(0x23195b246f55781f4c0,25,51),(0x15b11643273618fd1ac,25,57),(0x3116d3e5d663e4224c94,26,35),(0xd4055239c5181d5e186,26,53),(0xfe180ba287389e09ba,26,57),(0x927f0f8161772936dae,26,58),(0x7ddde39278066458318,27,34),(0x84048be42974c5cb78,27,35),(0xf9b3c73f8fafcd7a6d6,27,53),(0x38edbc70645c16466fc,27,58),(0x3a0ee0740a0ce9fd58c,28,35),(0x5d9672ab402236bb94,28,53),(0x1894ce7cb70ae5b4c810,29,35),(0x271f7974cc25916452,29,40),(0x8f05a2fbfc26c995a4,31,35),(0x9c15359a7f628e3688e,31,49),(0xa932977f00c2036bda6,32,49),(0x228d32b564467d2cfd2,32,56),(0x2cbef1db0ac86e3568e,33,53),(0xef875f0ac20f5c7454a,33,58),(0xf7879c4f6b8620aa44,34,38),(0x112b56e1c5951d2351a,34,40),(0x29c2546dcfa01b2f7766,34,46),(0x4db6529ba83aa82f6048,34,52),(0xb2796e83b346f90d478,34,55),(0xf0008dde3623d165cd8,34,58),(0x248a20ec4b9b1f23426,35,39),(0x19331c6c89824eb43f1e,35,44),(0x12a38cb50ee491a70a2c,35,55),(0x15a6c104c36f6a31ff0,40,48),(0x14a4c7050c78f7bc6fd,40,49),(0x4f7dcd7a40fb26f204,40,50),(0x11f1090ccf02fbc911d,40,52),(0x12d255803c2ded408a0,40,54),(0x11efcf8fd5aad1de0e7,42,49),(0x13bd713e278eca53dee,42,53),(0xa4c52519f192ed2c2c,42,58),(0xf26bfc49cada0ad634f,44,57),(0x13d5ca9a9b66f9788355,45,45),(0x10b10c39ac797028adaf,45,58),(0x9e61816d78cb089386,46,46),(0x14b0ed252373d31a087d,46,49),(0x20f114fa1ce05266b28f,46,52),(0x387348863a65798450a6,46,58),(0x326b1c51f68f28e97c7b,49,55),(0x1779497327c8d86bf9ac,49,57),(0xcb16a5d791ffc82120,50,53),(0x92af932b78beb34eb6a,53,55),(0x195f3eeb5a389862b8d,55,58),(0x5660fec57ab038f078d,56,56),(0x1e7d8a6c7f3b75c86c12,56,57),(0xaf27db3999bffdea0e5,57,57)]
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
theorem conclusion : AffineWireTree.Solves t10915 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10915

namespace W113Vega13.C00.N10917
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10917
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10917.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x144ddfc91e25d8bfc33e0,0x10012000111,[.raw 2 0x3df7fd5 8 0x134020136020c04]⟩,⟨2,0x37bbd73e9566a43d12f4,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13902013602]⟩,⟨2,0x2352da97fa77533dbb4f2,0x110201000011,[.raw 2 0x35fdff5 24 0x135020b04012a01290128012701261421141a461801af11]⟩,⟨2,0xc77ff97c15d7949ee3f0,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d02013801320131022308]⟩,⟨2,0x14a52d3244ec6c0974f6c,0x1010010001121,[.raw 2 0x1df7f5d 12 0x1390201380136012f022208]⟩,⟨2,0x135f1d38cdad8c645d5f6,0x1010012000111,[.raw 2 0x1df7fd5 8 0x134020c04013602]⟩,⟨2,0x23b18c8c32fce3d0ca746,0x1121001000011,[.raw 2 0x177dff5 23 0x13302053b053a053905340a220220021d0418020f0a13]⟩,⟨2,0x4a4cb11a3529aaf3336e,0x10201000011,[.raw 2 0x3dfdff5 25 0x135020536041b041a0a18021202110210040f020d280b2315]⟩,⟨2,0x1b9447e7ec350f9228d78,0x20101000011,[.raw 2 0x3fddff5 21 0x135020537052c0a2302200418020f020d140b0a11]⟩,⟨2,0x6a2e0d2354a821d55a6c,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110135020b04]⟩,⟨2,0x9ed105beb9306d848db4,0x1101210111100,[.raw 2 0x177755f 25 0x536041b041a0a18021202110210040f020d280b2315013502]⟩,⟨2,0x114cf1a33750e89abb3c2,0x12011000010,[.raw 2 0x3df5ff7 10 0x13b020132020b020206]⟩,⟨2,0x5adcf69d2606e882ebc2,0x10011000112,[.raw 2 0x3df5fd7 8 0x134020132020b04]⟩,⟨2,0xd2f8fac9970da76dcd22,0x20110111100,[.raw 2 0x3fd755f 23 0x53b053a053905340a220220021d0418020f0a13013302]⟩,⟨2,0x34b97054b8ad2c301a7e,0x1101011010021,[.raw 2 0x1775dfd 10 0x13802012f0222020306]⟩,⟨2,0x88a33f370c0dde69e86e,0x1101010110021,[.raw 2 0x17775fd 10 0x138022204012f020304]⟩,⟨2,0x828e7003c73be48dde96,0x10100101120,[.raw 2 0x3ddf75f 10 0x12f0222020306013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10917.length) := [(0xc5fc43b1286a58482af4,13,26),(0x1b0cd75be8cb99868f544,13,29),(0x1049492a4c5cd06e5b538,13,33),(0x1f2c11b3d51435b69534,13,55),(0x22800e090b4ff3ec2ce1c,13,57),(0x4c6e5c647f168e0735286,14,59),(0xe7cbbe9f32dc76d4ea94,15,26),(0x30a2bb2f0dab52cc5ab0,15,27),(0x1c132d606a86ff93cfc8,15,33),(0x56edf4e270d1ada2789a2,15,46),(0xd2a56e6e77c2d4771b86,15,49),(0x11579afb25f79bb64cc52,15,52),(0x2ff7a769f7e1efb9cd0d0,15,58),(0xe6e455386557ad3b600,16,52),(0x2efe80efa4ae9955d7318,16,55),(0x1fd5dba2dcf9364069c0,17,17),(0x2c1854599b7a4de3e1832,17,47),(0x5a4410a1a02fd84127080,17,51),(0x1159c022f5ae0233877fe,18,50),(0x5ffcb6ce1e5e324dbf2ba,18,51),(0x2497ed8a2556905877e64,21,59),(0x2ab597bb6a86189578e02,22,52),(0xd601977ff571fbda4d08,24,24),(0x86d9741b85fe24eff43c,24,38),(0x49d7f84331251079799e,24,47),(0x31dd271078e509063aa1c,24,51),(0xfa941d23331b1b9a7f70,25,34),(0x1bd01dc7011a409151d2a,25,55),(0xc502321a98c66e7727d54,26,35),(0x10770f2d343fcbe4cea6c,26,51),(0x13ddeeb2e38d19a05d878,26,53),(0x140fefc2ccc1c9e911b26,26,57),(0x300b39f66dc8da16545a,26,59),(0x15e58b81adb6f72686530,27,35),(0x29119a2d3462af288d764,27,45),(0x1d65bbf499636be5df77e,27,46),(0x215ea6bc5aaf9dd74fcec,27,53),(0x8cf7af6e936262de5684,27,59),(0x7d8fcf0a0422114bec7c,28,35),(0x644834b4eed071309b824,28,58),(0x8e39623fd05606824bdd4,28,59),(0x173bc976049cbbb3c6dac,29,32),(0x39450a0831838e9d729e,29,45),(0x30a3e552536fb71803414,29,53),(0x83ef2c3ac8aa52102a4e,29,57),(0x6307477a5b7caa2b506c,29,58),(0x698ffbd97e9e2a7324b4,30,32),(0x320782b1e83e6359ebf18,30,35),(0x4a4cc75fdf6d588a2ec00,31,34),(0x4cd0f7ad2da3b0e0b0124,31,57),(0x4d9860c0c17f0adb0f68,31,59),(0xe7cbbe9f32dc76d4ea94,32,32),(0x218de0699f14a314c1548,32,34),(0x85c59004ceeed6ed91700,32,49),(0x21f99dad56e9f837e778,32,54),(0x54ce3d4a24bc4f22029ac,32,58),(0x98293919a216caabc58bc,33,35),(0x49eced605afb754cd22c,33,45),(0x291c625038a8dfa8fb872,33,51),(0xac4b7a6001c4696fac32,33,59),(0x1422919ebe7a748e2f666,34,38),(0xc47ffb8b4e9c25e723f8,34,41),(0xf5ea0baa55e924a3d6c2,35,41),(0xec86e2978912a4ce35,38,53),(0x2b9001a1daf8ad808d30,38,59),(0x16d50e893ee9e33ffa59,39,47),(0x686698b2bcf161a24b90,39,57),(0x2c7cc5ae643cf69fc292,40,57),(0x1083a0836da23b56ad6c,40,58),(0xc12db5d009237e7d98b,41,52),(0x23ef98d87f55a8455c0,41,57),(0x5e2551c2caab2b14ccf95,44,57),(0x46e21505308ef514090d6,46,46),(0x3ca3b62e75c61b161e546,51,56),(0x15a7f69be780f3af07ff2,55,59)]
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
theorem conclusion : AffineWireTree.Solves t10917 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10917

namespace W113Vega13.C00.N10918
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10918
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10918.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x11e178e0b1188a4,0x110201000110,[.raw 2 0x35fdfd7 29 0x12d020a3b143a193823350532142c02283222021f041b0a1a1c185519]⟩,⟨2,0x1163e9fc76d0106,0x10012000111,[.raw 2 0x3df7fd5 8 0x134020136020c04]⟩,⟨2,0x2b30b139e58b51a,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13902013602]⟩,⟨2,0x1a52ae70a8be16c,0x1010012000111,[.raw 2 0x1df7fd5 8 0x134020c04013602]⟩,⟨2,0x25fe1fd6cdb9cbc,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d02013801320131022308]⟩,⟨2,0x2ad231f0077b902,0x110201000011,[.raw 2 0x35fdff5 24 0x135020b04012a01290128012701261421141a461801af11]⟩,⟨2,0x3b0f2389a6251ac,0x1101011010021,[.raw 2 0x1775dfd 10 0x13802012f0222020306]⟩,⟨2,0x1b770988c32670e,0x1010010001121,[.raw 2 0x1df7f5d 12 0x1390201380136012f022208]⟩,⟨2,0x6864ce343bccb04,0x11011000012,[.raw 2 0x3d75ff7 6 0x13002013b02]⟩,⟨2,0x1ecd9c3331e75b6,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10918.length) := [(0xb95265b151ca778,4,13),(0xf3f3ad144affde,11,38),(0x1e409f1beda5524,13,13),(0x1b922aab79790de,13,46),(0x37658093798ca1c,13,52),(0x615dfe81463892,13,55),(0x104bcbafc024030,13,57),(0x5b7369ce08231a4,14,47),(0x9e4a96026543ef4,14,49),(0x1a3bbe6818d6ea0,15,26),(0x81796a095e562d0,15,34),(0xce083879be8f24,15,46),(0x1a042dbfdde9154,15,49),(0x358655de07d2d74,15,55),(0x1bf12b2848e6d54,15,58),(0xd4a8e10b87bdda2,15,59),(0x13371d7127514c,16,24),(0x15027caa4dc040,16,47),(0x5363693bc432328,16,57),(0x7983ad36a2988a4,17,35),(0x13d26987816af92,17,47),(0x92b8ffca6038cea,17,51),(0x337bc9c6945fa4,19,47),(0x57f2c7e52b94c9c,24,24),(0x536d3d98da6342c,24,35),(0xf8b9c27d0d9f740,25,34),(0x67c69fd705748f6,25,51),(0x52730b64ed911e,25,57),(0x2e123bf01ae2816,25,59),(0xa6072a92fe9eafc,26,35),(0x5981eedb7c13494,26,47),(0xdf4303d64aaf932,26,51),(0x2f12409907d3226,26,57),(0xc81976932ea7fc,27,45),(0x468fb5e92db2b2c,28,53),(0x6f9ca8006f1ad00,29,35),(0x7c489a134887888,29,36),(0x128f07ccbc24c16,29,45),(0x18f405d6ddbe778,29,53),(0x313005032e92f6c,29,56),(0x6e2a6a366a822a0,30,34),(0x5fa2779ee138550,30,57),(0x7e7bc44d03549d4,31,34),(0x5a2787c98e9d24,31,53),(0x1a3bbe6818d6ea0,32,32),(0x1a3575548233e0,32,44),(0x5710d86f9449144,32,53),(0x82ad3d54f44554a,32,54),(0x71b66c8ef25cc40,32,58),(0xcc4f5924ca0f4ec,33,35),(0x44f08bf75aeba92,33,45),(0x20035249dde821e,33,57),(0x21a12a0dda9e6,34,38),(0x115a3d71d5457b0,34,39),(0x128f1e22c70595c,34,40),(0x12c94da8f6d2850,34,42),(0x549e3a223e62edd6,34,46),(0xc8aec95ad80cc64,35,55),(0x21ad337ff816bb4a,36,55),(0x42d8655fb21599a,36,59),(0xcd986b73385a05,39,47),(0x31bf9c2474afac,40,44),(0x82955546749885,40,49),(0x4eacb707175125e,44,46),(0xa80bb75467d2c90,44,52),(0xb9a0af6682f1cb4,44,58),(0xf42844d22c09eba,45,45),(0x19ba0473d0a4a35,45,47),(0x49e0a0b1db60097,46,49),(0xae0e4d6cddcdd49,46,53),(0x17946cc608e591b,46,57),(0x1dd83ecd6ed5636,49,57),(0xa6dd186de50030d,49,59),(0x38711aea19c5108,51,52),(0x876bb0b6c10610,51,54),(0x1ea384a3ad03ec91,51,58),(0xa8e3cc334e51b78,53,53),(0x329170ad22a5ab,53,58),(0x12b33c04193a5588,53,59),(0x1163c255f9cd623f,55,56),(0x1fdd59623fb04c0b,56,59),(0x7212cb6115538f1,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t10918 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10918

namespace W113Vega13.C00.N10923
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10923
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10923.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2fb048e321d2d30c995e4,0x1010012000111,[.raw 2 0x1df7fd5 8 0x134020c04013602]⟩,⟨2,0x15a2b8efdb43445d21d310,0x110201000011,[.raw 2 0x35fdff5 24 0x13d022404012a01290128012701261421141a461801af11]⟩,⟨2,0x1566673e17b7bbb827048c,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d02013801320131022308]⟩,⟨2,0x36d317fcc7ecd10f2dc93a,0x112001000011,[.raw 2 0x35fdff5 22 0x13d02012a01290128012701261421141a461801af11]⟩,⟨2,0xb3b85c14b8f762edf82fc,0x121001000011,[.raw 2 0x377dff5 27 0x13d02193505340532052f052c012602200a1a02190218100f2817]⟩,⟨2,0x43684542d4ca1a676074c,0x10101000210,[.raw 2 0x3dddff7 6 0x12f02013c02]⟩,⟨2,0x55fe75e82d7e404584600,0x1001010111021,[.raw 2 0x1f7757d 12 0x13801320131022308012d02]⟩,⟨2,0x3605c01454d2e1ebb14a2,0x10012001111,[.raw 2 0x3df7f55 10 0x1340203040139020c04]⟩,⟨2,0x3bbec3629600ca1a6433c,0x1010012001111,[.raw 2 0x1df7f55 10 0x134020c020306013902]⟩,⟨2,0xa4c4cbaff19e76c1d4462,0x111001000012,[.raw 2 0x357dff7 8 0x13d02013a020404]⟩,⟨2,0x7f342979c5bca4e85d090,0x1102011010011,[.raw 2 0x17f5df5 19 0x138020f3d053a052f052c0a22042006180a0f]⟩,⟨2,0x145daa97d589446fa95a48,0x10011000112,[.raw 2 0x3df5fd7 8 0x134020132020b04]⟩,⟨2,0xd13789f32fbddc4d6c240,0x1101010100120,[.raw 2 0x17777df 10 0x13b0201350204020306]⟩,⟨2,0x320cdf498ea681ef049a2,0x1101010110021,[.raw 2 0x17775fd 10 0x138022204012f020304]⟩,⟨2,0x583d817191c3ef484c3ba,0x1101210111001,[.raw 2 0x177757d 33 0x323c0f3b413a143964381e3655325531042864220c1d060f018c0b01c81b012f02]⟩,⟨2,0xbaf96e468d7846bf1b68,0x10201000011,[.raw 2 0x3dfdff5 34 0x1350201a53c7d3b37383c36052c0226301f441d018a18181218112810340f04881b]⟩,⟨2,0x73181c8691e7189dca3b4,0x12100101100,[.raw 2 0x3ddf75f 19 0xf3d053a052f052c0a22042006180a0f013802]⟩,⟨2,0x7183a849ca1293115908a,0x110110001120,[.raw 2 0x35d7f5f 14 0x131020b0401380132012f022308]⟩,⟨2,0x75b1080e367636f0c32e4,0x110210001110,[.raw 2 0x35f7f57 14 0x131020b04013901340132020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10923.length) := [(0x3a0c8d2c07233fd0c1d30,3,38),(0x77f98603313e173c2cf50,3,39),(0x8c0b7b5c56cdd9426a644,3,40),(0x4cbb0d22d8c34b7ce400,12,38),(0x275b457d5f445b0e85070,12,41),(0x4b416515d4fe0ee698c,13,13),(0xac30f254558c8bbbc09d4,13,26),(0x8bd991ed4b3a180eaed84,13,33),(0x9d2f6c07decd4501d2270,13,51),(0x1362b28adca922978f28,14,26),(0x8ef315ef67b89a46c0f5c,15,15),(0x1a9cf9aea02d579b7ae08,15,32),(0xa6e885b76118cc25198b0,15,33),(0x1e0e009ff03841aa9a3a9a,15,46),(0x22f0f97891ca154ceb6d4,15,51),(0xe963fe65c863c100c1012,15,52),(0x17c04377e4301c8ae8b356,15,58),(0x13c6950753121be24273fc,16,33),(0x8161bebc560dfea14418,16,35),(0x13ac183ad80698a67886a8,16,46),(0x19c05e47b0f46f36fd5334,16,51),(0xb9bb9e9ea4a8fe770fdd6,16,58),(0xf09067174456c8c748b54,17,24),(0xb9028119810f7463d2660,17,25),(0xd73f944e4fa169307f4,18,25),(0x764cc401938bcc4a1a734,18,29),(0x3edfc4cff2b88200ba760,18,32),(0xf10737d3deda67c2e812,18,40),(0x6e633fa1ee5c6ff2a4712,18,50),(0x5f356e085367f3051815a,18,53),(0xcb6f067b28d99a64772fa,20,52),(0x299c28929594406376dc4,20,58),(0x21d3c9639738dd60932260,22,52),(0x17d3daede0d9c2e64c6290,23,24),(0x25381176030622ffde8ae0,23,44),(0x38b602b73c26bda50af958,24,24),(0x780acbc5753912526503e8,24,47),(0x25f3e800af3bf2128b0cf8,25,50),(0x14239e9fd629048fa561c,26,26),(0x78c391d916b5da1f9029c4,26,35),(0x1986d820ec72c48aaedaf2,26,44),(0x4dcb6b4365eb8103e29544,26,52),(0xe8289fc16fcd30c42dc68,27,52),(0x1c7475821407f73b11fc52,27,53),(0x2b04e1d48e8e0b4dc13076,29,46),(0x26feb58f15b6dcafce3106,29,53),(0xa3abef58c8d444b0dd1ce,29,61),(0x2040609495a43db9774224,31,49),(0xc1c0cf333d58c4a92cdc,32,32),(0xfc72545350c803e6755f8,32,33),(0xcbdea7c6c055ba899e768,33,33),(0x3679afc44410d1e230aaac,33,35),(0x339472bfc42e5b28f9ae,33,41),(0x516c066ffb1569023cb342,33,51),(0x240f6bb09f16d623d5ec52,33,53),(0xe33d97a0b7d3b6759ed88,35,38),(0xc1b042da55b925a1bceea,35,39),(0x110487fa9df0aef330a7c2,35,41),(0x317f98f6ecd453036b636,36,42),(0x28173b64bf2aeaf1ee8a8,38,44),(0xf86b4e5ec012120dbb6ad,38,53),(0x19d9592fd66bbc3164f50,39,44),(0x3bf60b7c8c088e9cf89ba,39,47),(0x4d5d3bef856b7284bb06,40,53),(0xe360a525339a7e8b1941,40,56),(0x70f8e986d3f74614b7773,41,51),(0x2b244ef3a171f95adcb1a,41,52),(0x3324c3e8518dccb36555,41,58),(0x6f993468e2ac4b423dba,42,47),(0x5a3140b4a334d4a14a37e,42,53),(0x6aa45c43576817ec8d8e8,49,58),(0x3686fe1ac006a1f339d7ee,57,57),(0x214a214a99095e853e2364,59,59)]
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
theorem conclusion : AffineWireTree.Solves t10923 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10923

namespace W113Vega13.C00.N10924
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10924
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10924.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x119402e29d7a01dcb6bc,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13d0134013306013602]⟩,⟨2,0x2e8f1fe5736dabe7e9ee,0x10012000111,[.raw 2 0x3df7fd5 10 0x13402013d0136013306]⟩,⟨2,0x765b56161a92d8376142,0x11021000011,[.raw 2 0x3d7dff5 8 0x13002013d020b04]⟩,⟨2,0x6b22c1e92323e3cf127a,0x111021000011,[.raw 2 0x357dff5 10 0x139012e012c06013d02]⟩,⟨2,0xcc8a0104ab28bd5c70c6,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d02013801320131022308]⟩,⟨2,0x39e2eadf27c09acf1d94,0x1001010111021,[.raw 2 0x1f7757d 12 0x13801320131022308012d02]⟩,⟨2,0xa986e125c69b6332c7cc,0x111201000011,[.raw 2 0x357dff5 23 0xa3a1439053714330a31052c0a22041f061d1e13013d02]⟩,⟨2,0x2f17613a499fd34eff72,0x1101010200110,[.raw 2 0x1777fd7 31 0x13b02053d053619350f341432053101281e2302210820021a14040a03281b]⟩,⟨2,0x5d9db1007485939b695e,0x2111001000011,[.raw 2 0x357dff5 6 0x13302013d02]⟩,⟨2,0x413951f5afe5cab74dac,0x1101010101120,[.raw 2 0x177775f 10 0x13b0203040135020404]⟩,⟨2,0x4907670122d95c51a3e,0x110201000011,[.raw 2 0x35fdff5 24 0x135020b04012a01290128012701261421141a461801af11]⟩,⟨2,0x23fe1b5f70c384b3e590,0x1001210111001,[.raw 2 0x1f7757d 31 0x53d193a0a3914381e321931053002281422061d0a1a02190618501b012d02]⟩,⟨2,0x58e4f9b3260f9357d384,0x1010012001111,[.raw 2 0x1df7f55 12 0x13d01340133020308013902]⟩,⟨2,0x4f652e13460e65465fba,0x1101010100120,[.raw 2 0x17777df 10 0x13b0201350204020306]⟩,⟨2,0x3e5a6424b223a5d07e06,0x1101011010021,[.raw 2 0x1775dfd 10 0x13802012f0222020306]⟩,⟨2,0x48a6c4b8f38d67be3116,0x2000110111100,[.raw 2 0x3fd755f 6 0x13d02013302]⟩,⟨2,0x1041a122e20abcc0d764,0x112111100,[.raw 2 0x3fd755f 10 0x13d0136013406013302]⟩,⟨2,0x9c867f89991ec1b8dee4,0x10021000111,[.raw 2 0x3dfdfd5 12 0x13402013d0139012c020b08]⟩,⟨2,0x2d37afc1e2195458e44e,0x10011000112,[.raw 2 0x3df5fd7 8 0x134020132020b04]⟩,⟨2,0x74b933c16f6d582dfb74,0x20101000011,[.raw 2 0x3fddff5 21 0x135020537052c0a2302200418020f020d140b0a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10924.length) := [(0x32edb666afa132cccc8c,3,38),(0x593bae3d92f7b00663c,13,13),(0x531df31c669dab4a78e0,13,18),(0xdc64fbc1ab26d901a70,13,25),(0x10f38f7b3381d83ab4ee0,13,26),(0xd3c801c48a7026133e8,13,33),(0x1b6bad3d4532a310f60da,13,51),(0x1af9aba3d99351968e676,14,49),(0x7c43aaab5f3c6a3bfbfc,14,59),(0x106683a068581d03f824c,15,15),(0x5f3710314286f47169a0,15,26),(0x1c49a6dcddb5b50abba8,15,33),(0x880c6ab67cb41a5112c8,15,58),(0x886333d1dd317799042c,15,61),(0x65e40b0a3b8a98f3371c,16,51),(0x267cd69a0a038595b7ca0,17,44),(0xbe35b454834aea498904,17,47),(0x885bee61ef3fd8e2bdc8,17,53),(0x462d158507f9015f170,18,40),(0x1e52e1837c0313da23b0c,18,57),(0x56e918ac2d49ff8031a,22,49),(0x23ef683ff1bacc10c9a6a,23,44),(0xc0b456f350a3fb35b506,23,51),(0x19d48050dbcd3b6c3dbcc,24,24),(0x1417135f4f146b4189514,24,47),(0x165a4b729e8c43815ef6,24,53),(0x19734f3484c7ff825b48,25,25),(0x14feabd8b0bcb48910944,25,35),(0x1d708b8476be80a128e98,25,44),(0xb22762a5d1bcffda8f16,25,50),(0x6c6a1157bf5c0b7e49f4,25,51),(0x2ab3cf69579743bb7f008,25,55),(0x53fb459f06c08970fdd3c,26,35),(0x3ccf21315e5519e2fa1a,26,44),(0x2cb8eec71fa4acc26198,26,53),(0xb8d53d85acf9fddeb7e6,27,53),(0x122ae05d0dc73a483968,28,46),(0x48177682759add3a5a34,29,46),(0x1668049e1fd4474a01c2e,29,53),(0xff1d84e4dbac0cbdc9a8,29,56),(0x4728feef01091f833f60,30,35),(0x10857d73febe14c4f4f5c,30,55),(0x15177e9bb0c8c16906618,31,35),(0x19f37c60d91d2e1c433de,31,44),(0x13a13c529ab5a0b4bc69a,31,49),(0x1bf52e03bba989088704,32,33),(0x3285365241827c912e9c,32,54),(0x1826e5f3f3a7722f4ab8c,32,56),(0x1bb89ca449a082fb0080,33,33),(0x24907e7effdbef530930,33,34),(0x35254b4ae58dfe480d9d0,33,35),(0x1204f97c50d6167d0160c,33,45),(0x4619745eb3b0e789fb56,33,49),(0x297ae55294f89aae3ee38,33,51),(0x4762305f6039b03b76a8,35,38),(0x96df782ad860c4cef5e8,35,39),(0x79d12d38a8b0ee4b9084,35,40),(0xb2f6e13fa3d720dcdc2,35,41),(0xa040dc776aede244daac,38,53),(0x444acf543c8de76f41e,39,47),(0x12be9d12f74e89d763b,39,51),(0x34e94a450af56eb1bc1,39,52),(0x20c075d33c03110427ba,40,52),(0xc47d080310b9567c881,40,56),(0x28246962324bc0f58eb1,41,52),(0x2d95380733c116472293,42,53),(0x561ef701e72046c4552,42,59),(0x47b7ada335782228d26c,49,55),(0x18661cdc49df1ef1a2b1,51,56),(0x8c40ea00258d775bcbd8,55,59),(0x468dbdcaa9ba4deb559d9,57,57),(0x291b7957e5417652ae5d3,59,59)]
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
theorem conclusion : AffineWireTree.Solves t10924 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10924

namespace W113Vega13.C00.N10925
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10925
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10925.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x191a967630b671d3ee09c8,0x10012000111,[.raw 2 0x3df7fd5 29 0x13402193c053b0a381e36142c0a2304190e12121102100a0f020d5019]⟩,⟨2,0x105957947e599a32716048,0x110012000111,[.raw 2 0x35f7fd5 19 0x12e02053c052c022002190218021202110a0f]⟩,⟨2,0x34a5e93e4363584b7d6e0e,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110135020b04]⟩,⟨2,0x4222aa1bc1118bb77dcbe4,0x10011000112,[.raw 2 0x3df5fd7 8 0x134020132020b04]⟩,⟨2,0x1fe1eaf2e9148d5e934d88,0x20011000111,[.raw 2 0x3ff5fd5 27 0x13402053c05390a3305320a2c0a2204200418020f140b0a040f17]⟩,⟨2,0x77172987ae2d132567ea,0x1001010111120,[.raw 2 0x1f7755f 21 0x53c053b0538052c0420041a02180a0f0135020b04]⟩,⟨2,0x396e115d9ae5b0e8592236,0x1001010200111,[.raw 2 0x1f77fd5 33 0x13b0134013206193c0a3601280a241e230a2202210820020f1e0b1e041e033219]⟩,⟨2,0x21ecfdc13542842674776a,0x110201000011,[.raw 2 0x35fdff5 24 0x135020b04012a01290128012701261421141a461801af11]⟩,⟨2,0xaeddaf52301687e49d36e,0x10101000120,[.raw 2 0x3dddfdf 10 0x12f0201380222020306]⟩,⟨2,0x817eff34a93b29966ab98,0x1101010200110,[.raw 2 0x1777fd7 31 0x13b020a3c0536053514341932053101280a241e2304210620021a0a04231b]⟩,⟨2,0xb7cc28d332a9795686048,0x10102101100,[.raw 2 0x3ddf75f 35 0x2843c02b13a01dc3755365a2c0227052602842301902012180217500303e519013802]⟩,⟨2,0x316f3f52c6b24246c725e8,0x10201000011,[.raw 2 0x3dfdff5 15 0x13502193b01280a210c180a0b1e0b]⟩,⟨2,0x4678f1450dec3b1d8c5760,0x110201000010,[.raw 2 0x35fdff7 30 0x13c020b0402de3a042a0b2828214620018c1d01b41a01b418460e04f113]⟩,⟨2,0x31421aeb47b6ad81ba1fe8,0x1101012010011,[.raw 2 0x1777df5 35 0x1380202843c02b13a01dc3755365a2c0227052602842301902012180217500303e519]⟩,⟨2,0x4c72954766885082ccb52,0x20101000010,[.raw 2 0x3fddff7 25 0x13c0205370a320a2e052c0a2302200418020f020d140b0a15]⟩,⟨2,0x577cde2e91dd5ec59c5bc,0x10101010021,[.raw 2 0x3ddddfd 10 0x135020404013b020304]⟩,⟨2,0x4503d89bfc508dadf916a,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013902]⟩,⟨2,0x79ccb9efc59d4e04eb85c,0x111201010010,[.raw 2 0x357ddf7 23 0xa3c0a3b0536052c02210420061d0418040d1413013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10925.length) := [(0x3093e64051d65362b244e,4,40),(0x1c5821fef6e1d38c71d284,11,39),(0x595b5af5579b0ef1d3e80,11,40),(0x493578be60a5933130f1d0,13,24),(0x1aaaaced3dea7c2fa8086,13,40),(0x4d5b2a6af6070d00bbf18c,13,51),(0xfdf84490893ebabf34202,13,55),(0x963f2594619031c1c30b08,14,15),(0x7e63fb021c919ef3b5a714,14,34),(0xfaf7cd15056b59865c4a6,14,60),(0x12190507ba499b7150df14,15,24),(0x106ad6fac2251a286e56b0,15,26),(0x8ba2c6b9d34227016d30c,15,31),(0x3760737cda0c3e152a3304,15,33),(0x156946391d406f9e49e6de,15,49),(0x4af626162149bd5d133b2c,17,51),(0x12ec18b23b3a84c3a1b5f4e,17,60),(0xff89640a37ea9a19348,18,18),(0x275631a76def7bb038baa0,18,32),(0x690827ca2e979502d52e7c,19,35),(0x2e5350cbe98fc5edd045b0,20,35),(0x2b56daa9880d22cd7fefc8,20,60),(0xa64f5274e69ed4033e8b6c,21,44),(0x2c2928586cc03b60feaeea,22,52),(0x5a28eb910406643ca4e2be,22,60),(0x268ced120bc2134eaba630,24,24),(0x170ffc0b15911a7436c04c,24,38),(0x75f96f22da66f6b5d686e,24,59),(0x317b9e0ba7788c2d644210,25,50),(0xf0f187e4c2a7d696aadd0a,25,51),(0x13cd6fab0e89da95fcc6b0,25,55),(0x3cae8c76f480ebca7dc32c,26,35),(0x63c385a038b99503dbc5cc,26,51),(0x24b87513678bbb7bb1e402,26,58),(0x64d77927c1243a57a2784,27,34),(0x4ee183c1cfc91321eefdde,27,46),(0x2ae3c6442b84d935992c9e,27,52),(0x2fc4e737bbd06bfb96ca38,27,60),(0x375165db0278e6750bcc6,29,40),(0x86487abbd6e68764125364,29,60),(0x110ab0af816f7bf53ed7de,31,44),(0x70d71531a67d7b0991c120,32,32),(0x4f6c2f877c9a729cc0114,32,44),(0xf7d4a999346c426e3064dc,33,35),(0x740a175ba7ae8ccfdba67a,33,44),(0x13ab195532a1e3bb007e61c,33,51),(0x15d39f6b35bec8badf9272,33,58),(0xb120d59bf0e31452a24b84,33,60),(0x1615ce0f5dec613321e3a4,34,38),(0x347b1b44e1182fd14187a,34,39),(0xd0b62a4b8bb756013cc0c,34,42),(0x12c402781c261e359fe642,35,38),(0x180748a9add6e07278f102,35,39),(0xd7a121c6aaefe8d8b533e,35,41),(0x1a664fa2916c1f081d866,38,44),(0xaae434658ba31e267f57,38,50),(0xd80d61f15e397b77145c3,38,51),(0x980ad49377d7622ed9e,38,55),(0x8ee221e944861fc30f954,39,44),(0x49dbd345a8b73ec3e8f4e,39,51),(0x52e997a43870b51ee9c1,40,40),(0x95f8f726f772227d2a876,40,44),(0x1e156ae73968e49dae3af9,40,50),(0x89baea56a83d37be7b00a,40,57),(0x133422c0eb863965d0828,42,44),(0x436c28a75ded45f31f53c,42,52),(0xb8e05ed6f48972f2e20e7,42,60),(0x5f27f1435262e4f3d8007e,48,55),(0x123826522e6fec58665027e,51,54),(0x14295e832fe8aec4310857b,51,56),(0x19f0b59430cf9667f25722,52,52),(0x97b47420cf3a12a94f5500,55,59),(0x444b2d1a986b592dc8ea72,55,60),(0xdfa40643379d426478322,59,59)]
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
theorem conclusion : AffineWireTree.Solves t10925 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10925

namespace W113Vega13.C00.N10926
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10926
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10926.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x319fbd4d0745008aa,0x10012000111,[.raw 2 0x3df7fd5 8 0x134020136020c04]⟩,⟨2,0x2bca3101eb12f211c,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d02013801320131022308]⟩,⟨2,0x6350c2b2acf9fbea,0x10201000011,[.raw 2 0x3dfdff5 25 0x135020536041b041a0a18021202110210040f020d280b2315]⟩,⟨2,0x147d65fa786bda832,0x110201000011,[.raw 2 0x35fdff5 24 0x135020b04012a01290128012701261421141a461801af11]⟩,⟨2,0xeee1d6da816ac0c0,0x1010012001111,[.raw 2 0x1df7f55 10 0x134020c020306013902]⟩,⟨2,0x123d46695f41ed12e,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013902]⟩,⟨2,0x4119a06a305a8e08,0x110011000112,[.raw 2 0x35f5fd7 6 0x12e02013202]⟩,⟨2,0x267e08e2df6bb714,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110135020b04]⟩,⟨2,0x330b7071edbe1eeca,0x1121001000011,[.raw 2 0x177dff5 25 0x13302053b05390534053105300a220220021a0218040f0f15]⟩,⟨2,0x1fa6a286f20de01d8,0x20110111100,[.raw 2 0x3fd755f 25 0x53b05390534053105300a220220021a0218040f0f15013302]⟩,⟨2,0x9e4bbeb499f2e8ce,0x1021010111100,[.raw 2 0x1f7755f 21 0x537052c0a2302200418020f020d0a0f0135020b04]⟩,⟨2,0x158b9f335e5454fee,0x20101000011,[.raw 2 0x3fddff5 21 0x135020537052c0a2302200418020f020d140b0a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10926.length) := [(0x3eb77e79140ce21cc,11,15),(0xa92b2d7b2d0e9d158,11,33),(0xce7ab628656f8d0,11,38),(0x2a61b41dbd4338542,11,41),(0xa388023118a7c8d6,12,55),(0x42fedb9748f1d1000,13,26),(0x12177e50b3760754,13,33),(0xf6c60b80273d7f78,13,54),(0x32f6545d12171a19a,13,55),(0x1cef7cef798343088,13,59),(0x527648ec27e46b76a,14,44),(0x1d1f5c5f054bf6c28,14,47),(0xa54b67bb775774ca6,14,49),(0xf68be06b441651f8,14,53),(0x2ab4f8fbf16f999fa,14,58),(0x2139928f69ea4853c,15,26),(0x34739876557bc588,15,33),(0x478eaaf548123dd44,15,34),(0x3fab672834adecb56,15,46),(0x3f250f47a09c98056,15,49),(0x102a02e2ade17e06e,15,55),(0x145af4c2a19546f2a,15,58),(0x365f53e490152a74c,15,59),(0x71490beb0f71533cc,16,59),(0x3fff63c57036e08a8,17,44),(0x969501b978ae66fc2,17,51),(0x32a4b3f00e7fd06c,18,44),(0x1fe9e247bb3b92ce6,18,51),(0x19a1ef61e2e1e5b2a,18,53),(0x44df30f9ab355d5a,19,47),(0x3bd35b81f20973608,21,49),(0x1e1e2448e88a42d08,23,35),(0x245d231ae7d847142,24,47),(0x741cc7ae32b636a2,24,51),(0x2725fc25afa1d47f0,25,34),(0x35d45b416f78fdb04,25,35),(0x19cc1d7a16ac845cc,25,49),(0x1f43c827f8eb7411c,25,57),(0x22b5ee1402b25aba6,25,59),(0x1bfce2dff7251b77c0,26,35),(0x52338e684703c7b5c,26,47),(0x349d25a0128691cb4,26,49),(0x9aec3d5176cd4a38,27,53),(0x40d3c05f1686cd7f0,28,35),(0x242a17c0c6618e64,29,35),(0x87fa4fd7c03506474,29,53),(0x32d9a1f15615db96,29,56),(0x58e3220f5abffc56c,30,35),(0x7546b5952a72bd120,31,35),(0x20549b0fca50fbfa6,31,49),(0x3b46aa1fa655f5fe0,32,34),(0xcd30987394ac97720,32,49),(0x4b99cac177a8fbd92,32,57),(0x100470cd3cc4ce38a0,33,35),(0x56e4dda404933f066,33,49),(0xa631a3a190e79ed0,34,38),(0x1b2d1d7df1d02afa62,34,52),(0x13efb3181644633f6,35,40),(0xe05c4ae28d15621e,35,41),(0xd37fd72b7e9b4e7,38,57),(0x67f3d16c04c72b09,40,46),(0x3afaee3c537f4dea,40,52),(0x533b1fdfac2e86c3,40,57),(0x51889dd070c4211b,42,47),(0x21551e2177b41ed7,42,53),(0xa218738b79ef3ac3c,44,44),(0x2f98d2b131b7296cd,44,56),(0x80523610fb245c218,44,58),(0x128598ef649da52563,46,46),(0x528dfc7e94e259f5b,46,49),(0x6fe679cfa903598bb,48,48),(0x4c2abf45220c225c0,48,52),(0x9a52399ed1477ab2e,51,51),(0xa41cd4a1cbc3d0883,51,56),(0x162db544a9ecb4a63,51,58),(0xb61f4b6d14353cfc3,54,59),(0x1b20465e88ccb0452,55,56),(0x7cb64854b21a135e6,56,59),(0x455bd96cb39bd503a,57,57),(0x11b369dcba69b5017e,59,59)]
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
theorem conclusion : AffineWireTree.Solves t10926 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10926

namespace W113Vega13.C00.N10928
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10928.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x10f6145eecbd7758c2c8eaa4,0x110201000110,[.raw 2 0x35fdfd7 25 0x12d02053b0f380f351432052e01281e22041f041a0e182d15]⟩,⟨2,0x2a478d3a7d9dec1b5a9ce364,0x110201000011,[.raw 2 0x35fdff5 24 0x135020b04012a01290128012701261421141a461801af11]⟩,⟨2,0xf48fedf69077b39cf0774ae,0x10011000112,[.raw 2 0x3df5fd7 8 0x134020132020b04]⟩,⟨2,0x15838ddc7be83e5851f88d16,0x110011000112,[.raw 2 0x35f5fd7 6 0x12e02013202]⟩,⟨2,0x16731147e7110cb850a5306c,0x110101000021,[.raw 2 0x35ddffd 29 0x135020b040f3b193a05380f2f1423141a02191018041108100a0c3c17]⟩,⟨2,0x6244c3063bc4c9a7631db6a,0x110101000120,[.raw 2 0x35ddfdf 27 0x12d02193b0f3a05381932052c0a2414220c1a0819061804103717]⟩,⟨2,0x19910272cb6396fe51dda0a6,0x1010012000111,[.raw 2 0x1df7fd5 8 0x134020c04013602]⟩,⟨2,0x387a33775f43d9344a31b0c,0x10012001111,[.raw 2 0x3df7f55 10 0x1340203040139020c04]⟩,⟨2,0x3beb9a20a3fa59de8c112a20,0x1121001000011,[.raw 2 0x177dff5 25 0x133020a3b053a05350f34053214220420021d0a18040f1415]⟩,⟨2,0x457f37107c061485d7c0ab2,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013902]⟩,⟨2,0xc9fe9c08b39ebc452e8aa3a,0x20011000111,[.raw 2 0x3ff5fd5 27 0x13402053a053905360f330a320531052c0a2202200218060f1417]⟩,⟨2,0x27423811401be8175aa88ac8,0x20101000011,[.raw 2 0x3fddff5 21 0x135020537052c0a2302200418020f020d140b0a11]⟩,⟨2,0xa82c4a3bb21fa7cf5241adc,0x1001010111120,[.raw 2 0x1f7755f 29 0xf3b193a05380f2f1423141a02191018041108100a0c3c170135020b04]⟩,⟨2,0xc0e5100cdfc1121af8c7874,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10928.length) := [(0xa43316e342b96be1e026aa6,11,41),(0x7dd5ef87b39bb03127984fe,11,42),(0x2932377b938fedf0480e8c9e,13,44),(0x186ea8c39670e533e1c51026,13,50),(0x6605c06b65b5b6531409d2ee,14,44),(0x18b869991dd8be162e24d944,14,47),(0x1d8f3e20c100296b1ad3335a,14,51),(0x857c279eb6b1f556b71a430,15,15),(0x9e8253cabd0853967badc54,15,22),(0x1ab8e5f5959313379b414944,15,26),(0x70fb69d06517b8e803d1d2c,15,31),(0x2a12e3de0ced1d811b116ef0,15,33),(0x24cd5136af76eb1125c39440,15,34),(0x6b2cdded1fc7b429ea490bc0,15,46),(0x1a030105d4de1a89c4194dfa,15,52),(0x995fdd18bb19aa276a57f08,16,33),(0x2f57b859c15b7a32dbc6bdba,16,52),(0x2bcaecfce6c879453d2578e,16,55),(0x41434b5aecf98125520f6a2c,17,44),(0x7ad0dfe588fc51334c24240,17,47),(0x52971fa7d0cc6735addc6a20,17,51),(0x202582064788cfb1d3eca50c,17,58),(0x5e39c79420ecf32691136bc,18,18),(0x64a9d1cfe6b872737904da36,19,51),(0x24363e4842c4a5f5cac8adf4,21,58),(0x1a0e0cdcdf9ea9f36a5450a,22,47),(0x274a8e1e54d8373b8c811218,22,52),(0x19c97a3f33dd0b02a13752a6,23,58),(0x7d04fe6fd0cdb08aeb1d610,24,38),(0x2c5deb31388dd71ab6c186a,24,40),(0x1ec80af6078e3426146cf688,25,44),(0x1d682b87eeceae6bce105d9a,25,50),(0x24d55963405ed872d4347eaa,25,55),(0x2ca940cf5f872cef76898a14,25,58),(0x15765775489f2ed5ff67d9660,26,35),(0x4638c793e7a1980388b79df0,26,51),(0x66ed511ed1c51849f733ba8,26,52),(0xb491b7f7ae03d0a75ad305c,26,58),(0x476c30bfe06407ca4228d58c,26,59),(0x12e2ed72359bad5185e8bd40,27,47),(0x3879f92a537b4e9e6a1fb3b8,27,52),(0x145aa79f3ecd726333db74bc,27,53),(0x26800bc9e03d6e9f939f648e,27,58),(0x501bfa2e2a291df55355bd80,28,35),(0x49e71d2a7d2267c4d57399ec,28,53),(0x1afefe1adbac723594d37470,28,58),(0x875a5ce7599d103ea0ef6d28,28,59),(0x5b7efc74a31226787fe5578,30,32),(0x3ad52ae4d73f175758666d20,30,35),(0x116af26c2a5d4211e58b5042,30,59),(0x2295d710848f29832126bcc8,31,35),(0x127b89167ef73644c1bb1cc,32,32),(0x3488cd684e5bfa0dc2e4adce,32,49),(0x129890bb765de22e5e6eba2e,32,54),(0x6e63ec4399d86e8607c3ff62,32,57),(0x1e626c66b21fd675a900dd66,32,59),(0x832b8b25a8ac60b6e79de8c,33,33),(0xc4b4bf058b0e31196632d0ec,33,35),(0x194c474c1a8cec1925741f7e,33,53),(0x5e496849480f1ed8ce3c67d6,33,58),(0x16e5228c3861e1b5a1c0ae36,33,59),(0x1e1525c76a256d04f7224aa2,34,38),(0xd6727aeb14cd8888681a30,34,41),(0x2ddc292a97fa17e51931b72,34,42),(0x10f9550edf95cbcce549837c,35,41),(0x175f910c60c8a8256d6563a,38,53),(0x1066f9af0247a755c42305c,39,44),(0x162276d68cd84f9491b99f0,39,47),(0x34fa102cd6c6ca3aebf3f17,39,51),(0x2c181bf14d5d71e61df5a2,40,40),(0x698e025614055b30a7f0b30,40,50),(0x73f20dc1e0f9361e4efc4ec,40,53),(0x3f42ed4fab2efe90b949e03,40,57),(0xed86149c0aef60c867fd66,40,59),(0x24fb094ccfc52bb8e846a78,41,46),(0x71734433e1e04c33f7c315c7,46,46),(0xd01204cc273f07b232b8d84,55,58),(0x61891b1fdad20bf7e90f44d3,57,57)]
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
theorem conclusion : AffineWireTree.Solves t10928 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10928

namespace W113Vega13.C00.N10929
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10929
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10929.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2f55eedca000e4fb845568,0x12011000011,[.raw 2 0x3df5ff5 10 0x13002013b020b020306]⟩,⟨2,0x366ffab4a774ff78e8cac6,0x112011000011,[.raw 2 0x35f5ff5 10 0x130020b04013b020304]⟩,⟨2,0x76e6640303fc2ef9e5b22,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02013b020304]⟩,⟨2,0x31bdebcb4406f7a8c25470,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d02013801320131022308]⟩,⟨2,0x18d899f2bea32e62d90916,0x110201000011,[.raw 2 0x35fdff5 24 0x135020b04012a01290128012701261421141a461801af11]⟩,⟨2,0x1876856d3bbb63a2bb2212,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13b012e012c06013602]⟩,⟨2,0x1076fa78ba5b8ebd42f642,0x10012001111,[.raw 2 0x3df7f55 10 0x1340203040139020c04]⟩,⟨2,0x1bb81a1e511fd69f460062,0x1101010110021,[.raw 2 0x17775fd 10 0x138022204012f020304]⟩,⟨2,0x2a134c176b757c995838,0x1101011010021,[.raw 2 0x1775dfd 10 0x13802012f0222020306]⟩,⟨2,0x17ac5659ce552bbc456c6,0x10101001120,[.raw 2 0x3dddf5f 10 0x12f0203040138022204]⟩,⟨2,0x51b648823ea3c244f0ea4,0x1101201110001,[.raw 2 0x177d5fd 33 0x3c23b323932381935323303a92e0c290328642464220a1902c01206eb19013102]⟩,⟨2,0x13a748dd576990265da2f2,0x20101000011,[.raw 2 0x3fddff5 21 0x135020537052c0a2302200418020f020d140b0a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10929.length) := [(0x4eb51cdeb2aec46130bd4,11,39),(0x1b508537cc9dfd6b608cd0,12,17),(0x30c064c5042258cee2dc0,13,15),(0x1fd1a3b592928d6829ceac,13,26),(0xab94b896f878bf45bcc18,13,33),(0xaf25c7933a5858536bdeb0,13,34),(0x233467ab62e50c746c7cd4,13,44),(0x33ded7335b35300641f4fe,13,52),(0x62c93dfcbd92f0b72088c,14,15),(0x94deb687e1a14fb6e2244,15,15),(0x9c9b50abdd3df6eec0bf4,15,25),(0x2000ee83b53abcd235f860,15,26),(0x11780f75ab32f868ae7b88,15,27),(0x3a9831a3fcba7aef368dc,15,40),(0x123b6c9c32d203de9c028,15,41),(0xb43491565f116c728bfd56,15,46),(0x21ca39fabae7e3eb0d5524,15,52),(0x1820a6806d03d503819518,16,32),(0x30f39305e0e7e58bfc49e,16,45),(0xb629c83813b2434aa529c,17,17),(0x1a4faedb8712b478773598,18,18),(0x9d0bd2b9945aaab544c94,18,32),(0x94071fbd6f5dee98fa916,18,58),(0x1950becdc903e810deffd8,21,44),(0x2b5c6e38766164819bc4e0,22,46),(0x3457045fae86a8a29e8774,22,49),(0x95d5fae6472e2a3d25c9e6,22,52),(0xb319437901ac3d84ae53a,23,53),(0x551a2c8986d956203d8f78,24,24),(0x1bd90a63bc5c9f119c38b8,24,59),(0x359a9591f2c0c64df811dc,25,35),(0x170ead95794fda050fe964,25,44),(0x573b44948de34b60246066,25,50),(0x6e1a07f8dc6ea496972b88,25,51),(0x41d6a712f528c2e4cf3e8c,25,58),(0x238645efd8c75b2ebe40fc,25,59),(0x1265266af0131a6eae51610,26,35),(0x2fc43f58522980922990a4,26,44),(0x23e2d925f42a550a6013f4,26,46),(0x133e46b179b3780c10db50,26,58),(0x14695a20f0be389120df2a,28,58),(0xc8c2ac42f48010928109ec,29,46),(0xb7875bb6ba63aeac753d0,29,52),(0x475468812d410f1dc6c76,29,53),(0x4b3d1b8813006cb4ecec5c,30,35),(0x16370b79c175f129271144,30,58),(0x74c00dabbaf4ee09609042,31,44),(0xa240523b4a5feaa026c,31,59),(0x46f34e0bf2ceda228ba1d0,32,56),(0x4865d92bdf32960fe1090,33,33),(0x3eda37a158b6cacddfc87c,33,51),(0x3b8ab25afcff4de4ebeb80,33,53),(0x1ecf20e5a71a3f481f7ad8,33,56),(0x40f7a4fb16e2dc9e5210a,33,58),(0x5deac3d6f6dee7a2debb4,34,38),(0x905fb976385363e82fe66,34,40),(0xbeaabdd6f8b647e714a6e,34,41),(0xc9941aff62ac40c080d58,35,40),(0x20bb32ecb46bcfc9bb0ee,35,41),(0x75da134b298c70059b846,38,44),(0x14ee3a0c3fa6ace611b3e1,38,53),(0x63509121d1e6a8c06c1fa,39,51),(0x37cba3ffb9086ea07cfa7,39,59),(0x3e11b7257d3e41c5aa16,40,40),(0x71b183ee72b112a1fb45b,40,44),(0x55d48a4c57647b689a281,40,52),(0x8ebce124cd6ae58fe1349,40,53),(0xc07035fafa26ee4890934,40,58),(0x1ff89caf5596afce6effe,40,59),(0x78a5369a5e931ba079206,41,52),(0x129f6bb96ca8999ed1fa0,41,53),(0xffe3bddf86a9a57eecba,41,58),(0x1a724ad836213bbba0d09,41,59),(0x8fd823505e2d13d90bded,42,53),(0x3b834a9df94a0180b90c55,47,47),(0x2f0a61adb4887259d9b376,49,55),(0x556b0128a713d9e41bcf93,50,56),(0xd64016ff58f668b96c8b5f,51,56),(0xd66b0f3c3d545b4234898,55,56),(0x76e0220c1ebc5e55d83056,56,59)]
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
theorem conclusion : AffineWireTree.Solves t10929 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10929

namespace W113Vega13.C00.N10930
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10930
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10930.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1c8dc0bfae87dc3fa,0x110201000110,[.raw 2 0x35fdfd7 8 0x12d020132020704]⟩,⟨2,0x27fd03ebf1f8d3e10,0x10012000111,[.raw 2 0x3df7fd5 8 0x134020136020c04]⟩,⟨2,0x138f6e1929a7790a0,0x21011000011,[.raw 2 0x3f75ff5 12 0x130020138020c020b020408]⟩,⟨2,0x5471e81991ff3b1c,0x121011000011,[.raw 2 0x3775ff5 12 0x130020b040138020c020406]⟩,⟨2,0xc7efb05d89b0e782,0x1121011000011,[.raw 2 0x1775ff5 10 0x12b020b040138020404]⟩,⟨2,0x11ab65294e7ff2d34,0x20110101100,[.raw 2 0x3fd775f 10 0x1380207040133020404]⟩,⟨2,0x1ea646bcba4838b22,0x10100201100,[.raw 2 0x3ddff5f 29 0x138021936192e012a0a1e141a2a190a130a120a0f140d01a00b019b17]⟩,⟨2,0x95db70e1ad85752c,0x110100201100,[.raw 2 0x35dff5f 24 0x138020b04012a01290128012701261421141a461901af11]⟩,⟨2,0x2cd08f76f3fc2927c,0x110201000011,[.raw 2 0x35fdff5 24 0x135020b04012a01290128012701261421141a461801af11]⟩,⟨2,0x58ccc85a3bf00d94,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af110138020b04]⟩,⟨2,0xddf65861e44973e,0x1021011010011,[.raw 2 0x1f75df5 27 0x53405321e2f052c012802200a1a02190218100d28150138020b04]⟩,⟨2,0xc1dad3a6f8e8624a,0x10011000112,[.raw 2 0x3df5fd7 8 0x134020132020b04]⟩,⟨2,0x178f6cfbc8087d43e,0x20110111100,[.raw 2 0x3fd755f 10 0x1380207020406013302]⟩,⟨2,0x64afab31e1711034,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110135020b04]⟩,⟨2,0x95f66313242bdbae,0x10201000011,[.raw 2 0x3dfdff5 25 0x135020536041b041a0a18021202110210040f020d280b2315]⟩,⟨2,0x3f41276621e5599c,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1340222020c06013602]⟩,⟨2,0xc306abed8c2fc85c,0x20101000011,[.raw 2 0x3fddff5 21 0x135020537052c0a2302200418020f020d140b0a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10930.length) := [(0x7ea583e39e051e8,3,16),(0xd70e7d48ba94a0a3c,3,19),(0xa91bffa06d1093890,3,33),(0x4ada9a4d22b70c14,11,38),(0x954e6e4607ebb8e6,11,42),(0x357a92317866ee68,13,17),(0x18dba422edfa47154,13,18),(0x246b89e2562fe9a50,13,33),(0x30b55159b3c8fb236,13,44),(0x410d357d48ad7ab60,14,44),(0x3cd982cb254bfacec,14,49),(0xc9ec330c02747c20,15,15),(0x31bc2e233eb741aac,15,46),(0x4dd3d242b22c3a5d8,15,56),(0x100cc936fc165c09c,16,33),(0x1a1b5b5622ad0562,17,44),(0x5c29bda3e6a95e1ce,17,51),(0x78589b42a45e2e38,18,25),(0x138a45f79ff4bef7c,18,51),(0x54ba7b4f173bc78e0,18,53),(0x2e9c3f850d87e7dc8,18,54),(0x2ca670be4fe020be8,19,35),(0x4350bb63930deb822,19,45),(0x183604485ca76da4e,22,49),(0x316a752dc8e577d34,23,35),(0xc1f8aa454a3450a8,24,24),(0x50a58e1afbaf6bf0,24,38),(0x357a9b28a29dcc87c,24,48),(0x35500af442283b83c,24,56),(0x50e00ad69c72fcb7c,25,35),(0x42721f447d865e1c,25,47),(0x561fb39633acb956,25,53),(0x86055ca794f2b79b4,26,35),(0x3e6f257b4948a5020,26,36),(0x98f736e1a8cef1e,26,39),(0x1cfe498a972ab3bf4,26,45),(0x140b56e46c23e30d2,26,46),(0x162b131f345a1ff98,26,47),(0x47ff368e3cb0bbb18,27,46),(0x14ca3c20444a53556,27,52),(0x3625a1658f50708,29,38),(0x1b698c8ff7348337a,29,52),(0x356cc99ea76b56320,30,35),(0x2bef6290fc493c2b8,30,56),(0x359ce6429d4d8af44,31,34),(0xc0c410428c9d38b74,31,35),(0x5ce52a762328b0c9c,31,44),(0xe0909702928d2500,31,51),(0x36e2f71252cca030,32,32),(0x20a7b0ed5c15f6c70,32,33),(0x49c81358414068e8a,32,49),(0x1dc1dd73290dbbb96,32,56),(0x39c7bf087e9337ca0,33,35),(0x4b67b67277e8a88a4,33,36),(0x815eb3078110bc12,33,44),(0xe4be5827873a0b2e,33,45),(0x8d9c84a34abb11dc,33,51),(0x3bfc74863daecb6d2,33,53),(0x123206e579d70d7146,34,52),(0x371ad3bcc619ff2a,38,44),(0x1cd6d3314a812a1c,38,56),(0x1a15ce0307f2a4f6,39,47),(0x32f76158bf63779f,39,51),(0x7f681d38aabef216,40,50),(0x6359020e5534bf36,40,56),(0x133e10d22e622beb,41,56),(0x1c462f68c80a4e855,44,44),(0x47820422e63598ae2,45,45),(0x17b7a0e4a48d77ffc,46,46),(0x2d9525abd8372c6a7,47,47),(0x8650d2ca731005b98,48,55),(0x74869ecca1d3c3a74,49,55),(0x71dbc98a8ff86b4e3,51,53),(0x31669e89752f8b65f,53,53),(0x6148c6d35eb748f4e,54,54)]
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
theorem conclusion : AffineWireTree.Solves t10930 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10930

namespace W113Vega13.C00.N10931
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10931
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10931.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x100cf1416b26969fed44c,0x10012000111,[.raw 2 0x3df7fd5 37 0x1340202933701c8360196333232642f01af2c0327022632201e1d4619321201a01105d51b]⟩,⟨2,0x7d51ef569a1128a7a52e0,0x11021000011,[.raw 2 0x3d7dff5 8 0x130020137020204]⟩,⟨2,0x42af4c3859f0f6722c2f2,0x110021000111,[.raw 2 0x35fdfd5 32 0x12e0237371e360a3505330530192f2d2c012814231422081d0a192c1801821b]⟩,⟨2,0x50e2ab8565a6c1fe660ea,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110135020b04]⟩,⟨2,0x8fdce3c0fded2e49292ba,0x110201000011,[.raw 2 0x35fdff5 24 0x135020b04012a01290128012701261421141a461801af11]⟩,⟨2,0x787d676c362de6ba1d00,0x110101000120,[.raw 2 0x35ddfdf 28 0x12d02323719361435372c282302210a1d041c2c1a10190410018c17]⟩,⟨2,0x1be567172b1cd32a39df4,0x1010012000111,[.raw 2 0x1df7fd5 8 0x134020c04013602]⟩,⟨2,0xc0cd2ba7d48222d691ee,0x1001010111021,[.raw 2 0x1f7757d 28 0x323719361435372c282302210a1d041c2c1a10190410018c17012d02]⟩,⟨2,0x1879bdea29b3253e05ecc,0x1001210111001,[.raw 2 0x1f7757d 23 0x14370a350534193205300128061b0a1a06183213012d02]⟩,⟨2,0x295fd224f839d5ca6e8a,0x1121001000011,[.raw 2 0x177dff5 19 0x1330205370a34052c0a220420021d04180a0f]⟩,⟨2,0x1041e7133adca4dbc4d5e,0x11201000011,[.raw 2 0x3d7dff5 12 0x1320130012d060137020204]⟩,⟨2,0x9a68b267739f0babef88,0x110211000010,[.raw 2 0x35f5ff7 12 0x1370130012d060132020204]⟩,⟨2,0x131c5e09e6e3319f38de2,0x1101010111021,[.raw 2 0x177757d 23 0xa370536052e0a2c0a23021d061a0213140b1413012f02]⟩,⟨2,0x12959f17dcbc811c877ae,0x10201000011,[.raw 2 0x3dfdff5 29 0x1350205370a36021d041b061a0c18021202110210060f040e280b2d19]⟩,⟨2,0x178b866003befb681ba94,0x112111100,[.raw 2 0x3fd755f 21 0xa370a361434052f0220021a041802120f11013302]⟩,⟨2,0x2c72573bf3ff3ffab928,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1340222020c06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10931.length) := [(0x27b8e3fae57ca6c815d0c,13,18),(0x28594afc24753ebfb7f38,13,26),(0x171b343ee345202f53c7e,13,33),(0x36e1eb9c853eaf5dc0456,13,50),(0xb73dd97e1508c3bf7fb0,14,14),(0x3b67ca616cc08da4671fa,14,44),(0x43cac3343bcc665b9b7c4,15,15),(0xb2ba598b5570b29d4304,15,16),(0x68af00335dd9066b9b2a,15,33),(0x77d35e70321897eb8f574,15,44),(0x86db0306ca601e889e2e,15,55),(0xb3377496f833c384771e,16,44),(0x4d2fcc28ec0b9e625ef14,17,44),(0x1d14597a49673e97b965a,17,47),(0x2931bde9361f64d82981c,18,29),(0x3b1fa7aca5e7fca6f71e,18,40),(0x2357423ad9202ac8d3d90,19,29),(0x7c064013294cc58e0c220,21,35),(0x2ee51c8a366a3d37de006,21,44),(0x5ed448cc0050af1e84fa6,21,47),(0xdbc0bede466f31fb05510,22,52),(0x1680e6674591e755c8cdca,22,55),(0x1448beca0a67fa54f639b0,23,35),(0x74c9e7f5faa894e494208,23,44),(0x30d6e73b3b1676a136db0,23,48),(0x142bbf8df20c2459cd25e,23,51),(0x912396b18ae43672393ea,23,53),(0x9ecabf29526d8d6d95fa8,24,24),(0xdee33d98c7481327b5b4,24,38),(0x6e29eeca7124302051f2,24,40),(0x14fb27a2f22892ccbc3c8,24,55),(0x83658fba3c59874a9e94,25,29),(0x43cac3343bcc665b9b7c4,25,32),(0xb449ed792cd186d1a53e6,25,44),(0x48f18dc27a35e780112fe,25,48),(0x484137cc0f2fdf0b466c,25,50),(0xad06735c4607a3ffa1788,25,51),(0x1360beba7b37976a24c95c,26,35),(0x136c7333b1515f5c5e864,26,44),(0x99ecb635ff09916cd248c,26,51),(0x2b34dd60c4e5319bd694c,27,35),(0x39b9248abf8a4334f6f14,27,45),(0x494f3c50317313565442e,27,46),(0xab1b09f16044427debcc8,28,35),(0x149fcd1e8bcd5d4f94958,28,53),(0x67cd528297463d9bbe4cc,28,55),(0x2fb28a4b11cb9e1c78b0,29,33),(0x83fba3426f4c8c3f263f8,29,53),(0x4ac9eb45d1e788259c20,30,32),(0x1a0a324ccf1459f721804,31,34),(0x105fe33b2130ea14187d4,31,44),(0x5cd9b500078d2da315652,31,46),(0x21fc6c3dd8d975c5add3a,31,49),(0x5bc0f5fdfdfeafba2ab12,32,33),(0x19238dc5eb93d2c640a30,32,54),(0x2a5136e100bf3645f8290,33,33),(0x377a2700a1fd7f7f70b8e6,33,35),(0xe4691eea19a761806ba8b,33,44),(0x7309c25669b50de2b9a56,33,45),(0x1216e4e29791cd76b4866c,33,51),(0x16ea1a10fa0fb9639b7024,33,53),(0xfdb2356a0f13311664e79,33,55),(0xd2b411fc857fc0c30720,35,38),(0x2a28a150014a301229668,35,39),(0x2f7d271cbce58d09b1110,35,41),(0x14834637b762e606553ea,38,51),(0x43d6c2d0e8b70ae0fa0d,38,53),(0xfc0377dab3c043c94f0,39,44),(0x7d33255568a4b824bd5f,39,47),(0x1d2974b7817ce2ef2c90,39,48),(0x9ba7e913eca32582f37f,39,52),(0xe88e4dfba2c867c6d02f,40,52),(0x34423c59bf48aba5029d,41,51),(0x8adaea9f809cea951f3f,42,51),(0x9389150c71d6c8ab2e680,48,48),(0x954d42d2104aa35dca82a,54,54)]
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
theorem conclusion : AffineWireTree.Solves t10931 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10931

namespace W113Vega13.C00.N10933
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10933
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10933.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1bace513b4de320c4b0,0x110201000110,[.raw 2 0x35fdfd7 8 0x12d020132020704]⟩,⟨2,0x436396f1828666ab50,0x110101000210,[.raw 2 0x35ddff7 10 0x12d0201350132012e06]⟩,⟨2,0x997e79ab994089120,0x110201000111,[.raw 2 0x35fdfd5 16 0x132012e012d06013501340130022408]⟩,⟨2,0x2963c21a53fbe6acd0,0x10201000111,[.raw 2 0x3dfdfd5 12 0x132012f012e060134020704]⟩,⟨2,0x653b2091a29a46510a,0x110101000211,[.raw 2 0x35ddff5 10 0x132012e012d06013502]⟩,⟨2,0xc3ae42fde5764bd708,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e0201350132012d06]⟩,⟨2,0x673d0c498849d5320,0x110021000111,[.raw 2 0x35fdfd5 12 0x12e02013501340130022408]⟩,⟨2,0x9f2f6792dc453d263a,0x1001010111200,[.raw 2 0x1f7757f 10 0x135020132012e012d06]⟩,⟨2,0x820c1c9131a603adf4,0x1002010111100,[.raw 2 0x1ff755f 12 0x1350201320130012d020b08]⟩,⟨2,0xad812ece20d1a85cf8,0x11021000011,[.raw 2 0x3d7dff5 10 0x1300201350224020b06]⟩,⟨2,0x114c224273925b0d62a,0x12011000011,[.raw 2 0x3df5ff5 8 0x130020134020204]⟩,⟨2,0xcc370a6a3329d8f2e4,0x112011000011,[.raw 2 0x35f5ff5 12 0x130020b0401350132012d06]⟩,⟨2,0x2fcc7fe79d4ad16ab4,0x1000210111100,[.raw 2 0x1ff755f 14 0x13502240401320130012d020b08]⟩,⟨2,0x8601f5b6ffa55e02b8,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1350224040130020b04]⟩,⟨2,0x4e338fcf6eb0769d18,0x1100120111100,[.raw 2 0x17df55f 10 0x1350224020b06013002]⟩,⟨2,0x8f602c1e19cd207884,0x1001010111201,[.raw 2 0x1f7757d 10 0x1350132012e06012d02]⟩,⟨2,0x668b3cd4475ccd288,0x1001210111000,[.raw 2 0x1f7757f 16 0x135013401300224080132012e012d06]⟩,⟨2,0x7fc121ee8b122d55c,0x2000110111100,[.raw 2 0x3fd755f 8 0x135022404013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10933.length) := [(0x55b57d06cafd35f4308,3,33),(0x16d7e68e36a10a383412,3,47),(0x49d951cc6a021a0af4,13,13),(0x35fcc006575d9a36c0,13,32),(0x14e95fa45802fdd23cc,13,33),(0x966bea9727c4089f8a8,13,35),(0x10b99087a9a675901ee,13,44),(0x35b9672d18fb9e16a22,14,44),(0x13288be9e56b96c3d96,14,52),(0x4b202f6c0a5eda8493c,15,36),(0x24502be5ba2e6ff0e1e,15,44),(0x10a846ea6512175ac3a,15,52),(0x1ce5cb2f5eee082fac4,16,35),(0xc067d7149aca3be98e,16,44),(0x560f033a3e514ddfaa,16,46),(0x2a7510eacbdc0a60d4,17,49),(0x561373ed8b5acaaa228,17,52),(0x1713e98fe120a8236c4,18,34),(0x1a4421c0b17ee51c27c,18,46),(0x2d13f86796f11090acc,22,36),(0x2c0bf939e6d4b0e85c2,22,46),(0xf1f62e8a903310ed58,24,24),(0xca1af731378e486c43c,24,34),(0x22cd8e5d407ca36cd4,24,36),(0xd1c7aeff5b441f3ef0,25,32),(0x10defc01fb4d40311c0,25,34),(0x2fcf3d3a045bba5d670,25,35),(0x28a72f838700e29132e,25,44),(0x6dc6142221eb3e8754a,25,47),(0x296101e845440d75430,25,50),(0x49fde4b0ca2be9dc390,25,51),(0x33269936c13facc6a44,25,52),(0x2588a9a010204e8b84,26,26),(0x14cc3706ebc51571126,26,44),(0x168bd2f93cd5564f264,26,52),(0x25c57216977d9e1634c,26,53),(0xef3aaad71f860276e4,27,36),(0x1e4cb4cdd617b77a750,28,36),(0x7396de4361710f0de68,30,35),(0x1e8f96f3335c9b2b1fc,30,51),(0xbcb4ce3386300389c6,31,45),(0x953df87d334983ce38,31,46),(0x41f661e104d460a294,31,51),(0x518d353dfaf63abf9f0,32,35),(0x4259ebfd9c80cd0bc6e,32,44),(0x191e324c81289dc73ce,32,47),(0x18d63c5747b1c775542,32,52),(0x4cf51b8492c091f140,33,33),(0xd2e94cfd029ff3fc390,33,35),(0xd9460085f802b5866cc,33,36),(0x1b2d10c7f1a8d2aa7e8,33,51),(0x25c7160e8988f7023da,33,52),(0x30d3f048e84c07d894,34,42),(0x8e597958a6aa7c1c994,34,46),(0x376df287b60f55c7ba,35,39),(0x5bcd5183445e178826,35,41),(0xc4addbd8f6d3d19af6,36,38),(0x245dd62ba4466d244e,36,40),(0x1111425e61e32636b6,36,42),(0xb12fa966907c34aaa,38,52),(0x1934795d87520b5227,39,44),(0xd8b7305b965c706ba,39,47),(0x4fd2652392dbc129b,39,49),(0x1b8f340f3f38ee313,40,40),(0x20a172b7308d0dfbc6,40,47),(0x721c5e96571cbffd2d,40,48),(0x62aae58fd2bbca597a,40,50),(0x5ed87f447097ec9b7e,42,46),(0xbdc5e35d30a17c7fe5f,45,45),(0x6b59ae8e0e6e610d3f1,46,50),(0x1d888b5723e411ac1d8,47,47),(0x1ddd90a17705adea13,47,49),(0x981c370147a0e06acb,48,51),(0x255b390a4b42493d17c,49,49)]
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
theorem conclusion : AffineWireTree.Solves t10933 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10933

namespace W113Vega13.C00.N10934
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10934
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10934.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x628c7,0x12011000011,[.raw 2 0x3df5ff5 8 0x130020134020204]⟩,⟨2,0x46603,0x110201000110,[.raw 2 0x35fdfd7 8 0x12d020132020704]⟩,⟨2,87009,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,30994,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013402]⟩,⟨2,36189,0x12011000111,[.raw 2 0x3df5fd5 8 0x130020204013402]⟩,⟨2,0x1f5c6,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,5614,0x1001210111001,[.raw 2 0x1f7757d 8 0x132020704012d02]⟩,⟨2,19826,0x1101210111000,[.raw 2 0x177757f 12 0x1340207040132012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10934.length) := [(33243,0,0),(67145,0,1),(67099,0,2),(66624,0,3),(67116,0,4),(66564,0,5),(66929,0,6),(67481,0,7),(66543,0,8),(67578,0,9),(66775,0,10),(66780,0,11),(66576,0,12),(0x35233,0,44),(33476,1,1),(67019,1,2),(66936,1,3),(66796,1,4),(66924,1,5),(66884,1,6),(67055,1,7),(66921,1,8),(66623,1,9),(67001,1,10),(66970,1,11),(66890,1,12),(33518,2,2),(66896,2,3),(66838,2,4),(66848,2,5),(66889,2,6),(67108,2,7),(66871,2,8),(66702,2,9),(66972,2,10),(66956,2,11),(0x167042,2,12),(0x1650e7,2,36),(64294,2,46),(0x19049e,2,52),(33418,3,3),(67022,3,4),(66838,3,5),(66942,3,6),(66931,3,7),(66845,3,8),(67285,3,9),(66828,3,10),(66834,3,11),(66847,3,12),(0x60c64,3,15),(0x69c3d,3,33),(0x110f4f,3,35),(0x329a3a,3,51),(33447,4,4),(67064,4,5),(66897,4,6),(66700,4,7),(67065,4,8),(66696,4,9),(66958,4,10),(0x677f0,4,11),(67080,4,12),(0x1c6023,4,35),(3748,4,39),(82224,4,40),(0xc537f,4,44),(0x24a263,4,46),(0x7d5e2,4,48),(33421,5,5),(66960,5,6),(66880,5,7),(66846,5,8),(67361,5,9),(66805,5,10),(66824,5,11),(66861,5,12),(33457,6,6),(66810,6,7),(66960,6,8),(66881,6,9),(66917,6,10),(66930,6,11),(66970,6,12),(33641,7,7),(66879,7,8),(66329,7,9),(67086,7,10),(67018,7,11),(66854,7,12),(33426,8,8),(67360,8,9),(66797,8,10),(66820,8,11),(66865,8,12),(33031,9,9),(67097,9,10),(67106,9,11),(67366,9,12),(33437,10,10),(66880,10,11),(66809,10,12),(33435,11,11),(66835,11,12),(33432,12,12),(52863,12,26),(54942,12,33),(32274,13,13),(56994,13,32),(0x8ec81,13,47),(33372,13,51),(29985,14,52),(26101,15,18),(0x3dc42,15,24),(0x80855,15,44),(0x7368f,15,46),(0x2961e,15,48),(0x239d2,15,52),(0x20ceb,17,35),(68170,23,35),(0x3fe94,24,35),(88227,24,52),(0x3d28e,25,32),(0x1aea13,25,34),(0x1441ff,25,51),(0x1eb6e,26,46),(0x4313b,26,52),(75694,29,35),(68690,29,36),(2461,29,47),(35397,29,49),(38876,29,53),(0x141c26,32,35),(0xfe4a8,32,36),(55668,32,44),(0x12ff88,32,53),(0x8132e,33,35),(2040,33,40),(0x29320,33,46),(0x5485a,33,47),(19398,33,51),(0x24bd5,33,53),(0x4c6cf,34,44),(0x6e1887,34,46),(0x14ceb8,34,49),(75458,35,38),(15136,35,39),(0x2c476a,35,44),(0x336a14,35,47),(0xf4d7f,35,52),(0xf48b7,36,44),(0x3698b,36,50),(56584,40,44),(29574,40,50),(0xec37d,44,46),(0xe760f,44,47),(0xe7e61,44,48),(0x10f3bb,45,52),(0xc9d74,46,46),(0xed41c,46,49),(0x1b33be,46,51),(0x8f958,46,52),(0xa708f,47,47),(0xf7cb8,47,49),(0x22380,47,53),(0x90a0c,49,51),(0x14edd6,51,53),(0xf2f94,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x298f2,![1,-4,-2,-2,-1,1,0,2,1,1,2,-2,-1]),(99931,![1,1,-2,1,4,-1,2,0,-1,-1,1,-2,-1]),(449,![31,-8,-4,13,-12,15,-3,-15,15,-40,9,8,15]),(61,![21,16,20,-8,-9,-14,-5,40,-14,-18,7,3,-16])]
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
theorem conclusion : AffineWireTree.Solves t10934 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10934

namespace W113Vega13.C00.N10936
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10936
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10936.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x4e002,0x110201000110,[.raw 2 0x35fdfd7 27 0x12d020a3419331932192c01280a24061b081906180213140b3c17]⟩,⟨2,0x31a43,0x1000120111100,[.raw 2 0x1fdf55f 10 0x133020c040130020b04]⟩,⟨2,0x339c2,0x11021000011,[.raw 2 0x3d7dff5 10 0x130020133020c020b06]⟩,⟨2,0x1a6d5,0x111021000011,[.raw 2 0x357dff5 10 0x130020b040133020c04]⟩,⟨2,78321,0x110011000112,[.raw 2 0x35f5fd7 6 0x12e02013202]⟩,⟨2,63290,0x1001210111001,[.raw 2 0x1f7757d 27 0xa3419331932192c01280a24061b081906180213140b3c17012d02]⟩,⟨2,15927,0x1000210111100,[.raw 2 0x1ff755f 14 0x133020c0401320130012d020b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10936.length) := [(9433,0,0),(19177,0,1),(19226,0,2),(18824,0,3),(19269,0,4),(18947,0,5),(18558,0,6),(18970,0,7),(18925,0,8),(18656,0,9),(18993,0,10),(18807,0,11),(19061,0,12),(9472,1,1),(19365,1,2),(18697,1,3),(19094,1,4),(19055,1,5),(18649,1,6),(18965,1,7),(19123,1,8),(18876,1,9),(18674,1,10),(18776,1,11),(18924,1,12),(0x58caee,1,35),(0x2fb2c4,1,47),(9948,2,2),(18382,2,3),(19467,2,4),(18906,2,5),(18034,2,6),(19284,2,7),(18966,2,8),(18437,2,9),(18831,2,10),(18682,2,11),(19121,2,12),(0x99edf,2,44),(82117,2,52),(9602,3,3),(18768,3,4),(18991,3,5),(19517,3,6),(18669,3,7),(18985,3,8),(19222,3,9),(19001,3,10),(19113,3,11),(18827,3,12),(0x1ac69,3,17),(0x18a8ad,3,29),(0x253011,3,35),(0x1f71b,3,45),(0x187f8c,3,47),(9268,4,4),(18894,4,5),(18637,4,6),(19371,4,7),(18864,4,8),(18891,4,9),(18782,4,10),(18891,4,11),(18826,4,12),(0x95acb,4,47),(0x2dcdc,4,52),(9422,5,5),(18880,5,6),(19082,5,7),(18823,5,8),(18891,5,9),(19091,5,10),(18998,5,11),(18980,5,12),(9864,6,6),(18736,6,7),(18861,6,8),(19373,6,9),(19239,6,10),(19240,6,11),(18905,6,12),(0x243867,6,44),(9402,7,7),(19109,7,8),(18694,7,9),(18789,7,10),(18825,7,11),(19003,7,12),(9406,8,8),(18899,8,9),(19080,8,10),(18977,8,11),(18997,8,12),(9549,9,9),(19173,9,10),(19113,9,11),(18908,9,12),(9378,10,10),(18956,10,11),(18852,10,12),(9502,11,11),(18939,11,12),(0xe99f5,11,17),(0x166c14,11,26),(0x39d7e,11,33),(0x3060ab,11,45),(0x15daf2,11,47),(0x23d272,11,52),(9436,12,12),(86938,12,26),(0xbc756,12,29),(0x342a13,12,44),(0x2beb88,12,50),(0x3d593,12,51),(47447,13,18),(0xeeb5a,13,35),(0x7e0ad,13,36),(52349,13,47),(76747,13,50),(80166,13,52),(0x7fbae,14,34),(0x905c9,14,35),(0x8b2c1,14,36),(46784,15,51),(0x57cd1,15,52),(0x3aa08,16,35),(0x25b54,17,35),(0x2a5b2,17,44),(95023,18,18),(0x1ee9b,18,29),(40869,18,33),(0xc1f9e,18,35),(0x52825,18,48),(13273,22,35),(0x4b1ae,23,44),(0x3487f,24,50),(0x56fc4,24,51),(0x321e3,24,52),(62102,25,32),(0x2ce15,25,44),(90184,26,44),(0x81e74,26,45),(0x576bc,29,36),(207,29,40),(45507,29,46),(0x11470c,32,35),(0x26ef7f,32,36),(0x302c2,32,44),(0x59f70,33,35),(32495,33,36),(0x21ff3,33,45),(0xcff97,34,46),(0x2384a4,34,51),(0xf1fe7,34,52),(50282,35,39),(0xce993,35,43),(0x7e7d2,35,44),(14021,38,50),(22992,38,51),(10782,40,48),(0x9cc37,44,46),(0x150006,44,51),(0x200d2f,44,52),(0xd4a07,45,45),(0x73c3b,46,48),(0xb388d,46,50),(0x7cc1e,47,49),(3723,48,48),(0x1a7c91,50,51),(0x9ca94,51,52),(58244,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1229,![26,-15,15,-4,-40,7,7,12,7,16,-23,0,-16]),(16049,![2,-4,-3,-4,-1,1,0,2,1,-4,3,-1,3]),(961,![12,14,40,-21,13,1,-36,14,1,-19,-9,-12,5]),(3652,![1,-23,4,-14,30,27,14,-40,27,-2,-30,-11,-3])]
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
theorem conclusion : AffineWireTree.Solves t10936 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10936

namespace W113Vega13.C00.N10937
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10937
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10937.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x5c3e6b0,0x1001210111001,[.raw 2 0x1f7757d 27 0x19332332142e192c01280a24021b04190a180613140b3c17012d02]⟩,⟨2,0x10698365,0x110201000110,[.raw 2 0x35fdfd7 27 0x12d0219332332142e192c01280a24021b04190a180613140b3c17]⟩,⟨2,0xc6333e5,0x11021000011,[.raw 2 0x3d7dff5 10 0x130020133020c020b06]⟩,⟨2,0x3d9c462,0x111021000011,[.raw 2 0x357dff5 10 0x130020b040133020c04]⟩,⟨2,0xbc5ecff,0x1000120111100,[.raw 2 0x1fdf55f 10 0x133020c040130020b04]⟩,⟨2,0x5a980ec,0x110021000111,[.raw 2 0x35fdfd5 14 0x12e02013401330132020c020b0a]⟩,⟨2,0x782c11,0x1001210111000,[.raw 2 0x1f7757f 18 0x13401330132020c020b0a0132012e012d06]⟩,⟨2,0x190fe46,0x110011000112,[.raw 2 0x35f5fd7 6 0x12e02013202]⟩,⟨2,0x860b9e,0x12011000010,[.raw 2 0x3df5ff7 10 0x134020132020b020206]⟩,⟨2,0x131c3c3,0x112011000010,[.raw 2 0x35f5ff7 10 0x134020b040132020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10937.length) := [(0x60c94,0,0),(0xc1e37,0,1),(0xc1ccd,0,2),(0xc1cf6,0,3),(0xc1f56,0,4),(0xc1ae3,0,5),(0xc1ab9,0,6),(0xc1a27,0,7),(0xc1afd,0,8),(0xc1bda,0,9),(0xc1cc0,0,10),(0xc1beb,0,11),(0xc1d6d,0,12),(0x4c3f38ad,0,50),(0x60caf,1,1),(0xc1b11,1,2),(0xc1ab8,1,3),(0xc18a9,1,4),(0xc1cb1,1,5),(0xc1c9c,1,6),(0xc1d9f,1,7),(0xc1caa,1,8),(0xc1bd5,1,9),(0xc1acf,1,10),(0xc1bae,1,11),(0xc1a79,1,12),(0xbb23c356,1,35),(0xe375283d,1,47),(0x60c5e,2,2),(0xc1ca5,2,3),(0xc1b05,2,4),(0xc1b76,2,5),(0xc1f96,2,6),(0xc1a5d,2,7),(0xc1b79,2,8),(0xc1b9f,2,9),(0xc1cf2,2,10),(0x10763ba78,2,11),(0xc1a83,2,12),(0x9c0f43f9,2,36),(0x60d39,3,3),(0xc1a68,3,4),(0xc1c8c,3,5),(0xc1a69,3,6),(0xc1dc0,3,7),(0xc1c7d,3,8),(0xc1b88,3,9),(0xc1b09,3,10),(0xf34602fd,3,11),(0xc1be2,3,12),(0x3098244f,3,29),(0x870c065a,3,34),(0x5a4ed40e,3,44),(0xb0dae50,3,52),(0x60b98,4,4),(0xc1cf3,4,5),(0xc1ce7,4,6),(0xc1e2a,4,7),(0xc1d17,4,8),(0xc1c78,4,9),(0xc1a04,4,10),(0xc1bcd,4,11),(0xc19bc,4,12),(0x60dbe,5,5),(0xc1c4e,5,6),(0xc1abd,5,7),(0xc1b62,5,8),(0xc1bde,5,9),(0xc1c65,5,10),(0xc1bcc,5,11),(0xc1c1c,5,12),(0x60b68,6,6),(0xc1e0b,6,7),(0xc1c4f,6,8),(0xc1b90,6,9),(0xc1abc,6,10),(0xc1c5d,6,11),(0xc1dd3,6,12),(0x464f9935,6,44),(0x60c75,7,7),(0xc1aa3,7,8),(0xc1bea,7,9),(0xc1d49,7,10),(0xc1b95,7,11),(0xc1bf0,7,12),(0x2fa225c1,7,44),(0x60db2,8,8),(0xc1bc3,8,9),(0xc1c67,8,10),(0xc1bc4,8,11),(0xc1bfd,8,12),(0x60d98,9,9),(0xc1c54,9,10),(0xc1be2,9,11),(0xc1c7f,9,12),(0x60d4c,10,10),(0xc1be7,10,11),(0xc1b5b,10,12),(0x7d4cf668,11,11),(0xd5e51a99,11,12),(0x2687f208,11,26),(0x4983c56,11,33),(0x4079ccc,11,44),(0x10dd3b749,11,45),(0xb63c4414,11,46),(0x60d2d,12,12),(0x192a394b,12,29),(0x16523840,12,33),(0xb66fde80,12,34),(0x12e71dad4,12,44),(0x5823742c,12,50),(0xf5362d5,12,51),(0x433be9a,13,18),(0x4b88ca03,13,35),(0x102e67fa,13,36),(0x1330a0b8,13,50),(0x362a8273,14,35),(0x1488da85,14,36),(0x6cf3acd,14,51),(0xaef66ce,15,44),(0x8d7a57b,15,50),(0xefc5584,15,51),(0x901d3b4,16,35),(0xc8a2185,17,36),(0x19f02bd,17,44),(0x3ca8b53,17,50),(0x1c0c8e0,18,18),(0x4f6d5cc,18,25),(0xa29fdc3,18,29),(0x2bff3ea4,18,35),(0x17e1f15b,18,44),(0xea14f18,18,50),(0xf1d7231,18,52),(0x9bb9ead,19,35),(0x283e6534,24,50),(0x512130a,24,51),(0x90fc12f,25,44),(0xc96d048,25,46),(0xc27ff3,25,47),(0x4e25850,26,32),(0x131ad797,26,34),(0x67bc00d,26,45),(0xceb3fe4,28,35),(0x1c1bbce0,29,36),(0x5054073,29,46),(0x10e0929a,30,35),(0x2dad83,32,33),(0x2d881418,32,35),(0x8478f7c9,32,36),(0x143ab1c2,33,35),(0x120d90cd,33,36),(0x1371260f,33,45),(0x72c3e5ff,34,51),(0x33683b6,35,39),(0xf330409,35,44),(0x3d81b159,35,45),(0x3427c6,36,52),(0xcd9f6,38,44),(0x344252,38,51),(0x874fbf67,44,46),(0x52e8e93b,44,51),(0x478dfb32,46,50),(0x302980b0,46,52),(0x2dfe05e2,47,52),(0x3ef91de2,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x11efe9,![30,-28,-4,-15,-40,11,5,24,11,3,-15,0,-16]),(0xd6ee3,![11,-13,-23,-20,15,4,-2,12,4,-40,26,-2,22]),(0x27c5c8,![5,-4,-30,13,-4,-5,40,-20,-5,2,10,-4,-14])]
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
theorem conclusion : AffineWireTree.Solves t10937 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10937

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve10937 : AffineWireTree.Solves t10937 goal := N10937.conclusion
theorem solve10936 : AffineWireTree.Solves t10936 goal := N10936.conclusion
theorem solve10935 : AffineWireTree.Solves t10935 goal := AffineWireTree.combine t10935 l10935 goal solve10936 solve10937
theorem solve10934 : AffineWireTree.Solves t10934 goal := N10934.conclusion
theorem solve10933 : AffineWireTree.Solves t10933 goal := N10933.conclusion
theorem solve10932 : AffineWireTree.Solves t10932 goal := AffineWireTree.combine t10932 l10932 goal solve10933 solve10934
theorem solve10931 : AffineWireTree.Solves t10931 goal := N10931.conclusion
theorem solve10930 : AffineWireTree.Solves t10930 goal := N10930.conclusion
theorem solve10929 : AffineWireTree.Solves t10929 goal := N10929.conclusion
theorem solve10928 : AffineWireTree.Solves t10928 goal := N10928.conclusion
theorem solve10927 : AffineWireTree.Solves t10927 goal := AffineWireTree.combine t10927 l10927 goal solve10928 solve10929
theorem solve10926 : AffineWireTree.Solves t10926 goal := N10926.conclusion
theorem solve10925 : AffineWireTree.Solves t10925 goal := N10925.conclusion
theorem solve10924 : AffineWireTree.Solves t10924 goal := N10924.conclusion
theorem solve10923 : AffineWireTree.Solves t10923 goal := N10923.conclusion
theorem solve10922 : AffineWireTree.Solves t10922 goal := AffineWireTree.combine t10922 l10922 goal solve10923 solve10924
theorem solve10921 : AffineWireTree.Solves t10921 goal := AffineWireTree.combine t10921 l10921 goal solve10922 solve10925
theorem solve10920 : AffineWireTree.Solves t10920 goal := AffineWireTree.combine t10920 l10920 goal solve10921 solve10926
theorem solve10919 : AffineWireTree.Solves t10919 goal := AffineWireTree.combine t10919 l10919 goal solve10920 solve10927
theorem solve10918 : AffineWireTree.Solves t10918 goal := N10918.conclusion
theorem solve10917 : AffineWireTree.Solves t10917 goal := N10917.conclusion
theorem solve10916 : AffineWireTree.Solves t10916 goal := AffineWireTree.combine t10916 l10916 goal solve10917 solve10918
theorem solve10915 : AffineWireTree.Solves t10915 goal := N10915.conclusion
theorem solve10914 : AffineWireTree.Solves t10914 goal := AffineWireTree.combine t10914 l10914 goal solve10915 solve10916
theorem solve10913 : AffineWireTree.Solves t10913 goal := AffineWireTree.combine t10913 l10913 goal solve10914 solve10919
theorem solve10912 : AffineWireTree.Solves t10912 goal := AffineWireTree.combine t10912 l10912 goal solve10913 solve10930
theorem solve10911 : AffineWireTree.Solves t10911 goal := AffineWireTree.combine t10911 l10911 goal solve10912 solve10931
theorem solve10910 : AffineWireTree.Solves t10910 goal := N10910.conclusion
theorem solve10909 : AffineWireTree.Solves t10909 goal := N10909.conclusion
theorem solve10908 : AffineWireTree.Solves t10908 goal := AffineWireTree.combine t10908 l10908 goal solve10909 solve10910
theorem solve10907 : AffineWireTree.Solves t10907 goal := N10907.conclusion
theorem solve10906 : AffineWireTree.Solves t10906 goal := AffineWireTree.combine t10906 l10906 goal solve10907 solve10908
theorem solve10905 : AffineWireTree.Solves t10905 goal := AffineWireTree.combine t10905 l10905 goal solve10906 solve10911
theorem solve10904 : AffineWireTree.Solves t10904 goal := N10904.conclusion
theorem solve10903 : AffineWireTree.Solves t10903 goal := AffineWireTree.combine t10903 l10903 goal solve10904 solve10905
theorem solve10902 : AffineWireTree.Solves t10902 goal := AffineWireTree.combine t10902 l10902 goal solve10903 solve10932
theorem solve10901 : AffineWireTree.Solves t10901 goal := AffineWireTree.combine t10901 l10901 goal solve10902 solve10935
theorem solve10900 : AffineWireTree.Solves t10900 goal := N10900.conclusion
theorem solve10899 : AffineWireTree.Solves t10899 goal := N10899.conclusion
theorem solve10898 : AffineWireTree.Solves t10898 goal := N10898.conclusion
theorem solve10897 : AffineWireTree.Solves t10897 goal := N10897.conclusion
theorem solve10896 : AffineWireTree.Solves t10896 goal := N10896.conclusion
theorem solve10895 : AffineWireTree.Solves t10895 goal := AffineWireTree.combine t10895 l10895 goal solve10896 solve10897
theorem solve10894 : AffineWireTree.Solves t10894 goal := AffineWireTree.combine t10894 l10894 goal solve10895 solve10898
theorem solve10893 : AffineWireTree.Solves t10893 goal := AffineWireTree.combine t10893 l10893 goal solve10894 solve10899
theorem solve10892 : AffineWireTree.Solves t10892 goal := AffineWireTree.combine t10892 l10892 goal solve10893 solve10900
theorem solve10891 : AffineWireTree.Solves t10891 goal := N10891.conclusion
theorem solve10890 : AffineWireTree.Solves t10890 goal := AffineWireTree.combine t10890 l10890 goal solve10891 solve10892
theorem solve10889 : AffineWireTree.Solves t10889 goal := N10889.conclusion
theorem solve10888 : AffineWireTree.Solves t10888 goal := N10888.conclusion
theorem solve10887 : AffineWireTree.Solves t10887 goal := N10887.conclusion
theorem solve10886 : AffineWireTree.Solves t10886 goal := AffineWireTree.combine t10886 l10886 goal solve10887 solve10888
theorem solve10885 : AffineWireTree.Solves t10885 goal := AffineWireTree.combine t10885 l10885 goal solve10886 solve10889
theorem solve10884 : AffineWireTree.Solves t10884 goal := AffineWireTree.combine t10884 l10884 goal solve10885 solve10890
theorem solve10883 : AffineWireTree.Solves t10883 goal := N10883.conclusion
theorem solve10882 : AffineWireTree.Solves t10882 goal := N10882.conclusion
theorem solve10881 : AffineWireTree.Solves t10881 goal := N10881.conclusion
theorem solve10880 : AffineWireTree.Solves t10880 goal := N10880.conclusion
theorem solve10879 : AffineWireTree.Solves t10879 goal := N10879.conclusion
theorem solve10878 : AffineWireTree.Solves t10878 goal := AffineWireTree.combine t10878 l10878 goal solve10879 solve10880
theorem solve10877 : AffineWireTree.Solves t10877 goal := N10877.conclusion
theorem solve10876 : AffineWireTree.Solves t10876 goal := AffineWireTree.combine t10876 l10876 goal solve10877 solve10878
theorem solve10875 : AffineWireTree.Solves t10875 goal := N10875.conclusion
theorem solve10874 : AffineWireTree.Solves t10874 goal := N10874.conclusion
theorem solve10873 : AffineWireTree.Solves t10873 goal := AffineWireTree.combine t10873 l10873 goal solve10874 solve10875
theorem solve10872 : AffineWireTree.Solves t10872 goal := N10872.conclusion
theorem solve10871 : AffineWireTree.Solves t10871 goal := AffineWireTree.combine t10871 l10871 goal solve10872 solve10873
theorem solve10870 : AffineWireTree.Solves t10870 goal := AffineWireTree.combine t10870 l10870 goal solve10871 solve10876
theorem solve10869 : AffineWireTree.Solves t10869 goal := AffineWireTree.combine t10869 l10869 goal solve10870 solve10881
theorem solve10868 : AffineWireTree.Solves t10868 goal := AffineWireTree.combine t10868 l10868 goal solve10869 solve10882
theorem solve10867 : AffineWireTree.Solves t10867 goal := AffineWireTree.combine t10867 l10867 goal solve10868 solve10883
theorem solve10866 : AffineWireTree.Solves t10866 goal := N10866.conclusion
theorem solve10865 : AffineWireTree.Solves t10865 goal := AffineWireTree.combine t10865 l10865 goal solve10866 solve10867
theorem solve10864 : AffineWireTree.Solves t10864 goal := AffineWireTree.combine t10864 l10864 goal solve10865 solve10884
theorem solve10863 : AffineWireTree.Solves t10863 goal := N10863.conclusion
theorem solve10862 : AffineWireTree.Solves t10862 goal := N10862.conclusion
theorem solve10861 : AffineWireTree.Solves t10861 goal := N10861.conclusion
theorem solve10860 : AffineWireTree.Solves t10860 goal := N10860.conclusion
theorem solve10859 : AffineWireTree.Solves t10859 goal := N10859.conclusion
theorem solve10858 : AffineWireTree.Solves t10858 goal := N10858.conclusion
theorem solve10857 : AffineWireTree.Solves t10857 goal := AffineWireTree.combine t10857 l10857 goal solve10858 solve10859
theorem solve10856 : AffineWireTree.Solves t10856 goal := AffineWireTree.combine t10856 l10856 goal solve10857 solve10860
theorem solve10855 : AffineWireTree.Solves t10855 goal := AffineWireTree.combine t10855 l10855 goal solve10856 solve10861
theorem solve10854 : AffineWireTree.Solves t10854 goal := AffineWireTree.combine t10854 l10854 goal solve10855 solve10862
theorem solve10853 : AffineWireTree.Solves t10853 goal := N10853.conclusion
theorem solve10852 : AffineWireTree.Solves t10852 goal := AffineWireTree.combine t10852 l10852 goal solve10853 solve10854
theorem solve10851 : AffineWireTree.Solves t10851 goal := AffineWireTree.combine t10851 l10851 goal solve10852 solve10863
theorem solve10850 : AffineWireTree.Solves t10850 goal := N10850.conclusion
theorem solve10849 : AffineWireTree.Solves t10849 goal := N10849.conclusion
theorem solve10848 : AffineWireTree.Solves t10848 goal := AffineWireTree.combine t10848 l10848 goal solve10849 solve10850
theorem solve10847 : AffineWireTree.Solves t10847 goal := N10847.conclusion
theorem solve10846 : AffineWireTree.Solves t10846 goal := N10846.conclusion
theorem solve10845 : AffineWireTree.Solves t10845 goal := N10845.conclusion
theorem solve10844 : AffineWireTree.Solves t10844 goal := N10844.conclusion
theorem solve10843 : AffineWireTree.Solves t10843 goal := AffineWireTree.combine t10843 l10843 goal solve10844 solve10845
theorem solve10842 : AffineWireTree.Solves t10842 goal := AffineWireTree.combine t10842 l10842 goal solve10843 solve10846
theorem solve10841 : AffineWireTree.Solves t10841 goal := AffineWireTree.combine t10841 l10841 goal solve10842 solve10847
theorem solve10840 : AffineWireTree.Solves t10840 goal := AffineWireTree.combine t10840 l10840 goal solve10841 solve10848
theorem solve10839 : AffineWireTree.Solves t10839 goal := AffineWireTree.combine t10839 l10839 goal solve10840 solve10851
theorem solve10838 : AffineWireTree.Solves t10838 goal := AffineWireTree.combine t10838 l10838 goal solve10839 solve10864
theorem solve10837 : AffineWireTree.Solves t10837 goal := AffineWireTree.combine t10837 l10837 goal solve10838 solve10901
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
    have v10833 : Valid t10833 x := by
      refine push_valid 38 t8833 ⟨negLinear l8833, true⟩ x v8833 ?_
      change 0 < evalLinear (negLinear l8833) x
      rw [evalLinear_neg, e8833]
      exact neg_pos.mpr (hneg 4793 (by decide))
    have e10833 : evalLinear l10833 x = signedMass w 3271 := eval_mask w 3271 l10833 (by decide +kernel)
    have v10834 : Valid t10834 x := by
      refine push_valid 38 t10833 ⟨l10833, false⟩ x v10833 ?_
      change 0 ≤ evalLinear l10833 x
      rw [e10833]
      exact hpos 3271 (by decide)
    have e10834 : evalLinear l10834 x = signedMass w 1350 := eval_mask w 1350 l10834 (by decide +kernel)
    have v10835 : Valid t10835 x := by
      refine push_valid 38 t10834 ⟨l10834, false⟩ x v10834 ?_
      change 0 ≤ evalLinear l10834 x
      rw [e10834]
      exact hpos 1350 (by decide)
    have e10835 : evalLinear l10835 x = signedMass w 1731 := eval_mask w 1731 l10835 (by decide +kernel)
    have v10836 : Valid t10836 x := by
      refine push_valid 38 t10835 ⟨l10835, false⟩ x v10835 ?_
      change 0 ≤ evalLinear l10835 x
      rw [e10835]
      exact hpos 1731 (by decide)
    have e10836 : evalLinear l10836 x = signedMass w 1422 := eval_mask w 1422 l10836 (by decide +kernel)
    have v10837 : Valid t10837 x := by
      refine push_valid 38 t10836 ⟨l10836, false⟩ x v10836 ?_
      change 0 ≤ evalLinear l10836 x
      rw [e10836]
      exact hpos 1422 (by decide)
    exact solve10837 x (fun j => hw.nonneg _) (weights_mass w hw) v10837
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
