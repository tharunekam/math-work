import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
def t2172 := AffineClosure.negative t1746 l1746
def l2172 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t2770 := AffineClosure.negative t2172 l2172
def l2770 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2771 := AffineClosure.positive t2770 l2770
def l2771 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t2772 := AffineClosure.positive t2771 l2771
def l2772 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t2773 := AffineClosure.positive t2772 l2772
def l2773 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2774 := AffineClosure.positive t2773 l2773
def l2774 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2775 := AffineClosure.positive t2774 l2774
def l2775 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2776 := AffineClosure.positive t2775 l2775
def t2777 := AffineClosure.negative t2775 l2775
def l2777 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2778 := AffineClosure.positive t2777 l2777
def t2779 := AffineClosure.negative t2777 l2777
def l2779 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t2780 := AffineClosure.positive t2779 l2779
def t2781 := AffineClosure.negative t2779 l2779
def t2782 := AffineClosure.negative t2774 l2774
def l2782 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2783 := AffineClosure.positive t2782 l2782
def l2783 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t2784 := AffineClosure.positive t2783 l2783
def t2785 := AffineClosure.negative t2783 l2783
def l2785 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2786 := AffineClosure.positive t2785 l2785
def t2787 := AffineClosure.negative t2785 l2785
def t2788 := AffineClosure.negative t2782 l2782
def t2789 := AffineClosure.negative t2773 l2773
def l2789 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1]
def t2790 := AffineClosure.positive t2789 l2789
def l2790 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t2791 := AffineClosure.positive t2790 l2790
def t2792 := AffineClosure.negative t2790 l2790
def l2792 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t2793 := AffineClosure.positive t2792 l2792
def l2793 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2794 := AffineClosure.positive t2793 l2793
def t2795 := AffineClosure.negative t2793 l2793
def t2796 := AffineClosure.negative t2792 l2792
def t2797 := AffineClosure.negative t2789 l2789
def t2798 := AffineClosure.negative t2772 l2772
def l2798 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2799 := AffineClosure.positive t2798 l2798
def l2799 : Linear 13 := ![1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t2800 := AffineClosure.positive t2799 l2799
def l2800 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,-1,1]
def t2801 := AffineClosure.positive t2800 l2800
def t2802 := AffineClosure.negative t2800 l2800
def t2803 := AffineClosure.negative t2799 l2799
def t2804 := AffineClosure.negative t2798 l2798
def l2804 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t2805 := AffineClosure.positive t2804 l2804
def l2805 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t2806 := AffineClosure.positive t2805 l2805
def l2806 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,-1]
def t2807 := AffineClosure.positive t2806 l2806
def l2807 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2808 := AffineClosure.positive t2807 l2807
def l2808 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2809 := AffineClosure.positive t2808 l2808
def t2810 := AffineClosure.negative t2808 l2808
def t2811 := AffineClosure.negative t2807 l2807
def l2811 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2812 := AffineClosure.positive t2811 l2811
def t2813 := AffineClosure.negative t2811 l2811
def t2814 := AffineClosure.negative t2806 l2806
def t2815 := AffineClosure.negative t2805 l2805
def l2815 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2816 := AffineClosure.positive t2815 l2815
def t2817 := AffineClosure.negative t2815 l2815
def t2818 := AffineClosure.negative t2804 l2804
def l2818 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2819 := AffineClosure.positive t2818 l2818
def l2819 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2820 := AffineClosure.positive t2819 l2819
def t2821 := AffineClosure.negative t2819 l2819
def t2822 := AffineClosure.negative t2818 l2818
def l2822 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t2823 := AffineClosure.positive t2822 l2822
def t2824 := AffineClosure.negative t2822 l2822
def l2824 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2825 := AffineClosure.positive t2824 l2824
def l2825 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,1]
def t2826 := AffineClosure.positive t2825 l2825
def t2827 := AffineClosure.negative t2825 l2825
def l2827 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t2828 := AffineClosure.positive t2827 l2827
def l2828 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t2829 := AffineClosure.positive t2828 l2828
def t2830 := AffineClosure.negative t2828 l2828
def t2831 := AffineClosure.negative t2827 l2827
def l2831 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2832 := AffineClosure.positive t2831 l2831
def t2833 := AffineClosure.negative t2831 l2831
def t2834 := AffineClosure.negative t2824 l2824
def l2834 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2835 := AffineClosure.positive t2834 l2834
def l2835 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t2836 := AffineClosure.positive t2835 l2835
def t2837 := AffineClosure.negative t2835 l2835
def t2838 := AffineClosure.negative t2834 l2834
end W113Vega13.C00

namespace W113Vega13.C00.N2776
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2776
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2776.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xca0b7ad7f0ffb675c630,0x110010000121,[.raw 2 0x35f7fdd 25 0x135021932462d2d2c01270a24081f1c1d1217081064035f15]⟩,⟨2,0xa0bac82cb17778c3d4c,0x1001101111200,[.raw 2 0x1f5d57f 10 0x12c0209020606013502]⟩,⟨2,0x5802486044461ccc2974,0x1000100121100,[.raw 2 0x1fdf75f 14 0x12c0201350130012d020902070a]⟩,⟨2,0x4c5a592a34bd53dfa93e,0x1001010101120,[.raw 2 0x1f7775f 19 0x132021e351e301e2d01293c240a210c1d550f]⟩,⟨2,0x14b0b0e1c91285a7a644,0x1001010102110,[.raw 2 0x1f777d7 6 0x13202013002]⟩,⟨2,0x3b37876633516109c464,0x1001010120110,[.raw 2 0x1f777d7 17 0xa350f2d021b021a0418020f0f0d013002]⟩,⟨2,0xc0792e55c3691556946,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13302012b020604]⟩,⟨2,0xfbaa0a8525084f5e454,0x110101021001,[.raw 2 0x35ddf7d 17 0x130020a350f2d021b021a0418020f0f0d]⟩,⟨2,0x114cba1455f3fecf9b2,0x1011011000211,[.raw 2 0x1d75ff5 8 0x133020604012b02]⟩,⟨2,0x191a76ad40d02e178f68,0x1000010121100,[.raw 2 0x1ff775f 22 0x13102012a01290128012701261421461d141a01af11]⟩,⟨2,0xf84e52c97b1956e0008,0x100100111200,[.raw 2 0x37df57f 8 0x12b020133020604]⟩,⟨2,0x3c895e70b1b64f0581fa,0x110101010021,[.raw 2 0x35dddfd 19 0x1e351e301e2d01293c240a210c1d550f013202]⟩,⟨2,0x11f55f7228795fd19a28,0x111001020011,[.raw 2 0x357dff5 23 0x1350130012d0209081e31192c01290a240a1f0c183c0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2776.length) := [(0x1fe0671538453568d68c,0,40),(0x3f7e64dd6dcd2a045870,2,39),(0xdb67de0ac9b80cb3898,3,42),(0x16b363a5ef9cca8a9a06,6,40),(0xb0c98723f1bd70da78a8,9,39),(0x49a007f680e831cbd1a8,9,40),(0x1792150bdfb47edd1224,13,18),(0x10fcbe9da394eb592148,13,29),(0x2dd88634b83d394b85bc,13,44),(0x633678080db5de107672,13,52),(0xd9501a5a8a6eeee3014e,14,45),(0x8ff5507cb1789a15557e,14,48),(0x1d5b65a7d21c7c289952,14,52),(0x1060f3220e1cac7691a4,16,17),(0xd7aa9dfe6e398f18670c,16,52),(0x74d733c3281f0bba678,17,39),(0xb508ec37d965565f554c,17,43),(0x7e9b0f60bbc3bb043066,17,44),(0x13146ab8dfb884d3af51a,17,53),(0x463fa49db96328b25c84,18,18),(0x9eeae78795b79da3050,18,29),(0x248f32432688da2ea8a8,18,32),(0x6549ef1fac831324228,18,40),(0x769ed37eddcbedda61ec,18,43),(0xdf8583bfb0edade546c0,18,45),(0x1937ef49ccf9e22e542f2,18,52),(0x8ccf45eb37e5401e2ea0,18,53),(0x3972dd69d7a645091274,19,29),(0x1088d4d73336befc0ff7c,19,45),(0x1cbc6f922a32b2697c44,19,52),(0x2d857ff2cb6870c4e144,19,53),(0x17b8b24498681979f14,20,25),(0x5384562df89a8414800c,20,31),(0x2b0b77120cd854a8df4c,20,43),(0xf9dafebb2c9c5908f78,20,50),(0x271f6d12c8fa163df3de,20,53),(0xce26a5d895f96ddec34,21,39),(0xf070d751e0431bc4b318,21,49),(0xcf745b33cc21ad3781f6,22,47),(0x7adc7c91d49edc3ccad4,22,53),(0x1640f04820ed6ef26dfc,23,25),(0x3f002162bd5f8396a010,23,30),(0x21fcc7b633afb96a30a4,24,24),(0xbc322597cccf08117ee8,24,25),(0xbe8a11eb490fbadb1ec,25,27),(0x4e425d3bc6c17e07f5be,25,51),(0xcda883fa40689518e498,26,45),(0x24756ecdc672492ad200,26,52),(0x32ffcbee479cb48582720,27,36),(0x1a11b592d7e318cfdf6,27,40),(0xff0ffaceb30635060fa,27,45),(0x5b8ae17a2a3d6e8282ce,27,47),(0x503f7dbab663b3005d58,28,36),(0xa0d38b159770c70d99e,28,40),(0x570030bdc91da4d86e42,28,47),(0x5cfb0020772592a18ae0,29,29),(0x8091ddafdfd25a390fc4,30,52),(0x11ac08b05058edcf9f7f4,31,45),(0x369268d041f5bcc0b002,31,52),(0x80b457df4f99f5a60590,32,36),(0xdaa0fd3b83072c02ee,32,39),(0x1709fe9eeb321f197c6a,33,45),(0xa68102a509b57f429b5a,33,49),(0x22c754deeb58b06b1ff4,35,39),(0x7c165d2bfc4a0baccb6,35,42),(0x4d23ba675138a14c6680,36,38),(0x122844085792703bcfc3,38,44),(0x1a921d2f50fbd22757c8,38,45),(0x8e68393042632c5ded0,38,48),(0x1138bcb560374ed08783,39,43),(0x8a6cf60be52c87b7e20,39,51),(0x5c028f867a18f8be910,40,44),(0xa1c75359d158cb876fc,40,45),(0x3730bd08c6ce8bdad65,40,48),(0x4d0fad0582d7c46ad0,40,51),(0x129b1f75261a40933eac,42,45),(0xe163fef85869d251bd1,42,48),(0x156f9599037a90ead014,42,53),(0x1c24e05b8fe19dafa996c,43,44)]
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
theorem conclusion : AffineWireTree.Solves t2776 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2776

namespace W113Vega13.C00.N2778
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2778
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2778.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x577a03df0d43ed770,0x1001010101120,[.raw 2 0x1f7775f 23 0x1320205340a300a2e0a2d052b1e240a22081d020d1e13]⟩,⟨2,0x19b76df5d1f5556b4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013502]⟩,⟨2,0x2432aef79e6255c86,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x83d01d040e9e3144c,0x1000100121100,[.raw 2 0x1fdf75f 16 0x12c0201360130012f012e012d02090c]⟩,⟨2,0x8917af3d20e26b7d8,0x1001010102110,[.raw 2 0x1f777d7 6 0x13202013002]⟩,⟨2,0x5395734994af6701c,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12f020136020604]⟩,⟨2,0x40e8a17000aa184a2,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13302012b020604]⟩,⟨2,0x41d50b962266d9236,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502012e02]⟩,⟨2,0x46af72d9c114afd0,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1360135012f06012e02]⟩,⟨2,0x3365901313eb9752a,0x110120001110,[.raw 2 0x35dff57 8 0x13602012f020604]⟩,⟨2,0x159f6e1789fce5a02,0x110101010021,[.raw 2 0x35dddfd 23 0x5340a300a2e0a2d052b1e240a22081d020d1e13013202]⟩,⟨2,0x132100e7349a5d33c,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x3f0aff48138f2bc6,0x110110001120,[.raw 2 0x35d7f5f 8 0x13602012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2778.length) := [(0x90e1fdbfc93b07bd2,3,39),(0xe8b2319122ca455c8,9,39),(0x1ca8a827f12426ee68,11,14),(0xa29514e293778cc,11,17),(0x12277bcba1c754f7c4,11,29),(0xc544a2122ee270858,12,14),(0x198ff2a18209a4484,13,18),(0xcfce1652aa56a39be,13,43),(0xbbcc8edef995c51ea,13,45),(0x9e02d01877798907e,13,47),(0x372bb5f43c8ab749e,13,52),(0xe79dd1daf98d01e8,14,18),(0xcf8c7a02153faa154,14,34),(0x1bc806adb3999931a,14,45),(0x604278b68499a9958,14,48),(0x64bbd13e8a721b692,14,52),(0x339685c91d9b0d1bc,15,52),(0x23521db40bc862adc,16,49),(0xab6937f211a6bac6a,16,50),(0x432f57cf9384e67f0,16,52),(0x10188166856280686a,17,45),(0x7210955ab68938bbc,17,52),(0x1294ec621b5d6d12a8,18,43),(0xcc9ee0c1e2175049e,18,45),(0x6ce9f91d7517950ca,18,48),(0x65ec72b21eeac11ee,18,49),(0xd44865b95cb3932d6,18,52),(0xf58b10123073298a,19,45),(0x2195395a8771d2f08,19,51),(0x183412037f3edd646,19,52),(0x6438a7126572b3910,19,54),(0x452ab8527d1c96d16,23,47),(0xbba0411b0c5ade764,24,35),(0xdc2157030df28b5f8,24,36),(0x3ed10bebb9b8dd76a,24,45),(0x2e205f8399c2e25d0,24,54),(0x1518b7843546affac,25,51),(0x58b01ab5e4455b24a,25,52),(0x11d06b86a5e98070e2,26,47),(0xc778ad44bc5e7299e,26,52),(0x29c0ed79ebd0443758,27,36),(0x1ad7728ae51d14dd1c,28,47),(0xc2314930707343b60,29,36),(0x1f926e376ff1fd02,29,39),(0xef9ec42b802a6c59c,29,45),(0x32ea8ab262aae24d86,29,47),(0x19e711b50d9250c92e,29,54),(0x2807d10e1124741974,32,36),(0x1d77baae1c44819c6,32,52),(0xac3d056ded3860e9e,33,52),(0x391e43c89da06666,34,38),(0x64d9aa0fc7f18ec30,35,38),(0x2efddb35d6c663e1e,35,39),(0x4245610b14cf8582c0,35,44),(0x38d4c8dc26f89aa66,35,53),(0x7b58b5d066adbf450,36,38),(0x5e62b98b29e649959c,36,50),(0x157a0857a782fe5bd2,36,51),(0x1965adc43f06976e4,38,47),(0x19c086a2777507ba3,39,43),(0x14effcb493688df7f,39,46),(0x80b7f8c7e55730bc,39,49),(0x165ea25a6347a7537,39,50),(0xab97453718b42987,40,47),(0x3336f01977dafc9ae,40,48),(0xb2a7bcd1b0aebbbf,40,49),(0xaf883f6c417dd12,41,51),(0x38614f3281d4c779,42,48),(0xd845866edf005640d,43,43),(0x45ad8eae10780da1e3,43,44),(0xe10595e89211dded8,43,54),(0x1ee01ba932822b6399,44,48),(0x148d8904f91e1e0f63,44,49),(0xc92a6c9707eeaf5a8,45,45),(0xc1c274e5872ae6a8d,45,50),(0xce7edba4a8a054904,45,51),(0xaed6d8fd53a5a98d,46,51),(0x8b0d3f7bb11fb13fa9,47,50),(0x25ad82fbda0383d51d,49,52)]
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
theorem conclusion : AffineWireTree.Solves t2778 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2778

namespace W113Vega13.C00.N2780
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2780
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2780.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1f7491c9cb1cb269724,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1598467ee702665a844,0x1000010121100,[.raw 2 0x1ff775f 22 0x13102012a01290128012701261421461d141a01af11]⟩,⟨2,0x434306b25b63f564d4,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502012e02]⟩,⟨2,0x148e98a09d125dbd68,0x100100121100,[.raw 2 0x37df75f 12 0x12b0201330130012d020708]⟩,⟨2,0x925e93b903cd8a44f4,0x1001010101120,[.raw 2 0x1f7775f 23 0x1320205340a30052f0a2e0a2d052b1424081d02101913]⟩,⟨2,0x695ac251d84c90cd2c,0x1001010102110,[.raw 2 0x1f777d7 6 0x13202013002]⟩,⟨2,0x188c19c4996b960ec4,0x1001000211001,[.raw 2 0x1f7fd7d 32 0x13702642f01962e322d322b012a042701962414201e1e1e1d0a18141401af19]⟩,⟨2,0x4f3f83bcfecc39593c,0x1011011020011,[.raw 2 0x1d75ff5 12 0x1330130012d020708012b02]⟩,⟨2,0x6fc964a4ba6476b68,0x110101012001,[.raw 2 0x35dddfd 6 0x13002013202]⟩,⟨2,0x12f32f30a799885c704,0x1001000121001,[.raw 2 0x1f7f77d 35 0x1370207843106872e4b2d1627032605bc241e211e1e04921d01c8181e101e0d068719]⟩,⟨2,0xed2e44e95b9dd0d48,0x1011011000211,[.raw 2 0x1d75ff5 8 0x133020604012b02]⟩,⟨2,0x102c5eb01d305a5800,0x110111200110,[.raw 2 0x35d5fd7 32 0x642f01962e322d322b012a042701962414201e1e1e1d0a18141401af19013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2780.length) := [(0x205c64403d30bd57d4,7,40),(0x1178a34f4f96422b2a6,11,13),(0x19d0680a996853a5c60,11,14),(0x30852f1c349a9352c2,13,16),(0x128d4a831802fe966a,13,18),(0x3208d900236d0bd60a6,13,36),(0x32bdfdb900caf2959b,13,39),(0xc3526e4f20091bd404,13,43),(0x1d391af8499cd97f78c,13,45),(0xfdb31a04f4b0023544,13,49),(0x20b4ce5992b62098100,13,52),(0x308e28642d6fa5278bb,13,55),(0x48315f4f2e65a3e1a0,14,14),(0x1d590ccc4927c9fba34,14,46),(0x1d479115e9a1ecbabd4,15,49),(0xd2bfc33c7a393446a8,16,50),(0x6419c640d87d900148,16,52),(0x1cd50a9c8cad7ea8678,17,43),(0x181859dc9f5c9a6a20,17,45),(0x15ca9c85defb851e34,17,52),(0x1e8d2da2019eb55ef58,17,55),(0x7186da460c7480d498,18,43),(0xb085f920857ff68f9c,18,52),(0x13b6a448872c2f10ec,19,43),(0x82a6f193590f656050,20,47),(0x5aaa6e84e47f7c1170,21,55),(0xe76f078f02799ba7bc,22,55),(0x3a2cdb88ab3ef47ca48,24,35),(0x134a390f62f4053d750,24,47),(0xdfb172836038b7460,25,39),(0x937ecaef7d2eb6b9008,26,36),(0x2437f5e0f444125190,26,39),(0x19e942f5e15db429b60,26,45),(0x451fa9e238314e8d90c,26,49),(0x1008bddc07841b31660,26,52),(0x6cab740c62a8452600,26,55),(0x38dd1966c7df197e1c,27,39),(0x553a2c002005f2c1de4,27,47),(0xf511b1c291e3b1738,28,39),(0x7d2ff038ff5de63d30,29,29),(0x6e315605be20e368c28,29,36),(0x2b9faac38e0e621f6c,29,39),(0x22f64331954bb8324c,29,40),(0x4ff7658fb29307cd30,29,41),(0x58c777a997ffd7bcb0,29,43),(0x731dca211cc65ca3af0,30,36),(0x2a23fe4139391b3960,30,39),(0xfaba8809dcf576a3bc,30,44),(0xbdc5aae2d4fa417400,30,51),(0x69f35b11d8a3dc51b8,30,52),(0x26ff68f5c60f6e9d828,31,36),(0x68b3f4c35f334b50c,32,44),(0x3cded25e8bf5e272a0,32,45),(0xd4bcdf9b51b8e99b54,32,52),(0xc10f440fc2378ea1c,32,53),(0x1007e037a7247942274,33,45),(0xb65f8df185a642e00c,33,52),(0x714485c34a2e973714,35,38),(0x7f5df23bad56d07988,35,39),(0x28d42b7e0bd4cfae190,35,53),(0x1ae900b233fc0464920,36,38),(0x6df10ac7963bbe416,38,39),(0x1d6f62c649964126e4,38,45),(0x27546214c37bde35f6,38,48),(0x33858cd4c85fd0830,38,49),(0x5280867912b036b9b6,38,55),(0x18015c30a12a0c9c0,39,39),(0x244aa7b1f6c441932,39,43),(0x5415997bdbaf14745e,39,47),(0x28a03c96a38077ea06,39,50),(0x512ebae6e93bb8be7e,40,46),(0x802101ce94b684515e,40,49),(0x485bebeaf447ef5888,41,49),(0x4e2e2a4a718ea35de,41,50),(0xbec265e6f45c9a3a66,41,55),(0x43a186c3c11b9770be,42,46),(0x15b040498976670832,42,50),(0x8c17691072d6a22b8,42,55),(0xa1b5ca806d98194e68,43,44),(0xb94c25d64f934b2604,45,45)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2780 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2780

namespace W113Vega13.C00.N2781
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2781.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x278ec999d3b8486df4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xf9fe5e5e8a6f545c4,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502012e02]⟩,⟨2,0x20c1fa313dccbdf76e,0x1001010101120,[.raw 2 0x1f7775f 23 0x1320205340a30052f0a2e0a2d052b1424081d02101913]⟩,⟨2,0xac3233142a5354bf2,0x1001010102110,[.raw 2 0x1f777d7 6 0x13202013002]⟩,⟨2,0x12d2192d16d1ac022a,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x12f0201370132013006]⟩,⟨2,0x6eb1c115bba507c94,0x1001010120001,[.raw 2 0x1f777fd 25 0x12f020a370a340a3205310a30052d052b0220061d02110f15]⟩,⟨2,0xd6e336f6f3e70fa14,0x1010010001211,[.raw 2 0x1df7f75 12 0x1340201370136012b020908]⟩,⟨2,0x9e297092929e05f9a,0x100100121100,[.raw 2 0x37df75f 12 0x12b0201330130012d020708]⟩,⟨2,0x664849f31915fe212,0x110110201110,[.raw 2 0x35d7f57 12 0x13701320130022208013602]⟩,⟨2,0xa3702934ae000fe7c,0x110101010021,[.raw 2 0x35dddfd 23 0x5340a30052f0a2e0a2d052b1424081d02101913013202]⟩,⟨2,0x1c0b864b560ce4e66,0x110101012001,[.raw 2 0x35dddfd 6 0x13002013202]⟩,⟨2,0x66c6efbd1e2523f78,0x1001002110001,[.raw 2 0x1f7f5fd 10 0x1360201370132013006]⟩,⟨2,0x1411cc4d52d378284,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013502]⟩,⟨2,0x3e35438968ae603a4,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0xac953f021641bb0a,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13302012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2781.length) := [(0x71f764408f180c688,3,39),(0x6e8b23aa76897cd90,3,40),(0x23a99ddfaa1172eb938,3,44),(0xef1b03c81555e86d4,9,39),(0x150d54caf886d4331e,9,40),(0x11a58a4fdff5c4967a0,11,11),(0x58bf97df483ae8d8e0,11,14),(0x1386689c32808120d0,11,18),(0x2b8db4d210bdc686fe,12,43),(0xf07ebf030f2b1dee0,13,18),(0x1e58fa705ae1577222,13,43),(0x350e0c91a5813566e8,13,44),(0x46996c841af1cefc0c,13,45),(0x316787ea5ed36b51b0,13,47),(0x6d5bd3772a6d0ce94,13,52),(0x2aed1995b7b260323c,16,29),(0x3314016c6f71fffb0,16,43),(0x38f7013cf5d4703680,16,52),(0x1b1792c36543946c,17,45),(0x1d88955fd5b567fd06,18,45),(0x41b16288daa1e11716,18,49),(0x41d34ed12fb21aef52,18,52),(0x465242c6eab0e839a,19,52),(0xb08b158366befb94c,20,49),(0x366286f84813bd0d3a,22,47),(0x52123f75c7813f3768,24,34),(0x77231e56f9fb996330,24,35),(0xe0e6600aab75b91b8c,24,36),(0x18a550b3d60cc08240,24,45),(0x48f0dfa9e9b01c04a,25,51),(0x121c49f8b62f573b3a,26,47),(0x1f6e127ca05d1ee5a,26,52),(0x69a34f11956111f080,27,36),(0x3738f5b90a914b6ee,28,39),(0x34e3eb396d191fbbca,28,47),(0xcbd3c32cc719ef2d4,29,29),(0x2d7f6fd45039939d68,29,36),(0x952bd596a6c1e8612,29,37),(0xfcd99ad421b62ef86,29,44),(0x11f5a5f81f0f7d2a02,29,45),(0x384341be547c84912a,29,47),(0xebcf2281a8070b2ac,30,47),(0x199725354e0fc292b0,32,36),(0x183241afd9df80bd0,32,39),(0x439dbf02cdd80ee22,34,38),(0xa1ee8f5770fa8727f0,34,49),(0x1646d4e9875ad4e6c4,35,39),(0x97d7a4964d1b5d08,35,40),(0x16a2d3396346caf1c5e,35,44),(0x139b432e18832beb1e,36,38),(0x2f1acbffc62c4cc121,37,50),(0x181d46c1fd2ea09ec,38,47),(0x176f7084c980df67,39,39),(0x4aff2d37f855369a,39,43),(0x63be0fb030a3428af,39,46),(0x109d324db244ac10c4,39,50),(0x1b3fb19957b32347d,39,54),(0x736316c8fe0344559,40,48),(0x955908d7b68c102c2,40,49),(0x1295ae29dd0ce0434,40,54),(0x1f5b68ff5ff6e7a7a,42,48),(0x12709fc86910a3692a0,43,44),(0x15ebf7222a9dd708b5,43,52),(0xf981be8cb27c864e4e,44,45),(0x488fe4419c919aed50,44,48),(0x5591219dc0b3fa1738,44,49),(0x157304d7a584c30c1,45,45),(0x54d5bd817f9a73af81,45,47),(0x3579922b533781ffcd,45,51),(0x8633723e3e8d5ae327,46,52),(0x21aa1296a72e4b89cc,46,54),(0xadb121b9670b396c71,47,50),(0x6ac1211eeb28a91cb,48,51),(0x3060be9e9757586d12,48,54),(0x3cc63c5fb24753e76d,49,50),(0x873ca3ee7d8c9bbd6e,49,52),(0x667aea99778f0ae517,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2781 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2781

namespace W113Vega13.C00.N2784
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2784
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2784.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x4d9d1f196382b21895fa,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x7ed1dc0ab94454d4443a,0x1001010101120,[.raw 2 0x1f7775f 23 0x13202053605350a30052d14240a230221061d02191913]⟩,⟨2,0x581434e92b7695cff438,0x1001010102110,[.raw 2 0x1f777d7 6 0x13202013002]⟩,⟨2,0x29efc7c7c5ea20b2def4,0x1000100121100,[.raw 2 0x1fdf75f 18 0x12c02013601320230012f012e012d02090e]⟩,⟨2,0x30f05949fe4dbbd17b82,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x637135999dbab2205c16,0x101101210000,[.raw 2 0x375ddff 21 0x13402053505310530052d14240a23021f08161411]⟩,⟨2,0x4190abc6ffc9870ce14a,0x110101021001,[.raw 2 0x35ddf7d 19 0x130020a36052f0a2d0220041a0218020e0f0f]⟩,⟨2,0x53e65c60b9d2807fe8e8,0x110101021110,[.raw 2 0x35ddf57 21 0xa360a320f300a2d042102200218020e0f11012f02]⟩,⟨2,0x7a060a6f863a7a01614a,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1350201340132013006]⟩,⟨2,0x8f9f548d40f57d3ff60,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1330201340132013006]⟩,⟨2,0x84e369e79423b9f57f50,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x12f02013601320130020608]⟩,⟨2,0x1d79d9f1d6bac2456c38,0x1001020111001,[.raw 2 0x1f7f57d 12 0x1320130012f060136020604]⟩,⟨2,0x864bc6016f01e3201dc,0x110101012001,[.raw 2 0x35dddfd 6 0x13002013202]⟩,⟨2,0x5a2c0df316747f5648c0,0x112101010001,[.raw 2 0x35dddfd 10 0x1340133013006013202]⟩,⟨2,0x21c4c1ce2fc56adc189e,0x1001010121100,[.raw 2 0x1f7775f 25 0x131020904053605350a30052d14240a230221061d02191913]⟩,⟨2,0x32ddbf048d3cb51df602,0x110121001110,[.raw 2 0x35ddf57 12 0x13601320130020608012f02]⟩,⟨2,0x1a527809916655aa5ce,0x110120001110,[.raw 2 0x35dff57 12 0x1360132013006012f020604]⟩,⟨2,0x70bc2b91c152a3cba38,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x33883ecd900c756b187a,0x111011020011,[.raw 2 0x3575ff5 18 0x13601320230012f012e012d02090e012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2784.length) := [(0x1132262b0df727db96ea,3,40),(0x335f24c82ffc5017b744,13,18),(0x76b576988401f64a2e70,13,47),(0x5db3e2e1ffb87cf98f16,13,53),(0x9f4831f187d773266424,14,18),(0x32b7e502723af068619b8,14,36),(0x882e88aa74907d8440d8,14,45),(0x1666e24711eb1d9a86438,14,53),(0xbf1c9057072b640d8d56,16,49),(0x3ac437aae1995739ca66,17,44),(0x1c46c551034d4f3b7bc42,17,45),(0x1030f807b90baf222a2e8,18,43),(0x294682542cc0de81422a,18,45),(0xd013578cf2f8216962d2,18,48),(0x221e3bab585f6297cc26c,18,49),(0xd545ac61083e1e74e04,18,53),(0xcb7e25ffc64bf17cf178,18,54),(0x121e8e302b25ed1a65968,19,45),(0x9e86c694e8997eda62e,21,39),(0x112836f38d0d24ce6fa4,22,22),(0x7f29ea1dab8e6d0f5e80,22,35),(0x16ddd795f1b405315c82,22,39),(0xd5e9b8b2d69f8c153a0a,22,49),(0xa88e3f6933a0bcdde1ca,22,51),(0x15a3b2ecbabec3f2d1d70,24,34),(0x5cc5be7f1925a6bdcce4,24,35),(0x7a75ce1aa04059d98e98,24,47),(0x1d447564918107f73974,25,45),(0x10b0278a888766689f9ba,25,47),(0x13bf37ea8a9d9d91db276,25,51),(0x150aafe194110d31fc6e,25,54),(0x630b808510e660b7ad06,26,45),(0xa0c29688b58598aa0608,26,47),(0x1bbf061737a38450c2a4,26,53),(0x29cacb810b264bcd5eac,27,36),(0x7c2c74504207e27833e,27,39),(0x91caf70356ecc5f13c3a,27,45),(0x6b47a2814e5dc138c720,28,35),(0x1545ad93fcf4594bfeae2,28,48),(0xa24e0d4415a27e1b42c0,28,52),(0x560265e5c3d2bd7f45c,29,40),(0x1365ca5043f51b562fc9a,29,45),(0x1300e7bef3f54c8a4f7c,29,52),(0x818b3ed0d00cfa13e0ae,30,51),(0x1f47e733ce90408a30e70,31,36),(0x2795409606ba7cace6a,31,39),(0x34bcd80cbec1447eaa4,31,40),(0x62a13294797d50549eb4,31,44),(0xfe52a7dbb161cb8302ee,31,45),(0x6d79c8140f904e9988f4,31,53),(0x75863f6522c82344277c,31,54),(0x8a68b10264cb347758c,32,39),(0x779d7a1b6e8757962808,32,48),(0x1084b1302008e3050a848,33,44),(0xd8a8d347acc47b4a9f82,33,48),(0x1a09f71a3d4c65d5cb0c6,33,53),(0x1897cef5d66b8ff58d7ac,33,54),(0xf069632e13d57911eba,34,38),(0x604491299a0a04c6a90,35,38),(0x6b6202f9f8221ad79f02,36,38),(0x2f41b68ec4fe5b3f6581,39,46),(0x19bb264b3d98ec3432d6,39,50),(0x30ab7715eb4946d5dd40,39,52),(0x2216bfb0defeca3ba073,40,48),(0x1b8b07d6935f9e50bd27,40,51),(0x4c921da325153f2d0807,42,48),(0xe8f5cac82509681cc29,42,52),(0x24bb5e2e83db41fd0027,42,54),(0x1bd29c430f0c1dfc8f117,43,44),(0x22b99549b9f054e264d7e,44,49),(0x15e6c010b87efec21fe99,49,50),(0xa257d6aac7f6c248db9d,50,53),(0xb2f5e0e071e620e2f1c5,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2784 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2784

namespace W113Vega13.C00.N2786
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2786
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2786.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2287e7a4debd9c0f3c540,0x1001010121100,[.raw 2 0x1f7775f 29 0x13102090405370a3505310f30052e0a2d322414230221101d02193217]⟩,⟨2,0x591babd41f98dc70bc378,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x29598ab7adca113204df0,0x1000100121100,[.raw 2 0x1fdf75f 16 0x12c0201370130012f012e012d02090c]⟩,⟨2,0x7db6f32065f6010a53584,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12f020137020604]⟩,⟨2,0x3819ee51869e893bdf978,0x1001010102110,[.raw 2 0x1f777d7 6 0x13202013002]⟩,⟨2,0x41cddea3053a4298a1404,0x1001010101120,[.raw 2 0x1f7775f 27 0x1320205370a3505310f30052e0a2d322414230221101d02193217]⟩,⟨2,0x2b2fe58718f8b9c19cab4,0x110101021110,[.raw 2 0x35ddf57 19 0xa3705300a2d042102200218020e0f0f012f02]⟩,⟨2,0x1b40243e865dbd4d33f0c,0x1002010101110,[.raw 2 0x1ff7757 10 0x1320201340133013006]⟩,⟨2,0x2bb36432a895d8ed7a880,0x110101021001,[.raw 2 0x35ddf7d 27 0x130021e37193437331931052f1e2e3c2d1e2b01290a1a0c185517]⟩,⟨2,0xf24da16d2f92ac7a075c,0x110101012001,[.raw 2 0x35dddfd 6 0x13002013202]⟩,⟨2,0x5d345f342ab25090a81b4,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1350201340132013006]⟩,⟨2,0x29a2dcda9075ba328b24c,0x112101010001,[.raw 2 0x35dddfd 10 0x1340133013006013202]⟩,⟨2,0x2158f1cc816877b660130,0x101101210000,[.raw 2 0x375ddff 21 0x13402053505310530052d14240a23021f08161411]⟩,⟨2,0x2f4dba4bebcea90e9a890,0x110210001110,[.raw 2 0x35f7f57 12 0x13702013601340133022408]⟩,⟨2,0xad9c17ebf7e94f694d70,0x110121001110,[.raw 2 0x35ddf57 8 0x137020604012f02]⟩,⟨2,0x783fcac8d295b9316f38,0x1001201110001,[.raw 2 0x1f7d5fd 12 0x13601340133022408013702]⟩,⟨2,0x19dc4079c1c2f12bf1cb0,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x94729fb28672d86fdae4,0x111011020011,[.raw 2 0x3575ff5 16 0x1370130012f012e012d02090c012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2786.length) := [(0x10afd31ff94ba074e4914,9,40),(0x151395eec1b0a0117689c,13,47),(0x67a431b62abee0a6a3a84,13,53),(0xea11b28915a67bd4cc990,14,36),(0x5ee5ccc9fafdeadaf31b2,14,45),(0xda0edc6a74a0c8fc16a20,14,53),(0x362c6c2e622d4ec380c84,14,54),(0x7c13fb77bb855b9686e30,16,49),(0x5e5601e3dcaefc0a21260,16,51),(0x9317d2cb4c054763b29ea,16,55),(0x5b8d83f7e8beb6545e5b2,17,45),(0x5ff7622389d75c505d738,18,43),(0x5dfcf4fb36928c8d472f6,18,45),(0x48aaeef92d33977eeb4e0,18,49),(0xfd7a7ab652122ba56b9e8,18,53),(0xd5b7bf4d2ed24a695d6f2,19,45),(0x1b9fd7a5bf40240409514,19,49),(0x4a4ebb13ed7fec5bedd06,20,55),(0x2708f4befd2a38d28680,22,39),(0x6ce8bef364901a842058,22,49),(0x5615ae0ca449483291706,22,55),(0x51189f04af717e96cfccc,23,55),(0x64c08c964a15d46a75008,24,35),(0x96c7cba973a8a2fcf58e,24,45),(0x654f4e8b41913b7b4e6e8,24,47),(0x3a5f86f71019c0dbada4c,25,47),(0x1d1d080ec216e9ea5b0d8,25,49),(0x15b5f9695478988a6db5b4,25,51),(0x4ab0bc58db78cef852fae,26,45),(0x797ef7d467db5dea7cb78,26,47),(0x30555c2667d921e8b10f0,26,53),(0xc6d4445d28b2edae3138,27,39),(0x732a1858d628283605fd0,28,35),(0xbc127da2ffbcdefb251d0,28,48),(0x3eaea206ca102250d3634,28,52),(0xc6a345c79a6348e221c0,29,29),(0x139a35a86e03c82a4aad40,29,36),(0x26d3bfb44c536bcc59a10,29,45),(0xb579ecb59d9893e372a18,29,52),(0x2eb63729fc3b477acb0f4,30,51),(0x2fd791cc99d5f7691efd8,31,49),(0x10cb3a0c703964c2b0094,32,39),(0xc094e937cf0b6477db9e8,33,44),(0x145ab3b039b1536db3c0bc,33,53),(0x3ea0da2a0de886ffd9854,34,38),(0x6c1608c210d32d69ba7f8,36,38),(0x1ebacc8171a64690862fe8,36,46),(0x26f2f83d0ce271afd6812,38,54),(0x274525b437ee6a343b0,39,39),(0x28e8acab2d10bb8e7896a,39,46),(0x19e17bb1815ccfba927ee,39,50),(0x230f97f3797450a9b205c,39,51),(0x1dfec3f33592c51e5e144,39,52),(0xd8959d438acc383876fe,39,54),(0xafeb085e3210c43f29c0,40,46),(0x4131a2da005309ec5e36,40,47),(0xf462a49b54e84f4993c7,40,48),(0x5cedb9998da9f91779cd,40,50),(0xe0389656c684f8b212f0,40,51),(0x11dcab05593e3de45a755,40,54),(0x139f23a8508e799351a1c,42,48),(0xda957dd2701968e9a9a,42,49),(0x1a57cc07e54dac803656,42,51),(0xc59154b3014fb2b25fdb,42,55),(0x39e9f90686572731b46c8,43,43),(0x14cd3f10ef49d4dcd3f20e,43,44),(0xdee7fa770dc89d31eb793,43,45),(0x8be2705ec9918f438e3a8,44,46),(0x245fa5ee5bf998b19d8430,44,49),(0x390c205c98a15efb6b9f3,44,55),(0x1768e693cb95eb082c864e,49,50),(0xb52f1d5fa1818e8918b18,49,53),(0x1542031b6fb690ee6536d0,50,50),(0x7703601cf2a84a6d12e04,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2786 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2786

namespace W113Vega13.C00.N2787
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2787
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2787.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,37891,0x1001010101120,[.raw 2 0x1f7775f 23 0x13202013501310330022e022d06240222021d02010713]⟩,⟨2,27526,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,89329,0x1002010101110,[.raw 2 0x1ff7757 10 0x1320201340133013006]⟩,⟨2,0x34dac,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x2db5c,0x1000210101110,[.raw 2 0x1ff7757 12 0x13202240401340133013006]⟩,⟨2,37465,0x102101111000,[.raw 2 0x37dd57f 10 0x1340132013006013302]⟩,⟨2,0x18899,0x201101111000,[.raw 2 0x3f5d57f 10 0x1340132013006013502]⟩,⟨2,20095,0x110101010021,[.raw 2 0x35dddfd 23 0x13501310330022e022d06240222021d02010713013202]⟩,⟨2,11456,0x110101012001,[.raw 2 0x35dddfd 6 0x13002013202]⟩,⟨2,0x1a8c4,0x112101010001,[.raw 2 0x35dddfd 10 0x1340133013006013202]⟩,⟨2,4046,0x100100121100,[.raw 2 0x37df75f 12 0x12b0201330130012d020708]⟩,⟨2,0x1fef9,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1350201340132013006]⟩,⟨2,19569,0x101101210000,[.raw 2 0x375ddff 21 0x13402053505310530052d14240a23021f08161411]⟩,⟨2,8848,0x1011011020011,[.raw 2 0x1d75ff5 12 0x1330130012d020708012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2787.length) := [(1430,0,0),(2265,0,1),(2324,0,2),(3056,0,3),(3218,0,4),(2868,0,5),(2853,0,6),(2316,0,7),(3075,0,8),(2769,0,9),(3054,0,10),(2618,0,11),(2260,0,12),(1720,1,1),(3007,1,2),(2537,1,3),(2735,1,4),(3330,1,5),(2258,1,6),(2625,1,7),(2991,1,8),(3044,1,9),(2095,1,10),(2339,1,11),(2465,1,12),(1638,2,2),(2430,2,3),(2216,2,4),(3155,2,5),(2376,2,6),(2974,2,7),(2768,2,8),(3142,2,9),(2468,2,10),(2498,2,11),(2620,2,12),(1434,3,3),(2884,3,4),(2324,3,5),(3230,3,6),(2738,3,7),(2571,3,8),(2382,3,9),(2998,3,10),(3172,3,11),(3006,3,12),(0x10dd33,3,47),(1599,4,4),(2288,4,5),(3182,4,6),(2642,4,7),(2492,4,8),(2281,4,9),(2904,4,10),(3074,4,11),(3100,4,12),(1144,5,5),(2892,5,6),(3253,5,7),(1991,5,8),(2344,5,9),(2473,5,10),(3122,5,11),(3582,5,12),(1312,6,6),(2302,6,7),(3285,6,8),(2929,6,9),(3083,6,10),(2385,6,11),(2122,6,12),(1306,7,7),(3161,7,8),(3251,7,9),(2616,7,10),(2308,7,11),(2210,7,12),(0x6b792f,7,36),(1015,8,8),(2169,8,9),(2816,8,10),(3457,8,11),(3705,8,12),(1233,9,9),(2605,9,10),(3161,9,11),(3392,9,12),(0xef3e0,9,47),(1666,10,10),(2914,10,11),(2520,10,12),(0x7718a,10,47),(1101,11,11),(2026,11,12),(872,12,12),(0xcffac,12,49),(6524,13,47),(0x3adeb,14,45),(76933,18,35),(0x777e5,18,49),(3939,22,39),(832,22,40),(61806,23,49),(0xc03a5,24,34),(0x46ff1,24,35),(0xe8e54,24,45),(0x9d317,24,49),(0x25832,24,52),(16117,28,47),(0xf0c07,29,36),(6325,29,47),(0x554e5,29,49),(0x630ab,29,52),(0x1d7ae,29,55),(0x4f099,30,44),(75528,30,55),(0x57336,31,36),(12705,31,39),(3840,31,40),(0xa7adf,31,49),(0x6d41c,32,48),(0x423e3,34,44),(0x1c3c0,34,48),(0xcefca,34,55),(43346,35,39),(17531,35,40),(0x136bf5,35,47),(30377,35,55),(0x19cb67,36,46),(0x1a765c,36,48),(0x2780e7,36,49),(0x17ad15,36,50),(0xc97c3,36,51),(0x1a4463,36,53),(14787,39,43),(72336,39,46),(34778,39,48),(12154,39,55),(9304,40,43),(831,40,55),(6603,42,48),(31042,43,45),(0x181fc3,43,48),(0x4d126,43,52),(47584,44,45),(0xe7cdf,44,48),(0xbbb8f,44,49),(0x11b5a8,44,52),(0x21ace,45,50),(0x5c4fe,45,55),(0x7e438,46,47),(0x170df2,47,48),(0x22605,48,55),(0x322ef9,49,50),(0x108a94,49,51),(0x107570,49,53),(0x63f6a,50,52),(0xaa586,50,53),(0x42a94,51,52),(0x3bb4d,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(811,![14,40,-8,-4,17,-18,9,-3,-19,-27,-19,10,26]),(172,![15,22,4,-18,-8,-26,26,18,-39,-33,-7,34,40]),(28188,![4,-2,-1,3,-2,0,0,4,2,-4,3,-3,1]),(0x2390e,![3,-4,-2,0,2,0,1,0,-3,2,1,1,-1]),(813,![24,7,16,-20,-14,-3,20,9,-40,-35,5,16,7]),(71,![36,-38,-40,30,32,-25,28,-18,8,-18,38,9,-9]),(88626,![3,4,0,0,0,-4,0,1,-3,-2,0,0,4]),(354,![26,40,4,2,2,-40,3,8,-29,-25,-2,0,38])]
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
theorem conclusion : AffineWireTree.Solves t2787 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2787

namespace W113Vega13.C00.N2788
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2788
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2788.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x109bbd8655a2,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012e020c04]⟩,⟨2,0x162d50a1f100,0x1001102111000,[.raw 2 0x1f5f57f 8 0x135020c04012e02]⟩,⟨2,0x115aae89d8a4,0x1002010101110,[.raw 2 0x1ff7757 10 0x1320201340133013006]⟩,⟨2,0x770b5878dd8,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x235f16732610,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xc57f760e5f4,0x112101010001,[.raw 2 0x35dddfd 10 0x1340133013006013202]⟩,⟨2,0xfedb9443584,0x1000210101110,[.raw 2 0x1ff7757 12 0x13202240401340133013006]⟩,⟨2,0xcabb4307b00,0x1112010000111,[.raw 2 0x15f7fd5 8 0x133020b04013502]⟩,⟨2,0x274c0660ab8,0x1011011020011,[.raw 2 0x1d75ff5 23 0xa35143305310a30052d0a24021e0219060d1413012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2788.length) := [(0xcb988bbd19fc,3,36),(0x102b443016aa8,3,44),(0x19cc7ebca5818,3,45),(0x1908bc2cb7368,3,48),(0x138b3e518a45c,3,49),(0x1d643ede61ff0,7,36),(0x186b85b792e08,11,12),(0x74968508b908,11,44),(0xaaf0152a070,11,45),(0x12efcb95fe598,12,45),(0x2224a505c98c4,12,49),(0xa4d3a24f68,13,44),(0x188f83fc6b30,13,47),(0x68491754f40,16,18),(0xdd085d88a30,16,29),(0x2404d796954c,16,44),(0xca2cb32f65c,16,50),(0x20d8d7dd1e42,16,51),(0xeb8df0030b0,18,34),(0x1915aad64a9c,18,35),(0x85c45f89f54,18,49),(0x30688a62dfb8,20,36),(0x1bbe0bc2ebe4,22,47),(0x23741f7d6638,24,34),(0x5615632c9ac4,24,35),(0x35a9b933994,24,45),(0x3139c262622c,24,49),(0x104b6ba54620,26,47),(0x1585dfdfcf51c,29,36),(0x29d5bee460c0,29,43),(0x4e1b2e96a3c4,29,45),(0x40c9552a8d70,29,49),(0x36cac931e6e,30,51),(0xda87483001d8,31,36),(0x536a7646d78,31,51),(0x19cd04441534,33,47),(0x1eb43c5e4dea0,34,36),(0x691ef4ca850,34,39),(0xced3fc38e5c,34,40),(0x796d0a28e9c0,34,43),(0x135fa95bb396c,34,48),(0x14bdb1e83d01a,34,51),(0x95014a562e7c,34,52),(0x7ac82a4a1bb4,34,53),(0x6bad621f020,35,39),(0xaaf9397be74,35,40),(0x10fb5b5fbbc44,35,43),(0x9726d4581fe6,35,44),(0x48a84b370d8e,35,47),(0xdc1f4be1216a,35,51),(0x15e3de75f1c,36,39),(0x6860be23d8b8,36,43),(0x11551aade870,36,46),(0x422fcfc72171a,36,49),(0xbddf88885880,36,50),(0x3b6528bf7c0a,36,51),(0x1b9430047bab4,36,53),(0x92975c55e52,39,46),(0x2012bb2377e,39,51),(0x739b925ced4,39,53),(0x9853f7b0124,40,48),(0x18df0f7d400,40,53),(0x6f1cc9cadf,42,52),(0x236936c4758a,43,43),(0x296c3fe0f2c,43,46),(0x12e954e9a688,43,52),(0x7db8133851b4,44,45),(0xa006bc1a54d8,44,48),(0x4f3a2f2bfd3c,44,49),(0x266f3f6d19e,44,52),(0x67ed4f8bd644,45,47),(0x47e5fd8b97d4,45,50),(0xd1b7662e03c,46,47),(0x250fba657509,46,51),(0x147359a1edf8,47,49),(0x2938b3919cbc,47,50),(0xb56821270c38,47,53),(0x1007595321b74,48,50),(0x136e80fdc9b80,49,50),(0x12bf384b33e78,50,50),(0x55780a95038,50,51),(0x179f26b29616,51,52),(0x80fe26537528,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t2788 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2788

namespace W113Vega13.C00.N2791
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2791
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2791.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xe0d73219b85ccba393c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x5c17d78495d571b938c,0x110101012001,[.raw 2 0x35dddfd 6 0x13002013202]⟩,⟨2,0x22e1bf7dfeed74160a6,0x100101211000,[.raw 2 0x37ddd7f 23 0x13302052f052e052c0a22021d021602150214020e0f13]⟩,⟨2,0x1156afda78edc368116,0x100101012001,[.raw 2 0x37dddfd 8 0x135020132020a04]⟩,⟨2,0x2deb4b4a0af94a1a908,0x100101011002,[.raw 2 0x37ddd7f 23 0x13502052f052e052c0a22021d021602150214020e0f13]⟩,⟨2,0x1d5f15298bcf5ec643e,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0x23861258f989405341c,0x1000010121100,[.raw 2 0x1ff775f 22 0x13102012a01290128012701261421461d141a01af11]⟩,⟨2,0x559a15d41633a61bdc2,0x1011010102110,[.raw 2 0x1d777d7 8 0x132020a04013502]⟩,⟨2,0x982a08661d82473b84,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2791.length) := [(0x128c7756004894f789bc,3,16),(0x2bee9612812e11534d4,9,39),(0x177ff1a6969e0bae3e6c,12,13),(0x32d2f9057e6775ab158,13,16),(0x10c3dc423f1e0ddc7938,13,44),(0x7f0f6e8dbc02a62bb5c,13,45),(0x11ed43406fb197dd97e,13,49),(0x7d3c2c33a49a708faac,13,53),(0x2a594f183c62f7413bc,14,14),(0x12606d24321b5db6b6ac,14,35),(0xc2923ad7eb8d00d86cc,16,29),(0x1fe7b34ffcda14e31c14,16,49),(0x206765f408ed103a61c2,16,50),(0x1047246cf01f7874b5ec,17,34),(0x9f4204ff0d938fdb2a2,17,45),(0x8081d17ff6f1f88fbbc,18,34),(0x3ac75a595a44cab83b6,18,43),(0x4003eed5217e0f11b32,18,51),(0x6e9db6a5353879f3d32,18,53),(0x74d18dcce96289c1036,19,49),(0x1aa54d6f0b9a00fc8b0,20,20),(0xbe41d40d719938fbc0,20,24),(0x1154dd2f4e8608344104,20,29),(0xbfb28a937c516a272a4,20,34),(0x98a5dd94b255eab89e,20,39),(0x4e8b0b85b32847293c8,20,43),(0x1cfa3a3b8c2c3c098806,20,49),(0x28c5f876ebb6fb07890,20,52),(0x1497839c61ba87a5aa4,22,29),(0x342cce7f71a380fcaa,22,38),(0x2f12786da030ca9dacc,22,43),(0x96b1687a64a21401c66,23,47),(0x47c73172ca8066a8548,23,49),(0x9a9c0100815f84b88a6,24,47),(0xdeb7157cd37a3725a8c,24,51),(0x279ef6d6bc74066aaa2,24,52),(0xb3b49638aeacca2864c,25,29),(0x8156c9d3799955bcff6,25,44),(0x9a6442ba18e4d2525dc,25,49),(0x50f0814ca7f29d0658,26,44),(0x6ed51f6b07310ef9a28,26,47),(0x419a1c660fa3dfe4214,26,49),(0x18724501d8918e49abdc,27,36),(0xfa44ae4431e6a60514,27,39),(0x1e5dd04b38057318284,28,53),(0x120f530ba4263d9bd32c,29,34),(0x49394359007f0240a6,29,39),(0xa9c26b138b07c9aea,29,40),(0x2b016d0e694a047594,29,42),(0x26e1773a0185116cd62,29,45),(0x400160db6f633c697f8,29,47),(0x3f3588783e3dbf09e38,29,51),(0x907d96d9726ebc09350,30,36),(0x28791085ea6294b33454,32,36),(0xb5037fde49a65771d50,32,44),(0x27d5c846719625a20e2,32,53),(0x12769cf465dcc3518f4,33,34),(0x1104e552dc7a492402a,33,47),(0x1b7d59c38dde9821768,33,51),(0x1dd8eb6ac8d1d710c30e,33,53),(0x1a843e6c91e641a4864,34,40),(0x8c8271d923e55d3f0a,35,38),(0x18e433c732db53cdda8,35,40),(0x2003a19b18996c0ecee,35,42),(0xa9cdec2a4715b22b8c,35,44),(0xc2c0edde0bd09a6e02,36,38),(0x115306c491e039e3bd,38,39),(0x77567d88595bfb7dcb,38,45),(0x511040c40553ffffff,38,47),(0x3b38d0584f1a6e1bfde,38,53),(0xb83f0f372eab4fbb,39,39),(0x2b8623eca96ed30ee,39,40),(0x12faba97bb5d2f2a7ea,39,47),(0x26fed074dcaf006051c,40,46),(0x77567d88595bfb7dcb,40,48),(0xa3127a2fc02369832,40,53),(0x991ad39f591428e044,41,52),(0x262d9ea546955800764,41,53),(0x257540688891e775aef,42,46),(0xcf3b5b5c002e2b04715,43,44),(0x18e250c7da1f0e7a3e95,44,46),(0x223ac25fab08ae73430e,44,49)]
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
theorem conclusion : AffineWireTree.Solves t2791 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2791

namespace W113Vega13.C00.N2794
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2794
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2794.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2480342e31de49e41810,0x1001102111000,[.raw 2 0x1f5f57f 13 0x1360134012c01250209012e02]⟩,⟨2,0xe48685eef9ac8c873008,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x3a9bcc60449e2b87e984,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0x4b61107309322b417ed0,0x1001010102110,[.raw 2 0x1f777d7 6 0x13202013002]⟩,⟨2,0x2b4c98b149f6a68252a0,0x110101012001,[.raw 2 0x35dddfd 6 0x13002013202]⟩,⟨2,0x279c6b321bb0c4521010,0x120101011001,[.raw 2 0x37ddd7d 6 0x13002013502]⟩,⟨2,0x10fb649a0954a744c7cc,0x1021010100110,[.raw 2 0x1f777d7 6 0x13502013002]⟩,⟨2,0x1deaff9db46aee7e19ec,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013402]⟩,⟨2,0x18585b109c4159b8f04,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013402]⟩,⟨2,0x2d98b9ac68f3b586560,0x1011010200110,[.raw 2 0x1d77fd7 8 0x135020133020004]⟩,⟨2,0x2fa41c23542518d4cc,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,0x5728a84c1c062b764dc,0x1011010200111,[.raw 2 0x1d77fd5 21 0x1935192f052e052c012a0821021d0c163711013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2794.length) := [(0x111220c2d1430a7eaf700,12,13),(0xacf6d74ca3e0d9a69034,12,45),(0xafcc23a544d7b92fd7b0,13,44),(0x70155df2b550f7063af0,13,47),(0x2789ee6ac47f0e0c128,13,54),(0x30f22019b5e335a07fa0,14,14),(0x33dc443d2bf859a071a,14,39),(0x21a5746a3b6ba50cd928,14,45),(0x4cb577405ad0bd63ea90,16,24),(0x7ed41f81a0d09b691848,16,29),(0xb2b425463f199414a180,16,43),(0xaaed848f5eedb19ea034,16,48),(0x172c66f5e3e6f6aea65d0,16,49),(0x154280f2b6d0389034e0c,16,50),(0xc4d8e6271d544e882d20,16,54),(0x14ef6253c47a71a135370,18,35),(0x3c6191fe5a69db847c20,20,20),(0xce2fbda46c8a1621c394,20,47),(0xbb50361d17a6bf1dd44,20,50),(0x576e73ac43368c49a8f4,20,52),(0x19ee317533e5949fd5e0,22,29),(0x35ee1fa7aa6e4a98e6e,22,39),(0x6d777e5e387a8e7c4324,22,43),(0x1a08292455ba41ca77c0,24,36),(0x5eab725c557880ccee04,24,47),(0x3ba4e08585b3d1030bf0,24,50),(0x22fbb7a6ca54032ef1780,24,51),(0x78b5f8d578c64f708628,25,47),(0xdcbf2e8197deeead11d0,26,36),(0x6ae514ccbc7616726e54,26,47),(0xf085bfbadf954992a0e0,27,34),(0xcda8d3804ae6c9b3f18,27,47),(0x40a6b5d6d5a936a6b9940,29,36),(0x8732e9f6dda2fe16f84,29,39),(0x422febf131516136f5f0,29,45),(0x15b6cc402786be822b670,29,50),(0x1885ea467b78e5a44d560,29,51),(0x3625d029ce607829a520,29,52),(0x10e1e7f575eaa3335678c,29,54),(0xfa7fa3f91f497a6051d0,29,55),(0x2f115486a4e41e5e0a48,30,36),(0x3586a9e86cc838dd6fec,30,47),(0x31745f235bec1ea1ed6b8,31,36),(0x240c85b9f34e6e256ad98,32,36),(0x4f5bc64073b5e55866e4,32,48),(0x7667c2f31cbfd39ddda4,33,47),(0x39fb268785e3ee864a8,34,40),(0x9fabdcd0349f6f7b4c9c,34,55),(0x2e63a0e28e2b868fd44e,35,39),(0x3f32d7f36e429f86f71c,35,40),(0x10edbd5cb9ab9b3b210,35,42),(0xe54d32734721ac299bac,35,43),(0x4a4772526990c2815866c,35,44),(0xd7eb02fd88ceda8bd83c,35,55),(0x2c018af40c72f99270f0,36,38),(0x44acfdac30a4e96507778,36,49),(0x16703cf00e49d360b42,38,51),(0x1a981f790f144f4dbd,39,39),(0x19e0c307385a34b93276,39,46),(0x48b5fc9f2254107c85a,39,47),(0x215e897f49d525e91a7a,39,50),(0x4537671b90bb0160ebd,39,53),(0x133084dab524af0d83ca,40,48),(0x6f274590a1cc4e8dee8,42,46),(0x9985678880c0afd96296,43,44),(0x15e9057c7f0aef8f6ea62,43,45),(0xadc45ea0f3262f93b222,43,48),(0x236f552667cbbe823fd4,44,45),(0x2b0129f17a217236a196a,44,49),(0x519e574e3f27f60ef086,44,54),(0x2368dee101c9b17e7368,45,54),(0xb61707aaaa0ccc51ce0,48,48),(0x99937c26236a54fd9d8a,48,51),(0x40a26b6e2ec391e4346fa,49,54),(0x26bb8da62a95616e1ec80,49,55),(0x291b6aaac7e6f3be27e6,51,54),(0xa237ccf89fde5ef18ed0,52,52),(0x401339a91e2aa352d5ec,52,55),(0x2e280fb90e8be1d1f142,53,55),(0xd950954574acc8c040ec,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2794 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2794

namespace W113Vega13.C00.N2795
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2795
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2795.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x39276a3d504b73bb6e,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x3bf872fa76ac9ac71a,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c021e3705320530052f01280c1d0a1a1e0f]⟩,⟨2,0x40fdda566f47fdaed2,0x1001010101120,[.raw 2 0x1f7775f 25 0x13202053705360a300a2e052d052c1e241422081d020d1e15]⟩,⟨2,0x7f560ec939cf94a64,0x1001010102110,[.raw 2 0x1f777d7 6 0x13202013002]⟩,⟨2,0x3c7249ea96b1129fc8,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0x75a2249bf90655d110,0x1001102111000,[.raw 2 0x1f5f57f 13 0x1360134012c01250209012e02]⟩,⟨2,0x2404d1a3a0c541732e,0x100101211001,[.raw 2 0x37ddd7d 8 0x133020004013502]⟩,⟨2,0x1c0f88755769e7c784,0x120101011001,[.raw 2 0x37ddd7d 6 0x13002013502]⟩,⟨2,0x2fed6d26733b0fddea,0x110101021001,[.raw 2 0x35ddf7d 31 0x1300232370f350a321e2f0f2d192c052b0e1d0e1a0c1804130410020e461b]⟩,⟨2,0x5664d6dea4136da6f0,0x110101010021,[.raw 2 0x35dddfd 25 0x53705360a300a2e052d052c1e241422081d020d1e15013202]⟩,⟨2,0x24ff37645eebe4ceec,0x110101012001,[.raw 2 0x35dddfd 6 0x13002013202]⟩,⟨2,0xbf1d3c24423c185e,0x110012000111,[.raw 2 0x35f7fd5 13 0x12e0201360134012c01250209]⟩,⟨2,0x190814b13ff38368fe,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013402]⟩,⟨2,0xae4f8202b449a200,0x110101020011,[.raw 2 0x35ddff5 27 0x53705360a300a2e052d052c1e241422081d020d1e150131020904]⟩,⟨2,0x517221d62bb6c2ab80,0x1001010121100,[.raw 2 0x1f7775f 27 0x131020904053705360a300a2e052d052c1e241422081d020d1e15]⟩,⟨2,0x4850f727a815f0004e,0x111011000211,[.raw 2 0x3575ff5 21 0xa370536052f052b021c041b0216020e0f11012c02]⟩,⟨2,0xbf73db6bf57d3a776,0x1011010200111,[.raw 2 0x1d77fd5 21 0x1935192f052e052c012a0821021d0c163711013302]⟩,⟨2,0x19b57eeb0d7679b1e,0x1001102110001,[.raw 2 0x1f5f5fd 25 0x5370a360a340a300f2f0f2c012a021d141101370132013006]⟩,⟨2,0x8103bc68fbde9ccf0,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1370222020c060134020004]⟩,⟨2,0x101d33198ad3be8048,0x111011020011,[.raw 2 0x3575ff5 19 0x1e3705320530052f01280c1d0a1a1e0f012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2795.length) := [(0x1eaef487c1c83bf636,9,42),(0x46144ef39db05224da,13,44),(0xd86e757da22be04dd8,13,54),(0x7116b1fb682ccc8e1c,14,14),(0x2a3f8c36d17d8d2bd0,14,18),(0x5609d126da81672b0,14,43),(0x117d29d93290524d76e,14,44),(0x36560f2f8d92022282,14,47),(0x49db85fe1f3f20e1a,15,54),(0x49fe82c96498331d50,16,16),(0x3157492338b9eaea0c,16,22),(0xf52d8b8a3aaf5f2ac6,16,43),(0xf550da9d54aebee3a,16,47),(0x59cfa04c7a0ab85d22,16,48),(0x1238e0fcf9d7ce68bf0,16,49),(0x13ed832ec7dc580d2b4,16,54),(0x21a57c876116a54e448,18,35),(0x519d4e5c281165ed2,18,40),(0x18479bccc61ea5668b2,18,43),(0x1e97f1099a4d20272aa,18,45),(0x1283ae38906e5cf6fc2,18,47),(0x18d0fcdaa6812326c58,18,48),(0xe79bc22438a7f9408,18,54),(0x18f0c124a7a5b39d536,18,55),(0x23cd417bf1d783cd28,19,29),(0x44b3d11da518a50ce,19,43),(0xa0befa7a836295c878,20,34),(0xfcfe4c0a47de511e4,20,39),(0x139ecc69ecea283e07a,20,47),(0xb49e9f0f3116dc549e,20,51),(0xac9cc2bbeb17e2a728,20,52),(0x4bc9d7fb34ed57e5e,22,39),(0x3e6e178f65dd000d6,22,40),(0x16ea108f507acef3234,24,34),(0x91f05b97563edbcff4,24,36),(0xaf1b1c7570403f06bc,24,44),(0xa86ee67c005143b7c,24,45),(0x1105b90897e00e7c91c,24,47),(0x1c332140b71298d1fa2,24,51),(0xe725140a7b7e4d91b0,24,54),(0x13930b289f57c86fc2c,24,55),(0x140323a25788556664,26,36),(0x17425b0e582c9cceebc,26,47),(0x12f6ad05225c30ad24,26,54),(0x1c22fe6139e2835973e,27,47),(0x7cd59cc121a031cdde,27,51),(0x231ed8ced5adf447afc,27,55),(0x1a2dcbdf03f027ba50,29,29),(0x5bb2b4240edf756578,29,31),(0x6e7f32703545113108,29,36),(0x1071ea134f36f0338c,29,41),(0x27eee6025f4df8398,29,42),(0x178dcac6d6953bd06,29,47),(0xdc04c0873b2b08d4a2,29,51),(0xca26be1c502526f7a0,31,34),(0x1bbe54849819d62d0d8,31,36),(0x329943f083f208f978,31,44),(0x6711a3bb196ebc91ca,31,48),(0x2958bc3351cf796a55c,33,36),(0x236792fbe183a93296,33,43),(0x3a3589f6f4fb377388,33,47),(0x17f1b7e5c0264e1ba4,34,39),(0xdb43cc282105864ea,34,40),(0x5e1fc621ce33a6863e,36,38),(0x76af38973766de0ce,39,47),(0x16811dbb012ab1f4a4,40,47),(0x14154ee0a432c913bc,40,48),(0x456edce4158efcd0cd,43,43),(0x2273986a79aedaf45f6,43,44),(0x18c05ac181479537c0f,43,54),(0xa09ff860ab9232fcda,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2795 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2795

namespace W113Vega13.C00.N2796
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2796
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2796.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1f20de11763be742,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04012e02]⟩,⟨2,0x1000f76e96bf91c4,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02053605340f3205310a30052f0a2e061d040d0f13]⟩,⟨2,0x39cc358ebf39e2e0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x13a624efc48891aa,0x120101011001,[.raw 2 0x37ddd7d 6 0x13002013502]⟩,⟨2,0x2d95c40260153cb0,0x110101012001,[.raw 2 0x35dddfd 6 0x13002013202]⟩,⟨2,0x135133026f9f6706,0x1102111000,[.raw 2 0x3f5f57f 8 0x13402012e020c04]⟩,⟨2,0xd6cadda02901df8,0x1001010102110,[.raw 2 0x1f777d7 6 0x13202013002]⟩,⟨2,0x938bd5229b34334,0x110101021001,[.raw 2 0x35ddf7d 19 0x1300205360a320a31052c061d0219020e0a0f]⟩,⟨2,0xd443eee438f2c56,0x1021010100110,[.raw 2 0x1f777d7 6 0x13502013002]⟩,⟨2,0x28ebb33470951a,0x100101211000,[.raw 2 0x37ddd7f 21 0x133021935192f052e052c012a0821021d0c163711]⟩,⟨2,0xa86693865e4e1c0,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020c04]⟩,⟨2,0xe23e1bab060b64,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013402]⟩,⟨2,0xc423a6b91f01c44,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013402]⟩,⟨2,0x777ef07d5230c34,0x110110201100,[.raw 2 0x35d7f5f 12 0x1360132013006012d020004]⟩,⟨2,0x6b6c5cc2c68cd56,0x111011020011,[.raw 2 0x3575ff5 23 0x53605340f3205310a30052f0a2e061d040d0f13012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2796.length) := [(0x4fcef743c2391be4,11,22),(0x15d69ba74698f164,12,13),(0x184520b4614b06fc,12,33),(0x4b3c22b90b3ea6c0,12,46),(0x56f911f8d17f63c,13,18),(0x7c9de3409a0686fc,13,36),(0x1470fbbde46423a0,13,47),(0x1623547a033f0380,13,50),(0x26590af011671490,14,14),(0x56073c4f10cb46d0,14,36),(0x1b3ea84f8b3964,14,39),(0x14f1ca71ed58c142,14,45),(0x320289c00e9d860,16,18),(0xa80d8aef7fa5b28,16,29),(0x35088653deeb122,16,43),(0x6c3f78828b89ba52,16,44),(0x6a56d043b19bcbb2,16,48),(0x11ec10dbb77531c92,16,50),(0x384144ffefd7654,17,36),(0x1140f8a7acf0e08,18,34),(0xa8e4b630fb294094,18,35),(0x92aec4adbdfd8998,18,45),(0x4fadf79e015f4698,18,48),(0xa7ae482b8f341b48,18,49),(0xc42fd4611da70de,18,51),(0x32be28d395225b64,18,54),(0x1f0f1c1cc7fe5e00,19,29),(0x44c024f35e5911ba,19,48),(0x31f2cdeaee7f258,20,35),(0x1fcdab9722c45700,20,47),(0x12c1cf49b2bcb2fa,20,50),(0x4fffe001405940c2,20,51),(0x165e393f200f190c,22,29),(0x3500bba6edd486a,22,39),(0x1968e1ad41c02284,22,47),(0x51a332f24195d638,24,34),(0x4a6462d01e3f4530,24,35),(0x3ed1f0014beb75f6,24,45),(0xdcdd1ab981925bc,24,46),(0x26115b08c6406e72,24,50),(0x6417862058a17cee,24,51),(0x5fa8ab1502bb90,25,29),(0x389fcc8e20640b60,26,47),(0x25d587bf4d4078c6,27,51),(0x1fbce55b9872a898,29,31),(0x17bc44726643529e0,29,36),(0x56aefadd9259f76,29,42),(0xe5152cb9c9771c08,29,50),(0xd7feab67fff44df6,29,51),(0x34b0158bda94ce0,30,47),(0x8fb6a44ba60c300,31,44),(0x75ee93051ba240,31,45),(0x875da2f762fac30,31,47),(0x80d49d6f26710a6,31,51),(0x803c31499dc232a4,31,54),(0x84256d591243e360,33,36),(0x1933431628006b80,33,47),(0x108987e6b4e5c9ac,34,40),(0x52f95cf1aac80d4,36,38),(0x2b9a059659a3f7db0,36,46),(0x52009f5e0b8763fc8,36,49),(0xa08733989b48f82,36,51),(0x2ad460111c94bcbe4,36,52),(0x2a344e5a563aefc,39,54),(0x8b5e519c20eaa34,42,54),(0xb524caff1657e0e9,43,44),(0x17c947bdc24f6f3e,44,48),(0xb297ccedfcddb826,44,50),(0x390b8ea0586f114a,45,50),(0xbd79a2d6334a225,47,52),(0x1595485792bc359eb,48,48),(0x5c3989b9c2b5094b,49,50),(0x7c72171c6d71f9a,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xe0c87ddbc243f74,![1,2,2,1,4,-3,-1,0,-2,-1,-4,3,2]),(0xa25d67b20439b5c,![2,-3,2,-4,-2,3,2,-4,-2,-2,-1,3,2]),(0x958928a3ba2c1dc,![4,0,0,-2,-1,-2,1,2,0,-2,2,-3,2])]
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
theorem conclusion : AffineWireTree.Solves t2796 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2796

namespace W113Vega13.C00.N2797
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2797
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2797.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x7767146b2662,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x6efb3c77709e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x742eb96319ea,0x1001010101120,[.raw 2 0x1f7775f 23 0x13202053405310a30052e0a2d14240a22021f081d1913]⟩,⟨2,0x32886a13cf48,0x110101021001,[.raw 2 0x35ddf7d 21 0x130020534053205310a2e0a2d0a22041d06180f11]⟩,⟨2,0x897e8e68ce,0x110101012001,[.raw 2 0x35dddfd 6 0x13002013202]⟩,⟨2,0xd4d61ac290a,0x100101211000,[.raw 2 0x37ddd7f 17 0x1330205340a22021d0218021604150f0d]⟩,⟨2,0x49481eccd51c,0x110101010021,[.raw 2 0x35dddfd 23 0x53405310a30052e0a2d14240a22021f081d1913013202]⟩,⟨2,0x76cd04bad6c6,0x1210010000111,[.raw 2 0x1df7fd5 8 0x134020133020904]⟩,⟨2,0x28ff5d644256,0x110101020011,[.raw 2 0x35ddff5 25 0x53405310a30052e0a2d14240a22021f081d19130131020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2797.length) := [(0xe65ac4db3f20,3,49),(0x4af7894f689a,7,44),(0x1088e87ffeb36,9,51),(0x574adca91888,10,23),(0xbffbebdf0834,10,31),(0xa1d320ebb1ae,10,44),(0x7144a3a9458,12,29),(0x48a2c6bda284,13,36),(0x189c5d2ebed8,13,44),(0x327eba944fb0,13,45),(0x33970e4f5690,13,48),(0x104379e2be604,14,45),(0x1575d785f518,14,47),(0x13db5f69264be,14,52),(0x59bb6274050a,15,48),(0x1ec26ba59e60,16,48),(0xc6c8ebf49752,17,51),(0x121af85e031c8,18,35),(0x75989e3584ee,18,45),(0xa0af0d361a2,18,47),(0x1a3cf7fc9281a,18,49),(0x4ecee2ceb008,18,52),(0x693c1f2de910,22,22),(0x5ae16af9ec4,22,28),(0xdb9daca0c06,22,39),(0xbb2dd0cffbb6,22,47),(0x18b5c518a90c8,22,51),(0x8f68b3a81604,23,45),(0x397e58667eba,23,49),(0x12d0b64f28e68,24,34),(0x51525ae54db0,24,45),(0x6773f4f91620,24,47),(0x18034717add8,24,51),(0x218ab9031c6c,25,48),(0x104eb102464e4,25,52),(0x8ec65d22777c,26,47),(0x7e50eade45c2,26,48),(0x1a3670593a27c,27,36),(0xeb5de52c03a,27,39),(0xbeaac063fa,27,40),(0xec667e26dbe,27,47),(0x90bdbe2b9d84,28,51),(0x1022179ed5bf0,29,29),(0x3a0798c615fcc,29,36),(0xfb101285ad4,29,39),(0x4fdef0b5008,29,40),(0x47bee29b6a6e2,29,44),(0x241d6968f7c0c,29,47),(0xb801b27aaf82,29,50),(0x1ebf0735bbf70,29,51),(0x7832d63a8f3c,31,35),(0x1ce423f3d8c08,31,36),(0xa2e19aff8e0,31,39),(0x95e2014e520,31,40),(0x62cdbf7ca50c,31,45),(0xa36333a5e80,32,39),(0x2c3dfaf4863e,33,48),(0x1da3fb54e6f8,35,42),(0x9dc1b35b2f44,36,36),(0x676cdb841bc68,36,46),(0xf83e5747647f0,36,49),(0x187d882e6909,38,47),(0xc3c9b2433d3,39,43),(0x23cf35e86ed0,39,44),(0xfe5bded4c9,39,46),(0xbf4c173a480,39,47),(0x3bcd863d65,40,43),(0x3ec7ae8871b,40,44),(0x3663ffff584,40,46),(0x81e266aca51,40,47),(0x97f68267b68,44,46),(0x773923761b7e8,44,49),(0x20ad84c02fa36,44,51),(0xad6026dffcd5,44,52),(0x2940a73943a72,45,50),(0xc253f524a6b,45,51),(0x231b900db1d6,45,52),(0x484749423622a,48,52),(0x39f576bd462bd,49,50),(0x92ef5df4cd6c,50,50),(0x291b7c2def0a4,50,51),(0x6486d71683553,50,52),(0x148e177447706,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2797 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2797

namespace W113Vega13.C00.N2801
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2801
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2801.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4a770,0x110101020001,[.raw 2 0x35ddffd 17 0x1320205331e3101270a1d0a1a02141e0d]⟩,⟨2,0x1e346,0x1001010121110,[.raw 2 0x1f77757 17 0x5331e3101270a1d0a1a02141e0d013202]⟩,⟨2,0x3140c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,73846,0x1001010210001,[.raw 2 0x1f77dfd 21 0x12f02323423332332232c04270621062006134111]⟩,⟨2,42157,0x111011020011,[.raw 2 0x3575ff5 10 0x133020a020706012c02]⟩,⟨2,0x1c81a,0x1101101210000,[.raw 2 0x175ddff 19 0x32333232322f322c042701260a134b0f013402]⟩,⟨2,15418,0x101001010021,[.raw 2 0x377ddfd 40 0x13302048d3501e13401e13202c53103a92d04280127058a242820501e281502d41401d2100da41b]⟩,⟨2,10425,0x101001020011,[.raw 2 0x377dff5 25 0x133020a3514320f3106200419041802160814040f020d2315]⟩,⟨2,0x1b14e,0x110101201110,[.raw 2 0x35ddf57 21 0x323423332332232c04270621062006134111012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2801.length) := [(10745,0,0),(21873,0,1),(22215,0,2),(22172,0,3),(21812,0,4),(22210,0,5),(22288,0,6),(22196,0,7),(22286,0,8),(22295,0,9),(22267,0,10),(22234,0,11),(22174,0,12),(11071,1,1),(22098,1,2),(22243,1,3),(21794,1,4),(22212,1,5),(22109,1,6),(22111,1,7),(22143,1,8),(22231,1,9),(22176,1,10),(22113,1,11),(22206,1,12),(11009,2,2),(22110,2,3),(22108,2,4),(22100,2,5),(22033,2,6),(22017,2,7),(22033,2,8),(22097,2,9),(22076,2,10),(22037,2,11),(22096,2,12),(10996,3,3),(22088,3,4),(22002,3,5),(22039,3,6),(22129,3,7),(22024,3,8),(21943,3,9),(21999,3,10),(22054,3,11),(22054,3,12),(47543,3,24),(0xac056,3,27),(0x35f6c,3,31),(0x9e996,3,36),(0x44e41,3,44),(11069,4,4),(22135,4,5),(22211,4,6),(22057,4,7),(22238,4,8),(22213,4,9),(22196,4,10),(22161,4,11),(22057,4,12),(11001,5,5),(22021,5,6),(22117,5,7),(22009,5,8),(21951,5,9),(22004,5,10),(22047,5,11),(22049,5,12),(11001,6,6),(22050,6,7),(21999,6,8),(22005,6,9),(21981,6,10),(22010,6,11),(22042,6,12),(0x2a9fc,6,34),(11017,7,7),(22042,7,8),(22132,7,9),(22103,7,10),(22062,7,11),(22095,7,12),(0x993db,7,44),(11010,8,8),(21963,8,9),(21981,8,10),(22006,8,11),(22018,8,12),(10941,9,9),(21939,9,10),(22018,9,11),(22012,9,12),(0x10b58d,9,35),(0x4fd1b6,9,36),(0x19026a,9,47),(10983,10,10),(21993,10,11),(22058,10,12),(0x7f31e,10,18),(0x29633e,10,44),(11016,11,11),(22059,11,12),(11051,12,12),(0x85294,12,22),(35583,13,39),(0x697fa,13,51),(15548,14,22),(79719,14,34),(0x3c926,14,52),(4084,15,39),(5303,15,44),(0x54048,15,51),(0x43151,16,31),(24741,17,39),(0xa6675,17,51),(89104,18,45),(0x12db4a,18,49),(84381,18,50),(27833,18,52),(0x32e97,19,51),(6322,20,47),(0xaf645,22,50),(5242,23,43),(0x2cb6f,23,51),(18298,24,36),(5660,24,39),(67367,24,44),(0x716b1,24,47),(0x24318,24,51),(0x36057,27,35),(0x43daa,27,36),(8561,27,39),(0x1c7d5,27,45),(27460,29,39),(0x10e004,29,44),(0x38bf2,29,51),(0x41a28,31,44),(43207,31,45),(48047,31,49),(0x89686,32,36),(49381,32,39),(0x369f0,32,47),(119,33,39),(0x5afb9,33,51),(0x111ce6,34,50),(22427,35,43),(0xf5a8d,35,53),(6905,36,38),(0x2a99c,36,39),(0x9e2f6,36,49),(0xdecab,36,51),(33,38,39),(17191,38,44),(26668,39,44),(7542,39,49),(48411,39,50),(7877,42,49),(0x168cb7,43,44),(0x35398,43,45),(0x58252,43,47),(0x65a74,43,49),(0x52144,43,52),(0x23245c,44,49),(0x87cee,44,51),(0x4fd74,45,47),(60015,45,51),(0x25d277,48,50),(0x18d662,49,53),(0x253873,50,50),(24022,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1b782,![1,0,1,0,-1,0,0,-2,-3,-2,1,2,4]),(1249,![8,-31,-25,26,3,21,3,-28,6,40,20,2,7]),(40483,![1,1,-1,-3,0,-3,2,-3,4,0,2,-2,3])]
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
theorem conclusion : AffineWireTree.Solves t2801 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2801

namespace W113Vega13.C00.N2802
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2802
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2802.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1dfd18c087eb26,0x110101020001,[.raw 2 0x35ddffd 17 0x1320205331e3101270a1d0a1a02141e0d]⟩,⟨2,0xbf5dd7a244da4,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x3094b13970ac,0x1001010121110,[.raw 2 0x1f77757 17 0x5331e3101270a1d0a1a02141e0d013202]⟩,⟨2,0x85832035e5dcc,0x101001210001,[.raw 2 0x377ddfd 23 0x13502000405320531052d0a24021f0216041402100f11]⟩,⟨2,0x19108438c176,0x1001010210001,[.raw 2 0x1f77dfd 21 0x12f020f35323414332332232c04270c2106134111]⟩,⟨2,0x74c5431f037f2,0x101001010021,[.raw 2 0x377ddfd 21 0x1330205320531052d0a24021f0216041402100f11]⟩,⟨2,0x50f2dfe92bff4,0x100101211000,[.raw 2 0x37ddd7f 25 0x13502240203060534052f052c0a22021d02150214040e0f11]⟩,⟨2,0x9833ab9db0112,0x101101210000,[.raw 2 0x375ddff 21 0xa350a24011d011b0118011401120a0f0134020c04]⟩,⟨2,0x35068cc2f1d04,0x100101210000,[.raw 2 0x37dddff 24 0x135022404012a01290128012701261421141a461601af11]⟩,⟨2,0x8a62994c70542,0x1010110201110,[.raw 2 0x1dd7f57 23 0x5320531052d0a24021f0216041402100f110135020004]⟩,⟨2,0x12e75d04571e2c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2802.length) := [(0x22ae72d66322d8,3,20),(0x1edfed29dd1c,3,26),(0xfefe046327c94,3,29),(0x433dd6df3674,3,41),(0x12ba1038233448,10,18),(0x361691ed19f96c,12,22),(0x6f6940268b6a34,13,36),(0x13c654496f7d8c,13,51),(0x78815733c7338,14,14),(0x135be2d47d5e1c,14,35),(0x14386a683c218,14,39),(0x3b62ed52b3faa,14,44),(0x95def1319b414,14,46),(0x31e659abe735d4,14,48),(0x144f4ec0271e0c,14,51),(0x9264435d870fe,14,52),(0x5f60d9d3e9b70,15,36),(0x20184be744532,15,51),(0xa1e5bfd257fe8,16,31),(0x56b28dec1ca524,16,44),(0x35222eb52f3164,16,51),(0x374bfc1b631678,17,51),(0x3d14f7a503788,18,39),(0x17d83674fa6dc,18,45),(0x1f0c97202cf88e,18,48),(0x76c179f01a8536,18,49),(0x2b408fe0ad08c8,18,50),(0x42577909d5af0e,18,51),(0x10f82188632d62,18,52),(0x1c6a0a79252812,18,53),(0x1fdacc5d4e159c,20,20),(0x989af61fdc58,20,23),(0x51e7731e1a3d8,20,24),(0x54bec7679cd2,20,39),(0x297e1624572790,20,53),(0x503745395a060,22,22),(0x489e986d9c5260,22,47),(0x21a6f567baed50,22,48),(0x989af61fdc58,23,29),(0xd25a8c7877e02,23,51),(0x95e9eef2fc548,24,24),(0x10bbb840f94e14,24,29),(0x12c4c97de3210a,24,44),(0x17d83674fa6dc,24,45),(0x3e351e2cef232,24,48),(0x40d98316924b14,24,49),(0x18b0b0fb90fb80,24,51),(0x29fe0aac1bf894,25,51),(0x24d736fda82624,26,51),(0x11f0f0390d9c,27,39),(0x373f9bb3da9ec,27,44),(0x1ac969602d66a0,27,45),(0xa007cc0a49efc,27,48),(0x17adf708d1f3c0,27,53),(0x36026e0052e7e2,28,50),(0x12f217b2d6b7a2,29,44),(0x231bb3d225f55c,29,48),(0x120ee05b89c518,30,36),(0x16384a66a5e3e,31,46),(0x2c547c961438d4,31,52),(0x5a978584f8506,36,38),(0x2d50ea7873e8e,36,39),(0x7eeb692a13b3e,36,46),(0x25fd568eacbd6,36,49),(0x6f2e62554fb0aa,36,52),(0x13a0cb7c42aa9e,36,53),(0x1b2535f0aba8c,39,44),(0x535f90d58962a,39,50),(0xd9096046e5c9,40,44),(0x138da7e7f95c4c,43,44),(0x463d077b241aca,44,51),(0x1a4427ef31455,47,47),(0xa4632d30d3d23,47,52),(0x1a4427ef31455,48,48),(0xaaeeeafc719fe,49,51),(0x307f4a41e703e8,50,50)]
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
theorem conclusion : AffineWireTree.Solves t2802 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2802

namespace W113Vega13.C00.N2803
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2803
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2803.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x6f72bb878d8d9458,0x110101020001,[.raw 2 0x35ddffd 17 0x1320205331e3101270a1d0a1a02141e0d]⟩,⟨2,0x6e5614e1c45d64fa,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1340222020306012e02]⟩,⟨2,0x22770f7cb9f57060,0x1001010121110,[.raw 2 0x1f77757 17 0x5331e3101270a1d0a1a02141e0d013202]⟩,⟨2,0x123af2b468d61b48,0x110101021001,[.raw 2 0x35ddf7d 27 0x1300205340a330a31052f0f2e052d052c0a22021d021806140f17]⟩,⟨2,0x325d3ffbb5507fa,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x2761670d9dd4f7f2,0x101001010021,[.raw 2 0x377ddfd 21 0x1330205320531052d0a24021f0216041402100f11]⟩,⟨2,0x21ad3417f0f3bf32,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2803.length) := [(0x2012c5f25d0a7ac18,3,14),(0x11ac1a9f6d6b774ac,3,16),(0x322408e3d6a8fb9c,3,22),(0x548d44252a49e7e,3,42),(0xccc2ee7ae4bf8,13,36),(0x33971f98aa016116,13,44),(0x18d0db177ba4d61e,15,47),(0x14b1b4af4a03aa74,16,18),(0x1d3efa3fc3aa1640,16,31),(0xae58d41fff98841a,16,51),(0x29329139508ac566,16,52),(0xf1eb01e82ec057c4,18,34),(0x5d82e09713044f50,18,35),(0xc8b554ff5eb95772,18,45),(0x11b0254de858aee82,18,48),(0xd05e9d9d933ab63e,18,49),(0x5eb026ab8da6cc,18,50),(0x2a0672b8dcefb54,18,52),(0x9dd5dcd5ba556762,19,51),(0x57b32f839e0472b4,20,23),(0xc0b8c0ca3676a44,20,31),(0xe2be8842843db954,20,36),(0x132e809573d0643e,20,39),(0xb3128d38ae894f74,20,43),(0xb7c12b4596009094,20,44),(0x197acd6ef7a914b24,20,47),(0x3638cc635c8ca2e4,22,22),(0x2db03fdf742bcf5e8,22,35),(0x12efc8ba3f7541408,22,36),(0xe9b12ffbfd1d5a,22,45),(0x16b23e3026d92198,22,47),(0x176305ed0f384354e,22,52),(0xa648e5f59769bb0,23,45),(0x69bcf864d391f26,23,49),(0x2be18d45414314f0,23,50),(0x3ceae132e63abee4,24,36),(0x8f9557bc2abc13c,24,39),(0x59e7c4e58cde8118,24,43),(0x6c08355293ce0128,24,45),(0xa0f3723e023e7370,24,47),(0x1e0ee54950f4959ca,24,51),(0x1e3119d42d30a94,25,39),(0x21919a0a0f48b028,25,49),(0x10dd180fdeadcfa20,25,51),(0x5480dfc03b4f03ac,26,51),(0xa2514a0d43e34ec6,28,50),(0xaa6cfb87aefda18,29,31),(0x3873df7aef2ce1c,29,39),(0xc5b9abc29f6e6b20,29,44),(0x442aa164534ab13c,30,31),(0x566c2b09d889628,30,39),(0x48698527b704cdae,30,47),(0x382fcdfc93d4435e,30,51),(0xb43b4fd01620b75c,31,36),(0x231d95a3ab499d8a,31,45),(0x2a0034ea4f3fdd3ce,31,49),(0x62108dfbbcc4b766,31,51),(0xd4c132f1d2d92c,32,39),(0x21eff655ba8b3de2,33,51),(0x755f85e6cca5448,34,42),(0x2e8ff787e0b15cf2e,34,44),(0x19a2b311643da0a6,35,40),(0x506394d4fbcafb61a,35,52),(0x16aca739da062c22,36,38),(0x964301fea0b4d78,38,47),(0x5b5e993121d7be,39,41),(0x2bc9097e7f198ee3,39,44),(0x22bc7db186da3ba,39,45),(0x74ad1cc03bb7e,39,48),(0xe078f1ac3babe9a,39,49),(0x15b67005b542ce84,39,50),(0x7faf768b8489e0d,40,44),(0x7faf768b8489e0d,40,47),(0x27c634f1da7b4dc,42,45),(0x6de3a2f4de6e051,42,49),(0xd3f263bb750e22b,42,51),(0x80f9cefda90372b7,43,43),(0x9af532ec08abf7ef,43,45),(0x127a5c56b58b6d12,44,45),(0x6d57384545ec2b54c,44,49),(0x23b8f74a66df1a77,44,51),(0x37746559ae78a8a70,47,49),(0x30f8c4d536a5244c4,49,51),(0x16d9b7071c15e4e1e,50,50),(0x20222d7aa35546856,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2803 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2803

namespace W113Vega13.C00.N2809
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2809.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xa52af08ef1b6e0857d8440,0x210010000111,[.raw 2 0x3df7fd5 24 0x138024b3432304b2d4b2b042806270a211e181e1201e113]⟩,⟨2,0x44c0ced127ffe44d4cbd74,0x120010000111,[.raw 2 0x37f7fd5 12 0x1380201330130012d020908]⟩,⟨2,0x21ead3c2a6b5d308b2f57c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x23fc82fb71a1dc3a51b9cc,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c0201360130012d020708]⟩,⟨2,0x40fbfdfd8701e3fd0c36ac,0x110101021001,[.raw 2 0x35ddf7d 17 0x130020a380f2d021b021a0418020f0f0d]⟩,⟨2,0xa455cef4330e6c8517e4e,0x110101020001,[.raw 2 0x35ddffd 21 0x1320205381931052d01270a1d0a1a02180a031e11]⟩,⟨2,0x3634a232e85276ecc47f60,0x120101010001,[.raw 2 0x37dddfd 12 0x1320201360133012d020308]⟩,⟨2,0x74b319a692fc50a81feb2,0x1021101111000,[.raw 2 0x1f5d57f 12 0x1330130012d020908013802]⟩,⟨2,0x2d6417e751aa7f19a5275e,0x1001010121100,[.raw 2 0x1f7775f 25 0x131020904053805320530052d0a240221041d021902101413]⟩,⟨2,0x31bd7799ac3195b2ea545e,0x100100121100,[.raw 2 0x37df75f 14 0x12b0201370132012d020902070a]⟩,⟨2,0x209d86372d147cc39cdcca,0x1021010100110,[.raw 2 0x1f777d7 10 0x1360133012d06013002]⟩,⟨2,0x157f2d6b5de7bf795f388,0x1021010101110,[.raw 2 0x1f77757 12 0x1360133012d020308013202]⟩,⟨2,0x5eecb88f95e7f1ff5ae4c2,0x1020010100110,[.raw 2 0x1ff77d7 12 0x1380133012d060130020904]⟩,⟨2,0xb5e72633283183b6c7256,0x1001010121110,[.raw 2 0x1f77757 21 0x5381931052d01270a1d0a1a02180a031e11013202]⟩,⟨2,0x6e16339486cc304d282c2,0x110101020011,[.raw 2 0x35ddff5 25 0x53805320530052d0a240221041d0219021014130131020904]⟩,⟨2,0x8223905b61a018dbc1282,0x1021101110000,[.raw 2 0x1f5d5ff 14 0x1330132012d0209080138020304]⟩,⟨2,0x4e017f6f2c8d1414e7bbd2,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2809.length) := [(0x4c37a2f4d6558d29b5f880,13,31),(0x2acd07ed3ceda4d029aae,14,39),(0x817c10ee23e5e02bc092ae,15,44),(0x326465246bd8de33da287c,16,18),(0x5015c541b08f8acd2c1b40,16,52),(0x5562dd983de9695347d7c4,16,55),(0x2d9afc7556aa282f38db8,17,39),(0xc4bcddcae88fa5dae6e858,17,43),(0x186065fbd11d50465309a76,17,45),(0xaa25707998771e51b613e8,18,35),(0x4c801d8be98888054438,18,39),(0x1aefbd42bd26bb782aa202,18,45),(0x34fda4e7ccdc9cb3254366,18,52),(0x4fd922a83d94d979891d86,19,55),(0x16f2a079b0cf41c5d72314,20,23),(0xd03a1c307c7621debdf5c,21,25),(0xb36b8e5fc70dbac87b95ac,21,36),(0x115d8a625274bea5b227e6,21,39),(0x3f65ca6872f960feb2d06,21,40),(0x12dd00791b12ded428df7e2,21,47),(0x38e9926cf022e866b98254,21,49),(0x3db153d09dfae1f02dbbc,22,25),(0x6bcf5b1fd45ec1542ef21c,22,36),(0x10d8ee5b4ad5b577266a76,22,39),(0x97bc8826518f836c05672,22,40),(0xe049cbd70bcd0652fd9d6,22,47),(0xb65d004eda43d016b380,22,52),(0xbabf6902a8fe1f252a4,23,24),(0x9d5cc72b001d2377e366e8,23,29),(0x214aae0f5f65fcf2731454,23,32),(0xb180f378e679acdbebdd4a,23,47),(0x5830b776cc3e901f36292,23,54),(0x6d88aa94e07a4c94af111e,23,56),(0x5ab130cbee511f7ca2dcd8,24,24),(0x34eb46fe9cbe22ce74c578,24,25),(0x207d5f9a5391f6a6e63268,24,30),(0x21010d75171e4ceb21e884,25,25),(0x2d5b8014993d81618166a0,25,31),(0x454020a684eb45024e0e4a,26,45),(0x8040868c892e245efd8e6a,26,49),(0x74f0f04c4d339a1c90f8b0,26,55),(0x31d3f247d2fc0f012e619c,27,30),(0xe8d5d4cd4d93f8246c97e,27,39),(0xd935b64550434cdbd971d4,28,50),(0x67e6ab4fd17cf9cbe59ef0,29,29),(0x101b0dfa6460a8ee4bf334,29,39),(0xa5849fba70ca747ee788,29,40),(0x4e2537904446984ac0ee70,30,31),(0x922b57bab2f022a4f1ab28,30,44),(0x58c303ab5033d800d1cd2a,30,55),(0x89364008d7624ddd88bd2,31,38),(0x2665fb007c3028472a7e0e,31,46),(0x371c25277acb1efda46eb8,32,44),(0x8419767665906723488338,32,52),(0x3541c854e8b651aacd4946,33,49),(0x25990df2f87a9ed5c2b676,33,52),(0x144e66bf252bf99f82c9a,35,42),(0xaf956beafbd0fd5d45d12,38,43),(0x65935e2f04ffa1386c7b9,38,44),(0x98cd0982931f078b0394e,38,50),(0x443d47d50bff898dad66,39,42),(0x2ec9159861274552dd8d7e,39,44),(0x4c35ed5de1545bf2ae645,39,52),(0x14df799cd1e8c0115cd19,39,54),(0x13d66c397937e58b45eb13,40,45),(0x7d38f7684dc48c1e629f8,40,50),(0x86b96b65d5aba7de48c0b,40,54),(0xa5c6b7d1b858055a02803,41,55),(0x38e592e804a48c66f2780,41,56),(0x174f4644732cfec7c2d46b,42,43),(0x3190c322e09ba668a846fb,42,45),(0x5a2db2a44858b4a58869c,42,47),(0x1a1fa997578ceb8c5b5b13,42,49),(0x1dd4aa24b70b1d67f3ee92,42,56),(0x228273154466a9dda41c8f5,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2809 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2809

namespace W113Vega13.C00.N2810
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2810
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2810.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x31d1bd0ddc92a892936c,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1380136012c06012e02]⟩,⟨2,0x1edb83ec22fa7304d3fa,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13802012e02]⟩,⟨2,0x36788d17cc4b443f124,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c0201360130012d020708]⟩,⟨2,0x5aa99056d5e275e0d76,0x110101020001,[.raw 2 0x35ddffd 23 0x1320205361e31052d01270a1d0a1a02180a030a012313]⟩,⟨2,0x20c1b318a170e08a2e56,0x120101010001,[.raw 2 0x37dddfd 12 0x1320201360133012d020308]⟩,⟨2,0xab5cfee0187825091f8,0x120101011001,[.raw 2 0x37ddd7d 10 0x1300201360133012d06]⟩,⟨2,0x8613c06e1f60d08a1ce,0x2010010001111,[.raw 2 0x3df7f55 23 0x13702193832344b32322f192d322b012a04270a186413]⟩,⟨2,0x79f9e5fd21580dd4c5a,0x110101020011,[.raw 2 0x35ddff5 25 0x5370a32052d052b021f041d021902100f1101380136013106]⟩,⟨2,0x243251fc4a7af293fe2a,0x1021010100110,[.raw 2 0x1f777d7 10 0x1360133012d06013002]⟩,⟨2,0xd3c8fa8e4e84b1b7ed0,0x1001010121110,[.raw 2 0x1f77757 23 0x5361e31052d01270a1d0a1a02180a030a012313013202]⟩,⟨2,0x188a6eadcc6cd2523d5a,0x110210000111,[.raw 2 0x35f7fd5 6 0x13502013802]⟩,⟨2,0x11c7d766e2867fe4d162,0x111011020011,[.raw 2 0x3575ff5 12 0x1360130012d020708012c02]⟩,⟨2,0x2228d2c57411ec5f5690,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0xd72fd31d22d235fec96,0x1020110101100,[.raw 2 0x1fd775f 10 0x1330201360130012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2810.length) := [(0x3df8a353d22766e23ed8,3,16),(0x137d13d8809cce7341d8,3,40),(0xdd8defc45d5e231654,3,42),(0x9340d8051f74361e700,7,25),(0x71569f09ef864b56dd94,7,31),(0x94329bed7f29b0f5d94,13,31),(0x4547646e46de2506b4a,14,55),(0x1b35fb98177bd98b1d6a,15,43),(0xfc3f07827924da3bbe4,16,52),(0x9670f2943afd965d22a,16,55),(0x35e9b82c81e07322f248,18,34),(0x4de53fe9456dc77d31c,18,35),(0x5663b54877b0150571b2,18,43),(0x7536e6d53d4470b112a0,18,45),(0x93fdef70f00b09cd787c,18,49),(0x2dc965b3ff5e1de52fa,18,55),(0x1db4877076ba2baedf5a,20,43),(0x2f0e1d6eb4d973bf9a3a,20,47),(0x7f8a39fd035c4750d9c,22,39),(0xa590cfbd2b0ef4dfbd5c,22,47),(0x1336f01123637ffb34e2,22,55),(0xd13195de7d7a9a3958,23,30),(0x42ed50c6e57f285c0902,23,45),(0x14f598999ce801e99fea,23,49),(0x367d71e945ea9cc6171e,23,50),(0x2ec167e608dcb4991da8,24,34),(0xc144c8f7f30dcfe7ecc,24,36),(0xa6e39c3cd849f3baf968,24,45),(0x59f9b4a8bc79049c0320,24,47),(0xc497816a7fa7da3d654,25,31),(0x105af8d8088c8415e53c,25,47),(0xe3cf7dbeced8b419c66,25,49),(0x317a2bcd99ce8b366300,25,50),(0x5e234c5efcfb01e7266c,25,54),(0xb6c183d214ab4e6450,26,36),(0x44f63f6810a707658e6,26,47),(0x11f4d1e69b0ae0cb03a0,26,49),(0x33ed316870060e50fd4,27,36),(0x3fb48511efbadea096a,27,39),(0x3dc93679757113cfc456,27,45),(0x38724cb4fd495042a5fc,28,36),(0x43daede2a91068d1f4a,28,47),(0x199d6f090a9eecc2015e,28,50),(0xe57afd1e01c13dcebd6,29,47),(0x19e39126f9bb07333f44,30,31),(0x22952fd103388b544460,30,47),(0x143f7cfbb956c98f4828,31,36),(0x5befd76a16b49fe2ce60,31,49),(0x8a417c02a902a7309088,31,53),(0x26a11f8fd3d2b1ed807c,33,43),(0x1ed2d2981ca95dc68eda,35,42),(0x304eeb3f71826b036dd6,35,44),(0x204632ee62fe7c4103380,35,52),(0x1a0ae1258036df429cadc,35,55),(0x1ffcdac9f22176938d084,36,54),(0x474ba05d7f7264f1b76,38,43),(0x66ff139268f6100724e,38,47),(0x28b7ac0ba17089c913,39,39),(0x1b86e78e0cb1e27751,39,42),(0xb53ffd8fdf2927c3269,39,44),(0xefdda78df0e38992ce6,39,45),(0xe0848fba0c648eca5e,39,52),(0x5c3d1a35a0cad6f06b5,39,54),(0x59c5e0e6b1d3bce22b0,39,55),(0xbe10b762ee64226762,40,43),(0x57eda42a06134a435b8,40,45),(0x560574f920ae8a4bfb9,40,47),(0x364de4a6159202710c6,42,43),(0x1e40b2c210671f2925b,42,45),(0x136bff76a31b5a86a2a,42,49),(0x16119035874a7116465af,44,49),(0x995ae1a76df7d9364e41,46,52),(0x10bcafc7d0d9977f00572,47,54),(0x98ede72a8421a1d239c3,48,48),(0x11866bdc58fc4254952b5,52,52),(0x3547c96b3316a5b07a7f,52,55),(0x7a06f1bd1bbd5b5a25c1,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2810 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2810

namespace W113Vega13.C00.N2812
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2812
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2812.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x60c00e36d840eb387704,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x66cc0a6f14d99f5c366a,0x1001120111000,[.raw 2 0x1f5f57f 19 0xa380a24011d011b0118011401120a0f012e02]⟩,⟨2,0x5495188b44ac399759e8,0x120101011001,[.raw 2 0x37ddd7d 10 0x1300201360133012d06]⟩,⟨2,0x55d206816c632e0c6edc,0x1021010101110,[.raw 2 0x1f77757 12 0x1360133012d020308013202]⟩,⟨2,0x5acf86717116993f832c,0x120101010001,[.raw 2 0x37dddfd 12 0x1320201360133012d020308]⟩,⟨2,0x3e8e97545ec77e92da80,0x1021010100110,[.raw 2 0x1f777d7 10 0x1360133012d06013002]⟩,⟨2,0xa0cf5451468ea330050,0x1001010120110,[.raw 2 0x1f777d7 21 0xa360a350a31192d021b021a0418020f1911013002]⟩,⟨2,0x13c6f12a15c98094c21c,0x1020101111000,[.raw 2 0x1fdd57f 10 0x1330130012d06013602]⟩,⟨2,0x170e65e3e9d17dcf36ca,0x111011020011,[.raw 2 0x3575ff5 19 0x53805360220021f021d0219020d0a0f012c02]⟩,⟨2,0x42e696b1628153a1476e,0x110101020111,[.raw 2 0x35ddfd5 17 0x1931052e052c012a0a210c1d1e0d013802]⟩,⟨2,0x1a0299b8d53db18af0e2,0x110121000111,[.raw 2 0x35ddfd5 21 0x1931232e012a012946240a210a1f181b7811013802]⟩,⟨2,0x1f21adfacbd207c7a1a8,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0x2ded8416311ca757364a,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x198bbbef089994475c58,0x110120000111,[.raw 2 0x35dffd5 8 0x135020138020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2812.length) := [(0x33bea5c83fb30243412b0,3,16),(0x18d133da5392033899020,14,34),(0x282c9a7a744042dca87b8,14,35),(0x653a8944b09eee58088,14,39),(0x5421ca58d7549d71e17c,14,45),(0x16935fdc75f1a103dfc40,14,52),(0x1ff77af7fa9f3ac15dc8,15,43),(0x8d88a1761ec171ae6b3e,15,44),(0x5f4463fb97945875204c,16,31),(0x1317a3779436355bd688,16,43),(0xa546033b801f9ed8f3d4,17,34),(0x2b725be875509509177c8,17,36),(0x16fa17e1d538642bb1ec,17,52),(0x65efca60fecf604aa06,17,56),(0x21006435a8f274ea2e3a0,18,35),(0xcb996d943bf8e7027622,18,43),(0x1c86cb5c8d11ca2dd096a,18,45),(0xd6918222047dae29d37a,18,46),(0x143e4504c17cd1e811136,18,49),(0xa920920a805756821bfa,18,50),(0xb7831dc83ad855800082,18,54),(0x1a2c22c84613ea6e2baa0,18,56),(0x1de99593f56460b9088,20,39),(0x23656264e5f3a4e4ed6e,20,44),(0x5fa568713f09d6354e10,22,35),(0x3dc7d2199277b064196,22,39),(0x9df5c6c2d5728096a7c,22,42),(0x32a4911b7f7a092e564,22,49),(0x2ccec735290a7d31086e,22,50),(0x2cff323680f76f2cc046,23,45),(0x4cf6ad2e7b96a9ee1e0e,23,50),(0x8526d55144587827efc4,23,56),(0x228707df19d9470e66e8,24,29),(0x3e04a8465eb21dd6013c,24,45),(0xa8eb79d01821d6a0fa20,24,55),(0x1209ba5a68ed54b4f818,24,56),(0x4a33b8c6ca32dd2eb4f4,26,44),(0x673e5ed71f9806057bea,26,56),(0x2b79dcd67d8c1ec1541cc,27,36),(0x18bfeb91d8c0d5806d7a,27,39),(0x294b5c5f8346079d50d4,27,45),(0xd19fc93798343f42e612,27,56),(0x60fdc41095796a201ed8,28,50),(0x67a9adc289cc4ad3082a,28,56),(0x3e5a1bf38b3aacdfe2,29,39),(0xacea542f09ef256a2168,29,44),(0x1492125a5207d500e170c,29,50),(0x1cbf2a1944be66221f612,29,55),(0x1a3340804ca74aa2d03ec,31,35),(0x72049a3edfad24cb0f6,31,45),(0x1005a953ccf0d4e951494,31,46),(0x11ffdebbe21710b48ab0,31,48),(0x355953243aeae5aadfe9c,31,50),(0xb801d5e29271cfdb28a6,31,52),(0x1684324d80c8011e4f09c,32,36),(0x99fad6715236add36f86,32,44),(0xf8e1e71dc20634f64d20,33,52),(0x1cda2dc96a3f31860b78,33,56),(0x3c22197aba2971a60d82,35,42),(0x169cec7983ede1f024c4a,35,46),(0x9ddd2861be0493bef4a,38,44),(0xfa1b8405126559b084,39,42),(0x16f881ee3710a81792a0,39,44),(0x102f7888cbee09ef221c,39,45),(0x14d0e952b28915dcb5,39,53),(0x4c5110b79355345e524,40,56),(0x15d379f21e5867def97b,41,44),(0x1a1ee7b1301a73d03b9b,41,56),(0xf51bf9b611258e3319a,42,45),(0x1fb4d7bf4a0483b2a600,42,54),(0x3f3df7163b081fd0e2a,42,55),(0x2c99041c3c0d58ce685,42,56),(0x4f2ee38cc3ff8f431ed5,43,43),(0xc7b7a1c14f58fb22181c,43,44),(0xad1d51b326d18e38b57,43,47),(0x4ddd8448071f8db7e269,43,49),(0x1104c8e74fd31476c9b80,52,52),(0x2d51b22b6d7b7a5e6cd9,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2812 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2812

namespace W113Vega13.C00.N2813
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2813
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2813.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,50322,0x120101010001,[.raw 2 0x37dddfd 12 0x1320201360133012d020308]⟩,⟨2,0x2263d,0x120101011001,[.raw 2 0x37ddd7d 10 0x1300201360133012d06]⟩,⟨2,3525,0x1001010121110,[.raw 2 0x1f77757 23 0x5361e31052d01270a1d0a1a02180a030a012313013202]⟩,⟨2,0x2d531,0x1021010101110,[.raw 2 0x1f77757 12 0x1360133012d020308013202]⟩,⟨2,0x33fe5,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,2760,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c0201360130012d020708]⟩,⟨2,88212,0x111011020011,[.raw 2 0x3575ff5 12 0x1360130012d020708012c02]⟩,⟨2,44632,0x1001010111002,[.raw 2 0x1f7757f 8 0x12f020304013802]⟩,⟨2,39186,0x110101000112,[.raw 2 0x35ddfd7 8 0x13802012f020304]⟩,⟨2,0x1b606,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304012f02]⟩,⟨2,53216,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,66538,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2813.length) := [(4219,0,0),(8533,0,1),(8774,0,2),(9595,0,3),(8454,0,4),(8313,0,5),(8630,0,6),(8201,0,7),(8602,0,8),(8027,0,9),(8707,0,10),(8564,0,11),(8648,0,12),(4259,1,1),(8499,1,2),(7985,1,3),(8257,1,4),(8948,1,5),(8197,1,6),(8876,1,7),(8168,1,8),(8937,1,9),(8364,1,10),(8297,1,11),(8694,1,12),(4279,2,2),(7866,2,3),(8392,2,4),(8703,2,5),(8212,2,6),(8867,2,7),(8248,2,8),(8695,2,9),(8207,2,10),(8694,2,11),(8337,2,12),(3759,3,3),(8883,3,4),(8082,3,5),(8534,3,6),(9073,3,7),(8636,3,8),(8082,3,9),(8837,3,10),(8686,3,11),(7535,3,12),(0x147d20,3,16),(0x3cb62,3,39),(0xf3a82,3,43),(0x16b7dd,3,44),(0x5324c8,3,47),(0x13844f,3,49),(0x715e9c,3,50),(0x1ef5a3,3,52),(4251,4,4),(8612,4,5),(8387,4,6),(8695,4,7),(8533,4,8),(8478,4,9),(8539,4,10),(8512,4,11),(8392,4,12),(3801,5,5),(9248,5,6),(7788,5,7),(9042,5,8),(7882,5,9),(8708,5,10),(8945,5,11),(8166,5,12),(4014,6,6),(8951,6,7),(8020,6,8),(9154,6,9),(8519,6,10),(7782,6,11),(9004,6,12),(0x1c0b0,6,52),(3920,7,7),(8942,7,8),(7945,7,9),(8456,7,10),(8995,7,11),(8302,7,12),(4118,8,8),(9003,8,9),(8241,8,10),(8304,8,11),(8574,8,12),(4060,9,9),(8654,9,10),(8801,9,11),(8306,9,12),(0x68782,9,45),(0x39366,9,47),(0x81666,9,52),(4454,10,10),(7727,10,11),(9040,10,12),(4493,11,11),(8207,11,12),(4286,12,12),(75161,14,16),(0xd9cd9,14,34),(0x34b44,14,35),(0xa0e86,14,36),(0x1f89e,14,52),(36951,16,31),(0x2c7ea,18,43),(0xd9d02,18,45),(0x84e2c,18,49),(0x7b5cd,18,54),(13830,21,39),(10859,22,39),(0x44b3c,22,49),(5047,22,50),(21708,23,34),(0x473a0,23,50),(0x76186,24,34),(2006,24,39),(76368,24,44),(37530,24,45),(16657,25,39),(4811,27,39),(2052,28,39),(17960,29,44),(96038,29,55),(5105,30,39),(0x6e26e,31,35),(0x3ded1,31,50),(0x6e6bf,32,36),(982,32,39),(0x96c70,34,49),(92023,34,50),(0xbc6f4,34,55),(0xb4864,35,47),(0x31a16,35,50),(0x993be,35,54),(0x1d36f6,36,46),(0xff96c,36,48),(0x10a43a,36,49),(0x124bd5,36,54),(0x198f55,36,55),(2691,39,45),(9989,39,54),(25632,39,55),(0x6843f,43,44),(0xfb283,43,48),(90313,44,47),(0xc0d61,44,55),(0x16106b,45,47),(0x67149,45,54),(0xc908e,46,52),(0x76e0c,47,48),(46702,47,55),(0xb64e5,49,52),(24681,50,51),(0x76aa2,50,55),(0x86cd0,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16436,![2,0,2,0,-2,3,1,0,-4,-4,0,3,1]),(89,![11,-29,-30,-1,-11,40,-17,27,2,20,10,-1,-27]),(753,![20,-16,-14,40,22,-14,3,-3,1,-15,5,2,-4]),(2130,![40,13,-35,-35,12,-26,26,0,-34,26,4,14,1]),(13187,![4,2,3,0,-3,0,-1,0,-3,-3,1,1,2]),(964,![40,16,34,1,-32,0,-6,4,-28,-29,11,11,17]),(184,![4,2,-15,-7,-1,-1,18,-13,-6,2,32,-40,27]),(2265,![7,-17,-9,3,-10,40,-32,34,-23,32,-10,-18,13]),(827,![32,-25,-18,40,18,-8,-6,12,6,-20,14,-8,-18]),(3114,![17,-6,-11,-40,2,-4,1,13,1,-4,7,2,-18])]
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
theorem conclusion : AffineWireTree.Solves t2813 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2813

namespace W113Vega13.C00.N2814
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2814
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2814.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x814a108,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x697baa2,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0xa3dd869,0x1001102111000,[.raw 2 0x1f5f57f 8 0x136020904012e02]⟩,⟨2,0x72b32d8,0x110101020001,[.raw 2 0x35ddffd 10 0x1320201310209020106]⟩,⟨2,0x63ee2ff,0x1001010121110,[.raw 2 0x1f77757 10 0x1310209020106013202]⟩,⟨2,0xebcbad,0x1001010121100,[.raw 2 0x1f7775f 12 0x13102090401350130012d06]⟩,⟨2,0x3d733c5,0x110101020011,[.raw 2 0x35ddff5 12 0x1350130012d060131020904]⟩,⟨2,0x5d0b14,0x110101021001,[.raw 2 0x35ddf7d 12 0x1300201350131012d020908]⟩,⟨2,0x45ac74d,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020136020904]⟩,⟨2,0xd3758c,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0xaf838b8,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2814.length) := [(0x2470d,0,0),(0x48d79,0,1),(0x48cfd,0,2),(0x48bd5,0,3),(0x48a94,0,4),(0x48b60,0,5),(0x48a31,0,6),(0x49089,0,7),(0x48cd3,0,8),(0x48d34,0,9),(0x48dcf,0,10),(0x48ac3,0,11),(0x4894f,0,12),(0x5078cb6,0,39),(0x2447a,1,1),(0x489c2,1,2),(0x48b2d,1,3),(0x48be5,1,4),(0x48bd2,1,5),(0x48e24,1,6),(0x489f8,1,7),(0x48d2b,1,8),(0x48ef8,1,9),(0x48f3a,1,10),(0x48cac,1,11),(0x48af8,1,12),(0x24421,2,2),(0x48b7f,2,3),(0x48d47,2,4),(0x48cae,2,5),(0x48c84,2,6),(0x48844,2,7),(0x48ea9,2,8),(0x48d62,2,9),(0x48edc,2,10),(0x48c28,2,11),(0x48bfe,2,12),(0x245f2,3,3),(0x48cc0,3,4),(0x48c05,3,5),(0x48c72,3,6),(0x48b6d,3,7),(0x48cac,3,8),(0x48c96,3,9),(0x48c9d,3,10),(0x48c85,3,11),(0x48c1c,3,12),(0x4398bcb,3,16),(0x28bb8f38,3,18),(0x102d6ac3,3,31),(0x15f0f9ce7,3,36),(0x29e57a6,3,39),(0xb42b456f,3,44),(0x613426af,3,47),(0x58fb2331,3,49),(0xac432aff,3,51),(0xaeadfe92,3,52),(0x70981d77,3,54),(0x24624,4,4),(0x48c8d,4,5),(0x48c51,4,6),(0x48b64,4,7),(0x48b02,4,8),(0x48bf6,4,9),(0x48a8f,4,10),(0x48cc5,4,11),(0x48ded,4,12),(0x24637,5,5),(0x48c69,5,6),(0x48c40,5,7),(0x48c78,5,8),(0x48b7a,5,9),(0x48ba6,5,10),(0x48b57,5,11),(0x48c29,5,12),(0x24466,6,6),(0x49099,6,7),(0x490b6,6,8),(0x48b77,6,9),(0x48c76,6,10),(0x48890,6,11),(0x48976,6,12),(0x242a9,7,7),(0x488ba,7,8),(0x48d28,7,9),(0x48dd0,7,10),(0x490b5,7,11),(0x48ec4,7,12),(0x2e3ee6d,7,22),(0x24250,8,8),(0x48957,8,9),(0x48777,8,10),(0x490ac,8,11),(0x49146,8,12),(0x24532,9,9),(0x489ec,9,10),(0x48d9e,9,11),(0x48d40,9,12),(0x4491b4b,9,16),(0x3b690be2,9,35),(0x773f6fbb,9,47),(0x4f53d70e,9,54),(0x24536,10,10),(0x48db2,10,11),(0x48d3e,10,12),(0x1b256455,10,47),(0x2448c,11,11),(0x4885a,11,12),(0x244a8,12,12),(0x32194fef,12,47),(0x2f711e6,13,44),(0x3bd3b8f,14,43),(0x1eebbdc6,18,29),(0x682072d9,18,35),(0x6bb8fd5,18,45),(0x2ce72d4,18,48),(0x3586f226,18,49),(0x99cc89,22,39),(0xc7fc0ef,22,45),(0x4143ae5,22,47),(0xbbebaf8,22,49),(0x2fcb6320,24,34),(0xc1df41d,24,35),(0xa3a8a21,24,43),(0x6d3cede,24,45),(0x3871e01,24,47),(0x4420d0,26,39),(0x277bf9,27,39),(0x32dc921,27,45),(0xa059763,29,35),(0x877c81,29,39),(0xf660517,29,43),(0x70c807d,29,44),(0x69e8cec,29,50),(0x2b6a4b0,29,51),(0x15cbbb84,29,54),(0x21ea6c82,31,34),(0x9e77c,31,39),(0xfec090,31,43),(0x393012b0,35,44),(0x445af58a,35,52),(0x68272d46,35,53),(0x5d3bb644,36,43),(0x49ca4a,38,47),(0x42c319,38,54),(0x19738e0,39,43),(0xf90c4,39,44),(0x35885b9,39,45),(0x16ba60e,40,54),(0x91a88,42,45),(0x1aed389,43,50),(0x139c46ae,43,51),(0x11005bc2,43,54),(0x37c0471a,44,47),(0x3ae1e82e,44,49),(0x25ea3246,45,47),(0x6cd6c87,45,53),(0x11e7e266,47,47),(0x622310c,47,48),(0x158a2759,47,49),(0x4529a98,47,54),(0x12e43d3e,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x10c0ab,![1,12,15,0,-2,-14,12,27,-2,4,-40,13,-6]),(17872,![11,-24,1,0,-3,-4,37,-35,-40,11,-6,33,22]),(0x28ffc0,![40,9,-8,0,-18,-11,-2,19,-13,11,26,11,-18]),(0x64aed,![1,-32,-34,-6,8,3,-2,-18,40,26,40,-14,-19]),(0x7bac1,![4,-15,-9,10,17,-12,1,-34,-32,17,-5,40,24]),(0x45c8a96,![1,-4,-2,0,1,0,-1,-1,2,-1,3,0,0]),(0x36aab,![25,8,0,40,-11,4,-14,11,-20,-9,12,-6,4]),(0xd633e,![15,1,-21,0,2,4,9,-40,-18,-6,3,25,24]),(0x3756a4e,![1,1,2,0,-1,-2,3,3,-3,2,-4,3,0])]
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
theorem conclusion : AffineWireTree.Solves t2814 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2814

namespace W113Vega13.C00.N2816
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2816
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2816.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xb50bf8196c9bd62e2,0x1001102111000,[.raw 2 0x1f5f57f 19 0xa350a24011d011b0118011401120a0f012e02]⟩,⟨2,0x104043a479c0b7c7e,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x3dcea2f0a28bfa4b0,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c02053605350a2e052b021d041b0216020e0f11]⟩,⟨2,0x6df55b98915930ec,0x1000100121100,[.raw 2 0x1fdf75f 24 0x12c026936692e01280a200a1e341d0a1b141a140d019b13]⟩,⟨2,0x4cada198d2ac2e5d2,0x1001010121110,[.raw 2 0x1f77757 25 0xa3605340531052e052d052b0221021b021a04140f15013202]⟩,⟨2,0x50c1168615d68ea22,0x110101020001,[.raw 2 0x35ddffd 25 0x132020a3605340531052e052d052b0221021b021a04140f15]⟩,⟨2,0x1047eccf9c3485c5c,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0x7bbcdc19649d69a3e,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0x253c5bb2fb9948076,0x110101020111,[.raw 2 0x35ddfd5 17 0x1931052e052c012a0a210c1d1e0d013602]⟩,⟨2,0x25064478025ff9738,0x110101020011,[.raw 2 0x35ddff5 25 0x132020104053605350a31052b021d021b02180216020e0f13]⟩,⟨2,0x30e30f3244109f714,0x110121000111,[.raw 2 0x35ddfd5 21 0x1931232e012a012946240a210a1f181b7811013602]⟩,⟨2,0x2149ff6f56fc77b8c,0x110012000111,[.raw 2 0x35f7fd5 19 0x12e020a350a24011d011b0118011401120a0f]⟩,⟨2,0x1fda62b17316731ee,0x110110200111,[.raw 2 0x35d7fd5 30 0x19335a2e192b012a022901822402e8220a210a1f241b0a1a01cd17013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2816.length) := [(0x3c9d47d477ef39384,1,31),(0x89f29dd2cc9915074,3,16),(0x132a9607ed67ce699c,3,19),(0xec5934d530802af2,9,42),(0x1c88e4491c78aa840,14,14),(0x21008efb9a49a44644,14,34),(0x523b0657349f91d52,14,54),(0x166f9d2dd49258a0e,15,43),(0x9d668e2764362ac8e,15,44),(0x8a347571412168c9c,16,22),(0xa3cf9af60ed0edbd2,16,43),(0x2c40a7408c103a67e,16,44),(0x195b063db4eb61208,16,48),(0xdd85b9291dc5e4c90,16,52),(0x1afb4aaca3f306c3a,16,53),(0x2e555934516042f6cc,18,35),(0x110bea84af35d348aa,18,45),(0x56a3b1087ebc2c3d2,18,48),(0x65e2043085b9b5192,18,50),(0x565359da76bc3c5ee,18,53),(0x92347f00865cadb0a,19,43),(0x489cf23a1e471b770,20,21),(0x711466962baad4884,20,35),(0x10c5e52c3c66519fde,20,53),(0x1f0c0da11466b7d64,22,29),(0xf55982dbab483e87c,22,36),(0x885b954a3e45a290,22,40),(0xe0b469c37797590,22,42),(0x9f43ed773f703f9a6,22,47),(0x6aa3fb9dbc9de8cae,22,50),(0x68b437c941a1577b4,22,51),(0x611b1344f66b77160,22,52),(0x1a10fae570cde72874,23,54),(0x1c932d021667fabc0,24,34),(0x113ccd159131bdeffa,24,43),(0x51588f2925cd7eec8,25,54),(0x3b774ed5a8a1cd3b8,26,54),(0x93574c9e7a7f0864,27,39),(0x8edc7defdedae913c,27,43),(0x176b125f918867b1ba,27,45),(0x339102f1fdb266224a,27,46),(0xaea0abc67ca50ccf4,28,36),(0x79db2955b4df6afc,29,39),(0x2d5abdd918b68db4,29,40),(0x1a6a1f77846e6a5a0,29,42),(0x6ef2123266a97d9a,29,43),(0x1bfb9d0db7fc8075f2,29,50),(0x7256df84b1f3dec92,29,51),(0x2fbb44fa0ca7cd5d6,29,53),(0x2fe8049861294510c,31,31),(0x918d50d6195524b1c,31,34),(0x14d45c8c5b6f9ad548,31,36),(0x69a8cf01788d62992,31,43),(0x89b122c89f99602c,31,45),(0xb3051130f2e1c9b34,31,52),(0x9111b48e80e0333c8,32,36),(0x942ebaee9a26276fa,32,44),(0xea13eb19a6da15ea8,33,34),(0x269985183d175f288,33,52),(0x4f1ef8a6bd12479fa,33,54),(0x267e2e7dab5941c8,34,40),(0xf214b116f234f55d2,35,52),(0x4860c0d837d0b3a20,36,39),(0x4a4a2b41babdccb0e,36,53),(0x984aaea21b4958e1,39,44),(0x82d170e69a1cd487,39,50),(0xb3188c5687b16995,40,44),(0x224645187fe8ea4d8,40,50),(0x177fd1b1f05a43fc0,41,43),(0x25d514f228a5fd00f,42,54),(0x1588f153f50700df9,43,50),(0x9a936d9f56161dab8,43,52),(0x342e2053deac9d1ccb,46,52),(0x243f6d441360530e1b,48,48),(0x16b9e50a23d093f31,48,52),(0x133667b821f21a448d,49,52),(0x2f5515f09eaff441e6,52,52),(0x386cedbd475cd7f345,52,53)]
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
theorem conclusion : AffineWireTree.Solves t2816 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2816

namespace W113Vega13.C00.N2817
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2817
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2817.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x19d701603a2519fd8435f7e68,0x1001102111000,[.raw 2 0x1f5f57f 19 0xa350a24011d011b0118011401120a0f012e02]⟩,⟨2,0xce08f78fba0838a2b1ebf624,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x7aa928f4e505a544da444c24,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x1f926927a48d2168bc419a78,0x110101020001,[.raw 2 0x35ddffd 10 0x1320201310209020106]⟩,⟨2,0x150a8faee4c18e68bd4f46b88,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,0xd90d0d1e1c65f451d4d0dc94,0x1001010121110,[.raw 2 0x1f77757 10 0x1310209020106013202]⟩,⟨2,0xf2cd6a1fe4bdd173f53320c,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013402]⟩,⟨2,0x8c51df107574fe2614edfe4,0x1001010110002,[.raw 2 0x1f775ff 8 0x12f020136020304]⟩,⟨2,0x418b20e3808a126bbb042e7c,0x1001010111002,[.raw 2 0x1f7757f 8 0x12f020304013602]⟩,⟨2,0xd923a5acf370b71b431cc3ec,0x110101020011,[.raw 2 0x35ddff5 10 0x1320201040131020904]⟩,⟨2,0x8a1987800078ac8484971aec,0x110101000211,[.raw 2 0x35ddff5 8 0x136020131020904]⟩,⟨2,0x490df1fff36de637ccd7366c,0x110012000111,[.raw 2 0x35f7fd5 19 0x12e020a350a24011d011b0118011401120a0f]⟩,⟨2,0x2122af65568e3d312fa0573c,0x1000010121110,[.raw 2 0x1ff7757 10 0x1310201040132020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2817.length) := [(0x38ad7fa66cbd7877341467cf0,3,16),(0x11983db1f4545c750f6e66ab8,3,18),(0x274525c54ede66a53ef2dfa1f8,3,36),(0x96b5dc838b7473e35024ec04,3,40),(0x44fbe16fba3ed35ecc244fbe8,3,44),(0x16be0817c28af827a1ce1e991c,3,50),(0x648c0ae0f88a3f7344127bbd4,3,52),(0x11e1c11d4f30ff8577b449bc60,9,45),(0x3bbfedce5bf4add36310abb10,11,36),(0x966a2ae4c1247cb970db05a0,11,44),(0xcb1e406854fd532e5709651f0,11,52),(0x72a26080c8e814109b6b6090,13,18),(0x166bc588e76e2c2914005f84,14,29),(0x12a093439c9952b3d0b932a00,14,34),(0x9d59345cfd9c37d977903bb6,14,47),(0xdbac29eb8239e6a3d3d6d988,16,22),(0x143e5bc687ef82cb257f524c,16,29),(0x38fb1e5efc0ef4685a2dc2ca4,16,34),(0x33609208f9543e52dad3f9824,16,53),(0x6aa46a5d25fa4fa9fabb7e26,17,47),(0x1a7eee7a370deba760142fd48,18,29),(0x51e9f7c33ae7db361d7329804,18,35),(0x4c25db6cc29a4f7519da1a52,18,46),(0x91c2e9967200c7e49b4b15c4,18,47),(0x64dac984b003140d8a0a660fc,18,49),(0x539ee18fc21e5d8516f71b92e,18,53),(0x21e209d2822aafd1836b5ef0e,20,49),(0x4dbd96e85f3d861ec25fba386,20,53),(0x1982520f9b68299fad3dc0e5e,22,47),(0x9af09356435186eb3e36bb29c,24,34),(0x34de23190b86a0e1fa401dff8,24,35),(0x6faa9ea5186268e3f9c87480,24,43),(0x13ea3852b7c2c6911ed3a9522,24,47),(0x2101a7bceb2a84bba8662dc26,24,49),(0x52b1fe0cdf7dc61cc6a7395e,24,53),(0xdb538855dbe00c2c6cffa3c,27,39),(0x1144cc18149e942fa38f402c,27,43),(0xecb354242ecc7ca3addb0ab0,27,46),(0xf07726159cc4d797cc3f7514,27,47),(0x12c94925de5607e97b5324ec,28,47),(0x2061c7b2560a7c8ba872497bc,29,36),(0x42e5bdc891ee6e2675413a3a,29,39),(0x143da0a37f6dbfe2ec39f002,29,42),(0xf5b5b43842efe90ec46f3844,29,43),(0x181162e5fde819cb1f870eef0,29,44),(0x29ed08a375d4700613d760f5e,29,47),(0x253684c0bae5333fe7c071320,29,50),(0x1d0bd477e5ae4785699eae460,29,51),(0xddbf49998804d3e295aba474,31,31),(0x479da15e1d718a7ba72c39e48,31,34),(0x288c2d7260c0a5f66cb8797c,31,39),(0x14c33a06c10ed77e537e7f34,34,39),(0xdafbde02c1d39e7497930f6,34,40),(0x2c51869fc2fd10dc3df601a6,34,42),(0x14817f5ee5f39077e55ce4da26,34,51),(0xc37e5cf9be378f6590fa196a4,35,52),(0x64cb47d632db9716c2d9c0d4,36,39),(0x6e1e7f233f402d6cda531188e,36,43),(0x1ecddc306a79b6468817478f,39,43),(0x5089c3fb065602a0d79bdd9d,39,47),(0x5bd209671962f1d6364a876,39,52),(0x2686ea2dd4e41ae421b5b7c6,39,54),(0x1b3dd359f4902867697050fe,40,44),(0x528f682eea08858aa28984b,41,43),(0xfb83cf2bccd02c482724d11,42,43),(0x2615a9390ff218a5b4f2c4f42,43,43),(0x4213aa8b07ad3ce1c94eb40c,43,47),(0xcad1a8da7ab212ba6107177,43,50),(0x1c94ac480a8ca1057c00c9fd1,43,52),(0x934e85201b8415f0eab89d5aa,44,48),(0x22b13df37751cf6397fb22328,46,52),(0x428ccc487670f183ca07baf10,47,48),(0x7800554410e2a434d8156358,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x517bfe237ee5a8f5007f3bf8,![1,4,-1,1,0,0,0,-1,-3,-2,-2,3,2]),(0xb61daa4ca35af1151d803044,![3,4,0,1,-1,0,-1,-1,-3,1,1,-1,1]),(0x77620490b09e508d4959904,![36,-5,-40,-21,15,-4,16,-28,8,7,19,21,-28]),(0x13296ab4db16716f9cda294,![16,15,7,-5,-15,7,7,20,8,2,-40,9,-29]),(0x4af2022694a91fba6acc8f70,![0,4,1,-1,-1,0,0,-2,-4,2,-1,2,2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2817 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2817

namespace W113Vega13.C00.N2820
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2820
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2820.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x186ac1ee53d18763df0,0x120010001111,[.raw 2 0x37f7f55 12 0x1360201330132012d020908]⟩,⟨2,0x2515d3ac8c9fdd44998,0x110010001121,[.raw 2 0x35f7f5d 19 0x136020a2d0a24011d011b0118011401120a0f]⟩,⟨2,0x149fd7b6367823a0384,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x153bdc45c01fda7698a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x2b80da90adf66bef03e,0x1000100121100,[.raw 2 0x1fdf75f 16 0x12c0201350130012f012e012d02090c]⟩,⟨2,0xd16f57541f14a04ad6,0x1021101110000,[.raw 2 0x1f5d5ff 12 0x1330132012d020908013602]⟩,⟨2,0x1b2e3ce6bfdb9b44d9c,0x110101021110,[.raw 2 0x35ddf57 19 0xa3505300a2d042102200218020e0f0f012f02]⟩,⟨2,0x543e3f96a65a769e5e,0x110121001110,[.raw 2 0x35ddf57 8 0x135020604012f02]⟩,⟨2,0x190e4803c87d013ab56,0x1020010101110,[.raw 2 0x1ff7757 12 0x1360133012d060132020904]⟩,⟨2,0x31a660187193f66b250,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12f020135020604]⟩,⟨2,0x1a60384290b00baf4f6,0x1001010121110,[.raw 2 0x1f77757 17 0x53619351e2d0126141a0218370d013202]⟩,⟨2,0x3d93db2a7874177e42a,0x120101010001,[.raw 2 0x37dddfd 12 0x1320201360133012d020908]⟩,⟨2,0x5cea9b25ef90dc33e4,0x110101020001,[.raw 2 0x35ddffd 17 0x13202053619351e2d0126141a0218370d]⟩,⟨2,0x1af5406564683103aee,0x20110101100,[.raw 2 0x3fd775f 14 0x1340201360132012d020c02090a]⟩,⟨2,0x10afac7298d627e6f6c,0x10110201100,[.raw 2 0x3dd7f5f 25 0x134020a36052f0f2d052b1423022108130412040e020d2315]⟩,⟨2,0x18f3481ae9294a04602,0x110120001110,[.raw 2 0x35dff57 8 0x13502012f020604]⟩,⟨2,0x1724e6a0908a3d43dda,0x111011020011,[.raw 2 0x3575ff5 16 0x1350130012f012e012d02090c012c02]⟩,⟨2,0xd1f18c7c323436a352,0x1101101210001,[.raw 2 0x175ddfd 28 0x1af3202932f0b2a042628216e136e12461105d51101360134012d06]⟩,⟨2,0x1513017721ae9587eaa,0x1000010121100,[.raw 2 0x1ff775f 22 0x13102012a01290128012701261421461d141a01af11]⟩,⟨2,0x683689e37064c5bad0,0x10010201110,[.raw 2 0x3df7f57 28 0x1360134012d0601af3202932f0b2a042628216e136e12461105d511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2820.length) := [(0x11d76070d3cc154e02e,3,38),(0xaf2a715c47505aff20,3,40),(0x888d896e20a500c674,9,40),(0x3a8a5c2f035528f82c,9,42),(0xb4c714af98ce5fac790,12,14),(0x738c876a5de5ff94162,13,45),(0x2f38cf61f324d5736a0,14,16),(0x57bfc86efe580343460,14,18),(0x2e271349494b680eb88,14,22),(0x348f1fcd6a2e45ed114,14,31),(0x1943c66b597a82d27c8,14,33),(0x2727a0cce43e84dce,14,39),(0x39d9cd5c4c779d25820,14,44),(0x391cfa613c0148ed1e8,16,54),(0x5d3430a668acb09758,17,29),(0xdf44c5e4301199f4ac,18,29),(0x163c69052768e556460,18,32),(0x68be4950d0e808e20c,18,38),(0x608134a9b29f17d2068,18,43),(0x557c5ebdf5ad3d1db4a,19,43),(0x2cc965cff2ef83cbaca,20,43),(0x1162f3f0eb3a34037c,21,39),(0xda635524b37ea82db8,21,53),(0x9b553372fb655ee768,22,39),(0xcd2dbf118c15f1068,22,40),(0x13e704d6965e1a1435e,22,47),(0xb7bf89c0d34c6068532,22,49),(0x5a4a750bcb202d4dcf4,22,50),(0x8d36ec8c5fc27c6758,23,35),(0x5149a3779d0513ab9da,23,45),(0x23855d4afc369364ce6,23,46),(0xd2944f17c6cbc6c5c70,23,47),(0x16c99e77a5f0146668e,23,52),(0x6ac93c8142bc2144a4,24,29),(0x71e8f4806d4c917c4,24,42),(0x6eb08d1701505098c00,24,45),(0x342fba275e60f3bcafa,24,52),(0x585d55f1e2c7833b986,26,44),(0x84652831ec5658d47e,27,39),(0x824ce538b889e8c9c,27,42),(0xb4d851ad200b2ac2a10,27,52),(0x7c23e14d0f86e02202,28,50),(0x321c900790fa02756ac,29,29),(0x66f2b1546f09516a6,29,40),(0x2bd074689f630e5602e,29,50),(0x142f973cb583028db60,30,44),(0x2b1f42f1090d8da886,31,39),(0x17e425a677c0490661e,31,45),(0x150c8e2726482f680a28,32,36),(0x541ca79279fe9c7406,32,39),(0x5a7d07a4032f6bf1fa6,32,44),(0x1db4d4e68ae43e56168,32,53),(0x1f71a96a26d58f2bdec,33,50),(0xa81ca7514b44a73869,38,44),(0xba09f75913250600f2,38,45),(0x44c7cdc3978005b968,39,43),(0x5b4997ba9dc00a5acd,39,44),(0x5190d5aa1a3064a210,39,45),(0xe57f12f4eb8fcc10b8,39,52),(0x4f465744540aa62081,39,54),(0xf3444d315588934ab,40,45),(0x12be3474e8c6cd89c19,40,48),(0xd0daabc04f140901f7,40,52),(0xa2586060ddf9801d1a,40,54),(0x82042c0fd6d1bb67a4,41,45),(0x26dc031be8ce7c470f9,42,45),(0x345c7dd910e136c183,42,47),(0xc6e7e5840046e1e317,42,53),(0x8fc21b86fb0a47f7a3,42,54),(0x1a42e8f56728d590d413,43,44),(0x35f9f38845b0565c542,51,54),(0x6f00cb17e8146d1672b,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2820 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2820

namespace W113Vega13.C00.N2821
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2821
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2821.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xa6e8b7d8818af4,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13602012e020304]⟩,⟨2,0x5dbf61a8d5c1c2,0x1001102111000,[.raw 2 0x1f5f57f 8 0x136020304012e02]⟩,⟨2,0xb3da96b2ef71ae,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x501c46a502a452,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x133871e31c82882,0x110101020001,[.raw 2 0x35ddffd 17 0x132021e3505311e2d0126161a0a093c0d]⟩,⟨2,0x3d8122f8242120,0x110101020110,[.raw 2 0x35ddfd7 27 0xa3505320531052e0a2d0a2c0220041d021b020e0f15012f020304]⟩,⟨2,0x3d302177aa1a62,0x110101021110,[.raw 2 0x35ddf57 19 0xa3505300a2d042102200218020e0f0f012f02]⟩,⟨2,0x4a3194c57e3a98,0x110121000110,[.raw 2 0x35ddfd7 12 0x1360135012e06012f020304]⟩,⟨2,0x105db1e09a1b38,0x110121001110,[.raw 2 0x35ddf57 8 0x135020604012f02]⟩,⟨2,0x56b3c5cdca418c,0x1001010121110,[.raw 2 0x1f77757 17 0x1e3505311e2d0126161a0a093c0d013202]⟩,⟨2,0xa39a6fc7b6a9fc,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13402012d020b020006]⟩,⟨2,0x2b67b393886646,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020136020304]⟩,⟨2,0x6cefa727e818a6,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013602]⟩,⟨2,0x34953f2c9c1516,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2821.length) := [(0x17f1d367f725ef54,2,53),(0x1178152d5422270,3,13),(0x9c5b98f144fad4,3,40),(0x1b7c6c56828e6ac,3,53),(0xec85f4b9bef50c,9,16),(0x7b21a5f2fd6be8,9,18),(0xda73af9d405f808,9,34),(0x48bba76655684fe,10,44),(0x1d799295f273bc0,11,14),(0x136c10f9621ff7c,11,22),(0x505173c1e98d48,14,14),(0x15f984dabc95d2c,14,22),(0x9489fcb1b0c094,14,34),(0x22a0920a74332d8,14,43),(0x1edcd12ebd3f062,14,45),(0x10bb31474844c74,18,29),(0x53aa8e255e0ebf4,18,35),(0x3c1194f1b3e9412,18,49),(0x2a869e72f8ede58,19,43),(0x10872e9856b4762,19,45),(0x27a0206dd7ba428,20,35),(0x64000d771add10,20,43),(0x108af70e4f4eff8,22,35),(0x88b3d8d082808,22,39),(0x2287a0a225618c,22,43),(0x4505af049ae1d0,22,49),(0x460b96dfa611c56,22,50),(0x15c7dfea4dcba08,22,53),(0x1349531fc4a67a,24,43),(0x6e60bbdb88fa8e,24,45),(0x218d001c3d5e53a,25,45),(0xf3fb026700fb50,26,43),(0x137468b91312cca,26,45),(0xede2f5288fd4ca,26,47),(0x9a44b5b4b4e65c,26,53),(0x12c874b60c0f8f4,27,35),(0x989945d963178e,27,43),(0x2d295497e9d6cf0,27,45),(0x55205a9ea97590,29,35),(0xc3c5d9f553ffbc,29,36),(0x289eec0f357cb2,29,39),(0xa7e98fb213f1ae,29,43),(0x44de05ff7a8172,29,49),(0x4071a54188d8858,29,50),(0x10a142f305fa9b4,29,52),(0x9b8517de34099c,31,35),(0x1a67a1c698dafc,31,43),(0x24faa7d9645488,31,45),(0x31185adb5059c52,31,46),(0x8c2cbde413fa3c,31,47),(0x2daea9c172d1290,31,53),(0x1bbdfe4429b767a,33,53),(0x5dc03595d64aadc,35,36),(0x8bfce22c074a152,35,44),(0x364d8f119ed73a8,35,54),(0x3f4a7d7ec87b3ba,36,52),(0x19f5caacf13933,38,44),(0x3e0f8fee985ed,39,39),(0x337f9e89f269a7,39,44),(0x34cce22ca4162,39,45),(0xbbbb697b52ba4b,39,50),(0x448012504e4c8,42,45),(0x3351e061c07f242,43,44),(0x3be2249d21a6779,43,53),(0x2c889d15989f597,44,44),(0x814ad749371640d,44,45),(0x6e7fa9300bb1e7c,44,48),(0x689634b7b9498ff,45,53),(0x169236a66121304,47,49),(0x22bee45da1a43cf,47,52),(0x1ac0b34c8aa018,48,48),(0x583d77cf4b9a8da,49,53),(0xc0155b399843d34,50,50),(0x16b64d2e9380df,50,52),(0x9b609478749772,50,54),(0x42cc63a04513cd3,52,52),(0x1920c40a48073eb,52,53),(0x1e8292ed827c08,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2821 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2821

namespace W113Vega13.C00.N2823
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2823
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2823.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x23087,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x33120,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13602012e02]⟩,⟨2,0x3001c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x283fd,0x110101020001,[.raw 2 0x35ddffd 10 0x1320201310209020106]⟩,⟨2,65559,0x1001010121110,[.raw 2 0x1f77757 10 0x1310209020106013202]⟩,⟨2,86372,0x1101001210011,[.raw 2 0x177ddf5 10 0x135020b020106013402]⟩,⟨2,0x20b04,0x110110201110,[.raw 2 0x35d7f57 10 0x134020b020106013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2823.length) := [(2245,0,0),(3726,0,1),(4189,0,2),(4443,0,3),(4720,0,4),(4649,0,5),(4958,0,6),(4239,0,7),(4400,0,8),(4698,0,9),(4658,0,10),(3542,0,11),(4360,0,12),(1945,1,1),(3695,1,2),(4446,1,3),(3478,1,4),(3835,1,5),(4410,1,6),(5327,1,7),(5362,1,8),(3688,1,9),(6138,1,10),(5524,1,11),(4958,1,12),(1875,2,2),(4460,2,3),(4975,2,4),(4669,2,5),(5336,2,6),(4006,2,7),(4437,2,8),(4663,2,9),(4947,2,10),(3111,2,11),(4609,2,12),(2235,3,3),(4490,3,4),(4449,3,5),(4445,3,6),(4435,3,7),(4472,3,8),(4470,3,9),(4449,3,10),(4442,3,11),(0x492c15,3,12),(0x72887,3,14),(0x19ee82,3,15),(0x88867,3,18),(0x5d5aa,3,19),(0xa9827,3,25),(0x59310,3,26),(0x6fbf2,3,33),(0x348849,3,36),(0x20eac8,3,46),(0x131d54,3,49),(0x303f53,3,53),(1985,4,4),(4468,4,5),(3633,4,6),(5063,4,7),(4784,4,8),(4368,4,9),(4774,4,10),(4808,4,11),(4192,4,12),(2285,5,5),(4229,5,6),(4591,5,7),(4507,5,8),(4551,5,9),(4511,5,10),(4173,5,11),(4238,5,12),(1527,6,6),(5098,6,7),(4795,6,8),(4097,6,9),(4490,6,10),(6040,6,11),(4229,6,12),(1937,7,7),(4027,7,8),(4603,7,9),(4099,7,10),(3737,7,11),(4727,7,12),(2069,8,8),(4585,8,9),(3896,8,10),(4400,8,11),(4530,8,12),(2240,9,9),(4702,9,10),(4246,9,11),(4258,9,12),(0x8f4bd,9,34),(0x1c631d,9,47),(0x118469,9,54),(1467,10,10),(4948,10,11),(4284,10,12),(2093,11,11),(5242,11,12),(2241,12,12),(0x131939,14,34),(0x33b50,14,45),(0x1afd9,18,45),(35794,18,49),(0x58e10,20,43),(0x2738c,20,52),(52696,22,45),(0x2c43d,22,49),(25298,22,50),(0x48e01,22,54),(32576,23,43),(0x2cde8,23,52),(0x354b0,24,43),(0x4d84c,24,45),(79442,24,47),(0x1bb08,24,52),(0x2266c,24,53),(0x4252e,26,45),(0x9f30a,27,45),(39485,27,52),(0x18cab,29,34),(0x202a4,29,35),(0x204d82,29,36),(1094,29,39),(0x629cc,29,44),(0x4711e,29,50),(0xa7306,29,52),(0x9453c,29,53),(0x18d48d,29,54),(0x226b8,31,35),(0x43ece,31,43),(4268,31,48),(42426,31,50),(0x5993b9,35,36),(0x25254,35,44),(0x274887,35,54),(0x23915c,36,43),(0xa6583,36,46),(0x44680,36,48),(0x3f5a67,36,49),(0x33f37,36,52),(5469,38,44),(32928,39,44),(5316,39,50),(6948,40,44),(0x77573,43,44),(0x43ea7,43,54),(0x3fc07,44,45),(0x11f955,44,47),(0xe4db6,44,49),(0x6f941,45,45),(0x5f3d3,45,53),(0x110371,45,54),(0xc714f,47,53),(0x1329f2,49,53),(0x242332,49,54),(0x109da1,52,52),(0x10aad4,52,53),(0x150fb7,52,54),(0xc0df2,53,53),(0x6b083,53,54),(0xc2f81,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(851,![5,14,3,0,2,8,4,18,2,5,-40,2,-26]),(481,![6,40,5,0,-2,-1,-21,-10,-9,-9,0,21,13]),(50593,![0,3,-2,0,-1,-1,2,-2,3,0,3,0,-4]),(596,![13,27,24,0,4,3,-12,-2,-12,8,-40,15,-12]),(208,![17,-40,15,0,11,14,-5,-1,-4,16,-12,-34,-19]),(1794,![20,-20,1,0,0,-8,27,-40,10,1,-1,33,-10]),(116,![11,-28,22,0,-27,-6,-40,29,17,-10,14,35,-9])]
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
theorem conclusion : AffineWireTree.Solves t2823 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2823

namespace W113Vega13.C00.N2826
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2826
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2826.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x20d0b,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x1acf6,0x1100100111200,[.raw 2 0x17df57f 10 0x12c020b040136020904]⟩,⟨2,0x211be,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1340201370135012d020b08]⟩,⟨2,0x23be8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,76499,0x1020010101110,[.raw 2 0x1ff7757 10 0x1380223040132020904]⟩,⟨2,57770,0x1021010101110,[.raw 2 0x1f77757 10 0x1380223020906013202]⟩,⟨2,12902,0x110110201100,[.raw 2 0x35d7f5f 12 0x134020b0401370135012d06]⟩,⟨2,15559,0x1001010120110,[.raw 2 0x1f777d7 16 0x138012f012e012d012b02090c013002]⟩,⟨2,64733,0x110101021110,[.raw 2 0x35ddf57 27 0x538053619310530052d0a2b012708210c1d020e0a031e17012f02]⟩,⟨2,89655,0x121101010001,[.raw 2 0x375ddfd 10 0x1320209040138022304]⟩,⟨2,33959,0x1101001210011,[.raw 2 0x177ddf5 12 0x1370135012d020b08013402]⟩,⟨2,27782,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904012c02]⟩,⟨2,79282,0x110110201110,[.raw 2 0x35d7f57 12 0x1370134012d020b08013502]⟩,⟨2,15611,0x110110001112,[.raw 2 0x35d7f57 6 0x13702013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2826.length) := [(767,0,0),(3224,0,1),(2812,0,2),(3548,0,3),(3689,0,4),(3387,0,5),(3275,0,6),(4665,0,7),(4405,0,8),(3488,0,9),(4361,0,10),(2977,0,11),(3911,0,12),(11470,0,39),(637,1,1),(2462,1,2),(3614,1,3),(3613,1,4),(4521,1,5),(4011,1,6),(4543,1,7),(3441,1,8),(3988,1,9),(3841,1,10),(3015,1,11),(3131,1,12),(764,2,2),(3561,2,3),(5055,2,4),(2899,2,5),(3533,2,6),(4381,2,7),(4199,2,8),(3790,2,9),(4163,2,10),(3339,2,11),(2743,2,12),(1774,3,3),(3543,3,4),(3507,3,5),(3545,3,6),(3540,3,7),(3533,3,8),(3556,3,9),(3536,3,10),(3524,3,11),(0x541f1a,3,12),(0x153393,3,14),(0xa4a95,3,15),(33092,3,17),(0xfa76e,3,18),(0xcb8d4,3,24),(0x1190e5,3,36),(0x1b02d,3,40),(10196,3,42),(0x1ac72d,3,44),(0x1babcb,3,47),(0x193b70,3,50),(989,4,4),(4605,4,5),(3520,4,6),(3324,4,7),(3260,4,8),(3892,4,9),(3290,4,10),(3184,4,11),(4092,4,12),(1157,5,5),(3276,5,6),(3362,5,7),(4070,5,8),(3319,5,9),(3756,5,10),(3900,5,11),(3251,5,12),(1720,6,6),(3322,6,7),(4184,6,8),(3965,6,9),(3752,6,10),(3308,6,11),(3282,6,12),(1283,7,7),(3508,7,8),(4049,7,9),(3102,7,10),(3754,7,11),(3382,7,12),(0x340ba,7,53),(1031,8,8),(2323,8,9),(3002,8,10),(4348,8,11),(4313,8,12),(37918,8,43),(814,9,9),(3327,9,10),(4613,9,11),(4663,9,12),(0x1b6344,9,52),(1588,10,10),(3852,10,11),(3726,10,12),(1385,11,11),(3198,11,12),(0x15f883,11,45),(1317,12,12),(0x3647b,13,56),(0xb3cdf,14,36),(4372,14,39),(73489,14,56),(85922,15,43),(0x4d038,16,43),(69929,16,49),(0x2f80b,16,54),(0x4cf9c,18,29),(0x853fc,18,43),(0x5692e,18,45),(0x7e10c,18,49),(0x240c9,18,52),(0x8a8e3,18,54),(21841,20,43),(25198,22,39),(48904,22,47),(0x2a026,24,43),(0x623d4,24,45),(83003,24,48),(65285,28,43),(71496,29,29),(1867,29,39),(0xb3407,29,43),(0x859a9,29,44),(99872,29,50),(79261,29,52),(0x62c34,29,56),(0x140f8f,31,35),(59668,33,43),(0x296abf,34,49),(4110,35,39),(0x1e1ae,35,49),(0x2ee52a,35,56),(0x168ca7,36,43),(0xbb112,36,54),(29709,39,43),(22558,39,46),(1355,39,50),(60247,39,53),(26840,40,43),(0xa43db,43,56),(0x1f7c1d,44,49),(0x6d875,44,52),(0x5e895,45,45),(0x25244,45,47),(0x218c2,45,50),(0x2115e3,47,53),(0x24221,48,48),(0xcbc66,48,56),(0xb1c0f,50,52),(0x8d181,52,52),(0x8dfe1,52,56),(0xa1c04,54,56),(0x904ce,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1054,![28,26,40,0,-19,8,6,-19,-29,-22,-19,19,20]),(743,![13,9,18,0,-20,7,-11,-22,21,40,-3,-18,-16]),(1158,![4,-6,1,0,11,-2,-40,18,-10,26,-13,15,26]),(288,![5,40,-9,0,27,-37,-10,-16,14,-3,1,13,-8]),(2444,![40,-21,-17,0,18,2,10,-10,-15,8,-9,9,-20])]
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
theorem conclusion : AffineWireTree.Solves t2826 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2826

namespace W113Vega13.C00.N2829
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2829
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2829.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x408bf0bedcec940,0x100111200,[.raw 2 0x3fdf57f 22 0x13902012a01290128012701261421141a460e01af11]⟩,⟨2,0xbb1cae736711610,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x82edc0e3895bee0,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x893106aa25a3fd0,0x100121100,[.raw 2 0x3fdf75f 22 0x1390202290128012701261421141a0a0e3c0d01af11]⟩,⟨2,0x8c2a95c56e5077a,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02012e020c020306]⟩,⟨2,0x1dd614850639496,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a020304012e020c04]⟩,⟨2,0x891f6f10eba7320,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a020c04012e020304]⟩,⟨2,0x2121e0c4ed09600,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a020c020306012e02]⟩,⟨2,0xe4ed191bf034900,0x10110201100,[.raw 2 0x3dd7f5f 10 0x134020135020b020106]⟩,⟨2,0xba88b9710454770,0x110101020001,[.raw 2 0x35ddffd 10 0x1320201310209020106]⟩,⟨2,0x13bf9fcb5712bf0,0x1101102111000,[.raw 2 0x175f57f 12 0x13a020c020b020308013602]⟩,⟨2,0x54c523b5fe770fc,0x101101210000,[.raw 2 0x375ddff 14 0x13a020b0401360222020c020308]⟩,⟨2,0x786f83af3a1594,0x101101211000,[.raw 2 0x375dd7f 14 0x13a020b02030601360222020c06]⟩,⟨2,0x23cf0f4fd562c30,0x1101100111200,[.raw 2 0x175f57f 10 0x12c020b020906013602]⟩,⟨2,0x578a933e37a300,0x1001010121100,[.raw 2 0x1f7775f 10 0x1310209040132020104]⟩,⟨2,0x2d5b4f813d57af0,0x110110201100,[.raw 2 0x35d7f5f 10 0x134020b04012d020004]⟩,⟨2,0xdc22719f7c08290,0x110101020011,[.raw 2 0x35ddff5 10 0x1320201040131020904]⟩,⟨2,0x403e29e73fe2fa0,0x1111011020011,[.raw 2 0x1575ff5 22 0x2290128012701261421141a0a0e3c0d01af11013902]⟩,⟨2,0x8591f4aebbca0,0x1111011000211,[.raw 2 0x1575ff5 22 0x12a01290128012701261421141a460e01af11013902]⟩,⟨2,0x8f2237dd77b6ca0,0x1110010201111,[.raw 2 0x15f7f55 10 0x1370223020c06013a02]⟩,⟨2,0x6e2bff8942dbbd0,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c04013a020304]⟩,⟨2,0x6ceb264af196290,0x110110201110,[.raw 2 0x35d7f57 10 0x134020b020106013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2829.length) := [(0x36848f41faa6f0f0,1,45),(0x510907a857b2e088,3,13),(0x17af187084ef4538,3,25),(0x120c85db848addc0,3,26),(0x5c5b841bf6fd6fbc,3,33),(0x3581ac0d9e5e6c6,3,38),(0xc0e3949e8d31256,3,40),(0x38e09bbe2048cae0,13,36),(0x1f82301217c7b60,14,39),(0x2569dfe62731cc30,14,55),(0x8390f0c32d19700,16,16),(0x23c64db3bfce76e0,16,29),(0x4f0e394dc1957bd0,16,55),(0x299f249657851260,18,43),(0x2a921e54ce793d00,18,49),(0x14e50154be3602f0,18,56),(0x2ac97ee2cc4d06d0,19,45),(0x13978cbf82333fa0,19,57),(0x1f5bbe0c465a8ddc,20,48),(0x40ee2c71616f044,20,50),(0x42da12a47aa1330,20,52),(0x3c663557dfa78140,22,36),(0x4bc06d3a424d50,22,39),(0x2a0c90698b0c5ab0,22,47),(0x986334abe174a50,22,55),(0x264ac13643836200,24,35),(0xf5d9824ff6b9850,24,45),(0x28d27d9b3204eb10,24,49),(0x14651a3259f3baf0,24,57),(0x5037ca1f69b4020,25,45),(0x28f7ab162e6b3e0,29,29),(0x6d0bbab38cf59e0,29,30),(0x605dfcf27375230,29,43),(0x476eaa6378090b6e,29,48),(0x9ef620fa658d9b2,29,50),(0x225bed791c830490,29,52),(0x2a3ce55981eb0b50,29,56),(0xa4ac1ea1d45d8f0,30,57),(0x3b887730e387f10,33,55),(0x3a84864e2cbf3f0,35,39),(0xd8c4a90a2f9feef0,35,55),(0x7835f8579342fb80,36,45),(0x9bcd47a1e5a868ca,36,48),(0xbc071e30bd22a9f0,36,49),(0x93405bc2508e3036,36,50),(0x4a4b6d9ede360440,36,54),(0x39142df72165e8,39,39),(0x51b8c6e3a6c7e60,39,45),(0x181c1b6c60576b5,39,48),(0x178f09f61c9e303,39,50),(0xbd91c083d312d8,39,52),(0x36622d82169b948,39,53),(0x11e43ef58743038,39,54),(0xa542279a8e0eeb0,39,57),(0x1cdb43926d575e0,40,47),(0x2436f3c7c00d330,40,52),(0x1d046017d83fb80,41,57),(0x50a9bd147ae42dc0,43,44),(0x1ab961f9ff2e1ce0,43,55),(0x17cde4752fdd2980,43,57),(0xa2c5356c1bb48a0,44,49),(0x8a1e9ec6c3e92150,45,47),(0x586cc7c7dd4348b0,45,55),(0x2dad860a248411a8,46,55),(0x81e5dcfadce5d0,47,47),(0x1baed4d7f5050ca0,47,53),(0x487289896efb8768,50,52),(0x54383fbca74f3d48,52,52),(0x34a5931b68be4088,57,57),(0x207c4896de2e04c8,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2829 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2829

namespace W113Vega13.C00.N2830
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2830
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2830.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1258ae1bb3375aef9060,0x20110101100,[.raw 2 0x3fd775f 12 0x13402013a0132012d020908]⟩,⟨2,0x9e74b4775026d942a9c,0x1001010121110,[.raw 2 0x1f77757 10 0x1310209020106013202]⟩,⟨2,0xf17d9c4a10ee9e8978a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0xe90b5e712253f67d90c,0x1001010121100,[.raw 2 0x1f7775f 23 0x131020904053a05390a32052d021f041d021902100f11]⟩,⟨2,0x552d27bda1591437688,0x1100100111200,[.raw 2 0x17df57f 10 0x12c020b040136020904]⟩,⟨2,0x54b30366846004d2bd6,0x100100111200,[.raw 2 0x37df57f 21 0x12b020a360535021d02180214040e0a0c0a030f11]⟩,⟨2,0x683f9f1acfa13edca62,0x1101100111200,[.raw 2 0x175f57f 10 0x12c020b020906013602]⟩,⟨2,0x9f24e17737de247b546,0x1101110200,[.raw 2 0x3f5d5ff 31 0x1e1391938193664351932642d022703260a1d461b14180a0e01e119013a02]⟩,⟨2,0xeb5c3d0186da1b18954,0x110101021110,[.raw 2 0x35ddf57 25 0x53a0a3919310530052d01270621021f0c1d020e1915012f02]⟩,⟨2,0x4046b043b4a03c87c6,0x110110201100,[.raw 2 0x35d7f5f 25 0x134020b04053a05390a350a2d021f021d0219021602131413]⟩,⟨2,0x108c1ba7161daefef308,0x1110010001211,[.raw 2 0x15f7f75 31 0x13a0201e1391938193664351932642d022703260a1d461b14180a0e01e119]⟩,⟨2,0xcdc086192d17b4ed306,0x1001010210001,[.raw 2 0x1f77dfd 37 0x12f0201963a03a93901e13001c82d092a152704a62332215a1f501d0a160a13141004a61b]⟩,⟨2,0x10d0e4fa8fb7c8234cb0,0x121101010001,[.raw 2 0x375ddfd 12 0x132020904013a0134012d06]⟩,⟨2,0x20b491d6e4cd0642964,0x110101020110,[.raw 2 0x35ddfd7 29 0x53a0f39053219310f2e052d0a2c01270a24121d040e1917012f020304]⟩,⟨2,0xef99a169627ff2e2a4,0x101101210001,[.raw 2 0x375ddfd 33 0x1939019638192f642b042a01273224321d0a1b28170a12029317013a0134012d06]⟩,⟨2,0x52fe9aec192e78c6a1e,0x110110001112,[.raw 2 0x35d7f57 6 0x13702013502]⟩,⟨2,0x1a1e1a40285fbbb13a2,0x110110201110,[.raw 2 0x35d7f57 10 0x134020b020106013502]⟩,⟨2,0x1433f4c195660a5f0786,0x100211100,[.raw 2 0x3fdfd5f 28 0x13902643a643819357d2e4b2d0a29032807270a1f3c16141202c517]⟩,⟨2,0x8031ae1f741eb5b1806,0x1001001110002,[.raw 2 0x1f7d5ff 6 0x13502013702]⟩,⟨2,0x30c282ac40fef614444,0x1101001210001,[.raw 2 0x177ddfd 10 0x135020b040134020104]⟩,⟨2,0xbddcffb5eb82b28a5e,0x1001001210011,[.raw 2 0x1f7ddf5 25 0x53a05390a350a2d021f021d02190216021314130134020b04]⟩,⟨2,0x41554142b21ebff6982,0x1101001210011,[.raw 2 0x177ddf5 36 0x3863a03863802d42d03270a213220281a1419141601d8130a120a0e280d07891b013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2830.length) := [(0x2cd7d15eb027ddb8f6c,3,19),(0x24a3ee0a6fecb95fcca2,3,38),(0x348d510635db9aa6efe,3,40),(0x40761abee40e5c9de48,3,41),(0x9937e9eedba245e2370,3,42),(0x1f8c1632b96d1acbad9c,13,18),(0x113281f7a50251b6bf10,13,29),(0xec49d2db8d0a3311468,13,45),(0x29331cc30184bccb010,14,31),(0x103c783656574494e02,15,39),(0x3ad7420c7a476d5fe8,15,57),(0x13e21ee336d1cd11378,16,20),(0x4e64aac38a049d1d8628,16,57),(0x2c81df545014ca103efa,16,58),(0x117d004ec799f82e54a0,17,29),(0x11be83e4c5da11970f6,17,43),(0x22ae70270453648a420,18,24),(0x1be5929d26cc973373e8,18,43),(0x20b2e7b3b82bc451fbaa,18,49),(0x11c41fe92dff59c43546,19,45),(0x1b2b6bc09ccca3bdaa90,19,57),(0x10f2946943cef2d28ce,20,39),(0x1cc6ff5dca96ea55e74,21,39),(0x23ebb7c2bdeb757ebda2,21,47),(0x34cce0fbc9ee8652bd78,22,36),(0x81e4312ed960db7906e,22,47),(0x822061ec49a167dfeec,22,55),(0x3487274dea398a3a9d58,24,45),(0xf52aeb1d9b5e1802e78,24,56),(0x154c67a15fd45f659de0,24,57),(0x92857420840dfdaada2,25,47),(0x11fb7c4a3933ca577a,26,39),(0x463373691eb12881a94,27,39),(0x4a23a9a6f51c954974be,27,47),(0xb3d288b870fc7beeccc,27,56),(0x1fee88464f4546cde7ec,28,57),(0x17975415b58a42b8eddc,29,29),(0x1a989e6ea0acf486df88,29,32),(0x39f01b1a7feed8f0e78,29,33),(0x4bd487f82402632e3e,29,38),(0x3314ab194e322392c98,29,39),(0x2f9d81ba901bea0351c,29,44),(0xda8cb185eacdf562578,29,48),(0x30c6c1aae2f580229720,29,50),(0x17fff1431512fc5cd7e2,30,57),(0x196156d4b7ca4aa86a3e,31,53),(0x1dd19917041b44a1d3b4,31,58),(0x35e59327f77fa7ceead8,32,36),(0x2522b81f9c3d253f50c,32,39),(0x218e241a7f1302d5bba,32,57),(0x2fd28b1eb9078a5e9998,33,36),(0x1de677a5445728d0db32,33,58),(0x5544e0e541a2651722e,36,38),(0x70f1215276ada28883,38,39),(0x40c3c49457265677156,38,47),(0xbede8b2fdc282787cd3,38,57),(0x33215f5d9010c9c363,39,41),(0x39ba3249a62adcaf452,39,45),(0x53ad55dd2cbce40e07c,39,46),(0x8565515a6f62a24b923,39,54),(0xaad36cc5e53d15814eb,40,47),(0x4f3a5a3ba8136ca154e,40,48),(0xc8ac4dbe2c993e2663,40,54),(0x4a53560a952c1b20c08,41,45),(0x3f03c5b08d037a627e1,41,57),(0x3072083e34177ac46b3,42,58),(0xa0fd822c2d954db6235,43,57),(0x1309094cd87b5a3a846c,52,52),(0x948d502dad98e99cc96,56,56),(0x2de0646c2b4e12a694a5,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2830 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2830

namespace W113Vega13.C00.N2832
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2832.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x3281fb69e0245458bf84,0x1001010121100,[.raw 2 0x1f7775f 27 0x131020904053a053605320530052d052b0a24061d021902101415]⟩,⟨2,0x12eaf911af826506ee98,0x1101100111200,[.raw 2 0x175f57f 10 0x12c020b020906013602]⟩,⟨2,0x119aa0e83d3b0e6a27f8,0x110101020001,[.raw 2 0x35ddffd 10 0x1320201310209020106]⟩,⟨2,0x21c448d6053af055901c,0x120101010001,[.raw 2 0x37dddfd 12 0x13202013a0134012d020908]⟩,⟨2,0x13dfa0cb91b6dca3a168,0x10110201100,[.raw 2 0x3dd7f5f 36 0x1340203863a03863802d42d03270a213220281a1419141601d8130a120a0e280d07891b]⟩,⟨2,0x38ed26eb6a9907252504,0x20110101100,[.raw 2 0x3fd775f 12 0x13402013a0132012d020908]⟩,⟨2,0x471af7c94104e581bbf6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x28a3e80011a835d33418,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x515f495200cdc2ac490,0x1001010121110,[.raw 2 0x1f77757 10 0x1310209020106013202]⟩,⟨2,0x2e37ead1d985538c001c,0x121101010001,[.raw 2 0x375ddfd 12 0x132020904013a0134012d06]⟩,⟨2,0x164349cfe2eaa448d1b0,0x1001010210001,[.raw 2 0x1f77dfd 31 0x12f020a3a0f3819360f300f2d0a2c192b02271e240a22081d06161403231b]⟩,⟨2,0x197fc015cea467101820,0x1021010101110,[.raw 2 0x1f77757 12 0x13a0134012d020908013202]⟩,⟨2,0x2703945b875504aac6ac,0x1120010001111,[.raw 2 0x17f7f55 12 0x13a0201340132012d020908]⟩,⟨2,0x270bc353e43022919864,0x101101210001,[.raw 2 0x375ddfd 25 0xf3805340a24021d021b0218021302121411013a0134012d06]⟩,⟨2,0x2d19a8eef3c1e025ca28,0x110101021110,[.raw 2 0x35ddf57 31 0x53a0a3619310530052d0a2c0a2b01270221021f101d020e1403191b012f02]⟩,⟨2,0x3f6a51c380692f6ed75a,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013902]⟩,⟨2,0xf03c0fbffd01dbbefec,0x1101001210011,[.raw 2 0x177ddf5 36 0x3863a03863802d42d03270a213220281a1419141601d8130a120a0e280d07891b013402]⟩,⟨2,0x2d81adc2dac4995c98c6,0x110110001112,[.raw 2 0x35d7f57 6 0x13702013502]⟩,⟨2,0xf7fb7935faf790a75be,0x110110201110,[.raw 2 0x35d7f57 10 0x134020b020106013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2832.length) := [(0xc8680352b53cd0930,3,17),(0x1bdc91adb06d8ef2630c,3,23),(0x69e248f002578b32630,3,31),(0xb090254a28f0be1aebd0,3,33),(0x6a98a9bb47dfd21237d6,3,38),(0x2a3df7f8b71affe65e72,3,40),(0x290d65f634418af5938e,3,41),(0x2a32e55c008371b8ea00,3,42),(0x2ea41bb7785d0dfc980c8,3,50),(0xcc28af56d2d82daa2ca0,13,44),(0x50efa299fe0feeccb0f4,13,45),(0x5a8a8c2907838f1c980,14,18),(0x7c4ed0f84c126073d56,14,39),(0x42ffbe750ffeb605b04,16,39),(0x4bc1bd9ffaf46f574f30,16,43),(0x35bc12e1e6caa31e50d8,16,54),(0x5259ce7baa33263be0d0,18,29),(0x74987bf17f2e1413fe3e,18,43),(0x1d3bf8184e79bb8c514b8,18,49),(0x250aac20e02b028b7b1c,18,56),(0xec652d8667642137ddc,19,43),(0x752b9d14ec4b36bd8344,19,45),(0x3966b49d2c97c05ec10,20,39),(0x55a0e8e8339181bfd192,20,43),(0x3f89e17d9e15775ca16,21,39),(0xd4446c63a79cf9e868,22,31),(0x22526880433b001cd80,22,39),(0x75725ec6b6c1db6cdc0,23,56),(0x217c19e62471fddfb28,24,40),(0x194e8307e40c8a1d5020,24,43),(0xbfed15a8ff9d354e2198,24,45),(0x13c1f1fcf1412d49b8c,24,48),(0xdb5212b514ed30754158,24,52),(0x21b3f0925aacd909220,27,56),(0x2b7de587b60013d04dc0,29,29),(0xe409d1a74be669039ba,29,39),(0x16f3f68d19255a330fe92,29,43),(0xb518d108bcbccd38092,29,44),(0x1b2c31cb9173cb98908,29,45),(0x904a45b7a6e33c966236,29,48),(0x153b43cc3d7174016c5fa,29,50),(0x6ec7a67cf73c24312d5e,31,43),(0xe1a3221b74ffd8e8944,31,44),(0x1c20ce34fc4ec610e0f4,31,52),(0x179c8829b01be57a72d9e,31,56),(0x1285b7d0aea5faa894594,31,58),(0x24b8bba7c4f8008d98310,32,36),(0x52d812bdb9e22f5c91e,32,39),(0x136d6a488bef806998ec,32,43),(0x4a7a25ee57b2646f92c,33,39),(0x19fed3bb269c3e7b96b8,33,43),(0x68f4758ef8bb5715ab18,34,54),(0x119913f562a4cafba96ec,36,49),(0x30b0ed31f2645f9308490,36,54),(0x782132f94378fa0b276,38,47),(0xbcf19d08203f85896c,39,42),(0x29c772c7f2a49adfcf39,39,43),(0x5e6cbafae2cb467fa3d,39,45),(0x20f0f242958e407c82f1,39,54),(0x10cff6b08efc1af9524,40,52),(0xd6c91d0195098253171,42,56),(0x8418a740e61134a42d05,43,43),(0x33c7f33b9d1a55220aa65,43,44),(0x1edcf7a13add4108bc444,44,55),(0x39c4a34362119616cd46,44,58),(0x1308ec34cac6b24b10bd2,45,55),(0x282077d1adcd59cff2a1d,47,56),(0x105e092692cea5858956,50,56),(0x1908798b57af43af0cc90,52,52),(0xe94541afb14ce49a300a,53,57),(0x45d915c66411fc2c6024,54,55),(0xb897a2da70d0e0d1b1cd,56,56),(0x1b177b870a07282385868,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2832 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2832

namespace W113Vega13.C00.N2833
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2833
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2833.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x137105ba5fe92,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x382387cb0f586,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02012e020904]⟩,⟨2,0x17ce15c0d0028,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013902]⟩,⟨2,0x85f67024ada9,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a020c020306012e02]⟩,⟨2,0x3874ca6f0819,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a020304012e020c04]⟩,⟨2,0x7ad880f70db2,0x101101210000,[.raw 2 0x375ddff 14 0x13a020b0401360222020c020308]⟩,⟨2,0x1b2eab7987183,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13a02012e020c020306]⟩,⟨2,0x1de92e5ea866e,0x10110201100,[.raw 2 0x3dd7f5f 10 0x134020135020b020106]⟩,⟨2,0x2f30d93d1fa3a,0x110101020001,[.raw 2 0x35ddffd 10 0x1320201310209020106]⟩,⟨2,0x1480fcb2a635f,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a020c04012e020304]⟩,⟨2,0x1d9afb99494a,0x101101211000,[.raw 2 0x375dd7f 14 0x13a020b02030601360222020c06]⟩,⟨2,0x11c2287f48b26,0x110101020011,[.raw 2 0x35ddff5 10 0x1320201040131020904]⟩,⟨2,0x18650d4083166,0x1110010201111,[.raw 2 0x15f7f55 10 0x1370223020c06013a02]⟩,⟨2,0x36c011c23900,0x2111011000011,[.raw 2 0x3575ff5 6 0x13902012c02]⟩,⟨2,0x2eb69d7141fe,0x1211011000011,[.raw 2 0x1d75ff5 6 0x13902012b02]⟩,⟨2,0x11d21868fa194,0x10110201110,[.raw 2 0x3dd7f57 10 0x1340201040135020b04]⟩,⟨2,0xf9a4fc62ba06,0x110110201110,[.raw 2 0x35d7f57 10 0x134020b020106013502]⟩,⟨2,0x1988eba481bbe,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c04013a020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2833.length) := [(0x22088b1b78b826,1,45),(0xc51edf9e016c8,3,13),(0x57e5283f38438,3,25),(0x2f851c2492258,3,26),(0x2a8d0102b6f84,3,32),(0x9ff398df8d6d8,3,33),(0x14d90a384a434,3,38),(0x256f9f4dbd180,3,40),(0x9b2c6c230bc,3,41),(0xc434997fb4cdc,3,47),(0x5d671639d59ee,9,43),(0x758986a7b1094,11,14),(0x1bd7894ae612,14,39),(0x1cd965d6788fc,14,55),(0x7283bb634e628,14,57),(0x5aa2ac1fa6880,16,29),(0xd1ad72da31020,16,55),(0x29745288e3abc,18,35),(0x701fcf34706be,18,43),(0x5cc9cbea2e0ea,19,43),(0x2d9e01aff5178,19,45),(0x2ca9db122a5e4,20,43),(0x279f86b364478,20,50),(0xa2d5975d617e8,22,36),(0x22c8c70dc7348,22,47),(0x6f6a6612792e6,22,55),(0x35717a6d5fbca,22,57),(0x47b174ee1dfb8,24,35),(0x8404580849474,24,45),(0xf1e91329d27e,24,49),(0x96d9160d3bd8,29,31),(0xc48436f15ea44,29,34),(0xa6b6a1f68e94,29,35),(0x1083609df322e4,29,36),(0x3bac176364818,29,43),(0xe65ff3e8440c0,29,48),(0x8efcb603ce942,29,52),(0x409fda54daec6,29,54),(0xd2c4bdf46b504,35,36),(0x17b7ad2566962,35,39),(0x24418d5ef3394,35,44),(0x1a45990985af82,35,47),(0x81a3dce52521e,35,55),(0x1954637c948246,36,45),(0x9ff081d450f0a,36,48),(0x4133851cea68dc,36,49),(0x21d415c9c30e04,36,50),(0x8f09c08278d08,36,54),(0xa5cbc66e385d,39,43),(0xd4ed15238192,39,44),(0x618538d0f7c2,39,45),(0x9d93bfe181ac,39,52),(0xb723c064ca21,39,54),(0x4690fb9ab4cd,40,52),(0x38b09e023237d,43,44),(0xef69bd09cdd91,43,55),(0x264b4bb7fd6712,44,49),(0xa1532e4bd575f,44,52),(0x388cca7757d67,44,56),(0xb98e0a7e3dfdd,44,57),(0xf3039a879cdd8,45,47),(0x9a56df4a37576,45,55),(0xa55c177c87547,47,47),(0x68e1cfc801369,47,48),(0x89a7013b5f137,47,49),(0x40fb18ae9db54,47,53),(0x17ef734191fee,47,54),(0x1cdc57dfd52ff2,49,55),(0x5dc1bdbbadae1,49,57),(0x9813aaf4ce973,50,52),(0x13b1fcdf110efd,52,52),(0xf77419c2dc710,54,55),(0xbf1f0ad810f65,54,57),(0x8a27a7b55356b,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t2833 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2833

namespace W113Vega13.C00.N2836
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2836
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2836.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x489d870cc6ccf387612a,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x138020904012e020304]⟩,⟨2,0x52012807d50b9127bc5e,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x502448147a0d1bc51b38,0x110101020001,[.raw 2 0x35ddffd 10 0x1320201310209020106]⟩,⟨2,0xa0d998560e437fd3fcd6,0x1001102110000,[.raw 2 0x1f5f5ff 21 0xa370a24011d011b0118011401120a0f012e020304]⟩,⟨2,0x126e0e23936840957598,0x10110201100,[.raw 2 0x3dd7f5f 12 0x134020139012e012d022208]⟩,⟨2,0x40c159f1440fcd96424,0x110110201100,[.raw 2 0x35d7f5f 10 0x134020b040135020104]⟩,⟨2,0xc745848bf1b8190b8f2,0x1101001210001,[.raw 2 0x177ddfd 10 0x135020b040134020104]⟩,⟨2,0x362695fc0d3bcaa4d754,0x1101100111002,[.raw 2 0x175f57f 8 0x139022204013602]⟩,⟨2,0x3060c2dee94b838f4324,0x1101001210011,[.raw 2 0x177ddf5 12 0x139012e012d022208013402]⟩,⟨2,0x4ffa18041bfaf9fb0038,0x110101020011,[.raw 2 0x35ddff5 10 0x1320201040131020904]⟩,⟨2,0x6a2b642aa9c644ae1d38,0x1001010121100,[.raw 2 0x1f7775f 10 0x1310209040132020104]⟩,⟨2,0x3820a582d507c2cb2c6,0x10110201110,[.raw 2 0x3dd7f57 10 0x1340201040135020b04]⟩,⟨2,0x180864bed38ded99e80e,0x100100211100,[.raw 2 0x37dfd5f 17 0x12b020a37052f041f021d02160210050d]⟩,⟨2,0x7cb5e9014dbde54af8d6,0x110110201110,[.raw 2 0x35d7f57 10 0x134020b020106013502]⟩,⟨2,0x2b4f253aceb4e45ed9ee,0x1101101011002,[.raw 2 0x175dd7f 8 0x139020136022204]⟩,⟨2,0x3356ae53ea3b15d9e52e,0x1001010210001,[.raw 2 0x1f77dfd 17 0x12f020a37052b041f021d02160210050d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2836.length) := [(0x249d2615598ba5b645e0,1,25),(0x268f3460ab626fba0ac8,3,39),(0x69a73b15f6603445da0c,3,40),(0x5484cd21568c5e011afe,3,41),(0x3598cfe1a59e4e12149a,3,42),(0x896623a0980dc3c6080,13,20),(0x41d656cd6214077fa918,13,22),(0x6c09507f95e6b30c9f0,13,39),(0x5dd8c04135b1a5c3de66,13,44),(0x2d8737cda515abac4476,13,57),(0x2e337ea84c74ca4c0068,14,22),(0x135909e07a4ebae8fc4,14,39),(0x1fc4870befd6ef4089fe,15,52),(0xab50095e23396d35235c,16,16),(0x5a3bf24f0b69f39d4f3c,16,20),(0x55374e4d17160522a510,16,22),(0x18e548f72537133d10208,16,29),(0x1314564b341e47fe42ba6,16,43),(0x1dee21aeb19b3e5a4c4c,18,29),(0xf3bfee8ced2d3041b070,18,49),(0x54447c49bec01263f41c,19,29),(0x167e00b63177fd2b54dea,19,43),(0x178bbbe2afbdd91a7a506,19,55),(0x25eb91e2bea8a627f84,20,39),(0x3639c40f16ecbbf19ea4,20,52),(0x25ed798bf84372a561da2,20,55),(0x139bff309ed9d3d0b70a6,21,47),(0x46ea308e3d867b8bffcc,22,24),(0x26bcf4cfae9398853d6,22,47),(0xb373516a0c07bf5b5d96,22,56),(0x56e90318c61a7b80b184,22,57),(0x7d68d83ba3d620087af2,23,43),(0x9bcf4cf915a21dd6d00e,23,55),(0x72d53f3f8afc6cda164,24,35),(0x1e9d17e6d96b42b7dfd88,24,43),(0x12ca7cb0b25d72487ec32,24,47),(0x4bd51ba4d23880c2b390,24,49),(0x6d9017402afc6a24b184,24,52),(0x248cd026286b62fa653d6,24,55),(0x40857ddf04569fd3e81c,26,26),(0x1a75f4a7b670a0901aa2,26,43),(0x2a942a40f9c823691ba,27,39),(0x932b14411ab45b7275ac,27,54),(0x6e2812ff01fe163af9d0,28,29),(0x4a1f7f36ccddb1fa571e,28,56),(0x99f8fb026a1342977c82,28,57),(0x9282a5f7e6925df83ae8,29,29),(0x259a0d38d05e228a0fa,29,39),(0xb2b4e3086ca3cccf4e6,29,40),(0x2821d848d6bc653f61a,29,42),(0x97fb658976b66ccab374,29,50),(0xba849168aac55a9b2ab8,29,52),(0xe1dbd70e875e51208c96,29,55),(0x3492a5324f20952b0658,31,31),(0x5b6ec0401b6f763cae8,31,39),(0x8808caa84ed32108d3aa,31,43),(0x72512cdce7ca3f3cb180,32,56),(0x68f06b9ff1bd868fa7d8,33,43),(0xb0d939781193a8e86c8,34,41),(0x19e8a4aa3cb9fb6a55340,35,56),(0x1ebe713d10a67d0c5f944,35,57),(0x569a0e1970471da02d9,38,52),(0x5f3310094503ba8689,39,39),(0x4016d3a0c1032d455a8a,39,43),(0x90722fb17c5230abe54,39,49),(0x37eede97fe9852405845,39,54),(0x1c43f63da36eeb55a721,40,52),(0x14dc075368327b2be73b,41,55),(0x1b0dd2652344bf24f5f4,42,47),(0x29220143fd834bce36d0,42,55),(0x331351c46443b9f7db249,44,48),(0x356e92392723af8b444d6,49,57),(0x2050ff1ec71ade1af08c0,52,52),(0x15266d20dc0e011dfb86b,52,56),(0x2dd197c697d759b66cde,55,56),(0x93cfa205c2ae1f45f0dd,55,57)]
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
theorem conclusion : AffineWireTree.Solves t2836 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2836

namespace W113Vega13.C00.N2837
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2837
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2837.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xbc5f22728b0d6b,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x138020904012e020304]⟩,⟨2,0x52958d9753088df,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x13bf93fda55e948,0x1000100120100,[.raw 2 0x1fdf7df 25 0x1380205390537052f0a2e052b061d040d0a09140746031415]⟩,⟨2,0x172274d16ee52b6,0x1101100111200,[.raw 2 0x175f57f 10 0x12b020c020906013602]⟩,⟨2,0x60b50b3edc51aae,0x1001102110000,[.raw 2 0x1f5f5ff 21 0xa370a24011d011b0118011401120a0f012e020304]⟩,⟨2,0x12cbf40a7cab776,0x1001102111000,[.raw 2 0x1f5f57f 21 0xf370a24021f021d02180214021214030f11012e02]⟩,⟨2,0xa63f0a653d070c0,0x120101010001,[.raw 2 0x37dddfd 21 0x1320205390537052b02160414020e020d14030f11]⟩,⟨2,0x2b90cfb7957dd5b,0x10110201110,[.raw 2 0x3dd7f57 10 0x1340201040135020b04]⟩,⟨2,0x1cbc574655c0c8,0x121101010001,[.raw 2 0x375ddfd 12 0x1320209040139020c020306]⟩,⟨2,0xb290ffb3a0d6dc,0x110110201110,[.raw 2 0x35d7f57 26 0x4b39192f4b2b022803271e1f1e1d141a1e103203019615013502]⟩,⟨2,0x2907d3edf4a663f,0x10110200110,[.raw 2 0x3dd7fd7 25 0x143905341424021d021b02180214021319110135020b020306]⟩,⟨2,0x11e98cfe2cbb47e,0x110110200110,[.raw 2 0x35d7fd7 29 0x19639192f7d2b0429012732240a1d321b3210320b0293150135020304]⟩,⟨2,0x338d5b9b663ba6,0x101101210001,[.raw 2 0x375ddfd 25 0x5390537052f052b021f021d021b04120a110139020c020306]⟩,⟨2,0xbead594943cb28,0x101101211001,[.raw 2 0x375dd7d 25 0x5390537052f052b041f021d04120a090a030a130139020c04]⟩,⟨2,0x2bfe79da18373b6,0x1001010121100,[.raw 2 0x1f7775f 10 0x1310209040132020104]⟩,⟨2,0x254535281954494,0x1001010120100,[.raw 2 0x1f777df 23 0x53905370531052f052b021d0418040e0f110130020104]⟩,⟨2,0x1140f56d4673276,0x10011000211,[.raw 2 0x3df5ff5 10 0x13602012b020c020906]⟩,⟨2,0x2afdf03610f11ad,0x10012000111,[.raw 2 0x3df7fd5 27 0x136020a370530052d0f2b01270a24021d04180a12060d14032817]⟩,⟨2,0x365d9a29b547f1,0x10012001111,[.raw 2 0x3df7f55 32 0x136020304053841372332052f02271e24061d021b12180e13041201820b6e19]⟩,⟨2,0x13ba33dfd48b01e,0x110012001111,[.raw 2 0x35f7f55 21 0x12e0203040a370a24011d011b0118011401120a0f]⟩,⟨2,0x353c3542e2e5986,0x111011020011,[.raw 2 0x3575ff5 25 0x5390537052f0a2e052b061d040d0a0914071e031415012c02]⟩,⟨2,0x18592dd137f300,0x110010201110,[.raw 2 0x35f7f57 25 0x139020b02030605380f350a24021d021b0217021402121411]⟩,⟨2,0x116f4ade3602f0,0x10010200110,[.raw 2 0x3df7fd7 22 0x13902012a032801271421141a0a1332120a1101af11]⟩,⟨2,0x4f34b424c87dc6,0x1010010200110,[.raw 2 0x1df7fd7 25 0x139020c0405390537052f052b041f021d04120a090a030a13]⟩,⟨2,0x9f1712afdc7fa8,0x11010200111,[.raw 2 0x3d77fd5 29 0xa390536052f052b021d021b041602120a090f1301370224020b020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2837.length) := [(0x3997ac1500f7a3e,3,40),(0x241bad28aa04dc5,3,42),(0x149d08654ac6c78,11,26),(0x5eca4a2e0e20d8c,12,22),(0xc4c9aab333f6408,13,36),(0x22af3f3d62558f6,13,44),(0x38466129bf1ea64,14,14),(0x18cd32192011818,14,18),(0x5c72e7056e7f74,14,26),(0x2793e728e17da8,14,39),(0x8caff2e85dcc9fa,14,43),(0x276be95dc25773c,16,16),(0x29266fdf48aeefc,16,22),(0xb535413484f9d50,16,29),(0x8caff2e85dcc9fa,16,43),(0x2e7e3b56701db42,16,44),(0xe9370a344915c4,18,22),(0x1812a3279af4d5dc,18,43),(0x5426aba71b1444a,18,48),(0x3e95bf00ca75b26,18,49),(0x274493adf67a7166,18,55),(0x2b3f132242e1582,18,57),(0x54517ea6e662f8,20,39),(0x2f42a89c74483e,20,40),(0x12393f84df082354,20,55),(0x1111d7a8bcb46bee,20,57),(0x712e9be0db18bb2,21,47),(0x46750daa5ef0b50,22,31),(0x73db2e8febb108c,22,36),(0x7ec1815833ea72,22,39),(0x1a175b050179ecc,22,47),(0x21f228ceefada98,23,29),(0x8a3f0943bb01c8,24,26),(0x6ab206a2fe248,24,29),(0x107a335bb92ceda4,24,43),(0x740f094c55afefa,24,48),(0x1a2525689f0a4bc,24,49),(0x375fed8a8823ab8,24,57),(0x544f5610d861124,25,29),(0x11a6ec71bac56c2a,26,47),(0x10dc6bd9a577ac54,27,55),(0x16f06da3364fb818,27,57),(0x4a48822e0c13b24,28,36),(0x8da34b72fc85bc4,29,29),(0x9aa758a7649dca,29,40),(0x130912f2d41ae9ba,29,43),(0x518263b55651a48,29,45),(0x86c9ec0101220b2,29,48),(0x6b257884a5ae320,31,31),(0x965fe544c037740,31,43),(0x152f2a8b468434c,31,47),(0x62989fbff4582ec,31,48),(0x2b8e96d393e54bf8,32,36),(0x20fb40a2113e0c,34,40),(0x1cf8b71102445e78,36,57),(0x5d1fac689ae403,38,47),(0x41470b0d7f98b,39,47),(0x3a9711688b68ca,39,56),(0x15647250c3d07c8,40,47),(0x9b6355914171fd,42,47),(0x58428ab11d434ce,43,44),(0x177efbd2be08aa20,43,56),(0x19c44a7e9d78796,45,56),(0x2168bcdc81018539,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t2837 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2837

namespace W113Vega13.C00.N2838
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2838
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2838.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x8e8da780f526,0x110101020011,[.raw 2 0x35ddff5 23 0x132020104053805370a31052b021d04180216020e0f11]⟩,⟨2,0x42ae4b44c1b4,0x1001102110000,[.raw 2 0x1f5f5ff 23 0xa370a24011d011b0118011401120a0f0138012e012c06]⟩,⟨2,0x64ea035ec1ea,0x1001102111000,[.raw 2 0x1f5f57f 23 0xa380f370a2c0a24021f021d0218021402120f13012e02]⟩,⟨2,0x4e3cbe7141c8,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904012e02]⟩,⟨2,0x33e6571cd9e,0x101102111000,[.raw 2 0x375f57f 25 0xa380a370a2b0a24011d011b0118011401120a130136020c04]⟩,⟨2,0xf8a67819d06,0x1101100111200,[.raw 2 0x175f57f 10 0x12c020b020906013602]⟩,⟨2,0xd58b89db8f6,0x101101211000,[.raw 2 0x375dd7f 27 0xa380a370a2b0a24011d011b0118011401120a1301360222020c06]⟩,⟨2,0x58e33cc77a6,0x10110201110,[.raw 2 0x3dd7f57 10 0x1340201040135020b04]⟩,⟨2,0x39263dc646ae,0x1001010121100,[.raw 2 0x1f7775f 23 0x53805370a31052b021d04180216020e0f110132020104]⟩,⟨2,0x2bae139fc842,0x111011020011,[.raw 2 0x3575ff5 32 0x553846361e34372f1e2d642b01260a1e261d061b0a1a06183e0d01c31b012c02]⟩,⟨2,0x36fad53be416,0x110110201110,[.raw 2 0x35d7f57 27 0x193819361934142f322b0127061e121d081a02191c105a17013502]⟩,⟨2,0x4486c11fe36,0x1011010200111,[.raw 2 0x1d77fd5 34 0x5370f365f310a2f0a2c042a28222a1d2c160414080e01871701380137012b022408]⟩,⟨2,0x1868475634c2,0x111010201111,[.raw 2 0x3577f55 23 0x3c38732b01293c230a22181b2e160c0d78110137022404]⟩,⟨2,0x48d6982501a,0x110012001111,[.raw 2 0x35f7f55 23 0x138012e012c060a370a24011d011b0118011401120a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2838.length) := [(0xd1628a518d8,12,13),(0xaa98b293c4c,12,16),(0x2ad438b3ee1c,12,26),(0xb9e16f2c454c,13,44),(0xb0c165bf874,13,47),(0xa84a447dc06c,13,56),(0x3dec2c29644,14,14),(0x9ca4508258d4,16,16),(0x84a39e99d5a4,16,22),(0x143e7c1e31b14,16,29),(0xaa98b293c4c,16,34),(0x2805531ee6764,16,44),(0x14cba2ca05238,16,56),(0x261a6d62f7ec,18,22),(0x128f5282e0b70,18,34),(0xc93c13c9e5d2,18,43),(0x10ebff534aa20,18,44),(0x377309c31898,18,48),(0x191e984ed4fda,18,49),(0x6bf2da1e927a,18,50),(0x27b9d1ea6192a,18,55),(0x48a4e8e6e07c,19,29),(0x11a85a7a8208,19,34),(0x44c4c2b3f60c,20,34),(0xe797b57eb7d0,20,43),(0xa443ab1dd218,20,50),(0x7f6660119fe,20,52),(0xf26834d54eec,20,54),(0x2ccd79050465a,20,55),(0x8702b2da93aa,20,56),(0x978c560e3d6c,22,34),(0xf1a58eb46fc4,22,36),(0xa831f12e0cb8,22,44),(0x14f341246c774,22,47),(0x142ea686df9ca,22,56),(0x8307a04da6e,23,56),(0x3849127cabc,24,24),(0x1286cd5d0c7ce,24,43),(0x161e18dd7bce4,24,47),(0x40c71c3703c4,24,49),(0x9a91b6a46a0e,24,52),(0xf48589ade798,24,55),(0xae13218aee8,26,47),(0xa365e3e1ab12,27,52),(0x3140b153bdee,27,55),(0x2e8387fdbd54c,29,34),(0x5cd833a2af68,29,35),(0x6cad9aa99840,29,36),(0xc8e5b1b4b5d0,29,45),(0x7b608ee7be4e,29,48),(0x1a6874cefd3ca,29,50),(0x8f1056a1f7f2,29,53),(0x600a518a4510,29,54),(0x1f639ac0f79b2,29,56),(0xab02b23b7030,31,43),(0xf24092141458,31,56),(0x104c17ab1b34,34,36),(0x15d2f5812003a,36,43),(0x37f7c15a5251c,36,48),(0x1454d751614e0,36,49),(0x9f3c040f31242,36,52),(0x55878999609d2,36,55),(0x4608067cbe0c0,36,56),(0x67902111d6d,39,43),(0xac6eb9efc6e,39,47),(0x68ff2eb026b,40,44),(0x1f8898897fe,40,47),(0x2ca118ca260b,40,56),(0x7e6f160a52,42,43),(0x16127119228a,43,51),(0x3baa15a87baf9,44,48),(0x1cb0faa11ce3a,44,56),(0x23afdac4349f,47,49),(0x103c1cdafc8d0,47,55),(0x2f4a7bd4059,48,56)]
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
theorem conclusion : AffineWireTree.Solves t2838 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2838

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve2838 : AffineWireTree.Solves t2838 goal := N2838.conclusion
theorem solve2837 : AffineWireTree.Solves t2837 goal := N2837.conclusion
theorem solve2836 : AffineWireTree.Solves t2836 goal := N2836.conclusion
theorem solve2835 : AffineWireTree.Solves t2835 goal := AffineWireTree.combine t2835 l2835 goal solve2836 solve2837
theorem solve2834 : AffineWireTree.Solves t2834 goal := AffineWireTree.combine t2834 l2834 goal solve2835 solve2838
theorem solve2833 : AffineWireTree.Solves t2833 goal := N2833.conclusion
theorem solve2832 : AffineWireTree.Solves t2832 goal := N2832.conclusion
theorem solve2831 : AffineWireTree.Solves t2831 goal := AffineWireTree.combine t2831 l2831 goal solve2832 solve2833
theorem solve2830 : AffineWireTree.Solves t2830 goal := N2830.conclusion
theorem solve2829 : AffineWireTree.Solves t2829 goal := N2829.conclusion
theorem solve2828 : AffineWireTree.Solves t2828 goal := AffineWireTree.combine t2828 l2828 goal solve2829 solve2830
theorem solve2827 : AffineWireTree.Solves t2827 goal := AffineWireTree.combine t2827 l2827 goal solve2828 solve2831
theorem solve2826 : AffineWireTree.Solves t2826 goal := N2826.conclusion
theorem solve2825 : AffineWireTree.Solves t2825 goal := AffineWireTree.combine t2825 l2825 goal solve2826 solve2827
theorem solve2824 : AffineWireTree.Solves t2824 goal := AffineWireTree.combine t2824 l2824 goal solve2825 solve2834
theorem solve2823 : AffineWireTree.Solves t2823 goal := N2823.conclusion
theorem solve2822 : AffineWireTree.Solves t2822 goal := AffineWireTree.combine t2822 l2822 goal solve2823 solve2824
theorem solve2821 : AffineWireTree.Solves t2821 goal := N2821.conclusion
theorem solve2820 : AffineWireTree.Solves t2820 goal := N2820.conclusion
theorem solve2819 : AffineWireTree.Solves t2819 goal := AffineWireTree.combine t2819 l2819 goal solve2820 solve2821
theorem solve2818 : AffineWireTree.Solves t2818 goal := AffineWireTree.combine t2818 l2818 goal solve2819 solve2822
theorem solve2817 : AffineWireTree.Solves t2817 goal := N2817.conclusion
theorem solve2816 : AffineWireTree.Solves t2816 goal := N2816.conclusion
theorem solve2815 : AffineWireTree.Solves t2815 goal := AffineWireTree.combine t2815 l2815 goal solve2816 solve2817
theorem solve2814 : AffineWireTree.Solves t2814 goal := N2814.conclusion
theorem solve2813 : AffineWireTree.Solves t2813 goal := N2813.conclusion
theorem solve2812 : AffineWireTree.Solves t2812 goal := N2812.conclusion
theorem solve2811 : AffineWireTree.Solves t2811 goal := AffineWireTree.combine t2811 l2811 goal solve2812 solve2813
theorem solve2810 : AffineWireTree.Solves t2810 goal := N2810.conclusion
theorem solve2809 : AffineWireTree.Solves t2809 goal := N2809.conclusion
theorem solve2808 : AffineWireTree.Solves t2808 goal := AffineWireTree.combine t2808 l2808 goal solve2809 solve2810
theorem solve2807 : AffineWireTree.Solves t2807 goal := AffineWireTree.combine t2807 l2807 goal solve2808 solve2811
theorem solve2806 : AffineWireTree.Solves t2806 goal := AffineWireTree.combine t2806 l2806 goal solve2807 solve2814
theorem solve2805 : AffineWireTree.Solves t2805 goal := AffineWireTree.combine t2805 l2805 goal solve2806 solve2815
theorem solve2804 : AffineWireTree.Solves t2804 goal := AffineWireTree.combine t2804 l2804 goal solve2805 solve2818
theorem solve2803 : AffineWireTree.Solves t2803 goal := N2803.conclusion
theorem solve2802 : AffineWireTree.Solves t2802 goal := N2802.conclusion
theorem solve2801 : AffineWireTree.Solves t2801 goal := N2801.conclusion
theorem solve2800 : AffineWireTree.Solves t2800 goal := AffineWireTree.combine t2800 l2800 goal solve2801 solve2802
theorem solve2799 : AffineWireTree.Solves t2799 goal := AffineWireTree.combine t2799 l2799 goal solve2800 solve2803
theorem solve2798 : AffineWireTree.Solves t2798 goal := AffineWireTree.combine t2798 l2798 goal solve2799 solve2804
theorem solve2797 : AffineWireTree.Solves t2797 goal := N2797.conclusion
theorem solve2796 : AffineWireTree.Solves t2796 goal := N2796.conclusion
theorem solve2795 : AffineWireTree.Solves t2795 goal := N2795.conclusion
theorem solve2794 : AffineWireTree.Solves t2794 goal := N2794.conclusion
theorem solve2793 : AffineWireTree.Solves t2793 goal := AffineWireTree.combine t2793 l2793 goal solve2794 solve2795
theorem solve2792 : AffineWireTree.Solves t2792 goal := AffineWireTree.combine t2792 l2792 goal solve2793 solve2796
theorem solve2791 : AffineWireTree.Solves t2791 goal := N2791.conclusion
theorem solve2790 : AffineWireTree.Solves t2790 goal := AffineWireTree.combine t2790 l2790 goal solve2791 solve2792
theorem solve2789 : AffineWireTree.Solves t2789 goal := AffineWireTree.combine t2789 l2789 goal solve2790 solve2797
theorem solve2788 : AffineWireTree.Solves t2788 goal := N2788.conclusion
theorem solve2787 : AffineWireTree.Solves t2787 goal := N2787.conclusion
theorem solve2786 : AffineWireTree.Solves t2786 goal := N2786.conclusion
theorem solve2785 : AffineWireTree.Solves t2785 goal := AffineWireTree.combine t2785 l2785 goal solve2786 solve2787
theorem solve2784 : AffineWireTree.Solves t2784 goal := N2784.conclusion
theorem solve2783 : AffineWireTree.Solves t2783 goal := AffineWireTree.combine t2783 l2783 goal solve2784 solve2785
theorem solve2782 : AffineWireTree.Solves t2782 goal := AffineWireTree.combine t2782 l2782 goal solve2783 solve2788
theorem solve2781 : AffineWireTree.Solves t2781 goal := N2781.conclusion
theorem solve2780 : AffineWireTree.Solves t2780 goal := N2780.conclusion
theorem solve2779 : AffineWireTree.Solves t2779 goal := AffineWireTree.combine t2779 l2779 goal solve2780 solve2781
theorem solve2778 : AffineWireTree.Solves t2778 goal := N2778.conclusion
theorem solve2777 : AffineWireTree.Solves t2777 goal := AffineWireTree.combine t2777 l2777 goal solve2778 solve2779
theorem solve2776 : AffineWireTree.Solves t2776 goal := N2776.conclusion
theorem solve2775 : AffineWireTree.Solves t2775 goal := AffineWireTree.combine t2775 l2775 goal solve2776 solve2777
theorem solve2774 : AffineWireTree.Solves t2774 goal := AffineWireTree.combine t2774 l2774 goal solve2775 solve2782
theorem solve2773 : AffineWireTree.Solves t2773 goal := AffineWireTree.combine t2773 l2773 goal solve2774 solve2789
theorem solve2772 : AffineWireTree.Solves t2772 goal := AffineWireTree.combine t2772 l2772 goal solve2773 solve2798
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
    have v2172 : Valid t2172 x := by
      refine push_valid 38 t1746 ⟨negLinear l1746, true⟩ x v1746 ?_
      change 0 < evalLinear (negLinear l1746) x
      rw [evalLinear_neg, e1746]
      exact neg_pos.mpr (hneg 4920 (by decide))
    have e2172 : evalLinear l2172 x = signedMass w 3406 := eval_mask w 3406 l2172 (by decide +kernel)
    have v2770 : Valid t2770 x := by
      refine push_valid 38 t2172 ⟨negLinear l2172, true⟩ x v2172 ?_
      change 0 < evalLinear (negLinear l2172) x
      rw [evalLinear_neg, e2172]
      exact neg_pos.mpr (hneg 3406 (by decide))
    have e2770 : evalLinear l2770 x = signedMass w 3417 := eval_mask w 3417 l2770 (by decide +kernel)
    have v2771 : Valid t2771 x := by
      refine push_valid 38 t2770 ⟨l2770, false⟩ x v2770 ?_
      change 0 ≤ evalLinear l2770 x
      rw [e2770]
      exact hpos 3417 (by decide)
    have e2771 : evalLinear l2771 x = signedMass w 4284 := eval_mask w 4284 l2771 (by decide +kernel)
    have v2772 : Valid t2772 x := by
      refine push_valid 38 t2771 ⟨l2771, false⟩ x v2771 ?_
      change 0 ≤ evalLinear l2771 x
      rw [e2771]
      exact hpos 4284 (by decide)
    exact solve2772 x (fun j => hw.nonneg _) (weights_mass w hw) v2772
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
