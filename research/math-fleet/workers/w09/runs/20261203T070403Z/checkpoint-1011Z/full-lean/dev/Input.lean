






/-! Coefficientwise order and the exact top-block gain identity for MO 121687. -/
namespace MO121687.Full
open Finset MvPolynomial
abbrev Poly (σ : Type*) := MvPolynomial σ ℚ

/-- Pointwise comparison of rational coefficients in independent increments. -/
def Below {σ : Type*} (p q : Poly σ) : Prop := ∀ m, p.coeff m ≤ q.coeff m
def Positive {σ : Type*} (p : Poly σ) : Prop := ∀ m, 0 ≤ p.coeff m

namespace Positive
variable {σ : Type*} {p q : Poly σ}

theorem zero : Positive (0 : Poly σ) := by intro m; simp
theorem one : Positive (1 : Poly σ) := by classical intro m; simp [coeff_one]; split <;> norm_num
theorem const {c : ℚ} (h : 0 ≤ c) : Positive (C c : Poly σ) := by
  classical
  intro m
  rw [coeff_C]
  split <;> simp_all
theorem var (i : σ) : Positive (X i : Poly σ) := by
  classical
  intro m
  rw [coeff_X]
  split <;> norm_num
theorem add (hp : Positive p) (hq : Positive q) : Positive (p+q) := by
  intro m
  rw [coeff_add]
  exact add_nonneg (hp m) (hq m)
theorem mul (hp : Positive p) (hq : Positive q) : Positive (p*q) := by
  classical
  intro m
  rw [coeff_mul]
  exact sum_nonneg fun j _ => mul_nonneg (hp _) (hq _)
theorem pow (hp : Positive p) (n : ℕ) : Positive (p^n) := by
  induction n with
  | zero => simpa using (one (σ := σ))
  | succ n ih => rw [pow_succ]; exact ih.mul hp
theorem sum {ι : Type*} (s : Finset ι) (f : ι → Poly σ) (h : ∀ i ∈ s, Positive (f i)) :
    Positive (∑ i ∈ s, f i) := by
  intro m
  rw [coeff_sum]
  exact sum_nonneg fun i hi => h i hi m
theorem prod {ι : Type*} (s : Finset ι) (f : ι → Poly σ) (h : ∀ i ∈ s, Positive (f i)) :
    Positive (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (σ := σ))
  | insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))
theorem subst {τ : Type*} (hp : Positive p) (f : σ → Poly τ) (hf : ∀ i, Positive (f i)) :
    Positive (aeval f p) := by
  classical
  rw [p.as_sum, map_sum]
  apply sum
  intro d _
  rw [aeval_monomial]
  apply mul (const (hp d))
  unfold Finsupp.prod
  exact prod _ _ (fun i _ => (hf i).pow _)
end Positive

theorem below_iff {σ : Type*} (p q : Poly σ) : Below p q ↔ Positive (q-p) := by
  simp only [Below,Positive,coeff_sub,sub_nonneg]

theorem Below.mul_right {σ : Type*} {p q z : Poly σ} (h : Below p q) (hz : Positive z) :
    Below (p*z) (q*z) := by
  rw [below_iff,← sub_mul]
  exact ((below_iff _ _).mp h).mul hz

theorem Below.subst {σ τ : Type*} {p q : Poly σ} (h : Below p q) (f : σ → Poly τ)
    (hf : ∀ i, Positive (f i)) : Below (aeval f p) (aeval f q) := by
  rw [below_iff,←map_sub]
  exact ((below_iff _ _).mp h).subst f hf

/-- The local coefficient at degree d for a conditional law of the number
of slots assigned to the predecessor. -/
def gain {τ : Type*} (T : Finset τ) (law : τ → ℚ) (slots : τ → ℕ)
    (p : ℚ) (L d : ℕ) : ℚ :=
  (L.choose d : ℚ)*p^d - ∑ j ∈ T, law j*((L-slots j).choose d : ℚ)

private theorem expand_slots {σ : Type*} (a z : Poly σ) (p : ℚ)
    {c L D : ℕ} (hc : c ≤ L) (hL : L ≤ D) :
    a^c * (a + C p * z)^(L-c) = ∑ d ∈ range (D+1),
      C (((L-c).choose d:ℚ)*p^d) * a^(L-d) * z^d := by
  classical
  rw [add_comm a, add_pow, mul_sum]
  calc
    _ = ∑ d ∈ range (L-c+1), C (((L-c).choose d:ℚ)*p^d) * a^(L-d) * z^d := by
      apply sum_congr rfl
      intro d hd
      have h : c+(L-c-d) = L-d := by have := mem_range_succ_iff.mp hd; omega
      rw [← h, pow_add]
      simp only [mul_pow,map_mul,map_natCast,map_pow]
      ring
    _ = _ := by
      apply sum_subset (range_mono (by omega))
      intro d hd hnot
      have h : L-c < d := by simpa using hnot
      simp [Nat.choose_eq_zero_of_lt h]

/-- Including zero-weight unrealizable slots handles boundary Bernoulli atoms
without truncating the internal law. -/
theorem local_gain_identity {σ τ : Type*} (T : Finset τ) (law : τ → ℚ) (slots : τ → ℕ)
    (a z : Poly σ) (p : ℚ) {L D : ℕ} (hL : L ≤ D)
    (hslots : ∀ j ∈ T, slots j ≤ L ∨ law j = 0) :
    (a+C p*z)^L - ∑ j ∈ T, C (law j)*a^(slots j)*(a+z)^(L-slots j) =
      ∑ d ∈ range (D+1), C (gain T law slots p L d)*a^(L-d)*z^d := by
  have hnew := expand_slots a z p (c:=0) (Nat.zero_le L) hL
  simp only [pow_zero,one_mul,Nat.sub_zero] at hnew
  have hold (j : τ) (hj : j ∈ T) :
      C (law j)*a^(slots j)*(a+z)^(L-slots j) = ∑ d ∈ range (D+1),
        C (law j*((L-slots j).choose d : ℚ))*a^(L-d)*z^d := by
    rcases hslots j hj with hc | hz
    · have h := expand_slots a z 1 hc hL
      simp only [map_one,one_mul,one_pow,mul_one] at h
      rw [mul_assoc, h, mul_sum]
      apply sum_congr rfl
      intro d _
      rw [map_mul]
      ring
    · simp [hz]
  rw [hnew,sum_congr rfl hold,Finset.sum_comm (s:=T),← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  simp only [gain,map_sub,map_sum,map_mul]
  rw [sub_mul,sub_mul,Finset.sum_mul,Finset.sum_mul]

/-- The complete top gain with a finite grid of internal counts, arbitrary
rational grid weights, and arbitrary exterior polynomials. -/
theorem grouped_gain_identity {σ ι τ : Type*} (S : Finset ι) (T : Finset τ)
    (w : ι → ℚ) (ext : ι → Poly σ) (slots : ι → τ → ℕ) (law : ι → τ → ℚ)
    (a z : Poly σ) (p : ℚ) (L : ι → ℕ) (D : ℕ)
    (hL : ∀ i ∈ S, L i ≤ D)
    (hc : ∀ i ∈ S, ∀ j ∈ T, slots i j ≤ L i ∨ law i j = 0) :
    (∑ i ∈ S, C (w i)*ext i*((a+C p*z)^(L i) -
      ∑ j ∈ T, C (law i j)*a^(slots i j)*(a+z)^(L i-slots i j))) =
    ∑ d ∈ range (D+1),
      (∑ i ∈ S, C (w i * gain T (law i) (slots i) p (L i) d)*(ext i*a^(L i-d)))*z^d := by
  calc
    _ = ∑ i ∈ S, ∑ d ∈ range (D+1),
        C (w i * gain T (law i) (slots i) p (L i) d)*(ext i*a^(L i-d))*z^d := by
      apply sum_congr rfl
      intro i hi
      rw [local_gain_identity T (law i) (slots i) a z p (hL i hi) (hc i hi),mul_sum]
      apply sum_congr rfl
      intro d _
      rw [map_mul]
      ring
    _ = _ := by rw [sum_comm]; simp only [sum_mul]

#print axioms grouped_gain_identity
#print axioms Below.subst
end MO121687.Full






namespace MO121687.Full
open Finset MvPolynomial

/-- Sum over k distinct positions, retaining multiplicities of equal input values. -/
def elem {A : Type*} [CommSemiring A] : List A → ℕ → A
  | [], 0 => 1
  | [], _+1 => 0
  | _::_, 0 => 1
  | x::xs, k+1 => elem xs (k+1)+x*elem xs k

@[simp] theorem elem_zero {A : Type*} [CommSemiring A] (xs : List A) : elem xs 0 = 1 := by
  cases xs <;> rfl

theorem elem_replicate {A : Type*} [CommSemiring A] (x : A) (h k : ℕ) :
    elem (List.replicate h x) k = (h.choose k:A)*x^k := by
  induction h generalizing k with
  | zero => cases k <;> simp [elem]
  | succ h ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.replicate_succ,elem,ih,ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring

noncomputable def selector {A : Type*} [CommSemiring A] (xs : List A) : Polynomial A :=
  (xs.map (fun x => 1+Polynomial.C x*Polynomial.X)).prod

theorem selector_coeff {A : Type*} [CommSemiring A] (xs : List A) (k : ℕ) :
    (selector xs).coeff k = elem xs k := by
  induction xs generalizing k with
  | nil => cases k <;> simp [selector,elem,Polynomial.coeff_one]
  | cons x xs ih =>
    have h : selector (x::xs) = selector xs + Polynomial.C x*(Polynomial.X*selector xs) := by
      simp [selector, add_mul, mul_assoc]
    cases k with
    | zero => simp [h,ih]
    | succ k => simp [h,ih,elem]

/-- Separate selected positions in the top block from those in the exterior. -/
theorem elem_append {A : Type*} [CommSemiring A] (xs ys : List A) (k : ℕ) :
    elem (xs++ys) k = ∑ j ∈ range (k+1), elem xs (k-j)*elem ys j := by
  have h : selector (xs++ys) = selector ys * selector xs := by
    simp only [selector,List.map_append,List.prod_append]
    exact mul_comm _ _
  rw [←selector_coeff,h,Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro j _
  simp [selector_coeff,mul_comm]

/-- The recursive elementary sum is exactly the uniform-subset numerator. -/
theorem elem_ofFn {A : Type*} [CommSemiring A] {n : ℕ} (x : Fin n → A) (k : ℕ) :
    elem (List.ofFn x) k = ∑ t ∈ (univ : Finset (Fin n)).powersetCard k, ∏ i ∈ t, x i := by
  classical
  have h : selector (List.ofFn x) = ∏ i, (1+Polynomial.C (x i)*Polynomial.X) := by
    simp [selector, List.map_ofFn, List.prod_ofFn]
  rw [←selector_coeff,h,prod_one_add,Polynomial.finsetSum_coeff]
  have hh (t : Finset (Fin n)) :
      (∏ i ∈ t, (Polynomial.C (x i)*Polynomial.X)).coeff k =
      if t.card=k then ∏ i ∈ t,x i else 0 := by
    rw [Finset.prod_mul_distrib,←map_prod,prod_const,Polynomial.coeff_C_mul_X_pow]
    simp only [eq_comm]
  simp_rw [hh]
  rw [←sum_filter]
  congr 1
  ext s
  simp

theorem elem_positive {σ : Type*} (xs : List (Poly σ)) (h : ∀ x ∈ xs, Positive x) (k : ℕ) :
    Positive (elem xs k) := by
  induction xs generalizing k with
  | nil => cases k <;> simp [elem,Positive.one,Positive.zero]
  | cons x xs ih =>
    cases k with
    | zero => simp [Positive.one]
    | succ k =>
      simp only [elem]
      exact (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) _).add
        ((h x (List.mem_cons_self ..)).mul (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) _))

/-- Deleting a uniformly selected element is coefficientwise beneficial
when each exterior input is below a. This unnormalized version also works
at both boundary degrees, without division by a binomial coefficient. -/
theorem deletion_defect {σ : Type*} (a : Poly σ) (xs : List (Poly σ))
    (hpos : ∀ x ∈ xs, Positive x) (hmax : ∀ x ∈ xs, Below x a) (k : ℕ) :
    Positive (C ((xs.length:ℚ)-k)*a*elem xs k - C ((k:ℚ)+1)*elem xs (k+1)) := by
  induction xs generalizing k with
  | nil => cases k <;> simp [elem,Positive.zero]
  | cons x xs ih =>
    have hx := hpos x (List.mem_cons_self ..)
    have hp := fun y hy => hpos y (List.mem_cons_of_mem x hy)
    have hb := fun y hy => hmax y (List.mem_cons_of_mem x hy)
    have hd := (below_iff _ _).mp (hmax x (List.mem_cons_self ..))
    cases k with
    | zero =>
      have hh := (ih hp hb 0).add hd
      convert hh using 1
      simp [elem,map_add]
      ring
    | succ k =>
      have hh := ((ih hp hb (k+1)).add (hx.mul (ih hp hb k))).add
        (hd.mul (elem_positive xs hp (k+1)))
      convert hh using 1
      simp only [List.length_cons,Nat.cast_add_one,elem,map_sub,map_add,map_one]
      ring

noncomputable def elemMean {σ : Type*} (xs : List (Poly σ)) (k : ℕ) : Poly σ :=
  C (1/(xs.length.choose k:ℚ))*elem xs k

theorem elemMean_positive {σ : Type*} (xs : List (Poly σ)) (hp : ∀ x ∈ xs, Positive x) (k : ℕ) :
    Positive (elemMean xs k) :=
  (Positive.const (by positivity)).mul (elem_positive xs hp k)

/-- Mean elementary products with one more exterior selection are at most
the previous mean times a. This is the top-block monotonicity step. -/
theorem elemMean_delete {σ : Type*} (a : Poly σ) (xs : List (Poly σ))
    (hp : ∀ x ∈ xs, Positive x) (hb : ∀ x ∈ xs, Below x a) {k : ℕ} (hk : k < xs.length) :
    Below (elemMean xs (k+1)) (a*elemMean xs k) := by
  let n := xs.length
  have hnext : (n.choose (k+1):ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have hcur : (n.choose k:ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Nat.le_of_lt hk)).ne'
  have hn : (n.choose (k+1):ℚ)*((k:ℚ)+1) = (n.choose k:ℚ)*((n:ℚ)-k) := by
    have h := Nat.choose_succ_right_eq n k
    rw [← Nat.cast_sub (show k ≤ n from hk.le)]
    exact_mod_cast h
  let c : ℚ := 1/((n.choose (k+1):ℚ)*((k:ℚ)+1))
  have h₁ : c*((n:ℚ)-k) = 1/(n.choose k:ℚ) := by
    dsimp [c]
    field_simp
    linarith
  have h₂ : c*((k:ℚ)+1) = 1/(n.choose (k+1):ℚ) := by
    dsimp [c]
    field_simp
  have hh := (Positive.const (σ:=σ) (c:=c) (by dsimp [c]; positivity)).mul (deletion_defect a xs hp hb k)
  rw [below_iff]
  convert hh using 1
  unfold elemMean
  change a*(C (1/(n.choose k:ℚ))*_) - C (1/(n.choose (k+1):ℚ))*_ =
    C c*(C ((n:ℚ)-k)*a*_ - C ((k:ℚ)+1)*_)
  rw [← h₁,← h₂,map_mul,map_mul]
  ring

#print axioms elem_ofFn
#print axioms elemMean_delete
end MO121687.Full





namespace MO121687.Full
open Finset MvPolynomial

theorem Below.refl {σ : Type*} (p : Poly σ) : Below p p := fun _ => le_rfl
theorem Below.trans {σ : Type*} {p q r : Poly σ} (h : Below p q) (g : Below q r) : Below p r :=
  fun m => (h m).trans (g m)

/-- Raising g-1 identical highest coordinates and their predecessor to their mean
preserves the sum of all inputs. -/
theorem merge_sum {σ : Type*} (a z : Poly σ) (h : ℕ) :
    a + h • (a+z) = (h+1) • (a+C ((h:ℚ)/(h+1))*z) := by
  have hc : C ((h:ℚ)+1)*C ((h:ℚ)/(h+1)) = (h:Poly σ) := by
    rw [← map_mul, show ((h:ℚ)+1)*((h:ℚ)/(h+1)) = h by field_simp, map_natCast]
  simp only [nsmul_eq_mul,Nat.cast_add_one,map_add,map_one,map_natCast] at hc ⊢
  calc
    _ = (↑h+1)*a+↑h*z := by ring
    _ = (↑h+1)*a+((↑h+1)*C ((h:ℚ)/(h+1)))*z := by rw [hc]
    _ = _ := by ring

/-- Strictly lower inputs are the prefix; the former top level is a+z.
The local inequality can be checked once with arbitrary positive
polynomials, then iterated without rebuilding a cumulative substitution. -/
def MergeCondition {σ : Type*} (n : ℕ) (F : List (Poly σ) → Poly σ) : Prop :=
  ∀ (pre : List (Poly σ)) (a z : Poly σ) (h : ℕ),
    pre.length+(h+1)=n → 0<h →
    (∀ x ∈ pre, Positive x) → (∀ x ∈ pre, Below x a) → Positive a → Positive z →
    Below (F (pre++a::List.replicate h (a+z)))
      (F (pre++List.replicate (h+1) (a+C ((h:ℚ)/(h+1))*z)))

private theorem collapse {σ : Type*} {n : ℕ} {F : List (Poly σ) → Poly σ}
    (step : MergeCondition n F) (pre : List (Poly σ)) (top : Poly σ) (h : ℕ)
    (hn : pre.length+h=n) (hh : 0<h) (ht : Positive top)
    (hp : ∀ x ∈ pre, Positive x) (hs : pre.Pairwise Below) (hb : ∀ x ∈ pre, Below x top) :
    ∃ u, (pre++List.replicate h top).sum = (List.replicate n u).sum ∧
      Below (F (pre++List.replicate h top)) (F (List.replicate n u)) := by
  induction pre using List.reverseRecOn generalizing top h with
  | nil =>
    have e : h = n := by simpa using hn
    subst h
    exact ⟨top,by simp,by simpa using (Below.refl (F (List.replicate n top)))⟩
  | append_singleton pre a ih =>
    have pn : pre.length+(h+1) = n := by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hn
    have ha := hp a (by simp)
    have hba := hb a (by simp)
    have ppos : ∀ x∈pre, Positive x := fun x hx => hp x (by simp [hx])
    have hpa : ∀ x∈pre, Below x a :=
      fun x hx => (List.pairwise_append.mp hs).2.2 x hx a (by simp)
    let z := top-a
    let p : ℚ := (h:ℚ)/(h+1)
    let u := a+C p*z
    have hz : Positive z := (below_iff _ _).mp hba
    have hz' : Positive (C p*z) := (Positive.const (by dsimp [p]; positivity)).mul hz
    have hu : Positive u := ha.add hz'
    have hau : Below a u := by
      rw [below_iff]
      simpa [u] using hz'
    have hstep := step pre a z h pn hh ppos hpa ha hz
    have hadd : a+z=top := by dsimp [z]; ring
    rw [hadd] at hstep
    obtain ⟨v,hv,hvle⟩ := ih u (h+1) pn (by omega) hu ppos
      (List.pairwise_append.mp hs).1 (fun x hx => (hpa x hx).trans hau)
    refine ⟨v,?_,?_⟩
    · have hsum := merge_sum a z h
      rw [hadd] at hsum
      change a+h • top=(h+1) • u at hsum
      simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero,List.sum_replicate] at hv ⊢
      rw [add_assoc,hsum]
      exact hv
    · simpa [List.append_assoc] using hstep.trans hvle

/-- Global averaging on any nonempty sorted positive list. -/
theorem global_average {σ : Type*} {n r : ℕ} {F : List (Poly σ) → Poly σ}
    (step : MergeCondition n F) (diag : ∀ u, F (List.replicate n u) = u^r)
    (xs : List (Poly σ)) (hlen : xs.length=n) (hn : 0<n)
    (hp : ∀ x∈xs, Positive x) (hs : xs.Pairwise Below) :
    Below (F xs) ((C (1/(n:ℚ))*xs.sum)^r) := by
  induction xs using List.reverseRecOn with
  | nil => simp at hlen; omega
  | append_singleton pre a _ =>
    have hlen' : pre.length+1 = n := by simpa using hlen
    have hc := collapse step pre a 1 hlen' (by decide) (hp a (by simp))
      (fun x hx => hp x (by simp [hx])) (List.pairwise_append.mp hs).1
      (fun x hx => (List.pairwise_append.mp hs).2.2 x hx a (by simp))
    obtain ⟨v,hv,hvle⟩ := hc
    simp only [List.replicate_one] at hv hvle
    rw [diag] at hvle
    have he : C (1/(n:ℚ))*(pre++[a]).sum = v := by
      have hnq : (n:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      rw [hv,List.sum_replicate,nsmul_eq_mul,←mul_assoc,←MvPolynomial.C_eq_coe_nat,←map_mul]
      simp [hnq]
    rwa [he]

#print axioms merge_sum
#print axioms global_average
end MO121687.Full
