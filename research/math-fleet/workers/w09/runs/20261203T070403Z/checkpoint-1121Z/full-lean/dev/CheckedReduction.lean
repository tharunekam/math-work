import RoundedMixture
import GlobalIteration
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Units.Equiv
import Elementary
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Tactic.NormNum
import TopQOne
import TopOrder
import Mathlib.Tactic.IntervalCases
/- Source H2Assembly.lean -/

namespace MO121687.Full
open Finset MvPolynomial

theorem profile_diag {σ : Type*} {n s : ℕ} (hn : 0<n) (hs : s<n) (u : Poly σ) :
    profile n s (List.replicate n u) = (n.choose s:Poly σ)*u^(2*n-2) := by
  let q := baseline n s
  let b := singletons n s
  have hbn : b<n := Nat.mod_lt _ hn
  have hsum : n*q+2*s+b = 2*n-2 := by
    have h : n*q+b=baseSlots n s := Nat.div_add_mod _ _
    dsimp [baseSlots] at h
    omega
  have hne : (n.choose b:ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hbn.le).ne'
  have hc : C (1/(n.choose b:ℚ))*(n.choose b:Poly σ)=1 := by
    rw [←MvPolynomial.C_eq_coe_nat,←map_mul]
    simp [hne]
  simp only [profile,component,List.prod_replicate,List.map_replicate,elem_replicate]
  change C (1/(n.choose b:ℚ))*((u^n)^q*((n.choose s:Poly σ)*(u^2)^s)*
    ((n.choose b:Poly σ)*u^b)) = _
  rw [←hsum,pow_add,pow_add,pow_mul,pow_mul]
  calc
    _ = (C (1/(n.choose b:ℚ))*(n.choose b:Poly σ))*((n.choose s:Poly σ)*
      (((u^n)^q*(u^2)^s)*u^b)) := by ring
    _ = _ := by rw [hc,one_mul]

theorem mixture_diag {σ : Type*} {n : ℕ} (hn : 0<n) (u : Poly σ) :
    mixture n (List.replicate n u)=u^(2*n-2) := by
  rw [mixture,profile_diag hn hn]
  rw [sum_congr rfl (fun s hs => profile_diag hn (mem_range.mp hs) u)]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul]
  rw [←sum_mul]
  have h : 1 + (∑ s∈range n,n.choose s) = 2^n := by
    have hh := Nat.sum_range_choose n
    rw [sum_range_succ,Nat.choose_self] at hh
    omega
  have h' : (1:Poly σ) + (∑ s∈range n,(n.choose s:Poly σ)) = (2:Poly σ)^n := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat] using
      congrArg (fun t : ℕ => (t:Poly σ)) h
  have he (p z : Poly σ) : z+p*z=(1+p)*z := by ring
  rw [he,h',←mul_assoc,←map_ofNat C 2,←map_pow,←map_mul,←mul_pow]
  norm_num

private theorem aeval_elem {σ τ : Type*} (f : σ → Poly τ) (xs : List (Poly σ)) (s : ℕ) :
    aeval f (elem xs s) = elem (xs.map (aeval f)) s := by
  induction xs generalizing s with
  | nil => cases s <;> simp [elem]
  | cons x xs ih => cases s <;> simp [elem,ih]

theorem mixture_subst {σ τ : Type*} (f : σ → Poly τ) (n : ℕ) (xs : List (Poly σ)) :
    aeval f (mixture n xs) = mixture n (xs.map (aeval f)) := by
  have h (s : ℕ) : aeval f (profile n s xs) = profile n s (xs.map (aeval f)) := by
    simp [profile,component,map_list_prod,aeval_elem,List.map_map,Function.comp_def]
  simp [mixture,h]

noncomputable def shape3 {σ : Type*} (n : ℕ) (a b c : Poly σ) :=
  a::(a+b)::List.replicate (n-2) (a+b+c)

/-- A single three-variable coefficient comparison, sufficient for every
ordered terminal chain with two exceptional terms. -/
def Endpoint (n : ℕ) : Prop :=
  let xs := shape3 n (X (0:Fin 3)) (X (1:Fin 3)) (X (2:Fin 3))
  Below (mixture n xs) ((C (1/(n:ℚ))*xs.sum)^(2*n-2))

theorem endpoint_terminal {σ : Type*} {n : ℕ} (hn : 2<n) (endpoint : Endpoint n) :
    TerminalBound n (2*n-2) 2 (mixture (σ:=σ) n) := by
  intro pre top h hlen hcut hh hp hs hb ht
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hcut
  have hlen' : 2+h=n := by simpa using hlen
  have hh' : n-2=h := by omega
  have ha := hp a (by simp)
  have hab : Below a b := by simpa using hs
  have hbt := hb b (by simp)
  let f : Fin 3 → Poly σ := fun i => if i=0 then a else if i=1 then b-a else top-b
  have hf (i : Fin 3) : Positive (f i) := by
    dsimp [f]
    split
    · exact ha
    · split
      · exact (below_iff _ _).mp hab
      · exact (below_iff _ _).mp hbt
  have B := endpoint.subst f hf
  have hx : (shape3 n (X (0:Fin 3)) (X (1:Fin 3)) (X (2:Fin 3))).map (aeval f) =
      [a,b]++List.replicate h top := by
    simp [shape3,f,hh',show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
  rw [mixture_subst,hx,map_pow,map_mul,aeval_C,map_list_sum,hx] at B
  exact B

/-- The exact indexed rounded comparison in R1.H2, in arbitrary target
variables. The small and large local certificates may be supplied independently. -/
theorem h2_from_certificates {σ : Type*}
    (four : ∀ (A : Fin 4 → Poly σ), (∀ i, Positive (A i)) →
      (∀ i j, i≤j → Below (A i) (A j)) →
      Below (mixture 4 (List.ofFn A)) ((C (1/4:ℚ)*∑ i,A i)^6))
    (small : ∀ n, 5≤n → n<40 → ZeroCertificates n 2)
    (ends : ∀ n, 4≤n → n<40 → Endpoint n)
    (large : ∀ n, 40≤n → ZeroCertificates n 0)
    (n : ℕ) (hn : 4≤n) (A : Fin n → Poly σ)
    (hp : ∀ i, Positive (A i)) (hs : ∀ i j, i≤j → Below (A i) (A j)) :
    Below (C ((1/2:ℚ)^n)* ∑ S : Finset (Fin n), rawRounded A (if S=univ then ∅ else S))
      ((C (1/(n:ℚ))*∑ i,A i)^(2*n-2)) := by
  by_cases hn4 : n=4
  · subst n
    rw [←mixture_eq_indexed]
    exact four A hp hs
  let xs := List.ofFn A
  have hlen : xs.length=n := List.length_ofFn
  have hpos : ∀ x∈xs, Positive x := by
    simpa [xs] using hp
  have hord : xs.Pairwise Below := List.pairwise_ofFn.mpr fun _ _ hij => hs _ _ hij.le
  rw [←mixture_eq_indexed,←List.sum_ofFn]
  by_cases hsmall : n<40
  · exact global_average_until (mixture_merge _ _ (by omega) (small n (by omega) hsmall))
      (endpoint_terminal (by omega) (ends n hn hsmall)) xs hlen (by omega) hpos hord
  · have step := mixture_merge (σ:=σ) _ _ (by omega) (large n (by omega))
    exact global_average (fun pre a z h hn hh => step pre a z h hn (by omega) hh)
      (mixture_diag (by omega)) xs hlen (by omega) hpos hord

#print axioms mixture_diag
#print axioms endpoint_terminal
#print axioms h2_from_certificates
end MO121687.Full
/- Source FourEndpoint.lean -/

namespace MO121687.Full
open Finset MvPolynomial

noncomputable def fourList : List (Poly (Fin 4)) :=
  let a := X (0:Fin 4)
  let b := a+X 1
  let c := b+X 2
  [a,b,c,c+X 3]

/-- The finite certificate consists of 84 coefficients of a homogeneous
quartic-variable polynomial of degree six. -/
def EndpointFour : Prop :=
  Below (mixture 4 fourList) ((C (1/4:ℚ)*fourList.sum)^6)

theorem endpointFour_apply {σ : Type*} (endpoint : EndpointFour) (A : Fin 4 → Poly σ)
    (hp : ∀ i, Positive (A i)) (hchain : ∀ i j, i≤j → Below (A i) (A j)) :
    Below (mixture 4 (List.ofFn A)) ((C (1/4:ℚ)*∑ i,A i)^6) := by
  let f (i : Fin 4) := if i=0 then A 0 else if i=1 then A 1-A 0 else
    if i=2 then A 2-A 1 else A 3-A 2
  have hf (i : Fin 4) : Positive (f i) := by
    dsimp [f]
    split
    · exact hp 0
    · split
      · exact (below_iff _ _).mp (hchain 0 1 (by decide))
      · split
        · exact (below_iff _ _).mp (hchain 1 2 (by decide))
        · exact (below_iff _ _).mp (hchain 2 3 (by decide))
  have H := endpoint.subst f hf
  have hlist : fourList.map (aeval f) = List.ofFn A := by
    simp [fourList,f,List.ofFn_succ,
      show (1:Fin 4) ≠ 0 by decide,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,
      show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide]
  rw [mixture_subst,hlist,map_pow,map_mul,aeval_C,map_list_sum,hlist,List.sum_ofFn] at H
  exact H

#print axioms endpointFour_apply
end MO121687.Full
/- Source MuirheadTransfer.lean -/

namespace MO121687.Full
open Finset MvPolynomial

private theorem pow_below {σ : Type*} {x y : Poly σ} (hx : Positive x) (hy : Positive y)
    (h : Below x y) (k : ℕ) : Below (x^k) (y^k) := by
  induction k with
  | zero => exact Below.refl _
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact (ih.mul_right hx).trans (by simpa [mul_comm] using h.mul_right (hy.pow k))

/-- Positive differences of two ordered powers prove one symmetric
degree-preserving transfer without any general Muirhead machinery. -/
theorem transfer_pair {σ : Type*} (x y : Poly σ) (l d : ℕ)
    (hx : Positive x) (hy : Positive y) (h : Below x y ∨ Below y x) :
    Below (x^(l+d+1)*y^(l+1)+y^(l+d+1)*x^(l+1))
      (x^(l+d+2)*y^l+y^(l+d+2)*x^l) := by
  have H (a b : Poly σ) (ha : Positive a) (hb : Positive b) (hab : Below a b) :
      Positive ((b-a)*(b^(d+1)-a^(d+1))) :=
    ((below_iff _ _).mp hab).mul ((below_iff _ _).mp (pow_below ha hb hab (d+1)))
  have hpos : Positive ((y-x)*(y^(d+1)-x^(d+1))) := by
    rcases h with h|h
    · exact H x y hx hy h
    · convert H y x hy hx h using 1 <;> ring
  rw [below_iff]
  convert ((hx.mul hy).pow l).mul hpos using 1
  simp only [pow_add,pow_one,pow_two,mul_pow]
  ring

abbrev PermN (n : ℕ) := Equiv.Perm (Fin n)
noncomputable def orbitTerm {n : ℕ} {σ : Type*} (A : Fin n → Poly σ)
    (e : Fin n → ℕ) (p : PermN n) := ∏ i, (A (p i))^(e i)

noncomputable def orbitSum {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) (e : Fin n → ℕ) :=
  ∑ p : PermN n, orbitTerm A e p

def move {n : ℕ} (e : Fin n → ℕ) (i j : Fin n) :=
  Function.update (Function.update e i (e i-1)) j (e j+1)

private theorem pair_prod {n : ℕ} {R : Type*} [CommMonoid R] (f : Fin n → R)
    {i j : Fin n} (h : i≠j) :
    (∏ k,f k) = (∏ k ∈ (univ.erase i).erase j,f k) * (f i*f j) := by
  rw [← prod_erase_mul _ f (mem_univ i),
    ← prod_erase_mul _ f (mem_erase.mpr ⟨h.symm,mem_univ j⟩)]
  ac_rfl

private theorem sum_swap {n : ℕ} {R : Type*} [AddCommMonoid R] (f : PermN n → R)
    (i j : Fin n) : (∑ p : PermN n, f (p * Equiv.swap i j)) = ∑ p, f p := by
  exact Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) f

theorem orbit_transfer {n : ℕ} {σ : Type*} (A : Fin n → Poly σ)
    (hp : ∀ i, Positive (A i)) (hchain : ∀ i j, i≤j → Below (A i) (A j))
    (e : Fin n → ℕ) (i j : Fin n) (hgap : e j+2 ≤ e i) :
    Below (orbitSum A (move e i j)) (orbitSum A e) := by
  classical
  have hij : i≠j := by rintro rfl; omega
  let t := Equiv.swap i j
  let s : Finset (Fin n) := (univ.erase i).erase j
  have pair (p : PermN n) : Below
      (orbitTerm A (move e i j) p + orbitTerm A (move e i j) (p*t))
      (orbitTerm A e p + orbitTerm A e (p*t)) := by
    let x := A (p i)
    let y := A (p j)
    let l := e j
    let d := e i-e j-2
    let rest := ∏ k∈s,(A (p k))^(e k)
    have he : e i=l+d+2 := by dsimp [l,d]; omega
    have he' : e i-1=l+d+1 := by omega
    have hm : move e i j i=l+d+1 := by simp [move,hij,he']
    have hm' : move e i j j=l+1 := by simp [move,l]
    have H (v : Fin n → ℕ) (hv : ∀ k∈s, v k = e k) :
        orbitTerm A v p = rest*(x^(v i)*y^(v j)) ∧
        orbitTerm A v (p*t) = rest*(y^(v i)*x^(v j)) := by
      have hrest : (∏ k∈s,(A (p k))^(v k)) = rest :=
        prod_congr rfl fun k hk => by rw [hv k hk]
      have hswap : (∏ k∈s,(A ((p*t) k))^(v k)) = rest := by
        apply prod_congr rfl
        intro k hk
        obtain ⟨hkj,hki,_⟩ := (show k ≠ j ∧ k ≠ i ∧ k∈(univ:Finset (Fin n)) from
          by simpa only [s,mem_erase] using hk)
        simp [t,Equiv.swap_apply_of_ne_of_ne hki hkj,hv k hk]
      constructor
      · exact (pair_prod _ hij).trans (by rw [hrest])
      · exact (pair_prod _ hij).trans (by rw [hswap]; simp [t,x,y])
    have H₀ := H e (fun _ _ => rfl)
    have H₁ := H (move e i j) (fun k hk => by
      obtain ⟨hkj,hki,_⟩ := (show k ≠ j ∧ k ≠ i ∧ k∈(univ:Finset (Fin n)) from
        by simpa only [s,mem_erase] using hk)
      simp [move,hki,hkj])
    have hr : Positive rest := Positive.prod _ _ fun k _ => (hp _).pow _
    have ord : Below x y ∨ Below y x := (le_total (p i) (p j)).imp (hchain _ _) (hchain _ _)
    have B := (transfer_pair x y l d (hp _) (hp _) ord).mul_right hr
    rw [H₁.1,H₁.2,H₀.1,H₀.2,hm,hm',he]
    simpa only [add_mul,mul_comm rest] using B
  intro m
  have H := sum_le_sum (fun p (_ : p ∈ (univ:Finset (PermN n))) => pair p m)
  simp only [coeff_add,sum_add_distrib] at H
  rw [sum_swap (fun p => (orbitTerm A (move e i j) p).coeff m) i j,
    sum_swap (fun p => (orbitTerm A e p).coeff m) i j] at H
  simp only [orbitSum,coeff_sum]
  linarith

#print axioms orbit_transfer
end MO121687.Full
/- Source MuirheadBalance.lean -/

namespace MO121687.Full
open Finset MvPolynomial

private theorem sum_pair {n : ℕ} (f : Fin n → ℕ) {i j : Fin n} (h : i≠j) :
    (∑ k,f k) = (∑ k ∈ (univ.erase i).erase j,f k) + (f i+f j) := by
  rw [←sum_erase_add _ f (mem_univ i), ←sum_erase_add _ f (mem_erase.mpr ⟨h.symm,mem_univ j⟩)]
  omega

private theorem move_pair {n : ℕ} (f : ℕ → ℕ) (e : Fin n → ℕ) {i j : Fin n} (h : i≠j) :
    (∑ k, f (move e i j k)) =
      (∑ k∈(univ.erase i).erase j,f (e k)) + (f (e i-1) + f (e j+1)) := by
  rw [sum_pair _ h]
  congr 1
  · apply sum_congr rfl
    intro k hk
    obtain ⟨hkj,hki,_⟩ := (show k ≠ j ∧ k ≠ i ∧ k∈(univ:Finset (Fin n)) from
      by simpa only [mem_erase] using hk)
    simp [move,hki,hkj]
  · simp [move,h]

private theorem both_sides {n r : ℕ} (e : Fin n → ℕ) (hm : ∑ k,e k = n*r)
    (hne : ¬ ∀ i, e i = r) : (∃ i, r<e i) ∧ ∃ j, e j<r := by
  classical
  obtain ⟨k,hk⟩ := not_forall.mp hne
  have hconst : ∑ _ : Fin n, r = n*r := by simp
  constructor
  · by_contra! h
    have hs := sum_lt_sum (g:=fun _ : Fin n => r) (s:=univ) (fun i _ => h i)
      ⟨k,mem_univ k,lt_of_le_of_ne (h k) hk⟩
    omega
  · by_contra! h
    have hs := sum_lt_sum (f:=fun _ : Fin n => r) (s:=univ) (fun i _ => h i)
      ⟨k,mem_univ k,lt_of_le_of_ne (h k) (Ne.symm hk)⟩
    omega

/-- Any exponent vector with average r dominates the balanced orbit. -/
theorem orbit_balanced {n : ℕ} {σ : Type*} (A : Fin n → Poly σ)
    (hp : ∀ i, Positive (A i)) (hchain : ∀ i j, i≤j → Below (A i) (A j))
    (r : ℕ) (e : Fin n → ℕ) (hm : ∑i,e i=n*r) :
    Below (orbitSum A (fun _=>r)) (orbitSum A e) := by
  classical
  by_cases he : ∀ i, e i=r
  · rw [show e=(fun _=>r) from funext he]; exact Below.refl _
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := both_sides e hm he
  have hij : i≠j := by rintro rfl; omega
  have hsum : ∑ k, move e i j k = n*r := by
    have h := move_pair id e hij
    simp only [id_eq] at h
    rw [h,←hm,sum_pair e hij]
    omega
  have hdec : (∑ k,(move e i j k-r)) < ∑ k,(e k-r) := by
    rw [move_pair (fun l=>l-r) e hij,sum_pair (fun k=>e k-r) hij]
    omega
  exact (orbit_balanced A hp hchain r (move e i j) hsum).trans
    (orbit_transfer A hp hchain e i j (by omega))
termination_by ∑ k,(e k-r)
decreasing_by exact hdec

private theorem elem_perm {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) (p : PermN n) (r : ℕ) :
    elem (List.ofFn fun i => A (p i)) r = elem (List.ofFn A) r := by
  rw [←selector_coeff,←selector_coeff]
  congr 1
  simp only [selector,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
  exact Equiv.prod_comp p (fun i => 1+Polynomial.C (A i)*Polynomial.X)

private theorem sym_const {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) (r : ℕ) :
    orbitSum A (fun _ => r) = (Fintype.card (PermN n):Poly σ)*(∏ i,A i)^r := by
  have H (p : PermN n) : orbitTerm A (fun _ => r) p = (∏ i,A i)^r := by
    unfold orbitTerm
    rw [Finset.prod_pow,Equiv.prod_comp p A]
  simp only [orbitSum,H,sum_const,card_univ,nsmul_eq_mul]

private theorem orbit_rectangles {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) (r : ℕ) :
    (∑ t∈(univ : Finset (Fin n)).powersetCard r, orbitSum A (fun i=>if i∈t then n else 0)) =
      (Fintype.card (PermN n):Poly σ) * elem (List.ofFn fun i=>A i^n) r := by
  classical
  unfold orbitSum
  rw [sum_comm]
  have H (p : PermN n) :
      (∑ t∈(univ : Finset (Fin n)).powersetCard r,
        orbitTerm A (fun i => if i∈t then n else 0) p) =
      elem (List.ofFn fun i=>A i^n) r := by
    rw [←elem_perm (fun i=>A i^n) p,elem_ofFn]
    apply sum_congr rfl
    intro t _
    unfold orbitTerm
    calc
      _ = ∏ i, if i∈t then A (p i)^n else 1 := by
        apply prod_congr rfl; intro i _; split <;> simp_all
      _ = _ := by rw [←prod_filter]; simp
  simp only [H,sum_const,card_univ,nsmul_eq_mul]

/-- Rectangular Muirhead inequality for arbitrary coefficientwise ordered
nonnegative polynomial inputs, in the exact normalization required by H1. -/
theorem rectangular {n r : ℕ} {σ : Type*} (A : Fin n → Poly σ)
    (hp : ∀ i, Positive (A i)) (hchain : ∀ i j, i≤j → Below (A i) (A j)) (hr : r≤n) :
    Below ((∏ i,A i)^r)
      (C (1/(n.choose r:ℚ)) * ∑ t∈(univ : Finset (Fin n)).powersetCard r, ∏ i∈t,A i^n) := by
  classical
  let S := (univ : Finset (Fin n)).powersetCard r
  have H (t : Finset (Fin n)) (ht : t∈S) :
      Below (orbitSum A (fun _=>r)) (orbitSum A (fun i=>if i∈t then n else 0)) := by
    apply orbit_balanced A hp hchain
    rw [←sum_filter]
    simp [(mem_powersetCard.mp ht).2,Nat.mul_comm]
  have Htot (m) := sum_le_sum (fun t (ht : t∈S) => H t ht m)
  have Hpoly : Below (∑ _t∈S,orbitSum A (fun _=>r))
      (∑ t∈S,orbitSum A (fun i=>if i∈t then n else 0)) := by
    intro m; simpa only [coeff_sum] using Htot m
  rw [show S=(univ : Finset (Fin n)).powersetCard r from rfl,orbit_rectangles,sym_const,
    sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul] at Hpoly
  intro m
  have h := Hpoly m
  simp only [←MvPolynomial.C_eq_coe_nat,coeff_C_mul] at h
  rw [coeff_C_mul,←elem_ofFn]
  have hcard : (0:ℚ) < Fintype.card (PermN n) := by exact_mod_cast Fintype.card_pos
  have hchoose : (0:ℚ) < n.choose r := by exact_mod_cast Nat.choose_pos hr
  rw [one_div,←div_eq_inv_mul,le_div_iff₀ hchoose]
  apply le_of_mul_le_mul_right (a:= (Fintype.card (PermN n):ℚ)) _ hcard
  linarith only [h]

#print axioms orbit_balanced
#print axioms rectangular
end MO121687.Full
/- Source OriginalReduction.lean -/

namespace MO121687.Full
open Finset MvPolynomial

/-- Coefficientwise rectangular rounding on the cumulative variables of the
original problem. Its type is definitionally the R1.H1 premise. -/
theorem h1_original (n r : ℕ) (_ : 4≤n) (hr : r<n) :
    let x : Fin n → Poly (Fin n) := fun k => ∑ i ∈ univ.filter (fun i => i≤k),X i
    ∀ m, ((∏ i,x i)^r).coeff m ≤
      (C (1/(n.choose r:ℚ))* ∑ t ∈ univ.powersetCard r, ∏ i∈t,(x i)^n).coeff m := by
  let x : Fin n → Poly (Fin n) := fun k => ∑ i ∈ univ.filter (fun i => i≤k),X i
  have hp (i) : Positive (x i) := Positive.sum _ _ fun k _ => Positive.var k
  have hchain (i j : Fin n) (hij : i≤j) : Below (x i) (x j) := by
    intro m
    simp only [x,coeff_sum]
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.trans hij⟩
    · exact fun k _ _ => Positive.var k m
  exact rectangular x hp hchain hr.le

/-- Complete H2 reduction to arithmetical q=0 grid certificates and
three/four-variable finite endpoints. The target matches the R1.H2 premise. -/
theorem h2_original (four : EndpointFour)
    (small : ∀ n, 5≤n → n<40 → ZeroCertificates n 2)
    (ends : ∀ n, 4≤n → n<40 → Endpoint n)
    (large : ∀ n, 40≤n → ZeroCertificates n 0)
    (n : ℕ) (hn : 4≤n) (A : Fin n → Poly (Fin n))
    (hpos : ∀ i m, 0 ≤ (A i).coeff m) (hchain : ∀ i j, i≤j → ∀ m, (A i).coeff m ≤ (A j).coeff m) :
    let rounded := fun S : Finset (Fin n) =>
      let U : Finset (Fin n) := if S=univ then ∅ else S
      let b := 2*(n-1-U.card)
      (∏ i∈U,A i)^2 * (∏ i,A i)^(b/n) * (C (1/(n.choose (b%n):ℚ)) *
        ∑ T∈univ.powersetCard (b%n),∏ i∈T,A i)
    ∀ m, (C ((1/2:ℚ)^n)* ∑ S, rounded S).coeff m ≤ ((C (1/(n:ℚ))*∑ i,A i)^(2*n-2)).coeff m :=
  h2_from_certificates (fun A hp hc => endpointFour_apply four A hp hc) small ends large n hn A hpos hchain

#print axioms h1_original
#print axioms h2_original
end MO121687.Full
/- Source R1Reduction.lean -/
/- Imported R1 proofs are from the existing @UlteriorAI reduction, commit
047ae02. The type below is copied from the registered MO 121687 statement. -/

/-!
# Rounding the product exponents in Delanoy's coefficient conjecture

Choose the first summand in the factors indexed by a proper subset S. The resulting monomial
has a common exponent b = 2(n - 1 - |S|) and an extra 2n at each index of S.
Choosing every first summand gives the same monomial as choosing none.

Write b = nq + r. H1 is the rectangular Muirhead comparison that bounds the common
remainder by the average over r-subsets. The rounded product then has degree 2n - 2 in
the ordered inputs A_i = x_i^n. H2 compares this smaller polynomial with the ordinary
power of their arithmetic mean. In dimension three the rounded right side at A = (0, 1, 1)
is 5/24, exceeding the left side 16/81. The proof therefore expands the original polynomial
directly in that dimension.

Ewan Delanoy posed the original question at https://mathoverflow.net/questions/121687.
The desk note by @MMexicann describes the two possible exponent levels of a product term.
H1 uses the exponent comparison from R. F. Muirhead's symmetric-mean inequality.
See https://doi.org/10.1017/S001309150003460X.
-/

namespace OMA.R_mo_121687_R1
open MvPolynomial
open scoped BigOperators

/-- Round the equal exponents r to n on a uniformly chosen r-subset. -/
def H1 : Prop :=
  ∀ (n r : ℕ), 4 ≤ n → r < n →
    let x : Fin n → MvPolynomial (Fin n) ℚ :=
      fun k => ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), X i
    ∀ m, ((∏ i, x i)^r).coeff m ≤
      (C (1 / (n.choose r : ℚ)) *
        ∑ T ∈ Finset.univ.powersetCard r, ∏ i ∈ T, (x i)^n).coeff m

/-- The degree-(2n-2) coefficient comparison on a coefficientwise increasing chain. -/
def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ A : Fin n → MvPolynomial (Fin n) ℚ,
    (∀ i m, 0 ≤ (A i).coeff m) →
    (∀ i j, i ≤ j → ∀ m, (A i).coeff m ≤ (A j).coeff m) →
    let rounded := fun S : Finset (Fin n) =>
      let U : Finset (Fin n) := if S = Finset.univ then ∅ else S
      let b := 2 * (n - 1 - U.card)
      (∏ i ∈ U, A i)^2 * (∏ i, A i)^(b/n) *
        (C (1 / (n.choose (b%n) : ℚ)) *
          ∑ T ∈ Finset.univ.powersetCard (b%n), ∏ i ∈ T, A i)
    ∀ m, (C ((1/2 : ℚ)^n) * ∑ S, rounded S).coeff m ≤
      ((C (1/(n : ℚ)) * ∑ i, A i)^(2*n-2)).coeff m

section CoefficientCalculations

private theorem component {R : Type*} [CommMonoid R] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → R) (S : Finset (Fin n)) :
    let U : Finset (Fin n) := if S = Finset.univ then ∅ else S
    (∏ i ∈ S, x i^(2*n-2)) * (∏ i ∈ Sᶜ, (∏ j ∈ Finset.univ.erase i, x j)^2) =
      (∏ i ∈ U, x i^n)^2 * (∏ i, x i)^(2*(n-1-U.card)) := by
  classical
  dsimp only
  by_cases hall : S = Finset.univ
  · subst S
    simp only [Finset.compl_univ, Finset.prod_empty, mul_one, if_true, Finset.card_empty,
      tsub_zero, one_pow, one_mul, Finset.prod_pow]
    congr 1
    omega
  rw [if_neg hall]
  have hs : S.card < n := by
    simpa using Finset.card_lt_card (ssubset_of_subset_of_ne (Finset.subset_univ _) hall)
  have hex (i : Fin n) :
      (∏ j ∈ Finset.univ.erase i, x j)^2 = ∏ j, if j ≠ i then x j^2 else 1 := by
    rw [← Finset.prod_pow, ← Finset.prod_filter]
    congr 1
    ext j
    simp
  simp_rw [hex]
  rw [Finset.prod_comm (s := Sᶜ)]
  have inner (j : Fin n) :
      (∏ i ∈ Sᶜ, if j ≠ i then x j^2 else 1) = x j ^ (2 * (Sᶜ.erase j).card) := by
    rw [← Finset.prod_filter, Finset.prod_const, ← pow_mul]
    have hf : Sᶜ.filter (fun i => j ≠ i) = Sᶜ.erase j := by
      ext i
      simp [ne_comm, and_comm]
    rw [hf]
  simp_rw [inner]
  have prod_on (T : Finset (Fin n)) (f : Fin n → R) :
      (∏ j ∈ T, f j) = ∏ j, if j ∈ T then f j else 1 := by
    rw [← Finset.prod_filter]; simp
  rw [prod_on S (fun i => x i ^ (2*n-2)), prod_on S (fun i => x i^n),
    ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · have hc : i ∉ Sᶜ := by simpa
    simp only [hi, if_true, Finset.erase_eq_of_notMem hc, Finset.card_compl, Fintype.card_fin,
      ← pow_mul, ← pow_add]
    congr 1
    omega
  · have hc : i ∈ Sᶜ := by simpa
    simp only [hi, if_false, one_pow, one_mul, Finset.card_erase_of_mem hc, Finset.card_compl,
      Fintype.card_fin]
    congr 1
    omega

private theorem with_coeff_order {σ : Type*} {target : Prop}
    (work : ∀ [PartialOrder (MvPolynomial σ ℚ)] [IsOrderedRing (MvPolynomial σ ℚ)],
      (∀ p q : MvPolynomial σ ℚ, p ≤ q ↔ ∀ d, p.coeff d ≤ q.coeff d) → target) : target := by
  classical
  let _ : PartialOrder (MvPolynomial σ ℚ) :=
    PartialOrder.lift (fun p d => p.coeff d) (fun _ _ h => MvPolynomial.ext _ _ (congrFun h))
  have hmul {a b c : MvPolynomial σ ℚ} (ha : 0 ≤ a) (h : b ≤ c) : a*b ≤ a*c := by
    intro d
    simp only [coeff_mul]
    apply Finset.sum_le_sum
    intro e _
    refine mul_le_mul_of_nonneg_left (h e.2) ?_
    simpa only [coeff_zero] using ha e.1
  let _ : IsOrderedRing (MvPolynomial σ ℚ) := {
    add_le_add_left := fun a b h c => by
      intro d
      simpa only [coeff_add] using add_le_add_left (h d) (c.coeff d)
    zero_le_one := by intro d; simp only [coeff_zero, coeff_one]; split <;> norm_num
    mul_le_mul_of_nonneg_left := fun {_} h {_ _} hab => hmul h hab
    mul_le_mul_of_nonneg_right := fun {c} h {a b} hab => by simpa only [mul_comm c] using hmul h hab }
  exact work (fun _ _ => Iff.rfl)

set_option maxHeartbeats 4000000 in
private theorem three_numerator {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (a b c : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ 8*(a^3 + (a+b)^3 + (a+b+c)^3)^4 -
      81*((a^4 + ((a+b)*(a+b+c))^2) * ((a+b)^4 + (a*(a+b+c))^2) *
        ((a+b+c)^4 + (a*(a+b))^2)) := by
  ring_nf
  repeat' apply add_nonneg
  all_goals repeat' apply mul_nonneg
  all_goals first
    | assumption
    | exact pow_nonneg ha _
    | exact pow_nonneg hb _
    | exact pow_nonneg hc _
    | exact Nat.ofNat_nonneg _

set_option maxHeartbeats 4000000 in
private theorem three_nonneg
    (m : Fin 3 →₀ ℕ) :
    let x : Fin 3 → MvPolynomial (Fin 3) ℚ :=
      fun k => ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), X i
    0 ≤ ((C (1/3 : ℚ) * ∑ i, x i^3)^4 -
      ∏ i, C (1/2 : ℚ) * (x i^4 + (∏ j ∈ Finset.univ.erase i, x j)^2)).coeff m := by
  classical
  apply with_coeff_order (σ := Fin 3)
  intro _ _ cmp
  let P := MvPolynomial (Fin 3) ℚ
  have hX (i : Fin 3) : (0 : P) ≤ X i := by
    apply (cmp _ _).2
    intro d
    simp only [coeff_zero, coeff_X]
    split <;> norm_num
  let a : P := X (0 : Fin 3)
  let b : P := X (1 : Fin 3)
  let c : P := X (2 : Fin 3)
  have ha : 0 ≤ a := hX 0
  have hb : 0 ≤ b := hX 1
  have hc : 0 ≤ c := hX 2
  let L := a^3 + (a+b)^3 + (a+b+c)^3
  let R := (a^4 + ((a+b)*(a+b+c))^2) *
    ((a+b)^4 + (a*(a+b+c))^2) * ((a+b+c)^4 + (a*(a+b))^2)
  have hnum : (0 : P) ≤ 8*L^4 - 81*R := three_numerator a b c ha hb hc
  have hrat : (0 : P) ≤ C (1/648 : ℚ) := by
    apply (cmp _ _).2
    intro d
    simp only [coeff_zero, coeff_C]
    split <;> norm_num
  have hscaled := mul_nonneg hrat hnum
  have hpoly : C (1/648 : ℚ) * (8*L^4 - 81*R) =
      (C (1/3 : ℚ)*L)^4 - C (1/2 : ℚ)^3 * R := by
    have h8 : (8 : P) = C (8 : ℚ) := (map_ofNat MvPolynomial.C 8).symm
    have h81 : (81 : P) = C (81 : ℚ) := (map_ofNat MvPolynomial.C 81).symm
    rw [h8, h81, mul_sub, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_pow,
      ← map_pow, ← map_pow]
    norm_num
  rw [hpoly] at hscaled
  dsimp only
  have low0 : Finset.univ.filter (fun i : Fin 3 => i ≤ 0) = {0} := by decide
  have low1 : Finset.univ.filter (fun i : Fin 3 => i ≤ 1) = {0,1} := by decide
  have low2 : Finset.univ.filter (fun i : Fin 3 => i ≤ 2) = {0,1,2} := by decide
  have e0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1,2} := by decide
  have e1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0,2} := by decide
  have e2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0,1} := by decide
  have h10 : (0 : Fin 3) ≠ 1 := by decide
  have h20 : (0 : Fin 3) ≠ 2 := by decide
  have h21 : (1 : Fin 3) ≠ 2 := by decide
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, e0, e1, e2, low0, low1, low2,
    Finset.sum_insert, Finset.prod_insert, Finset.sum_singleton, Finset.prod_singleton,
    Finset.mem_insert, Finset.mem_singleton, h10, h20, h21, or_self, not_false_eq_true, ← add_assoc]
  simpa only [coeff_zero] using (cmp _ _).1 hscaled m

end CoefficientCalculations

def RootStatement : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n),
    let x : Fin n → MvPolynomial (Fin n) ℚ :=
      fun k => ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), MvPolynomial.X i
    let g : MvPolynomial (Fin n) ℚ :=
      (MvPolynomial.C (1 / (n : ℚ)) * ∑ k, x k ^ n) ^ (2 * n - 2) -
        ∏ k, MvPolynomial.C (1 / 2 : ℚ) * (x k ^ (2 * n - 2) + (∏ j ∈ Finset.univ.erase k, x j) ^ 2)
    ∀ m, 0 ≤ g.coeff m

theorem main : H1 → H2 → RootStatement := by
  classical
  intro hround hmean n hn
  by_cases hthree : n = 3
  · subst n
    dsimp only
    intro m
    exact three_nonneg m
  have hn4 : 4 ≤ n := by omega
  apply with_coeff_order (σ := Fin n)
  intro _ _ cmp
  let x (k : Fin n) : MvPolynomial (Fin n) ℚ :=
    ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), X i
  let A (k : Fin n) := x k^n
  have hX (i : Fin n) : (0 : MvPolynomial (Fin n) ℚ) ≤ X i := by
    apply (cmp _ _).2
    intro m
    simp only [coeff_zero, coeff_X]
    split <;> norm_num
  have hx (i : Fin n) : 0 ≤ x i := Finset.sum_nonneg fun a _ => hX a
  have hmono : Monotone x := by
    intro i j hij
    dsimp only [x]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans hij⟩
    · exact fun a _ _ => hX a
  have ha (i : Fin n) : 0 ≤ A i := pow_nonneg (hx i) _
  have haord : Monotone A := fun i _ hij => pow_le_pow_left₀ (hx i) (hmono hij) _
  let rounded := fun S : Finset (Fin n) =>
    let U : Finset (Fin n) := if S = Finset.univ then ∅ else S
    let b := 2 * (n - 1 - U.card)
    (∏ i ∈ U, A i)^2 * (∏ i, A i)^(b/n) *
      (C (1 / (n.choose (b%n) : ℚ)) *
        ∑ T ∈ Finset.univ.powersetCard (b%n), ∏ i ∈ T, A i)
  have step (S : Finset (Fin n)) :
      (∏ i ∈ S, x i^(2*n-2)) * (∏ i ∈ Sᶜ, (∏ j ∈ Finset.univ.erase i, x j)^2) ≤
        rounded S := by
    rw [component (by omega : 1 ≤ n) x S]
    let U : Finset (Fin n) := if S = Finset.univ then ∅ else S
    let b := 2*(n-1-U.card)
    change (∏ i ∈ U, A i)^2 * (∏ i, x i)^b ≤
      (∏ i ∈ U, A i)^2 * (∏ i, A i)^(b/n) * _
    have hsplit : (∏ i, x i)^b = (∏ i, A i)^(b/n) * (∏ i, x i)^(b%n) := by
      dsimp only [A]
      rw [Finset.prod_pow, ← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [hsplit, ← mul_assoc]
    apply mul_le_mul_of_nonneg_left
    · exact (cmp _ _).2 (hround n (b%n) hn4 (Nat.mod_lt _ (by omega)))
    · exact mul_nonneg (pow_nonneg (Finset.prod_nonneg fun i _ => ha i) _)
        (pow_nonneg (Finset.prod_nonneg fun i _ => ha i) _)
  have havg := hmean n hn4 A (fun i m => by simpa only [coeff_zero] using (cmp _ _).1 (ha i) m)
    (fun i j hij => (cmp _ _).1 (haord hij))
  dsimp only
  intro m
  rw [coeff_sub, sub_nonneg, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← map_pow, Fintype.prod_add]
  refine le_trans ?_ (havg m)
  simp only [coeff_C_mul, coeff_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun S _ => (cmp _ _).1 (step S) m

end OMA.R_mo_121687_R1

namespace MO121687.Full

/-- The registered MO 121687 assertion reduced to the finite endpoints and
the baseline-zero arithmetic. No assumptions about the original polynomial
or the rectangular rounding inequality remain. -/
theorem root_from_certificates (four : EndpointFour)
    (small : ∀ n, 5 ≤ n → n < 40 → ZeroCertificates n 2)
    (ends : ∀ n, 4 ≤ n → n < 40 → Endpoint n)
    (large : ∀ n, 40 ≤ n → ZeroCertificates n 0) :
    OMA.R_mo_121687_R1.RootStatement :=
  OMA.R_mo_121687_R1.main h1_original (h2_original four small ends large)

#print axioms root_from_certificates
end MO121687.Full
/- Source DenseScalar.lean -/

namespace MO121687.Full
open Finset MO121687.TopHinge MO121687.TopOrder

private def denseCheck (g d : ℕ) : Bool := decide (
  17*d*(d-1)*g^d + 2*g*g^d*(17+31*(g-1)) ≤
  2*(g*(g-1)^d+d*g^d)*(17+31*(g-1)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem denseTable :
    (List.range 38).all (fun i => (List.range (2*(i+2)-1)).all
      (fun j => denseCheck (i+2) (j+2))) = true := by decide

private theorem denseCheck_true (g d : ℕ) (hg : 2≤g) (hg' : g<40) (hd : 2≤d) (hd' : d≤2*g) :
    denseCheck g d = true := by
  have h := List.all_eq_true.mp denseTable (g-2) (List.mem_range.mpr (by omega))
  have he : g-2+2=g := by omega
  rw [he] at h
  have h' := List.all_eq_true.mp h (d-2) (List.mem_range.mpr (by omega))
  simpa [show d-2+2=d by omega] using h'

/-- The unnormalized slope g p^d - g + d. -/
def denseSlope (g d : ℕ) : ℚ := (g:ℚ)*(misses g)^d-g+d

theorem twice_choose (n : ℕ) (hn : 1≤n) :
    ((n.choose 2:ℚ)*2) = (n:ℚ)*(n-1) := by
  have h := Nat.add_one_mul_choose_eq (n-1) 1
  rw [Nat.sub_add_cancel hn,Nat.choose_one_right] at h
  have hh : (n.choose 2:ℚ)*2=(n:ℚ)*((n-1:ℕ):ℚ) := by exact_mod_cast h.symm
  simpa only [Nat.cast_sub hn,Nat.cast_one] using hh

theorem denseSlope_bound (g d : ℕ) (hg : 2≤g) (hg' : g<40) (hd : 2≤d) (hd' : d≤2*g) :
    (d.choose 2:ℚ)*17 ≤ denseSlope g d*(17+31*((g:ℚ)-1)) := by
  have h := of_decide_eq_true (denseCheck_true g d hg hg' hd hd')
  have hd1 : 1≤d := by omega
  have hg1 : 1≤g := by omega
  have HH : 17*(d:ℚ)*(d-1)*(g:ℚ)^d + 2*g*(g:ℚ)^d*(17+31*(g-1)) ≤
      2*(g*((g:ℚ)-1)^d + d*(g:ℚ)^d)*(17+31*(g-1)) := by
    have HH := (Nat.cast_le (α:=ℚ)).mpr h
    push_cast [Nat.cast_sub hd1,Nat.cast_sub hg1] at HH
    exact HH
  have HG : (0:ℚ)<g := by positivity
  have Hgp : (0:ℚ)<(g:ℚ)^d := pow_pos HG _
  have HM : misses g * (g:ℚ)=g-1 := by unfold misses hit; field_simp
  have hm : (misses g)^d*(g:ℚ)^d=((g:ℚ)-1)^d := by rw [←mul_pow,HM]
  apply le_of_mul_le_mul_right (a:=(g:ℚ)^d) _ Hgp
  unfold denseSlope
  have h₂ := twice_choose d hd1
  linear_combination (norm := ring_nf) HH/2 + (17/2)*(g:ℚ)^d*h₂ -
    (g:ℚ)*(17+31*(g-1))*hm
  exact le_rfl

/-- An increasing scalar factor with nonnegative total signed mass
gives nonnegative mass to every upper set of a linearly ordered grid. -/
theorem upperMass_one_crossing {α : Type*} [LinearOrder α] (s : Finset α) (w f : α → ℚ)
    (hw : ∀ i∈s,0≤w i) (hf : MonotoneOn f (s:Set α)) (htot : 0≤∑i∈s,w i*f i) :
    UpperMass s (fun i=>w i*f i) := by
  classical
  intro t ht hu
  by_cases h : ∃ i∈t,f i<0
  · obtain ⟨i,hi,hneg⟩ := h
    have H : ∑j∈s\t,w j*f j ≤ 0 := by
      apply sum_nonpos
      intro j hj
      obtain ⟨hjs,hjt⟩ := mem_sdiff.mp hj
      have hji : j ≤ i := le_of_not_ge fun hij => hjt (hu hi hjs hij)
      exact mul_nonpos_of_nonneg_of_nonpos (hw _ hjs) ((hf hjs (ht hi) hji).trans hneg.le)
    have hsum := sum_sdiff ht (f:=fun j=>w j*f j)
    linarith
  · push_neg at h
    exact sum_nonneg fun i hi => mul_nonneg (hw _ (ht hi)) (h i hi)

#print axioms denseSlope_bound
#print axioms upperMass_one_crossing
end MO121687.Full
/- Source DenseDouble.lean -/

namespace MO121687.Full
open Finset MO121687.TopHinge MO121687.TopOrder

def doubleGain (g u d : ℕ) : ℚ :=
  (1-(u:ℚ)/g)*((2*u).choose d:ℚ) + ((u:ℚ)/g)*((2*u-2).choose d:ℚ)

def doubleGap (g u d : ℕ) : ℚ :=
  ((2*u).choose d:ℚ)*(misses g)^d-doubleGain g u d

private theorem doubleGain_convolution (g u v d : ℕ) :
    TopHinge.gain univ (fourMass g u v) (slots 0) (2*u+v) d =
      ∑ ij ∈ antidiagonal d, doubleGain g u ij.1*singleGain g v ij.2 := by
  have ha (i : Bool) : 2*i.toNat≤2*u ∨ bernMass g u i=0 := by
    cases i <;> by_cases hu : u=0 <;> simp [bernMass,hu] <;> omega
  have hb (i : Bool) : i.toNat ≤ v ∨ bernMass g v i=0 := by
    cases i <;> by_cases hv : v=0 <;> simp [bernMass,hv] <;> omega
  rw [show TopHinge.gain univ (fourMass g u v) (slots 0) (2*u+v) d =
      ∑ ij ∈ antidiagonal d, TopHinge.gain univ (bernMass g u) (fun i => 2*i.toNat) (2*u) ij.1 *
        TopHinge.gain univ (bernMass g v) Bool.toNat v ij.2 from
      gain_independent_layers _ _ _ _ _ _ _ ha hb]
  apply sum_congr rfl
  intro ij hij
  simp [TopHinge.gain,bernMass,doubleGain,singleGain]
  ring

theorem doubleGap_zero_one (g u d : ℕ) (hg : 0<g) (hd : d<2) : doubleGap g u d=0 := by
  by_cases hu : u=0
  · subst u
    interval_cases d <;> simp [doubleGap,doubleGain]
  have hu2 : 2≤2*u := by omega
  interval_cases d
  · unfold doubleGap doubleGain; simp
  · simp only [doubleGap,doubleGain,pow_one,Nat.choose_one_right,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_sub hu2]
    unfold misses hit
    field_simp
    ring

private theorem pascal_twice (m k : ℕ) :
    (m+2).choose (k+2)+m.choose k = m.choose (k+2)+2*(m+1).choose (k+1) := by
  simp only [Nat.choose_succ_succ,Nat.succ_eq_add_one]
  rw [show k+1+1=k+2 by omega]
  omega

theorem doubleGap_factor (g u d : ℕ) (hg : 0<g) (hd : 2≤d) :
    (g:ℚ)*(d.choose 2:ℚ)*doubleGap g u d =
      ((2*u-2).choose (d-2):ℚ)*(u:ℚ)*((2*u-1)*denseSlope g d-(d.choose 2:ℚ)) := by
  by_cases hu : u=0
  · subst u
    have H : Nat.choose 0 d=0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [doubleGap,doubleGain,H]
  have hu2 : 2≤2*u := by omega
  have hpas : ((2*u).choose d:ℚ) + ((2*u-2).choose (d-2):ℚ) =
      ((2*u-2).choose d:ℚ)+2*((2*u-1).choose (d-1):ℚ) := by
    have h := pascal_twice (2*u-2) (d-2)
    rw [show 2*u-2+2=2*u by omega,show d-2+2=d by omega,show 2*u-2+1=2*u-1 by omega,
      show d-2+1=d-1 by omega] at h
    exact_mod_cast h
  have hder : 2*(u:ℚ)*((2*u-1).choose (d-1):ℚ) = ((2*u).choose d:ℚ)*(d:ℚ) := by
    have h := Nat.add_one_mul_choose_eq (2*u-1) (d-1)
    rw [show 2*u-1+1=2*u by omega,show d-1+1=d by omega] at h
    exact_mod_cast h
  have hdelta : (u:ℚ)*(((2*u).choose d:ℚ)-((2*u-2).choose d:ℚ)) =
      (d:ℚ)*((2*u).choose d:ℚ)-u*((2*u-2).choose (d-2):ℚ) := by
    linear_combination (u:ℚ)*hpas+hder
  have hstep : (g:ℚ)*doubleGap g u d = denseSlope g d*((2*u).choose d:ℚ) -
      u*((2*u-2).choose (d-2):ℚ) := by
    calc
      _ = (g:ℚ)*((misses g)^d-1)*((2*u).choose d:ℚ) +
        (u:ℚ)*(((2*u).choose d:ℚ)-((2*u-2).choose d:ℚ)) := by
          unfold doubleGap doubleGain
          field_simp
          ring
      _ = _ := by rw [hdelta]; unfold denseSlope; ring
  have HC : ((2*u).choose d:ℚ)*(d.choose 2:ℚ) = (u:ℚ)*(2*u-1)*((2*u-2).choose (d-2):ℚ) := by
    have h : ((2*u).choose d:ℚ)*(d.choose 2:ℚ) =
      ((2*u).choose 2:ℚ)*((2*u-2).choose (d-2):ℚ) := by exact_mod_cast Nat.choose_mul (n:=2*u) hd
    have htwo := twice_choose (2*u) (by omega)
    push_cast at htwo
    rw [h]
    linear_combination ((2*u-2).choose (d-2):ℚ)*htwo/2
  linear_combination (d.choose 2:ℚ)*hstep+denseSlope g d*HC

/-- Pointwise convolution lifts the one-dimensional double-layer upper-set
comparison to the two independent layers of a complete q=0 component. -/
theorem joint_of_double {k g s b : ℕ} (hg : 2≤g)
    (hdbl : ∀ d, UpperMass (layerSupport k g s) (fun u=>layerWeight k g s u*doubleGap g u d)) :
    ComponentCertificate k g 0 s b := by
  intro d _ t ht hupper
  let U := layerSupport k g s
  let V := layerSupport k g b
  let W := layerWeight k g s
  let Z := layerWeight k g b
  let p := misses g
  have hW (u) : 0≤W u := by dsimp [W,layerWeight]; positivity
  have hZ (v) : 0≤Z v := by dsimp [Z,layerWeight]; positivity
  have hp := misses_nonneg g (by omega)
  have hg' : (0:ℚ)<g := by positivity
  have hOne (e) : UpperMass V (fun v=>Z v*((v.choose e:ℚ)*p^e)-Z v*singleGain g v e) := by
    intro T hT _
    exact sum_nonneg fun v _ => sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left (singleGain_le g v e (by omega)) (hZ _))
  have hD (e) : UpperMass U (fun u=>W u*(((2*u).choose e:ℚ)*p^e)-W u*doubleGain g u e) := by
    simpa only [doubleGap,mul_sub] using hdbl e
  let A (ij : ℕ × ℕ) (z : ℕ × ℕ) :=
    (W z.1*(((2*z.1).choose ij.1:ℚ)*p^ij.1))*(Z z.2*((z.2.choose ij.2:ℚ)*p^ij.2)) -
    (W z.1*doubleGain g z.1 ij.1)*(Z z.2*singleGain g z.2 ij.2)
  have hA (ij : ℕ × ℕ) : UpperMass (grid k g s b) (A ij) := by
    apply upperMass_product (hD _) (hOne _)
    · intro u hu
      have hgu : u≤g := (Finset.mem_filter.mp hu).2.1
      have huq : (u:ℚ)≤g := by exact_mod_cast hgu
      have h : 0≤1-(u:ℚ)/g := sub_nonneg.mpr ((div_le_one hg').mpr huq)
      apply mul_nonneg (hW u)
      unfold doubleGain
      positivity
    · intro v _
      exact mul_nonneg (hZ v) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _))
  have he (z : ℕ × ℕ) : gridWeight k g s b z * localGap g (totalSlots 0 g z.1 z.2) d 0 z.1 z.2 =
      ∑ ij∈antidiagonal d,A ij z := by
    rw [localGap,show totalSlots 0 g z.1 z.2=2*z.1+z.2 by simp [totalSlots],
      doubleGain_convolution,Nat.add_choose_eq,Nat.cast_sum,sum_mul,mul_sub,mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro ij hij
    have h := mem_antidiagonal.mp hij
    rw [←h,pow_add,Nat.cast_mul]
    dsimp [A,W,Z,p,gridWeight]
    ring
  simp_rw [he]
  rw [sum_comm]
  exact sum_nonneg fun ij _ => hA ij t ht hupper

#print axioms doubleGap_factor
#print axioms joint_of_double
end MO121687.Full
/- Source DenseMoments.lean -/

namespace MO121687.Full
open Finset MO121687.TopHinge MO121687.TopOrder

/-- First and second factorial moments of the unnormalized doubled-subset law. -/
def denseMoment (k g s : ℕ) : Prop :=
  let S := layerSupport k g s
  let W := layerWeight k g s
  (∑ u∈S,W u*u*((u:ℚ)-1))*((k:ℚ)+g-1) =
    (∑ u∈S,W u*u)*((g:ℚ)-1)*((s:ℚ)-1)

/-- The sharp dense threshold gives the one-dimensional double-layer
certificate for every k,s and each of the finitely many small top sizes. -/
theorem dense_double_upper (k g s d : ℕ) (hg : 2≤g) (hsmall : g<40)
    (hs : 1≤s) (hdensity : 31*(k+g-1)≤34*(s-1)) (hmoment : denseMoment k g s) :
    UpperMass (layerSupport k g s) (fun u=>layerWeight k g s u*doubleGap g u d) := by
  let U := layerSupport k g s
  let W := layerWeight k g s
  have hW (u) : 0≤W u := by dsimp [W,layerWeight]; positivity
  by_cases hd : d<2
  · intro t ht hu
    simp [doubleGap_zero_one g _ d (by omega) hd]
  by_cases high : 2*g<d
  · intro t ht _
    apply sum_nonneg
    intro u hu
    have hug : u≤g := (mem_filter.mp (ht hu)).2.1
    have h0 : (2*u).choose d=0 := Nat.choose_eq_zero_of_lt (by omega)
    have h1 : (2*u-2).choose d=0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [doubleGap,doubleGain,h0,h1]
  let a := denseSlope g d
  let c : ℚ := d.choose 2
  let G : ℚ := (g:ℚ)-1
  let N : ℚ := (k:ℚ)+g-1
  let K : ℚ := (s:ℚ)-1
  let P := ∑ u∈U, W u*u
  let Q := ∑ u∈U, W u*u*((u:ℚ)-1)
  have hP : 0≤P := sum_nonneg fun u _ => mul_nonneg (hW u) (Nat.cast_nonneg u)
  have hG : 0≤G := by dsimp [G]; exact_mod_cast (show (0:ℤ)≤g-1 by omega)
  have hN : 0<N := by dsimp [N]; exact_mod_cast (show (0:ℤ)< k+g-1 by omega)
  have hC : 0<c := by dsimp [c]; exact_mod_cast Nat.choose_pos (show 2≤d by omega)
  have hF := denseSlope_bound g d hg hsmall (by omega) (by omega)
  change c*17 ≤ a*(17+31*G) at hF
  have ha : 0≤a := nonneg_of_mul_nonneg_left ((by positivity : 0≤c*17).trans hF)
    (by positivity : 0<17+31*G)
  have hR : 31*N≤34*K := by
    have h := (Nat.cast_le (α:=ℚ)).mpr hdensity
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (show 1≤k+g by omega),
      Nat.cast_sub hs,Nat.cast_add,Nat.cast_one,N,K] using h
  have hm : Q*N=P*G*K := hmoment
  have hQ : 31*P*G ≤ 34*Q := by
    apply le_of_mul_le_mul_right (a:=N) _ hN
    have h := mul_le_mul_of_nonneg_right hR (mul_nonneg hP hG)
    linear_combination h - 34*hm
  have hmass : 0≤∑ u∈U,(W u*(u:ℚ))*((2*u-1)*a-c) := by
    have htotal : (∑ u∈U,(W u*(u:ℚ))*((2*u-1)*a-c)) = (P+2*Q)*a-P*c := by
      dsimp [P,Q]
      simp only [add_mul,sub_mul,sum_mul,mul_sum,←sum_add_distrib,←sum_sub_distrib]
      apply sum_congr rfl
      intro u _
      ring
    rw [htotal]
    have h1 := mul_le_mul_of_nonneg_left hF hP
    have h2 := mul_le_mul_of_nonneg_right hQ ha
    linarith only [h1,h2]
  let B (u : ℕ) := (W u*(u:ℚ))*((2*u-1)*a-c)
  have HB : UpperMass U B := by
    apply upperMass_one_crossing U (fun u=>W u*u) (fun u=>(2*u-1)*a-c)
    · intro u _; exact mul_nonneg (hW u) (Nat.cast_nonneg _)
    · intro u _ v _ huv
      have h : (u:ℚ)≤v := by exact_mod_cast huv
      exact sub_le_sub_right (mul_le_mul_of_nonneg_right (by linarith) ha) _
    · exact hmass
  let F (u : ℕ) : ℚ := ((2*u-2).choose (d-2):ℚ)/((g:ℚ)*c)
  have hgc : (0:ℚ)<g*c := by positivity
  have H := upperMass_mul (r:=F) HB (fun u _ => by dsimp [F]; positivity)
    (by
      intro u _ v _ huv
      apply (div_le_div_iff_of_pos_right hgc).mpr
      exact_mod_cast Nat.choose_le_choose (d-2) (show 2*u-2≤2*v-2 by omega))
  intro t ht hu
  refine (H t ht hu).trans_eq (sum_congr rfl ?_)
  intro u _
  have hf := doubleGap_factor g u d (by omega) (by omega)
  change (g:ℚ)*c*doubleGap g u d = _ at hf
  change F u*B u=W u*doubleGap g u d
  calc
    _ = W u*(((2*u-2).choose (d-2):ℚ)*(u:ℚ)*((2*u-1)*a-c))/((g:ℚ)*c) := by
      dsimp [F,B]; ring
    _ = W u*((g:ℚ)*c*doubleGap g u d)/((g:ℚ)*c) := by rw [hf]
    _ = _ := by field_simp

theorem dense_component_cert (k g s b : ℕ) (hg : 2≤g) (hsmall : g<40)
    (hs : 1≤s) (hdensity : 31*(k+g-1)≤34*(s-1)) (hmoment : denseMoment k g s) :
    ComponentCertificate k g 0 s b :=
  joint_of_double hg (dense_double_upper k g s · hg hsmall hs hdensity hmoment)

#print axioms dense_component_cert
end MO121687.Full
