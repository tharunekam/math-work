import W96EndpointCode

/-! # Recover regular dyadic mark counts from a bounded positive endpoint mean

The proof reuses the finite layer and half-population bounds in
W96PeakEndpointLower. Those two bounds must be exported under their existing
names to import this module. Their proofs do not change.
-/

namespace W96EndpointInverse

open Finset W96PeakEndpointCounts

/-- An eventual positive endpoint mean forces an eventual lower critical
count at every dyadic exponent, including both parities. -/
theorem lower_counts {A : Set ℕ} (sid : IsSidon A) {m U : ℕ}
    (low : ∀ N ≥ U, N ≤ m * weighted A N) :
    ∀ j ≥ 2*U+4, 2^j ≤ (4168*m^2)*j*(marks A (2^j)).card^2 := by
  intro j hj
  let n := (j-1)/2
  let X : ℕ := 4^n
  have xn : n ≤ X := (Nat.lt_two_pow_self.le).trans
    (Nat.pow_le_pow_left (by decide : 2 ≤ 4) n)
  have uX : U ≤ X := (show U≤n by dsimp [n]; omega).trans xn
  have pX : 0 < X := by dsimp [X]; positivity
  have fit : 2*n+1 ≤ j := by dsimp [n]; omega
  have top : j ≤ 2*n+2 := by dsimp [n]; omega
  have eq : (2:ℕ)^(2*n) = X := by dsimp [X]; rw [pow_mul] <;> rfl
  have lo : X+X ≤ 2^j := by
    have e := Nat.pow_le_pow_right (by decide : 0 < 2) fit
    rw [pow_succ,eq] at e
    omega
  have hi : 2^j ≤ 4*X := by
    have e := Nat.pow_le_pow_right (by decide : 0 < 2) top
    rw [pow_add,eq] at e
    nlinarith only [e]
  let c := (marks A (X+X)).card
  have sq := W96PeakEndpointUpper.weighted_square sid n
  change (weighted A X)^2 ≤ 1042*(n+1)*X*c^2 at sq
  have mean := Nat.pow_le_pow_left (low X uX) 2
  rw [mul_pow] at mean
  have count : X ≤ 1042*m^2*((n+1)*c^2) := by
    refine Nat.le_of_mul_le_mul_left (a:=X) ?_ pX
    nlinarith only [mean, Nat.mul_le_mul_left (m^2) sq]
  have cj : c ≤ (marks A (2^j)).card := card_le_card (marks_mono A lo)
  have grow := Nat.mul_le_mul (show n+1≤j by omega) (Nat.pow_le_pow_left cj 2)
  calc
    2^j ≤ 4*X := hi
    _ ≤ 4*(1042*m^2*((n+1)*c^2)) := Nat.mul_le_mul_left 4 count
    _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left (4168*m^2) grow]

/-- Turn a uniform pointwise lower bound on the squared layers into a bound
on their sum by using the smallest layer. -/
private theorem layer_min {P d k : ℕ} (hk : 0 < k) (f : ℕ → ℕ)
    (one : ∀ i ∈ range k, P ≤ 4*d*k*(f i)^2) :
    k*P ≤ 4*d*(∑ i ∈ range k, f i)^2 := by
  classical
  let B (z : ℕ) := ∃ i ∈ range k, f i = z
  have any : ∃ z, B z := ⟨f 0,0,mem_range.mpr hk,rfl⟩
  let t := Nat.find any
  obtain ⟨i,hi,id⟩ : B t := Nat.find_spec any
  have least (i : ℕ) (hi : i ∈ range k) : t ≤ f i :=
    Nat.find_min' any ⟨i,hi,rfl⟩
  have size : k*t ≤ ∑ i ∈ range k, f i := by
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum least
  have h := one i hi
  rw [id] at h
  have sq := Nat.pow_le_pow_left size 2
  nlinarith only [Nat.mul_le_mul_left k h, Nat.mul_le_mul_left (4*d) sq]

/-- Positive lower critical counts and an upper endpoint mean bound give the
missing upper critical count at one coarse dyadic scale. -/
theorem upper_stride (A : Set ℕ) {d k J B : ℕ} (hk : 0 < k) (hd : d ≤ k)
    (hJ : J ≤ k)
    (dense : ∀ j ≥ J, 2^j ≤ d*j*(marks A (2^j)).card^2)
    (up : weighted A (2^(16*k+4)) ≤ B*2^(16*k+4)) :
    k*(marks A (2^(16*k))).card^2 ≤ 4096*d*B^2*2^(16*k) := by
  classical
  let c (j : ℕ) := (marks A (2^j)).card
  let M := c (16*k)
  let P : ℕ := 2^(16*k)
  let N : ℕ := 2^(16*k+4)
  let f (i : ℕ) := 2^(6*k+i)*c (2*(2*k-i))
  have pN : N = 16*P := by dsimp [N,P]; norm_num [pow_add,Nat.mul_comm]
  have positive : 0 < P := by dsimp [P]; positivity
  have one (i : ℕ) (hi : i ∈ range k) : P ≤ 4*d*k*(f i)^2 := by
    have lt := mem_range.mp hi
    let u := 2*k-i
    have ju : J ≤ 2*u := by dsimp [u]; omega
    have small : 2^(2*u) ≤ 4*d*k*(c (2*u))^2 := calc
      _ ≤ d*(2*u)*(c (2*u))^2 := dense (2*u) ju
      _ ≤ d*(4*k)*(c (2*u))^2 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (show 2*u ≤ 4*k by dsimp [u]; omega))
      _ = _ := by ring
    have eq : P = (2^(6*k+i))^2 * 2^(2*u) := by
      dsimp [P]
      rw [←pow_mul,←pow_add]
      congr 1 <;> dsimp [u] <;> omega
    rw [eq]
    change _ ≤ 4*d*k*(2^(6*k+i)*c (2*u))^2
    exact (Nat.mul_le_mul_left _ small).trans_eq (by ring)
  have layers := layer_min hk f one
  have half := endpoint_tail_half A hk hd (dense (16*k) (by omega))
  have incl : M ≤ (marks A N).card := card_le_card
    (marks_mono A (Nat.pow_le_pow_right (by decide) (by omega)))
  change 2*c (4*k) ≤ M at half
  have rem : M ≤ 2*((marks A N).card-c (4*k)) := by omega
  have sand := (weighted_sandwich (A:=A) (X:=2^(4*k)) (N:=N)
    (Nat.pow_le_pow_right (by decide) (by omega))).1
  have work : M*(∑ i ∈ range k, f i) ≤ 2*weighted A N := calc
    _ ≤ (2*((marks A N).card-c (4*k)))*
        (∑ x ∈ marks A (2^(4*k)), weight N x) :=
      Nat.mul_le_mul rem (endpoint_all_layers A k)
    _ = 2*(((marks A N).card-c (4*k))*
        (∑ x ∈ marks A (2^(4*k)), weight N x)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 sand
  have mean : weighted A N ≤ B*N := up
  have paid := Nat.pow_le_pow_left (work.trans (Nat.mul_le_mul_left 2 mean)) 2
  rw [pN] at paid
  refine Nat.le_of_mul_le_mul_left (a:=P) ?_ positive
  change P*(k*M^2) ≤ P*(4096*d*B^2*P)
  nlinarith only [Nat.mul_le_mul_left (M^2) layers, Nat.mul_le_mul_left (4*d) paid]

/-- An upper endpoint mean and a lower critical profile force an upper
critical profile at every sufficiently large dyadic exponent. -/
theorem upper_counts (A : Set ℕ) {d J B U : ℕ}
    (dense : ∀ j ≥ J, 2^j ≤ d*j*(marks A (2^j)).card^2)
    (up : ∀ N ≥ U, weighted A N ≤ B*N) :
    ∃ J₀, ∀ j ≥ J₀, j*(marks A (2^j)).card^2 ≤ 2147483648*d*B^2*2^j := by
  let h := max 1 (max d (max J U))
  refine ⟨16*h,?_⟩
  intro j hj
  let k := (j+15)/16
  have kh : h ≤ k := by dsimp [k]; omega
  have h1 : 1 ≤ h := le_max_left _ _
  have hd : d ≤ h := (le_max_left _ _).trans (le_max_right _ _)
  have hJ : J ≤ h := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hU : U ≤ h := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have fit : j ≤ 16*k := by dsimp [k]; omega
  have top : 16*k ≤ j+15 := by dsimp [k]; omega
  have big : U ≤ 2^(16*k+4) := (hU.trans kh).trans
    ((show k≤16*k+4 by omega).trans Nat.lt_two_pow_self.le)
  have raw := upper_stride A (lt_of_lt_of_le (by omega : 0<h) kh) (hd.trans kh) (hJ.trans kh)
    dense (up _ big)
  have card := card_le_card (marks_mono A (Nat.pow_le_pow_right (by decide : 0<2) fit))
  have lhs := Nat.mul_le_mul fit (Nat.pow_le_pow_left card 2)
  have power := Nat.pow_le_pow_right (by decide : 0<2) top
  rw [pow_add] at power
  norm_num only [Nat.reducePow] at power
  nlinarith only [lhs, Nat.mul_le_mul_left 16 raw, Nat.mul_le_mul_left (65536*d*B^2) power]

/-- A compatible partial endpoint code with bounded positive mean recovers one
Sidon set with bounded positive dyadic counting profile. The count includes zero. -/
theorem array_regular (b : ℕ → ℕ) (compat : W96EndpointCode.Compatible b) (m B U : ℕ)
    (mean : ∀ N ≥ U,
      let S := ∑ i ∈ Icc 1 N, Nat.sqrt (N / b i)
      N ≤ m*S ∧ S ≤ B*N) :
    ∃ A : Set ℕ, IsSidon A ∧
      (∀ i, 0<i → ∀ x, b i=x+1 ↔ x∈A ∧ x+i∈A) ∧
      ∃ J, ∀ j ≥ J,
        2^j ≤ (4168*m^2)*j*(marks A (2^j)).card^2 ∧
        j*(marks A (2^j)).card^2 ≤ 2147483648*(4168*m^2)*B^2*2^j := by
  let A := W96EndpointCode.carried b
  have sid : IsSidon A := W96EndpointCode.carried_sidon compat
  have rep := W96EndpointCode.carried_represents compat
  have sandwich (N : ℕ) (h : U ≤ N) :
      N ≤ m*weighted A N ∧ weighted A N ≤ B*N := by
    rw [W96EndpointCode.weighted_code rep]
    exact mean N h
  have low := lower_counts sid (fun N h => (sandwich N h).1)
  obtain ⟨J,hi⟩ := upper_counts A low (fun N h => (sandwich N h).2)
  refine ⟨A,sid,rep,max J (2*U+4),?_⟩
  intro j hj
  exact ⟨low j ((le_max_right _ _).trans hj), hi j ((le_max_left _ _).trans hj)⟩

end W96EndpointInverse
