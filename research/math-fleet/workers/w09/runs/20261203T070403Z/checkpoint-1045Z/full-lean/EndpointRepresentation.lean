import H2Assembly
import CertifiedChoose

namespace MO121687.Full
open Finset MvPolynomial

def weight (w : Array ℕ) (i j : ℕ) : ℕ := w[5*i+j]?.getD 0

noncomputable def monThree {σ : Type*} (n : ℕ) (a b c : Poly σ) (i j : ℕ) :=
  a^i*b^j*c^(2*n-2-i-j)

noncomputable def weightedThree {σ : Type*} (n : ℕ) (w : Array ℕ) (a b c : Poly σ) :=
  ∑ i ∈ range 5, ∑ j ∈ range 5, C (weight w i j:ℚ)*monThree n a b c i j

abbrev Bits := ℕ×ℕ
abbrev Flags := Bits×Bits
def bits : Finset Bits := range 2 ×ˢ range 2
def flags : Finset Flags := bits ×ˢ bits
def atoms (n : ℕ) : Finset (ℕ×Flags) := range n ×ˢ flags
def mult (s : ℕ) := if s=0 then 2 else 1

def exponents (n : ℕ) (z : ℕ×Flags) : ℕ×ℕ :=
  (baseline n z.1+2*z.2.1.1+z.2.2.1, baseline n z.1+2*z.2.1.2+z.2.2.2)

def flagCoefficient (n D s : ℕ) (z : Flags) : ℕ :=
  let t := singletons n s
  if z.1.1+z.1.2≤s ∧ z.2.1+z.2.2≤t then
    mult s*(D/CertifiedChoose.choose n t)*
      CertifiedChoose.choose (n-2) (s-(z.1.1+z.1.2))*CertifiedChoose.choose (n-2) (t-(z.2.1+z.2.2))
  else 0

def computedWeight (n D i j : ℕ) : ℕ :=
  ∑ z ∈ (atoms n).filter (fun z => exponents n z=(i,j)), flagCoefficient n D z.1 z.2

def checkRepresentation (n D : ℕ) (w : Array ℕ) : Bool := decide (
  0<D ∧ (∀ s∈range n, CertifiedChoose.choose n (singletons n s)*(D/CertifiedChoose.choose n (singletons n s))=D) ∧
    ∀ i∈range 5, ∀ j∈range 5, weight w i j = computedWeight n D i j)

private theorem in_box (n : ℕ) (hn : 0<n) (z : ℕ×Flags) (hz : z∈atoms n) :
    exponents n z ∈ range 5 ×ˢ range 5 := by
  obtain ⟨hs,hy⟩ := mem_product.mp hz
  obtain ⟨hA,hB⟩ := mem_product.mp hy
  obtain ⟨h₁,h₂⟩ := mem_product.mp hA
  obtain ⟨h₃,h₄⟩ := mem_product.mp hB
  simp only [mem_range] at hs h₁ h₂ h₃ h₄
  have hq : baseline n z.1 < 2 := by
    rw [baseline,Nat.div_lt_iff_lt_mul hn]
    dsimp [baseSlots]; omega
  simp only [exponents,mem_product,mem_range]
  omega

private theorem group_atoms {σ : Type*} (n D : ℕ) (w : Array ℕ) (a b c : Poly σ)
    (hn : 0<n) (hw : ∀ i∈range 5, ∀ j∈range 5, weight w i j=computedWeight n D i j) :
    (∑ z∈atoms n, C (flagCoefficient n D z.1 z.2:ℚ) *
      monThree n a b c (exponents n z).1 (exponents n z).2) = weightedThree n w a b c := by
  let T := range 5 ×ˢ range 5
  let F := fun z : ℕ×ℕ => monThree n a b c z.1 z.2
  rw [←sum_fiberwise_of_maps_to (s:=atoms n) (t:=T) (g:=exponents n) (in_box n hn)]
  rw [weightedThree,←sum_product' (range 5) (range 5)]
  apply sum_congr rfl
  intro ij hij
  obtain ⟨i,j⟩ := ij
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  rw [hw i hi j hj,computedWeight,Nat.cast_sum,map_sum,sum_mul]
  apply sum_congr rfl
  intro z hz
  rw [(mem_filter.mp hz).2]

private theorem fold_mult {σ : Type*} (n : ℕ) (hn : 0<n) (f : ℕ → Poly σ) :
    f 0 + ∑s∈range n,f s = ∑s∈range n,(mult s:Poly σ)*f s := by
  have h : (∑s∈range n,if s=0 then f 0 else 0)=f 0 := by simp [hn]
  calc
    _ = (∑s∈range n,if s=0 then f 0 else 0)+∑s∈range n,f s := by rw [h]
    _ = _ := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro s _
      by_cases hs : s=0 <;> simp [mult,hs] <;> ring

private theorem scalar_cancel {σ : Type*} (n D : ℕ) :
    C ((2^n*D:ℕ):ℚ)*C ((1/2:ℚ)^n) = (D:Poly σ) := by
  rw [←map_mul,←MvPolynomial.C_eq_coe_nat]
  congr 1
  push_cast
  calc
    _ = ((2:ℚ)*(1/2))^n*D := by rw [mul_pow]; ring
    _ = _ := by norm_num

private theorem denom_scale (n D s : ℕ) (hn : 0<n)
    (hdiv : CertifiedChoose.choose n (singletons n s)*(D/CertifiedChoose.choose n (singletons n s))=D) :
    (D:ℚ)*(1/(n.choose (singletons n s):ℚ))=(D/n.choose (singletons n s):ℕ) := by
  simp only [CertifiedChoose.choose_eq] at hdiv
  have hh : (n.choose (singletons n s):ℚ)*(D/n.choose (singletons n s):ℕ)=D := by exact_mod_cast hdiv
  have hne : (n.choose (singletons n s):ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.mod_lt _ hn).le).ne'
  field_simp
  linarith

private theorem threeBits {σ : Type*} (a b c : Poly σ) (h s e : ℕ) :
    threeElem h s (a^e) (b^e) (c^e) =
      ∑ z∈bits, if z.1+z.2≤s then
        (h.choose (s-(z.1+z.2)):Poly σ)*(a^e)^z.1*(b^e)^z.2*(c^e)^(s-(z.1+z.2)) else 0 := by
  rw [threeElem_flags,bits,sum_product]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : i+j≤s <;> simp [tailTerm,h] <;> ring

private theorem double_sums {R : Type*} [CommSemiring R] (x : R) (f g : Bits → R) :
    x*(∑ i∈bits,f i)*(∑ j∈bits,g j) = ∑ z∈flags,x*f z.1*g z.2 := by
  rw [flags,sum_product]
  simp_rw [mul_sum,sum_mul]
  rw [sum_comm]

private theorem flag_exponent (n s : ℕ) (z : Flags) (hn : 2≤n) (hs : s<n)
    (hu : z.1.1+z.1.2≤s) (hv : z.2.1+z.2.2≤singletons n s) :
    (n-2)*baseline n s+2*(s-(z.1.1+z.1.2))+(singletons n s-(z.2.1+z.2.2)) =
       2*n-2-(exponents n (s,z)).1-(exponents n (s,z)).2 := by
  have hb : n*baseline n s+singletons n s=baseSlots n s := Nat.div_add_mod _ _
  have he : (n-2)*baseline n s+2*baseline n s=n*baseline n s := by
    rw [←add_mul]; congr 1; omega
  dsimp [baseSlots] at hb
  dsimp [exponents]
  omega

private theorem profile_atoms {σ : Type*} (n D s : ℕ) (a b c : Poly σ) (hn : 2≤n) (hs : s<n)
    (hdiv : CertifiedChoose.choose n (singletons n s)*(D/CertifiedChoose.choose n (singletons n s))=D) :
    (D:Poly σ)*((mult s:Poly σ)*profile n s (a::b::List.replicate (n-2) c)) =
    ∑ z∈flags,C (flagCoefficient n D s z:ℚ)*
      monThree n a b c (exponents n (s,z)).1 (exponents n (s,z)).2 := by
  let t := singletons n s
  let q := baseline n s
  let h := n-2
  let L := (D/n.choose t:ℕ)
  have hscale : (D:Poly σ)*C (1/(n.choose t:ℚ)) = (L:Poly σ) := by
    rw [←MvPolynomial.C_eq_coe_nat,←map_mul,denom_scale n D s (by omega) hdiv,map_natCast]
  rw [profile_three]
  change (D:Poly σ)*((mult s:Poly σ)*(C (1/(n.choose t:ℚ))*
    ((a*b*c^h)^q*threeElem h s (a^2) (b^2) (c^2)*threeElem h t a b c))) = _
  calc
    _ = ((mult s:Poly σ)*L*(a*b*c^h)^q)*threeElem h s (a^2) (b^2) (c^2)*threeElem h t a b c := by
      rw [←hscale]; ring
    _ = _ := by
      rw [threeBits]
      have hsng := threeBits a b c h t 1
      simp only [pow_one] at hsng
      rw [hsng,double_sums]
      apply sum_congr rfl
      intro z _
      by_cases h₁ : z.1.1+z.1.2≤s
      · by_cases h₂ : z.2.1+z.2.2≤t
        · have he := flag_exponent n s z hn hs h₁ h₂
          simp only [if_pos h₁,if_pos h₂,flagCoefficient,show singletons n s=t from rfl,
            and_self,CertifiedChoose.choose_eq, Nat.cast_mul,map_mul,map_natCast,monThree]
          rw [←he]
          simp only [exponents,pow_add,pow_mul,mul_pow]
          dsimp [q,t,h,L]
          have h2 : z.2.1+z.2.2≤singletons n s := h₂
          simp only [if_pos (And.intro h₁ h2),Nat.cast_mul]
          ring
        · have h2 : ¬z.2.1+z.2.2≤singletons n s := h₂
          simp [flagCoefficient,h₁,h₂,h2]
      · simp [flagCoefficient,h₁]

/-- Kernel-checked numerical representation is sufficient for arbitrary input polynomials. -/
theorem mixture_three_of_check {σ : Type*} (n D : ℕ) (w : Array ℕ) (a b c : Poly σ)
    (hn : 5≤n) (hc : checkRepresentation n D w=true) :
    C ((2^n*D:ℕ):ℚ)*mixture n (a::b::List.replicate (n-2) c)=weightedThree n w a b c := by
  have H := of_decide_eq_true hc
  unfold mixture
  rw [←mul_assoc,scalar_cancel,fold_mult n (by omega) (fun s => profile n s (a::b::List.replicate (n-2) c)),mul_sum]
  rw [←group_atoms n D w a b c (by omega) H.2.2,atoms,sum_product]
  apply sum_congr rfl
  intro s hs
  exact profile_atoms n D s a b c (by omega) (mem_range.mp hs) (H.2.1 s hs)

#print axioms mixture_three_of_check
end MO121687.Full
