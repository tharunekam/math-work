import AllModuli
import AffineField

namespace W9061577.LocalLines

open W9061577.DifferenceValues W9061577.AffineLines W9061577.LocalAllModuli
open W9061577.LocalEquivalence W9061577.LocalCriterion

def indexed {R : Type*} [CommRing R] (n A B u v : ℤ) (k c : R) : R :=
  let X:=2*((A:R)+(u:R)*k)+1
  let Y:=2*((B:R)+(v:R)*k)+1
  let Z:=2*c+1
  (X^3-X)+(Y^3-Y)+(Z^3-Z)-24*(n:R)

def soluble (n A B u v : ℤ) (R : Type*) [CommRing R] : Prop :=
  ∃ k c : R, indexed n A B u v k c=0

def baseTarget (n A B : ℤ) := 24*n-((2*A+1)^3-(2*A+1))-((2*B+1)^3-(2*B+1))

def testsAt (n A B u v : ℤ) (p : ℕ) : Prop :=
  ((p:ℤ) ∣ u → (p:ℤ) ∣ v → ∃ t : ℤ, (p:ℤ) ∣ t^3-t-baseTarget n A B) ∧
  ((p:ℤ) ∣ u+v → (p:ℤ) ∣ A+B+1 → ∃ t : ℤ, (p:ℤ) ∣ t^3-t-24*n)

private theorem f_pyr (a : ℤ) : (2*a+1)^3-(2*a+1)=24*pyr a := by
  have hh:=expression_eq 0 (a+1) a 0
  rw [show a+1-a-1=0 by ring] at hh
  have h0 : pyr 0=0 := by decide
  rw [h0] at hh
  simp only [expression,target,Int.cast_id] at hh
  linear_combination hh

theorem indexed_eq (n A B u v k c : ℤ) :
    indexed n A B u v k c=24*(pyr (A+u*k)+pyr (B+v*k)+pyr c-n) := by
  simp only [indexed,Int.cast_id,f_pyr]
  ring

private theorem base_eq (n A B : ℤ) : baseTarget n A B=24*(n-pyr A-pyr B) := by
  rw [baseTarget,f_pyr,f_pyr]; ring

private theorem two_indices (n A B u v : ℤ) (k : ℕ) : soluble n A B u v (ZMod (2^(k+1))) := by
  let m:=2^(k+1)
  obtain ⟨z,w,q,hz,hq⟩:=two_chart (3*(n-pyr A-pyr B)) k
  have hi : (m:ℤ) ∣ indexed n A B u v (0:ℤ) (2*w) := by
    refine ⟨8*q,?_⟩
    subst z
    simp only [indexed,Int.cast_id,mul_zero,add_zero]
    dsimp [m]; push_cast
    linear_combination hq + f_pyr A + f_pyr B
  exact ⟨0,((2*w:ℤ):ZMod m),by simpa [indexed] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hi⟩

private theorem from_numerator (n A B u v j z : ℤ) (p k : ℕ) (hp : p.Prime) (h2 : p≠2)
    (hh : (p:ℤ)^(k+1) ∣
      ((2*(A+u*j)+1)^3-(2*(A+u*j)+1))+((2*(B+v*j)+1)^3-(2*(B+v*j)+1))+(z^3-z)-24*n) :
    soluble n A B u v (ZMod (p^(k+1))) := by
  let m:=p^(k+1)
  have hc : Nat.Coprime 2 m := by
    simpa [m] using Nat.coprime_pow_primes 1 (k+1) Nat.prime_two hp (Ne.symm h2)
  have hi : (2:ZMod m)*(2:ZMod m)⁻¹=1 := by simpa only [Nat.cast_ofNat] using ZMod.coe_mul_inv_eq_one 2 hc
  let c : ZMod m := ((z:ZMod m)-1)*(2:ZMod m)⁻¹
  have he : 2*c+1=(z:ZMod m) := by dsimp only [c]; linear_combination ((z:ZMod m)-1)*hi
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr (by simpa [m] using hh)
  refine ⟨(j:ZMod m),c,?_⟩
  simpa [indexed,he] using h

private theorem large_reduction (n A B u v : ℤ) (p : ℕ) [Fact p.Prime] (hp : 3<p)
    (ht : testsAt n A B u v p) :
    ∃ z t : ZMod p,
      f z+f (2*(A:ZMod p)+1+2*(u:ZMod p)*t)+f (2*(B:ZMod p)+1+2*(v:ZMod p)*t)=24*(n:ZMod p) := by
  have h2 : (2:ZMod p)≠0 := by
    intro h
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (2:ℤ) p).mp (by simpa using h)
    have hle := Int.le_of_dvd (by decide : 0<(2:ℤ)) d
    omega
  have h3 : (3:ZMod p)≠0 := by
    intro h
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (3:ℤ) p).mp (by simpa using h)
    have hle := Int.le_of_dvd (by decide : 0<(3:ℤ)) d
    omega
  by_cases hs : (u:ZMod p)=0 ∧ (v:ZMod p)=0
  · obtain ⟨x,hx⟩ := ht.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hs.1)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hs.2)
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hx
    refine ⟨(x:ZMod p),0,?_⟩
    unfold f
    push_cast [baseTarget] at hh
    linear_combination hh
  · have hsl : 2*(u:ZMod p)≠0 ∨ 2*(v:ZMod p)≠0 := by
      by_cases hu : (u:ZMod p)=0
      · exact Or.inr (mul_ne_zero h2 (fun hv => hs ⟨hu,hv⟩))
      · exact Or.inl (mul_ne_zero h2 hu)
    apply (line_field_iff _ _ _ _ _ hsl h2 h3).mpr
    by_cases hU : 2*(u:ZMod p)+2*(v:ZMod p)=0
    · right
      by_cases hA : (2*(A:ZMod p)+1)+(2*(B:ZMod p)+1)=0
      · right
        have hu : (p:ℤ) ∣ u+v := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
          push_cast
          exact (mul_eq_zero.mp (show 2*((u:ZMod p)+(v:ZMod p))=0 by linear_combination hU)).resolve_left h2
        have ha : (p:ℤ) ∣ A+B+1 := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
          push_cast
          exact (mul_eq_zero.mp (show 2*((A:ZMod p)+(B:ZMod p)+1)=0 by linear_combination hA)).resolve_left h2
        obtain ⟨x,hx⟩ := ht.2 hu ha
        have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hx
        refine ⟨(x:ZMod p),?_⟩
        unfold f
        push_cast at hh
        linear_combination hh
      · exact Or.inl hA
    · exact Or.inl hU

private theorem all_prime_powers (n A B u v : ℤ) (p k : ℕ) [Fact p.Prime]
    (ht : testsAt n A B u v p) : soluble n A B u v (ZMod (p^(k+1))) := by
  have hp : p.Prime := Fact.out
  by_cases h2:p=2
  · subst p; exact two_indices n A B u v k
  by_cases h3:p=3
  · subst p
    obtain ⟨z,q,hq⟩:=three_chart (8*(n-pyr A-pyr B)) k
    apply from_numerator n A B u v 0 z 3 k hp h2
    refine ⟨q,?_⟩
    linear_combination hq + f_pyr A + f_pyr B
  obtain ⟨x,t,hx⟩:=large_reduction n A B u v p (by have:=hp.two_le; omega) ht
  let T : ℤ := t.val
  let W:=baseTarget n (A+u*T) (B+v*T)
  have hT : (T:ZMod p)=t := by simp [T]
  have he : x^3-x=(W:ZMod p) := by
    dsimp only [W,baseTarget]; push_cast; rw [hT]
    unfold f at hx
    linear_combination hx
  have hthree : (3:ZMod p)≠0 := by
    intro h
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (3:ℤ) p).mp (by simpa using h)
    have hle := Int.le_of_dvd (by decide : 0<(3:ℤ)) d
    have := hp.two_le
    omega
  obtain ⟨z,hz,hd⟩ : ∃ z : ZMod p, z^3-z=(W:ZMod p) ∧ 3*z^2-1≠0 := by
    by_cases hc : 3*x^2-1=0
    · obtain ⟨hh,hd⟩:=simple_partner x hc
      exact ⟨-2*x,hh.trans he,by rw [hd]; exact hthree⟩
    · exact ⟨x,he,hc⟩
  obtain ⟨Z,q,hq⟩:=simple_lift p W z hz hd k
  apply from_numerator n A B u v T Z p k hp h2
  refine ⟨q,?_⟩
  dsimp [W,baseTarget] at hq
  linear_combination hq

private theorem mapped {R S : Type*} [CommRing R] [CommRing S] (φ:R→+*S) (n A B u v : ℤ)
    (h : soluble n A B u v R) : soluble n A B u v S := by
  obtain ⟨k,c,h⟩ := h
  exact ⟨φ k,φ c,by simpa [indexed,map_ofNat] using congrArg φ h⟩

private theorem crt (n A B u v : ℤ) (ht : ∀ (p:ℕ) [Fact p.Prime],testsAt n A B u v p)
    (m:ℕ) (hm:m≠0) : soluble n A B u v (ZMod m) := by
  refine Nat.recOnPosPrimePosCoprime (motive := fun w => w≠0 → soluble n A B u v (ZMod w))
    ?_ (fun h0 => (h0 rfl).elim) ?_ ?_ m hm
  · intro p e hp he _
    obtain ⟨k,rfl⟩ : ∃ k,e=k+1 := ⟨e-1,by omega⟩
    let _ : Fact p.Prime := ⟨hp⟩
    exact all_prime_powers n A B u v p k (ht p)
  · intro _
    exact ⟨0,0,Subsingleton.elim _ _⟩
  · intro a b ha hb hc i₁ i₂ _
    obtain ⟨k,c,h⟩ := i₁ (by omega)
    obtain ⟨t,d,h'⟩ := i₂ (by omega)
    exact mapped (ZMod.chineseRemainder hc).symm.toRingHom n A B u v ⟨(k,t),(c,d),Prod.ext h h'⟩

def allCongruences (n A B u v : ℤ) : Prop :=
  ∀ (m:ℕ) (_hm:0 < m), ∃ k c : ℤ, (m:ℤ) ∣ pyr (A+u*k)+pyr (B+v*k)+pyr c-n

theorem from_tests (n A B u v : ℤ) (ht : ∀ (p:ℕ) [Fact p.Prime],testsAt n A B u v p) :
    allCongruences n A B u v := by
  intro m hm
  let M:=24*m
  have hM : M≠0 := by dsimp [M]; omega
  have _ : NeZero M := ⟨hM⟩
  obtain ⟨x,y,hh⟩ := crt n A B u v ht M hM
  let k : ℤ := x.val
  let c : ℤ := y.val
  have hx : (k:ZMod M)=x := by simp [k]
  have hy : (c:ZMod M)=y := by simp [c]
  have hd : (M:ℤ) ∣ indexed n A B u v k c := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp
    simpa [indexed,hx,hy] using hh
  obtain ⟨w,hw⟩:=hd
  rw [indexed_eq] at hw
  change 24*(pyr (A+u*k)+pyr (B+v*k)+pyr c-n)=((24*m:ℕ):ℤ)*w at hw
  push_cast at hw
  exact ⟨k,c,w,by nlinarith only [hw]⟩

/-- Necessity also holds for composite moduli, which permits a pair of finite root tests. -/
theorem necessary (n A B u v : ℤ) (h : allCongruences n A B u v) (m : ℕ) (hm : 0 < m) :
    testsAt n A B u v m := by
  obtain ⟨k,c,w,hw⟩:=h m hm
  have hi : (m:ℤ) ∣ indexed n A B u v k c := by
    rw [indexed_eq,hw]
    exact ⟨24*w,by ring⟩
  have eqn := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hi
  simp [indexed] at eqn
  constructor
  · intro hu hv
    have hU := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hu
    have hV := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hv
    rw [hU,hV] at eqn
    refine ⟨2*c+1,(ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp ?_⟩
    push_cast [baseTarget]
    linear_combination eqn
  · intro hUV hAB
    have hU := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hUV
    have hA := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hAB
    push_cast at hU hA
    have hV : (v:ZMod m)=-(u:ZMod m) := by linear_combination hU
    have hB : (B:ZMod m)=-(A:ZMod m)-1 := by linear_combination hA
    rw [hV,hB] at eqn
    refine ⟨2*c+1,(ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp ?_⟩
    push_cast
    linear_combination eqn

/-- Exact classification for every line of integer indices, allowing nonprimitive directions. -/
theorem all_lines_iff (n A B u v : ℤ) :
    allCongruences n A B u v ↔ ∀ (p:ℕ) [Fact p.Prime],testsAt n A B u v p := by
  constructor
  · intro h p hp
    exact necessary n A B u v h p hp.out.pos
  · exact from_tests n A B u v

end W9061577.LocalLines
