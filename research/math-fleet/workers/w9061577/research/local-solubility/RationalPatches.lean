import Mathlib

namespace W9061577.LocalRational

def sixP {R : Type*} [CommRing R] (x : R) : R := x*(x+1)*(2*x+1)
def homogeneous {R : Type*} [CommRing R] (d x : R) : R := x*(x+d)*(2*x+d)
def Solves (R : Type*) [CommRing R] : Prop := ∃ a b c : R, sixP a + sixP b + sixP c = 52692

theorem clear3 : homogeneous (3:ℤ) 46637464 + homogeneous 3 (-46637251) +
    homogeneous 3 (-1121196) = 52692 * 3^3 := by norm_num [homogeneous]

theorem clear125 : homogeneous (125:ℤ) 183802 + homogeneous 125 (-152552) +
    homogeneous 125 (-138790) = 52692 * 125^3 := by norm_num [homogeneous]

private theorem transfer {R : Type*} [CommRing R] (d a b c : ℤ) (t : R)
    (hd : (d:R)*t=1)
    (hi : homogeneous d a + homogeneous d b + homogeneous d c=52692*d^3) : Solves R := by
  have one (x : R) : sixP (x*t)=homogeneous (d:R) x*t^3 := by
    calc
      _ = (x*t)*(x*t+(d:R)*t)*(2*(x*t)+(d:R)*t) := by rw [hd]; rfl
      _ = _ := by unfold homogeneous; ring
  have hh := congrArg (Int.castRingHom R) hi
  have he : homogeneous (d:R) (a:R)+homogeneous (d:R) (b:R)+homogeneous (d:R) (c:R)
      = 52692*(d:R)^3 := by simpa [homogeneous] using hh
  refine ⟨(a:R)*t,(b:R)*t,(c:R)*t,?_⟩
  rw [one,one,one]
  calc
    _ = (homogeneous (d:R) (a:R)+homogeneous (d:R) (b:R)+homogeneous (d:R) (c:R))*t^3 := by ring
    _ = 52692*((d:R)*t)^3 := by rw [he]; ring
    _ = _ := by rw [hd]; norm_num

theorem prime_power (p e : ℕ) (hp : p.Prime) : Solves (ZMod (p^e)) := by
  by_cases h : p=3
  · subst p
    have hc : Nat.Coprime 125 (3^e) := (show Nat.Coprime 125 3 by decide).pow_right _
    exact transfer 125 183802 (-152552) (-138790) ((125:ZMod (3^e))⁻¹)
      (by simpa only [Int.cast_ofNat, Nat.cast_ofNat] using ZMod.coe_mul_inv_eq_one 125 hc) clear125
  · have hc : Nat.Coprime 3 (p^e) := by
      simpa using Nat.coprime_pow_primes 1 e (show Nat.Prime 3 by decide) hp (Ne.symm h)
    exact transfer 3 46637464 (-46637251) (-1121196) ((3:ZMod (p^e))⁻¹)
      (by simpa only [Int.cast_ofNat, Nat.cast_ofNat] using ZMod.coe_mul_inv_eq_one 3 hc) clear3

private theorem map_solution {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (h : Solves R) : Solves S := by
  obtain ⟨a,b,c,h⟩ := h
  have htwo : φ (2:R)=(2:S) := map_natCast φ 2
  have hn : φ (52692:R)=(52692:S) := map_natCast φ 52692
  refine ⟨φ a,φ b,φ c,?_⟩
  calc
    _ = φ (sixP a + sixP b + sixP c) := by simp only [sixP, map_add, map_mul, map_one, htwo]
    _ = φ (52692:R) := congrArg φ h
    _ = _ := hn

private theorem product_solution {R S : Type*} [CommRing R] [CommRing S]
    (hR : Solves R) (hS : Solves S) : Solves (R × S) := by
  obtain ⟨a,b,c,h⟩ := hR
  obtain ⟨u,v,w,k⟩ := hS
  refine ⟨(a,u),(b,v),(c,w),?_⟩
  exact Prod.ext h k

theorem modular (m : ℕ) : m≠0 → Solves (ZMod m) := by
  refine Nat.recOnPosPrimePosCoprime (motive := fun n => n≠0 → Solves (ZMod n))
    (fun p e hp _ _ => prime_power p e hp) (fun h => (h rfl).elim) ?_ ?_ m
  · intro _
    exact ⟨0,0,0,Subsingleton.elim _ _⟩
  · intro a b ha hb hc h₁ h₂ _
    exact map_solution (ZMod.chineseRemainder hc).symm.toRingHom
      (product_solution (h₁ (by omega)) (h₂ (by omega)))

private theorem divisible_six (a : ℤ) : (6:ℤ) ∣ sixP a := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp
  have h : ∀ t : ZMod 6, sixP t=0 := by decide
  simpa [sixP] using h (a:ZMod 6)

/-- The original integer-valued square pyramidal sum has a solution modulo every m>0. -/
theorem every_modulus (m : ℕ) (hm : m>0) :
    ∃ a b c : ℤ, (m:ℤ) ∣ sixP a / 6 + sixP b / 6 + sixP c / 6 - 8782 := by
  let M := 6*m
  have hM : M≠0 := by dsimp [M]; omega
  have hNZ : NeZero M := ⟨hM⟩
  obtain ⟨x,y,z,h⟩ := modular M hM
  let a : ℤ := x.val
  let b : ℤ := y.val
  let c : ℤ := z.val
  have hx : (a:ZMod M)=x := by simp [a]
  have hy : (b:ZMod M)=y := by simp [b]
  have hz : (c:ZMod M)=z := by simp [c]
  have hi : (M:ℤ) ∣ sixP a + sixP b + sixP c - 52692 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp
    simpa [sixP,hx,hy,hz] using sub_eq_zero.mpr h
  obtain ⟨w,hw⟩ := hi
  have ha := Int.ediv_mul_cancel (divisible_six a)
  have hb := Int.ediv_mul_cancel (divisible_six b)
  have hc := Int.ediv_mul_cancel (divisible_six c)
  change sixP a + sixP b + sixP c - 52692 = (((6*m:ℕ):ℤ))*w at hw
  push_cast at hw
  exact ⟨a,b,c,w,by nlinarith only [hw,ha,hb,hc]⟩

end W9061577.LocalRational
