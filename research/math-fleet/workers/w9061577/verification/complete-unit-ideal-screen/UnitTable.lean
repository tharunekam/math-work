import Mathlib

namespace W9061577.UnitTransport

structure Quartic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ

def Quartic.eval {K : Type*} [CommRing K] (F : Quartic) (s t : K) : K :=
  (F.a : K)*s^4+(F.b : K)*s^3*t+(F.c : K)*s^2*t^2+(F.d : K)*s*t^3+(F.e : K)*t^4

def Represents (F : Quartic) (h : ℤ) : Prop := ∃ s t : ℤ, F.eval s t = h

private theorem linear_vanish {K : Type*} [Field K] (F : Quartic) (U V : K)
    (aff : ∀ x : K, F.eval x 1 = 0 → U*x+V=0)
    (inf : F.eval (1 : K) 0 = 0 → U=0)
    (s t : K) (h : F.eval s t = 0) : U*s+V*t=0 := by
  by_cases ht : t = 0
  · subst t
    have hx : (F.a : K)*s^4=0 := by simpa [Quartic.eval] using h
    rcases mul_eq_zero.mp hx with ha | hs
    · have h₁ : F.eval (1 : K) 0=0 := by simpa [Quartic.eval] using ha
      simp [inf h₁]
    · have hz : s=0 := by
        by_contra hh
        exact (pow_ne_zero 4 hh) hs
      simp [hz]
  · let x := s/t
    have hs : x*t=s := div_mul_cancel₀ s ht
    have hprod : t^4*F.eval x 1=0 := by
      calc
        _ = F.eval (x*t) t := by unfold Quartic.eval; ring
        _ = 0 := by rw [hs,h]
    have hx := (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 4 ht)
    calc
      _ = U*(x*t)+V*t := by rw [hs]
      _ = (U*x+V)*t := by ring
      _ = 0 := by rw [aff x hx,zero_mul]

theorem adjugate_dvd (p : ℕ) [Fact p.Prime] (F : Quartic) (U V : ℤ)
    (aff : ∀ x : ZMod p, F.eval x 1 = 0 → (U : ZMod p)*x+(V : ZMod p)=0)
    (inf : F.eval (1 : ZMod p) 0 = 0 → (U : ZMod p)=0)
    (s t : ℤ) (h : F.eval (s : ZMod p) (t : ZMod p) = 0) :
    (p : ℤ) ∣ U*s+V*t := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  simpa using linear_vanish F (U : ZMod p) (V : ZMod p) aff inf (s : ZMod p) (t : ZMod p) h

theorem quotient_mod (p : ℕ) [Fact p.Prime] (F : Quartic) (s t k : ℤ)
    (h : F.eval s t = (p : ℤ)*k) : F.eval (s : ZMod p) (t : ZMod p)=0 := by
  have hv := congrArg (Int.castRingHom (ZMod p)) h
  simpa [Quartic.eval] using hv

theorem transport (F G : Quartic) (h a b c d : ℤ) (hh : h ≠ 0)
    (identity : ∀ u v : ℤ, F.eval (a*u+b*v) (c*u+d*v)=h*G.eval u v)
    (lattice : ∀ s t : ℤ, F.eval s t=h → ∃ u v : ℤ, s=a*u+b*v ∧ t=c*u+d*v) :
    Represents F h ↔ Represents G 1 := by
  constructor
  · rintro ⟨s,t,hst⟩
    obtain ⟨u,v,hs,ht⟩ := lattice s t hst
    refine ⟨u,v,?_⟩
    rw [hs,ht,identity] at hst
    apply (mul_left_cancel₀ hh)
    simpa using hst
  · rintro ⟨u,v,huv⟩
    exact ⟨a*u+b*v,c*u+d*v,by rw [identity,huv,mul_one]⟩

end W9061577.UnitTransport

namespace W9061577.UnitTable
open W9061577.UnitTransport
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
local instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 29) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 43) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 89) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 97) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 103) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 131) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 227) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 251) := ⟨by norm_num⟩

namespace m129_c1_h7396
def source : Quartic := ⟨3172,-76688,-29124,1192,-29479⟩
def primitive : Quartic := ⟨3172,-76688,-29124,1192,-29479⟩
def target : Quartic := ⟨-839,-51372,75306,-40548,-57455⟩
theorem equivalent : Represents source 7396 ↔ Represents target 1 := by
  apply transport source target 7396 (-5) 11 6 4 (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 7396 := by
      have hs : source.eval s t = 1*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h2 := quotient_mod 2 primitive s t 3698 (hprimitive.trans (by norm_num))
    obtain ⟨u2,hu2⟩ := adjugate_dvd 2 primitive (-4) 11 (by decide) (by decide) s t h2
    obtain ⟨v2,hv2⟩ := adjugate_dvd 2 primitive 6 5 (by decide) (by decide) s t h2
    have h43 := quotient_mod 43 primitive s t 172 (hprimitive.trans (by norm_num))
    obtain ⟨u43,hu43⟩ := adjugate_dvd 43 primitive (-4) 11 (by decide) (by decide) s t h43
    obtain ⟨v43,hv43⟩ := adjugate_dvd 43 primitive 6 5 (by decide) (by decide) s t h43
    have hu : 86*((1)*u2+(-21)*u43)=-4*s+(11)*t := by
      linear_combination (-43)*hu2 + (42)*hu43
    have hv : 86*((1)*v2+(-21)*v43)=6*s+(5)*t := by
      linear_combination (-43)*hv2 + (42)*hv43
    refine ⟨(1)*u2+(-21)*u43,(1)*v2+(-21)*v43,?_,?_⟩ <;> linarith only [hu,hv]
end m129_c1_h7396

namespace m194_c1_h9409
def source : Quartic := ⟨-18527,-109416,165870,-565704,-711495⟩
def primitive : Quartic := ⟨-191,-1128,1710,-5832,-7335⟩
def target : Quartic := ⟨-423,-1109916,-627444,-118272,-26408⟩
theorem equivalent : Represents source 9409 ↔ Represents target 1 := by
  apply transport source target 9409 9 (-7) (-10) (-3) (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 97 := by
      have hs : source.eval s t = 97*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h97 := quotient_mod 97 primitive s t 1 (hprimitive.trans (by norm_num))
    obtain ⟨u97,hu97⟩ := adjugate_dvd 97 primitive 3 (-7) (by decide) (by decide) s t h97
    obtain ⟨v97,hv97⟩ := adjugate_dvd 97 primitive (-10) (-9) (by decide) (by decide) s t h97
    have hu : 97*((1)*u97)=3*s+(-7)*t := by
      linear_combination (-1)*hu97
    have hv : 97*((1)*v97)=-10*s+(-9)*t := by
      linear_combination (-1)*hv97
    refine ⟨(1)*u97,(1)*v97,?_,?_⟩ <;> linarith only [hu,hv]
end m194_c1_h9409

namespace m206_c3_h381924
def source : Quartic := ⟨-74322,-59832,-333072,-699240,-16346⟩
def primitive : Quartic := ⟨-37161,-29916,-166536,-349620,-8173⟩
def target : Quartic := ⟨5617,17808,-467802,-296064,-3481263⟩
theorem equivalent : Represents source 381924 ↔ Represents target 1 := by
  apply transport source target 381924 7 (-57) (-9) (-15) (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 190962 := by
      have hs : source.eval s t = 2*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h2 := quotient_mod 2 primitive s t 95481 (hprimitive.trans (by norm_num))
    obtain ⟨u2,hu2⟩ := adjugate_dvd 2 primitive 15 (-57) (by decide) (by decide) s t h2
    obtain ⟨v2,hv2⟩ := adjugate_dvd 2 primitive (-9) (-7) (by decide) (by decide) s t h2
    have h3 := quotient_mod 3 primitive s t 63654 (hprimitive.trans (by norm_num))
    obtain ⟨u3,hu3⟩ := adjugate_dvd 3 primitive 15 (-57) (by decide) (by decide) s t h3
    obtain ⟨v3,hv3⟩ := adjugate_dvd 3 primitive (-9) (-7) (by decide) (by decide) s t h3
    have h103 := quotient_mod 103 primitive s t 1854 (hprimitive.trans (by norm_num))
    obtain ⟨u103,hu103⟩ := adjugate_dvd 103 primitive 15 (-57) (by decide) (by decide) s t h103
    obtain ⟨v103,hv103⟩ := adjugate_dvd 103 primitive (-9) (-7) (by decide) (by decide) s t h103
    have hu : 618*((1)*u2+(-1)*u3+(-17)*u103)=15*s+(-57)*t := by
      linear_combination (-309)*hu2 + (206)*hu3 + (102)*hu103
    have hv : 618*((1)*v2+(-1)*v3+(-17)*v103)=-9*s+(-7)*t := by
      linear_combination (-309)*hv2 + (206)*hv3 + (102)*hv103
    refine ⟨(1)*u2+(-1)*u3+(-17)*u103,(1)*v2+(-1)*v3+(-17)*v103,?_,?_⟩ <;> linarith only [hu,hv]
end m206_c3_h381924

namespace m251_c3_h63001
def source : Quartic := ⟨-97623,-6156,-2701638,3298908,6282385⟩
def primitive : Quartic := ⟨-97623,-6156,-2701638,3298908,6282385⟩
def target : Quartic := ⟨-840879,1876212,-322614,2185692,-1208903⟩
theorem equivalent : Represents source 63001 ↔ Represents target 1 := by
  apply transport source target 63001 (-19) 26 6 5 (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 63001 := by
      have hs : source.eval s t = 1*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h251 := quotient_mod 251 primitive s t 251 (hprimitive.trans (by norm_num))
    obtain ⟨u251,hu251⟩ := adjugate_dvd 251 primitive (-5) 26 (by decide) (by decide) s t h251
    obtain ⟨v251,hv251⟩ := adjugate_dvd 251 primitive 6 19 (by decide) (by decide) s t h251
    have hu : 251*((1)*u251)=-5*s+(26)*t := by
      linear_combination (-1)*hu251
    have hv : 251*((1)*v251)=6*s+(19)*t := by
      linear_combination (-1)*hv251
    refine ⟨(1)*u251,(1)*v251,?_,?_⟩ <;> linarith only [hu,hv]
end m251_c3_h63001

namespace m89_c1_h71289
def source : Quartic := ⟨-20156,240672,57924,88272,-249687⟩
def primitive : Quartic := ⟨-20156,240672,57924,88272,-249687⟩
def target : Quartic := ⟨-116348,451168,-159996,130480,-108167⟩
theorem equivalent : Represents source 71289 ↔ Represents target 1 := by
  apply transport source target 71289 21 (-3) (-2) 13 (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 71289 := by
      have hs : source.eval s t = 1*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h3 := quotient_mod 3 primitive s t 23763 (hprimitive.trans (by norm_num))
    obtain ⟨u3,hu3⟩ := adjugate_dvd 3 primitive 13 3 (by decide) (by decide) s t h3
    obtain ⟨v3,hv3⟩ := adjugate_dvd 3 primitive 2 21 (by decide) (by decide) s t h3
    have h89 := quotient_mod 89 primitive s t 801 (hprimitive.trans (by norm_num))
    obtain ⟨u89,hu89⟩ := adjugate_dvd 89 primitive 13 3 (by decide) (by decide) s t h89
    obtain ⟨v89,hv89⟩ := adjugate_dvd 89 primitive 2 21 (by decide) (by decide) s t h89
    have hu : 267*((-1)*u3+(30)*u89)=13*s+(3)*t := by
      linear_combination (89)*hu3 + (-90)*hu89
    have hv : 267*((-1)*v3+(30)*v89)=2*s+(21)*t := by
      linear_combination (89)*hv3 + (-90)*hv89
    refine ⟨(-1)*u3+(30)*u89,(-1)*v3+(30)*v89,?_,?_⟩ <;> linarith only [hu,hv]
end m89_c1_h71289

namespace p131_c3_h17161
def source : Quartic := ⟨-53183,-292952,551148,-705104,-495068⟩
def primitive : Quartic := ⟨-53183,-292952,551148,-705104,-495068⟩
def target : Quartic := ⟨-575,3036,-321606,15515316,-5494599⟩
theorem equivalent : Represents source 17161 ↔ Represents target 1 := by
  apply transport source target 17161 3 17 1 (-38) (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 17161 := by
      have hs : source.eval s t = 1*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h131 := quotient_mod 131 primitive s t 131 (hprimitive.trans (by norm_num))
    obtain ⟨u131,hu131⟩ := adjugate_dvd 131 primitive 38 17 (by decide) (by decide) s t h131
    obtain ⟨v131,hv131⟩ := adjugate_dvd 131 primitive 1 (-3) (by decide) (by decide) s t h131
    have hu : 131*((1)*u131)=38*s+(17)*t := by
      linear_combination (-1)*hu131
    have hv : 131*((1)*v131)=1*s+(-3)*t := by
      linear_combination (-1)*hv131
    refine ⟨(1)*u131,(1)*v131,?_,?_⟩ <;> linarith only [hu,hv]
end p131_c3_h17161

namespace p202_c2_h10201
def source : Quartic := ⟨-83087,20944,-452370,208192,192121⟩
def primitive : Quartic := ⟨-83087,20944,-452370,208192,192121⟩
def target : Quartic := ⟨-161912,-180976,-10380,446084,124705⟩
theorem equivalent : Represents source 10201 ↔ Represents target 1 := by
  apply transport source target 10201 (-9) 4 5 9 (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 10201 := by
      have hs : source.eval s t = 1*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h101 := quotient_mod 101 primitive s t 101 (hprimitive.trans (by norm_num))
    obtain ⟨u101,hu101⟩ := adjugate_dvd 101 primitive (-9) 4 (by decide) (by decide) s t h101
    obtain ⟨v101,hv101⟩ := adjugate_dvd 101 primitive 5 9 (by decide) (by decide) s t h101
    have hu : 101*((1)*u101)=-9*s+(4)*t := by
      linear_combination (-1)*hu101
    have hv : 101*((1)*v101)=5*s+(9)*t := by
      linear_combination (-1)*hv101
    refine ⟨(1)*u101,(1)*v101,?_,?_⟩ <;> linarith only [hu,hv]
end p202_c2_h10201

namespace p202_c3_h9
def source : Quartic := ⟨-31391,44920,112794,881032,-281423⟩
def primitive : Quartic := ⟨-31391,44920,112794,881032,-281423⟩
def target : Quartic := ⟨-125108,-195176,-45192,506164,198769⟩
theorem equivalent : Represents source 9 ↔ Represents target 1 := by
  apply transport source target 9 1 (-2) (-1) (-1) (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 9 := by
      have hs : source.eval s t = 1*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h3 := quotient_mod 3 primitive s t 3 (hprimitive.trans (by norm_num))
    obtain ⟨u3,hu3⟩ := adjugate_dvd 3 primitive 1 (-2) (by decide) (by decide) s t h3
    obtain ⟨v3,hv3⟩ := adjugate_dvd 3 primitive (-1) (-1) (by decide) (by decide) s t h3
    have hu : 3*((1)*u3)=1*s+(-2)*t := by
      linear_combination (-1)*hu3
    have hv : 3*((1)*v3)=-1*s+(-1)*t := by
      linear_combination (-1)*hv3
    refine ⟨(1)*u3,(1)*v3,?_,?_⟩ <;> linarith only [hu,hv]
end p202_c3_h9

namespace p202_c3_h91809
def source : Quartic := ⟨-31391,44920,112794,881032,-281423⟩
def primitive : Quartic := ⟨-31391,44920,112794,881032,-281423⟩
def target : Quartic := ⟨4273,-808608,-319230,-41040,-45783⟩
theorem equivalent : Represents source 91809 ↔ Represents target 1 := by
  apply transport source target 91809 5 (-18) 16 3 (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 91809 := by
      have hs : source.eval s t = 1*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h3 := quotient_mod 3 primitive s t 30603 (hprimitive.trans (by norm_num))
    obtain ⟨u3,hu3⟩ := adjugate_dvd 3 primitive 3 18 (by decide) (by decide) s t h3
    obtain ⟨v3,hv3⟩ := adjugate_dvd 3 primitive (-16) 5 (by decide) (by decide) s t h3
    have h101 := quotient_mod 101 primitive s t 909 (hprimitive.trans (by norm_num))
    obtain ⟨u101,hu101⟩ := adjugate_dvd 101 primitive 3 18 (by decide) (by decide) s t h101
    obtain ⟨v101,hv101⟩ := adjugate_dvd 101 primitive (-16) 5 (by decide) (by decide) s t h101
    have hu : 303*((-1)*u3+(34)*u101)=3*s+(18)*t := by
      linear_combination (101)*hu3 + (-102)*hu101
    have hv : 303*((-1)*v3+(34)*v101)=-16*s+(5)*t := by
      linear_combination (101)*hv3 + (-102)*hv101
    refine ⟨(-1)*u3+(34)*u101,(-1)*v3+(34)*v101,?_,?_⟩ <;> linarith only [hu,hv]
end p202_c3_h91809

namespace p206_c1_h169
def source : Quartic := ⟨-9335,-232084,190896,-137224,-527636⟩
def primitive : Quartic := ⟨-9335,-232084,190896,-137224,-527636⟩
def target : Quartic := ⟨91948,-302248,-165216,297020,-268823⟩
theorem equivalent : Represents source 169 ↔ Represents target 1 := by
  apply transport source target 169 4 1 (-1) 3 (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 169 := by
      have hs : source.eval s t = 1*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h13 := quotient_mod 13 primitive s t 13 (hprimitive.trans (by norm_num))
    obtain ⟨u13,hu13⟩ := adjugate_dvd 13 primitive 3 (-1) (by decide) (by decide) s t h13
    obtain ⟨v13,hv13⟩ := adjugate_dvd 13 primitive 1 4 (by decide) (by decide) s t h13
    have hu : 13*((1)*u13)=3*s+(-1)*t := by
      linear_combination (-1)*hu13
    have hv : 13*((1)*v13)=1*s+(4)*t := by
      linear_combination (-1)*hv13
    refine ⟨(1)*u13,(1)*v13,?_,?_⟩ <;> linarith only [hu,hv]
end p206_c1_h169

namespace p232_c1_h841
def source : Quartic := ⟨289,-84448,118842,-53824,-140447⟩
def primitive : Quartic := ⟨289,-84448,118842,-53824,-140447⟩
def target : Quartic := ⟨-167,1856,118842,2448992,243049⟩
theorem equivalent : Represents source 841 ↔ Represents target 1 := by
  apply transport source target 841 0 (-29) 1 0 (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 841 := by
      have hs : source.eval s t = 1*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h29 := quotient_mod 29 primitive s t 29 (hprimitive.trans (by norm_num))
    obtain ⟨u29,hu29⟩ := adjugate_dvd 29 primitive 0 29 (by decide) (by decide) s t h29
    obtain ⟨v29,hv29⟩ := adjugate_dvd 29 primitive (-1) 0 (by decide) (by decide) s t h29
    have hu : 29*((1)*u29)=0*s+(29)*t := by
      linear_combination (-1)*hu29
    have hv : 29*((1)*v29)=-1*s+(0)*t := by
      linear_combination (-1)*hv29
    refine ⟨(1)*u29,(1)*v29,?_,?_⟩ <;> linarith only [hu,hv]
end p232_c1_h841

namespace p251_c3_h4
def source : Quartic := ⟨-198332,1342272,1577340,1795392,-1992375⟩
def primitive : Quartic := ⟨-198332,1342272,1577340,1795392,-1992375⟩
def target : Quartic := ⟨-49583,-671136,1577340,-3590784,-7969500⟩
theorem equivalent : Represents source 4 ↔ Represents target 1 := by
  apply transport source target 4 1 0 0 (-2) (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 4 := by
      have hs : source.eval s t = 1*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h2 := quotient_mod 2 primitive s t 2 (hprimitive.trans (by norm_num))
    obtain ⟨u2,hu2⟩ := adjugate_dvd 2 primitive 2 0 (by decide) (by decide) s t h2
    obtain ⟨v2,hv2⟩ := adjugate_dvd 2 primitive 0 (-1) (by decide) (by decide) s t h2
    have hu : 2*((1)*u2)=2*s+(0)*t := by
      linear_combination (-1)*hu2
    have hv : 2*((1)*v2)=0*s+(-1)*t := by
      linear_combination (-1)*hv2
    refine ⟨(1)*u2,(1)*v2,?_,?_⟩ <;> linarith only [hu,hv]
end p251_c3_h4

namespace p72_c1_h9
def source : Quartic := ⟨-68,-88,600,-3436,-671⟩
def primitive : Quartic := ⟨-68,-88,600,-3436,-671⟩
def target : Quartic := ⟨1,-5988,-8280,-3816,-612⟩
theorem equivalent : Represents source 9 ↔ Represents target 1 := by
  apply transport source target 9 (-5) (-3) 1 0 (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 9 := by
      have hs : source.eval s t = 1*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h3 := quotient_mod 3 primitive s t 3 (hprimitive.trans (by norm_num))
    obtain ⟨u3,hu3⟩ := adjugate_dvd 3 primitive 0 3 (by decide) (by decide) s t h3
    obtain ⟨v3,hv3⟩ := adjugate_dvd 3 primitive (-1) (-5) (by decide) (by decide) s t h3
    have hu : 3*((1)*u3)=0*s+(3)*t := by
      linear_combination (-1)*hu3
    have hv : 3*((1)*v3)=-1*s+(-5)*t := by
      linear_combination (-1)*hv3
    refine ⟨(1)*u3,(1)*v3,?_,?_⟩ <;> linarith only [hu,hv]
end p72_c1_h9

namespace m171_c3_h3249
def source : Quartic := ⟨-647,-38124,20682,-47268,-641295⟩
def primitive : Quartic := ⟨-647,-38124,20682,-47268,-641295⟩
def target : Quartic := ⟨-2102103,-402876,834138,-220020,17041⟩
theorem equivalent : Represents source 3249 ↔ Represents target 1 := by
  apply transport source target 3249 57 (-12) 0 1 (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 3249 := by
      have hs : source.eval s t = 1*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h3 := quotient_mod 3 primitive s t 1083 (hprimitive.trans (by norm_num))
    obtain ⟨u3,hu3⟩ := adjugate_dvd 3 primitive 1 12 (by decide) (by decide) s t h3
    obtain ⟨v3,hv3⟩ := adjugate_dvd 3 primitive 0 57 (by decide) (by decide) s t h3
    have h19 := quotient_mod 19 primitive s t 171 (hprimitive.trans (by norm_num))
    obtain ⟨u19,hu19⟩ := adjugate_dvd 19 primitive 1 12 (by decide) (by decide) s t h19
    obtain ⟨v19,hv19⟩ := adjugate_dvd 19 primitive 0 57 (by decide) (by decide) s t h19
    have hu : 57*((1)*u3+(-6)*u19)=1*s+(12)*t := by
      linear_combination (-19)*hu3 + (18)*hu19
    have hv : 57*((1)*v3+(-6)*v19)=0*s+(57)*t := by
      linear_combination (-19)*hv3 + (18)*hv19
    refine ⟨(1)*u3+(-6)*u19,(1)*v3+(-6)*v19,?_,?_⟩ <;> linarith only [hu,hv]
end m171_c3_h3249

namespace m171_c3_h1444
def source : Quartic := ⟨-647,-38124,20682,-47268,-641295⟩
def primitive : Quartic := ⟨-647,-38124,20682,-47268,-641295⟩
def target : Quartic := ⟨-934268,2137120,-970140,164464,-10103⟩
theorem equivalent : Represents source 1444 ↔ Represents target 1 := by
  apply transport source target 1444 38 (-7) 0 (-1) (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 1444 := by
      have hs : source.eval s t = 1*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h2 := quotient_mod 2 primitive s t 722 (hprimitive.trans (by norm_num))
    obtain ⟨u2,hu2⟩ := adjugate_dvd 2 primitive 1 (-7) (by decide) (by decide) s t h2
    obtain ⟨v2,hv2⟩ := adjugate_dvd 2 primitive 0 (-38) (by decide) (by decide) s t h2
    have h19 := quotient_mod 19 primitive s t 76 (hprimitive.trans (by norm_num))
    obtain ⟨u19,hu19⟩ := adjugate_dvd 19 primitive 1 (-7) (by decide) (by decide) s t h19
    obtain ⟨v19,hv19⟩ := adjugate_dvd 19 primitive 0 (-38) (by decide) (by decide) s t h19
    have hu : 38*((1)*u2+(-9)*u19)=1*s+(-7)*t := by
      linear_combination (-19)*hu2 + (18)*hu19
    have hv : 38*((1)*v2+(-9)*v19)=0*s+(-38)*t := by
      linear_combination (-19)*hv2 + (18)*hv19
    refine ⟨(1)*u2+(-9)*u19,(1)*v2+(-9)*v19,?_,?_⟩ <;> linarith only [hu,hv]
end m171_c3_h1444

namespace m211_c3_h4
def source : Quartic := ⟨-207,2196,918306,109373484,49378609⟩
def primitive : Quartic := ⟨-207,2196,918306,109373484,49378609⟩
def target : Quartic := ⟨-828,6048,910476,53772144,-14769743⟩
theorem equivalent : Represents source 4 ↔ Represents target 1 := by
  apply transport source target 4 2 (-1) 0 1 (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 4 := by
      have hs : source.eval s t = 1*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h2 := quotient_mod 2 primitive s t 2 (hprimitive.trans (by norm_num))
    obtain ⟨u2,hu2⟩ := adjugate_dvd 2 primitive 1 1 (by decide) (by decide) s t h2
    obtain ⟨v2,hv2⟩ := adjugate_dvd 2 primitive 0 2 (by decide) (by decide) s t h2
    have hu : 2*((1)*u2)=1*s+(1)*t := by
      linear_combination (-1)*hu2
    have hv : 2*((1)*v2)=0*s+(2)*t := by
      linear_combination (-1)*hv2
    refine ⟨(1)*u2,(1)*v2,?_,?_⟩ <;> linarith only [hu,hv]
end m211_c3_h4

namespace m251_c3_h36
def source : Quartic := ⟨-97623,-6156,-2701638,3298908,6282385⟩
def primitive : Quartic := ⟨-97623,-6156,-2701638,3298908,6282385⟩
def target : Quartic := ⟨-43388,256224,-3268908,13611312,428337⟩
theorem equivalent : Represents source 36 ↔ Represents target 1 := by
  apply transport source target 36 2 (-3) 0 3 (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 36 := by
      have hs : source.eval s t = 1*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h2 := quotient_mod 2 primitive s t 18 (hprimitive.trans (by norm_num))
    obtain ⟨u2,hu2⟩ := adjugate_dvd 2 primitive 3 3 (by decide) (by decide) s t h2
    obtain ⟨v2,hv2⟩ := adjugate_dvd 2 primitive 0 2 (by decide) (by decide) s t h2
    have h3 := quotient_mod 3 primitive s t 12 (hprimitive.trans (by norm_num))
    obtain ⟨u3,hu3⟩ := adjugate_dvd 3 primitive 3 3 (by decide) (by decide) s t h3
    obtain ⟨v3,hv3⟩ := adjugate_dvd 3 primitive 0 2 (by decide) (by decide) s t h3
    have hu : 6*((1)*u2+(-1)*u3)=3*s+(3)*t := by
      linear_combination (-3)*hu2 + (2)*hu3
    have hv : 6*((1)*v2+(-1)*v3)=0*s+(2)*t := by
      linear_combination (-3)*hv2 + (2)*hv3
    refine ⟨(1)*u2+(-1)*u3,(1)*v2+(-1)*v3,?_,?_⟩ <;> linarith only [hu,hv]
end m251_c3_h36

namespace m251_c3_h2268036
def source : Quartic := ⟨-97623,-6156,-2701638,3298908,6282385⟩
def primitive : Quartic := ⟨-97623,-6156,-2701638,3298908,6282385⟩
def target : Quartic := ⟨-373724,503360,993012,3707168,-1028423⟩
theorem equivalent : Represents source 2268036 ↔ Represents target 1 := by
  apply transport source target 2268036 (-38) 59 12 21 (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 2268036 := by
      have hs : source.eval s t = 1*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h2 := quotient_mod 2 primitive s t 1134018 (hprimitive.trans (by norm_num))
    obtain ⟨u2,hu2⟩ := adjugate_dvd 2 primitive (-21) 59 (by decide) (by decide) s t h2
    obtain ⟨v2,hv2⟩ := adjugate_dvd 2 primitive 12 38 (by decide) (by decide) s t h2
    have h3 := quotient_mod 3 primitive s t 756012 (hprimitive.trans (by norm_num))
    obtain ⟨u3,hu3⟩ := adjugate_dvd 3 primitive (-21) 59 (by decide) (by decide) s t h3
    obtain ⟨v3,hv3⟩ := adjugate_dvd 3 primitive 12 38 (by decide) (by decide) s t h3
    have h251 := quotient_mod 251 primitive s t 9036 (hprimitive.trans (by norm_num))
    obtain ⟨u251,hu251⟩ := adjugate_dvd 251 primitive (-21) 59 (by decide) (by decide) s t h251
    obtain ⟨v251,hv251⟩ := adjugate_dvd 251 primitive 12 38 (by decide) (by decide) s t h251
    have hu : 1506*((-1)*u2+(1)*u3+(42)*u251)=-21*s+(59)*t := by
      linear_combination (753)*hu2 + (-502)*hu3 + (-252)*hu251
    have hv : 1506*((-1)*v2+(1)*v3+(42)*v251)=12*s+(38)*t := by
      linear_combination (753)*hv2 + (-502)*hv3 + (-252)*hv251
    refine ⟨(-1)*u2+(1)*u3+(42)*u251,(-1)*v2+(1)*v3+(42)*v251,?_,?_⟩ <;> linarith only [hu,hv]
end m251_c3_h2268036

namespace p131_c3_h36
def source : Quartic := ⟨-53183,-292952,551148,-705104,-495068⟩
def primitive : Quartic := ⟨-53183,-292952,551148,-705104,-495068⟩
def target : Quartic := ⟨-355232700,170511696,-31007700,2549784,-80423⟩
theorem equivalent : Represents source 36 ↔ Represents target 1 := by
  apply transport source target 36 18 (-2) 6 (-1) (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 36 := by
      have hs : source.eval s t = 1*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h2 := quotient_mod 2 primitive s t 18 (hprimitive.trans (by norm_num))
    obtain ⟨u2,hu2⟩ := adjugate_dvd 2 primitive 1 (-2) (by decide) (by decide) s t h2
    obtain ⟨v2,hv2⟩ := adjugate_dvd 2 primitive 6 (-18) (by decide) (by decide) s t h2
    have h3 := quotient_mod 3 primitive s t 12 (hprimitive.trans (by norm_num))
    obtain ⟨u3,hu3⟩ := adjugate_dvd 3 primitive 1 (-2) (by decide) (by decide) s t h3
    obtain ⟨v3,hv3⟩ := adjugate_dvd 3 primitive 6 (-18) (by decide) (by decide) s t h3
    have hu : 6*((1)*u2+(-1)*u3)=1*s+(-2)*t := by
      linear_combination (-3)*hu2 + (2)*hu3
    have hv : 6*((1)*v2+(-1)*v3)=6*s+(-18)*t := by
      linear_combination (-3)*hv2 + (2)*hv3
    refine ⟨(1)*u2+(-1)*u3,(1)*v2+(-1)*v3,?_,?_⟩ <;> linarith only [hu,hv]
end p131_c3_h36

namespace p131_c3_h617796
def source : Quartic := ⟨-53183,-292952,551148,-705104,-495068⟩
def primitive : Quartic := ⟨-53183,-292952,551148,-705104,-495068⟩
def target : Quartic := ⟨-20700,23184,-325332,-2267592,1060897⟩
theorem equivalent : Represents source 617796 ↔ Represents target 1 := by
  apply transport source target 617796 (-18) 26 (-6) (-35) (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 617796 := by
      have hs : source.eval s t = 1*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h2 := quotient_mod 2 primitive s t 308898 (hprimitive.trans (by norm_num))
    obtain ⟨u2,hu2⟩ := adjugate_dvd 2 primitive (-35) (-26) (by decide) (by decide) s t h2
    obtain ⟨v2,hv2⟩ := adjugate_dvd 2 primitive 6 (-18) (by decide) (by decide) s t h2
    have h3 := quotient_mod 3 primitive s t 205932 (hprimitive.trans (by norm_num))
    obtain ⟨u3,hu3⟩ := adjugate_dvd 3 primitive (-35) (-26) (by decide) (by decide) s t h3
    obtain ⟨v3,hv3⟩ := adjugate_dvd 3 primitive 6 (-18) (by decide) (by decide) s t h3
    have h131 := quotient_mod 131 primitive s t 4716 (hprimitive.trans (by norm_num))
    obtain ⟨u131,hu131⟩ := adjugate_dvd 131 primitive (-35) (-26) (by decide) (by decide) s t h131
    obtain ⟨v131,hv131⟩ := adjugate_dvd 131 primitive 6 (-18) (by decide) (by decide) s t h131
    have hu : 786*((-1)*u2+(1)*u3+(22)*u131)=-35*s+(-26)*t := by
      linear_combination (393)*hu2 + (-262)*hu3 + (-132)*hu131
    have hv : 786*((-1)*v2+(1)*v3+(22)*v131)=6*s+(-18)*t := by
      linear_combination (393)*hv2 + (-262)*hv3 + (-132)*hv131
    refine ⟨(-1)*u2+(1)*u3+(22)*u131,(-1)*v2+(1)*v3+(22)*v131,?_,?_⟩ <;> linarith only [hu,hv]
end p131_c3_h617796

namespace p152_c1_h3249
def source : Quartic := ⟨-1688,1616,-64740,-7612,208729⟩
def primitive : Quartic := ⟨-1688,1616,-64740,-7612,208729⟩
def target : Quartic := ⟨19368,147888,-9540,-1668,-3575⟩
theorem equivalent : Represents source 3249 ↔ Represents target 1 := by
  apply transport source target 3249 9 (-8) 6 1 (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 3249 := by
      have hs : source.eval s t = 1*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h3 := quotient_mod 3 primitive s t 1083 (hprimitive.trans (by norm_num))
    obtain ⟨u3,hu3⟩ := adjugate_dvd 3 primitive 1 8 (by decide) (by decide) s t h3
    obtain ⟨v3,hv3⟩ := adjugate_dvd 3 primitive (-6) 9 (by decide) (by decide) s t h3
    have h19 := quotient_mod 19 primitive s t 171 (hprimitive.trans (by norm_num))
    obtain ⟨u19,hu19⟩ := adjugate_dvd 19 primitive 1 8 (by decide) (by decide) s t h19
    obtain ⟨v19,hv19⟩ := adjugate_dvd 19 primitive (-6) 9 (by decide) (by decide) s t h19
    have hu : 57*((1)*u3+(-6)*u19)=1*s+(8)*t := by
      linear_combination (-19)*hu3 + (18)*hu19
    have hv : 57*((1)*v3+(-6)*v19)=-6*s+(9)*t := by
      linear_combination (-19)*hv3 + (18)*hv19
    refine ⟨(1)*u3+(-6)*u19,(1)*v3+(-6)*v19,?_,?_⟩ <;> linarith only [hu,hv]
end p152_c1_h3249

namespace p206_c1_h9
def source : Quartic := ⟨-9335,-232084,190896,-137224,-527636⟩
def primitive : Quartic := ⟨-9335,-232084,190896,-137224,-527636⟩
def target : Quartic := ⟨-84015,808272,-561366,163008,-79487⟩
theorem equivalent : Represents source 9 ↔ Represents target 1 := by
  apply transport source target 9 3 (-1) 0 (-1) (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 9 := by
      have hs : source.eval s t = 1*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h3 := quotient_mod 3 primitive s t 3 (hprimitive.trans (by norm_num))
    obtain ⟨u3,hu3⟩ := adjugate_dvd 3 primitive 1 (-1) (by decide) (by decide) s t h3
    obtain ⟨v3,hv3⟩ := adjugate_dvd 3 primitive 0 (-3) (by decide) (by decide) s t h3
    have hu : 3*((1)*u3)=1*s+(-1)*t := by
      linear_combination (-1)*hu3
    have hv : 3*((1)*v3)=0*s+(-3)*t := by
      linear_combination (-1)*hv3
    refine ⟨(1)*u3,(1)*v3,?_,?_⟩ <;> linarith only [hu,hv]
end p206_c1_h9

namespace p227_c1_h51529
def source : Quartic := ⟨-11804,25424,-454908,18238088,-8360183⟩
def primitive : Quartic := ⟨-52,112,-2004,80344,-36829⟩
def target : Quartic := ⟨-608248316,-745315456,-342910740,-70286464,-5421167⟩
theorem equivalent : Represents source 51529 ↔ Represents target 1 := by
  apply transport source target 51529 227 69 0 (-1) (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 227 := by
      have hs : source.eval s t = 227*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h227 := quotient_mod 227 primitive s t 1 (hprimitive.trans (by norm_num))
    obtain ⟨u227,hu227⟩ := adjugate_dvd 227 primitive 1 69 (by decide) (by decide) s t h227
    obtain ⟨v227,hv227⟩ := adjugate_dvd 227 primitive 0 (-227) (by decide) (by decide) s t h227
    have hu : 227*((1)*u227)=1*s+(69)*t := by
      linear_combination (-1)*hu227
    have hv : 227*((1)*v227)=0*s+(-227)*t := by
      linear_combination (-1)*hv227
    refine ⟨(1)*u227,(1)*v227,?_,?_⟩ <;> linarith only [hu,hv]
end p227_c1_h51529

namespace p227_c1_h206116
def source : Quartic := ⟨-11804,25424,-454908,18238088,-8360183⟩
def primitive : Quartic := ⟨-52,112,-2004,80344,-36829⟩
def target : Quartic := ⟨-152062079,-235590588,-137310030,-35523684,-3426831⟩
theorem equivalent : Represents source 206116 ↔ Represents target 1 := by
  apply transport source target 206116 227 89 0 2 (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 908 := by
      have hs : source.eval s t = 227*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h2 := quotient_mod 2 primitive s t 454 (hprimitive.trans (by norm_num))
    obtain ⟨u2,hu2⟩ := adjugate_dvd 2 primitive 2 (-89) (by decide) (by decide) s t h2
    obtain ⟨v2,hv2⟩ := adjugate_dvd 2 primitive 0 227 (by decide) (by decide) s t h2
    have h227 := quotient_mod 227 primitive s t 4 (hprimitive.trans (by norm_num))
    obtain ⟨u227,hu227⟩ := adjugate_dvd 227 primitive 2 (-89) (by decide) (by decide) s t h227
    obtain ⟨v227,hv227⟩ := adjugate_dvd 227 primitive 0 227 (by decide) (by decide) s t h227
    have hu : 454*((1)*u2+(-113)*u227)=2*s+(-89)*t := by
      linear_combination (-227)*hu2 + (226)*hu227
    have hv : 454*((1)*v2+(-113)*v227)=0*s+(227)*t := by
      linear_combination (-227)*hv2 + (226)*hv227
    refine ⟨(1)*u2+(-113)*u227,(1)*v2+(-113)*v227,?_,?_⟩ <;> linarith only [hu,hv]
end p227_c1_h206116

namespace p232_c1_h9
def source : Quartic := ⟨289,-84448,118842,-53824,-140447⟩
def primitive : Quartic := ⟨289,-84448,118842,-53824,-140447⟩
def target : Quartic := ⟨2601,249876,-132768,22776,-17732⟩
theorem equivalent : Represents source 9 ↔ Represents target 1 := by
  apply transport source target 9 3 (-1) 0 (-1) (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 9 := by
      have hs : source.eval s t = 1*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h3 := quotient_mod 3 primitive s t 3 (hprimitive.trans (by norm_num))
    obtain ⟨u3,hu3⟩ := adjugate_dvd 3 primitive 1 (-1) (by decide) (by decide) s t h3
    obtain ⟨v3,hv3⟩ := adjugate_dvd 3 primitive 0 (-3) (by decide) (by decide) s t h3
    have hu : 3*((1)*u3)=1*s+(-1)*t := by
      linear_combination (-1)*hu3
    have hv : 3*((1)*v3)=0*s+(-3)*t := by
      linear_combination (-1)*hv3
    refine ⟨(1)*u3,(1)*v3,?_,?_⟩ <;> linarith only [hu,hv]
end p232_c1_h9

namespace p251_c2_h36
def source : Quartic := ⟨-77103,552384,1746684,4986048,-5632988⟩
def primitive : Quartic := ⟨-77103,552384,1746684,4986048,-5632988⟩
def target : Quartic := ⟨56700900,54432864,-460836,-12975696,-3114479⟩
theorem equivalent : Represents source 36 ↔ Represents target 1 := by
  apply transport source target 36 6 2 6 3 (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 36 := by
      have hs : source.eval s t = 1*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h2 := quotient_mod 2 primitive s t 18 (hprimitive.trans (by norm_num))
    obtain ⟨u2,hu2⟩ := adjugate_dvd 2 primitive 3 (-2) (by decide) (by decide) s t h2
    obtain ⟨v2,hv2⟩ := adjugate_dvd 2 primitive (-6) 6 (by decide) (by decide) s t h2
    have h3 := quotient_mod 3 primitive s t 12 (hprimitive.trans (by norm_num))
    obtain ⟨u3,hu3⟩ := adjugate_dvd 3 primitive 3 (-2) (by decide) (by decide) s t h3
    obtain ⟨v3,hv3⟩ := adjugate_dvd 3 primitive (-6) 6 (by decide) (by decide) s t h3
    have hu : 6*((1)*u2+(-1)*u3)=3*s+(-2)*t := by
      linear_combination (-3)*hu2 + (2)*hu3
    have hv : 6*((1)*v2+(-1)*v3)=-6*s+(6)*t := by
      linear_combination (-3)*hv2 + (2)*hv3
    refine ⟨(1)*u2+(-1)*u3,(1)*v2+(-1)*v3,?_,?_⟩ <;> linarith only [hu,hv]
end p251_c2_h36

namespace p251_c3_h9
def source : Quartic := ⟨-198332,1342272,1577340,1795392,-1992375⟩
def primitive : Quartic := ⟨-198332,1342272,1577340,1795392,-1992375⟩
def target : Quartic := ⟨-1784988,4026816,1577340,598464,-221375⟩
theorem equivalent : Represents source 9 ↔ Represents target 1 := by
  apply transport source target 9 3 0 0 1 (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 9 := by
      have hs : source.eval s t = 1*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h3 := quotient_mod 3 primitive s t 3 (hprimitive.trans (by norm_num))
    obtain ⟨u3,hu3⟩ := adjugate_dvd 3 primitive 1 0 (by decide) (by decide) s t h3
    obtain ⟨v3,hv3⟩ := adjugate_dvd 3 primitive 0 3 (by decide) (by decide) s t h3
    have hu : 3*((1)*u3)=1*s+(0)*t := by
      linear_combination (-1)*hu3
    have hv : 3*((1)*v3)=0*s+(3)*t := by
      linear_combination (-1)*hv3
    refine ⟨(1)*u3,(1)*v3,?_,?_⟩ <;> linarith only [hu,hv]
end p251_c3_h9

namespace p67_c3_h36
def source : Quartic := ⟨292,29328,443700,2252520,377793⟩
def primitive : Quartic := ⟨292,29328,443700,2252520,377793⟩
def target : Quartic := ⟨657,30852,-117630,35580,-1336367⟩
theorem equivalent : Represents source 36 ↔ Represents target 1 := by
  apply transport source target 36 3 (-15) 0 2 (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    have hprimitive : primitive.eval s t = 36 := by
      have hs : source.eval s t = 1*primitive.eval s t := by unfold Quartic.eval source primitive; ring
      rw [hs] at hz
      omega
    have h2 := quotient_mod 2 primitive s t 18 (hprimitive.trans (by norm_num))
    obtain ⟨u2,hu2⟩ := adjugate_dvd 2 primitive 2 15 (by decide) (by decide) s t h2
    obtain ⟨v2,hv2⟩ := adjugate_dvd 2 primitive 0 3 (by decide) (by decide) s t h2
    have h3 := quotient_mod 3 primitive s t 12 (hprimitive.trans (by norm_num))
    obtain ⟨u3,hu3⟩ := adjugate_dvd 3 primitive 2 15 (by decide) (by decide) s t h3
    obtain ⟨v3,hv3⟩ := adjugate_dvd 3 primitive 0 3 (by decide) (by decide) s t h3
    have hu : 6*((1)*u2+(-1)*u3)=2*s+(15)*t := by
      linear_combination (-3)*hu2 + (2)*hu3
    have hv : 6*((1)*v2+(-1)*v3)=0*s+(3)*t := by
      linear_combination (-3)*hv2 + (2)*hv3
    refine ⟨(1)*u2+(-1)*u3,(1)*v2+(-1)*v3,?_,?_⟩ <;> linarith only [hu,hv]
end p67_c3_h36

namespace m134_c2_h1
def source : Quartic := ⟨-1688,56144,108996,148628,-649463⟩
def primitive : Quartic := ⟨-1688,56144,108996,148628,-649463⟩
def target : Quartic := ⟨-1688,56144,108996,148628,-649463⟩
theorem equivalent : Represents source 1 ↔ Represents target 1 := by
  apply transport source target 1 1 0 0 1 (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    refine ⟨1*s+(0)*t,0*s+(1)*t,?_,?_⟩ <;> ring
end m134_c2_h1

namespace m134_c7_h1
def source : Quartic := ⟨6760,53168,-171372,-6556,-374903⟩
def primitive : Quartic := ⟨6760,53168,-171372,-6556,-374903⟩
def target : Quartic := ⟨6760,53168,-171372,-6556,-374903⟩
theorem equivalent : Represents source 1 ↔ Represents target 1 := by
  apply transport source target 1 1 0 0 1 (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    refine ⟨1*s+(0)*t,0*s+(1)*t,?_,?_⟩ <;> ring
end m134_c7_h1

namespace m251_c3_h1
def source : Quartic := ⟨-97623,-6156,-2701638,3298908,6282385⟩
def primitive : Quartic := ⟨-97623,-6156,-2701638,3298908,6282385⟩
def target : Quartic := ⟨-97623,-6156,-2701638,3298908,6282385⟩
theorem equivalent : Represents source 1 ↔ Represents target 1 := by
  apply transport source target 1 1 0 0 1 (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    refine ⟨1*s+(0)*t,0*s+(1)*t,?_,?_⟩ <;> ring
end m251_c3_h1

namespace p131_c3_h1
def source : Quartic := ⟨-53183,-292952,551148,-705104,-495068⟩
def primitive : Quartic := ⟨-53183,-292952,551148,-705104,-495068⟩
def target : Quartic := ⟨-53183,-292952,551148,-705104,-495068⟩
theorem equivalent : Represents source 1 ↔ Represents target 1 := by
  apply transport source target 1 1 0 0 1 (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    refine ⟨1*s+(0)*t,0*s+(1)*t,?_,?_⟩ <;> ring
end p131_c3_h1

namespace p202_c2_h1
def source : Quartic := ⟨-83087,20944,-452370,208192,192121⟩
def primitive : Quartic := ⟨-83087,20944,-452370,208192,192121⟩
def target : Quartic := ⟨-83087,20944,-452370,208192,192121⟩
theorem equivalent : Represents source 1 ↔ Represents target 1 := by
  apply transport source target 1 1 0 0 1 (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    refine ⟨1*s+(0)*t,0*s+(1)*t,?_,?_⟩ <;> ring
end p202_c2_h1

namespace p251_c2_h1
def source : Quartic := ⟨-77103,552384,1746684,4986048,-5632988⟩
def primitive : Quartic := ⟨-77103,552384,1746684,4986048,-5632988⟩
def target : Quartic := ⟨-77103,552384,1746684,4986048,-5632988⟩
theorem equivalent : Represents source 1 ↔ Represents target 1 := by
  apply transport source target 1 1 0 0 1 (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    refine ⟨1*s+(0)*t,0*s+(1)*t,?_,?_⟩ <;> ring
end p251_c2_h1

namespace p67_c3_h1
def source : Quartic := ⟨292,29328,443700,2252520,377793⟩
def primitive : Quartic := ⟨292,29328,443700,2252520,377793⟩
def target : Quartic := ⟨292,29328,443700,2252520,377793⟩
theorem equivalent : Represents source 1 ↔ Represents target 1 := by
  apply transport source target 1 1 0 0 1 (by norm_num)
  · intro u v
    unfold Quartic.eval source target
    ring
  · intro s t hz
    refine ⟨1*s+(0)*t,0*s+(1)*t,?_,?_⟩ <;> ring
end p67_c3_h1

end W9061577.UnitTable
