module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Ring.Parity

@[expose] public section
namespace A154258.ShiftDifference

private theorem self_le_sq {x : Nat} (hx : 0 < x) : x ≤ x^2 := by
  rw [pow_two]
  simpa using Nat.mul_le_mul_left x (show 1 ≤ x by omega)

/-- Strict near-collision of two different square levels. The nonzero
difference must be a single Fibonacci value, with the specified orientation. -/
theorem near_large (i s u v : Nat) (hi : 1 ≤ i)
    (hs : 2 ≤ s) (_hu : 2 ≤ u) (hv : 2 ≤ v) (hut : u < i+6)
    (h1 : Nat.fib s + Nat.fib (i+6)^2 <
      Nat.fib v + Nat.fib u^2 + Nat.fib (i+2))
    (h2 : Nat.fib v + Nat.fib u^2 <
      Nat.fib s + Nat.fib (i+6)^2 + Nat.fib (i+2)) :
    Nat.fib s + Nat.fib (i+6)^2 = Nat.fib v + Nat.fib u^2 ∨
    Nat.fib s + Nat.fib (i+6)^2 = Nat.fib v + Nat.fib u^2 + Nat.fib s := by
  let a := Nat.fib (i+5)
  let b := Nat.fib (i+6)
  let c := Nat.fib (i+4)
  let d := Nat.fib (i+3)
  let e := Nat.fib (i+2)
  let f := Nat.fib (i+1)
  have hb : b=c+a := Nat.fib_add_two
  have ha : a=d+c := Nat.fib_add_two
  have hc : c=e+d := Nat.fib_add_two
  have hd : d=f+e := Nat.fib_add_two
  have hpa : 0<a := Nat.fib_pos.mpr (by omega)
  have hpc : 0<c := Nat.fib_pos.mpr (by omega)
  have hpd : 0<d := Nat.fib_pos.mpr (by omega)
  have hpe : 0<e := Nat.fib_pos.mpr (by omega)
  have hpf : 0<f := Nat.fib_pos.mpr (by omega)
  have hps : 0<Nat.fib s := Nat.fib_pos.mpr (by omega)
  have heae : e ≤ a*e := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left e (show 1 ≤ a by omega)
  have hecf : e ≤ c*f := by
    have h : c ≤ c*f := by
      simpa using Nat.mul_le_mul_left c (show 1 ≤ f by omega)
    omega
  have hed2 : e ≤ d^2 := by
    have h := self_le_sq hpd
    omega
  have hea2 : e ≤ a^2 := by
    have h := self_le_sq hpa
    omega
  have hecd : e ≤ e*(c+d) := by
    simpa using Nat.mul_le_mul_left e (show 1 ≤ c+d by omega)
  have gapcd : c^2 = d^2+e*(c+d) := by rw [hc]; ring
  have h11 : Nat.fib (2*i+11)=b^2+a^2 := by
    rw [show 2*i+11=2*(i+5)+1 by omega]
    exact Nat.fib_two_mul_add_one (i+5)
  have h10 : Nat.fib (2*i+10)=a*(2*c+a) := by
    rw [show 2*i+10=2*(i+4)+2 by omega]
    exact Nat.fib_two_mul_add_two (i+4)
  have h9 : Nat.fib (2*i+9)=a^2+c^2 := by
    rw [show 2*i+9=2*(i+4)+1 by omega]
    exact Nat.fib_two_mul_add_one (i+4)
  have h8 : Nat.fib (2*i+8)=c*(2*d+c) := by
    rw [show 2*i+8=2*(i+3)+2 by omega]
    exact Nat.fib_two_mul_add_two (i+3)
  have h7 : Nat.fib (2*i+7)=c^2+d^2 := by
    rw [show 2*i+7=2*(i+3)+1 by omega]
    exact Nat.fib_two_mul_add_one (i+3)
  have h12 : Nat.fib (2*i+12)=Nat.fib (2*i+10)+Nat.fib (2*i+11) := by
    have hh : Nat.fib (2*i+10+2)=Nat.fib (2*i+10)+Nat.fib (2*i+10+1) :=
      Nat.fib_add_two
    rw [show 2*i+10+2=2*i+12 by omega,show 2*i+10+1=2*i+11 by omega] at hh
    exact hh
  have b10 : b^2=Nat.fib (2*i+10)+c^2 := by rw [h10,hb]; ring
  have a8 : a^2=Nat.fib (2*i+8)+d^2 := by rw [h8,ha]; ring
  have g1 : b^2=a^2+Nat.fib (2*i+9)+a*e := by rw [h9,hb,ha,hc]; ring
  have g2 : a^2=c^2+Nat.fib (2*i+7)+c*f := by rw [h7,ha,hc,hd]; ring
  have g3 : Nat.fib (2*i+10)=2*a^2+a*e := by rw [h10,ha,hc]; ring
  have up : Nat.fib u^2 ≤ a^2 :=
    Nat.pow_le_pow_left (Nat.fib_mono (by omega : u≤i+5)) 2
  change Nat.fib s+b^2 < Nat.fib v+Nat.fib u^2+e at h1
  change Nat.fib v+Nat.fib u^2 < Nat.fib s+b^2+e at h2
  have hsv : s<v := by
    by_contra! h
    have m := Nat.fib_mono h
    omega
  have vmax : v≤2*i+12 := by
    by_contra! h
    obtain ⟨j,hj⟩ : ∃ j, v=j+2 := ⟨v-2,by omega⟩
    have hv' : Nat.fib v=Nat.fib j+Nat.fib (j+1) := by rw [hj,Nat.fib_add_two]
    have m1 := Nat.fib_mono (show s≤j+1 by omega)
    have m2 := Nat.fib_mono (show 2*i+11≤j by omega)
    omega
  have vmin : 2*i+10≤v := by
    by_contra! h
    have m := Nat.fib_mono (show v≤2*i+9 by omega)
    omega
  have square_close (hc1 : c^2<Nat.fib u^2+e)
      (hc2 : Nat.fib u^2<c^2+e) : u=i+4 := by
    by_cases hl : u<i+4
    · have m : Nat.fib u^2≤d^2 :=
        Nat.pow_le_pow_left (Nat.fib_mono (by omega : u≤i+3)) 2
      omega
    · by_cases hg : i+4<u
      · have m : a^2≤Nat.fib u^2 :=
          Nat.pow_le_pow_left (Nat.fib_mono (by omega : i+5≤u)) 2
        omega
      · omega
  by_cases hV : v=2*i+12
  · rw [hV] at h1 h2
    have smin : 2*i+11≤s := by
      by_contra! hh
      have m := Nat.fib_mono (show s≤2*i+10 by omega)
      omega
    have sE : s=2*i+11 := by omega
    rw [sE] at h1 h2
    have uE := square_close (by omega) (by omega)
    left
    rw [sE,hV,uE]
    change Nat.fib (2*i+11)+b^2=Nat.fib (2*i+12)+c^2
    omega
  by_cases hW : v=2*i+11
  · rw [hW] at h1 h2
    have low : Nat.fib (2*i+8)<Nat.fib s := by omega
    have high : Nat.fib s<Nat.fib (2*i+10) := by omega
    have lo : 2*i+9≤s := by
      by_contra! hh
      exact (not_lt_of_ge (Nat.fib_mono (by omega : s≤2*i+8))) low
    have hi' : s≤2*i+9 := by
      by_contra! hh
      exact (not_lt_of_ge (Nat.fib_mono (by omega : 2*i+10≤s))) high
    have sE : s=2*i+9 := by omega
    rw [sE] at h1 h2
    have uE := square_close (by omega) (by omega)
    left
    rw [sE,hW,uE]
    change Nat.fib (2*i+9)+b^2=Nat.fib (2*i+11)+c^2
    omega
  have hZ : v=2*i+10 := by omega
  rw [hZ] at h1 h2
  by_cases huE : u=i+4
  · right
    rw [hZ,huE]
    change Nat.fib s+b^2=Nat.fib (2*i+10)+c^2+Nat.fib s
    omega
  have uE : u=i+5 := by
    by_contra hh
    have m : Nat.fib u^2≤d^2 :=
      Nat.pow_le_pow_left (Nat.fib_mono (by omega : u≤i+3)) 2
    omega
  rw [uE] at h1 h2
  change Nat.fib s+b^2<Nat.fib (2*i+10)+a^2+e at h1
  change Nat.fib (2*i+10)+a^2<Nat.fib s+b^2+e at h2
  have low : Nat.fib (2*i+7)<Nat.fib s := by omega
  have high : Nat.fib s<Nat.fib (2*i+8) := by omega
  by_cases ss : s≤2*i+7
  · exact False.elim ((not_lt_of_ge (Nat.fib_mono ss)) low)
  · exact False.elim ((not_lt_of_ge (Nat.fib_mono (by omega : 2*i+8≤s))) high)

def shift (s t : Nat) : Nat := Nat.fib s + Nat.fib t^2

def Eligible (s t : Nat) : Prop :=
  2≤s ∧ 2≤t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t))

def Gap (d x y : Nat) : Prop := x+d=y ∨ y+d=x

def InRect (K s t : Nat) : Prop := Eligible s t ∧ s≤2*K ∧ t≤K

private theorem gap_symm {d x y : Nat} (h : Gap d x y) : Gap d y x :=
  Or.symm h

private theorem linear_cap (K H x y : Nat) (hK : 6≤K)
    (hH : H<Nat.fib (K-3)) (hy : 2≤y) (hxy : x<y)
    (hg : Nat.fib y≤Nat.fib x+Nat.fib K^2+H) : y≤2*K := by
  have hf : Nat.fib (2*K-1)=Nat.fib K^2+Nat.fib (K-1)^2 := by
    obtain ⟨j,hj⟩ : ∃ j, K=j+1 := ⟨K-1,by omega⟩
    have hh := Nat.fib_two_mul_add_one j
    rw [show 2*j+1=2*K-1 by omega,show j+1=K by omega,show j=K-1 by omega] at hh
    exact hh
  have hpos : 0<Nat.fib (K-1) := Nat.fib_pos.mpr (by omega)
  have hm := Nat.fib_mono (show K-3≤K-1 by omega)
  have hsq := self_le_sq hpos
  by_contra! h
  obtain ⟨j,hj⟩ : ∃ j, y=j+2 := ⟨y-2,by omega⟩
  have hy' : Nat.fib y=Nat.fib j+Nat.fib (j+1) := by rw [hj,Nat.fib_add_two]
  have m1 := Nat.fib_mono (show x≤j+1 by omega)
  have m2 := Nat.fib_mono (show 2*K-1≤j by omega)
  omega

private theorem odd_two : Odd (Nat.fib 2) := Nat.odd_iff.mpr (by decide)

private theorem rectangle_small (K H d s t b u : Nat)
    (hK : 6≤K) (hH : H<Nat.fib (K-3)) (hdH : d≤H)
    (hs : Eligible s t) (hb : Eligible b u) (ht : t≤K) (hu : u≤K)
    (hg : Gap d (shift s t) (shift b u)) :
    ∃ x y z w, InRect K x y ∧ InRect K z w ∧ Gap d (shift x y) (shift z w) := by
  by_cases hsb : s=b
  · subst b
    refine ⟨2,t,2,u,⟨⟨by decide,hs.2.1,Or.inl odd_two⟩,by omega,ht⟩,
      ⟨⟨by decide,hb.2.1,Or.inl odd_two⟩,by omega,hu⟩,?_⟩
    unfold Gap shift at *
    rcases hg with h|h
    · left; omega
    · right; omega
  have mt : Nat.fib t^2≤Nat.fib K^2 :=
    Nat.pow_le_pow_left (Nat.fib_mono ht) 2
  have mu : Nat.fib u^2≤Nat.fib K^2 :=
    Nat.pow_le_pow_left (Nat.fib_mono hu) 2
  have hlin1 : Nat.fib s≤Nat.fib b+Nat.fib K^2+H := by
    unfold Gap shift at hg
    rcases hg with h|h <;> omega
  have hlin2 : Nat.fib b≤Nat.fib s+Nat.fib K^2+H := by
    unfold Gap shift at hg
    rcases hg with h|h <;> omega
  have caps : s≤2*K ∧ b≤2*K := by
    rcases lt_or_gt_of_ne hsb with h|h
    · have hbc := linear_cap K H s b hK hH hb.1 h hlin2
      omega
    · have hsc := linear_cap K H b s hK hH hs.1 h hlin1
      omega
  exact ⟨s,t,b,u,⟨hs,caps.1,ht⟩,⟨hb,caps.2,hu⟩,hg⟩

private theorem reduce_large (K H d s t b u : Nat)
    (hK : 6≤K) (hH : H<Nat.fib (K-3)) (hd : 0<d) (hdH : d≤H)
    (hs : Eligible s t) (hb : Eligible b u) (ht : K<t) (hut : u<t)
    (hg : Gap d (shift s t) (shift b u)) :
    ∃ x y z w, InRect K x y ∧ InRect K z w ∧ Gap d (shift x y) (shift z w) := by
  obtain ⟨i,hi⟩ : ∃ i, t=i+6 := ⟨t-6,by omega⟩
  subst t
  have hsmall : H<Nat.fib (i+2) :=
    lt_of_lt_of_le hH (Nat.fib_mono (by omega : K-3≤i+2))
  have h1 : Nat.fib s+Nat.fib (i+6)^2<Nat.fib b+Nat.fib u^2+Nat.fib (i+2) := by
    unfold Gap shift at hg
    rcases hg with h|h <;> omega
  have h2 : Nat.fib b+Nat.fib u^2<Nat.fib s+Nat.fib (i+6)^2+Nat.fib (i+2) := by
    unfold Gap shift at hg
    rcases hg with h|h <;> omega
  have hnear := near_large i s u b (by omega) hs.1 hb.2.1 hb.1 hut h1 h2
  have hdf : d=Nat.fib s := by
    unfold Gap shift at hg
    rcases hg with h|h <;> rcases hnear with hn|hn <;> omega
  have hslo := hs.1
  apply rectangle_small K H d (s+1) 2 (s+2) 2 hK hH hdH
  · exact ⟨by omega,by decide,Or.inr odd_two⟩
  · exact ⟨by omega,by decide,Or.inr odd_two⟩
  · omega
  · omega
  · unfold Gap shift
    left
    have hh : Nat.fib (s+2)=Nat.fib s+Nat.fib (s+1) := Nat.fib_add_two
    omega

/-- All positive bounded eligible differences have representatives in the
rectangle, irrespective of the size of the original Fibonacci indices. -/
theorem finite_reduction (K H d s t b u : Nat)
    (hK : 6≤K) (hH : H<Nat.fib (K-3)) (hd : 0<d) (hdH : d≤H)
    (hs : Eligible s t) (hb : Eligible b u)
    (hg : Gap d (shift s t) (shift b u)) :
    ∃ x y z w, InRect K x y ∧ InRect K z w ∧ Gap d (shift x y) (shift z w) := by
  by_cases htu : t=u
  · subst u
    apply rectangle_small K H d s 2 b 2 hK hH hdH
    · exact ⟨hs.1,by decide,Or.inr odd_two⟩
    · exact ⟨hb.1,by decide,Or.inr odd_two⟩
    · omega
    · omega
    · unfold Gap shift at *
      rcases hg with h|h
      · left; omega
      · right; omega
  by_cases ht : t≤K
  · by_cases hu : u≤K
    · exact rectangle_small K H d s t b u hK hH hdH hs hb ht hu hg
    · exact reduce_large K H d b u s t hK hH hd hdH hb hs (by omega) (by omega) (gap_symm hg)
  · rcases lt_or_gt_of_ne htu with h|h
    · exact reduce_large K H d b u s t hK hH hd hdH hb hs (by omega) h (gap_symm hg)
    · exact reduce_large K H d s t b u hK hH hd hdH hs hb (by omega) h hg

/-- A finite obstruction at a distance prohibits a shared prime (indeed any
shared additive summand) at that distance, for all inputs. -/
theorem no_shared_summand (K H d n p s t b u : Nat)
    (hK : 6≤K) (hH : H<Nat.fib (K-3)) (hd : 0<d) (hdH : d≤H)
    (hnone : ∀ x y z w, InRect K x y → InRect K z w →
      ¬ Gap d (shift x y) (shift z w))
    (hs : Eligible s t) (hb : Eligible b u)
    (h1 : p+shift s t=n) (h2 : p+shift b u=n+d) : False := by
  have hg : Gap d (shift s t) (shift b u) := Or.inl (by omega)
  obtain ⟨x,y,z,w,hx,hz,hgap⟩ :=
    finite_reduction K H d s t b u hK hH hd hdH hs hb hg
  exact hnone x y z w hx hz hgap

end A154258.ShiftDifference
#print axioms A154258.ShiftDifference.near_large
#print axioms A154258.ShiftDifference.finite_reduction
#print axioms A154258.ShiftDifference.no_shared_summand
