prelude
import Arc123Arithmetic
import TwoLiftSmallWindow
import Init.Data.Fin.Lemmas

namespace Erdos39.StationaryGeometry
open Arc123Arithmetic
open TwoLiftGap

/-- Subtracting the center's multiple of the modulus gives an ordinary
signed derivative of magnitude below 721 million on every certified site. -/
private theorem centered_step {j : Nat} (hj : j<4) {i : Int}
    (hl : (site j).center+(site j).low ≤ i) (hh : i ≤ (site j).center+(site j).high) :
    let d := 8*i+5-1550000000000038*(site j).k;
    -721000000<d ∧ d<721000000 := by
  have table : ∀ v : Fin 4,
      -721000000 < 8*((site v.val).center+(site v.val).low)+5-1550000000000038*(site v.val).k ∧
      8*((site v.val).center+(site v.val).high)+5-1550000000000038*(site v.val).k < 721000000 := by decide
  obtain ⟨h₁,h₂⟩ := table ⟨j,hj⟩
  dsimp only at h₁ h₂
  dsimp
  omega

private theorem step_congr (u i : Int) :
    (low p u (i+1)-low p u i)%(2*(p:Int))=(8*i+5)%(2*(p:Int)) := by
  unfold low
  rw [Int.emod_sub_emod, Int.sub_emod_emod]
  congr 1
  simp only [polynomial, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

/-- Two eligible neighboring ranks in a stationary window cannot have a
wrapped decrement. The centered signed polynomial derivative is exact. -/
theorem adjacent {j : Nat} (hj : j<4) {i u : Int}
    (hl : (site j).center+(site j).low ≤ i) (hh : i ≤ (site j).center+(site j).high)
    (ha : low p u i < (c:Int)) (hb : low p u (i+1)<(c:Int)) :
    low p u (i+1)-low p u i = 8*i+5-1550000000000038*(site j).k := by
  let z := low p u (i+1)-low p u i
  let d := 8*i+5-1550000000000038*(site j).k
  have hq : (z-d)%1550000000000038=0 := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    calc
      z%1550000000000038 = (8*i+5)%1550000000000038 := step_congr _ _
      _ = d%1550000000000038 := by
        dsimp [d]
        rw [Int.sub_emod,Int.mul_emod_right,Int.sub_zero,Int.emod_emod]
  obtain ⟨t,ht⟩ := Int.dvd_of_emod_eq_zero hq
  have h₁ := Int.emod_nonneg (polynomial i-u) (by decide : (2*(p:Int))≠0)
  have h₂ := Int.emod_nonneg (polynomial (i+1)-u) (by decide : (2*(p:Int))≠0)
  change 0≤low p u i at h₁
  change 0≤low p u (i+1) at h₂
  have hs := centered_step hj hl hh
  change -721000000<d ∧ d<721000000 at hs
  change low p u i < 376000000000000 at ha
  change low p u (i+1) < 376000000000000 at hb
  change z=d
  have hz : -376000000000000 < z ∧ z < 376000000000000 := by dsimp [z]; omega
  omega

/-- All ordered physical pairs in an eligible stationary site have mark
difference in the interval from the previous band's diameter to the dyadic width. -/
theorem gap_bounds {j : Nat} (hj : j<4) {i r u : Int}
    (hl : (site j).center+(site j).low ≤ i)
    (hh : r ≤ (site j).center+(site j).high)
    (hir : i<r) (ha : low p u i < (c:Int)) (hb : low p u r < (c:Int)) :
    (old:Int)<mark c p u r-mark c p u i ∧
    mark c p u r-mark c p u i < (2:Int)^(72+j) := by
  have hf := (four_sites j hj).2.2.2.2.1
  have ht := TwoLiftSmallWindow.span_bound (by decide : (0:Int)<p) (by decide : (0:Int)≤c) hl hh hb
  have hs : (site j).center+(site j).high-((site j).center+(site j).low)=
      (site j).high-(site j).low := by omega
  rw [hs] at ht
  refine ⟨?_,by omega⟩
  by_cases hnear : r=i+1
  · subst r
    have he := adjacent hj hl (by omega) ha hb
    have hd := centered_step hj hl (by omega)
    change -721000000<_ ∧ _<721000000 at hd
    unfold mark
    change 322000000000000 < 376000000000000*(i+1)+_-(376000000000000*i+_)
    omega
  · have hn := Int.emod_nonneg (polynomial r-u) (by decide : (2*(p:Int))≠0)
    change 0≤low p u r at hn
    change low p u i < 376000000000000 at ha
    unfold mark
    change 322000000000000 < 376000000000000*r+_-(376000000000000*i+_)
    omega

end Erdos39.StationaryGeometry
