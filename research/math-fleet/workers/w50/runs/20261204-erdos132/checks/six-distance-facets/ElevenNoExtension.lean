import RegularEndpointBoundary
import CircleFibers
import Mathlib.Tactic

namespace Erdos132.EvenDiameterTwelve

open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.EndpointDeletions (regularImage complexChart complexChart_dist)
open Erdos132.RegularDeletion (powerFibre)

theorem eleventh_root_chord {z : ℂ} (period : z^11=1) (unit : ‖z‖=1) (chord : ‖z-1‖=1) : False := by
  have normData (t : ℂ) (h : ‖t‖=1) : t.re^2+t.im^2=1 := by
    have b:=congrArg (fun u : ℝ=>u^2) h
    change ‖t‖^2=(1:ℝ)^2 at b
    rw [Complex.sq_norm,Complex.normSq_apply] at b
    nlinarith only [b]
  have radial:=normData z unit
  have translated:=normData (z-1) chord
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero] at translated
  have real : 2*z.re=1 := by nlinarith only [radial,translated]
  have reProd:=congrArg (fun t : ℝ=>t*z.re) real
  have imProd:=congrArg (fun t : ℝ=>t*z.im) real
  have eq : z^2-z+1=0 := by
    apply Complex.ext
    · simp only [pow_two,Complex.mul_re,Complex.sub_re,Complex.add_re,Complex.one_re,Complex.zero_re]
      nlinarith only [radial,real,reProd]
    · simp only [pow_two,Complex.mul_im,Complex.sub_im,Complex.add_im,Complex.one_im,Complex.zero_im]
      nlinarith only [imProd]
  have cube : z^3= -1 := by linear_combination (z+1)*eq
  have fixed : (z^3)^11=(z^11)^3 := by rw [←pow_mul,←pow_mul];rfl
  rw [cube,period] at fixed
  norm_num at fixed

private theorem fiber_bound (S : Finset ℂ) (P : Finset ℝ) (o x : ℂ) (R : ℝ)
    (off : o≠x) (circle : ∀p∈S,dist p o=R) (palette : ∀p∈S,dist p x∈P) :
    S.card≤P.card*2 := by
  classical
  have maps : (S : Set ℂ).MapsTo (fun p=>dist p x) P := palette
  calc
    S.card=∑ d∈P,(S.filter (fun p=>dist p x=d)).card := card_eq_sum_card_fiberwise maps
    _≤∑ _d∈P,(2:Nat) := sum_le_sum (fun d _=>Erdos132.CircleFibers.circle_fiber_le_two S off circle d)
    _=_ := by simp

private theorem edge {A : Finset Plane} {p q : Plane} (a : p∈A) (b : q∈A) (ne : p≠q) :
    dist p q∈spectrum A := mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨a,b,ne⟩,rfl⟩

/-- A regular eleven-gon admits no new site in the same five-distance budget,
including a site at its circumcenter. -/
theorem eleven_no_extension (H : Finset Plane) (size : H.card=11) (regular : regularImage 11 H)
    (q : Plane) (fresh : q∉H) (few : (spectrum (insert q H)).card≤5) : False := by
  classical
  obtain ⟨c,w,shape⟩:=regular
  let Z:=H.map complexChart
  let P:=spectrum (insert q H)
  have count : Z.card=11 := by simp [Z,size]
  obtain ⟨a,member⟩:=card_pos.mp (show 0<Z.card by omega)
  let R:=dist a c
  have power (z : ℂ) (mem : z∈Z) : (z-c)^11=w := by
    have h : z∈powerFibre 11 c w := shape ▸ mem
    exact h
  have circle (z : ℂ) (mem : z∈Z) : dist z c=R := by
    change dist z c=dist a c
    rw [dist_eq_norm,dist_eq_norm]
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 11≠0)).mp
    simpa only [Complex.norm_pow] using congrArg norm ((power z mem).trans (power a member).symm)
  have radius : R≠0 := by
    intro zero
    have sub : Z⊆{c} := by
      intro z hz
      exact mem_singleton.mpr (dist_eq_zero.mp ((circle z hz).trans zero))
    have small:=card_le_card sub
    rw [card_singleton,count] at small
    omega
  have freshC : complexChart q∉Z := by
    intro mem
    obtain ⟨p,hp,eq⟩:=mem_map.mp mem
    exact fresh (complexChart.injective eq ▸ hp)
  have newLinks (z : ℂ) (hz : z∈Z) : dist z (complexChart q)∈P := by
    obtain ⟨p,hp,rfl⟩:=mem_map.mp hz
    rw [complexChart_dist]
    exact edge (mem_insert_of_mem hp) (mem_insert_self _ _) (fun eq=>fresh (eq ▸ hp))
  by_cases off : c≠complexChart q
  · have impossible:=fiber_bound Z P c (complexChart q) R off circle newLinks
    change P.card≤5 at few
    omega
  · have same : complexChart q=c := (not_ne_iff.mp off).symm
    have centerSeen : R∈P := by
      have seen:=newLinks a member
      rw [same] at seen
      exact seen
    have aApart : c≠a := fun eq=>radius (dist_eq_zero.mpr eq.symm)
    let T:=Z.erase a
    have oldLinks (z : ℂ) (hz : z∈T) : dist z a∈P.erase R := by
      obtain ⟨za,zMem⟩:=mem_erase.mp hz
      refine mem_erase.mpr ⟨?_,?_⟩
      · intro equal
        let u:=z-c
        let v:=a-c
        have vn : v≠0 := sub_ne_zero.mpr aApart.symm
        have nz : ‖v‖≠0 := norm_ne_zero_iff.mpr vn
        have uv : ‖u‖=‖v‖ := circle z zMem
        have normChord : ‖u-v‖=‖v‖ := by
          have diff : u-v=z-a := by dsimp [u,v];ring
          rw [diff]
          exact equal
        let t:=u/v
        have period : t^11=1 := by
          change (u/v)^11=1
          rw [div_pow,show u^11=v^11 from (power z zMem).trans (power a member).symm,div_self (pow_ne_zero _ vn)]
        have unit : ‖t‖=1 := by rw [show t=u/v from rfl,norm_div,uv,div_self nz]
        have one : ‖t-1‖=1 := by
          have d : t-1=(u-v)/v := by dsimp [t];field_simp
          rw [d,norm_div,normChord,div_self nz]
        exact eleventh_root_chord period unit one
      · obtain ⟨p,hp,pm⟩:=mem_map.mp zMem
        obtain ⟨b,hb,bm⟩:=mem_map.mp member
        rw [←pm,←bm,complexChart_dist]
        exact edge (mem_insert_of_mem hp) (mem_insert_of_mem hb) (fun eq=>za (pm.symm.trans ((congrArg complexChart eq).trans bm)))
    have enough:=fiber_bound T (P.erase R) c a R aApart (fun z mem=>circle z (mem_of_mem_erase mem)) oldLinks
    have tsize : T.card=10 := by rw [show T=Z.erase a from rfl,card_erase_of_mem member,count]
    have erased:=card_erase_of_mem centerSeen
    change P.card≤5 at few
    omega

end Erdos132.EvenDiameterTwelve
#print axioms Erdos132.EvenDiameterTwelve.eleventh_root_chord
#print axioms Erdos132.EvenDiameterTwelve.eleven_no_extension
