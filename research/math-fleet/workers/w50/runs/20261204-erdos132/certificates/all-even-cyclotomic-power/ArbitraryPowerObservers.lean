import CyclotomicPowerBounds
import OddOrbitRows

namespace Erdos132.ArbitraryPowerObservers

open CyclotomicPowerWitness TraceDoubling TraceInterpolation PhysicalOddSpokes OddGridAxis
open OddGridSpectrum OddOrbitPure OddOrbitRows
open scoped Classical

/-- Interpolate the three observer coefficients from actual old hits on the regular grid. -/
theorem matching_bound {ζ z : ℂ} {n e : ℕ} [NeZero n] (hz : IsPrimitiveRoot ζ n)
    (e2 : 2≤e) (cop : e.Coprime n) (nz : z≠0) (nu : ‖z‖≠1) :
    (matching (grid n) z).card≤2*e := by
  classical
  let K := circleField ζ
  let S := matching (grid n) z
  let a := 1-z*((starRingEnd ℂ) z)
  let b := (starRingEnd ℂ) z
  have an : a≠0 := by
    intro eq
    have one : z*((starRingEnd ℂ) z)=1 := (sub_eq_zero.mp eq).symm
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at one
    have v : ‖z‖^2=1 := by exact_mod_cast one
    exact nu (by nlinarith [norm_nonneg z])
  have bn : b≠0 := fun h => nz ((starRingEnd ℂ).injective (h.trans (map_zero _).symm))
  have site {v : ℂ} (hv : v∈S) : v^n=1 := (mem_grid (Nat.pos_of_ne_zero (NeZero.ne n))).mp (Finset.mem_filter.mp hv).1
  have row {x : ℂ} (hx : x∈S) : ∃y : ℂ,y^n=1 ∧ spoke a b z x=trc y := by
    obtain ⟨_,old⟩ := Finset.mem_filter.mp hx
    obtain ⟨⟨u,v⟩,off,eq⟩ := Finset.mem_image.mp old
    obtain ⟨ug,vg,_⟩ := Finset.mem_offDiag.mp off
    have up := (mem_grid (Nat.pos_of_ne_zero (NeZero.ne n))).mp ug
    have vp := (mem_grid (Nat.pos_of_ne_zero (NeZero.ne n))).mp vg
    refine ⟨u/v,by rw [div_pow,up,vp,div_one],?_⟩
    have equality := congrArg (fun d : ℝ => ((d^2:ℝ):ℂ)) eq
    change (((dist u v)^2:ℝ):ℂ)=(((dist z x)^2:ℝ):ℂ) at equality
    rw [old_squared (unit_of_root (NeZero.ne n) up) (unit_of_root (NeZero.ne n) vp),
      squared z x (unit_of_root (NeZero.ne n) (site hx))] at equality
    dsimp only [a,b,spoke]
    linear_combination equality
  by_cases few : S.card≤2
  · change S.card≤2*e
    omega
  have infield {v : ℂ} (hv : v∈S) : v∈K := root_mem hz (site hv)
  have alive {v : ℂ} (hv : v∈S) : v≠0 := nonzero_of_unit (unit_of_root (NeZero.ne n) (site hv))
  have output {x : ℂ} (hx : x∈S) : spoke a b z x∈K := by
    obtain ⟨y,h,e⟩ := row hx
    rw [e]
    have iy := root_mem hz h
    exact K.add_mem iy (K.inv_mem iy)
  obtain ⟨x,hx,y,hy,w,hw,xy,xw,yw⟩ := Finset.two_lt_card.mp (show 2<S.card by omega)
  obtain ⟨ka,kb,kc⟩ := spoke_coefficients K.toSubfield (infield hx) (infield hy) (infield hw)
    (alive hx) (alive hy) (alive hw) xy xw yw (output hx) (output hy) (output hw)
  let lift (v : {u // u∈S}) : K := ⟨v.1,infield v.2⟩
  let T := S.attach.image lift
  have inj : Function.Injective lift := fun _ _ h => Subtype.ext (congrArg Subtype.val h)
  have equal : T.card=S.card := by
    change (S.attach.image lift).card=_
    rw [Finset.card_image_of_injective _ inj,Finset.card_attach]
  change S.card≤2*e
  rw [←equal]
  apply CyclotomicPowerBounds.cyclotomic_laurent hz e2 cop (a:=⟨a,ka⟩) (b:=⟨b,kb⟩) (c:=⟨z,kc⟩)
    (fun h => an (congrArg Subtype.val h)) (fun h => nz (congrArg Subtype.val h)) T
  · intro x hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
    exact Subtype.ext (site v.2)
  · intro x hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u,hu,eq⟩ := row v.2
    exact ⟨⟨u,root_mem hz hu⟩,Subtype.ext hu,Subtype.ext (by
      change a+b*v.1+z/v.1=u+u⁻¹
      simpa only [spoke,trc,div_eq_mul_inv] using eq)⟩

#print axioms matching_bound

end Erdos132.ArbitraryPowerObservers
