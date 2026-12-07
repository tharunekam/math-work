import CyclotomicTripling
import OddOrbitRows

namespace Erdos132.EvenPrimaryObservers

open CyclotomicPowerWitness TraceDoubling TraceInterpolation PhysicalOddSpokes OddGridAxis
open OddGridSpectrum OddOrbitPure OddOrbitRows
open scoped Classical

/-- Recover all three arbitrary complex observer coefficients from three
actual old chord hits, then apply the sextic in the physical subfield. -/
theorem six {ζ z : ℂ} (hz : IsPrimitiveRoot ζ 14) (nz : z≠0) (nu : ‖z‖≠1) :
    (matching (grid 14) z).card≤6 := by
  classical
  let K := circleField ζ
  let S := matching (grid 14) z
  let a := 1-z*((starRingEnd ℂ) z)
  let b := (starRingEnd ℂ) z
  have an : a≠0 := by
    intro eq
    have one : z*((starRingEnd ℂ) z)=1 := (sub_eq_zero.mp eq).symm
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at one
    have v : ‖z‖^2=1 := by exact_mod_cast one
    exact nu (by nlinarith [norm_nonneg z])
  have bn : b≠0 := fun h => nz ((starRingEnd ℂ).injective (h.trans (map_zero _).symm))
  have site {v : ℂ} (hv : v∈S) : v^14=1 := (mem_grid (by decide : 0<14)).mp (Finset.mem_filter.mp hv).1
  have row {x : ℂ} (hx : x∈S) : ∃y : ℂ,y^14=1 ∧ spoke a b z x=trc y := by
    obtain ⟨_,old⟩ := Finset.mem_filter.mp hx
    obtain ⟨⟨u,v⟩,off,eq⟩ := Finset.mem_image.mp old
    obtain ⟨ug,vg,_⟩ := Finset.mem_offDiag.mp off
    have up := (mem_grid (by decide : 0<14)).mp ug
    have vp := (mem_grid (by decide : 0<14)).mp vg
    refine ⟨u/v,by rw [div_pow,up,vp,div_one],?_⟩
    have equality := congrArg (fun d : ℝ => ((d^2:ℝ):ℂ)) eq
    change (((dist u v)^2:ℝ):ℂ)=(((dist z x)^2:ℝ):ℂ) at equality
    rw [old_squared (unit_of_root (by decide : 14≠0) up) (unit_of_root (by decide : 14≠0) vp),
      squared z x (unit_of_root (by decide : 14≠0) (site hx))] at equality
    dsimp only [a,b,spoke]
    linear_combination equality
  by_cases few : S.card≤2
  · change S.card≤6
    omega
  have infield {v : ℂ} (hv : v∈S) : v∈K := root_mem hz (site hv)
  have alive {v : ℂ} (hv : v∈S) : v≠0 := nonzero_of_unit (unit_of_root (by decide : 14≠0) (site hv))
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
  change S.card≤6
  rw [←equal]
  apply fourteen_old_hits hz (a:=⟨a,ka⟩) (b:=⟨b,kb⟩) (c:=⟨z,kc⟩)
    (fun h => an (congrArg Subtype.val h)) (fun h => bn (congrArg Subtype.val h)) T
  · intro x hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
    exact Subtype.ext (site v.2)
  · intro x hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u,hu,eq⟩ := row v.2
    exact ⟨⟨u,root_mem hz hu⟩,Subtype.ext hu,Subtype.ext (by
      change a+b*v.1+z*(v.1)⁻¹=u+u⁻¹
      simpa only [spoke,trc,div_eq_mul_inv] using eq)⟩

theorem chords_seven {ζ : ℂ} (hz : IsPrimitiveRoot ζ 14) : 7≤(chords (grid 14)).card := by
  classical
  let G := grid 14
  let B := G.erase 1
  have one : (1:ℂ)∈G := (mem_grid (by decide : 0<14)).mpr (one_pow 14)
  have g : G.card=14 := hz.card_nthRootsFinset
  have b : B.card=13 := by rw [show B=G.erase 1 from rfl,Finset.card_erase_of_mem one,g]
  let P := B.image (dist (1:ℂ))
  have row (d : ℝ) (_ : d∈P) : (B.filter (fun x => dist (1:ℂ) x=d)).card≤2 := by
    have sub : B.filter (fun x => dist (1:ℂ) x=d) ⊆
        G.filter (fun x => sqd 1 x=((d^2:ℝ):ℂ)) := by
      intro x hx
      obtain ⟨h,e⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase h,by simp [sqd,e]⟩
    exact (Finset.card_le_card sub).trans (two_neighbors (by decide : 0<14) one_ne_zero _)
  have co : B.card≤2*P.card := calc
    B.card = ∑ d∈P,(B.filter (fun x => dist (1:ℂ) x=d)).card := Finset.card_eq_sum_card_image _ _
    _ ≤ ∑ _d∈P,(2:ℕ) := Finset.sum_le_sum row
    _ = _ := by simp [Nat.mul_comm]
  have sub : P⊆chords G := by
    intro d hd
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_image.mpr ⟨(1,u),Finset.mem_offDiag.mpr
      ⟨one,Finset.mem_of_mem_erase hu,Ne.symm (Finset.mem_erase.mp hu).1⟩,rfl⟩
  have final := Finset.card_le_card sub
  change 7≤(chords G).card
  omega

theorem signed_of_repeat {x y z : ℂ} (hx : x^14=1) (hy : y^14=1)
    (ne : x≠y) (same : dist z x=dist z y) :
    ∃ρ∈grid 28,∃b : ℝ,z=ρ*(b:ℂ) := by
  have ux := unit_of_root (by decide : 14≠0) hx
  have uy := unit_of_root (by decide : 14≠0) hy
  have xn := nonzero_of_unit ux
  have yn := nonzero_of_unit uy
  have sq := congrArg (fun d : ℝ => ((d^2:ℝ):ℂ)) same
  change (((dist z x)^2:ℝ):ℂ)=(((dist z y)^2:ℝ):ℂ) at sq
  rw [squared z x ux,squared z y uy] at sq
  have fact : ((starRingEnd ℂ) z*x*y-z)*(x-y)=0 := by
    let B := (starRingEnd ℂ) z
    have row : B*x+z/x=B*y+z/y := by dsimp [B];linear_combination -sq
    have scaled := congrArg (fun t : ℂ => t*x*y) row
    change (B*x+z/x)*x*y=(B*y+z/y)*x*y at scaled
    have lhs : (B*x+z/x)*x*y=(B*x^2+z)*y := by field_simp [xn] <;> ring
    have rhs : (B*y+z/y)*x*y=(B*y^2+z)*x := by field_simp [yn] <;> ring
    rw [lhs,rhs] at scaled
    change (B*x*y-z)*(x-y)=0
    linear_combination scaled
  have center := sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right (sub_ne_zero.mpr ne))
  obtain ⟨ρ,half⟩ := IsAlgClosed.exists_pow_nat_eq (x*y) (by decide : 0<2)
  have root : ρ^28=1 := by rw [show 28=2*14 by decide,pow_mul,half,mul_pow,hx,hy,one_mul]
  have ur := unit_of_root (by decide : 28≠0) root
  have rn := nonzero_of_unit ur
  have scalar : z/ρ=(starRingEnd ℂ) z*ρ := by
    apply (div_eq_iff rn).mpr
    calc
      z = (starRingEnd ℂ) z*(x*y) := by rw [←mul_assoc];exact center.symm
      _ = _ := by rw [←half];ring
  have fixed : (starRingEnd ℂ) (z/ρ)=z/ρ := by rw [map_div₀,conj_unit ur,div_inv_eq_mul,scalar]
  have imag := congrArg Complex.im fixed
  change -(z/ρ).im=(z/ρ).im at imag
  have repr : (((z/ρ).re:ℝ):ℂ)=z/ρ := by
    apply Complex.ext
    · rfl
    · change 0=(z/ρ).im
      linarith
  refine ⟨ρ,(mem_grid (by decide : 0<28)).mpr root,(z/ρ).re,?_⟩
  rw [repr]
  field_simp [rn]

theorem axes {ζ : ℂ} (hz : IsPrimitiveRoot ζ 14) {A : Finset ℂ}
    (core : grid 14⊆A) (cap : (chords A).card≤14) {z : ℂ} (za : z∈A)
    (nz : z≠0) (out : z∉grid 14) : ∃ρ∈grid 28,∃b : ℝ,z=ρ*(b:ℂ) := by
  classical
  let G := grid 14
  let P := G.image (dist z)
  by_contra absent
  have inj : Set.InjOn (dist z) (↑G : Set ℂ) := by
    intro u hu v hv same
    by_contra ne
    exact absent (signed_of_repeat ((mem_grid (by decide : 0<14)).mp hu)
      ((mem_grid (by decide : 0<14)).mp hv) ne same)
  have ps : P.card=14 := by rw [show P=G.image (dist z) from rfl,Finset.card_image_of_injOn inj];exact hz.card_nthRootsFinset
  have pA : P⊆chords A := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_image.mpr ⟨(z,x),Finset.mem_offDiag.mpr ⟨za,core hx,fun e => out (e.symm ▸ hx)⟩,rfl⟩
  have e := Finset.eq_of_subset_of_card_le pA (by omega)
  have old : chords G⊆P := by
    rw [e]
    intro d hd
    obtain ⟨⟨x,y⟩,h,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨xg,yg,xy⟩ := Finset.mem_offDiag.mp h
    exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_offDiag.mpr ⟨core xg,core yg,xy⟩,rfl⟩
  have two := old_image (G:=G) (z:=z)
  change (P∩chords G).card≤(matching G z).card at two
  rw [Finset.inter_eq_right.mpr old] at two
  have seven := chords_seven hz
  change 7≤(chords G).card at seven
  by_cases unit : ‖z‖=1
  · rw [missing_unit (by decide : 0<14) unit out] at two
    rw [Finset.card_empty] at two
    omega
  · have upper := six hz nz unit
    change (matching G z).card≤6 at upper
    omega

#print axioms six
#print axioms chords_seven
#print axioms signed_of_repeat
#print axioms axes

end Erdos132.EvenPrimaryObservers
