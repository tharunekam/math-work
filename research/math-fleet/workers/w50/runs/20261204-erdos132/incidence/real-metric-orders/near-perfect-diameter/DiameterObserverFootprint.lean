import DiameterObserverOddPolygon

noncomputable section
namespace Erdos132.DiameterObserverReflection
open Finset
open Erdos132.RegularRootParameters (direction powerRoots)
open Erdos132.RegularChordOrder (angle sqChord count)
open scoped Classical ComplexConjugate

private theorem unit_spoke (u : ℂ) (unit : ‖u‖=1) {n j : ℕ} (re : u.re=Real.cos (angle n 0 j)) :
    dist u 1^2=sqChord n 0 1 1 j := by
  rw [normalized_spoke_law (w:=1) one_ne_zero unit]
  simp [relativePhase,re,sqChord]

private theorem relative_distance (x y : ℂ) (unit : ‖y‖=1) :
    dist x y=dist (x/y) 1 := by
  have yn : y≠0 := by
    intro zero
    have bad : (0:ℝ)=1 := by simpa only [zero,norm_zero] using unit
    exact zero_ne_one bad
  have factor : x-y=(x/y-1)*y := by rw [sub_mul,div_mul_cancel₀ _ yn,one_mul]
  rw [dist_eq_norm,dist_eq_norm,factor,norm_mul,unit,mul_one]

/-- A polygon with at most the identity missing realizes every angular index
    as the chord of an actual distinct pair of retained sites. -/
theorem footprint_chord_realized {n : ℕ} (ng : 2≤n) (T : Finset ℂ) (keep : Prop)
    (full : ∀z:ℂ, z∈T ↔ z^n=1 ∧ (keep ∨ z≠1)) (circle : ∀z∈T,‖z‖=1)
    (two : 1<T.card) {j : ℕ} (jp : 0<j) (bound : j<n) :
    ∃x∈T, ∃y∈T, x≠y ∧ dist x y^2=sqChord n 0 1 1 j := by
  let k : Fin n := ⟨j,bound⟩
  let u := direction n 0 k
  have root : u^n=1 := by
    change u∈powerRoots n
    rw [←Erdos132.RegularRootParameters.range_direction_zero (by omega)]
    exact ⟨k,rfl⟩
  have un : u≠0 := fun eq => by
    rw [eq,zero_pow (by omega : n≠0)] at root
    exact zero_ne_one root
  have nontrivial : u≠1 := fun eq=>(Nat.ne_of_gt jp)
    ((Erdos132.RegularRootParameters.direction_zero_eq_one (by omega) k).mp eq)
  obtain ⟨a,atSite,b,bt,ab⟩ := Finset.one_lt_card.mp two
  obtain ⟨y,yt,away⟩ : ∃y∈T, u*y≠1 := by
    by_cases first : u*a=1
    · exact ⟨b,bt,fun eq=>ab (mul_left_cancel₀ un (first.trans eq.symm))⟩
    · exact ⟨a,atSite,first⟩
  have yn : y≠0 := by
    intro zero
    have unit := circle y yt
    exact zero_ne_one (by simpa only [zero,norm_zero] using unit : (0:ℝ)=1)
  have xt : u*y∈T := (full _).mpr ⟨by rw [mul_pow,root,((full y).mp yt).1,one_mul],Or.inr away⟩
  have unit : ‖u‖=1 := by simpa only [norm_mul,circle y yt,mul_one] using circle (u*y) xt
  refine ⟨u*y,xt,y,yt,fun eq=>nontrivial (mul_right_cancel₀ yn (eq.trans (one_mul y).symm)),?_⟩
  rw [relative_distance (u*y) y (circle y yt),mul_div_cancel_right₀ _ yn]
  exact unit_spoke u unit (Erdos132.RegularChordOrder.phase_re n 0 j)

/-- All actual squared internal distances in a root polygon lie below its
    half-turn chord, with the bound valid for any retained subset. -/
theorem footprint_chord_le {n : ℕ} (ng : 2≤n) {x y : ℂ} (xu : ‖x‖=1) (yu : ‖y‖=1)
    (xr : x^n=1) (yr : y^n=1) : dist x y^2≤sqChord n 0 1 1 (n/2) := by
  let u := x/y
  have unit : ‖u‖=1 := by dsimp [u]; rw [norm_div,xu,yu,div_one]
  have covered : u∈Set.range (direction n 0) := by
    rw [Erdos132.RegularRootParameters.range_direction_zero (by omega)]
    change (x/y)^n=1
    rw [div_pow,xr,yr,div_one]
  obtain ⟨k,eq⟩ := covered
  obtain ⟨i,_,cosine⟩ := Erdos132.RegularChordOrder.representative (p:=0) ng (by decide) k.isLt
  have re : u.re=Real.cos (angle n 0 i.val) :=
    (congrArg Complex.re eq.symm).trans ((Erdos132.RegularChordOrder.phase_re n 0 k.val).trans cosine.symm)
  rw [relative_distance x y yu,unit_spoke u unit re]
  let top : Fin (count n 0) := ⟨n/2,by rw [Erdos132.RegularChordOrder.count_zero]; omega⟩
  have le : i≤top := by
    change i.val≤n/2
    have h := i.isLt
    rw [Erdos132.RegularChordOrder.count_zero] at h
    omega
  exact (Erdos132.RegularChordOrder.chord_strict (n:=n) (p:=0) (by omega) (by decide)
    zero_lt_one zero_lt_one).monotone le

def squaredSpectrum (S : Finset ℂ) : Finset ℝ := S.offDiag.image (fun q => dist q.1 q.2^2)

/-- A normalized matched regular polygon with a global palette of m+1 physical
    squared distances has only its center as a diameter-free outsider. Both the full
    even polygon and the odd polygon with missing identity are included. -/
theorem diameter_free_regular_center (m n : ℕ) (many : 6≤m) (S T : Finset ℂ) (sub : T⊆S) (size : T.card=2*m)
    (shape : (n=2*m ∧ ∀z:ℂ, z∈T ↔ z^n=1) ∨ (n=2*m+1 ∧ ∀z:ℂ, z∈T ↔ z^n=1 ∧ z≠1))
    (circle : ∀z∈T, ‖z‖=1) (paletteSize : (squaredSpectrum S).card=m+1) (D : ℝ)
    (upper : ∀x∈S,∀y∈S,dist x y^2≤D) (attained : ∃x∈T, ∃y∈T,dist x y^2=D)
    (w : ℂ) (ws : w∈S) (out : w∉T) (absent : ∀z∈T,dist z w^2≠D) : w=0 := by
  classical
  have half : n/2=m := by rcases shape with ⟨hn,_⟩|⟨hn,_⟩ <;> omega
  have ng : 2≤n := by omega
  have desc : ∃keep:Prop, ∀z:ℂ,z∈T ↔ z^n=1 ∧ (keep ∨ z≠1) := by
    rcases shape with ⟨_,whole⟩|⟨_,punct⟩
    · exact ⟨True,fun z=>by simpa only [true_or,and_true] using whole z⟩
    · exact ⟨False,fun z=>by simpa only [false_or] using punct z⟩
  obtain ⟨keep,full⟩ := desc
  have pair (j : ℕ) (jp : 0<j) (jb : j<n) := footprint_chord_realized ng T keep full circle (by omega) jp jb
  obtain ⟨a,atSite,b,bt,ab,top⟩ := pair m (by omega) (by omega)
  obtain ⟨x,xt,y,yt,diam⟩ := attained
  have Dtop : D=sqChord n 0 1 1 m := by
    apply le_antisymm
    · rw [←diam,←half]
      exact footprint_chord_le ng (circle x xt) (circle y yt) ((full x).mp xt).1 ((full y).mp yt).1
    · rw [←top]
      exact upper a (sub atSite) b (sub bt)
  have hue {x y : ℂ} (hx : x∈S) (hy : y∈S) (ne : x≠y) : dist x y^2∈squaredSpectrum S :=
    Finset.mem_image.mpr ⟨(x,y),Finset.mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩
  have Dmem : D∈squaredSpectrum S := (top.trans Dtop.symm) ▸ hue (sub atSite) (sub bt) ab
  let B := (squaredSpectrum S).erase D
  have bsize : B.card=m := by dsimp only [B]; rw [Finset.card_erase_of_mem Dmem,paletteSize]; omega
  have allowed (z : ℂ) (zt : z∈T) : dist z w^2∈B :=
    Finset.mem_erase.mpr ⟨absent z zt,hue (sub zt) ws (fun eq=>out (eq ▸ zt))⟩
  have old : chordWindow n 0 1 1 1 (m-1)⊆B := by
    intro d hd
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
    let j := 1+i.val
    have h := i.isLt
    have inside : j<m := by dsimp [j]; omega
    obtain ⟨u,ut,v,vt,uv,measured⟩ := pair j (by dsimp [j]; omega) (by omega)
    have toCount : m<count n 0 := by rw [Erdos132.RegularChordOrder.count_zero,half]; omega
    let first : Fin (count n 0) := ⟨j,by omega⟩
    let last : Fin (count n 0) := ⟨m,toCount⟩
    have short : sqChord n 0 1 1 j<sqChord n 0 1 1 m :=
      Erdos132.RegularChordOrder.chord_strict (n:=n) (p:=0) (by omega) (by decide) zero_lt_one zero_lt_one
        (show first<last from inside)
    exact Finset.mem_erase.mpr ⟨Dtop.symm ▸ short.ne,measured ▸ hue (sub ut) (sub vt) uv⟩
  rcases shape with ⟨rfl,fullEven⟩|⟨rfl,fullOdd⟩
  · by_contra wn
    exact out (even_regular_observer_is_vertex m many T B w wn fullEven circle size bsize allowed old)
  · exact odd_punctured_diameter_free_center m many T B w fullOdd circle size bsize allowed old
      (fun z zt=>Dtop ▸ absent z zt)

end Erdos132.DiameterObserverReflection
#print axioms Erdos132.DiameterObserverReflection.footprint_chord_realized
#print axioms Erdos132.DiameterObserverReflection.footprint_chord_le
#print axioms Erdos132.DiameterObserverReflection.diameter_free_regular_center
