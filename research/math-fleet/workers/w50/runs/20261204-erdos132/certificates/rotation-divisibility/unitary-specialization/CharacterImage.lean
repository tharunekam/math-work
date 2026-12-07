import UnitaryCharacterGap
import BisectorModel

namespace Erdos132.CharacterImage

open OddPlaneTransport RotationDivisibility BisectorRarity SpecializedReciprocals
open OMA.S_erdos_132 (rareDistances)

/-- The normalized point model of a noncollapsing unitary character. Distinct
original distance labels may acquire the same image length. -/
structure Realization (A : Finset ℂ) (R : Subring ℂ) (h : R →+* ℂ) where
  site : ℂ → ℂ
  injectiveOn : Set.InjOn site A
  atZero : site 0 = 0
  atOne : site 1 = 1
  copies : ∀ x ∈ A, ∀ y ∈ A, ∀ p ∈ A, ∀ t ∈ A, dist x y = dist p t →
    dist (site x) (site y) = dist (site p) (site t)
  diameter : ∀ x ∈ A.image site, ∀ y ∈ A.image site, dist x y ≤ 1
  reciprocal : ∀ x ∈ A, ∀ y ∈ A, ∀ r : R, (r : ℂ) = (x-y)⁻¹ →
    site x - site y = (h r)⁻¹

theorem realization (A : Finset ℂ) (R : Subring ℂ) (rot : containsRotations A R)
    (zero : (0:ℂ) ∈ A) (one : (1:ℂ) ∈ A)
    (cap : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 1)
    (few : (rareDistances (model A)).card ≤ 1)
    (h : R →+* ℂ) (unit : UnitaryCharacterGap.unitary A R rot h)
    (survives : ∀ x ∈ A, x ≠ 0 → ∀ v : R, (v:ℂ)=x⁻¹ → h v ≠ 0) :
    Nonempty (Realization A R h) := by
  classical
  let I := {x // x ∈ A}
  let a : I := ⟨0,zero⟩
  let b : I := ⟨1,one⟩
  have mem (i j : I) : (i.val-j.val)⁻¹ ∈ R :=
    UnitaryCharacterGap.inverse_mem A R rot zero one cap few i.property j.property
  let r (i j : I) : R := ⟨(i.val-j.val)⁻¹,mem i j⟩
  let s : Data I ℂ := specialized R h (fun i : I => i.val) Subtype.val_injective mem
  have valr (i j : I) : s.r i j = h (r i j) := rfl
  have finite (i : I) : s.sameBlock i a := by
    by_cases z : i.val = 0
    · exact Or.inl (Subtype.ext z)
    · exact Or.inr (survives _ i.property z (r i a) (by change (i.val-0)⁻¹=i.val⁻¹; rw [sub_zero]))
  let F (x : ℂ) : ℂ := if hx : x ∈ A then s.coordinate a ⟨x,hx⟩ else 0
  have coord (i : I) : F i.val = s.coordinate a i := by simp [F,i.property]
  have sub (i j : I) : F i.val - F j.val = (h (r i j))⁻¹ := by
    rw [coord,coord]; exact s.difference (finite i) (finite j)
  have inj : Set.InjOn F A := by
    intro x hx y hy eq
    let i : I := ⟨x,hx⟩
    let j : I := ⟨y,hy⟩
    have same : s.coordinate a i = s.coordinate a j := (coord i).symm.trans (eq.trans (coord j))
    exact congrArg Subtype.val (s.coordinate_injective (finite i) (finite j) same)
  have zeroF : F 0 = 0 := by
    change F a.val=0
    rw [coord]
    simp [Data.coordinate,s.diag]
  have oneF : F 1 = 1 := by
    have c : r b a = 1 := by apply Subtype.ext; change ((1:ℂ)-0)⁻¹=1; simp
    have diff := sub b a
    change F 1-F 0=(h (r b a))⁻¹ at diff
    simpa [zeroF,c] using diff
  have distF (i j : I) : dist (F i.val) (F j.val) = ‖h (r i j)‖⁻¹ := by
    rw [dist_eq_norm,sub,norm_inv]
  have copies (x : ℂ) (hx : x ∈ A) (y : ℂ) (hy : y ∈ A)
      (p : ℂ) (hp : p ∈ A) (t : ℂ) (ht : t ∈ A) (eq : dist x y = dist p t) :
      dist (F x) (F y) = dist (F p) (F t) := by
    by_cases xy : x=y
    · have pt : p=t := dist_eq_zero.mp (by simpa [xy] using eq.symm)
      simp [xy,pt]
    have pt : p ≠ t := by intro e; rw [e,dist_self] at eq; exact xy (dist_eq_zero.mp eq)
    let q : R := ⟨(p-t)/(x-y),rot _ hp _ ht _ hx _ hy xy eq.symm⟩
    let i : I := ⟨x,hx⟩
    let j : I := ⟨y,hy⟩
    let k : I := ⟨p,hp⟩
    let l : I := ⟨t,ht⟩
    have r_eq : r i j = q*r k l := by
      apply Subtype.ext
      change (x-y)⁻¹=((p-t)/(x-y))*(p-t)⁻¹
      field_simp [sub_ne_zero.mpr xy,sub_ne_zero.mpr pt] <;> ring
    have normq : ‖h q‖=1 := unit _ hp _ ht _ hx _ hy xy eq.symm
    change dist (F i.val) (F j.val) = dist (F k.val) (F l.val)
    rw [distF,distF,r_eq,map_mul,norm_mul,normq,one_mul]
  have diameter (x : ℂ) (hx : x ∈ A.image F) (y : ℂ) (hy : y ∈ A.image F) :
      dist x y ≤ 1 := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
    let i : I := ⟨p,hp⟩
    let j : I := ⟨t,ht⟩
    change dist (F i.val) (F j.val) ≤ 1
    rw [distF]
    have gap : h (r i j)=0 ∨ 1 ≤ ‖h (r i j)‖ :=
      UnitaryCharacterGap.actual_gap A R rot zero one cap few h unit hp ht
    rcases gap with z | ge
    · simp [z]
    · simpa using (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) ge)
  refine ⟨⟨F,inj,zeroF,oneF,copies,diameter,?_⟩⟩
  intro x hx y hy v hv
  let i : I := ⟨x,hx⟩
  let j : I := ⟨y,hy⟩
  have rv : r i j = v := Subtype.ext hv.symm
  exact (sub i j).trans (by rw [rv])

theorem connected_realization {X : Type*} [TopologicalSpace X]
    (S : Set X) (pre : IsPreconnected S)
    (A : Finset ℂ) (R : Subring ℂ) (rot : containsRotations A R)
    (zero : (0:ℂ) ∈ A) (one : (1:ℂ) ∈ A)
    (cap : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 1)
    (few : (rareDistances (model A)).card ≤ 1)
    (H : X → R →+* ℂ) (cont : ∀ v : R, ContinuousOn (fun t => H t v) S)
    (unit : ∀ t ∈ S, UnitaryCharacterGap.unitary A R rot (H t))
    {start finish : X} (hs : start ∈ S) (hf : finish ∈ S)
    (base : ∀ v : R, H start v = (v:ℂ)) :
    Nonempty (Realization A R (H finish)) := by
  classical
  have live (x : ℂ) (xa : x ∈ A) (nz : x ≠ 0) (v : R) (spec : (v:ℂ)=x⁻¹) :
      H finish v ≠ 0 := by
    have w : (⟨(x-(0:ℂ))⁻¹,UnitaryCharacterGap.inverse_mem A R rot zero one cap few xa zero⟩ : R)=v := by
      apply Subtype.ext
      change (x-0)⁻¹=(v:ℂ)
      rw [sub_zero,spec]
    have gaps (t : X) (ht : t ∈ S) : H t v = 0 ∨ 1 ≤ ‖H t v‖ := by
      have g := UnitaryCharacterGap.actual_gap A R rot zero one cap few (H t) (unit t ht) xa zero
      change H t ⟨_,UnitaryCharacterGap.inverse_mem A R rot zero one cap few xa zero⟩ = 0 ∨
        1 ≤ ‖H t ⟨_,UnitaryCharacterGap.inverse_mem A R rot zero one cap few xa zero⟩‖ at g
      rwa [w] at g
    exact UnitaryCharacterGap.connected_nonzero pre (fun t => H t v) (cont v) gaps hs hf
      (by rw [base,spec]; exact inv_ne_zero nz)
  exact realization A R rot zero one cap few (H finish) (unit finish hf) live

/-- An equal-length rotation of two different rays from one center can never
specialize to 1 in a faithful point model. -/
theorem fan_avoids_one {A : Finset ℂ} {R : Subring ℂ} {h : R →+* ℂ}
    (M : Realization A R h) {o x y : ℂ} (ho : o ∈ A) (hx : x ∈ A) (hy : y ∈ A)
    (xy : x ≠ y) (xo : x ≠ o) (yo : y ≠ o)
    (r s q : R) (hr : (r : ℂ) = (x-o)⁻¹) (hs : (s : ℂ) = (y-o)⁻¹)
    (hq : (q : ℂ) = (x-o)/(y-o)) : h q ≠ 1 := by
  intro one
  have sq : s = q*r := by
    apply Subtype.ext
    change (s : ℂ) = (q : ℂ)*(r : ℂ)
    rw [hs,hq,hr]
    field_simp [sub_ne_zero.mpr xo,sub_ne_zero.mpr yo] <;> ring
  have hsr : h s = h r := by rw [sq,map_mul,one,one_mul]
  have dx := M.reciprocal x hx o ho r hr
  have dy := M.reciprocal y hy o ho s hs
  rw [hsr] at dy
  have ex : M.site x = M.site y := by linear_combination dx - dy
  exact xy (M.injectiveOn hx hy ex)

#print axioms realization
#print axioms connected_realization
#print axioms fan_avoids_one

end Erdos132.CharacterImage
