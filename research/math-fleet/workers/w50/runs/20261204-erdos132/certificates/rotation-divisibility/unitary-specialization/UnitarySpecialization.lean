import UnitaryCharacterGap
import BisectorModel

namespace Erdos132.UnitarySpecialization

open OddPlaneTransport RotationDivisibility BisectorRarity SpecializedReciprocals
open OMA.S_erdos_132 (rareDistances)

theorem two (A : Finset ℂ) (R : Subring ℂ) (rot : containsRotations A R)
    (zero : (0:ℂ) ∈ A) (one : (1:ℂ) ∈ A)
    (cap : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 1) (five : 5 ≤ A.card)
    (h : R →+* ℂ) (unit : UnitaryCharacterGap.unitary A R rot h)
    (unit_image : ∀ u v : R, u*v=1 → ‖h u‖=1)
    (survives : ∀ x ∈ A, x ≠ 0 → ∀ v : R, (v:ℂ)=x⁻¹ → h v ≠ 0) :
    2 ≤ (rareDistances (model A)).card := by
  classical
  by_contra! small
  have few : (rareDistances (model A)).card ≤ 1 := by omega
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
  have bis (x : ℂ) (hx : x ∈ interior (A.image F)) : dist x 0 = dist x 1 := by
    obtain ⟨m,nz,no⟩ := inside.mp hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp m
    have pn : p ≠ 0 := by intro z; subst p; exact nz zeroF
    have po : p ≠ 1 := by intro z; subst p; exact no oneF
    let i : I := ⟨p,hp⟩
    have ri : 1/p ∈ R := by change 1/p ∈ R; simpa only [one_div,sub_zero] using (show (p-(0:ℂ))⁻¹ ∈ R from mem i a)
    have rj : 1/(1-p) ∈ R := by simpa only [one_div] using (show ((1:ℂ)-p)⁻¹ ∈ R from mem b i)
    obtain ⟨hm,hn,prod⟩ := lens_units pn po ri rj
    let u : R := ⟨(1-p)/p,hm⟩
    let v : R := ⟨p/(1-p),hn⟩
    have uv : u*v=1 := Subtype.ext prod
    have norm := unit_image u v uv
    have mu : u = r i a - 1 := by
      apply Subtype.ext
      change (1-p)/p=(p-0)⁻¹-1
      field_simp [pn] <;> ring
    have fp : F p = (h (r i a))⁻¹ := by
      have k := sub i a
      change F p - F 0 = _ at k
      simpa [zeroF] using k
    have nr := survives p hp pn (r i a) (by change (p-0)⁻¹=p⁻¹; rw [sub_zero])
    have eq : (1-F p)/(F p) = h u := by
      rw [fp,mu,map_sub,map_one]
      field_simp [nr] <;> ring
    rw [←eq,norm_div] at norm
    have nn : ‖F p‖≠0 := norm_ne_zero_iff.mpr nz
    have same := (div_eq_iff nn).mp norm
    rw [one_mul] at same
    simpa only [dist_zero_right,dist_comm (F p) 1,dist_eq_norm] using same.symm
  have zmem : (0:ℂ)∈A.image F := zeroF ▸ Finset.mem_image_of_mem F zero
  have omem : (1:ℂ)∈A.image F := oneF ▸ Finset.mem_image_of_mem F one
  have contradiction := BisectorModel.transfer A F inj copies zmem omem diameter five bis
  omega

/-- A connected family through the actual inclusion needs no separate nondegeneracy hypothesis. -/
theorem connected_two {X : Type*} [TopologicalSpace X] (S : Set X) (pre : IsPreconnected S)
    (A : Finset ℂ) (R : Subring ℂ) (rot : containsRotations A R)
    (zero : (0:ℂ) ∈ A) (one : (1:ℂ) ∈ A)
    (cap : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 1) (five : 5 ≤ A.card)
    (H : X → R →+* ℂ) (cont : ∀ v : R, ContinuousOn (fun t => H t v) S)
    (unit : ∀ t ∈ S, UnitaryCharacterGap.unitary A R rot (H t))
    {start finish : X} (hs : start ∈ S) (hf : finish ∈ S)
    (base : ∀ v : R, H start v = (v:ℂ))
    (target : ∀ u v : R, u*v=1 → ‖H finish u‖=1) :
    2 ≤ (rareDistances (model A)).card := by
  classical
  by_contra! small
  have few : (rareDistances (model A)).card ≤ 1 := by omega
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
  have high := two A R rot zero one cap five (H finish) (unit finish hf) target live
  omega

#print axioms connected_two

#print axioms two

end Erdos132.UnitarySpecialization
