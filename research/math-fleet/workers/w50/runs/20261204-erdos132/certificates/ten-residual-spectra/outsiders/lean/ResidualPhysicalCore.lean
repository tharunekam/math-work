import ResidualOrderedContacts
import ResidualLocatedSite
import ResidualPalettePadding

namespace Erdos132.ResidualCarrierIdentities

open Polynomial
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ExtensionAnchors (det)
open Erdos132.TenResidualExtensions (Carrier models ambient_five_rare)
open Erdos132.ResidualScreen (Geometry shard)
open Erdos132.ResidualResidues (finiteHue finiteMatrix actual_site ordered_physical area_hom)
open Erdos132.ResidualSpecialization (asPolynomial)
open Erdos132.SyntheticCarriers (complete)
open Erdos132.CollinearPalette (lengths squaredLengths measured_squared squared_card squared_mono)
open OMA.S_erdos_132 (rareDistances)

theorem real_frame_area (β : ℝ) (m : ExactModel) (c : Carrier)
    (s : Erdos132.ResidualScreen.Triple) :
    atRoot β (frame m c s).area=Erdos132.ScaledTrilateration.areaFactor
      (realMatrix β m c s.1 s.2.1) (realMatrix β m c s.1 s.2.2) (realMatrix β m c s.2.1 s.2.2) := by
  simp [frame,realMatrix,Erdos132.ScaledTrilateration.areaFactor]
  ring

theorem nonflat_real (β : ℝ) (m : ExactModel) (c : Carrier) (g : Geometry)
    (certified : checked m c g=true) (root : atRoot β m.relation=0) (L : ℝ) (pos : 0<L)
    (P : ℕ→Plane) (metric : ∀ i<10,∀ j<10,realMatrix β m c i j=L*sqDist (P i) (P j))
    {i j h : ℕ} (hi : i<10) (hj : j<10) (hh : h<10) (ind : det (P i) (P j) (P h)≠0) :
    (i,j,h)∉g.flatTriangles := by
  intro member
  have zero:=flat_area β m c g certified root member
  rw [real_frame_area,metric i hi j hj,metric i hi h hh,metric j hj h hh,area_hom] at zero
  have H : Erdos132.ScaledTrilateration.areaFactor (sqDist (P i) (P j)) (sqDist (P i) (P h))
      (sqDist (P j) (P h))=4*(det (P i) (P j) (P h))^2 :=
    Erdos132.BarycentricExtensions.area (P i) (P j) (P h)
  rw [H] at zero
  exact (mul_ne_zero (pow_ne_zero 2 pos.ne') (mul_ne_zero (by norm_num) (pow_ne_zero 2 ind))) zero

theorem five_from_measured_core (m : ExactModel) (c : Carrier) (g : Geometry) [NeZero g.p]
    (member : c∈models) (s : List ℤ) (β : ℝ) (z : ZMod g.p)
    (relation : m.relation=s++[1]) (root : atRoot β m.relation=0) (finiteRoot : atRoot z m.relation=0)
    (irreducible : Irreducible ((Erdos132.ResidualFactors.polynomial s).map (algebraMap ℤ ℚ)))
    (equations : checked m c g=true) (data : dataCheck m c g z=true)
    (namesTest : coreNames c g=true) (screen : ∀ i<10,shard g c i=true)
    (A B : Finset Plane) (subA : B⊆A) (ten : B.card=10) (large : 10<A.card)
    (total : (lengths A).card≤7) (colours : (lengths B).card=5 ∨ (lengths B).card=6)
    (P₀ : ℕ→Plane) (L : ℝ) (positive : 0<L)
    (belongs : ∀ i<10,P₀ i∈B) (covers : ∀ p∈B,∃ i<10,P₀ i=p)
    (measurement : ∀ i<10,∀ j<10,realMatrix β m c i j=L*sqDist (P₀ i) (P₀ j))
 :
    A.card≤c.sites ∧ 5≤(rareDistances A).card := by
  classical
  let f:=Erdos132.ResidualFactors.polynomial s
  let E:=Polynomial.eval₂RingHom (algebraMap ℚ ℝ) β
  let F:=Polynomial.eval₂RingHom (Int.castRingHom (ZMod g.p)) z
  let H (i : ℕ):=asPolynomial (atom m i)
  let V (i j : ℕ):=H (c.hue i j)
  let P:=complete P₀ (realRows β m c)
  have descend (v : Vec) (h : atRoot β v=0) : atRoot z v=0 :=
    specialized β z s irreducible (relation ▸ root) (relation ▸ finiteRoot) v h
  have shape:=shape_checked m c g z data
  have count : m.extra.size=c.sites-10 := by
    unfold checked at equations
    simp only [Bool.and_eq_true,decide_eq_true_eq] at equations
    tauto
  have matrix := actual_measurements β m c g equations root P₀ L shape.1
    (fun i hi j hj=>(table_checked m c g z data i j hi hj).2.1)
    measurement (fun e he lo=>area_nonzero m c g z β data count descend he lo)
  have Pold {i : ℕ} (hi : i<10) : P i=P₀ i := if_pos hi
  have metricOld (i : ℕ) (hi : i<10) (j : ℕ) (hj : j<10) :
      realMatrix β m c i j=L*sqDist (P i) (P j) := matrix i (by omega) j (by omega)
  have realH (i : ℕ) : E ((H i).map (algebraMap ℤ ℚ))=atRoot β (atom m i) :=
    physical_horner β _
  have redH (i : ℕ) : F (H i)=finiteHue g i := by
    rw [show F (H i)=atRoot z (atom m i) from Erdos132.ResidualSpecialization.cast_values z _]
    by_cases hi : i<g.values.size
    · exact (atom_checked m c g z data hi).2.1
    · have nil : ¬i<m.equations.size := by rw [shape.2.2.2.1]; exact hi
      simp [atom,Geometry.val,finiteHue,Array.getD,hi,nil,atRoot]
  have realOrigin : E (f.map (algebraMap ℤ ℚ))=0 := by
    rw [show f=asPolynomial m.relation by rw [relation,as_monic]]
    exact (physical_horner β _).trans root
  have splitOrigin : F f=0 := by
    rw [show f=asPolynomial m.relation by rw [relation,as_monic]]
    exact (Erdos132.ResidualSpecialization.cast_values z _).trans finiteRoot
  have inject (i : ℕ) (hi : i<c.sites) (j : ℕ) (hj : j<c.sites) (eq : P i=P j) : i=j :=
    distinct_sites m c g z β L data descend P matrix hi hj eq
  have names (d : ℝ) (hd : d∈squaredLengths B) : ∃ y∈g.old,E ((H y).map (algebraMap ℤ ℚ))=L*d := by
    obtain ⟨length,hl,rfl⟩:=Finset.mem_image.mp hd
    obtain ⟨⟨a,b⟩,hab,distEq⟩:=Finset.mem_image.mp hl
    obtain ⟨ha,hb,diff⟩:=Finset.mem_offDiag.mp hab
    obtain ⟨i,hi,ei⟩:=covers a ha
    obtain ⟨j,hj,ej⟩:=covers b hb
    have neq : i≠j := by rintro rfl; exact diff (ei.symm.trans ej)
    refine ⟨c.hue i j,old_name c g namesTest hi hj neq,?_⟩
    rw [realH,←distEq]
    change realMatrix β m c i j=L*sqDist a b
    rw [←ei,←ej]
    exact measurement i hi j hj
  have seated (p : Plane) (hp : p∈A) : ∃ i<c.sites,P i=p := by
    by_cases hb : p∈B
    · obtain ⟨i,hi,eq⟩:=covers p hb
      exact ⟨i,by omega,(Pold hi).trans eq⟩
    have out : p∈A \ B := Finset.mem_sdiff.mpr ⟨hp,hb⟩
    obtain ⟨i,j,h,ij,jh,hh,ind,k,hk,radius⟩ := ordered_physical subA ten total colours out P
      (fun q hq=>by obtain ⟨x,hx,eq⟩:=covers q hq; exact ⟨x,hx,(Pold hx).trans eq⟩)
      g.old (fun x=>E ((H x).map (algebraMap ℤ ℚ))) L names
    have hi : i<10 := by omega
    have hj : j<10 := by omega
    apply actual_site ij jh hh shape.1 (screen i hi)
      (nonflat_real β m c g equations root L positive P metricOld hi hj hh ind)
      p P L positive.ne' ind k hk f (Erdos132.ResidualFactors.monic_word s) irreducible E F
      realOrigin splitOrigin H V redH (fun a b=>redH (c.hue a b))
      (fun a ha b hb=>(realH _).trans (metricOld a ha b hb))
      (fun a ha b hb=>(matrix a ha b (by omega)).symm.trans (realH _).symm)
      (squaredLengths A) (by simpa only [squared_card] using total) _ _ radius
    · intro y hy
      obtain ⟨a,ha,b,hb,ab,code⟩:=old_edge c g namesTest hy
      have pa : P a∈B := by rw [Pold ha]; exact belongs a ha
      have pb : P b∈B := by rw [Pold hb]; exact belongs b hb
      have different : P a≠P b := fun eq=>ab.ne (inject a (by omega) b (by omega) eq)
      refine ⟨sqDist (P a) (P b),squared_mono subA (measured_squared pa pb different),?_⟩
      rw [←code,realH]
      exact metricOld a ha b hb
    · intro w hw
      have inB : P w∈B := by rw [Pold hw]; exact belongs w hw
      exact measured_squared hp (subA inB) (fun eq=>hb (eq.symm ▸ inB))
  have card : A.card≤c.sites := by
    have bound : A⊆(Finset.range c.sites).image P := by
      intro q hq
      obtain ⟨i,hi,eq⟩:=seated q hq
      exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,eq⟩
    exact (Finset.card_le_card bound).trans (Finset.card_image_le.trans (by simp))
  obtain ⟨vals,distinct,nneg,measure⟩:=pad_actual m c g z β L positive data descend P matrix
  exact ⟨card,ambient_five_rare c member A large P
    (fun a ha=>by rw [Pold ha]; exact subA (belongs a ha)) seated inject vals distinct nneg measure⟩

#print axioms nonflat_real
#print axioms five_from_measured_core

end Erdos132.ResidualCarrierIdentities
