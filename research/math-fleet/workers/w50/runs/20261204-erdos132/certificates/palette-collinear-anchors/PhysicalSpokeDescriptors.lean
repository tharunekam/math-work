import PhysicalTenSevenAnchors
import BarycentricExtensions

namespace Erdos132.BarycentricExtensions
open Finset
open scoped Classical
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.CollinearPalette (lengths squaredLengths squared_card squared_mono measured_squared find_triangle)
open Erdos132.ExtensionAnchors (det select_radii)

structure Descriptor (ι κ : Type*) where
  pins : Triangle ι
  spokes : Option (Triangle κ)

def offsets [CommRing F] (hue : κ → F) (e : Descriptor ι κ) : F × F :=
  match e.spokes with
  | none => (0,0)
  | some s => (hue s.a-hue s.b,hue s.a-hue s.c)

def locate [Field F] (d : ι → ι → F) (hue : κ → F) (e : Descriptor ι κ) : F × F :=
  weights d e.pins (offsets hue e).1 (offsets hue e).2

theorem physical_contacts {A B : Finset Plane} {p : Plane} (sub : B⊆A)
    (size : B.card=10) (total : (lengths A).card≤7)
    (colours : (lengths B).card=5 ∨ (lengths B).card=6) (out : p∈A \ B) :
    ∃ a∈B, ∃ b∈B, ∃ c∈B, det a b c≠0 ∧
      ((sqDist p a=sqDist p b ∧ sqDist p a=sqDist p c) ∨
       (sqDist p a∈squaredLengths B ∧ sqDist p b∈squaredLengths B ∧ sqDist p c∈squaredLengths B)) := by
  classical
  let old := squaredLengths B
  let fresh := squaredLengths A \ old
  have bound : fresh.card≤7-(lengths B).card := by
    change (squaredLengths A \ squaredLengths B).card≤_
    rw [Finset.card_sdiff_of_subset (squared_mono sub),squared_card,squared_card]
    omega
  have labels (x : Plane) (hx : x∈B) : sqDist p x∈old ∨ sqDist p x∈fresh := by
    by_cases h : sqDist p x∈old
    · exact Or.inl h
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨measured_squared (Finset.mem_sdiff.mp out).1 (sub hx)
        (fun eqn=>(Finset.mem_sdiff.mp out).2 (by simpa only [eqn] using hx)),h⟩)
  have base (x : Plane) (hx : x∈B) (y : Plane) (hy : y∈B) (neq : x≠y) : dist x y∈lengths B :=
    Finset.mem_image.mpr ⟨(x,y),Finset.mem_offDiag.mpr ⟨hx,hy,neq⟩,rfl⟩
  have triangle (T : Finset Plane) (subT : T⊆B) (room : B.card-(∑ _∈fresh,(2 : ℕ))≤T.card) :
      ∃ a∈T, ∃ b∈T, ∃ c∈T, det a b c≠0 ∧ True := by
    have sum : (∑ _∈fresh,(2 : ℕ))=2*fresh.card := by simp [Nat.mul_comm]
    rw [sum] at room
    obtain ⟨a,ha,b,hb,c,hc,nonzero⟩ :=
      find_triangle subT base (by omega) (by omega) (by omega)
    exact ⟨a,ha,b,hb,c,hc,nonzero,trivial⟩
  obtain ⟨a,ha,b,hb,c,hc,nonzero,kind⟩ := select_radii B p old fresh
    (fun _=>2) (fun _ _ _=>True) labels (fun _ _ h=>h) triangle
  exact ⟨a,ha,b,hb,c,hc,nonzero,kind.imp id And.right⟩

/-- A common index set for exact number-field calculations. Every physical
outsider has one of these descriptors. Only previous squared-distance hues
appear, even when the outsider introduces a new hue. -/
theorem descriptor {A B : Finset Plane} {p : Plane} (sub : B⊆A)
    (size : B.card=10) (total : (lengths A).card≤7)
    (colours : (lengths B).card=5 ∨ (lengths B).card=6) (out : p∈A \ B)
    (sites : ι ≃ B) (hue : κ → ℝ) (allOld : ∀ d∈squaredLengths B, ∃ j, hue j=d) :
    ∃ e : Descriptor ι κ, det (sites e.pins.a).val (sites e.pins.b).val (sites e.pins.c).val≠0 ∧
      Represents (fun i=>(sites i).val) p e.pins
        (locate (distanceMatrix (fun i=>(sites i).val)) hue e) := by
  obtain ⟨a,ha,b,hb,c,hc,ind,kind⟩ := physical_contacts sub size total colours out
  let i := sites.symm ⟨a,ha⟩
  let j := sites.symm ⟨b,hb⟩
  let k := sites.symm ⟨c,hc⟩
  let t : Triangle ι := ⟨i,j,k⟩
  have qi : (sites i).val=a := congrArg Subtype.val (sites.apply_symm_apply ⟨a,ha⟩)
  have qj : (sites j).val=b := congrArg Subtype.val (sites.apply_symm_apply ⟨b,hb⟩)
  have qk : (sites k).val=c := congrArg Subtype.val (sites.apply_symm_apply ⟨c,hc⟩)
  have independent : det (sites t.a).val (sites t.b).val (sites t.c).val≠0 := by
    simpa only [t,qi,qj,qk] using ind
  rcases kind with ⟨ab,ac⟩|⟨aa,bb,cc⟩
  · let e : Descriptor ι κ := ⟨t,none⟩
    refine ⟨e,independent,?_⟩
    apply forced _ _ t 0 0 independent
    · simp only [t,qi,qj,ab,sub_self]
    · simp only [t,qi,qk,ac,sub_self]
  · obtain ⟨r,hr⟩ := allOld _ aa
    obtain ⟨s,hs⟩ := allOld _ bb
    obtain ⟨v,hv⟩ := allOld _ cc
    let e : Descriptor ι κ := ⟨t,some ⟨r,s,v⟩⟩
    refine ⟨e,independent,?_⟩
    apply forced _ _ t (hue r-hue s) (hue r-hue v) independent
    · simp only [t,qi,qj,hr,hs]
    · simp only [t,qi,qk,hr,hv]

end Erdos132.BarycentricExtensions
#print axioms Erdos132.BarycentricExtensions.descriptor

#print axioms Erdos132.BarycentricExtensions.physical_contacts
