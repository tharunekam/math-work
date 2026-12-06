import FoldedVector
import CollinearRare

namespace Erdos132.LongestFoldedSlope

open Finset
open Erdos132.LatticeDirections
open Erdos132.FoldedVector (V mass signClass)
open Erdos132.CollinearRare (Plane)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

def vector (site : Plane → V) (e : Plane × Plane) : V := site e.1-site e.2
def key (site : Plane → V) (e : Plane × Plane) := fold (slope (vector site e))

/-- Equal original lengths determine both coordinate squares of their
displacements. Directions can then be identified only by reflection. -/
def Rigid (A : Finset Plane) (site : Plane → V) : Prop :=
  ∀ e∈A.offDiag, ∀ f∈A.offDiag, dist e.1 e.2=dist f.1 f.2 →
    (vector site e).1^2=(vector site f).1^2 ∧ (vector site e).2^2=(vector site f).2^2

theorem same_key (A : Finset Plane) (site : Plane → V) (h : Rigid A site)
    {e f : Plane × Plane} (he : e∈A.offDiag) (hf : f∈A.offDiag)
    (eq : dist e.1 e.2=dist f.1 f.2) : key site e=key site f := by
  obtain ⟨hx,hy⟩ := h e he f hf eq
  exact FoldedVector.same_fold _ _ hx hy

private theorem opposite_difference (x y z : V) (h : x-y= -(x-z)) :
    y-z=(x-z)+(x-z) := by
  apply Prod.ext
  · have eq := congrArg Prod.fst h
    change x.1-y.1= -(x.1-z.1) at eq
    change y.1-z.1=(x.1-z.1)+(x.1-z.1)
    omega
  · have eq := congrArg Prod.snd h
    change x.2-y.2= -(x.2-z.2) at eq
    change y.2-z.2=(x.2-z.2)+(x.2-z.2)
    omega

/-- At a greatest Gaussian norm in a fixed folded direction, a distance
has at most one outgoing edge of each of the two slope signs at every site. -/
theorem maximal_rare (A : Finset Plane) (site : Plane → V) (inj : Set.InjOn site (A:Set Plane))
    (h : Rigid A site) (e : Plane × Plane) (he : e∈A.offDiag)
    (maximal : ∀ f∈A.offDiag, key site f=key site e →
      mass (vector site f) ≤ mass (vector site e)) : dist e.1 e.2∈rareDistances A := by
  classical
  let d := dist e.1 e.2
  let E := A.offDiag.filter (fun p => dist p.1 p.2=d)
  let code (p : Plane × Plane) := (p.1,signClass (vector site p))
  have edges : E.card≤(A ×ˢ (univ:Finset Bool)).card := by
    apply card_le_card_of_injOn code
    · intro p hp
      exact mem_product.mpr ⟨(mem_offDiag.mp (mem_filter.mp hp).1).1,mem_univ _⟩
    · rintro ⟨x,y⟩ hxy ⟨u,z⟩ huz eq
      have xu : x=u := congrArg Prod.fst eq
      subst u
      by_cases yz : y=z
      · exact Prod.ext rfl yz
      obtain ⟨offY,lenY⟩ := mem_filter.mp hxy
      obtain ⟨offZ,lenZ⟩ := mem_filter.mp huz
      obtain ⟨xA,yA,_⟩ := mem_offDiag.mp offY
      obtain ⟨_,zA,xz⟩ := mem_offDiag.mp offZ
      have flag := congrArg Prod.snd eq
      obtain ⟨hx,hy⟩ := h _ offY _ offZ (lenY.trans lenZ.symm)
      rcases FoldedVector.same_or_opposite _ _ hx hy flag with same | opp
      · have same_site : site y=site z := by
          change site x-site y=site x-site z at same
          simpa using same
        exact Prod.ext rfl (inj yA zA same_site)
      · exfalso
        have double : vector site (y,z)=vector site (x,z)+vector site (x,z) :=
          opposite_difference _ _ _ opp
        have k := same_key A site h offZ he lenZ
        have kz : key site (y,z)=key site e := by
          change fold (slope (vector site (y,z)))=_
          rw [double,FoldedVector.double_fold]
          exact k
        have bound := maximal (y,z) (mem_offDiag.mpr ⟨yA,zA,yz⟩) kz
        rw [double,FoldedVector.double_mass] at bound
        obtain ⟨a,b⟩ := h _ offZ _ he lenZ
        have massEq : mass (vector site (x,z))=mass (vector site e) :=
          congrArg₂ (·+·) a b
        have positive := FoldedVector.mass_pos (u:=vector site (x,z))
          (sub_ne_zero.mpr (fun eq => xz (inj xA zA eq)))
        omega
  have realize : d∈A.offDiag.image (fun p => dist p.1 p.2) := mem_image.mpr ⟨e,he,rfl⟩
  have small : pairMultiplicity A d≤A.card := by
    have lim : E.card≤A.card*2 := by simpa using edges
    change E.card / 2 ≤ A.card
    exact Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm 2 A.card] using lim)
  exact mem_filter.mpr ⟨realize,Erdos132.CollinearRare.realized_pos realize,small⟩

theorem folded_le_rare (A : Finset Plane) (site : Plane → V) (inj : Set.InjOn site (A:Set Plane))
    (h : Rigid A site) : (folded A site).card≤(rareDistances A).card := by
  classical
  have pick (k : Option ℚ) (hk : k∈folded A site) :
      ∃ e∈A.offDiag, key site e=k ∧ dist e.1 e.2∈rareDistances A := by
    obtain ⟨s,hs,hk'⟩ := mem_image.mp hk
    obtain ⟨f,hf,hfs⟩ := mem_image.mp hs
    let bucket := A.offDiag.filter (fun p => key site p=k)
    have fk : key site f=k := (congrArg fold hfs).trans hk'
    obtain ⟨e,he,largest⟩ := bucket.exists_max_image (fun p => mass (vector site p))
      ⟨f,mem_filter.mpr ⟨hf,fk⟩⟩
    obtain ⟨off,ek⟩ := mem_filter.mp he
    exact ⟨e,off,ek,maximal_rare A site inj h e off (fun g hg eg =>
      largest g (mem_filter.mpr ⟨hg,eg.trans ek⟩))⟩
  let edge (k : Option ℚ) := if hk : k∈folded A site then (pick k hk).choose else (0,0)
  have spec (k : Option ℚ) (hk : k∈folded A site) :
      edge k∈A.offDiag ∧ key site (edge k)=k ∧ dist (edge k).1 (edge k).2∈rareDistances A := by
    simpa only [edge,dif_pos hk] using (pick k hk).choose_spec
  apply card_le_card_of_injOn (fun k => dist (edge k).1 (edge k).2)
  · intro k hk
    exact (spec k hk).2.2
  · intro k hk l hl eq
    exact (spec k hk).2.1.symm.trans
      ((same_key A site h (spec k hk).1 (spec l hl).1 eq).trans (spec l hl).2.1)

end Erdos132.LongestFoldedSlope

#print axioms Erdos132.LongestFoldedSlope.maximal_rare
#print axioms Erdos132.LongestFoldedSlope.folded_le_rare
