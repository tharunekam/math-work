import ThreeUnmatched
import NearPerfectCenter

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical
open OMA.S_erdos_132 (rareDistances)
open Erdos132.ScarceColourCover (Plane spectrum)

/-- The actual lengths from the two endpoints of pair i to endpoints of other
chosen pairs. Each length is recorded only once. -/
def pinSpokes {m : ℕ} (a : (Fin m × Bool) ↪ Plane) (i : Fin m) : Finset ℝ :=
  ((univ : Finset ((Fin m × Bool) × Bool)).filter (fun u => u.1.1≠i)).image
    (fun u => dist (a u.1) (a (i,u.2)))

theorem mem_pinSpokes {m : ℕ} {a : (Fin m × Bool) ↪ Plane} {i : Fin m}
    (b : Bool) (t : Fin m × Bool) (other : t.1≠i) : dist (a t) (a (i,b))∈pinSpokes a i :=
  mem_image.mpr ⟨(t,b),mem_filter.mpr ⟨mem_univ _,other⟩,rfl⟩

/-- In the nonconcentric branch each individual pin must contribute m distinct
lengths even if extra diameters join that pin to other matching pairs. -/
theorem pin_spokes_lower {S : Finset Plane} {m : ℕ} (D : ℝ)
    (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t,a t∈S)
    (pairs : ∀ i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S,∀ q∈S,dist p q≤D)
    (noncircle : ¬∃O : Plane,∀x∈ends a,dist x O=D/2)
    (i : Fin m) : m≤(pinSpokes a i).card := by
  by_contra! small
  exact noncircle (common_circle_of_local_palette D a inside pairs upper i (pinSpokes a i)
    (by omega) (fun b t h=>mem_pinSpokes b t h))

/-- When three sites are unmatched, at most six chosen pairs can miss any of
the global short lengths among their measured spokes to the other pairs;
if fewer extra diameters occur, twice the actual surplus is the sharper limit. -/
theorem three_unmatched_spoke_defects (S : Finset Plane) (m : ℕ) (many : 5≤m)
    (size : S.card=2*m+3) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t,a t∈S)
    (pairs : ∀ i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S,∀ q∈S,dist p q≤D) (scarce : (rareDistances S).card≤1)
    (noncircle : ¬∃O : Plane,∀x∈ends a,dist x O=D/2) :
    ((univ : Finset (Fin m)).filter (fun i => ¬((spectrum S).erase D⊆pinSpokes a i))).card+2*m
      ≤2*OMA.S_erdos_132.pairMultiplicity S D ∧
    ((univ : Finset (Fin m)).filter (fun i => ¬((spectrum S).erase D⊆pinSpokes a i))).card≤6 := by
  classical
  obtain ⟨count,_,few,_,_⟩ := three_unmatched_surplus S m many size D a inside pairs upper scarce
  let j : Fin m := ⟨0,by omega⟩
  have distinct : a (j,false)≠a (j,true) := fun eq=>Bool.false_ne_true (congrArg Prod.snd (a.injective eq))
  have dmem : D∈spectrum S := mem_image.mpr ⟨(a (j,false),a (j,true)),
    mem_offDiag.mpr ⟨inside _,inside _,distinct⟩,pairs j⟩
  let B := (spectrum S).erase D
  have bs : B.card=m := by
    dsimp only [B]
    rw [card_erase_of_mem dmem,count]
    omega
  let F := (univ : Finset (Fin m)).filter (fun i => ¬(B⊆pinSpokes a i))
  have sub : F⊆dirtyPins a D := by
    intro i hi
    by_contra clean
    have nok : ¬∃ b (t : Fin m × Bool),t.1≠i ∧ dist (a (i,b)) (a t)=D :=
      fun h=>clean (mem_filter.mpr ⟨mem_univ _,h⟩)
    have short : pinSpokes a i⊆B := by
      intro c hc
      obtain ⟨⟨t,b⟩,other,rfl⟩ := mem_image.mp hc
      have neq : t.1≠i := (mem_filter.mp other).2
      have sep : a t≠a (i,b) := fun eq=>neq (congrArg Prod.fst (a.injective eq))
      exact mem_erase.mpr ⟨fun eq=>nok ⟨b,t,neq,(dist_comm _ _).trans eq⟩,
        mem_image.mpr ⟨(a t,a (i,b)),mem_offDiag.mpr ⟨inside _,inside _,sep⟩,rfl⟩⟩
    have lo := pin_spokes_lower D a inside pairs upper noncircle i
    have eq := eq_of_subset_of_card_le short (by omega)
    exact (mem_filter.mp hi).2 eq.ge
  have defects := card_le_card sub
  have cover := dirty_pin_bound D a inside pairs
  change F.card+2*m≤_ ∧ F.card≤6
  omega

end Erdos132.NearPerfectMatching

#print axioms Erdos132.NearPerfectMatching.mem_pinSpokes
#print axioms Erdos132.NearPerfectMatching.pin_spokes_lower
#print axioms Erdos132.NearPerfectMatching.three_unmatched_spoke_defects
