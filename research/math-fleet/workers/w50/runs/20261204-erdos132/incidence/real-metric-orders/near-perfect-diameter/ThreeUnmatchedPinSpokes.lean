import ThreeUnmatched
import NearPerfectCenter
import DiameterStarEnergy

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical BigOperators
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
    rw [card_erase_of_mem dmem,count] <;> omega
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

/-- In a nonconcentric putative counterexample, the m−1 largest squared
short lengths must have mean strictly greater than half the squared diameter. -/
theorem three_unmatched_short_square_mean (S : Finset Plane) (m : ℕ) (many : 7≤m)
    (size : S.card=2*m+3) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t,a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀p∈S,∀q∈S,dist p q≤D) (scarce : (rareDistances S).card≤1)
    (noncircle : ¬∃O : Plane,∀x∈ends a,dist x O=D/2)
    (r : ℝ) (smallest : ∀c∈(spectrum S).erase D,r^2≤c^2) :
    ((m-1 : ℕ):ℝ)*D^2 < 2*((∑c∈(spectrum S).erase D,c^2)-r^2) := by
  classical
  by_contra! mean
  obtain ⟨count,_⟩ := three_unmatched_surplus S m (by omega) size D a inside pairs upper scarce
  obtain ⟨i,clean⟩ := three_unmatched_clean_pair S m many size D a inside pairs upper scarce
  let P := a (i,false)
  let Q := a (i,true)
  let B := (spectrum S).erase D
  have ne : P≠Q := fun eq=>Bool.false_ne_true (congrArg Prod.snd (a.injective eq))
  have Dmem : D∈spectrum S := mem_image.mpr ⟨(P,Q),mem_offDiag.mpr ⟨inside _,inside _,ne⟩,pairs i⟩
  have bs : B.card=(m-1)+1 := by
    dsimp only [B]
    rw [card_erase_of_mem Dmem,count]
    omega
  obtain ⟨pick,u,rem,onto,endpoint⟩ := residual_matching a i
  have us (t) : u t∈S := (endpoint t).symm ▸ inside _
  have sep (t : Fin (m-1) × Bool) (b : Bool) : u t≠a (i,b) :=
    fun h=>rem t.1 (congrArg Prod.fst (a.injective ((endpoint t).symm.trans h)))
  have allowed (t : Fin (m-1) × Bool) (b : Bool) : dist (u t) (a (i,b))∈B := by
    refine mem_erase.mpr ⟨?_,mem_image.mpr ⟨(u t,a (i,b)),
      mem_offDiag.mpr ⟨us t,inside _,sep t b⟩,rfl⟩⟩
    rw [dist_comm,endpoint]
    exact clean b (pick t.1,t.2) (rem t.1)
  have hPQ : dist P Q=D := pairs i
  have all := midpoint_of_short_average S P Q (inside _) (inside _) ne
    (fun p hp q hq=>(upper p hp q hq).trans_eq hPQ.symm) u us
    (fun t=>⟨sep t false,sep t true⟩)
    (fun j=>by rw [endpoint,endpoint]; exact (pairs (pick j)).trans hPQ.symm) B bs
    (fun t=>⟨allowed t false,allowed t true⟩) r smallest (by rw [hPQ]; exact mean)
  apply noncircle
  apply common_circle_of_pair_sums a D pairs (P+Q)
  intro j
  by_cases eq : j=i
  · subst j
    rfl
  · obtain ⟨v,hv⟩ := onto j eq
    simpa only [endpoint,hv] using all v

end Erdos132.NearPerfectMatching

#print axioms Erdos132.NearPerfectMatching.mem_pinSpokes
#print axioms Erdos132.NearPerfectMatching.pin_spokes_lower
#print axioms Erdos132.NearPerfectMatching.three_unmatched_spoke_defects
#print axioms Erdos132.NearPerfectMatching.three_unmatched_short_square_mean
