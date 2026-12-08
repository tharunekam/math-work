import DiameterStarMirrorPhysical
import ThreeUnmatchedConcentric

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical
open Erdos132.ScarceColourCover (Plane spectrum)
open OMA.S_erdos_132 (rareDistances)

/-- Actual distances from one terminal to endpoints of other selected pairs. -/
def terminalSpokes {m : ℕ} (a : (Fin m × Bool) ↪ Plane) (i : Fin m) (b : Bool) : Finset ℝ :=
  ((univ : Finset (Fin m × Bool)).filter (fun t=>t.1≠i)).image (fun t=>dist (a t) (a (i,b)))

theorem terminal_spoke_mem {m : ℕ} {a : (Fin m × Bool) ↪ Plane} {i : Fin m}
    (b : Bool) (t : Fin m × Bool) (ne : t.1≠i) : dist (a t) (a (i,b))∈terminalSpokes a i b :=
  mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ne⟩,rfl⟩

/-- Different measured palettes at the two pins suffice for mirror twins of
all the other endpoints. A common palette is unnecessary. -/
theorem matching_terminal_twins {S : Finset Plane} {m : ℕ} (D : ℝ)
    (a : (Fin m × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀p∈S,∀q∈S,dist p q≤D) (i : Fin m)
    (left : (terminalSpokes a i false).card≤m-1) (right : (terminalSpokes a i true).card≤m-1) :
    ∀t : Fin m × Bool,t.1≠i → ∃s : Fin m × Bool,s.1≠i ∧ a s≠a t ∧
      ∀b,dist (a t) (a (i,b))=dist (a s) (a (i,b)) := by
  classical
  obtain ⟨pick,u,rem,onto,endpoint⟩ := residual_matching a i
  have ne : a (i,false)≠a (i,true) := fun e=>Bool.false_ne_true (congrArg Prod.snd (a.injective e))
  have sep (t : Fin (m-1) × Bool) (b : Bool) : u t≠a (i,b) :=
    fun e=>rem t.1 (congrArg Prod.fst (a.injective ((endpoint t).symm.trans e)))
  have actual (t : Fin (m-1) × Bool) (b : Bool) : dist (u t) (a (i,b))∈terminalSpokes a i b :=
    (endpoint t).symm ▸ terminal_spoke_mem b (pick t.1,t.2) (rem t.1)
  have twins := Erdos132.SaturatedDiameterStar.physical_mirror_twins S (a (i,false)) (a (i,true))
    (inside _) (inside _) ne (fun p hp q hq=>(upper p hp q hq).trans_eq (pairs i).symm)
    u (fun t=>(endpoint t).symm ▸ inside _) (fun t=>⟨sep t false,sep t true⟩)
    (fun j=>by rw [endpoint,endpoint]; exact (pairs (pick j)).trans (pairs i).symm)
    (terminalSpokes a i false) (terminalSpokes a i true) left right (fun t=>⟨actual t false,actual t true⟩)
  rintro ⟨j,b⟩ neq
  obtain ⟨h,hj⟩ := onto j neq
  have pre : u (h,b)=a (j,b) := by rw [endpoint]; simp only [hj]
  obtain ⟨s,distinct,l,r⟩ := twins (h,b)
  refine ⟨(pick s.1,s.2),rem s.1,?_,?_⟩
  · intro eq
    exact distinct (u.injective ((endpoint s).trans (eq.trans pre.symm)))
  · intro b'
    cases b'
    · simpa only [pre,endpoint s] using l
    · simpa only [pre,endpoint s] using r

/-- A clean pin which does not reflect the other sites must have at least one
terminal realizing every global short length. -/
theorem three_unmatched_terminal_alternative (S : Finset Plane) (m : ℕ) (many : 6≤m)
    (size : S.card=2*m+3) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀p∈S,∀q∈S,dist p q≤D) (scarce : (rareDistances S).card≤1) (i : Fin m)
    (clean : ∀b (t : Fin m × Bool),t.1≠i → dist (a (i,b)) (a t)≠D) :
    (∃b,terminalSpokes a i b=(spectrum S).erase D) ∨
    (∀t : Fin m × Bool,t.1≠i → ∃s : Fin m × Bool,s.1≠i ∧ a s≠a t ∧
      ∀b,dist (a t) (a (i,b))=dist (a s) (a (i,b))) := by
  classical
  by_cases full : ∃b,terminalSpokes a i b=(spectrum S).erase D
  · exact Or.inl full
  · apply Or.inr
    obtain ⟨count,_⟩ := three_unmatched_surplus S m (by omega) size D a inside pairs upper scarce
    have ne : a (i,false)≠a (i,true) := fun e=>Bool.false_ne_true (congrArg Prod.snd (a.injective e))
    have dm : D∈spectrum S := mem_image.mpr ⟨(a (i,false),a (i,true)),
      mem_offDiag.mpr ⟨inside _,inside _,ne⟩,pairs i⟩
    have limit (b : Bool) : (terminalSpokes a i b).card≤m-1 := by
      have sub : terminalSpokes a i b⊆(spectrum S).erase D := by
        intro v hv
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
        have different : t.1≠i := (mem_filter.mp ht).2
        have diff : a t≠a (i,b) := fun e=>different (congrArg Prod.fst (a.injective e))
        exact mem_erase.mpr ⟨fun e=>clean b t different ((dist_comm _ _).trans e),
          mem_image.mpr ⟨(a t,a (i,b)),mem_offDiag.mpr ⟨inside _,inside _,diff⟩,rfl⟩⟩
      have strict := Finset.card_lt_card (lt_of_le_of_ne sub (fun eq=>full ⟨b,eq⟩))
      rw [card_erase_of_mem dm,count] at strict
      omega
    exact matching_terminal_twins D a inside pairs upper i (limit false) (limit true)

/-- At least m−1 different ordinary lengths occur separately at each terminal,
since the other m−1 disjoint diameters have distinct spokes on either side. -/
theorem terminal_spokes_lower {S : Finset Plane} {m : ℕ} (D : ℝ)
    (a : (Fin m × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀p∈S,∀q∈S,dist p q≤D) (i : Fin m) (b : Bool) :
    m-1≤(terminalSpokes a i b).card := by
  classical
  obtain ⟨pick,u,rem,_,endpoint⟩ := residual_matching a i
  have dpair : dist (a (i,b)) (a (i,!b))=D := by
    cases b
    · exact pairs i
    · exact (dist_comm _ _).trans (pairs i)
  have diff : a (i,b)≠a (i,!b) := by
    intro h
    have e := congrArg Prod.snd (a.injective h)
    cases b <;> simp at e
  have sep (t : Fin (m-1) × Bool) (v : Bool) : u t≠a (i,v) :=
    fun e=>rem t.1 (congrArg Prod.fst (a.injective ((endpoint t).symm.trans e)))
  apply Erdos132.TwoRadiusDiameterObservers.diameter_matching_le_spoke_palette S (a (i,b)) (a (i,!b))
    (inside _) (inside _) diff (fun p hp q hq=>(upper p hp q hq).trans_eq dpair.symm) (m-1) u
    (fun t=>(endpoint t).symm ▸ inside _) (fun t=>⟨sep t b,sep t (!b)⟩)
    (fun j=>by rw [endpoint,endpoint]; exact (pairs (pick j)).trans dpair.symm)
  intro t
  exact (endpoint t).symm ▸ terminal_spoke_mem b (pick t.1,t.2) (rem t.1)

/-- If the two terminal palettes coincide and have at most m−1 distinct lengths,
all matched diameters are concentric and the physical configuration is solved. -/
theorem three_unmatched_equal_small_terminals (S : Finset Plane) (m : ℕ) (many : 6≤m)
    (size : S.card=2*m+3) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀p∈S,∀q∈S,dist p q≤D) (i : Fin m)
    (same : terminalSpokes a i false=terminalSpokes a i true)
    (small : (terminalSpokes a i false).card≤m-1) : 2≤(rareDistances S).card := by
  obtain ⟨O,shell⟩ := common_circle_of_local_palette D a inside pairs upper i
    (terminalSpokes a i false) small (by
      intro b t diff
      cases b
      · exact terminal_spoke_mem false t diff
      · exact same.symm ▸ terminal_spoke_mem true t diff)
  exact three_unmatched_concentric S m many size D a inside pairs upper O shell

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.matching_terminal_twins
#print axioms Erdos132.NearPerfectMatching.three_unmatched_terminal_alternative
#print axioms Erdos132.NearPerfectMatching.terminal_spokes_lower
#print axioms Erdos132.NearPerfectMatching.three_unmatched_equal_small_terminals
