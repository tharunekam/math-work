import DiameterObserverRegularChart
import ThreeUnmatched

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical
open OMA.S_erdos_132 (rareDistances)
open Erdos132.ScarceColourCover (Plane spectrum)

/-- If an extremal convex even core attains the global diameter, its physical
circumcenter is the only possible outsider without a diameter to the core. -/
theorem extremal_core_observer {m : ℕ} (many : 6≤m) (S T : Finset Plane)
    (sub : T⊆S) (size : T.card=2*m) (conv : ConvexIndependent ℝ ((↑) : (T : Set Plane) → Plane))
    (hues : (spectrum T).card=m) (palette : (spectrum S).card=m+1) (D : ℝ)
    (upper : ∀x∈S,∀y∈S,dist x y≤D) (attained : ∃x∈T,∃y∈T,dist x y=D) :
    ∃ (O : Plane) (R : ℝ), (∀p∈T,dist p O=R) ∧
      ∀x∈S,x∉T → (∀z∈T,dist z x≠D) → x=O := by
  classical
  have extreme (p : Plane) (hp : p∈T) : p ∉ convexHull ℝ (↑(T.erase p) : Set Plane) := by
    simpa only [Finset.coe_erase] using (convexIndependent_set_iff_notMem_convexHull_sdiff.mp conv) p hp
  have even : Even T.card := ⟨m,by omega⟩
  have count : (T.offDiag.image (fun q => dist q.1 q.2)).card=T.card/2 := by
    change (spectrum T).card=T.card/2
    omega
  have chart : ∃ n, E51.IsRegularArc n (2*m) T ∧ (n=2*m ∨ n=2*m+1) := by
    rcases E133.rEven T extreme even (by omega) count with full|punct
    · exact ⟨2*m,size ▸ full,Or.inl rfl⟩
    · exact ⟨2*m+1,size ▸ punct,Or.inr rfl⟩
  obtain ⟨n,arc,side⟩ := chart
  obtain ⟨O,f,r,rpos,scale,fO,unit,shape⟩ := physical_regular_chart (by omega) T size arc side
  refine ⟨O,1/r,?_,?_⟩
  · intro p hp
    have e := scale p O
    rw [fO,dist_zero_right,unit p hp] at e
    exact (eq_div_iff_mul_eq rpos.ne').mpr ((mul_comm _ _).trans e.symm)
  · intro x hx out absent
    exact similarity_diameter_free_center m n many S T sub size f r rpos scale shape unit O fO
      palette D upper attained x hx out absent

/-- With three sites outside a large diameter matching, a core with only m
distinct distances forces the two-rare conclusion in the original configuration. -/
theorem three_unmatched_extremal_core (S : Finset Plane) (m : ℕ) (many : 6≤m)
    (size : S.card=2*m+3) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀p∈S,∀q∈S,dist p q≤D) (hues : (spectrum (ends a)).card=m) :
    2≤(rareDistances S).card := by
  classical
  by_contra! fail
  have scarce : (rareDistances S).card≤1 := by omega
  obtain ⟨count,_⟩ := three_unmatched_surplus S m (by omega) size D a inside pairs upper scarce
  let T := ends a
  let B := (spectrum S).erase D
  have sub : T⊆S := ends_subset inside
  have tsize : T.card=2*m := ends_card a
  have cap : ∀p∈T,∀q∈T,dist p q≤D := fun p hp q hq=>upper p (sub hp) q (sub hq)
  have covered : ∀p∈T,∃q∈T,dist p q=D := covered_ends pairs
  let i : Fin m := ⟨0,by omega⟩
  have nev : a (i,false)≠a (i,true) := fun e=>Bool.false_ne_true (congrArg Prod.snd (a.injective e))
  have dp : 0<D := (pairs i) ▸ dist_pos.mpr nev
  have dmem : D∈spectrum S := Finset.mem_image.mpr
    ⟨(a (i,false),a (i,true)),Finset.mem_offDiag.mpr ⟨inside _,inside _,nev⟩,pairs i⟩
  have bsize : B.card=m := by dsimp only [B]; rw [Finset.card_erase_of_mem dmem,count] <;> omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0<T.card by omega)
  obtain ⟨q,hq,pq⟩ := covered p hp
  obtain ⟨O,R,circle,observer⟩ := extremal_core_observer many S T sub tsize
    (covered_convexIndependent cap covered) hues count D upper ⟨p,hp,q,hq,pq⟩
  have uniqueCenter (x : Plane) (xs : x∈S) (none : ∀q∈S,dist x q≠D) : x=O := by
    have xt : x∉T := by
      intro member
      obtain ⟨v,hv,e⟩ := covered x member
      exact none v (sub hv) e
    exact observer x xs xt (fun v hv e=>none v (sub hv) ((dist_comm x v).trans e))
  by_cases all : ∀ x∈S, ∃ y∈S, dist x y=D
  · have low := Erdos132.DiametralSites.linear_bound upper all
    omega
  push_neg at all
  obtain ⟨X,xS,none⟩ := all
  have xO := uniqueCenter X xS none
  have xT : X∉T := by
    intro h
    obtain ⟨q,hq,edge⟩ := covered X h
    exact none q (sub hq) edge
  let U := S.erase X
  have small : U⊆S := Finset.erase_subset _ _
  have ucovered (z : Plane) (zu : z∈U) : ∃v∈U,dist z v=D := by
    obtain ⟨ne,zS⟩ := Finset.mem_erase.mp zu
    have has : ∃v∈S,dist z v=D := by
      by_contra! no
      exact ne ((uniqueCenter z zS no).trans xO.symm)
    obtain ⟨v,vs,e⟩ := has
    have away : v≠X := by
      rintro rfl
      exact none z zS ((dist_comm _ _).trans e)
    exact ⟨v,Finset.mem_erase.mpr ⟨away,vs⟩,e⟩
  have xdiff : X∈S\T := Finset.mem_sdiff.mpr ⟨xS,xT⟩
  let W := (S\T).erase X
  let F := insert R (W.image (fun z=>dist z X))
  have bound : F.card<B.card := by
    have cardW : W.card=2 := by
      dsimp only [W]
      rw [Finset.card_erase_of_mem xdiff,Finset.card_sdiff_of_subset sub,size,tsize]
      omega
    have ins := Finset.card_insert_le R (W.image (fun z=>dist z X))
    have im : (W.image (fun z=>dist z X)).card≤W.card := Finset.card_image_le
    dsimp only [F]
    omega
  obtain ⟨c,hc,away⟩ : ∃c∈B,c∉F := by
    by_contra! all
    have le := Finset.card_le_card (show B⊆F from fun c h=>all c h)
    omega
  have missing (z : Plane) (hz : z∈U) : dist z X≠c := by
    obtain ⟨ne,zS⟩ := Finset.mem_erase.mp hz
    intro hit
    apply away
    by_cases h : z∈T
    · exact Finset.mem_insert.mpr (Or.inl (hit.symm.trans (xO.symm ▸ circle z h)))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
        ⟨z,Finset.mem_erase.mpr ⟨ne,Finset.mem_sdiff.mpr ⟨zS,h⟩⟩,hit⟩))
  have split (z : Plane) (hz : z∈S) : z∈U ∨ z=X := by
    by_cases e : z=X
    · exact Or.inr e
    · exact Or.inl (Finset.mem_erase.mpr ⟨e,hz⟩)
  obtain ⟨cd,old⟩ := Finset.mem_erase.mp hc
  have cr := rare_of_absent_spokes small split missing ucovered (fun p hp q hq=>upper p (small hp) q (small hq)) old
  have dr : D∈rareDistances S := Finset.mem_filter.mpr ⟨dmem,dp,Nat.div_le_of_le_mul
    (Erdos132.DiameterArc.diameter_edges S D dp upper)⟩
  exact cd ((Finset.card_le_one.mp scarce) c cr D dr)


/-- A putative one-rare set with three unmatched sites already realizes its
entire m+1 length palette on the matched endpoint subset. -/
theorem three_unmatched_core_spectrum (S : Finset Plane) (m : ℕ) (many : 6≤m)
    (size : S.card=2*m+3) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀p∈S,∀q∈S,dist p q≤D) (scarce : (rareDistances S).card≤1) :
    spectrum (ends a)=spectrum S ∧ (spectrum (ends a)).card=m+1 := by
  classical
  obtain ⟨count,_⟩ := three_unmatched_surplus S m (by omega) size D a inside pairs upper scarce
  have sub := ends_subset inside
  have cov := covered_ends pairs
  have cap : ∀p∈ends a,∀q∈ends a,dist p q≤D := fun p hp q hq=>upper p (sub hp) q (sub hq)
  have low := Erdos132.DiametralSites.linear_bound cap cov
  rw [Erdos132.DiametralSites.rare_eq_spectrum cap cov,ends_card] at low
  have inc : spectrum (ends a)⊆spectrum S := by
    intro c hc
    obtain ⟨⟨p,q⟩,h,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨pt,qt,neq⟩ := Finset.mem_offDiag.mp h
    exact Finset.mem_image.mpr ⟨(p,q),Finset.mem_offDiag.mpr ⟨sub pt,sub qt,neq⟩,rfl⟩
  have hi := Finset.card_le_card inc
  have notMin : (spectrum (ends a)).card≠m := by
    intro minCore
    have two := three_unmatched_extremal_core S m many size D a inside pairs upper minCore
    omega
  have same : (spectrum (ends a)).card=m+1 := by omega
  exact ⟨Finset.eq_of_subset_of_card_le inc (by omega),same⟩

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.extremal_core_observer
#print axioms Erdos132.NearPerfectMatching.three_unmatched_extremal_core
#print axioms Erdos132.NearPerfectMatching.three_unmatched_core_spectrum
