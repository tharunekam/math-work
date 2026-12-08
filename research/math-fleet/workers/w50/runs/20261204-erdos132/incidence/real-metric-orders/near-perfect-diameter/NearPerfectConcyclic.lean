import RareDistanceDeletion
import NearPerfectCapacity
import SmallCardinalities
import NineTenComplete
import TwoUnmatchedBudget

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical
open OMA.S_erdos_132 (rareDistances)
open Erdos132.ScarceColourCover (Plane spectrum)

/-- A circle containing more than twice as many core sites as there are short
    distances must be centered at every site without a diameter partner. -/
theorem uncovered_is_center {S T : Finset Plane} {D R : ℝ} {O : Plane}
    (sub : T⊆S) (circle : ∀ p∈T, dist p O=R) (covered : ∀ p∈T, ∃ q∈T, dist p q=D)
    (many : 2*((spectrum S).erase D).card<T.card)
    (x : Plane) (xs : x∈S) (none : ∀ q∈S, dist x q≠D) : x=O := by
  classical
  by_contra outside
  let B := (spectrum S).erase D
  let squared := B.image (fun c : ℝ => c^2)
  have xt : x∉T := by
    intro h
    obtain ⟨q,hq,d⟩ := covered x h
    exact none q (sub hq) d
  have spoke (p : Plane) (pt : p∈T) : dist p x^2∈squared := by
    have ne : p≠x := fun eq => xt (eq ▸ pt)
    have distance : dist p x∈B := Finset.mem_erase.mpr
      ⟨fun eq => none p (sub pt) ((dist_comm x p).trans eq),
       Finset.mem_image.mpr ⟨(p,x),Finset.mem_offDiag.mpr ⟨sub pt,xs,ne⟩,rfl⟩⟩
    exact Finset.mem_image_of_mem _ distance
  have cap := Erdos132.NearPerfectGeometry.circle_palette_capacity T O x R squared outside circle spoke
  have lim : squared.card≤B.card := Finset.card_image_le
  change 2*B.card<T.card at many
  omega

/-- If all 2m matched sites are concyclic and occupy the minimal spectrum, fewer
    than m−1 external sites cannot sustain a configuration with only one rare hue. -/
theorem concyclic_short_budget_of_few_outside (S : Finset Plane) (m : ℕ) (many : 5≤m) (cover : S.card+1<3*m)
    (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S, ∀ q∈S, dist p q≤D) (O : Plane) (R : ℝ)
    (circle : ∀ p∈ends a, dist p O=R) (budget : ((spectrum S).erase D).card=m-1)
    (scarce : (rareDistances S).card≤1) : False := by
  classical
  let T := ends a
  let B := (spectrum S).erase D
  have sub : T⊆S := ends_subset inside
  have tsize : T.card=2*m := ends_card a
  have bsize : B.card=m-1 := budget
  have tcovered : ∀ p∈T, ∃ q∈T, dist p q=D := covered_ends pairs
  have strict : 2*B.card<T.card := by omega
  have cardLow := Finset.card_le_card sub
  by_cases all : ∀ x∈S, ∃ y∈S, dist x y=D
  · have low := Erdos132.DiametralSites.linear_bound upper all
    omega
  push_neg at all
  obtain ⟨X,xS,none⟩ := all
  have xO := uncovered_is_center sub circle tcovered strict X xS none
  have xT : X∉T := by
    intro h
    obtain ⟨q,hq,hit⟩ := tcovered X h
    exact none q (sub hq) hit
  let U := S.erase X
  have uS : U⊆S := Finset.erase_subset _ _
  have ucovered (z : Plane) (zu : z∈U) : ∃ v∈U, dist z v=D := by
    obtain ⟨nz,zS⟩ := Finset.mem_erase.mp zu
    have has : ∃ v∈S, dist z v=D := by
      by_contra! no
      exact nz ((uncovered_is_center sub circle tcovered strict z zS no).trans xO.symm)
    obtain ⟨v,vs,edge⟩ := has
    have nv : v≠X := by
      rintro rfl
      exact none z zS ((dist_comm _ _).trans edge)
    exact ⟨v,Finset.mem_erase.mpr ⟨nv,vs⟩,edge⟩
  have xdiff : X∈S\T := Finset.mem_sdiff.mpr ⟨xS,xT⟩
  let W := (S\T).erase X
  have fewLeft : W.card+1<B.card := by
    dsimp [W]
    rw [Finset.card_erase_of_mem xdiff,Finset.card_sdiff_of_subset sub,tsize,bsize]
    omega
  let F := insert R (W.image (fun p => dist p X))
  have fewSpokes : F.card<B.card := by
    have ins := Finset.card_insert_le R (W.image (fun p => dist p X))
    have im : (W.image (fun p => dist p X)).card≤W.card := Finset.card_image_le
    change (insert R (W.image (fun p => dist p X))).card<B.card
    omega
  have alt : ∃ c∈B, c∉F := by
    by_contra! every
    have subset : B⊆F := fun c hc => every c hc
    have low := Finset.card_le_card subset
    omega
  obtain ⟨c,hc,other⟩ := alt
  obtain ⟨cd,old⟩ := Finset.mem_erase.mp hc
  have missing (p : Plane) (pu : p∈U) : dist p X≠c := by
    obtain ⟨px,pS⟩ := Finset.mem_erase.mp pu
    intro hit
    apply other
    by_cases pt : p∈T
    · apply Finset.mem_insert.mpr
      left
      exact hit.symm.trans (xO.symm ▸ circle p pt)
    · have pother : p∈W := Finset.mem_erase.mpr ⟨px,Finset.mem_sdiff.mpr ⟨pS,pt⟩⟩
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨p,pother,hit⟩))
  have split (z : Plane) (zs : z∈S) : z∈U ∨ z=X := by
    by_cases eq : z=X
    · exact Or.inr eq
    · exact Or.inl (Finset.mem_erase.mpr ⟨eq,zs⟩)
  have rc := rare_of_absent_spokes uS split missing ucovered
    (fun p hp q hq => upper p (uS hp) q (uS hq)) old
  let i : Fin m := ⟨0,by omega⟩
  have ne : a (i,false)≠a (i,true) := fun eq => Bool.false_ne_true (congrArg Prod.snd (a.injective eq))
  have dp : 0<D := (pairs i) ▸ dist_pos.mpr ne
  have rd : D∈rareDistances S := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨(a (i,false),a (i,true)),Finset.mem_offDiag.mpr ⟨inside _,inside _,ne⟩,pairs i⟩,dp,
    Nat.div_le_of_le_mul (Erdos132.DiameterArc.diameter_edges S D dp upper)⟩
  exact cd ((Finset.card_le_one.mp scarce) c rc D rd)

/-- If a circle contains all 2m matched sites and there are m−1 short
    distances, at most two outside sites cannot sustain a one-rare configuration. -/
theorem concyclic_short_budget (S : Finset Plane) (m : ℕ) (many : 5≤m) (cover : S.card≤2*m+2)
    (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S, ∀ q∈S, dist p q≤D) (O : Plane) (R : ℝ)
    (circle : ∀ p∈ends a, dist p O=R) (budget : ((spectrum S).erase D).card=m-1)
    (scarce : (rareDistances S).card≤1) : False :=
  concyclic_short_budget_of_few_outside S m many (by omega) D a inside pairs upper O R circle budget scarce

/-- Two unmatched sites force the canonical rare-distance conclusion if the
    matched endpoints are concyclic. No other diameter edges are restricted. -/
theorem two_unmatched_concyclic_large (S : Finset Plane) (m : ℕ) (many : 5≤m) (size : S.card=2*m+2)
    (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S, ∀ q∈S, dist p q≤D)
    (O : Plane) (R : ℝ) (circle : ∀ p∈ends a, dist p O=R) :
    2≤(rareDistances S).card := by
  by_contra! fail
  have scarce : (rareDistances S).card≤1 := by omega
  obtain ⟨budget,_,_⟩ := two_extra_budget (by omega) size D a inside pairs upper scarce
  exact concyclic_short_budget S m many size.le D a inside pairs upper O R circle budget scarce

theorem two_unmatched_concyclic (S : Finset Plane) (m : ℕ) (size : S.card=2*m+2) (many : 5≤S.card)
    (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S, ∀ q∈S, dist p q≤D)
    (O : Plane) (R : ℝ) (circle : ∀ p∈ends a, dist p O=R) : 2≤(rareDistances S).card := by
  by_cases large : 5≤m
  · exact two_unmatched_concyclic_large S m large size D a inside pairs upper O R circle
  by_cases small : S.card≤8
  · exact Erdos132.SmallCardinalities.five_through_eight S many small
  · exact (Erdos132.NineTenComplete.nine_and_ten.2 S (by omega)).2

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.uncovered_is_center
#print axioms Erdos132.NearPerfectMatching.concyclic_short_budget_of_few_outside
#print axioms Erdos132.NearPerfectMatching.concyclic_short_budget
#print axioms Erdos132.NearPerfectMatching.two_unmatched_concyclic_large
#print axioms Erdos132.NearPerfectMatching.two_unmatched_concyclic
