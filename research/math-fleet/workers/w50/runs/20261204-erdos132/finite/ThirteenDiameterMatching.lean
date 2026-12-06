import ThirteenFrequency
import MatchingLabels
import DiameterCount

namespace Erdos132.ThirteenDiameterMatching

open Finset
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.OddScarceCore (MatchingOn)
open scoped Classical

/-- The linear functional in the direction from q to p, evaluated at x. -/
def projection (p q x : Plane) : ℝ := (p 0-q 0)*x 0+(p 1-q 1)*x 1

/-- The far endpoint p of a diameter based at q is the unique strict maximizer
of the directed projection on the entire configuration. -/
theorem strict_projection {A : Finset Plane} {p q : Plane} {D : ℝ}
    (hq : q∈A) (pq : dist p q=D) (upper : ∀ x∈A, ∀ y∈A, dist x y ≤ D)
    {x : Plane} (hx : x∈A) (ne : x≠p) :
    projection p q x < projection p q p := by
  have radius : dist x q ≤ dist p q := by rw [pq]; exact upper x hx q hq
  have bound : (dist x q)^2 ≤ (dist p q)^2 :=
    (sq_le_sq₀ dist_nonneg dist_nonneg).mpr radius
  have strict : 0 < (dist x p)^2 := sq_pos_of_pos (dist_pos.mpr ne)
  rw [Erdos132.DiameterArc.dist_sq_coords,Erdos132.DiameterArc.dist_sq_coords] at bound
  rw [Erdos132.DiameterArc.dist_sq_coords] at strict
  unfold projection
  nlinarith only [bound,strict]

def mate (e : Fin 4 × Bool) : Fin 4 × Bool := (e.1,!e.2)

/-- In the seven-length, thirteen-site no-ten-core case, the two scarce
lengths are four-edge matchings. Eight different sites are strictly exposed
by the four diameter directions; the other five lengths occur exactly fourteen times. -/
theorem critical_exposed {A : Finset Plane} (size : A.card=13) (levels : (spectrum A).card=7)
    (few : (rareDistances A).card ≤ 2)
    (noTen : ¬∃ B ⊆ A, B.card=10 ∧ (spectrum B).card≤6) :
    ∃ D t : ℝ, 0<D ∧ t<D ∧ rareDistances A={D,t} ∧
      pairMultiplicity A D=4 ∧ pairMultiplicity A t=4 ∧ MatchingOn A D ∧ MatchingOn A t ∧
      (∀ x∈A, ∀ y∈A, dist x y≤D) ∧
      (∀ d∈spectrum A, d∉rareDistances A → pairMultiplicity A d=14) ∧
      ∃ g : (Fin 4 × Bool) ↪ Plane,
        (∀ e, g e ∈ A) ∧ (∀ e, dist (g e) (g (mate e))=D) ∧
        (∀ e, ∀ x∈A, x≠g e → projection (g e) (g (mate e)) x < projection (g e) (g (mate e)) (g e)) ∧
        ∀ x∈A, ∀ y∈A, x≠y →
          (dist x y=D ↔ ∃ i, (g (i,false)=x ∧ g (i,true)=y) ∨ (g (i,false)=y ∧ g (i,true)=x)) := by
  classical
  obtain ⟨u,v,uv,classes,mu,mv,matchU,matchV⟩ :=
    (Erdos132.OddScarceCore.thirteen_dichotomy size levels.ge few).resolve_left noTen
  have nonempty : (spectrum A).Nonempty := Finset.card_pos.mp (by omega)
  let D := (spectrum A).max' nonempty
  have realized : D ∈ spectrum A := max'_mem _ _
  obtain ⟨⟨a,b⟩,off,value⟩ := mem_image.mp realized
  change dist a b=D at value
  have pos : 0<D := value ▸ dist_pos.mpr (mem_offDiag.mp off).2.2
  have upper (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) : dist x y ≤ D := by
    by_cases eq : x=y
    · simpa [eq] using pos.le
    · have seen : dist x y ∈ spectrum A :=
        mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,eq⟩,rfl⟩
      exact le_max' (spectrum A) (dist x y) seen
  have rare : D∈rareDistances A := mem_filter.mpr ⟨realized,Erdos132.CollinearRare.realized_pos realized,
    Nat.div_le_of_le_mul (Erdos132.DiameterArc.diameter_edges A D pos upper)⟩
  have which : D=u ∨ D=v := by simpa only [classes,mem_insert,mem_singleton] using rare
  obtain ⟨t,ne,new,md,mt,matchD,matchT⟩ :
      ∃ t, D≠t ∧ rareDistances A={D,t} ∧ pairMultiplicity A D=4 ∧ pairMultiplicity A t=4 ∧
        MatchingOn A D ∧ MatchingOn A t := by
    rcases which with one|two
    · rw [one]
      exact ⟨v,uv,classes,mu,mv,matchU,matchV⟩
    · rw [two]
      refine ⟨u,Ne.symm uv,?_,mv,mu,matchV,matchU⟩
      rw [classes]
      ext z
      simp only [mem_insert,mem_singleton,or_comm]
  have rareT : t∈rareDistances A := by rw [new]; simp
  have tD : t<D := lt_of_le_of_ne (le_max' _ _ (mem_filter.mp rareT).1) (Ne.symm ne)
  obtain ⟨g,inside,pairs,allPairs⟩ := Erdos132.MatchingLabels.number_edges matchD md
  have pair (e : Fin 4 × Bool) : dist (g e) (g (mate e))=D := by
    rcases e with ⟨i,b⟩
    cases b
    · exact pairs i
    · exact (dist_comm _ _).trans (pairs i)
  refine ⟨D,t,pos,tD,new,md,mt,matchD,matchT,upper,?_,g,inside,pair,?_,allPairs⟩
  · exact fun d hd common => Erdos132.ThirteenFrequency.heavy_fourteen size levels ne new md mt hd common
  · exact fun e x hx diff => strict_projection (inside (mate e)) (pair e) upper hx diff

end Erdos132.ThirteenDiameterMatching
#print axioms Erdos132.ThirteenDiameterMatching.strict_projection
#print axioms Erdos132.ThirteenDiameterMatching.critical_exposed
