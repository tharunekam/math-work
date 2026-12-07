import QuadrilateralScaleWitness

namespace Erdos132.FiniteQuadrilateralWitness
open Erdos132.PlanarGram Erdos132.QuadraticPaletteSites Erdos132.QuadraticPalettePlane
open Erdos132.ConjugatePalettePlane Erdos132.PhysicalScaleSeparation
open Erdos132.FiniteScaleSeparation Erdos132.QuadrilateralScaleWitness Finset
open scoped Classical

private theorem subset_comp {A B : Finset Plane} (sub : B⊆A) (M : Finset ℝ) {h : ℝ}
    (hc : Comparison A M h) : Comparison B M h := by
  obtain ⟨g,row⟩ := hc
  refine ⟨g,fun e he => row e ?_⟩
  obtain ⟨a,b,ne⟩ := mem_offDiag.mp he
  exact mem_offDiag.mpr ⟨sub a,sub b,ne⟩

private theorem erased (A : Finset Plane) (M : Finset ℝ) (h : ℝ) :
    Comparison A (M.erase 0) h ↔ Comparison A M h := by
  have tag (e : Plane×Plane) (he : e∈A.offDiag) : dist e.1 e.2∈M.erase 0 ↔ dist e.1 e.2∈M := by
    exact mem_erase.trans ⟨And.right,fun v => ⟨(dist_pos.mpr (mem_offDiag.mp he).2.2).ne',v⟩⟩
  constructor <;> rintro ⟨g,rows⟩ <;> exact ⟨g,fun e he => by simpa only [tag e he] using rows e he⟩

private theorem local_model (A : Finset Plane) (N : Finset ℝ) {K : Subfield ℝ} (P : Model A K 1)
    (site : P.site=Subtype.val) (colour : ∀i j,P.colour i j=decide (dist i.val j.val∈N))
    (S : Finset A) (t : ℝ) (comp : Comparison (S.image Subtype.val) N t) :
    Realizes (restriction P S) t := by
  classical
  obtain ⟨g,row⟩ := comp
  have weight (i j : A) : P.unit*sqDist i.val j.val=(P.weight i j:ℝ) := by
    have orig := P.realized i j
    cases tag : P.colour i j <;> simpa only [tag,if_true,Bool.false_eq_true,if_false,one_mul,site,lengthSq] using orig
  refine ⟨P.unit,P.unit_pos,fun i : S => g i.val.val,?_⟩
  intro i j
  have actual : sqDist (g i.val.val) (g j.val.val)=if P.colour i.val j.val
      then t*sqDist i.val.val j.val.val else sqDist i.val.val j.val.val := by
    by_cases same : i=j
    · subst j
      simp [sqDist]
    · have hit (v : S) : v.val.val∈S.image Subtype.val := mem_image.mpr ⟨v.val,v.property,rfl⟩
      have ne : i.val.val≠j.val.val := fun eq => same (Subtype.ext (Subtype.ext eq))
      have diff := row (i.val.val,j.val.val) (mem_offDiag.mpr ⟨hit i,hit j,ne⟩)
      simpa only [colour,decide_eq_true_eq] using diff
  change P.unit*sqDist (g i.val.val) (g j.val.val)=profile P t i.val j.val
  rw [actual]
  cases tag : P.colour i.val j.val with
  | false =>
    simpa only [profile,tag,Bool.false_eq_true,if_false] using weight i.val j.val
  | true =>
    simp only [profile,tag,if_true]
    calc
      _ = t*(P.unit*sqDist i.val.val j.val.val) := by ring
      _ = _ := by rw [weight]

/-- A four-point subset of the original set detects every possible scaling
of its marked squared distances once the full set admits a nontrivial one. -/
theorem physical (A : Finset Plane) (M : Finset ℝ) (size : 6≤A.card)
    (fixed : ∃e∈A.offDiag,dist e.1 e.2∉M) (varies : ∃e∈A.offDiag,dist e.1 e.2∈M)
    {h : ℝ} (positive : 0<h) (ne : h≠1) (second : Comparison A M h) :
    ∃B : Finset Plane,B⊆A ∧ B.card=4 ∧
      ∀t : ℝ,0<t→(Comparison B M t ↔ Comparison A M t) := by
  classical
  let N := M.erase 0
  obtain ⟨e,ea,no⟩ := fixed
  obtain ⟨f,fa,yes⟩ := varies
  have ord : dist e.1 e.2∉N := fun h => no (mem_erase.mp h).2
  have marked : dist f.1 f.2∈N := mem_erase.mpr ⟨(dist_pos.mpr (mem_offDiag.mp fa).2.2).ne',yes⟩
  obtain ⟨P,site,col,both,six,inj⟩ := FiniteForeignPalette.model A N (⊤ : Subfield ℝ) 1 size
    (by norm_num) (by simp [N]) ⟨e,ea,ord⟩ ⟨f,fa,marked⟩ (fun _ _ _ => by simp) (fun _ _ _ => by simp)
  have realH : Realizes P h := by
    simpa only [mul_one] using to_model A N P site col h ((erased A M h).mpr second)
  obtain ⟨S,card,capture⟩ := exact_four P (by norm_num) positive ne.symm realH both six inj
  let B := S.image Subtype.val
  have sub : B⊆A := by
    intro q inB
    obtain ⟨u,_,rfl⟩ := mem_image.mp inB
    exact u.property
  have count : B.card=4 := (card_image_of_injective S Subtype.val_injective).trans card
  refine ⟨B,sub,count,fun t tp => ⟨?_,subset_comp sub M⟩⟩
  intro localR
  have small := local_model A N P site col S t ((erased B M t).mpr localR)
  have whole :=  (capture t tp).mp small
  rcases UniversalScaleSeparation.at_most_one_new P (by norm_num) positive tp ne.symm realH whole both six inj
    with rfl|rfl
  · exact ⟨id,fun p _ => by simp⟩
  · exact second

end Erdos132.FiniteQuadrilateralWitness
#print axioms Erdos132.FiniteQuadrilateralWitness.physical
