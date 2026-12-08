import ThreeSpokeNinePairs
import OMAStatements.S_erdos_132

namespace Erdos132.ThreeSpokeSixSlots
open Finset Erdos132.PlanarGram Erdos132.QuadraticPalette Erdos132.ThreeSpokeProfiles
open OMA.S_erdos_132 (pairMultiplicity)

private theorem mirror (s : ℝ) (x y : Plane) : lengthSq s x y=lengthSq s y x := by
  simp only [lengthSq,sqDist,dist_comm x y]

private theorem physical_eq {s : ℝ} (pos : 0<s) {e : ℝ} (good : 0≤e) (x y : Plane) :
    dist x y=Real.sqrt (e/s) ↔ lengthSq s x y=e := by
  have divpos : 0≤e/s := div_nonneg good pos.le
  constructor
  · intro eq
    rw [lengthSq,sqDist,eq,Real.sq_sqrt divpos]
    field_simp [pos.ne']
  · intro eq
    have val : (dist x y)^2=e/s := (eq_div_iff pos.ne').mpr
      ((mul_comm _ _).trans eq)
    rw [←val,Real.sqrt_sq dist_nonneg]

private theorem scalar_iff {v : ℝ} {z d : K} (eq : v=ev z) :
    decide (z=d)=true ↔ v=ev d := by
  rw [decide_eq_true_eq,eq]
  exact ⟨congrArg ev,ev_inj⟩

theorem nodes_hit_iff (T : Finset Code) {s : ℝ} {h : Shape} {q : Bool} (loc : Node→Plane)
    (F : Pins s h q (loc (.inl 0)) (loc (.inl 1)) (loc (.inl 2)))
    (S : ∀p∈T,Spoke s q (loc (.inl 0)) (loc (.inl 1)) (loc (.inl 2)) (loc (.inr p)) p)
    (u v : Node) (hu : u∈nodes T) (hv : v∈nodes T) (ne : u≠v) (d : K) :
    nodeHit h q d u v=true ↔ lengthSq s (loc u) (loc v)=ev d := by
  have ins (p : Code) (m : (Sum.inr p : Node)∈nodes T) : p∈T := by simpa [nodes] using m
  have sp (p : Code) (m : p∈T) (i : Fin 3) :
      lengthSq s (loc (.inr p)) (loc (.inl i))=ev (spokeValue q i p) := by
    obtain ⟨x,y,z⟩ := S p m
    fin_cases i <;> simp_all [spokeValue]
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      apply scalar_iff
      have a := F.first
      have b := F.second
      have c := F.third
      have ar := (mirror s (loc (.inl 1)) (loc (.inl 0))).trans a
      have br := (mirror s (loc (.inl 2)) (loc (.inl 0))).trans b
      have cr := (mirror s (loc (.inl 2)) (loc (.inl 1))).trans c
      fin_cases i <;> fin_cases j <;> simp_all [pinValue]
    | inr p =>
      exact scalar_iff ((mirror s _ _).trans (sp p (ins p hv) i))
  | inr p =>
    cases v with
    | inl j => exact scalar_iff (sp p (ins p hu) j)
    | inr z => exact hit_iff F (S p (ins p hu)) (S z (ins z hv)) d

theorem multiplicity_eq (T : Finset Code) {s : ℝ} (pos : 0<s) {h : Shape} {q : Bool}
    (loc : Node→Plane) (inj : Set.InjOn loc ↑(nodes T))
    (F : Pins s h q (loc (.inl 0)) (loc (.inl 1)) (loc (.inl 2)))
    (S : ∀p∈T,Spoke s q (loc (.inl 0)) (loc (.inl 1)) (loc (.inl 2)) (loc (.inr p)) p)
    (d : K) (nonneg : 0≤ev d) :
    pairMultiplicity ((nodes T).image loc) (Real.sqrt (ev d/s))=nodeCount h q T d := by
  classical
  let E := (nodes T).offDiag.filter (fun e=>nodeHit h q d e.1 e.2)
  let A := (nodes T).image loc
  let G := A.offDiag.filter (fun e=>dist e.1 e.2=Real.sqrt (ev d/s))
  have card : E.card=G.card := by
    apply card_bij (fun e _=>(loc e.1,loc e.2))
    · intro e he
      obtain ⟨off,hit⟩ := mem_filter.mp he
      obtain ⟨x,y,ne⟩ := mem_offDiag.mp off
      have eq := (nodes_hit_iff T loc F S _ _ x y ne d).mp hit
      exact mem_filter.mpr ⟨mem_offDiag.mpr
        ⟨mem_image_of_mem _ x,mem_image_of_mem _ y,fun w=>ne (inj x y w)⟩,
        (physical_eq pos nonneg _ _).mpr eq⟩
    · intro e he f hf eq
      obtain ⟨ex,ey,_⟩ := mem_offDiag.mp (mem_filter.mp he).1
      obtain ⟨fx,fy,_⟩ := mem_offDiag.mp (mem_filter.mp hf).1
      exact Prod.ext (inj ex fx (congrArg Prod.fst eq)) (inj ey fy (congrArg Prod.snd eq))
    · rintro ⟨x,y⟩ he
      obtain ⟨off,length⟩ := mem_filter.mp he
      obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp off
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      have ij : i≠j := fun w=>ne (congrArg loc w)
      exact ⟨(i,j),mem_filter.mpr ⟨mem_offDiag.mpr ⟨hi,hj,ij⟩,
        (nodes_hit_iff T loc F S _ _ hi hj ij d).mpr ((physical_eq pos nonneg _ _).mp length)⟩,rfl⟩
  change G.card/2=E.card/2
  rw [card]

#print axioms nodes_hit_iff
#print axioms multiplicity_eq
end Erdos132.ThreeSpokeSixSlots
