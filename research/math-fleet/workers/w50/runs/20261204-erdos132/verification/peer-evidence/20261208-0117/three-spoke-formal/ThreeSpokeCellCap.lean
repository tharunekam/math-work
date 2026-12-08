import ThreeSpokeSixNormalized
import ThreeSpokeCells

namespace Erdos132.ThreeSpokeSixSlots
open Finset Erdos132.PlanarGram Erdos132.ThreeSpokeProfiles

/-- The known-palette cap needs just one normalized short child. -/
theorem cell_cap_at (S : Finset Plane) (g : Plane→Fin 4) {c : ℝ} (pc : 0<c)
    (q : Bool) (small : ∀k,(S.filter (fun x=>g x=k)).card≤3)
    (inside : ∀x∈S,∀y∈S,x≠y→g x=g y→c^2*sqDist x y=1 ∨ c^2*sqDist x y=3)
    (outside : ∀x∈S,∀y∈S,g x≠g y→c^2*sqDist x y∈levels q)
    (d : Fin 4) (v : Fin 3→Plane) (vi : Function.Injective v)
    (vp : ∀i,v i∈S ∧ g (v i)=d)
    (short : ∃i j,i≠j ∧ c^2*sqDist (v i) (v j)=1) : S.card≤9 := by
  classical
  let V (i : Fin 3) := c • v i
  obtain ⟨i,j,ij,eq⟩ := short
  have sh : ∃i j,i≠j ∧ sqDist (V i) (V j)=1 :=
    ⟨i,j,ij,by simpa only [V,ThreeSpokeCells.scaled] using eq⟩
  obtain ⟨h,a,b,e,frame⟩ := ThreeSpokeCells.identify V (fun i j ne=>by
    simpa only [V,ThreeSpokeCells.scaled] using inside _ (vp i).1 _ (vp j).1
      (fun eq=>ne (vi eq)) ((vp i).2.trans (vp j).2.symm)) sh
  let F := S.filter (fun x=>g x=d)
  let Y := S \ F
  let T := Y.image (fun x=>c • x)
  have site {x : Plane} (hx : x∈Y) : x∈S ∧ g x≠d := by
    obtain ⟨mem,notIn⟩ := mem_sdiff.mp hx
    exact ⟨mem,fun eq=>notIn (mem_filter.mpr ⟨mem,eq⟩)⟩
  have spoke {x : Plane} (hx : x∈Y) (j : Fin 3) : sqDist (c • x) (V j)∈levels q := by
    have ne : g x≠g (v j) := fun eq=>(site hx).2 (eq.trans (vp j).2)
    simpa only [V,ThreeSpokeCells.scaled] using outside _ (site hx).1 _ (vp j).1 ne
  have cap : T.card≤6 := by
    apply normalized_card_le_six T h q (V a) (V b) (V e) frame
    · intro x hx z hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl
      exacts [spoke hu a,spoke hu b,spoke hu e]
    · intro x hx y hy ne
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      rw [ThreeSpokeCells.scaled]
      by_cases same : g u=g v
      · have uv : u≠v := fun eq=>ne (congrArg (fun p : Plane=>c • p) eq)
        rcases inside _ (site hu).1 _ (site hv).1 uv same with w|w
        · exact List.mem_cons.mpr (Or.inl w)
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl w))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (outside _ (site hu).1 _ (site hv).1 same))
  have inj : Function.Injective (fun x : Plane=>c • x) := by
    intro x y eq
    have t := congrArg (fun z : Plane=>c⁻¹ • z) eq
    simpa [smul_smul,pc.ne'] using t
  have card : T.card=Y.card := card_image_of_injective _ inj
  have count : Y.card+F.card=S.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have lim : F.card≤3 := small d
  omega

/-- The four-child set in a known palette has at most nine sites. The
point of the proof is to keep every outsider after choosing the pins. -/
theorem cell_cap (S : Finset Plane) (g : Plane→Fin 4) {c : ℝ} (pc : 0<c)
    (q : Bool) (small : ∀k,(S.filter (fun x=>g x=k)).card≤3)
    (occ : ∀k,∃x∈S,g x=k)
    (inside : ∀x∈S,∀y∈S,x≠y→g x=g y→c^2*sqDist x y=1 ∨ c^2*sqDist x y=3)
    (outside : ∀x∈S,∀y∈S,g x≠g y→c^2*sqDist x y∈levels q)
    (short : ∀(v : Fin 3→Plane), Function.Injective v→(∀i,v i∈S)→
      (∀i,g (v i)=g (v 0))→∃i j,i≠j ∧ c^2*sqDist (v i) (v j)=1) : S.card≤9 := by
  classical
  by_cases many : 9≤S.card
  · obtain ⟨d,v,_,_,vi,_,_,vp,_⟩ := ThreeSpokeSampling.from_four S g many small occ
    exact cell_cap_at S g pc q small inside outside d v vi vp
      (short v vi (fun k=>(vp k).1) (fun k=>(vp k).2.trans (vp 0).2.symm))
  · omega

#print axioms cell_cap_at
#print axioms cell_cap
end Erdos132.ThreeSpokeSixSlots
