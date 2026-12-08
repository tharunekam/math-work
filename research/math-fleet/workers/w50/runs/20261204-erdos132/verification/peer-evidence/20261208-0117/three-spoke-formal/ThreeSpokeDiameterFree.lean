import ThreeSpokeKeepPair
import ThreeSpokeFourLengths
import ThreeSpokeLongExclusion

namespace Erdos132.ThreeSpokeDiameterFree
open Finset Erdos132.PlanarGram
open Erdos132.ThreeSpokeLongProfiles
open Erdos132.ThreeSpokeBatch
open scoped Classical

private theorem encode {d l B t : ℝ} (mem : d∈([l,l+B,l+B*t]:List ℝ)) :
    ∃k : Fin 3,d=l+B*(offset k).atReal t := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with eq|eq|eq
  · exact ⟨0,by simpa [offset,E.atReal] using eq⟩
  · exact ⟨1,by simpa [offset,E.atReal] using eq⟩
  · exact ⟨2,by simpa [offset,E.atReal] using eq⟩

/-- A triple of the larger internal side forces every internal unordered
pair to use that same side, when all four children and at least nine sites
are present and there are at most three distinct cross distances. -/
theorem homogeneous_of_long_child (S : Finset Plane) (g : Plane→Fin 4) {c : ℝ} (pc : 0<c)
    (many : 9≤S.card) (small : ∀k,(S.filter (fun x=>g x=k)).card≤3)
    (occ : ∀k,∃x∈S,g x=k) (few : (crossLengths S g).card≤3)
    (inside : ∀x∈S,∀y∈S,x≠y→g x=g y→c^2*sqDist x y=1 ∨ c^2*sqDist x y=3)
    (v : Fin 3→Plane) (vi : Function.Injective v) (d : Fin 4)
    (vm : ∀i,v i∈S ∧ g (v i)=d)
    (long : ∀i j : Fin 3,i≠j→c^2*sqDist (v i) (v j)=3) :
    ∀p∈S,∀q∈S,p≠q→g p=g q→c^2*sqDist p q=3 := by
  classical
  let F := S.filter (fun x=>g x=d)
  let V := (univ : Finset (Fin 3)).image v
  have vf : V⊆F := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr (vm i)
  have size : V.card=3 := by
    rw [show V=(univ : Finset (Fin 3)).image v from rfl,card_image_of_injective _ vi]
    decide
  have equal : V=F := eq_of_subset_of_card_le vf ((small d).trans_eq size.symm)
  let T := S \ F
  have count : T.card+F.card=S.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have rem : 6≤T.card := by have h : F.card≤3 := small d; omega
  let label (x : Plane) : Fin 3 :=
    if h : g x≠d then Classical.choose (Fin.exists_succAbove_eq h) else 0
  have decoded {x : Plane} (hx : x∈T) : g x=d.succAbove (label x) := by
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
    have ne : g x≠d := fun eq=>hn (mem_filter.mpr ⟨hs,eq⟩)
    simpa only [label,dif_pos ne] using (Classical.choose_spec (Fin.exists_succAbove_eq ne)).symm
  have all (k : Fin 3) : ∃x∈T,label x=k := by
    obtain ⟨x,hx,eq⟩ := occ (d.succAbove k)
    have ht : x∈T := mem_sdiff.mpr ⟨hx,fun h=>Fin.succAbove_ne d k (eq.symm.trans (mem_filter.mp h).2)⟩
    exact ⟨x,ht,Fin.succAbove_right_injective ((decoded ht).symm.trans eq)⟩
  intro p hp q hq ne same
  rcases inside p hp q hq ne same with short|large
  · exfalso
    by_cases eqd : g p=d
    · have pv : p∈V := equal.symm ▸ (mem_filter.mpr ⟨hp,eqd⟩ : p∈F)
      have qv : q∈V := equal.symm ▸ (mem_filter.mpr ⟨hq,same.symm.trans eqd⟩ : q∈F)
      obtain ⟨i,_,rfl⟩ := mem_image.mp pv
      obtain ⟨j,_,rfl⟩ := mem_image.mp qv
      have h := long i j (fun eq=>ne (congrArg v eq))
      linarith
    have pm : p∈T := mem_sdiff.mpr ⟨hp,fun h=>eqd (mem_filter.mp h).2⟩
    have qm : q∈T := mem_sdiff.mpr ⟨hq,fun h=>eqd (same.trans (mem_filter.mp h).2)⟩
    obtain ⟨X,xi,xm,sur,⟨i,ip⟩,⟨j,jq⟩⟩ := ThreeSpokeSampling.keep_six_pair T label rem all p q pm qm
    have extmem (k : Fin 6) := (mem_sdiff.mp (xm k)).1
    have xne (k : Fin 6) (j : Fin 3) : g (X k)≠g (v j) := by
      rw [decoded (xm k),(vm j).2]
      exact Fin.succAbove_ne _ _
    have scinj : Function.Injective (fun x : Plane=>c • x) := by
      intro x y eq
      have e := congrArg (fun z : Plane=>c⁻¹ • z) eq
      simpa [smul_smul,pc.ne'] using e
    let Z := fun k=>c • X k
    let a := c • v 0
    let b := c • v 1
    let e := c • v 2
    have shape : ShapeAt .equilateral a b e := by
      constructor
      · simpa [a,b,ThreeSpokeCells.scaled,Shape.r] using long 0 1 (by decide)
      · simpa [a,e,ThreeSpokeCells.scaled,Shape.s,Shape.r] using long 0 2 (by decide)
      · simpa [b,e,ThreeSpokeCells.scaled,Shape.third] using long 1 2 (by decide)
    obtain ⟨l,m,h,lm,mh,cover⟩ := ordered_cross_cover S g c few
    let B := m-l
    let t := (h-l)/B
    have bp : 0<B := sub_pos.mpr lm
    have middle : l+B=m := by dsimp [B]; ring
    have high : l+B*t=h := by dsimp [t]; field_simp [bp.ne'] <;> ring
    have tp : 1<t := (lt_div_iff₀ bp).mpr (by dsimp [B]; linarith)
    have enc (x : Plane) (hx : x∈S) (y : Plane) (hy : y∈S) (diff : g x≠g y) :
       ∃k : Fin 3,sqDist (c • x) (c • y)=l+B*(offset k).atReal t := by
      apply encode
      simpa only [middle,high,ThreeSpokeCells.scaled] using cover x hx y hy diff
    have codes (k : Fin 6) : ∃w : Code,Spokes a b e (Z k) l B t w := by
      obtain ⟨w0,z0⟩ := enc _ (extmem k) _ (vm 0).1 (xne k 0)
      obtain ⟨w1,z1⟩ := enc _ (extmem k) _ (vm 1).1 (xne k 1)
      obtain ⟨w2,z2⟩ := enc _ (extmem k) _ (vm 2).1 (xne k 2)
      exact ⟨(w0,w1,w2),z0,z1,z2⟩
    choose w hw using codes
    refine ThreeSpokeLongExclusion.no_unit_pair a b e Z (scinj.comp xi) w (label ∘ X) sur bp tp shape hw ?_ ?_ i j ?_ ?_
    · intro k m ne sameC
      have same' : g (X k)=g (X m) := (decoded (xm k)).trans
        ((congrArg (d.succAbove) sameC).trans (decoded (xm m)).symm)
      simpa only [Z,ThreeSpokeCells.scaled] using inside _ (extmem k) _ (extmem m)
        (fun eq=>ne (xi eq)) same'
    · intro k m diff
      have ne' : g (X k)≠g (X m) := fun eq=>diff (Fin.succAbove_right_injective
        (((decoded (xm k)).symm.trans eq).trans (decoded (xm m))))
      exact enc _ (extmem k) _ (extmem m) ne'
    · exact fun eq=>ne (ip.symm.trans ((congrArg X eq).trans jq))
    · simpa only [Z,ThreeSpokeCells.scaled,ip,jq] using short
  · exact large

theorem four_cross_distances (S : Finset Plane) (g : Plane→Fin 4) {c : ℝ} (pc : 0<c)
    (many : 10≤S.card) (small : ∀k,(S.filter (fun x=>g x=k)).card≤3)
    (inside : ∀x∈S,∀y∈S,x≠y→g x=g y→c^2*sqDist x y=1 ∨ c^2*sqDist x y=3) :
    4≤(crossLengths S g).card := by
  classical
  let Short := ∀(v : Fin 3→Plane),Function.Injective v→(∀i,v i∈S)→
    (∀i,g (v i)=g (v 0))→∃i j,i≠j ∧ c^2*sqDist (v i) (v j)=1
  by_cases yes : Short
  · exact four_cross_lengths S g pc many small inside yes
  by_contra! few
  have no : ¬(∀(v : Fin 3→Plane),Function.Injective v→(∀i,v i∈S)→
      (∀i,g (v i)=g (v 0))→∃i j,i≠j ∧ c^2*sqDist (v i) (v j)=1) := yes
  push_neg at no
  obtain ⟨v,vi,vm,onecol,notShort⟩ := no
  have long (i j : Fin 3) (ij : i≠j) : c^2*sqDist (v i) (v j)=3 :=
    (inside _ (vm i) _ (vm j) (fun eq=>ij (vi eq)) ((onecol i).trans (onecol j).symm)).resolve_left
      (notShort i j ij)
  let n (k : Fin 4) : Fin 4 := ⟨(S.filter (fun x=>g x=k)).card,Nat.lt_succ_of_le (small k)⟩
  have total : S.card=∑i,(n i).val := card_eq_sum_card_fiberwise (fun x _=>mem_univ (g x))
  have occ (k : Fin 4) : ∃x∈S,g x=k := by
    have h : 0<(S.filter (fun x=>g x=k)).card := four_occupied n (many.trans_eq total) k
    obtain ⟨x,hx⟩ := card_pos.mp h
    exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  have all := homogeneous_of_long_child S g pc (by omega) small occ (by omega) inside v vi (g (v 0))
    (fun i=>⟨vm i,onecol i⟩) long
  let C := c/Real.sqrt 3
  have root : 0<Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have normalized (x : Plane) (hx : x∈S) (y : Plane) (hy : y∈S) (ne : x≠y) (same : g x=g y) :
      C^2*sqDist x y=1 := by
    dsimp [C]
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3),div_mul_eq_mul_div,all x hx y hy ne same]
    norm_num
  have force := four_cross_lengths S g (div_pos pc root) many small
    (fun x hx y hy ne same=>Or.inl (normalized x hx y hy ne same))
    (fun z zi zm same=>⟨0,1,by decide,normalized _ (zm 0) _ (zm 1) (zi.ne (by decide)) (same 1).symm⟩)
  omega

#print axioms homogeneous_of_long_child
#print axioms four_cross_distances
end Erdos132.ThreeSpokeDiameterFree
