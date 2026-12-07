import NonagonArbitrary
import CircleSpokeDenseCriterion

namespace Erdos132.RegularNonagonExtension
open Finset NonagonCandidateGraph NonagonEvaluation
open CircleSpokeGrid CircleSpokePhysicalRows CircleSpokeDenseCriterion
open scoped Classical

noncomputable def ringSites (z : ℂ) : Finset ℂ := univ.image (fun i : Fin 9=>z^i.val)

private theorem from_vertex {z : ℂ} (hz : IsPrimitiveRoot z 9) {v : Z9} (mem : v∈vertices) :
    value z v∈ringSites z := by
  rw [vertex_list] at mem
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp mem
  exact mem_image.mpr ⟨i,mem_univ _,(root_value hz i).symm⟩

private theorem old_label {z : ℂ} (hz : IsPrimitiveRoot z 9) (e : Fin 9) (he : e∈halfSites 9) :
    ∃j : Fin 4, (dist 1 (z^e.val):ℂ)^2=value z (label j) := by
  obtain ⟨pos,top⟩:=half_bounds he
  let j : Fin 4:=⟨e.val-1,by omega⟩
  have idx : (⟨j.val+1,by omega⟩ : Fin 9)=e := Fin.ext (by dsimp [j];omega)
  refine ⟨j,?_⟩
  unfold label
  rw [idx,sq_value hz,one_value,root_value hz]

/-- A seven-distance configuration containing the nine roots can acquire
only the explicitly listed extra sites. -/
theorem captures {z : ℂ} (hz : IsPrimitiveRoot z 9) (A : Finset ℂ) (sub : ringSites z⊆A)
    (L : Finset ℝ) (few : L.card≤7)
    (labels : ∀u∈A,∀v∈A,u≠v→dist u v∈L) {x : ℂ} (hx : x∈A) (extra : x∉ringSites z) :
    ∃i : Fin 28, value z (candidate i)=x := by
  classical
  by_cases xc : x=0
  · exact ⟨0,by rw [xc];change value z zero=0;exact zero_value z⟩
  let f (j : Fin 9):=dist x (z^j.val)
  let chordAt (j : Fin 9):=dist 1 (z^j.val)
  let C:=(halfSites 9).image chordAt
  have rootMem (i : Fin 9) : z^i.val∈ringSites z := mem_image_of_mem _ (mem_univ i)
  have oneMem : (1:ℂ)∈A := sub (by simpa using rootMem 0)
  have count : C.card=4 := half_spectrum_card (by decide) hz
  have contains : C⊆L := by
    intro d hd
    obtain ⟨e,he,rfl⟩:=mem_image.mp hd
    have bounds:=half_bounds he
    have nz : (1:ℂ)≠z^e.val := (hz.pow_ne_one_of_pos_of_lt (by omega) e.isLt).symm
    exact labels _ oneMem _ (sub (rootMem e)) nz
  have every (j : Fin 9) : f j∈L := labels _ hx _ (sub (rootMem j)) (fun eq=>extra (eq.symm ▸ rootMem j))
  let all : Finset (Fin 9):=univ
  have misses : all.image f \ C⊆L \ C := by
    intro d hd
    obtain ⟨here,gone⟩:=mem_sdiff.mp hd
    obtain ⟨j,_,rfl⟩:=mem_image.mp here
    exact mem_sdiff.mpr ⟨every j,gone⟩
  have room:=card_le_card misses
  rw [card_sdiff_of_subset contains,count] at room
  have fiber:=unlisted_count all f C (real_fiber (by decide) hz x xc)
  have total:=all.card_filter_add_card_filter_not (fun j=>f j∈C)
  have nine : all.card=9 := by simp [all]
  have three : 2 < (all.filter (fun j=>f j∈C)).card := by omega
  obtain ⟨a,b,c,va,vb,vc,ab,ac,bc⟩:=Finset.two_lt_card_iff.mp three
  have tag (j : Fin 9) (h : j∈all.filter (fun j=>f j∈C)) :
      ∃e : Fin 4,(dist x (z^j.val):ℂ)^2=value z (label e) := by
    obtain ⟨k,hk,eq⟩:=mem_image.mp (mem_filter.mp h).2
    obtain ⟨e,atE⟩:=old_label hz k hk
    refine ⟨e,?_⟩
    change dist 1 (z^k.val)=dist x (z^j.val) at eq
    rw [←eq,atE]
  obtain ⟨i,pi⟩:=tag a va
  obtain ⟨j,pj⟩:=tag b vb
  obtain ⟨k,pk⟩:=tag c vc
  obtain ⟨v,mem,eq⟩:=NonagonCharts.arbitrary hz x a b c ab ac bc i j k pi pj pk
  rcases List.mem_append.mp mem with old|new
  · exact False.elim (extra (eq ▸ from_vertex hz old))
  · rw [candidate_list] at new
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp new
    exact ⟨i,eq⟩

private theorem from_pair {z : ℂ} (hz : IsPrimitiveRoot z 9) (A : Finset ℂ) (incl : ringSites z⊆A)
    (L : Finset ℝ) (few : L.card≤7) (labels : ∀u∈A,∀v∈A,u≠v→dist u v∈L)
    {i j : Fin 28} (xi : value z (candidate i)∈A) (xj : value z (candidate j)∈A)
    (oi : value z (candidate i)∉ringSites z) (oj : value z (candidate j)∉ringSites z)
    (different : value z (candidate i)≠value z (candidate j)) : accepts i j=true := by
  classical
  let codes:=(pairList i j).eraseDups.toFinset
  let target:=L.image (fun d=>(d:ℂ)^2)
  have realizes {u v : Z9} (a : value z u∈A) (b : value z v∈A) (ne : value z u≠value z v) :
      value z (sq u v)∈target :=
    mem_image.mpr ⟨_,labels _ a _ b ne,(sq_value hz u v).symm⟩
  have root_labels {y : Z9} (sy : y∈base) : value z y∈target := by
    obtain ⟨ys,nn⟩:=List.mem_filter.mp (List.mem_eraseDups.mp sy)
    obtain ⟨a,ha,bh⟩:=List.mem_flatMap.mp ys
    obtain ⟨b,hb,eq⟩:=List.mem_map.mp bh
    subst y
    apply realizes (incl (from_vertex hz ha)) (incl (from_vertex hz hb))
    intro same
    have physical : value z (sq a b)=value z zero := by rw [sq_value hz,same,dist_self,zero_value];norm_num
    have impossible:=injective hz physical
    simp [impossible,zero] at nn
  have spokes {a : Fin 28} (real : value z (candidate a)∈A) (off : value z (candidate a)∉ringSites z)
      {v : Z9} (mem : v∈hit a) : value z v∈target := by
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp mem
    exact realizes real (incl (from_vertex hz hb)) (fun h=>off (h.symm ▸ from_vertex hz hb))
  have maps : codes.image (value z)⊆target := by
    intro d hd
    obtain ⟨v,vm,rfl⟩:=mem_image.mp hd
    have m : v∈pairList i j := List.mem_eraseDups.mp (List.mem_toFinset.mp vm)
    simp only [pairList,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
    simp only [or_assoc] at m
    rcases m with h|h|h|h
    · exact root_labels h
    · exact spokes xi oi h
    · exact spokes xj oj h
    · rw [h];exact realizes xi xj different
  have card:=card_le_card maps
  rw [card_image_of_injective _ (injective hz)] at card
  have size := List.toFinset_card_of_nodup (pair_nodup i j)
  have small : target.card≤7 := (show target.card≤L.card from Finset.card_image_le).trans few
  change decide ((pairList i j).eraseDups.length≤7)=true
  apply decide_eq_true
  change (pairList i j).eraseDups.toFinset.card≤target.card at card
  omega

theorem at_most_eleven {z : ℂ} (hz : IsPrimitiveRoot z 9) (A : Finset ℂ)
    (incl : ringSites z⊆A) (L : Finset ℝ) (few : L.card≤7)
    (labels : ∀u∈A,∀v∈A,u≠v→dist u v∈L) : A.card≤11 := by
  classical
  let P:=ringSites z
  let E:=A \ P
  have psize : P.card≤9 := by change (univ.image (fun i : Fin 9=>z^i.val)).card≤9;exact card_image_le.trans (by simp)
  have count : E.card=A.card-P.card := card_sdiff_of_subset incl
  by_contra! large
  have three : 2<E.card := by omega
  obtain ⟨x,y,w,xx,yy,ww,xy,xw,yw⟩:=two_lt_card_iff.mp three
  obtain ⟨xa,xout⟩:=mem_sdiff.mp xx
  obtain ⟨ya,yout⟩:=mem_sdiff.mp yy
  obtain ⟨wa,wout⟩:=mem_sdiff.mp ww
  obtain ⟨i,iv⟩:=captures hz A incl L few labels xa xout
  obtain ⟨j,jv⟩:=captures hz A incl L few labels ya yout
  obtain ⟨k,kv⟩:=captures hz A incl L few labels wa wout
  subst x;subst y;subst w
  have a:=from_pair hz A incl L few labels xa ya xout yout xy
  have b:=from_pair hz A incl L few labels ya wa yout wout yw
  have c:=from_pair hz A incl L few labels xa wa xout wout xw
  have no:=no_three i j k (fun h=>xy (congrArg (fun u=>value z (candidate u)) h))
    (fun h=>yw (congrArg (fun u=>value z (candidate u)) h))
    (fun h=>xw (congrArg (fun u=>value z (candidate u)) h)) a b
  simp [c] at no

end Erdos132.RegularNonagonExtension
#print axioms Erdos132.RegularNonagonExtension.captures
#print axioms Erdos132.RegularNonagonExtension.at_most_eleven
