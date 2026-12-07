import PhysicalCensusReadout
import PhysicalMinorCatalogue

namespace Erdos132.PhysicalCertificateDecode
open Erdos132.PhysicalMinorCertificate Erdos132.PhysicalGraphOccurrence Erdos132.PhysicalCensusLaws
open Erdos132.PhysicalCensusSelections Erdos132.PhysicalCensusReadout

theorem accepted {E : V→V→Bool} {n : Nat} {g : Graph} (C : Laws E) (L : Labelling E n g)
    (pos : 0<n) (word : Nat) (grade : check catalogue g word=true) :
    ∃i,i<catalogue[n]!.size ∧ Occurs E n catalogue[n]![i]! := by
  have dim := L.size
  subst n
  let l := selected (word/8%1024) g.size
  let r := selected (word/8/1024) g.size
  let off := fun i j => !(adjacent g i j)
  have inside (mask a : Nat) (h : a∈selected mask g.size) : a<g.size :=
    List.mem_range.mp (List.mem_filter.mp h).1
  have cases : word%8=0 ∨ word%8=1 ∨ word%8=2 ∨ word%8=3 ∨ word%8=4 ∨ word%8=5 ∨ word%8=6 ∨ word%8=7 := by omega
  unfold check at grade
  rcases cases with t|t|t|t|t|t|t|t
  · simp only [t] at grade
    change minor g l r=true at grade
    rw [no_minor C L pos l r (inside _) (inside _)] at grade
    contradiction
  · simp only [t] at grade
    change (l.length==4 && pairTest l (adjacent g))=true at grade
    obtain ⟨len,edges⟩ := Bool.and_eq_true_iff.mp grade
    exact (no_clique C L (pick _ _ _ (eq_of_beq len)) edges).elim
  · simp only [t] at grade
    change (l.length==2 && r.length==3 && crossTest l r (fun i j => i!=j) &&
      pairTest r off && crossTest l r (adjacent g))=true at grade
    simp only [Bool.and_eq_true_iff,beq_iff_eq] at grade
    obtain ⟨⟨⟨⟨ll,rr⟩,_⟩,frozen⟩,edges⟩ := grade
    exact (no_two C L (pick _ _ _ ll) (pick _ _ _ rr) frozen edges).elim
  · simp only [t] at grade
    change (l.length==2 && r.length==3 && crossTest l r (fun i j => i!=j) && pairTest l off &&
      pairTest r (adjacent g) && crossTest l r off)=true at grade
    simp only [Bool.and_eq_true_iff,beq_iff_eq] at grade
    obtain ⟨⟨⟨⟨⟨ll,rr⟩,_⟩,base⟩,edges⟩,cross⟩ := grade
    exact (no_triangle C L (pick _ _ _ ll) (pick _ _ _ rr) base edges cross).elim
  · let ds := digits (word/8) 6 10
    let i := ds[0]!
    let j := ds[1]!
    let a := ds[2]!
    let b := ds[3]!
    let c := ds[4]!
    let d := ds[5]!
    simp only [t] at grade
    change (ds.all (fun k => decide (k<g.size)) && i!=j && !(adjacent g i j) &&
      crossTest [i,j] [a,b,c,d] (fun u v => u!=v) && crossTest [i,j] [a,b,c,d] off &&
      adjacent g a b && adjacent g c d && !(adjacent g a c && adjacent g b d) &&
      !(adjacent g a d && adjacent g b c))=true at grade
    simp only [Bool.and_eq_true_iff] at grade
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨all,ij⟩,base⟩,_⟩,cross⟩,ab⟩,cd⟩,no₁⟩,no₂⟩ := grade
    have len : ds.length=6 := by simp [ds,digits]
    have bound (k : Nat) (small : k<6) : ds[k]!<g.size := by
      have h : k<ds.length := by omega
      have mem : ds[k]!∈ds := by rw [getElem!_pos ds k h]; exact List.getElem_mem _
      exact of_decide_eq_true (List.all_eq_true.mp all _ mem)
    apply False.elim (no_rectangle C L i j a b c d (bound 0 (by decide)) (bound 1 (by decide))
      (bound 2 (by decide)) (bound 3 (by decide)) (bound 4 (by decide)) (bound 5 (by decide))
      (by simpa using ij) (by simpa using base) cross ab cd
      (by simpa using no₁) (by simpa using no₂))
  · let id := word/8%64
    let perm := permutation g.size (word/8/64)
    by_cases bad : id≥catalogue[g.size]!.size
    · have bad' : word/8%64≥catalogue[g.size]!.size := bad
      simp [t,bad'] at grade
    · have good : ¬word/8%64≥catalogue[g.size]!.size := bad
      simp only [t,if_neg good] at grade
      let dest := catalogue[g.size]![id]!
      change (dest.size==g.size && perm.length==g.size && perm.eraseDups.length==g.size &&
        perm.all (fun i => decide (i<g.size)) && crossTest (indices g.size) (indices g.size)
        (fun i j => adjacent g perm[i]! perm[j]! == adjacent dest i j))=true at grade
      simp only [Bool.and_eq_true_iff,beq_iff_eq] at grade
      obtain ⟨⟨⟨⟨dim,len⟩,unique⟩,into⟩,edges⟩ := grade
      refine ⟨id,by omega,relabel ⟨L⟩ dim perm len unique ?_ ?_⟩
      · exact fun i mem => of_decide_eq_true (List.all_eq_true.mp into i mem)
      · exact fun i hi j hj => eq_of_beq (cross_true edges (List.mem_range.mpr hi) (List.mem_range.mpr hj))
  · simp [t] at grade
  · simp [t] at grade

end Erdos132.PhysicalCertificateDecode
#print axioms Erdos132.PhysicalCertificateDecode.accepted
