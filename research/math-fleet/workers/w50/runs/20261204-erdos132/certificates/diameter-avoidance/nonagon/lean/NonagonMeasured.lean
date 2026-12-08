import NonagonRowRecovery
import NonagonCubicSound
import DiametralSites

namespace Erdos132.NonagonGram
open Erdos132.ScarceColourCover (Plane spectrum)
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

/-- A physical nine-gon with monotone chord rows and maximum fourth
chords cannot have exactly five distinct intervertex distances. -/
theorem five_impossible_of_rejection
    (deny : ∀ {c : Nat},c<262144 → admissible c=true →
      ∀ {x : Site → ℝ × ℝ} {g : Gap → ℝ},(∀ k,0<g k) → ¬ Fits x g c)
    {E : Finset Plane} (P : Site ≃ ↥E) (D : ℝ)
    (upper : ∀ u∈E,∀ v∈E,dist u v≤D)
    (front : ∀ (i : Site) (k : Fin 3),
      dist (P i : Plane) (P (advance i (k.val+1)) : Plane) <
      dist (P i : Plane) (P (advance i (k.val+2)) : Plane))
    (back : ∀ (i : Site) (k : Fin 2),
      dist (P i : Plane) (P (reverseSite i (k.val+1)) : Plane) <
      dist (P i : Plane) (P (reverseSite i (k.val+2)) : Plane))
    (last : ∀ i,dist (P i : Plane) (P (advance i 4) : Plane)=D) : (spectrum E).card≠5 := by
  classical
  intro five
  let palette := (spectrum E).orderIsoOfFin five
  let d (i : Gap) : ℝ := (palette i).val
  have dpos (i : Gap) : 0<d i := Erdos132.CollinearRare.realized_pos (palette i).property
  have mono : StrictMono d := fun _ _ lt => palette.strictMono lt
  let x (i : Site) : Plane := P i
  have sep {i j : Site} (ne : i≠j) : x i≠x j := fun eq => ne (P.injective (Subtype.ext eq))
  have seen (i j : Site) (ne : i≠j) : dist (x i) (x j)∈spectrum E :=
    Finset.mem_image.mpr ⟨(x i,x j),Finset.mem_offDiag.mpr ⟨(P i).property,(P j).property,sep ne⟩,rfl⟩
  let rank (i j : Site) : Nat := if neq : i≠j then
    (palette.symm ⟨dist (x i) (x j),seen i j neq⟩).val+1 else 0
  have ranked (i j : Site) (ne : i≠j) :
      ∃ k : Gap,rank i j=k.val+1 ∧ dist (x i) (x j)=d k := by
    let z : ↥(spectrum E) := ⟨_,seen i j ne⟩
    exact ⟨palette.symm z,dif_pos ne,(congrArg Subtype.val (palette.apply_symm_apply z)).symm⟩
  have diagonal (i : Site) : rank i i=0 := by simp [rank]
  have symmetry (i j : Site) : rank i j=rank j i := by
    by_cases eq : i=j
    · subst j; rfl
    obtain ⟨a,ra,da⟩ := ranked i j eq
    obtain ⟨b,rb,db⟩ := ranked j i eq.symm
    have ab : a=b := mono.injective (da.symm.trans ((dist_comm _ _).trans db))
    rw [ra,rb,ab]
  have increasing (i j k : Site) (ij : i≠j) (ik : i≠k)
      (lt : dist (x i) (x j)<dist (x i) (x k)) : rank i j<rank i k := by
    obtain ⟨a,ha,ea⟩ := ranked i j ij
    obtain ⟨b,hb,eb⟩ := ranked i k ik
    rw [ea,eb] at lt
    have ab : a<b := mono.lt_iff_lt.mp lt
    rw [ha,hb]
    omega
  have away : ∀ (i : Site) (t : Fin 4),
      i≠advance i (t.val+1) ∧ i≠reverseSite i (t.val+1) := by decide +kernel
  have biggest (z : ℝ) (hz : z∈spectrum E) : z≤D := by
    obtain ⟨⟨a,b⟩,h,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha,hb,_⟩ := Finset.mem_offDiag.mp h
    exact upper a ha b hb
  have top (i : Site) : rank i (advance i 4)=5 := by
    obtain ⟨a,ha,ea⟩ := ranked i _ (away i 3).1
    have cmp : d 4≤d a := by
      rw [←ea]
      change d 4≤dist (P i : Plane) (P (advance i 4) : Plane)
      rw [last]
      exact biggest (d 4) (palette 4).property
    have h : (4:Gap)≤a := mono.le_iff_le.mp cmp
    rw [ha]
    omega
  have fwd (i : Site) : 0<rank i (advance i 1) ∧
      rank i (advance i 1)<rank i (advance i 2) ∧ rank i (advance i 2)<rank i (advance i 3) ∧
      rank i (advance i 3)<5 ∧ rank i (advance i 4)=5 := by
    obtain ⟨a,ha,_⟩ := ranked i _ (away i 0).1
    have c0 := increasing i _ _ (away i 0).1 (away i 1).1 (front i 0)
    have c1 := increasing i _ _ (away i 1).1 (away i 2).1 (front i 1)
    have c2 := increasing i _ _ (away i 2).1 (away i 3).1 (front i 2)
    exact ⟨by omega,c0,c1,(top i) ▸ c2,top i⟩
  have bwd (i : Site) : rank i (reverseSite i 1)<rank i (reverseSite i 2) ∧
      rank i (reverseSite i 2)<rank i (reverseSite i 3) :=
    ⟨increasing i _ _ (away i 0).2 (away i 1).2 (back i 0),
     increasing i _ _ (away i 1).2 (away i 2).2 (back i 1)⟩
  have used (k : Gap) : ∃ i j,rank i j=k.val+1 := by
    obtain ⟨⟨u,v⟩,uv,length⟩ := Finset.mem_image.mp (palette k).property
    obtain ⟨ue,ve,ne⟩ := Finset.mem_offDiag.mp uv
    let i := P.symm ⟨u,ue⟩
    let j := P.symm ⟨v,ve⟩
    have xi : x i=u := congrArg Subtype.val (P.apply_symm_apply ⟨u,ue⟩)
    have xj : x j=v := congrArg Subtype.val (P.apply_symm_apply ⟨v,ve⟩)
    have ij : i≠j := fun eq => ne (xi.symm.trans ((congrArg x eq).trans xj))
    obtain ⟨a,ha,ea⟩ := ranked i j ij
    have ak : a=k := mono.injective (ea.symm.trans (by simpa only [xi,xj] using length))
    exact ⟨i,j,ak ▸ ha⟩
  obtain ⟨c,bound,admiss,matches⟩ := recover_rows rank diagonal symmetry fwd bwd used
  let v (i : Gap) := (d i)^2
  have vm : StrictMono v := by
    intro i j lt
    exact (sq_lt_sq₀ (dpos i).le (dpos j).le).mpr (mono lt)
  let g : Gap → ℝ := ![v 0,v 1-v 0,v 2-v 1,v 3-v 2,v 4-v 3]
  have gpos (i : Gap) : 0<g i := by
    fin_cases i
    · exact sq_pos_of_pos (dpos 0)
    · exact sub_pos.mpr (vm (show (0:Gap)<1 by decide))
    · exact sub_pos.mpr (vm (show (1:Gap)<2 by decide))
    · exact sub_pos.mpr (vm (show (2:Gap)<3 by decide))
    · exact sub_pos.mpr (vm (show (3:Gap)<4 by decide))
  have telescope (k : Gap) : linearValue (fun t => if t.val<k.val+1 then 1 else 0) g=v k := by
    fin_cases k <;> norm_num [linearValue,g,Fin.sum_univ_succ] <;> ring
  let coords (i : Site) : ℝ×ℝ := ((x i) 0,(x i) 1)
  apply deny bound admiss gpos (x:=coords)
  intro i j
  have coord : sq (coords i) (coords j)=(dist (x i) (x j))^2 := by
    rw [Erdos132.DiameterArc.dist_sq_coords]
    rfl
  rw [coord]
  by_cases eq : i=j
  · subst j
    have zero := (matches i i).symm.trans (diagonal i)
    simp [linearValue,distance,zero]
  obtain ⟨k,rk,at_k⟩ := ranked i j eq
  have loc := (matches i j).symm.trans rk
  rw [at_k]
  simpa only [distance,loc] using (telescope k).symm

end Erdos132.NonagonGram
#print axioms Erdos132.NonagonGram.five_impossible_of_rejection
