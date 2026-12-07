import ThreeSpokeScreen
import ThreeSpokeIndex

namespace Erdos132.ThreeSpokeProfiles
open Erdos132.PlanarGram Erdos132.ThreeSpokeScreen

def insideList (h : Shape) (i j : Code) (a : ℤ) (p q : Code) :=
  [insideTest h i j a p q 1,insideTest h i j a p q 3]
def outsideList (h : Shape) (i j : Code) (a : ℤ) (p q : Code) :=
  (List.finRange 3).map (fun k=>outsideTest h i j a p q k)
def pairList (h : Shape) (i j : Code) (a : ℤ) (p q : Code) :=
  insideList h i j a p q ++ outsideList h i j a p q

def RealTest (t : ℝ) (L : List E) : Prop := ∃p∈L,p.atReal t=0

def RealBank (h : Shape) (i j : Code) (a : ℤ) (t : ℝ) :=
  Necessary i j (fun p=>(hitTest h i j a p).atReal t=0)
    (fun p q=>RealTest t (pairList h i j a p q))
    (fun p q=>RealTest t (outsideList h i j a p q))

theorem physical_bank_sorted (h : Shape) (o b c : Plane) (x : Fin 6→Plane)
    (xi : Function.Injective x) (w : Fin 6→Code) (child : Fin 6→Fin 3)
    (surj : Function.Surjective child) {l B t : ℝ} (pos : 0<B)
    (sh : ShapeAt h o b c) (sp : ∀k, Spokes o b c (x k) l B t (w k))
    (internal : ∀k u,k≠u→child k=child u→sqDist (x k) (x u)=1 ∨ sqDist (x k) (x u)=3)
    (external : ∀k u,child k≠child u→∃z:Fin 3,sqDist (x k) (x u)=l+B*(offset z).atReal t) :
    ∃i j:Fin 6, ∃a∈([1,3]:List ℤ), i≠j ∧ index (w j)<index (w i) ∧
      Base h o b c (x i) (x j) l B t (w i) (w j) a ∧ RealBank h (w i) (w j) a t := by
  classical
  have winj : Function.Injective w := by
    intro i j eq
    exact xi (code_injective sh (sp i) (eq.symm ▸ sp j))
  obtain ⟨k,u,ku,same₀⟩ := common_child child
  have neq : index (w k)≠index (w u) := fun eq=>ku (winj (index_inj eq))
  obtain ⟨i,j,ij,lt,same⟩ : ∃i j, i≠j ∧ index (w j)<index (w i) ∧ child i=child j := by
    rcases lt_or_gt_of_ne neq with t|t
    · exact ⟨u,k,ku.symm,t,same₀.symm⟩
    · exact ⟨k,u,ku,t,same₀⟩
  have make (a : ℤ) (ha : a∈([1,3]:List ℤ)) (eq : sqDist (x i) (x j)=(a:ℝ)) :
      ∃s u:Fin 6, ∃d∈([1,3]:List ℤ), s≠u ∧ index (w u)<index (w s) ∧
        Base h o b c (x s) (x u) l B t (w s) (w u) d ∧ RealBank h (w s) (w u) d t := by
    let base : Base h o b c (x i) (x j) l B t (w i) (w j) a := ⟨sh,sp i,sp j,eq,pos⟩
    have cross (v z : Fin 6) (diff : child v≠child z) :
        RealTest t (outsideList h (w i) (w j) a (w v) (w z)) := by
      obtain ⟨label,dist⟩ := external v z diff
      exact ⟨_,List.mem_map.mpr ⟨label,by simp,rfl⟩,base.outside (sp v) (sp z) dist⟩
    refine ⟨i,j,a,ha,ij,lt,base,six_necessary w winj child surj i j ij _ _ _
      (fun k=>base.hit (sp k)) ?_ cross⟩
    intro v z ne
    by_cases eqc : child v=child z
    · rcases internal v z ne eqc with one|three
      · exact ⟨insideTest h (w i) (w j) a (w v) (w z) 1,List.mem_append_left _ (by simp [insideList]),
          base.inside (sp v) (sp z) (by simpa using one : sqDist (x v) (x z)=((1:ℤ):ℝ))⟩
      · exact ⟨insideTest h (w i) (w j) a (w v) (w z) 3,List.mem_append_left _ (by simp [insideList]),
          base.inside (sp v) (sp z) (by simpa using three : sqDist (x v) (x z)=((3:ℤ):ℝ))⟩
    · obtain ⟨p,hp,hv⟩ := cross v z eqc
      exact ⟨p,List.mem_append_right _ hp,hv⟩
  rcases internal i j ij same with one|three
  · exact make 1 (by decide) (by simpa using one)
  · exact make 3 (by decide) (by simpa using three)

theorem physical_bank (h : Shape) (o b c : Plane) (x : Fin 6→Plane)
    (xi : Function.Injective x) (w : Fin 6→Code) (child : Fin 6→Fin 3)
    (surj : Function.Surjective child) {l B t : ℝ} (pos : 0<B)
    (sh : ShapeAt h o b c) (sp : ∀k, Spokes o b c (x k) l B t (w k))
    (internal : ∀k u,k≠u→child k=child u→sqDist (x k) (x u)=1 ∨ sqDist (x k) (x u)=3)
    (external : ∀k u,child k≠child u→∃z:Fin 3,sqDist (x k) (x u)=l+B*(offset z).atReal t) :
    ∃i j:Fin 6, ∃a∈([1,3]:List ℤ), i≠j ∧
      Base h o b c (x i) (x j) l B t (w i) (w j) a ∧ RealBank h (w i) (w j) a t := by
  obtain ⟨i,j,a,ha,ij,_,base,real⟩ :=
    physical_bank_sorted h o b c x xi w child surj pos sh sp internal external
  exact ⟨i,j,a,ha,ij,base,real⟩

#print axioms physical_bank_sorted
#print axioms physical_bank
end Erdos132.ThreeSpokeProfiles
