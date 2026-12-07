import PhysicalCensusSelections

namespace Erdos132.PhysicalCensusReadout
open Erdos132.PhysicalMinorCertificate Erdos132.PhysicalGraphOccurrence
open Erdos132.PhysicalCensusSelections Erdos132.PhysicalCensusLaws

theorem no_rectangle {E : V→V→Bool} {n : Nat} {g : Graph} (C : Laws E) (L : Labelling E n g)
    (i j a b c d : Nat) (ii : i<n) (jj : j<n) (aa : a<n) (bb : b<n) (cc : c<n) (dd : d<n)
    (distinct : i≠j) (base : adjacent g i j=false)
    (cross : crossTest [i,j] [a,b,c,d] (fun i j => !(adjacent g i j))=true)
    (ab : adjacent g a b=true) (cd : adjacent g c d=true)
    (off₁ : ¬(adjacent g a c=true ∧ adjacent g b d=true))
    (off₂ : ¬(adjacent g a d=true ∧ adjacent g b c=true)) : False := by
  have pq : L.point i≠L.point j := fun eq => distinct (L.one i ii j jj eq)
  have fixed (v : Nat) (vs : v∈[a,b,c,d]) (iv : v<n) :
      E (L.point i) (L.point v)=false ∧ E (L.point j) (L.point v)=false := by
    rw [←L.edge i ii v iv,←L.edge j jj v iv]
    constructor
    · simpa using cross_true cross (i:=i) (j:=v) (by simp) vs
    · simpa using cross_true cross (i:=j) (j:=v) (by simp) vs
  let point (v : Nat) (vs : v∈[a,b,c,d]) (iv : v<n) : Common E (L.point i) (L.point j) :=
    ⟨L.point v,fixed v vs iv⟩
  have rule := (C.common (L.point i) (L.point j) pq ((L.edge i ii j jj).symm.trans base)).2
  have cases := rule (point a (by simp) aa) (point b (by simp) bb) (point c (by simp) cc)
    (point d (by simp) dd) ((L.edge a aa b bb).symm.trans ab) ((L.edge c cc d dd).symm.trans cd)
  rcases cases with ⟨ac,bd⟩|⟨ad,bc⟩
  · exact off₁ ⟨(L.edge a aa c cc).trans ac,(L.edge b bb d dd).trans bd⟩
  · exact off₂ ⟨(L.edge a aa d dd).trans ad,(L.edge b bb c cc).trans bc⟩

theorem no_minor {E : V→V→Bool} {n : Nat} {g : Graph} (C : Laws E) (L : Labelling E n g)
    (positive : 0<n) (u v : List Nat) (ub : ∀i∈u,i<n) (vb : ∀i∈v,i<n) : minor g u v=false := by
  classical
  by_cases lu : u.length=5
  · by_cases lv : v.length=5
    · let row (i : Fin 5) := u.get (i.cast lu.symm)
      let col (j : Fin 5) := v.get (j.cast lv.symm)
      let mat := u.toArray.map (fun i => v.toArray.map (gramInteger g i))
      let tab (i j : Nat) : Int := mat[i]![j]!
      have ri (i : Fin 5) : row i<n := ub _ (List.get_mem u _)
      have cj (j : Fin 5) : col j<n := vb _ (List.get_mem v _)
      have line (i j : Fin 5) : tab i.val j.val=gramInteger g (row i) (col j) := by
        have ui : i.val<u.length := by rw [lu]; exact i.isLt
        have vj : j.val<v.length := by rw [lv]; exact j.isLt
        have bi : i.val<mat.size := by simpa [mat] using ui
        simp [tab,mat,row,col,getElem!_pos mat i.val bi,getElem!_pos,ui,vj]
      have zero := C.minor_zero (L.point 0) (fun i => L.point (row i)) (fun j => L.point (col j)) tab
        (by
          intro i j
          rw [line]
          simp only [gramInteger,bitInt,L.edge _ (ri i) 0 positive,L.edge _ (cj j) 0 positive,
            L.edge _ (ri i) _ (cj j)])
      simpa [minor,lu,lv,tab,mat] using (congrArg (fun z : Int => !(z==0)) zero)
    · simp [minor,lv]
  · simp [minor,lu]

theorem terminal_star {E : V→V→Bool} {g : Graph} (C : Laws E) (L : Labelling E 10 g)
    (hub a b c : Nat) (hh : hub<10) (aa : a<10) (bb : b<10) (cc : c<10)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (bh : b≠hub) (ch : c≠hub)
    (rowA : g[a]! = 2^hub) (rowB : g[b]! = 2^hub) (rowC : g[c]! = 2^hub) : Star E := by
  let f : Fin 10→Fin 10 := fun i => L.point i.val
  have inject : Function.Injective f := fun i j eq => Fin.ext (L.one _ i.isLt _ j.isLt eq)
  have onto : Function.Surjective f := fun z => Classical.byContradiction fun absent => by
    let seen := (List.finRange 10).map f
    have fresh : z∉seen := by
      intro hz
      obtain ⟨i,_,hi⟩ := List.mem_map.mp hz
      exact absent ⟨i,hi⟩
    have unique : seen.Nodup :=
      List.Pairwise.map f (fun _ _ ne eq => ne (inject eq)) (List.nodup_finRange 10)
    have allDistinct := List.nodup_cons.mpr ⟨fresh,unique⟩
    have sub : z::seen ⊆ List.finRange 10 := fun k _ => List.mem_finRange k
    have bound := allDistinct.length_le_of_subset sub
    simp [seen] at bound
  have pend {i : Nat} (hi : i<10) (raw : g[i]! = 2^hub) (j : V) : E (L.point i) j=true ↔ j=L.point hub := by
    obtain ⟨k,rfl⟩ := onto j
    rw [←L.edge i hi k.val k.isLt]
    simp only [adjacent,raw,Nat.testBit_two_pow,decide_eq_true_eq]
    change hub=k.val ↔ L.point k.val=L.point hub
    exact ⟨fun eq => congrArg L.point eq.symm,fun eq => (L.one _ k.isLt _ hh eq).symm⟩
  have diff {i j : Nat} (hi : i<10) (hj : j<10) (ne : i≠j) : L.point i≠L.point j :=
    fun eq => ne (L.one _ hi _ hj eq)
  exact C.pendant _ _ _ _ (diff aa bb ab) (diff aa cc ac) (diff bb cc bc) (diff bb hh bh) (diff cc hh ch)
    (pend aa rowA) (pend bb rowB) (pend cc rowC)

end Erdos132.PhysicalCensusReadout
#print axioms Erdos132.PhysicalCensusReadout.no_rectangle
#print axioms Erdos132.PhysicalCensusReadout.no_minor
#print axioms Erdos132.PhysicalCensusReadout.terminal_star
