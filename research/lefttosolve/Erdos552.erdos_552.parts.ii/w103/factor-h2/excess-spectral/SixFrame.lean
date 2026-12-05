import MatchingPairs
import SixLinks

/-! A six-cycle chart in each actual matching-quotient neighborhood. -/
namespace Ramsey552.SixFrame
open EdgePentagons RegularOrders PerfectLeave MatchingPairs

structure Parameters {Y : Type} (A : Y→Y→Prop) : Prop where
  sym : ∀{x y},A x y→A y x
  no_loop : ∀x,¬A x x
  degree : ∀ x,∃ f:Fin 6→Y,(∀i j,f i=f j→i=j) ∧ ∀y,A x y ↔ ∃i,f i=y
  two : ∀{x y},x≠y→∃a b:Y,a≠b ∧ ∀z,(A x z ∧ A y z) ↔ z=a ∨ z=b
  no_four : ∀{a b c d},A a b→A a c→A a d→A b c→A b d→A c d→False

theorem actual {n : Nat} {G : Graph (Fin n)} (reg : Degree G 6) {m : Fin n→Fin n}
    (h : IsMatching G m) : Parameters (quotient G m) := by
  have excl := MatchingPairs.loopless reg h (by decide)
  have ne {x y : Rep m} (ed : quotient G m x y) : x≠y := by rintro rfl;exact excl _ ed
  exact ⟨fun e=>(MatchingPairs.symmetric reg h).mp e,excl,regular reg h,
    fun diff=>MatchingPairs.two reg h diff,fun ab ac ad bc bd cd=>
      MatchingPairs.no_four reg h _ _ _ _ (ne ab) (ne ac) (ne ad) (ne bc) (ne bd) (ne cd)
        ab ac ad bc bd cd⟩

def suc (i : Fin 6) : Fin 6 := ⟨(i.val+1)%6,by omega⟩
def prev (i : Fin 6) : Fin 6 := ⟨(i.val+5)%6,by omega⟩
def ring (i j : Fin 6) : Prop := j=suc i ∨ j=prev i
instance (i j : Fin 6) : Decidable (ring i j) := inferInstanceAs (Decidable (_ ∨ _))

structure Chart {Y : Type} (A : Y→Y→Prop) (x : Y) where
  node : Fin 6→Y
  inj : ∀ i j,node i=node j→i=j
  covers : ∀y,A x y↔∃i,node i=y
  within : ∀i j,A (node i) (node j)↔ring i j

private theorem maximum2 {Y : Type} {R : Y→Prop} {a b : Y} (ne : a≠b)
    (two : ∃u v:Y,u≠v ∧ ∀w,R w↔w=u∨w=v)
    (ha : R a) (hb : R b) {y : Y} (hy : R y) : y=a∨y=b := by
  obtain ⟨u,v,_,h⟩:=two
  have ea:=(h _).mp ha;have eb:=(h _).mp hb;have ey:=(h _).mp hy
  grind

theorem chart {Y : Type} {A : Y→Y→Prop} (p : Parameters A) (x : Y) : Nonempty (Chart A x) := by
  obtain ⟨e,inj,cov⟩ := p.degree x
  have nb (i : Fin 6) : A x (e i) := (cov _).mpr ⟨i,rfl⟩
  have ne (i : Fin 6) : x≠e i := by intro eq;exact p.no_loop x (eq ▸ nb i)
  let R := fun i j=>A (e i) (e j)
  have link : SixLinks.Local R := by
    refine ⟨fun h=>p.sym h,fun i=>p.no_loop _,?_,?_⟩
    · intro i
      obtain ⟨a,b,ab,all⟩ := p.two (ne i)
      have fa := (all a).mpr (Or.inl rfl)
      have fb := (all b).mpr (Or.inr rfl)
      obtain ⟨u,ua⟩ := (cov a).mp fa.1
      obtain ⟨v,vb⟩ := (cov b).mp fb.1
      refine ⟨u,v,fun eq=>ab (ua.symm.trans ((congrArg e eq).trans vb)),fun j=>⟨?_,?_⟩⟩
      · intro ed
        rcases (all (e j)).mp ⟨nb j,ed⟩ with ja|jb
        · exact Or.inl (inj _ _ (ja.trans ua.symm))
        · exact Or.inr (inj _ _ (jb.trans vb.symm))
      · rintro (rfl|rfl)
        · change A (e i) (e j);rw [ua];exact fa.2
        · change A (e i) (e j);rw [vb];exact fb.2
    · intro i j k ij jk ki
      exact p.no_four (nb i) (nb j) (nb k) ij (p.sym ki) jk
  obtain ⟨a,b,c,d,e0,f,nd,ab,bc,cd,de,ef,fa⟩ := SixLinks.cycle link
  let xs := [a,b,c,d,e0,f]
  let atI := fun i : Fin 6=>xs[i.val]'(by simpa only [xs,List.length_cons,List.length_nil] using i.isLt)
  have distinct (i j : Fin 6) (eq : atI i=atI j) : i=j := Fin.ext ((List.getElem_inj nd).mp eq)
  have onto (y : Fin 6) : ∃i,atI i=y := by
    have mem : y∈xs := by
      apply Classical.byContradiction
      intro no
      have nd' : (y::xs).Nodup := List.nodup_cons.mpr ⟨no,nd⟩
      have lim:=nd'.length_le_of_subset (l₂:=List.finRange 6) (fun j _=>List.mem_finRange j)
      simp [xs] at lim
    obtain ⟨i,hi,eq⟩:=List.mem_iff_getElem.mp mem
    exact ⟨⟨i,by simpa [xs] using hi⟩,eq⟩
  have along (i : Fin 6) : R (atI i) (atI (suc i)) := by
    have split : i=0∨i=1∨i=2∨i=3∨i=4∨i=5 := by omega
    rcases split with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ab
    · exact bc
    · exact cd
    · exact de
    · exact ef
    · exact fa
  have back (i : Fin 6) : R (atI i) (atI (prev i)) := by
    have eq : ∀j:Fin 6,suc (prev j)=j := by decide
    have edge := along (prev i)
    rw [eq] at edge
    exact link.sym edge
  refine ⟨⟨fun i=>e (atI i),fun i j h=>distinct _ _ (inj _ _ h),?_,?_⟩⟩
  · intro y
    constructor
    · intro edge
      obtain ⟨j,eq⟩:=(cov y).mp edge
      obtain ⟨i,ij⟩:=onto j
      exact ⟨i,(congrArg e ij).trans eq⟩
    · rintro ⟨i,rfl⟩;exact nb _
  · intro i j
    have np : ∀t:Fin 6,suc t≠prev t := by decide
    constructor
    · intro edge
      have which:=maximum2 (fun h=>np i (distinct _ _ h)) (link.two (atI i)) (along i) (back i) edge
      exact which.elim (fun h=>Or.inl (distinct _ _ h)) (fun h=>Or.inr (distinct _ _ h))
    · rintro (rfl|rfl)
      · exact along i
      · exact back i

#print axioms actual
#print axioms chart
end Ramsey552.SixFrame
