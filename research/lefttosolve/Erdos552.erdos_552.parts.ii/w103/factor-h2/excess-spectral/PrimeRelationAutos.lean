import PrimeCauchy
import CubicProjectors

/-! The full group of a transitive relation on p vertices has cardinality zero
modulo p. Both group enumeration and fiber counting are explicit. -/
namespace Ramsey552.PrimeRelationAutos
open Lean.Grind PivotTrace PrimeOrbit PrimeWords PrimeCauchy
variable {V:Type} {R:V→V→Prop}

structure Auto (R:V→V→Prop) where
  f:V→V
  inv:V→V
  left:∀i,inv (f i)=i
  right:∀i,f (inv i)=i
  valid:∀i j,R (f i) (f j) ↔ R i j

theorem ext {a b:Auto R} (h:∀i,a.f i=b.f i):a=b := by
  have q:a.f=b.f:=funext h
  have r:a.inv=b.inv:=by
    funext y
    calc
      a.inv y=a.inv (b.f (b.inv y)):=by rw [b.right]
      _=b.inv y:=by rw [←q,a.left]
  cases a;cases b;simp_all

def identity (R:V→V→Prop) : Auto R where
  f:=id
  inv:=id
  left _:=rfl
  right _:=rfl
  valid _ _:=Iff.rfl

def comp (a b:Auto R):Auto R where
  f i:=a.f (b.f i)
  inv i:=b.inv (a.inv i)
  left i:=by rw [a.left,b.left]
  right i:=by rw [b.right,a.right]
  valid i j:=(a.valid ..).trans (b.valid ..)

def inverse (a:Auto R):Auto R where
  f:=a.inv
  inv:=a.f
  left:=a.right
  right:=a.left
  valid i j:=by have h:=a.valid (a.inv i) (a.inv j);rw [a.right,a.right] at h;exact h.symm

def ops (R:V→V→Prop):Ops (Auto R) where
  e:=identity R
  mul:=comp
  inv:=inverse
  assoc _ _ _:=ext (fun _=>rfl)
  left _:=ext (fun _=>rfl)
  right _:=ext (fun _=>rfl)
  il a:=ext a.left
  ir a:=ext a.right

private def clean {X:Type} [DecidableEq X]:List X→List X
  | []=>[]
  | x::xs=>if x∈xs then clean xs else x::clean xs

private theorem mem_clean {X:Type} [DecidableEq X] (xs:List X) (x:X):x∈clean xs ↔ x∈xs := by
  induction xs with
  | nil => simp [clean]
  | cons a l ih =>
    by_cases e:a∈l
    · simp only [clean,if_pos e,ih,List.mem_cons];exact ⟨Or.inr,fun h=>h.elim (fun q=>q ▸ e) id⟩
    · simp [clean,e,ih]

private theorem clean_nd {X:Type} [DecidableEq X] (xs:List X):(clean xs).Nodup := by
  induction xs with
  | nil => simp [clean]
  | cons a l ih =>
    by_cases e:a∈l <;> simp [clean,e,ih,mem_clean]

theorem enumerate {p:Nat} (R:Fin p→Fin p→Prop):∃xs:List (Auto R),xs.Nodup ∧ ∀g,g∈xs := by
  classical
  let choose (f:Fin p→Fin p):Auto R:=if h:∃g:Auto R,g.f=f then h.choose else identity R
  let ys:=(words (List.finRange p) p).map choose
  refine ⟨clean ys,clean_nd _,?_⟩
  intro g;apply (mem_clean _ _).mpr;apply List.mem_map.mpr
  refine ⟨g.f,contains _ (fun _=>List.mem_finRange _) _ _,?_⟩
  have yes:∃e:Auto R,e.f=g.f:=⟨g,rfl⟩
  apply ext;intro i
  dsimp [choose];rw [dif_pos yes];exact congrFun yes.choose_spec i

def Transitive (R:V→V→Prop):Prop:=∀i j,∃g:Auto R,g.f i=j

theorem divisible {p:Nat} [NeZero p] (R:Fin p→Fin p→Prop) (tran:Transitive R)
    (xs:List (Auto R)) (nd:xs.Nodup) (full:∀g,g∈xs) : (OfNat.ofNat xs.length:Fin p)=0 := by
  classical
  let w (y:Fin p) (g:Auto R):Fin p:=if g.f 0=y then 1 else 0
  have uniform (v:Fin p):total xs (w v)=total xs (w 0) := by
    obtain ⟨a,eq⟩:=tran 0 v
    have inj {b c:Auto R} (e:comp a b=comp a c):b=c:=by
      apply ext;intro i;have h:=congrArg (fun g:Auto R=>a.inv (g.f i)) e
      simpa only [comp,a.left] using h
    have nod: (xs.map (comp a)).Nodup:=List.pairwise_map.mpr (nd.imp (fun ne eq=>ne (inj eq)))
    have per:(xs.map (comp a)).Perm xs:=by
      apply (List.perm_ext_iff_of_nodup nod nd).mpr
      intro y;refine ⟨fun _=>full _,fun _=>List.mem_map.mpr ⟨comp (inverse a) y,full _,?_⟩⟩
      exact ext (fun i=>a.right _)
    have term (g:Auto R):w v (comp a g)=w 0 g:=by
      have iff:a.f (g.f 0)=v ↔ g.f 0=0 := by
        constructor
        · intro e;have h:=congrArg a.inv (e.trans eq.symm);simpa only [a.left] using h
        · rintro h;rw [h,eq]
      change (if a.f (g.f 0)=v then _ else _)=(if g.f 0=0 then _ else _)
      simp only [iff]
    rw [←sum_perm per,sum_map,congr xs term]
  let t:=List.finRange p
  have z:(OfNat.ofNat t.length:Fin p)=0:=Fin.ext (by change t.length%p=0%p;simp [t])
  have mass : total xs (fun _=>(1:Fin p))=0 := by
    have marker (g:Auto R):total t (fun y=>w y g)=1 := by
      have one (y:Fin p):w y g=if y=g.f 0 then 1 else 0:=by simp [w,eq_comm]
      rw [congr t one];apply PrimePivot.marker _ _ _ (List.nodup_finRange _) (List.mem_finRange _)
    rw [←congr xs marker]
    have ex : total xs (fun g=>total t (fun y=>w y g))=total t (fun y=>total xs (w y)) :=
      PrimeCauchy.exchange xs t (fun g y=>w y g)
    rw [ex,congr t uniform,sum_constant,z];grind +ring
  rw [sum_constant] at mass;grind +ring

#print axioms divisible
end Ramsey552.PrimeRelationAutos
