import PrimeWalkTrace

/-! Elementary Cauchy argument: cyclic rotations of group words whose product equals one. -/
namespace Ramsey552.PrimeCauchy
open Lean.Grind PivotTrace PrimeOrbit PrimeWords

structure Ops (X:Type) where
  e:X
  mul:X→X→X
  inv:X→X
  assoc:∀a b c,mul (mul a b) c=mul a (mul b c)
  left:∀a,mul e a=a
  right:∀a,mul a e=a
  il:∀a,mul (inv a) a=e
  ir:∀a,mul a (inv a)=e

variable {X:Type} (d:Ops X)
def prod : List X→X
  | []=>d.e
  | a::as=>d.mul a (prod as)
def pow (x:X):Nat→X
  | 0=>d.e
  | n+1=>d.mul x (pow x n)

theorem append (a b:List X):prod d (a++b)=d.mul (prod d a) (prod d b) := by
  induction a with
  | nil => exact (d.left _).symm
  | cons a l ih => simp only [List.cons_append,prod,ih,d.assoc]

theorem product_constant (a:X) (n:Nat):prod d (List.replicate n a)=pow d a n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,prod,pow,ih]

theorem right_unique (a b:X):d.mul a b=d.e ↔ a=d.inv b := by
  constructor
  · intro eq
    calc
      a=d.mul a d.e := (d.right _).symm
      _=d.mul a (d.mul b (d.inv b)) := by rw [d.ir]
      _=d.mul (d.mul a b) (d.inv b) := (d.assoc ..).symm
      _=d.inv b := by rw [eq,d.left]
  · rintro rfl;apply d.il

theorem commute_to_one (a b:X):d.mul a b=d.e ↔ d.mul b a=d.e := by
  constructor <;> intro eq
  · rw [(right_unique d a b).mp eq,d.ir]
  · rw [(right_unique d b a).mp eq,d.ir]

theorem exchange {p:Nat} [NeZero p] {U V:Type} (xs:List U) (ys:List V) (f:U→V→Fin p) :
    total xs (fun x=>total ys (f x))=total ys (fun y=>total xs (fun x=>f x y)) := by
  induction xs with
  | nil => simp only [total,zeros]
  | cons x xs ih => simp only [total];rw [add,ih]

private theorem word_count {p:Nat} [NeZero p] (xs:List X) (n:Nat) :
    total (words xs n) (fun _=>(1:Fin p))=(OfNat.ofNat xs.length:Fin p)^n := by
  induction n with
  | zero => simp [words,total,Lean.Grind.Fin.pow_zero]
  | succ n ih =>
    rw [successor]
    change total xs (fun _=>total (words xs n) (fun _=>(1:Fin p)))=_
    rw [ih,sum_constant,Lean.Grind.Fin.pow_succ];grind +ring

theorem cauchy {p:Nat} [NeZero p] (big:1<p) (prime:PrimeRuler.PrimeDivisor p)
    (xs:List X) (nd:xs.Nodup) (full:∀x,x∈xs) (size:(OfNat.ofNat xs.length:Fin p)=0) :
    ∃g:X,g≠d.e ∧ pow d g p=d.e := by
  classical
  apply Classical.byContradiction;intro absent
  let W := Fin p→X
  let a : W→Fin p:=fun f=>if prod d (List.ofFn f)=d.e then 1 else 0
  let b : W→Fin p:=fun f=>if f=(fun _=>d.e) then 1 else 0
  have rotateA (f:W):a (rot 1 f)=a f := by
    dsimp [a];rw [PrimeWalkTrace.rotate_list]
    have head:List.ofFn f=f 0::(List.ofFn f).tail := by
      have cons {n:Nat} (g:Fin (n+1)→X):List.ofFn g=g 0::(List.ofFn g).tail:=by rw [List.ofFn_succ];rfl
      cases p with
      | zero => omega
      | succ n => exact cons _
    rw [head,List.tail_cons,append,prod,prod,prod,d.right,commute_to_one]
  have rotateB (f:W):b (rot 1 f)=b f := by
    have eq:rot 1 f=(fun _=>d.e) ↔ f=(fun _=>d.e) := by
      constructor
      · intro h;funext i;have e:=congrFun h (i-1)
        simpa [rot,show i-1+1=i by grind +ring] using e
      · rintro rfl;rfl
    simp only [b,eq]
  have fixed (x:X):a (fun _=>x)=b (fun _=>x) := by
    have rep (n:Nat):List.ofFn (fun _:Fin n=>x)=List.replicate n x := by
      induction n with
      | zero => rfl
      | succ n ih => rw [List.ofFn_succ,ih,List.replicate_succ]
    have e:pow d x p=d.e ↔ x=d.e := by
      constructor
      · intro h;apply Classical.byContradiction;intro ne;exact absent ⟨x,ne,h⟩
      · rintro rfl
        have one (n:Nat):pow d d.e n=d.e:=by induction n with | zero=>rfl | succ n ih=>rw [pow,ih,d.left]
        exact one _
    have funs:((fun _:Fin p=>x)=(fun _=>d.e)) ↔ x=d.e:=⟨fun h=>congrFun h 0,fun h=>h ▸ rfl⟩
    simp only [a,b,rep,product_constant,e,funs]
  have rotzero:=rotations big prime xs nd full (fun f=>a f-b f)
    (fun f=>by rw [rotateA,rotateB]) (fun x=>by rw [fixed];grind +ring)
  have same:total (words xs p) a=total (words xs p) b := by
    let t:=words xs p
    have split (f:W):a f-b f=1*a f+(-1)*b f+0*(0:Fin p)+0*0:=by grind +ring
    rw [congr t split,linear] at rotzero
    grind +ring
  have massB:total (words xs p) b=1:=PrimePivot.marker _ (fun _=>d.e) 1 (distinct xs nd _) (contains xs full p _)
  have mass {n:Nat} : total (words xs (n+1)) (fun f=>if prod d (List.ofFn f)=d.e then (1:Fin p) else 0)=
      (OfNat.ofNat xs.length:Fin p)^n := by
    rw [successor,exchange]
    have point (f:Fin n→X):total xs (fun x=>if prod d (List.ofFn (cons x f))=d.e then (1:Fin p) else 0)=1 := by
      have rule (x:X):prod d (List.ofFn (cons x f))=d.e ↔ x=d.inv (prod d (List.ofFn f)):=by
        rw [List.ofFn_succ];apply right_unique
      simp only [rule];apply PrimePivot.marker _ _ _ nd (full _)
    rw [congr (words xs n) point,word_count]
  have massA:total (words xs p) a=0 := by
    dsimp [a]
    obtain ⟨n,ps⟩:=Nat.exists_eq_succ_of_ne_zero (show p≠0 by omega)
    have general (m:Nat) (e:m=n+1):total (words xs m) (fun f=>if prod d (List.ofFn f)=d.e then (1:Fin p) else 0)=
        (OfNat.ofNat xs.length:Fin p)^n := by rw [e];apply mass
    rw [general p ps,size]
    obtain ⟨h,nh⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    rw [nh,Lean.Grind.Fin.pow_succ];grind +ring
  rw [massA,massB] at same
  have e:=congrArg Fin.val same;change 0%p=1%p at e;rw [Nat.zero_mod,Nat.mod_eq_of_lt big] at e;omega

#print axioms cauchy
end Ramsey552.PrimeCauchy
