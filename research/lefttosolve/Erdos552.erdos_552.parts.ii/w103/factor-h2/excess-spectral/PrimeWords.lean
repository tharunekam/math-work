import PrimeOrbit

/-! Finite word summation and the prime cyclic orbit cancellation principle. -/
namespace Ramsey552.PrimeWords
open Lean.Grind PivotTrace PrimeOrbit
variable {X : Type}

def cons {n:Nat} (a:X) (f:Fin n→X) : Fin (n+1)→X := Fin.cases a f

def words (alphabet:List X) : (n:Nat)→List (Fin n→X)
  | 0 => [Fin.elim0]
  | n+1 => alphabet.flatMap (fun a=>(words alphabet n).map (cons a))

theorem contains (t:List X) (full:∀x,x∈t) (n:Nat) (f:Fin n→X) : f∈words t n := by
  induction n with
  | zero =>
    have e:f=Fin.elim0:=funext (fun i=>i.elim0)
    simp [words,e]
  | succ n ih =>
    rw [words,List.mem_flatMap]
    refine ⟨f 0,full _,List.mem_map.mpr ⟨fun i=>f i.succ,ih _,?_⟩⟩
    funext i;induction i using Fin.cases <;> rfl

theorem distinct (t:List X) (nd:t.Nodup) (n:Nat) : (words t n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      apply List.pairwise_map.mpr
      apply ih.imp
      intro f g ne eq
      apply ne;funext i
      exact congrFun eq i.succ
    · apply nd.imp
      intro a b ne f hf g hg eq
      obtain ⟨v,_,rfl⟩:=List.mem_map.mp hf
      obtain ⟨z,_,rfl⟩:=List.mem_map.mp hg
      exact ne (congrFun eq 0)

theorem flat_total {F U V : Type} [CommRing F] (t:List U) (l:U→List V) (w:V→F) :
    total (t.flatMap l) w=total t (fun a=>total (l a) w) := by
  have app (a b : List V) : total (a++b) w=total a w+total b w := by
    induction a with
    | nil => simp only [List.nil_append,total];grind +ring
    | cons z a ih => simp only [List.cons_append,total,ih];grind +ring
  induction t with
  | nil => rfl
  | cons x t ih => simp only [List.flatMap_cons,app,ih,total]

theorem successor {p:Nat} [NeZero p] (t:List X) (n:Nat) (w:(Fin (n+1)→X)→Fin p) :
    total (words t (n+1)) w=total t (fun a=>total (words t n) (fun f=>w (cons a f))) := by
  rw [words,flat_total]
  exact congr t (fun _=>sum_map _ _ _)

def rot {p:Nat} (i:Fin p) (f:Fin p→X) (j:Fin p):=f (j+i)

theorem rotations {p:Nat} [NeZero p] (big:1<p) (prime:PrimeRuler.PrimeDivisor p)
    (t:List X) (nd:t.Nodup) (full:∀x,x∈t) (w:(Fin p→X)→Fin p)
    (one:∀f,w (rot 1 f)=w f) (fixed:∀x,w (fun _=>x)=0) :
    total (words t p) w=0 := by
  classical
  have ga (i j:Fin p) (f:Fin p→X) : rot (i+j) f=rot i (rot j f) := by
    funext v;apply congrArg f;grind +ring
  have g0 (f:Fin p→X) : rot 0 f=f := by funext v;unfold rot;rw [Lean.Grind.Fin.add_zero]
  have iterate_sum (n:Nat) (f:Fin p→X) : w (rot (OfNat.ofNat n) f)=w f := by
    induction n generalizing f with
    | zero => rw [g0]
    | succ n ih => rw [Lean.Grind.Fin.ofNat_succ,ga,ih,one]
  apply vanishes big prime rot g0 ga w
  · intro i f
    have val : (OfNat.ofNat i.val:Fin p)=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
    exact val ▸ iterate_sum i.val f
  · intro f stable
    have eq:f=(fun _=>f 0) := by
      funext i
      have e:=congrFun (stable i) 0
      simpa [rot] using e
    rw [eq];exact fixed _
  · exact distinct t nd p
  · intro f _ i;exact contains t full p _

#print axioms rotations
end Ramsey552.PrimeWords
