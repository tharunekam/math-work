import PrimeWords

/-! A loopless finite matrix in characteristic p has trace(A^p)=0 by rotating
closed walks. No characteristic-polynomial or eigenvalue hypothesis occurs. -/
namespace Ramsey552.PrimeWalkTrace
open Lean.Grind PivotTrace PrimeOrbit PrimeWords PrimeInvolution

variable {I : Type} [DecidableEq I] {p : Nat} [NeZero p]

def power (t:List I) (A:Matrix I (Fin p)) : Nat→Matrix I (Fin p)
  | 0 => delta
  | n+1 => mul t A (power t A n)

def chain (A:Matrix I (Fin p)) (i j:I) : List I→Fin p
  | []=>A i j
  | v::vs=>A i v*chain A v j vs

def cycle (A:Matrix I (Fin p)) : List I→Fin p
  | []=>0
  | x::xs=>chain A x x xs

omit [DecidableEq I] in
theorem append_last (A:Matrix I (Fin p)) (i j b:I) (rest:List I) :
    chain A i j (rest++[b])=chain A i b rest*A b j := by
  induction rest generalizing i with
  | nil => rfl
  | cons k r ih => simp only [List.cons_append,chain,ih];grind +ring

theorem cycle_rotation (A:Matrix I (Fin p)) (a:I) (tail:List I) :
    cycle A (tail++[a])=cycle A (a::tail) := by
  cases tail with
  | nil => rfl
  | cons b rest =>
    simp only [List.cons_append,cycle,append_last,chain];grind +ring

theorem rotate_list {n:Nat} [NeZero n] (f:Fin n→I) :
    List.ofFn (rot 1 f)=(List.ofFn f).tail++[f 0] := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [List.ofFn_succ_last (f:=rot 1 f),List.ofFn_succ (f:=f)]
    simp only [List.tail_cons]
    have step (i:Fin n) : i.castSucc+1=i.succ := by
      have hi:=i.isLt
      apply Fin.ext;change (i.val+1%(n+1))%(n+1)=i.val+1
      rw [Nat.mod_eq_of_lt (show 1<n+1 by omega),Nat.mod_eq_of_lt (by omega)]
    have last : Fin.last n+1=0 := by
      apply Fin.ext;change (n+1%(n+1))%(n+1)=0%(n+1)
      by_cases e:n=0
      · subst n;decide
      · rw [Nat.mod_eq_of_lt (show 1<n+1 by omega),Nat.mod_self,Nat.zero_mod]
    simp only [rot,step,last]

theorem chain_power (t:List I) (nd:t.Nodup) (full:∀i,i∈t) (A:Matrix I (Fin p))
    (n:Nat) (i j:I) :
    total (words t n) (fun f=>chain A i j (List.ofFn f))=power t A (n+1) i j := by
  induction n generalizing i j with
  | zero =>
    simp only [words,List.ofFn_zero,chain,total,power]
    rw [diag_right t nd full];grind +ring
  | succ n ih =>
    rw [successor]
    change total t _=total t _
    apply PivotTrace.congr;intro v
    have split (f:Fin n→I) : chain A i j (List.ofFn (cons v f))=A i v*chain A v j (List.ofFn f) := by
      rw [List.ofFn_succ];rfl
    rw [congr (words t n) split,scale,ih]

theorem trace_prime (big:1<p) (prime:PrimeRuler.PrimeDivisor p) (t:List I) (nd:t.Nodup)
    (full:∀i,i∈t) (A:Matrix I (Fin p)) (loop:∀i,A i i=0) : trace t (power t A p)=0 := by
  let w := fun f:Fin p→I=>cycle A (List.ofFn f)
  have rotate (f:Fin p→I) : w (rot 1 f)=w f := by
    unfold w;rw [rotate_list]
    have head: (List.ofFn f)=f 0::(List.ofFn f).tail := by
      have same {n:Nat} (g:Fin (n+1)→I) : List.ofFn g=g 0::(List.ofFn g).tail := by
        rw [List.ofFn_succ];rfl
      cases p with
      | zero => omega
      | succ n => exact same _
    calc
      _ = cycle A (f 0::(List.ofFn f).tail) := cycle_rotation A _ _
      _ = _ := by rw [←head]
  have fix (i:I) : w (fun _=>i)=0 := by
    have rep (n:Nat):List.ofFn (fun _:Fin n=>i)=List.replicate n i := by
      induction n with
      | zero => rfl
      | succ n ih => rw [List.ofFn_succ,ih,List.replicate_succ]
    have cp (m:Nat) : chain A i i (List.replicate m i)=0 := by
      cases m with
      | zero => exact loop i
      | succ n => rw [List.replicate_succ,chain,loop];grind +ring
    unfold w;rw [rep]
    cases p with
    | zero => omega
    | succ n => rw [List.replicate_succ,cycle,cp]
  have vanish:=rotations big prime t nd full w rotate fix
  have calcTrace (n:Nat) : total (words t (n+1)) (fun f=>cycle A (List.ofFn f))=trace t (power t A (n+1)) := by
    rw [successor];unfold trace;apply PivotTrace.congr;intro v
    have split (f:Fin n→I):cycle A (List.ofFn (cons v f))=chain A v v (List.ofFn f) := by
      rw [List.ofFn_succ];rfl
    rw [congr (words t n) split,chain_power t nd full]
  cases p with
  | zero => omega
  | succ n => exact (calcTrace n).symm.trans vanish

#print axioms trace_prime
end Ramsey552.PrimeWalkTrace
