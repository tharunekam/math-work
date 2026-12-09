module
prelude
public import Init
public import Repeated41ForestSplit
public import Repeated41RowSplit
import Init.Omega

@[expose] public section
namespace Repeated41FactorizationCover

/-- The four standard prime factorization properties used by the cover. -/
structure Factorization where
  prime : Nat → Prop
  factors : Nat → List Nat
  prod {n} : n ≠ 0 → (factors n).prod = n
  primeFactor {q n} : q ∈ factors n → prime q
  unique {n} {L : List Nat} : L.prod=n → (∀ p ∈ L, prime p) → L.Perm (factors n)
  two : prime 2
  fortyOne : prime 41

open Repeated41ForestSplit (num)
open Repeated41RowSplit (ordinary)

def ordinaryFactors (F : Factorization) (p : Nat) := (F.factors p).filter ordinary
def allChildren (F : Factorization) (P : List Nat) := P.flatMap (fun p => F.factors (p+1))

private theorem allChildrenProd (F : Factorization) (P : List Nat) :
    (allChildren F P).prod=num P := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    change (F.factors (p+1) ++ allChildren F P).prod = (p+1)*num P
    rw [List.prod_append_nat,F.prod (Nat.succ_ne_zero p),ih]

theorem allFactors (F : Factorization) {a e : Nat} (P : List Nat) (prime : ∀ p ∈ P, F.prime p)
    (balance : (2^a+1)*(1+41^e)*num P = 2^(a+1)*41^e*P.prod) :
    (List.replicate (a+1) 2 ++ List.replicate e 41 ++ P).Perm
      ((F.factors (2^a+1) ++ F.factors (1+41^e)) ++ allChildren F P) := by
  let R := List.replicate (a+1) 2 ++ List.replicate e 41 ++ P
  let L := (F.factors (2^a+1) ++ F.factors (1+41^e)) ++ allChildren F P
  have pr : R.prod = 2^(a+1)*41^e*P.prod := by
    simp only [R,List.prod_append_nat,List.prod_replicate_nat,Nat.mul_assoc]
  have bn : (2:Nat)^a+1 ≠ 0 := Nat.succ_ne_zero _
  have rn : 1+(41:Nat)^e ≠ 0 := by rw [Nat.add_comm]; exact Nat.succ_ne_zero _
  have pl : L.prod = (2^a+1)*(1+41^e)*num P := by
    simp only [L,List.prod_append_nat,allChildrenProd,F.prod (n:=2^a+1) bn,
      F.prod (n:=1+41^e) rn]
  have rp : ∀ q ∈ R, F.prime q := by
    intro q h
    simp only [R,List.mem_append] at h
    rcases h with (h|h)|h
    · exact (List.eq_of_mem_replicate h).symm ▸ F.two
    · exact (List.eq_of_mem_replicate h).symm ▸ F.fortyOne
    · exact prime q h
  have lp : ∀ q ∈ L, F.prime q := by
    intro q h
    simp only [L,List.mem_append] at h
    rcases h with (h|h)|h
    · exact F.primeFactor h
    · exact F.primeFactor h
    · obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp h
      exact F.primeFactor hp
  exact (F.unique (n:=L.prod) (L:=R) (pr.trans (balance.symm.trans pl.symm)) rp).trans
    (F.unique (n:=L.prod) (L:=L) rfl lp).symm

private theorem filter_children (F : Factorization) (P : List Nat) :
    (allChildren F P).filter ordinary = P.flatMap (fun p => ordinaryFactors F (p+1)) := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    change (F.factors (p+1) ++ allChildren F P).filter ordinary =
      ordinaryFactors F (p+1) ++ P.flatMap (fun t => ordinaryFactors F (t+1))
    rw [List.filter_append,ih]
    rfl

theorem cover (F : Factorization) {a e : Nat} (P : List Nat) (prime : ∀ p ∈ P, F.prime p)
    (exceptional : ∀ p ∈ P, p ≠ 2 ∧ p ≠ 41)
    (balance : (2^a+1)*(1+41^e)*num P = 2^(a+1)*41^e*P.prod) :
    P.Perm ((ordinaryFactors F (2^a+1) ++ ordinaryFactors F (1+41^e)) ++
      P.flatMap (fun p => ordinaryFactors F (p+1))) := by
  have keep : P.filter ordinary = P := List.filter_eq_self.mpr (fun p hp => decide_eq_true (exceptional p hp))
  have h := (allFactors F P prime balance).filter (p:=ordinary)
  simpa only [List.filter_append, List.filter_replicate_of_neg (by decide : ¬ ordinary 2),
    List.filter_replicate_of_neg (by decide : ¬ ordinary 41), List.nil_append,keep,
    filter_children,ordinaryFactors] using h
end Repeated41FactorizationCover
#print axioms Repeated41FactorizationCover.allFactors
#print axioms Repeated41FactorizationCover.cover
