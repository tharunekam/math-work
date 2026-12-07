module
prelude
public import PrimitiveSignedCompletion
public import Init.Data.List.Lemmas

@[expose] public section
namespace Erdos41.UnequalPairFrequencies

open PrimitiveSignedCompletion

private theorem onRep {S : Nat → Prop} {x : Nat} (hx : S x) (k : Nat) :
    On S (List.replicate k x) := by
  intro y hy
  exact (List.mem_replicate.mp hy).2 ▸ hx

private theorem onCat {S : Nat → Prop} {xs ys : List Nat} (hx : On S xs) (hy : On S ys) :
    On S (xs ++ ys) := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hx a h
  · exact hy a h

def pairRow (m n a b : Nat) : List Nat := List.replicate m a ++ List.replicate n b

/-- Distinct multiplicities identify both ordered roles even when their sites coincide. -/
theorem sum_pair {S : Nat → Prop} {h m n : Nat} (bh : BH h S)
    (hm : 0 < m) (hn : 0 < n) (ne : m ≠ n) (budget : m+n ≤ h)
    {a b c d : Nat} (sa : S a) (sb : S b) (sc : S c) (sd : S d)
    (eq : m*a+n*b=m*c+n*d) : a=c ∧ b=d := by
  let pad := List.replicate (h-(m+n)) a
  have slen (x y : Nat) : (pairRow m n x y ++ pad).length = h := by
    simp only [pairRow, pad, List.length_append, List.length_replicate]
    omega
  have sl (x y : Nat) (sx : S x) (sy : S y) : On S (pairRow m n x y ++ pad) :=
    onCat (onCat (onRep sx m) (onRep sy n)) (onRep sa _)
  have perm := bh _ _ (slen a b) (slen c d) (sl a b sa sb) (sl c d sc sd) (by
    simp only [pairRow, List.sum_append, List.sum_replicate_nat, eq])
  have count (z : Nat) :
      (if a=z then m else 0)+(if b=z then n else 0) =
      (if c=z then m else 0)+(if d=z then n else 0) := by
    have t := perm.count_eq z
    simp only [pairRow, List.count_append, List.count_replicate, beq_iff_eq] at t
    omega
  have ac : a=c := by
    rcases Decidable.em (c=a) with yes | no
    · exact yes.symm
    · have t := count a
      rcases Decidable.em (b=a) with ba | ba <;> rcases Decidable.em (d=a) with da | da <;>
        simp [no, ba, da] at t <;> omega
  refine ⟨ac, ?_⟩
  subst c
  rcases Decidable.em (d=b) with yes | no
  · exact yes.symm
  · have t := count b
    simp [no] at t
    omega

theorem difference_pair {S : Nat → Prop} {h m n : Nat} (bh : BH h S)
    (hm : 0 < m) (hn : 0 < n) (ne : m ≠ n) (budget : m+n ≤ h)
    {a b c d : Nat} (sa : S a) (sb : S b) (sc : S c) (sd : S d)
    (eq : ((m*a : Nat) : Int) - (n*b : Nat) = ((m*c : Nat) : Int) - (n*d : Nat)) :
    a=c ∧ b=d := by
  have cross : m*a+n*d=m*c+n*b := by omega
  obtain ⟨e,f⟩ := sum_pair bh hm hn ne budget sa sd sc sb cross
  exact ⟨e,f.symm⟩

#print axioms sum_pair
#print axioms difference_pair
end Erdos41.UnequalPairFrequencies
