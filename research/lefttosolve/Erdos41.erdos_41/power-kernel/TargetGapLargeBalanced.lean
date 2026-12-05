module
prelude
public import TargetGapSmallSuffix

@[expose] public section
namespace Erdos41.TargetGapLargeBalanced
open TargetGapCertificate TargetGapWalk TargetGapPaths TargetGapSides TargetGapSplit
open TargetGapRootBounds

private theorem tail_order (xs ys : List Step) (ord : (xs++ys).Pairwise (fun a b=>a.gap≤b.gap)) :
    ys.Pairwise (fun a b=>a.gap≤b.gap) := by
  induction xs with
  | nil => exact ord
  | cons x xs ih => exact ih (List.pairwise_cons.mp ord).2

/-- The checked eight-term certificate controls every balanced, disjoint
large-exponent relation. A vanishing prefix is handled by the separate
three-term tree and scaled to the original denominator. -/
theorem separates (cert : Certified ⟨4*2^48,3^48,some 4⟩ ⟨7,0,1,1,0,true⟩)
    (F : Nat) (ts : List Step) (large : 48≤F)
    (range : ∀u∈(⟨0,true⟩:Step)::ts,u.gap≤F ∧ 14≤F-u.gap)
    (ord : ((⟨0,true⟩:Step)::ts).Pairwise (fun a b=>a.gap≤b.gap))
    (col : SameGap (⟨0,true⟩::ts))
    (bal : count true (⟨0,true⟩::ts)=count false (⟨0,true⟩::ts))
    (cap : count true (⟨0,true⟩::ts)≤4) :
    4*2^F≤(raw F (⟨0,true⟩::ts)).natAbs := by
  let full : List Step:=⟨0,true⟩::ts
  have top (u : Step) (hu : u∈full) : u.gap≤F := (range u hu).1
  have len : full.length≤8 := by have all:=count_total full; change count true full=count false full at bal; change count true full≤4 at cap; omega
  have ne : full≠[] := by simp [full]
  have nonzero : raw F full≠0 := by
    intro z
    have need:=(vanishing_budget F full ne top col z).2 bal
    change count true full≤4 at cap
    omega
  rcases split F full len top col nonzero with clean|⟨pre,rest,he,long,rn,short,value⟩
  · apply bound 4 48 F 7 (some 4) ts cert large
    · simp only [full,List.length_cons] at len; omega
    · exact fun u hu=>top u (List.mem_cons_of_mem _ hu)
    · exact (List.pairwise_cons.mp ord).2
    · exact col
    · intro n same
      have eq : n=4 := (Option.some.inj same).symm
      subst n
      exact ⟨cap,bal ▸ cap⟩
    · exact clean
  · cases rest with
    | nil => exact False.elim (rn rfl)
    | cons v vs =>
      have sub (u : Step) (hu : u∈v::vs) : u∈full := by rw [he]; exact List.mem_append_right _ hu
      have tailOrd : (v::vs).Pairwise (fun a b=>a.gap≤b.gap) := by
        apply tail_order pre
        rw [←he]
        exact ord
      have bottom:=TargetGapSmallSuffix.separates F v vs (by simp only [List.length_cons] at short; omega)
        (fun u hu=>top u (sub u hu)) tailOrd (fun u hu w hw=>col u (sub u hu) w (sub w hw))
        (range v (sub v (by simp))).2
      change 4*2^F≤(raw F full).natAbs
      rw [value]
      exact bottom

end Erdos41.TargetGapLargeBalanced
#print axioms Erdos41.TargetGapLargeBalanced.separates
