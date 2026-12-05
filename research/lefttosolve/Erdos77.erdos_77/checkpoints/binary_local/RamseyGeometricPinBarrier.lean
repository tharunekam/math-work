prelude
import RamseyLowPinBarrier
import RamseyMaskCensus

namespace Erdos77LocalWalsh

open Erdos77ExtensionRows (Table Mask Monochrome size)
open Erdos77MaskCensus (subMasks subMasks_correct subMasks_nodup many_subMasks)

/-- The original clique restricted to the unpinned vertices. -/
def untouched (A pin : Mask) (i : Nat) := A i && !pin i

private theorem size_le (n : Nat) (s : Mask) : size n s≤n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => cases e:s n <;> simp [size,e] <;> omega

private theorem removal (n : Nat) (s p : Mask) : size n s≤size n (untouched s p)+size n p := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    cases h:s n <;> cases hp:p n <;> simp only [size] <;> simp [untouched,h,hp] at * <;> omega

private theorem nat_power_cast (k : Nat) : ((2^k:Nat):Int)=(2:Int)^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ,Int.natCast_mul,ih,Int.pow_succ]; rfl

theorem free_clique_subfamily (n t : Nat) (G : Table) (c : Bool) (s p : Mask)
    (clique : Monochrome n G c s) (large : 9*t+1+size n p≤size n s) :
    let F:=subMasks n (untouched s p) (6*t+1)
    F.Nodup ∧ Unpinned n p F ∧ (∀e∈F,Monochrome n G c e) ∧
      (∀v : Mask,(2:Int)^n≤familyMass n p v F) := by
  let F:=subMasks n (untouched s p) (6*t+1)
  have enough:9*t+1≤size n (untouched s p):=by have z:=removal n s p; omega
  have sub:=subMasks_correct n (untouched s p) (6*t+1)
  have free : Unpinned n p F := by
    intro e he i hi on
    have ok:untouched s p i=true:=(sub e he).2 i hi on
    cases h:p i
    · rfl
    · simp [untouched,h] at ok
  have color : ∀e∈F,Monochrome n G c e := by
    intro e he i hi j hj si sj
    have l:untouched s p i=true:=(sub e he).2 i hi si
    have r:untouched s p j=true:=(sub e he).2 j (by omega) sj
    apply clique i hi j hj
    · cases h:s i <;> simp_all [untouched]
    · cases h:s j <;> simp_all [untouched]
  have order:6*t+1≤n:=by have bound:=size_le n (untouched s p); omega
  have count:(2:Int)^(6*t)≤(F.length:Int) := by
    have k:=Int.ofNat_le.mpr (many_subMasks n t (untouched s p) enough)
    rw [←nat_power_cast]
    exact k
  refine ⟨subMasks_nodup _ _ _,free,color,?_⟩
  intro v
  exact unpinned_count_mass n (6*t) F p v free (fun e he => (sub e he).1) order count

/-- Two actual large opposite-color cliques suffice to satisfy both
marginals and the centered conditional moment. Additional graph
cliques can be included without any bound on their number. -/
theorem low_pins_automatic (n t : Nat) (G : Table) (A B p v : Mask) (U V : List Mask)
    (redA : Monochrome n G true A) (blueB : Monochrome n G false B)
    (largeA : 9*t+1+size n p≤size n A) (largeB : 9*t+1+size n p≤size n B)
    (redU : ∀e∈U,Monochrome n G true e) (blueV : ∀e∈V,Monochrome n G false e) :
    let F:=subMasks n (untouched A p) (6*t+1)++U
    let H:=subMasks n (untouched B p) (6*t+1)++V
    (2:Int)^n≤familyMass n p v F ∧ (2:Int)^n≤familyMass n p v H ∧
      0≤certificate n p (countAt n p v F) (countAt n p v H) := by
  obtain ⟨_,lf,rc,rm⟩:=free_clique_subfamily n t G true A p redA largeA
  obtain ⟨_,rf,bc,bm⟩:=free_clique_subfamily n t G false B p blueB largeB
  exact enough_free_mass n G _ U _ V rc redU bc blueV p v lf rf (rm v) (bm v)

end Erdos77LocalWalsh

#print axioms Erdos77LocalWalsh.free_clique_subfamily
#print axioms Erdos77LocalWalsh.low_pins_automatic
