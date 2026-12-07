import Mathlib

namespace E138Regularity.Higher
open Finset

private theorem small_representative_sum {p:ℕ} [NeZero p] (s:Multiset (ZMod p)) :
    (((s.map ZMod.val).sum:ℕ):ZMod p)=s.sum := by
  induction s using Multiset.induction_on with
  | empty=>simp
  | cons a s ih=>simp [ih,ZMod.natCast_zmod_val]

private theorem sum_interval_cap {p:ℕ} [NeZero p] (s:Multiset (ZMod p))
    (M:ℕ) (stay:∀ x∈s,x.val≤M) : (s.map ZMod.val).sum≤s.card*M := by
  induction s using Multiset.induction_on with
  | empty=>simp
  | cons a s ih=>
    have head:=stay a (by simp)
    have rest:=ih (fun x hx=>stay x (by simp [hx]))
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.succ_mul]
    omega

private theorem sum_affine_physical {p:ℕ} [NeZero p] {G:Type*} [AddCommGroup G]
    (s:Multiset (ZMod p)) (a q:G) :
    (s.map (fun i=>a+i.val • q)).sum=s.card • a+(s.map ZMod.val).sum • q := by
  induction s using Multiset.induction_on with
  | empty=>simp
  | cons i s ih=>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,ih,succ_nsmul,add_nsmul]
    abel

/-- A short window in physical affine coordinates can be rebased into a prime
larger than m times its maximal index. Equality of m cyclic index sums then
lifts to exact equality of ordinary sums, so the original law is preserved. -/
theorem interval_freiman_prime_rebase {p:ℕ} [NeZero p] {G:Type*} [AddCommGroup G]
    (D:Set (ZMod p)) (A:Set G) (a q:G) (m M:ℕ) (large:m*M<p)
    (stay:∀ x∈D,x.val≤M) (within:∀ x∈D,a+x.val • q∈A) :
    IsAddFreimanHom m D A (fun x=>a+x.val • q) := by
  refine ⟨fun _ hx=>within _ hx,?_⟩
  intro s t hs ht sc tc e
  have sCap: (s.map ZMod.val).sum<p := by
    have h:=sum_interval_cap s M (fun x hx=>stay x (hs hx));rw [sc] at h;omega
  have tCap: (t.map ZMod.val).sum<p := by
    have h:=sum_interval_cap t M (fun x hx=>stay x (ht hx));rw [tc] at h;omega
  have casts:(((s.map ZMod.val).sum:ℕ):ZMod p)=(((t.map ZMod.val).sum:ℕ):ZMod p) :=
    (small_representative_sum s).trans (e.trans (small_representative_sum t).symm)
  have ne: (s.map ZMod.val).sum=(t.map ZMod.val).sum := by
    have v:=congrArg ZMod.val casts
    simpa only [ZMod.val_natCast_of_lt sCap,ZMod.val_natCast_of_lt tCap] using v
  rw [sum_affine_physical,sum_affine_physical,sc,tc,ne]

end E138Regularity.Higher