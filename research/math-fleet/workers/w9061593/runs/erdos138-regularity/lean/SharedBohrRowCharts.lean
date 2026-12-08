import Mathlib

namespace E138Regularity.Higher
open Classical

/-- If every sum of at most m elements of the patch stays in the ambient
additivity region, the same local map is Freiman-m on the whole patch. -/
theorem local_additive_chart_freiman {G H:Type*} [AddCommGroup G] [AddCommGroup H]
    (D W:Set G) (g:G→H) (m:ℕ) (zero:g 0=0) (inside:W⊆D)
    (hadd:∀ x∈D,∀ y∈D,x+y∈D → g (x+y)=g x+g y)
    (sums:∀ s:Multiset G,s.card ≤ m → (∀ x∈s,x∈W)→s.sum∈D) :
    IsAddFreimanHom m W Set.univ g := by
  have respects (s:Multiset G) (cap:s.card ≤ m) (keep:∀ x∈s,x∈W) :
      (s.map g).sum=g s.sum := by
    induction s using Multiset.induction_on with
    | empty => simp [zero]
    | cons a s ih =>
      have ca:s.card ≤ m := by
        have succ:s.card+1 ≤ m := by simpa [Multiset.card_cons] using cap
        omega
      have sk:∀ x∈s,x∈W := fun x hx=>keep x (by simp [hx])
      have ak:a∈W := keep a (by simp)
      have inner:=ih ca sk
      have all:a+s.sum∈D := by simpa using sums (a::ₘs) cap keep
      simpa only [Multiset.map_cons,Multiset.sum_cons,inner] using
        (hadd a (inside ak) s.sum (sums s ca sk) all).symm
  refine ⟨fun _ _=>Set.mem_univ _,?_⟩
  intro s t hs ht sc tc eq
  rw [respects s sc.le (fun _ h=>hs h),respects t tc.le (fun _ h=>ht h),eq]

/-- A row whose own Bohr data contain the shared neighborhood extends
affinely in the shared chart on each translated patch, even when row
supports and local difference functions are entirely unrelated. -/
theorem shared_chart_represents_translated_row {G H:Type*} [AddCommGroup G] [AddCommGroup H]
    (D W S:Set G) (g f:G→H) (center o:G) (ho:o∈S) (hoW:o-center∈W)
    (inside:W⊆D) (diff:∀ x∈W,∀ y∈W,x-y∈D)
    (hadd:∀ x∈D,∀ y∈D,x+y∈D → g (x+y)=g x+g y)
    (original:∀ x∈S,∀ y∈S,g (x-y)=f x-f y) :
    ∀ x∈S,x-center∈W→f x=(f o-g (o-center))+g (x-center) := by
  intro x hx hxW
  have de:(x-center)-(o-center)=x-o := by abel
  have dx:x-o∈D := by simpa only [de] using diff _ hxW _ hoW
  have add:(o-center)+(x-o)=x-center := by abel
  have eq:=hadd (o-center) (inside hoW) (x-o) dx (by rw [add];exact inside hxW)
  rw [add,original x hx o ho] at eq
  rw [eq]
  abel

end E138Regularity.Higher