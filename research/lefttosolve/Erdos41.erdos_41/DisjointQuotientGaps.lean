module
prelude
public import Init.Data.List.Nat.Sum
public import Init.Data.List.Perm
public import Init.Omega
public import Init.RCases

@[expose] public section
namespace Erdos41.DisjointQuotientGaps

def UniqueAt (h : Nat) (P : Nat → Prop) : Prop :=
  ∀ u v : List Nat, (∀ x∈u,P x) → (∀ x∈v,P x) →
    u.length=h → v.length=h → u.sum=v.sum → u.Perm v

private theorem shorten {h k seed : Nat} {P : Nat → Prop} (old : UniqueAt h P)
    (base : P seed) (shorter : k≤h) : UniqueAt k P := by
  intro u v hu hv lu lv equal
  let pad := List.replicate (h-k) seed
  have hp : ∀ x ∈ pad, P x := by
    intro x hx
    have same := List.eq_of_mem_replicate hx
    simpa only [same] using base
  have covered (l : List Nat) (hl : ∀ x∈l,P x) : ∀ x∈pad++l,P x :=
    fun x hx => (List.mem_append.mp hx).elim (hp x) (hl x)
  apply (List.perm_append_left_iff pad).mp
  apply old _ _ (covered u hu) (covered v hv)
  · simp only [pad,List.length_append,List.length_replicate,lu]; omega
  · simp only [pad,List.length_append,List.length_replicate,lv]; omega
  · simp [equal]

private theorem total {ι : Type} (lo hi gap : ι → Nat) (M : Nat)
    (eq : ∀ i,hi i=lo i+M*gap i) (l : List ι) :
    (l.map hi).sum=(l.map lo).sum+M*(l.map gap).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,eq,ih,Nat.mul_add]; omega

private theorem keep_remove {ι : Type} (decode : Nat → Option ι) (lo hi : ι → Nat)
    (keep : ∀ i,decode (hi i)=some i) (remove : ∀ i,decode (lo i)=none) (l : List ι) :
    (l.map hi).filterMap decode=l ∧ (l.map lo).filterMap decode=[] := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih => simp [keep,remove,ih.1,ih.2]

/-- Any two lists of quotient labels, even of different sizes, with total length
at most h and the same sum must be equal up to permutation. Shared lower
endpoints are permitted; the decoder separates and recovers the upper labels. -/
theorem all_short {ι : Type} {P : Nat → Prop} {h M seed : Nat}
    (old : UniqueAt h P) (base : P seed)
    (lo hi gap : ι → Nat) (decode : Nat → Option ι)
    (low_in : ∀ i,P (lo i)) (high_in : ∀ i,P (hi i))
    (labels : ∀ i,hi i=lo i+M*gap i) (keep : ∀ i,decode (hi i)=some i)
    (remove : ∀ i,decode (lo i)=none) {u v : List ι}
    (cost : u.length+v.length≤h) (equal : (u.map gap).sum=(v.map gap).sum) : u.Perm v := by
  have cover (s t : List ι) : ∀ z ∈ s.map hi ++ t.map lo, P z := by
    intro z hz
    rcases List.mem_append.mp hz with hiMem|loMem
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hiMem
      exact high_in i
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp loMem
      exact low_in i
  have left := total lo hi gap M labels u
  have right := total lo hi gap M labels v
  rw [equal] at left
  have perm := shorten old base cost _ _ (cover u v) (cover v u)
    (by simp) (by simp [Nat.add_comm])
    (by simp only [List.sum_append]; omega)
  have decoded := perm.filterMap decode
  have du := keep_remove decode lo hi keep remove u
  have dv := keep_remove decode lo hi keep remove v
  simpa only [List.filterMap_append,du.1,dv.2,dv.1,du.2,List.append_nil] using decoded

/-- The positive M-quotient gaps of any vertex-disjoint matching in an ordinary B_h
row are unique through every order b with 2*b ≤ h, with repetitions. The partial
inverse decode recovers each upper endpoint label and discards every lower endpoint. -/
theorem unique {ι : Type} {P : Nat → Prop} {h b M seed : Nat}
    (old : UniqueAt h P) (base : P seed) (hb : 2*b≤h)
    (lo hi gap : ι → Nat) (decode : Nat → Option ι)
    (low_in : ∀ i,P (lo i)) (high_in : ∀ i,P (hi i))
    (labels : ∀ i,hi i=lo i+M*gap i) (keep : ∀ i,decode (hi i)=some i)
    (remove : ∀ i,decode (lo i)=none) {u v : List ι}
    (hu : u.length=b) (hv : v.length=b) (equal : (u.map gap).sum=(v.map gap).sum) : u.Perm v := by
  exact all_short old base lo hi gap decode low_in high_in labels keep remove (by omega) equal

end Erdos41.DisjointQuotientGaps
#print axioms Erdos41.DisjointQuotientGaps.all_short
#print axioms Erdos41.DisjointQuotientGaps.unique
